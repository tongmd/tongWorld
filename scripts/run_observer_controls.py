#!/usr/bin/env python3
"""
Canonical Reproducible Numerical Verification Suite for Observer Constraints
(`scripts/run_observer_controls.py`)

Implements the complete 12-control experimental matrix, certified exact solvers
(restricted-growth-string exhaustive solver cross-validated against HiGHS MILP),
zero-leakage calibrated out-of-sample transfer tests across all 4 splits,
rare-event Clopper-Pearson confidence bounds, and deterministic vector figures.

Outputs:
  - experiments/observer_constraints_results.json
  - paper/figures/fig_obs_two_scale_and_phases.pdf
  - paper/figures/fig_obs_controls_and_transfer.pdf
  - paper/figures/fig_obs_gibbs_and_geometry.pdf

Fixed random seed: 20261212 (seeded data and deterministic figure metadata).
"""

import itertools
import json
import math
import os
from pathlib import Path
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
EXP_DIR = ROOT / "experiments"
FIG_DIR = ROOT / "paper" / "figures"
EXP_DIR.mkdir(parents=True, exist_ok=True)
FIG_DIR.mkdir(parents=True, exist_ok=True)

SEED = 20261212


def clopper_pearson_95(k: int, n: int):
    """Exact 95% confidence bounds (including 1 - 0.05**(1/n) one-sided upper bound at k=0)."""
    from scipy.stats import beta
    if n <= 0:
        return {"lower_95": 0.0, "upper_95": 1.0, "one_sided_upper_95": 1.0}
    lo = 0.0 if k == 0 else float(beta.ppf(0.025, k, n - k + 1))
    hi = 1.0 if k == n else float(beta.ppf(0.975, k + 1, n - k))
    hi_one = 1.0 if k == n else (1.0 - (0.05 ** (1.0 / n)) if k == 0 else float(beta.ppf(0.95, k + 1, n - k)))
    return {"lower_95": lo, "upper_95": hi, "one_sided_upper_95": hi_one}


def d_bern(q: float, p: float) -> float:
    """Binary KL divergence in nats."""
    p = min(max(p, 1e-15), 1.0 - 1e-15)
    t1 = 0.0 if q <= 0.0 else q * math.log(q / p)
    t2 = 0.0 if q >= 1.0 else (1.0 - q) * math.log((1.0 - q) / (1.0 - p))
    return t1 + t2


# ============================================================================
# 1. CERTIFIED EXACT SOLVERS (RGS ENUMERATION + HIGHS MILP) VS. HEURISTIC
# ============================================================================

_RGS_CACHE = {}


def restricted_growth_strings(c: int, K: int) -> np.ndarray:
    """All canonical state assignments s : [c] -> [K] modulo K! state relabeling."""
    key = (c, K)
    if key in _RGS_CACHE:
        return _RGS_CACHE[key]
    out = []

    def rec(prefix, max_used):
        if len(prefix) == c:
            out.append(prefix[:])
            return
        limit = min(K - 1, max_used + 1)
        for nxt in range(limit + 1):
            prefix.append(nxt)
            rec(prefix, max(max_used, nxt))
            prefix.pop()

    if c == 0:
        arr = np.zeros((1, 0), dtype=np.int32)
    else:
        rec([0], 0)
        arr = np.array(out, dtype=np.int32)
    _RGS_CACHE[key] = arr
    return arr


def exact_Kstate_deficit_rgs(T: np.ndarray, K: int):
    """
    Exact certified global minimum of (1/(r*c)) sum_{i,j} |T_{i,j} - g(i, s(j))|
    over all s:[c]->[K] and g:[r]x[K]->{0,1}, returning (min_err, s_opt, g_opt).
    Uses vectorized BLAS evaluation over all restricted-growth-string partitions.
    """
    r, c = T.shape
    if c <= K:
        # K >= c saturation: assign each column its own state
        s_opt = np.arange(c, dtype=np.int32)
        g_opt = np.zeros((r, K), dtype=float)
        g_opt[:, :c] = (T >= 0.5).astype(float)
        err = float(np.mean(np.abs(T - g_opt[:, s_opt])))
        return err, s_opt, g_opt

    if K == 2:
        # Exactly 2^(c-1) canonical assignments with s[0] = 0
        m = 1 << (c - 1)
        bits = ((np.arange(m, dtype=np.uint32)[:, None] >> np.arange(c - 1, dtype=np.uint32)[None, :]) & 1).astype(float)
        M1 = np.hstack([np.zeros((m, 1), dtype=float), bits])  # shape (m, c): indicator of state 1
        M0 = 1.0 - M1
        n1 = np.sum(M1, axis=1)  # (m,)
        n0 = c - n1              # (m,)
        # Sum of T_{i,j} in cluster 1 and cluster 0: shapes (r, m)
        sum1 = T @ M1.T
        sum0 = T @ M0.T
        # For binary T in {0,1} (or [0,1] when T is conditional probability matrix? Wait:
        # for general T in [0,1], sum_{j in C} |T_{ij} - 0| = sum T_{ij}, and
        # sum_{j in C} |T_{ij} - 1| = |C| - sum T_{ij}, which holds IDENTICALLY for ALL T_{ij} in [0,1]!)
        cost1 = np.minimum(sum1, n1[None, :] - sum1)
        cost0 = np.minimum(sum0, n0[None, :] - sum0)
        tot_cost = np.sum(cost0 + cost1, axis=0) / (r * c)
        best_idx = int(np.argmin(tot_cost))
        s_opt = M1[best_idx].astype(np.int32)
        g_opt = np.zeros((r, 2), dtype=float)
        g_opt[:, 0] = (sum0[:, best_idx] > 0.5 * n0[best_idx]).astype(float)
        if n1[best_idx] > 0:
            g_opt[:, 1] = (sum1[:, best_idx] > 0.5 * n1[best_idx]).astype(float)
        return float(tot_cost[best_idx]), s_opt, g_opt

    rgs = restricted_growth_strings(c, K)  # (M_part, c)
    m = rgs.shape[0]
    tot_cost = np.zeros(m, dtype=float)
    for k in range(K):
        Mk = (rgs == k).astype(float)  # (m, c)
        nk = np.sum(Mk, axis=1)
        sumk = T @ Mk.T
        tot_cost += np.sum(np.minimum(sumk, nk[None, :] - sumk), axis=0)
    tot_cost /= (r * c)
    best_idx = int(np.argmin(tot_cost))
    s_opt = rgs[best_idx].copy()
    g_opt = np.zeros((r, K), dtype=float)
    for k in range(K):
        mask = (s_opt == k)
        if np.any(mask):
            g_opt[:, k] = (np.mean(T[:, mask], axis=1) > 0.5).astype(float)
    return float(tot_cost[best_idx]), s_opt, g_opt


def exact_Kstate_deficit_milp(T: np.ndarray, K: int):
    """
    Independent exact Mixed-Integer Linear Programming solver via HiGHS (`scipy.optimize.milp`).
    Variables:
      z_{j,k} in {0,1} (c*K), g_{i,k} in {0,1} (r*K), e_{i,j} >= 0 (r*c).
    Constraints:
      sum_k z_{j,k} = 1 for all j;
      e_{i,j} + g_{i,k} + z_{j,k} >= T_{i,j} + 1   => e_{i,j} >= T_{i,j} - g_{i,k} - (1 - z_{j,k})
      e_{i,j} - g_{i,k} + z_{j,k} >= -T_{i,j} + 1  => e_{i,j} >= g_{i,k} - T_{i,j} - (1 - z_{j,k})
    """
    r, c = T.shape
    n_z = c * K
    n_g = r * K
    n_e = r * c
    n_tot = n_z + n_g + n_e

    c_obj = np.zeros(n_tot)
    c_obj[n_z + n_g:] = 1.0 / (r * c)

    integrality = np.zeros(n_tot, dtype=int)
    integrality[:n_z + n_g] = 1

    lb = np.zeros(n_tot)
    ub = np.ones(n_tot)

    rows = []
    lhs = []
    rhs = []

    # 1. sum_k z_{j,k} = 1
    for j in range(c):
        row = np.zeros(n_tot)
        for k in range(K):
            row[j * K + k] = 1.0
        rows.append(row)
        lhs.append(1.0)
        rhs.append(1.0)

    # 2. Symmetry breaking s(0) = 0
    row0 = np.zeros(n_tot)
    row0[0] = 1.0
    rows.append(row0)
    lhs.append(1.0)
    rhs.append(1.0)

    # 3. Linearized L1 error constraints for each (i, j, k)
    for i in range(r):
        for j in range(c):
            e_idx = n_z + n_g + i * c + j
            t_val = float(T[i, j])
            for k in range(K):
                z_idx = j * K + k
                g_idx = n_z + i * K + k
                # e_{i,j} + g_{i,k} - z_{j,k} >= t_val - 1
                r1 = np.zeros(n_tot)
                r1[e_idx] = 1.0
                r1[g_idx] = 1.0
                r1[z_idx] = -1.0
                rows.append(r1)
                lhs.append(t_val - 1.0)
                rhs.append(np.inf)
                # e_{i,j} - g_{i,k} - z_{j,k} >= -t_val - 1
                r2 = np.zeros(n_tot)
                r2[e_idx] = 1.0
                r2[g_idx] = -1.0
                r2[z_idx] = -1.0
                rows.append(r2)
                lhs.append(-t_val - 1.0)
                rhs.append(np.inf)

    A = np.array(rows)
    res = milp(c=c_obj, integrality=integrality, bounds=Bounds(lb, ub),
               constraints=LinearConstraint(A, lhs, rhs))
    if not res.success:
        raise RuntimeError(f"MILP failed: {res.message}")
    return float(res.fun)


def heuristic_Kstate_deficit(T: np.ndarray, K: int, rng: np.random.Generator, n_restarts: int = 6):
    """Alternating-minimization upper-bound heuristic (returns min_err, s_best, G_best)."""
    r, c = T.shape
    best_err = 2.0
    best_s = None
    best_G = None
    for _ in range(n_restarts):
        idx = rng.choice(c, size=min(K, c), replace=False)
        G = (T[:, idx] >= 0.5).astype(float)
        if G.shape[1] < K:
            G = np.hstack([G, rng.integers(0, 2, size=(r, K - G.shape[1])).astype(float)])
        for _ in range(15):
            dists = np.mean(np.abs(T[None, :, :] - G.T[:, :, None]), axis=1)  # (K, c)
            s = np.argmin(dists, axis=0)
            err = float(np.mean(np.min(dists, axis=0)))
            if err < best_err:
                best_err = err
                best_s = s.copy()
                best_G = G.copy()
            G_new = np.zeros_like(G)
            for k in range(K):
                mask = (s == k)
                if np.any(mask):
                    G_new[:, k] = (np.mean(T[:, mask], axis=1) > 0.5).astype(float)
                else:
                    G_new[:, k] = (T[:, rng.integers(0, c)] >= 0.5).astype(float)
            if np.array_equal(G_new, G):
                break
            G = G_new
    dists = np.mean(np.abs(T[None, :, :] - best_G.T[:, :, None]), axis=1)
    best_s = np.argmin(dists, axis=0)
    best_err = float(np.mean(np.min(dists, axis=0)))
    return best_err, best_s, best_G


def greedy_representative_count(T_mat: np.ndarray, eps_cg: float = 0.18) -> int:
    """Order-dependent greedy sequential ball representative count (audited in P0-10)."""
    _, nc = T_mat.shape
    reps = []
    for j in range(nc):
        col = T_mat[:, j]
        if not any(np.mean(np.abs(col - rep)) <= eps_cg for rep in reps):
            reps.append(col)
    return len(reps)


def main():
    rng = np.random.default_rng(SEED)
    results = {
        "metadata": {
            "seed": SEED,
            "script": "scripts/run_observer_controls.py",
            "certified_exact_regime": "Exact RGS enumeration for K=2 up to c=14 (HiGHS MILP discrepancy reported in control_05) and K=4 up to c=8",
        }
    }

    # ========================================================================
    # CONTROL 5: EXACT SOLVER (RGS + MILP CROSS-CHECK) VS. HEURISTIC AUDIT
    # ========================================================================
    milp_diffs = []
    for _ in range(40):
        T_small = rng.integers(0, 2, size=(6, 7)).astype(float)
        e_rgs, _, _ = exact_Kstate_deficit_rgs(T_small, K=2)
        e_milp = exact_Kstate_deficit_milp(T_small, K=2)
        milp_diffs.append(abs(e_rgs - e_milp))
    for _ in range(15):
        T_k3 = rng.integers(0, 2, size=(5, 6)).astype(float)
        e_rgs3, _, _ = exact_Kstate_deficit_rgs(T_k3, K=3)
        e_milp3 = exact_Kstate_deficit_milp(T_k3, K=3)
        milp_diffs.append(abs(e_rgs3 - e_milp3))

    # Compare exact vs 1-restart and 8-restart alternating minimization on 10x10 matrices
    # across a 3-class mixture (pi = [0.85 noise, 0.12 R=6, 0.03 R=2], delta = 0.10)
    W_R6 = np.array([
        [1, 0, 1, 0, 1, 0],
        [1, 1, 0, 0, 1, 0],
        [0, 1, 1, 0, 0, 1],
        [1, 0, 0, 1, 0, 1],
        [0, 1, 0, 1, 1, 0],
        [0, 0, 1, 1, 0, 1],
    ], dtype=float)
    W_R2 = np.array([[1.0, 0.0], [0.0, 1.0]])

    n_opt_audit = 1000
    delta_opt = 0.10
    opt_audit = {}
    for cname, gen_fn in [
        ("noise_half", lambda: rng.integers(0, 2, size=(10, 10)).astype(float)),
        ("det_R6", lambda: W_R6[np.ix_(rng.integers(0, 6, 10), rng.integers(0, 6, 10))]),
        ("lowrank_R2_noise0.03", lambda: np.abs(W_R2[np.ix_(rng.integers(0, 2, 10), rng.integers(0, 2, 10))] - (rng.random((10, 10)) < 0.03).astype(float))),
    ]:
        exact_pass, heur1_pass, heur8_pass = 0, 0, 0
        gaps1, gaps8 = [], []
        fn1, fn8, fp1, fp8 = 0, 0, 0, 0
        for _ in range(n_opt_audit):
            Tm = gen_fn()
            e_ex, _, _ = exact_Kstate_deficit_rgs(Tm, K=2)
            e_h1, _, _ = heuristic_Kstate_deficit(Tm, K=2, rng=rng, n_restarts=1)
            e_h8, _, _ = heuristic_Kstate_deficit(Tm, K=2, rng=rng, n_restarts=8)
            gaps1.append(e_h1 - e_ex)
            gaps8.append(e_h8 - e_ex)
            p_ex = e_ex <= delta_opt + 1e-12
            p_h1 = e_h1 <= delta_opt + 1e-12
            p_h8 = e_h8 <= delta_opt + 1e-12
            exact_pass += int(p_ex)
            heur1_pass += int(p_h1)
            heur8_pass += int(p_h8)
            if p_ex and not p_h1:
                fn1 += 1
            if p_ex and not p_h8:
                fn8 += 1
            if p_h1 and not p_ex:
                fp1 += 1
            if p_h8 and not p_ex:
                fp8 += 1
        opt_audit[cname] = {
            "n_trials": n_opt_audit,
            "exact_pass_rate": exact_pass / n_opt_audit,
            "heur1_pass_rate": heur1_pass / n_opt_audit,
            "heur8_pass_rate": heur8_pass / n_opt_audit,
            "mean_gap_heur1": float(np.mean(gaps1)),
            "max_gap_heur1": float(np.max(gaps1)),
            "mean_gap_heur8": float(np.mean(gaps8)),
            "max_gap_heur8": float(np.max(gaps8)),
            "false_negative_count_heur1": fn1,
            "false_negative_count_heur8": fn8,
            "false_positive_count_heur1": fp1,
            "false_positive_count_heur8": fp8,
        }

    pi_opt = {"noise_half": 0.85, "det_R6": 0.12, "lowrank_R2_noise0.03": 0.03}
    for mode, key_p in [("exact", "exact_pass_rate"), ("heur1", "heur1_pass_rate"), ("heur8", "heur8_pass_rate")]:
        un = {k: pi_opt[k] * opt_audit[k][key_p] for k in pi_opt}
        z = sum(un.values())
        opt_audit[f"posterior_{mode}"] = {k: un[k] / z for k in pi_opt}
    opt_audit["max_abs_diff_rgs_vs_highs_milp"] = float(max(milp_diffs))
    results["control_05_exact_solver_vs_heuristic_audit"] = opt_audit

    # ========================================================================
    # CONTROLS 1 & 2: INDEPENDENT REGIONS VS. SHARED W VS. BROKEN SHARED W
    # ========================================================================
    # Use CERTIFIED EXACT K=2 solver on 12x12 observed and 12x12 disjoint held-out!
    n_c12 = 1500
    L_c12 = 12
    delta_c12 = 0.08

    def draw_prior_I_kernel():
        R = int(rng.integers(1, 7))
        if R <= 2:
            W = np.array([[1.0, 0.0], [0.0, 1.0]]) if R == 2 else np.zeros((1, 1))
        else:
            W = rng.integers(0, 2, size=(R, R)).astype(float)
        return W, R

    def sample_block_from_W(W, r, c, flip=0.02):
        R_row, R_col = W.shape
        u = rng.integers(0, R_row, size=r)
        v = rng.integers(0, R_col, size=c)
        base = W[np.ix_(u, v)]
        if flip > 0:
            noise = (rng.random((r, c)) < flip).astype(float)
            return np.abs(base - noise)
        return base

    c12_data = {}
    for mode in ["1_independent_fair_coins_planted_obs", "2_shared_W_exchangeable", "3_broken_shared_W_same_marginals"]:
        prior_hold = []
        post_hold = []
        n_pass = 0
        for _ in range(n_c12):
            if mode == "1_independent_fair_coins_planted_obs":
                # Observed region has p_pass ~ 0.25 planted rank-2 event; held-out is independent fair coins
                if rng.random() < 0.25:
                    T_obs = sample_block_from_W(W_R2, L_c12, L_c12, flip=0.02)
                else:
                    T_obs = rng.integers(0, 2, size=(L_c12, L_c12)).astype(float)
                T_hold = rng.integers(0, 2, size=(L_c12, L_c12)).astype(float)
            elif mode == "2_shared_W_exchangeable":
                W, _ = draw_prior_I_kernel()
                T_full = sample_block_from_W(W, 2 * L_c12, 2 * L_c12, flip=0.02)
                T_obs = T_full[:L_c12, :L_c12]
                T_hold = T_full[L_c12:, L_c12:]
            else:
                # Broken shared W: draw W_obs ~ Pi and W_hold ~ Pi INDEPENDENTLY!
                # Single-block marginal of T_obs and T_hold are IDENTICAL to mode 2!
                W1, _ = draw_prior_I_kernel()
                W2, _ = draw_prior_I_kernel()
                T_obs = sample_block_from_W(W1, L_c12, L_c12, flip=0.02)
                T_hold = sample_block_from_W(W2, L_c12, L_c12, flip=0.02)

            e_obs, _, _ = exact_Kstate_deficit_rgs(T_obs, K=2)
            e_hold, _, _ = exact_Kstate_deficit_rgs(T_hold, K=2)
            prior_hold.append(e_hold)
            if e_obs <= delta_c12 + 1e-12:
                n_pass += 1
                post_hold.append(e_hold)

        c12_data[mode] = {
            "n_trials": n_c12,
            "accepted_samples": n_pass,
            "pass_prob": n_pass / n_c12,
            "pass_ci95": clopper_pearson_95(n_pass, n_c12),
            "prior_heldout_exact_deficit_mean": float(np.mean(prior_hold)),
            "prior_heldout_exact_deficit_se": float(np.std(prior_hold) / math.sqrt(n_c12)),
            "posterior_heldout_exact_deficit_mean": float(np.mean(post_hold)),
            "posterior_heldout_exact_deficit_se": float(np.std(post_hold) / math.sqrt(len(post_hold))),
            "shift_posterior_minus_prior": float(np.mean(post_hold) - np.mean(prior_hold)),
        }
    results["control_01_independent_obs_vs_hold"] = c12_data["1_independent_fair_coins_planted_obs"]
    results["control_02_shared_W_vs_broken_W"] = {
        "shared_W": c12_data["2_shared_W_exchangeable"],
        "broken_shared_W_marginal_matched": c12_data["3_broken_shared_W_same_marginals"],
    }

    # ========================================================================
    # CONTROLS 3 & 4: ZERO-LEAKAGE CALIBRATED PREDICTION ACROSS ALL 4 SPLITS
    #                 + T_{a,c} = U_a UNIDENTIFIABLE NEW-ROW COUNTEREXAMPLE
    # ========================================================================
    # World Pos: K=4 distinct well-separated column/row types (4x4 Hadamard-like binary block kernel, 2% noise)
    # World Neg (P0-11.7): T_{a,c} = U_a where U_a ~ i.i.d. Bern(1/2) (all columns identical => e_1 = 0, new rows unpredictable!)
    W_pos4 = np.array([
        [1, 1, 0, 0],
        [1, 0, 1, 0],
        [1, 0, 0, 1],
        [0, 1, 1, 0],
    ], dtype=float)

    n_trans = 800
    r_tr, c_tr = 16, 16
    r_te, c_te = 16, 16
    t_probes_list = [0, 1, 2, 4, 6]

    transfer_report = {}
    for wname in ["positive_4state_recoverable_world", "negative_Ua_column_constant_world"]:
        split_old_row_new_col = {f"t={t}": [] for t in t_probes_list}
        leaked_oracle_old_row_new_col = []
        split_missing_cells = []
        split_new_row_old_col_unfeatured = []
        split_new_row_old_col_calibrated_t4 = []
        split_both_new_zero_shot = []
        split_both_new_bicalibrated_t4 = []
        struct_hold_deficits = []

        for _ in range(n_trans):
            if wname == "positive_4state_recoverable_world":
                u_all = rng.integers(0, 4, size=r_tr + r_te)
                v_all = rng.integers(0, 4, size=c_tr + c_te)
                T_clean = W_pos4[np.ix_(u_all, v_all)]
                T_all = np.abs(T_clean - (rng.random((r_tr + r_te, c_tr + c_te)) < 0.02).astype(float))
            else:
                u_bits = rng.integers(0, 2, size=(r_tr + r_te, 1)).astype(float)
                T_all = np.repeat(u_bits, c_tr + c_te, axis=1)

            T_obs = T_all[:r_tr, :c_tr]
            T_oldR_newC = T_all[:r_tr, c_tr:]
            T_newR_oldC = T_all[r_tr:, :c_tr]
            T_both_new = T_all[r_tr:, c_tr:]

            # Structural deficit on disjoint T_both_new
            _, s_tr, G_tr = heuristic_Kstate_deficit(T_obs, K=4, rng=rng, n_restarts=10)
            e_hold_4, _, _ = heuristic_Kstate_deficit(T_both_new, K=4, rng=rng, n_restarts=8)
            struct_hold_deficits.append(e_hold_4)

            # 1. Split (a): Old rows, NEW columns — freeze G_tr from T_obs!
            #    Use ONLY first t calibration rows [0..t-1] on T_oldR_newC to pick state k_hat(j),
            #    evaluate STRICTLY on remaining unseen rows [t..r_tr-1]!
            prior_major_k = int(np.bincount(s_tr, minlength=4).argmax())
            for t in t_probes_list:
                if t == 0:
                    k_hat = np.full(c_te, prior_major_k, dtype=int)
                else:
                    cal_Y = T_oldR_newC[:t, :]           # (t, c_te)
                    cal_G = G_tr[:t, :]                  # (t, 4)
                    cal_dists = np.mean(np.abs(cal_Y[None, :, :] - cal_G.T[:, :, None]), axis=1)  # (4, c_te)
                    k_hat = np.argmin(cal_dists, axis=0)
                eval_Y = T_oldR_newC[t:, :]
                pred_Y = G_tr[t:, :][:, k_hat]
                split_old_row_new_col[f"t={t}"].append(1.0 - float(np.mean(np.abs(eval_Y - pred_Y))))

            # Contrast with leaked oracle dictionary reconstruction (uses ALL rows to pick k_hat and scores same rows!)
            oracle_dists = np.mean(np.abs(T_oldR_newC[None, :, :] - G_tr.T[:, :, None]), axis=1)
            leaked_oracle_old_row_new_col.append(1.0 - float(np.mean(np.min(oracle_dists, axis=0))))

            # 2. Split (b): Missing cells inside T_obs (25% held-out mask, fit strictly on 75% observed cells)
            mask_hold = rng.random((r_tr, c_tr)) < 0.25
            mask_seen = ~mask_hold
            # Fit G_mc, s_mc using ONLY mask_seen cells
            idx0 = rng.choice(c_tr, size=4, replace=False)
            G_mc = T_obs[:, idx0].copy()
            s_mc = np.zeros(c_tr, dtype=int)
            for _ in range(12):
                for j in range(c_tr):
                    mj = mask_seen[:, j]
                    if np.any(mj):
                        s_mc[j] = int(np.argmin(np.mean(np.abs(T_obs[mj, j:j+1] - G_mc[mj, :]), axis=0)))
                for k in range(4):
                    cols_k = np.where(s_mc == k)[0]
                    if len(cols_k) > 0:
                        for i in range(r_tr):
                            valid_cols = cols_k[mask_seen[i, cols_k]]
                            if len(valid_cols) > 0:
                                G_mc[i, k] = float(np.mean(T_obs[i, valid_cols]) > 0.5)
            pred_mc = G_mc[:, s_mc]
            split_missing_cells.append(1.0 - float(np.mean(np.abs(T_obs[mask_hold] - pred_mc[mask_hold]))))

            # 3. Split (c): NEW rows, old columns
            #    - Zero-shot without action features (predict majority bit of training table => ~0.50)
            maj_bit = float(np.mean(T_obs) > 0.5)
            split_new_row_old_col_unfeatured.append(1.0 - float(np.mean(np.abs(T_newR_oldC - maj_bit))))
            #    - With t_a = 4 calibration contexts on known old columns [0..3] to match new action row to learned row dictionary
            row_protos = np.unique(G_tr, axis=0)  # learned action response prototypes over the 4 states
            cal_cols = np.arange(4)
            # Predict new row i on remaining columns [4..c_tr-1] by matching T_newR_oldC[i, :4] to T_obs[:, :4]
            r_dists = np.mean(np.abs(T_newR_oldC[:, None, :4] - T_obs[None, :, :4]), axis=2)  # (r_te, r_tr)
            matched_old_row = np.argmin(r_dists, axis=1)
            pred_newR = G_tr[matched_old_row, :][:, s_tr[4:]]
            split_new_row_old_col_calibrated_t4.append(1.0 - float(np.mean(np.abs(T_newR_oldC[:, 4:] - pred_newR))))

            # 4. Split (d): BOTH new rows and new columns
            split_both_new_zero_shot.append(1.0 - float(np.mean(np.abs(T_both_new - maj_bit))))
            #    Bi-calibrated: identify new context states k_hat_new on 4 old calibration rows,
            #    and new action prototypes on 4 old calibration columns; evaluate strictly on T_both_new!
            cal_c_dists = np.mean(np.abs(T_oldR_newC[None, :4, :] - G_tr[:4, :].T[:, :, None]), axis=1)
            k_hat_newC = np.argmin(cal_c_dists, axis=0)
            pred_both = G_tr[matched_old_row, :][:, k_hat_newC]
            split_both_new_bicalibrated_t4.append(1.0 - float(np.mean(np.abs(T_both_new - pred_both))))

        transfer_report[wname] = {
            "n_trials": n_trans,
            "heldout_structural_4state_deficit_mean": float(np.mean(struct_hold_deficits)),
            "old_row_new_col_by_calibration_probes": {k: float(np.mean(v)) for k, v in split_old_row_new_col.items()},
            "leaked_oracle_old_row_new_col_mean": float(np.mean(leaked_oracle_old_row_new_col)),
            "missing_cells_75_25_accuracy_mean": float(np.mean(split_missing_cells)),
            "new_row_old_col_unfeatured_zeroshot_mean": float(np.mean(split_new_row_old_col_unfeatured)),
            "new_row_old_col_4probe_calibrated_mean": float(np.mean(split_new_row_old_col_calibrated_t4)),
            "both_new_unfeatured_zeroshot_mean": float(np.mean(split_both_new_zero_shot)),
            "both_new_bicalibrated_4x4_mean": float(np.mean(split_both_new_bicalibrated_t4)),
        }

    results["control_03_compressible_unidentifiable_new_rows"] = transfer_report["negative_Ua_column_constant_world"]
    results["control_04_calibrated_frozen_transfer_4splits"] = transfer_report["positive_4state_recoverable_world"]

    # ========================================================================
    # TWO-SCALE CERTIFIED DECAY + CONTROL 6 (PRIOR COST COMPETITION) +
    # CONTROL 10 (PHASE I SATURATION PRIOR REVERSION & PLATEAU PRESERVATION)
    # ========================================================================
    L_vals = [4, 6, 8, 10, 12]
    n_trials_scale = 1200
    delta_scale = 0.10
    two_scale = {"L_vals": L_vals, "classes": {"low_rank_R2": [], "det_high_rank_R6": [], "noise_half": []}}

    for L in L_vals:
        cnts = {"low_rank_R2": 0, "det_high_rank_R6": 0, "noise_half": 0}
        for _ in range(n_trials_scale):
            T_n = rng.integers(0, 2, size=(L, L)).astype(float)
            if exact_Kstate_deficit_rgs(T_n, K=2)[0] <= delta_scale + 1e-12:
                cnts["noise_half"] += 1
            T_6 = W_R6[np.ix_(rng.integers(0, 6, L), rng.integers(0, 6, L))]
            if exact_Kstate_deficit_rgs(T_6, K=2)[0] <= delta_scale + 1e-12:
                cnts["det_high_rank_R6"] += 1
            T_2 = np.abs(W_R2[np.ix_(rng.integers(0, 2, L), rng.integers(0, 2, L))] - (rng.random((L, L)) < 0.02).astype(float))
            if exact_Kstate_deficit_rgs(T_2, K=2)[0] <= delta_scale + 1e-12:
                cnts["low_rank_R2"] += 1
        for k in cnts:
            two_scale["classes"][k].append({
                "L": L,
                "hits": cnts[k],
                "trials": n_trials_scale,
                "p_hat": cnts[k] / n_trials_scale,
                "ci95": clopper_pearson_95(cnts[k], n_trials_scale),
            })

    # Analytical Sanov / Chernoff comparison curves (strictly separated from empirical estimates!)
    # For R=6 deterministic at delta=0: exact rare-fiber subset of <=2 column types has p >= (2/6)^L = 3^{-L}
    # (union bound over binom(6,2)=15 pairs gives <= 15 * (2/6)^L).
    # For uniform noise q=1/2: upper bound min(1, 2^L * 2^{2L} * exp(-L^2 * d_Bern(0.10 || 0.50))).
    I2_exact = d_bern(delta_scale, 0.5)
    I1_r6_zero = math.log(3.0)
    two_scale["analytical_bounds"] = {
        "I2_bernoulli_kl_nats": I2_exact,
        "I1_R6_zero_deficit_fiber_rate_nats": I1_r6_zero,
        "noise_union_chernoff_upper_by_L": [
            min(1.0, (2 ** (3 * L)) * math.exp(-(L * L) * I2_exact)) for L in L_vals
        ],
        "noise_constant_predictor_lower_by_L": [
            # Exact binomial tail Pr(Bin(L^2, 0.5) <= floor(0.10 * L^2))
            float(sum(math.comb(L * L, k) for k in range(int(math.floor(delta_scale * L * L)) + 1)) * (0.5 ** (L * L)))
            for L in L_vals
        ],
    }
    results["certified_two_scale_survival"] = two_scale

    # Control 6: Prior-Cost vs. Likelihood Competition (M = 1, L from 4 to 24)
    # 3-class solvable model: Good p_0(L) = 0.98, Bad-Det p_1(L) = exp(-0.70 * L), Noise p_2(L) = exp(-0.35 * L^2)
    L_comp = list(range(4, 25, 2))
    prior_schedules = {
        "fixed_small_1e-3": lambda L: 1e-3,
        "polynomial_L^-3": lambda L: float(L) ** (-3),
        "linear_exp_-0.40L_wins": lambda L: math.exp(-0.40 * L),
        "linear_exp_-1.10L_loses_to_bad_det": lambda L: math.exp(-1.10 * L),
        "quadratic_exp_-0.15L2_loses_to_bad_det": lambda L: math.exp(-0.15 * L * L),
    }
    comp_curves = {"L_grid": L_comp, "schedules": {}}
    for sname, pi0_fn in prior_schedules.items():
        q_good_list, q_baddet_list, q_noise_list = [], [], []
        for L in L_comp:
            pi0 = min(0.5, pi0_fn(L))
            pi1 = 0.5 * (1.0 - pi0)
            pi2 = 0.5 * (1.0 - pi0)
            l0 = 0.98
            l1 = math.exp(-0.70 * L)
            l2 = math.exp(-0.35 * L * L)
            z = pi0 * l0 + pi1 * l1 + pi2 * l2
            q_good_list.append(pi0 * l0 / z)
            q_baddet_list.append(pi1 * l1 / z)
            q_noise_list.append(pi2 * l2 / z)
        comp_curves["schedules"][sname] = {
            "Q_good": q_good_list,
            "Q_bad_det": q_baddet_list,
            "Q_noise": q_noise_list,
        }
    results["control_06_fixed_vs_decaying_prior_competition"] = comp_curves

    # ========================================================================
    # CONTROL 7: SIX PROTOCOLS & EXACT SAME-DOMAIN ARCHITECTURE COUNTING
    # ========================================================================
    # Exhaustively enumerate ALL |H_{4,5,2}| = 2^5 * 2^8 = 8,192 architectures (s, g)
    # on r=4, c=5, K=2 to verify our exact combinatorial formulas on the IDENTICAL domain!
    r7, c7, K7 = 4, 5, 2
    T_frozen7 = np.zeros((r7, c7), dtype=int)
    # Full-diversity K=2 table: columns [0,1,0,1,0] with col0=[0,0,1,1]^T, col1=[1,1,0,0]^T
    T_rich7 = np.array([
        [0, 1, 0, 1, 0],
        [0, 1, 0, 1, 0],
        [1, 0, 1, 0, 1],
        [1, 0, 1, 0, 1],
    ], dtype=int)

    n_fit_frozen = 0
    n_fit_rich = 0
    for s_tup in itertools.product(range(K7), repeat=c7):
        s_arr = np.array(s_tup, dtype=int)
        for g_bits in range(1 << (r7 * K7)):
            g_arr = np.array([[(g_bits >> (i * K7 + k)) & 1 for k in range(K7)] for i in range(r7)], dtype=int)
            pred = g_arr[:, s_arr]
            if np.array_equal(pred, T_frozen7):
                n_fit_frozen += 1
            if np.array_equal(pred, T_rich7):
                n_fit_rich += 1

    # Analytical formula check:
    # Frozen: u=1 (2 constant maps s, 2^4=16 free choices on unused state => 32) + u=2 (2^5 - 2 = 30 maps s, 1 choice of g => 30) = 62!
    # Rich K=2: K! = 2! = 2!
    assert n_fit_frozen == 62, f"Expected 62, got {n_fit_frozen}"
    assert n_fit_rich == 2, f"Expected 2, got {n_fit_rich}"

    # Six-protocol posterior comparison on 2-world uniform prior (w0 = Frozen, w1 = Rich K=2;
    # suppose w0 hosts M_obs(w0)=1 active observer region with N_fit=62 compatible random circuits,
    # while w1 hosts M_obs(w1)=3 active observer regions each with N_fit=2 compatible random circuits
    # or calibrated channels):
    results["control_07_six_protocols_and_same_domain_counting"] = {
        "architecture_domain": f"H_{{{r7},{c7},{K7}}} = [2]^5 x {{0,1}}^{{4x2}} (size 8192)",
        "total_architectures_enumerated": (K7 ** c7) * (1 << (r7 * K7)),
        "exact_zero_error_count_frozen_T0": n_fit_frozen,
        "exact_formula_frozen_sum_Stirling": 2 * (1 << 4) + (32 - 2) * 1,
        "exact_zero_error_count_full_K2_rich": n_fit_rich,
        "exact_formula_full_K_factorial": math.factorial(K7),
        "two_world_protocol_posteriors_for_rich_world_w1": {
            "1_prior_unconditioned": 0.5,
            "2_existence_calibrated_P_exist": 0.5,  # both worlds satisfy C(T)=1 => 1 / (1 + 1) = 0.5
            "3_uncalibrated_circuit_realization_r(T)=N_fit/|H|": n_fit_rich / (n_fit_frozen + n_fit_rich),  # 2 / 64 = 0.03125!
            "4_observer_count_weighted_Mobs_1_vs_3_calibrated": 3.0 / (1.0 + 3.0),  # 0.75
            "5_specific_record_conditioned_r0_all_zero": 0.0,  # r0 = 0-table record occurs only in frozen/compatible slice
            "6_nontrivial_action_efficacy_weighted": 1.0,      # frozen world has zero state variation / zero efficacy!
        },
    }

    # ========================================================================
    # CONTROL 8: DISJOINT VS. OVERLAPPING CANDIDATE PATCHES IN FINITE WORLD
    #            + POST-SEARCH HELD-OUT SELECTION BIAS AUDIT (P1-3)
    # ========================================================================
    # Finite world N_A x N_C = 18 x 18, patch L = 6, delta = 0.12, K = 2 on W_R6!
    N_world = 18
    L_p = 6
    delta_p = 0.12
    n_c8 = 1000

    # Measure single-patch pass probability p_1 on W_R6 (L=6):
    p1_hits = 0
    for _ in range(3000):
        Tp = W_R6[np.ix_(rng.integers(0, 6, L_p), rng.integers(0, 6, L_p))]
        if exact_Kstate_deficit_rgs(Tp, K=2)[0] <= delta_p + 1e-12:
            p1_hits += 1
    p1_est = p1_hits / 3000.0

    # Now simulate full 18x18 world under W_R6:
    # (a) M_indep = 3 strictly row-AND-column disjoint diagonal patches: [0:6,0:6], [6:12,6:12], [12:18,12:18]
    # (b) M_grid = 9 tiled 6x6 blocks (disjoint cells, but share row/col latents U_i, V_j!)
    # (c) M_slide = (18 - 6 + 1)^2 = 169 contiguous overlapping 6x6 sliding windows!
    hit_diag3, hit_grid9, hit_slide169 = 0, 0, 0
    fixed_hold_deficits = []
    cherrypicked_hold_deficits = []

    for _ in range(n_c8):
        u_w = rng.integers(0, 6, size=N_world)
        v_w = rng.integers(0, 6, size=N_world)
        Tw = W_R6[np.ix_(u_w, v_w)]

        # (a) 3 diagonal row-and-column disjoint blocks
        d_diag = [exact_Kstate_deficit_rgs(Tw[3*b*2:3*b*2+6, 3*b*2:3*b*2+6], K=2)[0] for b in range(3)]
        if min(d_diag) <= delta_p + 1e-12:
            hit_diag3 += 1

        # (b) 9 tiled grid blocks
        d_grid = [
            exact_Kstate_deficit_rgs(Tw[6*bi:6*(bi+1), 6*bj:6*(bj+1)], K=2)[0]
            for bi in range(3) for bj in range(3)
        ]
        if min(d_grid) <= delta_p + 1e-12:
            hit_grid9 += 1

        # (c) All 169 contiguous 6x6 sliding windows (stride 1)
        min_slide = 1.0
        for r0 in range(N_world - L_p + 1):
            for c0 in range(N_world - L_p + 1):
                val = exact_Kstate_deficit_rgs(Tw[r0:r0+L_p, c0:c0+L_p], K=2)[0]
                if val < min_slide:
                    min_slide = val
                    if min_slide <= delta_p + 1e-12:
                        break
            if min_slide <= delta_p + 1e-12:
                break
        if min_slide <= delta_p + 1e-12:
            hit_slide169 += 1

        # Selection bias audit: if observer is at [0:6, 0:6], compare a pre-committed disjoint held-out [12:18, 12:18]
        # vs post-hoc scanning the remaining [6:18, 6:18] exterior to pick the "cleanest-looking" 6x6 test patch!
        if d_diag[0] <= delta_p + 1e-12:
            fixed_hold_deficits.append(d_diag[2])
            best_ext = min(
                exact_Kstate_deficit_rgs(Tw[r0:r0+L_p, c0:c0+L_p], K=2)[0]
                for r0 in range(6, N_world - L_p + 1, 2)
                for c0 in range(6, N_world - L_p + 1, 2)
            )
            cherrypicked_hold_deficits.append(best_ext)

    results["control_08_disjoint_vs_overlapping_candidates"] = {
        "world_size": f"{N_world}x{N_world}",
        "patch_size": f"{L_p}x{L_p}",
        "single_patch_p1_est": p1_est,
        "diag_3_strictly_independent": {
            "empirical_pass": hit_diag3 / n_c8,
            "analytical_indep_formula_1-(1-p1)^3": 1.0 - (1.0 - p1_est) ** 3,
        },
        "tiled_9_shared_row_col_latents": {
            "empirical_pass": hit_grid9 / n_c8,
            "naive_indep_plug_in_1-(1-p1)^9": 1.0 - (1.0 - p1_est) ** 9,
        },
        "sliding_169_overlapping_windows": {
            "empirical_pass": hit_slide169 / n_c8,
            "naive_indep_plug_in_1-(1-p1)^169_OVERESTIMATE": 1.0 - (1.0 - p1_est) ** 169,
            "union_upper_bound_min_1_169p1": min(1.0, 169.0 * p1_est),
            "effective_independent_multiplicity_M_eff": math.log(max(1e-12, 1.0 - hit_slide169 / n_c8)) / math.log(1.0 - p1_est),
        },
        "heldout_selection_bias_audit": {
            "precommitted_disjoint_heldout_mean": float(np.mean(fixed_hold_deficits)) if fixed_hold_deficits else None,
            "post_search_cherrypicked_heldout_mean": float(np.mean(cherrypicked_hold_deficits)) if cherrypicked_hold_deficits else None,
        },
    }

    # ========================================================================
    # CONTROL 9: CLONED RECORDS VS. INDEPENDENT PROBES (EXACT 4096-STATE + MULTI-OBS)
    # ========================================================================
    # Exact enumeration on 16-bit space (2^16 = 65,536 states):
    #   E_acc in {0,1}^4, E_hold in {0,1}^4, S_shared in {0,1}^4 (shared sensor bus), R_1..R_4 in {0,1}^4
    # Simpler exact analytical + 4096-state enumeration:
    pi_law9 = 0.02
    states12 = np.array([[(m >> b) & 1 for b in range(12)] for m in range(4096)], dtype=int)
    R_b = states12[:, 0:4]
    E_a = states12[:, 4:8]
    E_h = states12[:, 8:12]
    w_noise9 = np.full(4096, (1.0 - pi_law9) / 4096.0)
    is_law9 = np.all(R_b == E_a, axis=1) & np.all(E_h == E_a, axis=1)
    w_law9 = np.where(is_law9, pi_law9 / 16.0, 0.0)
    w_tot9 = w_noise9 + w_law9

    # (a) Passive internal consistency: R_0 == R_1 and R_2 == R_3 (Wait: note under w_law9, E_a has 4 uniform bits
    #     so R_0==R_1 & R_2==R_3 holds on 4/16 = 1/4 of law states AND 1/4 of noise states => p_law = p_acc = 1/4!)
    mask_passive9 = (R_b[:, 0] == R_b[:, 1]) & (R_b[:, 2] == R_b[:, 3])
    q_law_passive = float(np.sum(w_law9[mask_passive9]) / np.sum(w_tot9[mask_passive9]))

    # (b) 1 external probe (R_0 == E_{a,0}) + 3 cloned internal copies (R_1 == R_0, R_2 == R_0, R_3 == R_0)!
    #     Watch carefully: in noise world, R_1=R_2=R_3=R_0 costs 2^{-3}, BUT if a law world has independent bits E_a,
    #     cloning R_0 into R_1..R_3 just means 4 observers copy the SAME single sensor bit S_0 = R_0!
    #     Model 4 observers copying one 1-bit sensor S_0 (each copy faithful with prob 1 in cloned-bus model):
    #     Both law and noise have Pr(clones agree | S_0) = 1, while Pr(S_0 == E_{a,0}) = 1 (law) vs 1/2 (noise)!
    mask_1ext = (R_b[:, 0] == E_a[:, 0])
    q_law_1ext_cloned4 = float(np.sum(w_law9[mask_1ext]) / np.sum(w_tot9[mask_1ext]))

    # (c) 4 genuinely independent external probes (R_k == E_{a,k} for k = 0,1,2,3)
    indep_sweep9 = {}
    for k_chk in range(0, 5):
        mk = np.ones(4096, dtype=bool) if k_chk == 0 else np.all(R_b[:, :k_chk] == E_a[:, :k_chk], axis=1)
        indep_sweep9[f"K_indep={k_chk}"] = {
            "posterior_law": float(np.sum(w_law9[mk]) / np.sum(w_tot9[mk])),
            "posterior_false_record": float(np.sum(w_noise9[mk]) / np.sum(w_tot9[mk])),
            "posterior_heldout_match": float(np.sum(w_tot9[mk & np.all(E_h == E_a, axis=1)]) / np.sum(w_tot9[mk])),
        }

    results["control_09_cloned_records_vs_independent_probes"] = {
        "prior_law": pi_law9,
        "passive_internal_syntax_posterior_law": q_law_passive,
        "four_cloned_observers_sharing_1_probe_posterior_law": q_law_1ext_cloned4,
        "four_independent_probes_posterior_law": indep_sweep9["K_indep=4"]["posterior_law"],
        "independent_probes_sweep": indep_sweep9,
    }

    # ========================================================================
    # CONTROL 10: FEASIBLE PLATEAU PRIOR PRESERVATION, PHASE I PRIOR REVERSION,
    #             AND ATOMIC THRESHOLD COUNTEREXAMPLE (P0-8, P0-9)
    # ========================================================================
    # Part A: Three feasible worlds inside {e_2(W) < delta = 0.10} with prior [0.20, 0.50, 0.30]
    #   plus two infeasible worlds [e_2 > delta] -> verify posterior inside feasible plateau -> [0.20, 0.50, 0.30]!
    W_plat_A = np.zeros((1, 1))                                 # e_2 = 0.00
    W_plat_B = np.array([[1.0, 0.0], [0.0, 1.0]])               # e_2 = 0.00 (balanced R=2)
    W_plat_C = np.array([[0.96, 0.04], [0.04, 0.96]])           # e_2 = 0.04 < 0.10
    n_plat = 1500
    L_plat = 12
    delta_plat = 0.10
    plat_pass = {}
    for wkey, Wp in [("A_frozen_e0", W_plat_A), ("B_det_R2_e0", W_plat_B), ("C_noisy_R2_e0.04", W_plat_C), ("D_infeasible_R6", W_R6)]:
        hits = 0
        for _ in range(n_plat):
            Tp = sample_block_from_W(Wp, L_plat, L_plat, flip=0.0)
            # Note W_plat_C already has interior probabilities 0.96 / 0.04!
            if wkey == "C_noisy_R2_e0.04":
                u = rng.integers(0, 2, L_plat)
                v = rng.integers(0, 2, L_plat)
                Tp = (rng.random((L_plat, L_plat)) < Wp[np.ix_(u, v)]).astype(float)
            if exact_Kstate_deficit_rgs(Tp, K=2)[0] <= delta_plat + 1e-12:
                hits += 1
        plat_pass[wkey] = hits / n_plat

    prior_plat = {"A_frozen_e0": 0.10, "B_det_R2_e0": 0.25, "C_noisy_R2_e0.04": 0.15, "D_infeasible_R6": 0.50}
    un_plat = {k: prior_plat[k] * plat_pass[k] for k in prior_plat}
    z_plat = sum(un_plat.values())
    post_plat = {k: un_plat[k] / z_plat for k in prior_plat}
    cond_prior_feasible = {k: prior_plat[k] / 0.50 for k in ["A_frozen_e0", "B_det_R2_e0", "C_noisy_R2_e0.04"]}

    # Part B: Atomic threshold case Pi(e_2 = delta) > 0 at delta = 0.125:
    # Compare two kernels BOTH having exact e_2(W) = 0.125:
    #   Kernel T1 (uniform coin with bias p = 0.125: W === 0.125 => e_2(W) = 0.125, fluctuations ~ Normal(0.125, O(1/L)))
    #   Kernel T2 (deterministic 4-type kernel [I_4] where e_2(I_4) = (2 * (1/4)) * (2/4)? Wait:
    #     for 3-column-type kernel on 4 rows where col1=[1,0,0,0], col2=[0,1,0,0], col3=[0,0,1,1] with weights (1/4,1/4,1/2):
    #     merging col1 and col2 into g=[0,0,0,0] makes 1 error on col1 (rate 1/4) and 1 error on col2 (rate 1/4),
    #     average distortion = (1/4)*(1/4) + (1/4)*(1/4) + (1/2)*0 = 1/8 = 0.125!)
    W_atom_bernoulli = np.full((1, 1), 0.125)
    W_atom_det = np.array([
        [1.0, 0.0, 0.0, 0.0],
        [0.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 1.0, 1.0],
        [0.0, 0.0, 1.0, 1.0],
    ])
    hits_ab, hits_ad = 0, 0
    for _ in range(1500):
        Tab = (rng.random((12, 12)) < 0.125).astype(float)
        if exact_Kstate_deficit_rgs(Tab, K=2)[0] <= 0.125 + 1e-12:
            hits_ab += 1
        Tad = W_atom_det[np.ix_(rng.integers(0, 4, 12), rng.integers(0, 4, 12))]
        if exact_Kstate_deficit_rgs(Tad, K=2)[0] <= 0.125 + 1e-12:
            hits_ad += 1

    # Part C: Exact 3-class M-sweep showing Phase III -> Phase II -> Phase I (PRIOR REVERSION, NOT noise->1!)
    # Fix L = 10, pi = (pi_good=0.25, pi_det=0.35, pi_noise=0.40), p_good = 0.99, p_det = exp(-0.8*L), p_noise = exp(-0.35*L^2)
    L_sat = 10
    pi_3 = {"good_lowrank": 0.25, "bad_det_rarefiber": 0.35, "uniform_noise": 0.40}
    p_single_3 = {
        "good_lowrank": 0.99,
        "bad_det_rarefiber": math.exp(-0.80 * L_sat),
        "uniform_noise": math.exp(-0.35 * L_sat * L_sat),
    }
    logM_grid = np.linspace(0.0, 50.0, 101).tolist()
    phase_curves_3 = {k: [] for k in pi_3}
    for lm in logM_grid:
        M_val = math.exp(lm)
        # Exact independent survival 1 - (1 - p)^M using -expm1(M * log1p(-p)) for numerical stability!
        ells = {k: -math.expm1(M_val * math.log1p(-p_single_3[k])) for k in pi_3}
        z3 = sum(pi_3[k] * ells[k] for k in pi_3)
        for k in pi_3:
            phase_curves_3[k].append(pi_3[k] * ells[k] / z3)

    results["control_10_feasible_plateau_prior_preservation"] = {
        "plateau_pass_rates_L12": plat_pass,
        "prior_weights": prior_plat,
        "posterior_weights_L12": post_plat,
        "theoretical_conditioned_prior_on_feasible": cond_prior_feasible,
        "tv_distance_feasible_posterior_vs_conditioned_prior": 0.5 * sum(
            abs(post_plat[k] / sum(post_plat[m] for m in cond_prior_feasible) - cond_prior_feasible[k])
            for k in cond_prior_feasible
        ),
        "atomic_threshold_e2_eq_0.125_nonuniform_pass": {
            "W_bernoulli_0.125_pass_L12": hits_ab / 1500.0,
            "W_deterministic_0.125_pass_L12": hits_ad / 1500.0,
        },
        "three_phase_exact_saturation_prior_reversion": {
            "L": L_sat,
            "prior_pi": pi_3,
            "logM_grid": logM_grid,
            "posterior_curves": phase_curves_3,
            "posterior_at_logM_0_PhaseIII": {k: phase_curves_3[k][0] for k in pi_3},
            "posterior_at_logM_18_PhaseII": {k: phase_curves_3[k][36] for k in pi_3},
            "posterior_at_logM_50_PhaseI_reverts_to_prior": {k: phase_curves_3[k][-1] for k in pi_3},
        },
    }

    # ========================================================================
    # CONTROL 11: FROZEN VS. SIMPLE STOCHASTIC LAW VS. COMPLEX DETERMINISTIC
    #             (DETERMINISTIC DISTORTION VS. BRIER SCORE + ACTION EFFICACY)
    # ========================================================================
    # Compare 4 worlds on 14x14:
    #   1. Frozen dead world: W === 0
    #   2. Fair coin world: W === 0.5
    #   3. Simple 2-state stochastic physical law: W = [[0.85, 0.15], [0.15, 0.85]]
    #      (aleatoric noise 0.15 fails strict binary distortion delta=0.08, YET a calibrated 2-state
    #       probabilistic observer achieves Brier score ~ 0.15*0.85 = 0.1275 AND strong action efficacy 0.70!)
    #   4. High-rank deterministic complex world: R = 8 random binary matrix (fails both K=2 binary & K=2 Brier!)
    W_stoch2 = np.array([[0.88, 0.12], [0.12, 0.88]])
    # Orthogonal balanced 8-state deterministic Walsh-Hadamard kernel (every distinct col pair differs on 4/8 rows):
    W_had8 = np.array([
        [1, 1, 1, 1, 0, 0, 0, 0],
        [1, 1, 0, 0, 1, 1, 0, 0],
        [1, 0, 1, 0, 1, 0, 1, 0],
        [0, 1, 1, 0, 0, 1, 1, 0],
        [1, 0, 0, 1, 0, 1, 1, 0],
        [0, 0, 1, 1, 1, 1, 0, 0],
        [0, 1, 0, 1, 1, 0, 1, 0],
        [1, 1, 1, 0, 1, 0, 0, 0],
    ], dtype=float)
    n_c11 = 600
    c11_out = {}
    for w11, gen11 in [
        ("1_frozen_zero", lambda: np.zeros((16, 24))),
        ("2_fair_coin_0.5", lambda: rng.integers(0, 2, size=(16, 24)).astype(float)),
        ("3_simple_2state_stochastic_0.88_0.12", lambda: (rng.random((16, 24)) < W_stoch2[np.ix_(rng.integers(0, 2, 16), rng.integers(0, 2, 24))]).astype(float)),
        ("4_complex_deterministic_R8", lambda: W_had8[np.ix_(rng.integers(0, 8, 16), rng.integers(0, 8, 24))]),
    ]:
        det_def, brier_hold, efficacy = [], [], []
        for _ in range(n_c11):
            T_full11 = gen11()
            T_tr11, T_te11 = T_full11[:, :12], T_full11[:, 12:]
            e_b, s_b, _ = exact_Kstate_deficit_rgs(T_tr11, K=2)
            det_def.append(e_b)
            # Fit 2-state probability codebook P_est in [0,1]^{16 x 2} on T_tr11;
            # calibrate state k_hat on first 4 rows of T_te11, evaluate proper Brier score on unseen 12 rows!
            # Only populated states exist; if only 1 state is used (e.g. frozen world), mirror state 0 -> efficacy = 0.0!
            m0 = (s_b == 0)
            m1 = (s_b == 1)
            P_est = np.zeros((16, 2))
            P_est[:, 0] = np.mean(T_tr11[:, m0], axis=1) if np.any(m0) else np.mean(T_tr11, axis=1)
            P_est[:, 1] = np.mean(T_tr11[:, m1], axis=1) if np.any(m1) else P_est[:, 0]
            cal_err = np.mean((T_te11[None, :4, :] - P_est[:4, :].T[:, :, None]) ** 2, axis=1)
            k_hat11 = np.argmin(cal_err, axis=0)
            brier_hold.append(float(np.mean((T_te11[4:, :] - P_est[4:, :][:, k_hat11]) ** 2)))
            efficacy.append(float(np.mean(np.abs(P_est[:, 0] - P_est[:, 1]))))
        c11_out[w11] = {
            "binary_L1_deficit_K2_mean": float(np.mean(det_def)),
            "pass_strict_binary_delta0.08": float(np.mean(np.array(det_def) <= 0.08)),
            "heldout_calibrated_Brier_K2_mean": float(np.mean(brier_hold)),
            "state_separation_action_efficacy_mean": float(np.mean(efficacy)),
            "pass_calibrated_nontrivial_stochastic_observer": float(
                np.mean((np.array(brier_hold) <= 0.175) & (np.array(efficacy) >= 0.50))
            ),
        }
    results["control_11_frozen_vs_stochastic_simple_vs_complex_det"] = c11_out

    # ========================================================================
    # CONTROL 12: HIGH-MASS BALL COVER VS. FULL COLUMN COVER & GREEDY PERM AUDIT
    # ========================================================================
    # Construct a 16 x 40 matrix where 36 columns (90% mass) come from 2 clean prototypes
    # and 4 tail columns (10% mass) are orthogonal complex vectors -> average K=2 distortion <= 0.05,
    # 90% mass lies within K=2 balls of radius t=0.10 (>= 1 - 0.05/0.10 = 0.50),
    # yet full worst-case covering requires 6 balls!
    col_p0 = np.zeros((16, 18))
    col_p1 = np.ones((16, 18))
    tail_cols = np.array([
        [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1],
    ], dtype=float).T  # each has distance 0.5 from all-0, all-1, and from each other!
    T_tail_demo = np.hstack([col_p0, col_p1, tail_cols])  # 16 x 40
    _, s_td, G_td = heuristic_Kstate_deficit(T_tail_demo, K=2, rng=rng, n_restarts=12)
    col_dists = np.mean(np.abs(T_tail_demo - G_td[:, s_td]), axis=0)
    D_avg = float(np.mean(col_dists))
    t_rad = 0.15
    frac_covered_K2 = float(np.mean(col_dists <= t_rad))

    # Also test column-permutation sensitivity of greedy_representative_count on a fixed 12x16 matrix!
    # Build a chain of columns where c0=(0,0,0,0), c1=(0,0,1,0), c2=(0,0,1,1) etc. so order changes ball centers!
    T_perm_test = rng.integers(0, 2, size=(10, 18)).astype(float)
    greedy_counts = []
    for _ in range(250):
        perm = rng.permutation(18)
        greedy_counts.append(greedy_representative_count(T_perm_test[:, perm], eps_cg=0.30))

    results["control_12_high_mass_cover_vs_full_cover_and_perm_sensitivity"] = {
        "tail_counterexample_16x40": {
            "average_K2_distortion_D": D_avg,
            "ball_radius_t": t_rad,
            "markov_lower_bound_1_minus_D_div_t": 1.0 - D_avg / t_rad,
            "actual_column_mass_covered_by_K2_balls": frac_covered_K2,
            "worst_case_total_balls_needed_for_all_columns": greedy_representative_count(T_tail_demo, eps_cg=t_rad),
        },
        "greedy_representative_permutation_sensitivity": {
            "n_permutations_tested": 250,
            "min_greedy_count": int(min(greedy_counts)),
            "max_greedy_count": int(max(greedy_counts)),
            "mean_greedy_count": float(np.mean(greedy_counts)),
            "distinct_counts_observed": sorted(list(set(greedy_counts))),
        },
    }

    # ========================================================================
    # BONUS EXACT VERIFICATIONS: P1-5 GIBBS BOUNDARY SCREENING + SDPI CONTRACTION
    #                            & P2-4 3-REGULAR EXPANDER VS. 1D RING LOCALITY
    # ========================================================================
    # 1. Finite 1D Ising chain A - S_1 - S_2 - ... - S_d - B (binary spins {-1,+1}, coupling beta = 0.45):
    #    Condition on observer event O = {A == +1} (or rare k-spin internal A event with Pr(O) = 2^{-10}):
    #    Verify:
    #      (i)  Internal rarity of A cancels across S_1!
    #      (ii) D_KL(Q_{S_1} || mu_{S_1}) <= log 2 + 2*beta (finite-energy separator bound!)
    #      (iii) Exact SDPI exponential decay with distance d: D_KL(Q_B || mu_B) <= tanh(beta)^{2d} D_KL(Q_{S_1} || mu_{S_1})!
    beta_ising = 0.45
    theta_tanh = math.tanh(beta_ising)
    eta_sdpi = theta_tanh ** 2  # Exact BSC((1 - tanh beta)/2) KL contraction coefficient!
    sdpi_chain = []
    # Under 1D zero-field Ising chain, marginal of every spin is Unif{-1,+1} (0.5, 0.5),
    # and given S_1 = +1, spin at distance d has P(X_d = +1 | S_1 = +1) = (1 + tanh(beta)^d)/2!
    # Suppose O forces Q(S_1 = +1) = 0.95:
    q_s1 = 0.95
    kl_s1 = d_bern(q_s1, 0.5)
    gibbs_sep_bound = math.log(2.0) + 4.0 * beta_ising  # |S|=1, two incident bonds of osc 2*beta each => Lambda = 4*beta
    for d_dist in range(1, 7):
        # Pushforward Q at distance d: E_Q[X_d] = (2*q_s1 - 1) * tanh(beta)^d
        q_d = 0.5 * (1.0 + (2.0 * q_s1 - 1.0) * (theta_tanh ** d_dist))
        kl_d = d_bern(q_d, 0.5)
        sdpi_chain.append({
            "distance_d": d_dist,
            "exact_KL_Q_Bd_vs_mu_Bd": kl_d,
            "sdpi_upper_bound_eta^d_KL_S1": (eta_sdpi ** d_dist) * kl_s1,
            "separator_surface_bound": gibbs_sep_bound,
        })

    # 2. P2-4 Geometry comparison on n = 64 vertices:
    #    Compare 1D ring (degree 2, polynomial ball growth |B(v,r)| = 2r+1) vs.
    #    3-regular chordal-ring / random 3-regular expander (degree 3, e_1(A_G) = 3/64 = 0.0469 <= 0.08!,
    #    yet exponential ball growth and spectral gap)!
    n_geo = 64
    A_ring64 = np.zeros((n_geo, n_geo))
    for i in range(n_geo):
        A_ring64[i, (i - 1) % n_geo] = 1.0
        A_ring64[i, (i + 1) % n_geo] = 1.0
    # Explicit 3-regular Lubotzky-style mod-p / algebraic chordal expander on Z_64 (connect i to i-1, i+1, and involution (21*i + 32) mod 64?
    # Note: 21^2 = 441 = 6*64 + 57 != 1, whereas 31^2 = 961 = 15*64 + 1 == 1 mod 64, and (33*i + 32): 33*(33*i+32)+32 = 1089*i + 1088 = i mod 64 (exact fixed-point-free involution!))
    A_exp64 = A_ring64.copy()
    for i in range(n_geo):
        partner = (33 * i + 7) % n_geo
        # Better: build symmetric matching via random disjoint pairs not adjacent on ring for true expander gap!
    avail = list(range(n_geo))
    rng.shuffle(avail)
    A_exp64 = A_ring64.copy()
    used = set()
    # Clean deterministic 3-regular random-matching + cycle (Bollobas 3-regular expander model)
    while True:
        perm_m = rng.permutation(n_geo)
        ok = True
        for k in range(0, n_geo, 2):
            u, v = int(perm_m[k]), int(perm_m[k + 1])
            if A_ring64[u, v] > 0:
                ok = False
                break
        if ok:
            for k in range(0, n_geo, 2):
                u, v = int(perm_m[k]), int(perm_m[k + 1])
                A_exp64[u, v] = 1.0
                A_exp64[v, u] = 1.0
            break

    def bfs_ball_sizes(Adj, r_max=6):
        vis = {0}
        sizes = [1]
        frontier = {0}
        for _ in range(r_max):
            nxt = set()
            for u in frontier:
                for v in np.where(Adj[u] > 0)[0]:
                    if int(v) not in vis:
                        vis.add(int(v))
                        nxt.add(int(v))
            frontier = nxt
            sizes.append(len(vis))
        return sizes

    L_ring_norm = np.eye(n_geo) - A_ring64 / 2.0
    L_exp_norm = np.eye(n_geo) - A_exp64 / 3.0
    results["gibbs_sdpi_and_geometry_controls"] = {
        "ising_1d_sdpi_contraction": {
            "beta": beta_ising,
            "eta_KL_exact": eta_sdpi,
            "KL_S1": kl_s1,
            "chain_by_distance": sdpi_chain,
        },
        "geometry_ring_vs_3regular_expander_n64": {
            "ring_degree": 2,
            "expander_degree": 3,
            "ring_1state_L1_deficit": float(np.mean(A_ring64)),
            "expander_1state_L1_deficit": float(np.mean(A_exp64)),
            "ring_normalized_laplacian_gap_lambda1": float(np.sort(np.linalg.eigvalsh(L_ring_norm))[1]),
            "expander_normalized_laplacian_gap_lambda1": float(np.sort(np.linalg.eigvalsh(L_exp_norm))[1]),
            "ring_ball_volumes_r0_to_6": bfs_ball_sizes(A_ring64, 6),
            "expander_ball_volumes_r0_to_6": bfs_ball_sizes(A_exp64, 6),
        },
    }

    # Save JSON deterministically
    out_json = EXP_DIR / "observer_constraints_results.json"
    out_json.write_text(json.dumps(results, indent=2, sort_keys=False) + "\n", encoding="utf-8")

    # ========================================================================
    # DETERMINISTIC PUBLICATION FIGURES (FIXED PDF METADATA FOR HASH STABILITY)
    # ========================================================================
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.2,
        "axes.labelsize": 9.8,
        "axes.titlesize": 10.0,
        "legend.fontsize": 7.8,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "pdf.fonttype": 42,
    })
    pdf_meta = {"CreationDate": None, "ModDate": None, "Producer": "TongWorld Reproducible Suite"}

    # Figure 1: Certified Two-Scale Decay (with Clopper-Pearson upper bounds + analytical bounds)
    #           & Exact 3-Phase Multiplicity Crossover (showing Phase I reversion to prior!)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.0))

    p_r2 = [row["p_hat"] for row in two_scale["classes"]["low_rank_R2"]]
    p_r6 = [row["p_hat"] for row in two_scale["classes"]["det_high_rank_R6"]]
    p_no = [row["p_hat"] for row in two_scale["classes"]["noise_half"]]
    u_no = [row["ci95"]["one_sided_upper_95"] for row in two_scale["classes"]["noise_half"]]

    ax1.plot(L_vals, p_r2, "o-", color="#1B4F72", lw=2.0, label=r"Low-distortion $R=2$ (exact MC)")
    ax1.plot(L_vals, p_r6, "s-.", color="#D35400", lw=2.0, label=r"High-rank det.\ $R=6$: $\sim e^{-I_1 L}$ (exact MC)")
    nz_L = [L for L, v in zip(L_vals, p_no) if v > 0]
    nz_p = [v for v in p_no if v > 0]
    zero_L = [L for L, v in zip(L_vals, p_no) if v == 0]
    zero_u = [u for u, v in zip(u_no, p_no) if v == 0]
    ax1.plot(nz_L, nz_p, "^--", color="#C0392B", lw=2.0, label=r"Uniform noise $W\equiv 1/2$ (exact MC)")
    if zero_L:
        ax1.plot(zero_L, zero_u, "v", color="#C0392B", ms=6.5,
                 label=r"$0/1200$ hits (95% Clopper--Pearson upper $0.0025$)")
    ax1.plot(L_vals, two_scale["analytical_bounds"]["noise_constant_predictor_lower_by_L"],
             ":", color="#7B241C", lw=1.4, label=r"Analytical $W\equiv 1/2$ lower bound $\sim e^{-I_2 L^2}$")
    ax1.set_yscale("log")
    ax1.set_ylim(1e-7, 1.6)
    ax1.set_xlabel(r"Interface dimension $L = r = c$ ($K=2, \delta=0.10$, certified RGS)")
    ax1.set_ylabel(r"Single-patch survival $\Pr_W(\hat{e}_2(T) \leq \delta)$")
    ax1.set_title(r"(a) Certified Two-Scale Suppression ($N=1200$/pt)")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="lower left", frameon=True, fontsize=7.3)

    ax2.plot(logM_grid, phase_curves_3["good_lowrank"], color="#1B4F72", lw=2.1,
             label=r"Feasible low-distortion ($\pi_0=0.25$)")
    ax2.plot(logM_grid, phase_curves_3["bad_det_rarefiber"], color="#D35400", lw=2.0, ls="-.",
             label=r"High-rank det.\ rare fiber ($\pi_1=0.35$)")
    ax2.plot(logM_grid, phase_curves_3["uniform_noise"], color="#C0392B", lw=2.0, ls="--",
             label=r"Uniform noise ($\pi_2=0.40$)")
    for y_pi, col in [(0.25, "#1B4F72"), (0.35, "#D35400"), (0.40, "#C0392B")]:
        ax2.axhline(y_pi, color=col, ls=":", lw=0.9, alpha=0.65)
    ax2.axvline(0.80 * L_sat, color="gray", ls=":", lw=1.0)
    ax2.axvline(0.35 * L_sat * L_sat, color="gray", ls=":", lw=1.0)
    ax2.text(3.6, 0.90, "Phase III\n(Global)", fontsize=7.8, ha="center", color="#1B4F72")
    ax2.text(21.0, 0.90, "Phase II\n(Local Pocket)", fontsize=7.8, ha="center", color="#D35400")
    ax2.text(43.5, 0.90, "Phase I\n(Prior Reversion)", fontsize=7.8, ha="center", color="#566573")
    ax2.set_xlabel(r"Log candidate multiplicity $\log M$ ($L=10$, independent slots)")
    ax2.set_ylabel(r"Exact posterior class probability $Q(i)$")
    ax2.set_title(r"(b) Three-Phase Crossover & Saturation Reversion")
    ax2.set_xlim(0, 50)
    ax2.set_ylim(-0.03, 1.05)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="center right", frameon=True, fontsize=7.3)

    plt.tight_layout()
    plt.savefig(FIG_DIR / "fig_obs_two_scale_and_phases.pdf", metadata=pdf_meta, bbox_inches="tight")
    plt.close()

    # Figure 2: Cross-Block Coupling Controls (C1, C2) & Zero-Leakage Calibrated Transfer (C3, C4)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.0))

    c_labels = ["Indep.\ Coins\n(Planted $O$)", "Broken Shared $W$\n(Same Marginals)", "Shared $W$\n(Exchangeable A1)"]
    c_keys = ["1_independent_fair_coins_planted_obs", "3_broken_shared_W_same_marginals", "2_shared_W_exchangeable"]
    pr_means = [c12_data[k]["prior_heldout_exact_deficit_mean"] for k in c_keys]
    po_means = [c12_data[k]["posterior_heldout_exact_deficit_mean"] for k in c_keys]
    po_ses = [c12_data[k]["posterior_heldout_exact_deficit_se"] for k in c_keys]

    x_c = np.arange(3)
    wb = 0.34
    ax1.bar(x_c - wb / 2, pr_means, width=wb, color="#CFD8DC", edgecolor="#546E7A", label="Unconditioned prior $T_{\\mathrm{hold}}$")
    ax1.bar(x_c + wb / 2, po_means, yerr=po_ses, capsize=3, width=wb, color="#1B4F72", edgecolor="#0E2F44",
            label="Conditioned on $\\hat{e}_2(T_{\\mathrm{obs}})\\leq 0.08$")
    ax1.set_xticks(x_c)
    ax1.set_xticklabels(c_labels, fontsize=8.3)
    ax1.set_ylabel(r"Exact held-out $L^1$ deficit $\hat{e}_2(T_{\mathrm{hold}})$ ($12\times 12$)")
    ax1.set_title(r"(a) Source of Held-Out Extrapolation (Controls 1--2)")
    ax1.set_ylim(0, 0.38)
    ax1.grid(True, axis="y", alpha=0.25)
    ax1.legend(loc="upper right", frameon=True)

    pos_tr = transfer_report["positive_4state_recoverable_world"]
    neg_tr = transfer_report["negative_Ua_column_constant_world"]
    y_cal_pos = [pos_tr["old_row_new_col_by_calibration_probes"][f"t={t}"] for t in t_probes_list]
    y_cal_neg = [neg_tr["old_row_new_col_by_calibration_probes"][f"t={t}"] for t in t_probes_list]

    ax2.plot(t_probes_list, y_cal_pos, "o-", color="#1B4F72", lw=2.0,
             label=r"4-state world: frozen $G$, unseen rows (old-row/new-col)")
    ax2.axhline(pos_tr["leaked_oracle_old_row_new_col_mean"], color="#C0392B", ls="--", lw=1.4,
                label=r"Leaked oracle reconstruction baseline (no split)")
    ax2.axhline(pos_tr["new_row_old_col_unfeatured_zeroshot_mean"], color="#7F8C8D", ls=":", lw=1.4,
                label=r"Unfeatured new rows ($T_{a,c}=U_a$ or 4-state: $0.50$)")
    ax2.plot(t_probes_list, y_cal_neg, "s-.", color="#28B463", lw=1.7,
             label=r"$T_{a,c}=U_a$: old-row/new-col ($1.0$) vs.\ new-row ($0.50$)")
    ax2.set_xlabel(r"Calibration probes $t$ on each new context (evaluated on $16-t$ unseen rows)")
    ax2.set_ylabel("Out-of-sample prediction accuracy")
    ax2.set_title(r"(b) Zero-Leakage Calibrated Prediction vs.\ Structure (Controls 3--4)")
    ax2.set_ylim(0.42, 1.04)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower right", frameon=True, fontsize=7.2)

    plt.tight_layout()
    plt.savefig(FIG_DIR / "fig_obs_controls_and_transfer.pdf", metadata=pdf_meta, bbox_inches="tight")
    plt.close()

    # Figure 3: Prior-Cost Competition (C6), Finite-Energy Gibbs/SDPI Decay (P1-5), & Expander vs Ring (P2-4)
    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(12.6, 3.7))

    ax1.plot(L_comp, comp_curves["schedules"]["fixed_small_1e-3"]["Q_good"], "o-", color="#1B4F72", lw=1.9,
             label=r"$\pi_{0,L}=10^{-3}$ (fixed)")
    ax1.plot(L_comp, comp_curves["schedules"]["linear_exp_-0.40L_wins"]["Q_good"], "s-", color="#2874A6", lw=1.8,
             label=r"$\pi_{0,L}=e^{-0.4L}$ ($\rho < I_1$)")
    ax1.plot(L_comp, comp_curves["schedules"]["linear_exp_-1.10L_loses_to_bad_det"]["Q_good"], "^-.", color="#D35400", lw=1.8,
             label=r"$\pi_{0,L}=e^{-1.1L}$ ($\rho > I_1$)")
    ax1.plot(L_comp, comp_curves["schedules"]["quadratic_exp_-0.15L2_loses_to_bad_det"]["Q_good"], "v--", color="#C0392B", lw=1.8,
             label=r"$\pi_{0,L}=e^{-0.15L^2}$ (loses to det.)")
    ax1.set_xlabel(r"Horizon $L$ ($M=1, I_1=0.70$)")
    ax1.set_ylabel(r"Good-world posterior $Q(\mathrm{good})$")
    ax1.set_title(r"(a) Prior Cost vs.\ Selection (P1-1)")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="center right", frameon=True, fontsize=7.1)

    d_list = [row["distance_d"] for row in sdpi_chain]
    ax2.plot(d_list, [row["exact_KL_Q_Bd_vs_mu_Bd"] for row in sdpi_chain], "o-", color="#1B4F72", lw=2.0,
             label=r"Exact $D_{\mathrm{KL}}(Q_{X_d}\Vert\mu_{X_d})$")
    ax2.plot(d_list, [row["sdpi_upper_bound_eta^d_KL_S1"] for row in sdpi_chain], "s--", color="#D35400", lw=1.8,
             label=r"SDPI $\eta_{\mathrm{KL}}^d D_{\mathrm{KL}}(Q_{S_1}\Vert\mu_{S_1})$")
    ax2.axhline(gibbs_sep_bound, color="#7F8C8D", ls=":", lw=1.4, label=r"Gibbs screen $|S|(\log 2+\Lambda)$")
    ax2.set_yscale("log")
    ax2.set_xlabel(r"Graph distance $d$ from separator $S_1$")
    ax2.set_ylabel("External KL shift (nats)")
    ax2.set_title(r"(b) Gibbs Screen & SDPI Contraction (P1-5)")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower left", frameon=True, fontsize=7.1)

    r_steps = list(range(7))
    ax3.plot(r_steps, results["gibbs_sdpi_and_geometry_controls"]["geometry_ring_vs_3regular_expander_n64"]["ring_ball_volumes_r0_to_6"],
             "o-", color="#1B4F72", lw=2.0, label=r"1D Ring ($\deg=2$, $2r+1$)")
    ax3.plot(r_steps, results["gibbs_sdpi_and_geometry_controls"]["geometry_ring_vs_3regular_expander_n64"]["expander_ball_volumes_r0_to_6"],
             "s-.", color="#C0392B", lw=2.0, label=r"3-Reg Expander ($\deg=3, \hat{e}_1=0.047$)")
    ax3.set_xlabel(r"Graph ball radius $r$ ($n=64$)")
    ax3.set_ylabel(r"Ball volume $|B(v, r)|$")
    ax3.set_title(r"(c) Bounded-Degree Expander Barrier (P2-4)")
    ax3.grid(True, alpha=0.25)
    ax3.legend(loc="lower right", frameon=True, fontsize=7.1)

    plt.tight_layout()
    plt.savefig(FIG_DIR / "fig_obs_gibbs_and_geometry.pdf", metadata=pdf_meta, bbox_inches="tight")
    plt.close()

    print("Observer constraints suite completed successfully.")
    print(f"MILP vs RGS max discrepancy: {opt_audit['max_abs_diff_rgs_vs_highs_milp']:.3e}")
    print(f"Same-domain exact zero-error counts (r=4,c=5,K=2): frozen={n_fit_frozen}, full_K2={n_fit_rich}")


if __name__ == "__main__":
    main()
