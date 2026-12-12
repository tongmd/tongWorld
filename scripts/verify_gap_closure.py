#!/usr/bin/env python3
"""Deterministic verification and vector figure generation for TongWorld Gap Closure Supplement.

Verifies:
1. Exact Jacobi-Anger identity Z_q(h) - I_0(h) = 2 * sum_{r>=1} I_{r*q}(h) for Z_q cyclic clocks.
2. Exact critical threshold gamma_c(q) and quartic stiffness c_4(q) for q = 2, 3, 4, 5, ..., inf.
3. S_n-exchangeable graph Laplacian spectral collapse (single nontrivial eigenvalue of multiplicity n-1)
   versus minimally symmetry-broken 1D ring / k-NN Weyl scaling (lambda_k ~ k^2).
"""
import json
import math
from pathlib import Path
import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import iv, i0, i1
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = Path("experiments")
OUT_DIR.mkdir(parents=True, exist_ok=True)


def z_q(q: int, h: float) -> float:
    angles = 2.0 * np.pi * np.arange(q) / q
    return float(np.mean(np.exp(h * np.cos(angles))))


def jacobi_anger_tail(q: int, h: float, r_max: int = 20) -> float:
    return float(2.0 * sum(iv(r * q, h) for r in range(1, r_max + 1)))


def free_energy_q(q: int, gamma: float, h: float) -> float:
    """Variational functional Phi_{q,gamma}(h) = gamma * log(1 + m(h)^2) - (h*m(h) - log Z_q(h))
    along the principal axis theta = 0, where m(h) = E_h[cos theta]."""
    angles = 2.0 * np.pi * np.arange(q) / q
    c = np.cos(angles)
    w = np.exp(h * c - np.max(h * c))
    Z = np.mean(np.exp(h * c))
    m = float(np.sum(w * c) / np.sum(w))
    rate = h * m - math.log(Z)
    return float(gamma * math.log(1.0 + m * m) - rate)


def free_energy_cont(gamma: float, h: float) -> float:
    if h == 0.0:
        return 0.0
    m = float(i1(h) / i0(h))
    rate = h * m - math.log(float(i0(h)))
    return float(gamma * math.log(1.0 + m * m) - rate)


def find_critical_gamma_q3() -> dict:
    """Locate the first-order coexistence threshold gamma_c(3) where max_{h>0} Phi_{3,gamma}(h) = 0."""
    def max_pos_phi(gamma):
        res = minimize_scalar(lambda h: -free_energy_q(3, gamma, h), bounds=(0.05, 8.0), method="bounded")
        return -res.fun, res.x

    lo, hi = 0.80, 1.00
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        val, _ = max_pos_phi(mid)
        if val > 0.0:
            hi = mid
        else:
            lo = mid
    gamma_c3 = 0.5 * (lo + hi)
    val, h_jump = max_pos_phi(gamma_c3)
    angles = 2.0 * np.pi * np.arange(3) / 3
    c = np.cos(angles)
    w = np.exp(h_jump * c)
    m_jump = float(np.sum(w * c) / np.sum(w))
    return {"gamma_c": gamma_c3, "h_jump": float(h_jump), "m_jump": m_jump, "phi_at_coexistence": float(val)}


def verify_quartic_stiffness() -> dict:
    """Compute exact Taylor expansion of Phi_{q,gamma_c}(m) = -c_4 * m^4 + O(m^6) for q=2,4,5,inf."""
    # For even q >= 4, m(h) = E_h[cos theta]:
    # log Z_q(h) = (1/2) mu_2 h^2 + (1/24)(mu_4 - 3 mu_2^2) h^4 + O(h^6)
    # Legendge transform: Lambda_q*(m) = m^2/(2 mu_2) - (mu_4 - 3 mu_2^2)/(24 mu_2^4) m^4 + O(m^6)
    # Wait: let's verify numerically by fitting (-Phi_{q,gamma_c}(h)) / m(h)^4 as h -> 0!
    results = {}
    for q, gc in [(2, 0.5), (4, 1.0), (5, 1.0), (6, 1.0), (8, 1.0)]:
        h = 1e-3
        angles = 2.0 * np.pi * np.arange(q) / q
        c = np.cos(angles)
        w = np.exp(h * c)
        m = float(np.sum(w * c) / np.sum(w))
        phi = free_energy_q(q, gc, h)
        c4_num = -phi / (m ** 4)
        # Analytic formula:
        # At gamma_c = 1/(2 mu_2), gamma_c log(1+m^2) = (1/(2 mu_2)) m^2 - (1/(4 mu_2)) m^4 + ...
        # Lambda*(m) = m^2/(2 mu_2) + (3 mu_2^2 - mu_4)/(24 mu_2^4) m^4 + ...
        # => -Phi = [(3 mu_2^2 - mu_4)/(24 mu_2^4) + 1/(4 mu_2)] m^4
        mu2 = float(np.mean(c ** 2))
        mu4 = float(np.mean(c ** 4))
        c4_exact = (3.0 * mu2 ** 2 - mu4) / (24.0 * mu2 ** 4) + 1.0 / (4.0 * mu2)
        results[str(q)] = {
            "gamma_c": gc,
            "mu2": mu2,
            "mu4": mu4,
            "c4_exact": c4_exact,
            "c4_numeric": c4_num,
            "abs_diff": abs(c4_exact - c4_num),
        }
    # Continuous S^1: mu2 = 1/2, mu4 = 3/8 => c4 = (3/4 - 3/8)/(24/16) + 1/2 = (3/8)/(3/2) + 1/2 = 1/4 + 1/2 = 3/4
    results["inf"] = {"gamma_c": 1.0, "mu2": 0.5, "mu4": 0.375, "c4_exact": 0.75}
    return results


def verify_exchangeable_spectral_collapse(n: int = 32, a: float = 0.35) -> dict:
    """Compare eigenvalues of an S_n-exchangeable normalized graph Laplacian vs a 1D ring Laplacian."""
    # Any S_n-equivariant affinity matrix W with zero diagonal has W_ij = a (i != j), W_ii = 0.
    W_exch = a * (np.ones((n, n)) - np.eye(n))
    deg_exch = W_exch.sum(axis=1)
    L_exch = np.eye(n) - np.diag(1.0 / np.sqrt(deg_exch)) @ W_exch @ np.diag(1.0 / np.sqrt(deg_exch))
    evals_exch = np.sort(np.linalg.eigvalsh(L_exch))

    # Minimally symmetry-broken 1D ring (nearest-neighbor adjacency)
    W_ring = np.zeros((n, n))
    for i in range(n):
        W_ring[i, (i + 1) % n] = 1.0
        W_ring[i, (i - 1) % n] = 1.0
    deg_ring = W_ring.sum(axis=1)
    L_ring = np.eye(n) - np.diag(1.0 / np.sqrt(deg_ring)) @ W_ring @ np.diag(1.0 / np.sqrt(deg_ring))
    evals_ring = np.sort(np.linalg.eigvalsh(L_ring))

    expected_nontrivial = n / (n - 1)
    max_collapse_err = float(np.max(np.abs(evals_exch[1:] - expected_nontrivial)))
    return {
        "n": n,
        "expected_nontrivial_eigenvalue": expected_nontrivial,
        "max_collapse_error": max_collapse_err,
        "evals_exch": evals_exch.tolist(),
        "evals_ring": evals_ring.tolist(),
    }


def main():
    # 1. Jacobi-Anger verification
    q_list = [2, 3, 4, 5, 6, 8, 10, 12, 16]
    ja_checks = {}
    for q in q_list:
        row = {}
        for h in [0.5, 1.0, 2.0]:
            direct_diff = z_q(q, h) - float(i0(h))
            series_tail = jacobi_anger_tail(q, h)
            row[f"h={h}"] = {
                "Z_q_minus_I0": direct_diff,
                "jacobi_anger_tail": series_tail,
                "identity_error": abs(direct_diff - series_tail),
            }
        ja_checks[str(q)] = row

    q3_coex = find_critical_gamma_q3()
    quartic = verify_quartic_stiffness()
    spec = verify_exchangeable_spectral_collapse(n=32)

    summary = {
        "jacobi_anger_checks": ja_checks,
        "q3_first_order_transition": q3_coex,
        "quartic_stiffness_classification": quartic,
        "exchangeable_vs_ring_spectrum": {
            "n": spec["n"],
            "expected_nontrivial_eigenvalue": spec["expected_nontrivial_eigenvalue"],
            "max_collapse_error": spec["max_collapse_error"],
            "ring_first_5_nonzero": spec["evals_ring"][1:6],
        },
    }
    (OUT_DIR / "gap_closure_results.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

    # 2. Generate crisp 2-panel vector figure
    plt.rcParams.update({
        "font.family": "serif",
        "mathtext.fontset": "stix",
        "axes.spines.top": False,
        "axes.spines.right": False,
        "font.size": 10,
    })
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), dpi=200)

    # Panel A: Super-exponential Jacobi-Anger convergence |Z_q(h) - I_0(h)|
    qs = np.array([2, 3, 4, 5, 6, 8, 10, 12, 16])
    for h, color, marker in [(0.5, "#23476A", "o"), (1.0, "#9E6E24", "s"), (2.0, "#943222", "^")]:
        errs = [max(abs(z_q(int(q), h) - float(i0(h))), 1e-16) for q in qs]
        ax1.semilogy(qs, errs, marker=marker, color=color, lw=1.6, ms=5.5, label=rf"$h = {h}$")
    ax1.axvline(5, color="#2E5D50", ls="--", lw=1.2, alpha=0.85)
    ax1.text(5.25, 1e-13, r"$q \geq 5$: exact $\gamma_c=1$" + "\n" + r"and $c_4 = 3/4$ match $S^1$",
             color="#2E5D50", fontsize=8.8, va="bottom")
    ax1.set_xlabel(r"Alphabet size $q$ ($\mathbb{Z}_q$ cyclic clock)")
    ax1.set_ylabel(r"$|Z_q(h) - I_0(h)| = 2\sum_{r \geq 1} I_{rq}(h)$")
    ax1.set_title(r"(a) Discrete-to-Continuous Bridge ($\mathbb{Z}_q \to S^1$)")
    ax1.set_xticks([2, 4, 6, 8, 10, 12, 14, 16])
    ax1.grid(True, which="major", ls=":", alpha=0.45)
    ax1.legend(frameon=False, loc="upper right")

    # Panel B: Exchangeable spectral collapse vs 1D Ring Weyl scaling
    ks = np.arange(spec["n"])
    ax2.plot(ks, spec["evals_exch"], "o-", color="#943222", lw=1.5, ms=4.5,
             label=r"$S_n$-exchangeable ($\lambda_k = \frac{n}{n-1}$, mult. $n-1$)")
    ax2.plot(ks, spec["evals_ring"], "s-", color="#23476A", lw=1.5, ms=4.0,
             label=r"1D ring ($1 - \cos(2\pi k/n)$, $d_s = 1$)")
    ax2.set_xlabel(r"Eigenvalue index $k$ ($n = 32$)")
    ax2.set_ylabel(r"Normalized Laplacian eigenvalue $\lambda_k$")
    ax2.set_title(r"(b) Spectral Collapse under $S_n$-Exchangeability")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(frameon=False, loc="lower right", fontsize=8.8)

    fig.tight_layout(pad=1.6)
    Path("paper/figures").mkdir(parents=True, exist_ok=True)
    fig.savefig(Path("paper/figures") / "fig_gap_bridge_locality.pdf")
    plt.close(fig)
    print("VERIFICATION COMPLETE:")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
