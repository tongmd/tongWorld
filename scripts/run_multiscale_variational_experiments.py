#!/usr/bin/env python3
"""Reproduce Round B data and vector figures (NumPy, SciPy, Matplotlib)."""
import json
import os
from pathlib import Path
import tempfile

# Select an external font cache before importing Matplotlib.
os.environ.setdefault("MPLCONFIGDIR", str(Path(tempfile.gettempdir()) / "tongworld-mpl"))

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator
import numpy as np
from scipy import optimize, special

ROOT = Path(__file__).resolve().parents[1]
BLUE, ORANGE, GREEN, VIOLET, GRAY = "#0072B2", "#D55E00", "#00876C", "#9B5497", "#687482"
PALETTE = (BLUE, ORANGE, GREEN, VIOLET, GRAY)
LAMBDA = 0.30
SEED = 20261203
STYLE = {
    "font.family": "DejaVu Sans", "font.size": 8, "axes.titlesize": 9,
    "axes.labelsize": 8, "legend.fontsize": 7, "xtick.labelsize": 7,
    "ytick.labelsize": 7, "axes.spines.top": False, "axes.spines.right": False,
    "axes.linewidth": 0.65, "lines.linewidth": 1.45, "pdf.fonttype": 42,
    "axes.prop_cycle": plt.cycler(color=PALETTE),
}


def root(function, lo, hi):
    return optimize.brentq(function, lo, hi, xtol=8e-15, rtol=9e-16)


def bessel_ratio(h):
    return special.i1e(h) / special.i0e(h)


def log_i0(h):
    return np.log(special.i0e(h)) + np.abs(h)


def circle(gamma):
    if gamma <= 1:
        return 0., 0., 0.
    def critical_ratio(h):
        if h == 0:
            return 1.
        m = bessel_ratio(h)
        return h * (1 + m*m) / (2*m)
    h = root(lambda h: critical_ratio(h) - gamma, 0, 2*gamma)
    m = bessel_ratio(h)
    gap = gamma*np.log1p(m*m) - h*m + log_i0(h)
    return m, h, gap


def circle_importance(gammas, sizes):
    """Isotropic mixture of product von Mises laws; independent batches for SE."""
    rng = np.random.default_rng(SEED)
    batches, count = 20, 1500
    results = []
    for n in sizes:
        for gamma in gammas:
            _, field, _ = circle(gamma)
            width = n**(-0.25)
            fields = np.unique([0., 0.6*width, 1.5*width, field, field + width])
            means, weights, squares = [], [], []
            for _ in range(batches):
                component = rng.integers(len(fields), size=count)
                # Radial statistics are invariant under the common random rotation.
                angle = rng.vonmises(0., fields[component, None], size=(count, n))
                m2 = np.mean(np.cos(angle), axis=1)**2 + np.mean(np.sin(angle), axis=1)**2
                amplitudes = np.sqrt(m2)
                log_proposal = special.logsumexp(
                    log_i0(n*amplitudes[:, None]*fields) - n*log_i0(fields), axis=1
                ) - np.log(len(fields))
                w = np.exp(n*np.log1p(m2)*gamma - log_proposal)
                means.append([np.dot(w, amplitudes), np.dot(w, (1+m2)/2)])
                weights.append(w.sum())
                squares.append(np.dot(w, w))
            estimate = np.sum(means, axis=0)/sum(weights)
            influence = (means - np.array(weights)[:, None]*estimate)/np.mean(weights)
            se = np.std(influence, axis=0, ddof=1)/np.sqrt(batches)
            results.append([n, gamma, *estimate, *se, sum(weights)**2/sum(squares)])
    return results


def potts(q):
    def entropy(m):
        p = (1 + (q-1)*m)/q
        r = (1-m)/q
        return special.xlogy(p, q*p) + (q-1)*special.xlogy(r, q*r)

    def gamma_stationary(m):
        return np.log1p(q*m/(1-m))*(1+(q-1)*m*m)/(2*q*m)

    def quotient(m):
        return entropy(m)/np.log1p((q-1)*m*m)

    grid = np.linspace(0.001, 0.999, 1000)
    values = quotient(grid)
    j = np.argmin(values)
    jump = root(lambda m: gamma_stationary(m)-quotient(m), grid[j-2], grid[j+2])
    threshold = quotient(jump)
    x = np.linspace(threshold, 2.5, 180)
    m = [root(lambda z: gamma_stationary(z)-g, jump*0.999999, 1-1e-13) for g in x]
    assert threshold < 0.5 and np.all(np.diff(m) > 0)
    return {"q": q, "threshold": threshold, "jump": jump, "gamma": x, "m": m}


def crystallization_data():
    gamma = np.unique(np.r_[np.linspace(0, 5, 401), 1., 1.8])
    m, h, gap = np.array([circle(g) for g in gamma]).T
    point, field, _ = circle(1.8)
    p = (1 + point**2)/2
    assert abs(point-bessel_ratio(2*1.8*point/(1+point**2))) < 1e-14
    grid = np.linspace(-0.94, 0.94, 301)
    conjugate = np.array([np.sign(r)*root(lambda x: bessel_ratio(x)-abs(r), 0, 100)
                          for r in grid])
    entropy = conjugate*grid-log_i0(conjugate)
    landscapes = [.5, 1., 1.4, 1.8, 2.5]
    theta = np.linspace(0, 2*np.pi, 257)
    rho = np.exp(field*np.cos(2*theta)-log_i0(field))/(2*np.pi)
    near = np.linspace(1, 1.2, 81)
    weights = np.array([.7, .3])
    phases = np.unique(np.r_[gamma, 1/weights])
    return {
        "gamma": gamma, "m": m, "h": h, "gap": gap, "p": (1+m*m)/2,
        "at_gamma_1p8": {"m": point, "p": p, "h": field},
        "near_gamma": near, "near_m": np.sqrt(2*(near-1)/3),
        "mc_columns": ["n", "gamma", "mean_m", "mean_p", "se_m", "se_p", "weight_ess"],
        "mc": circle_importance([.5, .9, 1., 1.12, 1.4, 1.8, 2.5, 4.], [20, 60, 200]),
        "mc_seed": SEED, "mc_batches": 20, "mc_batch_size": 1500,
        "landscape_m": grid, "landscape_gamma": landscapes,
        "landscape_phi": np.array(landscapes)[:, None]*np.log1p(grid*grid)-entropy,
        "theta": theta, "rho": rho, "sign_entropy_per_site": np.log(2),
        "potts": [potts(q) for q in (3, 4, 6)], "potts_spinodal": .5,
        "tier_weights": weights, "tier_critical": 1/weights, "tier_gamma": phases,
        "tier_m": [[circle(g*w)[0] for g in phases] for w in weights],
    }


def flow(s, cutoff):
    return np.maximum(0, (s-cutoff)/(1-cutoff))


def information(s):
    return -.5*np.log1p(-s)


def spectra(name, d):
    k = np.arange(1., d+1)
    if name == "Power law":
        return 1-1/(k+1)
    if name == "Stretched exponential":
        return -np.expm1(-.52*k**0.35)
    if name == "Lattice Laplacian":
        return 1/(1+.8*np.sin(np.pi*k/(2*d))**2)
    if name == "Perturbed power law":
        return 1-(1+.19*np.sin(np.sqrt(2)*k))/(k+1)
    exponent = float(name.split("=")[-1])
    return 1/(1+.2*k**exponent)


def depth(s):
    # A mode exits on step ceil[-log(1-s)/a]. Distinct exits define drops.
    exits = np.ceil(-np.log1p(-s)/(-np.log1p(-LAMBDA))).astype(int)
    drops = np.unique(exits)
    return len(drops)-1, len(drops)


def renormalization_data():
    ks = np.array([0, 1, 3, 7, 15, 31])
    l = np.arange(9)
    sizes = np.unique(np.rint(np.geomspace(4, 2048, 105)).astype(int))
    names = ["Power law", "Inverse power a=0.8", "Inverse power a=1.0",
             "Inverse power a=1.5"]
    robustness = ["Power law", "Stretched exponential", "Lattice Laplacian",
                  "Perturbed power law"]
    all_depth = {name: [depth(spectra(name, d))[0] for d in sizes]
                 for name in dict.fromkeys(names + robustness)}
    uniform = np.array([depth(np.full(d, .8)) for d in sizes])
    assert np.all(uniform == [0, 1])
    initial = spectra("Power law", 256)
    s = initial.copy()
    relevant, cost, counts = [], [], []
    for _ in range(13):
        u = np.divide(s-LAMBDA, s*(1-LAMBDA), out=np.zeros_like(s), where=s>LAMBDA)
        next_s = flow(s, LAMBDA)
        np.testing.assert_allclose(next_s, s*u, rtol=2e-15, atol=2e-16)
        s = next_s
        relevant.append(np.sum(information(s)))
        counts.append(np.count_nonzero(s))
        # The composed Gaussian map has squared fidelity s / initial.
        cost.append(np.sum(information(s/initial)))
    t = np.linspace(0, 7.5, 181)
    s0 = np.array([.55, .83, .96])
    continuous = np.maximum(0, 1-(1-s0[:, None])*np.exp(t))
    errors = {}
    for steps in [1, 4, 16, 64]:
        discrete = np.broadcast_to(s0[:, None], continuous.shape).copy()
        for _ in range(steps):
            discrete = flow(discrete, -np.expm1(-t/steps))
        errors[str(steps)] = np.max(np.abs(discrete-continuous))
        if steps == 16:
            sampled = discrete.copy()
    c = np.sum(information(np.maximum(0, 1-(1-initial[:, None])*np.exp(t))), axis=0)
    assert max(errors.values()) < 1e-13 and np.max(np.diff(c)) <= 0
    grid = np.linspace(0, 1, 251)
    cutoffs = [.15, .30, .50]
    retain = {}
    for name in robustness:
        s = spectra(name, 256)
        retain[name] = [np.sum(information(np.maximum(0, 1-(1-s)*np.exp(a)))) for a in t]
    return {
        "lambda": LAMBDA, "flow_grid": grid, "cutoffs": cutoffs,
        "maps": [flow(grid, cutoff) for cutoff in cutoffs],
        "mode_k": ks, "trajectory_steps": l,
        "trajectories": np.maximum(0, 1-(1-LAMBDA)**(-l)/(ks[:, None]+2)),
        "dimensions": sizes, "depth_names": names, "depth": all_depth,
        "log_prediction": np.log(sizes+1)/(-np.log1p(-LAMBDA)),
        "exchangeable_nonterminal": uniform[:, 0], "exchangeable_with_terminal": uniform[:, 1],
        "information_steps": np.arange(1, 14), "relevant": relevant, "input_cost": cost,
        "initial_relevance": np.sum(information(initial)), "counts": counts,
        "t": t, "initial_modes": s0, "continuous_modes": continuous, "sampled_modes_16": sampled,
        "continuum_errors": errors, "c_function": c,
        "robustness_names": robustness, "robustness_information": retain,
    }


def gibbs(action, beta):
    logw = -beta*action
    return np.exp(logw-special.logsumexp(logw))


def free_energy(action, q, beta):
    return np.dot(q, action) + np.sum(special.xlogy(q, q*len(q)))/beta


def softmin(action, beta):
    return (np.log(2)-special.logsumexp(-beta*action.reshape(-1, 2), axis=1))/beta


def lift(coarse, conditional):
    return (coarse[:, None]*conditional).ravel()


def fiber_gibbs(action, beta):
    a = -beta*action.reshape(-1, 2)
    return np.exp(a-special.logsumexp(a, axis=1, keepdims=True))


def action_tower(levels):
    x = np.arange(2**(levels+1))
    bits = (x[:, None] >> np.arange(levels+1)) & 1
    # Keep the total action bounded across depths; use bounded per-level defects.
    return -2.5 + bits @ (0.9/(1+np.arange(levels+1))**1.3) + .14*np.sin(.73*x)


def tower(levels, approximate):
    beta = 1.3
    actions = [action_tower(levels)]
    defects, conditionals = [], []
    for l in range(levels):
        a = actions[-1]
        exact = softmin(a, beta)
        bias = .22 + .02*np.cos(l)
        conditionals.append(fiber_gibbs(a + np.tile([bias, -bias], len(a)//2), beta))
        defect = .017*np.cos(.9*np.arange(len(exact))+.6*l) if approximate else np.zeros_like(exact)
        actions.append(exact+defect)
        defects.append(np.max(np.abs(defect)))
    q = gibbs(actions[-1], beta)
    top = free_energy(actions[-1], q, beta)
    gaps = []
    for a, cond in reversed(list(zip(actions[:-1], conditionals))):
        base = fiber_gibbs(a, beta)
        gaps.append(np.dot(q, np.sum(cond*np.log(cond/base), axis=1))/beta)
        q = lift(q, cond)
    f = free_energy(actions[0], q, beta)
    optimal = (np.log(len(q))-special.logsumexp(-beta*actions[0]))/beta
    return {"free_energy": f, "top": top, "optimal": optimal, "gaps": gaps[::-1],
            "defects": defects, "error": f-optimal,
            "bound": 2*sum(defects)+sum(gaps),
            "residual": abs(f-(top+sum(gaps))),
            "bellman": np.min(actions[0]), "mean_field": np.mean(actions[0])}


def gaussian_coordinates():
    coupling = np.linspace(0, .5, 131)
    greedy, global_, choices = [], [], []
    r = np.array([.60, .38, .38])
    pairs = [(0, 1), (0, 2), (1, 2)]
    for rho in coupling:
        cov = np.eye(3)
        cov[1, 2] = cov[2, 1] = -rho
        joint = np.block([[cov, r[:, None]], [r[None, :], np.ones((1, 1))]])
        assert np.min(np.linalg.eigvalsh(joint)) > 0
        scores = [r[list(p)] @ np.linalg.solve(cov[np.ix_(p, p)], r[list(p)]) for p in pairs]
        pair = pairs[np.argmax(scores)]
        greedy.append(np.max(information(r[list(pair)]**2)))
        global_.append(np.max(information(r*r)))
        choices.append([i+1 for i in pair])
    s = np.linspace(0, .98, len(coupling))
    diag_gap = np.abs(flow(flow(s, .15), .30)-flow(s, 1-(1-.15)*(1-.30)))
    assert max(diag_gap) < 1e-14 and max(np.subtract(global_, greedy)) > 0
    return {"coupling": coupling, "greedy": greedy, "joint": global_, "chosen_pairs": choices,
            "canonical_mode": s, "semigroup_error": diag_gap}


def optimization_data():
    exact = [tower(l, False) for l in range(1, 9)]
    approx = [tower(l, True) for l in range(1, 11)]
    assert max(t["residual"] for t in exact) < 1e-14
    assert all(-1e-14 <= t["error"] <= t["bound"]+1e-14 for t in approx)
    beta = np.geomspace(.01, 5, 251)
    effective = lambda b: (np.log(2)-np.logaddexp(0., -10*b))/b
    states = np.array([(a, b) for a in range(2) for b in range(2)])
    scores = [[max(np.mean(np.take(decoder, states[:, encoder]) == states[:, target])
                   for decoder in states) for encoder in range(2)] for target in range(2)]
    assert scores == [[1., .5], [.5, 1.]]
    return {"exact": exact, "approximate": approx, "beta": beta, "branch0": np.ones_like(beta),
            "branch1": effective(beta), "beta_cross": root(lambda b: effective(b)-1, .01, 5),
            "beta1_branch1": effective(1.), "bit_scores": scores, "gaussian": gaussian_coordinates()}


def circle_kernel_branch(coefficients, drive):
    """Solve the Fourier Euler equation on a common-axis density branch."""
    angles = 2*np.pi*np.arange(256)/256
    modes = np.cos(np.arange(1, len(coefficients)+1)[:, None]*angles)
    critical = 1/coefficients[0]

    def evaluate(h, gamma):
        logw = h @ modes
        logz = special.logsumexp(logw)
        w = np.exp(logw-logz)
        m = modes @ w
        c = 1 + np.dot(coefficients, m*m)
        force = 2*gamma*coefficients*m/c - h
        value = gamma*np.log(c) - h @ m + logz - np.log(len(angles))
        return value, m, force

    moments, gaps, residuals = [], [], []
    previous = np.zeros(len(coefficients))
    for x in drive:
        if x <= 1:
            moments.append(0.)
            gaps.append(0.)
            residuals.append(0.)
            continue
        gamma = critical*x
        candidates = []
        for strength in [max(.02, 1.6*np.sqrt(x-1)), 1., 3.]:
            start = previous.copy()
            start[0] = max(start[0], strength)
            solution = optimize.root(lambda h: evaluate(h, gamma)[2], start, tol=1e-11)
            value, m, force = evaluate(solution.x, gamma)
            if np.max(np.abs(force)) < 2e-11:
                candidates.append((value, abs(m[0]), solution.x, np.max(np.abs(force))))
        gap, moment, previous, residual = max(candidates, key=lambda item: item[0])
        assert moment > 0 and gap > 0
        gaps.append(gap)
        moments.append(moment)
        residuals.append(residual)
    return {"critical": critical, "gamma": critical*drive, "drive": drive,
            "m": moments, "gap": gaps, "max_stationarity_residual": max(residuals)}


def sphere_branch(drive, excess):
    nodes, weights = special.roots_legendre(160)
    p2 = (3*nodes**2-1)/2

    def moments(h):
        logw = h*p2+np.log(weights/2)
        logz = special.logsumexp(logw)
        return np.dot(np.exp(logw-logz), p2), logz

    def effective(h):
        m, logz = moments(h)
        return (h*m-logz)/np.log1p(2*m*m)

    def stationary(h):
        m, _ = moments(h)
        return h*(1+2*m*m)/(4*m)

    # Bracket coexistence on both signed uniaxial branches, keeping the best.
    positive = np.linspace(.01, 15, 801)
    negative = -positive[::-1]
    thresholds = []
    for grid in [positive, negative]:
        j = int(np.argmin([effective(h) for h in grid]))
        if 0 < j < len(grid)-1:
            h = root(lambda h: stationary(h)-effective(h), grid[j-1], grid[j+1])
            thresholds.append((effective(h), h))
    g0, h0 = min(thresholds)
    assert g0 < 1.25 and h0 > 0
    ratios = np.unique(np.r_[drive, 1., (g0+excess)/g0])
    m, gap = [], []
    for x in ratios:
        g = x*g0
        if x < 1:
            m.append(0.)
            gap.append(0.)
        else:
            h = root(lambda h: stationary(h)-g, h0*.999999, 20.)
            moment, z = moments(h)
            m.append(moment)
            gap.append(max(0., g*np.log1p(2*moment**2)-h*moment+z))
    return {"critical": g0, "spinodal": 1.25, "jump": moments(h0)[0],
            "drive": ratios, "gamma": g0*ratios, "m": m, "gap": gap}


def robustness_data():
    excess = np.geomspace(4e-4, .15, 75)
    base = np.linspace(.7, 2.1, 161)
    data = {}
    for name, coeff in [
        ("Cosine squared", np.array([1.])),
        ("Von Mises", 2*special.iv(np.arange(1, 9), .4)/special.i0(.4)),
        ("Polynomial", np.array([4/3, 1/3])),
    ]:
        drive = np.unique(np.r_[base, 1., 1+excess*coeff[0]])
        if name == "Cosine squared":
            m, _, gap = np.array([circle(g) for g in drive]).T
            data[name] = {"critical": 1., "gamma": drive, "drive": drive, "m": m, "gap": gap}
        else:
            data[name] = circle_kernel_branch(coeff, drive)
        data[name]["fourier_coefficients"] = coeff
    data["Spherical nematic"] = sphere_branch(base, excess)
    for solution in data.values():
        delta = solution["gamma"]-solution["critical"]
        indices = np.searchsorted(delta, excess-2e-13)
        assert np.max(np.abs(delta[indices]-excess)) < 1e-12
        gap = np.asarray(solution["gap"])[indices]
        window = excess <= .006
        solution["scaling_excess"] = excess
        solution["scaling_gap"] = gap
        solution["gap_slope"] = np.polyfit(np.log(excess[window]), np.log(gap[window]), 1)[0]
    return data


def panel_layout(titles):
    fig, axes = plt.subplots(2, 2, figsize=(7.4, 5.3), layout="constrained")
    for tag, ax, title in zip("abcd", axes.flat, titles):
        ax.set_title(r"$\bf{" + tag + "}$  " + title, loc="left", pad=7)
        ax.tick_params(length=3, width=.65)
    return fig, axes.flat


def inset(ax, bounds, xlabel, ylabel=None):
    inner = ax.inset_axes(bounds, facecolor="white")
    inner.tick_params(labelsize=5.7, length=2)
    inner.set_xlabel(xlabel, fontsize=6, labelpad=1)
    if ylabel:
        inner.set_ylabel(ylabel, fontsize=6, labelpad=1)
    return inner


def legend(ax, **kwargs):
    ax.legend(frameon=False, **kwargs)


def save(fig, name):
    fig.savefig(ROOT/"paper"/"figures"/f"mv_fig{name}.pdf", metadata={
        "Creator": "TongWorld numerical experiments", "CreationDate": None, "ModDate": None,
    })
    plt.close(fig)


def figure_one(d):
    fig, (a, b, c, p) = panel_layout([
        "Circle crystallization", "Free energy and microscopic coexistence",
        "Continuous and discontinuous onset", "Sequential ordering on the product circle",
    ])
    a.plot(d["gamma"], d["m"], color=BLUE, label=r"Exact $m$")
    a.plot(d["gamma"], d["p"], color=GREEN, label=r"Exact $p$")
    a.plot(d["near_gamma"], d["near_m"], color=GRAY, ls="--", lw=1.05, zorder=3, label="Critical law")
    mc = np.asarray(d["mc"])
    for j, (n, marker) in enumerate(zip([20, 60, 200], ["o", "s", "^"])):
        rows = mc[mc[:, 0] == n]
        a.errorbar(rows[:, 1]+.028*(j-1), rows[:, 2], yerr=2*rows[:, 4], fmt=marker,
                   ms=3, mfc="white", color=PALETTE[j+1], capsize=1.7, label=f"$n={n}$")
        a.errorbar(rows[:, 1]+.028*(j-1), rows[:, 3], yerr=2*rows[:, 5], fmt=marker,
                   ms=2.65, mfc="white", color=PALETTE[j+1], capsize=1.5, alpha=.65)
    v = d["at_gamma_1p8"]
    a.axvline(1.8, ymin=.05, ymax=.68, color=GRAY, lw=.7, ls=":")
    a.annotate(f'$m={v["m"]:.4f}$\n$p={100*v["p"]:.2f}\\%$', (1.8, v["m"]),
               xytext=(2.38, .31), arrowprops={"arrowstyle": "-", "color": GRAY}, fontsize=7)
    a.set(xlabel=r"Selection strength $\gamma$", ylabel="Order and compatibility",
          xlim=(0, 5), ylim=(-.04, 1.24))
    legend(a, ncols=3, loc="upper left", columnspacing=.9)
    for g, y in zip(d["landscape_gamma"], d["landscape_phi"]):
        b.plot(d["landscape_m"], y, label=f"{g:.1f}")
    b.axhline(0, lw=.55, color=GRAY)
    b.set(xlabel="Signed order parameter", ylabel=r"$\Phi_\gamma(m)$", ylim=(-1.82, .85))
    legend(b, title=r"$\gamma$", title_fontsize=7, loc="upper center", ncols=5, columnspacing=.7)
    inner = inset(b, [.49, .14, .38, .25], r"$\theta$", r"$\rho$")
    inner.plot(d["theta"], d["rho"], color=BLUE, lw=1)
    inner.set_xticks([0., np.pi, 2*np.pi], ["0", r"$\pi$", r"$2\pi$"])
    inner.set_yticks([0, .3])
    c.plot(d["gamma"], d["m"], color=BLUE, label="Circle")
    for curve, color in zip(d["potts"], PALETTE[1:]):
        g, jump = curve["threshold"], curve["jump"]
        c.plot(np.r_[0, g, curve["gamma"]], np.r_[0, 0, curve["m"]], c=color, label=f"Potts $q={curve['q']}$")
        c.scatter([g], [jump], s=9, c=color, zorder=4)
    c.axvline(d["potts_spinodal"], color=GRAY, lw=.8, ls="--")
    c.text(.54, .18, "Potts spinodal", color=GRAY, fontsize=6.5)
    c.set(xlabel=r"Selection strength $\gamma$", ylabel="Order parameter", xlim=(0, 2.3), ylim=(-.06, 1.27))
    zoom = inset(c, [.63, .12, .32, .22], r"$\gamma$")
    for curve, color in zip(d["potts"], PALETTE[1:]):
        g = curve["threshold"]
        zoom.plot(np.r_[0, g, curve["gamma"]], np.r_[0, 0, curve["m"]], c=color, lw=.9)
    zoom.axvline(d["potts_spinodal"], color=GRAY, lw=.65, ls="--")
    zoom.set(xlim=(.35, .52), ylim=(0, .81), xticks=[.4, .5], yticks=[0, .5])
    legend(c, loc="upper center", ncols=2)
    g1, g2 = d["tier_critical"]
    p.axvspan(g1, g2, color=BLUE, alpha=.06)
    p.axvspan(g2, 5, color=GREEN, alpha=.07)
    for g in (g1, g2):
        p.axvline(g, color=GRAY, lw=.8, ls="--")
    for j, y in enumerate(d["tier_m"]):
        p.plot(d["tier_gamma"], y, color=(BLUE, GREEN)[j], label=f"$m_{j+1}$")
    for x, label in zip([g1/2, (g1+g2)/2, (g2+5)/2],
                        ["Disordered", "Coarse only", "Both ordered"]):
        p.text(x, .92, label, ha="center", fontsize=7)
    p.set(xlabel=r"Selection strength $\gamma$", ylabel="Marginal order", xlim=(0, 5), ylim=(-.04, 1))
    legend(p, loc="center left")
    save(fig, "1_config_crystallization")


def figure_two(d):
    fig, (a, b, c, p) = panel_layout([
        "Möbius map and spectral trajectories", "Distinct pruning scales",
        "Information retained and input cost", "Continuous flow and information decay",
    ])
    for cutoff, y in zip(d["cutoffs"], d["maps"]):
        a.plot(d["flow_grid"], y, label=rf"$\lambda={cutoff:.2f}$")
    a.plot([0, 1], [0, 1], color=GRAY, ls=":", lw=.9)
    a.scatter([0, 1], [0, 1], c="#253240", s=12, zorder=4)
    a.text(.03, .04, "IR", fontsize=7)
    a.text(.90, .978, "UV", fontsize=7, ha="right")
    a.set(xlabel=r"Input squared correlation $s$", ylabel=r"$T_\lambda(s)$", ylim=(-.035, 1.06))
    legend(a, loc="lower right")
    i = inset(a, [.15, .49, .35, .46], r"Step $\ell$", r"$s_\ell$")
    for j, trajectory in enumerate(d["trajectories"]):
        i.plot(d["trajectory_steps"], trajectory, color=PALETTE[j % len(PALETTE)], lw=.85)
    i.set(ylim=(0, 1), xticks=[0, 4, 8], yticks=[0, 1])
    dimension = d["dimensions"]
    b.plot(dimension, d["depth"]["Power law"], label=r"$1-1/(k+2)$")
    b.plot(dimension, d["log_prediction"], ls="--", color=GRAY, label="Log prediction")
    for j, name in enumerate(d["depth_names"][1:]):
        b.plot(dimension, d["depth"][name], ls=("--", "-.", ":")[j], lw=1.3,
               color=PALETTE[j+1], label=r"$1/(1+0.2k^{" + name.split("=")[-1] + "})$")
    b.plot(dimension, d["exchangeable_with_terminal"], color=GRAY, ls=":", label="Flat incl. extinction")
    b.set(xscale="log", xlabel="Dimension $d$", ylabel="Number of strict drops", ylim=(-.9, 24))
    legend(b, loc="upper left", ncols=2, columnspacing=.8)
    x = np.asarray(d["information_steps"])
    c.plot(np.r_[0,x], np.r_[d["initial_relevance"],d["relevant"]], color=BLUE,
           marker="o", ms=2.5, label=r"$I(Y_\ell;E)$")
    c.plot(x, d["input_cost"], color=ORANGE, marker="s", ms=2.5, label=r"$I(Y_\ell;X)$")
    c.set(xlabel=r"Step $\ell$", ylabel="Mutual information (nats)", xlim=(-.2, 12.25))
    legend(c, loc="upper right")
    i = inset(c, [.60, .48, .34, .30], r"Step $\ell$", "Modes")
    i.plot(np.r_[0,x], np.r_[256,d["counts"]], color=GREEN, lw=.9)
    i.set(xticks=[0, 6, 12], yticks=[0, 256])
    for s, y, samples in zip(d["initial_modes"], d["continuous_modes"], d["sampled_modes_16"]):
        p.plot(d["t"], y, label=fr"$s_0={s:.2f}$")
        p.plot(d["t"][::12], samples[::12], "o", color=p.lines[-1].get_color(), mfc="white", ms=2.8)
    p.set(xlabel=r"Flow time $t$", ylabel="Squared correlation", ylim=(-.035, 1.12))
    legend(p, loc="upper left", ncols=3, columnspacing=.9)
    i = inset(p, [.59, .29, .35, .39], "$t$", "$C(t)$ (nats)")
    i.plot(d["t"], d["c_function"], color=VIOLET, lw=1)
    i.set(xticks=[0, 3, 6], yticks=[0, 500])
    save(fig, "2_emergent_rg")


def figure_three(d):
    fig, (a, b, c, p) = panel_layout([
        "Exact conditional decomposition", "Approximate actions and conditional errors",
        "Four-state temperature crossover", "Myopic selection of coarse maps",
    ])
    x = np.arange(1, len(d["exact"])+1)
    top = np.array([row["top"] for row in d["exact"]])
    max_gap = max(sum(row["gaps"]) for row in d["exact"])
    lo = min(top)-.25*max_gap
    a.bar(x, top-lo, bottom=lo, color="#C7D4E3", width=.74, label=r"$\mathcal{F}_L^*$")
    bottom = top.copy()
    for l in range(len(x)):
        gaps = [row["gaps"][l] if len(row["gaps"]) > l else 0 for row in d["exact"]]
        a.bar(x, gaps, bottom=bottom, width=.74, color=plt.cm.Blues(.38+.07*l),
              label="Conditional gaps" if l == 0 else None)
        bottom += gaps
    a.plot(x, [row["free_energy"] for row in d["exact"]], "k.", ms=4, label=r"Direct $\mathcal{F}_0$")
    a.set(xlabel="Depth $L$", ylabel="Free energy (zoomed)", ylim=(lo, max(bottom)+.07), xticks=x)
    legend(a, loc="upper left")
    x = np.arange(1, len(d["approximate"])+1)
    b.plot(x, [row["error"] for row in d["approximate"]], "o-", ms=3, label="Actual suboptimality")
    b.plot(x, [row["bound"] for row in d["approximate"]], "s--", ms=3, label=r"$2\sum e_\ell+\sum\eta_\ell$")
    b.set(xlabel="Depth $L$", ylabel="Free-energy units", ylim=(0, None), xticks=[1, 2, 4, 6, 8, 10])
    legend(b, loc="upper left")
    c.plot(d["beta"], d["branch0"], color=GRAY, ls="--", label=r"Fiber $y=0$")
    c.plot(d["beta"], d["branch1"], color=BLUE, label=r"Fiber $y=1$")
    c.axvline(d["beta_cross"], color=GRAY, ls=":", lw=.8)
    c.plot([1], [d["beta1_branch1"]], "o", color=ORANGE, ms=4, label=r"$\beta=1$")
    c.set(xscale="log", xlabel=r"Inverse temperature $\beta$", ylabel="Effective fiber action")
    legend(c, loc="upper right")
    g = d["gaussian"]
    p.plot(g["coupling"], g["joint"], color=GREEN, label="Joint Gaussian")
    p.plot(g["coupling"], g["greedy"], color=ORANGE, ls="--", label="Greedy Gaussian")
    p.set(xlabel=r"Gaussian coupling $\rho$", ylabel="Terminal information (nats)", ylim=(.045, .32))
    legend(p, loc="upper left")
    i = inset(p, [.15, .23, .38, .34], "", "Bit accuracy")
    i.bar([0, 1], d["bit_scores"][1], color=[ORANGE, GREEN], width=.63)
    i.set(xticks=[0, 1], xticklabels=["Greedy", "Joint"], yticks=[.5, 1.], ylim=(0, 1.13))
    p.text(.026, .065, "Diagonal composition gap = 0", fontsize=6.6, color=GRAY)
    save(fig, "3_greedy_vs_global")


def figure_four(kernels, rg, opt):
    fig, (a, b, c, p) = panel_layout([
        "Equilibrium branches by kernel", "Free-energy gain at onset",
        "Spectral robustness and its limits", "Gibbs, Bellman and mean-field values",
    ])
    styles = ["-", "--", "-.", ":"]
    for j, (name, r) in enumerate(kernels.items()):
        color = PALETTE[j]
        x, m = r["drive"], r["m"]
        if "jump" in r:
            index = np.searchsorted(x, 1.)
            x, m = np.insert(x,index,1.), np.insert(m,index,0.)
        a.plot(x, m, color=color, ls=styles[j], label=name)
        b.plot(r["scaling_excess"], r["scaling_gap"], color=color, ls=styles[j],
               label=name + (r" ($\sim\delta$)" if "jump" in r else r" ($\sim\delta^2$)"))
    a.axvline(1, ymax=.61, color=GRAY, lw=.65, ls=":")
    a.set(xlabel=r"Rescaled strength $\gamma/\gamma_c$", ylabel="Order parameter")
    legend(a, loc="upper left")
    b.set(xscale="log", yscale="log", xlabel=r"Excess strength $\gamma-\gamma_c$",
          ylabel=r"$\Phi_\gamma(m)-\Phi_\gamma(0)$", ylim=(8e-9, .15))
    legend(b, loc="upper left")
    for j, name in enumerate(rg["robustness_names"]):
        c.plot(rg["dimensions"], rg["depth"][name], color=PALETTE[j], ls=styles[j], label=name)
    c.set(xscale="log", xlabel="Dimension $d$", ylabel="Nonterminal pruning scales", ylim=(-9, 43))
    legend(c, loc="upper left", ncols=2, columnspacing=.7)
    i = inset(c, [.70, .145, .27, .18], "$t$")
    for j, name in enumerate(rg["robustness_names"]):
        i.plot(rg["t"], rg["robustness_information"][name], c=PALETTE[j], ls=styles[j], lw=.85)
    i.set(xticks=[0, 3, 6])
    i.yaxis.set_major_locator(MaxNLocator(3))
    rows = opt["exact"]
    x = np.arange(1, len(rows)+1)
    for key, name in [("optimal", "Gibbs"), ("bellman", "Bellman"), ("mean_field", "Mean field")]:
        p.plot(x, [row[key] for row in rows], "o-", ms=3, label=name)
    i = inset(p, [.55, .275, .38, .20], "Depth", "Gap")
    i.plot(x, [row["mean_field"]-row["optimal"] for row in rows], color=GREEN, lw=1)
    i.set(xticks=[1, 4, 8])
    i.yaxis.set_major_locator(MaxNLocator(3))
    p.set(xlabel="Depth $L$", ylabel="Action or free energy", xticks=x, ylim=(-2.72, -.95))
    legend(p, loc="upper right", ncols=3, columnspacing=.8)
    save(fig, "4_universality_robustness")


def encode(obj):
    if isinstance(obj, np.ndarray):
        return obj.tolist()
    if isinstance(obj, np.generic):
        return obj.item()
    raise TypeError(type(obj).__name__)


def main():
    config = crystallization_data()
    rg = renormalization_data()
    opt = optimization_data()
    kernels = robustness_data()
    data = {"crystallization": config, "rg": rg, "optimization": opt, "kernels": kernels}
    (ROOT/"experiments").mkdir(exist_ok=True)
    (ROOT/"paper"/"figures").mkdir(exist_ok=True)
    output = ROOT/"experiments"/"multiscale_variational_results.json"
    output.write_text(json.dumps(data, default=encode, indent=2, sort_keys=True, allow_nan=False)+"\n",
                      encoding="utf-8")
    with plt.rc_context(STYLE):
        figure_one(config)
        figure_two(rg)
        figure_three(opt)
        figure_four(kernels, rg, opt)


if __name__ == "__main__":
    main()
