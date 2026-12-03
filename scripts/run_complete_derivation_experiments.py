#!/usr/bin/env python3
"""Reproduce Phase B with NumPy, SciPy, NetworkX and Matplotlib."""

import json
import math
import os
from pathlib import Path
import tempfile
from time import perf_counter

os.environ.setdefault("MPLCONFIGDIR", str(Path(tempfile.gettempdir()) / "law-selection-mpl"))
for variable in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS",
                 "BLIS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[variable] = "1"

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import networkx as nx
import numpy as np
import scipy
from scipy import interpolate, linalg, sparse, special, stats
from scipy.sparse.csgraph import connected_components


ROOT = Path(__file__).resolve().parents[1]
SEED = 6052026
BLUE, ORANGE, GREEN, MAGENTA, GOLD, GRAY = (
    "#0072B2", "#C64E00", "#007C60", "#9F4B7B", "#786329", "#525863",
)
DARK = "#181C23"


def rng(*stream):
    return np.random.default_rng(np.random.SeedSequence([SEED, *stream]))


def mean_ci(values):
    mean = values.mean(axis=0)
    halfwidth = stats.t.ppf(.975, len(values) - 1) * stats.sem(values, axis=0)
    return mean, np.stack((mean - halfwidth, mean + halfwidth), axis=-1)


def quenched_order(n, b, gamma, degree, n_graphs, burn, sweeps, graph_rng, spin_rng):
    """Embedded Ising multicluster updates for the original circle kernel.

    Conditional on the projections perpendicular to a random reflection axis
    and the projection magnitudes along it, the signs are ferromagnetic Ising
    variables. A like-sign bond opens with probability 1 - K_flipped/K_same.
    Connected components can then be reflected independently with probability 1/2.
    """
    m = (n * degree // 2) if degree is not None else math.floor(gamma * n)
    pairs = np.column_stack(np.triu_indices(n, 1))
    edges = []
    for g in range(n_graphs):
        if degree is None:
            chosen = pairs[graph_rng.choice(len(pairs), size=m, replace=False)]
        else:
            graph = nx.random_regular_graph(degree, n, seed=int(graph_rng.integers(2**32)))
            chosen = np.array(sorted(tuple(sorted(edge)) for edge in graph.edges()))
        edges.append(chosen + g * n)
    endpoints = np.concatenate(edges)
    # Interleave independent hot and cold starts, with graphs sampled iid.
    starts = 2 * np.pi * spin_rng.random((n_graphs, n))
    starts[1::2] = 0
    x, y = np.cos(starts).ravel(), np.sin(starts).ravel()
    first, second = endpoints.T
    total = n_graphs * n
    samples = np.empty((sweeps, n_graphs))
    for sweep in range(burn + sweeps):
        axes = 2 * np.pi * spin_rng.random(n_graphs)
        c, s = np.cos(axes).repeat(n), np.sin(axes).repeat(n)
        projection = c * x + s * y
        product = projection[first] * projection[second]
        kernel = 1 + b * (x[first] * x[second] + y[first] * y[second])
        active = spin_rng.random(len(first)) * kernel < 2 * b * product
        bonds = sparse.csr_matrix(
            (np.ones(active.sum(), dtype=np.int8), (first[active], second[active])),
            shape=(total, total),
        )
        components, labels = connected_components(bonds, directed=False)
        delta = -2 * projection * (spin_rng.random(components)[labels] < .5)
        x += c * delta
        y += s * delta
        if sweep >= burn:
            samples[sweep - burn] = (x.reshape(n_graphs, n).mean(axis=1)**2
                                     + y.reshape(n_graphs, n).mean(axis=1)**2)

    graph_means = samples.mean(axis=0)
    mean, interval = mean_ci(graph_means)
    early, late = np.split(samples, 2)
    split, split_ci = mean_ci((early - late).mean(axis=0))
    return dict(n=n, M=m, gamma=gamma, realized_gamma=m/n, degree=degree,
                m2=mean, m2_ci95=interval, graph_m2=graph_means,
                chi=n*mean, inverse_chi=1/(n*mean), inverse_chi_ci95=1/(n*interval[::-1]),
                early_minus_late_m2=split, early_minus_late_m2_ci95=split_ci)


def graph_experiment():
    b = .8
    gammas = (.4, .6, .8, 1., 1.15, 1.25, 1.35, 1.5, 1.75, 2., 2.2, 2.4)
    degrees = (2, 3, 4, 5)
    graphs, burn, sweeps = 32, 180, 640
    er, regular = [], []
    for n in (256, 512):
        for family, parameters, rows in ((0, gammas, er), (1, degrees, regular)):
            for i, parameter in enumerate(parameters):
                degree = parameter if family else None
                gamma = parameter / 2 if family else parameter
                row = quenched_order(n, b, gamma, degree, graphs, burn, sweeps,
                                     rng(1, n, family, i, 0), rng(1, n, family, i, 1))
                root_degree = degree if family else 2*row["realized_gamma"]
                branching = (degree - 1) if family else root_degree
                mass = 1 - branching*b/2
                row["bethe_branch_inverse_chi"] = mass if mass > 0 else None
                row["bethe_vertex_inverse_chi"] = mass/(mass + root_degree*b/2) if mass > 0 else None
                rows.append(row)
    return dict(b=b, graphs_per_point=graphs, burn_sweeps=burn, measured_sweeps=sweeps,
                estimator="Student t interval over graph means, inverted for inverse chi",
                regular_model="NetworkX simple random regular graphs",
                er_gamma_critical=1/b, regular_gamma_critical=1/b+.5,
                regular_degree_critical=1+2/b, gamma_critical_shift=.5,
                er=er, regular=regular)


def tree_draws(shape, b, generator):
    """Draw independent edge increments with Haar density 1 + b cos(delta)."""
    draws = generator.uniform(-np.pi, np.pi, shape)
    rejected = generator.random(shape) * (1+b) > 1+b*np.cos(draws)
    while np.any(rejected):
        candidates = generator.uniform(-np.pi, np.pi, rejected.sum())
        draws[rejected] = candidates
        rejected[rejected] = generator.random(len(candidates)) * (1+b) > 1+b*np.cos(candidates)
    return draws


def tree_experiment():
    grid = 2*np.pi*np.arange(64)/64
    length = np.arange(1, 9)
    trees, draws = 16, 4096
    rows = []
    for i, b in enumerate((.6, .8, .95)):
        generator = rng(2, i)
        transfer = (1+b*np.cos(grid[:, None]-grid))/len(grid)
        direct_samples, edge_samples, quadrature, parents_list = [], [], [], []
        for _ in range(trees):
            # Keep vertices 0..8 on the measured path and attach random
            # subtrees by adding each new vertex to a uniform earlier vertex.
            parents = np.r_[np.arange(8), generator.integers(np.arange(9, 25))]
            parents_list.append(parents)
            increments = tree_draws((draws, len(parents)), b, generator)
            phases = np.empty((draws, len(parents)+1))
            phases[:, 0] = generator.uniform(-np.pi, np.pi, draws)
            for vertex, parent in enumerate(parents, 1):
                phases[:, vertex] = phases[:, parent] + increments[:, vertex-1]
            direct_samples.append(np.cos(phases[:, 1:9] - phases[:, :1]))
            edge_samples.append(np.cos(increments[:, :8]))

            branch_mass = np.ones((len(parents)+1, len(grid)))
            for vertex in range(len(parents), 8, -1):
                branch_mass[parents[vertex-1]] *= transfer @ branch_mass[vertex]
            path = np.diag(branch_mass[0])
            values = []
            observable = np.cos(grid[:, None] - grid)
            for vertex in range(1, 9):
                path = (path @ transfer) * branch_mass[vertex]
                values.append(np.sum(path * observable) / path.sum())
            quadrature.append(values)
        edge_samples = np.concatenate(edge_samples)
        direct_samples = np.concatenate(direct_samples)
        # Independence of tree edge increments gives an unbiased product
        # estimator, with much smaller noise on long paths than raw endpoints.
        edge_mean = edge_samples.mean(axis=0)
        edge_se2 = edge_samples.var(axis=0, ddof=1) / len(edge_samples)
        mean = np.cumprod(edge_mean)
        se = np.sqrt(np.cumprod(edge_mean**2)-np.cumprod(edge_mean**2-edge_se2))
        exact = (b/2)**length
        error = np.max(np.abs(np.asarray(quadrature)-exact))
        assert error < 1e-14
        rows.append(dict(b=b, lengths=length, exact=exact, product_estimate=mean,
                         product_se=se, standardized_error=(mean-exact)/se,
                         direct_endpoint_mean=direct_samples.mean(axis=0),
                         direct_endpoint_se=stats.sem(direct_samples, axis=0),
                         quadrature=np.mean(quadrature, axis=0), quadrature_max_error=error,
                         parents=parents_list))
    return dict(trees_per_b=trees, samples_per_tree=draws, quadrature_nodes=len(grid), rows=rows)


def haar_m2_log_moments(n, max_power):
    """Haar moment E[m^(2k)] from [z^k] I0(2 sqrt(z))^n (log domain)."""
    k = np.arange(max_power+1)
    factorial = special.gammaln(k+1)
    offsets = k[:, None]-k
    factors = np.where(offsets >= 0, -2*factorial[np.maximum(offsets, 0)], -np.inf)
    coefficients = -2*factorial
    for _ in range(n-1):
        coefficients = special.logsumexp(factors + coefficients, axis=1)
    return coefficients + 2*(factorial - k*np.log(n))


def annealed_order(log_moments, m, constant, coefficient):
    """Compute the first moment of m² under (constant + coefficient*m²)^M."""
    k = np.arange(m+1)
    terms = (special.gammaln(m+1)-special.gammaln(k+1)-special.gammaln(m-k+1)
             +(m-k)*np.log(constant) + k*np.log(coefficient))
    return np.exp(special.logsumexp(terms + log_moments[1:m+2])
                  -special.logsumexp(terms + log_moments[:m+1]))


def comparator_experiment():
    n, b = 32, .65
    graphs, burn, sweeps = 96, 220, 900
    gammas = np.arange(1, 6.01, .5)
    moments = haar_m2_log_moments(n, int(n*max(gammas))+1)
    rows = []
    for i, gamma in enumerate(gammas):
        row = quenched_order(n, b, gamma, None, graphs, burn, sweeps,
                             rng(3, i, 0), rng(3, i, 1))
        m = row["M"]
        distinct = annealed_order(moments, m, (1-b/(n-1))/2, b*n/(2*(n-1)))
        replacement = annealed_order(moments, m, .5, b/2)
        gap = abs(row["m2"] - replacement)
        row.update(annealed_distinct_pair_m2=distinct, annealed_with_replacement_m2=replacement,
                   distinct_minus_quenched=distinct-row["m2"],
                   replacement_minus_quenched=replacement-row["m2"],
                   absolute_gap_reduction=gap - abs(row["m2"]-distinct))
        rows.append(row)
    original = sum(abs(row["replacement_minus_quenched"]) for row in rows)
    remaining = sum(abs(row["distinct_minus_quenched"]) for row in rows)
    return dict(n=n, b=b, graphs_per_point=graphs, burn_sweeps=burn, measured_sweeps=sweeps,
                mean_absolute_gap_with_replacement=original/len(rows),
                mean_absolute_gap_distinct_pair=remaining/len(rows),
                fraction_absolute_gap_closed=1-remaining/original, rows=rows)


def witten_spectrum(h, cutoff):
    # Real symmetric matrix in the complex exponential basis k = -cutoff..cutoff.
    # V = h²/8 - (h/2) cos(theta) - (h²/8) cos(2 theta).
    k = np.arange(-cutoff, cutoff+1)
    bands = np.diag(k*k+h*h/8)
    for offset, value in ((1, -h/4), (2, -h*h/16)):
        diagonal = np.diag(np.full(len(k)-offset, value), offset)
        bands += diagonal + diagonal.T
    return linalg.eigh(bands, driver="evd", check_finite=False)[0][:8]


def normalized_weights(theta, epsilon, alpha):
    weight = np.exp((np.cos(theta[:, None]-theta)-1)/epsilon)
    density_factor = weight.sum(axis=1)**(-alpha)
    weight *= density_factor[:, None] * density_factor
    return weight, weight.sum(axis=1)


def graph_eigensystem(theta, epsilon):
    weight, degree = normalized_weights(theta, epsilon, .5)
    inv = 1/np.sqrt(degree)
    symmetric = weight * (inv[:, None] * inv)
    n = len(theta)
    top, vectors = linalg.eigh(symmetric, subset_by_index=(n-8, n-1),
                               check_finite=False, driver="evr")
    values = 2/epsilon*(1-top[::-1])
    residual = abs(values[0])
    vectors = vectors[:, ::-1]
    ground = vectors[:, 0] * np.sign(vectors[:, 0].sum())
    stationary = np.sqrt(degree/degree.sum())
    assert residual < 1e-12
    assert np.max(np.abs(ground-stationary)) < 1e-12
    assert np.all(np.diff(values) >= 0) and values[1] > 0
    values[0] = 0.0
    return values, ground, residual


def scaling_check(h):
    """Periodic quadrature for L cos(theta) and L sin(theta) at both drifts."""
    theta = 2*np.pi*np.arange(1024)/1024
    density = np.exp(h*np.cos(theta))
    functions = np.column_stack((np.cos(theta), np.sin(theta)))
    derivatives = np.column_stack((-np.sin(theta), np.cos(theta)))
    rows = []
    for epsilon in (.04, .02, .01, .005, .0025, .00125):
        weight = np.exp((np.cos(theta[:, None]-theta)-1)/epsilon)
        raw_degree = weight @ density
        for alpha in (0., .5):
            adjusted_density = density * raw_degree**(-alpha)
            action = 2/epsilon * (functions - (weight @ (adjusted_density[:, None]*functions))
                                   / (weight @ adjusted_density)[:, None])
            drift = 2*(1-alpha)
            exact = functions + drift*h*np.sin(theta)[:, None]*derivatives
            wrong = functions + (3-drift)*h*np.sin(theta)[:, None]*derivatives
            rows.append(dict(epsilon=epsilon, alpha=alpha, drift_factor=drift,
                             max_error=np.max(abs(action-exact)),
                             other_drift_max_error=np.max(abs(action-wrong))))
        # Under Haar, the kernel has the exact mode multiplier I_k(1/eps)/I_0(1/eps).
        haar_one = 2/epsilon*(1-special.ive(1, 1/epsilon)/special.ive(0, 1/epsilon))
        assert abs(haar_one-1) < epsilon
    assert max(row["max_error"] for row in rows[-2:]) < .019
    return rows


def geometry_experiment():
    h = 2.
    continuum = witten_spectrum(h, 24)
    truncation_check = np.max(abs(continuum-witten_spectrum(h, 32)))
    assert truncation_check < 1e-11
    assert abs(continuum[0]) < 1e-12
    continuum[0] = 0.
    rows, iid_rows = [], []
    replicates = 24
    grid = np.linspace(-np.pi, np.pi, 8193)
    cdf = stats.vonmises.cdf(grid, h)
    cdf[0], cdf[-1] = 0., 1.
    inverse_cdf = interpolate.PchipInterpolator(cdf, grid)
    test_quantiles = np.linspace(0, 1, 8195)
    sampling_error = np.max(abs(stats.vonmises.cdf(inverse_cdf(test_quantiles), h)
                                - test_quantiles))
    assert sampling_error < 1e-10
    for n in (256, 512, 1024):
        # Independent uniform jitter in probability strata, randomly assigned
        # to vertices. Each vertex has the von Mises marginal and the joint
        # law is exchangeable. No vertex ordering enters the weight matrix.
        epsilon = .06*(256/n)**1.05
        generator = rng(4, n, 1)
        samples = inverse_cdf(np.array([
            (generator.permutation(n)+generator.random(n))/n for _ in range(replicates)
        ]))
        spectra, ground_errors, zero_residuals = [], [], []
        for theta in samples:
            values, ground, residual = graph_eigensystem(theta, epsilon)
            spectra.append(values)
            zero_residuals.append(residual)
            # Convert the counting-measure eigenvector to Lebesgue amplitude.
            # An iid sample represents a cell of length 1/(n*rho(theta_i)).
            density = np.exp(h*np.cos(theta))/(2*np.pi*special.i0(h))
            empirical = ground*np.sqrt(n*density)
            ground_errors.append(np.sqrt(np.mean((empirical/np.sqrt(density)-1)**2)))
        mean, ci = mean_ci(np.array(spectra))
        rows.append(dict(n=n, epsilon=epsilon, eigenvalues=mean, eigenvalues_ci95=ci,
                         replicate_eigenvalues=spectra, abs_error=abs(mean-continuum),
                         rmse=np.linalg.norm(mean-continuum)/np.sqrt(len(continuum)),
                         numerical_zero_max_residual=max(zero_residuals),
                         ground_state_relative_l2_errors=ground_errors))
        # IID draws need a wider kernel to bridge occasional low-density gaps.
        iid_epsilon = .06*(256/n)**.3
        iid = rng(4, n).vonmises(0, h, size=(replicates, n))
        iid_spectra = np.array([graph_eigensystem(theta, iid_epsilon)[0] for theta in iid])
        iid_mean, iid_ci = mean_ci(iid_spectra)
        iid_rows.append(dict(n=n, epsilon=iid_epsilon, eigenvalues=iid_mean,
                             eigenvalues_ci95=iid_ci, replicate_eigenvalues=iid_spectra,
                             abs_error=abs(iid_mean-continuum),
                             rmse=np.linalg.norm(iid_mean-continuum)/np.sqrt(len(continuum))))
    theta = samples[0]
    values, ground, _ = graph_eigensystem(theta, epsilon)
    permutation = generator.permutation(n)
    permuted_values, permuted_ground, _ = graph_eigensystem(theta[permutation], epsilon)
    spectrum_error = np.max(abs(values-permuted_values))
    permutation_error = np.max(abs(ground[permutation]-permuted_ground))
    assert spectrum_error < 1e-11 and permutation_error < 1e-11
    return dict(h=h, alpha=.5, replicates=replicates, continuum_eigenvalues=continuum,
                haar_eigenvalues=((np.arange(8)+1)//2)**2,
                continuum_cutoff=24, continuum_cutoff_max_difference=truncation_check,
                normalization_check=scaling_check(h), rows=rows,
                sampling="Randomly permuted inverse-CDF stratified von Mises draws",
                inverse_cdf_probability_max_error=sampling_error,
                iid_control=dict(sampling="Independent von Mises draws", rows=iid_rows),
                permutation_eigenvalue_max_error=spectrum_error,
                permutation_ground_max_error=permutation_error,
                ground_samples=dict(theta=theta, amplitude=ground*np.sqrt(
                    n*np.exp(h*np.cos(theta))/(2*np.pi*special.i0(h)))))


def os_experiment():
    d = 12
    eye = np.eye(d)
    shift = np.roll(eye, 1, axis=0)
    transfer = .60*eye + .13*(shift+shift.T) + .14/d
    weights = np.exp(.62*np.cos(2*np.pi*np.arange(d)/d))
    weighted = transfer * np.sqrt(weights[:, None]*weights)
    spectrum, vectors = linalg.eigh(weighted, driver="evd")
    assert np.min(linalg.eigvalsh(transfer)) > 0 and np.min(spectrum) > 0
    assert np.max(abs(transfer.sum(axis=1)-1)) < 1e-14
    # QR removes the last few ulps of loss of orthogonality. Check the eigenpair
    # residual after this operation before forming the evolutions.
    vectors, _ = linalg.qr(vectors)
    eigenpair_error = np.max(abs(weighted @ vectors - vectors*spectrum))
    assert eigenpair_error < 1e-14
    normalized = spectrum/spectrum[-1]
    energy = -np.log(normalized)
    psi_initial = eye[0]
    state_weights = (vectors.T @ psi_initial)**2
    time = np.linspace(0, 8, 161)
    def phase(t):
        return np.exp(-1j*np.asarray(t)[..., None]*energy)

    def unitary(t):
        return (vectors * phase(t)[..., None, :]) @ vectors.T

    evolution = unitary(time)
    unitary_error = np.max(np.linalg.norm(evolution.conj().swapaxes(-1, -2) @ evolution-eye,
                                         axis=(-2, -1)))
    # Form every pair on the displayed grid, including sums up to 16.
    group_error = max(np.max(np.linalg.norm(unitary(t+time)-current @ evolution, axis=(-2, -1)))
                      for t, current in zip(time, evolution))
    step = np.arange(9)
    normalized_transfer = weighted/spectrum[-1]
    direct = np.array([np.linalg.matrix_power(normalized_transfer, int(k)) for k in step])
    euclidean_error = max(np.linalg.norm(direct[k+l]-direct[k] @ direct[l])
                          for k in step for l in step if k+l <= step[-1])
    assert max(unitary_error, group_error, euclidean_error) < 1e-14

    # EndogenousGeometryAndOS.lean uses T = J/2, W_1 = J and W_2 = I.
    cross_time_transfer = np.full((2, 2), .5)
    w1, w2 = np.ones((2, 2)), np.eye(2)
    m1 = cross_time_transfer*w1
    m2 = (cross_time_transfer @ cross_time_transfer)*w2
    defect = np.linalg.norm(m2-m1 @ m1)
    cross_eigenvalues = linalg.eigvalsh(np.array([m1, m2]))
    assert np.min(cross_eigenvalues) >= 0 and defect == np.sqrt(.5)
    return dict(d=d, transfer=transfer, weights=weights, weighted_transfer=weighted,
                transfer_eigenvalues=spectrum, normalized_eigenvalues=normalized, energy=energy,
                eigenpair_max_error=eigenpair_error, psi_initial=psi_initial, time=time,
                unitary_return=abs(phase(time) @ state_weights)**2, step=step,
                euclidean_return=direct[:, 0, 0], euclidean_interpolant=normalized**time[:, None] @ state_weights,
                unitarity_max_error=unitary_error, unitary_group_max_error=group_error,
                euclidean_semigroup_max_error=euclidean_error,
                non_markov=dict(transfer=cross_time_transfer, weights=[w1, w2], cut_matrices=[m1, m2],
                                cut_eigenvalues=cross_eigenvalues, semigroup_defect=defect))


def plot_style():
    # Match the palette and typography of ls_fig1 through ls_fig5.
    mpl.rcParams.update({
        "font.family": "serif", "font.serif": ["STIXGeneral"], "mathtext.fontset": "stix",
        "font.size": 10, "axes.titlesize": 11.25, "axes.labelsize": 10.5,
        "xtick.labelsize": 9, "ytick.labelsize": 9, "legend.fontsize": 8.5,
        "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": .65,
        "axes.labelcolor": DARK, "axes.edgecolor": "#666A70", "text.color": DARK,
        "xtick.color": DARK, "ytick.color": DARK, "grid.color": "#D8DADF",
        "grid.linewidth": .55, "axes.axisbelow": True, "lines.linewidth": 1.65,
        "legend.frameon": False, "legend.handlelength": 2.05, "legend.columnspacing": .9,
        "legend.labelspacing": .35, "pdf.fonttype": 42, "path.simplify": False,
        "axes.formatter.use_mathtext": True,
    })


def interval_plot(ax, rows, x_key, y_key, ci_key, **kwargs):
    values = np.array([row[y_key] for row in rows])
    ci = np.array([row[ci_key] for row in rows])
    x = [row[x_key] for row in rows]
    return ax.errorbar(x, values, yerr=[values-ci[:, 0], ci[:, 1]-values],
                       capsize=1.9, elinewidth=.8, mew=.75, ms=3.6, **kwargs)


def plot_graphs(upper, lower, data):
    for color, marker, family in ((BLUE, "o", "er"), (ORANGE, "s", "regular")):
        label = "ER" if family == "er" else "Regular"
        for n, style, fill in ((256, "--", "white"), (512, "-", color)):
            rows = [row for row in data[family] if row["n"] == n]
            options = dict(color=color, marker=marker, linestyle=style, mfc=fill)
            interval_plot(upper, rows, "realized_gamma", "m2", "m2_ci95",
                          label=rf"{label}, $n={n}$", **options)
            interval_plot(lower, rows, "realized_gamma", "inverse_chi",
                          "inverse_chi_ci95", **options)
    er, reg = data["er_gamma_critical"], data["regular_gamma_critical"]
    for ax in (upper, lower):
        ax.axvline(er, color=BLUE, ls=":", lw=.85, alpha=.8)
        ax.axvline(reg, color=ORANGE, ls=":", lw=.85, alpha=.8)
        ax.set_xlim(.33, 2.6)
    upper.text(er-.035, .44, "1.25", color=BLUE, ha="right", va="top", fontsize=9)
    upper.text(reg+.035, .44, "1.75", color=ORANGE, va="top", fontsize=9)
    upper.text(.982, .96, rf"$b={data['b']:g}$", transform=upper.transAxes,
               ha="right", va="top", fontsize=9)
    upper.legend(loc="upper left", ncol=2)
    upper.set(ylabel=r"$\mathbb{E}[m_n^2]$", ylim=(-.022, .71), yticks=[0, .2, .4, .6])
    upper.tick_params(labelbottom=False)

    lower.plot([.4, er], [1-.4*data["b"], 0], color=DARK, ls=":",
               label="ER Bethe")
    gamma = np.linspace(1, reg, 80)
    mass = 1 - (2*gamma-1)*data["b"]/2
    lower.plot(gamma, mass, color=ORANGE, ls=":", lw=1.2, label="Regular, branch")
    lower.plot(gamma, mass/(1+data["b"]/2), color=ORANGE, ls="-.", lw=1.2,
               label="Regular, vertex")
    lower.legend(loc="upper right")
    lower.set(xlabel=r"Edges per vertex $\gamma$", ylabel=r"$\chi_n^{-1}$",
              ylim=(-.022, .8), yticks=[0, .25, .5, .75],
              xticks=[.5, 1, 1.5, 2, 2.5])


def plot_trees(upper, lower, trees, comparators):
    for color, marker, row in zip((BLUE, ORANGE, GREEN), ("o", "s", "^"), trees["rows"]):
        upper.plot(row["lengths"], row["exact"], color=color, label=rf"$b={row['b']:g}$")
        upper.errorbar(row["lengths"], row["product_estimate"], yerr=row["product_se"],
                       color=color, fmt=marker, mfc="white", ms=3.6, mew=.75, capsize=1.8)
    upper.plot([], [], "o", color=DARK, mfc="white", ms=3.6, label="MC ± 1 SE")
    upper.legend(loc="upper right", ncol=2)
    upper.set(yscale="log", ylabel=r"$\langle\cos(\theta_u-\theta_v)\rangle$",
              xlabel=r"Tree distance $\ell$", xticks=np.arange(1, 9),
              xlim=(.72, 8.28), ylim=(4.3e-5, .82), yticks=[1e-4, 1e-3, 1e-2, 1e-1])

    rows = comparators["rows"]
    interval_plot(lower, rows, "gamma", "m2", "m2_ci95",
                  color=BLUE, marker="o", mfc="white", label="Quenched")
    x = [row["gamma"] for row in rows]
    lower.plot(x, [row["annealed_distinct_pair_m2"] for row in rows],
               color=ORANGE, ls="--", label="Distinct pairs")
    lower.plot(x, [row["annealed_with_replacement_m2"] for row in rows],
               color=GRAY, ls=":", label="With replacement")
    lower.legend(loc="upper left")
    lower.text(.982, .07, rf"$b={comparators['b']:g}$", transform=lower.transAxes,
               ha="right", va="bottom", fontsize=9)
    lower.set(ylabel=r"$\mathbb{E}[m_{32}^2]$", xlabel=r"Edges per vertex $M/n$",
              xlim=(.82, 6.18), ylim=(0, .88), yticks=[0, .25, .5, .75])


def plot_geometry(upper, potential, ground, data):
    ranks = np.arange(8)
    upper.plot(ranks, data["continuum_eigenvalues"], color=DARK, ls="-",
               label=rf"Witten, $h={data['h']:g}$")
    upper.plot(ranks, data["haar_eigenvalues"], color=GRAY, ls=":", label="Haar continuum")
    for marker, color, offset, row in zip(("o", "s", "^"), (BLUE, ORANGE, GREEN),
                                          (-.13, 0, .13), data["rows"]):
        ci = row["eigenvalues_ci95"][1:]
        values = row["eigenvalues"][1:]
        upper.errorbar(ranks[1:]+offset, values, yerr=(values-ci[:, 0], ci[:, 1]-values),
                       color=color, elinewidth=.75, fmt=marker, mfc="white", ms=3.8,
                       mew=.75, capsize=1.7, label=rf"Stratified, $n={row['n']}$")
    iid = data["iid_control"]["rows"][-1]
    upper.plot(ranks[1:]+.25, iid["eigenvalues"][1:], ls="", marker="x",
               color=MAGENTA, ms=3.4, label="IID, $n=1024$")
    upper.plot(0, 0, marker=".", color=DARK, ms=5)
    upper.legend(loc="upper left", ncol=2)
    upper.set(xlabel=r"Eigenvalue index $j$", ylabel=r"$\lambda_j$", xticks=ranks,
              xlim=(-.27, 7.44), ylim=(-.8, 18.4), yticks=[0, 4, 8, 12, 16])

    theta = np.linspace(-np.pi, np.pi, 300)
    h = data["h"]
    potential.plot(theta, h*h/4*np.sin(theta)**2-h/2*np.cos(theta), color=MAGENTA)
    potential.axhline(0, color=GRAY, lw=.7, ls=":")
    potential.set(ylim=(-1.2, 1.42), yticks=[-1, 0, 1], ylabel=r"Potential $V_{\rm eff}$")

    sample = data["ground_samples"]
    ground.plot(sample["theta"], sample["amplitude"], ".", color=GREEN, ms=2,
                alpha=.5, label="Graph")
    exact = np.exp(h*np.cos(theta)/2)/np.sqrt(2*np.pi*special.i0(h))
    ground.plot(theta, exact, color=DARK, lw=1.25, label=r"Exact $\sqrt{\rho_h}$")
    ground.set(ylim=(.08, 1.19), yticks=[.2, .5, .8], ylabel="Ground state")
    ground.legend(loc="upper left", handlelength=1.15, borderaxespad=.3)
    for ax in (potential, ground):
        ax.set(xlabel=r"Angle $\theta$", xlim=(-3.34, 3.34), xticks=[-np.pi, 0, np.pi],
               xticklabels=[r"$-\pi$", "$0$", r"$\pi$"])


def plot_os(upper, lower, data):
    upper.plot(data["time"], data["unitary_return"], color=BLUE,
               label=r"$|\langle\psi_0,U_w(t)\psi_0\rangle|^2$")
    upper.plot(data["time"], data["euclidean_interpolant"], color=ORANGE, ls="--",
               label=r"$\langle\psi_0,(T_w/\lambda_{\max})^k\psi_0\rangle$")
    upper.plot(data["step"], data["euclidean_return"], "s", color=ORANGE,
               mfc="white", ms=3.5, mew=.8)
    upper.legend(loc="upper right")
    upper.set(xlabel="Real time $t$ or Euclidean step $k$", ylabel="Return observable",
              xlim=(-.15, 8.15), ylim=(0, 1.075), yticks=[0, .25, .5, .75, 1])

    cross = data["non_markov"]
    m1, m2 = cross["cut_eigenvalues"][:, 0]
    defect = cross["semigroup_defect"]
    for x, value, color in ((0, m1, GREEN), (1, m2, GREEN), (2, defect, MAGENTA)):
        lower.vlines(x, 0, value, color=color, lw=2)
        lower.plot(x, value, "o", color=color, ms=4, clip_on=False)
        lower.annotate(f"{value:.3g}", (x, value), xytext=(0, 5),
                       textcoords="offset points", ha="center", fontsize=9)
    lower.axhline(0, color=GRAY, lw=.7)
    lower.set(ylabel="Eigenvalue or norm", xlim=(-.55, 2.57), ylim=(-.055, .83),
              yticks=[0, .25, .5, .75], xticks=[0, 1, 2],
              xticklabels=[r"$\lambda_{\min}(M_W(1))$", r"$\lambda_{\min}(M_W(2))$",
                           r"$\|M_W(2)-M_W(1)^2\|_F$"])
    lower.set_title("Cross-time observer weight", loc="left", fontsize=9.5, pad=5)


def make_figure(results):
    plot_style()
    fig = plt.figure(figsize=(9.6, 8.25))
    outer = fig.add_gridspec(2, 2, left=.09, right=.967, bottom=.07, top=.95,
                            hspace=.37, wspace=.21)
    a = outer[0, 0].subgridspec(2, 1, height_ratios=(1.08, 1), hspace=.14)
    b = outer[0, 1].subgridspec(2, 1, height_ratios=(1.08, 1), hspace=.48)
    c = outer[1, 0].subgridspec(2, 1, height_ratios=(1.25, 1), hspace=.53)
    d = outer[1, 1].subgridspec(2, 1, height_ratios=(1.25, 1), hspace=.60)
    c_detail = c[1].subgridspec(1, 2, wspace=.52, width_ratios=(1, 1.04))
    titles = ("(a)  Sparse quenched thresholds", "(b)  Tree correlations and annealed order",
              "(c)  Compatibility Laplacian and Witten spectrum", "(d)  Observer-weighted OS reconstruction")
    upper = [fig.add_subplot(grid[0]) for grid in (a, b, c, d)]
    for ax, title in zip(upper, titles):
        ax.set_title(title, loc="left", fontweight="bold", pad=9)
    plot_graphs(upper[0], fig.add_subplot(a[1], sharex=upper[0]), results["sparse_quenched"])
    plot_trees(upper[1], fig.add_subplot(b[1]), results["trees"], results["annealed_comparators"])
    plot_geometry(upper[2], fig.add_subplot(c_detail[0]), fig.add_subplot(c_detail[1]),
                  results["witten_geometry"])
    plot_os(upper[3], fig.add_subplot(d[1]), results["observer_os"])
    for ax in fig.axes:
        ax.grid(axis="y", alpha=.75)
        ax.tick_params(length=3)
    return fig


def serializable(value):
    if isinstance(value, np.ndarray):
        return value.tolist()
    if isinstance(value, np.generic):
        return value.item()
    raise TypeError(type(value).__name__)


def main():
    start = perf_counter()
    results = {"schema_version": 1, "seed": SEED, "numpy_version": np.__version__,
               "scipy_version": scipy.__version__,
               "networkx_version": nx.__version__, "matplotlib_version": mpl.__version__}
    for key, experiment in (
        ("sparse_quenched", graph_experiment), ("trees", tree_experiment),
        ("annealed_comparators", comparator_experiment), ("witten_geometry", geometry_experiment),
        ("observer_os", os_experiment),
    ):
        results[key] = experiment()
        print(f"Computed {key} ({perf_counter()-start:.2f} s elapsed)", flush=True)

    fig = make_figure(results)
    output = ROOT / "paper" / "figures" / "ls_fig6_quenched_witten_os.pdf"
    fig.savefig(output, metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)
    destination = ROOT / "experiments" / "complete_derivation_results.json"
    destination.write_text(json.dumps(results, default=serializable, sort_keys=True,
                                      indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(f"Wrote {destination.relative_to(ROOT)} and {output.relative_to(ROOT)} "
          f"in {perf_counter()-start:.2f} s")


if __name__ == "__main__":
    main()
