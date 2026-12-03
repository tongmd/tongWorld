#!/usr/bin/env python3
"""Reproduce the Phase 2 law-selection experiments and vector figures."""

import json
import math
import os
from pathlib import Path
import tempfile
from functools import lru_cache
from time import perf_counter

# A writable font cache also makes this script runnable in a workspace sandbox.
os.environ.setdefault("MPLCONFIGDIR", str(Path(tempfile.gettempdir()) / "law-selection-mpl"))

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator
import numpy as np
from scipy import integrate, optimize, special, stats


ROOT = Path(__file__).resolve().parents[1]
LOG2 = np.log(2)
COLORS = ("#0072B2", "#C64E00", "#007C60", "#9F4B7B", "#786329", "#525863")
DARK = "#181C23"
SEED = 520261
FIGURES = (
    "fourier_law_selection", "joint_critical_window", "critical_fluctuations",
    "annealed_quenched_robustness", "geometry_clock_rp",
)


def rng(group, stream=0):
    return np.random.default_rng(np.random.SeedSequence([SEED, group, stream]))


def serializable(value):
    if isinstance(value, np.ndarray):
        return value.tolist()
    if isinstance(value, np.generic):
        return value.item()
    raise TypeError(type(value).__name__)


def log_i0(h):
    return np.log(special.i0e(h)) + np.abs(h)


def a1(h):
    return special.i1e(h) / special.i0e(h)


def pure_field(gamma, b=1.0):
    if gamma * b <= 1:
        return 0.0
    return optimize.brentq(
        lambda h: 2 * gamma * b * a1(h) / (1 + b * a1(h)**2) - h,
        1e-7, 2 * gamma * b,
    )


def log_convolution(x, y):
    """Positive polynomial multiplication in the log domain, truncated."""
    degree = len(x)
    result = np.empty(degree)
    indices = np.arange(degree)
    for start in range(0, degree, 64):
        diagonal = indices[start:start + 64, None] - indices
        terms = x + np.where(diagonal >= 0, y[np.maximum(diagonal, 0)], -np.inf)
        result[start:start + 64] = special.logsumexp(terms, axis=1)
    return result


@lru_cache(maxsize=None)
def log_coefficients(n, degree):
    if n == 1:
        return -2 * special.gammaln(np.arange(degree + 1) + 1)
    left = log_coefficients(n // 2, degree)
    right = log_coefficients(n - n // 2, degree)
    return log_convolution(left, right)


def log_moments(n, degree):
    """E[m^(2k)] = (k! / n^k)^2 [z^k] I_0(2 sqrt(z))^n."""
    k = np.arange(degree + 1)
    return log_coefficients(n, degree) + 2 * (special.gammaln(k + 1) - k * np.log(n))


@lru_cache(maxsize=None)
def partition_terms(n, N):
    k = np.arange(N + 1)
    return (special.gammaln(N + 1) - special.gammaln(k + 1)
            - special.gammaln(N - k + 1) + log_moments(n, N))


def log_partition(n, N, b, shifted=False):
    """Exact finite moment polynomial, with the optional factor 2^-N removed."""
    x = np.asarray(b)[..., None]
    log_value = special.logsumexp(partition_terms(n, N) + special.xlogy(np.arange(N + 1), x), axis=-1)
    return log_value if shifted else log_value - N * LOG2


def haar_phases(n, samples, generator, field=0):
    return generator.vonmises(0.0, field, size=(samples, n))


def log_average(weights):
    return special.logsumexp(weights) - np.log(weights.size)


def mc_partition(n, b, generator, samples=16000):
    """Random orientation is integrated out of the von Mises proposal."""
    h = max(0.45, pure_field(2, b))
    m = np.abs(np.exp(1j * haar_phases(n, samples, generator, h)).mean(axis=1))
    log_weight = 2 * n * np.log1p(b * m**2) - log_i0(h * n * m) + n * log_i0(h)
    shift = log_average(log_weight)
    weight = np.exp(log_weight - shift)
    return shift - 2 * n * LOG2, weight.std(ddof=1) / np.sqrt(samples), samples / np.mean(weight**2)


def pure_variational_curve(gammas):
    fields = np.array([pure_field(g) for g in gammas])
    m = a1(fields)
    return gammas * (np.log1p(m**2) - LOG2) - fields * m + log_i0(fields)


def certify_mixed_optimum(gamma, weights, modes, feasible, tolerance=2e-7):
    """Bound the aligned all-density optimum by deterministic subdivision.

    A maximizing density is Gibbs with h_j=2 gamma a_j m_j/(1+q).
    Gibbs moments increase in each nonnegative h_k. To see this, write
    their covariance as half the expectation of two cosine differences
    on independent angles. In sum and difference coordinates, expand
    exp(2 sum_k h_k cos(k s) cos(k t)). Each term integrates to a square
    times a nonnegative coefficient.

    On a moment box use m_j^2 <= (l_j+u_j)m_j-l_j*u_j and a tangent of
    gamma*log(1+q). Optimizing that linear entropy bound gives log Z(h).
    The angular trapezoid error is bounded by a periodic strip estimate
    with strip width 0.4 and sum(h_j) <= 2 gamma; it is below 1e-34.
    The padding below is for floating-point arithmetic.
    """
    pad = 4e-12
    low = np.zeros((1, len(weights)))
    high = np.ones_like(low)
    processed = 0
    upper = feasible + tolerance + pad
    while len(low):
        processed += len(low)
        assert processed < 250000, (gamma, weights, processed)

        def known_gibbs_moments(fields):
            bias = fields @ modes.T
            mass = np.exp(bias)
            return (mass @ modes) / mass.sum(axis=1, keepdims=True)

        for _ in range(3):
            q_low, q_high = low**2 @ weights, high**2 @ weights
            h_lower = 2*gamma*weights*low / (1+q_high[:, None])
            h_upper = 2*gamma*weights*high / (1+q_low[:, None])
            low = np.maximum(low, known_gibbs_moments(h_lower)-pad)
            high = np.minimum(high, known_gibbs_moments(h_upper)+pad)
            keep = np.all(low <= high, axis=1)
            low, high = low[keep], high[keep]
        q = ((low+high)/2)**2 @ weights
        t = gamma/(1+q)
        linear_field = (t[:, None]*(low+high)*weights) @ modes.T
        bound = gamma*np.log1p(q)-t*(q+(low*high)@weights)
        bound += np.log(np.exp(linear_field).mean(axis=1)) + pad
        keep = bound > upper
        low, high = low[keep], high[keep]
        dimension = np.argmax((high-low)*np.sqrt(weights), axis=1)
        row = np.arange(len(low))
        midpoint = (low[row, dimension]+high[row, dimension])/2
        left_high, right_low = high.copy(), low.copy()
        left_high[row, dimension] = midpoint
        right_low[row, dimension] = midpoint
        low = np.concatenate((low, right_low))
        high = np.concatenate((left_high, high))
    return upper, processed


def mixed_variational(gammas, weights, pure):
    """Optimize both the restricted families and the full aligned Gibbs family.

    Entropy projection preserves the active moments. For any direction of the
    moment vector, a linear entropy projection suffices. Aligning all phases
    increases its normalizing integral at every positive field strength, by
    nonnegativity of the modified-Bessel Fourier coefficients. Its Legendre
    entropy therefore decreases. This reduces the all-density search to
    nonnegative fields, including the uniform density at the origin.

    The all-density upper bound follows by replacing the weighted squared
    moment by its largest squared moment. At gamma > 1 equality requires a
    pure-harmonic Gibbs density at a largest mode j. A co-active mode outside
    the multiples of j has moment zero. At a higher multiple it has strictly
    smaller moment (I_k(h) < I_1(h) for integer k > 1 and h > 0).
    """
    J = len(weights)
    grid = np.arange(256) * (2 * np.pi / 256)
    modes = np.cos(grid[:, None] * np.arange(1, J + 1))

    def objective(h, gamma, basis=modes):
        bias = basis @ h
        unnormalized = np.exp(bias)
        normalizer = unnormalized.sum()
        log_z = np.log(normalizer)
        probabilities = unnormalized / normalizer
        moments = probabilities @ modes
        q = weights @ moments**2
        field_mean = probabilities @ basis
        value = gamma * np.log1p(q) - h @ field_mean + log_z - np.log(len(grid))
        score = modes @ (2 * gamma * weights * moments / (1 + q)) - bias
        grad = (probabilities * (score - probabilities @ score)) @ basis
        return -value, -grad

    restricted, full, fields, search_disagreement, grid_errors = [], [], [], [], []
    certificates, boxes = [], []
    previous = np.zeros(J)
    for gamma in gammas:
        limit = max(2 * gamma, 1e-6)
        one_mode = []
        for j in range(J):
            basis = modes[:, j:j + 1]
            mesh = np.linspace(0, limit, 81)
            unnormalized = np.exp(mesh[:, None] * basis[:, 0])
            normalizer = unnormalized.sum(axis=1)
            moments = (unnormalized @ modes) / normalizer[:, None]
            sampled = -(gamma*np.log1p(moments**2 @ weights) - mesh*moments[:, j]
                        + np.log(normalizer) - np.log(len(grid)))
            candidates = [0.0, -sampled[-1]]
            for k in np.flatnonzero((sampled[1:-1] < sampled[:-2]) & (sampled[1:-1] <= sampled[2:])) + 1:
                optimum = optimize.minimize_scalar(
                    lambda h: objective([h], gamma, basis)[0],
                    bounds=(mesh[k - 1], mesh[k + 1]), method="bounded",
                    options={"xatol": 1e-10},
                )
                candidates.append(-optimum.fun)
            one_mode.append(max(candidates))
        restricted.append(one_mode)
        starts = [previous, np.full(J, 0.8), np.array(weights) * gamma]
        starts.extend(np.eye(J) * min(limit, 2.5))
        if gamma > 1:
            # The stationarity equation bounds h_j <= 2 gamma a_j.
            upper = 2 * gamma * weights
            bounds = list(zip(np.zeros(J), upper))
            solutions = [
                optimize.minimize(objective, np.minimum(start, upper), args=(gamma,),
                                  jac=True, bounds=bounds, method="L-BFGS-B",
                                  options={"gtol": 1e-10, "ftol": 1e-14})
                for start in starts
            ]
            independent = optimize.direct(
                lambda h: objective(h, gamma)[0], bounds, maxfun=450,
                locally_biased=False,
            )
            refined = optimize.minimize(objective, independent.x, args=(gamma,), jac=True,
                                        bounds=bounds, method="L-BFGS-B",
                                        options={"gtol": 1e-10, "ftol": 1e-14})
            best = min([*solutions, refined], key=lambda fit: fit.fun)
            previous = best.x
            full.append(max(0.0, -best.fun))
            search_disagreement.append(abs(best.fun - refined.fun))
            fine_grid = np.arange(1024) * (2 * np.pi / 1024)
            fine_modes = np.cos(fine_grid[:, None] * np.arange(1, J + 1))
            log_z = special.logsumexp(fine_modes @ previous)
            fine_mean = np.exp(fine_modes @ previous - log_z) @ fine_modes
            fine_value = (gamma * np.log1p(weights @ fine_mean**2)
                          - previous @ fine_mean + log_z - np.log(len(fine_grid)))
            grid_errors.append(abs(fine_value - full[-1]))
        else:
            full.append(0.0)  # Follows from the pure-harmonic upper bound.
            search_disagreement.append(0.0)
            grid_errors.append(0.0)
        if gamma > 1:
            certificate, processed = certify_mixed_optimum(gamma, weights, modes, full[-1])
        else:
            certificate, processed = 0.0, 0
        certificates.append(certificate)
        boxes.append(processed)
        fields.append(previous.copy())
    baseline = -gammas * LOG2
    full = np.array(full) + baseline
    restricted = np.array(restricted) + baseline[:, None]
    ordered = gammas > 1
    assert np.all(full >= restricted.max(axis=1) - 2e-10)
    global_upper = np.array(certificates)+baseline
    assert np.all(pure[ordered] - global_upper[ordered] > 0)
    assert max(grid_errors) < 1e-11
    return dict(weights=weights, full=full, restricted_by_density_harmonic=restricted,
                fields=fields, pure_upper_bound_gap=pure - full,
                independent_search_abs_difference=search_disagreement,
                angular_grid_abs_difference=grid_errors,
                certified_global_upper=global_upper, certificate_boxes=boxes,
                certificate_max_gap=np.max(global_upper-full))


def group_fourier():
    gammas = np.unique(np.r_[np.linspace(0, 4, 41), 1.01, 1.025, 1.05])
    pure = pure_variational_curve(gammas)
    mixtures = {f"equal_{k}": mixed_variational(gammas, np.ones(k) / k, pure) for k in (2, 3, 4)}
    for weights in ([0.9, 0.1], [0.1, 0.3, 0.6], [0.55, 0.05, 0.30, 0.10]):
        mixtures[f"unequal_{len(weights)}"] = mixed_variational(gammas, np.array(weights), pure)

    degeneracy = []
    for n in (16, 32):
        exact = log_partition(n, 2 * n, 1)
        importance = np.array([mc_partition(n, 1, rng(1, n*10+j), samples=50000)
                               for j in range(4)])
        generator = rng(1, n + 100)
        phases = haar_phases(n, 50000, generator)
        weights = np.empty((len(phases), 4))
        for j in range(1, 5):
            m_sq = np.abs(np.exp(1j * j * phases).mean(axis=1))**2
            weights[:, j - 1] = np.exp(2 * n * (np.log1p(m_sq) - LOG2) - exact)
        average = weights.mean(axis=0)
        ratio = average / average[0]
        ratio_se = ((weights - weights[:, :1] * ratio).std(axis=0, ddof=1)
                    / (np.sqrt(len(phases)) * average[0]))
        relative_se = weights.std(axis=0, ddof=1) / np.sqrt(len(phases))
        assert np.all(np.abs(importance[:, 0] - exact) < 5*importance[:, 1])
        importance_ratio = np.exp(importance[:, 0] - importance[0, 0])
        importance_se = importance_ratio * np.hypot(importance[:, 1], importance[0, 1])
        importance_se[0] = 0
        degeneracy.append(dict(n=n, samples=len(phases), exact_log_z=np.full(4, exact),
                               exact_ratio=np.ones(4), mc_over_exact=average,
                               mc_over_exact_se=relative_se,
                               direct_mc_ess=len(phases)*average**2/np.mean(weights**2, axis=0),
                               mc_ratio=ratio, mc_ratio_se=ratio_se,
                               mc_ratio_ci95=np.column_stack((ratio - 1.96 * ratio_se, ratio + 1.96 * ratio_se)),
                               importance_log_z=importance[:, 0], importance_relative_se=importance[:, 1],
                               importance_ratio=importance_ratio, importance_ratio_se=importance_se,
                               importance_ratio_ci95=importance_ratio[:, None]
                               +1.96*importance_se[:, None]*np.array([-1, 1]),
                               importance_ess=importance[:, 2],
                               conditional_posterior=np.full(4, .25)))

    sigma = np.linspace(0, .8, 161)
    harmonics = np.arange(1, 5)
    attenuation = np.exp(-(sigma[:, None] * harmonics)**2)
    integrals = []
    for s in (0, .1, .25, .5, .8):
        for j in harmonics:
            # phi=2 theta. The phase-difference noise has variance 2 sigma^2.
            signed, error = integrate.quad(
                lambda z: np.cos(j * np.sqrt(2) * s * z) * np.exp(-z*z/2) / np.sqrt(2*np.pi),
                -np.inf, np.inf, epsabs=2e-13, epsrel=2e-13,
            )
            expected = np.exp(-(j*s)**2)
            integrals.append(dict(sigma=s, j=j, quadrature=signed, absolute_error=abs(signed-expected),
                                  quadrature_error_estimate=error))
    assert max(row["absolute_error"] for row in integrals) < 1e-12

    conditioning = []
    generator = rng(1, 400)
    n = 16
    m, base, _ = radial(n)
    phases = haar_phases(n, 1, generator).ravel()
    point_order = np.abs(np.exp(1j*phases[:, None]*harmonics).mean(axis=0))**2
    for s in (0, .25, .5):
        b = np.exp(-(harmonics*s)**2)
        shifted_log_z = log_partition(n, 2*n, b, shifted=True)
        # Lean normalizes the conditional density over X separately for each
        # law. The law update then uses the integral of that density as evidence.
        conditional_evidence = np.exp(shifted_log_z-shifted_log_z)
        posterior = conditional_evidence/conditional_evidence.sum()
        integrand = np.exp(base + 2*n*np.log1p(b[:, None]*m*m) - shifted_log_z[:, None])
        numerical_evidence = integrate.simpson(integrand, x=m, axis=-1)
        numerical_posterior = numerical_evidence/numerical_evidence.sum()
        pointwise_posterior = special.softmax(2*n*np.log1p(b*point_order)-shifted_log_z)
        assert np.max(np.abs(numerical_evidence-1)) < 1e-6
        assert np.max(np.abs(posterior-.25)) < 1e-15
        conditioning.append(dict(sigma=s, integrated_conditional_evidence=conditional_evidence,
                                 numerical_evidence=numerical_evidence, posterior=posterior,
                                 numerical_posterior=numerical_posterior,
                                 example_pointwise_posterior=pointwise_posterior))

    control_fields = np.linspace(0, 8, 201)
    control_order = a1(control_fields)
    anti_curve = (gammas[:, None]*(np.log1p(-control_order**2)-LOG2)
                  -control_fields*control_order+log_i0(control_fields))
    assert np.max(abs(anti_curve.max(axis=1)+gammas*LOG2)) < 1e-14

    concentration = []
    posterior_sigma = np.linspace(0, .5, 101)
    for n in (16, 32, 64, 128):
        b_grid = np.exp(-(posterior_sigma[:, None] * harmonics)**2)
        log_z = log_partition(n, 2*n, b_grid)
        m, base, _ = radial(n)
        radial_integrands = np.exp(base + 2*n*np.log1p(b_grid[:, :, None]*m*m))
        radial_log_z = np.log(integrate.simpson(radial_integrands, x=m, axis=-1))-2*n*LOG2
        radial_error = np.max(np.abs(radial_log_z-log_z))
        assert radial_error < 1e-6, (n, radial_error)
        posterior = special.softmax(log_z, axis=1)
        checks = []
        for index, s in enumerate((.08, .22, .42)):
            b = np.exp(-(s * harmonics)**2)
            sampled = np.array([mc_partition(n, x, rng(1, 1000+n*100+index*4+j))
                                for j, x in enumerate(b)])
            p = special.softmax(sampled[:, 0])
            gradient = p[0] * (np.eye(4)[0] - p)
            se = np.linalg.norm(gradient * sampled[:, 1])
            expected = special.softmax(log_partition(n, 2*n, b))[0]
            assert abs(p[0] - expected) < 5 * se
            checks.append(dict(sigma=s, posterior=p[0], exact=expected, se=se,
                               ci95=np.clip(p[0] + np.array([-1, 1]) * 1.96 * se, 0, 1),
                               effective_sample_sizes=sampled[:, 2]))
        assert posterior[0, 0] == .25
        assert posterior[:, 0].max() > .9
        peak = int(np.argmax(posterior[:, 0]))
        concentration.append(dict(n=n, posterior=posterior, log_z=log_z, mc=checks,
                                  peak_sigma=posterior_sigma[peak], peak_posterior=posterior[peak, 0],
                                  radial_log_z=radial_log_z, max_radial_log_z_error=radial_error))
    assert np.allclose(np.exp(log_moments(16, 2)[1:]), [1/16, (2*16-1)/16**3], atol=1e-15)
    return dict(gamma=gammas, pure={str(j): pure for j in harmonics}, mixtures=mixtures,
                anti_alignment=-gammas * LOG2, anti_alignment_order=0,
                finite_degeneracy=degeneracy, conditional_normalization=conditioning,
                noise_sigma=sigma, attenuation=attenuation, gamma_c=1/attenuation,
                gaussian_integration=integrals, posterior_sigma=posterior_sigma,
                concentration=concentration,
                simplex_global_bound="Pointwise weighted moment squared is bounded by the maximum mode moment squared. Equality above gamma=1 forces a pure Gibbs extremizer at a largest mode and all co-active moments to tie. Its other moments are either zero or strictly smaller, so every non-extreme mixture is strictly below the pure optimum.",
                conditional_normalization_scope="The law posterior uses integrated conditional evidence, as in Lean. The law posterior after observing a specific configuration can vary.",
                gaussian_convention="phi=2 theta. Noise on the phase difference phi-phi' has variance 2 sigma^2; equivalently noise on theta-theta' has variance sigma^2/2.")


def group_window():
    m = float(a1(pure_field(2)))
    alpha = 2 * m*m / (1 + m*m)
    c = np.linspace(0, 3, 121)
    harmonics = np.arange(1, 4)
    collapse = {}
    for n in (20, 40, 80, 160):
        log_z = log_partition(n, 2*n, np.exp(-c[:, None] * harmonics**2 / n), shifted=True)
        delta = log_z[:, :1] - log_z[:, 1:]
        residual = delta - c[:, None] * alpha * (harmonics[1:]**2 - 1)
        collapse[n] = dict(delta=delta, residual=residual,
                           max_abs_residual=np.max(np.abs(residual), axis=0),
                           rms_residual=np.sqrt(np.mean(residual**2, axis=0)))
    assert np.all(collapse[160]["max_abs_residual"] < collapse[20]["max_abs_residual"])

    sizes = np.r_[10, 15, np.arange(20, 201, 10)]
    schedules = {
        "subcritical": .5 * sizes**(-.75),
        "critical_0.5": np.sqrt(.5 / sizes),
        "critical_1.5": np.sqrt(1.5 / sizes),
        "supercritical": .25 * sizes**(-.25),
    }
    odds = {}
    for label, noise in schedules.items():
        log_values = np.array([log_partition(int(n), 2*int(n), np.exp(-(s * np.arange(1, 3))**2))
                               for n, s in zip(sizes, noise)])
        odds[label] = dict(sigma=noise, odds=np.exp(log_values[:, 1] - log_values[:, 0]))
    for label, limit in (("subcritical", 1), ("critical_0.5", np.exp(-1.5 * alpha)),
                         ("critical_1.5", np.exp(-4.5 * alpha)), ("supercritical", 0)):
        odds[label]["limit"] = limit

    uv = []
    tail_modes = np.arange(2, 36)
    theta_tail = np.exp(-.5 * (tail_modes**2 - 1) * alpha).sum()
    omitted = tail_modes[-1]+1
    tail_bound = np.exp(-.5 * (omitted**2 - 1) * alpha) / -np.expm1(-.5 * (2*omitted+1) * alpha)
    for n in (10, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512):
        row = dict(n=n)
        for label, cutoff, s in (("moderate", n, n**(-.25)), ("subcritical", math.isqrt(n), n**(-.75)),
                                  ("critical", n, np.sqrt(.5/n))):
            b = np.exp(-(s * np.arange(1, cutoff + 1))**2)
            log_z = log_partition(n, 2*n, b, shifted=True)
            excited = np.exp(log_z[1:] - log_z[0]).sum()
            row[label] = dict(cutoff=cutoff, sigma=s, excited_ratio=excited, posterior=1/(1+excited))
        uv.append(row)

    b = np.linspace(.1, 1, 81)
    n, N, eps = 32, 64, 2e-5
    finite_difference = (log_partition(n, N, b+eps, shifted=True)
                         - log_partition(n, N, b-eps, shifted=True)) / (2*eps)
    # Size bias by m^2 converts the numerator into the (N-1)-degree polynomial.
    k = np.arange(N)
    numerator = (special.gammaln(N) - special.gammaln(k+1)
                 - special.gammaln(N-k) + log_moments(n, N)[1:])
    expectation = N * np.exp(special.logsumexp(numerator + special.xlogy(k, b[:, None]), axis=1)
                             - log_partition(n, N, b, shifted=True))
    relative_error = np.abs(finite_difference / expectation - 1)
    assert relative_error.max() < 1e-7
    return dict(m_gamma=m, alpha=alpha, c=c, collapse=collapse, odds_sizes=sizes, odds=odds,
                uv=uv, theta_tail=theta_tail, theta_tail_absolute_error_bound=tail_bound,
                theta_limit=1/(1+theta_tail),
                derivative=dict(b=b, step=eps, finite_difference=finite_difference,
                                expectation=expectation, absolute_relative_error=relative_error,
                                max_absolute_relative_error=relative_error.max()))


def kluyver(n, m, cutoff):
    nodes, weights = special.roots_legendre(26)
    edges = np.arange(cutoff)
    t = (edges[:, None] + (1 + nodes) / 2).ravel()
    w = np.broadcast_to(weights / 2, (cutoff, len(nodes))).ravel()
    return n*n * m * (special.j0(n*m[:, None]*t) @ (w*t*special.j0(t)**n))


def tilted_fourier(n, m, order, width):
    """Contour-shifted Kluyver inversion for the two Cartesian components.

    The Fourier contour is displaced by -i*h along the target direction.
    Multiplying back the tilt in log space avoids cancellation of the tiny
    Haar tail against the posterior weight. Symmetry reduces to a quadrant.
    """
    nodes, weights = special.roots_legendre(order)
    nodes = (nodes + 1) / 2
    weights = weights / 2
    h = np.array([optimize.brentq(lambda t: a1(t) - x, 0, 24, xtol=1e-13) for x in m])
    transverse = np.divide(m, h, out=np.full_like(m, .5), where=h > 0)
    longitudinal = 1 - transverse - m*m
    density_log = np.full_like(m, -np.inf)
    for start in range(0, len(m), 48):
        sl = slice(start, start + 48)
        dx = width / np.sqrt(n * longitudinal[sl])
        dy = width / np.sqrt(n * transverse[sl])
        x = dx[:, None, None] * nodes[None, :, None]
        y = dy[:, None, None] * nodes[None, None, :]
        field = h[sl, None, None]
        z = np.sqrt((field + 1j*x)**2 - y*y)
        # ive is exponentially scaled by exp(-abs(Re z)).
        characteristic = special.ive(0, z) * np.exp(np.abs(z.real) - log_i0(field))
        integrand = (characteristic**n * np.exp(-1j*n*m[sl, None, None]*x)).real
        integral = np.sum(integrand * weights[:, None] * weights, axis=(1, 2)) * dx * dy
        assert np.all(integral > 0)
        radial_factor = 2 * n*n / np.pi * m[sl] * integral
        with np.errstate(divide="ignore"):
            density_log[sl] = np.log(radial_factor) + n*(log_i0(h[sl])-h[sl]*m[sl])
    return density_log


@lru_cache(maxsize=None)
def radial(n):
    upper_m = {16: 1., 32: .978}.get(n, .94)
    m = np.linspace(0, upper_m, 601)
    if n == 16:
        base = kluyver(n, m, 96)
        check = kluyver(n, m, 144)
        discrepancy = float(np.max(np.abs(base - check)))
        with np.errstate(divide="ignore"):
            log_base = np.log(np.maximum(check, 0))
        method = "radial Kluyver Gauss-Legendre, cutoff 144"
    else:
        log_base = tilted_fourier(n, m, 38, 15)
        # Omitted oscillatory Fourier tails are checked by expanding the contour
        # integration window with a higher quadrature order on the same grid.
        check = tilted_fourier(n, m[::6], 50, 19)
        discrepancy = np.max(np.abs(np.expm1(check[1:] - log_base[6::6])))
        method = "exponentially tilted Cartesian Bessel Fourier inversion"
    return m, log_base, dict(method=method, upper_m=m[-1], points=len(m),
                             inversion_refinement_error=discrepancy,
                             refinement_error_metric="absolute density" if n == 16 else "relative density")


def radial_posterior(n, N, b=1, prior=0):
    m, base, _ = radial(n)
    log_density = base + N*np.log1p(b*m*m) + prior*m*m
    offset = np.max(log_density)
    weights = np.exp(log_density-offset)
    integral = integrate.simpson(weights, x=m)
    return weights / integral, np.log(integral) + offset


def critical_limit(r, u, stiffness=.75):
    z = np.sqrt(np.pi) * special.erfc(-u / (2*np.sqrt(stiffness))) / (4*np.sqrt(stiffness))
    z *= np.exp(u*u / (4*stiffness))
    return r * np.exp(u*r*r - stiffness*r**4) / z


def critical_mcmc(n, generator):
    walkers, sweeps, burn, stride = 80, 560, 160, 4
    phases = np.exp(1j * haar_phases(n, walkers, generator))
    total = phases.sum(axis=1)
    rows = np.arange(walkers)
    samples = []
    # Each sweep uses a separate shared permutation of sites. Each walker has
    # independent refresh proposals and independent acceptance uniforms.
    for sweep in range(sweeps):
        for k in generator.permutation(n):
            proposal = np.exp(2j*np.pi*generator.random(walkers))
            new = total + proposal - phases[:, k]
            log_ratio = n*(np.log1p(np.abs(new/n)**2) - np.log1p(np.abs(total/n)**2))
            accept = np.log(generator.random(walkers)) < log_ratio
            total[accept] = new[accept]
            phases[rows[accept], k] = proposal[accept]
        if sweep >= burn and (sweep-burn) % stride == 0:
            samples.append(np.abs(total) / n**.75)
    return np.array(samples).T, dict(walkers=walkers, sweeps=sweeps, burn=burn, stride=stride)


def ks_statistic(samples, cdf, weights=None):
    order = np.argsort(samples)
    empirical = (np.arange(1, len(order)+1) / len(order) if weights is None
                 else np.cumsum(weights[order]) / weights.sum())
    target = cdf(samples[order])
    return max(np.max(np.abs(empirical-target)), np.max(np.abs(np.r_[0, empirical[:-1]]-target)))


def group_fluctuations():
    sizes = (16, 32, 64, 128, 256, 512)
    r_grid = np.linspace(0, 3.6, 361)
    finite, checks = {}, {}
    for n in sizes:
        m, _, resolution = radial(n)
        r = n**.25 * m
        density, shifted_log_z = radial_posterior(n, n)
        second = integrate.simpson(density*r*r, x=m)
        fourth = integrate.simpson(density*r**4, x=m)
        cross_checks = []
        for N, b in ((0, 0), (n, 1), (2*n, 1), (2*n, .65)) if n <= 128 else ((0, 0), (n, 1), (3*n, 1)):
            measured = radial_posterior(n, N, b)[1]
            exact = log_partition(n, N, b, shifted=True)
            cross_checks.append(dict(N=N, b=b, exact_shifted_log_z=exact,
                                     radial_shifted_log_z=measured, log_error=measured-exact))
        assert max(abs(row["log_error"]) for row in cross_checks) < 1e-5, (n, cross_checks)
        finite[n] = dict(density=np.interp(r_grid, r, density/n**.25, right=0),
                         second_moment=second, fourth_moment=fourth, binder=fourth/second**2,
                         critical_shifted_log_z=shifted_log_z, radial=resolution,
                         moment_partition_cross_checks=cross_checks)
        if n in (64, 128):
            cdf_values = integrate.cumulative_simpson(density, x=r, initial=0)/n**.25

            def cdf(x):
                return np.interp(x, r, cdf_values, right=1)

            chains, settings = critical_mcmc(n, rng(3, n))
            generator = rng(3, n+1)
            ks = ks_statistic(chains.ravel(), cdf)
            boot_ks = [ks_statistic(chains[generator.integers(len(chains), size=len(chains))].ravel(), cdf)
                       for _ in range(160)]
            h = 1.6 / n**.25
            importance_r = np.abs(np.exp(1j*haar_phases(n, 30000, generator, h)).mean(axis=1))*n**.25
            importance_m = importance_r / n**.25
            log_weights = n*np.log1p(importance_m**2) - log_i0(n*h*importance_m) + n*log_i0(h)
            weights = special.softmax(log_weights)
            importance_ks = ks_statistic(importance_r, cdf, weights)
            bins = np.linspace(0, 3, 25)
            counts = np.array([np.histogram(chain, bins)[0] / len(chain) / np.diff(bins) for chain in chains])
            assert ks < .05 and importance_ks < .04, (n, ks, importance_ks)
            checks[n] = dict(**settings, ks_mcmc=ks, ks_whole_chain_bootstrap_percentiles=np.quantile(boot_ks, [.025, .975]),
                             ks_importance=importance_ks, importance_ess=1/np.sum(weights**2),
                             hist_edges=bins, hist_density=counts.mean(axis=0),
                             hist_ci95_halfwidth=stats.t.ppf(.975, len(chains)-1)*stats.sem(counts, axis=0))

    n = 256
    m, _, _ = radial(n)
    crossover = {}
    for u in (-2, 0, 2, 4):
        N = n + u * np.sqrt(n)
        density, shifted_log_z = radial_posterior(n, N)
        cross_check = shifted_log_z - log_partition(n, int(N), 1, shifted=True)
        assert abs(cross_check) < 1e-5
        crossover[u] = dict(N=N, density=np.interp(r_grid, n**.25*m, density/n**.25, right=0),
                            limit=critical_limit(r_grid, u), exact_limit_mode=np.sqrt((u+np.sqrt(u*u+3))/3),
                            partition_log_error=cross_check)

    second = 2 / np.sqrt(3*np.pi)
    fourth = 2 / 3
    binder = np.pi/2
    r_log, r_xy = (critical_limit(r_grid, 0, stiffness) for stiffness in (.75, .25))
    xy_moments = {}
    for label, stiffness in (("log", .75), ("xy", .25)):
        values = [
            integrate.quad(lambda r: r**k * critical_limit(r, 0, stiffness), 0, np.inf, epsabs=1e-12)[0]
            for k in (0, 2, 4)
        ]
        assert abs(values[0]-1) < 1e-11 and abs(values[2]/values[1]**2-binder) < 1e-11
        xy_moments[label] = dict(normalization=values[0], second=values[1], fourth=values[2],
                                 binder=values[2]/values[1]**2)
    assert abs(xy_moments["log"]["second"]-second) < 1e-12
    assert abs(xy_moments["log"]["fourth"]-fourth) < 1e-12
    return dict(r=r_grid, finite=finite, crossover=crossover, sampling_checks=checks,
                limits=dict(second_moment=second, fourth_moment=fourth, binder=binder),
                xy=dict(density_log=r_log, density_xy=r_xy, moments=xy_moments,
                        quartic_log=.75, quartic_xy=.25, beta=.5, finite_size_m_exponent=.25))


def graph_ais(n, edge_sets, b, generator, chains=64, steps=48, field=0):
    """Annealed importance sampling on fixed G, with a normalized reference.

    At high edge density the reference is a rotation mixture of independent
    von Mises phases. The collective rotation is integrated out in its
    density, so a substantial order parameter is available at beta=0.
    """
    graphs = len(edge_sets)
    max_degree = max(np.bincount(edges.ravel(), minlength=n).max() for edges in edge_sets)
    neighbors = np.zeros((graphs, n, max_degree), dtype=int)
    mask = np.zeros_like(neighbors, dtype=bool)
    for g, edges in enumerate(edge_sets):
        for vertex in range(n):
            adjacent = np.r_[edges[edges[:, 0] == vertex, 1], edges[edges[:, 1] == vertex, 0]]
            neighbors[g, vertex, :len(adjacent)] = adjacent
            mask[g, vertex, :len(adjacent)] = True

    shape = (graphs, chains, n)
    phases = np.exp(1j*(generator.vonmises(0, field, size=shape)
                        + generator.uniform(0, 2*np.pi, size=(graphs, chains, 1))))
    total = phases.sum(axis=2)
    reference = log_i0(field*np.abs(total)) - n*log_i0(field)
    energy = np.array([np.log1p(b*(phases[g, :, edges[:, 0]]
                                 * phases[g, :, edges[:, 1]].conj()).real).sum(axis=0)
                       for g, edges in enumerate(edge_sets)])
    log_weights = np.zeros_like(energy)
    previous = 0
    g_index = np.arange(graphs)[:, None, None]
    chain_index = np.arange(chains)[None, :, None]
    for beta in np.linspace(0, 1, steps+1)[1:]:
        log_weights += (beta-previous)*(energy-reference)
        previous = beta
        if beta == 1:
            break
        for vertex in generator.permutation(n):
            adjacent = phases[g_index, chain_index, neighbors[:, vertex, None, :]]
            current = phases[:, :, vertex]
            proposed = np.exp(2j*np.pi*generator.random(current.shape))
            differences = (np.log1p(b*(adjacent*proposed[:, :, None].conj()).real)
                           - np.log1p(b*(adjacent*current[:, :, None].conj()).real))
            change = np.sum(differences*mask[:, vertex, None, :], axis=2)
            if field:
                proposed_total = total + proposed - current
                proposed_reference = log_i0(field*np.abs(proposed_total))-n*log_i0(field)
                log_ratio = beta*change+(1-beta)*(proposed_reference-reference)
            else:
                log_ratio = beta*change
            accept = np.log(generator.random(current.shape)) < log_ratio
            phases[:, :, vertex] = np.where(accept, proposed, current)
            energy += np.where(accept, change, 0)
            if field:
                total = np.where(accept, proposed_total, total)
                reference = np.where(accept, proposed_reference, reference)
    log_z = special.logsumexp(log_weights, axis=1) - np.log(chains)
    relative = np.exp(log_weights-log_z[:, None])
    ess = chains / np.mean(relative**2, axis=1)
    se_log = stats.sem(relative, axis=1)
    half = chains // 2
    split = (special.logsumexp(log_weights[:, :half], axis=1)
             - special.logsumexp(log_weights[:, half:], axis=1))
    # First-order correction for log of the finite AIS sample mean.
    correction = se_log**2 / 2
    order = np.mean(relative*np.abs(phases.mean(axis=2))**2, axis=1)
    return (log_z+correction-len(edge_sets[0])*LOG2, ess, se_log, split,
            log_z-len(edge_sets[0])*LOG2, order)


def graph_annealed(n, M, b):
    """Partitions for iid endpoint pairs and for iid distinct endpoint pairs."""
    with_self = log_partition(n, M, b)
    constant = 1 - b / (n-1)
    distinct = log_partition(n, M, b*n/((n-1)*constant)) + M*np.log(constant)
    return with_self, distinct


def group_robustness():
    b = .65
    angles = np.arange(64)*2*np.pi/64
    transfer = (1+b*np.cos(angles[:, None]-angles))/2/len(angles)
    eigenvalues = np.linalg.eigvalsh(transfer)
    assert np.max(np.abs(eigenvalues[-3:]-[b/4, b/4, .5])) < 1e-14
    cycles = []
    for length in range(3, 13):
        exact = 2.**(-length)*(1+2*(b/2)**length)
        numeric = np.trace(np.linalg.matrix_power(transfer, length))
        assert abs(numeric/exact-1) < 1e-13
        cycles.append(dict(length=length, eigenvalues=[.5, b/4, b/4], exact=exact, quadrature=numeric,
                           relative_error=abs(numeric/exact-1), excess=np.log1p(2*(b/2)**length)))

    cycle_edges = np.column_stack((np.arange(6), np.roll(np.arange(6), -1)))
    cycle_ais = graph_ais(6, [cycle_edges], b, rng(4, 800), chains=1024, steps=48)
    cycle_log_z = np.log(cycles[3]["exact"])
    assert abs(cycle_ais[0][0]-cycle_log_z) < 5*cycle_ais[2][0]
    cycles[3]["ais_log_z"] = cycle_ais[0][0]
    cycles[3]["ais_log_z_se"] = cycle_ais[2][0]

    graph_rows = []
    trees = []
    for n in (24, 32):
        generator = rng(4, n)
        for harmonic, strength in ((1, b), (2, b), (4, .95), (3, -b)):
            # A random recursive tree suffices because the leaf integration
            # identity is graphwise. Discrete Haar quadrature checks the product.
            parents = generator.integers(np.arange(1, n))
            kernel = (1+strength*np.cos(harmonic*(angles[:, None]-angles)))/2/len(angles)
            messages = np.ones((n, len(angles)))
            for vertex in range(n-1, 0, -1):
                messages[parents[vertex-1]] *= kernel @ messages[vertex]
            exact = -(n-1)*LOG2
            numeric = np.log(messages[0].mean())
            assert abs(numeric-exact) < 2e-13
            annealed, distinct = graph_annealed(n, n-1, strength) if strength > 0 else (None, None)
            trees.append(dict(n=n, harmonic=harmonic, b=strength, parents=parents,
                              log_z_per_vertex=exact/n, log_z_per_edge=-LOG2,
                              quadrature_log_z=numeric, annealed_per_vertex=None if annealed is None else annealed/n,
                              distinct_per_vertex=None if distinct is None else distinct/n))

        pairs = np.column_stack(np.triu_indices(n, 1))
        for index, gamma in enumerate((.5, 1, 1.5, 2, 3, 4, 8)):
            M = round(n*gamma)
            count = 18
            edge_sets = np.array([pairs[generator.choice(len(pairs), M, replace=False)] for _ in range(count)])
            steps = 48 if gamma <= 4 else 80
            field = {3: 1.2, 4: 2.2, 8: 5.2}.get(gamma, 0)
            path_count = 64
            ais = graph_ais(n, edge_sets, b, rng(4, 100*n + index),
                            chains=path_count, steps=steps, field=field)
            estimate, ess, se, split, raw, order = ais
            if ess.min() < 8:
                # Repeat the entire estimator with a slower schedule if any
                # graph's independent-path weights have very low ESS.
                steps *= 2
                path_count = 96
                ais = graph_ais(n, edge_sets, b, rng(4, 200*n + index),
                                chains=path_count, steps=steps, field=field)
                estimate, ess, se, split, raw, order = ais
            mean = estimate.mean()/n
            ci_half = stats.t.ppf(.975, count-1)*stats.sem(estimate)/n
            annealed, distinct = graph_annealed(n, M, b)
            moment_terms = log_moments(n, M+1)
            order_annealed = np.exp(special.logsumexp(
                partition_terms(n, M) + np.arange(M+1)*np.log(b) + np.diff(moment_terms)
            )-M*LOG2-annealed)
            order_quenched = order.mean()
            order_ci = order_quenched + np.array([-1, 1])*stats.t.ppf(.975, count-1)*stats.sem(order)
            # Arithmetic AIS aggregation also estimates the same G(n,M)
            # ensemble's annealed partition. The comparator above samples with
            # replacement, so its gap is not itself a Jensen gap.
            same_ensemble = log_average(raw)/n
            boot = generator.integers(count, size=(400, count))
            jensen_boot = ((special.logsumexp(raw[boot], axis=1)-np.log(count))
                           - estimate[boot].mean(axis=1))/n
            graph_rows.append(dict(n=n, gamma=gamma, edges=M, graph_count=count, beta_steps=steps,
                                   ais_paths=path_count, ais_reference_field=field, quenched=mean,
                                   quenched_ci95=mean+np.array([-1, 1])*ci_half,
                                   annealed=annealed/n, annealed_distinct_with_replacement=distinct/n,
                                   annealed_same_ensemble_estimate=same_ensemble,
                                   same_ensemble_jensen_gap_estimate=same_ensemble-mean,
                                   same_ensemble_jensen_gap_bootstrap_ci95=np.quantile(jensen_boot, [.025, .975]),
                                   gap=annealed/n-mean, ais_ess=ess, ais_log_z_se=se,
                                   split_log_z_difference=split, per_graph_log_z=estimate,
                                   raw_per_graph_log_z=raw, order_annealed=order_annealed,
                                   order_quenched=order_quenched, order_quenched_ci95=order_ci,
                                   order_per_graph=order))
    assert all(np.all(np.isfinite(row["per_graph_log_z"])) for row in graph_rows)
    assert min(min(row["ais_ess"]) for row in graph_rows) >= 8

    gamma = np.linspace(0, 3, 121)
    priors = {}
    for n in (32, 128, 512):
        x, base, _ = radial(n)
        values = {}
        for name, coefficient in (("haar", 0), ("subextensive_plus", .5*np.sqrt(n)),
                                  ("subextensive_minus", -.5*np.sqrt(n)), ("extensive_minus", -.6*n)):
            log_mass = base[None, :] + (gamma[:, None]*n)*np.log1p(x*x) + coefficient*x*x
            mass = np.exp(log_mass - log_mass.max(axis=1, keepdims=True))
            values[name] = integrate.simpson(mass*x*x, x=x, axis=1) / integrate.simpson(mass, x=x, axis=1)
        priors[n] = values
    # Rate-function local thresholds are 1 - coefficient/n. At gamma=1.4
    # the negative extensive tilt is globally disordered by I(m) >= m^2.
    flip_index = np.argmin(np.abs(gamma-1.4))
    assert priors[512]["haar"][flip_index] > 5 * priors[512]["extensive_minus"][flip_index]

    sizes = np.arange(2, 201)
    projectivity = dict(n=sizes, haar=1/sizes, mixture={})
    for h in (0, .5, 1, 2):
        generator = rng(4, 400+int(10*h))
        exact = a1(h)**2+(1-a1(h)**2)/sizes
        points = []
        for n in (2, 8, 32, 128, 200):
            shifts = generator.uniform(-np.pi, np.pi, size=(8000, 1))
            phases = haar_phases(n, 8000, generator, h)+shifts
            m_sq = np.abs(np.exp(1j*phases).mean(axis=1))**2
            marginal_fourier = np.exp(1j*phases[:, 0]).mean()
            mean, se = m_sq.mean(), stats.sem(m_sq)
            assert abs(mean-exact[n-2]) < 5*se
            assert abs(marginal_fourier) < .04
            points.append(dict(n=n, mean=mean, se=se, ci95=mean+np.array([-1, 1])*1.96*se,
                               one_coordinate_empirical_first_mode=abs(marginal_fourier)))
        projectivity["mixture"][h] = dict(order=exact, limit=a1(h)**2, mc=points)

    state = np.array([-1, 1])
    parity = state[:, None]*state
    prior = (1+.25*parity)/4

    def record_stats(conditional_joint, selected):
        mass = conditional_joint.sum(axis=(0, 1))
        posterior = conditional_joint / mass
        marg_x = posterior.sum(axis=1)
        marg_y = posterior.sum(axis=0)
        information = np.sum(conditional_joint * np.log2(posterior / (marg_x[:, None, :]*marg_y[None, :, :])))
        p = posterior[:, :, selected]
        x, y = state@p.sum(axis=1), state@p.sum(axis=0)
        correlation = ((p*parity).sum() - x*y)/np.sqrt((1-x*x)*(1-y*y))
        return information, correlation

    records = []
    for strength in np.linspace(0, .95, 61):
        shared = (1+strength*parity[:, :, None]*state)/2
        noisy = (1+.4*strength*parity[:, :, None]*state)/2
        emissions = (1+strength*parity)/2
        independent = (emissions[:, None, :, None]*emissions[None, :, None, :]).reshape(2, 2, 4)
        records.append(dict(strength=strength, shared=record_stats(prior[:, :, None]*shared, 1),
                            noisy=record_stats(prior[:, :, None]*noisy, 1),
                            local=record_stats(prior[:, :, None]*independent, 3)))
    assert records[-1]["shared"][0] > records[-1]["noisy"][0] > records[-1]["local"][0]
    assert records[-1]["shared"][1] > records[-1]["noisy"][1] > records[-1]["local"][1]
    return dict(graph_b=b, graphs=graph_rows, trees=trees, cycles=cycles,
                prior_gamma=gamma, prior=priors, extensive_critical_gamma=1.6,
                projectivity=projectivity, one_coordinate_haar_density=1/(2*np.pi),
                observer_records=records, observer_base_correlation=.25, observer_noise_flip_probability=.3)


def haar_transform(size):
    """Orthonormal Haar details in order of increasing block size."""
    vectors = []
    for scale in range(int(np.log2(size))):
        width = 2**(scale+1)
        for start in range(0, size, width):
            vector = np.zeros(size)
            vector[start:start+width//2] = 1/np.sqrt(width)
            vector[start+width//2:start+width] = -1/np.sqrt(width)
            vectors.append(vector)
    vectors.append(np.full(size, 1/np.sqrt(size)))
    return np.array(vectors)


def group_controls():
    ring_size, tau = 64, 3
    modes = np.arange(21)
    laplacian = 4*np.sin(np.pi*np.arange(ring_size)/ring_size)**2
    heat = np.exp(-tau*laplacian)
    displacement = np.arange(17)
    real_space = np.fft.ifft(heat).real[displacement]
    finite_rank = np.r_[.5, np.full(3, 1/12), np.zeros(17)]
    continuum = tau*(2*np.pi*modes/ring_size)**2
    dispersion_relative_error = np.abs(-np.log(heat[1:5])/continuum[1:5]-1)
    assert dispersion_relative_error.max() < .015
    angular = np.arange(ring_size)*2*np.pi/ring_size
    sampled = (1+np.cos((angular[:, None]-angular)[:, :, None]*np.arange(1, 4)).mean(axis=2))/2
    numerical = np.fft.rfft(sampled[0]).real/ring_size
    assert np.max(np.abs(numerical[modes]-finite_rank)) < 1e-14
    assert np.max(np.abs(np.fft.ifft(heat).imag)) < 1e-14
    assert abs(np.fft.ifft(heat).real.sum()-1) < 1e-14

    size = 32
    scale = np.arange(5)
    basis = haar_transform(size)
    assert np.max(np.abs(basis@basis.T-np.eye(size))) < 1e-14
    magnetization = a1(1.)
    exchangeable = (magnetization**2*np.ones((size, size))+(1-magnetization**2)*np.eye(size))/2
    # This Gaussian control is a sum of independent random block effects at
    # each dyadic scale. Their variance weights are differences in Haar
    # eigenvalues, so the covariance is strictly positive and scale resolved.
    level_eigenvalues = 1.56**scale
    hierarchy = np.eye(size)
    previous = 1.
    for level in range(1, 6):
        width = 2**level
        eig = 1.56**level
        hierarchy += (eig-previous)*np.kron(np.eye(size//width), np.ones((width, width))/width)
        previous = eig

    def scale_stats(cov):
        detail, means, mutual_information = [], [], []
        for s in scale:
            width = 2**s
            aggregation = np.kron(np.eye(size//width), np.full((1, width), 1/width))
            coarse_cov = aggregation@cov@aggregation.T
            diagonal = np.diag(coarse_cov)
            mean_corr = coarse_cov[::2, 1::2].diagonal()/np.sqrt(diagonal[::2]*diagonal[1::2])
            mutual_information.append(np.mean(-.5*np.log1p(-mean_corr**2)))
            means.append(diagonal.mean())
            detail.append(np.mean(diagonal[::2]+diagonal[1::2]-2*coarse_cov[::2, 1::2].diagonal())*width/2)
        means = np.array(means)
        return dict(detail_variance=np.array(detail), block_mean_variance=means,
                    block_variance_contraction=means[1:]/means[:-1],
                    gaussian_sibling_mi_nats=np.array(mutual_information))

    permuted = rng(5, 1).permutation(size)
    exchange = scale_stats(exchangeable)
    exchange_scrambled = scale_stats(exchangeable[np.ix_(permuted, permuted)])
    structured = scale_stats(hierarchy)
    scrambled = scale_stats(hierarchy[np.ix_(permuted, permuted)])
    assert np.allclose(exchange["detail_variance"], exchange["detail_variance"][0])
    assert np.allclose(exchange["detail_variance"], exchange_scrambled["detail_variance"])
    assert np.allclose(structured["detail_variance"], level_eigenvalues)
    assert np.all(structured["block_variance_contraction"] < 1)
    assert np.all(np.diff(structured["block_variance_contraction"]) < 0)
    r_block = 1.56/2
    depth = np.arange(5, 23)
    def series(d):
        return 1 + .28*(1-r_block**d)/(1-r_block)

    depth_contraction = r_block*series(depth-1)/series(depth)
    assert np.isclose(depth_contraction[0], structured["block_variance_contraction"][0])
    assert np.all(np.diff(depth_contraction) > 0)

    trials, pairs, K = 200, 384, 8
    clock = {}
    generator = rng(5, 30)
    for label, noise in (("exchangeable", None), ("cyclic", None), ("nested_0.05", .05), ("nested_0.20", .2)):
        if label == "exchangeable":
            A = generator.integers(0, 2, (trials, pairs, K))
            B = generator.integers(0, 2, (trials, pairs, K))
            precedence = None
        elif label == "cyclic":
            phase = generator.uniform(0, 2*np.pi, (trials, pairs, 1))
            states = np.arange(K)*2*np.pi/K
            A = generator.random((trials, pairs, K)) < .5+.45*np.cos(phase-states)
            B = generator.random((trials, pairs, K)) < .5+.45*np.sin(phase-states)
            precedence = None
        else:
            shared_label = generator.integers(0, 2, (trials, pairs, 1))
            copies, retention = [], []
            for _ in range(2):
                alive = np.minimum.accumulate(generator.random((trials, pairs, K)) >= noise, axis=2)
                retention.append(alive.mean(axis=1))
                copies.append(np.where(alive, shared_label, generator.integers(0, 2, alive.shape)))
            A, B = copies
            mean_retention = np.mean(retention, axis=0)
            precedence = mean_retention.mean(axis=0)
            assert np.all(np.diff(mean_retention, axis=1) <= 0)
        a_centered = A - A.mean(axis=1, keepdims=True)
        b_centered = B - B.mean(axis=1, keepdims=True)
        overlap = np.swapaxes(a_centered, 1, 2) @ b_centered / (pairs-1)
        singular = np.linalg.svd(overlap, compute_uv=False)
        score = singular[:, 0]**2 / np.sum(singular**2, axis=1)
        assert np.all((score >= 1/K) & (score <= 1))
        clock[label] = dict(noise=noise, score=score, mean=score.mean(),
                            ci95=score.mean()+np.array([-1, 1])*stats.t.ppf(.975, trials-1)*stats.sem(score),
                            mean_overlap=overlap.mean(axis=0), mean_nested_record_retention=precedence)
    assert clock["exchangeable"]["mean"] < clock["cyclic"]["mean"] < clock["nested_0.20"]["mean"]
    assert clock["nested_0.20"]["mean"] < clock["nested_0.05"]["mean"]

    d = 16
    positions = np.arange(d)/(d-1)
    base = np.exp(-4*(positions[:, None]-positions[None, :])**2)+.05*np.eye(d)
    record = np.exp(-12*(np.array([.15, .5, .85])[:, None]-positions)**2)
    gram = record.T@record
    reward = np.ones((d, d))
    reward[d//2-1, d//2] = reward[d//2, d//2-1] = 2
    reflection = {}
    for label, weight in (("unweighted", np.ones_like(base)), ("shared_gram", gram), ("off_diagonal", reward)):
        matrix = weight*base
        eigenvalues = np.linalg.eigvalsh(matrix)
        reflection[label] = dict(weight_eigenvalues=np.linalg.eigvalsh(weight),
                                 eigenvalues=eigenvalues, lambda_min=eigenvalues[0], matrix=matrix)
    assert reflection["unweighted"]["lambda_min"] > 0
    assert reflection["shared_gram"]["lambda_min"] > 0
    assert reflection["off_diagonal"]["lambda_min"] < -.1
    return dict(geometry=dict(modes=modes, finite_rank=finite_rank, numerical_fourier_eigenvalues=numerical[modes],
                              laplacian=laplacian[modes], heat_spectrum=heat[modes],
                              low_mode_quadratic_max_relative_error=dispersion_relative_error.max(),
                              continuum_dispersion=continuum, ring_size=ring_size, tau=tau, displacement=displacement, heat_real_space=real_space),
                hierarchy=dict(scale=scale, exchangeable=exchange, exchangeable_scrambled=exchange_scrambled,
                               structured=structured, structured_scrambled=scrambled,
                               large_depth_variance_contraction=r_block,
                               depth=depth, first_step_contraction_by_depth=depth_contraction,
                               gaussian_sibling_mi_scope="Gaussian block controls and Gaussian proxy for Fourier covariance"),
                clock=clock, clock_trials=trials, clock_pairs_per_trial=pairs, clock_states=K,
                clock_matrix_definition="Cross-covariance of centered record bits from two internal memory channels. State order in the nested control is defined by inclusion of retained records.",
                reflection=reflection)


def set_plot_style():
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


def panels(titles):
    fig, axes = plt.subplots(2, 2, figsize=(9.6, 7.1), layout="constrained")
    fig.get_layout_engine().set(w_pad=.13, h_pad=.12, wspace=.11, hspace=.12)
    for index, (ax, title) in enumerate(zip(axes.flat, titles)):
        ax.set_title(f"({chr(97+index)})  {title}", loc="left", fontweight="bold", pad=9)
        ax.grid(axis="y", alpha=.75)
        ax.tick_params(length=3)
    return fig, axes.flat


def inset(ax, rect, xlabel="", ylabel=""):
    sub = ax.inset_axes(rect)
    sub.set_facecolor("white")
    sub.set(xlabel=xlabel, ylabel=ylabel)
    sub.xaxis.label.set_size(8.5)
    sub.yaxis.label.set_size(8.5)
    sub.tick_params(labelsize=8.5, length=2, pad=2)
    sub.yaxis.set_major_locator(MaxNLocator(3))
    sub.xaxis.set_major_locator(MaxNLocator(3))
    return sub


def plot_fourier(data):
    fig, (a, b, c, d) = panels(("Fourier law selection", "Finite-size harmonic degeneracy",
                                 "Noise-dependent ordering thresholds", "Posterior of the lowest harmonic"))
    gamma = data["gamma"]
    baseline = data["anti_alignment"]
    a.plot(gamma, data["pure"]["1"]-baseline, color=COLORS[0], label=r"Pure, $j=1,2,3,4$")
    for index, k in enumerate((2, 3, 4), start=1):
        mixture = data["mixtures"][f"equal_{k}"]
        a.plot(gamma, mixture["full"]-baseline, color=COLORS[index], label=rf"Equal mixture, $K={k}$")
        a.plot(gamma, mixture["restricted_by_density_harmonic"].max(axis=1)-baseline,
               color=COLORS[index], ls=":", alpha=.85)
    a.axhline(0, color=COLORS[5], ls="--", lw=1.2, label="Anti-alignment")
    a.plot([], [], color=COLORS[5], ls=":", label="Single-field mixtures")
    a.set(xlabel=r"Selection strength $\gamma$", ylabel=r"Excess free energy $\Phi+\gamma\log 2$", xlim=(0, 4))
    a.legend(loc="upper left")

    inner = inset(b, [.60, .63, .36, .30], ylabel="Direct MC ratio")
    inner.axhline(1, color=DARK, lw=.7, ls="--")
    for row, color, marker, offset in zip(data["finite_degeneracy"], COLORS, ("o", "s"), (-.10, .10)):
        b.errorbar(np.arange(1, 5)+offset, row["importance_ratio"], yerr=1.96*row["importance_ratio_se"],
                   marker=marker, ls="", ms=4, capsize=2.8, color=color, label=rf"Importance, $n={row['n']}$")
        inner.errorbar(np.arange(1, 5)+offset, row["mc_ratio"], yerr=1.96*row["mc_ratio_se"],
                       marker=marker, ls="", ms=2.7, capsize=1.7, color=color, lw=.75)
    inner.set(xticks=[1, 2, 3, 4], yticks=[0, 4, 8])
    b.axhline(1, color=DARK, lw=1.15, ls="--", label="Exact ratio")
    b.set(xlabel=r"Harmonic $j$", ylabel=r"Partition ratio $Z_n(j,N)/Z_n(1,N)$",
          xticks=np.arange(1, 5), xlim=(.65, 4.35))
    b.set_ylim(.988, 1.024)
    b.legend(loc="upper left", ncol=1)
    inner = inset(b, [.12, .48, .33, .17], ylabel=r"$P_{\rm cond}$")
    inner.plot(np.arange(1, 5), data["conditional_normalization"][-1]["posterior"],
               color=COLORS[2], marker="o", ms=2.8)
    inner.set(xticks=[1, 2, 3, 4], yticks=[.25], ylim=(.19, .31))

    s = data["noise_sigma"]
    critical = data["gamma_c"]
    c.fill_between(s, critical[:, 0], critical[:, 1], color=COLORS[0], alpha=.15)
    c.fill_between(s, critical[:, 1], 6e4, color=COLORS[2], alpha=.10)
    for j in range(4):
        c.plot(s, critical[:, j], color=COLORS[j], label=rf"$j={j+1}$")
        points = [v for v in data["gaussian_integration"] if v["j"] == j+1]
        c.plot([row["sigma"] for row in points], [1/row["quadrature"] for row in points],
               marker="o", mfc="white", mew=.8, ms=3.2, linestyle="", color=COLORS[j])
    c.set(xlabel=r"Noise scale $\sigma$", ylabel=r"Critical strength $\gamma_c$",
          yscale="log", xlim=(0, .8), ylim=(.84, 6e4))
    c.legend(loc="upper left", ncol=2)
    c.text(.42, 1.47, r"$j=1$ ordered", color=COLORS[0], fontsize=8.5, rotation=7)
    c.text(.13, 8, r"$j=1,2$ ordered", color=COLORS[2], fontsize=8.5)

    for index, row in enumerate(data["concentration"]):
        color = COLORS[index]
        d.plot(data["posterior_sigma"], row["posterior"][:, 0], color=color,
               label=rf"$n={row['n']}$")
        d.errorbar([point["sigma"] for point in row["mc"]], [point["posterior"] for point in row["mc"]],
                   yerr=[1.96*point["se"] for point in row["mc"]], fmt="o", mfc="white",
                   ms=3.7, mew=.9, capsize=2, color=color)
    d.axhline(.25, ls=":", lw=1, color=COLORS[5])
    d.errorbar([], [], yerr=[], fmt="o", mfc="white", ms=3.7, color=COLORS[5], label="Importance MC")
    d.set(xlabel=r"Noise scale $\sigma$", ylabel=r"$P_n(j=1\mid\sigma,\gamma=2)$",
          xlim=(0, .5), ylim=(.2, 1.045))
    d.legend(loc="lower right", bbox_to_anchor=(1, .07), ncol=2)
    return fig


def plot_window(data):
    fig, (a, b, c, d) = panels(("Joint noise and size scaling", "Three regimes of posterior odds",
                                 "Growing harmonic cutoff", "Derivative of the log partition"))
    x = data["c"]
    line_styles = (":", "-.", "--", "-")
    for (n, row), style in zip(data["collapse"].items(), line_styles):
        for index, j in enumerate((2, 3)):
            a.plot(x, row["delta"][:, index], color=COLORS[index], ls=style, alpha=.88)
    for j in (2, 3):
        a.plot(x, data["alpha"]*(j*j-1)*x, color=DARK, lw=1.05)
    for index, j in enumerate((2, 3)):
        a.plot([], [], color=COLORS[index], label=rf"$j={j}$")
    for n, style in zip(data["collapse"], line_styles):
        a.plot([], [], color=COLORS[5], ls=style, label=rf"$n={n}$")
    a.plot([], [], color=DARK, lw=1.05, label="Limit")
    a.set(xlabel=r"Joint scale $c=n\sigma_n^2$", ylabel=r"$\log Z_n(1)-\log Z_n(j)$", xlim=(0, 3))
    a.legend(loc="upper left", ncol=2)

    labels = ("Subcritical", r"Critical, $c=0.5$", r"Critical, $c=1.5$", "Supercritical")
    for index, (row, label) in enumerate(zip(data["odds"].values(), labels)):
        b.plot(data["odds_sizes"], row["odds"], color=COLORS[index], label=label)
        b.axhline(row["limit"], color=COLORS[index], alpha=.65, ls=":", lw=1)
    b.set(xlabel=r"System size $n$", ylabel=r"Posterior odds $P_n(2)/P_n(1)$", ylim=(-.045, 1.05))
    b.legend(loc="upper right", bbox_to_anchor=(1, .84))

    for index, (key, label) in enumerate(zip(
        ("moderate", "subcritical", "critical"),
        (r"$J=n,\ \sigma_n=n^{-1/4}$", r"$J=\lfloor\sqrt{n}\rfloor,\ \sigma_n=n^{-3/4}$",
         r"$J=n,\ n\sigma_n^2=0.5$"),
    )):
        c.semilogx([row["n"] for row in data["uv"]], [row[key]["posterior"] for row in data["uv"]],
                   marker=("o", "s", "^")[index], ms=3.3, color=COLORS[index], label=label)
    c.axhline(data["theta_limit"], color=COLORS[2], lw=1, ls=":", label="Theta-series limit")
    c.set(xlabel=r"System size $n$", ylabel=r"Lowest-harmonic posterior $P_n(1)$", ylim=(-.025, 1.04))
    c.legend(loc="center right")

    row = data["derivative"]
    d.plot(row["b"], row["expectation"], color=COLORS[0], label="Tilted expectation")
    d.plot(row["b"][::6], row["finite_difference"][::6], linestyle="", marker="o", mfc="white",
           mew=.9, color=COLORS[1], ms=4, label="Central difference")
    d.set(xlabel=r"Attenuation $b$", ylabel=r"$\partial_b\log Z_n(b)$", xlim=(.08, 1.02))
    d.legend(loc="lower right")
    inner = inset(d, [.16, .60, .38, .31], xlabel=r"$b$", ylabel=r"Rel. error $\times 10^9$")
    inner.plot(row["b"], row["absolute_relative_error"]*1e9, color=COLORS[1], lw=1.05)
    return fig


def plot_fluctuations(data):
    fig, (a, b, c, d) = panels(("Density at the critical point", "Critical-window crossover",
                                 "Critical moments and Binder ratio", "Log selection and mean-field XY"))
    r = data["r"]
    finite = data["finite"]
    for index, (n, row) in enumerate(finite.items()):
        if n <= 256:
            a.plot(r, row["density"], color=COLORS[index], alpha=.83,
                   ls=("-", "--", "-.", "-", "--")[index], label=rf"$n={n}$")
    a.plot(r, data["crossover"][0]["limit"], color=DARK, ls=":", lw=2.1, label="Limit")
    hist = data["sampling_checks"][128]
    a.stairs(hist["hist_density"], hist["hist_edges"], color=COLORS[3], alpha=.44, lw=1)
    active = hist["hist_density"] > 0
    centers = (hist["hist_edges"][1:]+hist["hist_edges"][:-1])/2
    a.errorbar(centers[active], hist["hist_density"][active], yerr=hist["hist_ci95_halfwidth"][active],
               fmt=".", ms=2.5, lw=.75, alpha=.6, color=COLORS[3], label=r"MCMC, $n=128$")
    a.set(xlabel=r"Rescaled order $r=n^{1/4}m$", ylabel=r"Density at $u=0$", xlim=(0, 2.3))
    a.legend(loc="upper right", ncol=2)

    for index, (u, row) in enumerate(data["crossover"].items()):
        b.plot(r, row["limit"], color=COLORS[index], label=rf"$u={u}$")
        b.plot(r[::10], row["density"][::10], color=COLORS[index], marker="o", mfc="white",
               ms=3.1, mew=.75, ls="")
    b.plot([], [], color=COLORS[5], marker="o", mfc="white", ms=3.1, ls="", label=r"$n=256$")
    b.set(xlabel=r"Rescaled order $r$", ylabel="Density", xlim=(0, 3))
    b.legend(loc="upper right", ncol=2)

    inv_root = 1/np.sqrt(np.array(list(finite)))
    for index, (key, label, marker) in enumerate(zip(
        ("second_moment", "fourth_moment", "binder"),
        (r"$\mathbb{E}[R_n^2]$", r"$\mathbb{E}[R_n^4]$", "Binder ratio"),
        ("o", "s", "^"),
    )):
        c.plot(inv_root, [row[key] for row in finite.values()], color=COLORS[index], marker=marker,
               ms=4.2, label=label)
        c.plot(0, data["limits"][key], color=COLORS[index], marker=marker, mfc="white", ms=5)
        c.axhline(data["limits"][key], color=COLORS[index], lw=.8, ls=":", alpha=.7)
    c.plot([], [], ls="", marker="o", color=COLORS[5], mfc="white", ms=4.5, label="Exact limit")
    c.set(xlabel=r"Inverse size $1/\sqrt{n}$", ylabel="Moment or ratio", xlim=(-.01, .265))
    c.legend(loc="center right", ncol=2)

    d.plot(r, data["xy"]["density_log"], color=COLORS[0], label=r"Log selection, $3r^4/4$")
    d.plot(r, data["xy"]["density_xy"], color=COLORS[1], ls="--", label=r"Mean-field XY, $r^4/4$")
    d.text(1.77, .58, r"Binder ratio $\pi/2$" "\n" r"$\beta=1/2$, finite-size scale $n^{-1/4}$",
           va="top", ha="left", fontsize=8.5)
    d.set(xlabel=r"Rescaled order $r$", ylabel="Limiting density", xlim=(0, 3))
    d.legend(loc="upper right")
    return fig


def plot_robustness(data):
    fig, (a, b, c, d) = panels(("Annealed and quenched partitions", "Prior perturbations",
                                 "Projective Haar marginals", "Internal record conditioning"))
    for index, n in enumerate((24, 32)):
        rows = [row for row in data["graphs"] if row["n"] == n]
        gamma = np.array([row["gamma"] for row in rows])
        mean = np.array([row["quenched"] for row in rows])
        lower = np.array([row["quenched_ci95"][0] for row in rows])
        upper = np.array([row["quenched_ci95"][1] for row in rows])
        color = COLORS[index]
        a.plot(gamma, [row["annealed"] for row in rows], color=color, ls="--",
               label=rf"Annealed, $n={n}$")
        a.errorbar(gamma, mean, yerr=[mean-lower, upper-mean], color=color, marker=("o", "s")[index],
                   ms=3.6, capsize=2.5, label=rf"Quenched, $n={n}$")
        tree = next(row for row in data["trees"] if row["n"] == n and row["harmonic"] == 1)
        a.plot((n-1)/n, tree["log_z_per_vertex"], color=color, ls="", marker="D", mfc="white", ms=3.8)
    a.plot([], [], marker="D", mfc="white", color=COLORS[5], ls="", ms=3.8, label="Tree exact")
    a.set(xlabel=r"Edges per vertex $M/n$", ylabel=r"Log partition per vertex", xlim=(.3, 8.4))
    a.legend(loc="lower left", ncol=2)
    inner = inset(a, [.59, .64, .36, .28], xlabel=r"Cycle length $L$", ylabel=r"Cycle excess")
    inner.semilogy([row["length"] for row in data["cycles"]], [row["excess"] for row in data["cycles"]],
                   marker="o", ms=2.4, lw=.9, color=COLORS[2])
    inner.set(xticks=[3, 7, 12], yticks=[1e-5, 1e-2], ylim=(1e-6, .15))

    gamma = data["prior_gamma"]
    for n, style, alpha in ((32, ":", .65), (128, "--", .78), (512, "-", 1)):
        row = data["prior"][n]
        for index, (key, label) in enumerate((
            ("haar", "Haar"), ("subextensive_plus", r"$+0.5\sqrt{n}$"),
            ("subextensive_minus", r"$-0.5\sqrt{n}$"), ("extensive_minus", r"$-0.6n$"),
        )):
            b.plot(gamma, row[key], ls=style, color=COLORS[index], alpha=alpha,
                   label=label if n == 512 else None)
        b.plot([], [], color=COLORS[5], ls=style, label=rf"$n={n}$")
    b.axvline(1, color=COLORS[0], ls=":", alpha=.65, lw=1)
    b.axvline(1.6, color=COLORS[3], ls=":", alpha=.65, lw=1)
    b.set(xlabel=r"Selection strength $\gamma$", ylabel=r"$\mathbb{E}[m_n^2]$", xlim=(0, 3))
    b.legend(loc="upper left", ncol=2)

    project = data["projectivity"]
    for index, (h, row) in enumerate(project["mixture"].items()):
        label = "Model A" if h == 0 else rf"Model B, $h={h:g}$"
        c.semilogx(project["n"], row["order"], color=COLORS[index], label=label)
        c.errorbar([point["n"] for point in row["mc"]], [point["mean"] for point in row["mc"]],
                   yerr=[1.96*point["se"] for point in row["mc"]], fmt="o", mfc="white",
                   ms=3.2, mew=.75, capsize=1.8, color=COLORS[index])
    c.set(xlabel=r"System size $n$", ylabel=r"$\mathbb{E}[m_n^2]$", xlim=(1.8, 230), ylim=(0, .87))
    c.legend(loc="lower right", bbox_to_anchor=(.98, .32), ncol=2)
    inner = inset(c, [.59, .77, .35, .17], xlabel=r"Phase $\phi$", ylabel="Haar density")
    value = data["one_coordinate_haar_density"]
    inner.axhline(value, color=DARK, ls="--", lw=1)
    inner.set(xlim=(-np.pi, np.pi), xticks=[-np.pi, 0, np.pi], xticklabels=[r"$-\pi$", "0", r"$\pi$"],
              ylim=(0, .24), yticks=[0, value], yticklabels=["0", r"$1/(2\pi)$"])

    settings = data["observer_records"]
    strength = [row["strength"] for row in settings]
    for index, (key, label) in enumerate((("shared", "Shared"), ("noisy", "Noisy shared"), ("local", "Independent local"))):
        values = np.array([row[key] for row in settings])
        d.plot(strength, values[:, 0], color=COLORS[index], label=label)
        d.plot(strength, values[:, 1], color=COLORS[index], ls="--")
    d.plot([], [], color=COLORS[5], label="Information")
    d.plot([], [], color=COLORS[5], ls="--", label="Correlation")
    d.set(xlabel="Record coupling strength", ylabel="Conditional MI (bits) or correlation",
          xlim=(0, .95), ylim=(-.035, 1.05))
    d.legend(loc="upper left", ncol=2)
    return fig


def plot_controls(data):
    fig, (a, b, c, d) = panels(("Fourier and spatial spectra", "Variance across block scales",
                                 "Rank-one internal clock score", "Reflection matrix spectrum"))
    geom = data["geometry"]
    a.plot(geom["modes"], geom["heat_spectrum"], color=COLORS[0], label="Ring heat kernel")
    a.plot(geom["modes"], geom["finite_rank"], color=COLORS[1], marker="o", ms=3.2,
           ls="", label=r"All-to-all, $J=3$")
    a.set(xlabel=r"Fourier mode $k$", ylabel=r"Eigenvalue $\lambda_k$", xlim=(-.6, 20.6), ylim=(-.05, 1.04))
    a.legend(loc="upper right")
    a.text(.55, .75, r"$-\log\lambda_k=4\tau\sin^2(\pi k/L)$",
           transform=a.transAxes, fontsize=8.5)
    inner = inset(a, [.56, .35, .38, .31], xlabel=r"Ring separation $d$", ylabel=r"$K_{\tau}(d)$")
    inner.semilogy(geom["displacement"], geom["heat_real_space"], color=COLORS[0], lw=1)
    inner.set(xticks=[0, 8, 16], yticks=[1e-6, 1e-3, 1])

    hierarchy = data["hierarchy"]
    scale = hierarchy["scale"]
    for index, (key, label, style) in enumerate((
        ("structured", "Hierarchical blocks", "-"),
        ("structured_scrambled", "Scrambled blocks", "--"),
        ("exchangeable", "All-to-all, either grouping", "-."),
    )):
        b.plot(scale, hierarchy[key]["detail_variance"], color=COLORS[index], label=label,
               ls=style, marker=("o", "s", "^")[index], ms=4)
    b.set(xlabel=r"Dyadic scale $s$", ylabel="Normalized Haar detail variance", xticks=scale, ylim=(0, 7.3))
    b.legend(loc="upper left")
    inner = inset(b, [.12, .45, .35, .21], xlabel=r"$s$", ylabel="Contraction")
    inner.plot(scale[1:], hierarchy["structured"]["block_variance_contraction"],
               color=COLORS[0], marker="o", ms=2.4, lw=.9)
    inner.axhline(hierarchy["large_depth_variance_contraction"], color=COLORS[5], ls=":", lw=1)
    inner.set(xticks=[1, 2, 3, 4], ylim=(.57, .83), yticks=[.60, .70, .78])

    clock = data["clock"]
    positions = np.arange(1, 5)
    boxes = c.boxplot([row["score"] for row in clock.values()], positions=positions, widths=.52,
                      showfliers=False, patch_artist=True, medianprops={"color": DARK, "linewidth": 1},
                      whiskerprops={"color": COLORS[5]}, capprops={"color": COLORS[5]})
    for index, (box, row) in enumerate(zip(boxes["boxes"], clock.values())):
        color = COLORS[index]
        box.set(facecolor=mpl.colors.to_rgba(color, .17), edgecolor=color, linewidth=1)
        mean = row["mean"]
        ci = row["ci95"]
        c.errorbar(positions[index]+.32, mean, yerr=[[mean-ci[0]], [ci[1]-mean]],
                   marker="o", color=color, ms=3.5, capsize=2.4)
    c.plot([], [], marker="o", ls="", color=COLORS[5], ms=3.5, label="Mean and 95% CI")
    c.set(ylabel=r"$R_{\rm clock}=\sigma_1^2/\|M\|_F^2$", xticks=positions,
          xticklabels=["Exchangeable", "Cyclic", "Nested\n" r"$\epsilon=0.05$", "Nested\n" r"$\epsilon=0.20$"],
          ylim=(.12, 1.045))
    c.legend(loc="upper left")

    for index, (key, label) in enumerate((
        ("unweighted", "Unweighted"), ("shared_gram", "Shared-record Gram"), ("off_diagonal", "Off-diagonal reward"),
    )):
        eigenvalues = data["reflection"][key]["eigenvalues"]
        d.plot(np.arange(1, len(eigenvalues)+1), eigenvalues, color=COLORS[index],
               marker=("o", "s", "^")[index], ms=3.2, mfc="white",
               ls=("-", "--", "-.")[index], label=label)
    d.axhline(0, color=DARK, lw=.85, ls=":")
    d.set(xlabel="Eigenvalue index (ascending)", ylabel=r"Eigenvalue of $M_W$", xlim=(.4, 16.5))
    d.legend(loc="upper left")
    return fig


def print_summary(results, elapsed):
    fourier = results["fourier_law_selection"]
    window = results["joint_critical_window"]
    fluct = results["critical_fluctuations"]
    robust = results["annealed_quenched_robustness"]
    controls = results["geometry_clock_rp"]
    print(f"{'Verification':<44} Result")
    print(f"{'Noise quadrature max abs. error':<44} {max(x['absolute_error'] for x in fourier['gaussian_integration']):.3g}")
    print(f"{'Fourier exact partition ratios':<44} 1 at n=16 and n=32, all four harmonics")
    print(f"{'Log partition derivative max rel. error':<44} {window['derivative']['max_absolute_relative_error']:.3g}")
    print(f"{'Scaling max residuals at n=160 (j=2,3)':<44} {window['collapse'][160]['max_abs_residual']}")
    print(f"{'Critical E[R^2], E[R^4], Binder':<44} "
          + ", ".join(f"{v:.8f}" for v in fluct["limits"].values()))
    print(f"{'Critical MCMC KS, n=64 and 128':<44} "
          + ", ".join(f"{row['ks_mcmc']:.5f}" for row in fluct["sampling_checks"].values()))
    print(f"{'Annealed minus quenched at M/n=4':<44} "
          + ", ".join(f"n={row['n']}: {row['gap']:.5f}" for row in robust["graphs"] if row["gamma"] == 4))
    print(f"{'Internal clock means':<44} "
          + ", ".join(f"{row['mean']:.5f}" for row in controls["clock"].values()))
    print(f"{'Reflection minimum eigenvalues':<44} "
          + ", ".join(f"{row['lambda_min']:.6f}" for row in controls["reflection"].values()))
    print(f"{'Runtime (seconds)':<44} {elapsed:.3f}")


def main():
    start = perf_counter()
    functions = (group_fourier, group_window, group_fluctuations, group_robustness, group_controls)
    plots = (plot_fourier, plot_window, plot_fluctuations, plot_robustness, plot_controls)
    results = {"seed": SEED, "schema_version": 1}
    for key, compute in zip(FIGURES, functions):
        results[key] = compute()
    (ROOT / "experiments").mkdir(exist_ok=True)
    figures = ROOT / "paper" / "figures"
    figures.mkdir(parents=True, exist_ok=True)
    set_plot_style()
    for index, (key, plot) in enumerate(zip(FIGURES, plots), start=1):
        fig = plot(results[key])
        fig.savefig(figures / f"ls_fig{index}_{key}.pdf",
                    metadata={"CreationDate": None, "ModDate": None})
        plt.close(fig)
    destination = ROOT / "experiments" / "law_selection_results.json"
    destination.write_text(json.dumps(results, default=serializable, sort_keys=True,
                                      indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print_summary(results, perf_counter()-start)


if __name__ == "__main__":
    main()
