#!/usr/bin/env python3
"""Step 2 experiments. Run from any directory with NumPy, SciPy and Matplotlib."""

import json
import math
import os
from pathlib import Path
import tempfile
from itertools import combinations, product

# Small dense operations are faster and reproducible without BLAS worker pools.
for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
                 "MKL_NUM_THREADS"):
    os.environ[variable] = "1"
os.environ.setdefault("MPLCONFIGDIR", str(Path(tempfile.gettempdir()) / "tongworld-mpl"))

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy import __version__ as scipy_version
from scipy import integrate, optimize, special

ROOT = Path(__file__).resolve().parents[1]
COLORS = ("#0072B2", "#D55E00", "#009E73", "#CC79A7", "#E69F00")
STYLES = (":", "--", "-.")
METADATA = {"CreationDate": None}
BUBBLE_B = .9
BETA = np.log1p(BUBBLE_B**2 / 2)


def flow_polynomial(edges, laws):
    """Coefficients in b of the normalized partition, from integer flow counts."""
    incidence = np.zeros((1 + max(max(edge) for edge in edges), len(edges)), dtype=int)
    for index, (source, target) in enumerate(edges):
        incidence[source, index] = laws[index]
        incidence[target, index] = -laws[index]
    signs = np.array(list(product((-1, 0, 1), repeat=len(edges))))
    degrees = np.count_nonzero(signs[np.all(signs @ incidence.T == 0, axis=1)], axis=1)
    return np.bincount(degrees, minlength=len(edges) + 1) / 2.**np.arange(len(edges) + 1)


def angular_quadrature(edges, laws, b):
    # Each angle integrand is a trigonometric polynomial. A periodic tensor
    # rule with more nodes than its maximal frequency integrates it exactly.
    nodes = 1 + sum(laws)
    grid = np.indices((nodes,) * (1 + max(max(edge) for edge in edges)))
    factors = np.array([np.cos(2*np.pi*j*(grid[i] - grid[k]) / nodes).ravel()
                        for (i, k), j in zip(edges, laws)])
    return np.array([np.prod(1 + value*factors, axis=0).mean() for value in b])


def fourier_experiment():
    b = np.linspace(0, 1, 101)
    edges = [(0, 1)] * 3
    theta = []
    for laws, expected in [
        ((1, 1, 1), [1, 0, 1.5, 0]), ((1, 1, 2), [1, 0, .5, .25]),
        ((1, 2, 3), [1, 0, 0, .25]), ((1, 2, 4), [1, 0, 0, 0]),
    ]:
        coefficients = flow_polynomial(edges, laws)
        np.testing.assert_array_equal(coefficients, expected)
        exact = np.polynomial.polynomial.polyval(b, coefficients)
        numerical = angular_quadrature(edges, laws, b)
        theta.append(dict(laws=laws, coefficients=coefficients, exact=exact,
                          quadrature=numerical, max_error=np.max(abs(exact - numerical))))
    assert max(row["max_error"] for row in theta) < 1e-13

    # Independent uniform path laws; average the shared-edge law independently.
    q = 4
    laws = range(1, q + 1)
    glued = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
    shared = [(0, 1), (1, 2), (2, 0), (1, 3), (3, 0)]
    glued_weights = np.empty((q, q, len(b)))
    shared_weights = np.empty_like(glued_weights)
    for j, k in product(laws, repeat=2):
        glued_weights[j-1, k-1] = np.polynomial.polynomial.polyval(
            b, flow_polynomial(glued, [j]*3 + [k]*3))
        shared_poly = np.mean([flow_polynomial(shared, [h, j, j, k, k]) for h in laws], axis=0)
        shared_weights[j-1, k-1] = np.polynomial.polynomial.polyval(b, shared_poly)
    agree_glued, agree_shared = [np.trace(w, axis1=0, axis2=1) / w.sum(axis=(0, 1))
                                 for w in (glued_weights, shared_weights)]
    np.testing.assert_allclose(agree_glued, 1/q, rtol=0, atol=1e-15)
    assert np.all(agree_shared[1:] > 1/q)
    return dict(b=b, theta=theta, q=q, articulation=agree_glued, edge_overlap=agree_shared,
                overlap_prior="Independent uniform triangle path laws and shared-edge law.")


def critical_coupling(q):
    return 2. if q == 2 else 2*(q-1)*np.log(q-1)/(q-2)


def ordered_potts(q, coupling):
    """Largest one-dominant maximizer, selecting the ordered branch at coexistence."""
    if coupling < critical_coupling(q) or (q == 2 and coupling == 2):
        return 1/q
    # In the standard order coordinate s, pmax=(1+(q-1)s)/q.
    jump = (q-2)/(q-1)
    if coupling == critical_coupling(q):
        return (1+(q-1)*jump)/q

    def equation(s):
        if s == 0:
            return q - coupling
        return (np.log1p((q-1)*s) - np.log1p(-s))/s - coupling

    s = optimize.brentq(equation, jump, 1-1e-13)
    return (1+(q-1)*s)/q


def ordered_histograms(total, bins, ceiling):
    """Enumerate permutation representatives of all occupancy histograms."""
    if bins == 1:
        yield (total,)
        return
    for first in range((total+bins-1)//bins, min(total, ceiling)+1):
        for rest in ordered_histograms(total-first, bins-1, first):
            yield (first, *rest)


def potts_exact(n, q, gamma):
    hist = np.array(list(ordered_histograms(n, q, n)), dtype=np.int16)
    # The final bin in the recursion inherits the next-to-last bin's bound.
    assert np.all(hist[:, 1:] <= hist[:, :-1])
    logfact = special.gammaln(np.arange(n+1) + 1)
    multiplicities = np.stack([(hist == hist[:, [i]]).sum(axis=1) for i in range(q)], axis=1)
    log_orbit = logfact[q] - (logfact[multiplicities] / multiplicities).sum(axis=1)
    log_count = logfact[n] - logfact[hist].sum(axis=1) + log_orbit
    np.testing.assert_allclose(special.logsumexp(log_count), n*np.log(q), atol=1e-11, rtol=0)
    pairs = ((hist.astype(int)**2).sum(axis=1) - n)//2
    # Aggregate by equal-pair count before evaluating the gamma grid.
    weights = np.exp(log_count - n*np.log(q))
    mass = np.bincount(pairs, weights=weights)
    max_mass = np.bincount(pairs, weights=weights*hist[:, 0]/n)
    energy = BETA * gamma[:, None] * np.flatnonzero(mass) / n
    energy -= energy.max(axis=1, keepdims=True)
    energy = np.exp(energy)
    mask = mass > 0
    return (energy @ max_mass[mask]) / (energy @ mass[mask])


def potts_importance(n, q, gamma):
    """IID mixture sampling covers both modes even at first-order coexistence."""
    seed, draws = 20261204, 65536
    rng = np.random.default_rng(seed)
    p = np.linspace(1/q, .998, 25)
    proposals = np.column_stack([p, np.repeat(((1-p)/(q-1))[:, None], q-1, axis=1)])
    counts = rng.multinomial(n, proposals[rng.integers(len(p), size=draws)])
    # Weight by the color-symmetrized proposal. Permuting each sampled
    # histogram would leave this weight and the statistic unchanged.
    log_proposal = np.full(draws, -np.inf)
    minority = (1-p)/(q-1)
    for color in range(q):
        log_components = n*np.log(minority) + counts[:, [color]]*np.log(p/minority)
        log_proposal = np.logaddexp(log_proposal, special.logsumexp(log_components, axis=1))
    log_proposal -= np.log(q*len(p))
    pairs = ((counts**2).sum(axis=1)-n)/2
    order = counts.max(axis=1)/n
    means, errors, ess = [], [], []
    for density in gamma:
        log_w = density * BETA * pairs/n - log_proposal
        w = special.softmax(log_w)
        mean = w @ order
        means.append(mean)
        errors.append(np.linalg.norm(w * (order - mean)))
        ess.append(1/(w @ w))
    return dict(mean=np.array(means), standard_error=np.array(errors), ess=np.array(ess),
                seed=seed, draws=draws, proposal_dominant_probabilities=p)


def potts_experiment():
    result = {}
    for q in (2, 3, 4, 6):
        gc = critical_coupling(q)/BETA
        gamma = np.unique(np.r_[np.linspace(0, 14, 121), gc, np.linspace(gc-.55, gc+.55, 27)])
        exact = {n: potts_exact(n, q, gamma) for n in ((128,) if q == 6 else (32, 64, 128))}
        high = np.r_[gc, gamma[gamma > gc]]
        result[q] = dict(gamma_c=gc, left=1/q, right=(q-1)/q,
                         gamma=gamma, exact=exact, ordered_gamma=high,
                         ordered=[ordered_potts(q, g*BETA) if g > gc else (q-1)/q for g in high])
        if q == 6:
            mc = potts_importance(128, q, gamma)
            mc["max_absolute_error"] = np.max(abs(mc["mean"] - exact[128]))
            mc["max_error_in_standard_errors"] = np.max(
                abs(mc["mean"] - exact[128]) / mc["standard_error"])
            assert mc["max_absolute_error"] < .02 and mc["max_error_in_standard_errors"] < 5
            result[q]["monte_carlo"] = mc
    qs = np.unique(np.geomspace(3, 10000, 90).astype(int))
    return dict(b=BUBBLE_B, beta=BETA, cases=result, boundary_q=qs,
                boundary_ratio=[critical_coupling(int(q))/BETA/np.log(q) for q in qs],
                boundary_limit=2/BETA,
                pair_weight="(1+b^2/2)^(gamma/n) per equal unordered pair (mean-field scaling)")


def moment_terms(n, checks):
    """Log polynomial coefficients from [z^k] I0(2 sqrt(z))^n."""
    k = np.arange(checks+1)
    log_factorial = special.gammaln(k+1)
    coefficients = -2*log_factorial
    count = 1
    while count < n:
        coefficients = np.array([special.logsumexp(coefficients[:i+1]
                                                  + coefficients[i::-1])
                                 for i in k])
        count *= 2
    assert count == n
    log_moments = coefficients + 2*(log_factorial - k*np.log(n))
    np.testing.assert_allclose(np.exp(log_moments[1:3]), [1/n, (2*n-1)/n**3],
                               atol=1e-15, rtol=0)
    return special.gammaln(checks+1) - log_factorial - log_factorial[::-1] + log_moments


def kluyver_log_density(n, m, order, width):
    """Cartesian Bessel inversion with exponential tilt along the radial axis."""
    nodes, weights = special.roots_legendre(order)
    nodes, weights = (nodes+1)/2, weights/2
    h = np.array([optimize.brentq(lambda t: special.i1e(t)/special.i0e(t)-x,
                                 0, 32, xtol=1e-13) for x in m])
    log_i0 = np.log(special.i0e(h)) + h
    transverse = np.divide(m, h, out=np.full_like(m, .5), where=h > 0)
    longitudinal = 1 - transverse - m*m
    dx, dy = width/np.sqrt(n*longitudinal), width/np.sqrt(n*transverse)
    x = dx[:, None, None]*nodes[None, :, None]
    y = dy[:, None, None]*nodes[None, None, :]
    z = np.sqrt((h[:, None, None] + 1j*x)**2 - y*y)
    characteristic = special.ive(0, z)*np.exp(abs(z.real)-log_i0[:, None, None])
    integrand = (characteristic**n*np.exp(-1j*n*m[:, None, None]*x)).real
    inversion = np.sum(integrand * weights[:, None] * weights, axis=(1, 2))*dx*dy
    assert np.all(inversion > 0)
    with np.errstate(divide="ignore"):
        return np.log(2*n*n/np.pi*m*inversion) + n*(log_i0 - h*m)


def critical_z(w):
    return np.sqrt(np.pi/12)*special.erfcx(-np.asarray(w)/np.sqrt(3))


def joint_experiment():
    u, v_density = 1., .4
    v = np.linspace(0, 2, 161)
    laws = np.arange(1, 5)
    w = u - v[:, None]*laws**2
    limit = critical_z(w)
    limit /= limit.sum(axis=1, keepdims=True)
    posterior, errors, checks_by_n = {}, {}, {}
    for n in (32, 128, 512, 1024, 2048):
        checks = math.floor(n + u*math.sqrt(n))
        checks_by_n[n] = checks
        log_z = special.logsumexp(moment_terms(n, checks) -
                                  (v[:, None, None]*laws[None, :, None]**2
                                   / np.sqrt(n))*np.arange(checks+1), axis=-1)
        posterior[n] = special.softmax(log_z, axis=1)
        errors[n] = np.max(abs(posterior[n]-limit), axis=0)
    r_plot = np.linspace(0, 2.4, 241)
    wd = u - v_density* laws[:3]**2
    asymptotic = r_plot[:, None]*np.exp(r_plot[:, None]**2*wd
                                       - .75*r_plot[:, None]**4)/critical_z(wd)
    density, inversion_error, normalization_error = {}, {}, {}
    for n in (64, 256):
        checks = math.floor(n + u*math.sqrt(n))
        checks_by_n[n] = checks
        r = np.linspace(0, .92*n**.25, 481)
        m = r/n**.25
        log_base = kluyver_log_density(n, m, 40, 16)
        refined = kluyver_log_density(n, m[::12], 54, 20)
        inversion_error[n] = np.max(abs(np.expm1(log_base[12::12] - refined[1:])))
        attenuation = np.exp(-v_density* laws[:3]**2/np.sqrt(n))
        terms = moment_terms(n, checks) + np.arange(checks+1)*np.log(attenuation[:, None])
        log_z = special.logsumexp(terms, axis=1)
        weighted = np.exp(log_base[:, None] + checks*np.log1p(m[:, None]**2*attenuation)
                          - log_z)/n**.25
        normalization_error[n] = np.max(abs(integrate.simpson(weighted, x=r, axis=0)-1))
        assert inversion_error[n] < 1e-7 and normalization_error[n] < 1e-7
        density[n] = np.column_stack([np.interp(r_plot, r, column) for column in weighted.T])
    max_errors = {n: error.max() for n, error in errors.items()}
    slope = np.polyfit(np.log(list(max_errors)), np.log(list(max_errors.values())), 1)[0]
    assert -.60 < slope < -.40
    return dict(u=u, v_density=v_density, v=v, checks=checks_by_n, laws=laws, r=r_plot,
                densities=density, limiting_density=asymptotic, posterior=posterior,
                limiting_posterior=limit, posterior_grid_sup_error_by_law=errors,
                posterior_grid_sup_error=max_errors, posterior_loglog_slope=slope,
                kluyver_relative_refinement_error=inversion_error,
                radial_normalization_error=normalization_error)


def pauli(size, mask, axis):
    basis = np.arange(2**size)
    if axis == "X":
        return np.eye(len(basis))[basis ^ mask]
    return np.diag([(-1)**(int(i) & mask).bit_count() for i in basis])


def stabilizer_projector(size, generators):
    identity = np.eye(2**size)
    projector = identity.copy()
    for axis, mask in generators:
        projector = projector @ ((identity + pauli(size, mask, axis))/2)
    np.testing.assert_array_equal(projector @ projector, projector)
    np.testing.assert_array_equal(projector.T, projector)
    return projector


def local_witness(projector, size):
    rank = np.trace(projector)
    result = {}
    for axis in ("Z", "X"):
        residuals = []
        for site in range(size):
            compressed = projector @ pauli(size, 1 << site, axis) @ projector
            scalar = np.trace(compressed)/rank
            eigenvalues = np.linalg.eigvalsh(compressed - scalar*projector)
            residuals.append(round(float(np.max(abs(eigenvalues))), 14))
        result[axis] = residuals
    return result


def pure_density(amplitudes):
    return np.outer(amplitudes, amplitudes)/np.dot(amplitudes, amplitudes)


def kp_entropy(amplitudes, size, regions):
    """Finite-region von Neumann entropies in bits, with explicit edge sets."""
    tensor = amplitudes.reshape([2]*size).transpose()
    entropies = {}
    for count in (1, 2, 3):
        for group in combinations(range(3), count):
            part = tuple(site for index in group for site in regions[index])
            other = tuple(site for site in range(size) if site not in part)
            matrix = tensor.transpose(part+other).reshape(2**len(part), -1)
            probabilities = np.linalg.svd(matrix, compute_uv=False)**2
            probabilities /= probabilities.sum()
            entropies["".join("ABC"[index] for index in group)] = round(
                float(-special.xlogy(probabilities, probabilities).sum()/np.log(2)), 14)
    gamma = -sum((-1)**(len(label)+1)*value for label, value in entropies.items())
    return dict(regions=regions, entropies_bits=entropies, minus_I3_bits=gamma)


def toric_square():
    """Periodic square cellulation, with distinct edges even for L=2."""
    edge = {(x, y, axis): 1 << index for index, (x, y, axis) in
            enumerate(product(range(2), range(2), range(2)))}
    generators = []
    plaquettes = []
    for x, y in product(range(2), repeat=2):
        star = [edge[x, y, 0], edge[x, y, 1], edge[1-x, y, 0], edge[x, 1-y, 1]]
        face = [edge[x, y, 0], edge[1-x, y, 1], edge[x, 1-y, 0], edge[x, y, 1]]
        generators.extend([("X", sum(star)), ("Z", sum(face))])
        plaquettes.append([mask.bit_length()-1 for mask in face])
    projector = stabilizer_projector(8, generators)
    face = plaquettes[0]
    kp = kp_entropy(projector[:, 0], 8, [[face[0]], [face[1]], face[2:]])
    assert kp["minus_I3_bits"] == 1
    return projector, dict(stabilizers=generators, plaquettes=plaquettes, finite_kp=kp)


def quantum_experiment():
    basis = np.eye(16)
    product_state = basis[0]
    cluster_state = np.array([(-1)**sum(bool(index & (1 << i)) and
                                        bool(index & (1 << ((i+1) % 4)))
                                        for i in range(4)) for index in range(16)])
    ghz_projector = np.diag(basis[0] + basis[15])
    tc_projector = stabilizer_projector(4, [("X", 15), ("Z", 15)])
    square_projector, square = toric_square()
    # Restrict the Lean logical swap to one sector of the four-edge code.
    loop_indices = [0, 15]
    tc_state, signed_state = basis[0] + basis[15], basis[0] - basis[15]
    tc_density, signed_density = map(pure_density, (tc_state, signed_state))
    loop_density = np.diag(np.diag(tc_density))
    loop_flip = pauli(4, 15, "X")
    obstruction = dict(loop_labels=["0000", "1111"], cases={})
    for name, rho in (("TC", tc_density), ("Signed", signed_density), ("Classical", loop_density)):
        diagonal = np.diag(rho)
        obstruction["cases"][name] = dict(
            probabilities=diagonal[loop_indices], plaquette_flip=np.trace(rho @ loop_flip),
            purity=np.trace(rho @ rho), density_in_loop_basis=rho[np.ix_(loop_indices, loop_indices)],
            total_variation_to_tc=abs(diagonal-np.diag(tc_density)).sum()/2)
    assert [row["plaquette_flip"] for row in obstruction["cases"].values()] == [1, -1, 0]
    assert [row["purity"] for row in obstruction["cases"].values()] == [1, 1, .5]
    assert all(row["total_variation_to_tc"] == 0 for row in obstruction["cases"].values())

    rows = {}
    for name, projector, geometry, entropy in [
        ("Product", pure_density(product_state), "4 qubits, open", 0),
        ("Cluster", pure_density(cluster_state), "4-qubit periodic ring", 0),
        ("Ising", ghz_projector, "4-qubit periodic ring", None),
        ("Classical", ghz_projector, "4-edge periodic code sector, diagonal mixture support", 0),
        ("Toric code", tc_projector, "4-edge periodic minimal code", None),
        ("Signed loop", signed_density, "4-edge periodic code sector, signed swap eigenstate", None),
        ("Toric square", square_projector, "8 edges, 2x2 periodic square torus",
         square["finite_kp"]["minus_I3_bits"]),
    ]:
        rows[name] = dict(geometry=geometry, rank=int(np.trace(projector)),
                          local=local_witness(projector, 8 if name == "Toric square" else 4),
                          topological_entanglement_bits=entropy)
        if projector.shape == (16, 16):
            rows[name]["support_projector"] = projector
    cluster_kp = kp_entropy(cluster_state, 4, [[0], [1], [2]])
    signed_kp = kp_entropy(signed_state, 4, [[0], [1], [2]])
    assert rows["Ising"]["local"]["Z"] == [1]*4
    for name, size in (("Toric code", 4), ("Toric square", 8)):
        assert rows[name]["rank"] == 4
        assert rows[name]["local"] == {"Z": [0]*size, "X": [0]*size}
    return dict(phases=rows, square_code=square, obstruction=obstruction,
                finite_cluster_kp=cluster_kp, finite_signed_loop_kp=signed_kp,
                entropy_scope={
                    "Product and cluster": "Short-range circuit classes have zero intrinsic TEE.",
                    "Classical": "Diagonal mixture of computational-basis product states; zero entanglement.",
                    "Ising": "Symmetry-breaking subspace; no intrinsic topological contribution assigned.",
                    "Toric code": "Four-edge code establishes local indistinguishability. The plotted finite KP value is from the eight-edge square torus.",
                    "Signed loop": "Lean two-configuration phase obstruction embedded in one 4-edge code sector. This signed state is not a double-semion phase certification."})


def defect_experiment():
    size, delta = 8, 1.
    source = (0, 0)
    distances = {source: 0}
    frontier = [source]
    for x, y in frontier:
        for dx, dy in ((1, 0), (0, 1), (-1, 0), (0, -1)):
            node = x+dx, y+dy
            if all(0 <= t < size for t in node) and node not in distances:
                distances[node] = distances[x, y]+1
                frontier.append(node)
    r = np.arange(1, size)
    lengths = [distances[int(x), 0] for x in r]
    np.testing.assert_array_equal(lengths, r)
    # Every two-odd-vertex configuration contains a connecting path, so a
    # shortest path attains the lower bound for every nonnegative tension.
    bits = np.array(list(product(range(2), repeat=4)))
    erasure = {}
    for name, checks in (
        ("Fixed bits", [[1, 0, 0, 0], [0, 1, 0, 0]]),
        ("Parity loops", [[1, 1, 0, 0], [0, 0, 1, 1]]),
    ):
        syndromes = bits @ np.array(checks).T % 2
        solutions = bits[(syndromes == 0).all(axis=1)]
        erasure[name] = dict(checks=checks, rank=int(np.log2(len(np.unique(syndromes, axis=0)))),
                             kernel_size=len(solutions), solutions=solutions,
                             recoverable=[len(np.unique(np.delete(solutions, site, axis=1),
                                                        axis=0)) == len(solutions)
                                          for site in range(4)])
    assert [row["recoverable"] for row in erasure.values()] == [[True, True, False, False], [True]*4]
    return dict(size=size, boundary="open", delta=delta, r=r,
                energies={tension: 2*delta+tension*np.array(lengths)
                          for tension in (0., .5, 1.)}, erasure=erasure)


def markov_experiment():
    pi = np.full(2, .5)
    initial = np.array([1., 0.])
    times = np.arange(9)
    chains = []
    for contrast in (.5, 0.):
        chain = np.array([[1+contrast, 1-contrast], [1-contrast, 1+contrast]])/2
        np.testing.assert_array_equal(pi @ chain, pi)
        np.testing.assert_array_equal(chain, chain.T)
        np.testing.assert_array_equal(np.linalg.eigvalsh(chain), [contrast, 1])
        relaxation = [np.linalg.norm(initial @ np.linalg.matrix_power(chain, int(t))-pi, 1)
                      for t in times]
        chains.append(dict(transition=chain, spectral_gap=1-contrast, relaxation=relaxation))
    states = list(product(range(2), repeat=2))
    transfer = np.array([[.5*(record == other) for _, other in states] for _, record in states])
    record_input = np.array([[int((x, x) == pair) for pair in states] for x in range(2)])
    output = [np.array([[int(x == s and (not agree or x == record)) for x in range(2)]
                        for s, record in states]) for agree in (False, True)]
    powers = [np.linalg.matrix_power(transfer, t) for t in range(17)]
    semigroup = max(np.linalg.norm(powers[k+l] - powers[k] @ powers[l], "fro")
                    for k, l in product(range(9), repeat=2))
    cuts = [record_input @ powers[i+1] @ matrix for i, matrix in enumerate(output)]
    targets = [np.full((2, 2), .5), .5*np.eye(2)]
    recovery = max(np.linalg.norm(cut-target, "fro") for cut, target in zip(cuts, targets))
    discrepancy = cuts[1] - cuts[0] @ cuts[0]
    defect = np.linalg.norm(discrepancy, "fro")
    assert abs(defect - 1/np.sqrt(2)) < 1e-15 and semigroup < 1e-15 and recovery < 1e-15
    return dict(pi=pi, initial=initial, times=times, chains=chains, states=states,
                enlarged_transfer=transfer, record_input=record_input, record_output=output,
                cuts=cuts, cut_defect_matrix=discrepancy, reduced_cut_frobenius_defect=defect,
                reduced_cut_max_row_l2_defect=np.linalg.norm(discrepancy, axis=1).max(),
                enlarged_semigroup_max_error=semigroup, enlarged_verified_power_range=[0, 8],
                cut_recovery_max_error=recovery)


def plot_style():
    mpl.rcParams.update({
        "font.family": "serif", "font.serif": ["STIXGeneral"], "mathtext.fontset": "stix",
        "font.size": 10, "axes.titlesize": 11.25, "axes.labelsize": 10.5,
        "xtick.labelsize": 9, "ytick.labelsize": 9, "legend.fontsize": 8.5,
        "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": .65,
        "axes.edgecolor": "#666A70", "text.color": "#21252B", "axes.labelcolor": "#21252B",
        "grid.color": "#D8DADF", "grid.linewidth": .55, "axes.axisbelow": True,
        "lines.linewidth": 1.55, "legend.frameon": False, "legend.columnspacing": .9,
        "pdf.fonttype": 42, "path.simplify": False,
    })


def axis(fig, position, title=None):
    ax = fig.add_subplot(position)
    if title:
        ax.set_title(title, loc="left", fontweight="bold", pad=9)
    ax.grid(axis="y", alpha=.75)
    ax.tick_params(length=3)
    return ax


def plot_law(fourier, potts, joint):
    fig = plt.figure(figsize=(11.1, 7.5), layout="constrained")
    fig.get_layout_engine().set(w_pad=.11, h_pad=.12, wspace=.06, hspace=.08)
    grid = fig.add_gridspec(2, 2)
    first = grid[0, 0].subgridspec(1, 2, width_ratios=[2.15, 1])
    a = axis(fig, first[0], r"(a)  Fourier flows on the $\Theta$ graph")
    mini = axis(fig, first[1])
    for color, row in zip(COLORS, fourier["theta"]):
        label = "(" + ",".join(map(str, row["laws"])) + ")"
        a.plot(fourier["b"], row["exact"], color=color, label=label)
        a.plot(fourier["b"][::12], row["quadrature"][::12], "o", ms=3, mew=.7,
               mfc="white", color=color)
    a.set(xlabel=r"Attenuation $b$", ylabel=r"$2^{|E|}Z_G$", xlim=(0, 1.02))
    a.legend(loc="upper left", ncols=2, title="Lines: flows   ○: quadrature", title_fontsize=8)
    mini.plot(fourier["b"], fourier["edge_overlap"], color=COLORS[1], label="Shared edge")
    mini.plot(fourier["b"], fourier["articulation"], color=COLORS[0], label="Shared vertex")
    mini.set(xlabel=r"$b$", ylabel=r"$P(j_1=j_2)$", ylim=(.247, .281), yticks=[.25, .26, .27, .28])
    mini.set_title("Two triangles", fontsize=9)
    mini.legend(loc="upper left", fontsize=7.5, handlelength=1.25)

    b = axis(fig, grid[0, 1], "(b)  Mean-field law unification")
    for color, (q, row) in zip(COLORS, potts["cases"].items()):
        gc = row["gamma_c"]
        b.plot([0, gc], [row["left"]]*2, color=color, label=f"$Q={q}$")
        b.plot(row["ordered_gamma"], row["ordered"], color=color)
        if q > 2:
            b.plot([gc, gc], [row["left"], row["right"]], color=color, ls=":", alpha=.8)
            b.plot(gc, row["left"], "o", color=color, ms=3, mfc="white")
            b.plot(gc, row["right"], "o", color=color, ms=3)
        for n, curve in row["exact"].items():
            b.plot(row["gamma"], curve, color=color, lw=.8, ls=STYLES[(32, 64, 128).index(n)],
                   alpha=.85)
        if q == 6:
            mc = row["monte_carlo"]
            sample = slice(2, None, 12)
            b.errorbar(row["gamma"][sample], mc["mean"][sample],
                       yerr=2*mc["standard_error"][sample], fmt="o", mfc="white", ms=2.5,
                       mew=.7, lw=.65, color=color, zorder=5)
    b.set(xlabel=r"Overlap density $\gamma$", ylabel=r"$\mathbb{E}[M_{\mathrm{law}}]$",
          xlim=(0, 14), ylim=(.13, 1.03))
    color_legend = b.legend(ncols=4, loc="lower right", bbox_to_anchor=(1, 1.005),
                            handlelength=1.2, borderaxespad=0)
    b.add_artist(color_legend)
    handles = [mpl.lines.Line2D([], [], color="#444444", ls=ls, lw=1, label=label)
               for ls, label in zip(("-", *STYLES), ("Limit", "$n=32$", "$n=64$", "$n=128$"))]
    handles.append(mpl.lines.Line2D([], [], color=COLORS[3], marker="o", mfc="white",
                                    ls="", ms=3, label="MC ± 2 SE"))
    b.legend(handles=handles, ncols=2, loc="center left", bbox_to_anchor=(.015, .587),
             handlelength=1.2, fontsize=7.4, columnspacing=.6)
    boundary = b.inset_axes([.12, .722, .28, .235])
    boundary.plot(potts["boundary_q"], potts["boundary_ratio"], color=COLORS[0], lw=1)
    boundary.axhline(potts["boundary_limit"], color="#555555", ls="--", lw=.8)
    boundary.set(xscale="log", xticks=[10, 1000], yticks=[6, 7],
                 ylabel=r"$\gamma_c/\log Q$", xlabel=r"$Q$")
    for obj in (boundary.xaxis.label, boundary.yaxis.label):
        obj.set_size(7.5)
    boundary.minorticks_off()
    boundary.xaxis.set_label_coords(1.075, -.01)
    boundary.yaxis.labelpad = 1
    boundary.tick_params(labelsize=7, length=2, pad=1)

    c = axis(fig, grid[1, 0], "(c)  Joint-window radial densities")
    for index, color in enumerate(COLORS[:3]):
        c.plot(joint["r"], joint["limiting_density"][:, index], color=color, label=f"$j={index+1}$")
        for n, ls in zip((64, 256), ("--", "-.")):
            c.plot(joint["r"], joint["densities"][n][:, index], color=color, ls=ls, lw=1.1)
    c.set(xlabel=r"$r=n^{1/4}m_n$", ylabel="Probability density", xlim=(0, 2.25))
    color_legend = c.legend(loc="upper right", ncols=3, title=r"$u=1,\quad v=0.4$")
    c.add_artist(color_legend)
    c.legend(handles=[mpl.lines.Line2D([], [], color="#444444", ls=ls, label=label)
                      for ls, label in zip(("-", "--", "-."), ("Limit", "$n=64$", "$n=256$"))],
             loc="upper right", bbox_to_anchor=(1, .85))

    last = grid[1, 1].subgridspec(1, 2, width_ratios=[2.2, 1])
    d = axis(fig, last[0], "(d)  Joint-window law posterior")
    convergence = axis(fig, last[1])
    for index, color in enumerate(COLORS[:2]):
        d.plot(joint["v"], joint["limiting_posterior"][:, index], color=color, label=f"$j={index+1}$")
        for n, ls in zip((32, 128, 512), STYLES):
            d.plot(joint["v"], joint["posterior"][n][:, index], color=color, ls=ls, lw=1.05)
    d.set(xlabel=r"Noise coordinate $v$", ylabel=r"$P_n(j)$", xlim=(0, 2), ylim=(.17, .82))
    color_legend = d.legend(ncols=2, loc="upper left")
    d.add_artist(color_legend)
    d.legend(handles=[mpl.lines.Line2D([], [], color="#444444", ls=ls, lw=1, label=label)
                      for ls, label in zip(("-", *STYLES), ("Limit", "$n=32$", "$n=128$", "$n=512$"))],
             loc="center right", bbox_to_anchor=(1, .43), ncols=2, fontsize=7.7)
    errors = joint["posterior_grid_sup_error"]
    x = 1/np.sqrt(list(errors))
    y = list(errors.values())
    convergence.plot(np.r_[0, x[::-1]], np.r_[0, 1.2*x[::-1]], ls="--", color="#777777", lw=.9)
    convergence.plot(x, y, "o", ms=3.5, color=COLORS[0])
    convergence.set(xlabel=r"$1/\sqrt{n}$", xlim=(0, .19), ylim=(0, .23),
                    ylabel=r"$\max_{v,j}|P_n(j)-P_\infty(j)|$", xticks=[0, .08, .16])
    convergence.set_title("Posterior error", fontsize=9)
    return fig


def plot_topology(quantum, defects, markov):
    fig = plt.figure(figsize=(11.1, 7.45), layout="constrained")
    fig.get_layout_engine().set(w_pad=.11, h_pad=.12, wspace=.06, hspace=.10)
    grid = fig.add_gridspec(2, 2)
    a = axis(fig, grid[0, 0], "(a)  Local distinguishability and entanglement")
    labels = ["Product\n4 open", "Cluster\n4 ring", "Ising\n4 ring",
              "Classical\n4 periodic", "Toric code\n4 & 8 periodic", "Signed loop\n4 periodic"]
    phases = quantum["phases"]
    for index, name in enumerate(list(phases)[:6]):
        row = phases[name]
        for offset, key, color, marker in ((-.21, "Z", COLORS[0], "o"),
                                           (0, "X", COLORS[1], "s")):
            a.plot(index+offset, max(row["local"][key]), marker=marker, ms=5, color=color)
        tee = (phases["Toric square"]["topological_entanglement_bits"] if name == "Toric code"
               else row["topological_entanglement_bits"])
        if tee is None:
            a.text(index+.21, .04, "n/a", ha="center", va="bottom", fontsize=7.5)
        else:
            a.plot(index+.21, tee, marker="D", ms=4.5, color=COLORS[2])
    a.set(xticks=range(6), xticklabels=labels, xlim=(-.48, 5.48), ylim=(-.085, 1.27),
          yticks=[0, .5, 1])
    a.tick_params(axis="x", labelsize=8.2, length=0)
    a.legend(handles=[mpl.lines.Line2D([], [], marker=marker, ls="", color=color, label=label)
                      for color, marker, label in zip(COLORS, ("o", "s", "D"),
                           (r"Max $Z$ residual", r"Max $X$ residual", r"$\gamma_{\rm TEE}/\log 2$"))],
             loc="upper center", ncols=3, handlelength=1)

    right = grid[0, 1].subgridspec(2, 1, hspace=.04)
    b = axis(fig, right[0], "(b)  Loop probabilities and phase information")
    witness = axis(fig, right[1])
    positions = np.arange(2)
    for index, (color, (name, row)) in enumerate(zip(COLORS, quantum["obstruction"]["cases"].items())):
        b.bar(positions+(index-1)*.19, row["probabilities"], width=.17, color=color, label=name)
        witness.bar(positions+(index-1)*.19, [row["plaquette_flip"], row["purity"]],
                    width=.17, color=color)
    b.set(xticks=positions, xticklabels=quantum["obstruction"]["loop_labels"], ylim=(0, .72),
          yticks=[0, .25, .5], ylabel=r"$P(\ell)$", xlim=(-.48, 1.48))
    b.legend(loc="upper center", ncols=3, handlelength=1.2)
    witness.set(xticks=positions, xticklabels=[r"Flip $\langle B_p\rangle$", r"Purity $\mathrm{Tr}(\rho^2)$"],
                xlim=(-.48, 1.48), ylim=(-1.1, 1.16), yticks=[-1, 0, 1])
    witness.axhline(0, color="#666A70", lw=.7)
    witness.plot(.19, 0, "o", color=COLORS[2], ms=3)

    lower = grid[1, 0].subgridspec(1, 2, width_ratios=[1.65, 1])
    c = axis(fig, lower[0], "(c)  Endpoint defects")
    erasure = axis(fig, lower[1])
    for color, (tension, energy) in zip(COLORS, defects["energies"].items()):
        c.plot(defects["r"], energy, "o-", ms=3.3, color=color, label=rf"$\mu={tension:g}$")
    c.set(xlabel=r"Manhattan separation $r$", ylabel=r"Minimum energy $\Delta E$",
          xticks=defects["r"], ylim=(1.65, 9.45))
    c.legend(loc="upper left", title=r"$8\times8$ open lattice", title_fontsize=8)
    rows = defects["erasure"]
    erasure.bar(range(2), [sum(row["recoverable"]) for row in rows.values()],
                color=COLORS[:2], width=.53)
    erasure.set(title=r"Rank $2$, $|\ker M|=4$", ylabel="Recoverable single bits",
                xticks=[0, 1], xticklabels=["Fixed\nbits", "Parity\nloops"],
                yticks=[0, 1, 2, 3, 4], ylim=(0, 4.5))
    erasure.title.set_size(9)

    lower_right = grid[1, 1].subgridspec(1, 2, width_ratios=[1.38, 1])
    d = axis(fig, lower_right[0], "(d)  Markov dynamics and record dilation")
    residual = axis(fig, lower_right[1])
    for color, chain in zip(COLORS, markov["chains"]):
        d.plot(markov["times"], chain["relaxation"], "o-", ms=3, color=color,
               label=rf"Gap $={chain['spectral_gap']:g}$")
    d.set(xlabel=r"Step $t$", ylabel=r"$\|\mu_t-\pi\|_1$", xticks=[0, 2, 4, 6, 8],
          ylim=(-.045, 1.1))
    d.legend(loc="upper right", title=r"$\pi=(1/2,1/2)$", title_fontsize=8.5)
    values = [markov[key] for key in ("reduced_cut_frobenius_defect", "enlarged_semigroup_max_error",
                                    "cut_recovery_max_error")]
    residual.bar(range(3), values, color=[COLORS[1], COLORS[0], COLORS[2]], width=.54)
    for index, value in enumerate(values):
        residual.text(index, value+.025, f"{value:.4f}" if value else "0", ha="center", fontsize=8.5)
    residual.set(ylabel="Frobenius error", ylim=(0, .85), yticks=[0, .25, .5, .75],
                 xticks=range(3), xticklabels=["Cut\ndefect", "Dilation\nsemigroup", "Cut\nrecovery"])
    residual.tick_params(axis="x", labelsize=7.5)
    return fig


def encode(value):
    if isinstance(value, np.ndarray):
        return value.tolist()
    if isinstance(value, np.generic):
        return value.item()
    raise TypeError(f"Cannot encode {type(value)}")


def main():
    plot_style()
    fourier, potts, joint = fourier_experiment(), potts_experiment(), joint_experiment()
    quantum, defects, markov = quantum_experiment(), defect_experiment(), markov_experiment()
    figures = ROOT / "paper" / "figures"
    for name, figure in (
        ("csm_fig_heterogeneous_law_unification.pdf", plot_law(fourier, potts, joint)),
        ("tw_fig_quantum_topological_controls.pdf", plot_topology(quantum, defects, markov)),
    ):
        figure.savefig(figures / name, metadata=METADATA)
        plt.close(figure)
    results = dict(fourier=fourier, potts=potts, joint_window=joint,
                   quantum=quantum, defects=defects, markov=markov,
                   versions=dict(numpy=np.__version__, scipy=scipy_version, matplotlib=mpl.__version__))
    path = ROOT / "experiments" / "heterogeneous_and_topological_results.json"
    path.write_text(json.dumps(results, indent=2, default=encode, allow_nan=False) + "\n",
                    encoding="utf-8")


if __name__ == "__main__":
    main()
