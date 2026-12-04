#!/usr/bin/env python3
"""Render the Paper II and monograph illustrations used in the README."""
import atexit
from itertools import combinations_with_replacement
from math import factorial
import os
from pathlib import Path
from tempfile import TemporaryDirectory

if "MPLCONFIGDIR" not in os.environ:
    cache = TemporaryDirectory(prefix="tongworld-mpl-")
    os.environ["MPLCONFIGDIR"] = cache.name
    atexit.register(cache.cleanup)

import matplotlib
matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.patches import Circle, Rectangle
import numpy as np
from PIL import Image
from scipy.integrate import cumulative_trapezoid
from scipy.optimize import brentq
from scipy.special import gammaln, i0, i1

ROOT = Path(__file__).resolve().parents[1]
BG, CARD, GRID, WHITE, MUTED = "#0B1020", "#10192B", "#293854", "#F1F5FF", "#A5B6D0"
CYAN, AMBER, CORAL, GREEN, VIOLET = "#38BDF8", "#F59E0B", "#FB7185", "#34D399", "#A78BFA"
COLORS = [CYAN, AMBER, CORAL, VIOLET]
FRAMES = 60
T = np.linspace(-np.pi, np.pi, 4097)
M = np.linspace(0, .92, 360)
H = np.array([brentq(lambda h: i1(h) / i0(h) - m, 0, 40) for m in M])
RATE = H * M - np.log(i0(H))


def base(kicker, title, left, right, footer, split=False):
    f = plt.figure(figsize=(8.8, 4.2), dpi=100, facecolor=BG)
    f.text(.045, .927, kicker, color=CYAN, fontsize=9, fontfamily="monospace")
    f.text(.045, .828, title, color=WHITE, fontsize=25, fontfamily="serif")
    starts = [.045, .54] if split else [.045, .455]
    widths = [.477, .415] if split else [.39, .50]
    for x, w, label in zip(starts, widths, [left, right]):
        f.add_artist(Rectangle((x, .145), w, .605, transform=f.transFigure,
                               fc=CARD, ec=GRID, lw=.8, zorder=-1))
        f.text(x + .021, .690, label, color=WHITE, fontsize=11, weight="semibold")
    f.text(.045, .057, footer, color=MUTED, fontsize=8.4, fontfamily="monospace")
    return f


def readout(f, x, value, color=WHITE):
    f.text(x, .177, value, color=color, fontsize=9, fontfamily="monospace")


def chart(f, bounds, xlim, ylim, xticks, yticks, xlabel, ylabel):
    a = f.add_axes(bounds, facecolor="none", xlim=xlim, ylim=ylim,
                   xticks=xticks, yticks=yticks)
    a.set_axisbelow(True)
    a.grid(color=GRID, lw=.6)
    a.tick_params(colors=MUTED, labelsize=8, length=0, pad=4)
    for spine in a.spines.values():
        spine.set_color(GRID)
    a.set_xlabel(xlabel, color=MUTED, labelpad=1, fontsize=9)
    a.set_ylabel(ylabel, color=MUTED, labelpad=4, fontsize=9)
    return a


def glow(a, x, y, color):
    for size, alpha in [(196, .07), (94, .15), (40, .35), (19, 1)]:
        a.scatter(x, y, s=size, c=color, alpha=alpha, linewidths=0, zorder=6)


def curve(a, x, y, color, **kwargs):
    a.plot(x, y, color=color, lw=6, alpha=.09)
    a.plot(x, y, color=color, lw=1.7, **kwargs)


def circle_axes(f, bounds, radius=1.15):
    a = f.add_axes(bounds, aspect="equal", xlim=(-radius, radius), ylim=(-radius, radius))
    a.set_axis_off()
    return a


def tilt(h, uniforms):
    cdf = cumulative_trapezoid(np.exp(h * (np.cos(T) - 1)), T, initial=0)
    return np.interp(uniforms, cdf / cdf[-1], T)


def circle_marks(a, theta, rotation=0):
    z = np.exp(1j * (theta + rotation))
    for r in (.5, 1, 1.04):
        a.add_patch(Circle((0, 0), r, fc="none", ec=GRID, lw=.7))
    a.axhline(0, c=GRID, lw=.5)
    a.axvline(0, c=GRID, lw=.5)
    points = np.column_stack((z.real, z.imag))
    a.add_collection(LineCollection(np.stack((.76 * points, points), axis=1),
                                    colors=CYAN, alpha=.32, linewidths=.9))
    a.scatter(z.real, z.imag, c=CYAN, s=54, alpha=.08, linewidths=0)
    a.scatter(z.real, z.imag, c=CYAN, s=7, alpha=.83, linewidths=0)
    return z.mean()


def equilibrium(gamma):
    if gamma <= 1 + 1e-12:
        return 0., 0.

    def stationarity(h):
        m = i1(h) / i0(h)
        return h - 2 * gamma * m / (1 + m*m)

    h = brentq(stationarity, 1e-7, 4)
    return i1(h) / i0(h), h


def crystallization(t, step):
    # Put the critical point on a displayed frame during each half-cycle.
    crossing = (1 - np.cos(2*np.pi*12/FRAMES))/2
    gamma = .2 + 2.4 * step**(np.log(1/3)/np.log(crossing))
    m, h = equilibrium(gamma)
    q = np.random.default_rng(142).uniform(size=64)
    f = base("CONFIGURATION ENSEMBLES  /  PAPER II", "Circle crystallization",
             "64 internal phases", "Effective free energy",
             "Haar reference  ·  I(m) = hm − log I₀(h)  ·  r = n^(1/4)m  ·  critical law ∝ r exp(ur² − 3r⁴/4)")
    a = circle_axes(f, [.100, .243, .28, .418])
    z = circle_marks(a, tilt(h, q), .10 * np.sin(t))
    a.plot([0, z.real], [0, z.imag], color=AMBER, lw=7, alpha=.17)
    a.annotate("", xy=(z.real, z.imag), xytext=(0, 0),
               arrowprops=dict(arrowstyle="-|>", color=AMBER, lw=2, shrinkA=0, shrinkB=0))
    glow(a, z.real, z.imag, AMBER)
    p = chart(f, [.521, .300, .405, .330], (0, .92), (-.55, 1.25),
              [0, .2, .4, .6, .8], [-.5, 0, .5, 1], "order amplitude  m", "Vγ(m)")
    v = RATE - gamma * np.log1p(M*M)
    p.axhline(0, color=MUTED, alpha=.5, lw=.7)
    curve(p, M, v, CYAN)
    glow(p, m, np.interp(m, M, v), AMBER)
    measured = abs(z)
    p.scatter(measured, np.interp(measured, M, v), s=26, edgecolors=CYAN,
              facecolors=CARD, zorder=7)
    u = 8 * (gamma - 1)
    if abs(u) <= 1:
        r = np.linspace(0, 3, 500)
        cdf = cumulative_trapezoid(r * np.exp(u*r*r - .75*r**4), r, initial=0)
        band = np.interp([.1, .9], cdf / cdf[-1], r) / 64**.25
        p.plot(band, [.99, .99], color=VIOLET, lw=2, solid_capstyle="round")
        p.text(band.mean(), 1.045, "critical-window central 80%", color=VIOLET, fontsize=8, ha="center")
    readout(f, .065, f"von Mises draws   mₙ {abs(z):.3f}", AMBER)
    readout(f, .476, f"γ {gamma:.2f}   γc 1.00   equilibrium m {m:.3f}", CYAN)
    return f


BETA = np.log1p(.9**2 / 2)
GC = 3 * np.log(3) / BETA


def ordered(gamma):
    def stationary(s):
        return np.log(3*s / (1-s)) - gamma * BETA * (4*s-1)/3

    return brentq(stationary, .749999999, 1-1e-12)


ORDER_X = np.linspace(GC, 14, 140)
ORDER_Y = np.array([ordered(g) for g in ORDER_X])


# The Gibbs mass of a count vector is its multinomial multiplicity times
# exp(J sum_j counts_j²/(2n)). Include all permutations of each sorted vector.
LAW_N = 36
LAW_COUNTS = np.array([c for c in combinations_with_replacement(range(LAW_N+1), 4)
                       if sum(c) == LAW_N])
LAW_COUNTS = LAW_COUNTS[np.argsort(LAW_COUNTS[:, -1], kind="stable")]
LAW_MULTIPLICITY = np.array([
    factorial(4) / np.prod([factorial(n) for n in np.unique(c, return_counts=True)[1]])
    for c in LAW_COUNTS
])
LAW_ENTROPY = np.log(LAW_MULTIPLICITY) - gammaln(LAW_COUNTS+1).sum(axis=1)
LAW_OVERLAP = np.square(LAW_COUNTS).sum(axis=1) / (2*LAW_N)
LAW_RANDOM = np.random.default_rng(502)
LAW_QUANTILE = LAW_RANDOM.uniform()
LAW_LABELS = LAW_RANDOM.permutation(4)
LAW_SITES = LAW_RANDOM.permutation(LAW_N)


def unification(t, step):
    gamma = 2 + 11.5 * step
    best = .25 if gamma < GC else ordered(gamma)
    f = base("HETEROGENEOUS LAWS  /  PAPER II", "Collective law agreement",
             "36 interfaces · finite Gibbs sample", "Dominant law fraction",
             "Dense independent bubbles  ·  Q = 4  ·  b = 0.90  ·  βeff = log(1 + b²/2)")
    a = circle_axes(f, [.100, .242, .28, .417])
    log_mass = LAW_ENTROPY + gamma * BETA * LAW_OVERLAP
    cdf = np.cumsum(np.exp(log_mass - log_mass.max()))
    counts = LAW_COUNTS[np.searchsorted(cdf, LAW_QUANTILE*cdf[-1])]
    labels = np.repeat(LAW_LABELS, counts)[LAW_SITES]
    angles = 2*np.pi*np.arange(36)/36 + np.pi/2 + .15*np.sin(t)
    pts = np.c_[np.cos(angles), np.sin(angles)]
    a.add_patch(Circle((0, 0), 1, fc="none", ec=GRID))
    pairs = [(i, (i+d) % 36) for i in range(36) for d in (1, 7, 13)]
    for i, j in pairs:
        color = COLORS[labels[i]] if labels[i] == labels[j] else GRID
        a.plot(*pts[[i, j]].T, color=color, alpha=.27 if labels[i] == labels[j] else .45, lw=.55)
    a.scatter(*pts.T, c=np.array(COLORS)[labels], s=80, alpha=.15, linewidths=0)
    a.scatter(*pts.T, c=np.array(COLORS)[labels], s=24, linewidths=0)
    p = chart(f, [.521, .300, .405, .330], (0, 14), (.17, 1.03),
              [0, 2, 4, 6, 8, 10, 12, 14], [.25, .5, .75, 1], "overlap density  γ", "Mlaw")
    curve(p, [0, GC], [.25, .25], CYAN)
    curve(p, ORDER_X, ORDER_Y, CYAN)
    p.plot([GC, GC], [.25, .75], color=CORAL, lw=1.1, ls="--")
    p.scatter([GC, GC], [.25, .75], s=17, facecolors=CARD, edgecolors=CYAN, zorder=5)
    p.text(GC-.35, .59, "coexistence", color=CORAL, fontsize=8, ha="right")
    glow(p, gamma, best, AMBER)
    maxima = LAW_LABELS[counts == counts[-1]] + 1
    j = f"j* {maxima[0]}" if len(maxima) == 1 else "tie"
    readout(f, .065, f"Sample Mlaw {counts[-1]/LAW_N:.3f}   {j}", AMBER)
    readout(f, .476, f"γ {gamma:5.2f}   γc {GC:.2f}   Mlaw {best:.3f}", CYAN)
    return f


def phasor(a, x, y, angle, color):
    radius = .19
    a.add_patch(Circle((x, y), radius, fc="none", ec=GRID, lw=.9))
    a.plot([x-radius, x+radius], [y, y], color=GRID, lw=.45)
    tip = x + radius*np.cos(angle), y + radius*np.sin(angle)
    a.annotate("", xy=tip, xytext=(x, y),
               arrowprops=dict(arrowstyle="-|>", color=color, lw=1.35, shrinkA=0, shrinkB=0))


def witten(t, step):
    h = 3.2 * step
    f = base("LOCALIZATION AND COHERENCE  /  MONOGRAPH", "Confinement and phase",
             "Witten–Schrödinger operator", "Two-state plaquette flip", 
             "Reference measure dθ/(2π)  ·  Hψ₀ = 0  ·  equal diagonal laws, opposite flip eigenvalues",
             split=True)
    a = chart(f, [.101, .300, .392, .302], (-np.pi, np.pi), (-1.8, 3),
              [-np.pi, -np.pi/2, 0, np.pi/2, np.pi], [-1, 0, 1, 2, 3], "phase  θ", "value")
    a.set_xticklabels(["−π", "−π/2", "0", "π/2", "π"])
    theta = T[::8]
    v = h*h/4 * np.sin(theta)**2 - h/2 * np.cos(theta)
    psi = np.exp(h*np.cos(theta)/2)/np.sqrt(i0(h))
    curve(a, theta, v, CYAN)
    curve(a, theta, psi, AMBER)
    a.fill_between(theta, v, -1.8, color=CYAN, alpha=.06)
    q = np.random.default_rng(802).uniform(size=48)
    a.scatter(tilt(h, q), np.full(q.size, -1.68), c=GREEN, s=7, alpha=.65, linewidths=0)
    f.text(.104, .627, "Veff", color=CYAN, fontsize=9)
    f.text(.157, .627, "ψ₀", color=AMBER, fontsize=9)
    f.text(.205, .627, "unlabeled sample", color=GREEN, fontsize=9)
    readout(f, .066, f"h {h:.2f}   Veff(0) {(-h/2):+.2f}   E₀ 0", CYAN)

    b = f.add_axes([.565, .239, .368, .415], xlim=(0, 3.25), ylim=(0, 1.75))
    b.axis("off")
    b.plot([1.63, 1.63], [.07, 1.70], color=GRID, lw=.7)
    for cx, sign, color, title in [(.80, 1, GREEN, "Toric code"), (2.45, -1, CORAL, "Signed witness")]:
        b.text(cx, 1.57, title, color=color, ha="center", fontsize=10)
        for i, label in enumerate(["|0000⟩", "|1111⟩"]):
            x = cx + (i-.5)*.75
            b.add_patch(Rectangle((x-.13, 1.06), .26, .26, fill=False, ec=color if i else MUTED,
                                  lw=1.1, linestyle="-" if i else ":"))
            b.text(x, .90, label, color=WHITE, ha="center", fontsize=8)
            phasor(b, x, .58, -sign*t + (np.pi if sign == -1 and i else 0), color)
            b.text(x, .25, "0.50", color=MUTED, ha="center", fontsize=8)
        b.text(cx, 1.18, "⇄", color=MUTED, ha="center", va="center", fontsize=13)
        b.text(cx, .005, f"⟨Bₚ⟩ = {sign:+d}", color=color, ha="center", fontsize=9)
    readout(f, .562, "e⁻ⁱᵗᴮᵖ  ·  phase in each amplitude", WHITE)
    return f


def render(name, draw, preview):
    frames = []
    for idx in range(FRAMES):
        t = 2*np.pi*idx/FRAMES
        step = (1 - np.cos(t))/2
        f = draw(t, step)
        f.canvas.draw()
        rgba = np.asarray(f.canvas.buffer_rgba())
        rgb = Image.fromarray(rgba).convert("RGB")
        frames.append(rgb.quantize(colors=192, method=Image.Quantize.MEDIANCUT))
        if idx == preview:
            rgb.save(Path("/tmp") / f"gif_preview_{name}.png")
        plt.close(f)
    out = ROOT / "assets" / "animations" / f"{name}.gif"
    out.parent.mkdir(parents=True, exist_ok=True)
    frames[0].save(out, save_all=True, append_images=frames[1:],
                   duration=[50 if i % 2 == 0 else 60 for i in range(FRAMES)],
                   loop=0, optimize=True)
    print(f"{out.relative_to(ROOT)}  {out.stat().st_size:,} bytes")


if __name__ == "__main__":
    render("crystallization_phase_transition", crystallization, 12)
    render("heterogeneous_law_unification", unification, 21)
    render("witten_and_topological_phase", witten, 29)
