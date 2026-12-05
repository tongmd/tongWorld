#!/usr/bin/env python3
"""Render the three archival animated plates used in the README and gallery."""
from itertools import combinations_with_replacement
from math import factorial
import os
from pathlib import Path
from tempfile import TemporaryDirectory

cache = TemporaryDirectory(prefix="tongworld-mpl-") if "MPLCONFIGDIR" not in os.environ else None
if cache:
    os.environ["MPLCONFIGDIR"] = cache.name

import matplotlib
matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.collections import LineCollection, PathCollection
from matplotlib.colors import to_rgb
from matplotlib.patches import Arc, Circle, Rectangle
from matplotlib.path import Path as MplPath
import numpy as np
from PIL import Image
from scipy.integrate import cumulative_trapezoid
from scipy.optimize import brentq
from scipy.special import gammaln, i0, i1

ROOT = Path(__file__).resolve().parents[1]
PAPER, BORDER, GRID, AXIS = "#F3EBDC", "#BFA988", "#CBB99B", "#2B2016"
INK, SLATE = "#2B2016", "#5C4A38"
BLUE, RED, OCHRE, SAGE, PLUM = "#23476A", "#943222", "#9E6E24", "#2E5D50", "#6B485E"
PIGMENTS = [BLUE, OCHRE, RED, SAGE]
FRAMES, FRAME_MS = 64, 55
THETA = np.linspace(-np.pi, np.pi, 4097)
M = np.linspace(0, .9, 361)
H = np.array([brentq(lambda h: i1(h) / i0(h) - m, 0, 40) for m in M])
RATE = H * M - np.log(i0(H))
plt.rcParams.update({
    "mathtext.fontset": "stix", "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif"], "text.color": INK,
})


def rag_paper():
    rng = np.random.default_rng(710)
    x, y = np.meshgrid(np.linspace(-1, 1, 960), np.linspace(-1, 1, 440))
    edge = ((x**4 + y**4) / 2)**.8
    laid = .34*np.cos(np.arange(440)[:, None]*2*np.pi/7.8)
    fibers = rng.normal(0, .22, x.shape) + rng.normal(0, .14, (1, 960))
    ground = 255*np.array(to_rgb(PAPER))
    return np.uint8(np.clip(ground - edge[..., None]*[4, 6, 10]
                            + (laid + fibers)[..., None], 0, 255))


RAG_PAPER = rag_paper()


def plate(title):
    fig = plt.figure(figsize=(9.6, 4.4), dpi=200, facecolor=PAPER)
    fig.figimage(RAG_PAPER.repeat(2, axis=0).repeat(2, axis=1), zorder=-10)
    for inset, pigment in [(9, BORDER), (15, "#D8C9AF")]:
        x, y = inset/960, inset/440
        fig.add_artist(Rectangle((x, y), 1-2*x, 1-2*y, transform=fig.transFigure,
                                 fill=False, edgecolor=pigment, linewidth=.5))
    fig.text(.5, .853, title, fontsize=23, fontstyle="italic", ha="center")
    return fig


def chart(fig, bounds, xlim, ylim, xticks, yticks, xlabel, ylabel):
    ax = fig.add_axes(bounds, facecolor="none", xlim=xlim, ylim=ylim,
                      xticks=xticks, yticks=yticks)
    ax.set_axisbelow(True)
    ax.grid(axis="y", color=GRID, alpha=.45, linewidth=.5, linestyle=(0, (1, 3)))
    ax.spines[["top", "right"]].set_visible(False)
    for spine in (ax.spines["left"], ax.spines["bottom"]):
        spine.set(color=AXIS, linewidth=.8)
    ax.tick_params(color=AXIS, labelcolor=SLATE, labelsize=9.5, length=2.5, width=.6, pad=3)
    ax.set_xlabel(xlabel, color=SLATE, fontsize=11, labelpad=3)
    ax.text(0, 1.045, ylabel, transform=ax.transAxes, color=INK, fontsize=11)
    return ax


def diagram(fig, bounds, xlim, ylim):
    ax = fig.add_axes(bounds, aspect="equal", xlim=xlim, ylim=ylim)
    ax.set_axis_off()
    return ax


def compass(ax, x, y, radius, *, outer=True):
    ax.add_patch(Circle((x, y), radius, fill=False, edgecolor=SLATE, linewidth=.65))
    for factor in ((.49, .84, 1.08) if outer else (.66,)):
        ax.add_patch(Circle((x, y), radius*factor, fill=False, edgecolor=GRID,
                            alpha=.48, linewidth=.5, zorder=0))
    for angle in np.arange(8)*np.pi/4:
        unit = np.array([np.cos(angle), np.sin(angle)])
        center = np.array([x, y])
        ax.plot(*(center[:, None] + radius*unit[:, None]*[0, 1.10]),
                color=GRID, alpha=.48, linewidth=.5, zorder=0)
        tangent = np.array([-unit[1], unit[0]])
        ax.plot(*(center[:, None] + radius*(1.08*unit[:, None] + tangent[:, None]*[-.035, .035])),
                color=GRID, alpha=.49, linewidth=.5, zorder=0)
    if outer:
        for quadrant in range(4):
            angle = quadrant*np.pi/2
            xy = (x + radius*np.cos(angle), y + radius*np.sin(angle))
            ax.add_patch(Arc(xy, 2*radius, 2*radius, theta1=146 + quadrant*90,
                             theta2=214 + quadrant*90, color=GRID, linewidth=.5,
                             alpha=.42, zorder=0))


def arrow(ax, start, end, color, width=1.25, head=9):
    ax.annotate("", xy=end, xytext=start, arrowprops={
        "arrowstyle": "-|>", "color": color, "lw": width,
        "shrinkA": 0, "shrinkB": 0, "mutation_scale": head,
    }, zorder=7)


def sample_angles(h, quantiles):
    cdf = cumulative_trapezoid(np.exp(h * (np.cos(THETA) - 1)), THETA, initial=0)
    return np.interp(quantiles, cdf / cdf[-1], THETA)


def circle_equilibrium(gamma):
    if gamma <= 1:
        return 0., 0.

    def stationarity(h):
        m = i1(h) / i0(h)
        return h - 2 * gamma * m / (1 + m*m)

    h = brentq(stationarity, 1e-8, 5)
    return i1(h) / i0(h), h


_, H_MAX = circle_equilibrium(2.5)
RHO_MAX = np.exp(H_MAX) / i0(H_MAX)
PHASE_Q = np.random.default_rng(142).uniform(size=64)
RUG_Q = (np.arange(48) + np.random.default_rng(802).uniform(size=48)) / 48


def crystallization(_, step):
    gamma = .35 + 2.15 * step
    m, h = circle_equilibrium(gamma)
    fig = plate(r"Tabula I — Crystallization on $(S^1)^n$")
    ax = diagram(fig, [.084, .113, .36, .675], (-1.42, 1.57), (-1.43, 1.43))
    theta = THETA[::8]
    unit = np.array([np.cos(theta), np.sin(theta)])
    radius = 1 + .34 * np.exp(h * np.cos(theta)) / (i0(h) * RHO_MAX)
    outer = unit * radius
    ax.fill(*np.concatenate([outer, unit[:, ::-1]], axis=1),
            color=BLUE, alpha=.17, linewidth=0)
    ax.plot(*outer, color=BLUE, linewidth=1.05)
    compass(ax, 0, 0, 1)
    for x, y, label in [
        (1.48, 0, r"$0$"), (0, 1.24, r"$\pi/2$"),
        (-1.25, 0, r"$\pi$"), (0, -1.24, r"$3\pi/2$"),
    ]:
        ax.text(x, y, label, ha="center", va="center", color=SLATE, fontsize=11)
    theta_sample = sample_angles(h, PHASE_Q)
    sites = np.column_stack([np.cos(theta_sample), np.sin(theta_sample)])
    ax.add_collection(LineCollection(np.stack([.942 * sites, sites], axis=1),
                                     colors=SLATE, linewidths=.72, alpha=.82))
    tip = sites.mean(axis=0)
    if m > 0:
        ax.add_patch(Circle((0, 0), m, fill=False, edgecolor=AXIS,
                            linewidth=.55, linestyle=(0, (2, 2))))
    arrow(ax, (0, 0), tip, RED)
    ax.annotate(r"$\vec{m}_n$", tip, xytext=(-10, 5), textcoords="offset points",
                ha="right", color=RED, fontsize=11)

    plot = chart(fig, [.524, .223, .365, .485], (0, .9), (-.49, 1.34),
                 [0, .2, .4, .6, .8], [-.4, 0, .5, 1], r"$m$", r"$V_\gamma(m)$")
    log_term = np.log1p(M*M)
    plot.axhline(0, color=AXIS, linewidth=.53, zorder=1)
    for reference in (.5, 1., 2.):
        ghost = RATE - reference * log_term
        plot.plot(M, ghost, color=GRID, linewidth=.7, linestyle=(0, (3, 2)))
    potential = RATE - gamma * log_term
    plot.plot(M, potential, color=BLUE, linewidth=1.6)
    minimum = h*m - np.log(i0(h)) - gamma * np.log1p(m*m)
    plot.vlines(m, -.49, minimum, color=RED, linewidth=.65, alpha=.7, linestyles="dotted")
    plot.scatter(m, minimum, s=25, facecolor=RED, edgecolor=PAPER, linewidth=.75,
                 clip_on=False, zorder=6)
    fade = np.exp(-((gamma - 1) / .17)**2)
    if fade > .02:
        inset = fig.add_axes([.552, .500, .125, .128], xlim=(0, 1.8), ylim=(0, .8))
        inset.set_axis_off()
        r = np.linspace(0, 1.8, 180)
        radial_law = r * np.exp(-3*r**4/4)
        inset.fill_between(r, 0, radial_law, color=PLUM, alpha=.16*fade, linewidth=0)
        inset.plot(r, radial_law, color=PLUM, alpha=.92*fade, linewidth=.9)
        inset.text(0, .78, r"$r\,\exp(-3r^4/4)$", va="bottom",
                   color=PLUM, fontsize=10, alpha=fade)
    fig.text(.708, .095, rf"$\gamma={gamma:.2f},\quad m_\gamma={m:.2f}$",
             color=RED, fontsize=12, ha="center")
    return fig


LAW_N = 36
BETA = np.log1p(.9**2 / 2)
GC = 3 * np.log(3) / BETA


def ordered_fraction(gamma):
    def stationarity(s):
        return np.log(3*s / (1-s)) - gamma * BETA * (4*s - 1)/3

    return brentq(stationarity, .749999999, 1-1e-12)


# The multinomial mass includes every permutation of each sorted count vector.
COUNTS = np.array(sorted(
    (c for c in combinations_with_replacement(range(LAW_N + 1), 4) if sum(c) == LAW_N),
    key=lambda c: c[-1],
))
ENTROPY = np.log([
    factorial(4) / np.prod([factorial(k) for k in np.unique(c, return_counts=True)[1]])
    for c in COUNTS
]) - gammaln(COUNTS + 1).sum(axis=1)
OVERLAP = np.square(COUNTS).sum(axis=1) / (2 * LAW_N)


def gibbs_weights(gamma):
    log_weights = ENTROPY + gamma * BETA * OVERLAP
    weights = np.exp(log_weights - log_weights.max())
    return weights / weights.sum()


LAW_SITES = np.random.default_rng(502).permutation(LAW_N)
GIBBS_GAMMAS = np.array([2., 4.5, 7., 8.5, 9.2, GC, 10.2, 11., 12., 13.5])
LAW_STATES = np.array([
    np.repeat([1, 2, 3, 0], COUNTS[np.searchsorted(np.cumsum(gibbs_weights(g)), .78)])
    [LAW_SITES]
    for g in GIBBS_GAMMAS
])
ORDER_X = np.linspace(GC, 14, 149)
ORDER_Y = [ordered_fraction(g) for g in ORDER_X]
FINITE_X = np.linspace(0, 14, 181)
FINITE_Y = [gibbs_weights(g) @ COUNTS[:, -1] / LAW_N for g in FINITE_X]
ANG = 2*np.pi*np.arange(LAW_N)/LAW_N + np.pi/2
NODES = np.column_stack([np.cos(ANG), np.sin(ANG)])
CHORD_I, CHORD_J = np.triu_indices(LAW_N, 1)
CHORDS = [MplPath([NODES[i], (0, 0), NODES[j]],
                  [MplPath.MOVETO, MplPath.CURVE3, MplPath.CURVE3])
          for i, j in zip(CHORD_I, CHORD_J)]


def chord_state(ax, old_labels, new_labels, mix):
    for j, color in enumerate(PIGMENTS):
        old_nodes = old_labels == j
        new_nodes = new_labels == j
        old_chords = old_nodes[CHORD_I] & old_nodes[CHORD_J]
        new_chords = new_nodes[CHORD_I] & new_nodes[CHORD_J]
        opacity = (1-mix)*old_chords + mix*new_chords
        active = np.flatnonzero(opacity > .002)
        ax.add_collection(PathCollection([CHORDS[k] for k in active],
                                         facecolors="none", linewidths=.56,
                                         edgecolors=[(*to_rgb(color), (.052 if j == 0 else .095)*opacity[k]) for k in active]))
    pigments = np.array([to_rgb(pigment) for pigment in PIGMENTS])
    ax.scatter(*NODES.T, s=18, c=(1-mix)*pigments[old_labels] + mix*pigments[new_labels],
               edgecolors=PAPER, linewidths=.35, zorder=6)


def unification(_, step):
    # The bead traverses the coexistence segment at fixed gamma.
    gamma = np.interp(step, [0, .603, .748, 1], [2, GC, GC, 13.5])
    jump = np.clip((step - .603) / (.748 - .603), 0, 1)
    best = ordered_fraction(gamma) if gamma > GC else .25 + .5 * (jump**2 * (3 - 2*jump))
    fig = plate("Tabula II — Collective Law Agreement")
    ax = diagram(fig, [.075, .163, .376, .617], (-1.23, 1.23), (-1.23, 1.23))
    compass(ax, 0, 0, 1)
    # Crossfade discrete Gibbs quantile states at fixed node positions.
    i = np.clip(np.searchsorted(GIBBS_GAMMAS, gamma, side="right") - 1, 0,
                len(GIBBS_GAMMAS) - 2)
    mix = (gamma - GIBBS_GAMMAS[i]) / (GIBBS_GAMMAS[i + 1] - GIBBS_GAMMAS[i])
    mix = mix**2 * (3 - 2*mix)
    chord_state(ax, LAW_STATES[i], LAW_STATES[i+1], mix)
    key = fig.add_axes([.197, .087, .16, .052], xlim=(-.23, 3.82), ylim=(0, 1))
    key.set_axis_off()
    for j, color in enumerate(PIGMENTS):
        key.scatter(j, .5, s=9, color=color)
        key.text(j+.12, .5, r"$%d$" % (j+1), color=SLATE, fontsize=10, va="center")

    plot = chart(fig, [.526, .223, .399, .485], (0, 14), (.15, 1.02),
                 np.arange(0, 15, 2), [.25, .5, .75, 1], r"$\gamma$", r"$M_{\mathrm{law}}$")
    plot.plot(FINITE_X, FINITE_Y, color=GRID, linewidth=.85, linestyle=(0, (3, 2)))
    plot.plot([0, GC], [.25, .25], color=BLUE, linewidth=1.55)
    plot.plot(ORDER_X, ORDER_Y, color=BLUE, linewidth=1.55)
    plot.plot([GC, GC], [.25, .75], color=RED, linewidth=1.1, linestyle=(0, (3, 2)))
    plot.scatter([GC, GC], [.25, .75], s=18, facecolor=PAPER,
                 edgecolor=BLUE, linewidth=.85, zorder=4)
    plot.annotate(rf"$\gamma_c={GC:.2f}$", (GC, .42), xytext=(8, 0),
                  textcoords="offset points", ha="left", va="center", color=RED, fontsize=10)
    plot.scatter(gamma, best, s=28, facecolor=RED, edgecolor=PAPER, linewidth=.75, zorder=6)
    fig.text(.725, .095, rf"$\gamma={gamma:.2f},\quad M_{{\mathrm{{law}}}}={best:.2f}$",
             color=RED, fontsize=12, ha="center")
    return fig


def plaquette_pair(fig, t):
    ax = diagram(fig, [.503, .122, .444, .626], (-.02, 4.02), (.04, 2.42))
    ax.plot([2, 2], [.24, 2.38], color=BORDER, linewidth=.65)
    for center, sign, color, title in [
        (1, 1, SAGE, r"$|\Psi_+\rangle$ · Toric"),
        (3, -1, RED, r"$|\Psi_-\rangle$ · Signed"),
    ]:
        ax.text(center, 2.30, title, ha="center", color=INK, fontsize=10.75)
        for i, label in enumerate([r"$|0000\rangle$", r"$|1111\rangle$"]):
            x = center + (i-.5)*.91
            ax.add_patch(Rectangle((x-.16, 1.70), .32, .32, fill=False,
                                   edgecolor=SLATE, linewidth=1,
                                   linestyle="-" if i else (0, (2, 2))))
            ax.text(x, 1.54, label, ha="center", va="center", color=SLATE, fontsize=10)
            y, radius = 1.09, .27
            angle = -sign*t + (np.pi if sign < 0 and i else 0)
            compass(ax, x, y, radius, outer=False)
            arrow(ax, (x, y), (x + radius*np.cos(angle), y + radius*np.sin(angle)),
                  color, width=1.1, head=7)
            ax.plot([x-.26, x+.26], [.67, .67], color=BORDER, lw=.65, solid_capstyle="butt")
            ax.plot([x-.26, x], [.67, .67], color=color, lw=1.1, solid_capstyle="butt")
            ax.text(x, .47, r"$0.50$", color=SLATE, ha="center", fontsize=10)
        ax.text(center, 1.86, r"$\leftrightarrow$", ha="center", va="center",
                color=SLATE, fontsize=13)
        ax.text(center, .23, rf"$\langle B_p\rangle={sign:+d}$",
                color=color, ha="center", fontsize=12)


def witten(t, step):
    h = .1 + 2.9 * step
    fig = plate("Tabula III — Confinement and Phase")
    ax = chart(fig, [.087, .222, .371, .454], (-np.pi, np.pi), (-1.72, 2.87),
               [-np.pi, -np.pi/2, 0, np.pi/2, np.pi], [-1, 0, 1, 2],
               r"$\theta$", "")
    for ruling in (-np.pi/2, 0, np.pi/2):
        ax.axvline(ruling, color=GRID, alpha=.46, linewidth=.5)
    ax.set_xticklabels([r"$-\pi$", r"$-\pi/2$", r"$0$", r"$\pi/2$", r"$\pi$"])
    theta = THETA[::8]
    v = h*h/4 * np.sin(theta)**2 - h/2 * np.cos(theta)
    psi = np.exp(h*np.cos(theta)/2) / np.sqrt(i0(h))
    ax.axhline(0, color=AXIS, linewidth=.6)
    ax.fill_between(theta, 0, v, where=v < 0, interpolate=True, color=BLUE, alpha=.12, linewidth=0)
    ax.fill_between(theta, 0, psi, color=RED, alpha=.065, linewidth=0)
    ax.plot(theta, v, color=BLUE, linewidth=1.5)
    ax.plot(theta, psi, color=RED, linewidth=1.5)
    ax.vlines(sample_angles(h, RUG_Q), -1.72, -1.59, color=SAGE, linewidth=.6, alpha=.65)
    fig.text(.087, .726, r"$V_{\mathrm{eff}}(\theta)=\frac{h^2}{4}\sin^2\theta-\frac{h}{2}\cos\theta$",
             color=BLUE, fontsize=12)
    ax.text(.72, .93, r"$\psi_0=\sqrt{\rho_h}$", transform=ax.transAxes,
            color=RED, fontsize=11)
    fig.text(.274, .094, rf"$h={h:.2f}$", color=SLATE, fontsize=12, ha="center")
    plaquette_pair(fig, t)
    return fig


def render(name, draw, mid):
    frames = []
    for index in range(FRAMES):
        t = 2*np.pi*index / FRAMES
        fig = draw(t, (1 - np.cos(t))/2)
        fig.canvas.draw()
        rgb = Image.fromarray(np.asarray(fig.canvas.buffer_rgba())).convert("RGB")
        rgb = rgb.resize((960, 440), Image.Resampling.LANCZOS)
        if index in (mid, FRAMES//2):
            state = "mid" if index == mid else "peak"
            rgb.save(Path("/tmp") / f"davinci_preview_{name}_{state}.png")
        frames.append(rgb.quantize(colors=128, method=Image.Quantize.MEDIANCUT,
                                   dither=Image.Dither.NONE))
        plt.close(fig)

    out = ROOT / "assets" / "animations" / f"{name}.gif"
    out.parent.mkdir(parents=True, exist_ok=True)
    # GIF delays are centiseconds. Alternate 50/60 ms to average exactly 55 ms.
    duration = [10*((i+1)*FRAME_MS//10 - i*FRAME_MS//10) for i in range(FRAMES)]
    frames[0].save(out, save_all=True, append_images=frames[1:],
                   duration=duration, loop=0, optimize=True)
    print(f"{out.relative_to(ROOT)}  {out.stat().st_size:,} bytes", flush=True)


if __name__ == "__main__":
    render("crystallization_phase_transition", crystallization, 12)
    render("heterogeneous_law_unification", unification, 19)
    render("witten_and_topological_phase", witten, 15)
