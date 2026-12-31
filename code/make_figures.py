#!/usr/bin/env python3
"""Generate publication figures for the Discrete Fourth-Order Signed Support Cascade paper.

Pure NumPy + matplotlib (zero scipy). Designed for zero collisions (MT-392).
"""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = Path(__file__).resolve().parent.parent / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 10.5,
    "axes.labelsize": 10,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "legend.fontsize": 8.5,
    "figure.dpi": 220,
    "savefig.dpi": 220,
    "axes.linewidth": 0.9,
})

# Okabe-Ito colorblind-safe palette
C_BLUE = "#0072B2"
C_VERM = "#D55E00"
C_GREEN = "#009E73"
C_ORANGE = "#E69F00"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_DARK = "#222222"


def branch_eval(lam: float):
    if lam >= 4.0:
        v = (1.0, 0.0, 0.0, 0.0, 0.0)
        invC = lam + 1.0
        b = 1
    elif lam >= 2.0 / 3.0:
        v = (1.0, (4.0 - lam) / 10.0, 0.0, 0.0, 0.0)
        invC = -(lam ** 2 - 28.0 * lam - 4.0) / 20.0
        b = 2
    elif lam >= 6.0 / 23.0:
        v = (1.0, (8.0 - 5.0 * lam) / 14.0, (6.0 - 9.0 * lam) / 28.0, 0.0, 0.0)
        invC = -(19.0 * lam ** 2 - 100.0 * lam - 4.0) / 56.0
        b = 3
    elif lam >= 7.0 / 40.0:
        v = (
            1.0,
            (92.0 - 63.0 * lam) / 158.0,
            (36.0 - 59.0 * lam) / 158.0,
            0.0,
            (-6.0 + 23.0 * lam) / 158.0,
        )
        invC = -(145.0 * lam ** 2 - 584.0 * lam - 20.0) / 316.0
        b = 4
    elif lam >= 2.0 / 13.0:
        v = (
            1.0,
            (16.0 - 27.0 * lam) / 22.0,
            (52.0 - 195.0 * lam) / 110.0,
            (14.0 - 80.0 * lam) / 55.0,
            (2.0 - 13.0 * lam) / 22.0,
        )
        invC = -(425.0 * lam ** 2 - 520.0 * lam - 4.0) / 220.0
        b = 5
    else:
        v = (
            1.0,
            (4.0 - 5.0 * lam) / 6.0,
            (22.0 - 65.0 * lam) / 60.0,
            (2.0 - 10.0 * lam) / 15.0,
            0.0,
        )
        invC = -(155.0 * lam ** 2 - 260.0 * lam - 4.0) / 120.0
        b = 6
    return b, v, 1.0 / invC


def nonneg_eval(lam: float):
    """Best nonnegative profile (u >= 0) on [7/40, 6/23]."""
    if lam >= 0.2:
        invC = -(19.0 * lam ** 2 - 100.0 * lam - 4.0) / 56.0
    else:
        invC = -(155.0 * lam ** 2 - 260.0 * lam - 4.0) / 120.0
    return 1.0 / invC


def grad_ratios(lam: float):
    """Return g_1/lam .. g_6/lam for the 6-branch extremizer."""
    _, v5, _ = branch_eval(lam)
    v = list(v5) + [0.0] * 5
    c = [v[j] - 2.0 * v[j + 1] + v[j + 2] for j in range(8)]
    gs = []
    for j in range(1, 7):
        g = 2.0 * (c[j] - 2.0 * c[j - 1] + (c[j - 2] if j >= 2 else 0.0))
        gs.append(g / lam)
    return gs


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.1), gridspec_kw={"wspace": 0.28})

    # Panel (a): Full 6-branch sharp constant C(lambda) on log-scale lambda in [4/35, 6]
    lams = np.geomspace(4.0 / 35.0, 6.0, 900)
    cs = np.array([branch_eval(float(l))[2] for l in lams])

    bands = [
        (4.0 / 35.0, 2.0 / 13.0, "#E69F00", 0.12, r"$B_6$"),
        (2.0 / 13.0, 7.0 / 40.0, "#56B4E9", 0.14, r"$B_5$"),
        (7.0 / 40.0, 6.0 / 23.0, "#CC79A7", 0.18, r"$B_4$ (island)"),
        (6.0 / 23.0, 2.0 / 3.0, "#009E73", 0.10, r"$B_3$"),
        (2.0 / 3.0, 4.0, "#0072B2", 0.08, r"$B_2$"),
        (4.0, 6.0, "#888888", 0.10, r"$B_1$"),
    ]
    for lo, hi, col, alp, _ in bands:
        ax1.axvspan(lo, hi, color=col, alpha=alp, lw=0)

    thresholds = [4.0 / 35.0, 2.0 / 13.0, 7.0 / 40.0, 6.0 / 23.0, 2.0 / 3.0, 4.0]
    for t in thresholds:
        ax1.axvline(t, color="#666666", ls="--", lw=0.8, alpha=0.75)

    ax1.plot(lams, cs, color=C_BLUE, lw=2.2, zorder=4, label=r"Sharp constant $C(\lambda)$")
    pts_x = thresholds
    pts_y = [branch_eval(t)[2] for t in pts_x]
    ax1.scatter(pts_x, pts_y, color=C_DARK, s=26, zorder=5)

    # Clean annotations well away from curve and spines
    ax1.annotate(
        r"$C(4/35) = \frac{2450}{647}$",
        xy=(4.0 / 35.0, 2450.0 / 647.0),
        xytext=(0.24, 3.65),
        arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.8),
        fontsize=8.5,
    )
    ax1.annotate(
        r"Island $B_4$: $[\frac{7}{40}, \frac{6}{23})$",
        xy=(0.215, branch_eval(0.215)[2]),
        xytext=(0.48, 2.55),
        arrowprops=dict(arrowstyle="->", color=C_PURPLE, lw=0.9),
        fontsize=8.5,
        color="#7A2E5B",
    )
    ax1.annotate(
        r"$C(4) = \frac{1}{5}$",
        xy=(4.0, 0.2),
        xytext=(1.75, 0.65),
        arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.8),
        fontsize=8.5,
    )

    ax1.set_xscale("log")
    ax1.set_xlim(0.105, 6.2)
    ax1.set_ylim(0.0, 4.15)
    ax1.set_xlabel(r"Penalty parameter $\lambda$ (log scale)")
    ax1.set_ylabel(r"Sharp constant $C(\lambda)$")
    ax1.set_title(r"(a) Six-branch sharp constant ($N \geq 6$)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95)
    ax1.grid(True, which="major", ls=":", alpha=0.35)

    # Panel (b): Island gain vs nonnegative relaxation on [0.175, 0.261]
    l_zoom = np.linspace(7.0 / 40.0, 6.0 / 23.0, 300)
    c_sig = np.array([branch_eval(float(l))[2] for l in l_zoom])
    c_nn = np.array([nonneg_eval(float(l)) for l in l_zoom])
    rel_gain = 100.0 * (c_sig - c_nn) / c_nn

    ax2.axvline(7.0 / 40.0, color="#666666", ls="--", lw=0.8)
    ax2.axvline(0.20, color="#888888", ls=":", lw=0.9)
    ax2.axvline(6.0 / 23.0, color="#666666", ls="--", lw=0.8)

    ax2.plot(l_zoom, rel_gain, color=C_VERM, lw=2.2, label=r"Relative island gain $(C - C_+)/C_+$")
    ax2.fill_between(l_zoom, 0.0, rel_gain, color=C_VERM, alpha=0.14)

    gain_1_5 = 100.0 * (branch_eval(0.2)[2] - nonneg_eval(0.2)) / nonneg_eval(0.2)
    ax2.scatter([0.20], [gain_1_5], color=C_DARK, s=28, zorder=5)
    ax2.annotate(
        r"$\lambda = \frac{1}{5}$: $+0.107\%$ gain",
        xy=(0.20, gain_1_5),
        xytext=(0.207, 0.112),
        arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.8),
        fontsize=8.5,
    )

    ax2.set_xlim(0.170, 0.266)
    ax2.set_ylim(-0.004, 0.155)
    ax2.set_xlabel(r"Penalty parameter $\lambda \in [\frac{7}{40}, \frac{6}{23}]$")
    ax2.set_ylabel(r"Advantage over $u \geq 0$ relaxation (%)")
    ax2.set_title(r"(b) Negative island strictly beats $u \geq 0$")
    ax2.legend(loc="upper right", frameon=True, framealpha=1.0)
    ax2.grid(True, ls=":", alpha=0.35)

    fig.savefig(OUT_DIR / "fig1_signed_cascade.png", bbox_inches="tight")
    fig.savefig(OUT_DIR / "fig1_signed_cascade.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.1), gridspec_kw={"wspace": 0.28})

    # Panel (a): Reverse-indexed profiles v_j for j = 0..6 across the 6 regimes
    js = np.arange(7)
    samples = [
        (4.5, r"$\lambda = 4.5$ ($B_1$, $\{0\}$)", C_DARK, "-"),
        (1.5, r"$\lambda = 1.5$ ($B_2$, $\{0,1\}$)", C_SKY, "--"),
        (0.40, r"$\lambda = 0.40$ ($B_3$, $\{0,1,2\}$)", C_GREEN, "-."),
        (0.20, r"$\lambda = 0.20$ ($B_4$, $\{0,1,2\}\cup\{4\}$)", C_VERM, "-"),
        (0.165, r"$\lambda = 0.165$ ($B_5$, $\{0..4\}$)", C_PURPLE, ":"),
        (0.13, r"$\lambda = 0.13$ ($B_6$, $\{0..3\}$)", C_BLUE, "-"),
    ]
    ax1.axhline(0.0, color="#888888", lw=0.8)
    for lval, lab, col, ls in samples:
        _, v5, _ = branch_eval(lval)
        vy = list(v5) + [0.0, 0.0]
        ax1.plot(js, vy, color=col, ls=ls, lw=1.8, marker="o", ms=4.2, label=lab)

    ax1.annotate(
        r"$v_3=0,\ v_4<0$ island",
        xy=(4.0, branch_eval(0.20)[1][4]),
        xytext=(2.1, -0.068),
        arrowprops=dict(arrowstyle="->", color=C_VERM, lw=0.9),
        fontsize=8.5,
        color=C_VERM,
    )
    ax1.set_xlim(-0.2, 6.2)
    ax1.set_ylim(-0.095, 1.06)
    ax1.set_xticks(js)
    ax1.set_xlabel(r"Reverse distance from tip $j = N - k$")
    ax1.set_ylabel(r"Extremizer amplitude $v_j$")
    ax1.set_title(r"(a) Normalized extremizers across all 6 branches")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95)
    ax1.grid(True, ls=":", alpha=0.35)

    # Panel (b): Zoom on bridge z = v_3(lam) and negative island w = v_4(lam)
    l_grid = np.linspace(4.0 / 35.0, 0.29, 500)
    z_vals = np.array([branch_eval(float(l))[1][3] for l in l_grid])
    w_vals = np.array([branch_eval(float(l))[1][4] for l in l_grid])

    ax2.axvspan(7.0 / 40.0, 6.0 / 23.0, color=C_PURPLE, alpha=0.12, lw=0)
    for t in [4.0 / 35.0, 2.0 / 13.0, 7.0 / 40.0, 6.0 / 23.0]:
        ax2.axvline(t, color="#666666", ls="--", lw=0.8, alpha=0.75)
    ax2.axhline(0.0, color="#666666", lw=0.8)

    ax2.plot(l_grid, z_vals, color=C_BLUE, lw=2.1, label=r"Bridge site $z = v_3(\lambda)$")
    ax2.plot(l_grid, w_vals, color=C_VERM, lw=2.1, label=r"Island site $w = v_4(\lambda)$")

    ax2.scatter([7.0 / 40.0], [-1.0 / 80.0], color=C_DARK, s=26, zorder=5)
    ax2.annotate(
        r"Island minimum $-\frac{1}{80}$ at $\frac{7}{40}$",
        xy=(7.0 / 40.0, -1.0 / 80.0),
        xytext=(0.186, -0.0175),
        arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.8),
        fontsize=8.3,
    )

    ax2.set_xlim(0.110, 0.292)
    ax2.set_ylim(-0.021, 0.068)
    ax2.set_xlabel(r"Penalty parameter $\lambda$")
    ax2.set_ylabel(r"Bridge and island amplitudes")
    ax2.set_title(r"(b) Birth, disconnection ($z = 0$), and vanishing of $w$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95)
    ax2.grid(True, ls=":", alpha=0.35)

    fig.savefig(OUT_DIR / "fig2_negative_island_profiles.png", bbox_inches="tight")
    fig.savefig(OUT_DIR / "fig2_negative_island_profiles.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.1), gridspec_kw={"wspace": 0.28})

    # Panel (a): Normalized KKT gradient g_j(lam) / lam for j = 2..6
    l_grid = np.linspace(4.0 / 35.0, 0.34, 500)
    gs = np.array([grad_ratios(float(l)) for l in l_grid])  # shape (500, 6)

    ax1.axhspan(-1.0, 1.0, color="#DDDDDD", alpha=0.38, lw=0)
    ax1.axhline(1.0, color=C_DARK, ls="--", lw=0.9)
    ax1.axhline(-1.0, color=C_DARK, ls="--", lw=0.9)
    ax1.axhline(0.0, color="#888888", lw=0.6)
    for t in [4.0 / 35.0, 2.0 / 13.0, 7.0 / 40.0, 6.0 / 23.0]:
        ax1.axvline(t, color="#777777", ls=":", lw=0.8)

    ax1.plot(l_grid, gs[:, 1], color=C_BLUE, lw=1.9, label=r"$g_2/\lambda$")
    ax1.plot(l_grid, gs[:, 2], color=C_GREEN, lw=1.9, label=r"$g_3/\lambda$")
    ax1.plot(l_grid, gs[:, 3], color=C_VERM, lw=2.0, label=r"$g_4/\lambda$")
    ax1.plot(l_grid, gs[:, 4], color=C_PURPLE, lw=1.9, label=r"$g_5/\lambda$")
    ax1.plot(l_grid, gs[:, 5], color=C_ORANGE, lw=1.6, ls="-.", label=r"$g_6/\lambda$")

    ax1.scatter([4.0 / 35.0], [1.0], color=C_DARK, s=26, zorder=5)
    ax1.annotate(
        r"$g_5/\lambda = +1$ at $\frac{4}{35}$",
        xy=(4.0 / 35.0, 1.0),
        xytext=(0.155, 0.72),
        arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.8),
        fontsize=8.3,
    )

    ax1.set_xlim(0.108, 0.345)
    ax1.set_ylim(-1.68, 1.24)
    ax1.set_xlabel(r"Penalty parameter $\lambda$")
    ax1.set_ylabel(r"Normalized subgradient $g_j(\lambda)/\lambda$")
    ax1.set_title(r"(a) Exact KKT band $|g_j(\lambda)| \leq \lambda$ for $\lambda \geq \frac{4}{35}$")
    ax1.legend(loc="lower right", ncol=3, frameon=True, framealpha=1.0)
    ax1.grid(True, ls=":", alpha=0.3)

    # Panel (b): 4th-order signed minimum vs 2nd-order maximum principle (including B7 below 4/35)
    l_full = np.linspace(16.0 / 223.0, 0.32, 600)
    min_4th = []
    for l in l_full:
        l = float(l)
        if l >= 4.0 / 35.0:
            _, v5, _ = branch_eval(l)
            min_4th.append(min(v5))
        else:
            r = (35.0 * l - 4.0) / 166.0
            min_4th.append(r)
    min_4th = np.array(min_4th)
    min_2nd = np.zeros_like(l_full)

    ax2.fill_between([16.0 / 223.0, 4.0 / 35.0], -0.0155, 0.0, color=C_SKY, alpha=0.14, lw=0)
    ax2.fill_between([2.0 / 13.0, 6.0 / 23.0], -0.0155, 0.0, color=C_PURPLE, alpha=0.12, lw=0)
    ax2.axvline(4.0 / 35.0, color="#666666", ls="--", lw=0.8)

    ax2.plot(l_full, min_2nd, color=C_BLUE, lw=2.0, ls="--", label=r"2nd-order $H^1$ ($\min v \geq 0$)")
    ax2.plot(l_full, min_4th, color=C_VERM, lw=2.1, label=r"4th-order $H^2$ ($\min_j v_j$)")

    ax2.annotate(
        r"$B_7$ ($v_5 < 0$)",
        xy=(0.09, (35.0 * 0.09 - 4.0) / 166.0),
        xytext=(0.076, 0.0028),
        arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.8),
        fontsize=8.3,
    )

    ax2.set_xlim(0.068, 0.322)
    ax2.set_ylim(-0.016, 0.0075)
    ax2.set_xlabel(r"Penalty parameter $\lambda$")
    ax2.set_ylabel(r"Minimum entry $\min_j v_j(\lambda)$")
    ax2.set_title(r"(b) Sign-changing waves: $H^2$ vs $H^1$ maximum principle")
    ax2.legend(loc="upper right", frameon=True, framealpha=1.0)
    ax2.grid(True, ls=":", alpha=0.35)

    fig.savefig(OUT_DIR / "fig3_kkt_bregman_residuals.png", bbox_inches="tight")
    fig.savefig(OUT_DIR / "fig3_kkt_bregman_residuals.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("FIGURES GENERATED PASS")
