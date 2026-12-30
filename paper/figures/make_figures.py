#!/usr/bin/env python3
"""Generate publication-grade 300-DPI figures for TreewidthEdgeColoring."""

from __future__ import annotations

import json
import math
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.patches as patches
import matplotlib.pyplot as plt
import numpy as np

FIG_DIR = Path(__file__).resolve().parent
PAPER_DIR = FIG_DIR.parent
sys.path.insert(0, str(PAPER_DIR))
import compute  # noqa: E402

NUMBERS_PATH = PAPER_DIR / "numbers.json"

NAVY = "#1B2A4A"
BLUE = "#1D4ED8"
TEAL = "#0F766E"
CORAL = "#C84B31"
AMBER = "#B45309"
SLATE = "#475569"
LIGHT_BLUE = "#DBEAFE"
LIGHT_TEAL = "#CCFBF1"
LIGHT_BG = "#F8FAFC"
GRID_GRAY = "#CBD5E1"


def set_style() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.2,
        "axes.labelsize": 9.3,
        "legend.fontsize": 7.8,
        "xtick.labelsize": 8.4,
        "ytick.labelsize": 8.4,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "figure.facecolor": "white",
        "axes.facecolor": "white",
    })


def make_hero() -> None:
    """Dedicated wide-banner hero graphic (aspect ~3.6:1 inside [3.2, 4.2], pure math)."""
    set_style()
    fig, (ax1, ax2, ax3) = plt.subplots(
        1,
        3,
        figsize=(10.8, 2.95),
        dpi=300,
        gridspec_kw={"width_ratios": [1.05, 1.0, 1.30]},
    )
    fig.patch.set_facecolor("white")

    # Panel (a): Rooted tree-decomposition prefix & bag separator B
    ax1.set_xlim(0, 10)
    ax1.set_ylim(0, 6.2)
    ax1.axis("off")

    # Shaded bag B
    bag = patches.FancyBboxPatch(
        (4.1, 0.9), 4.9, 4.3,
        boxstyle="round,pad=0.25,rounding_size=0.45",
        facecolor=LIGHT_BLUE, edgecolor=BLUE, linewidth=1.6, linestyle="-", zorder=1
    )
    ax1.add_patch(bag)
    ax1.text(6.55, 4.85, r"Bag $B$ ($|B| \leq k+1$)", ha="center", va="center",
             fontsize=8.3, fontweight="bold", color=NAVY, zorder=4)

    # Prefix A ellipse
    pref = patches.FancyBboxPatch(
        (0.45, 1.0), 3.1, 4.1,
        boxstyle="round,pad=0.2,rounding_size=0.45",
        facecolor="#FEF3C7", edgecolor=AMBER, linewidth=1.3, linestyle="--", zorder=1
    )
    ax1.add_patch(pref)
    ax1.text(2.0, 4.80, r"Prefix $A$", ha="center", va="center",
             fontsize=8.2, fontweight="bold", color=AMBER, zorder=4)

    # Vertices x, y, W, reached z in B
    pts = {
        "x": (4.7, 3.05),
        "y": (2.2, 3.75),
        "t1": (1.6, 2.65),
        "t2": (2.55, 1.75),
        "z1": (7.3, 3.85),
        "z2": (7.8, 2.85),
        "z3": (7.2, 1.75),
    }
    # Edges
    for a, b, col, lw, ls in [
        ("x", "y", CORAL, 2.4, "--"),
        ("x", "t1", NAVY, 1.5, "-"),
        ("x", "t2", NAVY, 1.5, "-"),
        ("x", "z1", TEAL, 1.8, "-"),
        ("x", "z2", TEAL, 1.8, "-"),
        ("x", "z3", TEAL, 1.8, "-"),
        ("t1", "z1", SLATE, 1.1, ":"),
        ("t1", "z2", SLATE, 1.1, ":"),
        ("t2", "z2", SLATE, 1.1, ":"),
        ("t2", "z3", SLATE, 1.1, ":"),
    ]:
        ax1.plot([pts[a][0], pts[b][0]], [pts[a][1], pts[b][1]],
                 color=col, lw=lw, ls=ls, zorder=2)

    # Nodes
    node_styles = {
        "x": ("#FDE68A", CORAL, r"$x$", 95),
        "y": ("#FEE2E2", CORAL, r"$y$", 85),
        "t1": ("white", NAVY, r"$t_1$", 75),
        "t2": ("white", NAVY, r"$t_2$", 75),
        "z1": (LIGHT_TEAL, TEAL, r"$z_1$", 75),
        "z2": (LIGHT_TEAL, TEAL, r"$z_2$", 75),
        "z3": (LIGHT_TEAL, TEAL, r"$z_3$", 75),
    }
    for key, (fc, ec, lbl, sz) in node_styles.items():
        px, py = pts[key]
        ax1.scatter([px], [py], s=sz, facecolor=fc, edgecolor=ec, lw=1.5, zorder=5)
        if key.startswith("z"):
            ax1.text(px + 0.52, py, lbl, ha="left", va="center", fontsize=8.0, color=TEAL, fontweight="bold", zorder=6)
        elif key == "t2":
            ax1.text(px - 0.48, py - 0.02, lbl, ha="right", va="center", fontsize=8.2, color=ec, fontweight="bold", zorder=6)
        else:
            dy = -0.58 if key == "x" else 0.56
            ax1.text(px, py + dy, lbl, ha="center", va="center", fontsize=8.2, color=ec, fontweight="bold", zorder=6)

    ax1.text(5.0, 0.30, r"$W = L\setminus\{y\}$: $\geq s+1-c_0/s$ reached in $B$",
             ha="center", va="center", fontsize=7.6, color=NAVY)
    ax1.set_title(r"(a) Prefix center & bag separator", fontsize=9.3, fontweight="bold", color=NAVY, pad=4)

    # Panel (b): Partial coloring before the proposed exchange, with the (alpha, beta)-Kempe path y-a-z-t and beta in C.
    # Path y --(beta)--> a --(alpha)--> z --(beta)--> t uses unique beta-edge zt at t;
    # xz carries gamma in M(y) with gamma != alpha; xy is uncolored (partial view).
    ax2.set_xlim(0, 10)
    ax2.set_ylim(0, 6.2)
    ax2.axis("off")

    kpts = {
        "y": (1.0, 4.25),
        "x": (3.6, 4.25),
        "z": (6.3, 4.25),
        "t": (8.9, 4.25),
        "a": (3.6, 2.25),
    }
    # Uncolored edge xy, reached edge xz (gamma), and unique beta-edge zt at t
    ax2.plot([kpts["y"][0], kpts["x"][0]], [kpts["y"][1], kpts["x"][1]],
             color=CORAL, lw=2.3, ls="--", zorder=2)
    ax2.plot([kpts["x"][0], kpts["z"][0]], [kpts["x"][1], kpts["z"][1]],
             color=TEAL, lw=2.3, zorder=2)
    ax2.plot([kpts["z"][0], kpts["t"][0]], [kpts["z"][1], kpts["t"][1]],
             color=BLUE, lw=2.4, zorder=2)
    # Valid (alpha, beta)-Kempe path y --(beta)-- a --(alpha)-- z --(beta)-- t
    ax2.plot([kpts["y"][0], kpts["a"][0]], [kpts["y"][1], kpts["a"][1]],
             color=BLUE, lw=1.9, ls="-", zorder=2)
    ax2.plot([kpts["a"][0], kpts["z"][0]], [kpts["a"][1], kpts["z"][1]],
             color=AMBER, lw=1.9, ls="-", zorder=2)

    ax2.text(2.3, 4.62, r"uncolored", ha="center", va="bottom", fontsize=7.6, color=CORAL)
    ax2.text(4.95, 4.62, r"$\gamma \in M(y)$", ha="center", va="bottom", fontsize=7.9, color=TEAL)
    ax2.text(7.6, 4.62, r"$\beta \in C$", ha="center", va="bottom", fontsize=7.9, color=BLUE)
    ax2.text(1.92, 3.05, r"$\beta$", ha="right", va="center", fontsize=8.4, fontweight="bold", color=BLUE)
    ax2.text(5.28, 3.02, r"$\alpha$", ha="left", va="center", fontsize=8.4, fontweight="bold", color=AMBER)
    ax2.text(5.0, 1.38, r"$(\alpha,\beta)$-path $y\!-\!a\!-\!z\!-\!t$ ($\alpha\!\in\! M(y)\setminus\{\gamma\}$, partial view)",
             ha="center", va="center", fontsize=7.3, color=SLATE)

    for key, (fc, ec, lbl) in [
        ("y", ("#FEE2E2", CORAL, r"$y$")),
        ("x", ("#FDE68A", CORAL, r"$x$")),
        ("z", (LIGHT_TEAL, TEAL, r"$z$")),
        ("t", (LIGHT_BLUE, BLUE, r"$t$")),
    ]:
        px, py = kpts[key]
        ax2.scatter([px], [py], s=95, facecolor=fc, edgecolor=ec, lw=1.5, zorder=5)
        ax2.text(px, py + 0.56, lbl, ha="center", va="bottom", fontsize=8.8, fontweight="bold", color=ec, zorder=6)
    ax2.scatter([kpts["a"][0]], [kpts["a"][1]], s=54, facecolor="white", edgecolor=SLATE, lw=1.3, zorder=5)
    ax2.text(kpts["a"][0], kpts["a"][1] + 0.44, r"$a$", ha="center", va="bottom", fontsize=8.2, fontweight="bold", color=SLATE)

    ax2.text(5.0, 0.52, r"$D\,\mathbb{E}T_t = ua_t - \mathbb{E}B_t^+ + \mathbb{E}B_t^-,\; B_t^- \geq J(T_t - 2)$",
             ha="center", va="center", fontsize=7.6, color=NAVY,
             bbox=dict(boxstyle="round,pad=0.24", fc=LIGHT_BG, ec=GRID_GRAY, lw=0.8))
    ax2.set_title(r"(b) Kempe balance & Kierstead bound", fontsize=9.3, fontweight="bold", color=NAVY, pad=4)

    # Panel (c): Excess Delta - k vs treewidth k showing sublinear drop
    ks = np.arange(4, 251)
    q_bgl = ks - 1
    q_cubic = np.array([compute.d_min(int(k)) - int(k) for k in ks])
    q_conj = np.sqrt(ks)

    ax3.plot(ks, q_bgl, color=CORAL, lw=1.8, ls="--", label=r"Bruhn–Gellert–Lang ($k - 1$)")
    ax3.plot(ks, q_cubic, color=BLUE, lw=2.3, label=r"Theorem 1 ($4q^3 \geq 27(k+q)^2$)")
    ax3.plot(ks, q_conj, color=SLATE, lw=1.5, ls=":", label=r"Conjecture 2 ($\sqrt{k}$)")
    ax3.fill_between(ks[ks >= 31], q_cubic[ks >= 31], q_bgl[ks >= 31],
                     color=LIGHT_BLUE, alpha=0.65)
    ax3.scatter([31], [29], s=36, color=BLUE, zorder=6)
    ax3.annotate(r"Win at $k=31$" + "\n" + r"($\Delta=60<61$)", xy=(31, 29), xytext=(68, 128),
                 fontsize=7.6, color=NAVY, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.9))
    ax3.set_xlim(4, 250)
    ax3.set_ylim(0, 260)
    ax3.set_xlabel(r"Treewidth bound $k$", fontsize=8.4, color=NAVY)
    ax3.set_ylabel(r"Excess $\Delta - k$", fontsize=8.4, color=NAVY)
    ax3.grid(True, axis="y", color=GRID_GRAY, lw=0.55, alpha=0.65)
    ax3.legend(loc="upper left", frameon=True, facecolor="white", edgecolor=GRID_GRAY, fontsize=7.3)
    ax3.set_title(r"(c) Linear $\Theta(k)$ to sublinear $\Theta(k^{2/3})$", fontsize=9.3, fontweight="bold", color=NAVY, pad=4)

    fig.tight_layout(w_pad=1.1)
    out = FIG_DIR / "hero_treewidth_edge_coloring.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print("Wrote", out)


def make_fig1() -> None:
    set_style()
    ks = np.arange(4, 161)
    d_vizing = 2 * ks
    d_bgl = 2 * ks - 1
    d_cubic = np.array([compute.d_min(int(k)) for k in ks])
    d_lean = np.array([
        int(math.ceil(k + 3.0 * (k / 2.0) ** (2.0 / 3.0) + 3.0 * (k / 2.0) ** (1.0 / 3.0) + 7.0))
        for k in ks
    ])
    d_conj = ks + np.sqrt(ks)

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(10.2, 3.10), dpi=300, gridspec_kw={"width_ratios": [1.3, 1.0]}
    )

    ax1.plot(ks, d_vizing, color="#94A3B8", lw=1.4, ls=":", label=r"Vizing / Zhou et al. ($\Delta = 2k$)")
    ax1.plot(ks, d_bgl, color=CORAL, lw=1.9, ls="--", label=r"Bruhn–Gellert–Lang ($\Delta = 2k - 1$)")
    ax1.plot(ks, d_lean, color=TEAL, lw=1.6, ls="-.", label=r"Theorem 4 explicit ($\lceil k + 3u^2 + 3u + 7 \rceil$)")
    ax1.plot(ks, d_cubic, color=BLUE, lw=2.3, label=r"Theorem 1 ($4(\Delta - k)^3 \geq 27\Delta^2$)")
    ax1.plot(ks, d_conj, color=SLATE, lw=1.5, ls=(0, (3, 1.5, 1, 1.5)), label=r"Conjecture 2 ($\Delta = k + \sqrt{k}$)")
    ax1.fill_between(ks[ks >= 31], d_cubic[ks >= 31], d_bgl[ks >= 31],
                     color=LIGHT_BLUE, alpha=0.55, label=r"Improvement over $2k - 1$ ($D_{\min}(k) \leq \Delta < 2k - 1$)")
    ax1.plot([31, 31], [0, 60], color=BLUE, lw=0.9, ls=":", alpha=0.75)
    ax1.annotate("Strict win\n$k = 31$ ($\\Delta = 60 < 61$)", xy=(31, 60), xytext=(10, 134),
                 fontsize=7.9, color=NAVY,
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="none", alpha=0.92),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.9))
    ax1.set_xlim(4, 160)
    ax1.set_ylim(0, 325)
    ax1.set_xlabel(r"Treewidth bound $k$", color=NAVY)
    ax1.set_ylabel(r"Class 1 threshold $\Delta$", color=NAVY)
    ax1.set_title(r"(a) Class 1 thresholds ($4 \leq k \leq 160$)", fontweight="bold", color=NAVY)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor=GRID_GRAY, fontsize=6.9, labelspacing=0.24)
    ax1.grid(True, alpha=0.25, lw=0.55)

    kz = np.arange(24, 39)
    ax2.plot(kz, 2 * kz, "o:", color="#94A3B8", ms=3.8, lw=1.2, label=r"$2k$")
    ax2.plot(kz, 2 * kz - 1, "s--", color=CORAL, ms=4.2, lw=1.7, label=r"$2k - 1$")
    ax2.plot(kz, [compute.d_min(int(k)) for k in kz], "D-", color=BLUE, ms=4.6, lw=2.1,
             label=r"$D_{\min}(k)$: $4(\Delta-k)^3 \geq 27\Delta^2$")
    ax2.scatter([29, 30], [57, 59], s=90, facecolors="none", edgecolors=AMBER, lw=1.9, zorder=5,
                label=r"Exact ties ($k = 29, 30$)")
    ax2.scatter([31], [60], s=95, facecolors=BLUE, edgecolors="white", lw=1.1, zorder=6)
    ax2.annotate("Ties: (29, 57)\n& (30, 59)", xy=(29.5, 58), xytext=(24.2, 59.5),
                 fontsize=7.8, color=AMBER, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=AMBER, lw=0.9))
    ax2.annotate("First strict win:\n$k = 31,\\; \\Delta = 60 < 61$", xy=(31, 60), xytext=(31.4, 48.5),
                 fontsize=7.8, color=NAVY, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.9))
    ax2.set_xlim(23.6, 38.4)
    ax2.set_ylim(45, 78)
    ax2.set_xlabel(r"Treewidth bound $k$", color=NAVY)
    ax2.set_ylabel(r"Minimum integer $\Delta$", color=NAVY)
    ax2.set_title(r"(b) Exact discrete crossover ($24 \leq k \leq 38$)", fontweight="bold", color=NAVY)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor=GRID_GRAY, fontsize=7.0, labelspacing=0.22)
    ax2.grid(True, alpha=0.25, lw=0.55)

    fig.tight_layout(w_pad=1.5)
    out = FIG_DIR / "fig1_thresholds.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.07)
    plt.close(fig)
    print("Wrote", out)


def make_fig2(max_slack_str: str) -> None:
    set_style()
    ks = np.geomspace(10, 10000, 200)
    # Smooth real root via Newton for plotting curve
    def q_root_float(kf: float) -> float:
        u = (kf / 2.0) ** (1.0 / 3.0)
        q = 3.0 * u * u + 3.0 * u + 2.25
        for _ in range(30):
            f = 4.0 * q**3 - 27.0 * (kf + q) ** 2
            fp = 12.0 * q**2 - 54.0 * (kf + q)
            q -= f / fp
        return q

    q_exact = np.array([q_root_float(float(k)) for k in ks])
    u_arr = (ks / 2.0) ** (1.0 / 3.0)
    q_lean = 3.0 * u_arr**2 + 3.0 * u_arr + 7.0
    q_bgl = ks - 1.0
    q_conj = np.sqrt(ks)

    ks_slack = np.geomspace(10, 5000, 180)
    u_sl = (ks_slack / 2.0) ** (1.0 / 3.0)
    q_sl = np.array([q_root_float(float(k)) for k in ks_slack])
    slack = (3.0 * u_sl**2 + 3.0 * u_sl + 7.0) - q_sl
    max_slack_val = float(max_slack_str)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 2.95), dpi=300)

    ax1.loglog(ks, q_bgl, color=CORAL, lw=1.9, ls="--", label=r"Bruhn–Gellert–Lang ($k - 1$, asymp. slope $1$)")
    ax1.loglog(ks, q_lean, color=TEAL, lw=1.6, ls="-.", label=r"Theorem 4 explicit ($3u^2 + 3u + 7$)")
    ax1.loglog(ks, q_exact, color=BLUE, lw=2.2, label=r"Exact cubic root $q_*(k)$ (asymp. slope $2/3$)")
    ax1.loglog(ks, q_conj, color=SLATE, lw=1.5, ls=":", label=r"Conjecture 2 ($\sqrt{k}$, asymp. slope $1/2$)")
    ax1.set_xlabel(r"Treewidth bound $k$ (log scale)", color=NAVY)
    ax1.set_ylabel(r"Excess $\Delta - k$ (log scale)", color=NAVY)
    ax1.set_title(r"(a) Sublinear scaling: $\Theta(k) \to \Theta(k^{2/3})$ vs. $\Theta(k^{1/2})$", fontweight="bold", color=NAVY)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor=GRID_GRAY, fontsize=7.3)
    ax1.grid(True, which="both", alpha=0.22, lw=0.5)

    ax2.semilogx(ks_slack, slack, color=TEAL, lw=2.1, label=r"Margin $(3u^2 + 3u + 7) - q_*(k)$")
    ax2.axhline(max_slack_val, color=BLUE, lw=1.4, ls="--",
                label=rf"Certified max on $1 \leq k \leq 5{{,}}000$ ($\leq {max_slack_str}$)")
    ax2.set_ylim(3.6, 5.0)
    ax2.set_xlabel(r"Treewidth bound $k$ (log scale)", color=NAVY)
    ax2.set_ylabel(r"Additive margin over $q_*(k)$", color=NAVY)
    ax2.set_title(r"(b) Finite margin of Theorem 4 ($10 \leq k \leq 5{,}000$)", fontweight="bold", color=NAVY)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.94, edgecolor=GRID_GRAY, fontsize=7.3)
    ax2.grid(True, which="both", alpha=0.22, lw=0.5)

    fig.tight_layout(w_pad=1.5)
    out = FIG_DIR / "fig2_asymptotic_excess.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.07)
    plt.close(fig)
    print("Wrote", out)


def main() -> None:
    if not NUMBERS_PATH.exists():
        raise FileNotFoundError(f"Run compute.py first: missing {NUMBERS_PATH}")
    data = json.loads(NUMBERS_PATH.read_text())
    max_slack_str = str(data["values"]["max_explicit_slack"]["raw"])
    make_hero()
    make_fig1()
    make_fig2(max_slack_str)


if __name__ == "__main__":
    main()
