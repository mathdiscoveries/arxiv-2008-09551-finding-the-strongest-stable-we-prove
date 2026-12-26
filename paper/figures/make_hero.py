"""Wide page-1 hero: sandwich for the supremal load and the horizon bound."""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import brentq

NAVY = '#14284B'
BLUE = '#2563EB'
AMBER = '#D97706'
TEAL = '#0D9488'
GRID = '#CBD5E1'


def kappa(m):
    f = lambda x: np.sin(x) - x * np.cos(x)
    return brentq(f, (m + 1) * np.pi + 0.2, (m + 1.5) * np.pi - 1e-9)


def kernel_matrix(alpha, mu, kap):
    n = len(alpha)
    x = kap * np.asarray(alpha)
    G = np.empty((n, n))
    for i in range(n):
        for j in range(n):
            xi, xj = x[i], x[j]
            if xi <= xj:
                G[i, j] = np.sin(xj) - xi * np.cos(xj) + np.sin(xi - xj)
            else:
                G[i, j] = np.sin(xj) - xj + xi * (1 - np.cos(xj))
    return G * np.asarray(mu)[None, :]


def stable(alpha, mu, kap):
    ev = np.linalg.eigvals(kernel_matrix(alpha, mu, kap))
    return bool(np.all(np.abs(ev.imag) <= 1e-9 * (1 + np.abs(ev.real)))
                and np.all(ev.real > 1e-12))


def critical_load(alpha, mu, kmax, step=0.02):
    kap = step
    while kap < kmax:
        if not stable(alpha, mu, kap):
            return kap
        kap += step
    return kmax


def main():
    plt.rcParams.update({'font.family': 'sans-serif',
                         'font.sans-serif': ['DejaVu Sans']})
    k0 = kappa(0)
    fig = plt.figure(figsize=(6.51, 1.82), dpi=300)
    gs = fig.add_gridspec(1, 2, width_ratios=[1.12, 1.0], wspace=0.30,
                          left=0.075, right=0.985, top=0.80, bottom=0.23)

    ax = fig.add_subplot(gs[0, 0])
    ns = np.arange(1, 9)
    lower = k0 + (ns - 1) * np.pi
    upper = np.array([kappa(n - 1) for n in ns])
    ax.fill_between(ns, lower, upper, color='#BFDBFE', zorder=1)
    ax.plot(ns, lower, color=BLUE, lw=1.4, zorder=2,
            label=r'lower $\kappa_0+(n-1)\pi$')
    ax.plot(ns, upper, color=AMBER, lw=1.4, zorder=2,
            label=r'upper $\kappa_{n-1}$')
    ax.scatter(ns[:3], lower[:3], color=NAVY, s=24, zorder=3,
               edgecolors='white', linewidth=0.6,
               label=r'exact ($n\leq 3$)')
    ax.set_xlim(0.7, 8.3)
    ax.set_ylim(2.5, 29.0)
    ax.set_xticks(ns)
    ax.set_xlabel(r'number of masses $n$', fontsize=8)
    ax.set_ylabel(r'supremal load $\kappa^*(n)$', fontsize=8)
    ax.set_title(r'(a) pinned interval width $<0.219$', fontsize=8.5,
                 color=NAVY, loc='left')
    ax.tick_params(labelsize=8)
    ax.legend(fontsize=7.0, loc='upper left', frameon=True,
              facecolor='white', framealpha=0.92, edgecolor='none',
              handlelength=1.4, borderpad=0.3, labelspacing=0.25)
    ax.grid(color=GRID, lw=0.5)

    ax2 = fig.add_subplot(gs[0, 1])
    rng = np.random.default_rng(11)
    pts = []
    kmax = k0 + np.pi + 0.4
    while len(pts) < 140:
        a1 = rng.uniform(0.35, 0.95)
        mu1 = float(np.exp(rng.uniform(-3, 5)))
        pts.append((a1, critical_load([a1, 1.0], [mu1, 1.0], kmax)))
    pts = np.array(pts)
    a_grid = np.linspace(0.35, 0.95, 240)
    ax2.plot(a_grid, k0 / a_grid, color=AMBER, lw=1.35,
             label=r'$\kappa_0/\alpha_1$ (clipped at top)')
    ax2.axhline(k0 + np.pi, color=BLUE, lw=1.1, ls='--',
                label=r'$\kappa_0+\pi$')
    ax2.scatter(pts[:, 0], pts[:, 1], s=6.5, color=TEAL, alpha=0.82,
                zorder=3)
    ax2.set_xlabel(r'first mass position $\alpha_1$', fontsize=8)
    ax2.set_ylabel(r'$\kappa_{\mathrm{crit}}$', fontsize=8)
    ax2.set_xlim(0.33, 0.97)
    ax2.set_ylim(3.2, kmax + 0.35)
    ax2.set_title(r'(b) $n=2$ samples respect $\alpha_1\kappa\leq\kappa_0$',
                  fontsize=8.5, color=NAVY, loc='left')
    ax2.tick_params(labelsize=8)
    ax2.legend(fontsize=7.0, loc='upper right', frameon=True,
               facecolor='white', framealpha=0.92, edgecolor='none',
               handlelength=1.4, borderpad=0.3, labelspacing=0.25)
    ax2.grid(color=GRID, lw=0.5)

    out = Path(__file__).resolve().parent / 'hero.pdf'
    fig.savefig(out)


if __name__ == '__main__':
    main()
