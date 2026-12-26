"""Eigenvalue branches of the n=3 witness at the extremal positions.

Explicitly distinguishes real positive eigenvalues from complex-conjugate
(flutter) pairs and negative real eigenvalues, refines the grid across
the near-endpoint flutter window for eps = 1e-3, includes the exact
determinant-zero endpoint kappa = kappa_0 + 2*pi, and annotates the
signed endpoint spectrum, computed here, on each panel.  It prints the
load at which the first complex pair appears for each eps; the caption
rounds the one for eps = 1e-1 to 8.9.
"""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import brentq

NAVY = '#14284B'
COLORS = ['#2563EB', '#0D9488', '#D97706']
FLUTTER_BG = '#FEE2E2'
FLUTTER_LINE = '#DC2626'
GRID = '#CBD5E1'


def kappa0():
    f = lambda x: np.sin(x) - x * np.cos(x)
    return brentq(f, np.pi + 0.2, 1.5 * np.pi - 1e-9)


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


def eval_grid(alpha, mu, ks):
    n = len(alpha)
    real_pos = np.full((len(ks), n), np.nan)
    cplx_re = np.full(len(ks), np.nan)
    has_flutter = np.zeros(len(ks), dtype=bool)
    for i, kap in enumerate(ks):
        ev = np.linalg.eigvals(kernel_matrix(alpha, mu, kap))
        is_real = np.abs(ev.imag) <= 1e-7 * (1.0 + np.abs(ev.real))
        reals = np.sort(ev[is_real].real)
        cplxs = ev[~is_real]
        if len(cplxs) > 0:
            has_flutter[i] = True
            re_val = float(np.mean(cplxs.real))
            if re_val > 0:
                cplx_re[i] = re_val
            pos_r = reals[reals > 1e-11]
            if len(pos_r) == 1:
                real_pos[i, 0] = pos_r[0]
        else:
            pos_r = reals[reals > 1e-11]
            for slot in range(len(pos_r)):
                real_pos[i, n - len(pos_r) + slot] = pos_r[slot]
    return real_pos, cplx_re, has_flutter


def shade_flutter(ax, ks, has_flutter, add_label=False):
    in_span = False
    span_start = None
    labeled = False
    for i, fl in enumerate(has_flutter):
        if fl and not in_span:
            span_start = ks[i]
            in_span = True
        elif not fl and in_span:
            lbl = 'complex pair (flutter)' if (add_label and not labeled) else None
            ax.axvspan(span_start, ks[i - 1], color=FLUTTER_BG, zorder=0, label=lbl)
            labeled = True
            in_span = False
    if in_span:
        lbl = 'complex pair (flutter)' if (add_label and not labeled) else None
        ax.axvspan(span_start, ks[-1], color=FLUTTER_BG, zorder=0, label=lbl)


def onset(alpha, mu, lo, hi, step=1e-3):
    """First load in [lo, hi] with a complex pair, on a grid, then halved."""
    def pair(kap):
        ev = np.linalg.eigvals(kernel_matrix(alpha, mu, kap))
        return bool(np.any(np.abs(ev.imag) > 1e-7 * (1.0 + np.abs(ev.real))))

    b = next(k for k in np.arange(lo, hi, step) if pair(k))
    a = b - step
    for _ in range(30):
        mid = (a + b) / 2
        a, b = (a, mid) if pair(mid) else (mid, b)
    return b


def endpoint_note(alpha, mu, top, digits):
    """The signed spectrum at the endpoint, where one eigenvalue is 0."""
    ev = np.sort(np.linalg.eigvals(kernel_matrix(alpha, mu, top)).real)
    assert ev[0] < 0 < ev[2] and abs(ev[1]) < 1e-3 * ev[2], ev
    return (r'at $\kappa_0+2\pi$: $(%.*f,\;0,\;+%.2f)$'
            % (digits, ev[0], ev[2]))


def main():
    plt.rcParams.update({'font.family': 'sans-serif',
                         'font.sans-serif': ['DejaVu Sans']})
    k0 = kappa0()
    n = 3
    top = k0 + (n - 1) * np.pi
    alpha = [(k0 + k * np.pi) / top for k in range(n)]

    fig, axes = plt.subplots(1, 2, figsize=(6.4, 2.85), dpi=300)
    # Dense grid terminating at the exact determinant-zero load kappa = kappa_0 + 2*pi
    ks = np.unique(np.concatenate([
        np.linspace(0.05, top - 0.03, 500),
        np.linspace(top - 0.03, top, 400, endpoint=True),
    ]))

    for idx, (ax, eps) in enumerate(zip(axes, [1e-1, 1e-3])):
        mu = [eps ** -(n - j) for j in range(1, n + 1)]
        real_pos, cplx_re, has_flutter = eval_grid(alpha, mu, ks)
        note = endpoint_note(alpha, mu, top, (2, 1)[idx])
        print(f'eps = {eps:g}: first complex pair at kappa = '
              f'{onset(alpha, mu, 8.0, top):.4f}; {note}')

        shade_flutter(ax, ks, has_flutter, add_label=(idx == 0))

        for b in range(n):
            lbl = f'real $\\lambda_{{{n - b}}} > 0$' if idx == 0 else None
            ax.plot(ks, real_pos[:, b], color=COLORS[b], lw=1.35, label=lbl, zorder=2)

        if np.any(np.isfinite(cplx_re)):
            lbl = r'$\operatorname{Re}(\lambda)$ (complex pair)' if idx == 0 else None
            ax.plot(ks, cplx_re, color=FLUTTER_LINE, lw=1.1, ls=':', label=lbl, zorder=3)

        ax.axvline(top, color=NAVY, ls='--', lw=1.0, zorder=4)
        ax.set_yscale('log')
        ax.set_xlim(0.0, top + 0.18)
        ax.set_xlabel(r'load $\kappa$', fontsize=8.5)
        ax.set_title(r'$\varepsilon=10^{%d}$' % int(np.log10(eps)),
                     fontsize=9, color=NAVY)
        ax.tick_params(labelsize=8)
        ax.grid(color=GRID, lw=0.5)

        ylim = ax.get_ylim()
        ax.text(top - 0.16, ylim[0] * 3.0,
                r'$\kappa_0+2\pi$', rotation=90, ha='right', va='bottom',
                fontsize=7.3, color=NAVY)
        # Signed endpoint spectrum annotation (shows negative + zero + positive roots)
        ax.text(0.50, 0.05, note, transform=ax.transAxes,
                fontsize=6.8, color=NAVY, ha='center', va='bottom',
                bbox=dict(boxstyle='round,pad=0.22', facecolor='white',
                          edgecolor=GRID, alpha=0.92))

        # Zoom inset on the right panel resolving the narrow flutter window [10.755, kappa_0 + 2*pi]
        if idx == 1:
            axins = ax.inset_axes([0.30, 0.25, 0.44, 0.26])
            ks_z = np.linspace(10.755, top, 350, endpoint=True)
            rp_z, cr_z, fl_z = eval_grid(alpha, mu, ks_z)
            shade_flutter(axins, ks_z, fl_z, add_label=False)
            for b in range(n):
                axins.plot(ks_z, rp_z[:, b], color=COLORS[b], lw=1.1, zorder=2)
            axins.plot(ks_z, cr_z, color=FLUTTER_LINE, lw=1.0, ls=':', zorder=3)
            axins.axvline(top, color=NAVY, ls='--', lw=0.8, zorder=4)
            axins.set_yscale('log')
            axins.set_xlim(10.755, top + 0.0012)
            axins.set_ylim(1.0, 2e5)
            axins.set_xticks([10.76, top])
            axins.set_xticklabels(['10.76', r'$\kappa_0+2\pi$'], fontsize=5.8)
            axins.set_yticks([1e1, 1e4])
            axins.tick_params(axis='y', labelsize=5.8, length=2)
            axins.tick_params(axis='x', length=2)
            axins.set_title('flutter zoom', fontsize=6.2, color=NAVY, pad=1.5)
            axins.grid(color=GRID, lw=0.35)

    axes[0].set_ylabel(r'eigenvalues of $\mathbf{M}$ (log scale)', fontsize=8.5)
    handles, labels = axes[0].get_legend_handles_labels()
    fig.legend(handles, labels, loc='upper center', ncol=3, fontsize=7.5,
               frameon=False, bbox_to_anchor=(0.52, 0.99),
               columnspacing=1.0, handlelength=1.6)
    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.85])
    out = Path(__file__).resolve().parent / 'fig_spectrum.pdf'
    fig.savefig(out)


if __name__ == '__main__':
    main()
