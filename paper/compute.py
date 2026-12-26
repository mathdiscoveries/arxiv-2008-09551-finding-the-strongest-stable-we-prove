"""Hermetic exact and numerical checks for the follower-load column paper.

The numbers of the tables, and those written into the text through
`numbers.json`, come from this script.  What the two figures show is
computed by figures/make_hero.py and figures/make_fig_spectrum.py, the
flutter onset in the caption of Figure 2 included.  This script never reads the manuscript source.  It verifies, at high precision with
`mpmath`, the closed-form constants, directed outward-rounded sandwich
endpoints, the banded factorization of the influence matrix, the boundary
reduction, the non-attainment identities at the extremal positions, a
40-digit determinant-zero corroboration at x* for n = 3, the explicit
eigenvalue witnesses for
the lower bound, the five-step three-mass staircase constants, and a seeded
random sample of configurations for n = 2 and n = 3.
"""

# Standard Library
import math
import random

# Third Party
import mpmath as mp

from ouropen_emit import Emitter

mp.mp.dps = 40


def floor_dec(x, digits):
    """Outward-safe decimal rounding downward at `digits` decimal places."""
    scale = mp.mpf(10) ** digits
    n = int(mp.floor(x * scale))
    sign = '-' if n < 0 else ''
    a = abs(n)
    whole, frac = divmod(a, 10 ** digits)
    return f'{sign}{whole}.{frac:0{digits}d}'


def ceil_dec(x, digits):
    """Outward-safe decimal rounding upward at `digits` decimal places."""
    scale = mp.mpf(10) ** digits
    n = int(mp.ceil(x * scale))
    sign = '-' if n < 0 else ''
    a = abs(n)
    whole, frac = divmod(a, 10 ** digits)
    return f'{sign}{whole}.{frac:0{digits}d}'


def kappa(m):
    """(m+1)-st positive root of sin x = x cos x, indexed from 0."""
    guess = (m + 1) * mp.pi + mp.pi / 2 - mp.mpf('0.05')
    return mp.findroot(lambda x: mp.sin(x) - x * mp.cos(x), guess)


def kappa_enclosure(m):
    """Certified mpmath.iv enclosure [lo, hi] for the (m+1)-st positive root
    of Delta_1(x) = sin x - x cos x, verified by opposite interval signs."""
    mp.iv.dps = 40
    pt = kappa(m)
    rad = mp.mpf(10) ** -30
    lo = pt - rad
    hi = pt + rad
    iv_lo = mp.iv.mpf([lo, lo])
    iv_hi = mp.iv.mpf([hi, hi])
    d_lo = mp.iv.sin(iv_lo) - iv_lo * mp.iv.cos(iv_lo)
    d_hi = mp.iv.sin(iv_hi) - iv_hi * mp.iv.cos(iv_hi)
    # Alternate sign at consecutive roots: even m transitions + -> -, odd - -> +
    assert (d_lo.a > 0 and d_hi.b < 0) or (d_lo.b < 0 and d_hi.a > 0), (
        f'root bracket failed sign verification for m={m}')
    return mp.iv.mpf([lo, hi])


def delta1(x):
    return mp.sin(x) - x * mp.cos(x)


def kernel(xi, eta):
    """Influence kernel G of the paper (xi = row, eta = column)."""
    if xi <= eta:
        return mp.sin(eta) - xi * mp.cos(eta) + mp.sin(xi - eta)
    return mp.sin(eta) - eta + xi * (1 - mp.cos(eta))


def delta_matrix(x):
    n = len(x)
    return mp.matrix(
        [[kernel(x[i], x[j]) for j in range(n)] for i in range(n)])


def banded_matrices(h):
    n = len(h)
    p = lambda t: 1 / t - mp.cot(t)
    q = lambda t: 1 / mp.sin(t) - 1 / t
    T = mp.zeros(n, n)
    L = mp.zeros(n, n)
    U = mp.zeros(n, n)
    T[0, 0] = p(h[0])
    for j in range(1, n):
        T[j, j] = p(h[j - 1]) + p(h[j])
        T[j - 1, j] = T[j, j - 1] = q(h[j - 1])
    L[0, 0] = 1 / h[0]
    for j in range(1, n):
        L[j, j] = 1 / h[j]
        L[j, j - 1] = -(1 / h[j - 1] + 1 / h[j])
        if j >= 2:
            L[j, j - 2] = 1 / h[j - 1]
    for i in range(n):
        U[i, i] = 1 / mp.sin(h[i])
        if i + 1 < n:
            U[i, i + 1] = -(mp.cot(h[i]) + mp.cot(h[i + 1]))
        if i + 2 < n:
            U[i, i + 2] = 1 / mp.sin(h[i + 1])
    return L, U, T


def mass_matrix(alpha, mu, kap):
    x = [kap * a for a in alpha]
    D = mp.diag(mu)
    return delta_matrix(x) * D


def positive_real_spectrum(M, tol):
    ev = mp.eig(M, left=False, right=False)
    return all(abs(mp.im(v)) <= tol * (1 + abs(v)) and mp.re(v) > 0
               for v in ev)


def alpha_star(n):
    k0 = kappa(0)
    top = k0 + (n - 1) * mp.pi
    return [(k0 + k * mp.pi) / top for k in range(n)]


def float_matrix(alpha, mu, kap):
    n = len(alpha)
    x = [kap * a for a in alpha]
    rows = []
    for i in range(n):
        row = []
        for j in range(n):
            xi, xj = x[i], x[j]
            if xi <= xj:
                g = math.sin(xj) - xi * math.cos(xj) + math.sin(xi - xj)
            else:
                g = math.sin(xj) - xj + xi * (1 - math.cos(xj))
            row.append(g * mu[j])
        rows.append(row)
    return rows


def stable_float(alpha, mu, kap):
    """Real positive spectrum test via principal minors (n = 2, 3)."""
    m = float_matrix(alpha, mu, kap)
    n = len(alpha)
    e1 = sum(m[i][i] for i in range(n))
    e2 = sum(m[i][i] * m[j][j] - m[i][j] * m[j][i]
             for i in range(n) for j in range(i + 1, n))
    if n == 2:
        return e1 > 0 and e2 > 0 and e1 * e1 - 4 * e2 >= 0
    e3 = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
          - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
          + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
    b, c, d = -e1, e2, -e3
    disc = 18 * b * c * d - 4 * b ** 3 * d + b * b * c * c - 4 * c ** 3 \
        - 27 * d * d
    return e1 > 0 and e2 > 0 and e3 > 0 and disc >= 0


def critical_load(alpha, mu, kmax, step):
    kap = step
    while kap < kmax:
        if not stable_float(alpha, mu, kap):
            return kap
        kap += step
    return kmax


def main():
    e = Emitter()
    k0, k1, k2 = kappa(0), kappa(1), kappa(2)
    e.emit('kappa0', float(k0), fmt='.6f', note='smallest positive root of tan x = x')
    e.emit('kappa1', float(k1), fmt='.6f', note='second positive root of tan x = x')
    e.emit('kappa2', float(k2), fmt='.6f', note='third positive root of tan x = x')
    e.check('kappa_brackets',
            all((m + 1) * mp.pi < kappa(m) < (m + mp.mpf(3) / 2) * mp.pi
                for m in range(6)), 'k_m in ((m+1)pi,(m+3/2)pi)')
    width = 3 * mp.pi / 2 - k0
    e.emit('sandwich_width', float(width), fmt='.5f',
           note='3pi/2 - kappa0')
    e.check('width_below_219', width < mp.mpf('0.219'))
    ck = mp.cos(k0)
    e.emit('cos_kappa0', float(ck), fmt='.6f', note='cos kappa0 < 0')
    c0 = 2 - 2 * ck - k0 * mp.sin(k0)
    e.emit('c0_value', float(c0), fmt='.6f',
           note='2-2cos k0 - k0 sin k0')
    e.check('c0_closed_form',
            abs(c0 + (1 - ck) ** 2 / ck) < mp.mpf(10) ** -30)

    # Directed outward-rounded Table 1 endpoints from certified root enclosures
    mp.iv.dps = 40
    k0_iv = kappa_enclosure(0)
    pi_iv = mp.iv.pi
    rows = []
    for n in range(1, 9):
        km_iv = kappa_enclosure(n - 1)
        lo_iv = k0_iv + (n - 1) * pi_iv
        hi_iv = km_iv
        e.check(f'sandwich_n{n}',
                (n == 1 or lo_iv.b <= hi_iv.a)
                and hi_iv.b < (mp.iv.mpf(2 * n + 1) / 2 * pi_iv).a)
        lo_str = floor_dec(mp.mpf(lo_iv.a), 4)
        hi_str = ceil_dec(mp.mpf(hi_iv.b), 4)
        if n == 1:
            rows.append(f'1 & {lo_str} & {hi_str} & $0$ (exact) \\\\')
        else:
            w_iv = hi_iv - lo_iv
            w_str = ceil_dec(mp.mpf(w_iv.b), 4)
            rows.append(f'{n} & {lo_str} & {hi_str} & {w_str} \\\\')
    e.emit('n2_gap', float(kappa(1) - k0 - mp.pi), fmt='.3f',
           note='kappa1 - kappa0 - pi')

    # Exact width identity: w_n = (3pi/2 - kappa0) - arctan(1/kappa_{n-1}),
    # and the scaled residual of kappa_{n-1} = a_n - 1/a_n - (2/3)/a_n^3 + ...
    prev_w = mp.mpf(0)
    for n in range(1, 9):
        kn = kappa(n - 1)
        a_n = (n + mp.mpf(1) / 2) * mp.pi
        w_n = kn - k0 - (n - 1) * mp.pi
        e.check(f'width_identity_n{n}',
                abs(w_n - (width - mp.atan(1 / kn))) < mp.mpf(10) ** -30,
                'w_n = (3pi/2 - kappa0) - arctan(1/kappa_{n-1})')
        e.check(f'width_below_const_n{n}', w_n < width)
        e.check(f'width_increasing_n{n}', n == 1 or w_n > prev_w)
        prev_w = w_n
        if n in (4, 8):
            scaled = a_n ** 3 * (kn - a_n + 1 / a_n)
            e.emit(f'asym_scaled_n{n}', float(scaled), fmt='.3f',
                   note='a_n^3 (kappa_{n-1} - a_n + 1/a_n), tends to -2/3')
            e.check(f'asym_scaled_close_n{n}',
                    abs(scaled + mp.mpf(2) / 3) < mp.mpf('0.05'),
                    'scaled residual within 0.05 of -2/3')
    e.emit('table_rows', 8, note='rows in the sandwich table')
    e.emit_table('sandwich_rows', '\n'.join(rows))
    e.emit('sandwich_nmax', 8, note='largest n in the sandwich table')

    # Direct 40-digit corroboration that det Delta(x*) = 0 for n = 3
    def g_wit(a, b):
        if a <= b:
            return mp.sin(b) - a * mp.cos(b) + mp.sin(a - b)
        return mp.sin(b) - b + a * (1 - mp.cos(b))
    k0_wit = mp.findroot(lambda x: mp.tan(x) - x, 4.5)
    x_wit = [k0_wit + j * mp.pi for j in range(3)]
    D_wit = mp.matrix([[g_wit(a, b) for b in x_wit] for a in x_wit])
    e.check('extremal_det_zero_n3', abs(mp.det(D_wit)) < mp.mpf('1e-25'),
            '40-digit determinant-zero corroboration at x* for n = 3')

    rnd = random.Random(20201221)
    worst = mp.mpf(0)
    trials = 0
    for n in range(1, 7):
        for _ in range(5):
            gaps = [mp.mpf(rnd.uniform(0.3, 2.9)) for _ in range(n)]
            xs = [sum(gaps[:j + 1]) for j in range(n)]
            L, U, T = banded_matrices(gaps)
            R = L * delta_matrix(xs) * U - T
            worst = max(worst, max(abs(R[i, j]) for i in range(n)
                                   for j in range(n)))
            for k in range(1, n + 1):
                lhs = mp.det(delta_matrix(xs[:k]))
                pref = mp.fprod(gaps[j] * mp.sin(gaps[j]) for j in range(k))
                Tk = banded_matrices(gaps[:k])[2]
                assert abs(lhs - pref * mp.det(Tk)) < mp.mpf(10) ** -25
            trials += 1
    e.emit('factor_trials', trials, note='random banded-factorization tests')
    e.check('factorization_residual', worst < mp.mpf(10) ** -30,
            'L Delta U = T')

    rnd = random.Random(7)
    alpha = [mp.mpf('0.3'), mp.mpf('0.3'), mp.mpf('0.7'), mp.mpf(1)]
    mu = [mp.mpf('0.5'), mp.mpf('2'), mp.mpf('0.25'), mp.mpf(1)]
    kap = mp.mpf('3.7')
    red_alpha = [mp.mpf('0.3'), mp.mpf('0.7'), mp.mpf(1)]
    red_mu = [mu[0] + mu[1], mu[2], mp.mpf(1)]
    ev = sorted(mp.re(v) for v in mp.eig(
        mass_matrix(alpha, mu, kap), left=False, right=False))
    evr = sorted([mp.mpf(0)] + [mp.re(v) for v in mp.eig(
        mass_matrix(red_alpha, red_mu, kap), left=False, right=False)])
    gap = max(abs(a - b) for a, b in zip(ev, evr))
    e.check('boundary_reduction_spectrum', gap < mp.mpf(10) ** -25)

    for n in range(2, 6):
        mu = [mp.mpf(rnd.uniform(0.2, 3)) for _ in range(n - 1)] + [1]
        al = alpha_star(n)
        kap = k0 + (n - 1) * mp.pi
        M = mass_matrix(al, mu, kap)
        cp = mp.eig(M, left=False, right=False)
        e_n = mp.fprod(cp)
        e.check(f'det_zero_n{n}', abs(e_n) < mp.mpf(10) ** -20)
        e_nm1 = sum(mp.fprod(cp[:i] + cp[i + 1:]) for i in range(n))
        pred = (mp.fprod(mu[1:n - 1]) * mp.pi ** (n - 1) * ck
                if n >= 2 else 0)
        e.check(f'e_nminus1_n{n}', abs(mp.re(e_nm1) - pred) <
                mp.mpf(10) ** -15 * (1 + abs(pred)), 'e_{n-1} formula')
        e.check(f'e_nminus1_negative_n{n}', pred < 0)

    # Endpoint eigenvalues at kappa = kappa0 + 2*pi for n = 3 (Figure 2 check)
    al3 = alpha_star(3)
    top3 = k0 + 2 * mp.pi
    for tag, eps_v in [('e1', mp.mpf('0.1')), ('e3', mp.mpf('0.001'))]:
        mu3 = [eps_v ** -2, eps_v ** -1, mp.mpf(1)]
        evs = sorted(mp.re(v) for v in mp.eig(
            mass_matrix(al3, mu3, top3), left=False, right=False))
        e.check(f'endpoint_signs_{tag}',
                evs[0] < 0 and abs(evs[1]) < mp.mpf(10) ** -20 and evs[2] > 0,
                'zero is the middle eigenvalue at kappa0 + 2*pi')

    witness_rows = []
    eps_val = mp.mpf(10) ** -3
    e.emit('witness_eps', 3, note='epsilon = 10^-witness_eps')
    eta = mp.mpf('0.5')
    for n in range(2, 5):
        al = alpha_star(n)
        mu = [eps_val ** -(n - j) for j in range(1, n + 1)]
        top = k0 + (n - 1) * mp.pi - eta
        good = True
        grid = 120
        for g in range(1, grid + 1):
            kap = top * g / grid
            good &= positive_real_spectrum(mass_matrix(al, mu, kap),
                                           mp.mpf(10) ** -12)
        e.check(f'witness_n{n}', good, 'real positive spectrum on grid')
        witness_rows.append(f'{n} & {floor_dec(top, 4)} & {grid} \\\\')
    e.emit_table('witness_rows', '\n'.join(witness_rows))

    srng = random.Random(20261221)
    sample = {2: 300, 3: 300}
    for n, count in sample.items():
        best_a = 0.0
        best_k = 0.0
        done = 0
        while done < count:
            a = sorted(srng.uniform(0.02, 0.98) for _ in range(n - 1))
            if min(b - c for b, c in zip(a + [1.0], [0.0] + a)) < 1e-3:
                continue
            mu = [math.exp(srng.uniform(-3, 5)) for _ in range(n - 1)] + [1.0]
            al = a + [1.0]
            kc = critical_load(al, mu, float(k1 + (n - 1) * mp.pi), 0.02)
            best_a = max(best_a, al[0] * kc / float(k0))
            best_k = max(best_k, kc / float(k0 + (n - 1) * mp.pi))
            done += 1
        e.emit(f'sample_count_n{n}', count, note='random configurations')
        e.emit(f'sample_max_horizon_n{n}', best_a, fmt='.3f',
               note='max alpha1*kcrit/kappa0 over samples')
        e.emit(f'sample_max_ratio_n{n}', best_k, fmt='.3f',
               note='max kcrit/(kappa0+(n-1)pi) over samples')
        e.check(f'sample_bound_n{n}', best_a <= 1.01 and best_k <= 1.01,
                'sampled critical loads respect the proved bounds up to the'
                ' grid step')

    # n = 3 certificate constants and five-step staircase
    phi_mp = lambda y: -delta1(k0 + y) / (y * mp.sin(y))
    ystar = mp.findroot(lambda y: mp.sin(y) / y + ck, mp.mpf('2.55'))
    phi_star = phi_mp(ystar)
    e.emit('y_star', float(ystar), fmt='.5f', note='minimizer of Phi on (0,pi)')
    e.emit('phi_star', float(phi_star), fmt='.5f', note='Phi(y_*)')
    phi_cut = phi_mp(mp.mpf('10.61') - k0)
    e.emit('phi_cut', float(phi_cut), fmt='.5f', note='Phi(10.61-kappa0)')
    e.check('phi_gap', phi_cut < phi_star)

    stair_steps = [
        ('10.610', '10.700', '7.535', mp.mpf('10.610'), mp.mpf('10.700'), mp.mpf('7.535'), True),
        ('10.700', '10.739', '7.594', mp.mpf('10.700'), mp.mpf('10.739'), mp.mpf('7.594'), True),
        ('10.739', '10.760', '7.619', mp.mpf('10.739'), mp.mpf('10.760'), mp.mpf('7.619'), True),
        ('10.760', '10.770', '7.630', mp.mpf('10.760'), mp.mpf('10.770'), mp.mpf('7.630'), True),
        ('10.770', r'$\kz+2\pi$', r'$\kz+\pi$', mp.mpf('10.770'), k0 + 2 * mp.pi, k0 + mp.pi, False),
    ]
    stair_rows = []
    for idx, (va_s, vb_s, xc_s, va, vb, xc, has_phi) in enumerate(stair_steps, 1):
        rat = delta1(va) / (-delta1(xc))
        e.check(f'stair_ratio_{idx}', rat < mp.mpf('2.20'),
                'staircase ratio bound below 2.20')
        rat_up = ceil_dec(rat, 4)
        if has_phi:
            margin = phi_mp(xc - k0) - phi_mp(vb - k0)
            e.check(f'stair_phi_{idx}', margin > 0,
                    'staircase Phi separation margin positive')
            margin_lo = floor_dec(margin, 4)
        else:
            margin_lo = '---'
        stair_rows.append(
            f'{va_s} & {vb_s} & {xc_s} & {rat_up} & {margin_lo} \\\\'
        )
    e.emit_table('staircase_rows', '\n'.join(stair_rows))
    e.save()


if __name__ == '__main__':
    main()
