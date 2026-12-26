"""Hermetic exact and high-precision computations for
Mandel-Robins bounding error, exactness, and topology of real
palindromic and trimmed gcd polynomials (Problems 1, 2, 4, 8, and 10).
"""

# Standard Library
from decimal import Decimal
from decimal import getcontext
from fractions import Fraction
import math

try:
    from ouropen_emit import Emitter
except ModuleNotFoundError:

    class Emitter:
        """Minimal standalone fallback when ouropen_emit is not on sys.path."""

        def __init__(self):
            self.vals = {}
            self.checks = []

        def emit(self, key, value, *, fmt=None):
            if fmt is not None and isinstance(value, (int, float)):
                self.vals[key] = format(value, fmt)
            else:
                self.vals[key] = str(value)

        def emit_table(self, key, latex_rows):
            self.vals[key] = latex_rows

        def check(self, name, ok, detail=''):
            self.checks.append((name, bool(ok), detail))
            if not ok:
                raise AssertionError(f'Check failed: {name} ({detail})')

        def save(self):
            print(f'Emitted {len(self.vals)} values, '
                  f'{len(self.checks)} checks passed.')


# ---------------------------------------------------------------------------
# Exact rational polynomial helpers (ascending degree: coeffs[i] = coeff of u^i)
# ---------------------------------------------------------------------------


def poly_trim(p):
    q = list(p)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def poly_add(a, b):
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] += b[i]
    return poly_trim(out)


def poly_sub(a, b):
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] -= b[i]
    return poly_trim(out)


def poly_scale(a, c):
    return poly_trim([x * c for x in a])


def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y != 0:
                out[i + j] += x * y
    return poly_trim(out)


def poly_eval(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    db = len(b) - 1
    lb = b[-1]
    if lb == 0:
        raise ZeroDivisionError('division by zero polynomial')
    rem = list(a)
    if len(rem) - 1 < db:
        return [Fraction(0)], rem
    quot = [Fraction(0)] * (len(rem) - db)
    for k in range(len(rem) - 1, db - 1, -1):
        c = rem[k] / lb
        quot[k - db] = c
        if c != 0:
            for j in range(db + 1):
                rem[k - db + j] -= c * b[j]
    return poly_trim(quot), poly_trim(rem)


def poly_gcd(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod(a, b)
        a, b = b, r
    if a[-1] != 0:
        a = poly_scale(a, Fraction(1) / a[-1])
    return a


def int_poly_trim(p):
    q = list(p)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def int_poly_primitive(p):
    """Divide integer polynomial by positive content (preserving sign)."""
    p = int_poly_trim(p)
    g = 0
    for c in p:
        g = math.gcd(g, abs(c))
    if g > 1:
        return [c // g for c in p]
    return p


def frac_to_int_poly(p):
    """Clear positive common denominator of a Q[u] polynomial."""
    p = poly_trim(p)
    lcm_d = 1
    for c in p:
        lcm_d = lcm_d // math.gcd(lcm_d, c.denominator) * c.denominator
    return int_poly_primitive([int(c * lcm_d) for c in p])


def int_poly_deriv(p):
    if len(p) <= 1:
        return [0]
    return int_poly_trim([p[i] * i for i in range(1, len(p))])


def int_poly_prem_pos(a, b):
    """Sign-preserving pseudo-remainder: multiplies a by positive factors
    (b[-1]^2 or |b[-1]|) so signs of evaluations match exact rational remainder.
    """
    a = int_poly_trim(a)
    b = int_poly_trim(b)
    da = len(a) - 1
    db = len(b) - 1
    if da < db:
        return a
    rem = list(a)
    lb = b[-1]
    abs_lb = abs(lb)
    sgn_lb = 1 if lb > 0 else -1
    for k in range(da, db - 1, -1):
        c = rem[k]
        if c == 0:
            continue
        # Multiply rem by abs_lb > 0, subtract (c * sgn_lb) * x^(k-db) * b
        rem = [x * abs_lb for x in rem]
        fac = c * sgn_lb
        for j in range(db + 1):
            rem[k - db + j] -= fac * b[j]
    return int_poly_primitive(rem)


def int_poly_gcd(a, b):
    a = int_poly_primitive(a)
    b = int_poly_primitive(b)
    while not (len(b) == 1 and b[0] == 0):
        r = int_poly_prem_pos(a, b)
        a, b = b, r
    if a[-1] < 0:
        a = [-c for c in a]
    return int_poly_primitive(a)


def int_poly_eval_frac(p, x):
    """Evaluate integer polynomial at rational x, returning sign (-1, 0, +1)."""
    num = x.numerator
    den = x.denominator
    d = len(p) - 1
    # Evaluate p(num/den) * den^d (since den > 0, preserves sign)
    acc = 0
    den_pow = 1
    for i in range(d, -1, -1):
        acc = acc * num + p[i] * den_pow
        den_pow *= den
    if acc > 0:
        return 1
    if acc < 0:
        return -1
    return 0


def int_poly_exact_div(a, b):
    """Exact integer polynomial division assuming b divides a in Q[u]."""
    qa, _ = poly_divmod([Fraction(c) for c in a], [Fraction(c) for c in b])
    return frac_to_int_poly(qa)


def sturm_chain_int(p_int):
    """Squarefree primitive integer Sturm chain."""
    p0 = int_poly_primitive(p_int)
    dp = int_poly_deriv(p0)
    g = int_poly_gcd(p0, dp)
    if len(g) > 1:
        p0 = int_poly_exact_div(p0, g)
    chain = [p0, int_poly_primitive(int_poly_deriv(p0))]
    while len(chain[-1]) > 1:
        r = int_poly_prem_pos(chain[-2], chain[-1])
        if len(r) == 1 and r[0] == 0:
            break
        chain.append([-c for c in r])
    return chain


def sign_changes(vals):
    nz = [v for v in vals if v != 0]
    return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)


def count_distinct_roots_in_interval_int(p_int, a, b):
    """Exact count of distinct real roots of integer poly p_int in [a, b]."""
    chain = sturm_chain_int(p_int)
    p0 = chain[0]
    va = sign_changes([int_poly_eval_frac(f, a) for f in chain])
    vb = sign_changes([int_poly_eval_frac(f, b) for f in chain])
    cnt = va - vb
    if int_poly_eval_frac(p0, a) == 0:
        cnt += 1
    return cnt


def chebyshev_T(k):
    """Chebyshev polynomial T_k(u) over Q[u]."""
    if k == 0:
        return [Fraction(1)]
    if k == 1:
        return [Fraction(0), Fraction(1)]
    t_prev = [Fraction(1)]
    t_curr = [Fraction(0), Fraction(1)]
    for _ in range(2, k + 1):
        # T_{k} = 2 u T_{k-1} - T_{k-2}
        two_u_curr = [Fraction(0)] + [Fraction(2) * c for c in t_curr]
        t_next = poly_sub(two_u_curr, t_prev)
        t_prev, t_curr = t_curr, t_next
    return t_curr


def cosine_reduced_D_and_Q(n, p_coeffs):
    """Given n >= 2 and palindromic p(x) = sum_{j=1}^{n-1} p_j x^j in T(n),
    return (D_n(u), Q(u)) in Q[u] such that
      f_alpha(x) = x^m (alpha D_n((x + x^{-1})/2) + Q((x + x^{-1})/2)),
    where f_alpha = p_alpha (even n) or p_alpha/(x + 1) (odd n).
    """
    m = n // 2
    if n % 2 == 0:
        D = poly_scale(chebyshev_T(m), Fraction(2))
        Q = [Fraction(0)]
        # p(x) = p_m x^m + sum_{s=1}^{m-1} p_{m-s} (x^{m+s} + x^{m-s})
        Q = poly_add(Q, [Fraction(p_coeffs[m])])
        for s in range(1, m):
            term = poly_scale(chebyshev_T(s), Fraction(2 * p_coeffs[m - s]))
            Q = poly_add(Q, term)
        return D, Q
    # Odd n = 2m + 1: divide x^n + 1 and p(x) by (x + 1) exactly.
    xn_plus_1 = [Fraction(1)] + [Fraction(0)] * (n - 1) + [Fraction(1)]
    g_n, rem1 = poly_divmod(xn_plus_1, [Fraction(1), Fraction(1)])
    assert rem1 == [Fraction(0)]
    p_full = [Fraction(0)] + [Fraction(c) for c in p_coeffs[1:n]] + [Fraction(0)]
    q_x, rem2 = poly_divmod(p_full, [Fraction(1), Fraction(1)])
    assert rem2 == [Fraction(0)]

    def sym_to_u(poly_x):
        res = [Fraction(poly_x[m] if m < len(poly_x) else 0)]
        for s in range(1, m + 1):
            c = poly_x[m - s] if (m - s) < len(poly_x) else Fraction(0)
            if c != 0:
                res = poly_add(res, poly_scale(chebyshev_T(s), Fraction(2) * c))
        return res

    return sym_to_u(g_n), sym_to_u(q_x)


def pencil_poly_u(D, Q, alpha):
    return poly_add(poly_scale(D, alpha), Q)


def is_circle_rooted_exact(D, Q, alpha, m):
    """Exact check whether P_alpha(u) = alpha D(u) + Q(u) has m real roots in [-1, 1]
    (counted with multiplicity) using primitive integer Sturm chains.
    """
    P_int = frac_to_int_poly(pencil_poly_u(D, Q, alpha))
    g = int_poly_gcd(P_int, int_poly_deriv(P_int))
    if len(g) == 1:
        return count_distinct_roots_in_interval_int(
            P_int, Fraction(-1), Fraction(1)) == m
    total = 0
    cur = P_int
    while len(cur) > 1:
        gg = int_poly_gcd(cur, int_poly_deriv(cur))
        sf = int_poly_exact_div(cur, gg) if len(gg) > 1 else cur
        total += count_distinct_roots_in_interval_int(
            sf, Fraction(-1), Fraction(1))
        cur = gg
    return total == m


# ---------------------------------------------------------------------------
# Part I: BE(n) closed form, asymptotics, and Problem 10 integer witnesses
# ---------------------------------------------------------------------------


def be_closed(n):
    if n == 2:
        return 0.0
    a = math.pi / n
    return (1.0 + math.cos(2.0 * a)) / (math.cos(a) - math.cos(2.0 * a))


def be_trig_alt(n):
    a = math.pi / n
    return (math.cos(a) ** 2) / (math.sin(1.5 * a) * math.sin(0.5 * a))


def compute_part_i(em):
    # Closed form equivalence and strict monotonicity for n = 2..100
    prev = -1.0
    for n in range(2, 101):
        val = be_closed(n)
        if n >= 3:
            alt = be_trig_alt(n)
            em.check(f'be_alt_eq_{n}',
                     abs(val - alt) <= 1e-12 * max(1.0, abs(val)))
        em.check(f'be_monotone_{n}', val > prev)
        prev = val

    em.emit('be_two', int(round(be_closed(2))))
    em.emit('be_three_dec', be_closed(3), fmt='.1f')
    em.emit('be_four_dec', be_closed(4), fmt='.6f')
    em.emit('be_five_dec', be_closed(5), fmt='.6f')
    em.emit('be_six_dec', be_closed(6), fmt='.6f')
    em.emit('be_ten_dec', be_closed(10), fmt='.6f')
    em.emit('be_twenty_dec', be_closed(20), fmt='.6f')
    em.emit('be_hundred_dec', be_closed(100), fmt='.4f')
    asym_coeff = 4.0 / (3.0 * math.pi * math.pi)
    em.emit('be_asym_coeff', asym_coeff, fmt='.6f')
    asym_100 = asym_coeff * 10000.0 - 7.0 / 9.0
    em.emit('be_asym_100', asym_100, fmt='.4f')
    em.emit('be_asym_err_100', abs(be_closed(100) - asym_100), fmt='.6f')
    em.check('be_four_exact', abs(be_closed(4) - math.sqrt(2.0)) < 1e-12)
    em.check('be_five_exact',
             abs(be_closed(5) - (3.0 + math.sqrt(5.0)) / 2.0) < 1e-12)
    em.check('be_six_exact',
             abs(be_closed(6) - 1.5 * (math.sqrt(3.0) + 1.0)) < 1e-12)

    # Problem 10 explicit integer witnesses for n = 2..8
    # Represented by full coefficient array [0, p_1, ..., p_{n-1}, 0].
    witnesses = [
        (2, [0, 1, 0], [Fraction(-2), Fraction(2)], []),
        (3, [0, 1, 1, 0], [Fraction(-2), Fraction(2)], []),
        (4, [0, -20, 29, -20, 0],
         [Fraction(-50), Fraction(11, 2), Fraction(20)],
         [Fraction(29, 4)]),
        (5, [0, -20, 13, 13, -20, 0],
         [Fraction(-50), Fraction(7), Fraction(25)],
         [Fraction(46, 5)]),
        (6, [0, -1996, 3468, -3998, 3468, -1996, 0],
         [Fraction(-20000), Fraction(533), Fraction(850), Fraction(2500)],
         [Fraction(577), Fraction(1157)]),
        (7, [0, -200, 250, -111, -111, 250, -200, 0],
         [Fraction(-2000), Fraction(62), Fraction(90), Fraction(250)],
         [Fraction(66), Fraction(119)]),
        (8, [0, -199, 370, -483, 523, -483, 370, -199, 0],
         [Fraction(-5000), Fraction(253, 5), Fraction(313, 5),
          Fraction(127), Fraction(405)],
         [Fraction(54), Fraction(77), Fraction(186)]),
    ]
    for n, coeffs, alpha_ins, alpha_outs in witnesses:
        m = n // 2
        D, Q = cosine_reduced_D_and_Q(n, coeffs)
        assert len(alpha_ins) == m + 1
        assert len(alpha_outs) == m - 1
        # Verify alternating order: alpha_in[0] < 0 < alpha_in[1] < alpha_out[0] < ... < alpha_in[m]
        seq = [alpha_ins[0], Fraction(0)]
        for i in range(m - 1):
            seq.append(alpha_ins[i + 1])
            seq.append(alpha_outs[i])
        seq.append(alpha_ins[m])
        em.check(f'p10_order_n{n}',
                 all(seq[i] < seq[i + 1] for i in range(len(seq) - 1)))
        for idx, a_in in enumerate(alpha_ins):
            em.check(f'p10_in_n{n}_{idx}',
                     is_circle_rooted_exact(D, Q, a_in, m))
        for idx, a_out in enumerate(alpha_outs):
            em.check(f'p10_out_n{n}_{idx}',
                     not is_circle_rooted_exact(D, Q, a_out, m))

    em.emit('p10_int_witness_count', len(witnesses))
    em.emit('p10_int_witness_max_n', max(w[0] for w in witnesses))


# ---------------------------------------------------------------------------
# Part II: Topology classification (Ind(P_t)) and rational witnesses
# ---------------------------------------------------------------------------


def ind_path_type(t):
    """Return ('empty', -1), ('pt', None), or ('sphere', d) for Ind(P_t)."""
    if t <= 0:
        return ('empty', -1)
    if t % 3 == 1:
        return ('pt', None)
    return ('sphere', (t + 1) // 3 - 1)


def join_type(t1, t2):
    k1, d1 = t1
    k2, d2 = t2
    if k1 == 'empty':
        return t2
    if k2 == 'empty':
        return t1
    if k1 == 'pt' or k2 == 'pt':
        return ('pt', None)
    return ('sphere', d1 + d2 + 1)


def per_cone_type(n, j):
    m = n // 2
    if j == 0 or (n % 2 == 0 and j == m):
        return ('pt', None)
    if n % 2 == 1 and j == m:
        return ind_path_type(m - 1)
    k = m - j
    L = (k - 1) if (n % 2 == 0) else (k - 2)
    xa = join_type(ind_path_type(max(0, L)), ind_path_type(j + 1))
    xb = join_type(ind_path_type(L + 2), ind_path_type(j - 1))
    if xa[0] == 'pt' and xb[0] == 'pt':
        return ('pt', None)
    if xa[0] == 'pt':
        return xb
    if xb[0] == 'pt':
        return xa
    # Both spheres: must have equal dimension d = (j - 1 + L)/3.
    assert xa[1] == xb[1]
    d = xa[1]
    if d == 0:
        return ('three_pts', 0)
    return ('wedge', d)


def compute_part_ii(em):
    sweep_ns = list(range(2, 55))
    global_disconn = []
    for n in sweep_ns:
        N = (n // 2 + 1) if (n % 2 == 0) else ((n - 1) // 2)
        ht = ind_path_type(N)
        if ht == ('sphere', 0):
            global_disconn.append(n)
    em.check('p1_global_disconn_exact', global_disconn == [2, 4, 5, 7])
    em.emit('p1_global_disconn_count', len(global_disconn))

    bad_pairs = []
    empty_pairs = []
    three_comp_pairs = []
    two_comp_pairs = []
    first_wedge = None
    for n in sweep_ns:
        m = n // 2
        for j in range(m + 1):
            ht = per_cone_type(n, j)
            if ht[0] == 'empty':
                bad_pairs.append((n, j))
                empty_pairs.append((n, j))
            elif ht[0] == 'three_pts':
                bad_pairs.append((n, j))
                three_comp_pairs.append((n, j))
            elif ht == ('sphere', 0):
                bad_pairs.append((n, j))
                two_comp_pairs.append((n, j))
            elif ht[0] == 'wedge' and first_wedge is None:
                first_wedge = (n, j, ht[1])

    expected_bad = [
        (3, 1), (4, 1), (5, 1), (6, 1), (6, 2),
        (7, 1), (7, 2), (7, 3), (9, 1), (9, 2), (9, 4),
    ]
    em.check('p1_bad_pairs_exact', bad_pairs == expected_bad)
    em.check('p1_empty_pair', empty_pairs == [(3, 1)])
    em.check('p1_three_comp_pairs', three_comp_pairs == [(4, 1), (7, 1)])
    em.check('p1_two_comp_count', len(two_comp_pairs) == 8)
    em.check('p1_first_wedge', first_wedge == (10, 1, 1))
    em.emit('p1_bad_pair_count', len(bad_pairs))
    em.emit('p1_two_comp_count', len(two_comp_pairs))
    em.emit('p1_sweep_max_n', max(sweep_ns))

    # n = 8 non-interlace-rational exact integer witness:
    # p(x) = -(x^7 + x) + 3(x^5 + x^3) + 5 x^4
    il_poly8 = 2.5 + 2.0 * math.sqrt(2.0)
    em.emit('il_poly8_dec', il_poly8, fmt='.6f')
    # Verify I_r(poly8) for r = 0..4 and H_1 functional = 0
    vals_I = []
    for r in range(5):
        val = (1.0 * math.cos(2.0 * math.pi * r * 1 / 8.0)
               - 3.0 * math.cos(2.0 * math.pi * r * 3 / 8.0)
               - 2.5 * math.cos(2.0 * math.pi * r * 4 / 8.0))
        vals_I.append(val)
    em.check('poly8_I1_max',
             abs(vals_I[1] - il_poly8) < 1e-12
             and all(vals_I[r] < vals_I[1] - 1.0 for r in [0, 2, 3, 4]))
    h1_val = (-1.0 * 6.0 * math.sin(math.pi / 4.0)
              + 3.0 * 2.0 * math.sin(3.0 * math.pi / 4.0))
    em.check('poly8_H1_zero', abs(h1_val) < 1e-12)


# ---------------------------------------------------------------------------
# Part III: Trimmed GCD polynomials, exact bounds, c_4, and 2p / 2^m checks
# ---------------------------------------------------------------------------


def dec_pi():
    """Compute pi to ~50 decimal digits via Machin's formula."""
    getcontext().prec = 60

    def atan_rec(inv_x):
        inv_x2 = inv_x * inv_x
        term = Decimal(1) / Decimal(inv_x)
        total = term
        k = 1
        while True:
            term = -term / Decimal(inv_x2)
            add = term / Decimal(2 * k + 1)
            if abs(add) < Decimal('1e-55'):
                break
            total += add
            k += 1
        return total

    return Decimal(4) * (Decimal(4) * atan_rec(5) - atan_rec(239))


def dec_sin_cos(x):
    """High-precision sin(x), cos(x) for |x| <= 2*pi."""
    x2 = x * x
    s = x
    c = Decimal(1)
    term_s = x
    term_c = Decimal(1)
    k = 1
    while True:
        term_c = -term_c * x2 / Decimal((2 * k - 1) * (2 * k))
        term_s = -term_s * x2 / Decimal((2 * k) * (2 * k + 1))
        c += term_c
        s += term_s
        if abs(term_c) < Decimal('1e-52') and abs(term_s) < Decimal('1e-52'):
            break
        k += 1
    return s, c


def dec_tan(x):
    s, c = dec_sin_cos(x)
    return s / c


def dec_cot(x):
    s, c = dec_sin_cos(x)
    return c / s


def jordan_totient(k, n):
    res = n ** k
    tmp = n
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            while tmp % d == 0:
                tmp //= d
            res = res // (d ** k) * (d ** k - 1)
        d += 1
    if tmp > 1:
        res = res // (tmp ** k) * (tmp ** k - 1)
    return res


def proper_divisors(n):
    divs = [1]
    for d in range(2, n):
        if n % d == 0:
            divs.append(d)
    return divs


def cot_sum_H(n, k, theta):
    total = 0.0
    for d in proper_divisors(n):
        total += jordan_totient(k, d) / math.tan(0.5 * d * theta)
    return total


def max_delta_sector_float(n, k, r):
    """Maximize (1/2) * tan(u) * H_n^(k)((2*pi*r + 2*u)/n) on (-pi/2, pi/2)
    for coprime r using dense grid + golden-section refinement.
    """
    # Coarse grid on (-1.55, 1.55) to locate the positive-value hump
    best_u = 0.0
    best_v = 0.0
    steps = 400
    lo_scan, hi_scan = -1.52, 1.52
    for i in range(steps + 1):
        u = lo_scan + (hi_scan - lo_scan) * i / steps
        th = (2.0 * math.pi * r + 2.0 * u) / n
        val = 0.5 * math.tan(u) * cot_sum_H(n, k, th)
        if val > best_v:
            best_v = val
            best_u = u
    # Refine around best_u with golden-section search
    h = (hi_scan - lo_scan) / steps
    a = max(-1.56, best_u - 2.0 * h)
    b = min(1.56, best_u + 2.0 * h)
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    c = b - gr * (b - a)
    d = a + gr * (b - a)
    fc = 0.5 * math.tan(c) * cot_sum_H(n, k, (2.0 * math.pi * r + 2.0 * c) / n)
    fd = 0.5 * math.tan(d) * cot_sum_H(n, k, (2.0 * math.pi * r + 2.0 * d) / n)
    for _ in range(70):
        if fc < fd:
            a = c
            c = d
            fc = fd
            d = a + gr * (b - a)
            fd = 0.5 * math.tan(d) * cot_sum_H(
                n, k, (2.0 * math.pi * r + 2.0 * d) / n)
        else:
            b = d
            d = c
            fd = fc
            c = b - gr * (b - a)
            fc = 0.5 * math.tan(c) * cot_sum_H(
                n, k, (2.0 * math.pi * r + 2.0 * c) / n)
    u_opt = 0.5 * (a + b)
    v_opt = 0.5 * math.tan(u_opt) * cot_sum_H(
        n, k, (2.0 * math.pi * r + 2.0 * u_opt) / n)
    return v_opt, u_opt


def exact_cert_tgcd_be_gt(n, k, beta_frac):
    """Certify be(tgcd_n^(k)) > beta_frac in exact rational arithmetic for even n = 2m
    by exhibiting m + 1 rational nodes 1 = tau_0 > tau_1 > ... > tau_m = -1 where
    (-1)^j P_{a0}(tau_j) > 0 and (-1)^j D_n(tau_j) > 0, with a0 = il / (1 + beta_frac).
    """
    m = n // 2
    il_num = Fraction(n ** k - jordan_totient(k, n), 2)
    a0 = il_num / (Fraction(1) + beta_frac)
    p_coeffs = [0] + [math.gcd(n, j) ** k for j in range(1, n)] + [0]
    D, Q = cosine_reduced_D_and_Q(n, p_coeffs)
    P_a0 = pencil_poly_u(D, Q, a0)

    # Build rational nodes tau_j strictly inside each sector J_j (between roots of D_n)
    # where (-1)^j P_{a0}(tau_j) > 0 and (-1)^j D_n(tau_j) > 0.
    nodes = [Fraction(1)]
    for r in range(1, m):
        if math.gcd(r, n) > 1:
            th = 2.0 * math.pi * r / n
        else:
            _, u_opt = max_delta_sector_float(n, k, r)
            th = (2.0 * math.pi * r + 2.0 * u_opt) / n
        u_val = math.cos(th)
        tau = Fraction(int(round(u_val * 1000000)), 1000000)
        nodes.append(tau)
    nodes.append(Fraction(-1))

    # Verify strict decreasing order and exact rational sign alternation
    for i in range(m):
        if not (nodes[i] > nodes[i + 1]):
            return False
    for j in range(m + 1):
        sign = 1 if (j % 2 == 0) else -1
        if sign * poly_eval(D, nodes[j]) <= 0:
            return False
        if sign * poly_eval(P_a0, nodes[j]) <= 0:
            return False
    return True


def exact_cert_tgcd_be_le(n, k, beta_frac):
    """Certify be(tgcd_n^(k)) <= beta_frac by exact Sturm count at a1 = il / (1 + beta_frac):
    if P_{a1}(u) has fewer than m roots in [-1, 1], then p_{a1} is not circle-rooted,
    so cn > a1 and be = il/cn - 1 < beta_frac.
    """
    m = n // 2
    il_num = Fraction(n ** k - jordan_totient(k, n), 2)
    a1 = il_num / (Fraction(1) + beta_frac)
    p_coeffs = [0] + [math.gcd(n, j) ** k for j in range(1, n)] + [0]
    D, Q = cosine_reduced_D_and_Q(n, p_coeffs)
    return not is_circle_rooted_exact(D, Q, a1, m)


def compute_part_iii(em):
    # High-precision delta_4 and c_4 via 60-digit Decimal golden-section search
    PI = dec_pi()

    def f_delta4(u):
        g3 = (Decimal(8) / (Decimal(3) * PI + u)
              - dec_cot((PI - u) / Decimal(4))
              - dec_tan(u / Decimal(2)))
        return Decimal('0.5') * dec_tan(u) * g3

    # Unique maximum lies in (-0.154, 0)
    a = Decimal('-0.154')
    b = Decimal('0')
    gr = (Decimal(5).sqrt() - Decimal(1)) / Decimal(2)
    c = b - gr * (b - a)
    d = a + gr * (b - a)
    fc = f_delta4(c)
    fd = f_delta4(d)
    for _ in range(180):
        if fc < fd:
            a = c
            c = d
            fc = fd
            d = a + gr * (b - a)
            fd = f_delta4(d)
        else:
            b = d
            d = c
            fd = fc
            c = b - gr * (b - a)
            fc = f_delta4(c)
    u_star = (a + b) / Decimal(2)
    delta4 = f_delta4(u_star)
    c4 = delta4 / (Decimal(1) - delta4)

    em.check('delta4_matches_8dp',
             abs(delta4 - Decimal('0.00264356')) <= Decimal('5e-9'))
    em.check('c4_matches_8dp',
             abs(c4 - Decimal('0.00265056')) <= Decimal('5e-9'))
    em.check('delta4_lt_0031', delta4 < Decimal('0.0031'))

    em.emit('delta4_val', round(float(delta4), 8), fmt='.8f')
    em.emit('c4_val', round(float(c4), 8), fmt='.8f')
    em.emit('u_star_delta4', round(float(u_star), 6), fmt='.6f')

    # Exact rational sign-alternation certificates for tgcd_{4p}
    small_primes = [3, 5, 7, 11, 13]
    all_primes_31 = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    be_4p_table = {}
    for p in all_primes_31:
        n = 4 * p
        il_val = p + 1
        min_d = min(
            max_delta_sector_float(n, 1, r)[0]
            for r in range(1, 2 * p) if math.gcd(r, n) == 1
        )
        be_est = min_d / (il_val - min_d)
        be_4p_table[p] = be_est
        # Exact rational IVT certificate for > 0.0017 on all primes 3..31
        em.check(f'tgcd_4p_gt_0017_p{p}',
                 exact_cert_tgcd_be_gt(n, 1, Fraction(17, 10000)))
        if p in [3, 5, 7, 11, 13, 29, 31]:
            em.check(f'tgcd_4p_gt_00184_p{p}',
                     exact_cert_tgcd_be_gt(n, 1, Fraction(184, 100000)))

    # Exact Sturm certificates that 0.00184 fails at p = 17, 19, and 23
    for p_fail in [17, 19, 23]:
        em.check(f'tgcd_4p_le_00184_p{p_fail}',
                 exact_cert_tgcd_be_le(4 * p_fail, 1, Fraction(184, 100000)))

    em.emit('be_tgcd_12', be_4p_table[3], fmt='.7f')
    em.emit('be_tgcd_20', be_4p_table[5], fmt='.7f')
    em.emit('be_tgcd_28', be_4p_table[7], fmt='.7f')
    em.emit('be_tgcd_44', be_4p_table[11], fmt='.7f')
    em.emit('be_tgcd_52', be_4p_table[13], fmt='.7f')
    em.emit('be_tgcd_68', be_4p_table[17], fmt='.7f')
    em.emit('be_tgcd_76', be_4p_table[19], fmt='.7f')
    em.emit('be_tgcd_92', be_4p_table[23], fmt='.7f')
    em.emit('be_tgcd_116', be_4p_table[29], fmt='.7f')
    em.emit('be_tgcd_124', be_4p_table[31], fmt='.7f')

    # Theorem III.3 check along n = 2^m for k = 2, 3, 4 and m = 2..6
    t3_checks = 0
    for k in [2, 3, 4]:
        lb = 0.015 * (4.0 ** (-k))
        for m in [2, 3, 4, 5, 6]:
            n = 2 ** m
            il_val = (n ** k - jordan_totient(k, n)) / 2.0
            min_d = min(
                max_delta_sector_float(n, k, r)[0]
                for r in range(1, n // 2) if r % 2 == 1
            )
            be_val = min_d / (il_val - min_d)
            em.check(f'tgcd_pow2_k{k}_m{m}', be_val > lb)
            t3_checks += 1
    em.emit('thm_iii3_grid_count', t3_checks)

    # Numerical comparison along n = 2p with the limit 2*pi^2/9 of Theorem III.4:
    # nine primes, one sector each, a tolerance at p = 101. It proves nothing.
    target_2p = 2.0 * math.pi * math.pi / 9.0
    em.emit('asym_2p_const', target_2p, fmt='.6f')
    p_list_2p = [5, 7, 11, 13, 17, 19, 23, 53, 101]
    ratios_2p = {}
    for p in p_list_2p:
        n = 2 * p
        il_val = (p + 1) / 2.0
        r_p = (2 * p + 1) // 3 if (p % 3 == 1) else (2 * p - 1) // 3
        d_rp, _ = max_delta_sector_float(n, 1, r_p)
        be_2p = d_rp / (il_val - d_rp)
        ratios_2p[p] = (p ** 4) * be_2p
    em.check('asym_2p_converges_p101',
             abs(ratios_2p[101] - target_2p) < 0.02)
    em.emit('p4_be_2p_p23', ratios_2p[23], fmt='.4f')
    em.emit('p4_be_2p_p53', ratios_2p[53], fmt='.4f')
    em.emit('p4_be_2p_p101', ratios_2p[101], fmt='.4f')


# ---------------------------------------------------------------------------
# Part III (n = 4p): exact replay of the Lean sector-clearing constants and
# of the sector-3 certificates of PartIII/SmallPrimes.lean
# ---------------------------------------------------------------------------

# Six-digit rational enclosure of pi (Mathlib's Real.pi_gt_d6 / pi_lt_d6).
PI_LO = Fraction(3141592, 1000000)
PI_HI = Fraction(3141593, 1000000)


def cos_lo(x):
    """Degree-10 alternating Taylor lower bound for cos (TrigToolkit.cosLo)."""
    out = Fraction(0)
    term = Fraction(1)
    for j in range(6):
        out += term
        term = -term * x * x / ((2 * j + 1) * (2 * j + 2))
    return out


def cos_hi(x):
    """cosLo plus the degree-12 term (TrigToolkit.cosHi)."""
    return cos_lo(x) + x ** 12 / math.factorial(12)


def sin_lo(x):
    """Degree-11 alternating Taylor lower bound for sin (TrigToolkit.sinLo)."""
    out = Fraction(0)
    term = Fraction(x)
    for j in range(6):
        out += term
        term = -term * x * x / ((2 * j + 2) * (2 * j + 3))
    return out


def sin_hi(x):
    """sinLo plus the degree-13 term (TrigToolkit.sinHi)."""
    return sin_lo(x) + x ** 13 / math.factorial(13)


def frac_dec(x):
    """Exact decimal string of a Fraction with a terminating expansion."""
    digits = next(d for d in range(41) if (x * 10 ** d).denominator == 1)
    if digits == 0:
        return str(x.numerator)
    scaled = (x * 10 ** digits).numerator
    sign = '-' if scaled < 0 else ''
    mag = str(abs(scaled)).rjust(digits + 1, '0')
    return f'{sign}{mag[:-digits]}.{mag[-digits:]}'


def floor_dec(x, places):
    """Decimal string of x rounded down to `places` decimals."""
    scaled = math.floor(x * 10 ** places)
    sign = '-' if scaled < 0 else ''
    mag = str(abs(scaled)).rjust(places + 1, '0')
    return f'{sign}{mag[:-places]}.{mag[-places:]}'


def qf(text):
    """Exact Fraction from a decimal or ratio literal."""
    return Fraction(text)


# Sector r = 3 certificates, copied from PartIII/SmallPrimes.lean.  Keys:
# t (evaluation point u = -t), c (target), a0..a3 (rational abscissae),
# Lt <= tan t, T2 >= tan(t/2), L0 <= cot a0, U1..U3 >= cot a1..a3.
SECTOR3_CERTS = {
    5: dict(t='1/10', c='184/100000', a0='1013/1250', a1='2331/5000',
            a2='2331/2500', a3=None, Lt='1003/10000', T2='501/10000',
            L0='1189/1250', U1='9937/5000', U2='7421/10000', U3='0'),
    7: dict(t='1/10', c='184/100000', a0='1013/1250', a1='333/1000',
            a2='333/500', a3='13321/10000', Lt='1003/10000', T2='501/10000',
            L0='1189/1250', U1='1807/625', U2='12727/10000', U3='1217/5000'),
    11: dict(t='3/50', c='184/100000', a0='2001/2500', a1='133/625',
             a2='266/625', a3='8513/10000', Lt='3/50', T2='301/10000',
             L0='1213/1250', U1='46281/10000', U2='22061/10000',
             U3='4381/5000'),
    13: dict(t='31/500', c='184/100000', a0='8009/10000', a1='3601/20000',
             a2='3601/10000', a3='72021/100000', Lt='6207/100000',
             T2='3101/100000', L0='48473/50000', U1='549387/100000',
             U2='265593/100000', U3='7123/6250'),
    17: dict(t='3/50', c='17/10000', a0='2001/2500', a1='1377/10000',
             a2='1377/5000', a3='1377/2500', Lt='3/50', T2='301/10000',
             L0='1213/1250', U1='72163/10000', U2='35389/10000',
             U3='8141/5000'),
    19: dict(t='3/50', c='17/10000', a0='2001/2500', a1='77/625',
             a2='154/625', a3='308/625', Lt='3/50', T2='301/10000',
             L0='1213/1250', U1='40379/5000', U2='497/125',
             U3='18623/10000'),
    23: dict(t='3/50', c='17/10000', a0='2001/2500', a1='1017/10000',
             a2='407/2000', a3='4071/10000', Lt='3/50', T2='301/10000',
             L0='1213/1250', U1='9799/1000', U2='2423/500', U3='2899/1250'),
    29: dict(t='3/50', c='17/10000', a0='2001/2500', a1='807/10000',
             a2='807/5000', a3='3229/10000', Lt='3/50', T2='301/10000',
             L0='1213/1250', U1='123647/10000', U2='61419/10000',
             U3='14943/5000'),
    31: dict(t='3/50', c='17/10000', a0='2001/2500', a1='151/2000',
             a2='151/1000', a3='151/500', Lt='3/50', T2='301/10000',
             L0='1213/1250', U1='132199/10000', U2='32861/5000',
             U3='321/100'),
}


def check_sector3_cert(em, p, cert):
    """Replay every hypothesis of the Lean r = 3 certificate at prime p.

    Returns the exact lower bound B_p of -H_{4p}((3 pi - t)/(2p)).
    """
    v = {k: (qf(s) if s is not None else None) for k, s in cert.items()}
    t, a0 = v['t'], v['a0']
    third = (3 * PI_LO - t)
    em.check(f's3_p{p}_t', 0 < t < Fraction(1, 2))
    em.check(f's3_p{p}_a0', (PI_HI + t) / 4 <= a0 < PI_LO / 2)
    em.check(f's3_p{p}_a1', 0 < v['a1'] <= third / (4 * p))
    em.check(f's3_p{p}_a2', 0 < v['a2'] <= third / (2 * p))
    if v['a3'] is None:
        # p = 5: 2 theta = (3 pi - t)/5 lies in [pi/2, pi), so cot(2 theta) <= 0.
        em.check(f's3_p{p}_cot2theta_nonpos',
                 PI_HI / 2 <= (3 * PI_LO - t) / p
                 and (3 * PI_HI - t) / p < PI_LO and v['U3'] == 0)
    else:
        em.check(f's3_p{p}_a3', 0 < v['a3'] <= third / p < PI_LO / 2)
    em.check(f's3_p{p}_tan_t',
             cos_hi(t) > 0 and v['Lt'] * cos_hi(t) <= sin_lo(t))
    em.check(f's3_p{p}_tan_half',
             cos_lo(t / 2) > 0
             and sin_hi(t / 2) <= v['T2'] * cos_lo(t / 2))
    em.check(f's3_p{p}_cot_a0',
             sin_hi(a0) > 0 and v['L0'] * sin_hi(a0) <= cos_lo(a0))
    for i in ('1', '2', '3'):
        a = v['a' + i]
        if a is None:
            continue
        em.check(f's3_p{p}_cot_a{i}',
                 sin_lo(a) > 0 and cos_hi(a) <= v['U' + i] * sin_lo(a))
    B = (p - 1) * (v['L0'] - v['T2']) - v['U1'] - v['U2'] - 2 * v['U3']
    em.check(f's3_p{p}_final',
             v['c'] * (p + 1) <= Fraction(1, 2) * v['Lt'] * B)
    return v, B


def compute_sector3_table(em):
    """Exact replay of the r = 3 certificates and the Table of constants."""
    rows = []
    for p, cert in SECTOR3_CERTS.items():
        v, B = check_sector3_cert(em, p, cert)
        half = Fraction(1, 2) * v['Lt'] * B
        cells = [str(p), frac_dec(v['t']), frac_dec(v['Lt']),
                 frac_dec(v['L0']), frac_dec(v['T2']), frac_dec(v['U1']),
                 frac_dec(v['U2']), frac_dec(v['U3']), floor_dec(B, 4),
                 floor_dec(half, 5), frac_dec(v['c'] * (p + 1))]
        rows.append(' & '.join(cells) + r' \\')
    em.emit_table('sector3_certs', '\n'.join(rows))
    em.emit('sector3_cert_count', len(rows))


def compute_clearing_constants(em):
    """Exact checks of the p >= 5 sector-clearing inequalities (Step 1)."""
    lo, hi = Fraction(314, 100), Fraction(315, 100)
    u0 = Fraction(5, 100)
    # Strict bounds 3.14 < pi < 3.15 of the text, via the enclosure.
    em.check('clr_pi_bounds', lo < PI_LO and PI_HI < hi)
    # Exact rational Taylor verification of the Step 1 tan and M_+ bounds.
    t1, t2 = Fraction(125, 10000), Fraction(25, 1000)
    em.check('clr_tan_00125',
             cos_lo(t1) > 0 and sin_hi(t1) < qf('0.01251') * cos_lo(t1))
    em.check('clr_tan_0025',
             cos_lo(t2) > 0 and sin_hi(t2) < qf('0.02502') * cos_lo(t2))
    em.check('clr_tan_005_gt',
             cos_hi(u0) > 0 and sin_lo(u0) > u0 * cos_hi(u0))
    a_plus = (PI_HI + u0) / 4
    a_minus = (PI_LO - u0) / 4
    cot_plus_lo = cos_lo(a_plus) / sin_hi(a_plus)
    cot_minus_hi = cos_hi(a_minus) / sin_lo(a_minus)
    tan_t2_hi = sin_hi(t2) / cos_lo(t2)
    em.check('clr_M_plus_lo',
             sin_hi(a_plus) > 0 and cot_plus_lo - tan_t2_hi > qf('0.95'))
    em.check('clr_M_minus_hi',
             sin_lo(a_minus) > 0 and cot_minus_hi + tan_t2_hi < qf('1.051'))
    # p = 3, r = 1 elementary lower bound cot((pi + 0.10)/4) - tan(0.05) > 0.90.
    a_p3 = (PI_HI + Fraction(1, 10)) / 4
    em.check('clr_p3_r1_M',
             sin_hi(a_p3) > 0 and cos_lo(u0) > 0
             and cos_lo(a_p3) / sin_hi(a_p3) - sin_hi(u0) / cos_lo(u0)
             > qf('0.90'))
    # Printed Step 1 rational inequalities using 3.14 < pi < 3.15 (which follow
    # from the tighter PI_LO < pi < PI_HI enclosure checked above):
    em.check('clr_case1_r7', 8 / (7 * lo - u0) < qf('0.365'))
    em.check('clr_case1_r3', 8 / (3 * lo - u0) < qf('0.854'))
    em.check('clr_case2', 2 / (2 * lo - u0) < qf('0.322'))
    em.check('clr_case4', 4 / (3 * lo - u0) < qf('0.427'))
    em.check('clr_case5_x1',
             (hi + u0) / 2 <= qf('1.60') and (PI_HI + u0) / 2 < qf('1.60'))
    em.check('clr_case5_inv',
             4 / (hi + u0) >= qf('1.25') and 4 / (PI_HI + u0) > qf('1.25'))
    em.check('clr_case5_err',
             5 * hi * (hi + u0) / 12 <= qf('4.20')
             and 5 * PI_HI * (PI_HI + u0) / 12 < qf('4.20'))
    x1_max = (hi + u0) / 10
    em.check('clr_case5_tan_half',
             x1_max <= qf('0.32')
             and (hi + u0) / 4 / (1 - (x1_max / 2) ** 2 / 2) < qf('1.60'))
    p = 5
    # Margins at p = 5: Cases 1-4 are linear with slope > 0.177; Case 5 uses
    # 5.80/p <= 1.16 for p >= 5 giving the linear bound 0.199p - 0.109 >= 0.177p.
    m = {
        1: qf('0.95') * (p - 1) - qf('0.365') * p,
        2: qf('0.95') * (p - 1) - 1 - qf('0.322') * p,
        3: qf('0.95') * (p - 1) - qf('0.322') * p,
        4: qf('0.95') * (p - 1) - qf('0.427') * p,
        5: qf('0.199') * p - qf('0.109'),
    }
    em.check('clr_case5_coeff_bound',
             qf('1.25') - qf('1.051') == qf('0.199')
             and qf('5.80') / p - qf('1.051') == qf('0.109'))
    for k, val in m.items():
        em.check(f'clr_margin_case{k}_p5', val >= qf('0.177') * p)
    em.check('clr_delta_p5',
             Fraction(1, 2) * u0 * qf('0.177') * Fraction(5, 6)
             > qf('0.0036'))
    em.check('clr_delta_p17',
             Fraction(1, 2) * u0 * qf('0.177') * Fraction(17, 18)
             > qf('0.0041'))
    em.check('clr_r3_p17',
             -qf('0.95') * Fraction(16, 17) + qf('0.854') < -qf('0.040'))


def compute_fails_constants(em):
    """Exact checks of Proposition 44 bounds (including A, C) and tan(0.16)."""
    data = {17: ('853/50', '20867/10000', '0.0323', '0.00180'),
            19: ('479/25', '23409/10000', '0.03611', '0.00181')}
    # tan(t) <= 1.01 * t on (0, 0.14] (convexity of tan on [0, pi/2)):
    t_win = Fraction(14, 100)
    em.check('fails_tan_014',
             cos_lo(t_win) > 0 and sin_hi(t_win) <= qf('1.01') * t_win * cos_lo(t_win))
    # Lower bound on 1/(4 sin^2((pi - u)/4)) + 1/(2 cos^2(u/2)) for u in [-0.14, 0]:
    # sin((pi - u)/4) <= sin((pi + 0.14)/4) and cos(u/2) <= 1.
    s_main_hi = sin_hi((PI_HI + t_win) / 4)
    c_main_lo = Fraction(1, 4) / (s_main_hi * s_main_hi) + Fraction(1, 2)
    for p, (c_txt, a_txt, u_txt, ratio_txt) in data.items():
        c, a = qf(c_txt), qf(a_txt)
        # Two-sided enclosure of -H_3(0) = (p-1) - T_0:
        # lower-bound T_0 at upper abscissae 3*PI_HI/m (gives -H_3(0) <= A),
        # upper-bound T_0 at lower abscissae 3*PI_LO/m (gives 0 < -H_3(0)).
        a1 = 3 * PI_HI / (4 * p)
        a2 = 3 * PI_HI / (2 * p)
        a3 = 3 * PI_HI / p
        b1 = 3 * PI_LO / (4 * p)
        b2 = 3 * PI_LO / (2 * p)
        b3 = 3 * PI_LO / p
        t0_lo = (cos_lo(a1) / sin_hi(a1)
                 + cos_lo(a2) / sin_hi(a2)
                 + 2 * cos_lo(a3) / sin_hi(a3))
        t0_hi = (cos_hi(b1) / sin_lo(b1)
                 + cos_hi(b2) / sin_lo(b2)
                 + 2 * cos_hi(b3) / sin_lo(b3))
        em.check(f'fails_p{p}_A_bound',
                 sin_lo(b1) > 0 and sin_lo(b2) > 0 and sin_lo(b3) > 0
                 and 0 < (p - 1) - t0_hi and (p - 1) - t0_lo <= a)
        # Lower bound on -H_3'(u) on [-0.14, 0]: every sin^2 is maximized at u = 0
        # since 0 < (3pi + u)/(4p) < (3pi + u)/(2p) < (3pi + u)/p < pi/2 for p >= 17.
        s1 = sin_hi(a1)
        s2 = sin_hi(a2)
        s3 = sin_hi(a3)
        c_lo = ((p - 1) * c_main_lo
                + Fraction(1, 4 * p) / (s1 * s1)
                + Fraction(1, 2 * p) / (s2 * s2)
                + Fraction(2, p) / (s3 * s3))
        em.check(f'fails_p{p}_C_bound', c_lo >= c)
        u = Fraction(101, 800) * a * a / c
        em.check(f'fails_p{p}_root_window', a < Fraction(14, 100) * c)
        em.check(f'fails_p{p}_U', u < qf(u_txt))
        em.check(f'fails_p{p}_ratio',
                 u / ((p + 1) - u) < qf(ratio_txt) <= qf('0.00184'))
    t = Fraction(16, 100)
    em.check('concavity_tan_016',
             cos_lo(t) > 0 and sin_hi(t) < qf('0.16138') * cos_lo(t)
             and qf('0.16138') < qf('0.162'))
    em.check('concavity_f4pp', -qf('1.8') + qf('0.162') < 0)


def main():
    em = Emitter()
    compute_part_i(em)
    compute_part_ii(em)
    compute_part_iii(em)
    compute_clearing_constants(em)
    compute_sector3_table(em)
    compute_fails_constants(em)
    em.emit('compute_check_count', len(em.checks))
    em.save()


if __name__ == '__main__':
    main()
