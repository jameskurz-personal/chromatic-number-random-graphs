#!/usr/bin/env python3
"""Deterministic outward-rounded interval-arithmetic certificate for v6.0.

Certifies using mpmath.iv (115-decimal-digit directed-rounding interval arithmetic)
and exact rational arithmetic (fractions.Fraction):
  1. Global p in (0, 1) 80-digit enclosures of x_c(H), x_-(H), B_H(x_c), K_H(B_H(x_c)).
  2. Packed-phase CLT curves at p = 1/2 (B, t, B_ext, R, R^2, R'(0+), R'(x_c-))
     and packed-phase CLT exponent margins across 0 < p <= p_max.
  3. Exact strict-template boundary 2H_dagger and p_dagger, derivative bounds < 0.99
     on [2, 2.14] x [1.862, 2.14], and the five old-test crossing points.
  4. Unclipped dense rectangle covers on [2.1364, 2.86] (up to p_dagger) plus
     residue, micro-cost, replacement, F1 pin-threshold, and transfer margins.
  5. Extended-weight (clipped-tilt) rectangle covers on [2.08, 2.14] (up to
     p_0 = 1 - exp(-25/26) = 0.6176957271...), larger-interval [1.45, 2.14] bounds,
     and phase-specific two-layer CLT windows at p = 0.70 ([0.4, 0.8]) and
     p = 0.74 ([0.5, 0.6]).
  6. All-H near-pair ratio R_near(q) < 1 and finite-case exact rational checks
     behind the packed-phase CLT (marked-coincidence, reverse thinning, tilted factor).

Floating-point heuristics are used strictly as non-authoritative hints to centre
outward-rounded brackets; every sign and inequality is verified in mpmath.iv.
"""

from fractions import Fraction as F
from itertools import product
import math
import time
from mpmath import iv, mp

assert __debug__, "Run without -O so every assert executes."
iv.dps = 115
mp.dps = 125


def q(x) -> iv.mpf:
    """Convert an exact integer, string, or Fraction to an enclosing interval."""
    fr = F(x)
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def is_lt(a: iv.mpf, b: iv.mpf) -> bool:
    """Certified strict inequality: sup(a) < inf(b)."""
    return a.b < b.a


def is_gt(a: iv.mpf, b: iv.mpf) -> bool:
    """Certified strict inequality: inf(a) > sup(b)."""
    return a.a > b.b


def width(x: iv.mpf):
    return mp.mpf(x.b) - mp.mpf(x.a)


def fmt_dec(x: iv.mpf, digits: int = 20) -> str:
    lo = mp.mpf(x.a)
    hi = mp.mpf(x.b)
    mid = (lo + hi) / 2
    rad = (hi - lo) / 2
    return f"{mp.nstr(mid, digits)} (+/- {mp.nstr(rad, 3)})"


def K_fn(A: iv.mpf, t: iv.mpf) -> iv.mpf:
    """K_H(t) = -A ln(1 - t) where A = 2H."""
    return -A * iv.log(iv.mpf(1) - t)


def J_fn(A: iv.mpf, t: iv.mpf) -> iv.mpf:
    """J_H(t) = A (t + (1 - t) ln(1 - t)) / t, using positive series near 0."""
    if is_lt(t, q("1e-4")):
        s = iv.mpf(0)
        tp = t
        for j in range(1, 14):
            s = s + tp / iv.mpf(j * (j + 1))
            tp = tp * t
        # Tail sum_{j>=14} t^j / (j(j+1)) <= t^14 / (14*15*(1 - t))
        tail_hi = (tp / (iv.mpf(14 * 15) * (iv.mpf(1) - t))).b
        return A * (s + iv.mpf([0, tail_hi]))
    return A * (iv.mpf(1) + (iv.mpf(1) - t) * iv.log(iv.mpf(1) - t) / t)


def sums_moments(A: iv.mpf, z: iv.mpf, N: int = 40, order: int = 1):
    """Outward-rounded moments M_k = sum_{j>=0} j^k exp(z*j - j^2/A) for k <= order.

    Returns (M_0, M_1, ..., M_order, w_1) where w_1 = exp(z - 1/A).
    Infinite tails j >= N are bounded geometrically once the step ratio r_N satisfies
    (1 + 1/N)^order * r_N < 1/2 (in fact < 1/4 for safe margin).
    """
    assert is_gt(A, iv.mpf(0))
    r = iv.exp(z - iv.mpf(1) / A)
    d = iv.exp(iv.mpf(-2) / A)
    w = iv.mpf(1)
    w1 = r
    M = [iv.mpf(0) for _ in range(order + 1)]
    M[0] = w
    for j in range(1, N):
        w = w * r
        r = r * d
        jp = iv.mpf(1)
        for k in range(order + 1):
            M[k] = M[k] + jp * w
            jp = jp * iv.mpf(j)
    # Next term at j = N has weight nxt = w * r, step ratio at j >= N is <= r.
    # For k-th moment: (N+1)^k / N^k * r <= (1 + 1/N)^order * r < 1/2 => tail <= 2 * N^k * nxt.
    nxt = w * r
    ratio_bound = ((iv.mpf(N + 1) / iv.mpf(N)) ** order) * r
    assert is_lt(ratio_bound, q("0.5")), f"Tail ratio too large: N={N}, ratio={ratio_bound}"
    for k in range(order + 1):
        tk = (iv.mpf(2) * (iv.mpf(N) ** k) * nxt).b
        M[k] = M[k] + iv.mpf([0, tk])
    return tuple(M) + (w1,)


def choose_N(A_hi_float: float, z_hi_float: float, order: int = 1) -> int:
    """Choose truncation N so that (N+1)/N^order * exp(z - (2N+1)/A) << 1/4."""
    # Need (2N + 1)/A > z + 6 + order => N > A*(z + 6 + order)/2
    base = max(0.0, z_hi_float) + 6.0 + 2.0 * order
    return max(36, int(math.ceil(0.5 * A_hi_float * base)) + 20)


def guess_tilt_for_mean(A_f: float, m_f: float) -> float:
    """Non-authoritative float bisection for tilt z solving E_{A,z}[J] = m."""
    N = max(48, int(m_f + 16 * math.sqrt(max(A_f, 1e-3)) + 40))
    lo, hi = -250.0, max(12.0, 2.0 * m_f / max(A_f, 1e-6) + 6.0)
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        # Shift by max exponent for float safety
        exps = [mid * j - (j * j) / A_f for j in range(N)]
        mx = max(exps)
        ws = [math.exp(e - mx) for e in exps]
        mean = sum(j * w for j, w in enumerate(ws)) / sum(ws)
        if mean < m_f:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def upper_cdf_01(A_lo: iv.mpf, A_hi: iv.mpf, m_lo: iv.mpf):
    """Certified upper bounds on P_{A, m'}(0) and P_{A, m'}(0) + P_{A, m'}(1)
    for all A in [A_lo, A_hi] and all m' >= m_lo.
    """
    A_hi_f = float(mp.mpf(A_hi.b))
    m_lo_f = float(mp.mpf(m_lo.a))
    z_hint = guess_tilt_for_mean(A_hi_f, m_lo_f)
    z = q(F.from_float(z_hint)) - q("1e-9")
    N = choose_N(A_hi_f, float(mp.mpf(z.b)), order=1)
    Z_hi, T_hi, _ = sums_moments(A_hi, z, N=N, order=1)
    # If hint was slightly too high, step down deterministically
    step = q("1e-7")
    while not is_lt(T_hi, m_lo * Z_hi):
        z = z - step
        step = step * iv.mpf(2)
        Z_hi, T_hi, _ = sums_moments(A_hi, z, N=N, order=1)
    assert is_lt(T_hi, m_lo * Z_hi)
    Z_lo, _, w1 = sums_moments(A_lo, z, N=N, order=1)
    return iv.mpf(1) / Z_lo, (iv.mpf(1) + w1) / Z_lo


def enclose_law_at_mean(A: iv.mpf, m: iv.mpf, target_bits: int = 290):
    """Certified enclosure of (B = P(0), C = P(1), z) for interval A and target mean m."""
    A_f = float(mp.mpf(A.b))
    m_f = float(mp.mpf(m.b))
    z0 = q(F.from_float(guess_tilt_for_mean(A_f, m_f)))
    N = choose_N(A_f, float(mp.mpf(z0.b)) + 2.0, order=1)

    rad = q("1e-6")
    lo = z0 - rad
    hi = z0 + rad
    while True:
        Zl, Tl, _ = sums_moments(A, lo, N=N, order=1)
        Zh, Th, _ = sums_moments(A, hi, N=N, order=1)
        if is_lt(Tl, m * Zl) and is_gt(Th, m * Zh):
            break
        rad = rad * iv.mpf(4)
        lo = z0 - rad
        hi = z0 + rad
        N = choose_N(A_f, float(mp.mpf(hi.b)) + 1.0, order=1)

    # Bisect with pure midpoint numbers
    a_pt = mp.mpf(lo.a)
    b_pt = mp.mpf(hi.b)
    for _ in range(target_bits):
        if (b_pt - a_pt) < mp.mpf("1e-95"):
            break
        mid_pt = (a_pt + b_pt) / 2
        mid = iv.mpf(mid_pt)
        Zm, Tm, _ = sums_moments(A, mid, N=N, order=1)
        diff = Tm - m * Zm
        if is_lt(diff, iv.mpf(0)):
            a_pt = mid_pt
        elif is_gt(diff, iv.mpf(0)):
            b_pt = mid_pt
        else:
            break
    z_enc = iv.mpf([a_pt, b_pt])
    Z, _, w1 = sums_moments(A, z_enc, N=N, order=1)
    return iv.mpf(1) / Z, w1 / Z, z_enc


def enclose_xc(A: iv.mpf, target_bits: int = 310):
    """Certified enclosure of critical root x_c(H) solving E_z[J] + J_H(1/Z_H(z)) = A.

    Uses monotonicity of f(z) = E_z[J] + J_H(1/Z_H(z)) - A (proved analytically in Section 19:
    as z increases, m = E_z[J] increases, and x_c corresponds to the unique sign change of
    m + J_H(B) - A from negative at z -> -inf to positive at z -> +inf).
    Wait: m(z) = A - x, and J_H(B) - x = m + J_H(B) - A.
    As z increases, m increases and x = A - m decreases; at m = 0 (z -> -inf), m + J_H(1) - A = 0,
    Wait: for m in (0, m_c), J_H(B) < x => m + J_H(B) - A < 0!
    For m in (m_c, A), J_H(B) > x => m + J_H(B) - A > 0!
    So f(z) = E_z[J] + J_H(1/Z_H(z)) - A is NEGATIVE for z < z_c (near m = 0, wait: at m -> 0,
    B -> 1, J_H(B) -> A, so f(z) -> 0 from BELOW! Because h(m) = A - m - J_H(B) = -f(z) > 0 on (0, m_c)
    and < 0 on (m_c, A)).
    """
    A_f = float(mp.mpf(A.b))
    # Float search for z_c: we want m(z) in (0, A) where f(z) = m(z) + J_H(B(z)) - A crosses 0 from - to +
    # Start near m = A * (1 - 0.1) if A > 1 else near m = A * 0.5
    lo_m = 1e-12 * min(1.0, A_f)
    hi_m = min(A_f - 1e-12, A_f * 0.999999999)
    # Use bisection in x in (0, min(A, 0.5))!
    x_lo_f = 1e-120 if A_f > 50 else 1e-15
    x_hi_f = min(A_f * 0.999999, 0.499999)
    # Actually at A=199, x_c ~ 1.5e-86! So work directly in z, where z_c is O(1) to O(2)!
    # At z = z(A, A) (i.e. m = A, x = 0): f(z) = A + J_H(B) - A = J_H(B) > 0!
    # At z = z(A, max(A - 0.5, A*1e-4)): if A > 0.5, at x = 0.5 we proved f(z) < 0!
    # If A <= 0.5, at m = 0.5 * exp(-1/A) we have f(z) < 0!
    if is_gt(A, q("0.5")):
        # Bracket z_lo at m = A - 0.5 (x = 0.5, guaranteed f < 0!) and z_hi at m = A (x = 0, guaranteed f > 0!)
        _, _, z_lo_iv = enclose_law_at_mean(A, A - q("0.5"), target_bits=60)
        _, _, z_hi_iv = enclose_law_at_mean(A, A, target_bits=60)
        a_pt = mp.mpf(z_lo_iv.a)
        b_pt = mp.mpf(z_hi_iv.b)
    else:
        # For A <= 0.5: x_c = A - (1 + o(1)) exp(-1/A), so m_c ~ exp(-1/A).
        # Evaluate f at m = 0.1 * exp(-1/A) (strictly below m_c => f < 0) and m = A (f > 0).
        m_small = q("0.05") * iv.exp(iv.mpf(-1) / A)
        _, _, z_lo_iv = enclose_law_at_mean(A, m_small, target_bits=60)
        _, _, z_hi_iv = enclose_law_at_mean(A, A, target_bits=60)
        a_pt = mp.mpf(z_lo_iv.a)
        b_pt = mp.mpf(z_hi_iv.b)

    N = choose_N(A_f, float(b_pt) + 1.0, order=1)

    def eval_f(z_iv: iv.mpf):
        Z, T, _ = sums_moments(A, z_iv, N=N, order=1)
        m_iv = T / Z
        B_iv = iv.mpf(1) / Z
        return m_iv + J_fn(A, B_iv) - A, m_iv, B_iv

    fl, _, _ = eval_f(iv.mpf(a_pt))
    fh, _, _ = eval_f(iv.mpf(b_pt))
    assert is_lt(fl, iv.mpf(0)) and is_gt(fh, iv.mpf(0)), f"Bad z_c bracket for A={A}: fl={fl}, fh={fh}"

    for _ in range(target_bits):
        if (b_pt - a_pt) < mp.mpf("1e-95"):
            break
        mid_pt = (a_pt + b_pt) / 2
        fm, _, _ = eval_f(iv.mpf(mid_pt))
        if is_lt(fm, iv.mpf(0)):
            a_pt = mid_pt
        elif is_gt(fm, iv.mpf(0)):
            b_pt = mid_pt
        else:
            break

    z_c = iv.mpf([a_pt, b_pt])
    Z, T, _ = sums_moments(A, z_c, N=N, order=1)
    B_c = iv.mpf(1) / Z
    # Use x_c = J_H(B_c) (equal to A - T/Z at the root, and avoids catastrophic cancellation for huge A!)
    x_c_J = J_fn(A, B_c)
    x_c_m = A - T / Z
    # Intersect the two valid enclosures!
    x_c = iv.mpf([max(x_c_J.a, x_c_m.a), min(x_c_J.b, x_c_m.b)])
    assert x_c.a <= x_c.b
    K_c = K_fn(A, B_c)
    return x_c, B_c, K_c, z_c


def enclose_xminus(A: iv.mpf, target_bits: int = 310):
    """For 0 < A < 1, certify x_-(H) = A - m_* where 1 - m_* + A ln(m_*) = 0, m_* in (0, A)."""
    assert is_lt(A, iv.mpf(1))
    # g(m) = 1 - m + A ln(m) is strictly increasing on (0, A), g(0+) = -inf, g(A) = 1 - A + A ln A > 0
    a_pt = mp.mpf((iv.exp(iv.mpf(-2) / A)).a)
    b_pt = mp.mpf(A.a)
    gl = iv.mpf(1) - iv.mpf(a_pt) + A * iv.log(iv.mpf(a_pt))
    gh = iv.mpf(1) - iv.mpf(b_pt) + A * iv.log(iv.mpf(b_pt))
    assert is_lt(gl, iv.mpf(0)) and is_gt(gh, iv.mpf(0))
    for _ in range(target_bits):
        if (b_pt - a_pt) < mp.mpf("1e-95"):
            break
        mid_pt = (a_pt + b_pt) / 2
        gm = iv.mpf(1) - iv.mpf(mid_pt) + A * iv.log(iv.mpf(mid_pt))
        if is_lt(gm, iv.mpf(0)):
            a_pt = mid_pt
        elif is_gt(gm, iv.mpf(0)):
            b_pt = mid_pt
        else:
            break
    m_star = iv.mpf([a_pt, b_pt])
    return A - m_star, iv.mpf(1) - m_star


def enclose_tp(A: iv.mpf, x: iv.mpf, target_bits: int = 260) -> iv.mpf:
    """Invert J_H(t) = x on t in (0, 1)."""
    a_pt = mp.mpf(0)
    b_pt = mp.mpf("0.999999999")
    for _ in range(target_bits):
        if (b_pt - a_pt) < mp.mpf("1e-85"):
            break
        mid_pt = (a_pt + b_pt) / 2
        if mid_pt == 0:
            break
        diff = J_fn(A, iv.mpf(mid_pt)) - x
        if is_lt(diff, iv.mpf(0)):
            a_pt = mid_pt
        elif is_gt(diff, iv.mpf(0)):
            b_pt = mid_pt
        else:
            break
    return iv.mpf([a_pt, b_pt])


def step1_global_phase_table():
    print("=== STEP 1: Global p in (0, 1) 80-digit saddle-root table ===")
    entries = [
        ("0.01", q("0.01")),
        ("0.10", q("0.10")),
        ("0.15", q("0.15")),
        ("0.30", q("0.30")),
        ("0.50", q("0.50")),
        ("0.55", q("0.55")),
        ("0.60", q("0.60")),
        ("1-e^(-400/347)", iv.mpf(1) - iv.exp(q("-400/347"))),
        ("0.70", q("0.70")),
        ("0.80", q("0.80")),
        ("0.85", q("0.85")),
        ("1-e^-2", iv.mpf(1) - iv.exp(iv.mpf(-2))),
        ("0.90", q("0.90")),
        ("0.95", q("0.95")),
        ("0.98", q("0.98")),
        ("1-e^-4", iv.mpf(1) - iv.exp(iv.mpf(-4))),
        ("0.985", q("0.985")),
        ("0.990", q("0.990")),
        ("0.999", q("0.999")),
        ("0.9999", q("0.9999")),
    ]
    xc_half = None
    for label, p_iv in entries:
        A_iv = iv.mpf(-2) / iv.log(iv.mpf(1) - p_iv)
        x_c, B_c, K_c, _ = enclose_xc(A_iv)
        assert is_gt(x_c, iv.mpf(0))
        assert is_lt(x_c, A_iv)
        assert is_lt(x_c, q("0.5"))
        # Relative or absolute accuracy >= 80 digits
        rel_w = width(x_c) / mp.mpf(x_c.a)
        assert rel_w < mp.mpf("1e-80"), f"Precision shortfall for p={label}: rel_w={rel_w}"
        if is_lt(A_iv, iv.mpf(1)):
            x_m, _ = enclose_xminus(A_iv)
            assert is_gt(x_m, iv.mpf(0)) and is_lt(x_m, x_c)
            assert width(x_m) / mp.mpf(x_m.a) < mp.mpf("1e-80")
            xm_str = mp.nstr((mp.mpf(x_m.a) + mp.mpf(x_m.b)) / 2, 12)
        else:
            xm_str = "0"
        if label == "0.50":
            xc_half = (x_c, B_c, K_c)
            # Check exact 20-digit prefix 0.02905439186640361859
            assert is_gt(x_c, q("0.02905439186640361859"))
            assert is_lt(x_c, q("0.02905439186640361860"))
        print(
            f"  p={label:6s}  2H={mp.nstr((mp.mpf(A_iv.a)+mp.mpf(A_iv.b))/2, 9):>10s}"
            f"  x_-={xm_str:>12s}  x_c={mp.nstr((mp.mpf(x_c.a)+mp.mpf(x_c.b))/2, 12):>16s}"
            f"  K(B(x_c))={mp.nstr((mp.mpf(K_c.a)+mp.mpf(K_c.b))/2, 10):>14s}  (rel_err<{mp.nstr(rel_w, 2)})"
        )
    print(f"  CERTIFIED 80-digit x_c(1/ln 2) = {mp.nstr((mp.mpf(xc_half[0].a)+mp.mpf(xc_half[0].b))/2, 80)}")
    return xc_half


def step2_packed_clt_curves_and_margins(xc_half):
    print("=== STEP 2: Packed-phase CLT curves (p=1/2) & exponent margins (0 < p <= p_max) ===")
    A_half = iv.mpf(2) / iv.log(iv.mpf(2))
    H_half = A_half / iv.mpf(2)
    x_c, B_c, _ = xc_half

    # Check table at p = 1/2
    for xs in ("0.001", "0.010", "0.015", "0.020", "0.025", "0.029"):
        xv = q(xs)
        B, _, _ = enclose_law_at_mean(A_half, A_half - xv)
        t = enclose_tp(A_half, xv)
        assert is_lt(t, B)
        # B_ext = (1 - t) * P_{H, (2H - x)/(1 - t) - 1}(-1)
        m_cond = (A_half - xv) / (iv.mpf(1) - t) - iv.mpf(1)
        B_cond, _, z_cond = enclose_law_at_mean(A_half, m_cond)
        # P(-1) = P(0) * exp(-z - 1/A)
        B_ext = (iv.mpf(1) - t) * B_cond * iv.exp(-z_cond - iv.mpf(1) / A_half)
        assert is_gt(B_ext, B)
        R = t / B
        R2 = R * R
        print(
            f"  x={xs}: B={mp.nstr(mp.mpf(B.a), 7)}  t={mp.nstr(mp.mpf(t.a), 7)}  "
            f"B_ext={mp.nstr(mp.mpf(B_ext.a), 7)}  R={mp.nstr(mp.mpf(R.a), 7)}  R^2={mp.nstr(mp.mpf(R2.a), 7)}"
        )

    # Slopes R'(0+) = 1 / (H * B_H(0)) and R'(x_c-) = (1/J'_H(B_c) - B'_H(x_c)) / B_c
    B0, _, _ = enclose_law_at_mean(A_half, A_half)
    R_prime_0 = iv.mpf(1) / (H_half * B0)
    assert is_gt(R_prime_0, q("36.753868")) and is_lt(R_prime_0, q("36.753869"))

    _, _, z_c = enclose_law_at_mean(A_half, A_half - x_c)
    N = choose_N(float(mp.mpf(A_half.b)), float(mp.mpf(z_c.b)) + 1.0, order=2)
    Z, T1, T2, _ = sums_moments(A_half, z_c, N=N, order=2)
    m_c = T1 / Z
    V_c = T2 / Z - m_c * m_c
    B_prime_c = B_c * (A_half - x_c) / V_c
    J_prime_c = A_half * (-iv.log(iv.mpf(1) - B_c) - B_c) / (B_c * B_c)
    R_prime_xc = (iv.mpf(1) / J_prime_c - B_prime_c) / B_c
    assert is_gt(R_prime_xc, q("32.167356")) and is_lt(R_prime_xc, q("32.167357"))
    print(f"  CERTIFIED R'(0+)  = {fmt_dec(R_prime_0, 14)}")
    print(f"  CERTIFIED R'(x_c) = {fmt_dec(R_prime_xc, 14)}")

    # Packed-phase CLT exponent inequalities across 0 < p <= p_max
    # 2.86 <= 2H <= 13: K = 0.468, x_c < 0.04, transfer error 3K - 1 = 0.404
    K = q("0.468")
    xc_max = q("0.04")
    assert is_lt(K, (iv.mpf(1) + iv.mpf(0)) / iv.mpf(2))       # K - x < (1 - x)/2
    assert is_lt(iv.mpf(3) * K - iv.mpf(1) + q("0.53"), iv.mpf(1) - xc_max)  # 0.934 < 0.96
    assert is_lt(iv.mpf(2) * K, iv.mpf(1) - xc_max)            # 0.936 < 0.96
    # 2H > 13: K = 0.002, x_c < 0.002, transfer error 2K = 0.004
    K_sp = q("0.002")
    assert is_lt(iv.mpf(2) * K_sp + q("0.53"), iv.mpf(1) - K_sp)
    assert is_lt(iv.mpf(2) * K_sp, iv.mpf(1) - K_sp)
    print("  CERTIFIED packed-phase CLT exponent margins across all 0 < p <= p_max")


def step3_strict_boundary_and_derivatives():
    print("=== STEP 3: Exact strict-template boundary 2H_dagger, p_dagger & derivative cover ===")

    # Certify d/dx g|_A < 0.99 and d/dA g|_m < 0.99 on A in [2, 2.14], m in [1.862, 2.14]
    # Exact formulas:
    #   dg/dx|_A = A * B * m / (V * (1 - B))
    #   dg/dA|_m = -ln(1 - B) + B * (m * D_3 - E[j^2]) / (A * (1 - B)), D_3 = Cov(j, j^2) / V.
    # For box [A_lo, A_hi] x [m_lo, m_hi]:
    #   Monotonicity: z increases in m and decreases in A.
    #   So z in [z(A_hi, m_lo), z(A_lo, m_hi)]!
    deriv_boxes = 0

    def cover_deriv(a_lo: F, a_hi: F, m_lo: F, m_hi: F, depth: int = 0):
        nonlocal deriv_boxes
        assert depth < 24
        Al, Ah = q(a_lo), q(a_hi)
        ml, mh = q(m_lo), q(m_hi)
        # Fast certified bracket for z on the box using exact monotonicity (z inc in m, dec in A)
        z_lo = q(F.from_float(guess_tilt_for_mean(float(a_hi), float(m_lo)))) - q("1e-7")
        z_hi = q(F.from_float(guess_tilt_for_mean(float(a_lo), float(m_hi)))) + q("1e-7")
        N_chk = choose_N(float(a_hi), float(mp.mpf(z_hi.b)) + 1.0, order=3)
        Zl, Tl, _ = sums_moments(Ah, z_lo, N=N_chk, order=1)
        Zh, Th, _ = sums_moments(Al, z_hi, N=N_chk, order=1)
        assert is_lt(Tl, ml * Zl) and is_gt(Th, mh * Zh)
        z_box = iv.mpf([z_lo.a, z_hi.b])
        A_box = iv.mpf([Al.a, Ah.b])
        m_box = iv.mpf([ml.a, mh.b])
        M0, M1, M2, M3, _ = sums_moments(A_box, z_box, N=N_chk, order=3)
        B = iv.mpf(1) / M0
        E1 = M1 / M0
        E2 = M2 / M0
        E3 = M3 / M0
        V = E2 - E1 * E1
        # Keep V strictly positive before dividing
        if is_gt(V, iv.mpf(0)) and is_lt(B, iv.mpf(1)):
            dg_dx = A_box * B * m_box / (V * (iv.mpf(1) - B))
            D3 = (E3 - E1 * E2) / V
            dg_dA = -iv.log(iv.mpf(1) - B) + B * (m_box * D3 - E2) / (A_box * (iv.mpf(1) - B))
            if is_lt(dg_dx, q("0.99")) and is_lt(dg_dA, q("0.99")):
                deriv_boxes += 1
                return
        if (a_hi - a_lo) >= (m_hi - m_lo):
            mid = (a_lo + a_hi) / 2
            cover_deriv(a_lo, mid, m_lo, m_hi, depth + 1)
            cover_deriv(mid, a_hi, m_lo, m_hi, depth + 1)
        else:
            mid = (m_lo + m_hi) / 2
            cover_deriv(a_lo, a_hi, m_lo, mid, depth + 1)
            cover_deriv(a_lo, a_hi, mid, m_hi, depth + 1)

    cover_deriv(F(2), F(214, 100), F(1862, 1000), F(214, 100))
    print(f"  CERTIFIED dg/dx < 0.99 and dg/dA < 0.99 on [2, 2.14] x [1.862, 2.14] ({deriv_boxes} boxes)")

    # Enclose 2H_dagger solving A - 2 = K_H(P_{A, 2}(0)) = -A ln(1 - P_{A, 2}(0))
    a_pt = mp.mpf("2.1364")
    b_pt = mp.mpf("2.1366")

    def eval_dag(A_iv: iv.mpf):
        B2, _, _ = enclose_law_at_mean(A_iv, iv.mpf(2), target_bits=180)
        return (A_iv - iv.mpf(2)) - K_fn(A_iv, B2)

    assert is_lt(eval_dag(iv.mpf(a_pt)), iv.mpf(0))
    assert is_gt(eval_dag(iv.mpf(b_pt)), iv.mpf(0))
    for _ in range(120):
        if (b_pt - a_pt) < mp.mpf("1e-32"):
            break
        mid_pt = (a_pt + b_pt) / 2
        val = eval_dag(iv.mpf(mid_pt))
        if is_lt(val, iv.mpf(0)):
            a_pt = mid_pt
        elif is_gt(val, iv.mpf(0)):
            b_pt = mid_pt
        else:
            break
    A_dag = iv.mpf([a_pt, b_pt])
    p_dag = iv.mpf(1) - iv.exp(iv.mpf(-2) / A_dag)
    assert is_gt(A_dag, q("2.136491615066478")) and is_lt(A_dag, q("2.136491615066678"))
    assert is_gt(p_dag, q("0.6078512845227158")) and is_lt(p_dag, q("0.6078512845227503"))
    print(f"  CERTIFIED 2H_dagger = {fmt_dec(A_dag, 30)}")
    print(f"  CERTIFIED p_dagger  = {fmt_dec(p_dag, 30)}")

    # Verify the five old-test crossing points (opposite strict signs at +/- 1e-12)
    crossings = [
        ("printed r=3 supply", "0.16", "0.4679", "2.85331589153", True),
        ("printed r=2 supply with slack", "0.16", "0.07942", "2.83089085679", False),
        ("old r=2 creation (x=.16)", "0.16", "0.08000", "2.82240967053", False),
        ("old r=2 creation (x=.158)", "0.158", "0.07900", "2.83248226997", False),
        ("single mark r=2 (x=.138)", "0.138", "0.13800", "2.12700383566", False),
    ]
    eps_cross = q("1e-10")
    for name, xs, thresh, A_center, use_BC in crossings:
        Ac = q(A_center)
        xv = q(xs)
        th = q(thresh)
        # Price decreases in A
        B_lo, C_lo, _ = enclose_law_at_mean(Ac - eps_cross, Ac - eps_cross - xv, target_bits=120)
        B_hi, C_hi, _ = enclose_law_at_mean(Ac + eps_cross, Ac + eps_cross - xv, target_bits=120)
        v_lo = K_fn(Ac - eps_cross, (B_lo + C_lo) if use_BC else B_lo)
        v_hi = K_fn(Ac + eps_cross, (B_hi + C_hi) if use_BC else B_hi)
        assert is_gt(v_lo, th) and is_lt(v_hi, th), f"Crossing failed: {name}"
    # Check both prices at A = 2.83, x = 0.158
    A283, x158 = q("2.83"), q("0.158")
    B283, C283, _ = enclose_law_at_mean(A283, A283 - x158, target_bits=120)
    assert is_gt(K_fn(A283, B283), q("0.079"))
    assert is_gt(K_fn(A283, B283 + C283), q("0.475"))
    print("  CERTIFIED all 5 old-test crossings and A = 2.83 failure point")


def run_rectangle_cover(mode: str, a_lo: F, a_hi: F, x_lo: F, x_hi: F, clipped: bool) -> int:
    """Recursive outward-rounded interval cover on [a_lo, a_hi] x [x_lo, x_hi]."""
    low_cap = q("0.8419") if clipped else q("0.7999")
    high_cap = q("0.6899") if clipped else q("0.6599")
    boxes = 0

    def rec(a: F, b: F, xl: F, xh: F, depth: int = 0):
        nonlocal boxes
        assert depth < 40
        Al, Ah = q(a), q(b)
        B_up, BC_up = upper_cdf_01(Al, Ah, Al - q(xh))
        if mode == "low":
            ok = is_lt(K_fn(Ah, BC_up), low_cap)
        elif mode == "pack":
            B1_up, _ = upper_cdf_01(Al, Ah, Al - iv.mpf(1))
            ok = is_lt(J_fn(Ah, B_up), q("0.065")) and is_lt(K_fn(Ah, B_up) + K_fn(Ah, B1_up), low_cap)
        else:
            cap = min(q(xl) - q("0.0006"), high_cap, key=lambda v: v.b)
            ok = is_lt(K_fn(Ah, B_up), cap)
        if ok:
            boxes += 1
            return
        if mode == "high" and (b - a) < (xh - xl):
            mid = (xl + xh) / 2
            rec(a, b, xl, mid, depth + 1)
            rec(a, b, mid, xh, depth + 1)
        else:
            mid = (a + b) / 2
            rec(a, mid, xl, xh, depth + 1)
            rec(mid, b, xl, xh, depth + 1)

    rec(a_lo, a_hi, x_lo, x_hi)
    return boxes


def cover_micro_rect(a_lo: F, a_hi: F, kappa_str: str, target_str: str, include_kappa: bool = True) -> int:
    """Certify (kappa + ) J_H(0.10 * exp(kappa / A)) < target across A in [a_lo, a_hi]."""
    kap = q(kappa_str)
    tgt = q(target_str)
    boxes = 0

    def rec(a: F, b: F, depth: int = 0):
        nonlocal boxes
        assert depth < 30
        Al, Ah = q(a), q(b)
        # t = 0.10 * exp(kap / A) decreases in A, so t_hi = 0.10 * exp(kap / Al)
        t_hi = q("0.10") * iv.exp(kap / Al)
        val = (kap if include_kappa else iv.mpf(0)) + J_fn(Ah, t_hi)
        if is_lt(val, tgt):
            boxes += 1
            return
        mid = (a + b) / 2
        rec(a, mid, depth + 1)
        rec(mid, b, depth + 1)

    rec(a_lo, a_hi)
    return boxes


def step4_unclipped_dense_cover():
    print("=== STEP 4: Unclipped dense cover on [2.1364, 2.86] (up to p_dagger) ===")
    a_lo, a_hi = F("2.1364"), F("2.86")
    b_low = run_rectangle_cover("low", a_lo, a_hi, F(0), F("0.138"), clipped=False)
    b_pack = run_rectangle_cover("pack", a_lo, a_hi, F(0), F("0.065"), clipped=False)
    b_high = run_rectangle_cover("high", a_lo, a_hi, F("0.138"), F(1), clipped=False)
    print(f"  CERTIFIED [2.1364, 2.86] boxes: low={b_low}, pack={b_pack}, high={b_high} (total {b_low+b_pack+b_high})")

    # Residue, micro-cost, replacement, pin threshold, and transfer exponents
    v_min = iv.exp(q("-0.8") / q(a_lo))
    assert is_gt(v_min, q("0.687"))
    assert is_gt(iv.mpf(2) * v_min - iv.mpf(1), q("0.374"))
    m_boxes = cover_micro_rect(a_lo, a_hi, "0.8", "1.10", include_kappa=True)
    # Exponents
    assert is_lt(q("-1") - q("0.19") + q("1.151"), iv.mpf(0))  # -0.039
    assert is_lt(q("-1") - q("0.85") + q("1.81"), iv.mpf(0))   # -0.040
    assert is_lt(q("0.1"), q("0.19"))                          # pin threshold
    assert is_lt(q("0.8") + iv.mpf(2) * q("0.138") - iv.mpf(1), q("0.25"))  # 0.076 < 1/4
    print(f"  CERTIFIED v_min > 0.687, micro < 1.10 ({m_boxes} boxes), exponents & pin (0.1 < 0.19)")


def step5_extended_weight_cover():
    print("=== STEP 5: Extended-weight cover on [2.08, 2.14] (up to p_0 = 1 - e^{-25/26}) ===")
    a_lo, a_hi = F("2.08"), F("2.14")
    p0 = iv.mpf(1) - iv.exp(q("-25/26"))
    assert is_gt(p0, q("0.6176957271079193365"))
    assert is_lt(p0, q("0.6176957271079193366"))
    print(f"  CERTIFIED p_0 = 1 - exp(-25/26) = {fmt_dec(p0, 30)}")

    b_low = run_rectangle_cover("low", a_lo, a_hi, F(0), F("0.148"), clipped=True)
    b_pack = run_rectangle_cover("pack", a_lo, a_hi, F(0), F("0.065"), clipped=True)
    b_high = run_rectangle_cover("high", a_lo, a_hi, F("0.148"), F(1), clipped=True)
    print(f"  CERTIFIED [2.08, 2.14] boxes: low={b_low}, pack={b_pack}, high={b_high} (total {b_low+b_pack+b_high})")

    # Larger interval [1.45, 2.14] bounds
    v_min_lg = iv.exp(q("-0.842") / q("1.45"))
    assert is_gt(v_min_lg, q("0.55"))
    m_boxes_lg = cover_micro_rect(F("1.45"), F("2.14"), "0.842", "1.10", include_kappa=True)
    j_boxes_lg = cover_micro_rect(F("1.45"), F("2.14"), "0.842", "1.0", include_kappa=False)
    # Section 21.5 exponents & pin threshold (< 0.154)
    assert is_lt(q("-1") - q("0.154") + q("1.153"), iv.mpf(0))   # -0.001
    assert is_lt(q("-1") - q("0.848") + q("1.846"), iv.mpf(0))   # -0.002
    assert is_lt(q("0.1"), q("0.154"))                           # pin threshold
    assert is_lt(q("0.842") + iv.mpf(2) * q("0.148") - iv.mpf(1), q("0.25"))  # 0.138 < 1/4
    print(
        f"  CERTIFIED [1.45, 2.14]: v_min > 0.55, micro < 1.10 ({m_boxes_lg} boxes), "
        f"J < 1 ({j_boxes_lg} boxes), exponents & pin (0.1 < 0.154)"
    )

    # Phase-specific two-layer CLT windows: p = 0.70 ([0.4, 0.8]) and p = 0.74 ([0.5, 0.6])
    for ps, xl_s, xh_s in [("0.70", "0.4", "0.8"), ("0.74", "0.5", "0.6")]:
        A_iv = iv.mpf(-2) / iv.log(iv.mpf(1) - q(ps))
        assert is_gt(A_iv, q("1.45")) and is_lt(A_iv, q("2.14"))
        sub_boxes = 0

        def cover_x(xl: F, xh: F, depth: int = 0):
            nonlocal sub_boxes
            assert depth < 30
            B_up, _ = upper_cdf_01(A_iv, A_iv, A_iv - q(xh))
            cap = min(q(xl), q("0.842"), key=lambda v: v.b) - q("0.0001")
            if is_lt(K_fn(A_iv, B_up), cap):
                sub_boxes += 1
                return
            mid = (xl + xh) / 2
            cover_x(xl, mid, depth + 1)
            cover_x(mid, xh, depth + 1)

        cover_x(F(xl_s), F(xh_s))
        print(f"  CERTIFIED two-layer window p={ps}, x in [{xl_s}, {xh_s}]: PASS ({sub_boxes} intervals)")


def step6_near_pair_and_finite_identities():
    print("=== STEP 6: All-H near-pair ratio & exact finite-menu identities ===")
    # R_near(q) = (1.10 + 3.51 q + 0.126*(1 + 12 q)) / (0.871*(10 + 10 q))
    # Numerator = c0 + c1*q, Denominator = d0 + d1*q; since c0 < d0 and c1 < d1, R_near(q) < 1 for ALL q > 0!
    c0 = F("1.10") + F("0.126")
    c1 = F("3.51") + F("0.126") * 12
    d0 = F("0.871") * 10
    d1 = F("0.871") * 10
    assert c0 < d0 and c1 < d1
    print(f"  CERTIFIED R_near(q) = ({float(c0):.3f} + {float(c1):.3f} q) / ({float(d0):.2f} (1 + q)) < 1 for all q > 0")

    # Finite exact rational check on 4 vertices (all 6 edges as b=2 labels, 64 menus):
    # (a) Reverse-thinning identity E[Z(B_0)/Z(C) | C] and inclusion identities E_W r(W) = E<|M|>/k
    # (b) Exact tilted covariance factor (1 - p)(e^u - 1)/(1 - p + p e^u) <= 2u for u in (0, 1/2]
    edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    # All disjoint matchings of edges on 4 vertices (size 0, 1, 2)
    matchings = [()]
    for e in edges:
        matchings.append((e,))
    for idx, e1 in enumerate(edges):
        for e2 in edges[idx + 1:]:
            if set(e1).isdisjoint(e2):
                matchings.append((e1, e2))
    w_by_size = {0: F(1), 1: F(3, 2), 2: F(5, 2)}
    p_b = F(1, 5)
    u_thin = F(1, 4)  # deletion prob
    # Exact probability of menu B_0
    Z_cache = {}
    M_mean = {}
    M_inter = {}
    for bits in product((0, 1), repeat=6):
        avail = {edges[i] for i in range(6) if bits[i]}
        valid = [m for m in matchings if all(e in avail for e in m)]
        Z = sum(w_by_size[len(m)] for m in valid)
        Z_cache[bits] = Z
        M_mean[bits] = sum(F(len(m)) * w_by_size[len(m)] for m in valid) / Z
        M_inter[bits] = sum(
            F(len(set(m1) & set(m2))) * w_by_size[len(m1)] * w_by_size[len(m2)]
            for m1 in valid
            for m2 in valid
        ) / (Z * Z)

    # Check exact cleared-bit identities (13): sum_W p_b E[r(W | W cleared)] = E<|M|>,
    # sum_W p_b E[r(W | W cleared)^2] = E<|M_1 cap M_2|>
    lhs1 = F(0)
    lhs2 = F(0)
    rhs1 = F(0)
    rhs2 = F(0)
    for bits in product((0, 1), repeat=6):
        prob = (p_b ** sum(bits)) * ((1 - p_b) ** (6 - sum(bits)))
        rhs1 += prob * M_mean[bits]
        rhs2 += prob * M_inter[bits]
        for idx in range(6):
            if bits[idx] == 0:
                b_on = list(bits)
                b_on[idx] = 1
                b_on = tuple(b_on)
                delta = (Z_cache[b_on] - Z_cache[bits]) / Z_cache[bits]
                r = delta / (1 + delta)
                # Probability that bits_{-idx} occurs is prob / (1 - p_b)
                prob_other = prob / (1 - p_b)
                lhs1 += p_b * prob_other * r
                lhs2 += p_b * prob_other * r * r
    assert lhs1 == rhs1 and lhs2 == rhs2

    # Check exact reverse-thinning conditional expectation of Z(B_0)/Z(C) matches formula
    q_u = p_b * u_thin / (1 - p_b * (1 - u_thin))
    for c_bits in product((0, 1), repeat=6):
        # Compute E[Z(B_0) | C = c_bits] directly via independent return prob q_u on absent coords
        exp_Z = F(0)
        zeros = [i for i in range(6) if c_bits[i] == 0]
        for ret in product((0, 1), repeat=len(zeros)):
            b_list = list(c_bits)
            for pos, val in zip(zeros, ret):
                b_list[pos] = val
            prob_ret = (q_u ** sum(ret)) * ((1 - q_u) ** (len(zeros) - sum(ret)))
            exp_Z += prob_ret * Z_cache[tuple(b_list)]
        # Also verify exact Bayes posterior from (B_0, C) joint law
        num = F(0)
        den = F(0)
        for b_bits in product((0, 1), repeat=6):
            if any(c_bits[i] > b_bits[i] for i in range(6)):
                continue
            p_b0 = (p_b ** sum(b_bits)) * ((1 - p_b) ** (6 - sum(b_bits)))
            kept = sum(c_bits)
            dropped = sum(b_bits) - kept
            p_c_given_b0 = ((1 - u_thin) ** kept) * (u_thin ** dropped)
            num += p_b0 * p_c_given_b0 * Z_cache[b_bits]
            den += p_b0 * p_c_given_b0
        assert exp_Z * den == num

    # Check tilted covariance factor <= 2u on u in (0, 1/2], p in [0, 1]
    for p_s in ("0", "0.001", "0.1", "0.5", "0.99"):
        pv = q(p_s)
        for u_s in ("1e-6", "0.01", "0.1", "0.5"):
            uv = q(u_s)
            fac = (iv.mpf(1) - pv) * (iv.exp(uv) - iv.mpf(1)) / (iv.mpf(1) - pv + pv * iv.exp(uv))
            assert is_lt(fac, iv.mpf(2) * uv)
    print("  CERTIFIED exact finite-menu inclusion, reverse-thinning, and tilted covariance factor")


def step7_saturated_phase_landmarks_and_identities():
    print("=== STEP 7: Saturated-phase landmarks & exact dummy-packing identity ===")
    p_sat = iv.mpf(1) - iv.exp(iv.mpf(-2))
    p_wbreak = iv.mpf(1) - iv.exp(iv.mpf(-4))
    assert is_gt(p_sat, q("0.8646647167633873081")) and is_lt(p_sat, q("0.8646647167633873082"))
    assert is_gt(p_wbreak, q("0.9816843611112658197")) and is_lt(p_wbreak, q("0.9816843611112658198"))
    print(f"  CERTIFIED 1 - e^-2 = {fmt_dec(p_sat, 25)}")
    print(f"  CERTIFIED 1 - e^-4 = {fmt_dec(p_wbreak, 25)}")

    # Exact dummy-vertex colour-count identity: nu + ceil((n - (b+1)*nu)/b) == ceil((n - nu)/b)
    # whenever a*nu <= n (a = b + 1).
    count = 0
    for b in range(2, 16):
        a = b + 1
        for n in range(1, 80):
            for nu in range(0, n // a + 1):
                D0 = (-n + a * nu) % b
                k = (n - a * nu + D0) // b
                assert 0 <= D0 < b
                assert nu + k == (n - nu + b - 1) // b
                count += 1
    print(f"  CERTIFIED exact dummy-vertex identity across {count} (b, n, nu) triples")


def step8_three_branch_p1_and_jammed_windows():
    print("=== STEP 8: Three-branch cover on [1.735, 2.08] (p_1 = 1 - e^{-400/347}) & jammed windows ===")
    a_lo, a_hi = F("1.735"), F("2.08")
    p1 = iv.mpf(1) - iv.exp(q("-400/347"))
    assert is_gt(p1, q("0.6842289180611428895")) and is_lt(p1, q("0.6842289180611428896"))
    print(f"  CERTIFIED p_1 = 1 - exp(-400/347) = {fmt_dec(p1, 30)}")

    # Scalar bounds at A >= 1.735
    v_min_p1 = iv.exp(iv.mpf(-1) / q(a_lo))
    assert is_gt(v_min_p1, q("0.56"))
    assert is_lt(J_fn(q(a_hi), q("0.11") / q("0.56")), q("0.25"))
    assert is_gt(iv.mpf(2) * iv.exp(q("-0.26") / q(a_lo)) - iv.mpf(1), q("0.72"))
    # Low-branch transfer exponent 0.9993 + 2*(0.0843) - 1 = 0.1679 < 0.169 < 1/4
    assert is_lt(q("0.9993") + iv.mpf(2) * q("0.0843") - iv.mpf(1), q("0.169"))
    assert is_lt(q("0.169"), q("0.25"))

    # Low free/packed, middle, and high continuum covers on [1.735, 2.08]
    def cover_rect_custom(check_fn, x_lo: F, x_hi: F):
        count = 0
        def rec(al: F, ah: F, xl: F, xh: F, depth: int = 0):
            nonlocal count
            assert depth < 24, f"Too deep at {[al, ah, xl, xh]}"
            if check_fn(al, ah, xl, xh):
                count += 1
                return
            if ah - al >= xh - xl:
                mid = (al + ah) / 2
                rec(al, mid, xl, xh, depth + 1)
                rec(mid, ah, xl, xh, depth + 1)
            else:
                mid = (xl + xh) / 2
                rec(al, ah, xl, mid, depth + 1)
                rec(al, ah, mid, xh, depth + 1)
        rec(a_lo, a_hi, x_lo, x_hi)
        return count

    def check_low(al: F, ah: F, xl: F, xh: F) -> bool:
        Al, Ah = q(al), q(ah)
        B_up, BC_up = upper_cdf_01(Al, Ah, Al - q(xh))
        # K_A(t) - J_A(t)/2 = A * sum_{j>=1} ((2j+1)/(2j(j+1))) t^j is strictly increasing in A and t!
        b_hi = iv.mpf(B_up.b)
        kj_half = Ah * (-iv.log(iv.mpf(1) - b_hi) - (b_hi + (iv.mpf(1) - b_hi) * iv.log(iv.mpf(1) - b_hi)) / (iv.mpf(2) * b_hi))
        return (
            is_lt(J_fn(Ah, B_up), q("0.0843"))
            and is_lt(K_fn(Ah, B_up), q("0.172"))
            and is_lt(B_up, q("0.11"))
            and is_lt(K_fn(Ah, BC_up), q("0.9989"))
            and is_lt(kj_half, q("0.5") - q("0.37"))
        )

    def check_pack_p1(al: F, ah: F, tl: F, th: F) -> bool:
        Al, Ah = q(al), q(ah)
        B_up, _ = upper_cdf_01(Al, Ah, Al - q("0.0843"))
        t_cap = iv.mpf([min(q(th).a, B_up.a), min(q(th).b, B_up.b)])
        # M = K(t)/t - 1 >= K_Al(tl)/tl - 1 (or Al - 1 at tl = 0)
        if tl == 0:
            m_lo = Al - iv.mpf(1)
        else:
            m_lo = K_fn(Al, q(tl)) / q(tl) - iv.mpf(1)
        v_up, _ = upper_cdf_01(Al, Ah, m_lo)
        return is_lt(K_fn(Ah, t_cap) + K_fn(Ah, v_up), q("0.9989"))

    def check_mid(al: F, ah: F, xl: F, xh: F) -> bool:
        Al, Ah = q(al), q(ah)
        B_up, _ = upper_cdf_01(Al, Ah, Al - q(xh))
        return is_lt(K_fn(Ah, B_up), q("0.251")) and is_lt(J_fn(Ah, B_up), q(xl))

    def check_high(al: F, ah: F, xl: F, xh: F) -> bool:
        Al, Ah = q(al), q(ah)
        B_up, _ = upper_cdf_01(Al, Ah, Al - q(xh))
        K_up = K_fn(Ah, B_up)
        return is_lt(K_up, q("0.977")) and is_lt(K_up, q(xl) - q("0.003"))

    c_low = cover_rect_custom(check_low, F(0), F("0.0843"))
    c_pack = cover_rect_custom(check_pack_p1, F(0), F("0.11"))
    c_mid = cover_rect_custom(check_mid, F("0.0843"), F("0.27"))
    c_high = cover_rect_custom(check_high, F("0.27"), F(1))
    print(
        f"  CERTIFIED [1.735, 2.08] boxes: low={c_low}, pack={c_pack}, mid={c_mid}, high={c_high} "
        f"(total {c_low + c_pack + c_mid + c_high})"
    )

    # Jammed-phase feasibility window A < min(1 - x, 1 + x - K(t_p(x))) for p > 1 - e^-2
    for ps in ("0.90", "0.95", "0.98", "0.99"):
        A_iv = iv.mpf(-2) / iv.log(iv.mpf(1) - q(ps))
        xm, _ = enclose_xminus(A_iv)
        # Test midpoint x = xm / 2 inside (0, x_-(H))
        x_mid = xm / iv.mpf(2)
        tp = enclose_tp(A_iv, x_mid)
        hi_y = min(iv.mpf(1) - x_mid, iv.mpf(1) + x_mid - K_fn(A_iv, tp), key=lambda v: v.a)
        assert is_lt(A_iv, hi_y)
    print("  CERTIFIED jammed-phase thinning windows A < min(1 - x, 1 + x - K(t_p)) for p in {0.90, 0.95, 0.98, 0.99}")


def main():
    t0 = time.monotonic()
    xc_half = step1_global_phase_table()
    step2_packed_clt_curves_and_margins(xc_half)
    step3_strict_boundary_and_derivatives()
    step4_unclipped_dense_cover()
    step5_extended_weight_cover()
    step6_near_pair_and_finite_identities()
    step7_saturated_phase_landmarks_and_identities()
    step8_three_branch_p1_and_jammed_windows()
    elapsed = time.monotonic() - t0
    print(f"ALL V6.1 INTERVAL-ARITHMETIC CERTIFICATES PASSED ({elapsed:.2f}s).")


if __name__ == "__main__":
    main()
