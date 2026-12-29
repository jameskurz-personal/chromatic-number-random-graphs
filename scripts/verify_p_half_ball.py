#!/usr/bin/env python3
"""Deterministic outward-rounded interval-arithmetic certificate for Section 18
(phase-dependent matching sums past p = 1/2 and the packing transition x_c(H)).

Uses mpmath.iv (arbitrary-precision directed-rounding interval arithmetic) and
Python's exact fractions.Fraction. Floating-point heuristics are used only as
initial hints for tilt brackets and have zero authority over any certified sign.
"""

from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial
import math
from mpmath import iv, mp

assert __debug__, "Run without -O so every assert executes."
iv.dps = 60  # ~200 bits of outward-rounded interval precision
mp.dps = 65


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


def show(x: iv.mpf, digits: int = 20) -> str:
    lo = mp.mpf(x.a)
    hi = mp.mpf(x.b)
    mid = (lo + hi) / 2
    rad = (hi - lo) / 2
    return f"[{mp.nstr(mid, digits)} +/- {mp.nstr(rad, 3)}]"


A_MIN = F(143, 50)  # 2 * H_min = 2.86, H_min = 1.43
A_MAX = F(13, 1)    # 2 * H_max = 13,   H_max = 6.5 (overlaps H >= 6)
HALF_A = iv.mpf(2) / iv.log(iv.mpf(2))


def price(A: iv.mpf, t: iv.mpf) -> iv.mpf:
    """K_H(t) = -2H ln(1 - t) with A = 2H."""
    return -A * iv.log(iv.mpf(1) - t)


def pack(A: iv.mpf, t: iv.mpf) -> iv.mpf:
    """J_H(t) = 2H (t + (1 - t) ln(1 - t)) / t with A = 2H."""
    return A * (iv.mpf(1) + (iv.mpf(1) - t) * iv.log(iv.mpf(1) - t) / t)


def sums(A: iv.mpf, z: iv.mpf, N: int = 64):
    """Outward-rounded (Z_H(z), Z'_H(z), w_1) for weights exp(z*j - j^2/A), j >= 0.
    The infinite tail j >= N is bounded by twice the first omitted term (and 2*N*nxt
    for the first moment) once the certified step ratio satisfies 2 * ratio < 1/2.
    """
    assert is_gt(A, iv.mpf(0)) and is_lt(A, iv.mpf(14)) and is_lt(z, iv.mpf(4))
    w = iv.mpf(1)
    Z = w
    T = iv.mpf(0)
    f = iv.exp(iv.mpf(-1) / A)
    g = f * f
    ratio = iv.exp(z) * f
    w1 = ratio
    for j in range(1, N):
        w = w * ratio
        ratio = ratio * g
        Z = Z + w
        T = T + iv.mpf(j) * w
    nxt = w * ratio
    assert is_lt(iv.mpf(2) * ratio, q("0.5"))
    Z_tail = iv.mpf([0, 2 * nxt.b])
    T_tail = iv.mpf([0, 2 * N * nxt.b])
    return Z + Z_tail, T + T_tail, w1


def guess_tilt(A_val: float, m_val: float) -> F:
    """Floating-point hint only; never trusted for any sign."""
    lo, hi = -100.0, 3.0
    for _ in range(52):
        mid = 0.5 * (lo + hi)
        if sum((j - m_val) * math.exp(mid * j - j * j / A_val) for j in range(52)) < 0.0:
            lo = mid
        else:
            hi = mid
    return F.from_float(lo)


def upper_cdf_01(Alo: iv.mpf, Ahi: iv.mpf, m: iv.mpf):
    """Certified upper bounds on P_{H, m'}(0) and P_{H, m'}(0) + P_{H, m'}(1)
    valid for all A = 2H in [Alo, Ahi] and all target means m' >= m.
    Mean increases in A and z (monotone likelihood ratio), so certifying
    E_{Ahi, z_*}[J] < m gives z_* < z(A, m') for all A in [Alo, Ahi], m' >= m.
    At lower tilt z_* and smaller A = Alo, P(0) and P(0) + P(1) are maximised.
    """
    z = q(guess_tilt(float(mp.mpf(Ahi.b)), float(mp.mpf(m.a)))) - q("1e-9")
    Z_hi, T_hi, _ = sums(Ahi, z)
    assert is_lt(T_hi, m * Z_hi)
    Z_lo, _, w1 = sums(Alo, z)
    return iv.mpf(1) / Z_lo, (iv.mpf(1) + w1) / Z_lo


def point(A: iv.mpf, m: iv.mpf):
    """Certified enclosure of (P_{H,m}(0), P_{H,m}(1), z) for interval A, m."""
    if m.b - m.a > iv.mpf("1e-28").b:
        p_lo = point(A, iv.mpf(m.a))
        p_hi = point(A, iv.mpf(m.b))
        return tuple(iv.mpf([min(u.a, v.a), max(u.b, v.b)]) for u, v in zip(p_lo, p_hi))
    z0 = q(guess_tilt(float((mp.mpf(A.a) + mp.mpf(A.b)) / 2), float((mp.mpf(m.a) + mp.mpf(m.b)) / 2)))
    eps = q("1e-10")
    lo = z0 - eps
    hi = z0 + eps

    def is_neg(t: iv.mpf) -> bool:
        Z, T, _ = sums(A, t)
        d = T - m * Z
        if is_lt(d, iv.mpf(0)):
            return True
        assert is_gt(d, iv.mpf(0))
        return False

    assert is_neg(lo) and not is_neg(hi)
    for _ in range(72):
        mid = (lo + hi) / iv.mpf(2)
        if is_neg(mid):
            lo = mid
        else:
            hi = mid
    z = iv.mpf([lo.a, hi.b])
    Z, _, w1 = sums(A, z)
    return iv.mpf(1) / Z, w1 / Z, z


def certify_continuum_boxes():
    p_max = iv.mpf(1) - iv.exp(iv.mpf(-2) / q(A_MIN))
    assert is_gt(p_max, q("1/2"))
    print("CERTIFIED A_min =", A_MIN, "H_min =", A_MIN / 2, "p_max =", show(p_max))
    print("CERTIFIED half A =", show(HALF_A), "r=3 phase limit =", show(HALF_A - iv.mpf(2)))
    print("CERTIFIED r=4 all-phase p =", show(iv.mpf(1) - iv.exp(q("-1/2"))))

    box_counts = {}
    for mode in ("r3-free", "r3-constrained", "packing", "r2"):
        cells = 0

        def cover(a: F, b: F, lo_x: F, hi_x: F, depth: int = 0):
            nonlocal cells
            assert depth < 45
            al, ah = q(a), q(b)
            u, v = upper_cdf_01(al, ah, al - q(hi_x))
            if mode == "r3-free":
                ok = is_lt(price(ah, v), q("0.4679"))
            elif mode == "r3-constrained":
                c_up, _ = upper_cdf_01(al, ah, al - q(hi_x) - iv.mpf(1))
                ok = is_lt(price(ah, u + c_up), q("0.4679"))
            elif mode == "packing":
                ok = is_lt(pack(ah, u), q(lo_x) - q("0.0001"))
            else:
                cap_k = min(q("0.497") * q(lo_x), q("0.39"), key=lambda val: val.b)
                ok = is_lt(price(ah, u), cap_k - q("0.0001"))
            if ok:
                cells += 1
                return
            if mode.startswith("r3") or (b - a) > (hi_x - lo_x):
                mid = (a + b) / 2
                cover(a, mid, lo_x, hi_x, depth + 1)
                cover(mid, b, lo_x, hi_x, depth + 1)
            else:
                mid = (lo_x + hi_x) / 2
                cover(a, b, lo_x, mid, depth + 1)
                cover(a, b, mid, hi_x, depth + 1)

        lo_s, hi_s = {
            "r3-free": ("0", "0.16"),
            "r3-constrained": ("0", "0.04"),
            "packing": ("0.04", "0.16"),
            "r2": ("0.16", "1"),
        }[mode]
        a = A_MIN
        while a < A_MAX:
            b = min(a + F(1, 4), A_MAX)
            cover(a, b, F(lo_s), F(hi_s))
            a = b
        box_counts[mode] = cells
        print(f"CERTIFIED {mode}: PASS ({cells} boxes)")

    assert sum(box_counts.values()) == 264, box_counts
    print("CERTIFIED total continuum supply/packing boxes:", sum(box_counts.values()))


def certify_analytic_margins():
    K = q("0.468")
    a = q(A_MIN)
    # Exponents for transfer, replacement, creations, pins
    assert is_lt(iv.mpf(3) * K - iv.mpf(1), q("0.42"))
    assert is_gt(q("0.42") - (iv.mpf(3) * K - iv.mpf(1)), q("0.0159"))  # exact slack 0.016
    assert is_lt(iv.mpf(3) * q("0.39") - iv.mpf(1), q("0.25"))
    assert is_lt(iv.mpf(2) * K, iv.mpf(1))
    assert is_lt(K, q("0.48"))
    assert is_lt(q("0.48") + q("0.49"), iv.mpf(1))
    assert is_lt(iv.mpf(2) * q("0.49"), iv.mpf(1))
    assert is_lt(iv.mpf(2) * q("0.497"), iv.mpf(1))

    # Small/intermediate overlap micro-cost: corner AND full (A, K) rectangle [2.86, 13] x [0, 0.468]
    v_min = iv.exp(-K / a)
    assert is_gt(v_min, q("0.848"))
    y0 = q("0.66") / a
    micro_cost = K + pack(a, y0 / v_min)
    assert is_lt(micro_cost, q("0.898"))
    # Direct recursive interval box enclosure across [2.86, 13] x [0, 0.468]
    # Uses only that t = 0.66 e^{K/A}/A increases in K and decreases in A,
    # and pack(A, t) = A * sum_{j>=1} t^j/(j(j+1)) increases in both A and t.
    micro_boxes = 0

    def cover_micro(a_lo: F, a_hi: F, k_lo: F, k_hi: F, depth: int = 0):
        nonlocal micro_boxes
        assert depth < 24
        al, ah, kh = q(a_lo), q(a_hi), q(k_hi)
        t_hi = q("0.66") * iv.exp(kh / al) / al
        # Evaluate pack(ah, t_hi) safely via its exact Taylor series upper bound when t_hi > 0
        if is_lt(kh + pack(ah, t_hi), q("0.898")):
            micro_boxes += 1
            return
        if (a_hi - a_lo) / a_lo >= (k_hi - k_lo):
            mid = (a_lo + a_hi) / 2
            cover_micro(a_lo, mid, k_lo, k_hi, depth + 1)
            cover_micro(mid, a_hi, k_lo, k_hi, depth + 1)
        else:
            mid = (k_lo + k_hi) / 2
            cover_micro(a_lo, a_hi, k_lo, mid, depth + 1)
            cover_micro(a_lo, a_hi, mid, k_hi, depth + 1)

    cover_micro(A_MIN, A_MAX, F(0), F(468, 1000))
    print(f"CERTIFIED v_min = {show(v_min)}, micro_cost = {show(micro_cost)} < 0.898 ({micro_boxes} (A,K) boxes)")

    # Macroscopic far-pair bounds (both exact Cauchy factor > 1.31 and polynomial lower bound > 1.14)
    assert is_lt(y0, q("0.24"))
    assert is_gt(iv.mpf(2) * a * (iv.mpf(1) - y0) * (iv.log(iv.mpf(1) - y0) ** 2) / y0, q("1.31"))
    assert is_gt(iv.mpf(2) * q("0.66") * (iv.mpf(1) - y0) * (iv.mpf(1) + y0 / iv.mpf(2)) ** 2, q("1.14"))
    assert is_gt(iv.mpf(2) * a * iv.log(iv.mpf(2)) ** 2, q("2.7"))
    assert is_gt(a * iv.log(iv.mpf(2)), q("1.9"))

    # Discrete Gaussian Fourier variance error < 0.001 for all A >= 2.86
    w = iv.exp(-(iv.pi ** 2) * a)
    fourier_err = (
        iv.mpf(16) * (iv.pi ** 2) * (a / iv.mpf(2)) * w
        / (iv.mpf(1) - iv.mpf(4) * w)
        / (iv.mpf(1) - iv.mpf(2) * w / (iv.mpf(1) - w))
    )
    assert is_lt(fourier_err, q("0.001"))

    # Near-pair constants
    assert is_lt(iv.log(iv.mpf(1) + iv.exp(q("16.016") / a)), iv.mpf(7))
    assert is_lt(q("0.025") + iv.mpf(1) + q("0.06") + iv.mpf(6) / a, q("3.2"))
    assert is_lt(iv.mpf(1) / a, q("0.36"))
    assert is_lt(q("3.2") + q("0.36") + q("0.126") * iv.mpf(7) - q("0.871") * iv.mpf(40), iv.mpf(-20))
    assert is_lt(q("0.126") / iv.exp(iv.mpf(1)), q("0.047"))
    assert is_lt(q("0.047"), q("0.06"))
    assert is_lt(q("0.29") + iv.mpf(2) * q("0.018") + q("0.004"), q("1/3"))
    assert is_gt(iv.mpf(7) * q("0.29"), iv.mpf(2))
    assert is_lt(q("0.002") * iv.log(iv.exp(iv.mpf(1)) * q("1.001") / q("0.002")), q("0.025"))
    print("CERTIFIED exponents, macro, Fourier, and near-pair margins: PASS")


def certify_uniqueness_all_H_and_half_density():
    """Certify d/dx J_H(B_H(x)) < 0.99 on [0, 0.04] across ALL A = 2H in [2.86, 13],
    proving uniqueness of x_c(H) for every fixed p in [1 - e^{-2/13}, p_max].
    Combined with the analytic bound (< 0.001) for H >= 6, x_c(H) is unique on all (0, p_max].
    """
    uniq_boxes = 0

    def cover_uniq(a: F, b: F, lo_x: F, hi_x: F, depth: int = 0):
        nonlocal uniq_boxes
        assert depth < 40
        al, ah = q(a), q(b)
        xl, xh = q(lo_x), q(hi_x)
        # Lower tilt z_lo: E_{ah, z_lo}[J] < al - xh
        z_lo = q(guess_tilt(float(mp.mpf(ah.b)), float(mp.mpf((al - xh).a)))) - q("1e-7")
        Z1, T1, _ = sums(ah, z_lo)
        assert is_lt(T1, (al - xh) * Z1)
        # Upper tilt z_hi: E_{al, z_hi}[J] > ah - xl
        z_hi = q(guess_tilt(float(mp.mpf(al.a)), float(mp.mpf((ah - xl).b)))) + q("1e-7")
        Z2, T2, _ = sums(al, z_hi)
        assert is_gt(T2, (ah - xl) * Z2)
        # Upper bound on B on the box
        Z_lo, _, _ = sums(al, z_lo)
        B_up = iv.mpf(1) / Z_lo
        # Lower bound on Var(J) using pair (j0, j0 + 2) near the mean
        Z_hi, _, _ = sums(ah, z_hi)
        j0 = max(0, int(a) - 1)
        var_lo = (
            iv.mpf(4)
            * iv.exp(iv.mpf(2 * j0 + 2) * z_lo - iv.mpf(j0 * j0 + (j0 + 2) ** 2) / al)
            / (Z_hi * Z_hi)
        )
        # J'_H(B) <= A / (2 (1 - B)^2), B'(x) = B * (A - x) / Var(J) <= B * A / Var(J)
        deriv_up = (ah / (iv.mpf(2) * (iv.mpf(1) - B_up) ** 2)) * B_up * ah / var_lo
        if is_lt(deriv_up, q("0.99")):
            uniq_boxes += 1
            return
        mid = (a + b) / 2
        cover_uniq(a, mid, lo_x, hi_x, depth + 1)
        cover_uniq(mid, b, lo_x, hi_x, depth + 1)

    a = A_MIN
    while a < A_MAX:
        b = min(a + F(1, 20), A_MAX)
        cover_uniq(a, b, F(0), F(1, 25))
        a = b
    print(f"CERTIFIED uniqueness d/dx J_H(B_H(x)) < 0.99 on [2.86, 13] x [0, 0.04]: PASS ({uniq_boxes} boxes)")

    # Certify x_c(1 / ln 2) at p = 1/2 to 20 digits
    A = HALF_A
    lo_x, hi_x = iv.mpf(0), q("0.04")
    for _ in range(72):
        mid = (lo_x + hi_x) / iv.mpf(2)
        d = pack(A, point(A, A - mid)[0]) - mid
        if is_gt(d, iv.mpf(0)):
            lo_x = mid
        else:
            assert is_lt(d, iv.mpf(0))
            hi_x = mid
    xc_half = iv.mpf([lo_x.a, hi_x.b])
    assert is_gt(xc_half, q("0.0290543918664036185")) and is_lt(xc_half, q("0.0290543918664036187"))
    print("CERTIFIED x_c(1/ln 2) =", show(xc_half))

    # Certify representative half-density profile table
    for x_s in ("0", "0.01", "0.02", "0.03", "0.04", "0.08", "0.16", "0.25", "0.5", "0.75", "0.9", "1"):
        u = q(x_s)
        b_val, c_val, _ = point(A, A - u)
        px = pack(A, b_val) - u
        if x_s in ("0", "0.01", "0.02"):
            assert is_gt(px, iv.mpf(0))
        else:
            assert is_lt(px, iv.mpf(0))
        print(
            f"  half x={x_s:>4}: B={show(b_val, 8)} C={show(c_val, 8)} "
            f"K(B)={show(price(A, b_val), 8)} J(B)-x={show(px, 8)}"
        )

    # Packed-phase roots t_p(x) and conditional c-mass u(x)
    for x_s in ("0", "0.01", "0.02", "0.025"):
        u = q(x_s)
        if x_s != "0":
            lo_t, hi_t = q("1e-5"), q("0.04")
            for _ in range(75):
                mid = (lo_t + hi_t) / iv.mpf(2)
                if is_lt(pack(A, mid), u):
                    lo_t = mid
                else:
                    assert is_gt(pack(A, mid), u)
                    hi_t = mid
            t_val = iv.mpf([lo_t.a, hi_t.b])
        else:
            t_val = iv.mpf(0)
        c_cond = (iv.mpf(1) - t_val) * point(A, (A - u) / (iv.mpf(1) - t_val) - iv.mpf(1))[0]
        print(f"  packed x={x_s:>5}: t={show(t_val, 8)} u={show(c_cond, 8)} t+u={show(t_val + c_cond, 8)}")

    # Certify Table of (p, H, x_c(H), B(x_c), nu_typ(0)=nu_typ(1)) for p in [0.15, 0.50]
    expected_xc = {
        "0.15": ("4.476e-6", "4.477e-6"),
        "0.20": ("0.00010820", "0.00010821"),
        "0.25": ("0.00071290", "0.00071291"),
        "0.30": ("0.00246876", "0.00246878"),
        "0.35": ("0.00595165", "0.00595166"),
        "0.40": ("0.01149072", "0.01149073"),
        "0.45": ("0.01919579", "0.01919580"),
        "0.50": ("0.02905439", "0.02905440"),
    }
    print("CERTIFIED phase curve table (p, H, x_c(H), B(x_c), nu_typ(0)=nu_typ(1)):")
    for p_s, (lo_exp, hi_exp) in expected_xc.items():
        p_iv = q(p_s)
        H_iv = iv.mpf(-1) / iv.log(iv.mpf(1) - p_iv)
        A_iv = iv.mpf(2) * H_iv
        lo_x, hi_x = iv.mpf(0), q("0.04")
        for _ in range(56):
            mid = (lo_x + hi_x) / iv.mpf(2)
            d = pack(A_iv, point(A_iv, A_iv - mid)[0]) - mid
            if is_gt(d, iv.mpf(0)):
                lo_x = mid
            else:
                assert is_lt(d, iv.mpf(0))
                hi_x = mid
        xc_iv = iv.mpf([lo_x.a, hi_x.b])
        assert is_gt(xc_iv, q(lo_exp)) and is_lt(xc_iv, q(hi_exp))
        B_xc = point(A_iv, A_iv - xc_iv)[0]
        nu_end = point(A_iv, A_iv - iv.mpf(1))[0]
        print(
            f"  p={p_s}: H={show(H_iv, 7)} x_c={show(xc_iv, 7)} "
            f"B(x_c)={show(B_xc, 7)} nu(0)=nu(1)={show(nu_end, 7)}"
        )


def certify_scalar_walls():
    """Certify the printed v1 supply wall (H = 5.985915...) and extrapolated G at p = 1/2."""
    def old_G(a: iv.mpf) -> iv.mpf:
        return (
            q("1.04")
            * sum(iv.exp(-((a - iv.mpf(i)) ** 2) / a) for i in range(3))
            / iv.sqrt(iv.pi * a)
        )

    lo, hi = iv.mpf(10), iv.mpf(13)
    for _ in range(90):
        mid = (lo + hi) / iv.mpf(2)
        d = q("1.01") * old_G(mid) * mid - q("0.31") * q("0.00196")
        if is_gt(d, iv.mpf(0)):
            lo = mid
        else:
            assert is_lt(d, iv.mpf(0))
            hi = mid
    A_wall = iv.mpf([lo.a, hi.b])
    H_wall = A_wall / iv.mpf(2)
    p_wall = iv.mpf(1) - iv.exp(iv.mpf(-2) / A_wall)
    assert is_gt(H_wall, q("5.985915")) and is_lt(H_wall, q("5.985916"))
    nu_half = q("1.01") * old_G(HALF_A) / q("0.31")
    assert is_gt(nu_half, q("1.2488")) and is_lt(nu_half, q("1.2489"))
    print("CERTIFIED v1 supply wall: H =", show(H_wall, 12), "p =", show(p_wall, 12))
    print("CERTIFIED extrapolated v1 nu needed at p=1/2:", show(nu_half, 12))


def certify_finite_identities():
    """Exact finite checks: (1) annealed matching sum at n=34, k=7, d=5, p=1/2;
    (2) exact numerator-blocking inequality (524,288 ordered insertion comparisons)
    used in the sharper theta-interpolation transfer lemma.
    """
    def falling(n: int, j: int) -> int:
        return comb(n, j) * factorial(j)

    def mu_half(n: int, j: int) -> F:
        return F(comb(n, j), 2 ** comb(j, 2))

    def saddle_half(n: int, k: int, d: int) -> iv.mpf:
        assert k < n < d * k

        def calc(z: F):
            terms = [z ** i / F(factorial(i) * (2 ** comb(i, 2))) for i in range(1, d + 1)]
            return sum(terms), sum((i * k - n) * t for i, t in enumerate(terms, 1))

        lo, hi = F(0), F(100000)
        assert calc(hi)[1] > 0
        for _ in range(115):
            mid = (lo + hi) / 2
            if calc(mid)[1] < 0:
                lo = mid
            else:
                hi = mid
        z_iv = iv.mpf([q(lo).a, q(hi).b])
        Z_iv = sum(z_iv ** i / iv.mpf(factorial(i) * (2 ** comb(i, 2))) for i in range(1, d + 1))
        return iv.mpf(factorial(n)) / iv.mpf(factorial(k)) * (Z_iv ** k) / (z_iv ** n)

    n, k, d = 34, 7, 5
    cutoff = iv.mpf(1) / iv.log(iv.log(iv.mpf(n)))
    assert is_gt(q(mu_half(n, 7)), cutoff) and is_lt(q(mu_half(n, 8)), cutoff)
    w = {(i, j): saddle_half(n - 7 * i - 6 * j, k - i - j, d) for i in range(4) for j in range(4 - i)}

    def term(i: int, j: int) -> iv.mpf:
        coeff = (
            mu_half(n, 7) ** i
            * mu_half(n, 6) ** j
            * F(falling(n, 7 * i + 6 * j), falling(n, 7) ** i * falling(n, 6) ** j * factorial(i) * factorial(j))
        )
        return q(coeff) * w[i, j]

    ER = sum(term(i, j) for i, j in w)
    cov = sum(iv.mpf(7 * i + 6 * j) * term(i, j) for i, j in w) / iv.mpf(n) / ER
    print("CERTIFIED finite n=34, k=7, p=1/2: E[R] =", show(ER, 10), "annealed cov =", show(cov, 10))

    # Exhaustive exact rational check of the insertion domination inequality across all 2^8 x 2^8 list pairs
    menu = list(combinations(range(4), 2)) + [(2, 3, 4), (1, 3, 4)]
    N_lists = 1 << len(menu)
    masks = [sum(1 << v for v in label) for label in menu]
    weights = [F(i + 1, 4) for i in range(len(menu))]
    num = [[F(0)] * N_lists for _ in menu]
    den = [F(0)] * N_lists
    for s in range(N_lists):
        for t in range(N_lists):
            if (t & ~s) or bin(t).count("1") > 2:
                continue
            covered = 0
            wt = F(1)
            for i, m in enumerate(masks):
                if (t >> i) & 1:
                    if covered & m:
                        wt = F(0)
                        break
                    wt *= weights[i]
                    covered |= m
            if wt == 0:
                continue
            den[s] += wt
            if bin(t).count("1") < 2:
                for i, m in enumerate(masks):
                    if not (m & covered):
                        num[i][s] += wt * weights[i]
    tested = 0
    for i, m in enumerate(masks):
        for s in range(N_lists):
            for t in range(N_lists):
                factor = F(1)
                for j, u in enumerate(masks):
                    in_s = (s >> j) & 1
                    in_t = (t >> j) & 1
                    if (in_s and not in_t) or (in_t and not in_s and not (u & m)):
                        factor *= F(1) + weights[j]
                assert num[i][t] * den[s] <= num[i][s] * den[t] * factor
                tested += 1
    assert tested == 524288
    print("CERTIFIED numerator domination:", tested, "exact rational comparisons PASS")


def main():
    certify_continuum_boxes()
    certify_analytic_margins()
    certify_uniqueness_all_H_and_half_density()
    certify_scalar_walls()
    certify_finite_identities()
    print("ALL P-HALF BALL-ARITHMETIC CERTIFICATES PASSED.")


if __name__ == "__main__":
    main()
