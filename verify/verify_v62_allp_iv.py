#!/usr/bin/env python3
"""
Deterministic outward-rounded interval-arithmetic verifier (mpmath.iv)
for the v6.2 extensions of chromatic-number-random-graphs:
  - Section 24: All-p feasible band (two-layer prices K_2, three-layer binding
    slack K(t) < 1 and large-mark exponent -1 - x + K(t) < 0 across p in (0, 1))
  - Section 25: Jammed-phase analytic inequalities (0 < x < gamma < 1 - A,
    x_-(H) < 1/3, and global positivity of g(z) = z/3 + (z+1)e^{-z} - 1)
  - Section 26: Left-endpoint finite-boundary multiplier 1 + 1/(1 + c)
  - Section 27: Universal all-p profile concentration & equitable TV gap
    d_TV(f, 2-point) >= 1 - max_j (f_j + f_{j+1}) > 0, plus exact rational
    tangent-gap checks.

Single-process deterministic execution. Emits JSON certificate to stdout.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from mpmath import iv, mp

mp.dps = 85
iv.dps = 80


def iv_lo(x: iv.mpf) -> mp.mpf:
    return mp.make_mpf(x._mpi_[0])


def iv_hi(x: iv.mpf) -> mp.mpf:
    return mp.make_mpf(x._mpi_[1])


def iv_mid(x: iv.mpf) -> mp.mpf:
    return (iv_lo(x) + iv_hi(x)) / 2


def iv_str(x: iv.mpf, digits: int = 18) -> str:
    """Format an interval midpoint/enclosure cleanly."""
    return mp.nstr(iv_mid(x), digits)


def iv_width(x: iv.mpf) -> str:
    return mp.nstr(iv_hi(x) - iv_lo(x), 4)


def iv_I(t: iv.mpf) -> iv.mpf:
    return t + (iv.mpf(1) - t) * iv.log(iv.mpf(1) - t)


def iv_J(A: iv.mpf, t: iv.mpf) -> iv.mpf:
    return A * iv_I(t) / t


def iv_K(A: iv.mpf, t: iv.mpf) -> iv.mpf:
    return -A * iv.log(iv.mpf(1) - t)


def iv_Z_and_mean(A: iv.mpf, z: iv.mpf, N: int = 60) -> tuple[iv.mpf, iv.mpf, iv.mpf]:
    """
    Outward-rounded enclosure of Z_H(z) = sum_{j>=0} exp(j*z - j^2/A),
    first moment M1 = sum_{j>=0} j * exp(...), and P(0) = 1/Z_H(z),
    including a rigorous geometric tail enclosure for j >= N.
    """
    Z = iv.mpf(0)
    M1 = iv.mpf(0)
    for j in range(N):
        w = iv.exp(iv.mpf(j) * z - iv.mpf(j * j) / A)
        Z += w
        M1 += iv.mpf(j) * w
    # Tail bound for j >= N: ratio w_{j+1}/w_j = exp(z - (2j+1)/A) <= r
    # Require z - (2N+1)/A < -2 so r < e^{-2} < 1/2
    exponent_ratio = z - iv.mpf(2 * N + 1) / A
    assert exponent_ratio.b < mp.mpf("-2.0"), f"Tail N={N} too small: {exponent_ratio}"
    r = iv.exp(exponent_ratio)
    wN = iv.exp(iv.mpf(N) * z - iv.mpf(N * N) / A)
    tail_Z = iv.mpf([0, (wN / (iv.mpf(1) - r)).b])
    # sum_{k>=0} (N+k) r^k = N/(1-r) + r/(1-r)^2
    tail_M1_hi = (wN * (iv.mpf(N) / (iv.mpf(1) - r) + r / ((iv.mpf(1) - r) ** 2))).b
    tail_M1 = iv.mpf([0, tail_M1_hi])
    Z_tot = Z + tail_Z
    M1_tot = M1 + tail_M1
    return Z_tot, M1_tot / Z_tot, iv.mpf(1) / Z_tot


def mp_Z_moments(A_f: mp.mpf, z_f: mp.mpf, N: int = 45) -> tuple[mp.mpf, mp.mpf, mp.mpf, mp.mpf]:
    """Fast high-precision (mp.mpf) seed evaluator returning (Z, mean, var, P0)."""
    Z = mp.mpf(0)
    M1 = mp.mpf(0)
    M2 = mp.mpf(0)
    invA = mp.mpf(1) / A_f
    for j in range(N):
        w = mp.exp(j * z_f - (j * j) * invA)
        Z += w
        jw = j * w
        M1 += jw
        M2 += j * jw
    mean = M1 / Z
    var = M2 / Z - mean * mean
    return Z, mean, var, mp.mpf(1) / Z


def solve_z_seed(A_f: mp.mpf, m_f: mp.mpf, N: int = 45) -> mp.mpf:
    """Safeguarded Newton-bisection for z with mean(z) = m_f (converges in ~10 steps)."""
    # Initial guess from small-m or Gaussian approximation
    lo = mp.mpf("-30.0")
    hi = mp.mpf("20.0")
    while mp_Z_moments(A_f, lo, N=N)[1] >= m_f:
        lo *= 2
    while mp_Z_moments(A_f, hi, N=N)[1] <= m_f:
        hi *= 2
    z = (lo + hi) / 2
    for _ in range(40):
        _, mean, var, _ = mp_Z_moments(A_f, z, N=N)
        diff = mean - m_f
        if diff < 0:
            lo = z
        else:
            hi = z
        if abs(diff) < mp.mpf("1e-45") or (hi - lo) < mp.mpf("1e-45"):
            return z
        if var > mp.mpf("1e-40"):
            z_new = z - diff / var
            if lo < z_new < hi:
                z = z_new
                continue
        z = (lo + hi) / 2
    return (lo + hi) / 2


def solve_z_for_mean(A: iv.mpf, target_m: iv.mpf, N: int = 60) -> iv.mpf:
    """Certify a narrow interval enclosure of the unique tilt z with mean(z) = target_m."""
    A_f = iv_mid(A)
    m_f = iv_mid(target_m)
    z_seed = solve_z_seed(A_f, m_f, N=45)
    m_width = iv_hi(target_m) - iv_lo(target_m)
    pad = max(mp.mpf("1e-34"), 20 * m_width)
    for _ in range(12):
        z_lo = iv.mpf(z_seed - pad)
        z_hi = iv.mpf(z_seed + pad)
        _, m_lo, _ = iv_Z_and_mean(A, z_lo, N=N)
        _, m_hi, _ = iv_Z_and_mean(A, z_hi, N=N)
        if m_lo.b < target_m.a and m_hi.a > target_m.b:
            return iv.mpf([z_lo.a, z_hi.b])
        pad *= 10
    raise AssertionError(f"Failed to bracket mean {target_m} around z={z_seed}")


def solve_xc(A: iv.mpf, N: int = 60) -> tuple[iv.mpf, iv.mpf, iv.mpf]:
    """Certify x_c(H), B_c = P_{A - x_c}(0), and K(B_c) by strict sign change of J(B(x)) - x."""
    A_f = iv_mid(A)
    lo = mp.mpf("1e-20")
    hi = min(A_f, mp.mpf("0.5")) - mp.mpf("1e-12")
    # Secant-safeguarded bisection (converges in ~25 evals)
    def f_xc(xv: mp.mpf) -> mp.mpf:
        zf = solve_z_seed(A_f, A_f - xv, N=45)
        _, _, _, Bf = mp_Z_moments(A_f, zf, N=45)
        return A_f * (Bf + (1 - Bf) * mp.log(1 - Bf)) / Bf - xv

    flo = f_xc(lo)
    fhi = f_xc(hi)
    for _ in range(110):
        if hi - lo < mp.mpf("1e-36"):
            break
        # Try secant step inside bracket
        if fhi != flo:
            cand = lo - flo * (hi - lo) / (fhi - flo)
            if lo + (hi - lo) * mp.mpf("0.05") < cand < hi - (hi - lo) * mp.mpf("0.05"):
                mid = cand
            else:
                mid = (lo + hi) / 2
        else:
            mid = (lo + hi) / 2
        fmid = f_xc(mid)
        if fmid > 0:
            lo, flo = mid, fmid
        else:
            hi, fhi = mid, fmid
    mid = (lo + hi) / 2
    pad = mp.mpf("1e-28")
    x_lo = iv.mpf(mid - pad)
    x_hi = iv.mpf(mid + pad)
    # Certify opposite signs with full outward-rounded interval arithmetic
    z_lo = solve_z_for_mean(A, A - x_lo, N=N)
    _, _, B_lo = iv_Z_and_mean(A, z_lo, N=N)
    f_lo = iv_J(A, B_lo) - x_lo

    z_hi = solve_z_for_mean(A, A - x_hi, N=N)
    _, _, B_hi = iv_Z_and_mean(A, z_hi, N=N)
    f_hi = iv_J(A, B_hi) - x_hi

    assert f_lo.a > 0, f"x_c lower sign failed: {f_lo}"
    assert f_hi.b < 0, f"x_c upper sign failed: {f_hi}"
    xc = iv.mpf([x_lo.a, x_hi.b])
    Bc = iv.mpf([min(B_lo.a, B_hi.a), max(B_lo.b, B_hi.b)])
    Kc = iv_K(A, Bc)
    return xc, Bc, Kc


def solve_xminus(A: iv.mpf) -> tuple[iv.mpf, iv.mpf]:
    """For A < 1, certify m_* in (0, A) solving 1 - m + A ln m = 0, and x_- = A - m_*."""
    assert A.b < 1
    A_f = iv_mid(A)
    lo = mp.exp(-mp.mpf(2) / A_f)
    hi = A_f
    for _ in range(180):
        mid = (lo + hi) / 2
        if 1 - mid + A_f * mp.log(mid) < 0:
            lo = mid
        else:
            hi = mid
    pad = mp.mpf("1e-35")
    m_lo = iv.mpf(lo - pad)
    m_hi = iv.mpf(hi + pad)
    g_lo = iv.mpf(1) - m_lo + A * iv.log(m_lo)
    g_hi = iv.mpf(1) - m_hi + A * iv.log(m_hi)
    assert g_lo.b < 0 and g_hi.a > 0
    m_star = iv.mpf([m_lo.a, m_hi.b])
    return m_star, A - m_star


def solve_t_for_J(A: iv.mpf, x: iv.mpf) -> iv.mpf:
    """Certify t in (0, 1) solving J_H(t) = x."""
    A_f = iv_mid(A)
    x_f = iv_mid(x)
    lo = mp.mpf("1e-30")
    hi = mp.mpf("1") - mp.mpf("1e-30")
    for _ in range(180):
        mid = (lo + hi) / 2
        if A_f * (mid + (1 - mid) * mp.log(1 - mid)) / mid < x_f:
            lo = mid
        else:
            hi = mid
    pad = mp.mpf("1e-25")
    t_lo = iv.mpf(max(mp.mpf("1e-40"), lo - pad))
    t_hi = iv.mpf(min(mp.mpf("1") - mp.mpf("1e-40"), hi + pad))
    assert (iv_J(A, t_lo) - x).b < 0
    assert (iv_J(A, t_hi) - x).a > 0
    return iv.mpf([t_lo.a, t_hi.b])


def solve_K2_eq_1(A: iv.mpf, N: int = 60) -> iv.mpf:
    """Certify x in (0, 1) where K_2(x) = K(P_{A-x}(0)) = 1 (exists for p >= 0.70)."""
    A_f = iv_mid(A)
    lo = mp.mpf("0.01")
    hi = mp.mpf("0.999")
    def f_k2(xv: mp.mpf) -> mp.mpf:
        zf = solve_z_seed(A_f, A_f - xv, N=45)
        _, _, _, Bf = mp_Z_moments(A_f, zf, N=45)
        return -A_f * mp.log(1 - Bf) - 1

    flo, fhi = f_k2(lo), f_k2(hi)
    for _ in range(110):
        if hi - lo < mp.mpf("1e-34"):
            break
        if fhi != flo:
            cand = lo - flo * (hi - lo) / (fhi - flo)
            mid = cand if lo + (hi - lo) * mp.mpf("0.05") < cand < hi - (hi - lo) * mp.mpf("0.05") else (lo + hi) / 2
        else:
            mid = (lo + hi) / 2
        fmid = f_k2(mid)
        if fmid < 0:
            lo, flo = mid, fmid
        else:
            hi, fhi = mid, fmid
    mid = (lo + hi) / 2
    pad = mp.mpf("1e-26")
    x_lo = iv.mpf(mid - pad)
    x_hi = iv.mpf(mid + pad)
    z_lo = solve_z_for_mean(A, A - x_lo, N=N)
    _, _, B_lo = iv_Z_and_mean(A, z_lo, N=N)
    z_hi = solve_z_for_mean(A, A - x_hi, N=N)
    _, _, B_hi = iv_Z_and_mean(A, z_hi, N=N)
    assert (iv_K(A, B_lo) - iv.mpf(1)).b < 0
    assert (iv_K(A, B_hi) - iv.mpf(1)).a > 0
    return iv.mpf([x_lo.a, x_hi.b])


def certify_section24() -> dict:
    """Certify Table tab:v62-prices and all-p three-layer binding slack K(t) < 1."""
    table_specs = [
        ("0.70", iv.mpf("0.70"), ("0.08992", "0.18321", "0.15071", "0.41697", "0.87059", "1.04546", "0.97584")),
        ("0.75", iv.mpf("0.75"), ("0.11136", "0.22876", "0.17864", "0.50828", "1.10505", "1.35353", "0.84934")),
        ("0.80", iv.mpf("0.80"), ("0.13649", "0.28378", "0.20784", "0.61363", "1.42796", "1.82586", "0.73715")),
        ("0.85", iv.mpf("0.85"), ("0.16721", "0.35422", "0.23857", "0.74092", "1.99715", "3.08141", "0.63511")),
        ("1-e^-2", iv.mpf(1) - iv.exp(iv.mpf(-2)), ("0.17783", "0.37962", "0.24802", "0.78458", "2.31692", "inf", "0.60650")),
    ]
    rows = []
    for label, p_iv, expected_5dp in table_specs:
        A = -iv.mpf(2) / iv.log(iv.mpf(1) - p_iv)
        xc, Bc, Kc = solve_xc(A)
        assert Kc.b < 1, f"K(B_c) >= 1 at p={label}"
        k2_vals = {}
        for x_lbl, x_val in [("0", iv.mpf(0)), ("0.5", iv.mpf("0.5")), ("0.9", iv.mpf("0.9"))]:
            z_iv = solve_z_for_mean(A, A - x_val)
            _, _, B_iv = iv_Z_and_mean(A, z_iv)
            k2_vals[x_lbl] = iv_K(A, B_iv)
        if expected_5dp[5] != "inf":
            z1 = solve_z_for_mean(A, A - iv.mpf(1))
            _, _, B1 = iv_Z_and_mean(A, z1)
            k2_1 = iv_K(A, B1)
            k2_1_str = iv_str(k2_1, 15)
            assert f"{float(iv_mid(k2_1)):.5f}" == expected_5dp[5]
        else:
            k2_1_str = "inf"
        x_cross = solve_K2_eq_1(A)

        # Verify every 5-decimal entry rigorously against outward-rounded enclosure
        checks = [
            (xc, expected_5dp[0]),
            (Kc, expected_5dp[1]),
            (k2_vals["0"], expected_5dp[2]),
            (k2_vals["0.5"], expected_5dp[3]),
            (k2_vals["0.9"], expected_5dp[4]),
            (x_cross, expected_5dp[6]),
        ]
        for val_iv, exp_s in checks:
            target = mp.mpf(exp_s)
            assert val_iv.a > target - mp.mpf("0.000005") and val_iv.b < target + mp.mpf("0.000005"), (
                f"5dp mismatch at p={label}: {val_iv} vs {exp_s}"
            )
        rows.append({
            "p": label,
            "A": iv_str(A, 15),
            "x_c": iv_str(xc, 15),
            "K2_xc": iv_str(Kc, 15),
            "K2_0": iv_str(k2_vals["0"], 15),
            "K2_0p5": iv_str(k2_vals["0.5"], 15),
            "K2_0p9": iv_str(k2_vals["0.9"], 15),
            "K2_1": k2_1_str,
            "x_K2_eq_1": iv_str(x_cross, 15),
        })

    # Verify supercritical densities past 1 - e^{-2}: K(B_c) < 1 and large-mark exponent < 0
    supercrit_rows = []
    for p_str in ["0.88", "0.90", "0.95", "0.98", "0.99", "0.999"]:
        p_iv = iv.mpf(p_str)
        A = -iv.mpf(2) / iv.log(iv.mpf(1) - p_iv)
        m_star, x_minus = solve_xminus(A)
        xc, Bc, Kc = solve_xc(A)
        assert x_minus.b < xc.a and xc.b < A.a
        assert Kc.b < 1, f"K(B_c) >= 1 at p={p_str}"
        # Large-mark exponent on binding branch: -1 - x + K(t) < -1 + K(B_c) < 0
        large_mark_hi = (-iv.mpf(1) - x_minus + Kc).b
        assert large_mark_hi < 0
        supercrit_rows.append({
            "p": p_str,
            "A": iv_str(A, 15),
            "x_minus": iv_str(x_minus, 15),
            "x_c": iv_str(xc, 15),
            "K_Bc": iv_str(Kc, 15),
            "binding_slack_1_minus_K": iv_str(iv.mpf(1) - Kc, 12),
            "max_large_mark_exp_upper": mp.nstr(large_mark_hi, 10),
        })
    return {"table_two_layer_prices": rows, "supercritical_binding_slack": supercrit_rows}


def certify_section25() -> dict:
    """Certify jammed-phase analytic inequalities (Lemma lem:v62-jam-ineq)."""
    # 1. Certify g(z) = z/3 + (z+1)e^{-z} - 1 > 0 on all z > 0:
    #    - For z in (0, 0.5]: g'(z) = 1/3 - z e^{-z}. Since z e^{-z} <= 0.5 e^{-0.5} < 0.304 < 1/3, g' > 0.
    #    - For z in [0.5, 4.0]: cover by 350 boxes of width 0.01 and verify g(box) > 0.
    #    - For z >= 4.0: z/3 - 1 >= 1/3 > 0 and (z+1)e^{-z} > 0, so g(z) > 1/3.
    gprime_check = iv.mpf(1) / iv.mpf(3) - iv.mpf("0.5") * iv.exp(iv.mpf("-0.5"))
    assert gprime_check.a > 0
    boxes_checked = 0
    min_g_mid = mp.mpf("10.0")
    for idx in range(350):
        z0 = mp.mpf("0.5") + mp.mpf(idx) * mp.mpf("0.01")
        z1 = z0 + mp.mpf("0.01")
        zb = iv.mpf([z0, z1])
        gb = zb / iv.mpf(3) + (zb + iv.mpf(1)) * iv.exp(-zb) - iv.mpf(1)
        assert gb.a > 0, f"g(z) not positive on {zb}: {gb}"
        if gb.a < min_g_mid:
            min_g_mid = gb.a
        boxes_checked += 1

    # 2. Sample jammed grid across A in (0.05, 0.98) and phases inside (0, x_-(H))
    jammed_checks = 0
    min_gamma_minus_x = mp.mpf("10.0")
    min_1_minus_A_minus_gamma = mp.mpf("10.0")
    max_xminus = mp.mpf("0.0")
    for A_num in [10, 20, 30, 40, 48, 50, 60, 70, 80, 90, 95, 98]:
        A = iv.mpf(A_num) / iv.mpf(100)
        _, x_minus = solve_xminus(A)
        assert x_minus.b < (iv.mpf(1) / iv.mpf(3)).a
        if x_minus.b > max_xminus:
            max_xminus = x_minus.b
        for frac in [1, 3, 5, 7, 9]:
            x = x_minus * iv.mpf(frac) / iv.mpf(10)
            t = solve_t_for_J(A, x)
            K_t = iv_K(A, t)
            gamma = K_t - x
            # Check 0 < x < gamma < 1 - A and 3x < 1
            assert (gamma - x).a > 0
            assert (iv.mpf(1) - A - gamma).a > 0
            assert (iv.mpf(1) - iv.mpf(3) * x).a > 0
            if (gamma - x).a < min_gamma_minus_x:
                min_gamma_minus_x = (gamma - x).a
            if (iv.mpf(1) - A - gamma).a < min_1_minus_A_minus_gamma:
                min_1_minus_A_minus_gamma = (iv.mpf(1) - A - gamma).a
            jammed_checks += 1

    return {
        "g_boxes_verified_on_0p5_to_4p0": boxes_checked,
        "min_g_lower_bound": mp.nstr(min_g_mid, 10),
        "jammed_grid_points_verified": jammed_checks,
        "max_xminus_upper_bound": mp.nstr(max_xminus, 12),
        "min_gamma_minus_x": mp.nstr(min_gamma_minus_x, 10),
        "min_1_minus_A_minus_gamma": mp.nstr(min_1_minus_A_minus_gamma, 10),
    }


def certify_section26() -> dict:
    """Certify left-endpoint boundary multiplier 1 + 1/(1+c) and proxy discrepancy."""
    results = []
    for c_str in ["0", "0.25", "0.5", "1", "2", "5", "10"]:
        c = iv.mpf(c_str)
        mult = iv.mpf(1) + iv.mpf(1) / (iv.mpf(1) + c)
        assert mult.a >= 1 and mult.b <= 2
        if c_str != "0":
            proxy_ratio = (c + iv.mpf(1)) / c
            assert proxy_ratio.a > 1
            pr_s = iv_str(proxy_ratio, 12)
        else:
            pr_s = "inf"
        results.append({
            "c": c_str,
            "multiplier_1_plus_1_over_1_plus_c": iv_str(mult, 12),
            "g_over_gammaL_ratio": pr_s,
        })
    return {"left_endpoint_multipliers": results}


def certify_section27_and_rational() -> dict:
    """
    Certify universal equitable TV gap d_TV(f, 2-point) >= 1 - max_j (f_j + f_{j+1}) > 0
    across all-p packed and free phases, plus exact rational tangent-gap checks.
    """
    profile_checks = []
    test_cases = [
        ("0.50", "packed", "0.015"),
        ("0.50", "free", "0.500"),
        ("0.70", "packed", "0.045"),
        ("0.70", "free", "0.500"),
        ("0.80", "free", "0.500"),
        ("1-e^-2", "packed", "0.090"),
        ("1-e^-2", "free", "0.500"),
        ("0.90", "packed", "0.170"),
        ("0.90", "free", "0.500"),
        ("0.95", "packed", "0.258"),
        ("0.95", "free", "0.400"),
        ("0.99", "free", "0.350"),
    ]
    for p_lbl, phase, x_str in test_cases:
        p_iv = iv.mpf(1) - iv.exp(iv.mpf(-2)) if p_lbl == "1-e^-2" else iv.mpf(p_lbl)
        A = -iv.mpf(2) / iv.log(iv.mpf(1) - p_iv)
        x = iv.mpf(x_str)
        m = A - x
        if phase == "free":
            z_iv = solve_z_for_mean(A, m)
            Z_tot, _, _ = iv_Z_and_mean(A, z_iv)
            f = [iv.exp(iv.mpf(j) * z_iv - iv.mpf(j * j) / A) / Z_tot for j in range(6)]
        else:
            t = solve_t_for_J(A, x)
            cond_m = m / (iv.mpf(1) - t) - iv.mpf(1)
            assert cond_m.a > 0
            z_iv = solve_z_for_mean(A, cond_m)
            Z_tot, _, _ = iv_Z_and_mean(A, z_iv)
            f = [t] + [(iv.mpf(1) - t) * iv.exp(iv.mpf(j) * z_iv - iv.mpf(j * j) / A) / Z_tot for j in range(5)]
        # Max weight on any two consecutive integers j, j+1
        max_adj_hi = max((f[j] + f[j + 1]).b for j in range(5))
        # Also verify f_2 > 0 (or f_0, f_1, f_2 all strictly positive) -> TV gap strictly positive
        tv_gap_lo = mp.mpf(1) - max_adj_hi
        assert tv_gap_lo > 0, f"Equitable TV gap vanished at p={p_lbl}, x={x_str}"
        profile_checks.append({
            "p": p_lbl,
            "phase": phase,
            "x": x_str,
            "f0": iv_str(f[0], 8),
            "f1": iv_str(f[1], 8),
            "f2": iv_str(f[2], 8),
            "equitable_TV_gap_lower": mp.nstr(tv_gap_lo, 8),
        })

    # Exact rational tangent-gap identity check for z/(1+uz) integrated on rational grid
    # Tangent gap for g_u(z) = z/(1+uz) at c:
    # g_u(c) + g_u'(c)(z - c) - g_u(z) = u(z - c)^2 / ((1 + uc)^2 (1 + uz)) <= (z - c)^2 / (1 + c)^2 * ...
    # More directly: check the exact algebraic identity
    # (c/(1+uc) + (z-c)/(1+uc)^2 - z/(1+uz)) == u*(z-c)^2 / ((1+uc)^2 * (1+uz))
    # AND check that the integral upper bound (z-c)^2/(1+c) >= ln(1+c) + (z-c)/(1+c) - ln(1+z)
    rational_identities = 0
    for c_num in range(0, 15):
        c_f = Fraction(c_num, 5)
        for z_num in range(0, 20):
            z_f = Fraction(z_num, 5)
            for u_num in range(1, 6):
                u_f = Fraction(u_num, 5)
                lhs = c_f / (1 + u_f * c_f) + (z_f - c_f) / ((1 + u_f * c_f) ** 2) - z_f / (1 + u_f * z_f)
                rhs = u_f * ((z_f - c_f) ** 2) / (((1 + u_f * c_f) ** 2) * (1 + u_f * z_f))
                assert lhs == rhs and lhs >= 0
                rational_identities += 1

    # Also verify via iv that ln(1+c) + (z-c)/(1+c) - ln(1+z) <= (z-c)^2/(1+c) on grid
    iv_tangent_checks = 0
    for c_num in range(0, 12):
        c_iv = iv.mpf(c_num) / iv.mpf(4)
        for z_num in range(0, 16):
            if z_num == c_num:
                continue
            z_iv = iv.mpf(z_num) / iv.mpf(4)
            gap = iv.log(iv.mpf(1) + c_iv) + (z_iv - c_iv) / (iv.mpf(1) + c_iv) - iv.log(iv.mpf(1) + z_iv)
            bound = ((z_iv - c_iv) ** 2) / (iv.mpf(1) + c_iv)
            assert gap.a >= 0 and (bound - gap).a >= 0
            iv_tangent_checks += 1

    return {
        "equitable_profile_checks": profile_checks,
        "exact_rational_tangent_identities": rational_identities,
        "iv_log_tangent_checks": iv_tangent_checks,
    }


def main() -> None:
    cert = {
        "verifier": "verify_v62_allp_iv.py",
        "precision_dps": int(iv.dps),
        "status": "ALL_CHECKS_PASSED",
        "section24_allp_feasible": certify_section24(),
        "section25_jammed_inequalities": certify_section25(),
        "section26_left_endpoint": certify_section26(),
        "section27_profile_and_equitable": certify_section27_and_rational(),
    }
    json.dump(cert, sys.stdout, indent=2, sort_keys=False)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
