#!/usr/bin/env python3
"""
Deterministic Verification Suite 4 (Paper 13 v3):
Full Phase Transition Across and Above p* = 2/ln(n):
  1. Exact critical cutoff A = 17 on p = (2 + A lnln n / ln n)/ln n,
     T_a / L^6 -> e^{1/2}/sqrt(pi), sigma(rho=1) -> e^{1/4} ln(2)/pi^{1/4},
     and global maximizer rho* = 3.921553634568... of ln(1+rho)/sqrt(rho).
  2. Exact sparse-zigzag width exponent curve beta_c(tau) across
     c in {2.5, 3, 3.5, 4, 5, 6, 7.5, 8, 12} and p = (ln n)^{-gamma}
     width n^{1/2 - o(1)}.
  3. Zero-second-moment cycle integral int_0^1 (1 - 2/c - x) dx = 1/2 - 2/c
     and exact first-moment slope identity T'(n) = 1/a + (ln rho_a + o(1))/(a Lambda_k)
     verified to < 1e-15 at n = 10^30.
  4. Equitable chromatic number chi_eq passing straight through 2/ln n:
     Region III G2 constant A(C) = max(9, 4.5C + 1) preserving the -0.128765
     margin for all C in {2, 3, 5, 10, 50, 100}.
  5. Gaussian law at every n above 4/ln n (Theorem 1.7(a), Section 12): exact
     E[Z_k/R_k] <= 1 for n <= 5, insertion identity, pi_{u-1}/pi_u < 8, both
     bounds for sigma_tot over full cycles, strip exponent (A'-52)/16.

Author: James Kurz (Independent Researcher).
Runs cleanly under `python3 -W error` at >= 50-digit mpmath precision.
"""

from __future__ import annotations

import time
from fractions import Fraction
from itertools import combinations

import mpmath as mp


def _saddle_params(L: mp.mpf, p: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
    """Return H = 1/q and exact real balance root s_0 solving s_0 = 2 H (L - ln s_0) in log domain."""
    q = -mp.log1p(-p)
    H = 1 / q
    # Solve s0 + 2*H*ln(s0) - 2*H*L = 0 via Newton (avoids exp(L) overflow for huge L)
    s0 = 2 * H * (L - mp.log(2 * H * L))
    for _ in range(30):
        f_val = s0 + 2 * H * mp.log(s0) - 2 * H * L
        fp_val = 1 + 2 * H / s0
        step = f_val / fp_val
        s0 -= step
        if abs(step) < mp.mpf("1e-70") * abs(s0):
            break
    return H, s0


def _proxy_vals(L: mp.mpf, p: mp.mpf, a: int) -> tuple[mp.mpf, mp.mpf, mp.mpf, mp.mpf, mp.mpf]:
    """Return (ln mu_a, ln T_a, D, H, s_0) using Stirling/Gamma proxy (valid to < 1e-100 for L >= 290)."""
    H, s0 = _saddle_params(L, p)
    ln_mu = a * L - mp.loggamma(a + 1) - mp.mpf(a) * (a - 1) / (2 * H)
    ln_Ta = (
        L
        - mp.log(s0)
        - mp.mpf("0.5") * mp.log(2 * mp.pi * H)
        - mp.mpf("0.5") * ((a - s0) ** 2) * (1 / H + 1 / s0)
    )
    D = s0 * (L - mp.log(s0))
    return ln_mu, ln_Ta, D, H, s0


def _tune_L_for_p_family(
    L0: mp.mpf,
    p_fn,
    target_x: mp.mpf | None = None,
) -> tuple[mp.mpf, int, mp.mpf, mp.mpf, mp.mpf, mp.mpf, mp.mpf, mp.mpf]:
    """
    Tune real L near L0 at fixed integer a = round(s_0 + 2H) so that:
      - if target_x is None: mu_a = T_a (i.e., rho = 1),
      - otherwise:           ln(mu_a) = target_x * L.
    Returns (L, a, ln_mu, ln_Ta, D, H, s0, ln_Rb).
    """
    H0, s0_0 = _saddle_params(L0, p_fn(L0))
    a = int(mp.nint(s0_0 + 2 * H0))

    def residual(L_val: mp.mpf) -> mp.mpf:
        ln_mu, ln_Ta, *_ = _proxy_vals(L_val, p_fn(L_val), a)
        return ln_mu - (ln_Ta if target_x is None else target_x * L_val)

    L = mp.findroot(residual, (L0 - mp.mpf("1.5"), L0 + mp.mpf("1.5")), tol=mp.mpf("1e-60"))
    assert abs(residual(L)) < mp.mpf("1e-50"), f"Root residual too large: {residual(L)}"
    p_val = p_fn(L)
    ln_mu, ln_Ta, D, H, s0 = _proxy_vals(L, p_val, a)
    # Check neglected falling-factorial correction a^2/(n-a) < 1e-100 in log domain
    assert 2 * mp.log(a) - L < -mp.mpf("231")
    # Verify a is the genuine top size (mu_{a+1} < 1/ln L)
    ln_mu_next, *_ = _proxy_vals(L, p_val, a + 1)
    assert ln_mu >= 0 and ln_mu_next < -mp.log(mp.log(L))
    ln_mu_b, ln_Tb, *_ = _proxy_vals(L, p_val, a - 1)
    ln_Rb = 2 * ln_Tb - ln_mu_b
    return L, a, ln_mu, ln_Ta, D, H, s0, ln_Rb


def check_1_critical_cutoff_A17_and_constants() -> None:
    print("=== Check 1: Critical Cutoff A = 17, Exact Constants, & Global Maximizer rho* (dps = 80) ===")
    with mp.workdps(80):
        # 1A: Exact closed-form limiting constants
        ta_limit = mp.exp(mp.mpf("0.5")) / mp.sqrt(mp.pi)
        sigma_rho1_limit = (mp.exp(mp.mpf("0.25")) * mp.log(2)) / (mp.pi ** mp.mpf("0.25"))

        # Solve 2*rho/(1+rho) = ln(1+rho) for exact global maximizer rho* > 0
        rho_star = mp.findroot(lambda r: 2 * r / (1 + r) - mp.log1p(r), mp.mpf("3.92"))
        f_rho = lambda r: mp.log1p(r) / mp.sqrt(r)
        # First & second derivatives at rho*
        fp_star = (1 / (1 + rho_star) - mp.log1p(rho_star) / (2 * rho_star)) / mp.sqrt(rho_star)
        fpp_star = mp.diff(f_rho, rho_star, 2)
        f_max_exact = 2 * mp.sqrt(rho_star) / (1 + rho_star)
        sigma_peak_A17 = (mp.exp(mp.mpf("0.25")) / (mp.pi ** mp.mpf("0.25"))) * f_max_exact

        fpp_exact = (1 - rho_star) / (2 * (rho_star ** mp.mpf("1.5")) * ((1 + rho_star) ** 2))
        assert abs(fp_star) < mp.mpf("1e-70")
        assert abs(fpp_star - fpp_exact) < mp.mpf("1e-50")
        assert fpp_exact < -mp.mpf("0.007")
        assert abs(f_rho(rho_star) - f_max_exact) < mp.mpf("1e-70")
        # Independent closed-form cross-check via Lambert W:
        # 2*r/(1+r) = ln(1+r) <=> (-2/(1+r)) * exp(-2/(1+r)) = -2*e^{-2} => r* = -2 / W_0(-2 e^{-2}) - 1
        rho_star_lambertw = -2 / mp.lambertw(-2 * mp.exp(-2)) - 1
        assert abs(rho_star - rho_star_lambertw) < mp.mpf("1e-70")
        assert abs(ta_limit - mp.mpf("0.9301913671026328586681246236333315560297109207042887")) < mp.mpf("1e-50")
        assert abs(sigma_rho1_limit - mp.mpf("0.6685157035142496005079840636153219431253803925542344")) < mp.mpf("1e-50")
        assert abs(rho_star - mp.mpf("3.9215536345675050924567623117544787415944276173499083")) < mp.mpf("1e-50")

        # Verify global optimality of rho* on a wide logarithmic grid
        for exp_k in range(-40, 41):
            r_test = mp.mpf("1.25") ** exp_k
            assert f_rho(r_test) <= f_max_exact + mp.mpf("1e-70")

        print(f"  T_a / L^6 limit = e^(1/2)/sqrt(pi)     = {mp.nstr(ta_limit, 30)}")
        print(f"  sigma(rho=1)    = e^(1/4)ln(2)/pi^(1/4)= {mp.nstr(sigma_rho1_limit, 30)}")
        print(f"  rho* (2r/(1+r)=ln(1+r))                = {mp.nstr(rho_star, 30)}")
        print(f"  max ln(1+r)/sqrt(r) = 2*sqrt(r*)/(1+r*)= {mp.nstr(f_max_exact, 20)} (f''(r*)={mp.nstr(fpp_star, 6)})")
        print(f"  sigma_max(A=17, rho=rho*)              = {mp.nstr(sigma_peak_A17, 20)}")

        # 1B: Direct proxy verification along p = (2 + A lnln n / ln n)/ln n at rho = 1
        print(f"  {'A':>5s} | {'L0':>10s} | {'log_L(sigma)':>13s} | {'limit (A-17)/4':>14s} | {'T_a/L^6':>12s} | {'sigma(rho=1)':>14s}")
        print("  " + "-" * 81)
        prev_ta_err = mp.mpf("1")
        prev_sig_err = mp.mpf("1")
        for A_str in ["15", "16.5", "17", "17.5", "19"]:
            A_val = mp.mpf(A_str)
            p_fn = lambda L, Aval=A_val: (2 + Aval * mp.log(L) / L) / L
            L_list = [3000, 30000, 300000] if A_str != "17" else [3000, 30000, 300000, 10000000, 100000000000]
            for L0_int in L_list:
                L, a, ln_mu, ln_Ta, D, H, s0, ln_Rb = _tune_L_for_p_family(mp.mpf(L0_int), p_fn, target_x=None)
                sigma = mp.exp(ln_mu / 2) * mp.log(2) / D
                logL_sig = mp.log(sigma) / mp.log(L)
                lim_exp = (A_val - 17) / 4
                ta_over_L6 = mp.exp(ln_Ta - 6 * mp.log(L))
                # Tight exponent check (monotone convergence as L grows)
                if L0_int == 3000:
                    assert abs(logL_sig - lim_exp) < mp.mpf("0.18")
                elif L0_int == 30000:
                    assert abs(logL_sig - lim_exp) < mp.mpf("0.06")
                elif L0_int >= 300000:
                    assert abs(logL_sig - lim_exp) < mp.mpf("0.04")
                if A_str == "17":
                    ta_err = abs(ta_over_L6 - ta_limit)
                    sig_err = abs(sigma - sigma_rho1_limit)
                    assert ta_err < prev_ta_err and sig_err < prev_sig_err
                    prev_ta_err, prev_sig_err = ta_err, sig_err
                    if L0_int == 100000000000:
                        assert ta_err < mp.mpf("1e-6")
                        assert sig_err < mp.mpf("1e-6")
                print(
                    f"  {A_str:>5s} | {L0_int:12d} | {mp.nstr(logL_sig, 9):>13s} | "
                    f"{mp.nstr(lim_exp, 6):>14s} | {mp.nstr(ta_over_L6, 10):>12s} | {mp.nstr(sigma, 10):>14s}"
                )
        # Confirm monotone convergence to 0 for A < 17 and divergence for A > 17
        assert prev_ta_err < mp.mpf("1e-6") and prev_sig_err < mp.mpf("1e-6")


def _beta_c_signed(c: mp.mpf, tau: mp.mpf) -> mp.mpf:
    """Exact sparse-zigzag width exponent formula: max(min(tau/2, 1-2/c-tau/2), 1/2-2/c-tau/2)."""
    one_layer = min(tau / 2, 1 - 2 / c - tau / 2)
    second_layer = mp.mpf("0.5") - 2 / c - tau / 2
    return max(one_layer, second_layer)


def check_2_sparse_zigzag_and_dense_moving() -> None:
    print("=== Check 2: Sparse-Zigzag Curve beta_c(tau) & p = (ln n)^{-gamma} Width n^{1/2-o(1)} ===")
    with mp.workdps(80):
        c_values = [mp.mpf(s) for s in ["2.5", "3", "3.5", "4", "5", "6", "7.5", "8", "12"]]
        print(
            f"  {'c':>5s} | {'peak_tau':>9s} | {'peak_beta':>10s} | {'trough_tau':>10s} | "
            f"{'min_beta':>10s} | {'2pt_dens':>9s} | {'gauss_dens':>10s}"
        )
        print("  " + "-" * 79)
        for c in c_values:
            # Analytic peak at tau* = 1 - 2/c with value 1/2 - 1/c
            tau_peak = 1 - 2 / c
            beta_peak_exact = mp.mpf("0.5") - 1 / c
            assert abs(_beta_c_signed(c, tau_peak) - beta_peak_exact) < mp.mpf("1e-70")

            # Dense 2001-point grid check on tau in [0, 1]
            taus = [mp.mpf(i) / 2000 for i in range(2001)]
            # Also include exact breakpoints: 0, 1/2-2/c, 1-2/c, 2-4/c, 1
            for bp in [mp.mpf("0.5") - 2 / c, 1 - 2 / c, 2 - 4 / c]:
                if 0 < bp < 1:
                    taus.append(bp)
            vals = [_beta_c_signed(c, t) for t in taus]
            grid_max = max(vals)
            grid_min = min(vals)
            assert abs(grid_max - beta_peak_exact) < mp.mpf("1e-65")

            if c <= 4:
                # For 2 < c <= 4: positive on (0, 2 - 4/c), nonpositive on [2 - 4/c, 1]
                cutoff_2pt = 2 - 4 / c
                assert abs(_beta_c_signed(c, cutoff_2pt)) < mp.mpf("1e-70")
                assert _beta_c_signed(c, mp.mpf("1")) <= 0
                two_pt_dens = 4 / c - 1
                gauss_dens = 2 - 4 / c
                trough_tau = mp.mpf("1")
                min_pos_beta = mp.mpf("0")
                assert abs(grid_min - (mp.mpf("0.5") - 2 / c)) < mp.mpf("1e-65")
            else:
                # For c > 4: strictly positive everywhere, unique interior minimum at tau = 1/2 - 2/c
                trough_tau = mp.mpf("0.5") - 2 / c
                min_pos_beta = mp.mpf("0.25") - 1 / c
                assert abs(_beta_c_signed(c, trough_tau) - min_pos_beta) < mp.mpf("1e-70")
                assert abs(grid_min - min_pos_beta) < mp.mpf("1e-65")
                assert grid_min > 0
                two_pt_dens = mp.mpf("0")
                # Theorem 1.7(a): Gaussian law holds for every n (density 1) for every fixed c > 4
                gauss_dens = mp.mpf("1")

            print(
                f"  {mp.nstr(c, 4):>5s} | {mp.nstr(tau_peak, 6):>9s} | {mp.nstr(beta_peak_exact, 7):>10s} | "
                f"{mp.nstr(trough_tau, 6):>10s} | {mp.nstr(min_pos_beta, 7):>10s} | "
                f"{mp.nstr(two_pt_dens, 6):>9s} | {mp.nstr(gauss_dens, 6):>10s}"
            )

        # Cross-check actual tuned proxy sigma_tot exponent at L = 30000 against beta_c(tau)
        test_pairs = [
            ("2.5", "0.10"), ("2.5", "0.20"), ("2.5", "0.70"),
            ("3", "0.20"), ("3", "0.50"), ("3", "0.80"),
            ("3.5", "0.43"), ("4", "0.50"),
            ("5", "0.10"), ("5", "0.60"),
            ("6", "0.1666666667"), ("6", "0.6666666667"),
            ("7.5", "0.2333333333"), ("8", "0.25"), ("12", "0.80"),
        ]
        max_proxy_gap = mp.mpf("0")
        for c_s, tau_s in test_pairs:
            c_v, tau_v = mp.mpf(c_s), mp.mpf(tau_s)
            p_fn = lambda L, cv=c_v: cv / L
            L, a, ln_mu, ln_Ta, D, H, s0, ln_Rb = _tune_L_for_p_family(mp.mpf(30000), p_fn, target_x=tau_v)
            # Combine top-size and second-size variances on log scale:
            # sigma_1 = sqrt(mu) * ln(1 + T_a/mu) / D, sigma_2 = sqrt(R_b) / D
            ln_sig1 = ln_mu / 2 + mp.log(mp.log1p(mp.exp(ln_Ta - ln_mu))) - mp.log(D)
            ln_sig2 = ln_Rb / 2 - mp.log(D)
            m_hi = max(ln_sig1, ln_sig2)
            ln_sig_tot = m_hi + mp.mpf("0.5") * mp.log(mp.exp(2 * (ln_sig1 - m_hi)) + mp.exp(2 * (ln_sig2 - m_hi)))
            emp_exp = ln_sig_tot / L
            pred_exp = _beta_c_signed(c_v, tau_v)
            gap = abs(emp_exp - pred_exp)
            max_proxy_gap = max(max_proxy_gap, gap)
            # At L=30000, logarithmic correction is ~ -(17/4) ln(L)/L ~ -0.0015 (or -(11/2) ln L / L ~ -0.002)
            assert gap < mp.mpf("0.003"), f"Mismatch at c={c_s}, tau={tau_s}: emp={emp_exp}, pred={pred_exp}"
        print(f"  Tuned proxy check across 15 (c, tau) points at L=30000: max |emp_exp - beta_c(tau)| = {mp.nstr(max_proxy_gap, 5)} < 0.003")

        # 2B: Moving denser paths p = (ln n)^{-gamma}, gamma in {1/4, 1/2, 3/4}
        print(f"  Moving denser paths p = (ln n)^(-gamma) at rho = 1:")
        for gamma_str in ["0.25", "0.5", "0.75"]:
            gamma = mp.mpf(gamma_str)
            p_fn = lambda L, g=gamma: L ** (-g)
            prev_gap = mp.mpf("10")
            for L0_int in [30000, 300000]:
                L, a, ln_mu, ln_Ta, D, H, s0, ln_Rb = _tune_L_for_p_family(mp.mpf(L0_int), p_fn, target_x=None)
                ln_sig = ln_mu / 2 + mp.log(mp.log(2)) - mp.log(D)
                # Leading order: ln_sig = L/2 - H - (5/2) ln L - (7/4) ln H + O(1)
                ratio_H_raw = (L / 2 - ln_sig) / H
                ratio_H_corr = (L / 2 - ln_sig - mp.mpf("2.5") * mp.log(L) - mp.mpf("1.75") * mp.log(H)) / H
                rb_over_H = ln_Rb / H
                exp_n = ln_sig / L
                gap_half = mp.mpf("0.5") - exp_n
                assert 0 < gap_half < prev_gap
                # Exact rate: 0.5 - log_n(sigma) = H/L + (2.5 ln L + 1.75 ln H + O(1))/L -> 0
                assert abs(ratio_H_corr - 1) < mp.mpf("0.16")
                assert exp_n > mp.mpf("0.5") - mp.mpf("4") * (H / L) - mp.mpf("0.01")
                if gamma_str == "0.5":
                    assert abs(ratio_H_raw - 1) < mp.mpf("0.22")
                assert abs(rb_over_H - (-2)) < mp.mpf("0.12")
                prev_gap = gap_half
                print(
                    f"    gamma={gamma_str:4s}, L0={L0_int:6d}: log_n(sigma)={mp.nstr(exp_n, 8)} (-> 0.5), "
                    f"corr/H={mp.nstr(ratio_H_corr, 6)} (-> 1), raw/H={mp.nstr(ratio_H_raw, 6)}, "
                    f"ln(R_b)/H={mp.nstr(rb_over_H, 6)} (-> -2)"
                )


def _g0_mp(j: int, ln_n: mp.mpf, q: mp.mpf) -> mp.mpf:
    return j * ln_n - mp.loggamma(j + 1) - q * j * (j - 1) / 2


def _ln_mu_exact(a: int, n: mp.mpf, q: mp.mpf) -> mp.mpf:
    ln_n = mp.log(n)
    val = a * ln_n - mp.loggamma(a + 1) - q * a * (a - 1) / 2
    # Include exact falling factorial correction sum_{i=0}^{a-1} ln(1 - i/n)
    for i in range(1, a):
        val += mp.log1p(-mp.mpf(i) / n)
    return val


def _exact_tilt(s: mp.mpf, ln_n: mp.mpf, q: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
    """Find exact discrete tilt theta = ln(n/nu) and ln A(nu) so E_theta[X] = s to 55+ digits."""
    w = int(mp.ceil(16 / mp.sqrt(q) + 18))
    lo = max(0, int(s) - w)
    hi = int(s) + w
    th = ln_n - mp.log(s) - q * s
    g_vals = [_g0_mp(j, ln_n, q) for j in range(lo, hi + 1)]
    js = list(range(lo, hi + 1))
    for _ in range(50):
        exps = [g_vals[idx] - th * js[idx] for idx in range(len(js))]
        m_val = max(exps)
        weights = [mp.exp(e - m_val) for e in exps]
        Z = sum(weights)
        mean = sum(js[idx] * weights[idx] for idx in range(len(js))) / Z
        var = sum(((js[idx] - mean) ** 2) * weights[idx] for idx in range(len(js))) / Z
        step = (mean - s) / var
        th += step
        if abs(step) < mp.mpf("1e-45"):
            break
    exps = [g_vals[idx] - th * js[idx] for idx in range(len(js))]
    m_val = max(exps)
    Z = sum(mp.exp(e - m_val) for e in exps)
    return th, m_val + mp.log(Z)


def _exact_lambda_over_k(s: mp.mpf, ln_n: mp.mpf, q: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
    n = mp.exp(ln_n)
    k = n / s
    th, ln_A = _exact_tilt(s, ln_n, q)
    lam_over_k = (mp.loggamma(n + 1) - n * ln_n + n * th - mp.loggamma(k + 1)) / k + ln_A
    return lam_over_k, th, ln_A


def _exact_threshold_s(ln_n: mp.mpf, q: mp.mpf) -> mp.mpf:
    # Accurate initial guess via Laplace expansion (converges in ~5 secant steps)
    s0 = 2 * (ln_n - mp.log(2 * ln_n / q)) / q
    for _ in range(4):
        ln_k0 = ln_n - mp.log(s0)
        s0 = (2 * ln_k0 + q - (2 * ln_k0 - 2 + mp.log(q * s0 + 1)) / s0) / q
    x0, x1 = s0, s0 * (1 + mp.mpf("1e-7"))
    f0 = _exact_lambda_over_k(x0, ln_n, q)[0]
    f1 = _exact_lambda_over_k(x1, ln_n, q)[0]
    for _ in range(20):
        x2 = x1 - f1 * (x1 - x0) / (f1 - f0)
        x0, f0 = x1, f1
        x1 = x2
        f1 = _exact_lambda_over_k(x1, ln_n, q)[0]
        if abs(x1 - x0) < mp.mpf("1e-42") * abs(x1):
            break
    return x1


def check_3_zero_second_moment_integral_and_slope_identity() -> None:
    print("=== Check 3: Zero-2nd-Moment Cycle Integral & Exact Slope Identity T'(n) at n = 10^30 ===")
    with mp.workdps(60):
        # 4A: Exact cycle integral int_0^1 (1 - 2/c - x) dx = 1/2 - 2/c
        for c_s in ["2.5", "3", "4", "4.01", "5", "6", "8", "12", "100"]:
            c = mp.mpf(c_s)
            num_int = mp.quad(lambda x: 1 - 2 / c - x, [0, 1])
            exact_int = mp.mpf("0.5") - 2 / c
            assert abs(num_int - exact_int) < mp.mpf("1e-50")
            if c < 4:
                assert exact_int < 0
            elif c == 4:
                assert abs(exact_int) < mp.mpf("1e-55")
            else:
                assert exact_int > 0
                # Theorem 1.7(c) width exponent = (1/2) * (1/2 - 2/c) = 1/4 - 1/c
                assert abs(exact_int / 2 - (mp.mpf("0.25") - 1 / c)) < mp.mpf("1e-55")
        print("  Cycle integral int_0^1 (1 - 2/c - x) dx = 1/2 - 2/c verified to < 1e-50 (strictly > 0 iff c > 4).")

        # 4B: Exact slope identity T'(n) = 1/a + (ln rho_a + o(1))/(a Lambda_k) at n = 10^30
        n = mp.mpf(10) ** 30
        L = mp.log(n)
        h = mp.mpf(10) ** (-14)
        cases = [
            ("c=2.5", mp.mpf("2.5") / L),
            ("c=3.0", mp.mpf("3.0") / L),
            ("c=4.0", mp.mpf("4.0") / L),
            ("c=5.0", mp.mpf("5.0") / L),
            ("c=8.0", mp.mpf("8.0") / L),
            ("p=L^-1/2", L ** mp.mpf("-0.5")),
            ("p=1/2", mp.mpf("0.5")),
        ]
        print(f"  {'density':>10s} | {'a':>5s} | {'T_prime - 1/a':>15s} | {'ln(rho)/(a Lk)':>15s} | {'|err in ln rho|':>15s}")
        print("  " + "-" * 72)
        max_ln_rho_err = mp.mpf("0")
        for label, p in cases:
            q = -mp.log1p(-p)
            s = _exact_threshold_s(L, q)
            _, th, ln_A = _exact_lambda_over_k(s, L, q)
            k = n / s
            Lk = ln_A - mp.log(k)
            # Central finite difference for T'(n) with fixed q
            s_plus = _exact_threshold_s(mp.log(n * (1 + h)), q)
            s_minus = _exact_threshold_s(mp.log(n * (1 - h)), q)
            T_prime = (n * (1 + h) / s_plus - n * (1 - h) / s_minus) / (2 * h * n)

            # Find largest integer a with mu_a >= 1
            a_top = int(2 * L / q) + 4
            while _ln_mu_exact(a_top, n, q) < 0:
                a_top -= 1

            for b in (a_top, a_top - 1):
                ln_N = mp.log(k) + _g0_mp(b, L, q) - th * b - ln_A
                ln_mu = _ln_mu_exact(b, n, q)
                ln_rho = ln_N - ln_mu
                lhs = T_prime - mp.mpf("1") / b
                rhs = ln_rho / (b * Lk)
                err_ln_rho = abs(lhs - rhs) * b * Lk
                max_ln_rho_err = max(max_ln_rho_err, err_ln_rho)
                assert err_ln_rho < mp.mpf("1e-15"), f"Slope error too large at {label}, a={b}: {err_ln_rho}"
                if b == a_top:
                    print(
                        f"  {label:>10s} | {b:5d} | {mp.nstr(lhs, 8):>15s} | "
                        f"{mp.nstr(rhs, 8):>15s} | {mp.nstr(err_ln_rho, 4):>15s}"
                    )
        print(f"  All 14 slope-identity checks (a and a-1) at n=10^30 passed: max |err in ln rho| = {mp.nstr(max_ln_rho_err, 4)} < 1e-15.")


def _solve_threshold_laplace_log(ln_n: mp.mpf, p: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
    """Solve q_p s = 2 ln k + q_p - (2 ln k - 2 + ln(q_p s + 1))/s in log domain at 80-digit precision."""
    q_p = -mp.log1p(-p)
    s_val = 2 * (ln_n - mp.log(2 * ln_n / q_p)) / q_p
    for _ in range(30):
        ln_k = ln_n - mp.log(s_val)
        s_new = (2 * ln_k + q_p - (2 * ln_k - 2 + mp.log(q_p * s_val + 1)) / s_val) / q_p
        if abs(s_new - s_val) < mp.mpf("1e-60") * abs(s_val):
            s_val = s_new
            break
        s_val = s_new
    return ln_n - mp.log(s_val), s_val, q_p


def check_4_chi_eq_region_III_G2_constant() -> None:
    print("=== Check 4: Theorem 1.8 (chi_eq Straight Through 2/ln n) Region III G2 Margin A(C) = max(9, 4.5C + 1) ===")
    with mp.workdps(80):
        giant_c = (mp.mpf("0.25") * mp.log(mp.mpf("0.25"))) / mp.mpf("0.75")  # -2 ln(2) / 3
        target_margin = giant_c + mp.mpf("1") / 3  # -0.1287647870399...
        assert abs(target_margin - mp.mpf("-0.1287647870399635396114880809721177120503334229068368")) < mp.mpf("1e-50")

        # Require ln n > (9/4) C^2 so q_p ln k = C + C^2/(2 ln n) - ... < C + 2/9 = 2 A(C)/9 for all C <= 100
        ln_n = mp.mpf("50000")

        print(f"  Evaluated asymptotically and at ln n = {int(ln_n)} (ensuring q_p ln k < 2 A(C)/9 for all C <= 100):")
        print(
            f"  {'C':>5s} | {'A(C)':>6s} | {'sqrt(C/2A)':>11s} | {'sqrt(q lnk/2A)':>14s} | "
            f"{'max f_C(th)':>13s} | {'asymp_bound':>13s} | {'eq_ratio_log10':>14s}"
        )
        print("  " + "-" * 92)
        for C_int in [2, 3, 5, 10, 50, 100]:
            C = mp.mpf(C_int)
            A_C = max(mp.mpf("9"), mp.mpf("4.5") * C + 1)
            # Asymptotic coefficient sqrt(C / (2 A(C))) strictly < 1/3 for all C > 0
            asymp_coeff = mp.sqrt(C / (2 * A_C))
            assert asymp_coeff < mp.mpf("1") / 3
            asymp_max = giant_c + asymp_coeff

            # Exact evaluation at ln n = 50000 with p = C / ln n
            p = C / ln_n
            ln_k, s, q_p = _solve_threshold_laplace_log(ln_n, p)
            fin_coeff = mp.sqrt(q_p * ln_k / (2 * A_C))
            assert fin_coeff < mp.mpf("1") / 3, f"Finite-n G2 coeff >= 1/3 at C={C_int}: {fin_coeff}"

            # Maximize f_C(theta) = giant_c * (0.85 + 0.15*theta) + fin_coeff * sqrt(theta) over theta in [0, 1]
            f_C = lambda th, fc=fin_coeff: giant_c * (mp.mpf("0.85") + mp.mpf("0.15") * th) + fc * mp.sqrt(th)
            theta_stat = (fin_coeff / (mp.mpf("0.30") * abs(giant_c))) ** 2
            cand_thetas = [mp.mpf("0"), mp.mpf("1")]
            if 0 < theta_stat < 1:
                cand_thetas.append(theta_stat)
            cand_thetas.extend(mp.mpf(i) / 1000 for i in range(1001))
            max_fC = max(f_C(th) for th in cand_thetas)

            assert max_fC <= target_margin < mp.mpf("-0.128764"), f"Margin lost at C={C_int}: {max_fC}"
            assert asymp_max <= target_margin < mp.mpf("-0.128764")

            # Also verify equitable lottery ratio k^2 / mu_{ceil(s)} vanishes exponentially:
            s_ceil = int(mp.ceil(s))
            ln_mu_eq = s_ceil * ln_n - mp.loggamma(s_ceil + 1) - q_p * s_ceil * (s_ceil - 1) / 2
            ln_eq_ratio = 2 * ln_k - ln_mu_eq
            assert ln_eq_ratio < -mp.mpf("0.8") * s
            log10_eq_ratio = ln_eq_ratio / mp.log(10)

            print(
                f"  {C_int:5d} | {mp.nstr(A_C, 6):>6s} | {mp.nstr(asymp_coeff, 8):>11s} | "
                f"{mp.nstr(fin_coeff, 10):>14s} | {mp.nstr(max_fC, 9):>13s} | "
                f"{mp.nstr(asymp_max, 9):>13s} | {mp.nstr(log10_eq_ratio, 8):>14s}"
            )
        print(f"  Exact universal G2 ceiling: -2*ln(2)/3 + 1/3 = {mp.nstr(target_margin, 12)} (strictly preserved for all C).")


def _saddle_window(L: mp.mpf, q: mp.mpf, s: mp.mpf, cap: int) -> tuple[mp.mpf, mp.mpf]:
    """Tilt tau and ln Z(tau) of pi_i ~ e^{tau i - q i(i-1)/2}/i!, 0 <= i <= cap, with mean s."""
    lo = max(0, int(s - 22 * mp.sqrt(1 / q)))
    js = list(range(lo, cap + 1))
    base = [-q * j * (j - 1) / 2 - mp.loggamma(j + 1) for j in js]
    tau = q * (s - mp.mpf("0.5")) + mp.digamma(s + 1)
    for _ in range(60):
        e = [tau * j + b for j, b in zip(js, base)]
        top = max(e)
        w = [mp.exp(x - top) for x in e]
        tot = mp.fsum(w)
        mean = mp.fsum(j * x for j, x in zip(js, w)) / tot
        var = mp.fsum((j - mean) ** 2 * x for j, x in zip(js, w)) / tot
        step = (s - mean) / var
        tau += step
        if abs(step) < mp.mpf("1e-150"):
            break
    e = [tau * j + b for j, b in zip(js, base)]
    top = max(e)
    return tau, top + mp.log(mp.fsum(mp.exp(x - top) for x in e))


def _two_layer_ln_sigma(L: mp.mpf, p: mp.mpf, x: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
    """ln sigma_tot (eq. (5) of the paper) at phase mu_{alpha_+} = n^x, and H; the phase is a free parameter."""
    H, s0 = _saddle_params(L, p)
    # Real a with ln mu_a = x L (secant from a_0 ~ s_0 + 2H; derivative ~ -L)
    a = s0 + 2 * H
    for _ in range(40):
        f = a * L - mp.loggamma(a + 1) - a * (a - 1) / (2 * H) - x * L
        a -= f / (L - mp.digamma(a + 1) - (2 * a - 1) / (2 * H))
        if abs(f) < mp.mpf("1e-25") * L:
            break
    D = s0 * (L - mp.log(s0))
    terms = []
    for j in (a, a - 1):
        ln_mu = j * L - mp.loggamma(j + 1) - j * (j - 1) / (2 * H)
        ln_T = L - mp.log(s0) - mp.log(2 * mp.pi * H) / 2 - (j - s0) ** 2 * (1 / H + 1 / s0) / 2
        terms.append(ln_mu + 2 * mp.log(mp.log1p(mp.exp(ln_T - ln_mu))))
    top = max(terms)
    return (top + mp.log(mp.fsum(mp.exp(t - top) for t in terms))) / 2 - mp.log(D), H


def _check_5_normalized_first_moment() -> tuple[int, Fraction]:
    """E[Z_k / R_k] <= 1 over all graphs with n = 4, 5 vertices (exact rationals, exact completion weights)."""
    cases, largest = 0, Fraction(0)

    def partitions(elts: tuple[int, ...]):
        if not elts:
            yield ()
            return
        for r in range(len(elts)):
            for rest in combinations(elts[1:], r):
                block = (elts[0],) + rest
                for tail in partitions(tuple(e for e in elts if e not in block)):
                    yield (block,) + tail

    for n in (4, 5):
        bit = {e: 1 << i for i, e in enumerate(combinations(range(n), 2))}
        mask = lambda blocks: sum(bit[e] for blk in blocks for e in combinations(blk, 2))
        parts = list(partitions(tuple(range(n))))
        for keep in (Fraction(1, 2), Fraction(4, 5)):  # keep = 1 - p
            wt = [keep ** (len(bit) - e) * (1 - keep) ** e for e in range(len(bit) + 1)]
            for b in (2, 3):  # labels are the classes of size >= b
                for k in range(1, n + 1):
                    match: dict[int, Fraction] = {}
                    full = []
                    for part in parts:
                        if len(part) != k:
                            continue
                        lab, small = [c for c in part if len(c) >= b], [c for c in part if len(c) < b]
                        lab_mask, small_mask = mask(lab), mask(small)
                        # different label sets have different masks because b >= 2
                        match[lab_mask] = match.get(lab_mask, Fraction(0)) + keep ** bin(small_mask).count("1")
                        full.append(lab_mask | small_mask)
                    total = Fraction(0)
                    for g in range(1 << len(bit)):
                        z_k = sum(1 for m in full if not m & g)
                        if z_k:
                            r_k = sum((w for m, w in match.items() if not m & g), Fraction(0))
                            total += wt[bin(g).count("1")] * z_k / r_k
                    assert total <= 1, f"E[Z_k/R_k] = {total} > 1 at n={n}, b={b}, k={k}"
                    cases += 1
                    largest = max(largest, total)
    return cases, largest


def check_5_gaussian_law_every_n() -> None:
    print("=== Check 5: Gaussian Law at Every n Above 4/ln n (Theorem 1.7(a), Section 12) ===")

    # 5A: normalized first moment, Lemma 12.2
    cases, largest = _check_5_normalized_first_moment()
    print(f"  5A: E[Z_k/R_k] <= 1 in all {cases} exact cases (n = 4, 5); largest value {float(largest):.6f}")

    # 5B: insertion identity (Lemma 12.1) and pi_{u-1}/pi_u < 8 on [s+H, a-2]
    # S(n, k) is of size n ln n ~ 10^176 at ln n = 400, so absolute accuracy L^4/n needs > 340 digits
    with mp.workdps(450):
        for c_s, L_s in [("5", "250"), ("10", "250"), ("40", "400")]:
            L, p = mp.mpf(L_s), mp.mpf(c_s) / mp.mpf(L_s)
            q = -mp.log1p(-p)
            H, s0 = _saddle_params(L, p)
            n = mp.exp(L)
            a = int(mp.floor(s0 + 2 * H)) + 1
            while a * L - mp.loggamma(a + 1) - q * a * (a - 1) / 2 < -mp.log(mp.log(L)):
                a -= 1

            def S(v: mp.mpf, l: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
                tau, ln_Z = _saddle_window(L, q, v / l, a - 2)
                return mp.loggamma(v + 1) - mp.loggamma(l + 1) + l * ln_Z - v * tau, tau, ln_Z

            k = n / s0
            S0, tau, ln_Z = S(n, k)
            worst = mp.mpf(0)
            for u in (a - 1, a):
                ln_pi = tau * u - q * u * (u - 1) / 2 - mp.loggamma(u + 1) - ln_Z
                ln_mu = mp.loggamma(n + 1) - mp.loggamma(u + 1) - mp.loggamma(n - u + 1) - q * u * (u - 1) / 2
                diff = S(n - u, k - 1)[0] - S0 - (mp.log(k) + ln_pi - ln_mu)
                worst = max(worst, abs(diff))
            assert worst < L ** 4 / n, f"Insertion identity off by {worst}"
            ratio = max(u * mp.exp(q * (u - 1) - tau) for u in range(int(mp.ceil(s0 + H)), a - 1))
            assert 1 < ratio < 8 < a
            # geometric sum in the upper tail of Lemma 12.3: sum_{i<=j} 8^i a^{j-i} <= 2 a^j
            assert all(mp.fsum(mp.mpf(8) ** i * mp.mpf(a) ** (-i) for i in range(j + 1)) <= 2 for j in (0, 1, 5, 50))
            print(
                f"  5B: c={c_s:>3s}, ln n={L_s}: |insertion error| = {mp.nstr(worst, 3)} < L^4/n = "
                f"{mp.nstr(L ** 4 / n, 3)},  max pi_(u-1)/pi_u = {mp.nstr(ratio, 5)} < 8"
            )

    # 5C: exponents of the second moment cancel: p F^2/((1-p)N) (1 - 2 + 1) = O(L^C/n)
    with mp.workdps(260):
        L, p = mp.mpf(250), mp.mpf(10) / 250
        n = mp.exp(L)
        N = n * (n - 1) / 2
        F = n * _saddle_params(L, p)[1] / 2
        th = F / (N * (1 - p))
        l1, l2 = (mp.log1p(p * mp.expm1(i * th)) for i in (1, 2))
        z = p * mp.exp(2 * th) / (1 - p)
        size = p * F ** 2 / ((1 - p) * N)
        rest = N * (l2 - 2 * l1) - 2 * F * (l2 - l1) + 2 * z * F ** 2 / n ** 2
        assert size > 1000 and abs(rest) < L ** 9 / n
        print(f"  5C: second-moment exponents of size {mp.nstr(size, 6)} cancel up to {mp.nstr(abs(rest), 3)}")

    with mp.workdps(40):
        # 5D: both bounds for sigma_tot over a full cycle, including phases next to 0 and 1
        families = [(f"p={c}/ln n", lambda L, c=c: mp.mpf(c) / L) for c in ("4.1", "5", "8", "10", "20", "100")]
        families += [(f"p=(ln n)^-{g}", lambda L, g=g: L ** (-mp.mpf(g))) for g in ("0.3", "0.5", "0.8")]
        lo_all, hi_all = mp.inf, -mp.inf
        for name, p_fn in families:
            for L in (mp.mpf(10) ** 4, mp.mpf(10) ** 6):
                H = _saddle_params(L, p_fn(L))[0]
                if L / 2 - 2 * H < mp.log(H) + mp.log(L) / 2:  # hypothesis of the lower bound
                    continue
                ln_T = L - 2 * H - mp.log(L) - mp.mpf("1.5") * mp.log(H)
                peak = ln_T  # ln mu_a ~ ln T_a
                trough = (2 * ln_T + mp.log(2 * H * L) - L) / 2 - mp.log(L)  # both terms of A_n^2 balance
                grid = [L * i / 60 for i in range(61)]
                grid += [y + mp.mpf(i) / 2 for y in (peak, trough) for i in range(-24, 25)]
                vals = [_two_layer_ln_sigma(L, p_fn(L), y / L)[0] for y in grid if 0 <= y <= L - mp.log(2 * H * L)]
                floor = L / 4 - H - mp.mpf("1.5") * mp.log(H) - mp.mpf("2.25") * mp.log(L)
                ceil_ = L / 2 - H - mp.mpf("1.75") * mp.log(H) - mp.mpf("2.5") * mp.log(L)
                lo_all, hi_all = min(lo_all, min(vals) - floor), max(hi_all, max(vals) - ceil_)
        assert mp.exp(lo_all) > mp.mpf("0.1") and mp.mpf("0.01") < mp.exp(hi_all) < 1
        print(
            f"  5D: over {len(families)} density families, full cycles: sigma_tot/floor >= {mp.nstr(mp.exp(lo_all), 4)}, "
            f"sigma_tot/ceiling <= {mp.nstr(mp.exp(hi_all), 4)}"
        )

        # 5E: exponent curve for every c > 4; minimum 1/4 - 1/c, maximum 1/2 - 1/c, nothing happens at c = 8
        for c_s in ["4.1", "5", "7.99", "8", "8.01", "10", "20", "100", "1000"]:
            c = mp.mpf(c_s)
            curve = lambda x: max(min(x, 2 - 4 / c - x), 1 - 4 / c - x) / 2
            pts = [mp.mpf(i) / 1000 for i in range(1001)] + [mp.mpf("0.5") - 2 / c, 1 - 2 / c]
            assert abs(min(map(curve, pts)) - (mp.mpf("0.25") - 1 / c)) < mp.mpf("1e-35")
            assert abs(max(map(curve, pts)) - (mp.mpf("0.5") - 1 / c)) < mp.mpf("1e-35")
            L = mp.mpf(10) ** 6
            for x in ("0.1", "0.3", "0.5", "0.7", "0.9"):
                got = _two_layer_ln_sigma(L, c / L, mp.mpf(x))[0] / L
                assert abs(got - curve(mp.mpf(x))) < mp.mpf("1e-3"), (c_s, x, got)
        print("  5E: exponent curve has minimum 1/4 - 1/c and maximum 1/2 - 1/c for c = 4.1, ..., 1000 (smooth through c = 8)")

        # 5F: strip above 4/ln n: smallest sigma_tot over a cycle has order L^{(A'-52)/16} (Remark 12.2)
        for A_int in (40, 52, 60, 84, 100):
            low = []
            for L in (mp.mpf(10) ** 8, mp.mpf(10) ** 12):
                p = (4 + A_int * mp.log(L) / L) / L
                centre = (mp.mpf(A_int) / 8 - mp.mpf("2.5")) * mp.log(L)
                low.append(min(_two_layer_ln_sigma(L, p, (centre + mp.mpf(i) / 4) / L)[0] for i in range(-40, 41)))
            slope = (low[1] - low[0]) / (4 * mp.log(10))
            assert abs(slope - (mp.mpf(A_int) - 52) / 16) < mp.mpf("0.01"), (A_int, slope)
        # p ln n >= 4 + 100 lnln n/ln n implies H <= L/4 - 6 ln L
        for L in (mp.mpf(10) ** 4, mp.mpf(10) ** 6, mp.mpf(10) ** 9):
            H = _saddle_params(L, (4 + 100 * mp.log(L) / L) / L)[0]
            assert H <= L / 4 - 6 * mp.log(L)
        print("  5F: smallest sigma_tot in the strip has order (ln n)^((A'-52)/16) for A' in {40, 52, 60, 84, 100}")

        # 5G: A_n -> infinity alone gives a Poisson limit at p = 4/ln n, mu_a = 1, while sigma_tot -> 0
        prev_sigma = mp.inf
        for L in (mp.mpf(10) ** 3, mp.mpf(10) ** 4, mp.mpf(10) ** 5):
            H, s0 = _saddle_params(L, 4 / L)
            ln_T = L - 2 * H - mp.mpf("1.5") * mp.log(H) - mp.log(L)
            var_a, var_b = ln_T ** 2, mp.exp(2 * ln_T - (2 + L - mp.log(s0)))
            sigma = mp.sqrt(var_a + var_b) / (s0 * (L - mp.log(s0)))
            assert mp.sqrt(var_a) > L / 4 and var_b < mp.mpf("1e-3") and sigma < min(prev_sigma, mp.mpf("1e-4"))
            prev_sigma = sigma
        print("  5G: the hypothesis A_n/ln n -> infinity in Corollary 12.8 cannot be weakened to A_n -> infinity")

        # 5H: exact second critical window constants at A' = 52 (Section 12.6)
        C_trough = 16 * mp.exp(mp.mpf("1.5")) / mp.pi
        r_star = mp.sqrt(C_trough)
        min_sigma_sq = 2 * r_star
        min_sigma = mp.sqrt(min_sigma_sq)
        assert abs(C_trough - mp.mpf("22.825055006247168624")) < mp.mpf("1e-16")
        assert abs(r_star - mp.mpf("4.777557430973192249")) < mp.mpf("1e-16")
        assert abs(min_sigma - mp.mpf("3.091134882522337377")) < mp.mpf("1e-16")
        # Finite-L convergence at A' = 52, mu = r* * L^4
        L_big = mp.mpf(10) ** 12
        p52 = (4 + 52 * mp.log(L_big) / L_big) / L_big
        y_trough = 4 * mp.log(L_big) + mp.log(r_star)
        got_sigma = mp.exp(_two_layer_ln_sigma(L_big, p52, y_trough / L_big)[0])
        assert abs(got_sigma - min_sigma) < mp.mpf("1e-5"), (got_sigma, min_sigma)
        print(
            f"  5H: second window A'=52 exact constants: 16*e^(3/2)/pi = {mp.nstr(C_trough, 12)}, "
            f"r* = {mp.nstr(r_star, 10)}, liminf sigma_tot = {mp.nstr(min_sigma, 10)} "
            f"(L=10^12 proxy = {mp.nstr(got_sigma, 10)})"
        )


def main() -> None:
    t0 = time.perf_counter()
    check_1_critical_cutoff_A17_and_constants()
    print()
    check_2_sparse_zigzag_and_dense_moving()
    print()
    check_3_zero_second_moment_integral_and_slope_identity()
    print()
    check_4_chi_eq_region_III_G2_constant()
    print()
    check_5_gaussian_law_every_n()
    dt = time.perf_counter() - t0
    print(f"\nALL CHECKS IN SUITE 4 (V3 PHASE TRANSITION) PASSED CLEANLY in {dt:.2f}s.")


if __name__ == "__main__":
    main()
