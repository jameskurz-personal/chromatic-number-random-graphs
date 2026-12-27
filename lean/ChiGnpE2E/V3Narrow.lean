module

public import ChiGnpE2E.V3HitExpansion
import Mathlib.Tactic

/-!
# Pointwise facts in the range `1 ≤ p ln n ≤ 4`

`V3Loc Λ n p` collects the elementary size relations between `ln n`, the
saddle scale, the cutoff `a` and the supply. It holds for all large `n` along
every density sequence in the range, for each fixed `Λ`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- The density range of Theorem 1.6(a). -/
def V3Narrow (p : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, 1 ≤ p n * v3L n ∧ p n * v3L n ≤ 4

structure V3Loc (Λ : ℝ) (n : ℕ) (p : ℝ) : Prop where
  big : Λ ≤ v3L n
  L4 : 10000 ≤ v3L n
  n2 : 2 ≤ n
  p1 : 1 ≤ p * v3L n
  p4 : p * v3L n ≤ 4
  p0 : 0 < p
  ph : p ≤ 1 / 2
  q0 : 0 < v3q p
  q1 : 1 ≤ v3q p * v3L n
  q5 : v3q p * v3L n ≤ 5
  H0 : 0 < v3H p
  qH : v3q p * v3H p = 1
  H1 : v3L n ≤ 5 * v3H p
  H2 : v3H p ≤ v3L n
  s1 : v3L n ^ 2 ≤ 3 * v3S0 n p
  s2 : v3S0 n p ≤ 2 * v3L n ^ 2
  s3 : v3S0 n p = 2 * v3H p * Real.log ((n : ℝ) / v3S0 n p)
  a1 : v3S0 n p + 2 * v3H p - 12 ≤ v3ACut n p
  a2 : (v3ACut n p : ℝ) ≤ v3S0 n p + 2 * v3H p + 4
  a3 : (v3ACut n p : ℝ) ≤ 5 * v3L n ^ 2
  a4 : v3L n ^ 2 ≤ 3 * v3ACut n p
  qa1 : 199 / 100 * v3L n ≤ v3q p * v3ACut n p
  qa2 : v3q p * v3ACut n p ≤ 201 / 100 * v3L n
  aL : Real.log (v3ACut n p) ≤ v3L n / 100
  asq : 2 * (v3ACut n p : ℝ) ^ 2 / n ≤ Real.log 2
  D1 : v3L n ^ 3 ≤ 4 * v3D n p
  D2 : v3D n p ≤ 2 * v3L n ^ 3
  D3 : v3D n p = v3q p / 2 * v3S0 n p ^ 2
  m1 : 1 / Real.log (v3L n) ≤ v3Mu n p (v3ACut n p)
  m2 : v3Mu n p (v3ACut n p + 1) < 1 / Real.log (v3L n)
  m3 : (n : ℝ) / v3S0 n p * v3Mu n p (v3ACut n p) ≤ v3Mu n p (v3ACut n p - 1)

theorem V3Loc.mono {Λ Λ' : ℝ} {n : ℕ} {p : ℝ} (h : V3Loc Λ n p) (hle : Λ' ≤ Λ) : V3Loc Λ' n p :=
  { h with big := hle.trans h.big }

theorem v3_loc {p : ℕ → ℝ} (h : V3Narrow p) (Λ : ℝ) : ∀ᶠ n in atTop, V3Loc Λ n (p n) := by
  have hr := v3_regime_one_four h
  obtain ⟨ht, hu, _, hs, hD, _⟩ := v3Regime_basic_asymp hr
  have hL : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, hL.eventually_ge_atTop Λ, hL.eventually_ge_atTop 10000, eventually_ge_atTop 2,
    v3_cut_geometry hr, v3ACut_bounds hr,
    hs.eventually (Ioo_mem_nhds (by norm_num : (99/100 : ℝ) < 1) (by norm_num : (1 : ℝ) < 101/100)),
    hD.eventually (Ioo_mem_nhds (by norm_num : (99/100 : ℝ) < 1) (by norm_num : (1 : ℝ) < 101/100))]
    with n hp hΛ hL4 hn hg ha hrat hDr
  obtain ⟨hp1, hp4⟩ := hp
  obtain ⟨ha2, h2a, hp0, hph, hsq, hlog, hqa, hqa', haC⟩ := hg
  have hL0 : 0 < v3L n := by linarith
  have hq0 := v3q_pos hp0 (by linarith : p n < 1)
  have hH0 := v3H_pos hp0 (by linarith : p n < 1)
  have hqH : v3q (p n) * v3H (p n) = 1 := mul_one_div_cancel hq0.ne'
  have hpL : p n ≤ 1/100 := by nlinarith
  have hq1 : 1 ≤ v3q (p n) * v3L n :=
    hp1.trans (mul_le_mul_of_nonneg_right (v3q_ge_p (by linarith)) hL0.le)
  have hq5' : v3q (p n) ≤ p n * (101/100) := by nlinarith [v3q_le_p_add_sq hp0.le hph]
  have hq41 : v3q (p n) * v3L n ≤ 404/100 := by
    nlinarith [mul_le_mul_of_nonneg_right hq5' hL0.le]
  have hH1 : v3L n ≤ 404/100 * v3H (p n) := by
    nlinarith [mul_le_mul_of_nonneg_right hq41 hH0.le]
  have hH2 : v3H (p n) ≤ v3L n := by nlinarith [mul_le_mul_of_nonneg_right hq1 hH0.le]
  have hsp := v3S0_spec hn hp0 (by linarith : p n < 1)
  have hden : 0 < 2 * v3H (p n) * v3L n := by positivity
  have hs1 := (lt_div_iff₀ hden).mp hrat.1
  have hs2 := (div_lt_iff₀ hden).mp hrat.2
  have hs1' : v3L n ^ 2 ≤ 3 * v3S0 n (p n) := by
    nlinarith only [mul_le_mul_of_nonneg_right hH1 hL0.le, hs1, mul_pos hH0 hL0]
  have hs2' : v3S0 n (p n) ≤ 2 * v3L n ^ 2 := by
    have h1 : 1 ≤ v3S0 n (p n) := by nlinarith only [hs1', hL4]
    have hlogle : Real.log ((n : ℝ) / v3S0 n (p n)) ≤ v3L n :=
      Real.log_le_log (div_pos (by positivity) hsp.1) (div_le_self (Nat.cast_nonneg n) h1)
    calc v3S0 n (p n) = 2 * v3H (p n) * Real.log ((n : ℝ) / v3S0 n (p n)) := hsp.2.2
      _ ≤ 2 * v3H (p n) * v3L n := mul_le_mul_of_nonneg_left hlogle (by positivity)
      _ ≤ 2 * v3L n ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hH2 hL0.le]
  have hHL : 2 * v3H (p n) / v3L n ≤ 2 := by rw [div_le_iff₀ hL0]; linarith
  have hD3 : v3D n (p n) = v3q (p n) / 2 * v3S0 n (p n) ^ 2 := by
    have h2 : Real.log ((n : ℝ) / v3S0 n (p n)) = v3q (p n) * v3S0 n (p n) / 2 := by
      have := congrArg (v3q (p n) * ·) hsp.2.2
      linear_combination -this/2 - Real.log ((n : ℝ) / v3S0 n (p n)) * hqH
    unfold v3D; rw [h2]; ring
  have hden2 : 0 < 2 * v3H (p n) * v3L n ^ 2 := by positivity
  have hd1 := (lt_div_iff₀ hden2).mp hDr.1
  have hd2 := (div_lt_iff₀ hden2).mp hDr.2
  obtain ⟨hm1, hm2, ha1, ha2', hm3, _⟩ := ha
  have h1 : 1 ≤ v3S0 n (p n) := by nlinarith only [hs1', hL4]
  have hlogle : Real.log ((n : ℝ) / v3S0 n (p n)) ≤ v3L n :=
    Real.log_le_log (div_pos (by positivity) hsp.1) (div_le_self (Nat.cast_nonneg n) h1)
  have hd2' : v3D n (p n) ≤ 2 * v3L n ^ 3 := by
    calc v3D n (p n) ≤ v3S0 n (p n) * v3L n := mul_le_mul_of_nonneg_left hlogle hsp.1.le
      _ ≤ 2 * v3L n ^ 2 * v3L n := mul_le_mul_of_nonneg_right hs2' hL0.le
      _ = 2 * v3L n ^ 3 := by ring
  have hd1' : v3L n ^ 3 ≤ 4 * v3D n (p n) := by
    nlinarith only [mul_le_mul_of_nonneg_right hH1 (sq_nonneg (v3L n)), hd1, pow_pos hL0 3]
  have ha3 : (v3ACut n (p n) : ℝ) ≤ 5 * v3L n ^ 2 := by
    nlinarith only [ha2', hs2', hH2, hL4]
  have ha4 : v3L n ^ 2 ≤ 3 * (v3ACut n (p n) : ℝ) := by
    nlinarith only [ha1, hs1', hHL, hH1, hL4]
  exact { big := hΛ, L4 := hL4, n2 := hn, p1 := hp1, p4 := hp4, p0 := hp0, ph := hph, q0 := hq0,
          q1 := hq1, q5 := by linarith only [hq41], H0 := hH0, qH := hqH,
          H1 := by linarith only [hH1, hH0], H2 := hH2, s1 := hs1', s2 := hs2', s3 := hsp.2.2,
          a1 := by linarith only [ha1, hHL], a2 := ha2', a3 := ha3, a4 := ha4, qa1 := hqa,
          qa2 := hqa', aL := hlog, asq := hsq, D1 := hd1', D2 := hd2', D3 := hD3, m1 := hm1,
          m2 := hm2, m3 := hm3 }

/-- Powers of `ln n` are negligible against every power of `n`. -/
theorem v3_poly_exp (K : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ x : ℝ, Λ ≤ x → C * x ^ K ≤ Real.exp (c * x) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop (k := K) hc).bound
    (show (0 : ℝ) < 1 / (|C| + 1) by positivity)
  obtain ⟨Λ, hΛ⟩ := eventually_atTop.mp h
  refine ⟨max Λ 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have h1 := hΛ x ((le_max_left _ _).trans hx)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le,
    div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h1
  have h2 : C * x ^ K ≤ (|C| + 1) * x ^ K :=
    mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity)
  linarith

namespace V3Loc

variable {Λ : ℝ} {n : ℕ} {p : ℝ}

theorem L0 (h : V3Loc Λ n p) : 0 < v3L n := by linarith [h.L4]
theorem n0 (h : V3Loc Λ n p) : 0 < (n : ℝ) := by have := h.n2; positivity
theorem nexp (h : V3Loc Λ n p) : (n : ℝ) = Real.exp (v3L n) := (Real.exp_log h.n0).symm
theorem s0 (h : V3Loc Λ n p) : 0 < v3S0 n p := by nlinarith [h.s1, h.L4]
theorem a0 (h : V3Loc Λ n p) : 0 < (v3ACut n p : ℝ) := by nlinarith [h.a4, h.L4]
theorem a100 (h : V3Loc Λ n p) : 100 ≤ v3ACut n p := by
  exact_mod_cast (show (100 : ℝ) ≤ v3ACut n p by nlinarith [h.a4, h.L4])
theorem pl1 (h : V3Loc Λ n p) : p < 1 := by linarith [h.ph]
theorem D0 (h : V3Loc Λ n p) : 0 < v3D n p := by nlinarith [h.D1, pow_pos h.L0 3]
theorem q_small (h : V3Loc Λ n p) : v3q p ≤ 1 / 2000 := by nlinarith [h.q5, h.L4, h.q0]
theorem mu0 (h : V3Loc Λ n p) : 0 < v3Mu n p (v3ACut n p) :=
  (one_div_pos.mpr (Real.log_pos (by linarith [h.L4]))).trans_le h.m1
theorem muL (h : V3Loc Λ n p) : 1 ≤ v3L n * v3Mu n p (v3ACut n p) := by
  have h1 : Real.log (v3L n) ≤ v3L n := (Real.log_le_sub_one_of_pos h.L0).trans (by linarith)
  have h2 := (one_div_le_one_div_of_le (Real.log_pos (by linarith [h.L4])) h1).trans h.m1
  rwa [div_le_iff₀ h.L0, mul_comm] at h2
/-- `e^{q j}` against `n²`, exactly at `s₀`. -/
theorem exp_qs (h : V3Loc Λ n p) :
    Real.exp (v3q p * v3S0 n p) = ((n : ℝ) / v3S0 n p) ^ 2 := by
  have h2 : v3q p * v3S0 n p = 2 * Real.log ((n : ℝ) / v3S0 n p) := by
    have := congrArg (v3q p * ·) h.s3
    linear_combination this + 2 * Real.log ((n : ℝ) / v3S0 n p) * h.qH
  rw [h2, two_mul, Real.exp_add, Real.exp_log (div_pos h.n0 h.s0), sq]

end V3Loc

end ChiGnpE2E
