module

public import ChiGnpE2E.V3TwoLayerCenter
import Mathlib.Tactic

/-!
# Exponential Edge Tilt at a Frozen Reference Density (`V3TwoLayerTilt`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

All weights, sizes and cutoffs are computed at the reference density `p`; the graph has density `p'`
with `|p' - p| ≤ 2 (log L) √(p / N)`. For `F = F_∅` and `θ = F / (N (1 - p'))` this file proves the
numerical identities behind Sections 12.3 and 12.6 of Paper 13 v3: the expansion of
`λ_i = 1 - p' + p' e^{iθ}`, the cancellation of the quadratic terms in the second moment, and the
comparison of the edge likelihood on the typical event with `J₀`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-- Admissible graph densities for the frozen reference density `p`. -/
structure V3Frozen (n : ℕ) (p p' : ℝ) : Prop where
  close : |p' - p| ≤ 2 * Real.log (v3L n) * Real.sqrt (p / (n.choose 2 : ℝ))

/-- `F_∅` as a real number. -/
noncomputable def v3FE (n k : ℕ) (p : ℝ) : ℝ := (v3HF n k p ∅ : ℝ)

/-- Tilt parameter `θ = F_∅ / (N (1 - p'))`. -/
noncomputable def v3Theta (n k : ℕ) (p p' : ℝ) : ℝ :=
  v3FE n k p / ((n.choose 2 : ℝ) * (1 - p'))

/-- `λ(x) = 1 - p' + p' e^x`. -/
noncomputable def v3Lam (p' x : ℝ) : ℝ := 1 - p' + p' * Real.exp x

/-- Tilted density `p' e^x / λ(x)`. -/
noncomputable def v3PT (p' x : ℝ) : ℝ := p' * Real.exp x / v3Lam p' x

/-- Width of the logarithmic floor, `h = D / √H`. -/
noncomputable def v3Gap (n : ℕ) (p : ℝ) : ℝ := v3D n p / Real.sqrt (v3H p)

theorem v3_logL_small {n : ℕ} {p : ℝ} (B : V3Base n p) :
    10 ^ 6 * Real.log (v3L n) ≤ v3L n ∧ 100 ≤ Real.log (v3L n) := by
  have S := B.sizes
  have hx : (100 : ℝ) ≤ Real.log (v3L n) := by
    have h2 : Real.log ((10 : ℝ) ^ 110) ≤ Real.log (v3L n) :=
      Real.log_le_log (by norm_num) S.L_big
    have h3 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith only [Real.exp_one_lt_d9]
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith only [h2, h3]
  refine ⟨?_, hx⟩
  set x := Real.log (v3L n) with hxdef
  have hexp : x ^ 6 / 720 ≤ v3L n := by
    have := Real.pow_div_factorial_le_exp x (by linarith only [hx]) 6
    rw [hxdef, Real.exp_log S.L_pos] at this
    simpa [Nat.factorial] using this
  have h5 : (100 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx 5
  have h6 : x ^ 6 = x ^ 5 * x := by ring
  nlinarith only [hexp, h5, h6, hx]

/-- Elementary expansion of `log λ(x)`. -/
theorem v3_log_lam {p' x : ℝ} (hp0 : 0 ≤ p') (hp1 : p' ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    |Real.log (v3Lam p' x) - p' * x - p' * (1 - p') * x ^ 2 / 2| ≤ 11 * x ^ 3 ∧
    0 ≤ Real.log (v3Lam p' x) ∧ Real.log (v3Lam p' x) ≤ 2 * x := by
  set u := p' * (Real.exp x - 1) with hu
  have hlam : v3Lam p' x = 1 + u := by unfold v3Lam; rw [hu]; ring
  have he := abs_le.mp (abs_exp_sub_quad_le (u := x) (by linarith only [hx1]))
  rw [abs_of_nonneg hx0] at he
  have hx3 : 0 ≤ x ^ 3 := by positivity
  have hx32 : x ^ 3 ≤ x ^ 2 / 4 := by nlinarith only [sq_nonneg x, hx0, hx1]
  have hx21 : x ^ 2 ≤ x / 4 := by nlinarith only [hx0, hx1]
  have h1 : |u - p' * x - p' * x ^ 2 / 2| ≤ x ^ 3 := by
    have h2 : u - p' * x - p' * x ^ 2 / 2 = p' * (Real.exp x - (1 + x + x ^ 2 / 2)) := by
      rw [hu]; ring
    rw [h2, abs_mul, abs_of_nonneg hp0]
    calc p' * |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ 1 * x ^ 3 :=
          mul_le_mul hp1 (abs_le.mpr he) (abs_nonneg _) zero_le_one
      _ = x ^ 3 := one_mul _
  have h1' := abs_le.mp h1
  have hpx0 : 0 ≤ p' * x := mul_nonneg hp0 hx0
  have hpx1 : p' * x ≤ x := mul_le_of_le_one_left hx0 hp1
  have hpx2 : p' * x ^ 2 ≤ x ^ 2 := mul_le_of_le_one_left (sq_nonneg x) hp1
  have hpx20 : 0 ≤ p' * x ^ 2 := mul_nonneg hp0 (sq_nonneg x)
  have hu0 : 0 ≤ u := by
    rw [hu]; exact mul_nonneg hp0 (by linarith only [Real.add_one_le_exp x, hx0])
  have hu1 : u ≤ 3 / 2 * x := by linarith only [h1'.2, hpx1, hpx2, hx32, hx21, hx0]
  have hu2 : u ≤ 2 * x := by linarith only [hu1, hx0]
  have huhalf : |u| ≤ 1 / 2 := by rw [abs_of_nonneg hu0]; linarith only [hu2, hx1]
  have hlog := abs_le.mp (abs_log_one_add_sub_quad_le huhalf)
  rw [abs_of_nonneg hu0] at hlog
  have hu3 : u ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ hu0 hu2 3
  have hsq : |u ^ 2 - (p' * x) ^ 2| ≤ 3 * x ^ 3 := by
    have h3 : u ^ 2 - (p' * x) ^ 2 = (u - p' * x) * (u + p' * x) := by ring
    have h4 : |u - p' * x| ≤ x ^ 2 := by
      rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, hpx2, hpx20, hx32, sq_nonneg x]
    rw [h3, abs_mul, abs_of_nonneg (by linarith only [hu0, hpx0] : 0 ≤ u + p' * x)]
    calc |u - p' * x| * (u + p' * x) ≤ x ^ 2 * (3 * x) :=
          mul_le_mul h4 (by linarith only [hu2, hpx1]) (by linarith only [hu0, hpx0]) (sq_nonneg x)
      _ = 3 * x ^ 3 := by ring
  have hsq' := abs_le.mp hsq
  rw [hlam]
  refine ⟨?_, Real.log_nonneg (by linarith only [hu0]), ?_⟩
  · have h5 : p' * (1 - p') * x ^ 2 / 2 = p' * x ^ 2 / 2 - (p' * x) ^ 2 / 2 := by ring
    have h6 : (2 * x) ^ 3 = 8 * x ^ 3 := by ring
    rw [abs_le, h5]
    constructor <;> linarith only [hlog.1, hlog.2, h1'.1, h1'.2, hsq'.1, hsq'.2, hu3, h6, hx3]
  · exact (Real.log_le_sub_one_of_pos (by linarith only [hu0])).trans (by linarith only [hu2])

/-- Numerical facts on the frozen density and the tilt. -/
structure V3TiltFacts (n k : ℕ) (p p' : ℝ) : Prop where
  N_lo : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ)
  N_hi : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2
  p'_pos : 0 < p'
  p'_le : p' ≤ 3 / 5
  p_close : |p' - p| ≤ 4 * Real.log (v3L n) / ((n : ℝ) * Real.sqrt (v3H p))
  q_close : |v3q p' - v3q p| ≤ 10 * Real.log (v3L n) / ((n : ℝ) * Real.sqrt (v3H p))
  F_lo : (n : ℝ) * v3S0 n p / 4 ≤ v3FE n k p
  F_hi : v3FE n k p ≤ (n : ℝ) * v3S0 n p
  θ_pos : 0 < v3Theta n k p p'
  θ_hi : v3Theta n k p p' ≤ 10 * (v3L n) ^ 2 / (n : ℝ)
  F_eq : v3FE n k p = (n.choose 2 : ℝ) * (1 - p') * v3Theta n k p p'
  edge : 4 * Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ)) * v3Theta n k p p'
    ≤ 40 * Real.log (v3L n) * v3L n * Real.sqrt (v3H p)

theorem v3_tilt_facts {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p') :
    V3TiltFacts n k p p' := by
  have B := R.base
  have S := B.sizes
  obtain ⟨hlogL, hlog100⟩ := v3_logL_small B
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hH_pos : 0 < v3H p := by linarith only [hH1]
  have hn := S.n_pos
  have hnL : (v3L n) ^ 4 ≤ (n : ℝ) := (pow_le_pow_right₀ hL1 (by norm_num)).trans S.n_ge
  have hn4 : (4 : ℝ) ≤ (n : ℝ) :=
    (show (4 : ℝ) ≤ v3L n by linarith only [hL100]).trans ((le_self_pow₀ hL1 (by norm_num)).trans hnL)
  have hNlo : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]; nlinarith only [hn4]
  have hNhi : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]; nlinarith only [hn4]
  have hN_pos : 0 < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hNlo
  have hsqH : 0 < Real.sqrt (v3H p) := Real.sqrt_pos.mpr hH_pos
  have hp_le_q : p ≤ 1 / v3H p := by
    rw [← S.q_eq]; exact v3q_ge_p (by linarith only [R.hp1])
  -- `√(p / N) ≤ 2 / (n √H)`
  have hroot : Real.sqrt (p / (n.choose 2 : ℝ)) ≤ 2 / ((n : ℝ) * Real.sqrt (v3H p)) := by
    rw [Real.sqrt_le_left (by positivity), div_pow, mul_pow, Real.sq_sqrt hH_pos.le,
      div_le_div_iff₀ hN_pos (by positivity)]
    have h1 : p * v3H p ≤ 1 := (le_div_iff₀ hH_pos).mp hp_le_q
    calc p * ((n : ℝ) ^ 2 * v3H p) = (n : ℝ) ^ 2 * (p * v3H p) := by ring
      _ ≤ (n : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ 2 ^ 2 * (n.choose 2 : ℝ) := by linarith only [hNlo]
  have hsqH1 : 1 ≤ Real.sqrt (v3H p) := Real.one_le_sqrt.mpr hH1
  have hclose : |p' - p| ≤ 4 * Real.log (v3L n) / ((n : ℝ) * Real.sqrt (v3H p)) := by
    refine hf.close.trans ?_
    calc 2 * Real.log (v3L n) * Real.sqrt (p / (n.choose 2 : ℝ))
        ≤ 2 * Real.log (v3L n) * (2 / ((n : ℝ) * Real.sqrt (v3H p))) :=
          mul_le_mul_of_nonneg_left hroot (by linarith only [S.logL_pos])
      _ = _ := by ring
  have hclose2 : 4 * Real.log (v3L n) / ((n : ℝ) * Real.sqrt (v3H p)) < p := by
    have h1 : 1 / (2 * v3H p) ≤ p := by
      have h2 := v3q_le_p_add_sq R.hp0.le R.hp1
      rw [S.q_eq] at h2
      have h3 : p + p ^ 2 ≤ 2 * p := by nlinarith only [R.hp0, R.hp1]
      have h4 : 1 / (2 * v3H p) = 1 / v3H p / 2 := by rw [div_div, mul_comm]
      rw [h4]; linarith only [h2, h3]
    refine lt_of_lt_of_le ?_ h1
    have hden : 0 < (n : ℝ) * Real.sqrt (v3H p) := by positivity
    rw [div_lt_div_iff₀ hden (by positivity)]
    have h5 : 4 * Real.log (v3L n) * (2 * v3H p) ≤ (v3L n) ^ 2 := by
      have h6 : Real.log (v3L n) * v3H p ≤ (v3L n / 100) * (v3L n / 2) :=
        mul_le_mul (by linarith only [S.logL_le_L, hL_pos]) S.H_le hH_pos.le (by positivity)
      nlinarith only [h6, sq_nonneg (v3L n)]
    have h7 : (v3L n) ^ 2 < (v3L n) ^ 4 := pow_lt_pow_right₀ (by linarith only [hL100]) (by norm_num)
    have h8 : (n : ℝ) ≤ (n : ℝ) * Real.sqrt (v3H p) := le_mul_of_one_le_right hn.le hsqH1
    linarith only [h5, h7, h8, hnL]
  have hcl := abs_le.mp hclose
  have hp'_pos : 0 < p' := by linarith only [hcl.1, hclose2]
  have hsmall : 4 * Real.log (v3L n) / ((n : ℝ) * Real.sqrt (v3H p)) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h8 : (n : ℝ) ≤ (n : ℝ) * Real.sqrt (v3H p) := le_mul_of_one_le_right hn.le hsqH1
    have h9 : v3L n ≤ (n : ℝ) := (le_self_pow₀ hL1 (by norm_num)).trans hnL
    linarith only [h8, h9, S.logL_le_L, S.logL_pos]
  have hp'_le : p' ≤ 3 / 5 := by linarith only [hcl.2, hsmall, R.hp1]
  have hq_close : |v3q p' - v3q p|
      ≤ 10 * Real.log (v3L n) / ((n : ℝ) * Real.sqrt (v3H p)) := by
    have h1p : 0 < 1 - p := by linarith only [R.hp1]
    have h1p' : 0 < 1 - p' := by linarith only [hp'_le]
    have hdiff : v3q p' - v3q p = Real.log ((1 - p) / (1 - p')) := by
      unfold v3q; rw [Real.log_div h1p.ne' h1p'.ne']; ring
    have hdiff2 : v3q p' - v3q p = -Real.log ((1 - p') / (1 - p)) := by
      unfold v3q; rw [Real.log_div h1p'.ne' h1p.ne']; ring
    have hup : v3q p' - v3q p ≤ 5 / 2 * |p' - p| := by
      rw [hdiff]
      refine (Real.log_le_sub_one_of_pos (div_pos h1p h1p')).trans ?_
      rw [div_sub_one h1p'.ne', div_le_iff₀ h1p']
      have h2 := le_abs_self (p' - p)
      have h3 := abs_nonneg (p' - p)
      nlinarith only [h2, h3, hp'_le]
    have hlo : -(5 / 2 * |p' - p|) ≤ v3q p' - v3q p := by
      rw [hdiff2]
      have h4 := Real.log_le_sub_one_of_pos (div_pos h1p' h1p)
      have h5 : (1 - p') / (1 - p) - 1 ≤ 5 / 2 * |p' - p| := by
        rw [div_sub_one h1p.ne', div_le_iff₀ h1p]
        have h2 := neg_abs_le (p' - p)
        have h3 := abs_nonneg (p' - p)
        nlinarith only [h2, h3, R.hp1]
      linarith only [h4, h5]
    have h6 : 5 / 2 * |p' - p| ≤ 10 * Real.log (v3L n) / ((n : ℝ) * Real.sqrt (v3H p)) := by
      have := mul_le_mul_of_nonneg_left hclose (by norm_num : (0 : ℝ) ≤ 5 / 2)
      refine this.trans (le_of_eq ?_)
      ring
    rw [abs_le]; constructor <;> linarith only [hup, hlo, h6]
  have hempty : (∅ : Finset (Finset (Fin n))) ∈
      allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p) := empty_mem_matchingsIn _ _
  have hFb := (v3HF_bounds R hempty hempty).1
  have hs0_pos : 0 < v3S0 n p := lt_of_lt_of_le (by positivity) S.s0_lo
  have hF_pos : 0 < v3FE n k p := lt_of_lt_of_le (by positivity) hFb.1
  have hr : 2 / 5 ≤ 1 - p' := by linarith only [hp'_le]
  have hr_pos : 0 < 1 - p' := by linarith only [hr]
  have hNr : 0 < (n.choose 2 : ℝ) * (1 - p') := by positivity
  have hθ_pos : 0 < v3Theta n k p p' := div_pos hF_pos hNr
  have hF_eq : v3FE n k p = (n.choose 2 : ℝ) * (1 - p') * v3Theta n k p p' := by
    unfold v3Theta; field_simp
  have hsL : v3S0 n p ≤ (v3L n) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right S.H_le hL_pos.le, S.s0_hi]
  have hNr10 : (n : ℝ) ^ 2 / 10 ≤ (n.choose 2 : ℝ) * (1 - p') := by
    calc (n : ℝ) ^ 2 / 10 = (n : ℝ) ^ 2 / 4 * (2 / 5) := by ring
      _ ≤ _ := mul_le_mul hNlo hr (by norm_num) hN_pos.le
  have hθ_hi : v3Theta n k p p' ≤ 10 * (v3L n) ^ 2 / (n : ℝ) := by
    unfold v3Theta
    rw [div_le_div_iff₀ hNr hn]
    calc v3FE n k p * (n : ℝ) ≤ (n : ℝ) * (v3L n) ^ 2 * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (hFb.2.trans (mul_le_mul_of_nonneg_left hsL hn.le)) hn.le
      _ = 10 * (v3L n) ^ 2 * ((n : ℝ) ^ 2 / 10) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNr10 (by positivity)
  refine ⟨hNlo, hNhi, hp'_pos, hp'_le, hclose, hq_close, hFb.1, hFb.2, hθ_pos, hθ_hi, hF_eq, ?_⟩
  -- the edge term
  have hroot2 : Real.sqrt (p * (n.choose 2 : ℝ)) = (n.choose 2 : ℝ) * Real.sqrt (p / (n.choose 2 : ℝ)) := by
    have h1 : p * (n.choose 2 : ℝ) = (n.choose 2 : ℝ) ^ 2 * (p / (n.choose 2 : ℝ)) := by
      field_simp
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_pos.le]
  have h2 : Real.sqrt (p * (n.choose 2 : ℝ)) * v3Theta n k p p'
      = v3FE n k p / (1 - p') * Real.sqrt (p / (n.choose 2 : ℝ)) := by
    rw [hroot2]; unfold v3Theta; field_simp
  have h3 : v3FE n k p / (1 - p') ≤ 5 * ((n : ℝ) * (v3H p * v3L n)) := by
    rw [div_le_iff₀ hr_pos]
    have h4 : v3FE n k p ≤ (n : ℝ) * (2 * (v3H p * v3L n)) :=
      hFb.2.trans (mul_le_mul_of_nonneg_left S.s0_hi hn.le)
    have h5 : 0 ≤ (n : ℝ) * (v3H p * v3L n) := by positivity
    nlinarith only [h4, h5, hr]
  have h4 : Real.sqrt (p * (n.choose 2 : ℝ)) * v3Theta n k p p'
      ≤ 10 * v3L n * Real.sqrt (v3H p) := by
    rw [h2]
    calc v3FE n k p / (1 - p') * Real.sqrt (p / (n.choose 2 : ℝ))
        ≤ 5 * ((n : ℝ) * (v3H p * v3L n)) * (2 / ((n : ℝ) * Real.sqrt (v3H p))) :=
          mul_le_mul h3 hroot (Real.sqrt_nonneg _) (by positivity)
      _ = 10 * v3L n * (v3H p / Real.sqrt (v3H p)) := by field_simp; ring
      _ = _ := by rw [Real.div_sqrt]
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith only [S.logL_pos] :
    0 ≤ 4 * Real.log (v3L n))
  calc _ = 4 * Real.log (v3L n) * (Real.sqrt (p * (n.choose 2 : ℝ)) * v3Theta n k p p') := by ring
    _ ≤ _ := h5
    _ = _ := by ring

/-- `h = D / √H` dominates every error term. -/
theorem v3_gap_facts {n : ℕ} {p : ℝ} (B : V3Base n p) :
    (194 / 100 : ℝ) * (Real.sqrt (v3H p) * (v3L n) ^ 2) ≤ v3Gap n p ∧
    v3Gap n p ≤ v3D n p ∧
    10 ^ 3 * (60 * v3L n * Real.sqrt (v3H p * v3L n)) ≤ v3Gap n p ∧
    10 ^ 5 * (v3H p * v3L n) ≤ v3Gap n p ∧
    10 ^ 3 * v3L n ≤ v3Gap n p ∧
    10 ^ 3 * (40 * Real.log (v3L n) * v3L n * Real.sqrt (v3H p)) ≤ v3Gap n p := by
  have S := B.sizes
  obtain ⟨hlogL, hlog100⟩ := v3_logL_small B
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hH_pos : 0 < v3H p := by linarith only [hH1]
  have hsqH : 0 < Real.sqrt (v3H p) := Real.sqrt_pos.mpr hH_pos
  have hsqH1 : 1 ≤ Real.sqrt (v3H p) := Real.one_le_sqrt.mpr hH1
  have hsqsq : Real.sqrt (v3H p) * Real.sqrt (v3H p) = v3H p := Real.mul_self_sqrt hH_pos.le
  have hsqL : Real.sqrt (v3L n) * Real.sqrt (v3L n) = v3L n := Real.mul_self_sqrt hL_pos.le
  have hsqLbig : (10 : ℝ) ^ 50 ≤ Real.sqrt (v3L n) := by
    rw [Real.le_sqrt (by norm_num) hL_pos.le]; exact le_trans (by norm_num) S.L_big
  have hsqL_pos : 0 < Real.sqrt (v3L n) := lt_of_lt_of_le (by norm_num) hsqLbig
  have hsqHL : Real.sqrt (v3H p) ≤ Real.sqrt (v3L n) :=
    Real.sqrt_le_sqrt (by linarith only [S.H_le, hL_pos])
  have h1 : (194 / 100 : ℝ) * (Real.sqrt (v3H p) * (v3L n) ^ 2) ≤ v3Gap n p := by
    unfold v3Gap
    rw [le_div_iff₀ hsqH]
    calc (194 / 100 : ℝ) * (Real.sqrt (v3H p) * (v3L n) ^ 2) * Real.sqrt (v3H p)
        = (194 / 100 : ℝ) * ((Real.sqrt (v3H p) * Real.sqrt (v3H p)) * (v3L n) ^ 2) := by ring
      _ = (194 / 100 : ℝ) * (v3H p * (v3L n) ^ 2) := by rw [hsqsq]
      _ ≤ v3D n p := S.D_lo
  have hD0 : 0 ≤ v3D n p := le_trans (by positivity) S.D_lo
  set M := Real.sqrt (v3H p) * (v3L n) ^ 2 with hM
  have hM_pos : 0 < M := by positivity
  refine ⟨h1, div_le_self hD0 hsqH1, ?_, ?_, ?_, ?_⟩
  · have h2 : v3L n * Real.sqrt (v3H p * v3L n) * Real.sqrt (v3L n) = M := by
      rw [Real.sqrt_mul hH_pos.le, hM]
      calc _ = Real.sqrt (v3H p) * v3L n * (Real.sqrt (v3L n) * Real.sqrt (v3L n)) := by ring
        _ = _ := by rw [hsqL]; ring
    have h3 : 0 ≤ v3L n * Real.sqrt (v3H p * v3L n) := by positivity
    have h4 := mul_le_mul_of_nonneg_left hsqLbig h3
    rw [h2] at h4
    linarith only [h4, h1, h3, hM_pos]
  · have h2 : v3H p * v3L n * Real.sqrt (v3L n) ≤ M := by
      calc v3H p * v3L n * Real.sqrt (v3L n)
          = Real.sqrt (v3H p) * v3L n * (Real.sqrt (v3H p) * Real.sqrt (v3L n)) := by
            nth_rewrite 1 [← hsqsq]; ring
        _ ≤ Real.sqrt (v3H p) * v3L n * (Real.sqrt (v3L n) * Real.sqrt (v3L n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqHL hsqL_pos.le)
              (by positivity)
        _ = M := by rw [hsqL, hM]; ring
    have h3 : 0 ≤ v3H p * v3L n := by positivity
    have h4 := mul_le_mul_of_nonneg_left hsqLbig h3
    linarith only [h2, h4, h1, h3, hM_pos]
  · have h2 : v3L n * v3L n ≤ M := by
      rw [hM]; nlinarith only [mul_le_mul_of_nonneg_right hsqH1 (sq_nonneg (v3L n))]
    have h3 := mul_le_mul_of_nonneg_right S.L_big hL_pos.le
    linarith only [h1, h2, h3, hL_pos, hM_pos]
  · have h2 : 10 ^ 6 * (Real.log (v3L n) * (v3L n * Real.sqrt (v3H p))) ≤ M := by
      have := mul_le_mul_of_nonneg_right hlogL (by positivity : 0 ≤ v3L n * Real.sqrt (v3H p))
      rw [hM]; linarith only [this]
    have h3 : 0 ≤ Real.log (v3L n) * (v3L n * Real.sqrt (v3H p)) := by
      have := S.logL_pos; positivity
    linarith only [h1, h2, h3, hM_pos]

/-- `F_∅ = n s₀ / 2 + O(n H)`. -/
theorem v3FE_sharp {n k : ℕ} {p : ℝ} (R : V3Reg n k p) :
    |v3FE n k p - (n : ℝ) * v3S0 n p / 2| ≤ (n : ℝ) * (v3H p + 3) := by
  have S := R.base.sizes
  obtain ⟨hb, hk_pos, -, -, -, -⟩ := R.k_facts
  have hempty : (∅ : Finset (Finset (Fin n))) ∈
      allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p) := empty_mem_matchingsIn _ _
  have hs := v3Hist_spec R hempty
  set I := Finset.Icc (v3TwoLayerILo n k p) (v3ACut n p - 2)
  set m := v3Hist n k p ∅
  have h0 : (matchingVerts (∅ : Finset (Finset (Fin n)))).card = 0 := by
    unfold matchingVerts; simp
  have hl : ∑ i ∈ I, (m i : ℝ) = (k : ℝ) := by
    have := hs.sum_l
    rw [Finset.card_empty, Nat.sub_zero] at this
    exact_mod_cast this
  have hv : ∑ i ∈ I, (i : ℝ) * (m i : ℝ) = (n : ℝ) := by
    have := hs.sum_v
    rw [h0, Nat.sub_zero] at this
    exact_mod_cast this
  have hF : v3FE n k p = ∑ i ∈ I, (m i : ℝ) * ((i : ℝ) * ((i : ℝ) - 1) / 2) := by
    unfold v3FE
    rw [v3HF_eq_sum R hempty]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_choose_two]
  have hn := S.n_pos
  have hb' := abs_le.mp hb
  set s := (n : ℝ) / (k : ℝ) with hsdef
  have hnks : (k : ℝ) * s = (n : ℝ) := by rw [hsdef]; field_simp
  have hup : v3FE n k p ≤ (n : ℝ) * ((v3ACut n p : ℝ) - 3) / 2 := by
    rw [hF, ← hv, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi2 : (i : ℝ) ≤ (v3ACut n p : ℝ) - 2 := by
      have h1 := (Finset.mem_Icc.mp hi).2
      have h2 := S.a_ge
      have h3 : i + 2 ≤ v3ACut n p := by omega
      have h4 : ((i + 2 : ℕ) : ℝ) ≤ (v3ACut n p : ℝ) := by exact_mod_cast h3
      push_cast at h4; linarith only [h4]
    have h5 : 0 ≤ (m i : ℝ) * (i : ℝ) := by positivity
    have h6 := mul_le_mul_of_nonneg_left (show (i : ℝ) - 1 ≤ (v3ACut n p : ℝ) - 3 by
      linarith only [hi2]) h5
    linarith only [h6]
  have hlo : (n : ℝ) * (s - 1) / 2 ≤ v3FE n k p := by
    have h1 : 0 ≤ ∑ i ∈ I, (m i : ℝ) * ((i : ℝ) - s) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have h2 : ∑ i ∈ I, (m i : ℝ) * ((i : ℝ) - s) ^ 2
        = 2 * (∑ i ∈ I, (m i : ℝ) * ((i : ℝ) * ((i : ℝ) - 1) / 2))
          + (1 - 2 * s) * (∑ i ∈ I, (i : ℝ) * (m i : ℝ)) + s ^ 2 * ∑ i ∈ I, (m i : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, ← hF, hv, hl] at h1
    have h3 : s ^ 2 * (k : ℝ) = s * (n : ℝ) := by rw [← hnks]; ring
    rw [h3] at h1
    linarith only [h1]
  rw [abs_le]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (show v3S0 n p - 3 / 2 ≤ s - 1 by linarith only [hb'.1]) hn.le
    have h2 : 0 ≤ (n : ℝ) * v3H p := mul_nonneg hn.le (le_trans (by norm_num) S.H_big)
    linarith only [hlo, h1, h2, hn]
  · have h1 := mul_le_mul_of_nonneg_left
      (show (v3ACut n p : ℝ) - 3 ≤ v3S0 n p + 2 * v3H p + 1 by linarith only [S.a_hi]) hn.le
    linarith only [hup, h1, hn]

/-- All exponents that occur in the frozen-density arguments. -/
structure V3TiltExp (n k : ℕ) (p p' : ℝ) : Prop where
  θ_small : 2 * v3Theta n k p p' ≤ 1 / 4
  lin : |(n.choose 2 : ℝ) * Real.log (v3Lam p' (v3Theta n k p p'))
      - v3Theta n k p p' * (p' * (n.choose 2 : ℝ)) - v3J0 n p| ≤ v3Gap n p / 100
  force : |v3FE n k p * Real.log (v3Lam p' (v3Theta n k p p')) - 2 * v3J0 n p| ≤ v3Gap n p / 100
  frozen : |v3q p' - v3q p| * v3FE n k p ≤ v3Gap n p / 100
  quad : (n.choose 2 : ℝ) * (Real.log (v3Lam p' (2 * v3Theta n k p p'))
        - 2 * Real.log (v3Lam p' (v3Theta n k p p')))
      - 2 * v3FE n k p * (Real.log (v3Lam p' (2 * v3Theta n k p p'))
        - Real.log (v3Lam p' (v3Theta n k p p')))
      + 2 * (Real.exp (v3q (v3PT p' (2 * v3Theta n k p p'))) - 1) * v3FE n k p * v3FE n k p
        / (n : ℝ) ^ 2 ≤ 1 / v3L n

theorem v3_tilt_exp {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p') :
    V3TiltExp n k p p' := by
  have B := R.base
  have S := B.sizes
  have T := v3_tilt_facts R hf
  obtain ⟨hlogL, hlog100⟩ := v3_logL_small B
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩ := v3_gap_facts B
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hH100 : (100 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hH_pos : 0 < v3H p := by linarith only [hH1]
  have hn := S.n_pos
  have hsqH1 : 1 ≤ Real.sqrt (v3H p) := Real.one_le_sqrt.mpr hH1
  have hN_pos : 0 < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) T.N_lo
  set N := (n.choose 2 : ℝ) with hN
  set θ := v3Theta n k p p' with hθ
  set F := v3FE n k p with hF
  have hθ_pos : 0 < θ := T.θ_pos
  have hFeq : F = N * (1 - p') * θ := T.F_eq
  have hr_pos : 0 < 1 - p' := by linarith only [T.p'_le]
  have hF_pos : 0 < F := by rw [hFeq]; positivity
  -- smallness
  have hpow : ∀ j : ℕ, j ≤ 200 → (v3L n) ^ j ≤ (n : ℝ) := fun j hj =>
    (pow_le_pow_right₀ hL1 hj).trans S.n_ge
  have hθ_L : θ * (v3L n) ^ 50 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right T.θ_hi (by positivity : 0 ≤ (v3L n) ^ 50)
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, div_le_one hn]
    calc 10 * (v3L n) ^ 2 * (v3L n) ^ 50 = 10 * (v3L n) ^ 52 := by ring
      _ ≤ v3L n * (v3L n) ^ 52 :=
        mul_le_mul_of_nonneg_right (by linarith only [hL100]) (by positivity)
      _ = (v3L n) ^ 53 := by ring
      _ ≤ (n : ℝ) := hpow 53 (by norm_num)
  have hθ_small : 2 * θ ≤ 1 / 4 := by
    have h1 : (8 : ℝ) ≤ (v3L n) ^ 50 :=
      (show (8 : ℝ) ≤ v3L n by linarith only [hL100]).trans (le_self_pow₀ hL1 (by norm_num))
    nlinarith only [hθ_L, mul_le_mul_of_nonneg_left h1 hθ_pos.le]
  -- `N θ³ ≤ 1 / L²⁰`
  have hNθ3 : N * θ ^ 3 * (v3L n) ^ 20 ≤ 1 := by
    have h1 : θ ^ 3 ≤ (10 * (v3L n) ^ 2 / (n : ℝ)) ^ 3 := pow_le_pow_left₀ hθ_pos.le T.θ_hi 3
    have h2 : N * θ ^ 3 ≤ (n : ℝ) ^ 2 / 2 * (10 * (v3L n) ^ 2 / (n : ℝ)) ^ 3 :=
      mul_le_mul T.N_hi h1 (by positivity) (by positivity)
    have h3 : (n : ℝ) ^ 2 / 2 * (10 * (v3L n) ^ 2 / (n : ℝ)) ^ 3 = 500 * (v3L n) ^ 6 / (n : ℝ) := by
      field_simp; ring
    rw [h3] at h2
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_one hn]
    calc 500 * (v3L n) ^ 6 * (v3L n) ^ 20 = 500 * (v3L n) ^ 26 := by ring
      _ ≤ v3L n * (v3L n) ^ 26 := mul_le_mul_of_nonneg_right
          (le_trans (by norm_num) S.L_big) (by positivity)
      _ = (v3L n) ^ 27 := by ring
      _ ≤ (n : ℝ) := hpow 27 (by norm_num)
  set e := N * θ ^ 3 with he
  have he0 : 0 ≤ e := by positivity
  have he1 : 1000 * v3L n * e ≤ 1 := by
    have h1 : 1000 * v3L n ≤ (v3L n) ^ 20 := by
      calc 1000 * v3L n ≤ v3L n * v3L n := mul_le_mul_of_nonneg_right
            (le_trans (by norm_num) S.L_big) hL_pos.le
        _ = (v3L n) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)
    have := mul_le_mul_of_nonneg_right h1 he0
    linarith only [this, hNθ3]
  have he2 : 1000 * e ≤ 1 := by nlinarith only [he1, he0, hL1]
  obtain ⟨hl1, -, -⟩ := v3_log_lam T.p'_pos.le (by linarith only [T.p'_le]) hθ_pos.le
    (by linarith only [hθ_small, hθ_pos] : θ ≤ 1 / 4)
  obtain ⟨hl2, -, -⟩ := v3_log_lam T.p'_pos.le (by linarith only [T.p'_le])
    (by linarith only [hθ_pos] : 0 ≤ 2 * θ) hθ_small
  set l1 := Real.log (v3Lam p' θ)
  set l2 := Real.log (v3Lam p' (2 * θ))
  set J' := N * p' * (1 - p') * θ ^ 2 / 2 with hJ'
  -- comparison of `J'` with `J₀`
  have hJJ : |J' - v3J0 n p| ≤ 16 * (v3H p * v3L n) := by
    have h1p : 0 < 1 - p := by linarith only [R.hp1]
    have hJ'2 : J' = p' / (1 - p') * F ^ 2 / (2 * N) := by
      rw [hJ', hFeq]; field_simp
    have hJ0 : v3J0 n p = p / (1 - p) * ((n : ℝ) * v3S0 n p / 2) ^ 2 / (2 * N) := rfl
    have hsplit : J' - v3J0 n p = (p' / (1 - p') - p / (1 - p)) * (F ^ 2 / (2 * N))
        + p / (1 - p) * ((F - (n : ℝ) * v3S0 n p / 2) * (F + (n : ℝ) * v3S0 n p / 2) / (2 * N)) := by
      rw [hJ'2, hJ0]; ring
    have hs0_pos : 0 < v3S0 n p := lt_of_lt_of_le (by positivity) S.s0_lo
    have hinvN : 1 / (2 * N) ≤ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [T.N_lo]
    have hsL : v3S0 n p ≤ (v3L n) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right S.H_le hL_pos.le, S.s0_hi]
    have ht1 : |(p' / (1 - p') - p / (1 - p)) * (F ^ 2 / (2 * N))| ≤ 1 := by
      have h2 : p' / (1 - p') - p / (1 - p) = (p' - p) / ((1 - p') * (1 - p)) := by
        field_simp; ring
      have h3 : (1 : ℝ) / 5 ≤ (1 - p') * (1 - p) := by nlinarith only [T.p'_le, R.hp1]
      have h4 : |p' / (1 - p') - p / (1 - p)| ≤ 5 * |p' - p| := by
        rw [h2, abs_div, abs_of_pos (mul_pos hr_pos h1p), div_le_iff₀ (mul_pos hr_pos h1p)]
        nlinarith only [h3, abs_nonneg (p' - p)]
      have h5 : |p' - p| ≤ v3L n / (n : ℝ) := by
        refine T.p_close.trans ?_
        rw [div_le_div_iff₀ (by positivity) hn]
        have h6 : 4 * Real.log (v3L n) ≤ v3L n := by linarith only [hlogL, hlog100]
        have h7 : (n : ℝ) ≤ (n : ℝ) * Real.sqrt (v3H p) := le_mul_of_one_le_right hn.le hsqH1
        exact mul_le_mul h6 h7 hn.le hL_pos.le
      have h6 : F ^ 2 / (2 * N) ≤ 2 * (v3L n) ^ 4 := by
        have h7 : F ^ 2 ≤ ((n : ℝ) * (v3L n) ^ 2) ^ 2 :=
          pow_le_pow_left₀ hF_pos.le (T.F_hi.trans (mul_le_mul_of_nonneg_left hsL hn.le)) 2
        rw [div_le_iff₀ (by positivity)]
        calc F ^ 2 ≤ ((n : ℝ) * (v3L n) ^ 2) ^ 2 := h7
          _ = 2 * (v3L n) ^ 4 * (2 * ((n : ℝ) ^ 2 / 4)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [T.N_lo]) (by positivity)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ F ^ 2 / (2 * N))]
      calc |p' / (1 - p') - p / (1 - p)| * (F ^ 2 / (2 * N))
          ≤ (5 * (v3L n / (n : ℝ))) * (2 * (v3L n) ^ 4) :=
            mul_le_mul (h4.trans (by linarith only [h5])) h6 (by positivity) (by positivity)
        _ = 10 * (v3L n) ^ 5 / (n : ℝ) := by ring
        _ ≤ 1 := by
          rw [div_le_one hn]
          calc 10 * (v3L n) ^ 5 ≤ v3L n * (v3L n) ^ 5 :=
                mul_le_mul_of_nonneg_right (by linarith only [hL100]) (by positivity)
            _ = (v3L n) ^ 6 := by ring
            _ ≤ (n : ℝ) := hpow 6 (by norm_num)
    have ht2 : |p / (1 - p) * ((F - (n : ℝ) * v3S0 n p / 2) * (F + (n : ℝ) * v3S0 n p / 2)
        / (2 * N))| ≤ 15 * (v3H p * v3L n) := by
      have h2 : 0 ≤ p / (1 - p) := div_nonneg R.hp0.le h1p.le
      have h3 : p / (1 - p) ≤ 2 / v3H p := by
        have h4 : p ≤ 1 / v3H p := by rw [← S.q_eq]; exact v3q_ge_p (by linarith only [R.hp1])
        rw [div_le_iff₀ h1p]
        have h5 : 0 < 1 / v3H p := by positivity
        have h6 : 2 / v3H p = 2 * (1 / v3H p) := by ring
        rw [h6]; nlinarith only [h4, h5, R.hp1]
      have h4 := v3FE_sharp R
      have h5 : 0 ≤ F + (n : ℝ) * v3S0 n p / 2 := by positivity
      have h6 : F + (n : ℝ) * v3S0 n p / 2 ≤ 3 / 2 * ((n : ℝ) * v3S0 n p) := by
        linarith only [T.F_hi]
      rw [abs_mul, abs_of_nonneg h2, abs_div, abs_mul, abs_of_nonneg h5,
        abs_of_pos (by positivity : 0 < 2 * N), div_eq_mul_one_div _ (2 * N)]
      calc p / (1 - p) * (|F - (n : ℝ) * v3S0 n p / 2| * (F + (n : ℝ) * v3S0 n p / 2) * (1 / (2 * N)))
          ≤ 2 / v3H p * ((n : ℝ) * (v3H p + 3) * (3 / 2 * ((n : ℝ) * v3S0 n p)) * (2 / (n : ℝ) ^ 2)) := by
            refine mul_le_mul h3 ?_ (by positivity) (by positivity)
            refine mul_le_mul ?_ hinvN (by positivity) (by positivity)
            exact mul_le_mul h4 h6 h5 (by positivity)
        _ = 6 * v3S0 n p * ((v3H p + 3) / v3H p) := by field_simp; ring
        _ ≤ 6 * v3S0 n p * (5 / 4) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ hH_pos]; linarith only [hH100]
        _ ≤ 15 * (v3H p * v3L n) := by linarith only [S.s0_hi]
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h7 : (1 : ℝ) ≤ v3H p * v3L n := by nlinarith only [hH1, hL1]
    linarith only [ht1, ht2, h7]
  have hJJ' := abs_le.mp hJJ
  have hNl1 : |N * l1 - θ * (p' * N) - J'| ≤ 11 * e := by
    have h1 : N * l1 - θ * (p' * N) - J' = N * (l1 - p' * θ - p' * (1 - p') * θ ^ 2 / 2) := by
      rw [hJ']; ring
    rw [h1, abs_mul, abs_of_pos hN_pos, he]
    calc N * |l1 - p' * θ - p' * (1 - p') * θ ^ 2 / 2| ≤ N * (11 * θ ^ 3) :=
          mul_le_mul_of_nonneg_left hl1 hN_pos.le
      _ = _ := by ring
  have hr1 : 1 - p' ≤ 1 := by linarith only [T.p'_pos]
  have hp'1 : p' ≤ 1 := by linarith only [T.p'_le]
  have hNθ2_nonneg : 0 ≤ N * θ * θ ^ 3 := by positivity
  have hθ1 : θ ≤ 1 / 8 := by linarith only [hθ_small]
  have hNθ4 : N * θ * θ ^ 3 ≤ e / 8 := by
    have : N * θ * θ ^ 3 = θ * e := by rw [he]; ring
    rw [this]; nlinarith only [hθ1, he0]
  have hFl : ∀ (l : ℝ) (i C : ℝ), |l - p' * (i * θ) - p' * (1 - p') * (i * θ) ^ 2 / 2| ≤ C * θ ^ 3 →
      0 ≤ C → |F * l - 2 * i * J' - (i ^ 2) * (F * p' * (1 - p') * θ ^ 2 / 2)| ≤ C * e := by
    intro l i C hC hC0
    have h1 : F * l - 2 * i * J' - (i ^ 2) * (F * p' * (1 - p') * θ ^ 2 / 2)
        = F * (l - p' * (i * θ) - p' * (1 - p') * (i * θ) ^ 2 / 2) := by
      rw [hJ', hFeq]; ring
    rw [h1, abs_mul, abs_of_pos hF_pos]
    have hFN : F ≤ N := by
      rw [hFeq]
      calc N * (1 - p') * θ ≤ N * 1 * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hr1 hN_pos.le)
              (by linarith only [hθ1]) hθ_pos.le (by positivity)
        _ = N := by ring
    calc F * |l - p' * (i * θ) - p' * (1 - p') * (i * θ) ^ 2 / 2| ≤ N * (C * θ ^ 3) :=
          mul_le_mul hFN hC (abs_nonneg _) hN_pos.le
      _ = C * e := by rw [he]; ring
  set K := F * p' * (1 - p') * θ ^ 2 / 2 with hK
  have hK0 : 0 ≤ K := by have := T.p'_pos; positivity
  have hK1 : K ≤ e := by
    rw [hK, hFeq, he]
    have h1 : N * (1 - p') * θ * p' * (1 - p') * θ ^ 2 / 2
        = N * θ ^ 3 * (((1 - p') * (1 - p')) * p' / 2) := by ring
    rw [h1]
    refine mul_le_of_le_one_right he0 ?_
    have h2 : (1 - p') * (1 - p') ≤ 1 := by nlinarith only [hr1, hr_pos]
    have h3 : (1 - p') * (1 - p') * p' ≤ 1 * 1 :=
      mul_le_mul h2 hp'1 T.p'_pos.le zero_le_one
    linarith only [h3]
  have hF1 := hFl l1 1 11 (by simpa using hl1) (by norm_num)
  have hF2 := hFl l2 2 88 (by
    refine hl2.trans (le_of_eq ?_); ring) (by norm_num)
  have hNl1' := abs_le.mp hNl1
  have hF1' := abs_le.mp hF1
  have hF2' := abs_le.mp hF2
  have hNl2 : |N * l2 - 2 * θ * (p' * N) - 4 * J'| ≤ 88 * e := by
    have h1 : N * l2 - 2 * θ * (p' * N) - 4 * J'
        = N * (l2 - p' * (2 * θ) - p' * (1 - p') * (2 * θ) ^ 2 / 2) := by rw [hJ']; ring
    rw [h1, abs_mul, abs_of_pos hN_pos, he]
    calc N * |l2 - p' * (2 * θ) - p' * (1 - p') * (2 * θ) ^ 2 / 2| ≤ N * (11 * (2 * θ) ^ 3) :=
          mul_le_mul_of_nonneg_left hl2 hN_pos.le
      _ = _ := by ring
  have hNl2' := abs_le.mp hNl2
  refine ⟨hθ_small, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith only [hNl1'.1, hNl1'.2, hJJ'.1, hJJ'.2, he2, hg4, hg5, hL1]
  · rw [abs_le]
    constructor <;>
      linarith only [hF1'.1, hF1'.2, hJJ'.1, hJJ'.2, he2, he0, hK0, hK1, hg4, hg5, hL1]
  · calc |v3q p' - v3q p| * F
        ≤ 10 * Real.log (v3L n) / ((n : ℝ) * Real.sqrt (v3H p)) * ((n : ℝ) * (2 * (v3H p * v3L n))) :=
          mul_le_mul T.q_close (T.F_hi.trans (mul_le_mul_of_nonneg_left S.s0_hi hn.le)) hF_pos.le
            (by have := S.logL_pos; positivity)
      _ = 20 * Real.log (v3L n) * v3L n * (v3H p / Real.sqrt (v3H p)) := by field_simp; ring
      _ = 20 * Real.log (v3L n) * v3L n * Real.sqrt (v3H p) := by rw [Real.div_sqrt]
      _ ≤ v3Gap n p / 100 := by
          have : 0 ≤ Real.log (v3L n) * v3L n * Real.sqrt (v3H p) := by
            have := S.logL_pos; positivity
          linarith only [hg6, this]
  · -- the quadratic cancellation
    have hlam2 : 0 < v3Lam p' (2 * θ) := by
      unfold v3Lam; have := T.p'_pos; positivity
    have hz : Real.exp (v3q (v3PT p' (2 * θ))) - 1 = p' / (1 - p') * Real.exp (2 * θ) := by
      have h1 : 1 - v3PT p' (2 * θ) = (1 - p') / v3Lam p' (2 * θ) := by
        unfold v3PT
        rw [eq_div_iff hlam2.ne', sub_mul, div_mul_cancel₀ _ hlam2.ne', one_mul]
        unfold v3Lam; ring
      unfold v3q
      rw [Real.exp_neg, h1, Real.exp_log (div_pos hr_pos hlam2), inv_div]
      unfold v3Lam
      field_simp
      ring
    have hexp2 : Real.exp (2 * θ) ≤ 1 + 4 * θ := by
      have h1 := (abs_le.mp (abs_exp_sub_lin_le (u := 2 * θ) (by linarith only [hθ_small]))).2
      nlinarith only [h1, hθ1, hθ_pos]
    have hquad : 2 * (p' / (1 - p') * Real.exp (2 * θ)) * F * F / (n : ℝ) ^ 2 ≤ 2 * J' + 4 * e := by
      have h1 : 2 * (p' / (1 - p') * Real.exp (2 * θ)) * F * F / (n : ℝ) ^ 2
          = (2 * J') * Real.exp (2 * θ) * (2 * N / (n : ℝ) ^ 2) := by
        rw [hJ', hFeq]; field_simp
      have h2 : 2 * N / (n : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [T.N_hi]
      have hJ'0 : 0 ≤ J' := by rw [hJ']; have := T.p'_pos; positivity
      have h3 : 2 * J' * θ ≤ e := by
        rw [hJ', he]
        have h4 : 2 * (N * p' * (1 - p') * θ ^ 2 / 2) * θ = N * θ ^ 3 * (p' * (1 - p')) := by ring
        rw [h4]
        refine mul_le_of_le_one_right he0 ?_
        nlinarith only [hp'1, hr1, T.p'_pos, hr_pos]
      rw [h1]
      calc (2 * J') * Real.exp (2 * θ) * (2 * N / (n : ℝ) ^ 2) ≤ (2 * J') * (1 + 4 * θ) * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hexp2 (by linarith only [hJ'0])) h2
              (by positivity) ?_
            have := hθ_pos; positivity
        _ = 2 * J' + 4 * (2 * J' * θ) := by ring
        _ ≤ _ := by linarith only [h3]
    rw [hz]
    have hfin : 1000 * e ≤ 1 / v3L n := by
      rw [le_div_iff₀ hL_pos]; linarith only [he1]
    linarith only [hNl1'.1, hNl2'.2, hF1'.2, hF2'.1, hquad, hK0, hK1, he0, hfin]

end ChiGnpE2E
