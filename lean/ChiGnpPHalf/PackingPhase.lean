module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-!
# Packing Phase Functional and Branch-Split Parameters for `p ≤ 1 - e^{-100/143}`

This module formalizes the packing functional `I(t) = t + (1 - t) log (1 - t)`, the
packing-pressure curve `J_A(t) = A I(t) / t`, the price curve `K_A(t) = -A log (1 - t)`,
existence and uniqueness of the packing root `t_p(A, x) = J_A⁻¹(x)`, the branch-split
cutoff parameters for `p ≤ 1 - exp(-100/143) > 1/2`, and exact Taylor bounds for `exp`.

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher.
License: MIT.
-/

@[expose] public section

namespace ChiGnpPHalf

open Real Set Filter Topology

/-! ### Elementary Taylor bounds for `exp` -/

/-- Fourth-order upper bound `exp x ≤ 1 + x + x^2/2 + x^3/6 + x^4/12` on `[0, 2]`. -/
theorem exp_le_taylor4 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12 := by
  let f : ℝ → ℝ := fun u => Real.exp (-u) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 12)
  have hf_deriv : ∀ u, HasDerivAt f (Real.exp (-u) * (u ^ 3 * (2 - u) / 12)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
      have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
      simpa [Function.comp_def] using h
    have h2 : HasDerivAt (fun u : ℝ => 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 12)
        (1 + u + u ^ 2 / 2 + u ^ 3 / 3) u := by
      have d1 : HasDerivAt (fun u : ℝ => (1 : ℝ)) 0 u := hasDerivAt_const u 1
      have d2 : HasDerivAt (fun u : ℝ => u) 1 u := hasDerivAt_id u
      have d3 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * u ^ (2 - 1) / 2) u :=
        (hasDerivAt_pow 2 u).div_const 2
      have d4 : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (3 * u ^ (3 - 1) / 6) u :=
        (hasDerivAt_pow 3 u).div_const 6
      have d5 : HasDerivAt (fun u : ℝ => u ^ 4 / 12) (4 * u ^ (4 - 1) / 12) u :=
        (hasDerivAt_pow 4 u).div_const 12
      convert (((d1.add d2).add d3).add d4).add d5 using 1
      ring
    convert h1.mul h2 using 1
    ring
  have hmono : MonotoneOn f (Icc 0 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
    · exact fun u _ => (hf_deriv u).continuousAt.continuousWithinAt
    · exact fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hf_deriv u).deriv]
      exact mul_nonneg (Real.exp_pos _).le (div_nonneg (mul_nonneg (pow_nonneg hu.1.le 3) (by linarith [hu.2])) (by norm_num))
  have h1 : f 0 ≤ f x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx2⟩ hx0
  have h0 : f 0 = 1 := by simp [f]
  rw [h0] at h1
  have hexp : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  calc
    Real.exp x = Real.exp x * 1 := (mul_one _).symm
    _ ≤ Real.exp x * f x := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    _ = (Real.exp x * Real.exp (-x)) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12) := by
      simp only [f]; ring
    _ = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12 := by rw [hexp, one_mul]

/-- Third-order lower bound `1 - x + x^2/2 - x^3/6 ≤ exp (-x)` for `x ≥ 0`. -/
theorem taylor3_le_exp_neg {x : ℝ} (hx0 : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  let f : ℝ → ℝ := fun u => Real.exp u * (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
  have hf_deriv : ∀ u, HasDerivAt f (Real.exp u * (-(u ^ 3 / 6))) u := by
    intro u
    have h1 : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
    have h2 : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2 - u ^ 3 / 6)
        (-1 + u - u ^ 2 / 2) u := by
      have d1 : HasDerivAt (fun u : ℝ => (1 : ℝ)) 0 u := hasDerivAt_const u 1
      have d2 : HasDerivAt (fun u : ℝ => u) 1 u := hasDerivAt_id u
      have d3 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * u ^ (2 - 1) / 2) u :=
        (hasDerivAt_pow 2 u).div_const 2
      have d4 : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (3 * u ^ (3 - 1) / 6) u :=
        (hasDerivAt_pow 3 u).div_const 6
      convert ((d1.sub d2).add d3).sub d4 using 1
      ring
    convert h1.mul h2 using 1
    ring
  have hanti : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun u _ => (hf_deriv u).continuousAt.continuousWithinAt
    · exact fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hf_deriv u).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [pow_nonneg hu.le 3])
  have hle : f x ≤ f 0 := hanti le_rfl hx0 hx0
  have h0 : f 0 = 1 := by simp [f]
  rw [h0] at hle
  have hexp : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  calc
    1 - x + x ^ 2 / 2 - x ^ 3 / 6
        = (Real.exp (-x) * Real.exp x) * (1 - x + x ^ 2 / 2 - x ^ 3 / 6) := by
          rw [hexp, one_mul]
    _ = Real.exp (-x) * f x := by simp only [f]; ring
    _ ≤ Real.exp (-x) * 1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-x) := mul_one _

/-- Fourth-order upper bound `exp (-x) ≤ 1 - x + x^2/2 - x^3/6 + x^4/24` for `x ≥ 0`. -/
theorem exp_neg_le_taylor4 {x : ℝ} (hx0 : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun u => Real.exp u * (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24)
  have hf_deriv : ∀ u, HasDerivAt f (Real.exp u * (u ^ 4 / 24)) u := by
    intro u
    have h1 : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
    have h2 : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24)
        (-1 + u - u ^ 2 / 2 + u ^ 3 / 6) u := by
      have d1 : HasDerivAt (fun u : ℝ => (1 : ℝ)) 0 u := hasDerivAt_const u 1
      have d2 : HasDerivAt (fun u : ℝ => u) 1 u := hasDerivAt_id u
      have d3 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * u ^ (2 - 1) / 2) u :=
        (hasDerivAt_pow 2 u).div_const 2
      have d4 : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (3 * u ^ (3 - 1) / 6) u :=
        (hasDerivAt_pow 3 u).div_const 6
      have d5 : HasDerivAt (fun u : ℝ => u ^ 4 / 24) (4 * u ^ (4 - 1) / 24) u :=
        (hasDerivAt_pow 4 u).div_const 24
      convert (((d1.sub d2).add d3).sub d4).add d5 using 1
      ring
    convert h1.mul h2 using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u _ => (hf_deriv u).continuousAt.continuousWithinAt
    · exact fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hf_deriv u).deriv]
      exact mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg hu.le 4) (by norm_num))
  have hge : f 0 ≤ f x := hmono le_rfl hx0 hx0
  have h0 : f 0 = 1 := by simp [f]
  rw [h0] at hge
  have hexp : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  calc
    Real.exp (-x) = Real.exp (-x) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-x) * f x := mul_le_mul_of_nonneg_left hge (Real.exp_pos _).le
    _ = (Real.exp (-x) * Real.exp x) * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) := by
      simp only [f]; ring
    _ = 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by rw [hexp, one_mul]

/-- Lower bound `1 + x + x^2/2 + x^3/6 + x^4/24 ≤ exp x` for `x ≥ 0`. -/
theorem taylor4_le_exp {x : ℝ} (hx0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx0 5
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-! ### Packing functional and branch-split parameters -/

/-- The binary packing entropy functional `I(t) = t + (1 - t) log (1 - t)`. -/
noncomputable def packI (t : ℝ) : ℝ := t + (1 - t) * Real.log (1 - t)

/-- The packing-pressure curve `J_A(t) = A * I(t) / t`. -/
noncomputable def packJ (A t : ℝ) : ℝ := A * packI t / t

/-- The edge-price curve `K_A(t) = -A * log (1 - t)`. -/
noncomputable def priceK (A t : ℝ) : ℝ := -A * Real.log (1 - t)

/-- The extended edge-density threshold `p_max = 1 - exp(-100/143) ≈ 0.5030673 > 1/2`. -/
noncomputable def pMax : ℝ := 1 - Real.exp (-(100 : ℝ) / 143)

/-- The parameter `A(1/2) = 2 / log 2 ≈ 2.88539`. -/
noncomputable def halfA : ℝ := 2 / Real.log 2

/-- Branch-split multiplicity cutoff `r(X)`: `3` on `X ≤ 0.16`, `2` on `X > 0.16`. -/
noncomputable def branchR (X : ℝ) : ℕ := if X ≤ 0.16 then 3 else 2

/-- Branch-split weight cutoff `K(X)`: `0.468` on `X ≤ 0.16`, `min (0.497 X) 0.39` on `X > 0.16`. -/
noncomputable def branchK (X : ℝ) : ℝ := if X ≤ 0.16 then 0.468 else min (0.497 * X) 0.39

/-- Branch-split transfer exponent `ν(X)`: `0.42` on `X ≤ 0.16`, `0.25` on `X > 0.16`. -/
noncomputable def branchNu (X : ℝ) : ℝ := if X ≤ 0.16 then 0.42 else 0.25

/-- Minimum survival probability `v_min(A, X) = exp (-K(X) / A)`. -/
noncomputable def vMin (A X : ℝ) : ℝ := Real.exp (-branchK X / A)

/-- Typical fraction of matched blocks `t = min(B, t_p)`. -/
def typicalFrac (B tp : ℝ) : ℝ := min B tp

/-! ### Threshold verification (`p_max > 1/2`, `halfA`, `vMin > 0.849`) -/

theorem pMax_gt_half : (1 : ℝ) / 2 < pMax := by
  unfold pMax
  have hlog : Real.log 2 < (100 : ℝ) / 143 := by
    have h := Real.log_two_lt_d9
    linarith
  have hexp : Real.exp (-(100 : ℝ) / 143) < Real.exp (-Real.log 2) := by
    apply Real.exp_lt_exp.mpr
    linarith
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  linarith

theorem pMax_lt_506 : pMax < (0.506 : ℝ) := by
  unfold pMax
  have h := exp_le_taylor4 (x := (100 : ℝ) / 143) (by norm_num) (by norm_num)
  have hpos : 0 < Real.exp ((100 : ℝ) / 143) := Real.exp_pos _
  have hinv : (1 : ℝ) / (1 + 100 / 143 + (100 / 143) ^ 2 / 2 + (100 / 143) ^ 3 / 6 +
      (100 / 143) ^ 4 / 12) ≤ Real.exp (-(100 : ℝ) / 143) := by
    rw [neg_div, Real.exp_neg, one_div]
    exact inv_anti₀ hpos h
  have hnum : (0.494 : ℝ) < 1 / (1 + 100 / 143 + (100 / 143) ^ 2 / 2 + (100 / 143) ^ 3 / 6 +
      (100 / 143) ^ 4 / 12) := by norm_num
  linarith

theorem halfA_gt_2885 : (2.885 : ℝ) < halfA := by
  unfold halfA
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hpos]
  have h := Real.log_two_lt_d9
  linarith

theorem halfA_lt_2886 : halfA < (2.886 : ℝ) := by
  unfold halfA
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hpos]
  have h := Real.log_two_gt_d9
  linarith

theorem halfA_mem_range : halfA ∈ Icc (2.86 : ℝ) 13 :=
  ⟨by linarith [halfA_gt_2885], by linarith [halfA_lt_2886]⟩

theorem branchK_le (X : ℝ) : branchK X ≤ 0.468 := by
  unfold branchK
  split_ifs
  · exact le_rfl
  · exact (min_le_right _ _).trans (by norm_num)

theorem branchK_pos (X : ℝ) : 0 < branchK X := by
  unfold branchK
  split_ifs with h
  · norm_num
  · exact lt_min (by linarith) (by norm_num)

theorem branchK_nonneg (X : ℝ) : 0 ≤ branchK X := (branchK_pos X).le

theorem vMin_gt_0849 {A X : ℝ} (hA : 2.86 ≤ A) : (0.849 : ℝ) < vMin A X := by
  unfold vMin
  have hApos : 0 < A := by linarith
  have hK : branchK X ≤ 0.468 := branchK_le X
  have hratio : -(0.468 : ℝ) / 2.86 ≤ -branchK X / A := by
    have h1 : branchK X / A ≤ 0.468 / 2.86 := by
      calc
        branchK X / A ≤ 0.468 / A := div_le_div_of_nonneg_right hK hApos.le
        _ ≤ 0.468 / 2.86 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA
    rw [neg_div, neg_div]
    linarith
  have hmono : Real.exp (-(0.468 : ℝ) / 2.86) ≤ Real.exp (-branchK X / A) :=
    Real.exp_le_exp.mpr hratio
  have htay : (1 : ℝ) - 0.468 / 2.86 + (0.468 / 2.86) ^ 2 / 2 - (0.468 / 2.86) ^ 3 / 6 ≤
      Real.exp (-(0.468 / 2.86)) := taylor3_le_exp_neg (by norm_num)
  have hnum : (0.849 : ℝ) < 1 - 0.468 / 2.86 + (0.468 / 2.86) ^ 2 / 2 -
      (0.468 / 2.86) ^ 3 / 6 := by norm_num
  have heq : -(0.468 : ℝ) / 2.86 = -(0.468 / 2.86) := by ring
  rw [heq] at hmono
  linarith

/-! ### Calculus and monotonicity of `packI`, `packJ`, and `priceK` -/

theorem hasDerivAt_packI {t : ℝ} (ht : t < 1) :
    HasDerivAt packI (-Real.log (1 - t)) t := by
  have h1t : 1 - t ≠ 0 := by linarith
  have d1 : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
  have dsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    simpa using h
  have dlog : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((-1) / (1 - t)) t := by
    have h := (Real.hasDerivAt_log h1t).comp t dsub
    change HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((1 - t)⁻¹ * (-1)) t at h
    convert h using 1
    ring
  have dprod : HasDerivAt (fun u : ℝ => (1 - u) * Real.log (1 - u))
      ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) t := dsub.fun_mul dlog
  have hadd := d1.fun_add dprod
  change HasDerivAt (fun u => u + (1 - u) * Real.log (1 - u)) (-Real.log (1 - t)) t
  convert hadd using 1
  field_simp [h1t]
  ring

theorem packI_zero : packI 0 = 0 := by
  simp [packI]

theorem neg_t_sub_log_one_sub_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < -t - Real.log (1 - t) := by
  have h1t : 0 < 1 - t := by linarith
  have hne : 1 - t ≠ 1 := by linarith
  have hlt : Real.log (1 - t) < (1 - t) - 1 := Real.log_lt_sub_one_of_pos h1t hne
  linarith

theorem packI_ge_half_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ^ 2 / 2 ≤ packI t := by
  let g : ℝ → ℝ := fun u => packI u - u ^ 2 / 2
  have hg : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt g (-Real.log (1 - u) - u) u := by
    intro u hu
    have d1 := hasDerivAt_packI hu.2
    have d2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * u ^ (2 - 1) / 2) u :=
      (hasDerivAt_pow 2 u).div_const 2
    convert d1.sub d2 using 1
    ring
  have hmono : MonotoneOn g (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun u hu => (hg u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hg u ⟨hu.1.le, hu.2⟩).deriv]
      have hpos := neg_t_sub_log_one_sub_pos hu.1 hu.2
      linarith
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have hg0 : g 0 = 0 := by simp [g, packI]
  rw [hg0] at h0
  dsimp [g] at h0
  linarith

theorem packI_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < packI t := by
  have h := packI_ge_half_sq ht0.le ht1
  have hsq : 0 < t ^ 2 / 2 := by positivity
  linarith

theorem packI_strictMono : StrictMonoOn packI (Ico 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
  · exact fun u hu => (hasDerivAt_packI hu.2).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ico] at hu
    rw [(hasDerivAt_packI hu.2).deriv]
    have hlt : Real.log (1 - u) < 0 := Real.log_neg (by linarith [hu.2]) (by linarith [hu.1])
    linarith

theorem hasDerivAt_packJ {A t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (packJ A) (A * (-t - Real.log (1 - t)) / t ^ 2) t := by
  have htne : t ≠ 0 := ht0.ne'
  have dnum : HasDerivAt (fun u => A * packI u) (A * (-Real.log (1 - t))) t :=
    (hasDerivAt_packI ht1).const_mul A
  have hid : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
  have dquot := dnum.fun_div hid htne
  change HasDerivAt (fun u => A * packI u / u) (A * (-t - Real.log (1 - t)) / t ^ 2) t
  convert dquot using 1
  simp only [packI]
  field_simp [htne]
  ring

theorem packJ_continuousOn (A : ℝ) : ContinuousOn (packJ A) (Ioo 0 1) :=
  fun _ hu => (hasDerivAt_packJ hu.1 hu.2).continuousAt.continuousWithinAt

theorem packJ_strictMono {A : ℝ} (hA : 0 < A) : StrictMonoOn (packJ A) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · exact packJ_continuousOn A
  · intro u hu
    rw [interior_Ioo] at hu
    rw [(hasDerivAt_packJ hu.1 hu.2).deriv]
    have hpos := neg_t_sub_log_one_sub_pos hu.1 hu.2
    exact div_pos (mul_pos hA hpos) (sq_pos_of_pos hu.1)

theorem packJ_pos {A t : ℝ} (hA : 0 < A) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < packJ A t := by
  unfold packJ
  have hI := packI_pos ht0 ht1
  positivity

theorem packJ_lt_priceK {A t : ℝ} (hA : 0 < A) (ht0 : 0 < t) (ht1 : t < 1) :
    packJ A t < priceK A t := by
  unfold packJ priceK packI
  have hdiff : -A * Real.log (1 - t) - A * (t + (1 - t) * Real.log (1 - t)) / t =
      A * (-t - Real.log (1 - t)) / t := by
    field_simp [ht0.ne']
    ring
  have hpos : 0 < A * (-t - Real.log (1 - t)) / t := by
    have h := neg_t_sub_log_one_sub_pos ht0 ht1
    positivity
  linarith

theorem neg_t_sub_log_le_sq_div {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    -t - Real.log (1 - t) ≤ t ^ 2 / (2 * (1 - t)) := by
  let g : ℝ → ℝ := fun u => u ^ 2 / (2 * (1 - u)) + u + Real.log (1 - u)
  have hg : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt g (u ^ 2 / (2 * (1 - u) ^ 2)) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have hden : 2 * (1 - u) ≠ 0 := by linarith [hu.2]
    have d1 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have ds : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      simpa using h
    have d2 : HasDerivAt (fun v : ℝ => 2 * (1 - v)) (-2) u := by
      simpa using ds.const_mul 2
    have dq := d1.fun_div d2 hden
    have dlog : HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((-1) / (1 - u)) u := by
      have h := (Real.hasDerivAt_log h1u).comp u ds
      change HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((1 - u)⁻¹ * (-1)) u at h
      convert h using 1
      ring
    have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
    have htot := (dq.fun_add hid).fun_add dlog
    change HasDerivAt (fun v => v ^ 2 / (2 * (1 - v)) + v + Real.log (1 - v))
      (u ^ 2 / (2 * (1 - u) ^ 2)) u
    convert htot using 1
    field_simp [h1u]
    ring
  have hmono : MonotoneOn g (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun u hu => (hg u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hg u ⟨hu.1.le, hu.2⟩).deriv]
      positivity
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp [g] at h0
  linarith

/-- Sharp derivative upper bound `J_A'(t) ≤ A / (2 (1 - t))` on `(0, 1)`. -/
theorem packJ_deriv_le_inv {A t : ℝ} (hA : 0 < A) (ht0 : 0 < t) (ht1 : t < 1) :
    deriv (packJ A) t ≤ A / (2 * (1 - t)) := by
  rw [(hasDerivAt_packJ ht0 ht1).deriv]
  have h1t : 0 < 1 - t := by linarith
  have hle := neg_t_sub_log_le_sq_div ht0.le ht1
  calc
    A * (-t - Real.log (1 - t)) / t ^ 2
        ≤ A * (t ^ 2 / (2 * (1 - t))) / t ^ 2 := by
          gcongr
    _ = A / (2 * (1 - t)) := by
          field_simp [ht0.ne', h1t.ne']

/-- Corollary derivative upper bound `J_A'(t) ≤ A / (2 (1 - t)^2)` on `(0, 1)` (used in §3.2). -/
theorem packJ_deriv_le {A t : ℝ} (hA : 0 < A) (ht0 : 0 < t) (ht1 : t < 1) :
    deriv (packJ A) t ≤ A / (2 * (1 - t) ^ 2) := by
  have h1t : 0 < 1 - t := by linarith
  have hle : (1 - t) ^ 2 ≤ 1 - t := by nlinarith
  calc
    deriv (packJ A) t ≤ A / (2 * (1 - t)) := packJ_deriv_le_inv hA ht0 ht1
    _ ≤ A / (2 * (1 - t) ^ 2) := by gcongr

/-! ### Boundary limits and unique packing root `t_p = J_A⁻¹(x)` -/

theorem tendsto_packJ_zero {A : ℝ} (hA : 0 < A) :
    Tendsto (packJ A) (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto (fun t : ℝ => -A * Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => -A * Real.log (1 - t)) 0 := by
      have h1 : ContinuousAt (fun t : ℝ => 1 - t) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      have h2 : ContinuousAt Real.log (1 - (0 : ℝ)) := Real.continuousAt_log (by norm_num)
      exact continuousAt_const.mul (h2.comp h1)
    have ht : Tendsto (fun t : ℝ => -A * Real.log (1 - t)) (𝓝[>] 0) (𝓝 (-A * Real.log (1 - 0))) :=
      hcont.continuousWithinAt
    simpa using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact (packJ_pos hA ht.1 ht.2).le
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact (packJ_lt_priceK hA ht.1 ht.2).le

theorem tendsto_packJ_one (A : ℝ) :
    Tendsto (packJ A) (𝓝[<] 1) (𝓝 A) := by
  have hcont_I : ContinuousAt packI 1 := by
    have h1 : Continuous (fun t : ℝ => t) := continuous_id
    have h2 : Continuous (fun t : ℝ => (1 - t) * Real.log (1 - t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact (h1.add h2).continuousAt
  have hI : Tendsto packI (𝓝[<] 1) (𝓝 1) := by
    have hval : packI 1 = 1 := by simp [packI]
    simpa [hval] using hcont_I.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have hnum : Tendsto (fun t : ℝ => A * packI t) (𝓝[<] 1) (𝓝 (A * 1)) :=
    hI.const_mul A
  have hden : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun t : ℝ => A * packI t / t) (𝓝[<] 1) (𝓝 (A * 1 / 1)) :=
    hnum.div hden (by norm_num)
  have hA1 : A * 1 / 1 = A := by ring
  rw [hA1] at hdiv
  exact hdiv

theorem existsUnique_packingRoot {A x : ℝ} (hA : 0 < A) (hx0 : 0 < x) (hxA : x < A) :
    ∃! t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧ packJ A t = x := by
  have hev0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), packJ A t < x :=
    (tendsto_packJ_zero hA).eventually (gt_mem_nhds hx0)
  have hev1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), x < packJ A t :=
    (tendsto_packJ_one A).eventually (lt_mem_nhds hxA)
  obtain ⟨a, ha_lt, ha_mem⟩ := (hev0.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
  obtain ⟨b, hb_gt, hb_mem⟩ := (hev1.and (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))).exists
  have hab : a < b := by
    by_contra h
    push Not at h
    have hle : packJ A b ≤ packJ A a :=
      (packJ_strictMono hA).monotoneOn hb_mem ha_mem h
    linarith
  have hsub : Icc a b ⊆ Ioo 0 1 := fun u hu => ⟨lt_of_lt_of_le ha_mem.1 hu.1, lt_of_le_of_lt hu.2 hb_mem.2⟩
  have hcont : ContinuousOn (packJ A) (Icc a b) := (packJ_continuousOn A).mono hsub
  have hx_mem : x ∈ Icc (packJ A a) (packJ A b) := ⟨ha_lt.le, hb_gt.le⟩
  obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc hab.le hcont hx_mem
  refine ⟨t, ⟨hsub ht_Icc, ht_eq⟩, ?_⟩
  intro s ⟨hs_mem, hs_eq⟩
  exact (packJ_strictMono hA).injOn hs_mem (hsub ht_Icc) (hs_eq.trans ht_eq.symm)

/-- The unique packing root `t_p(A, x) ∈ (0, 1)` solving `J_A(t_p) = x` for `0 < x < A`. -/
noncomputable def packingRoot (A x : ℝ) : ℝ :=
  if h : 0 < A ∧ 0 < x ∧ x < A then
    (existsUnique_packingRoot h.1 h.2.1 h.2.2).exists.choose
  else 0

theorem packingRoot_spec {A x : ℝ} (hA : 0 < A) (hx0 : 0 < x) (hxA : x < A) :
    packingRoot A x ∈ Ioo (0 : ℝ) 1 ∧ packJ A (packingRoot A x) = x := by
  have h : 0 < A ∧ 0 < x ∧ x < A := ⟨hA, hx0, hxA⟩
  simp only [packingRoot, h]
  exact (existsUnique_packingRoot hA hx0 hxA).exists.choose_spec

theorem packingRoot_mem_Ioo {A x : ℝ} (hA : 0 < A) (hx0 : 0 < x) (hxA : x < A) :
    packingRoot A x ∈ Ioo (0 : ℝ) 1 :=
  (packingRoot_spec hA hx0 hxA).1

theorem packJ_packingRoot {A x : ℝ} (hA : 0 < A) (hx0 : 0 < x) (hxA : x < A) :
    packJ A (packingRoot A x) = x :=
  (packingRoot_spec hA hx0 hxA).2

theorem packingRoot_eq_of_packJ {A x t : ℝ} (hA : 0 < A) (hx0 : 0 < x) (hxA : x < A)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hJ : packJ A t = x) :
    packingRoot A x = t := by
  have hu := existsUnique_packingRoot hA hx0 hxA
  exact hu.unique (packingRoot_spec hA hx0 hxA) ⟨ht, hJ⟩

theorem packingRoot_strictMono {A x₁ x₂ : ℝ} (hA : 0 < A)
    (hx₁ : x₁ ∈ Ioo 0 A) (hx₂ : x₂ ∈ Ioo 0 A) (hlt : x₁ < x₂) :
    packingRoot A x₁ < packingRoot A x₂ := by
  by_contra h
  push Not at h
  have h1 := packingRoot_spec hA hx₁.1 hx₁.2
  have h2 := packingRoot_spec hA hx₂.1 hx₂.2
  have hle : packJ A (packingRoot A x₂) ≤ packJ A (packingRoot A x₁) :=
    (packJ_strictMono hA).monotoneOn h2.1 h1.1 h
  linarith [h1.2, h2.2]

/-- Typical fraction `t = min(B, t_p)` satisfies `J_A(t) ≤ x`. -/
theorem packJ_typicalFrac_le {A x B : ℝ} (hA : 0 < A) (hx0 : 0 < x) (hxA : x < A)
    (hB0 : 0 < B) :
    packJ A (typicalFrac B (packingRoot A x)) ≤ x := by
  unfold typicalFrac
  have htp := packingRoot_spec hA hx0 hxA
  have hmin_mem : min B (packingRoot A x) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hB0 htp.1.1, lt_of_le_of_lt (min_le_right _ _) htp.1.2⟩
  have hle := (packJ_strictMono hA).monotoneOn hmin_mem htp.1 (min_le_right _ _)
  linarith [htp.2]

end ChiGnpPHalf
