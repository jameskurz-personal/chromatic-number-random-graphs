module

public import ChiGnpPHalf.PackingPhase

/-!
# Macroscopic Far-Pair, Intermediate-Overlap, and Near-Pair Analytic Bounds

This module formalizes all explicit analytic inequalities from §§4.2, 5.2, 5.3, and 5.4
of the `p ≤ 1 - exp(-100/143)` proof (and `certificate.py`), uniformly for every
`A ≥ 2.86` and `x ∈ [0, 1]`:
1. One-row creation margin `2 K(x) < r(x) + x - 2` and transfer-exponent margin `3 K(x) - 1 < ν(x)`;
2. Intermediate-overlap margin `K(x) + J_A(0.66 e^{K(x)/A} / A) < r(x) + x - 1`;
3. Macroscopic far-pair Cauchy bound `2 A (1 - y) (log (1 - y))^2 / y > 1.002` on `[0.66 / A, 1/2]`;
4. Macroscopic far-pair Jensen bounds on `[1/2, 1 - exp (-40)]`;
5. Near-pair heavy-column, light-column, and marked-column numeric bounds.

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher.
License: MIT.
-/

@[expose] public section

namespace ChiGnpPHalf

open Real Set

/-! ### Section 4.2: One-row creation and transfer-exponent margins -/

/-- On both branches (`x ≤ 0.16` and `x > 0.16`), `2 K(x) < r(x) + x - 2` for `x ∈ [0, 1]`. -/
theorem two_mul_branchK_lt_creation {x : ℝ} (hx0 : 0 ≤ x) :
    2 * branchK x < (branchR x : ℝ) + x - 2 := by
  unfold branchK branchR
  split_ifs with h
  · push_cast; linarith
  · push_cast
    have hx : 0.16 < x := lt_of_not_ge h
    have hmin : min (0.497 * x) 0.39 ≤ 0.497 * x := min_le_left _ _
    linarith

/-- Quantitative creation margin: `2 K(x) - (r(x) + x - 2) ≤ -0.00096` for all `x ≥ 0`. -/
theorem two_mul_branchK_creation_margin {x : ℝ} (hx0 : 0 ≤ x) :
    2 * branchK x - ((branchR x : ℝ) + x - 2) ≤ -0.00096 := by
  unfold branchK branchR
  split_ifs with h
  · push_cast; linarith
  · push_cast
    have hx : 0.16 < x := lt_of_not_ge h
    have hmin : min (0.497 * x) 0.39 ≤ 0.497 * x := min_le_left _ _
    linarith

/-- Single-row creation margin `K(x) < r(x) + x - 2` for `x ≥ 0`. -/
theorem branchK_lt_creation {x : ℝ} (hx0 : 0 ≤ x) :
    branchK x < (branchR x : ℝ) + x - 2 := by
  have hK : 0 ≤ branchK x := branchK_nonneg x
  have h2 := two_mul_branchK_lt_creation hx0
  linarith

/-- Transfer exponent margin `3 K(x) - 1 < ν(x)` on both branches. -/
theorem three_mul_branchK_sub_one_lt_nu (x : ℝ) :
    3 * branchK x - 1 < branchNu x := by
  unfold branchK branchNu
  split_ifs
  · norm_num
  · have hmin : min (0.497 * x) 0.39 ≤ 0.39 := min_le_right _ _
    linarith

/-! ### Section 4.2: Intermediate-overlap margin -/

/-- Elementary upper bound `I(y) ≤ y^2 / (2 (1 - y))` for `y ∈ [0, 1)`. -/
theorem packI_le_sq_div_two_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    packI y ≤ y ^ 2 / (2 * (1 - y)) := by
  let g : ℝ → ℝ := fun u => u ^ 2 / (2 * (1 - u)) - packI u
  have hg : ∀ u ∈ Ico (0 : ℝ) 1,
      HasDerivAt g (u * (2 - u) / (2 * (1 - u) ^ 2) + Real.log (1 - u)) u := by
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
    have dI := hasDerivAt_packI hu.2
    have htot := dq.fun_sub dI
    change HasDerivAt (fun v => v ^ 2 / (2 * (1 - v)) - packI v)
      (u * (2 - u) / (2 * (1 - u) ^ 2) + Real.log (1 - u)) u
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
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have hlog : -Real.log (1 - u) ≤ u / (1 - u) := by
        have hinv : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
        rw [Real.log_inv] at hinv
        have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
        linarith
      have hcmp : u / (1 - u) ≤ u * (2 - u) / (2 * (1 - u) ^ 2) := by
        rw [div_le_div_iff₀ h1u (by positivity)]
        have hdiff : u * (2 - u) * (1 - u) - u * (2 * (1 - u) ^ 2) = u ^ 2 * (1 - u) := by ring
        have hnn : 0 ≤ u ^ 2 * (1 - u) := by positivity
        linarith
      linarith
  have h0 : g 0 ≤ g y := hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy1⟩ hy0
  have hg0 : g 0 = 0 := by simp [g, packI]
  rw [hg0] at h0
  dsimp [g] at h0
  linarith

/-- Consequently `J_A(y) ≤ A y / (2 (1 - y))` for `A > 0` and `y ∈ (0, 1)`. -/
theorem packJ_le_mul_div_two_one_sub {A y : ℝ} (hA : 0 < A) (hy0 : 0 < y) (hy1 : y < 1) :
    packJ A y ≤ A * y / (2 * (1 - y)) := by
  unfold packJ
  have h1y : 0 < 1 - y := by linarith
  have hI := packI_le_sq_div_two_one_sub hy0.le hy1
  calc
    A * packI y / y ≤ A * (y ^ 2 / (2 * (1 - y))) / y := by gcongr
    _ = A * y / (2 * (1 - y)) := by field_simp [hy0.ne', h1y.ne']

/-- Intermediate-overlap margin: for `A ≥ 2.86` and `x ∈ [0, 1]`, with
`y_mid = 0.66 exp(K(x)/A) / A`, we have `y_mid ∈ (0, 1)` and
`K(x) + J_A(y_mid) < r(x) + x - 1`. -/
theorem intermediate_overlap_margin {A x : ℝ} (hA : 2.86 ≤ A) (hx0 : 0 ≤ x) :
    let y_mid := 0.66 * Real.exp (branchK x / A) / A
    y_mid ∈ Ioo (0 : ℝ) 1 ∧
      branchK x + packJ A y_mid < (branchR x : ℝ) + x - 1 := by
  intro y_mid
  have hApos : 0 < A := by linarith
  have hK0 : 0 ≤ branchK x := branchK_nonneg x
  have hKle : branchK x ≤ 0.468 := branchK_le x
  have hratio_le : branchK x / A ≤ 0.468 / 2.86 := by
    calc
      branchK x / A ≤ 0.468 / A := div_le_div_of_nonneg_right hKle hApos.le
      _ ≤ 0.468 / 2.86 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA
  have hratio_nn : 0 ≤ branchK x / A := div_nonneg hK0 hApos.le
  have hexp_le : Real.exp (branchK x / A) ≤ 1.178 := by
    have h1 : Real.exp (branchK x / A) ≤ Real.exp (0.468 / 2.86) :=
      Real.exp_le_exp.mpr hratio_le
    have h2 := exp_le_taylor4 (x := (0.468 : ℝ) / 2.86) (by norm_num) (by norm_num)
    have h3 : 1 + 0.468 / 2.86 + (0.468 / 2.86) ^ 2 / 2 + (0.468 / 2.86) ^ 3 / 6 +
        (0.468 / 2.86) ^ 4 / 12 ≤ (1.178 : ℝ) := by norm_num
    linarith
  have hy_pos : 0 < y_mid := by
    change 0 < 0.66 * Real.exp (branchK x / A) / A
    positivity
  have hAy_le : A * y_mid ≤ 0.77748 := by
    have heq : A * y_mid = 0.66 * Real.exp (branchK x / A) := by
      change A * (0.66 * Real.exp (branchK x / A) / A) = 0.66 * Real.exp (branchK x / A)
      field_simp [hApos.ne']
    rw [heq]
    linarith
  have hy_le : y_mid ≤ 0.272 := by
    have h1 : y_mid ≤ 0.77748 / A := by
      rw [le_div_iff₀ hApos]
      linarith
    have h2 : 0.77748 / A ≤ 0.77748 / 2.86 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA
    have h3 : (0.77748 : ℝ) / 2.86 ≤ 0.272 := by norm_num
    linarith
  have hy_lt1 : y_mid < 1 := by linarith
  refine ⟨⟨hy_pos, hy_lt1⟩, ?_⟩
  have hJ : packJ A y_mid ≤ 0.535 := by
    have h1 := packJ_le_mul_div_two_one_sub hApos hy_pos hy_lt1
    have hden : (2 * (1 - 0.272) : ℝ) ≤ 2 * (1 - y_mid) := by linarith
    have h2 : A * y_mid / (2 * (1 - y_mid)) ≤ 0.77748 / (2 * (1 - 0.272)) := by
      calc
        A * y_mid / (2 * (1 - y_mid))
            ≤ 0.77748 / (2 * (1 - y_mid)) :=
              div_le_div_of_nonneg_right hAy_le (by linarith)
        _ ≤ 0.77748 / (2 * (1 - 0.272)) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    have h3 : (0.77748 : ℝ) / (2 * (1 - 0.272)) ≤ 0.535 := by norm_num
    linarith
  have hrhs : (1.16 : ℝ) ≤ (branchR x : ℝ) + x - 1 := by
    unfold branchR
    split_ifs with h
    · push_cast; linarith
    · push_cast; linarith
  linarith

/-! ### Section 5.3: Macroscopic far-pair Cauchy and Jensen bounds -/

/-- Auxiliary monotonicity: `z ↦ z^2 / (exp z - 1)` is monotone on `(0, log 2]`. -/
theorem sq_div_exp_sub_one_monotone :
    MonotoneOn (fun z : ℝ => z ^ 2 / (Real.exp z - 1)) (Ioc 0 (Real.log 2)) := by
  let f : ℝ → ℝ := fun z => z ^ 2 / (Real.exp z - 1)
  have hf_deriv : ∀ z ∈ Ioc (0 : ℝ) (Real.log 2),
      HasDerivAt f (z * Real.exp z * (2 * (1 - Real.exp (-z)) - z) / (Real.exp z - 1) ^ 2) z := by
    intro z hz
    have hden : Real.exp z - 1 ≠ 0 := by
      have : 1 < Real.exp z := Real.one_lt_exp_iff.mpr hz.1
      linarith
    have d1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    have d2 : HasDerivAt (fun u : ℝ => Real.exp u - 1) (Real.exp z) z := by
      have h := (Real.hasDerivAt_exp z).fun_sub (hasDerivAt_const z (1 : ℝ))
      simpa using h
    have dq := d1.fun_div d2 hden
    change HasDerivAt (fun u => u ^ 2 / (Real.exp u - 1))
      (z * Real.exp z * (2 * (1 - Real.exp (-z)) - z) / (Real.exp z - 1) ^ 2) z
    convert dq using 1
    have hexp : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
    field_simp [hden]
    linear_combination -2 * z * hexp
  have hg_nonneg : ∀ z ∈ Icc (0 : ℝ) (Real.log 2), 0 ≤ 2 * (1 - Real.exp (-z)) - z := by
    let g : ℝ → ℝ := fun z => 2 * (1 - Real.exp (-z)) - z
    have hg_deriv : ∀ z, HasDerivAt g (2 * Real.exp (-z) - 1) z := by
      intro z
      have de : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-z)) z := by
        have h := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
        simpa [Function.comp_def] using h
      have d1 : HasDerivAt (fun u : ℝ => 2 * (1 - Real.exp (-u))) (2 * Real.exp (-z)) z := by
        have h := ((hasDerivAt_const z (1 : ℝ)).fun_sub de).const_mul 2
        convert h using 1
        ring
      have hid : HasDerivAt (fun u : ℝ => u) 1 z := hasDerivAt_id z
      exact d1.fun_sub hid
    have hmono : MonotoneOn g (Icc 0 (Real.log 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.log 2))
      · exact fun z _ => (hg_deriv z).continuousAt.continuousWithinAt
      · exact fun z _ => (hg_deriv z).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hg_deriv z).deriv]
        have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-z) :=
          Real.exp_le_exp.mpr (by linarith [hz.2])
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
        linarith
    intro z hz
    have h0 : g 0 ≤ g z := hmono ⟨le_rfl, (Real.log_pos (by norm_num)).le⟩ hz hz.1
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at h0
    dsimp [g] at h0
    linarith
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.log 2))
  · exact fun z hz => (hf_deriv z hz).continuousAt.continuousWithinAt
  · exact fun z hz => (hf_deriv z (interior_subset hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Ioc] at hz
    rw [(hf_deriv z ⟨hz.1, hz.2.le⟩).deriv]
    have hgn := hg_nonneg z ⟨hz.1.le, hz.2.le⟩
    have hden_pos : 0 < (Real.exp z - 1) ^ 2 := by
      have : 1 < Real.exp z := Real.one_lt_exp_iff.mpr hz.1
      positivity
    exact div_nonneg (mul_nonneg (mul_nonneg hz.1.le (Real.exp_pos z).le) hgn) hden_pos.le

/-- Second-order lower bound `y + y^2 / 2 ≤ -log (1 - y)` for `y ∈ [0, 1)`. -/
theorem quad_le_neg_log_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    y + y ^ 2 / 2 ≤ -Real.log (1 - y) := by
  let g : ℝ → ℝ := fun u => -Real.log (1 - u) - u - u ^ 2 / 2
  have hg : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt g (u ^ 2 / (1 - u)) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have ds : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      simpa using h
    have dlog : HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((-1) / (1 - u)) u := by
      have h := (Real.hasDerivAt_log h1u).comp u ds
      change HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((1 - u)⁻¹ * (-1)) u at h
      convert h using 1
      ring
    have dsq : HasDerivAt (fun v : ℝ => v ^ 2 / 2) (2 * u ^ (2 - 1) / 2) u :=
      (hasDerivAt_pow 2 u).div_const 2
    have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
    have htot := (dlog.neg.fun_sub hid).fun_sub dsq
    change HasDerivAt (fun v => -Real.log (1 - v) - v - v ^ 2 / 2) (u ^ 2 / (1 - u)) u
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
      have h1u : 0 < 1 - u := by linarith [hu.2]
      positivity
  have h0 : g 0 ≤ g y := hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy1⟩ hy0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp [g] at h0
  linarith

/-- Macroscopic far-pair Cauchy bound (§5.3): for every `A ≥ 2.86` and `y ∈ [0.66 / A, 1/2]`,
`2 A (1 - y) (log (1 - y))^2 / y > 1.14 > 1.002`. -/
theorem macro_far_pair_cauchy_bound {A y : ℝ} (hA : 2.86 ≤ A)
    (hy_lo : 0.66 / A ≤ y) (hy_hi : y ≤ 1 / 2) :
    (1.14 : ℝ) < 2 * A * (1 - y) * (Real.log (1 - y)) ^ 2 / y := by
  have hApos : 0 < A := by linarith
  set y0 : ℝ := 0.66 / A
  have hy0_pos : 0 < y0 := by positivity
  have hy0_le_3_13 : y0 ≤ 3 / 13 := by
    have h1 : y0 ≤ 0.66 / 2.86 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA
    have h2 : (0.66 : ℝ) / 2.86 = 3 / 13 := by norm_num
    linarith
  have hy0_lt1 : y0 < 1 := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le hy0_pos hy_lo
  have hy_lt1 : y < 1 := by linarith
  set z0 : ℝ := -Real.log (1 - y0)
  set z : ℝ := -Real.log (1 - y)
  have hz0_pos : 0 < z0 := by
    have : Real.log (1 - y0) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  have hz_pos : 0 < z := by
    have : Real.log (1 - y) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  have hz_le : z ≤ Real.log 2 := by
    have h1 : (1 : ℝ) / 2 ≤ 1 - y := by linarith
    have h2 : Real.log (1 / 2) ≤ Real.log (1 - y) := Real.log_le_log (by norm_num) h1
    rw [one_div, Real.log_inv] at h2
    linarith
  have hz0_le_z : z0 ≤ z := by
    have h1 : Real.log (1 - y) ≤ Real.log (1 - y0) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hz0_le : z0 ≤ Real.log 2 := hz0_le_z.trans hz_le
  have hrewrite : ∀ u : ℝ, 0 < u → u < 1 →
      (1 - u) * (Real.log (1 - u)) ^ 2 / u =
        (-Real.log (1 - u)) ^ 2 / (Real.exp (-Real.log (1 - u)) - 1) := by
    intro u hu0 hu1
    have h1u : 0 < 1 - u := by linarith
    rw [Real.exp_neg, Real.exp_log h1u]
    have hden : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
    rw [hden]
    field_simp [hu0.ne', h1u.ne']
  have hmono : z0 ^ 2 / (Real.exp z0 - 1) ≤ z ^ 2 / (Real.exp z - 1) :=
    sq_div_exp_sub_one_monotone ⟨hz0_pos, hz0_le⟩ ⟨hz_pos, hz_le⟩ hz0_le_z
  have hstep1 : 2 * A * (1 - y0) * (Real.log (1 - y0)) ^ 2 / y0 ≤
      2 * A * (1 - y) * (Real.log (1 - y)) ^ 2 / y := by
    have hL : 2 * A * (1 - y0) * (Real.log (1 - y0)) ^ 2 / y0 =
        (2 * A) * (z0 ^ 2 / (Real.exp z0 - 1)) := by
      have hr := hrewrite y0 hy0_pos hy0_lt1
      calc
        2 * A * (1 - y0) * (Real.log (1 - y0)) ^ 2 / y0
            = (2 * A) * ((1 - y0) * (Real.log (1 - y0)) ^ 2 / y0) := by ring
        _ = (2 * A) * (z0 ^ 2 / (Real.exp z0 - 1)) := by rw [hr]
    have hR : 2 * A * (1 - y) * (Real.log (1 - y)) ^ 2 / y =
        (2 * A) * (z ^ 2 / (Real.exp z - 1)) := by
      have hr := hrewrite y hy_pos hy_lt1
      calc
        2 * A * (1 - y) * (Real.log (1 - y)) ^ 2 / y
            = (2 * A) * ((1 - y) * (Real.log (1 - y)) ^ 2 / y) := by ring
        _ = (2 * A) * (z ^ 2 / (Real.exp z - 1)) := by rw [hr]
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  have hlog0 : y0 + y0 ^ 2 / 2 ≤ -Real.log (1 - y0) :=
    quad_le_neg_log_one_sub hy0_pos.le hy0_lt1
  have hsq0 : (y0 + y0 ^ 2 / 2) ^ 2 ≤ (Real.log (1 - y0)) ^ 2 := by
    have h1 : (y0 + y0 ^ 2 / 2) ^ 2 ≤ (-Real.log (1 - y0)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlog0 2
    linarith [neg_sq (Real.log (1 - y0))]
  have hstep2 : 2 * A * (1 - y0) * (y0 + y0 ^ 2 / 2) ^ 2 / y0 ≤
      2 * A * (1 - y0) * (Real.log (1 - y0)) ^ 2 / y0 := by
    have h1y0 : 0 ≤ 1 - y0 := by linarith
    gcongr
  have hstep3 : 2 * A * (1 - y0) * (y0 + y0 ^ 2 / 2) ^ 2 / y0 =
      1.32 * (1 - 3 * y0 ^ 2 / 4 - y0 ^ 3 / 4) := by
    have hAy0 : A * y0 = 0.66 := by
      change A * (0.66 / A) = 0.66
      field_simp [hApos.ne']
    have heq : 2 * A * (1 - y0) * (y0 + y0 ^ 2 / 2) ^ 2 / y0 =
        2 * (A * y0) * ((1 - y0) * (1 + y0 / 2) ^ 2) := by
      field_simp [hy0_pos.ne']
    rw [heq, hAy0]
    ring
  have hpoly : (1.14 : ℝ) < 1.32 * (1 - 3 * y0 ^ 2 / 4 - y0 ^ 3 / 4) := by
    have hsq : y0 ^ 2 ≤ (3 / 13 : ℝ) ^ 2 := pow_le_pow_left₀ hy0_pos.le hy0_le_3_13 2
    have hcb : y0 ^ 3 ≤ (3 / 13 : ℝ) ^ 3 := pow_le_pow_left₀ hy0_pos.le hy0_le_3_13 3
    linarith
  linarith

/-- Corollary: `2 A (1 - y) (log (1 - y))^2 / y > 1.002` on `[0.66 / A, 1/2]`. -/
theorem macro_far_pair_cauchy_gt_1002 {A y : ℝ} (hA : 2.86 ≤ A)
    (hy_lo : 0.66 / A ≤ y) (hy_hi : y ≤ 1 / 2) :
    (1.002 : ℝ) < 2 * A * (1 - y) * (Real.log (1 - y)) ^ 2 / y :=
  lt_trans (by norm_num) (macro_far_pair_cauchy_bound hA hy_lo hy_hi)

/-- Macroscopic far-pair Jensen tilt bound: for `A ≥ 2.86` and `z ∈ [log 2, 40]`,
the optimal tilt `h = √(2 z / (1.001 (A / 2)))` satisfies `h < 10`. -/
theorem macro_far_pair_jensen_tilt_lt_ten {A z : ℝ} (hA : 2.86 ≤ A) (hz : z ≤ 40) :
    Real.sqrt (2 * z / (1.001 * (A / 2))) < 10 := by
  rw [Real.sqrt_lt' (by norm_num)]
  have hden : (1.001 * (2.86 / 2) : ℝ) ≤ 1.001 * (A / 2) := by linarith
  have h1 : 2 * z / (1.001 * (A / 2)) ≤ 80 / (1.001 * (2.86 / 2)) := by
    calc
      2 * z / (1.001 * (A / 2)) ≤ 80 / (1.001 * (A / 2)) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 80 / (1.001 * (2.86 / 2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
  have h2 : (80 : ℝ) / (1.001 * (2.86 / 2)) < 10 ^ 2 := by norm_num
  linarith

/-- Macroscopic far-pair Jensen exponent bound (§5.3): for `A ≥ 2.86` and `z ≥ log 2`,
`√(1.001 z / A) * (1 + 0.0001 / (2 z)) < z`. -/
theorem macro_far_pair_jensen_bound {A z : ℝ} (hA : 2.86 ≤ A) (hz : Real.log 2 ≤ z) :
    Real.sqrt (1.001 * z / A) * (1 + 0.0001 / (2 * z)) < z := by
  have hz_gt : (0.693 : ℝ) < z := by linarith [Real.log_two_gt_d9]
  have hz_pos : 0 < z := by linarith
  have h1 : 1.001 * z / A ≤ 0.35 * z := by
    have hdiv : (1.001 : ℝ) / A ≤ 1.001 / 2.86 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA
    have heq : (1.001 : ℝ) / 2.86 = 0.35 := by norm_num
    have hmul : (1.001 / A) * z ≤ 0.35 * z := by nlinarith
    have hrw : 1.001 * z / A = (1.001 / A) * z := by ring
    linarith
  have hfac : 1 + 0.0001 / (2 * z) ≤ 1.0001 := by
    have hdiv : (0.0001 : ℝ) / (2 * z) ≤ 0.0001 / (2 * 0.693) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hnum : (0.0001 : ℝ) / (2 * 0.693) ≤ 0.0001 := by norm_num
    linarith
  have hsq : (Real.sqrt (1.001 * z / A) * (1 + 0.0001 / (2 * z))) ^ 2 < z ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hfac_sq : (1 + 0.0001 / (2 * z)) ^ 2 ≤ (1.0001 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hfac 2
    have hprod : (1.001 * z / A) * (1 + 0.0001 / (2 * z)) ^ 2 ≤
        (0.35 * z) * (1.0001 : ℝ) ^ 2 :=
      mul_le_mul h1 hfac_sq (by positivity) (by positivity)
    have hcmp : (0.35 * z) * (1.0001 : ℝ) ^ 2 < z ^ 2 := by
      have : (0.35 : ℝ) * 1.0001 ^ 2 < 0.693 := by norm_num
      nlinarith
    linarith
  nlinarith [Real.sqrt_nonneg (1.001 * z / A)]

/-! ### Section 5.4: Near-pair heavy-column, light-column, and marked-column bounds -/

/-- Tilt admissibility for near pairs: `4 q = 8 / A < 10` for `A ≥ 2.86`. -/
theorem near_pair_four_q_lt_ten {A : ℝ} (hA : 2.86 ≤ A) : 4 * (2 / A) < 10 := by
  have h1 : (8 : ℝ) / A ≤ 8 / 2.86 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA
  have h2 : (8 : ℝ) / 2.86 < 10 := by norm_num
  have h3 : 4 * (2 / A) = 8 / A := by ring
  linarith

/-- Heavy-column log-factor bound: `log (1 + exp (16.016 / A) + 0.0001) < 7` for `A ≥ 2.86`. -/
theorem near_pair_heavy_log_lt_seven {A : ℝ} (hA : 2.86 ≤ A) :
    Real.log (1 + Real.exp (16.016 / A) + 0.0001) < 7 := by
  have hpos : 0 < 1 + Real.exp (16.016 / A) + 0.0001 := by positivity
  rw [Real.log_lt_iff_lt_exp hpos]
  have hratio : 16.016 / A ≤ 5.6 := by
    have h1 : (16.016 : ℝ) / A ≤ 16.016 / 2.86 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA
    have h2 : (16.016 : ℝ) / 2.86 = 5.6 := by norm_num
    linarith
  have hexp56 : Real.exp (16.016 / A) ≤ Real.exp 5.6 := Real.exp_le_exp.mpr hratio
  have hexp14 : (2.4 : ℝ) ≤ Real.exp 1.4 := by
    have h := Real.add_one_le_exp (1.4 : ℝ)
    linarith
  have h1 : (1 : ℝ) < Real.exp 5.6 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hsplit : Real.exp (7 : ℝ) = Real.exp 5.6 * Real.exp 1.4 := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  nlinarith

/-- Near-pair heavy-column total exponent bound `< -20` for `A ≥ 2.86`. -/
theorem near_pair_heavy_column_lt_neg_twenty {A : ℝ} (hA : 2.86 ≤ A) :
    (0.025 + 1 + 0.06 + 6 / A) + (1 / A) +
      0.126 * Real.log (1 + Real.exp (16.016 / A) + 0.0001) - 0.871 * 40 < -20 := by
  have hlog := near_pair_heavy_log_lt_seven hA
  have h6 : (6 : ℝ) / A ≤ 6 / 2.86 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA
  have h1 : (1 : ℝ) / A ≤ 1 / 2.86 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA
  linarith

/-- Light-column entropy budget: `0.002 * log (e * 1.001 / 0.002) < 0.025`. -/
theorem near_pair_entropy_budget_lt :
    (0.002 : ℝ) * Real.log (Real.exp 1 * 1.001 / 0.002) < 0.025 := by
  have harg_pos : 0 < Real.exp 1 * 1.001 / 0.002 := by positivity
  have hlt : Real.log (Real.exp 1 * 1.001 / 0.002) < 12.5 := by
    rw [Real.log_lt_iff_lt_exp harg_pos]
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he1_le : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpow : (2.7182818283 : ℝ) ^ 12 < Real.exp 12 := by
      have heq : Real.exp (12 : ℝ) = (Real.exp 1) ^ 12 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [heq]
      exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hmono : Real.exp (12 : ℝ) < Real.exp 12.5 := Real.exp_lt_exp.mpr (by norm_num)
    have hnum : (2.7182818286 : ℝ) * 1.001 / 0.002 < (2.7182818283 : ℝ) ^ 12 := by norm_num
    have hmul : Real.exp 1 * 1.001 / 0.002 < 2.7182818286 * 1.001 / 0.002 := by
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right he1_le (by norm_num)) (by norm_num)
    linarith
  linarith

/-- Marked-column share and remaining rational inequalities from `certificate.py`. -/
theorem near_pair_light_and_marked_bounds :
    (0.126 : ℝ) / Real.exp 1 < 0.06 ∧
    (0.29 : ℝ) + 2 * 0.018 + 0.004 < 1 / 3 ∧
    (2 : ℝ) < 7 * 0.29 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  rw [div_lt_iff₀ (Real.exp_pos 1)]
  linarith

end ChiGnpPHalf
