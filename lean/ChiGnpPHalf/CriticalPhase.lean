module

public import ChiGnpPHalf.DiscreteGaussianConvexOrder

/-!
# Sharp Critical Phase `x_c(2 / log 2) ∈ (0.02905439, 0.02905440)`

This module establishes:
1. Smoothness and exact derivatives of `dgTilt A`, `dgB A`, and the packing gap
   `packGap A x = packJ A (dgB A x) - x` on `(0, A)`;
2. Fifth-order exact analytic upper and lower bounds for `packJ A t` on `(0, 1)`;
3. Exact closed-form evaluation `dgWeight halfA (log α) j = α^j * (√2)⁻¹^(j^2)` with
   geometric tail bounds;
4. Existence and uniqueness of the sharp critical phase `x_c(2 / log 2)` on
   `[0, 0.02905440]`, with rigorous enclosure `0.02905439 < x_c(2 / log 2) < 0.02905440`
   and strict packing-phase positivity `packingRoot halfA x < dgB halfA x` for all
   `x ∈ (0, 0.02905439]`.

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher.
License: MIT.
-/

@[expose] public section

namespace ChiGnpPHalf

open Real Set Filter Topology

/-! ### Fifth-order exact Taylor bounds for `packI` and `packJ` -/

lemma neg_log_one_sub_ge_poly5 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4 + t ^ 5 / 5 ≤ -Real.log (1 - t) := by
  let g : ℝ → ℝ := fun u =>
    -Real.log (1 - u) - (u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5)
  have hg : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt g (u ^ 5 / (1 - u)) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have ds : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have dlog : HasDerivAt (fun v : ℝ => -Real.log (1 - v)) (1 / (1 - u)) u := by
      have h := ((Real.hasDerivAt_log h1u).comp u ds).neg
      change HasDerivAt (fun v => -Real.log (1 - v)) (-((1 - u)⁻¹ * (-1))) u at h
      convert h using 1; field_simp [h1u]
    have dp : HasDerivAt (fun v : ℝ => v + v ^ 2 / 2 + v ^ 3 / 3 + v ^ 4 / 4 + v ^ 5 / 5)
        (1 + u + u ^ 2 + u ^ 3 + u ^ 4) u := by
      have d1 : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
      have d2 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) (2 * u ^ (2 - 1) / 2) u :=
        (hasDerivAt_pow 2 u).div_const 2
      have d3 : HasDerivAt (fun v : ℝ => v ^ 3 / 3) (3 * u ^ (3 - 1) / 3) u :=
        (hasDerivAt_pow 3 u).div_const 3
      have d4 : HasDerivAt (fun v : ℝ => v ^ 4 / 4) (4 * u ^ (4 - 1) / 4) u :=
        (hasDerivAt_pow 4 u).div_const 4
      have d5 : HasDerivAt (fun v : ℝ => v ^ 5 / 5) (5 * u ^ (5 - 1) / 5) u :=
        (hasDerivAt_pow 5 u).div_const 5
      convert (((d1.fun_add d2).fun_add d3).fun_add d4).fun_add d5 using 1
      ring
    convert dlog.fun_sub dp using 1
    field_simp [h1u]; ring
  have hmono : MonotoneOn g (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun u hu => (hg u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hg u ⟨hu.1.le, hu.2⟩).deriv]
      exact div_nonneg (pow_nonneg hu.1.le 5) (by linarith [hu.2])
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0; dsimp [g] at h0; linarith

lemma neg_log_one_sub_le_poly5_rem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    -Real.log (1 - t) ≤
      t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4 + t ^ 5 / 5 + t ^ 6 / (6 * (1 - t)) := by
  let g : ℝ → ℝ := fun u =>
    (u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5 + u ^ 6 / (6 * (1 - u))) + Real.log (1 - u)
  have hg : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt g (u ^ 6 / (6 * (1 - u) ^ 2)) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have hden : 6 * (1 - u) ≠ 0 := by linarith [hu.2]
    have ds : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have dlog : HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((-1) / (1 - u)) u := by
      have h := (Real.hasDerivAt_log h1u).comp u ds
      change HasDerivAt (fun v => Real.log (1 - v)) ((1 - u)⁻¹ * (-1)) u at h
      convert h using 1; ring
    have dp : HasDerivAt (fun v : ℝ => v + v ^ 2 / 2 + v ^ 3 / 3 + v ^ 4 / 4 + v ^ 5 / 5)
        (1 + u + u ^ 2 + u ^ 3 + u ^ 4) u := by
      have d1 : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
      have d2 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) (2 * u ^ (2 - 1) / 2) u :=
        (hasDerivAt_pow 2 u).div_const 2
      have d3 : HasDerivAt (fun v : ℝ => v ^ 3 / 3) (3 * u ^ (3 - 1) / 3) u :=
        (hasDerivAt_pow 3 u).div_const 3
      have d4 : HasDerivAt (fun v : ℝ => v ^ 4 / 4) (4 * u ^ (4 - 1) / 4) u :=
        (hasDerivAt_pow 4 u).div_const 4
      have d5 : HasDerivAt (fun v : ℝ => v ^ 5 / 5) (5 * u ^ (5 - 1) / 5) u :=
        (hasDerivAt_pow 5 u).div_const 5
      convert (((d1.fun_add d2).fun_add d3).fun_add d4).fun_add d5 using 1
      ring
    have drem : HasDerivAt (fun v : ℝ => v ^ 6 / (6 * (1 - v)))
        ((6 * u ^ 5 * (6 * (1 - u)) - u ^ 6 * (-6)) / (6 * (1 - u)) ^ 2) u := by
      have dnum : HasDerivAt (fun v : ℝ => v ^ 6) (6 * u ^ 5) u := by
        simpa using hasDerivAt_pow 6 u
      have dden : HasDerivAt (fun v : ℝ => 6 * (1 - v)) (-6) u := by
        simpa using ds.const_mul 6
      exact dnum.fun_div dden hden
    convert (dp.fun_add drem).fun_add dlog using 1
    field_simp [h1u]; ring
  have hmono : MonotoneOn g (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun u hu => (hg u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hg u ⟨hu.1.le, hu.2⟩).deriv]
      positivity
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0; dsimp [g] at h0; linarith

/-- Fifth-order lower bound on `packJ A t` for `A > 0` and `t ∈ (0, 1)`. -/
theorem packJ_ge_poly5 {A t : ℝ} (hA : 0 < A) (ht0 : 0 < t) (ht1 : t < 1) :
    A * (t / 2 + t ^ 2 / 6 + t ^ 3 / 12 + t ^ 4 / 20 + t ^ 5 / 30) ≤ packJ A t := by
  let g : ℝ → ℝ := fun u =>
    packI u - (u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 12 + u ^ 5 / 20 + u ^ 6 / 30)
  have hg : ∀ u ∈ Ico (0 : ℝ) 1,
      HasDerivAt g (-Real.log (1 - u) - (u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5)) u := by
    intro u hu
    have dI := hasDerivAt_packI hu.2
    have dp : HasDerivAt (fun v : ℝ => v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 12 + v ^ 5 / 20 + v ^ 6 / 30)
        (u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5) u := by
      have d2 := (hasDerivAt_pow 2 u).div_const 2
      have d3 := (hasDerivAt_pow 3 u).div_const 6
      have d4 := (hasDerivAt_pow 4 u).div_const 12
      have d5 := (hasDerivAt_pow 5 u).div_const 20
      have d6 := (hasDerivAt_pow 6 u).div_const 30
      convert (((d2.fun_add d3).fun_add d4).fun_add d5).fun_add d6 using 1
      ring
    exact dI.fun_sub dp
  have hmono : MonotoneOn g (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun u hu => (hg u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hg u ⟨hu.1.le, hu.2⟩).deriv]
      linarith [neg_log_one_sub_ge_poly5 hu.1.le hu.2]
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht1⟩ ht0.le
  have hg0 : g 0 = 0 := by simp [g, packI]
  rw [hg0] at h0; dsimp [g] at h0
  unfold packJ
  have h1 : A * (t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12 + t ^ 5 / 20 + t ^ 6 / 30) / t ≤ A * packI t / t := by
    gcongr; linarith
  have h2 : A * (t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12 + t ^ 5 / 20 + t ^ 6 / 30) / t =
      A * (t / 2 + t ^ 2 / 6 + t ^ 3 / 12 + t ^ 4 / 20 + t ^ 5 / 30) := by
    field_simp [ht0.ne']
  linarith

/-- Fifth-order upper bound on `packJ A t` for `A > 0` and `t ∈ (0, 1)`. -/
theorem packJ_le_poly5_rem {A t : ℝ} (hA : 0 < A) (ht0 : 0 < t) (ht1 : t < 1) :
    packJ A t ≤
      A * (t / 2 + t ^ 2 / 6 + t ^ 3 / 12 + t ^ 4 / 20 + t ^ 5 / 30 + t ^ 6 / (30 * (1 - t))) := by
  let g : ℝ → ℝ := fun u =>
    (u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 12 + u ^ 5 / 20 + u ^ 6 / 30 + u ^ 7 / (30 * (1 - u))) - packI u
  have hg : ∀ u ∈ Ico (0 : ℝ) 1,
      HasDerivAt g
        ((u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5) +
          (7 * u ^ 6 * (1 - u) + u ^ 7) / (30 * (1 - u) ^ 2) + Real.log (1 - u)) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have hden : 30 * (1 - u) ≠ 0 := by linarith [hu.2]
    have ds : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have dp : HasDerivAt (fun v : ℝ => v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 12 + v ^ 5 / 20 + v ^ 6 / 30)
        (u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5) u := by
      have d2 := (hasDerivAt_pow 2 u).div_const 2
      have d3 := (hasDerivAt_pow 3 u).div_const 6
      have d4 := (hasDerivAt_pow 4 u).div_const 12
      have d5 := (hasDerivAt_pow 5 u).div_const 20
      have d6 := (hasDerivAt_pow 6 u).div_const 30
      convert (((d2.fun_add d3).fun_add d4).fun_add d5).fun_add d6 using 1
      ring
    have drem : HasDerivAt (fun v : ℝ => v ^ 7 / (30 * (1 - v)))
        ((7 * u ^ 6 * (30 * (1 - u)) - u ^ 7 * (-30)) / (30 * (1 - u)) ^ 2) u := by
      have dnum : HasDerivAt (fun v : ℝ => v ^ 7) (7 * u ^ 6) u := by
        simpa using hasDerivAt_pow 7 u
      have dden : HasDerivAt (fun v : ℝ => 30 * (1 - v)) (-30) u := by
        simpa using ds.const_mul 30
      exact dnum.fun_div dden hden
    have dI := hasDerivAt_packI hu.2
    convert (dp.fun_add drem).fun_sub dI using 1
    field_simp [h1u]; ring
  have hmono : MonotoneOn g (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun u hu => (hg u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hg u ⟨hu.1.le, hu.2⟩).deriv]
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have hrem := neg_log_one_sub_le_poly5_rem hu.1.le hu.2
      have hcmp : u ^ 6 / (6 * (1 - u)) ≤ (7 * u ^ 6 * (1 - u) + u ^ 7) / (30 * (1 - u) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff : (7 * u ^ 6 * (1 - u) + u ^ 7) * (6 * (1 - u)) -
            u ^ 6 * (30 * (1 - u) ^ 2) = 6 * u ^ 6 * (1 - u) * (2 - u) := by ring
        have hnn : 0 ≤ 6 * u ^ 6 * (1 - u) * (2 - u) := by
          have : 0 ≤ 2 - u := by linarith [hu.2]
          positivity
        linarith
      linarith
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht1⟩ ht0.le
  have hg0 : g 0 = 0 := by simp [g, packI]
  rw [hg0] at h0; dsimp [g] at h0
  unfold packJ
  have h1 : A * packI t / t ≤
      A * (t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12 + t ^ 5 / 20 + t ^ 6 / 30 + t ^ 7 / (30 * (1 - t))) / t := by
    gcongr; linarith
  have h2 : A * (t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12 + t ^ 5 / 20 + t ^ 6 / 30 + t ^ 7 / (30 * (1 - t))) / t =
      A * (t / 2 + t ^ 2 / 6 + t ^ 3 / 12 + t ^ 4 / 20 + t ^ 5 / 30 + t ^ 6 / (30 * (1 - t))) := by
    have h1t : 1 - t ≠ 0 := by linarith
    field_simp [ht0.ne', h1t]
  linarith

/-! ### Exact derivatives of `dgTilt`, `dgB`, and `packGap` -/

/-- The packing-phase gap `packGap A x = J_A(B(A, x)) - x`. -/
noncomputable def packGap (A x : ℝ) : ℝ := packJ A (dgB A x) - x

/-- `dgTilt A` is continuous and differentiable on `(0, ∞)` with derivative `1 / dgVar A (dgTilt A m)`. -/
theorem hasDerivAt_dgTilt {A m : ℝ} (hA : 0 < A) (hm : 0 < m) :
    HasDerivAt (dgTilt A) (1 / dgVar A (dgTilt A m)) m := by
  set z0 := dgTilt A m
  have hderiv_mean : HasDerivAt (dgMean A) (dgVar A z0) z0 := hasDerivAt_dgMean hA z0
  have hvar_pos : 0 < dgVar A z0 := dgVar_pos hA z0
  have hcont_inv : ContinuousAt (dgTilt A) m := by
    -- Order-preserving inverse of a continuous strictly monotone surjection ℝ → (0, ∞) is continuous
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hlt : dgMean A (z0 - ε / 2) < m := by
      have := dgMean_strictMono_z hA (by linarith : z0 - ε / 2 < z0)
      rwa [dgMean_dgTilt hA hm] at this
    have hgt : m < dgMean A (z0 + ε / 2) := by
      have := dgMean_strictMono_z hA (by linarith : z0 < z0 + ε / 2)
      rwa [dgMean_dgTilt hA hm] at this
    refine ⟨min (m - dgMean A (z0 - ε / 2)) (min (dgMean A (z0 + ε / 2) - m) (m / 2)),
      lt_min (by linarith) (lt_min (by linarith) (by linarith)), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hy_pos : 0 < y := by
      have h1 : |y - m| < m / 2 :=
        lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _))
      linarith [(abs_lt.mp h1).1]
    have hlo : dgMean A (z0 - ε / 2) < y := by
      have h1 : |y - m| < m - dgMean A (z0 - ε / 2) := lt_of_lt_of_le hy (min_le_left _ _)
      linarith [(abs_lt.mp h1).1]
    have hhi : y < dgMean A (z0 + ε / 2) := by
      have h1 : |y - m| < dgMean A (z0 + ε / 2) - m :=
        lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _))
      linarith [(abs_lt.mp h1).2]
    have h1 : z0 - ε / 2 < dgTilt A y := by
      by_contra hc; push Not at hc
      have := (dgMean_strictMono_z hA).monotone hc
      rw [dgMean_dgTilt hA hy_pos] at this; linarith
    have h2 : dgTilt A y < z0 + ε / 2 := by
      by_contra hc; push Not at hc
      have := (dgMean_strictMono_z hA).monotone hc
      rw [dgMean_dgTilt hA hy_pos] at this; linarith
    rw [abs_lt]; constructor <;> linarith
  have hleft : ∀ᶠ y in 𝓝 m, dgMean A (dgTilt A y) = y := by
    filter_upwards [Ioi_mem_nhds hm] with y hy
    exact dgMean_dgTilt hA hy
  have hinv := HasDerivAt.of_local_left_inverse hcont_inv
    (by simpa [z0, dgMean_dgTilt hA hm] using hderiv_mean) hvar_pos.ne' hleft
  simpa only [one_div] using hinv

/-- Exact derivative of `dgB A` on `(-∞, A)`: `B'(x) = B(x) * (A - x) / Var(z(A - x))`. -/
theorem hasDerivAt_dgB {A x : ℝ} (hA : 0 < A) (hx : x < A) :
    HasDerivAt (dgB A) (dgB A x * (A - x) / dgVar A (dgTilt A (A - x))) x := by
  have hm : 0 < A - x := by linarith
  have dsub : HasDerivAt (fun u : ℝ => A - u) (-1) x := by
    simpa using (hasDerivAt_const x A).fun_sub (hasDerivAt_id x)
  have dtilt : HasDerivAt (fun u => dgTilt A (A - u)) (-(1 / dgVar A (dgTilt A (A - x)))) x := by
    have h := (hasDerivAt_dgTilt hA hm).comp x dsub
    change HasDerivAt (fun u => dgTilt A (A - u)) (1 / dgVar A (dgTilt A (A - x)) * (-1)) x at h
    convert h using 1; ring
  have dZ : HasDerivAt (fun u => dgZ A (dgTilt A (A - u)))
      (dgM1 A (dgTilt A (A - x)) * (-(1 / dgVar A (dgTilt A (A - x))))) x := by
    have h := (hasDerivAt_dgZ hA (dgTilt A (A - x))).comp x dtilt
    simpa [Function.comp_def] using h
  have hZpos := dgZ_pos hA (dgTilt A (A - x))
  have dinv := dZ.inv hZpos.ne'
  have hfun : dgB A = fun u => (dgZ A (dgTilt A (A - u)))⁻¹ := by
    funext u; rw [dgB_eq_inv_dgZ, one_div]
  rw [hfun]
  convert dinv using 1
  have hmean : dgM1 A (dgTilt A (A - x)) = (A - x) * dgZ A (dgTilt A (A - x)) := by
    have h := dgMean_dgTilt hA hm
    unfold dgMean at h
    exact (div_eq_iff hZpos.ne').mp h
  dsimp only
  rw [hmean]
  have hVne : dgVar A (dgTilt A (A - x)) ≠ 0 := (dgVar_pos hA _).ne'
  field_simp [hZpos.ne', hVne]

/-- Exact derivative of `packGap A` on `(-∞, A)`. -/
theorem hasDerivAt_packGap {A x : ℝ} (hA : 0 < A) (hx : x < A) :
    HasDerivAt (packGap A)
      (deriv (packJ A) (dgB A x) * (dgB A x * (A - x) / dgVar A (dgTilt A (A - x))) - 1) x := by
  have hB := dgB_mem_Ioo (x := x) hA
  have dJ : HasDerivAt (packJ A) (deriv (packJ A) (dgB A x)) (dgB A x) :=
    (hasDerivAt_packJ hB.1 hB.2).deriv ▸ hasDerivAt_packJ hB.1 hB.2
  have dcomp : HasDerivAt (fun u => packJ A (dgB A u))
      (deriv (packJ A) (dgB A x) * (dgB A x * (A - x) / dgVar A (dgTilt A (A - x)))) x := by
    have h := dJ.comp x (hasDerivAt_dgB hA hx)
    simpa [Function.comp_def] using h
  have hid : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
  exact dcomp.fun_sub hid

/-- Two-point variance lower bound: for any `i ≠ j : ℕ`,
`dgVar A z ≥ (i - j)^2 * dgProb A z i * dgProb A z j`. -/
theorem dgVar_ge_two_point {A : ℝ} (hA : 0 < A) (z : ℝ) {i j : ℕ} (hij : i ≠ j) :
    ((i : ℝ) - (j : ℝ)) ^ 2 * dgProb A z i * dgProb A z j ≤ dgVar A z := by
  rw [dgVar_eq_tsum hA z]
  set μ := dgMean A z
  have hZpos := dgZ_pos hA z
  have hsum : Summable (fun k : ℕ => ((k : ℝ) - μ) ^ 2 * dgWeight A z k) := by
    have h0 := summable_dgWeight hA z
    have h1 := summable_mul_dgWeight hA z
    have h2 := summable_sq_mul_dgWeight hA z
    have hexp : (fun k : ℕ => ((k : ℝ) - μ) ^ 2 * dgWeight A z k) =
        fun k : ℕ => ((k : ℝ) ^ 2 * dgWeight A z k - 2 * μ * ((k : ℝ) * dgWeight A z k)) +
          μ ^ 2 * dgWeight A z k := by
      funext k; ring
    rw [hexp]; exact (h2.sub (h1.mul_left _)).add (h0.mul_left _)
  have hpair := hsum.sum_le_tsum ({i, j} : Finset ℕ)
    (fun k _ => mul_nonneg (sq_nonneg _) (dgWeight_pos A z k).le)
  rw [Finset.sum_pair hij] at hpair
  have hpair_div : ((i : ℝ) - μ) ^ 2 * dgProb A z i + ((j : ℝ) - μ) ^ 2 * dgProb A z j ≤
      (∑' k : ℕ, ((k : ℝ) - μ) ^ 2 * dgWeight A z k) / dgZ A z := by
    unfold dgProb
    have hrew : ((i : ℝ) - μ) ^ 2 * (dgWeight A z i / dgZ A z) +
        ((j : ℝ) - μ) ^ 2 * (dgWeight A z j / dgZ A z) =
        (((i : ℝ) - μ) ^ 2 * dgWeight A z i + ((j : ℝ) - μ) ^ 2 * dgWeight A z j) / dgZ A z := by
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hpair hZpos.le
  have hpi := dgProb_pos hA z i
  have hpj := dgProb_pos hA z j
  have hsum_le1 : dgProb A z i + dgProb A z j ≤ 1 := by
    have hle := ((summable_dgWeight hA z).div_const (dgZ A z)).sum_le_tsum ({i, j} : Finset ℕ)
      (fun k _ => (dgProb_pos hA z k).le)
    rw [Finset.sum_pair hij] at hle
    have h1 := tsum_dgProb hA z
    unfold dgProb at hle h1 ⊢
    linarith
  have hquad : ((i : ℝ) - (j : ℝ)) ^ 2 * dgProb A z i * dgProb A z j ≤
      (dgProb A z i + dgProb A z j) *
        (((i : ℝ) - μ) ^ 2 * dgProb A z i + ((j : ℝ) - μ) ^ 2 * dgProb A z j) := by
    have hid : (dgProb A z i + dgProb A z j) *
        (((i : ℝ) - μ) ^ 2 * dgProb A z i + ((j : ℝ) - μ) ^ 2 * dgProb A z j) -
        ((i : ℝ) - (j : ℝ)) ^ 2 * dgProb A z i * dgProb A z j =
        (dgProb A z i * ((i : ℝ) - μ) + dgProb A z j * ((j : ℝ) - μ)) ^ 2 := by ring
    nlinarith [sq_nonneg (dgProb A z i * ((i : ℝ) - μ) + dgProb A z j * ((j : ℝ) - μ))]
  have hnn : 0 ≤ ((i : ℝ) - μ) ^ 2 * dgProb A z i + ((j : ℝ) - μ) ^ 2 * dgProb A z j := by
    nlinarith [sq_nonneg ((i : ℝ) - μ), sq_nonneg ((j : ℝ) - μ)]
  nlinarith

/-! ### Exact closed-form evaluation of `dgWeight halfA (log α) j` -/

/-- Rational continued-fraction bounds for `√2`: `275807/195025 < √2 < 114243/80782`. -/
lemma sqrt_two_bounds :
    (275807 : ℝ) / 195025 < Real.sqrt 2 ∧ Real.sqrt 2 < (114243 : ℝ) / 80782 := by
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · nlinarith [show ((275807 : ℝ) / 195025) ^ 2 < 2 by norm_num]
  · nlinarith [show (2 : ℝ) < ((114243 : ℝ) / 80782) ^ 2 by norm_num]

/-- Exact formula `dgWeight halfA (log α) j = α^j * (√2)⁻¹^(j^2)` for `α > 0`. -/
lemma dgWeight_halfA_log {α : ℝ} (hα : 0 < α) (j : ℕ) :
    dgWeight halfA (Real.log α) j = α ^ j * (Real.sqrt 2)⁻¹ ^ (j ^ 2) := by
  unfold dgWeight halfA
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hrew : Real.log α * (j : ℝ) - (j : ℝ) ^ 2 / (2 / Real.log 2) =
      (j : ℝ) * Real.log α + ((j ^ 2 : ℕ) : ℝ) * (-Real.log 2 / 2) := by
    push_cast; field_simp [hlog2]; ring
  rw [hrew, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hα]
  congr 1
  have hsqrt : Real.exp (-Real.log 2 / 2) = (Real.sqrt 2)⁻¹ := by
    have h1 : -Real.log 2 / 2 = -Real.log (Real.sqrt 2) := by
      rw [Real.log_sqrt (by norm_num)]; ring
    rw [h1, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr (by norm_num))]
  rw [hsqrt]

/-- Explicit even/odd formula for `dgWeight halfA (log α) j`. -/
lemma dgWeight_halfA_log_even {α : ℝ} (hα : 0 < α) (k : ℕ) :
    dgWeight halfA (Real.log α) (2 * k) = α ^ (2 * k) / (2 : ℝ) ^ (2 * k ^ 2) := by
  rw [dgWeight_halfA_log hα (2 * k)]
  have hsq : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
  rw [hsq, inv_pow, pow_mul (Real.sqrt 2), Real.sq_sqrt (by norm_num), div_eq_mul_inv]

lemma dgWeight_halfA_log_odd {α : ℝ} (hα : 0 < α) (k : ℕ) :
    dgWeight halfA (Real.log α) (2 * k + 1) =
      α ^ (2 * k + 1) / ((2 : ℝ) ^ (2 * k ^ 2 + 2 * k) * Real.sqrt 2) := by
  rw [dgWeight_halfA_log hα (2 * k + 1)]
  have hsq : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
  rw [hsq, inv_pow, pow_succ (Real.sqrt 2), pow_mul (Real.sqrt 2), Real.sq_sqrt (by norm_num),
    div_eq_mul_inv]

/-- Tail bound for `dgWeight halfA (log α)` starting at `N = 12` when `0 < α ≤ 8`:
each step shrinks by at least `1/2`, so `∑_{k ≥ 0} w(12 + k) ≤ 2 w(12)` and
`∑_{k ≥ 0} (12 + k) w(12 + k) ≤ 26 w(12)`. -/
lemma dgWeight_halfA_tail_bounds {α : ℝ} (hα0 : 0 < α) (hα8 : α ≤ 8) :
    (∑' k : ℕ, dgWeight halfA (Real.log α) (k + 12)) ≤ 2 * dgWeight halfA (Real.log α) 12 ∧
    (∑' k : ℕ, ((k + 12 : ℕ) : ℝ) * dgWeight halfA (Real.log α) (k + 12)) ≤
      26 * dgWeight halfA (Real.log α) 12 := by
  have hA : 0 < halfA := by linarith [halfA_gt_2885]
  have hstep : ∀ k : ℕ, dgWeight halfA (Real.log α) (k + 12) ≤
      (1 / 2 : ℝ) ^ k * dgWeight halfA (Real.log α) 12 := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      have hratio : dgWeight halfA (Real.log α) (n + 1 + 12) ≤
          (1 / 2 : ℝ) * dgWeight halfA (Real.log α) (n + 12) := by
        rw [show n + 1 + 12 = (n + 12) + 1 by omega,
          dgWeight_halfA_log hα0, dgWeight_halfA_log hα0]
        have hsq : (n + 12 + 1) ^ 2 = (n + 12) ^ 2 + (2 * (n + 12) + 1) := by ring
        rw [pow_succ α (n + 12), hsq, pow_add (Real.sqrt 2)⁻¹]
        have hdec : α * (Real.sqrt 2)⁻¹ ^ (2 * (n + 12) + 1) ≤ 1 / 2 := by
          have hpow : (Real.sqrt 2)⁻¹ ^ (2 * (n + 12) + 1) ≤ (Real.sqrt 2)⁻¹ ^ 24 := by
            have h1 : (Real.sqrt 2)⁻¹ ≤ 1 := by
              rw [inv_le_one_iff₀]; right
              have := sqrt_two_bounds.1; linarith
            exact pow_le_pow_of_le_one (by positivity) h1 (by omega)
          have h24 : (Real.sqrt 2)⁻¹ ^ 24 = (1 / 2 : ℝ) ^ 12 := by
            rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, inv_pow,
              Real.sq_sqrt (by norm_num), one_div]
          rw [h24] at hpow
          have hnum : (8 : ℝ) * (1 / 2 : ℝ) ^ 12 ≤ 1 / 2 := by norm_num
          nlinarith [pow_nonneg (by positivity : 0 ≤ (Real.sqrt 2)⁻¹) (2 * (n + 12) + 1)]
        have hnn : 0 ≤ α ^ (n + 12) * (Real.sqrt 2)⁻¹ ^ ((n + 12) ^ 2) := by positivity
        calc
          α ^ (n + 12) * α * ((Real.sqrt 2)⁻¹ ^ ((n + 12) ^ 2) * (Real.sqrt 2)⁻¹ ^ (2 * (n + 12) + 1))
              = (α * (Real.sqrt 2)⁻¹ ^ (2 * (n + 12) + 1)) *
                (α ^ (n + 12) * (Real.sqrt 2)⁻¹ ^ ((n + 12) ^ 2)) := by ring
          _ ≤ (1 / 2 : ℝ) * (α ^ (n + 12) * (Real.sqrt 2)⁻¹ ^ ((n + 12) ^ 2)) :=
                mul_le_mul_of_nonneg_right hdec hnn
      calc
        dgWeight halfA (Real.log α) (n + 1 + 12)
            ≤ (1 / 2 : ℝ) * dgWeight halfA (Real.log α) (n + 12) := hratio
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * dgWeight halfA (Real.log α) 12) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * dgWeight halfA (Real.log α) 12 := by rw [pow_succ']; ring
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_val : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hsum1 : Summable (fun k : ℕ => dgWeight halfA (Real.log α) (k + 12)) :=
    (summable_dgWeight hA (Real.log α)).comp_injective (add_left_injective 12)
  have hsum2 : Summable (fun k : ℕ => ((k + 12 : ℕ) : ℝ) * dgWeight halfA (Real.log α) (k + 12)) :=
    (summable_mul_dgWeight hA (Real.log α)).comp_injective (add_left_injective 12)
  constructor
  · have hle := Summable.tsum_le_tsum hstep hsum1 (hgeom.mul_right _)
    rw [tsum_mul_right, hgeom_val] at hle
    exact hle
  · -- Bound (k + 12) * (1/2)^k: ∑ k (1/2)^k = 2, so ∑ (k + 12) (1/2)^k = 2 + 24 = 26!
    have hsum_k : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
      have hdom : Summable (fun k : ℕ => (3 / 4 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hdom.mul_left 4)
      have hpow : (k : ℝ) ≤ 4 * (3 / 2 : ℝ) ^ k := by
        induction k with
        | zero => norm_num
        | succ m ihm =>
          push_cast
          have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          rw [pow_succ']
          linarith
      calc
        (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 4 * (3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = 4 * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ k := by rw [mul_assoc, ← mul_pow]
        _ = 4 * (3 / 4 : ℝ) ^ k := by norm_num
    have hval_k : ∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k = 2 := by
      have hsp := hsum_k.tsum_eq_zero_add
      have h0 : ((0 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 0 = 0 := by simp
      rw [h0, zero_add] at hsp
      have hshift : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
          fun k : ℕ => (1 / 2 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        funext k; push_cast; rw [pow_succ']; ring
      rw [hshift, Summable.tsum_add (hsum_k.mul_left _) (hgeom.mul_left _),
        tsum_mul_left, tsum_mul_left, hgeom_val] at hsp
      linarith
    have hmaj : Summable (fun k : ℕ => ((k + 12 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k *
        dgWeight halfA (Real.log α) 12) := by
      have hrew : (fun k : ℕ => ((k + 12 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k *
            dgWeight halfA (Real.log α) 12) =
          fun k : ℕ => ((k : ℝ) * (1 / 2 : ℝ) ^ k + 12 * (1 / 2 : ℝ) ^ k) *
            dgWeight halfA (Real.log α) 12 := by
        funext k; push_cast; ring
      rw [hrew]
      exact (hsum_k.add (hgeom.mul_left 12)).mul_right _
    have hle : ∑' k : ℕ, ((k + 12 : ℕ) : ℝ) * dgWeight halfA (Real.log α) (k + 12) ≤
        ∑' k : ℕ, ((k + 12 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k * dgWeight halfA (Real.log α) 12 := by
      refine Summable.tsum_le_tsum (fun k => ?_) hsum2 hmaj
      have hk := hstep k
      have hnn : (0 : ℝ) ≤ (k + 12 : ℕ) := Nat.cast_nonneg _
      nlinarith
    have hval_maj : ∑' k : ℕ, ((k + 12 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k *
        dgWeight halfA (Real.log α) 12 = 26 * dgWeight halfA (Real.log α) 12 := by
      have hrew : (fun k : ℕ => ((k + 12 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k *
            dgWeight halfA (Real.log α) 12) =
          fun k : ℕ => ((k : ℝ) * (1 / 2 : ℝ) ^ k + 12 * (1 / 2 : ℝ) ^ k) *
            dgWeight halfA (Real.log α) 12 := by
        funext k; push_cast; ring
      rw [hrew, tsum_mul_right, Summable.tsum_add hsum_k (hgeom.mul_left 12),
        tsum_mul_left, hval_k, hgeom_val]
      ring
    linarith

/-- Rational lower and upper enclosures of `dgZ halfA (log α)` and `dgM1 halfA (log α)`
from their 12-term partial sums (`j = 0..11`) and the `j ≥ 12` geometric tail. -/
noncomputable def halfATermLo (α : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then α ^ j / (2 : ℝ) ^ ((j * j) / 2)
  else α ^ j / ((2 : ℝ) ^ ((j * j - 1) / 2) * ((114243 : ℝ) / 80782))

noncomputable def halfATermHi (α : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then α ^ j / (2 : ℝ) ^ ((j * j) / 2)
  else α ^ j / ((2 : ℝ) ^ ((j * j - 1) / 2) * ((275807 : ℝ) / 195025))

lemma halfATerm_bounds {α : ℝ} (hα : 0 < α) (j : ℕ) :
    halfATermLo α j ≤ dgWeight halfA (Real.log α) j ∧
    dgWeight halfA (Real.log α) j ≤ halfATermHi α j := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (k + k) % 2 = 0 := by omega
    have h2k : k + k = 2 * k := by omega
    have hsq : (2 * k * (2 * k)) / 2 = 2 * k ^ 2 := by
      have : 2 * k * (2 * k) = 2 * (2 * k ^ 2) := by ring
      omega
    rw [h2k, dgWeight_halfA_log_even hα k]
    unfold halfATermLo halfATermHi
    simp only [Nat.mul_mod_right, ↓reduceIte, hsq]
    exact ⟨le_rfl, le_rfl⟩
  · have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hsq : ((2 * k + 1) * (2 * k + 1) - 1) / 2 = 2 * k ^ 2 + 2 * k := by
      have : (2 * k + 1) * (2 * k + 1) - 1 = 2 * (2 * k ^ 2 + 2 * k) := by
        have h1 : (2 * k + 1) * (2 * k + 1) = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
        omega
      omega
    rw [dgWeight_halfA_log_odd hα k]
    unfold halfATermLo halfATermHi
    simp only [hmod, ↓reduceIte, hsq]
    have ⟨hs_lo, hs_hi⟩ := sqrt_two_bounds
    have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    constructor
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hs_hi.le (by positivity))
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hs_lo.le (by positivity))

lemma dgZ_dgM1_halfA_enclosure {α : ℝ} (hα0 : 0 < α) (hα8 : α ≤ 8) :
    (∑ j ∈ Finset.range 12, halfATermLo α j) ≤ dgZ halfA (Real.log α) ∧
    dgZ halfA (Real.log α) ≤
      (∑ j ∈ Finset.range 12, halfATermHi α j) + 2 * (α ^ 12 / (2 : ℝ) ^ 72) ∧
    (∑ j ∈ Finset.range 12, (j : ℝ) * halfATermLo α j) ≤ dgM1 halfA (Real.log α) ∧
    dgM1 halfA (Real.log α) ≤
      (∑ j ∈ Finset.range 12, (j : ℝ) * halfATermHi α j) + 26 * (α ^ 12 / (2 : ℝ) ^ 72) := by
  have hA : 0 < halfA := by linarith [halfA_gt_2885]
  have hZsp := (summable_dgWeight hA (Real.log α)).sum_add_tsum_nat_add 12
  have hMsp := (summable_mul_dgWeight hA (Real.log α)).sum_add_tsum_nat_add 12
  have ⟨htZ, htM⟩ := dgWeight_halfA_tail_bounds hα0 hα8
  have hw12 : dgWeight halfA (Real.log α) 12 = α ^ 12 / (2 : ℝ) ^ 72 := by
    simpa only [show 2 * 6 = 12 by norm_num, show 2 * 6 ^ 2 = 72 by norm_num] using
      dgWeight_halfA_log_even hα0 6
  rw [hw12] at htZ htM
  have hZ_nn : 0 ≤ ∑' k : ℕ, dgWeight halfA (Real.log α) (k + 12) :=
    tsum_nonneg (fun k => (dgWeight_pos _ _ _).le)
  have hM_nn : 0 ≤ ∑' k : ℕ, ((k + 12 : ℕ) : ℝ) * dgWeight halfA (Real.log α) (k + 12) :=
    tsum_nonneg (fun k => mul_nonneg (Nat.cast_nonneg _) (dgWeight_pos _ _ _).le)
  have h1 : ∑ j ∈ Finset.range 12, halfATermLo α j ≤
      ∑ j ∈ Finset.range 12, dgWeight halfA (Real.log α) j :=
    Finset.sum_le_sum (fun j _ => (halfATerm_bounds hα0 j).1)
  have h2 : ∑ j ∈ Finset.range 12, dgWeight halfA (Real.log α) j ≤
      ∑ j ∈ Finset.range 12, halfATermHi α j :=
    Finset.sum_le_sum (fun j _ => (halfATerm_bounds hα0 j).2)
  have h3 : ∑ j ∈ Finset.range 12, (j : ℝ) * halfATermLo α j ≤
      ∑ j ∈ Finset.range 12, (j : ℝ) * dgWeight halfA (Real.log α) j :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (halfATerm_bounds hα0 j).1 (Nat.cast_nonneg _))
  have h4 : ∑ j ∈ Finset.range 12, (j : ℝ) * dgWeight halfA (Real.log α) j ≤
      ∑ j ∈ Finset.range 12, (j : ℝ) * halfATermHi α j :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (halfATerm_bounds hα0 j).2 (Nat.cast_nonneg _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · change _ ≤ ∑' j : ℕ, dgWeight halfA (Real.log α) j; rw [← hZsp]; linarith
  · change ∑' j : ℕ, dgWeight halfA (Real.log α) j ≤ _; rw [← hZsp]; linarith
  · change _ ≤ ∑' j : ℕ, (j : ℝ) * dgWeight halfA (Real.log α) j; rw [← hMsp]; linarith
  · change ∑' j : ℕ, (j : ℝ) * dgWeight halfA (Real.log α) j ≤ _; rw [← hMsp]; linarith

/-! ### Sharp rational bounds at `α₁ = 35777/4968`, `α₂ = 16441/2283`, and `α₃ = 184/25` -/

lemma halfA_tight_bounds :
    (2 : ℝ) / (6931471808 / 10 ^ 10) < halfA ∧ halfA < (2 : ℝ) / (6931471803 / 10 ^ 10) := by
  unfold halfA
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · exact div_lt_div_of_pos_left (by norm_num) hpos (by linarith)
  · exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)

/-- At `x = 0.02905439`, the packing gap is strictly positive: `0 < packGap halfA 0.02905439`. -/
theorem packGap_pos_at_lo : 0 < packGap halfA 0.02905439 := by
  have hA : 0 < halfA := by linarith [halfA_gt_2885]
  set α₁ : ℝ := 35777 / 4968
  have hα0 : 0 < α₁ := by positivity
  have hα8 : α₁ ≤ 8 := by norm_num [α₁]
  have ⟨_, hZ_hi, hM_lo, _⟩ := dgZ_dgM1_halfA_enclosure hα0 hα8
  have hZ_num : (∑ j ∈ Finset.range 12, halfATermHi α₁ j) + 2 * (α₁ ^ 12 / (2 : ℝ) ^ 72) ≤
      49.989430183 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, halfATermHi, α₁]
    norm_num
  have hM_num : (142.786594584 : ℝ) ≤ ∑ j ∈ Finset.range 12, (j : ℝ) * halfATermLo α₁ j := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, halfATermLo, α₁]
    norm_num
  have hZ_le : dgZ halfA (Real.log α₁) ≤ 49.989430183 := hZ_hi.trans hZ_num
  have hM_ge : 142.786594584 ≤ dgM1 halfA (Real.log α₁) := hM_num.trans hM_lo
  have hZ_pos := dgZ_pos hA (Real.log α₁)
  -- Show dgMean halfA (log α₁) > halfA - 0.02905439
  have hmean_gt : halfA - 0.02905439 < dgMean halfA (Real.log α₁) := by
    unfold dgMean
    have h1 : (142.786594584 : ℝ) / 49.989430183 ≤ dgM1 halfA (Real.log α₁) / dgZ halfA (Real.log α₁) := by
      calc
        (142.786594584 : ℝ) / 49.989430183
            ≤ 142.786594584 / dgZ halfA (Real.log α₁) :=
              div_le_div_of_nonneg_left (by norm_num) hZ_pos hZ_le
        _ ≤ dgM1 halfA (Real.log α₁) / dgZ halfA (Real.log α₁) :=
              div_le_div_of_nonneg_right hM_ge hZ_pos.le
    have hAhi := halfA_tight_bounds.2
    have hcmp : (2 : ℝ) / (6931471803 / 10 ^ 10) - 0.02905439 < 142.786594584 / 49.989430183 := by
      norm_num
    linarith
  -- Hence dgTilt < log α₁ ⇒ dgZ (dgTilt) < dgZ (log α₁) ≤ 49.989430183 ⇒ dgB > 1 / 49.989430183
  have htilt_lt : dgTilt halfA (halfA - 0.02905439) < Real.log α₁ := by
    by_contra hc; push Not at hc
    have hle := (dgMean_strictMono_z hA).monotone hc
    rw [dgMean_dgTilt hA (by linarith [halfA_gt_2885])] at hle
    linarith
  have hB_gt : (1 : ℝ) / 49.989430183 < dgB halfA 0.02905439 := by
    rw [dgB_eq_inv_dgZ]
    have hZlt : dgZ halfA (dgTilt halfA (halfA - 0.02905439)) < 49.989430183 :=
      (dgZ_strictMono_z hA htilt_lt).trans_le hZ_le
    exact div_lt_div_of_pos_left one_pos (dgZ_pos hA _) hZlt
  set b0 : ℝ := 1 / 49.989430183
  have hb0_mem : b0 ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num [b0], by norm_num [b0]⟩
  have hB_mem := dgB_mem_Ioo (x := 0.02905439) hA
  have hJ_mono : packJ halfA b0 < packJ halfA (dgB halfA 0.02905439) :=
    packJ_strictMono hA hb0_mem hB_mem hB_gt
  have hJ_poly := packJ_ge_poly5 hA hb0_mem.1 hb0_mem.2
  have hAlo := halfA_tight_bounds.1
  have hpoly_pos : 0 < b0 / 2 + b0 ^ 2 / 6 + b0 ^ 3 / 12 + b0 ^ 4 / 20 + b0 ^ 5 / 30 := by
    norm_num [b0]
  have hJ_num : (0.02905439 : ℝ) <
      ((2 : ℝ) / (6931471808 / 10 ^ 10)) *
        (b0 / 2 + b0 ^ 2 / 6 + b0 ^ 3 / 12 + b0 ^ 4 / 20 + b0 ^ 5 / 30) := by
    norm_num [b0]
  have hmul : ((2 : ℝ) / (6931471808 / 10 ^ 10)) *
      (b0 / 2 + b0 ^ 2 / 6 + b0 ^ 3 / 12 + b0 ^ 4 / 20 + b0 ^ 5 / 30) <
      halfA * (b0 / 2 + b0 ^ 2 / 6 + b0 ^ 3 / 12 + b0 ^ 4 / 20 + b0 ^ 5 / 30) :=
    mul_lt_mul_of_pos_right hAlo hpoly_pos
  unfold packGap
  linarith

/-- At `x = 0.02905440`, the packing gap is strictly negative: `packGap halfA 0.02905440 < 0`. -/
theorem packGap_neg_at_hi : packGap halfA 0.02905440 < 0 := by
  have hA : 0 < halfA := by linarith [halfA_gt_2885]
  set α₂ : ℝ := 16441 / 2283
  have hα0 : 0 < α₂ := by positivity
  have hα8 : α₂ ≤ 8 := by norm_num [α₂]
  have ⟨hZ_lo, _, _, hM_hi⟩ := dgZ_dgM1_halfA_enclosure hα0 hα8
  have hZ_num : (49.989424937 : ℝ) ≤ ∑ j ∈ Finset.range 12, halfATermLo α₂ j := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, halfATermLo, α₂]
    norm_num
  have hM_num : (∑ j ∈ Finset.range 12, (j : ℝ) * halfATermHi α₂ j) +
      26 * (α₂ ^ 12 / (2 : ℝ) ^ 72) ≤ 142.786577012 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, halfATermHi, α₂]
    norm_num
  have hZ_ge : 49.989424937 ≤ dgZ halfA (Real.log α₂) := hZ_num.trans hZ_lo
  have hM_le : dgM1 halfA (Real.log α₂) ≤ 142.786577012 := hM_hi.trans hM_num
  have hZ_pos := dgZ_pos hA (Real.log α₂)
  have hmean_lt : dgMean halfA (Real.log α₂) < halfA - 0.02905440 := by
    unfold dgMean
    have h1 : dgM1 halfA (Real.log α₂) / dgZ halfA (Real.log α₂) ≤
        142.786577012 / 49.989424937 := by
      calc
        dgM1 halfA (Real.log α₂) / dgZ halfA (Real.log α₂)
            ≤ 142.786577012 / dgZ halfA (Real.log α₂) :=
              div_le_div_of_nonneg_right hM_le hZ_pos.le
        _ ≤ 142.786577012 / 49.989424937 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hZ_ge
    have hAlo := halfA_tight_bounds.1
    have hcmp : (142.786577012 : ℝ) / 49.989424937 < (2 : ℝ) / (6931471808 / 10 ^ 10) - 0.02905440 := by
      norm_num
    linarith
  have htilt_gt : Real.log α₂ < dgTilt halfA (halfA - 0.02905440) := by
    by_contra hc; push Not at hc
    have hle := (dgMean_strictMono_z hA).monotone hc
    rw [dgMean_dgTilt hA (by linarith [halfA_gt_2885])] at hle
    linarith
  have hB_lt : dgB halfA 0.02905440 < (1 : ℝ) / 49.989424937 := by
    rw [dgB_eq_inv_dgZ]
    have hZgt : 49.989424937 < dgZ halfA (dgTilt halfA (halfA - 0.02905440)) :=
      lt_of_le_of_lt hZ_ge (dgZ_strictMono_z hA htilt_gt)
    exact div_lt_div_of_pos_left one_pos (by norm_num) hZgt
  set b1 : ℝ := 1 / 49.989424937
  have hb1_mem : b1 ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num [b1], by norm_num [b1]⟩
  have hB_mem := dgB_mem_Ioo (x := 0.02905440) hA
  have hJ_mono : packJ halfA (dgB halfA 0.02905440) < packJ halfA b1 :=
    packJ_strictMono hA hB_mem hb1_mem hB_lt
  have hJ_poly := packJ_le_poly5_rem hA hb1_mem.1 hb1_mem.2
  have hAhi := halfA_tight_bounds.2
  have hpoly_pos : 0 < b1 / 2 + b1 ^ 2 / 6 + b1 ^ 3 / 12 + b1 ^ 4 / 20 + b1 ^ 5 / 30 +
      b1 ^ 6 / (30 * (1 - b1)) := by norm_num [b1]
  have hJ_num : ((2 : ℝ) / (6931471803 / 10 ^ 10)) *
      (b1 / 2 + b1 ^ 2 / 6 + b1 ^ 3 / 12 + b1 ^ 4 / 20 + b1 ^ 5 / 30 + b1 ^ 6 / (30 * (1 - b1))) <
      0.02905440 := by norm_num [b1]
  have hmul : halfA * (b1 / 2 + b1 ^ 2 / 6 + b1 ^ 3 / 12 + b1 ^ 4 / 20 + b1 ^ 5 / 30 +
      b1 ^ 6 / (30 * (1 - b1))) <
      ((2 : ℝ) / (6931471803 / 10 ^ 10)) *
      (b1 / 2 + b1 ^ 2 / 6 + b1 ^ 3 / 12 + b1 ^ 4 / 20 + b1 ^ 5 / 30 + b1 ^ 6 / (30 * (1 - b1))) :=
    mul_lt_mul_of_pos_right hAhi hpoly_pos
  unfold packGap
  linarith

/-- Strict anti-monotonicity of `packGap halfA` on `[0, 0.02905440]`. -/
theorem packGap_strictAnti_halfA : StrictAntiOn (packGap halfA) (Icc (0 : ℝ) 0.02905440) := by
  have hA : 0 < halfA := by linarith [halfA_gt_2885]
  -- Establish tilt bracket [log (16441/2283), log (184/25)] for all x ∈ [0, 0.02905440]
  set α₂ : ℝ := 16441 / 2283
  set α₃ : ℝ := 184 / 25
  have hα₂_0 : 0 < α₂ := by positivity
  have hα₂_8 : α₂ ≤ 8 := by norm_num [α₂]
  have hα₃_0 : 0 < α₃ := by positivity
  have hα₃_8 : α₃ ≤ 8 := by norm_num [α₃]
  have ⟨hZ2_lo, _, _, hM2_hi⟩ := dgZ_dgM1_halfA_enclosure hα₂_0 hα₂_8
  have ⟨_, hZ3_hi, hM3_lo, _⟩ := dgZ_dgM1_halfA_enclosure hα₃_0 hα₃_8
  have hZ2_ge : (49.989424937 : ℝ) ≤ dgZ halfA (Real.log α₂) := by
    have hnum : (49.989424937 : ℝ) ≤ ∑ j ∈ Finset.range 12, halfATermLo α₂ j := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, halfATermLo, α₂]
      norm_num
    exact hnum.trans hZ2_lo
  have hM2_le : dgM1 halfA (Real.log α₂) ≤ 142.786577012 := by
    have hnum : (∑ j ∈ Finset.range 12, (j : ℝ) * halfATermHi α₂ j) +
        26 * (α₂ ^ 12 / (2 : ℝ) ^ 72) ≤ 142.786577012 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, halfATermHi, α₂]
      norm_num
    exact hM2_hi.trans hnum
  have hZ3_le : dgZ halfA (Real.log α₃) ≤ 53.22 := by
    have hnum : (∑ j ∈ Finset.range 12, halfATermHi α₃ j) + 2 * (α₃ ^ 12 / (2 : ℝ) ^ 72) ≤ 53.22 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, halfATermHi, α₃]
      norm_num
    exact hZ3_hi.trans hnum
  have hM3_ge : (153.63 : ℝ) ≤ dgM1 halfA (Real.log α₃) := by
    have hnum : (153.63 : ℝ) ≤ ∑ j ∈ Finset.range 12, (j : ℝ) * halfATermLo α₃ j := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, halfATermLo, α₃]
      norm_num
    exact hnum.trans hM3_lo
  -- Check mean(log α₂) < halfA - 0.02905440 and mean(log α₃) > halfA
  have hmean2_lt : dgMean halfA (Real.log α₂) < halfA - 0.02905440 := by
    unfold dgMean
    have h1 : dgM1 halfA (Real.log α₂) / dgZ halfA (Real.log α₂) ≤
        142.786577012 / 49.989424937 := by
      calc
        dgM1 halfA (Real.log α₂) / dgZ halfA (Real.log α₂)
            ≤ 142.786577012 / dgZ halfA (Real.log α₂) :=
              div_le_div_of_nonneg_right hM2_le (dgZ_pos hA _).le
        _ ≤ 142.786577012 / 49.989424937 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hZ2_ge
    have hAlo := halfA_tight_bounds.1
    have hcmp : (142.786577012 : ℝ) / 49.989424937 <
        (2 : ℝ) / (6931471808 / 10 ^ 10) - 0.02905440 := by norm_num
    linarith
  have hmean3_gt : halfA < dgMean halfA (Real.log α₃) := by
    unfold dgMean
    have h1 : (153.63 : ℝ) / 53.22 ≤ dgM1 halfA (Real.log α₃) / dgZ halfA (Real.log α₃) := by
      calc
        (153.63 : ℝ) / 53.22 ≤ 153.63 / dgZ halfA (Real.log α₃) :=
          div_le_div_of_nonneg_left (by norm_num) (dgZ_pos hA _) hZ3_le
        _ ≤ dgM1 halfA (Real.log α₃) / dgZ halfA (Real.log α₃) :=
          div_le_div_of_nonneg_right hM3_ge (dgZ_pos hA _).le
    have hAhi := halfA_lt_2886
    have hcmp : (2.886 : ℝ) < 153.63 / 53.22 := by norm_num
    linarith
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 0.02905440)
  · exact fun x hx => (hasDerivAt_packGap hA (by linarith [hx.2, halfA_gt_2885])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hxA : x < halfA := by linarith [hx.2, halfA_gt_2885]
    rw [(hasDerivAt_packGap hA hxA).deriv]
    set z := dgTilt halfA (halfA - x)
    have hz_lo : Real.log α₂ < z := by
      by_contra hc; push Not at hc
      have hle := (dgMean_strictMono_z hA).monotone hc
      rw [dgMean_dgTilt hA (by linarith)] at hle
      linarith [hx.2]
    have hz_hi : z < Real.log α₃ := by
      by_contra hc; push Not at hc
      have hle := (dgMean_strictMono_z hA).monotone hc
      rw [dgMean_dgTilt hA (by linarith)] at hle
      linarith [hx.1]
    have hZ_lo' : 49.98 < dgZ halfA z := by
      have h1 := lt_of_le_of_lt hZ2_ge (dgZ_strictMono_z hA hz_lo)
      linarith
    have hZ_hi' : dgZ halfA z < 53.22 := lt_of_lt_of_le (dgZ_strictMono_z hA hz_hi) hZ3_le
    -- Bound dgB < 1 / 49.98 < 0.021
    have hB_lt : dgB halfA x < 0.021 := by
      rw [dgB_eq_inv_dgZ]
      have h1 : (1 : ℝ) / dgZ halfA z < 1 / 49.98 :=
        div_lt_div_of_pos_left one_pos (by norm_num) hZ_lo'
      have h2 : (1 : ℝ) / 49.98 < 0.021 := by norm_num
      linarith
    have hB_mem := dgB_mem_Ioo (x := x) hA
    -- Bound deriv (packJ halfA) (dgB halfA x) ≤ halfA / (2 * (1 - B)) < 1.5
    have hdJ_le : deriv (packJ halfA) (dgB halfA x) < 1.5 := by
      have h1 := packJ_deriv_le_inv hA hB_mem.1 hB_mem.2
      have h2 : halfA / (2 * (1 - dgB halfA x)) < 2.886 / (2 * (1 - 0.021)) := by
        calc
          halfA / (2 * (1 - dgB halfA x))
              < 2.886 / (2 * (1 - dgB halfA x)) :=
                div_lt_div_of_pos_right halfA_lt_2886 (by linarith [hB_mem.2])
          _ < 2.886 / (2 * (1 - 0.021)) :=
                div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
      have h3 : (2.886 : ℝ) / (2 * (1 - 0.021)) < 1.5 := by norm_num
      linarith
    have hdJ_nn : 0 ≤ deriv (packJ halfA) (dgB halfA x) := by
      rw [(hasDerivAt_packJ hB_mem.1 hB_mem.2).deriv]
      exact div_nonneg (mul_nonneg hA.le (neg_t_sub_log_one_sub_pos hB_mem.1 hB_mem.2).le)
        (sq_nonneg _)
    -- Bound dgVar halfA z ≥ 4 * P(2) * P(4) ≥ 0.18
    have hvar_ge : (0.18 : ℝ) < dgVar halfA z := by
      have h2pt := dgVar_ge_two_point hA z (by decide : (2 : ℕ) ≠ 4)
      -- Since z > log α₂, dgWeight halfA z 2 > α₂^2 / 4 > 12.9 and dgWeight halfA z 4 > α₂^4 / 256 > 10.4
      have hw2 : (12.9 : ℝ) < dgWeight halfA z 2 := by
        have hm : dgWeight halfA (Real.log α₂) 2 < dgWeight halfA z 2 := by
          unfold dgWeight; apply Real.exp_lt_exp.mpr; push_cast; linarith
        have hev := dgWeight_halfA_log_even hα₂_0 1
        norm_num [α₂] at hev
        linarith
      have hw4 : (10.4 : ℝ) < dgWeight halfA z 4 := by
        have hm : dgWeight halfA (Real.log α₂) 4 < dgWeight halfA z 4 := by
          unfold dgWeight; apply Real.exp_lt_exp.mpr; push_cast; linarith
        have hev := dgWeight_halfA_log_even hα₂_0 2
        norm_num [α₂] at hev
        linarith
      have hp2 : (12.9 : ℝ) / 53.22 < dgProb halfA z 2 := by
        unfold dgProb
        calc
          (12.9 : ℝ) / 53.22 < 12.9 / dgZ halfA z :=
            div_lt_div_of_pos_left (by norm_num) (dgZ_pos hA z) hZ_hi'
          _ < dgWeight halfA z 2 / dgZ halfA z :=
            div_lt_div_of_pos_right hw2 (dgZ_pos hA z)
      have hp4 : (10.4 : ℝ) / 53.22 < dgProb halfA z 4 := by
        unfold dgProb
        calc
          (10.4 : ℝ) / 53.22 < 10.4 / dgZ halfA z :=
            div_lt_div_of_pos_left (by norm_num) (dgZ_pos hA z) hZ_hi'
          _ < dgWeight halfA z 4 / dgZ halfA z :=
            div_lt_div_of_pos_right hw4 (dgZ_pos hA z)
      have hsq : (((2 : ℕ) : ℝ) - ((4 : ℕ) : ℝ)) ^ 2 = 4 := by norm_num
      rw [hsq] at h2pt
      have hprod : (0.18 : ℝ) < 4 * ((12.9 : ℝ) / 53.22) * ((10.4 : ℝ) / 53.22) := by norm_num
      have hp2_nn : 0 ≤ (12.9 : ℝ) / 53.22 := by norm_num
      have hp4_nn : 0 ≤ (10.4 : ℝ) / 53.22 := by norm_num
      nlinarith
    -- Combine: deriv(packJ) * (B * (A - x) / Var) < 1.5 * (0.021 * 2.886 / 0.18) = 0.50505 < 1!
    have hB_deriv : dgB halfA x * (halfA - x) / dgVar halfA z < 0.021 * 2.886 / 0.18 := by
      have hnum : dgB halfA x * (halfA - x) < 0.021 * 2.886 := by
        have h1 : halfA - x < 2.886 := by linarith [halfA_lt_2886, hx.1]
        nlinarith [hB_mem.1]
      calc
        dgB halfA x * (halfA - x) / dgVar halfA z
            < (0.021 * 2.886) / dgVar halfA z := div_lt_div_of_pos_right hnum (by linarith)
        _ < (0.021 * 2.886) / 0.18 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hvar_ge
    have hB_deriv_nn : 0 ≤ dgB halfA x * (halfA - x) / dgVar halfA z :=
      div_nonneg (mul_nonneg hB_mem.1.le (by linarith)) (by linarith)
    nlinarith

/-- **Sharp Critical Phase Theorem at `p = 1/2` (`A = 2 / log 2`):**
There exists a unique critical phase `x_c ∈ [0, 0.02905440]` solving
`J_{2/log 2}(B(2/log 2, x_c)) = x_c`, and it satisfies the sharp enclosure
`0.02905439 < x_c < 0.02905440`. -/
theorem existsUnique_criticalPhase_halfA :
    ∃! xc ∈ Icc (0 : ℝ) 0.02905440,
      packJ halfA (dgB halfA xc) = xc ∧ xc ∈ Ioo (0.02905439 : ℝ) 0.02905440 := by
  have hA : 0 < halfA := by linarith [halfA_gt_2885]
  have hcont : ContinuousOn (packGap halfA) (Icc 0.02905439 0.02905440) :=
    fun x hx => (hasDerivAt_packGap hA (by linarith [hx.2, halfA_gt_2885])).continuousAt.continuousWithinAt
  have hpos := packGap_pos_at_lo
  have hneg := packGap_neg_at_hi
  obtain ⟨xc, hxc_Icc, hxc_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (0.02905439 : ℝ) ≤ 0.02905440) hcont ⟨hneg.le, hpos.le⟩
  have hxc_gt : 0.02905439 < xc := by
    rcases eq_or_lt_of_le hxc_Icc.1 with rfl | hlt
    · linarith
    · exact hlt
  have hxc_lt : xc < 0.02905440 := by
    rcases eq_or_lt_of_le hxc_Icc.2 with rfl | hlt
    · linarith
    · exact hlt
  have hxc_J : packJ halfA (dgB halfA xc) = xc := by
    unfold packGap at hxc_eq; linarith
  refine ⟨xc, ⟨⟨by linarith, hxc_lt.le⟩, hxc_J, ⟨hxc_gt, hxc_lt⟩⟩, ?_⟩
  intro y ⟨hy_Icc, hy_J, _⟩
  have hy_gap : packGap halfA y = 0 := by unfold packGap; linarith
  exact packGap_strictAnti_halfA.injOn hy_Icc ⟨by linarith, hxc_lt.le⟩ (hy_gap.trans hxc_eq.symm)

/-- Corollary: Every `x ∈ (0, 0.02905439]` lies strictly in the packing phase
`packingRoot halfA x < dgB halfA x` (so `typicalFrac (dgB halfA x) (packingRoot halfA x) = packingRoot halfA x`). -/
theorem packingRoot_lt_dgB_halfA {x : ℝ} (hx0 : 0 < x) (hx_hi : x ≤ 0.02905439) :
    packingRoot halfA x < dgB halfA x := by
  have hA : 0 < halfA := by linarith [halfA_gt_2885]
  have hxA : x < halfA := by linarith [halfA_gt_2885]
  have hgap : 0 < packGap halfA x := by
    rcases eq_or_lt_of_le hx_hi with rfl | hlt
    · exact packGap_pos_at_lo
    · exact packGap_pos_at_lo.trans
        (packGap_strictAnti_halfA ⟨hx0.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt)
  unfold packGap at hgap
  by_contra hc; push Not at hc
  have hB := dgB_mem_Ioo (x := x) hA
  have htp := packingRoot_spec hA hx0 hxA
  have hle := (packJ_strictMono hA).monotoneOn hB htp.1 hc
  linarith [htp.2]

end ChiGnpPHalf
