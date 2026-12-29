module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-!
# Global Phase Diagram for `G(n, p)` Across All Edge Densities `p ∈ (0, 1)`

This self-contained Lean 4.37.0 module formalizes Theorems 1 and 2 of the global
`p ∈ (0, 1)` phase-diagram analysis (`u = 2H = 2 / log(1 / (1 - p)) > 0`) for the
chromatic number of Erdős–Rényi random graphs `G(n, p)`:

1. **Functions & Exact Identities:**
   - Binary packing functional `packI t = t + (1 - t) log (1 - t)`,
     packing pressure `packJ u t = u * packI t / t`, edge price `priceK u t = -u * log (1 - t)`,
     and rescaled entropy ratio `psi T = T log(1/T) / (1 - T) = 1 - packI (1 - T) / (1 - T)`;
   - Capped discrete Gaussian family `dgProb u z j ∝ exp (z j - j^2 / u)` on `ℕ`,
     strict monotonicity of its mean `dgMean u z`, unique tilt `dgTilt u m`,
     tail probability `tailT u m = 1 - dgP u m 0`, and phase function
     `phaseH u m = u * psi (tailT u m) - m = (u - m) - packJ u (dgB u (u - m))`.

2. **Theorem 1 (All `u = 2H > 0`):**
   - Strict convexity of `m ↦ dgP u m 0` on `(0, ∞)` (hence strict concavity of `tailT u`
     and `phaseH u`);
   - Geometric-law sandwich `m / (1 + m) < tailT u m < m` for all `u > 0, m > 0`,
     yielding `dgB u 1 < 1 / u` and `packJ u (dgB u 1) < 1` for `u > 1`;
   - Existence and uniqueness of the critical mean `critMean u ∈ (0, u)` and critical phase
     `critPhase u = u - critMean u ∈ (0, min 1 u)`, with `phaseH u > 0` on `(0, critMean u)`
     and `phaseH u < 0` on `(critMean u, ∞)`;
   - For `0 < u < 1`: existence and uniqueness of the jammed endpoint `jamMean u ∈ (0, u)` of
     `1 - m + u log m = 0`, proving `0 < jamPhase u < min u (1 - u)` and `jamPhase u < critPhase u`;
   - Small-`u` asymptotics `critMean u / exp (-1 / u) → 1` and `jamMean u / exp (-1 / u) → 1`
     as `u → 0⁺`.

3. **Theorem 2 (No Cascade & No Macroscopic Second-Moment Wall for All `u > 0`):**
   - Exact prefix-slack identity `prefixSlack u x f n = tailMass f n * prefixA u x f n` and
     telescoping identity `prefixA (n + 1) - prefixA n = ((1 - ρ) / ρ) * phaseH u (M_n)`;
   - Strict positivity of ALL prefix constraints `prefixA > 0` and `prefixSlack > 0` in the
     free phase `critPhase u < x < min 1 u`;
   - Packed-phase remainder shift `remPhase u t = x + 1 - priceK u t ∈ (critPhase u, min 1 u)`,
     proving equality at layer `j = 0` ONLY and strict positivity at every deeper layer `j ≥ 1`
     (no cascade of deeper packing transitions);
   - Exact quantile-integral identity and bathtub optimality, proving strict negativity of the
     macroscopic pair exponent `packI y - (1 / u) * ∫ v in 0..y, (x + quantileF f v) < 0`
     (and for every feasible overlap pattern `0 ≤ z_i ≤ f_i`, `∑' i, z_i = y`) for all
     `y ∈ (0, 1)` throughout the free phase.

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT.
-/

@[expose] public section

namespace ChiGnp.PhaseDiagramAllP

open Real Set Filter Topology MeasureTheory

/-! ### Section 1: Elementary Convexity & Sign-Separator Helpers -/

/-- If `f` has a strictly increasing derivative `f'` on a convex set `s`, then `f` is
strictly convex on `s`. -/
lemma strictConvexOn_of_hasDerivAt_strictMonoOn {f f' : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hderiv : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hmono : StrictMonoOn f' s) : StrictConvexOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hcase : ∀ {u v : ℝ}, u ∈ s → v ∈ s → u < v →
      ∀ {α β : ℝ}, 0 < α → 0 < β → α + β = 1 →
      f (α * u + β * v) < α * f u + β * f v := by
    intro u v hu hv huv α β hα hβ hαβ
    set z : ℝ := α * u + β * v
    have hα_eq : α = 1 - β := by linarith
    have huz : u < z := by show u < α * u + β * v; rw [hα_eq]; nlinarith
    have hzv : z < v := by show α * u + β * v < v; rw [hα_eq]; nlinarith
    have hsub1 : Icc u z ⊆ s := by
      intro w hw
      have h1 : w ∈ Icc u v := ⟨hw.1, hw.2.trans hzv.le⟩
      exact hs.ordConnected.out hu hv h1
    have hsub2 : Icc z v ⊆ s := by
      intro w hw
      have h1 : w ∈ Icc u v := ⟨huz.le.trans hw.1, hw.2⟩
      exact hs.ordConnected.out hu hv h1
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' huz
      (fun w hw => (hderiv w (hsub1 hw)).continuousAt.continuousWithinAt)
      (fun w hw => hderiv w (hsub1 (Ioo_subset_Icc_self hw)))
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' hzv
      (fun w hw => (hderiv w (hsub2 hw)).continuousAt.continuousWithinAt)
      (fun w hw => hderiv w (hsub2 (Ioo_subset_Icc_self hw)))
    have hc₁_mem : c₁ ∈ s := hsub1 (Ioo_subset_Icc_self hc₁)
    have hc₂_mem : c₂ ∈ s := hsub2 (Ioo_subset_Icc_self hc₂)
    have hfc : f' c₁ < f' c₂ := hmono hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1)
    rw [hslope₁, hslope₂] at hfc
    have hzu_eq : z - u = β * (v - u) := by
      show α * u + β * v - u = β * (v - u); rw [hα_eq]; ring
    have hvz_eq : v - z = α * (v - u) := by
      show v - (α * u + β * v) = α * (v - u); rw [hα_eq]; ring
    have hvu : 0 < v - u := by linarith
    rw [hzu_eq, hvz_eq] at hfc
    have hmul : (f z - f u) * (α * (v - u)) < (f v - f z) * (β * (v - u)) :=
      (div_lt_div_iff₀ (mul_pos hβ hvu) (mul_pos hα hvu)).mp hfc
    have hmul' : (f z - f u) * α < (f v - f z) * β := by nlinarith
    have hsum_eq : (α + β) * f z = f z := by rw [hαβ, one_mul]
    nlinarith
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · simpa [smul_eq_mul] using hcase hx hy hlt ha hb hab
  · have h := hcase hy hx hgt hb ha (by linarith)
    simpa [smul_eq_mul, add_comm] using h

/-- Master sign-separator lemma: if `g` is continuous and strictly convex on `[0, ∞)` with
`g 0 ≤ 0` and `g t > 0` for some `t > 0`, then there exists `c ≥ 0` separating `g ≤ 0` on
`[0, c)` from `g > 0` on `(c, ∞)`. -/
lemma exists_separator_of_strictConvexOn {g : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Ici 0) g) (hcont : ContinuousOn g (Ici 0))
    (hg0 : g 0 ≤ 0) (hpos : ∃ t : ℝ, 0 < t ∧ 0 < g t) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ t : ℝ, 0 ≤ t → t < c → g t ≤ 0) ∧ (∀ t : ℝ, c < t → 0 < g t) := by
  by_cases hall : ∀ t : ℝ, 0 < t → 0 < g t
  · exact ⟨0, le_rfl, fun t ht hlt => by linarith, hall⟩
  · push Not at hall
    obtain ⟨t₀, ht₀_pos, hgt₀⟩ := hall
    obtain ⟨t₁, ht₁_pos, hgt₁⟩ := hpos
    have ht₀_lt_t₁ : t₀ < t₁ := by
      by_contra h
      push Not at h
      by_cases heq : t₁ = t₀
      · subst heq; linarith
      · have hlt : t₁ < t₀ := lt_of_le_of_ne h heq
        set α : ℝ := (t₀ - t₁) / t₀
        set β : ℝ := t₁ / t₀
        have hα : 0 < α := div_pos (by linarith) ht₀_pos
        have hβ : 0 < β := div_pos ht₁_pos ht₀_pos
        have hαβ : α + β = 1 := by simp only [α, β]; field_simp [ht₀_pos.ne']; ring
        have hcomb : α * 0 + β * t₀ = t₁ := by simp only [β]; field_simp [ht₀_pos.ne']; ring
        have hstrict := hconv.2 (le_rfl : (0 : ℝ) ∈ Ici 0) ht₀_pos.le ht₀_pos.ne hα hβ hαβ
        simp only [smul_eq_mul, hcomb] at hstrict
        nlinarith
    have hsub : Icc t₀ t₁ ⊆ Ici 0 := fun w hw => ht₀_pos.le.trans hw.1
    obtain ⟨c, hc_mem, hgc⟩ := intermediate_value_Icc ht₀_lt_t₁.le (hcont.mono hsub)
      ⟨hgt₀, hgt₁.le⟩
    have hc_pos : 0 < c := lt_of_lt_of_le ht₀_pos hc_mem.1
    refine ⟨c, hc_pos.le, ?_, ?_⟩
    · intro t ht0 htc
      by_cases ht_zero : t = 0
      · simpa [ht_zero] using hg0
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
        set α : ℝ := (c - t) / c
        set β : ℝ := t / c
        have hα : 0 < α := div_pos (by linarith) hc_pos
        have hβ : 0 < β := div_pos ht_pos hc_pos
        have hαβ : α + β = 1 := by simp only [α, β]; field_simp [hc_pos.ne']; ring
        have hcomb : α * 0 + β * c = t := by simp only [β]; field_simp [hc_pos.ne']; ring
        have hstrict := hconv.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hc_pos.le hc_pos.ne hα hβ hαβ
        simp only [smul_eq_mul, hcomb] at hstrict
        nlinarith
    · intro t hct
      have ht_pos : 0 < t := hc_pos.trans hct
      set α : ℝ := (t - c) / t
      set β : ℝ := c / t
      have hα : 0 < α := div_pos (by linarith) ht_pos
      have hβ : 0 < β := div_pos hc_pos ht_pos
      have hαβ : α + β = 1 := by simp only [α, β]; field_simp [ht_pos.ne']; ring
      have hcomb : α * 0 + β * t = c := by simp only [β]; field_simp [ht_pos.ne']; ring
      have hstrict := hconv.2 (le_rfl : (0 : ℝ) ∈ Ici 0) ht_pos.le ht_pos.ne hα hβ hαβ
      simp only [smul_eq_mul, hcomb] at hstrict
      nlinarith

/-! ### Section 2: Packing Functionals `packI`, `packJ`, `priceK`, and `psi` -/

/-- The binary packing entropy functional `I(t) = t + (1 - t) log (1 - t)`. -/
noncomputable def packI (t : ℝ) : ℝ := t + (1 - t) * Real.log (1 - t)

/-- The packing-pressure curve `J_u(t) = u * I(t) / t`. -/
noncomputable def packJ (u t : ℝ) : ℝ := u * packI t / t

/-- The edge-price curve `K_u(t) = -u * log (1 - t)`. -/
noncomputable def priceK (u t : ℝ) : ℝ := -u * Real.log (1 - t)

/-- The rescaled entropy ratio `ψ(T) = T log(1/T) / (1 - T)` on `(0, 1)`, extended continuously
by `ψ(0) = 0` and `ψ(1) = 1`. -/
noncomputable def psi (T : ℝ) : ℝ :=
  if T ≤ 0 then 0 else if 1 ≤ T then 1 else T * Real.log (1 / T) / (1 - T)

theorem packI_zero : packI 0 = 0 := by simp [packI]

theorem packI_one : packI 1 = 1 := by simp [packI]

theorem hasDerivAt_packI {t : ℝ} (ht : t < 1) :
    HasDerivAt packI (-Real.log (1 - t)) t := by
  have h1t : 1 - t ≠ 0 := by linarith
  have d1 : HasDerivAt (fun v : ℝ => v) 1 t := hasDerivAt_id t
  have dsub : HasDerivAt (fun v : ℝ => 1 - v) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have dlog : HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((-1) / (1 - t)) t := by
    have h := (Real.hasDerivAt_log h1t).comp t dsub
    change HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((1 - t)⁻¹ * (-1)) t at h
    convert h using 1; ring
  have dprod : HasDerivAt (fun v : ℝ => (1 - v) * Real.log (1 - v))
      ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) t := dsub.fun_mul dlog
  change HasDerivAt (fun v => v + (1 - v) * Real.log (1 - v)) (-Real.log (1 - t)) t
  convert d1.fun_add dprod using 1
  field_simp [h1t]; ring

theorem neg_t_sub_log_one_sub_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < -t - Real.log (1 - t) := by
  have hlt : Real.log (1 - t) < (1 - t) - 1 :=
    Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
  linarith

theorem packI_strictConvexOn : StrictConvexOn ℝ (Ico (0 : ℝ) 1) packI := by
  refine strictConvexOn_of_hasDerivAt_strictMonoOn (convex_Ico 0 1)
    (fun t ht => hasDerivAt_packI ht.2) ?_
  intro a ha b hb hab
  have hlog : Real.log (1 - b) < Real.log (1 - a) :=
    Real.log_lt_log (by linarith [hb.2]) (by linarith)
  linarith

theorem packI_ge_half_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ^ 2 / 2 ≤ packI t := by
  let g : ℝ → ℝ := fun v => packI v - v ^ 2 / 2
  have hg : ∀ v ∈ Ico (0 : ℝ) 1, HasDerivAt g (-Real.log (1 - v) - v) v := by
    intro v hv
    have d1 := hasDerivAt_packI hv.2
    have d2 : HasDerivAt (fun w : ℝ => w ^ 2 / 2) (2 * v ^ (2 - 1) / 2) v :=
      (hasDerivAt_pow 2 v).div_const 2
    convert d1.sub d2 using 1; ring
  have hmono : MonotoneOn g (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun v hv => (hg v hv).continuousAt.continuousWithinAt
    · exact fun v hv => (hg v (interior_subset hv)).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Ico] at hv
      rw [(hg v ⟨hv.1.le, hv.2⟩).deriv]
      linarith [neg_t_sub_log_one_sub_pos hv.1 hv.2]
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have hg0 : g 0 = 0 := by simp [g, packI]
  rw [hg0] at h0; dsimp [g] at h0; linarith

theorem packI_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < packI t := by
  have h := packI_ge_half_sq ht0.le ht1
  have hsq : 0 < t ^ 2 / 2 := by positivity
  linarith

/-- Sharp upper bound `I(t) < t^2` for all `t ∈ (0, 1)`. -/
theorem packI_lt_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : packI t < t ^ 2 := by
  have hid : packI t - t ^ 2 = (1 - t) * (t + Real.log (1 - t)) := by
    unfold packI; ring
  have hneg : t + Real.log (1 - t) < 0 := by
    linarith [neg_t_sub_log_one_sub_pos ht0 ht1]
  have hprod : (1 - t) * (t + Real.log (1 - t)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hneg
  linarith

theorem packI_le_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : packI t ≤ t ^ 2 := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp [packI]
  · exact (packI_lt_sq hpos ht1).le

/-- Exact decomposition identity for `I(t + (1 - t) z)` (used in Theorem 2(2)). -/
theorem packI_convex_comp {t z : ℝ} (ht1 : t < 1) (hz1 : z < 1) :
    packI (t + (1 - t) * z) =
      packI t + (1 - t) * packI z - (1 - t) * z * Real.log (1 - t) := by
  unfold packI
  have h1t : 0 < 1 - t := by linarith
  have h1z : 0 < 1 - z := by linarith
  have hprod : 1 - (t + (1 - t) * z) = (1 - t) * (1 - z) := by ring
  rw [hprod, Real.log_mul h1t.ne' h1z.ne']
  ring

theorem hasDerivAt_packJ {u t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (packJ u) (u * (-t - Real.log (1 - t)) / t ^ 2) t := by
  have htne : t ≠ 0 := ht0.ne'
  have dnum : HasDerivAt (fun v => u * packI v) (u * (-Real.log (1 - t))) t :=
    (hasDerivAt_packI ht1).const_mul u
  have hid : HasDerivAt (fun v : ℝ => v) 1 t := hasDerivAt_id t
  have dquot := dnum.fun_div hid htne
  change HasDerivAt (fun v => u * packI v / v) (u * (-t - Real.log (1 - t)) / t ^ 2) t
  convert dquot using 1
  simp only [packI]; field_simp [htne]; ring

theorem packJ_continuousOn (u : ℝ) : ContinuousOn (packJ u) (Ioo 0 1) :=
  fun _ ht => (hasDerivAt_packJ ht.1 ht.2).continuousAt.continuousWithinAt

theorem packJ_strictMono {u : ℝ} (hu : 0 < u) : StrictMonoOn (packJ u) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (packJ_continuousOn u)
  intro t ht
  rw [interior_Ioo] at ht
  rw [(hasDerivAt_packJ ht.1 ht.2).deriv]
  exact div_pos (mul_pos hu (neg_t_sub_log_one_sub_pos ht.1 ht.2)) (sq_pos_of_pos ht.1)

theorem packJ_pos {u t : ℝ} (hu : 0 < u) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < packJ u t := by
  unfold packJ
  have hI := packI_pos ht0 ht1
  positivity

theorem packJ_lt_priceK {u t : ℝ} (hu : 0 < u) (ht0 : 0 < t) (ht1 : t < 1) :
    packJ u t < priceK u t := by
  unfold packJ priceK packI
  have hdiff : -u * Real.log (1 - t) - u * (t + (1 - t) * Real.log (1 - t)) / t =
      u * (-t - Real.log (1 - t)) / t := by
    field_simp [ht0.ne']; ring
  have hpos : 0 < u * (-t - Real.log (1 - t)) / t := by
    have h := neg_t_sub_log_one_sub_pos ht0 ht1
    positivity
  linarith

/-- Helper positivity `t / (1 - t) + log (1 - t) > 0` for `t ∈ (0, 1)`. -/
lemma div_one_sub_add_log_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < t / (1 - t) + Real.log (1 - t) := by
  let g : ℝ → ℝ := fun v => v / (1 - v) + Real.log (1 - v)
  have hg : ∀ v ∈ Ico (0 : ℝ) 1, HasDerivAt g (v / (1 - v) ^ 2) v := by
    intro v hv
    have h1v : 1 - v ≠ 0 := by linarith [hv.2]
    have dsub : HasDerivAt (fun w : ℝ => 1 - w) (-1) v := by
      simpa using (hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id v)
    have dq : HasDerivAt (fun w : ℝ => w / (1 - w))
        ((1 * (1 - v) - v * (-1)) / (1 - v) ^ 2) v := (hasDerivAt_id v).fun_div dsub h1v
    have dlog : HasDerivAt (fun w : ℝ => Real.log (1 - w)) ((-1) / (1 - v)) v := by
      have h := (Real.hasDerivAt_log h1v).comp v dsub
      change HasDerivAt (fun w : ℝ => Real.log (1 - w)) ((1 - v)⁻¹ * (-1)) v at h
      convert h using 1; ring
    convert dq.fun_add dlog using 1
    field_simp [h1v]; ring
  have hmono : StrictMonoOn g (Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    · exact fun v hv => (hg v hv).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Ico] at hv
      rw [(hg v ⟨hv.1.le, hv.2⟩).deriv]
      exact div_pos hv.1 (sq_pos_of_pos (by linarith [hv.2]))
  have hlt : g 0 < g t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht1⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  linarith

/-- Exact inequality `2 * J_u(t) < K_u(t)` for all `u > 0` and `t ∈ (0, 1)`. -/
theorem two_mul_packJ_lt_priceK {u t : ℝ} (hu : 0 < u) (ht0 : 0 < t) (ht1 : t < 1) :
    2 * packJ u t < priceK u t := by
  let M : ℝ → ℝ := fun v => -2 * v - (2 - v) * Real.log (1 - v)
  have hM : ∀ v ∈ Ico (0 : ℝ) 1, HasDerivAt M (v / (1 - v) + Real.log (1 - v)) v := by
    intro v hv
    have h1v : 1 - v ≠ 0 := by linarith [hv.2]
    have d1 : HasDerivAt (fun w : ℝ => -2 * w) (-2) v := by
      simpa using (hasDerivAt_id v).const_mul (-2 : ℝ)
    have d2 : HasDerivAt (fun w : ℝ => 2 - w) (-1) v := by
      simpa using (hasDerivAt_const v (2 : ℝ)).fun_sub (hasDerivAt_id v)
    have dsub : HasDerivAt (fun w : ℝ => 1 - w) (-1) v := by
      simpa using (hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id v)
    have dlog : HasDerivAt (fun w : ℝ => Real.log (1 - w)) ((-1) / (1 - v)) v := by
      have h := (Real.hasDerivAt_log h1v).comp v dsub
      change HasDerivAt (fun w : ℝ => Real.log (1 - w)) ((1 - v)⁻¹ * (-1)) v at h
      convert h using 1; ring
    have dprod := d2.fun_mul dlog
    convert d1.fun_sub dprod using 1
    field_simp [h1v]; ring
  have hmono : StrictMonoOn M (Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    · exact fun v hv => (hM v hv).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Ico] at hv
      rw [(hM v ⟨hv.1.le, hv.2⟩).deriv]
      exact div_one_sub_add_log_pos hv.1 hv.2
  have hMt : 0 < M t := by
    have h0 : M 0 = 0 := by simp [M]
    linarith [hmono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht1⟩ ht0]
  have hid : priceK u t - 2 * packJ u t = u * M t / t := by
    unfold priceK packJ packI M
    field_simp [ht0.ne']; ring
  have hpos : 0 < u * M t / t := by positivity
  linarith

/-- Strict convexity of `t ↦ packI t / t` on `(0, 1)`. -/
theorem packI_div_strictConvexOn : StrictConvexOn ℝ (Ioo (0 : ℝ) 1) (fun t => packI t / t) := by
  let q' : ℝ → ℝ := fun t => (-t - Real.log (1 - t)) / t ^ 2
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v => packI v / v) (q' t) t := by
    intro t ht
    have h := hasDerivAt_packJ (u := 1) ht.1 ht.2
    have hfun : packJ 1 = fun v => packI v / v := by funext v; simp [packJ]
    rw [hfun] at h
    simpa [q'] using h
  -- Show q' is strictly increasing on (0, 1) via its derivative N(t) / (t^3 (1 - t)) > 0
  let N : ℝ → ℝ := fun t => 2 * t - t ^ 2 + 2 * (1 - t) * Real.log (1 - t)
  have hN_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt N (2 * (-t - Real.log (1 - t))) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have d1 : HasDerivAt (fun v : ℝ => 2 * v - v ^ 2) (2 - 2 * t) t := by
      have da : HasDerivAt (fun v : ℝ => 2 * v) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have db : HasDerivAt (fun v : ℝ => v ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact da.fun_sub db
    have dsub : HasDerivAt (fun v : ℝ => 1 - v) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have d2 : HasDerivAt (fun v : ℝ => 2 * (1 - v)) (-2) t := by
      simpa using dsub.const_mul (2 : ℝ)
    have dlog : HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((-1) / (1 - t)) t := by
      have h := (Real.hasDerivAt_log h1t).comp t dsub
      change HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((1 - t)⁻¹ * (-1)) t at h
      convert h using 1; ring
    convert d1.fun_add (d2.fun_mul dlog) using 1
    field_simp [h1t]; ring
  have hN_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < N t := by
    have hN_mono : StrictMonoOn N (Ico 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      · exact fun v hv => (hN_deriv v hv).continuousAt.continuousWithinAt
      · intro v hv
        rw [interior_Ico] at hv
        rw [(hN_deriv v ⟨hv.1.le, hv.2⟩).deriv]
        linarith [neg_t_sub_log_one_sub_pos hv.1 hv.2]
    intro t ht
    have h0 : N 0 = 0 := by simp [N]
    linarith [hN_mono ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2⟩ ht.1]
  have hq'_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt q' (N t / (t ^ 3 * (1 - t))) t := by
    intro t ht
    have htne : t ≠ 0 := ht.1.ne'
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have dsub : HasDerivAt (fun v : ℝ => 1 - v) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have dlog : HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((-1) / (1 - t)) t := by
      have h := (Real.hasDerivAt_log h1t).comp t dsub
      change HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((1 - t)⁻¹ * (-1)) t at h
      convert h using 1; ring
    have dnum : HasDerivAt (fun v : ℝ => -v - Real.log (1 - v)) (-1 - (-1) / (1 - t)) t :=
      (hasDerivAt_id t).neg.fun_sub dlog
    have dden : HasDerivAt (fun v : ℝ => v ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert dnum.fun_div dden (pow_ne_zero 2 htne) using 1
    simp only [N]; field_simp [htne, h1t]; ring
  have hq'_mono : StrictMonoOn q' (Ioo 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    · exact fun v hv => (hq'_deriv v hv).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Ioo] at hv
      rw [(hq'_deriv v hv).deriv]
      exact div_pos (hN_pos v hv) (mul_pos (pow_pos hv.1 3) (by linarith [hv.2]))
  exact strictConvexOn_of_hasDerivAt_strictMonoOn (convex_Ioo 0 1) hderiv hq'_mono

theorem tendsto_packJ_zero {u : ℝ} (hu : 0 < u) :
    Tendsto (packJ u) (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto (fun t : ℝ => -u * Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => -u * Real.log (1 - t)) 0 := by
      have h1 : ContinuousAt (fun t : ℝ => 1 - t) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      have h2 : ContinuousAt Real.log (1 - (0 : ℝ)) := Real.continuousAt_log (by norm_num)
      exact continuousAt_const.mul (h2.comp h1)
    have ht : Tendsto (fun t : ℝ => -u * Real.log (1 - t)) (𝓝[>] 0) (𝓝 (-u * Real.log (1 - 0))) :=
      hcont.continuousWithinAt
    simpa using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact (packJ_pos hu ht.1 ht.2).le
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact (packJ_lt_priceK hu ht.1 ht.2).le

theorem tendsto_packJ_one (u : ℝ) : Tendsto (packJ u) (𝓝[<] 1) (𝓝 u) := by
  have hcont_I : ContinuousAt packI 1 := by
    have h1 : Continuous (fun t : ℝ => t) := continuous_id
    have h2 : Continuous (fun t : ℝ => (1 - t) * Real.log (1 - t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact (h1.add h2).continuousAt
  have hI : Tendsto packI (𝓝[<] 1) (𝓝 1) := by
    simpa [packI_one] using hcont_I.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have hdiv : Tendsto (fun t : ℝ => u * packI t / t) (𝓝[<] 1) (𝓝 (u * 1 / 1)) :=
    (hI.const_mul u).div (tendsto_id.mono_left nhdsWithin_le_nhds) (by norm_num)
  have hu1 : u * 1 / 1 = u := by ring
  rw [hu1] at hdiv
  exact hdiv

theorem existsUnique_packingRoot {u x : ℝ} (hu : 0 < u) (hx0 : 0 < x) (hxu : x < u) :
    ∃! t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧ packJ u t = x := by
  have hev0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), packJ u t < x :=
    (tendsto_packJ_zero hu).eventually (gt_mem_nhds hx0)
  have hev1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), x < packJ u t :=
    (tendsto_packJ_one u).eventually (lt_mem_nhds hxu)
  obtain ⟨a, ha_lt, ha_mem⟩ := (hev0.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
  obtain ⟨b, hb_gt, hb_mem⟩ := (hev1.and (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))).exists
  have hab : a < b := by
    by_contra h
    push Not at h
    have hle := (packJ_strictMono hu).monotoneOn hb_mem ha_mem h
    linarith
  have hsub : Icc a b ⊆ Ioo 0 1 := fun v hv =>
    ⟨lt_of_lt_of_le ha_mem.1 hv.1, lt_of_le_of_lt hv.2 hb_mem.2⟩
  obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc hab.le ((packJ_continuousOn u).mono hsub)
    ⟨ha_lt.le, hb_gt.le⟩
  refine ⟨t, ⟨hsub ht_Icc, ht_eq⟩, ?_⟩
  intro s ⟨hs_mem, hs_eq⟩
  exact (packJ_strictMono hu).injOn hs_mem (hsub ht_Icc) (hs_eq.trans ht_eq.symm)

/-- The unique packing root `t_p(u, x) ∈ (0, 1)` solving `J_u(t_p) = x` for `0 < x < u`. -/
noncomputable def packingRoot (u x : ℝ) : ℝ :=
  if h : 0 < u ∧ 0 < x ∧ x < u then
    (existsUnique_packingRoot h.1 h.2.1 h.2.2).exists.choose
  else 0

theorem packingRoot_spec {u x : ℝ} (hu : 0 < u) (hx0 : 0 < x) (hxu : x < u) :
    packingRoot u x ∈ Ioo (0 : ℝ) 1 ∧ packJ u (packingRoot u x) = x := by
  have h : 0 < u ∧ 0 < x ∧ x < u := ⟨hu, hx0, hxu⟩
  simp only [packingRoot, h]
  exact (existsUnique_packingRoot hu hx0 hxu).exists.choose_spec

theorem packingRoot_mem_Ioo {u x : ℝ} (hu : 0 < u) (hx0 : 0 < x) (hxu : x < u) :
    packingRoot u x ∈ Ioo (0 : ℝ) 1 := (packingRoot_spec hu hx0 hxu).1

theorem packJ_packingRoot {u x : ℝ} (hu : 0 < u) (hx0 : 0 < x) (hxu : x < u) :
    packJ u (packingRoot u x) = x := (packingRoot_spec hu hx0 hxu).2

theorem packingRoot_eq_of_packJ {u x t : ℝ} (hu : 0 < u) (hx0 : 0 < x) (hxu : x < u)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hJ : packJ u t = x) : packingRoot u x = t :=
  (existsUnique_packingRoot hu hx0 hxu).unique (packingRoot_spec hu hx0 hxu) ⟨ht, hJ⟩

theorem packingRoot_strictMono {u x₁ x₂ : ℝ} (hu : 0 < u)
    (hx₁ : x₁ ∈ Ioo 0 u) (hx₂ : x₂ ∈ Ioo 0 u) (hlt : x₁ < x₂) :
    packingRoot u x₁ < packingRoot u x₂ := by
  by_contra h
  push Not at h
  have h1 := packingRoot_spec hu hx₁.1 hx₁.2
  have h2 := packingRoot_spec hu hx₂.1 hx₂.2
  have hle := (packJ_strictMono hu).monotoneOn h2.1 h1.1 h
  linarith [h1.2, h2.2]

/-! #### Exact identities and shape properties of `psi` -/

theorem psi_eq_of_mem_Ioo {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) :
    psi T = T * Real.log (1 / T) / (1 - T) := by
  unfold psi
  simp [not_le.mpr hT0, not_le.mpr hT1]

theorem psi_eq_one_sub_packI_div {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) :
    psi T = 1 - packI (1 - T) / (1 - T) := by
  rw [psi_eq_of_mem_Ioo hT0 hT1]
  unfold packI
  have h1T : 1 - T ≠ 0 := by linarith
  have hsub : 1 - (1 - T) = T := by ring
  rw [hsub, Real.log_div one_ne_zero hT0.ne', Real.log_one, zero_sub]
  field_simp [h1T]; ring

theorem packJ_one_sub_eq {u T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) :
    packJ u (1 - T) = u * (1 - psi T) := by
  rw [psi_eq_one_sub_packI_div hT0 hT1]
  unfold packJ; ring

theorem psi_mem_Ioo {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) :
    psi T ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rw [psi_eq_of_mem_Ioo hT0 hT1]
    have hlog : 0 < Real.log (1 / T) := Real.log_pos ((one_lt_div hT0).mpr hT1)
    exact div_pos (mul_pos hT0 hlog) (by linarith)
  · rw [psi_eq_one_sub_packI_div hT0 hT1]
    have hI : 0 < packI (1 - T) := packI_pos (by linarith) (by linarith)
    have hdiv : 0 < packI (1 - T) / (1 - T) := div_pos hI (by linarith)
    linarith

theorem psi_continuousOn : ContinuousOn psi (Ioo 0 1) := by
  have hcont : ContinuousOn (fun T : ℝ => 1 - packI (1 - T) / (1 - T)) (Ioo 0 1) := by
    have hJ : ContinuousOn (packJ 1) (Ioo 0 1) := packJ_continuousOn 1
    have hcomp : ContinuousOn (fun T : ℝ => packJ 1 (1 - T)) (Ioo 0 1) :=
      hJ.comp (continuous_const.sub continuous_id).continuousOn
        (fun T hT => ⟨by linarith [hT.2], by linarith [hT.1]⟩)
    have hsub : ContinuousOn (fun T : ℝ => (1 : ℝ) - packJ 1 (1 - T)) (Ioo 0 1) :=
      continuousOn_const.sub hcomp
    have hfun : (fun T : ℝ => (1 : ℝ) - packJ 1 (1 - T)) =
        fun T : ℝ => 1 - packI (1 - T) / (1 - T) := by
      funext T; simp [packJ]
    rwa [hfun] at hsub
  refine hcont.congr (fun T hT => psi_eq_one_sub_packI_div hT.1 hT.2)

theorem psi_strictMonoOn : StrictMonoOn psi (Ioo 0 1) := by
  intro a ha b hb hab
  rw [psi_eq_one_sub_packI_div ha.1 ha.2, psi_eq_one_sub_packI_div hb.1 hb.2]
  have hJ := packJ_strictMono (u := 1) zero_lt_one
    (⟨by linarith [hb.2], by linarith [hb.1]⟩ : 1 - b ∈ Ioo 0 1)
    (⟨by linarith [ha.2], by linarith [ha.1]⟩ : 1 - a ∈ Ioo 0 1)
    (by linarith)
  simp only [packJ, one_mul] at hJ
  linarith

theorem psi_strictConcaveOn : StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) psi := by
  refine ⟨convex_Ioo 0 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hxy' : 1 - x ≠ 1 - y := by intro h; exact hxy (by linarith)
  have hcomb_mem : a * x + b * y ∈ Ioo (0 : ℝ) 1 :=
    ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have h1comb : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by nlinarith
  have hconv := packI_div_strictConvexOn.2 hx' hy' hxy' ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  rw [psi_eq_one_sub_packI_div hx.1 hx.2, psi_eq_one_sub_packI_div hy.1 hy.2,
      psi_eq_one_sub_packI_div hcomb_mem.1 hcomb_mem.2, h1comb]
  nlinarith

/-! ### Section 3: Capped Discrete Gaussian Family `P_{u, z}` on `ℕ` -/

lemma pow_mul_exp_quadratic_le_nat {u M z : ℝ} (hu : 0 < u) (hz : |z| ≤ M) (k j : ℕ) :
    (j : ℝ) ^ k * Real.exp (z * j - (j : ℝ) ^ 2 / u) ≤
      (k.factorial : ℝ) * Real.exp (u * (M + 2) ^ 2 / 4) * Real.exp (-(j : ℝ)) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow : (j : ℝ) ^ k ≤ (k.factorial : ℝ) * Real.exp (j : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (j : ℝ) hj k
    exact (div_le_iff₀ hfac_pos).mp h |>.trans_eq (mul_comm _ _)
  have hz_le : z * (j : ℝ) ≤ M * (j : ℝ) :=
    mul_le_mul_of_nonneg_right ((le_abs_self z).trans hz) hj
  have hcomp : (M + 2) * (j : ℝ) - (j : ℝ) ^ 2 / u ≤ u * (M + 2) ^ 2 / 4 := by
    have hsq : 0 ≤ ((j : ℝ) - u * (M + 2) / 2) ^ 2 / u := by positivity
    have hid : u * (M + 2) ^ 2 / 4 - ((M + 2) * (j : ℝ) - (j : ℝ) ^ 2 / u) =
        ((j : ℝ) - u * (M + 2) / 2) ^ 2 / u := by
      field_simp [hu.ne']; ring
    linarith
  calc
    (j : ℝ) ^ k * Real.exp (z * j - (j : ℝ) ^ 2 / u)
        ≤ (k.factorial : ℝ) * Real.exp (j : ℝ) * Real.exp (z * j - (j : ℝ) ^ 2 / u) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * Real.exp ((j : ℝ) + (z * j - (j : ℝ) ^ 2 / u)) := by
          rw [mul_assoc, ← Real.exp_add]
    _ ≤ (k.factorial : ℝ) * Real.exp (u * (M + 2) ^ 2 / 4 + (-(j : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hfac_pos.le
          exact Real.exp_le_exp.mpr (by linarith)
    _ = (k.factorial : ℝ) * Real.exp (u * (M + 2) ^ 2 / 4) * Real.exp (-(j : ℝ)) := by
          rw [Real.exp_add, mul_assoc]

lemma summable_exp_neg_nat : Summable (fun j : ℕ => Real.exp (-(j : ℝ))) := by
  have h : (fun j : ℕ => Real.exp (-(j : ℝ))) = fun j : ℕ => (Real.exp (-1)) ^ j := by
    funext j; rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [h]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))

/-- Unnormalized discrete Gaussian weight `w_{u, z}(j) = exp (z j - j^2 / u)` on `ℕ`. -/
noncomputable def dgWeight (u z : ℝ) (j : ℕ) : ℝ :=
  Real.exp (z * j - (j : ℝ) ^ 2 / u)

/-- Partition function `Z_u(z) = ∑_{j ≥ 0} exp (z j - j^2 / u)`. -/
noncomputable def dgZ (u z : ℝ) : ℝ := ∑' j : ℕ, dgWeight u z j

/-- First unnormalized moment `M₁(u, z) = ∑_{j ≥ 0} j exp (z j - j^2 / u)`. -/
noncomputable def dgM1 (u z : ℝ) : ℝ := ∑' j : ℕ, (j : ℝ) * dgWeight u z j

/-- Second unnormalized moment `M₂(u, z) = ∑_{j ≥ 0} j^2 exp (z j - j^2 / u)`. -/
noncomputable def dgM2 (u z : ℝ) : ℝ := ∑' j : ℕ, (j : ℝ) ^ 2 * dgWeight u z j

/-- Capped discrete Gaussian probability mass `P_{u, z}(j)`. -/
noncomputable def dgProb (u z : ℝ) (j : ℕ) : ℝ := dgWeight u z j / dgZ u z

/-- Mean `m(u, z) = M₁(u, z) / Z_u(z)` of the capped discrete Gaussian. -/
noncomputable def dgMean (u z : ℝ) : ℝ := dgM1 u z / dgZ u z

/-- Variance of the capped discrete Gaussian. -/
noncomputable def dgVar (u z : ℝ) : ℝ := dgM2 u z / dgZ u z - (dgMean u z) ^ 2

theorem dgWeight_pos (u z : ℝ) (j : ℕ) : 0 < dgWeight u z j := Real.exp_pos _

theorem dgWeight_zero (u z : ℝ) : dgWeight u z 0 = 1 := by simp [dgWeight]

theorem summable_pow_mul_dgWeight {u : ℝ} (hu : 0 < u) (z : ℝ) (k : ℕ) :
    Summable (fun j : ℕ => (j : ℝ) ^ k * dgWeight u z j) := by
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (dgWeight_pos u z j).le)
    (fun j => pow_mul_exp_quadratic_le_nat hu le_rfl k j) ?_
  exact summable_exp_neg_nat.mul_left _

theorem summable_dgWeight {u : ℝ} (hu : 0 < u) (z : ℝ) : Summable (dgWeight u z) := by
  simpa using summable_pow_mul_dgWeight hu z 0

theorem summable_mul_dgWeight {u : ℝ} (hu : 0 < u) (z : ℝ) :
    Summable (fun j : ℕ => (j : ℝ) * dgWeight u z j) := by
  simpa using summable_pow_mul_dgWeight hu z 1

theorem summable_sq_mul_dgWeight {u : ℝ} (hu : 0 < u) (z : ℝ) :
    Summable (fun j : ℕ => (j : ℝ) ^ 2 * dgWeight u z j) :=
  summable_pow_mul_dgWeight hu z 2

theorem dgZ_ge_one {u : ℝ} (hu : 0 < u) (z : ℝ) : 1 ≤ dgZ u z := by
  have h := (summable_dgWeight hu z).le_tsum (0 : ℕ) (fun j _ => (dgWeight_pos u z j).le)
  simpa [dgZ, dgWeight_zero] using h

theorem dgZ_gt_one {u : ℝ} (hu : 0 < u) (z : ℝ) : 1 < dgZ u z := by
  have hpair := (summable_dgWeight hu z).sum_le_tsum ({0, 1} : Finset ℕ)
    (fun j _ => (dgWeight_pos u z j).le)
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), dgWeight_zero] at hpair
  have hw1 := dgWeight_pos u z 1
  change 1 < ∑' j : ℕ, dgWeight u z j
  linarith

theorem dgZ_pos {u : ℝ} (hu : 0 < u) (z : ℝ) : 0 < dgZ u z :=
  lt_of_lt_of_le zero_lt_one (dgZ_ge_one hu z)

theorem dgProb_pos {u : ℝ} (hu : 0 < u) (z : ℝ) (j : ℕ) : 0 < dgProb u z j :=
  div_pos (dgWeight_pos u z j) (dgZ_pos hu z)

theorem summable_dgProb {u : ℝ} (hu : 0 < u) (z : ℝ) : Summable (dgProb u z) :=
  (summable_dgWeight hu z).div_const _

theorem summable_mul_dgProb {u : ℝ} (hu : 0 < u) (z : ℝ) :
    Summable (fun j : ℕ => (j : ℝ) * dgProb u z j) := by
  have h : (fun j : ℕ => (j : ℝ) * dgProb u z j) =
      fun j : ℕ => ((j : ℝ) * dgWeight u z j) / dgZ u z := by
    funext j; unfold dgProb; ring
  rw [h]; exact (summable_mul_dgWeight hu z).div_const _

theorem tsum_dgProb {u : ℝ} (hu : 0 < u) (z : ℝ) : ∑' j : ℕ, dgProb u z j = 1 := by
  unfold dgProb; rw [tsum_div_const]; exact div_self (dgZ_pos hu z).ne'

theorem tsum_mul_dgProb (u z : ℝ) :
    ∑' j : ℕ, (j : ℝ) * dgProb u z j = dgMean u z := by
  have h : (fun j : ℕ => (j : ℝ) * dgProb u z j) =
      fun j : ℕ => ((j : ℝ) * dgWeight u z j) / dgZ u z := by
    funext j; unfold dgProb; ring
  rw [h, tsum_div_const]; rfl

theorem dgMean_pos {u : ℝ} (hu : 0 < u) (z : ℝ) : 0 < dgMean u z := by
  unfold dgMean
  apply div_pos _ (dgZ_pos hu z)
  have hle := (summable_mul_dgWeight hu z).le_tsum (1 : ℕ)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (dgWeight_pos u z j).le)
  have h1 : 0 < ((1 : ℕ) : ℝ) * dgWeight u z 1 := by simp [dgWeight_pos]
  change 0 < ∑' j : ℕ, (j : ℝ) * dgWeight u z j
  linarith

theorem dgVar_eq_tsum {u : ℝ} (hu : 0 < u) (z : ℝ) :
    dgVar u z = (∑' j : ℕ, ((j : ℝ) - dgMean u z) ^ 2 * dgWeight u z j) / dgZ u z := by
  set μ := dgMean u z
  have h0 := summable_dgWeight hu z
  have h1 := summable_mul_dgWeight hu z
  have h2 := summable_sq_mul_dgWeight hu z
  have hexp : (fun j : ℕ => ((j : ℝ) - μ) ^ 2 * dgWeight u z j) =
      fun j : ℕ => ((j : ℝ) ^ 2 * dgWeight u z j - 2 * μ * ((j : ℝ) * dgWeight u z j)) +
        μ ^ 2 * dgWeight u z j := by
    funext j; ring
  rw [hexp, Summable.tsum_add (h2.sub (h1.mul_left _)) (h0.mul_left _),
      Summable.tsum_sub h2 (h1.mul_left _), tsum_mul_left, tsum_mul_left]
  change dgM2 u z / dgZ u z - μ ^ 2 = (dgM2 u z - 2 * μ * dgM1 u z + μ ^ 2 * dgZ u z) / dgZ u z
  have hZ : dgZ u z ≠ 0 := (dgZ_pos hu z).ne'
  have hμ : dgM1 u z = μ * dgZ u z := by
    change dgM1 u z = (dgM1 u z / dgZ u z) * dgZ u z; field_simp [hZ]
  rw [hμ]; field_simp [hZ]; ring

theorem dgVar_pos {u : ℝ} (hu : 0 < u) (z : ℝ) : 0 < dgVar u z := by
  rw [dgVar_eq_tsum hu z]
  apply div_pos _ (dgZ_pos hu z)
  set μ := dgMean u z
  have hsum : Summable (fun j : ℕ => ((j : ℝ) - μ) ^ 2 * dgWeight u z j) := by
    have hexp : (fun j : ℕ => ((j : ℝ) - μ) ^ 2 * dgWeight u z j) =
        fun j : ℕ => ((j : ℝ) ^ 2 * dgWeight u z j - 2 * μ * ((j : ℝ) * dgWeight u z j)) +
          μ ^ 2 * dgWeight u z j := by
      funext j; ring
    rw [hexp]
    exact ((summable_sq_mul_dgWeight hu z).sub ((summable_mul_dgWeight hu z).mul_left _)).add
      ((summable_dgWeight hu z).mul_left _)
  have hle := hsum.sum_le_tsum ({0, 1} : Finset ℕ)
    (fun j _ => mul_nonneg (sq_nonneg _) (dgWeight_pos u z j).le)
  have hpair : 0 < ∑ j ∈ ({0, 1} : Finset ℕ), ((j : ℝ) - μ) ^ 2 * dgWeight u z j := by
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    have hw0 := dgWeight_pos u z 0
    have hw1 := dgWeight_pos u z 1
    have hmin : 0 < min (dgWeight u z 0) (dgWeight u z 1) := lt_min hw0 hw1
    have hsq : (1 : ℝ) / 2 ≤ ((0 : ℝ) - μ) ^ 2 + ((1 : ℝ) - μ) ^ 2 := by
      nlinarith [sq_nonneg (μ - 1 / 2)]
    have hbound : min (dgWeight u z 0) (dgWeight u z 1) * (((0 : ℝ) - μ) ^ 2 + ((1 : ℝ) - μ) ^ 2) ≤
        ((0 : ℝ) - μ) ^ 2 * dgWeight u z 0 + ((1 : ℝ) - μ) ^ 2 * dgWeight u z 1 := by
      have hm0 := min_le_left (dgWeight u z 0) (dgWeight u z 1)
      have hm1 := min_le_right (dgWeight u z 0) (dgWeight u z 1)
      nlinarith [sq_nonneg ((0 : ℝ) - μ), sq_nonneg ((1 : ℝ) - μ)]
    have hpos : 0 < ((0 : ℝ) - μ) ^ 2 * dgWeight u z 0 + ((1 : ℝ) - μ) ^ 2 * dgWeight u z 1 := by
      nlinarith
    simpa using hpos
  linarith

theorem hasDerivAt_dgMoment {u : ℝ} (hu : 0 < u) (k : ℕ) (z : ℝ) :
    HasDerivAt (fun w => ∑' j : ℕ, (j : ℝ) ^ k * dgWeight u w j)
      (∑' j : ℕ, (j : ℝ) ^ (k + 1) * dgWeight u z j) z := by
  let M : ℝ := |z| + 1
  let maj : ℕ → ℝ := fun j =>
    ((k + 1).factorial : ℝ) * Real.exp (u * (M + 2) ^ 2 / 4) * Real.exp (-(j : ℝ))
  have hmaj : Summable maj := summable_exp_neg_nat.mul_left _
  have hg : ∀ j : ℕ, ∀ y ∈ Ioo (z - 1) (z + 1),
      HasDerivAt (fun w => (j : ℝ) ^ k * dgWeight u w j)
        ((j : ℝ) ^ (k + 1) * dgWeight u y j) y := by
    intro j y _
    have hlin : HasDerivAt (fun w : ℝ => w * (j : ℝ) - (j : ℝ) ^ 2 / u) (j : ℝ) y := by
      have h1 : HasDerivAt (fun w : ℝ => w * (j : ℝ)) (1 * (j : ℝ)) y :=
        (hasDerivAt_id y).mul_const (j : ℝ)
      simpa using h1.fun_sub (hasDerivAt_const y ((j : ℝ) ^ 2 / u))
    have hexp : HasDerivAt (fun w => dgWeight u w j) ((j : ℝ) * dgWeight u y j) y := by
      have h := (Real.hasDerivAt_exp (y * j - (j : ℝ) ^ 2 / u)).comp y hlin
      change HasDerivAt (fun w => dgWeight u w j) (dgWeight u y j * (j : ℝ)) y at h
      simpa [mul_comm] using h
    convert hexp.const_mul ((j : ℝ) ^ k) using 1
    rw [pow_succ]; ring
  have hg' : ∀ j : ℕ, ∀ y ∈ Ioo (z - 1) (z + 1),
      ‖(j : ℝ) ^ (k + 1) * dgWeight u y j‖ ≤ maj j := by
    intro j y hy
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (dgWeight_pos u y j).le)]
    have hyM : |y| ≤ M := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2, le_abs_self z, neg_le_abs z]
    exact pow_mul_exp_quadratic_le_nat hu hyM (k + 1) j
  exact hasDerivAt_tsum_of_isPreconnected hmaj isOpen_Ioo isPreconnected_Ioo hg hg'
    ⟨by linarith, by linarith⟩ (summable_pow_mul_dgWeight hu z k) ⟨by linarith, by linarith⟩

theorem hasDerivAt_dgZ {u : ℝ} (hu : 0 < u) (z : ℝ) :
    HasDerivAt (dgZ u) (dgM1 u z) z := by
  have h := hasDerivAt_dgMoment hu 0 z
  unfold dgZ dgM1
  simpa only [pow_zero, one_mul, zero_add, pow_one] using h

theorem hasDerivAt_dgM1 {u : ℝ} (hu : 0 < u) (z : ℝ) :
    HasDerivAt (dgM1 u) (dgM2 u z) z := by
  have h := hasDerivAt_dgMoment hu 1 z
  unfold dgM1 dgM2
  simpa only [pow_one] using h

theorem hasDerivAt_dgMean {u : ℝ} (hu : 0 < u) (z : ℝ) :
    HasDerivAt (dgMean u) (dgVar u z) z := by
  have hZ := hasDerivAt_dgZ hu z
  have hM1 := hasDerivAt_dgM1 hu z
  have hZne : dgZ u z ≠ 0 := (dgZ_pos hu z).ne'
  have hq := hM1.fun_div hZ hZne
  change HasDerivAt (fun w => dgM1 u w / dgZ u w) (dgVar u z) z
  convert hq using 1
  unfold dgVar dgMean; field_simp [hZne]

theorem dgMean_strictMono_z {u : ℝ} (hu : 0 < u) : StrictMono (dgMean u) :=
  strictMono_of_deriv_pos fun z => by rw [(hasDerivAt_dgMean hu z).deriv]; exact dgVar_pos hu z

theorem dgZ_strictMono_z {u : ℝ} (hu : 0 < u) : StrictMono (dgZ u) :=
  strictMono_of_deriv_pos fun z => by
    rw [(hasDerivAt_dgZ hu z).deriv]
    have hle := (summable_mul_dgWeight hu z).le_tsum (1 : ℕ)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (dgWeight_pos u z j).le)
    have h1 : 0 < ((1 : ℕ) : ℝ) * dgWeight u z 1 := by simp [dgWeight_pos]
    change 0 < ∑' j : ℕ, (j : ℝ) * dgWeight u z j
    linarith

theorem dgZ_continuous_z {u : ℝ} (hu : 0 < u) : Continuous (dgZ u) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_dgZ hu z).continuousAt

theorem dgMean_continuous_z {u : ℝ} (hu : 0 < u) : Continuous (dgMean u) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_dgMean hu z).continuousAt

theorem existsUnique_dgTilt {u m : ℝ} (hu : 0 < u) (hm : 0 < m) :
    ∃! z : ℝ, dgMean u z = m := by
  have h_lo : ∃ z_lo : ℝ, dgMean u z_lo < m := by
    have hC_sum : Summable (fun j : ℕ => (j : ℝ) * Real.exp (-(j : ℝ))) := by
      have hdom : Summable (fun j : ℕ => Real.exp (1 / 2 * (-(j : ℝ)))) := by
        have hrew : (fun j : ℕ => Real.exp (1 / 2 * (-(j : ℝ)))) =
            fun j : ℕ => (Real.exp (-1 / 2)) ^ j := by
          funext j; rw [← Real.exp_natCast_mul]; congr 1; ring
        rw [hrew]
        exact summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by norm_num))
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (hdom.mul_left 2)
      have h1 : (j : ℝ) / 2 ≤ Real.exp ((j : ℝ) / 2) := by
        linarith [Real.add_one_le_exp ((j : ℝ) / 2)]
      have h2 : (j : ℝ) * Real.exp (-(j : ℝ)) ≤
          2 * Real.exp ((j : ℝ) / 2) * Real.exp (-(j : ℝ)) := by
        nlinarith [Real.exp_pos (-(j : ℝ))]
      have h3 : Real.exp ((j : ℝ) / 2) * Real.exp (-(j : ℝ)) =
          Real.exp (1 / 2 * (-(j : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    set C : ℝ := ∑' j : ℕ, (j : ℝ) * Real.exp (-2 * (j : ℝ))
    have hsum2 : Summable (fun j : ℕ => (j : ℝ) * Real.exp (-2 * (j : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hC_sum
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg j)
      exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hbound : ∀ z : ℝ, z ≤ -2 → dgMean u z ≤ Real.exp (z + 2) * C := by
      intro z hz
      have hM1 : dgM1 u z ≤ Real.exp (z + 2) * C := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun j => ?_) (summable_mul_dgWeight hu z) (hsum2.mul_left _)
        cases j with
        | zero => simp [dgWeight]
        | succ n =>
          have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
          have hexp : z * (n + 1 : ℕ) - ((n + 1 : ℕ) : ℝ) ^ 2 / u ≤
              (z + 2) + (-2 * ((n + 1 : ℕ) : ℝ)) := by
            have hsq : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 / u := by positivity
            nlinarith
          calc
            ((n + 1 : ℕ) : ℝ) * dgWeight u z (n + 1)
                ≤ ((n + 1 : ℕ) : ℝ) * Real.exp ((z + 2) + (-2 * ((n + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Nat.cast_nonneg _)
            _ = Real.exp (z + 2) * (((n + 1 : ℕ) : ℝ) * Real.exp (-2 * ((n + 1 : ℕ) : ℝ))) := by
                  rw [Real.exp_add]; ring
      have hM1_nn : 0 ≤ dgM1 u z :=
        tsum_nonneg (fun j => mul_nonneg (Nat.cast_nonneg _) (dgWeight_pos u z j).le)
      exact (div_le_self hM1_nn (dgZ_ge_one hu z)).trans hM1
    have hC_nn : 0 ≤ C := tsum_nonneg (fun j => by positivity)
    let z_lo : ℝ := min (-2) (Real.log (m / (C + 1)) - 3)
    refine ⟨z_lo, ?_⟩
    have hle := hbound z_lo (min_le_left _ _)
    have hlt1 : Real.exp (z_lo + 2) < m / (C + 1) := by
      have h1 : z_lo + 2 < Real.log (m / (C + 1)) := by
        linarith [min_le_right (-2 : ℝ) (Real.log (m / (C + 1)) - 3)]
      calc
        Real.exp (z_lo + 2) < Real.exp (Real.log (m / (C + 1))) := Real.exp_lt_exp.mpr h1
        _ = m / (C + 1) := Real.exp_log (by positivity)
    have h2 : (m / (C + 1)) * C < m := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    have h3 : Real.exp (z_lo + 2) * C ≤ (m / (C + 1)) * C :=
      mul_le_mul_of_nonneg_right hlt1.le hC_nn
    linarith
  have h_hi : ∃ z_hi : ℝ, m < dgMean u z_hi := by
    let N : ℕ := Nat.ceil (2 * m) + 1
    have hN_gt : 2 * m < (N : ℝ) := by
      have := Nat.le_ceil (2 * m); push_cast [N]; linarith
    have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    let z_hi : ℝ := max 1 ((4 * (N : ℝ) ^ 2 / u + Real.log (2 * (N : ℝ))) / (N : ℝ) + 1)
    refine ⟨z_hi, ?_⟩
    have hz_ge : (4 * (N : ℝ) ^ 2 / u + Real.log (2 * (N : ℝ))) / (N : ℝ) + 1 ≤ z_hi :=
      le_max_right _ _
    have hlow : ∀ j ∈ Finset.range N,
        dgWeight u z_hi j ≤ dgWeight u z_hi (2 * N) / (2 * (N : ℝ)) := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have hj_le : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hjN.le
      rw [le_div_iff₀ h2N_pos]
      have hlog : 2 * (N : ℝ) = Real.exp (Real.log (2 * (N : ℝ))) := (Real.exp_log h2N_pos).symm
      rw [dgWeight, dgWeight, hlog, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hz_mul : 4 * (N : ℝ) ^ 2 / u + Real.log (2 * (N : ℝ)) + (N : ℝ) ≤ z_hi * (N : ℝ) := by
        have h1 := (div_le_iff₀ hN_rpos).mp (by linarith :
          (4 * (N : ℝ) ^ 2 / u + Real.log (2 * (N : ℝ))) / (N : ℝ) ≤ z_hi - 1)
        linarith
      have h2Nj : (N : ℝ) ≤ (↑(2 * N) : ℝ) - (j : ℝ) := by push_cast; linarith
      have hz_pos : 0 < z_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hmul := mul_le_mul_of_nonneg_left h2Nj hz_pos.le
      have hsq : ((↑(2 * N) : ℝ) ^ 2 - (j : ℝ) ^ 2) / u ≤ 4 * (N : ℝ) ^ 2 / u := by
        apply div_le_div_of_nonneg_right _ hu.le
        push_cast; nlinarith [sq_nonneg (j : ℝ)]
      have hsub_div : ((↑(2 * N) : ℝ) ^ 2 - (j : ℝ) ^ 2) / u =
          (↑(2 * N) : ℝ) ^ 2 / u - (j : ℝ) ^ 2 / u := sub_div _ _ _
      linarith
    have hsum_low : ∑ j ∈ Finset.range N, dgWeight u z_hi j ≤ dgWeight u z_hi (2 * N) / 2 := by
      calc
        ∑ j ∈ Finset.range N, dgWeight u z_hi j
            ≤ ∑ _j ∈ Finset.range N, dgWeight u z_hi (2 * N) / (2 * (N : ℝ)) :=
              Finset.sum_le_sum hlow
        _ = (N : ℝ) * (dgWeight u z_hi (2 * N) / (2 * (N : ℝ))) := by simp
        _ = dgWeight u z_hi (2 * N) / 2 := by field_simp [hN_rpos.ne']
    have hsplit_Z := (summable_dgWeight hu z_hi).sum_add_tsum_nat_add N
    have htail_ge : dgWeight u z_hi (2 * N) ≤ ∑' k : ℕ, dgWeight u z_hi (k + N) := by
      have hsum_shift := (summable_dgWeight hu z_hi).comp_injective (add_left_injective N)
      have hle := hsum_shift.le_tsum N (fun k _ => (dgWeight_pos u z_hi (k + N)).le)
      dsimp only [Function.comp_def] at hle
      have heq : N + N = 2 * N := by omega
      rwa [heq] at hle
    have htail_gt : dgZ u z_hi / 2 < ∑' k : ℕ, dgWeight u z_hi (k + N) := by
      change (∑' j : ℕ, dgWeight u z_hi j) / 2 < ∑' k : ℕ, dgWeight u z_hi (k + N)
      rw [← hsplit_Z]
      linarith [dgWeight_pos u z_hi (2 * N)]
    have hsplit_M1 := (summable_mul_dgWeight hu z_hi).sum_add_tsum_nat_add N
    have hM1_ge : (N : ℝ) * (∑' k : ℕ, dgWeight u z_hi (k + N)) ≤ dgM1 u z_hi := by
      change (N : ℝ) * (∑' k : ℕ, dgWeight u z_hi (k + N)) ≤ ∑' j : ℕ, (j : ℝ) * dgWeight u z_hi j
      rw [← hsplit_M1]
      have hnn_low : 0 ≤ ∑ j ∈ Finset.range N, (j : ℝ) * dgWeight u z_hi j :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (dgWeight_pos u z_hi j).le)
      have hsum_shift_w := (summable_dgWeight hu z_hi).comp_injective (add_left_injective N)
      have hsum_shift_m := (summable_mul_dgWeight hu z_hi).comp_injective (add_left_injective N)
      have hterm : (N : ℝ) * (∑' k : ℕ, dgWeight u z_hi (k + N)) ≤
          ∑' k : ℕ, ((k + N : ℕ) : ℝ) * dgWeight u z_hi (k + N) := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k => ?_) (hsum_shift_w.mul_left _) hsum_shift_m
        apply mul_le_mul_of_nonneg_right _ (dgWeight_pos u z_hi _).le
        exact_mod_cast Nat.le_add_left N k
      linarith
    unfold dgMean
    rw [lt_div_iff₀ (dgZ_pos hu z_hi)]
    nlinarith [dgZ_pos hu z_hi]
  obtain ⟨z_lo, hz_lo⟩ := h_lo
  obtain ⟨z_hi, hz_hi⟩ := h_hi
  have hle : z_lo ≤ z_hi := by
    by_contra h; push Not at h
    linarith [dgMean_strictMono_z hu h]
  obtain ⟨z, _, hz_eq⟩ := intermediate_value_Icc hle (dgMean_continuous_z hu).continuousOn
    ⟨hz_lo.le, hz_hi.le⟩
  exact ⟨z, hz_eq, fun w hw => (dgMean_strictMono_z hu).injective (hw.trans hz_eq.symm)⟩

/-- The unique tilt `z = dgTilt u m` solving `dgMean u z = m` for `u > 0, m > 0`. -/
noncomputable def dgTilt (u m : ℝ) : ℝ :=
  if h : 0 < u ∧ 0 < m then (existsUnique_dgTilt h.1 h.2).exists.choose else 0

theorem dgMean_dgTilt {u m : ℝ} (hu : 0 < u) (hm : 0 < m) :
    dgMean u (dgTilt u m) = m := by
  have h : 0 < u ∧ 0 < m := ⟨hu, hm⟩
  simp only [dgTilt, h]
  exact (existsUnique_dgTilt hu hm).exists.choose_spec

theorem dgTilt_eq_of_dgMean {u m z : ℝ} (hu : 0 < u) (hm : 0 < m) (hmean : dgMean u z = m) :
    dgTilt u m = z :=
  (existsUnique_dgTilt hu hm).unique (dgMean_dgTilt hu hm) hmean

theorem dgTilt_strictMono_m {u m₁ m₂ : ℝ} (hu : 0 < u) (hm₁ : 0 < m₁) (hlt : m₁ < m₂) :
    dgTilt u m₁ < dgTilt u m₂ := by
  by_contra h; push Not at h
  have h2 : 0 < m₂ := hm₁.trans hlt
  have hle := (dgMean_strictMono_z hu).monotone h
  rw [dgMean_dgTilt hu hm₁, dgMean_dgTilt hu h2] at hle
  linarith

theorem dgTilt_continuousOn {u : ℝ} (hu : 0 < u) : ContinuousOn (dgTilt u) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨m, hm⟩ => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set z := dgTilt u m
  have hlo : dgMean u (z - ε / 2) < m := by
    rw [← dgMean_dgTilt hu hm]
    exact dgMean_strictMono_z hu (by linarith)
  have hhi : m < dgMean u (z + ε / 2) := by
    rw [← dgMean_dgTilt hu hm]
    exact dgMean_strictMono_z hu (by linarith)
  set δ := min (m - dgMean u (z - ε / 2)) (dgMean u (z + ε / 2) - m)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro ⟨m', hm'⟩ hdist
  change |m' - m| < δ at hdist
  rw [abs_lt] at hdist
  have h1 : dgMean u (z - ε / 2) < m' := by linarith [min_le_left (m - dgMean u (z - ε / 2)) (dgMean u (z + ε / 2) - m)]
  have h2 : m' < dgMean u (z + ε / 2) := by linarith [min_le_right (m - dgMean u (z - ε / 2)) (dgMean u (z + ε / 2) - m)]
  have hz1 : z - ε / 2 < dgTilt u m' := by
    by_contra h; push Not at h
    have hle := (dgMean_strictMono_z hu).monotone h
    rw [dgMean_dgTilt hu hm'] at hle; linarith
  have hz2 : dgTilt u m' < z + ε / 2 := by
    by_contra h; push Not at h
    have hle := (dgMean_strictMono_z hu).monotone h
    rw [dgMean_dgTilt hu hm'] at hle; linarith
  change |dgTilt u m' - z| < ε
  rw [abs_lt]; constructor <;> linarith

/-- Capped discrete Gaussian probability `P_{u, m}(j)` normalized to mean `m`. -/
noncomputable def dgP (u m : ℝ) (j : ℕ) : ℝ := dgProb u (dgTilt u m) j

/-- Zero-mass probability `B_u(x) = P_{u, u - x}(0)`. -/
noncomputable def dgB (u x : ℝ) : ℝ := dgP u (u - x) 0

/-- Tail probability `T_u(m) = 1 - P_{u, m}(0)` (with `T_u(0) = 0`). -/
noncomputable def tailT (u m : ℝ) : ℝ := if 0 < m then 1 - dgP u m 0 else 0

/-- Phase functional `h_u(m) = u * ψ(T_u(m)) - m`. -/
noncomputable def phaseH (u m : ℝ) : ℝ := u * psi (tailT u m) - m

theorem dgP_zero_eq_inv_dgZ (u m : ℝ) : dgP u m 0 = 1 / dgZ u (dgTilt u m) := by
  simp [dgP, dgProb, dgWeight_zero]

theorem dgB_eq_inv_dgZ (u x : ℝ) : dgB u x = 1 / dgZ u (dgTilt u (u - x)) :=
  dgP_zero_eq_inv_dgZ u (u - x)

theorem dgP_zero_mem_Ioo {u m : ℝ} (hu : 0 < u) : dgP u m 0 ∈ Ioo (0 : ℝ) 1 := by
  rw [dgP_zero_eq_inv_dgZ]
  exact ⟨div_pos one_pos (dgZ_pos hu _), (div_lt_one (dgZ_pos hu _)).mpr (dgZ_gt_one hu _)⟩

theorem dgB_mem_Ioo {u x : ℝ} (hu : 0 < u) : dgB u x ∈ Ioo (0 : ℝ) 1 :=
  dgP_zero_mem_Ioo hu

theorem tailT_eq_of_pos {u m : ℝ} (hm : 0 < m) : tailT u m = 1 - dgP u m 0 := by
  simp [tailT, hm]

theorem tailT_zero (u : ℝ) : tailT u 0 = 0 := by simp [tailT]

theorem tailT_mem_Ioo {u m : ℝ} (hu : 0 < u) (hm : 0 < m) : tailT u m ∈ Ioo (0 : ℝ) 1 := by
  rw [tailT_eq_of_pos hm]
  have h := dgP_zero_mem_Ioo (m := m) hu
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem one_sub_tailT_eq_dgB {u x : ℝ} (hx : x < u) : 1 - tailT u (u - x) = dgB u x := by
  rw [tailT_eq_of_pos (by linarith)]; unfold dgB; ring

/-- Exact identity relating the packing gap to `phaseH`:
`x - J_u(B_u(x)) = h_u(u - x)` for all `u > 0` and `x < u`. -/
theorem sub_packJ_dgB_eq_phaseH {u x : ℝ} (hu : 0 < u) (hx : x < u) :
    x - packJ u (dgB u x) = phaseH u (u - x) := by
  have hT := tailT_mem_Ioo hu (show 0 < u - x by linarith)
  rw [← one_sub_tailT_eq_dgB hx, packJ_one_sub_eq hT.1 hT.2]
  unfold phaseH; ring

theorem tailT_strictMonoOn {u : ℝ} (hu : 0 < u) : StrictMonoOn (tailT u) (Ioi 0) := by
  intro m₁ hm₁ m₂ hm₂ hlt
  rw [tailT_eq_of_pos hm₁, tailT_eq_of_pos hm₂, dgP_zero_eq_inv_dgZ, dgP_zero_eq_inv_dgZ]
  have hzt : dgTilt u m₁ < dgTilt u m₂ := dgTilt_strictMono_m hu hm₁ hlt
  have hZ : dgZ u (dgTilt u m₁) < dgZ u (dgTilt u m₂) := dgZ_strictMono_z hu hzt
  have hinv : 1 / dgZ u (dgTilt u m₂) < 1 / dgZ u (dgTilt u m₁) :=
    one_div_lt_one_div_of_lt (dgZ_pos hu _) hZ
  linarith

theorem tailT_continuousOn {u : ℝ} (hu : 0 < u) : ContinuousOn (tailT u) (Ioi 0) := by
  have hcont : ContinuousOn (fun m => 1 - 1 / dgZ u (dgTilt u m)) (Ioi 0) := by
    have hZ : ContinuousOn (fun m => dgZ u (dgTilt u m)) (Ioi 0) :=
      (dgZ_continuous_z hu).comp_continuousOn (dgTilt_continuousOn hu)
    exact continuousOn_const.sub
      (continuousOn_const.div hZ (fun m _ => (dgZ_pos hu _).ne'))
  exact hcont.congr (fun m hm => by rw [tailT_eq_of_pos hm, dgP_zero_eq_inv_dgZ])

theorem phaseH_continuousOn {u : ℝ} (hu : 0 < u) : ContinuousOn (phaseH u) (Ioi 0) := by
  unfold phaseH
  have hcomp : ContinuousOn (fun m => psi (tailT u m)) (Ioi 0) :=
    psi_continuousOn.comp (tailT_continuousOn hu) (fun m hm => tailT_mem_Ioo hu hm)
  exact (continuousOn_const.mul hcomp).sub continuousOn_id

/-- Exact index-shift identity for `dgWeight`:
`w_{u, z}(k + 1) = exp(z - 1/u) * w_{u, z - 2/u}(k)`. -/
theorem dgWeight_succ_shift (u z : ℝ) (k : ℕ) :
    dgWeight u z (k + 1) = Real.exp (z - 1 / u) * dgWeight u (z - 2 / u) k := by
  unfold dgWeight; rw [← Real.exp_add]; congr 1; push_cast; ring

/-- General `n`-step index-shift identity:
`w_{u, z}(n + k) = dgWeight u z n * dgWeight u (z - 2 n / u) k`. -/
theorem dgWeight_add_shift (u z : ℝ) (n k : ℕ) :
    dgWeight u z (n + k) = dgWeight u z n * dgWeight u (z - 2 * (n : ℝ) / u) k := by
  unfold dgWeight; rw [← Real.exp_add]; congr 1; push_cast; ring

theorem dgZ_sub_one_eq_shift {u : ℝ} (hu : 0 < u) (z : ℝ) :
    dgZ u z - 1 = Real.exp (z - 1 / u) * dgZ u (z - 2 / u) := by
  have hsplit := (summable_dgWeight hu z).tsum_eq_zero_add
  have hshift : ∑' k : ℕ, dgWeight u z (k + 1) = Real.exp (z - 1 / u) * dgZ u (z - 2 / u) := by
    change ∑' k : ℕ, dgWeight u z (k + 1) = Real.exp (z - 1 / u) * ∑' k : ℕ, dgWeight u (z - 2 / u) k
    rw [← tsum_mul_left]; congr 1; funext k; exact dgWeight_succ_shift u z k
  change (∑' j : ℕ, dgWeight u z j) - 1 = Real.exp (z - 1 / u) * dgZ u (z - 2 / u)
  rw [hsplit, dgWeight_zero, hshift]; ring

theorem dgM1_eq_shift {u : ℝ} (hu : 0 < u) (z : ℝ) :
    dgM1 u z = Real.exp (z - 1 / u) * (dgM1 u (z - 2 / u) + dgZ u (z - 2 / u)) := by
  have hsplit := (summable_mul_dgWeight hu z).tsum_eq_zero_add
  have h0 : ((0 : ℕ) : ℝ) * dgWeight u z 0 = 0 := by simp
  have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * dgWeight u z (k + 1)) =
      fun k : ℕ => Real.exp (z - 1 / u) * ((k : ℝ) * dgWeight u (z - 2 / u) k) +
        Real.exp (z - 1 / u) * dgWeight u (z - 2 / u) k := by
    funext k; rw [dgWeight_succ_shift u z k]; push_cast; ring
  change ∑' j : ℕ, (j : ℝ) * dgWeight u z j =
    Real.exp (z - 1 / u) * (dgM1 u (z - 2 / u) + dgZ u (z - 2 / u))
  rw [hsplit, h0, zero_add, hrew,
      Summable.tsum_add ((summable_mul_dgWeight hu (z - 2 / u)).mul_left _)
        ((summable_dgWeight hu (z - 2 / u)).mul_left _),
      tsum_mul_left, tsum_mul_left]
  change Real.exp (z - 1 / u) * dgM1 u (z - 2 / u) + Real.exp (z - 1 / u) * dgZ u (z - 2 / u) =
    Real.exp (z - 1 / u) * (dgM1 u (z - 2 / u) + dgZ u (z - 2 / u))
  ring

theorem dgTilt_shifted_at_B {u x : ℝ} (hu : 0 < u) (hx : x < u) :
    dgTilt u ((u - x) / (1 - dgB u x) - 1) = dgTilt u (u - x) - 2 / u := by
  set z0 := dgTilt u (u - x)
  set B := dgB u x
  have hB := dgB_mem_Ioo (x := x) hu
  have hZ0 := dgZ_pos hu z0
  have hZm := dgZ_pos hu (z0 - 2 / u)
  have hmean0 : dgMean u z0 = u - x := dgMean_dgTilt hu (by linarith)
  have hshiftZ := dgZ_sub_one_eq_shift hu z0
  have hshiftM := dgM1_eq_shift hu z0
  have hmean_shift : dgMean u (z0 - 2 / u) = (u - x) / (1 - B) - 1 := by
    have hB_eq : B = 1 / dgZ u z0 := dgB_eq_inv_dgZ u x
    have h1B_eq : 1 - B = (dgZ u z0 - 1) / dgZ u z0 := by rw [hB_eq]; field_simp [hZ0.ne']
    have hM1_eq : dgM1 u z0 = (u - x) * dgZ u z0 := (div_eq_iff hZ0.ne').mp hmean0
    have hexp_pos : 0 < Real.exp (z0 - 1 / u) := Real.exp_pos _
    have hdiv : dgM1 u z0 / (dgZ u z0 - 1) = dgMean u (z0 - 2 / u) + 1 := by
      rw [hshiftM, hshiftZ]; unfold dgMean
      set zm := z0 - 2 / u
      have hZm_ne : dgZ u zm ≠ 0 := hZm.ne'
      field_simp [hexp_pos.ne', hZm_ne]
    have hlhs : dgM1 u z0 / (dgZ u z0 - 1) = (u - x) / (1 - B) := by
      rw [hM1_eq, h1B_eq]
      have hZ1_ne : dgZ u z0 - 1 ≠ 0 := by rw [hshiftZ]; positivity
      field_simp [hZ0.ne', hZ1_ne]
    linarith
  have hm_pos : 0 < (u - x) / (1 - B) - 1 := by rw [← hmean_shift]; exact dgMean_pos hu _
  exact dgTilt_eq_of_dgMean hu hm_pos hmean_shift

/-! ### Section 4: Theorem 1 — Strict Convexity, Geometric Sandwich, Critical & Jammed Phases -/

/-- **Theorem 1 (Strict convexity of `m ↦ P_{u, m}(0)`):** For every `u > 0`, the zero-atom
probability `m ↦ dgP u m 0` is strictly convex on `(0, ∞)`. -/
theorem dgP_zero_strictConvexOn {u : ℝ} (hu : 0 < u) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun m => dgP u m 0) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro m₁ hm₁ m₂ hm₂ hne a b ha hb hab
  -- WLOG assume m₁ < m₂
  suffices hlt : ∀ {x₁ x₂ α β : ℝ}, 0 < x₁ → x₁ < x₂ → 0 < α → 0 < β → α + β = 1 →
      dgP u (α * x₁ + β * x₂) 0 < α * dgP u x₁ 0 + β * dgP u x₂ 0 by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [smul_eq_mul] using hlt hm₁ h ha hb hab
    · simpa [smul_eq_mul, add_comm] using hlt hm₂ h hb ha (by linarith)
  intro x₁ x₂ α β hx₁ hx₁₂ hα hβ hαβ
  have hx₂ : 0 < x₂ := hx₁.trans hx₁₂
  set m : ℝ := α * x₁ + β * x₂
  have hm : 0 < m := by nlinarith
  have hx₁m : x₁ < m := by simp only [m]; nlinarith
  have hmx₂ : m < x₂ := by simp only [m]; nlinarith
  set z₁ := dgTilt u x₁
  set z₂ := dgTilt u x₂
  set z := dgTilt u m
  have hz₁z : z₁ < z := dgTilt_strictMono_m hu hx₁ hx₁m
  have hzz₂ : z < z₂ := dgTilt_strictMono_m hu hm hmx₂
  set c₁ : ℝ := α * (dgZ u z / dgZ u z₁)
  set c₂ : ℝ := β * (dgZ u z / dgZ u z₂)
  have hc₁ : 0 < c₁ := mul_pos hα (div_pos (dgZ_pos hu z) (dgZ_pos hu z₁))
  have hc₂ : 0 < c₂ := mul_pos hβ (div_pos (dgZ_pos hu z) (dgZ_pos hu z₂))
  let g : ℝ → ℝ := fun t => c₁ * Real.exp ((z₁ - z) * t) + c₂ * Real.exp ((z₂ - z) * t) - 1
  -- Density ratio identity: α P₁(j) + β P₂(j) - P(j) = g(j) * P(j)
  have hratio : ∀ j : ℕ, α * dgProb u z₁ j + β * dgProb u z₂ j - dgProb u z j =
      g (j : ℝ) * dgProb u z j := by
    intro j
    have hZne := (dgZ_pos hu z).ne'
    have hZ1ne := (dgZ_pos hu z₁).ne'
    have hZ2ne := (dgZ_pos hu z₂).ne'
    have he1 : Real.exp ((z₁ - z) * j) * dgWeight u z j = dgWeight u z₁ j := by
      unfold dgWeight; rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp ((z₂ - z) * j) * dgWeight u z j = dgWeight u z₂ j := by
      unfold dgWeight; rw [← Real.exp_add]; congr 1; ring
    simp only [g, c₁, c₂, dgProb]
    have h1 : α * (dgZ u z / dgZ u z₁) * Real.exp ((z₁ - z) * j) * (dgWeight u z j / dgZ u z) =
        α * (dgWeight u z₁ j / dgZ u z₁) := by
      calc
        α * (dgZ u z / dgZ u z₁) * Real.exp ((z₁ - z) * j) * (dgWeight u z j / dgZ u z)
            = α * ((Real.exp ((z₁ - z) * j) * dgWeight u z j) / dgZ u z₁) * (dgZ u z / dgZ u z) := by
              ring
        _ = α * (dgWeight u z₁ j / dgZ u z₁) := by rw [he1, div_self hZne, mul_one]
    have h2 : β * (dgZ u z / dgZ u z₂) * Real.exp ((z₂ - z) * j) * (dgWeight u z j / dgZ u z) =
        β * (dgWeight u z₂ j / dgZ u z₂) := by
      calc
        β * (dgZ u z / dgZ u z₂) * Real.exp ((z₂ - z) * j) * (dgWeight u z j / dgZ u z)
            = β * ((Real.exp ((z₂ - z) * j) * dgWeight u z j) / dgZ u z₂) * (dgZ u z / dgZ u z) := by
              ring
        _ = β * (dgWeight u z₂ j / dgZ u z₂) := by rw [he2, div_self hZne, mul_one]
    linarith
  -- We need g(0) > 0 (since g(0) * P(0) = α P₁(0) + β P₂(0) - P(0))
  suffices hg0_pos : 0 < g 0 by
    have h0 := hratio 0
    simp only [Nat.cast_zero] at h0
    have hP0 := dgProb_pos hu z 0
    have hpos : 0 < g 0 * dgProb u z 0 := mul_pos hg0_pos hP0
    change dgProb u z 0 < α * dgProb u z₁ 0 + β * dgProb u z₂ 0
    linarith
  by_contra hle
  push Not at hle
  -- g is strictly convex and continuous on [0, ∞)
  have hg_conv : StrictConvexOn ℝ (Ici 0) g := by
    refine ⟨convex_Ici 0, ?_⟩
    intro s _ t _ hst l₁ l₂ hl₁ hl₂ hl₁₂
    have h1 : Real.exp ((z₁ - z) * (l₁ * s + l₂ * t)) <
        l₁ * Real.exp ((z₁ - z) * s) + l₂ * Real.exp ((z₁ - z) * t) := by
      have hne1 : (z₁ - z) * s ≠ (z₁ - z) * t := fun h =>
        hst (mul_left_cancel₀ (show z₁ - z ≠ 0 by linarith) h)
      have h := strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hne1 hl₁ hl₂ hl₁₂
      simp only [smul_eq_mul] at h
      convert h using 2; ring
    have h2 : Real.exp ((z₂ - z) * (l₁ * s + l₂ * t)) <
        l₁ * Real.exp ((z₂ - z) * s) + l₂ * Real.exp ((z₂ - z) * t) := by
      have hne2 : (z₂ - z) * s ≠ (z₂ - z) * t := fun h =>
        hst (mul_left_cancel₀ (show z₂ - z ≠ 0 by linarith) h)
      have h := strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hne2 hl₁ hl₂ hl₁₂
      simp only [smul_eq_mul] at h
      convert h using 2; ring
    simp only [g, smul_eq_mul]
    nlinarith
  have hg_cont : ContinuousOn g (Ici 0) := by
    have hc : Continuous g := by fun_prop
    exact hc.continuousOn
  have hg_pos : ∃ t : ℝ, 0 < t ∧ 0 < g t := by
    let t : ℝ := max 1 ((Real.log (2 / c₂) + 1) / (z₂ - z))
    refine ⟨t, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    have ht_ge : (Real.log (2 / c₂) + 1) / (z₂ - z) ≤ t := le_max_right _ _
    have hmul : Real.log (2 / c₂) + 1 ≤ (z₂ - z) * t := by
      have h := (div_le_iff₀ (show 0 < z₂ - z by linarith)).mp ht_ge
      linarith
    have hexp2 : 2 / c₂ < Real.exp ((z₂ - z) * t) := by
      calc
        2 / c₂ = Real.exp (Real.log (2 / c₂)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp ((z₂ - z) * t) := Real.exp_lt_exp.mpr (by linarith)
    have hc2e : 2 < c₂ * Real.exp ((z₂ - z) * t) := by
      have h := mul_lt_mul_of_pos_left hexp2 hc₂
      rwa [mul_div_cancel₀ _ hc₂.ne'] at h
    have hc1e : 0 < c₁ * Real.exp ((z₁ - z) * t) := mul_pos hc₁ (Real.exp_pos _)
    simp only [g]; linarith
  obtain ⟨c, hc0, hneg_side, hpos_side⟩ :=
    exists_separator_of_strictConvexOn hg_conv hg_cont hle hg_pos
  -- Summability of d(j) and j * d(j)
  let d : ℕ → ℝ := fun j => α * dgProb u z₁ j + β * dgProb u z₂ j - dgProb u z j
  have hd_sum : Summable d :=
    (((summable_dgProb hu z₁).mul_left α).add ((summable_dgProb hu z₂).mul_left β)).sub
      (summable_dgProb hu z)
  have hjd_sum : Summable (fun j : ℕ => (j : ℝ) * d j) := by
    have hrew : (fun j : ℕ => (j : ℝ) * d j) = fun j : ℕ =>
        α * ((j : ℝ) * dgProb u z₁ j) + β * ((j : ℝ) * dgProb u z₂ j) -
          (j : ℝ) * dgProb u z j := by
      funext j; simp only [d]; ring
    rw [hrew]
    exact (((summable_mul_dgProb hu z₁).mul_left α).add
      ((summable_mul_dgProb hu z₂).mul_left β)).sub (summable_mul_dgProb hu z)
  -- Zero total mass and zero first moment of d
  have htsum_d : ∑' j : ℕ, d j = 0 := by
    simp only [d]
    rw [Summable.tsum_sub (((summable_dgProb hu z₁).mul_left α).add
          ((summable_dgProb hu z₂).mul_left β)) (summable_dgProb hu z),
        Summable.tsum_add ((summable_dgProb hu z₁).mul_left α)
          ((summable_dgProb hu z₂).mul_left β),
        tsum_mul_left, tsum_mul_left, tsum_dgProb hu z₁, tsum_dgProb hu z₂, tsum_dgProb hu z]
    linarith
  have htsum_jd : ∑' j : ℕ, (j : ℝ) * d j = 0 := by
    have hrew : (fun j : ℕ => (j : ℝ) * d j) = fun j : ℕ =>
        α * ((j : ℝ) * dgProb u z₁ j) + β * ((j : ℝ) * dgProb u z₂ j) -
          (j : ℝ) * dgProb u z j := by
      funext j; simp only [d]; ring
    rw [hrew,
        Summable.tsum_sub (((summable_mul_dgProb hu z₁).mul_left α).add
          ((summable_mul_dgProb hu z₂).mul_left β)) (summable_mul_dgProb hu z),
        Summable.tsum_add ((summable_mul_dgProb hu z₁).mul_left α)
          ((summable_mul_dgProb hu z₂).mul_left β),
        tsum_mul_left, tsum_mul_left, tsum_mul_dgProb u z₁, tsum_mul_dgProb u z₂,
        tsum_mul_dgProb u z, dgMean_dgTilt hu hx₁, dgMean_dgTilt hu hx₂, dgMean_dgTilt hu hm]
    simp only [m]; ring
  have htsum_zero : ∑' j : ℕ, ((j : ℝ) - c) * d j = 0 := by
    have hrew : (fun j : ℕ => ((j : ℝ) - c) * d j) =
        fun j : ℕ => (j : ℝ) * d j - c * d j := by funext j; ring
    rw [hrew, Summable.tsum_sub hjd_sum (hd_sum.mul_left c), tsum_mul_left, htsum_jd, htsum_d]
    ring
  -- Meanwhile every term ((j : ℝ) - c) * d j ≥ 0, and strictly > 0 at j = Nat.floor c + 1
  have hterm_sum : Summable (fun j : ℕ => ((j : ℝ) - c) * d j) := by
    have hrew : (fun j : ℕ => ((j : ℝ) - c) * d j) =
        fun j : ℕ => (j : ℝ) * d j - c * d j := by funext j; ring
    rw [hrew]; exact hjd_sum.sub (hd_sum.mul_left c)
  have hterm_nn : ∀ j : ℕ, 0 ≤ ((j : ℝ) - c) * d j := by
    intro j
    have hd_eq : d j = g (j : ℝ) * dgProb u z j := hratio j
    rw [hd_eq]
    have hP := (dgProb_pos hu z j).le
    rcases lt_trichotomy (j : ℝ) c with hlt | heq | hgt
    · have hg_le := hneg_side (j : ℝ) (Nat.cast_nonneg j) hlt
      have h1 : 0 ≤ ((j : ℝ) - c) * g (j : ℝ) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) hg_le
      nlinarith
    · simp [heq]
    · have hg_gt := hpos_side (j : ℝ) hgt
      have h1 : 0 ≤ ((j : ℝ) - c) * g (j : ℝ) := mul_nonneg (by linarith) hg_gt.le
      nlinarith
  set j₀ : ℕ := Nat.floor c + 1
  have hj₀_gt : c < (j₀ : ℝ) := by exact_mod_cast Nat.lt_floor_add_one c
  have hj₀_pos : 0 < ((j₀ : ℝ) - c) * d j₀ := by
    rw [show d j₀ = g (j₀ : ℝ) * dgProb u z j₀ from hratio j₀]
    have hg_gt := hpos_side (j₀ : ℝ) hj₀_gt
    have hP := dgProb_pos hu z j₀
    have h1 : 0 < ((j₀ : ℝ) - c) * g (j₀ : ℝ) := mul_pos (by linarith) hg_gt
    linarith [mul_pos h1 hP]
  have hsum_pos := lt_of_lt_of_le hj₀_pos (hterm_sum.le_tsum j₀ (fun j _ => hterm_nn j))
  linarith

/-- Strict concavity of `T_u(m) = 1 - P_{u, m}(0)` on `(0, ∞)`. -/
theorem tailT_strictConcaveOn {u : ℝ} (hu : 0 < u) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (tailT u) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hcomb : 0 < a * x + b * y := by nlinarith [hx.out, hy.out]
  have hconv := (dgP_zero_strictConvexOn hu).2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  rw [tailT_eq_of_pos hx.out, tailT_eq_of_pos hy.out, tailT_eq_of_pos hcomb]
  nlinarith

/-- **Theorem 1 (Strict concavity of `h_u`):** For every `u > 0`, `h_u(m) = u ψ(T_u(m)) - m`
is strictly concave on `(0, ∞)`. -/
theorem phaseH_strictConcaveOn {u : ℝ} (hu : 0 < u) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (phaseH u) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hcomb : 0 < a * x + b * y := by nlinarith [hx.out, hy.out]
  have hT_strict := (tailT_strictConcaveOn hu).2 hx hy hxy ha hb hab
  have hTx := tailT_mem_Ioo hu hx.out
  have hTy := tailT_mem_Ioo hu hy.out
  have hTc := tailT_mem_Ioo hu hcomb
  have hTlin_mem : a * tailT u x + b * tailT u y ∈ Ioo (0 : ℝ) 1 :=
    ⟨by nlinarith [hTx.1, hTy.1], by nlinarith [hTx.2, hTy.2]⟩
  simp only [smul_eq_mul] at hT_strict ⊢
  have hpsi1 : psi (a * tailT u x + b * tailT u y) < psi (tailT u (a * x + b * y)) :=
    psi_strictMonoOn hTlin_mem hTc hT_strict
  have hpsi2 : a * psi (tailT u x) + b * psi (tailT u y) ≤
      psi (a * tailT u x + b * tailT u y) := by
    have h := psi_strictConcaveOn.concaveOn.2 hTx hTy ha.le hb.le hab
    simpa [smul_eq_mul] using h
  unfold phaseH
  nlinarith

/-- **Theorem 1 (Geometric-law sandwich):** For every `u > 0` and `m > 0`,
`m / (1 + m) < T_u(m) < m`. -/
theorem tailT_geometric_sandwich {u m : ℝ} (hu : 0 < u) (hm : 0 < m) :
    m / (1 + m) < tailT u m ∧ tailT u m < m := by
  set z := dgTilt u m
  have hmean : dgMean u z = m := dgMean_dgTilt hu hm
  constructor
  · -- Lower bound: m / (1 + m) < T_u(m), i.e., P_{u, m}(0) < 1 / (1 + m)
    rw [tailT_eq_of_pos hm]
    suffices hP0 : dgP u m 0 < 1 / (1 + m) by
      have hid : 1 - 1 / (1 + m) = m / (1 + m) := by field_simp [(by linarith : 1 + m ≠ 0)]; ring
      linarith
    set q : ℝ := m / (1 + m)
    have hq0 : 0 < q := div_pos hm (by linarith)
    have hq1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1q : 1 - q = 1 / (1 + m) := by
      simp only [q]; field_simp [(by linarith : 1 + m ≠ 0)]; ring
    -- Geometric distribution G(j) = (1 - q) * q^j has sum 1 and mean m
    let G : ℕ → ℝ := fun j => (1 - q) * q ^ j
    have hG_pos : ∀ j : ℕ, 0 < G j := fun j => mul_pos (by linarith) (pow_pos hq0 j)
    have hG_sum : Summable G := (summable_geometric_of_lt_one hq0.le hq1).mul_left _
    have htsum_G : ∑' j : ℕ, G j = 1 := by
      simp only [G]; rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
      field_simp [(by linarith : 1 - q ≠ 0)]
    have hqG_sum : Summable (fun j : ℕ => (j : ℝ) * q ^ j) := by
      let r : ℝ := (q + 1) / 2
      have hr0 : 0 < r := by show 0 < (q + 1) / 2; linarith
      have hr1 : r < 1 := by show (q + 1) / 2 < 1; linarith
      have hqr : q < r := by show q < (q + 1) / 2; linarith
      set δ : ℝ := Real.log (r / q)
      have hδ : 0 < δ := Real.log_pos ((one_lt_div hq0).mpr hqr)
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left (1 / δ))
      have h1 : (j : ℝ) * δ ≤ Real.exp ((j : ℝ) * δ) := by
        linarith [Real.add_one_le_exp ((j : ℝ) * δ)]
      have h2 : Real.exp ((j : ℝ) * δ) = (r / q) ^ j := by
        rw [Real.exp_natCast_mul, Real.exp_log (div_pos hr0 hq0)]
      have h3 : (j : ℝ) ≤ (1 / δ) * (r / q) ^ j := by
        rw [← h2]; rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; exact h1
      have h4 : (j : ℝ) * q ^ j ≤ (1 / δ) * (r / q) ^ j * q ^ j :=
        mul_le_mul_of_nonneg_right h3 (pow_nonneg hq0.le j)
      have h5 : (r / q) ^ j * q ^ j = r ^ j := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j hq0.ne')]
      linarith [h4, show (1 / δ) * (r / q) ^ j * q ^ j = (1 / δ) * r ^ j by rw [mul_assoc, h5]]
    have hjG_sum : Summable (fun j : ℕ => (j : ℝ) * G j) := by
      have hrew : (fun j : ℕ => (j : ℝ) * G j) = fun j : ℕ => (1 - q) * ((j : ℝ) * q ^ j) := by
        funext j; simp only [G]; ring
      rw [hrew]; exact hqG_sum.mul_left _
    have htsum_jG : ∑' j : ℕ, (j : ℝ) * G j = m := by
      have hrew : (fun j : ℕ => (j : ℝ) * G j) = fun j : ℕ => (1 - q) * ((j : ℝ) * q ^ j) := by
        funext j; simp only [G]; ring
      rw [hrew, tsum_mul_left]
      -- Compute ∑' j, j * q^j = q / (1 - q)^2 directly via shift
      have hshift : ∑' j : ℕ, (j : ℝ) * q ^ j = q / (1 - q) ^ 2 := by
        have hsplit := hqG_sum.tsum_eq_zero_add
        have h0 : ((0 : ℕ) : ℝ) * q ^ 0 = 0 := by simp
        have hstep : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) =
            q * (∑' k : ℕ, (k : ℝ) * q ^ k) + q * (∑' k : ℕ, q ^ k) := by
          have hrew' : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * q ^ (k + 1)) =
              fun k : ℕ => q * ((k : ℝ) * q ^ k) + q * q ^ k := by
            funext k; push_cast; rw [pow_succ]; ring
          rw [hrew', Summable.tsum_add (hqG_sum.mul_left q)
                ((summable_geometric_of_lt_one hq0.le hq1).mul_left q),
              tsum_mul_left, tsum_mul_left]
        set S := ∑' k : ℕ, (k : ℝ) * q ^ k
        have h1qne : 1 - q ≠ 0 := by linarith
        have hEq : S = q * S + q * (1 - q)⁻¹ := by
          have h' := hsplit
          rw [h0, zero_add, hstep, tsum_geometric_of_lt_one hq0.le hq1] at h'
          exact h'
        have hEq2 : (1 - q) * S = q / (1 - q) := by
          rw [div_eq_mul_inv]; linarith
        have hEq3 : S = (q / (1 - q)) / (1 - q) := (eq_div_iff h1qne).mpr (by linarith)
        rw [hEq3, div_div, sq]
      rw [hshift]
      have h1qne : 1 - q ≠ 0 := by linarith
      calc
        (1 - q) * (q / (1 - q) ^ 2) = q / (1 - q) := by field_simp [h1qne]
        _ = m := by rw [h1q]; simp only [q]; field_simp [(by linarith : 1 + m ≠ 0)]
    -- Negative log likelihood ratio g(t) = -log((1 + m)/Z) - (z - log q) t + t^2 / u
    set C : ℝ := (1 + m) / dgZ u z
    have hC : 0 < C := div_pos (by linarith) (dgZ_pos hu z)
    let g : ℝ → ℝ := fun t => -Real.log C - (z - Real.log q) * t + t ^ 2 / u
    have hratio : ∀ j : ℕ, dgProb u z j = Real.exp (-g (j : ℝ)) * G j := by
      intro j
      have hGq : G j = (1 / (1 + m)) * Real.exp ((j : ℝ) * Real.log q) := by
        simp only [G, h1q]
        congr 1
        rw [← Real.exp_log hq0, ← Real.exp_natCast_mul]
        rw [Real.exp_log hq0]
      rw [hGq]
      unfold dgProb dgWeight
      have hneg : -g (j : ℝ) = Real.log C + (z - Real.log q) * j - (j : ℝ) ^ 2 / u := by
        simp only [g]; ring
      rw [hneg]
      calc
        Real.exp (z * j - (j : ℝ) ^ 2 / u) / dgZ u z
            = C * Real.exp (z * j - (j : ℝ) ^ 2 / u) * (1 / (1 + m)) := by
              simp only [C]; field_simp [(dgZ_pos hu z).ne', (by linarith : 1 + m ≠ 0)]
        _ = Real.exp (Real.log C) * Real.exp (z * j - (j : ℝ) ^ 2 / u) * (1 / (1 + m)) := by
              rw [Real.exp_log hC]
        _ = (Real.exp (Real.log C + (z - Real.log q) * j - (j : ℝ) ^ 2 / u) *
              Real.exp ((j : ℝ) * Real.log q)) * (1 / (1 + m)) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 2; ring
        _ = Real.exp (Real.log C + (z - Real.log q) * j - (j : ℝ) ^ 2 / u) *
              (1 / (1 + m) * Real.exp ((j : ℝ) * Real.log q)) := by ring
    -- We need g(0) > 0, i.e., C < 1, i.e., 1 / Z < 1 / (1 + m)
    suffices hg0_pos : 0 < g 0 by
      have hlogC : Real.log C < 0 := by simp only [g] at hg0_pos; norm_num at hg0_pos; linarith
      have hClt1 : C < 1 := by
        have h := (Real.log_lt_iff_lt_exp hC).mp hlogC
        rwa [Real.exp_zero] at h
      have hlt : 1 + m < dgZ u z := (div_lt_one (dgZ_pos hu z)).mp hClt1
      rw [dgP_zero_eq_inv_dgZ]
      exact one_div_lt_one_div_of_lt (by linarith) hlt
    by_contra hle
    push Not at hle
    have hg_conv : StrictConvexOn ℝ (Ici 0) g := by
      refine ⟨convex_Ici 0, ?_⟩
      intro s _ t _ hst α β hα hβ hαβ
      simp only [g, smul_eq_mul]
      have hdiff : α * (-Real.log C - (z - Real.log q) * s + s ^ 2 / u) +
          β * (-Real.log C - (z - Real.log q) * t + t ^ 2 / u) -
          (-Real.log C - (z - Real.log q) * (α * s + β * t) + (α * s + β * t) ^ 2 / u) =
          α * β * (s - t) ^ 2 / u := by
        have hβ' : β = 1 - α := by linarith
        rw [hβ']
        field_simp [hu.ne']
        ring
      have hsq : 0 < (s - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hst)
      have hpos_d : 0 < α * β * (s - t) ^ 2 / u := by positivity
      linarith
    have hg_cont : ContinuousOn g (Ici 0) := by
      have hc : Continuous g := by fun_prop
      exact hc.continuousOn
    have hg_pos : ∃ t : ℝ, 0 < t ∧ 0 < g t := by
      let B := |z - Real.log q| + |Real.log C| + 1
      let t := max 1 (u * (B + 1))
      refine ⟨t, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht2 : u * (B + 1) ≤ t := le_max_right _ _
      have htu : (B + 1) * t ≤ t ^ 2 / u := by
        rw [le_div_iff₀ hu]; nlinarith
      have hlin : (z - Real.log q) * t ≤ |z - Real.log q| * t :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      have hlog_le : Real.log C ≤ |Real.log C| * t := by
        have h1 : Real.log C ≤ |Real.log C| := le_abs_self _
        have h2 : |Real.log C| ≤ |Real.log C| * t := le_mul_of_one_le_right (abs_nonneg _) ht1
        linarith
      simp only [g, B] at htu hlin hlog_le ⊢
      nlinarith
    obtain ⟨c, hc0, hneg_side, hpos_side⟩ :=
      exists_separator_of_strictConvexOn hg_conv hg_cont hle hg_pos
    let d : ℕ → ℝ := fun j => dgProb u z j - G j
    have hd_sum : Summable d := (summable_dgProb hu z).sub hG_sum
    have hjd_sum : Summable (fun j : ℕ => (j : ℝ) * d j) := by
      have hrew : (fun j : ℕ => (j : ℝ) * d j) =
          fun j : ℕ => (j : ℝ) * dgProb u z j - (j : ℝ) * G j := by funext j; simp only [d]; ring
      rw [hrew]; exact (summable_mul_dgProb hu z).sub hjG_sum
    have htsum_d : ∑' j : ℕ, d j = 0 := by
      simp only [d]
      rw [Summable.tsum_sub (summable_dgProb hu z) hG_sum, tsum_dgProb hu z, htsum_G, sub_self]
    have htsum_jd : ∑' j : ℕ, (j : ℝ) * d j = 0 := by
      have hrew : (fun j : ℕ => (j : ℝ) * d j) =
          fun j : ℕ => (j : ℝ) * dgProb u z j - (j : ℝ) * G j := by funext j; simp only [d]; ring
      rw [hrew, Summable.tsum_sub (summable_mul_dgProb hu z) hjG_sum,
          tsum_mul_dgProb u z, hmean, htsum_jG, sub_self]
    have htsum_zero : ∑' j : ℕ, ((j : ℝ) - c) * (-d j) = 0 := by
      have hrew : (fun j : ℕ => ((j : ℝ) - c) * (-d j)) =
          fun j : ℕ => -((j : ℝ) * d j - c * d j) := by funext j; ring
      rw [hrew, tsum_neg, Summable.tsum_sub hjd_sum (hd_sum.mul_left c),
          tsum_mul_left, htsum_jd, htsum_d]; ring
    have hterm_sum : Summable (fun j : ℕ => ((j : ℝ) - c) * (-d j)) := by
      have hrew : (fun j : ℕ => ((j : ℝ) - c) * (-d j)) =
          fun j : ℕ => -((j : ℝ) * d j - c * d j) := by funext j; ring
      rw [hrew]; exact (hjd_sum.sub (hd_sum.mul_left c)).neg
    have hterm_nn : ∀ j : ℕ, 0 ≤ ((j : ℝ) - c) * (-d j) := by
      intro j
      have hd_eq : -d j = (1 - Real.exp (-g (j : ℝ))) * G j := by
        simp only [d]; rw [hratio j]; ring
      rw [hd_eq]
      have hGj := (hG_pos j).le
      rcases lt_trichotomy (j : ℝ) c with hlt | heq | hgt
      · have hg_le := hneg_side (j : ℝ) (Nat.cast_nonneg j) hlt
        have hexp : 1 ≤ Real.exp (-g (j : ℝ)) := Real.one_le_exp (by linarith)
        have h1 : 0 ≤ ((j : ℝ) - c) * (1 - Real.exp (-g (j : ℝ))) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        nlinarith
      · simp [heq]
      · have hg_gt := hpos_side (j : ℝ) hgt
        have hexp : Real.exp (-g (j : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have h1 : 0 ≤ ((j : ℝ) - c) * (1 - Real.exp (-g (j : ℝ))) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
    set j₀ : ℕ := Nat.floor c + 1
    have hj₀_gt : c < (j₀ : ℝ) := by exact_mod_cast Nat.lt_floor_add_one c
    have hj₀_pos : 0 < ((j₀ : ℝ) - c) * (-d j₀) := by
      have hd_eq : -d j₀ = (1 - Real.exp (-g (j₀ : ℝ))) * G j₀ := by
        simp only [d]; rw [hratio j₀]; ring
      rw [hd_eq]
      have hg_gt := hpos_side (j₀ : ℝ) hj₀_gt
      have hexp : Real.exp (-g (j₀ : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have h1 : 0 < ((j₀ : ℝ) - c) * (1 - Real.exp (-g (j₀ : ℝ))) :=
        mul_pos (by linarith) (by linarith)
      linarith [mul_pos h1 (hG_pos j₀)]
    have hsum_pos := lt_of_lt_of_le hj₀_pos (hterm_sum.le_tsum j₀ (fun j _ => hterm_nn j))
    linarith
  · -- Upper bound: T_u(m) < m (from positive weight at j = 2)
    rw [tailT_eq_of_pos hm]
    have h1 : 1 - dgP u m 0 = ∑' k : ℕ, dgProb u z (k + 1) := by
      have hsplit := (summable_dgProb hu z).tsum_eq_zero_add
      rw [tsum_dgProb hu z] at hsplit
      change 1 - dgProb u z 0 = ∑' k : ℕ, dgProb u z (k + 1)
      linarith
    have h2 : m = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * dgProb u z (k + 1) := by
      have hsplit := (summable_mul_dgProb hu z).tsum_eq_zero_add
      rw [tsum_mul_dgProb u z, hmean] at hsplit
      simpa using hsplit
    rw [h1, h2]
    have hsum1 : Summable (fun k : ℕ => dgProb u z (k + 1)) :=
      (summable_dgProb hu z).comp_injective Nat.succ_injective
    have hsum2 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * dgProb u z (k + 1)) :=
      (summable_mul_dgProb hu z).comp_injective Nat.succ_injective
    have hdiff_sum : Summable (fun k : ℕ => (k : ℝ) * dgProb u z (k + 1)) := by
      have hrew : (fun k : ℕ => (k : ℝ) * dgProb u z (k + 1)) =
          fun k => ((k + 1 : ℕ) : ℝ) * dgProb u z (k + 1) - dgProb u z (k + 1) := by
        funext k; push_cast; ring
      rw [hrew]; exact hsum2.sub hsum1
    have hdiff_eq : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * dgProb u z (k + 1)) -
        (∑' k : ℕ, dgProb u z (k + 1)) = ∑' k : ℕ, (k : ℝ) * dgProb u z (k + 1) := by
      rw [← Summable.tsum_sub hsum2 hsum1]
      congr 1; funext k; push_cast; ring
    have hpos : 0 < ∑' k : ℕ, (k : ℝ) * dgProb u z (k + 1) := by
      have hle := hdiff_sum.le_tsum (1 : ℕ)
        (fun k _ => mul_nonneg (Nat.cast_nonneg _) (dgProb_pos hu z _).le)
      have h1pos : 0 < ((1 : ℕ) : ℝ) * dgProb u z 2 := by simp [dgProb_pos hu z 2]
      linarith
    linarith

/-- For `u > 1`, `B_u(1) < 1 / u`, hence `J_u(B_u(1)) < 1` and `h_u(u - 1) > 0`. -/
theorem dgB_one_lt_inv {u : ℝ} (hu : 1 < u) : dgB u 1 < 1 / u := by
  have hu0 : 0 < u := by linarith
  have hm : 0 < u - 1 := by linarith
  have hsand := (tailT_geometric_sandwich hu0 hm).1
  have h1 : 1 - tailT u (u - 1) = dgB u 1 := one_sub_tailT_eq_dgB (by linarith)
  have h2 : (u - 1) / (1 + (u - 1)) = 1 - 1 / u := by field_simp [hu0.ne']; ring
  linarith

theorem phaseH_sub_one_pos {u : ℝ} (hu : 1 < u) : 0 < phaseH u (u - 1) := by
  have hu0 : 0 < u := by linarith
  rw [← sub_packJ_dgB_eq_phaseH hu0 (by linarith : (1 : ℝ) < u)]
  have hB := dgB_mem_Ioo (x := 1) hu0
  have hB_lt : dgB u 1 < 1 / u := dgB_one_lt_inv hu
  have hI_lt : packI (dgB u 1) < (dgB u 1) ^ 2 := packI_lt_sq hB.1 hB.2
  have hJ_lt : packJ u (dgB u 1) < u * dgB u 1 := by
    unfold packJ
    have h1 : u * packI (dgB u 1) / dgB u 1 < u * (dgB u 1) ^ 2 / dgB u 1 := by
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hI_lt hu0) hB.1
    have h2 : u * (dgB u 1) ^ 2 / dgB u 1 = u * dgB u 1 := by field_simp [hB.1.ne']
    linarith
  have huB : u * dgB u 1 < 1 := by
    have := mul_lt_mul_of_pos_left hB_lt hu0
    rwa [mul_one_div_cancel hu0.ne'] at this
  linarith

/-- Explicit positivity of `h_u(m)` for sufficiently small `m > 0`. -/
lemma phaseH_pos_small {u m : ℝ} (hu : 0 < u) (hm0 : 0 < m)
    (hm_lt : m < Real.exp (-2 / u)) : 0 < phaseH u m := by
  have hsand := tailT_geometric_sandwich hu hm0
  have hexp_lt1 : Real.exp (-2 / u) < 1 := Real.exp_lt_one_iff.mpr (by
    exact div_neg_of_neg_of_pos (by norm_num) hu)
  have hm1 : m < 1 := hm_lt.trans hexp_lt1
  have hT := tailT_mem_Ioo hu hm0
  have hlog : 2 / u < Real.log (1 / m) := by
    have hinv : Real.exp (2 / u) < 1 / m := by
      rw [lt_div_iff₀ hm0]
      have hmul := mul_lt_mul_of_pos_left hm_lt (Real.exp_pos (2 / u))
      have hcancel : Real.exp (2 / u) * Real.exp (-2 / u) = 1 := by
        rw [← Real.exp_add]; simp [neg_div]
      linarith
    have h := Real.log_lt_log (Real.exp_pos _) hinv
    rwa [Real.log_exp] at h
  have hlogT : Real.log (1 / m) < Real.log (1 / tailT u m) :=
    Real.log_lt_log (one_div_pos.mpr hm0) (one_div_lt_one_div_of_lt hT.1 hsand.2)
  have hpsi_gt : m / (1 + m) * (2 / u) < psi (tailT u m) := by
    rw [psi_eq_of_mem_Ioo hT.1 hT.2]
    have hnum : m / (1 + m) * (2 / u) < tailT u m * Real.log (1 / tailT u m) := by
      have h1 : 0 < m / (1 + m) := div_pos hm0 (by linarith)
      have h2 : 0 < 2 / u := div_pos (by norm_num) hu
      nlinarith
    have hdiv : tailT u m * Real.log (1 / tailT u m) <
        tailT u m * Real.log (1 / tailT u m) / (1 - tailT u m) := by
      rw [lt_div_iff₀ (by linarith [hT.2])]
      have hpos : 0 < tailT u m * Real.log (1 / tailT u m) := by
        have : 0 < Real.log (1 / tailT u m) := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hu]
        exact mul_pos hT.1 this
      nlinarith [hT.1]
    linarith
  unfold phaseH
  have hmul : u * (m / (1 + m) * (2 / u)) = 2 * m / (1 + m) := by field_simp [hu.ne']
  have hgt : m < 2 * m / (1 + m) := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hu_mul := mul_lt_mul_of_pos_left hpsi_gt hu
  linarith

theorem phaseH_at_u_neg {u : ℝ} (hu : 0 < u) : phaseH u u < 0 := by
  unfold phaseH
  have hpsi := (psi_mem_Ioo (tailT_mem_Ioo hu hu).1 (tailT_mem_Ioo hu hu).2).2
  nlinarith

/-- **Theorem 1(1):** For every `u > 0`, `phaseH u` has a unique zero `m_c ∈ (0, u)`, with
`phaseH u > 0` on `(0, m_c)` and `phaseH u < 0` on `(m_c, ∞)`. -/
theorem existsUnique_critMean {u : ℝ} (hu : 0 < u) :
    ∃! m_c : ℝ, m_c ∈ Ioo (0 : ℝ) u ∧ phaseH u m_c = 0 := by
  let m₀ : ℝ := min (u / 2) (Real.exp (-2 / u) / 2)
  have hm₀_pos : 0 < m₀ := lt_min (by linarith) (div_pos (Real.exp_pos _) (by norm_num))
  have hm₀_lt_u : m₀ < u := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hm₀_small : m₀ < Real.exp (-2 / u) :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.exp_pos (-2 / u)])
  have hh₀ : 0 < phaseH u m₀ := phaseH_pos_small hu hm₀_pos hm₀_small
  have hhu : phaseH u u < 0 := phaseH_at_u_neg hu
  have hsub : Icc m₀ u ⊆ Ioi 0 := fun w hw => lt_of_lt_of_le hm₀_pos hw.1
  obtain ⟨m_c, hmc_Icc, hmc_eq⟩ := intermediate_value_Icc' hm₀_lt_u.le
    ((phaseH_continuousOn hu).mono hsub) ⟨hhu.le, hh₀.le⟩
  have hmc_pos : 0 < m_c := lt_of_lt_of_le hm₀_pos hmc_Icc.1
  have hmc_lt_u : m_c < u := lt_of_le_of_ne hmc_Icc.2 (fun h => by rw [h] at hmc_eq; linarith)
  -- Uniqueness on (0, ∞) from strict concavity + positivity near 0
  have huniq : ∀ m : ℝ, 0 < m → phaseH u m = 0 → m = m_c := by
    intro m hm hmeq
    by_contra hne
    have hlt_contra : ∀ {a b : ℝ}, 0 < a → a < b → phaseH u a = 0 → phaseH u b = 0 → False := by
      intro a b ha hab hha hhb
      let m₁ : ℝ := min (a / 2) (Real.exp (-2 / u) / 2)
      have hm₁_pos : 0 < m₁ := lt_min (by linarith) (div_pos (Real.exp_pos _) (by norm_num))
      have hm₁_lt_a : m₁ < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hm₁_small : m₁ < Real.exp (-2 / u) :=
        lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.exp_pos (-2 / u)])
      have hh₁ : 0 < phaseH u m₁ := phaseH_pos_small hu hm₁_pos hm₁_small
      set α : ℝ := (b - a) / (b - m₁)
      set β : ℝ := (a - m₁) / (b - m₁)
      have hbm : 0 < b - m₁ := by linarith
      have hα : 0 < α := div_pos (by linarith) hbm
      have hβ : 0 < β := div_pos (by linarith) hbm
      have hαβ : α + β = 1 := by simp only [α, β]; field_simp [hbm.ne']; ring
      have hcomb : α * m₁ + β * b = a := by simp only [α, β]; field_simp [hbm.ne']; ring
      have hstrict := (phaseH_strictConcaveOn hu).2 hm₁_pos (hm₁_pos.trans (hm₁_lt_a.trans hab))
        (by linarith) hα hβ hαβ
      simp only [smul_eq_mul, hcomb, hha, hhb] at hstrict
      nlinarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_contra hm h hmeq hmc_eq
    · exact hlt_contra hmc_pos h hmc_eq hmeq
  exact ⟨m_c, ⟨⟨hmc_pos, hmc_lt_u⟩, hmc_eq⟩, fun m ⟨hm, hmeq⟩ => huniq m hm.1 hmeq⟩

/-- Critical mean `m_c(u) ∈ (0, u)`, the unique positive zero of `h_u`. -/
noncomputable def critMean (u : ℝ) : ℝ :=
  if hu : 0 < u then (existsUnique_critMean hu).exists.choose else 0

/-- Critical phase `x_c(u) = u - m_c(u)` separating the packed and free phases. -/
noncomputable def critPhase (u : ℝ) : ℝ := u - critMean u

theorem critMean_spec {u : ℝ} (hu : 0 < u) :
    critMean u ∈ Ioo (0 : ℝ) u ∧ phaseH u (critMean u) = 0 := by
  simp only [critMean, hu]
  exact (existsUnique_critMean hu).exists.choose_spec

theorem critMean_mem_Ioo {u : ℝ} (hu : 0 < u) : critMean u ∈ Ioo (0 : ℝ) u :=
  (critMean_spec hu).1

theorem phaseH_critMean {u : ℝ} (hu : 0 < u) : phaseH u (critMean u) = 0 :=
  (critMean_spec hu).2

theorem phaseH_pos_of_lt_critMean {u m : ℝ} (hu : 0 < u) (hm0 : 0 < m)
    (hmc : m < critMean u) : 0 < phaseH u m := by
  let m₁ : ℝ := min (m / 2) (Real.exp (-2 / u) / 2)
  have hm₁_pos : 0 < m₁ := lt_min (by linarith) (div_pos (Real.exp_pos _) (by norm_num))
  have hm₁_lt : m₁ < m := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hm₁_small : m₁ < Real.exp (-2 / u) :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.exp_pos (-2 / u)])
  have hh₁ : 0 < phaseH u m₁ := phaseH_pos_small hu hm₁_pos hm₁_small
  set mc := critMean u
  have hmc_pos : 0 < mc := (critMean_mem_Ioo hu).1
  set α : ℝ := (mc - m) / (mc - m₁)
  set β : ℝ := (m - m₁) / (mc - m₁)
  have hden : 0 < mc - m₁ := by linarith
  have hα : 0 < α := div_pos (by linarith) hden
  have hβ : 0 < β := div_pos (by linarith) hden
  have hαβ : α + β = 1 := by simp only [α, β]; field_simp [hden.ne']; ring
  have hcomb : α * m₁ + β * mc = m := by simp only [α, β]; field_simp [hden.ne']; ring
  have hstrict := (phaseH_strictConcaveOn hu).2 hm₁_pos hmc_pos (by linarith) hα hβ hαβ
  have hmc_zero : phaseH u mc = 0 := phaseH_critMean hu
  simp only [smul_eq_mul, hcomb, hmc_zero] at hstrict
  nlinarith

theorem phaseH_neg_of_gt_critMean {u m : ℝ} (hu : 0 < u) (hmc : critMean u < m) :
    phaseH u m < 0 := by
  set mc := critMean u
  have hmc_pos : 0 < mc := (critMean_mem_Ioo hu).1
  have hm_pos : 0 < m := hmc_pos.trans hmc
  have hhalf : 0 < phaseH u (mc / 2) := phaseH_pos_of_lt_critMean hu (by linarith) (by linarith)
  set α : ℝ := (m - mc) / (m - mc / 2)
  set β : ℝ := (mc / 2) / (m - mc / 2)
  have hden : 0 < m - mc / 2 := by linarith
  have hα : 0 < α := div_pos (by linarith) hden
  have hβ : 0 < β := div_pos (by linarith) hden
  have hαβ : α + β = 1 := by
    simp only [α, β]
    rw [← add_div, div_eq_one_iff_eq hden.ne']; ring
  have hcomb : α * (mc / 2) + β * m = mc := by
    simp only [α, β]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden.ne']; ring
  have hstrict := (phaseH_strictConcaveOn hu).2 (by linarith : 0 < mc / 2) hm_pos
    (by linarith) hα hβ hαβ
  have hmc_zero : phaseH u mc = 0 := phaseH_critMean hu
  simp only [smul_eq_mul, hcomb, hmc_zero] at hstrict
  nlinarith

theorem critPhase_eq_packJ_dgB {u : ℝ} (hu : 0 < u) :
    critPhase u = packJ u (dgB u (critPhase u)) := by
  have hmc := critMean_mem_Ioo hu
  have hsub := sub_packJ_dgB_eq_phaseH hu (show critPhase u < u by unfold critPhase; linarith [hmc.1])
  have hrew : u - critPhase u = critMean u := by unfold critPhase; ring
  rw [hrew, phaseH_critMean hu] at hsub
  linarith

theorem existsUnique_critPhase {u : ℝ} (hu : 0 < u) :
    ∃! x_c : ℝ, x_c ∈ Ioo (0 : ℝ) u ∧ x_c = packJ u (dgB u x_c) := by
  refine ⟨critPhase u, ⟨?_, critPhase_eq_packJ_dgB hu⟩, ?_⟩
  · have hmc := critMean_mem_Ioo hu
    unfold critPhase; exact ⟨by linarith [hmc.2], by linarith [hmc.1]⟩
  · intro x ⟨hx, hxeq⟩
    have hph : phaseH u (u - x) = 0 := by
      rw [← sub_packJ_dgB_eq_phaseH hu hx.2]; linarith
    have hm_eq : u - x = critMean u :=
      (existsUnique_critMean hu).unique ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, hph⟩
        (critMean_spec hu)
    unfold critPhase; linarith

/-- **Theorem 1(2):** For every `u > 0`, `0 < x_c(u) < min(1, u)`. -/
theorem critPhase_bounds {u : ℝ} (hu : 0 < u) :
    0 < critPhase u ∧ critPhase u < min 1 u := by
  have hmc := critMean_mem_Ioo hu
  have hx0 : 0 < critPhase u := by unfold critPhase; linarith [hmc.2]
  have hxu : critPhase u < u := by unfold critPhase; linarith [hmc.1]
  refine ⟨hx0, lt_min ?_ hxu⟩
  by_cases hu1 : u ≤ 1
  · linarith
  · push Not at hu1
    have hpos : 0 < phaseH u (u - 1) := phaseH_sub_one_pos hu1
    have hlt : u - 1 < critMean u := by
      by_contra h; push Not at h
      rcases eq_or_lt_of_le h with heq | hgt
      · rw [← heq, phaseH_critMean hu] at hpos; linarith
      · linarith [phaseH_neg_of_gt_critMean hu hgt]
    unfold critPhase; linarith

/-! #### Theorem 1(3): Jammed endpoint `m_*` and `x_1(u)` for `0 < u < 1` -/

/-- The jammed-endpoint equation `g_u(m) = 1 - m + u log m`. -/
noncomputable def jamG (u m : ℝ) : ℝ := 1 - m + u * Real.log m

theorem hasDerivAt_jamG {u m : ℝ} (hm : 0 < m) :
    HasDerivAt (jamG u) (u / m - 1) m := by
  have d1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) m := by
    simpa using (hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id m)
  have d2 : HasDerivAt (fun v : ℝ => u * Real.log v) (u * m⁻¹) m :=
    (Real.hasDerivAt_log hm.ne').const_mul u
  change HasDerivAt (fun v : ℝ => 1 - v + u * Real.log v) (u / m - 1) m
  convert d1.fun_add d2 using 1
  field_simp [hm.ne']; ring

theorem jamG_strictMonoOn (u : ℝ) : StrictMonoOn (jamG u) (Ioc 0 u) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 u)
  · exact fun m hm => (hasDerivAt_jamG hm.1).continuousAt.continuousWithinAt
  · intro m hm
    rw [interior_Ioc] at hm
    rw [(hasDerivAt_jamG hm.1).deriv]
    have hgt : 1 < u / m := (one_lt_div hm.1).mpr hm.2
    linarith

theorem existsUnique_jamMean {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∃! m : ℝ, m ∈ Ioo (0 : ℝ) u ∧ jamG u m = 0 := by
  let m₀ : ℝ := Real.exp (-2 / u)
  have hm₀_pos : 0 < m₀ := Real.exp_pos _
  have hm₀_lt_u : m₀ < u := by
    have h1 : 1 / u < Real.exp (2 / u) := by
      have h := Real.add_one_le_exp (2 / u)
      have h2 : 1 / u < 2 / u := div_lt_div_of_pos_right (by norm_num) hu0
      linarith
    have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-2 / u))
    have hcancel : Real.exp (2 / u) * Real.exp (-2 / u) = 1 := by
      rw [← Real.exp_add]; simp [neg_div]
    rw [hcancel] at hmul
    have h2 : Real.exp (-2 / u) / u < 1 := by
      have heq : 1 / u * Real.exp (-2 / u) = Real.exp (-2 / u) / u := by ring
      linarith
    exact (div_lt_one hu0).mp h2
  have hg₀ : jamG u m₀ < 0 := by
    simp only [jamG, m₀, Real.log_exp]
    have hmul : u * (-2 / u) = -2 := by field_simp [hu0.ne']
    rw [hmul]; linarith [Real.exp_pos (-2 / u)]
  have hgu : 0 < jamG u u := by
    unfold jamG
    have hlt : Real.log (1 / u) < 1 / u - 1 :=
      Real.log_lt_sub_one_of_pos (one_div_pos.mpr hu0)
        (ne_of_gt ((one_lt_div hu0).mpr hu1))
    rw [Real.log_div one_ne_zero hu0.ne', Real.log_one, zero_sub] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hu0
    have hcancel : u * (1 / u - 1) = 1 - u := by field_simp [hu0.ne']
    linarith
  have hsub : Icc m₀ u ⊆ Ioc 0 u := fun w hw => ⟨lt_of_lt_of_le hm₀_pos hw.1, hw.2⟩
  have hcont : ContinuousOn (jamG u) (Icc m₀ u) :=
    fun w hw => (hasDerivAt_jamG (hsub hw).1).continuousAt.continuousWithinAt
  obtain ⟨m, hm_Icc, hmg⟩ := intermediate_value_Icc hm₀_lt_u.le hcont ⟨hg₀.le, hgu.le⟩
  have hm_pos : 0 < m := lt_of_lt_of_le hm₀_pos hm_Icc.1
  have hm_lt : m < u := lt_of_le_of_ne hm_Icc.2 (fun h => by rw [h] at hmg; linarith)
  refine ⟨m, ⟨⟨hm_pos, hm_lt⟩, hmg⟩, ?_⟩
  intro y ⟨hy, hyg⟩
  exact (jamG_strictMonoOn u).injOn ⟨hy.1, hy.2.le⟩ ⟨hm_pos, hm_lt.le⟩ (hyg.trans hmg.symm)

/-- Jammed endpoint `m_*(u) ∈ (0, u)` for `0 < u < 1`. -/
noncomputable def jamMean (u : ℝ) : ℝ :=
  if h : 0 < u ∧ u < 1 then (existsUnique_jamMean h.1 h.2).exists.choose else 0

/-- Jammed critical phase `x_1(u) = u - m_*(u)` for `0 < u < 1`. -/
noncomputable def jamPhase (u : ℝ) : ℝ := u - jamMean u

theorem jamMean_spec {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    jamMean u ∈ Ioo (0 : ℝ) u ∧ jamG u (jamMean u) = 0 := by
  have h : 0 < u ∧ u < 1 := ⟨hu0, hu1⟩
  simp only [jamMean, h]
  exact (existsUnique_jamMean hu0 hu1).exists.choose_spec

theorem jamMean_mem_Ioo {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    jamMean u ∈ Ioo (0 : ℝ) u := (jamMean_spec hu0 hu1).1

theorem u_mul_psi_jamMean {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u * psi (jamMean u) = jamMean u := by
  have hspec := jamMean_spec hu0 hu1
  set ms := jamMean u
  have hms0 : 0 < ms := hspec.1.1
  have hms1 : ms < 1 := hspec.1.2.trans hu1
  rw [psi_eq_of_mem_Ioo hms0 hms1, Real.log_div one_ne_zero hms0.ne', Real.log_one, zero_sub]
  have heq : -u * Real.log ms = 1 - ms := by
    have h := hspec.2; unfold jamG at h; linarith
  have h1ms : 1 - ms ≠ 0 := by linarith
  calc
    u * (ms * -Real.log ms / (1 - ms)) = ms * (-u * Real.log ms) / (1 - ms) := by ring
    _ = ms * (1 - ms) / (1 - ms) := by rw [heq]
    _ = ms := by field_simp [h1ms]

theorem critMean_lt_jamMean {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    critMean u < jamMean u := by
  have hms := jamMean_mem_Ioo hu0 hu1
  have hms1 : jamMean u < 1 := hms.2.trans hu1
  have hT_lt : tailT u (jamMean u) < jamMean u := (tailT_geometric_sandwich hu0 hms.1).2
  have hT_mem := tailT_mem_Ioo hu0 hms.1
  have hpsi_lt : psi (tailT u (jamMean u)) < psi (jamMean u) :=
    psi_strictMonoOn hT_mem ⟨hms.1, hms1⟩ hT_lt
  have hh_neg : phaseH u (jamMean u) < 0 := by
    unfold phaseH
    have hu_psi := u_mul_psi_jamMean hu0 hu1
    nlinarith
  by_contra h; push Not at h
  rcases eq_or_lt_of_le h with heq | hlt
  · rw [heq, phaseH_critMean hu0] at hh_neg; linarith
  · linarith [phaseH_pos_of_lt_critMean hu0 hms.1 hlt]

theorem priceK_one_sub_jamMean {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    priceK u (1 - jamMean u) = 1 - u + jamPhase u := by
  have hspec := jamMean_spec hu0 hu1
  unfold priceK jamPhase
  have hsub : 1 - (1 - jamMean u) = jamMean u := by ring
  rw [hsub]
  have h := hspec.2; unfold jamG at h; linarith

theorem packJ_one_sub_jamMean {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    packJ u (1 - jamMean u) = jamPhase u := by
  have hms := jamMean_mem_Ioo hu0 hu1
  rw [packJ_one_sub_eq hms.1 (hms.2.trans hu1)]
  have h := u_mul_psi_jamMean hu0 hu1
  unfold jamPhase; linarith

/-- **Theorem 1(3):** For `0 < u < 1`, `0 < x_1(u) < min(u, 1 - u)` and `x_1(u) < x_c(u)`. -/
theorem jamPhase_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < jamPhase u ∧ jamPhase u < min u (1 - u) ∧ jamPhase u < critPhase u := by
  have hms := jamMean_mem_Ioo hu0 hu1
  have hms1 : jamMean u < 1 := hms.2.trans hu1
  have hK := priceK_one_sub_jamMean hu0 hu1
  have hJ := packJ_one_sub_jamMean hu0 hu1
  have h2JK := two_mul_packJ_lt_priceK hu0 (show 0 < 1 - jamMean u by linarith [hms1])
    (show 1 - jamMean u < 1 by linarith [hms.1])
  rw [hJ, hK] at h2JK
  have hlt_c := critMean_lt_jamMean hu0 hu1
  refine ⟨by unfold jamPhase; linarith [hms.2],
          lt_min (by unfold jamPhase; linarith [hms.1]) (by linarith),
          by unfold jamPhase critPhase; linarith⟩

/-! #### Theorem 1(4): Small-`u` asymptotics `m_*(u), m_c(u) ~ exp (-1 / u)` as `u → 0⁺` -/

lemma exp_neg_inv_div_tendsto_zero :
    Tendsto (fun u : ℝ => Real.exp (-1 / u) / u) (𝓝[>] 0) (𝓝 0) := by
  have hle2 : ∀ u : ℝ, 0 < u → Real.exp (-1 / u) / u ≤ 2 * u := by
    intro u hu
    have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 1 / u by positivity) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    have hsq : (1 / u) ^ 2 / 2 ≤ Real.exp (1 / u) := by
      have h1 : 0 ≤ u⁻¹ := inv_nonneg.mpr hu.le
      have h2 : (1 / u) ^ 2 / 2 = (u ^ 2)⁻¹ / 2 := by rw [one_div, inv_pow]
      have h3 : Real.exp (1 / u) = Real.exp u⁻¹ := by rw [one_div]
      linarith
    have hmul : Real.exp (-1 / u) * ((1 / u) ^ 2 / 2) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-1 / u)).le
      have hcancel : Real.exp (-1 / u) * Real.exp (1 / u) = 1 := by
        rw [← Real.exp_add]; simp [neg_div]
      linarith
    rw [div_le_iff₀ hu]
    have hid : Real.exp (-1 / u) * ((1 / u) ^ 2 / 2) = Real.exp (-1 / u) / (2 * u ^ 2) := by
      field_simp [hu.ne']
    rw [hid, div_le_one (by positivity)] at hmul
    linarith
  have h2u : Tendsto (fun u : ℝ => 2 * u) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun u : ℝ => (2 : ℝ) * u) (𝓝 0) (𝓝 ((2 : ℝ) * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2u ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact div_nonneg (Real.exp_pos _).le hu.le
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact hle2 u hu

/-- **Theorem 1(4a):** `m_*(u) / exp(-1 / u) → 1` as `u → 0⁺`. -/
theorem tendsto_jamMean_div_exp :
    Tendsto (fun u : ℝ => jamMean u / Real.exp (-1 / u)) (𝓝[>] 0) (𝓝 1) := by
  have hbound : ∀ u ∈ Ioo (0 : ℝ) 1,
      1 ≤ jamMean u / Real.exp (-1 / u) ∧
      jamMean u / Real.exp (-1 / u) ≤ Real.exp (Real.exp 1 * (Real.exp (-1 / u) / u)) := by
    intro u hu
    have hspec := jamMean_spec hu.1 hu.2
    set ms := jamMean u
    have hms0 : 0 < ms := hspec.1.1
    have hmsu : ms < u := hspec.1.2
    have hlog : Real.log ms = -(1 - ms) / u := by
      have h := hspec.2; unfold jamG at h
      exact (eq_div_iff hu.1.ne').mpr (by linarith)
    have hms_eq : ms = Real.exp (-(1 - ms) / u) := by
      rw [← hlog, Real.exp_log hms0]
    have hratio : ms / Real.exp (-1 / u) = Real.exp (ms / u) := by
      conv_lhs => rw [hms_eq]
      rw [← Real.exp_sub]; congr 1; field_simp [hu.1.ne']; ring
    rw [hratio]
    constructor
    · exact Real.one_le_exp (div_nonneg hms0.le hu.1.le)
    · apply Real.exp_le_exp.mpr
      have hms_le : ms ≤ Real.exp 1 * Real.exp (-1 / u) := by
        rw [hms_eq, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : -(1 - ms) / u = -1 / u + ms / u := by field_simp [hu.1.ne']; ring
        have h2 : ms / u < 1 := (div_lt_one hu.1).mpr hmsu
        linarith
      calc
        ms / u ≤ (Real.exp 1 * Real.exp (-1 / u)) / u := div_le_div_of_nonneg_right hms_le hu.1.le
        _ = Real.exp 1 * (Real.exp (-1 / u) / u) := by ring
  have hupper : Tendsto (fun u : ℝ => Real.exp (Real.exp 1 * (Real.exp (-1 / u) / u)))
      (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun u : ℝ => Real.exp 1 * (Real.exp (-1 / u) / u)) (𝓝[>] 0) (𝓝 0) := by
      simpa using exp_neg_inv_div_tendsto_zero.const_mul (Real.exp 1)
    have hc := (Real.continuous_exp.tendsto 0).comp h0
    simpa [Function.comp_def] using hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
    exact (hbound u hu).1
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
    exact (hbound u hu).2

/-- **Theorem 1(4b):** `m_c(u) / exp(-1 / u) → 1` as `u → 0⁺`. -/
theorem tendsto_critMean_div_exp :
    Tendsto (fun u : ℝ => critMean u / Real.exp (-1 / u)) (𝓝[>] 0) (𝓝 1) := by
  have hbound : ∀ u ∈ Ioo (0 : ℝ) 1,
      Real.exp (-Real.exp 1 * (Real.exp (-1 / u) / u)) ≤ critMean u / Real.exp (-1 / u) ∧
      critMean u / Real.exp (-1 / u) ≤ Real.exp (2 * Real.exp 1 * (Real.exp (-1 / u) / u)) := by
    intro u hu
    set mc := critMean u
    have hmc0 : 0 < mc := (critMean_mem_Ioo hu.1).1
    have hmc_lt_ms : mc < jamMean u := critMean_lt_jamMean hu.1 hu.2
    have hms_le : jamMean u ≤ Real.exp 1 * Real.exp (-1 / u) := by
      have hspec := jamMean_spec hu.1 hu.2
      have hlog : Real.log (jamMean u) = -(1 - jamMean u) / u := by
        have h := hspec.2; unfold jamG at h; exact (eq_div_iff hu.1.ne').mpr (by linarith)
      rw [← Real.exp_log hspec.1.1, hlog, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : -(1 - jamMean u) / u = -1 / u + jamMean u / u := by field_simp [hu.1.ne']; ring
      have h2 : jamMean u / u < 1 := (div_lt_one hu.1).mpr hspec.1.2
      linarith
    have hmc_le : mc ≤ Real.exp 1 * Real.exp (-1 / u) := hmc_lt_ms.le.trans hms_le
    set Tc := tailT u mc
    have hT_mem := tailT_mem_Ioo hu.1 hmc0
    have hsand := tailT_geometric_sandwich hu.1 hmc0
    -- From phaseH u mc = 0: u * Tc * log(1/Tc) / (1 - Tc) = mc
    have hroot : u * Real.log (1 / Tc) = (mc / Tc) * (1 - Tc) := by
      have hh := phaseH_critMean hu.1
      unfold phaseH at hh
      rw [psi_eq_of_mem_Ioo hT_mem.1 hT_mem.2] at hh
      have h1T : 1 - Tc ≠ 0 := by linarith [hT_mem.2]
      have hTcne : Tc ≠ 0 := hT_mem.1.ne'
      have hmul : u * (Tc * Real.log (1 / Tc)) = mc * (1 - Tc) := by
        have h1 : u * (Tc * Real.log (1 / Tc) / (1 - Tc)) = mc := by linarith
        rw [mul_div_assoc'] at h1
        exact (div_eq_iff h1T).mp h1
      calc
        u * Real.log (1 / Tc) = (u * (Tc * Real.log (1 / Tc))) / Tc := by
          field_simp [hTcne]
        _ = (mc * (1 - Tc)) / Tc := by rw [hmul]
        _ = (mc / Tc) * (1 - Tc) := by ring
    have hdecomp : u * Real.log (1 / mc) = (mc / Tc) * (1 - Tc) + u * Real.log (Tc / mc) := by
      have hlog : Real.log (1 / mc) = Real.log (1 / Tc) + Real.log (Tc / mc) := by
        rw [← Real.log_mul (one_div_pos.mpr hT_mem.1).ne' (div_pos hT_mem.1 hmc0).ne']
        congr 1; field_simp [hT_mem.1.ne', hmc0.ne']
      rw [hlog, mul_add, hroot]
    have hrat_gt1 : 1 < mc / Tc := (one_lt_div hT_mem.1).mpr hsand.2
    have hrat_lt : mc / Tc < 1 + mc := by
      rw [div_lt_iff₀ hT_mem.1]
      have h := (div_lt_iff₀ (show 0 < 1 + mc by linarith)).mp hsand.1
      linarith
    -- Upper bound on u * log (1 / mc): ≤ 1 + mc
    have hu_log_le : u * Real.log (1 / mc) ≤ 1 + mc := by
      have hlog_neg : Real.log (Tc / mc) < 0 :=
        Real.log_neg (div_pos hT_mem.1 hmc0) ((div_lt_one hmc0).mpr hsand.2)
      have h1 : (mc / Tc) * (1 - Tc) ≤ 1 + mc := by nlinarith [hT_mem.1, hT_mem.2]
      have h2 : u * Real.log (Tc / mc) < 0 := mul_neg_of_pos_of_neg hu.1 hlog_neg
      linarith
    -- Lower bound on u * log (1 / mc): ≥ 1 - (1 + u) * mc
    have hu_log_ge : 1 - (1 + u) * mc ≤ u * Real.log (1 / mc) := by
      have h1 : 1 - mc ≤ (mc / Tc) * (1 - Tc) := by nlinarith [hsand.2, hT_mem.2]
      have h2 : -mc ≤ Real.log (Tc / mc) := by
        have hinv : 1 / (1 + mc) < Tc / mc := by
          rw [div_lt_div_iff₀ (by linarith) hmc0]
          have h := (div_lt_iff₀ (by linarith : 0 < 1 + mc)).mp hsand.1
          linarith
        have hl1 : Real.log (1 / (1 + mc)) < Real.log (Tc / mc) :=
          Real.log_lt_log (by positivity) hinv
        have hl2 : Real.log (1 + mc) ≤ mc := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + mc by linarith); linarith
        rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub] at hl1
        linarith
      have h3 : u * (-mc) ≤ u * Real.log (Tc / mc) := mul_le_mul_of_nonneg_left h2 hu.1.le
      linarith
    -- Convert to ratio mc / exp (-1 / u) = exp (1 / u - log (1 / mc))
    have hratio : mc / Real.exp (-1 / u) = Real.exp (1 / u - Real.log (1 / mc)) := by
      have hmc_exp : mc = Real.exp (-Real.log (1 / mc)) := by
        rw [Real.log_div one_ne_zero hmc0.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hmc0]
      conv_lhs => rw [hmc_exp]
      rw [← Real.exp_sub]; congr 1; ring
    rw [hratio]
    constructor
    · apply Real.exp_le_exp.mpr
      have h1 : Real.log (1 / mc) - 1 / u ≤ mc / u := by
        have h := (div_le_div_iff_of_pos_right hu.1).mpr hu_log_le
        have hl : u * Real.log (1 / mc) / u = Real.log (1 / mc) := by field_simp [hu.1.ne']
        have hr : (1 + mc) / u = 1 / u + mc / u := add_div _ _ _
        linarith
      have h2 : mc / u ≤ Real.exp 1 * (Real.exp (-1 / u) / u) := by
        calc mc / u ≤ (Real.exp 1 * Real.exp (-1 / u)) / u := div_le_div_of_nonneg_right hmc_le hu.1.le
        _ = Real.exp 1 * (Real.exp (-1 / u) / u) := by ring
      linarith
    · apply Real.exp_le_exp.mpr
      have h1 : 1 / u - Real.log (1 / mc) ≤ (1 + u) * mc / u := by
        have h := (div_le_div_iff_of_pos_right hu.1).mpr hu_log_ge
        have hr : u * Real.log (1 / mc) / u = Real.log (1 / mc) := by field_simp [hu.1.ne']
        have hl : (1 - (1 + u) * mc) / u = 1 / u - (1 + u) * mc / u := sub_div _ _ _
        linarith
      have h2 : (1 + u) * mc / u ≤ 2 * Real.exp 1 * (Real.exp (-1 / u) / u) := by
        have h1u : (1 + u) * mc ≤ 2 * (Real.exp 1 * Real.exp (-1 / u)) := by nlinarith [hu.2]
        calc
          (1 + u) * mc / u ≤ 2 * (Real.exp 1 * Real.exp (-1 / u)) / u :=
            div_le_div_of_nonneg_right h1u hu.1.le
          _ = 2 * Real.exp 1 * (Real.exp (-1 / u) / u) := by ring
      linarith
  have hlo : Tendsto (fun u : ℝ => Real.exp (-Real.exp 1 * (Real.exp (-1 / u) / u)))
      (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun u : ℝ => -Real.exp 1 * (Real.exp (-1 / u) / u)) (𝓝[>] 0) (𝓝 0) := by
      simpa using exp_neg_inv_div_tendsto_zero.const_mul (-Real.exp 1)
    have hc := (Real.continuous_exp.tendsto 0).comp h0
    simpa [Function.comp_def] using hc
  have hhi : Tendsto (fun u : ℝ => Real.exp (2 * Real.exp 1 * (Real.exp (-1 / u) / u)))
      (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun u : ℝ => 2 * Real.exp 1 * (Real.exp (-1 / u) / u)) (𝓝[>] 0) (𝓝 0) := by
      simpa using exp_neg_inv_div_tendsto_zero.const_mul (2 * Real.exp 1)
    have hc := (Real.continuous_exp.tendsto 0).comp h0
    simpa [Function.comp_def] using hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
    exact (hbound u hu).1
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
    exact (hbound u hu).2

/-! ### Section 5: Theorem 2 — Telescoping, No Cascade, and No Macroscopic Wall -/

/-- Prefix cumulative mass `F(n) = ∑_{i < n} f_i` (so `F(j + 1) = F_j`). -/
def prefixF (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, f i

/-- Tail mass `T(n) = 1 - F(n)` (so `T(0) = 1` and `T(j + 1) = T_j`). -/
def tailMass (f : ℕ → ℝ) (n : ℕ) : ℝ := 1 - prefixF f n

/-- Shifted conditional mean `M(n) = (∑_{k ≥ 0} k f_{n+k}) / T(n)` given `i ≥ n`. -/
noncomputable def resMean (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) * f (n + k)) / tailMass f n

/-- Prefix first-moment constraint slack `∑_{i < n} f_i (x + i) - u I(F(n))`.
For `n = j + 1`, this is `∑_{i ≤ j} f_i (x + i) - u I(F_j)`. -/
noncomputable def prefixSlack (u x : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) - u * packI (prefixF f n)

/-- Normalized prefix slack `a(n) = u (1 + log (1 / T(n))) - x - n - M(n)`.
For `n = 0`, `a(0) = a_{-1} = 0`; for `n = j + 1`, `a(j + 1) = a_j`. -/
noncomputable def prefixA (u x : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  u * (1 + Real.log (1 / tailMass f n)) - x - (n : ℝ) - resMean f n

theorem prefixF_zero (f : ℕ → ℝ) : prefixF f 0 = 0 := by simp [prefixF]

theorem tailMass_zero (f : ℕ → ℝ) : tailMass f 0 = 1 := by simp [tailMass, prefixF]

theorem prefixF_succ (f : ℕ → ℝ) (n : ℕ) : prefixF f (n + 1) = prefixF f n + f n :=
  Finset.sum_range_succ f n

theorem tailMass_eq_tsum {f : ℕ → ℝ} (hf : Summable f) (h1 : ∑' i : ℕ, f i = 1) (n : ℕ) :
    tailMass f n = ∑' k : ℕ, f (n + k) := by
  have hsplit := hf.sum_add_tsum_nat_add n
  rw [h1] at hsplit
  have hcomm : (∑' k : ℕ, f (k + n)) = ∑' k : ℕ, f (n + k) := by
    congr 1; funext k; rw [add_comm]
  unfold tailMass prefixF
  linarith

/-- Exact factorization `prefixSlack u x f n = tailMass f n * prefixA u x f n` for any
probability distribution `f` with mean `u - x` and positive tail mass `T(n) > 0`. -/
theorem prefixSlack_eq_tailMass_mul_prefixA {u x : ℝ} {f : ℕ → ℝ}
    (hf : Summable f) (hjf : Summable (fun i : ℕ => (i : ℝ) * f i))
    (h1 : ∑' i : ℕ, f i = 1) (hmean : ∑' i : ℕ, (i : ℝ) * f i = u - x)
    {n : ℕ} (hT : 0 < tailMass f n) :
    prefixSlack u x f n = tailMass f n * prefixA u x f n := by
  have htail : ∑' k : ℕ, f (n + k) = tailMass f n := (tailMass_eq_tsum hf h1 n).symm
  have hsf : Summable (fun k : ℕ => f (n + k)) := hf.comp_injective (add_right_injective n)
  have hsjf : Summable (fun k : ℕ => ((n + k : ℕ) : ℝ) * f (n + k)) :=
    hjf.comp_injective (add_right_injective n)
  have hskf : Summable (fun k : ℕ => (k : ℝ) * f (n + k)) := by
    have hrew : (fun k : ℕ => (k : ℝ) * f (n + k)) =
        fun k : ℕ => ((n + k : ℕ) : ℝ) * f (n + k) - (n : ℝ) * f (n + k) := by
      funext k; push_cast; ring
    rw [hrew]; exact hsjf.sub (hsf.mul_left _)
  -- Split the first moment ∑ i * f i into prefix (< n) and tail (≥ n)
  have hsplit_m := hjf.sum_add_tsum_nat_add n
  rw [hmean] at hsplit_m
  have htail_m : (∑' k : ℕ, ((k + n : ℕ) : ℝ) * f (k + n)) =
      tailMass f n * ((n : ℝ) + resMean f n) := by
    have hcomm : (∑' k : ℕ, ((k + n : ℕ) : ℝ) * f (k + n)) =
        ∑' k : ℕ, ((n + k : ℕ) : ℝ) * f (n + k) := by
      congr 1; funext k; rw [add_comm]
    rw [hcomm]
    have hrew : (fun k : ℕ => ((n + k : ℕ) : ℝ) * f (n + k)) =
        fun k : ℕ => (n : ℝ) * f (n + k) + (k : ℝ) * f (n + k) := by
      funext k; push_cast; ring
    rw [hrew, Summable.tsum_add (hsf.mul_left _) hskf, tsum_mul_left, htail]
    unfold resMean
    field_simp [hT.ne']
  have hpref_m : ∑ i ∈ Finset.range n, (i : ℝ) * f i =
      (u - x) - tailMass f n * ((n : ℝ) + resMean f n) := by
    linarith
  have hpref_lin : ∑ i ∈ Finset.range n, f i * (x + (i : ℝ)) =
      x * prefixF f n + ∑ i ∈ Finset.range n, (i : ℝ) * f i := by
    have hrew : (fun i : ℕ => f i * (x + (i : ℝ))) =
        fun i : ℕ => x * f i + (i : ℝ) * f i := by funext i; ring
    rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hI_eq : packI (prefixF f n) =
      1 - tailMass f n - tailMass f n * Real.log (1 / tailMass f n) := by
    unfold packI
    have h1sub : 1 - prefixF f n = tailMass f n := rfl
    have hF_eq : prefixF f n = 1 - tailMass f n := by unfold tailMass; ring
    rw [h1sub, Real.log_div one_ne_zero hT.ne', Real.log_one, zero_sub, hF_eq]
    ring
  unfold prefixSlack prefixA
  rw [hpref_lin, hpref_m, hI_eq]
  have hF_eq : prefixF f n = 1 - tailMass f n := by unfold tailMass; ring
  rw [hF_eq]; ring

theorem prefixA_zero {u x : ℝ} {f : ℕ → ℝ} (hmean : ∑' i : ℕ, (i : ℝ) * f i = u - x) :
    prefixA u x f 0 = 0 := by
  unfold prefixA resMean
  rw [tailMass_zero]
  simp only [Nat.cast_zero, zero_add, div_one, Real.log_one, add_zero, mul_one, sub_zero]
  linarith

/-- Recurrence `M(n) = (T(n + 1) / T(n)) * (1 + M(n + 1))`. -/
theorem resMean_recurrence {f : ℕ → ℝ}
    (hf : Summable f) (hjf : Summable (fun i : ℕ => (i : ℝ) * f i))
    (h1 : ∑' i : ℕ, f i = 1) {n : ℕ}
    (hTn : 0 < tailMass f n) (hTn1 : 0 < tailMass f (n + 1)) :
    resMean f n = (tailMass f (n + 1) / tailMass f n) * (1 + resMean f (n + 1)) := by
  have hsf : Summable (fun k : ℕ => f (n + k)) := hf.comp_injective (add_right_injective n)
  have hsjf : Summable (fun k : ℕ => ((n + k : ℕ) : ℝ) * f (n + k)) :=
    hjf.comp_injective (add_right_injective n)
  have hskf : Summable (fun k : ℕ => (k : ℝ) * f (n + k)) := by
    have hrew : (fun k : ℕ => (k : ℝ) * f (n + k)) =
        fun k : ℕ => ((n + k : ℕ) : ℝ) * f (n + k) - (n : ℝ) * f (n + k) := by
      funext k; push_cast; ring
    rw [hrew]; exact hsjf.sub (hsf.mul_left _)
  have hsf1 : Summable (fun k : ℕ => f (n + 1 + k)) :=
    hf.comp_injective (add_right_injective (n + 1))
  have hsjf1 : Summable (fun k : ℕ => ((n + 1 + k : ℕ) : ℝ) * f (n + 1 + k)) :=
    hjf.comp_injective (add_right_injective (n + 1))
  have hskf1 : Summable (fun k : ℕ => (k : ℝ) * f (n + 1 + k)) := by
    have hrew : (fun k : ℕ => (k : ℝ) * f (n + 1 + k)) =
        fun k : ℕ => ((n + 1 + k : ℕ) : ℝ) * f (n + 1 + k) - ((n + 1 : ℕ) : ℝ) * f (n + 1 + k) := by
      funext k; push_cast; ring
    rw [hrew]; exact hsjf1.sub (hsf1.mul_left _)
  have hsplit := hskf.tsum_eq_zero_add
  have h0 : ((0 : ℕ) : ℝ) * f (n + 0) = 0 := by simp
  have hshift : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * f (n + (k + 1))) =
      tailMass f (n + 1) + ∑' k : ℕ, (k : ℝ) * f (n + 1 + k) := by
    have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * f (n + (k + 1))) =
        fun k : ℕ => f (n + 1 + k) + (k : ℝ) * f (n + 1 + k) := by
      funext k
      have hidx : n + (k + 1) = n + 1 + k := by omega
      rw [hidx]; push_cast; ring
    rw [hrew, Summable.tsum_add hsf1 hskf1, ← tailMass_eq_tsum hf h1 (n + 1)]
  rw [h0, zero_add, hshift] at hsplit
  unfold resMean
  rw [hsplit]
  field_simp [hTn.ne', hTn1.ne']

/-- General telescoping increment:
`a(n + 1) - a(n) = u log(1/ρ) - ((1 - ρ) / ρ) * M(n)` where `ρ = T(n + 1) / T(n)`. -/
theorem prefixA_succ_sub_general {u x : ℝ} {f : ℕ → ℝ}
    (hf : Summable f) (hjf : Summable (fun i : ℕ => (i : ℝ) * f i))
    (h1 : ∑' i : ℕ, f i = 1) {n : ℕ}
    (hTn : 0 < tailMass f n) (hTn1 : 0 < tailMass f (n + 1)) :
    prefixA u x f (n + 1) - prefixA u x f n =
      u * Real.log (1 / (tailMass f (n + 1) / tailMass f n)) -
        ((1 - tailMass f (n + 1) / tailMass f n) / (tailMass f (n + 1) / tailMass f n)) *
          resMean f n := by
  set ρ := tailMass f (n + 1) / tailMass f n
  have hρ : 0 < ρ := div_pos hTn1 hTn
  have hrec := resMean_recurrence hf hjf h1 hTn hTn1
  have hM1 : resMean f (n + 1) = resMean f n / ρ - 1 := by
    have h1' : resMean f n / ρ = 1 + resMean f (n + 1) := by
      rw [hrec, mul_div_cancel_left₀ _ hρ.ne']
    linarith
  have hlog : Real.log (1 / tailMass f (n + 1)) - Real.log (1 / tailMass f n) =
      Real.log (1 / ρ) := by
    rw [← Real.log_div (one_div_pos.mpr hTn1).ne' (one_div_pos.mpr hTn).ne']
    congr 1; simp only [ρ]; field_simp [hTn.ne', hTn1.ne']
  unfold prefixA
  push_cast
  have hdiff : u * (1 + Real.log (1 / tailMass f (n + 1))) - x - ((n : ℝ) + 1) - resMean f (n + 1) -
      (u * (1 + Real.log (1 / tailMass f n)) - x - (n : ℝ) - resMean f n) =
      u * (Real.log (1 / tailMass f (n + 1)) - Real.log (1 / tailMass f n)) -
        1 - resMean f (n + 1) + resMean f n := by ring
  rw [hdiff, hlog, hM1]
  field_simp [hρ.ne']; ring

/-! #### Specialization to the discrete Gaussian `P_{u, u - x}` and Theorem 2(1) -/

theorem dgP_tailMass_eq {u m : ℝ} (hu : 0 < u) (n : ℕ) :
    tailMass (dgP u m) n =
      dgWeight u (dgTilt u m) n * dgZ u (dgTilt u m - 2 * (n : ℝ) / u) / dgZ u (dgTilt u m) := by
  set z := dgTilt u m
  change tailMass (dgProb u z) n = dgWeight u z n * dgZ u (z - 2 * (n : ℝ) / u) / dgZ u z
  rw [tailMass_eq_tsum (summable_dgProb hu z) (tsum_dgProb hu z) n]
  have hrew : (fun k : ℕ => dgProb u z (n + k)) =
      fun k : ℕ => (dgWeight u z n / dgZ u z) * dgWeight u (z - 2 * (n : ℝ) / u) k := by
    funext k; unfold dgProb
    rw [dgWeight_add_shift u z n k]; ring
  rw [hrew, tsum_mul_left]
  unfold dgZ; ring

theorem dgP_tailMass_pos {u m : ℝ} (hu : 0 < u) (n : ℕ) : 0 < tailMass (dgP u m) n := by
  rw [dgP_tailMass_eq hu n]
  exact div_pos (mul_pos (dgWeight_pos _ _ _) (dgZ_pos hu _)) (dgZ_pos hu _)

theorem dgP_resMean_eq {u m : ℝ} (hu : 0 < u) (n : ℕ) :
    resMean (dgP u m) n = dgMean u (dgTilt u m - 2 * (n : ℝ) / u) := by
  set z := dgTilt u m
  unfold resMean
  rw [dgP_tailMass_eq hu n]
  have hrew : (fun k : ℕ => (k : ℝ) * dgP u m (n + k)) =
      fun k : ℕ => (dgWeight u z n / dgZ u z) * ((k : ℝ) * dgWeight u (z - 2 * (n : ℝ) / u) k) := by
    funext k; unfold dgP dgProb
    rw [dgWeight_add_shift u z n k]; ring
  rw [hrew, tsum_mul_left]
  change (dgWeight u z n / dgZ u z * dgM1 u (z - 2 * (n : ℝ) / u)) /
      (dgWeight u z n * dgZ u (z - 2 * (n : ℝ) / u) / dgZ u z) =
    dgM1 u (z - 2 * (n : ℝ) / u) / dgZ u (z - 2 * (n : ℝ) / u)
  have hw := (dgWeight_pos u z n).ne'
  have hZ := (dgZ_pos hu z).ne'
  have hZn := (dgZ_pos hu (z - 2 * (n : ℝ) / u)).ne'
  field_simp [hw, hZ, hZn]

theorem dgP_resMean_zero {u m : ℝ} (hu : 0 < u) (hm : 0 < m) :
    resMean (dgP u m) 0 = m := by
  rw [dgP_resMean_eq hu 0]
  simp [dgMean_dgTilt hu hm]

theorem dgP_resMean_strictAnti {u m : ℝ} (hu : 0 < u) :
    StrictAnti (resMean (dgP u m)) := by
  intro i j hij
  rw [dgP_resMean_eq hu i, dgP_resMean_eq hu j]
  apply dgMean_strictMono_z hu
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hdiv : 2 * (i : ℝ) / u < 2 * (j : ℝ) / u :=
    div_lt_div_of_pos_right (by linarith) hu
  linarith

theorem dgP_rho_eq_tailT {u m : ℝ} (hu : 0 < u) (n : ℕ) :
    tailMass (dgP u m) (n + 1) / tailMass (dgP u m) n =
      tailT u (resMean (dgP u m) n) := by
  set z := dgTilt u m
  set zn := z - 2 * (n : ℝ) / u
  have hMn_eq : resMean (dgP u m) n = dgMean u zn := dgP_resMean_eq hu n
  have hMn_pos : 0 < resMean (dgP u m) n := by rw [hMn_eq]; exact dgMean_pos hu zn
  have htilt_n : dgTilt u (resMean (dgP u m) n) = zn :=
    dgTilt_eq_of_dgMean hu hMn_pos hMn_eq.symm
  rw [tailT_eq_of_pos hMn_pos, dgP_zero_eq_inv_dgZ, htilt_n]
  have hTn_pos := dgP_tailMass_pos (m := m) hu n
  -- T(n + 1) = T(n) - f(n)
  have hstep : tailMass (dgP u m) (n + 1) = tailMass (dgP u m) n - dgP u m n := by
    unfold tailMass; rw [prefixF_succ]; ring
  rw [hstep, sub_div, div_self hTn_pos.ne']
  congr 1
  rw [dgP_tailMass_eq hu n]
  unfold dgP dgProb
  have hw := (dgWeight_pos u z n).ne'
  have hZ := (dgZ_pos hu z).ne'
  have hZn := (dgZ_pos hu zn).ne'
  change dgWeight u z n / dgZ u z / (dgWeight u z n * dgZ u zn / dgZ u z) = 1 / dgZ u zn
  field_simp [hw, hZ, hZn]

/-- **Theorem 2 (Exact Telescoping Identity):** For all `u > 0`, `x < u`, and `n : ℕ`,
`a(n + 1) - a(n) = ((1 - ρ_n) / ρ_n) * h_u(M_n)` where `ρ_n = T_u(M_n)`. -/
theorem dgP_prefixA_succ_sub {u x : ℝ} (hu : 0 < u) (n : ℕ) :
    prefixA u x (dgP u (u - x)) (n + 1) - prefixA u x (dgP u (u - x)) n =
      ((1 - tailT u (resMean (dgP u (u - x)) n)) / tailT u (resMean (dgP u (u - x)) n)) *
        phaseH u (resMean (dgP u (u - x)) n) := by
  set m := u - x
  set z := dgTilt u m
  have hgen := prefixA_succ_sub_general (u := u) (x := x)
    (summable_dgProb hu z) (summable_mul_dgProb hu z) (tsum_dgProb hu z)
    (dgP_tailMass_pos (m := m) hu n) (dgP_tailMass_pos (m := m) hu (n + 1))
  change prefixA u x (dgP u m) (n + 1) - prefixA u x (dgP u m) n =
    u * Real.log (1 / (tailMass (dgP u m) (n + 1) / tailMass (dgP u m) n)) -
      ((1 - tailMass (dgP u m) (n + 1) / tailMass (dgP u m) n) /
        (tailMass (dgP u m) (n + 1) / tailMass (dgP u m) n)) *
        resMean (dgP u m) n at hgen
  rw [hgen, dgP_rho_eq_tailT hu n]
  set Mn := resMean (dgP u m) n
  have hMn_pos : 0 < Mn := by
    rw [show Mn = dgMean u (z - 2 * (n : ℝ) / u) from dgP_resMean_eq hu n]
    exact dgMean_pos hu _
  have hT := tailT_mem_Ioo hu hMn_pos
  unfold phaseH
  rw [psi_eq_of_mem_Ioo hT.1 hT.2]
  have hTne : tailT u Mn ≠ 0 := hT.1.ne'
  have h1Tne : 1 - tailT u Mn ≠ 0 := by linarith [hT.2]
  field_simp [hTne, h1Tne]

/-- **Theorem 2(1) (Strict positivity of all prefix constraints in the free phase):**
For every `u > 0` and every `x ∈ (x_c(u), u)` (in particular `x_c(u) < x < min 1 u`),
every prefix `n ≥ 1` (i.e. every layer `j = n - 1 ≥ 0`) satisfies both `a(n) > 0` and
`∑_{i < n} P_{u, u - x}(i) (x + i) > u I(F(n))`. -/
theorem free_phase_all_prefixes_pos {u x : ℝ} (hu : 0 < u)
    (hx_lo : critPhase u < x) (hx_hi : x < u) {n : ℕ} (hn : 1 ≤ n) :
    0 < prefixA u x (dgP u (u - x)) n ∧ 0 < prefixSlack u x (dgP u (u - x)) n := by
  set m := u - x
  have hm_pos : 0 < m := by simp only [m]; linarith
  have hm_lt_mc : m < critMean u := by simp only [m]; unfold critPhase at hx_lo; linarith
  have hA_pos : ∀ k : ℕ, 1 ≤ k → 0 < prefixA u x (dgP u m) k := by
    intro k hk
    induction k with
    | zero => omega
    | succ r ih =>
      have hinc := dgP_prefixA_succ_sub (x := x) hu r
      have hMr_pos : 0 < resMean (dgP u m) r := by
        rw [dgP_resMean_eq hu r]; exact dgMean_pos hu _
      have hMr_le : resMean (dgP u m) r ≤ m := by
        have h0 := dgP_resMean_zero hu hm_pos
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · exact h0.le
        · exact ((dgP_resMean_strictAnti (m := m) hu hrpos).trans_eq h0).le
      have hh_pos : 0 < phaseH u (resMean (dgP u m) r) :=
        phaseH_pos_of_lt_critMean hu hMr_pos (hMr_le.trans_lt hm_lt_mc)
      have hT := tailT_mem_Ioo hu hMr_pos
      have hcoeff : 0 < (1 - tailT u (resMean (dgP u m) r)) / tailT u (resMean (dgP u m) r) :=
        div_pos (by linarith [hT.2]) hT.1
      have hdiff_pos : 0 < prefixA u x (dgP u m) (r + 1) - prefixA u x (dgP u m) r := by
        rw [hinc]; exact mul_pos hcoeff hh_pos
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · have hA0 : prefixA u x (dgP u m) 0 = 0 := by
          apply prefixA_zero
          change ∑' i : ℕ, (i : ℝ) * dgProb u (dgTilt u m) i = m
          rw [tsum_mul_dgProb, dgMean_dgTilt hu hm_pos]
        linarith
      · linarith [ih hrpos]
  have hAn := hA_pos n hn
  refine ⟨hAn, ?_⟩
  have hmean_f : ∑' i : ℕ, (i : ℝ) * dgP u m i = u - x := by
    change ∑' i : ℕ, (i : ℝ) * dgProb u (dgTilt u m) i = m
    rw [tsum_mul_dgProb, dgMean_dgTilt hu hm_pos]
  have hfact := prefixSlack_eq_tailMass_mul_prefixA (u := u) (x := x) (f := dgP u m)
    (summable_dgProb hu _) (summable_mul_dgProb hu _)
    (tsum_dgProb hu _) hmean_f (dgP_tailMass_pos hu n)
  rw [hfact]
  exact mul_pos (dgP_tailMass_pos hu n) hAn

/-! #### Theorem 2(2): Packed-Phase Remainder Shift and No Cascade -/

/-- Effective jammed lower endpoint: `x_1(u)` when `u < 1`, and `0` when `u ≥ 1`. -/
noncomputable def jamPhaseEff (u : ℝ) : ℝ := if u < 1 then jamPhase u else 0

/-- Remainder phase after removing the packed layer `t`: `x'(t) = J_u(t) + 1 - K_u(t)`. -/
noncomputable def remPhase (u t : ℝ) : ℝ := packJ u t + 1 - priceK u t

/-- Remainder mean `m'(t) = u - x'(t)`. -/
noncomputable def remMean (u t : ℝ) : ℝ := u - remPhase u t

theorem remPhase_eq {u t : ℝ} (ht0 : 0 < t) :
    remPhase u t = 1 + u * (1 + Real.log (1 - t) / t) := by
  unfold remPhase packJ priceK packI
  field_simp [ht0.ne']; ring

theorem remMean_eq_priceK {u t : ℝ} (ht0 : 0 < t) :
    remMean u t = priceK u t / t - 1 := by
  unfold remMean; rw [remPhase_eq ht0]; unfold priceK
  field_simp [ht0.ne']; ring

theorem remMean_eq_div_one_sub {u t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    remMean u t = (u - packJ u t) / (1 - t) - 1 := by
  rw [remMean_eq_priceK ht0]
  unfold priceK packJ packI
  have h1t : 1 - t ≠ 0 := by linarith
  field_simp [ht0.ne', h1t]; ring

theorem remPhase_lt_one {u t : ℝ} (hu : 0 < u) (ht0 : 0 < t) (ht1 : t < 1) :
    remPhase u t < 1 := by
  unfold remPhase
  linarith [packJ_lt_priceK hu ht0 ht1]

theorem remPhase_strictAntiOn {u : ℝ} (hu : 0 < u) :
    StrictAntiOn (remPhase u) (Ioo (0 : ℝ) 1) := by
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun v => 1 + u * (1 + Real.log (1 - v) / v))
        (-u * (t / (1 - t) + Real.log (1 - t)) / t ^ 2) t := by
    intro t ht
    have htne : t ≠ 0 := ht.1.ne'
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have dsub : HasDerivAt (fun v : ℝ => 1 - v) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have dlog : HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((-1) / (1 - t)) t := by
      have h := (Real.hasDerivAt_log h1t).comp t dsub
      change HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((1 - t)⁻¹ * (-1)) t at h
      convert h using 1; ring
    have hid : HasDerivAt (fun v : ℝ => v) 1 t := hasDerivAt_id t
    have dq := dlog.fun_div hid htne
    have d1 : HasDerivAt (fun v : ℝ => 1 + Real.log (1 - v) / v)
        (0 + (((-1) / (1 - t)) * t - Real.log (1 - t) * 1) / t ^ 2) t :=
      (hasDerivAt_const t (1 : ℝ)).fun_add dq
    have d2 := (hasDerivAt_const t (1 : ℝ)).fun_add (d1.const_mul u)
    convert d2 using 1
    field_simp [htne, h1t]; ring
  have hanti : StrictAntiOn (fun v => 1 + u * (1 + Real.log (1 - v) / v)) (Ioo 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hderiv t ht).deriv]
      have hpos : 0 < t / (1 - t) + Real.log (1 - t) := div_one_sub_add_log_pos ht.1 ht.2
      have hnum : -u * (t / (1 - t) + Real.log (1 - t)) < 0 := by nlinarith
      exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos ht.1)
  intro a ha b hb hab
  rw [remPhase_eq ha.1, remPhase_eq hb.1]
  exact hanti ha hb hab

/-- **Theorem 2(2a) (Packed remainder shift lands strictly in the free phase):**
For every `u > 0` and `x ∈ (jamPhaseEff u, critPhase u]`, with `t = packingRoot u x`,
the shifted phase `x' = x + 1 - K_u(t)` satisfies `x_c(u) < x' < min(1, u)`! -/
theorem remPhase_in_free_phase {u x : ℝ} (hu : 0 < u)
    (hx_lo : jamPhaseEff u < x) (hx_hi : x ≤ critPhase u) :
    critPhase u < remPhase u (packingRoot u x) ∧
      remPhase u (packingRoot u x) < min 1 u := by
  have hxc := critPhase_bounds hu
  have hx0 : 0 < x := by
    unfold jamPhaseEff at hx_lo
    split_ifs at hx_lo with hu1
    · exact (jamPhase_bounds hu hu1).1.trans hx_lo
    · exact hx_lo
  have hxu : x < u := hx_hi.trans_lt (lt_of_lt_of_le hxc.2 (min_le_right 1 u))
  set t := packingRoot u x
  have ht_spec := packingRoot_spec hu hx0 hxu
  have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ht_spec.1
  -- 1. Show remPhase u t > critPhase u
  have hgt_xc : critPhase u < remPhase u t := by
    set tc := packingRoot u (critPhase u)
    have hxc_u : critPhase u < u := lt_of_lt_of_le hxc.2 (min_le_right 1 u)
    have htc_eq_B : tc = dgB u (critPhase u) :=
      packingRoot_eq_of_packJ hu hxc.1 hxc_u (dgB_mem_Ioo hu) (critPhase_eq_packJ_dgB hu).symm
    have htc_mem : tc ∈ Ioo (0 : ℝ) 1 := packingRoot_mem_Ioo hu hxc.1 hxc_u
    -- At criticality, remMean u tc = dgMean u (dgTilt u (critMean u) - 2/u) < critMean u
    have hrem_crit : critPhase u < remPhase u tc := by
      have hm_eq : remMean u tc = dgMean u (dgTilt u (u - critPhase u) - 2 / u) := by
        rw [remMean_eq_div_one_sub htc_mem.1 htc_mem.2, packJ_packingRoot hu hxc.1 hxc_u, htc_eq_B]
        have htilt := dgTilt_shifted_at_B hu hxc_u
        have hm_shift_pos : 0 < (u - critPhase u) / (1 - dgB u (critPhase u)) - 1 := by
          have hmean_pos := dgMean_pos hu (dgTilt u (u - critPhase u) - 2 / u)
          -- Derive directly from dgTilt_shifted_at_B? Wait: prove via dgZ_sub_one_eq_shift!
          have hB := dgB_mem_Ioo (x := critPhase u) hu
          have h1B : 0 < 1 - dgB u (critPhase u) := by linarith [hB.2]
          have hT_lt : 1 - dgB u (critPhase u) < u - critPhase u := by
            have h1 := one_sub_tailT_eq_dgB hxc_u
            have h2 := (tailT_geometric_sandwich hu (show 0 < u - critPhase u by linarith)).2
            linarith
          have hgt1 : 1 < (u - critPhase u) / (1 - dgB u (critPhase u)) :=
            (one_lt_div h1B).mpr hT_lt
          linarith
        rw [← htilt, dgMean_dgTilt hu hm_shift_pos]
      have hlt_m : remMean u tc < u - critPhase u := by
        rw [hm_eq]
        have h1 : dgMean u (dgTilt u (u - critPhase u) - 2 / u) <
            dgMean u (dgTilt u (u - critPhase u)) :=
          dgMean_strictMono_z hu (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hu])
        rwa [dgMean_dgTilt hu (show 0 < u - critPhase u by linarith)] at h1
      unfold remMean at hlt_m; linarith
    -- Monotonicity: x ≤ critPhase u → t ≤ tc → remPhase u tc ≤ remPhase u t
    have ht_le_tc : t ≤ tc := by
      rcases eq_or_lt_of_le hx_hi with rfl | hlt
      · exact le_rfl
      · exact (packingRoot_strictMono hu ⟨hx0, hxu⟩ ⟨hxc.1, hxc_u⟩ hlt).le
    have hrem_ge : remPhase u tc ≤ remPhase u t :=
      (remPhase_strictAntiOn hu).antitoneOn ht_mem htc_mem ht_le_tc
    linarith
  -- 2. Show remPhase u t < min 1 u
  refine ⟨hgt_xc, lt_min (remPhase_lt_one hu ht_mem.1 ht_mem.2) ?_⟩
  -- Need remPhase u t < u, i.e., 0 < remMean u t = priceK u t / t - 1
  suffices hpos : 0 < remMean u t by unfold remMean at hpos; linarith
  rw [remMean_eq_priceK ht_mem.1]
  by_cases hu1 : u < 1
  · -- For u < 1, x > x_1(u) = J_u(1 - m_*), so t > 1 - m_*
    have hx_gt_x1 : jamPhase u < x := by
      simp only [jamPhaseEff, hu1, ite_true] at hx_lo; exact hx_lo
    have hms := jamMean_mem_Ioo hu hu1
    set t1 : ℝ := 1 - jamMean u
    have ht1_mem : t1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hms.2.trans hu1], by linarith [hms.1]⟩
    have hJ1 : packJ u t1 = jamPhase u := packJ_one_sub_jamMean hu hu1
    have ht1_lt_t : t1 < t := by
      by_contra h; push Not at h
      have hle := (packJ_strictMono hu).monotoneOn ht_mem ht1_mem h
      rw [ht_spec.2, hJ1] at hle; linarith
    -- remPhase strictly decreasing → remMean strictly increasing!
    have hrm1 : remMean u t1 = 0 := by
      rw [remMean_eq_priceK ht1_mem.1]
      have hK1 : priceK u t1 = t1 := by
        have h := priceK_one_sub_jamMean hu hu1
        unfold jamPhase at h; simp only [t1]; linarith
      rw [hK1, div_self ht1_mem.1.ne', sub_self]
    have hrm_gt : remMean u t1 < remMean u t := by
      unfold remMean
      linarith [remPhase_strictAntiOn hu ht1_mem ht_mem ht1_lt_t]
    rw [remMean_eq_priceK ht_mem.1] at hrm_gt
    linarith
  · -- For u ≥ 1, -log(1 - t) > t implies priceK u t / t = u * (-log(1 - t)) / t > u ≥ 1
    push Not at hu1
    have hlog : t < -Real.log (1 - t) := by linarith [neg_t_sub_log_one_sub_pos ht_mem.1 ht_mem.2]
    have hK_gt : t < priceK u t := by
      unfold priceK
      have h1 : u * t < u * (-Real.log (1 - t)) := mul_lt_mul_of_pos_left hlog hu
      have h2 : t ≤ u * t := le_mul_of_one_le_left ht_mem.1.le hu1
      linarith
    have hdiv : 1 < priceK u t / t := (one_lt_div ht_mem.1).mpr hK_gt
    linarith

/-- The packed-phase optimizing profile `f^t`: atom `t = t_p(u, x)` at `j = 0`, and
`(1 - t) P_{u, m'}` shifted onto `j ≥ 1`. -/
noncomputable def packedProfile (u x : ℝ) : ℕ → ℝ
  | 0 => packingRoot u x
  | k + 1 => (1 - packingRoot u x) * dgP u (remMean u (packingRoot u x)) k

/-- Exact packed-profile prefix slack at layer `j = 0` (`n = 1`): equals `0` (binding). -/
theorem packedProfile_prefixSlack_one {u x : ℝ} (hu : 0 < u) (hx0 : 0 < x) (hxu : x < u) :
    prefixSlack u x (packedProfile u x) 1 = 0 := by
  set t := packingRoot u x
  have ht := packingRoot_spec hu hx0 hxu
  unfold prefixSlack prefixF
  simp only [Finset.sum_range_one, packedProfile, Nat.cast_zero, add_zero]
  have hJ : u * packI t / t = x := ht.2
  have hmul : u * packI t = t * x := by
    have h := (div_eq_iff ht.1.1.ne').mp hJ
    linarith
  linarith

/-- Exact remainder factorization for all deeper prefixes `n = k + 2` (`j = k + 1 ≥ 1`):
`prefixSlack u x (packedProfile u x) (k + 2) = (1 - t) * prefixSlack u x' (dgP u m') (k + 1)`. -/
theorem packedProfile_prefixSlack_succ {u x : ℝ} (hu : 0 < u)
    (hx_lo : jamPhaseEff u < x) (hx_hi : x ≤ critPhase u) (k : ℕ) :
    prefixSlack u x (packedProfile u x) (k + 2) =
      (1 - packingRoot u x) *
        prefixSlack u (remPhase u (packingRoot u x))
          (dgP u (remMean u (packingRoot u x))) (k + 1) := by
  have hxc := critPhase_bounds hu
  have hx0 : 0 < x := by
    unfold jamPhaseEff at hx_lo
    split_ifs at hx_lo with hu1
    · exact (jamPhase_bounds hu hu1).1.trans hx_lo
    · exact hx_lo
  have hxu : x < u := hx_hi.trans_lt (lt_of_lt_of_le hxc.2 (min_le_right 1 u))
  set t := packingRoot u x
  set x' := remPhase u t
  set m' := remMean u t
  have ht_spec := packingRoot_spec hu hx0 hxu
  have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ht_spec.1
  set z := prefixF (dgP u m') (k + 1)
  have hz_lt1 : z < 1 := by
    have hT := dgP_tailMass_pos (m := m') hu (k + 1)
    unfold tailMass at hT; linarith
  have hF_eq : prefixF (packedProfile u x) (k + 2) = t + (1 - t) * z := by
    unfold prefixF
    rw [Finset.sum_range_succ']
    simp only [packedProfile, ← Finset.mul_sum]
    change (1 - t) * z + t = t + (1 - t) * z
    ring
  have hsum_eq : ∑ i ∈ Finset.range (k + 2), packedProfile u x i * (x + (i : ℝ)) =
      t * x + (1 - t) * ∑ i ∈ Finset.range (k + 1), dgP u m' i * (x + 1 + (i : ℝ)) := by
    rw [Finset.sum_range_succ']
    simp only [packedProfile, Nat.cast_zero, add_zero, Nat.cast_succ]
    rw [add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hI_comp := packI_convex_comp ht_mem.2 hz_lt1
  have htx : u * packI t = t * x := by
    have h := (div_eq_iff ht_mem.1.ne').mp ht_spec.2
    linarith
  have hx'_eq : x' = x + 1 - priceK u t := by
    have hJt : packJ u t = x := ht_spec.2
    simp only [x', remPhase, hJt]
  have hlin_shift : (∑ i ∈ Finset.range (k + 1), dgP u m' i * (x + 1 + (i : ℝ))) +
      z * (u * Real.log (1 - t)) =
      ∑ i ∈ Finset.range (k + 1), dgP u m' i * (x' + (i : ℝ)) := by
    rw [hx'_eq]
    unfold priceK
    simp only [z, prefixF, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold prefixSlack
  rw [hsum_eq, hF_eq, hI_comp]
  have hcalc : t * x + (1 - t) * ∑ i ∈ Finset.range (k + 1), dgP u m' i * (x + 1 + (i : ℝ)) -
      u * (packI t + (1 - t) * packI z - (1 - t) * z * Real.log (1 - t)) =
      (t * x - u * packI t) + (1 - t) *
        (((∑ i ∈ Finset.range (k + 1), dgP u m' i * (x + 1 + (i : ℝ))) +
            z * (u * Real.log (1 - t))) - u * packI z) := by ring
  rw [hcalc, htx, sub_self, zero_add, hlin_shift]

/-- **Theorem 2(2) (No Cascade of Deeper Packing Transitions):**
For every `u > 0` and every `x ∈ (jamPhaseEff u, critPhase u]`, the packed profile `f^t`
achieves equality at layer `j = 0` (`n = 1`) ONLY and satisfies every deeper prefix constraint
`j ≥ 1` (`n = j + 1 ≥ 2`) STRICTLY! -/
theorem packed_phase_no_cascade {u x : ℝ} (hu : 0 < u)
    (hx_lo : jamPhaseEff u < x) (hx_hi : x ≤ critPhase u) :
    prefixSlack u x (packedProfile u x) 1 = 0 ∧
      ∀ j : ℕ, 1 ≤ j → 0 < prefixSlack u x (packedProfile u x) (j + 1) := by
  have hxc := critPhase_bounds hu
  have hx0 : 0 < x := by
    unfold jamPhaseEff at hx_lo
    split_ifs at hx_lo with hu1
    · exact (jamPhase_bounds hu hu1).1.trans hx_lo
    · exact hx_lo
  have hxu : x < u := hx_hi.trans_lt (lt_of_lt_of_le hxc.2 (min_le_right 1 u))
  refine ⟨packedProfile_prefixSlack_one hu hx0 hxu, ?_⟩
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
  rw [packedProfile_prefixSlack_succ hu hx_lo hx_hi k]
  have ht_mem := packingRoot_mem_Ioo hu hx0 hxu
  have hrem := remPhase_in_free_phase hu hx_lo hx_hi
  have hrem_u : remPhase u (packingRoot u x) < u :=
    lt_of_lt_of_le hrem.2 (min_le_right 1 u)
  have hfree := (free_phase_all_prefixes_pos hu hrem.1 hrem_u (Nat.succ_pos k)).2
  have hm_eq : remMean u (packingRoot u x) = u - remPhase u (packingRoot u x) := rfl
  rw [hm_eq]
  exact mul_pos (by linarith [ht_mem.2]) hfree

/-! #### Theorem 2(3): Quantile Integral, Bathtub Optimality, and Strict Negativity of the Macroscopic Pair Exponent -/

lemma prefixF_strictMono {f : ℕ → ℝ} (hf_pos : ∀ i : ℕ, 0 < f i) :
    StrictMono (prefixF f) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [prefixF_succ]; linarith [hf_pos n]

lemma prefixF_lt_one {f : ℕ → ℝ} (hf_pos : ∀ i : ℕ, 0 < f i)
    (hf : Summable f) (h1 : ∑' i : ℕ, f i = 1) (n : ℕ) :
    prefixF f n < 1 := by
  have hT := tailMass_eq_tsum hf h1 n
  have hsf : Summable (fun k : ℕ => f (n + k)) := hf.comp_injective (add_right_injective n)
  have hTpos : 0 < ∑' k : ℕ, f (n + k) :=
    lt_of_lt_of_le (hf_pos (n + 0)) (hsf.le_tsum 0 (fun k _ => (hf_pos _).le))
  unfold tailMass at hT; linarith

lemma tendsto_prefixF_one {f : ℕ → ℝ} (hf : Summable f) (h1 : ∑' i : ℕ, f i = 1) :
    Tendsto (prefixF f) atTop (𝓝 1) := by
  rw [← h1]
  exact hf.hasSum.tendsto_sum_nat

lemma existsUnique_layer_of_mem_Ico {f : ℕ → ℝ} (hf_pos : ∀ i : ℕ, 0 < f i)
    (hf : Summable f) (h1 : ∑' i : ℕ, f i = 1) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ∃! n : ℕ, prefixF f n ≤ v ∧ v < prefixF f (n + 1) := by
  have hev : ∀ᶠ n : ℕ in atTop, v < prefixF f n :=
    (tendsto_prefixF_one hf h1).eventually (lt_mem_nhds hv1)
  obtain ⟨N, hN⟩ := hev.exists
  have hex : ∃ n : ℕ, v < prefixF f n := ⟨N, hN⟩
  classical
  set m := Nat.find hex
  have hm_gt : v < prefixF f m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, prefixF_zero] at hm_gt; linarith
  set n := m - 1
  have hmn : n + 1 = m := by omega
  have hn_le : prefixF f n ≤ v := by
    by_contra hlt; push Not at hlt
    have := Nat.find_min hex (show n < m by omega)
    exact this hlt
  refine ⟨n, ⟨hn_le, hmn ▸ hm_gt⟩, ?_⟩
  intro k ⟨hk_le, hk_gt⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : prefixF f (k + 1) ≤ prefixF f n :=
      (prefixF_strictMono hf_pos).monotone (by omega)
    linarith
  · have hstep : prefixF f (n + 1) ≤ prefixF f k :=
      (prefixF_strictMono hf_pos).monotone (by omega)
    linarith [hmn ▸ hm_gt]

/-- Quantile function `Q_f(v)` of a discrete distribution `f` on `ℕ`: equals `n` on
`[F(n), F(n + 1))`. -/
noncomputable def quantileF (f : ℕ → ℝ) (v : ℝ) : ℝ :=
  open Classical in
  if h : ∃ n : ℕ, prefixF f n ≤ v ∧ v < prefixF f (n + 1) then ((h.choose : ℕ) : ℝ) else 0

lemma quantileF_eq_of_mem {f : ℕ → ℝ} (hf_pos : ∀ i : ℕ, 0 < f i)
    {n : ℕ} {v : ℝ} (hlo : prefixF f n ≤ v) (hhi : v < prefixF f (n + 1)) :
    quantileF f v = (n : ℝ) := by
  have hex : ∃ k : ℕ, prefixF f k ≤ v ∧ v < prefixF f (k + 1) := ⟨n, hlo, hhi⟩
  unfold quantileF
  simp only [hex, ↓reduceDIte]
  congr 1
  set k : ℕ := hex.choose
  have hk : prefixF f k ≤ v ∧ v < prefixF f (k + 1) := hex.choose_spec
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : prefixF f (k + 1) ≤ prefixF f n :=
      (prefixF_strictMono hf_pos).monotone (Nat.succ_le_of_lt hlt)
    linarith
  · have hle : prefixF f (n + 1) ≤ prefixF f k :=
      (prefixF_strictMono hf_pos).monotone (Nat.succ_le_of_lt hgt)
    linarith

lemma intervalIntegral_quantileF_layer {f : ℕ → ℝ} (hf_pos : ∀ i : ℕ, 0 < f i)
    (x : ℝ) {k : ℕ} {b : ℝ} (hlo : prefixF f k ≤ b) (hhi : b ≤ prefixF f (k + 1)) :
    IntervalIntegrable (fun v => x + quantileF f v) volume (prefixF f k) b ∧
      ∫ v in (prefixF f k)..b, (x + quantileF f v) = (b - prefixF f k) * (x + (k : ℝ)) := by
  have hae : ∀ᵐ v : ℝ ∂volume, v ∈ uIoc (prefixF f k) b →
      x + quantileF f v = x + (k : ℝ) := by
    have hne : ∀ᵐ v : ℝ ∂volume, v ≠ b := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with v hvb hvmem
    rw [uIoc_of_le hlo] at hvmem
    have hvlt : v < b := lt_of_le_of_ne hvmem.2 hvb
    rw [quantileF_eq_of_mem hf_pos hvmem.1.le (hvlt.trans_le hhi)]
  have hint_const : IntervalIntegrable (fun _ : ℝ => x + (k : ℝ)) volume (prefixF f k) b :=
    intervalIntegrable_const
  have hae_eq : (fun v => x + quantileF f v) =ᵐ[volume.restrict (uIoc (prefixF f k) b)]
      fun _ => x + (k : ℝ) := (ae_restrict_iff' measurableSet_uIoc).mpr hae
  refine ⟨hint_const.congr_ae hae_eq.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]

lemma intervalIntegral_quantileF_prefixF {f : ℕ → ℝ} (hf_pos : ∀ i : ℕ, 0 < f i)
    (x : ℝ) (n : ℕ) :
    IntervalIntegrable (fun v => x + quantileF f v) volume 0 (prefixF f n) ∧
      ∫ v in (0 : ℝ)..(prefixF f n), (x + quantileF f v) =
        ∑ i ∈ Finset.range n, f i * (x + (i : ℝ)) := by
  induction n with
  | zero =>
    simp [prefixF_zero]
  | succ k ih =>
    have hstep := intervalIntegral_quantileF_layer hf_pos x (k := k) (b := prefixF f (k + 1))
      ((prefixF_strictMono hf_pos).monotone (Nat.le_succ k)) le_rfl
    refine ⟨ih.1.trans hstep.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hstep.1, ih.2, hstep.2,
        Finset.sum_range_succ, prefixF_succ]
    ring

/-- Exact interval integral of `x + Q_f(v)` on `[0, y]` for `y ∈ [F(n), F(n + 1)]`. -/
theorem intervalIntegral_quantileF {f : ℕ → ℝ} (hf_pos : ∀ i : ℕ, 0 < f i)
    (x : ℝ) {n : ℕ} {y : ℝ} (hlo : prefixF f n ≤ y) (hhi : y ≤ prefixF f (n + 1)) :
    ∫ v in (0 : ℝ)..y, (x + quantileF f v) =
      (∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) + (y - prefixF f n) * (x + (n : ℝ)) := by
  have h1 := intervalIntegral_quantileF_prefixF hf_pos x n
  have h2 := intervalIntegral_quantileF_layer hf_pos x hlo hhi
  rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2]

/-- Macroscopic pair exponent `I(y) - (1 / u) * ∫_0^y (x + Q_f(v)) dv`. -/
noncomputable def macroPairExp (u x : ℝ) (f : ℕ → ℝ) (y : ℝ) : ℝ :=
  packI y - (1 / u) * ∫ v in (0 : ℝ)..y, (x + quantileF f v)

/-- **Bathtub optimality:** For any overlap pattern `0 ≤ z_i ≤ f_i` with `∑' i, z_i = y ∈ [0, 1)`,
the linear cost `∑' i, (x + i) z_i` is minimized by filling the smallest indices first, i.e.,
`∫_0^y (x + Q_f(v)) dv ≤ ∑' i, (x + i) z_i`. -/
theorem bathtub_le_tsum {f z : ℕ → ℝ} (hf_pos : ∀ i : ℕ, 0 < f i)
    (hf : Summable f) (hjf : Summable (fun i : ℕ => (i : ℝ) * f i))
    (h1 : ∑' i : ℕ, f i = 1) (x : ℝ)
    (hz_nn : ∀ i : ℕ, 0 ≤ z i) (hz_le : ∀ i : ℕ, z i ≤ f i)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (hy_sum : ∑' i : ℕ, z i = y) :
    ∫ v in (0 : ℝ)..y, (x + quantileF f v) ≤ ∑' i : ℕ, (x + (i : ℝ)) * z i := by
  obtain ⟨n, ⟨hlo, hhi⟩, _⟩ := existsUnique_layer_of_mem_Ico hf_pos hf h1 hy0 hy1
  rw [intervalIntegral_quantileF hf_pos x hlo hhi.le]
  have hz_sum : Summable z := Summable.of_nonneg_of_le hz_nn hz_le hf
  have hjz_sum : Summable (fun i : ℕ => (i : ℝ) * z i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (Nat.cast_nonneg _) (hz_nn i))
      (fun i => mul_le_mul_of_nonneg_left (hz_le i) (Nat.cast_nonneg _)) hjf
  have hxz_sum : Summable (fun i : ℕ => (x + (i : ℝ)) * z i) := by
    have hrew : (fun i : ℕ => (x + (i : ℝ)) * z i) =
        fun i : ℕ => x * z i + (i : ℝ) * z i := by funext i; ring
    rw [hrew]; exact (hz_sum.mul_left x).add hjz_sum
  have hsplit_z := hz_sum.sum_add_tsum_nat_add n
  rw [hy_sum] at hsplit_z
  have hsplit_xz := hxz_sum.sum_add_tsum_nat_add n
  have htail_xz_sum : Summable (fun k : ℕ => (x + ((k + n : ℕ) : ℝ)) * z (k + n)) :=
    hxz_sum.comp_injective (add_left_injective n)
  have htail_z_sum : Summable (fun k : ℕ => z (k + n)) :=
    hz_sum.comp_injective (add_left_injective n)
  have htail_ge : (x + (n : ℝ)) * (∑' k : ℕ, z (k + n)) ≤
      ∑' k : ℕ, (x + ((k + n : ℕ) : ℝ)) * z (k + n) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_) (htail_z_sum.mul_left _) htail_xz_sum
    have hle : x + (n : ℝ) ≤ x + ((k + n : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_le_mul_of_nonneg_right hle (hz_nn (k + n))
  -- Difference on the prefix Finset.range n:
  -- ∑_{i < n} (f i - z i) * (n - i) ≥ 0
  have hpref_diff : 0 ≤ ∑ i ∈ Finset.range n, ((n : ℝ) - (i : ℝ)) * (f i - z i) := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hin : i < n := Finset.mem_range.mp hi
    have h1' : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hin.le
    exact mul_nonneg (by linarith) (by linarith [hz_le i])
  have hpref_alg : (∑ i ∈ Finset.range n, (x + (i : ℝ)) * z i) +
      (x + (n : ℝ)) * (y - ∑ i ∈ Finset.range n, z i) -
      ((∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) + (y - prefixF f n) * (x + (n : ℝ))) =
      ∑ i ∈ Finset.range n, ((n : ℝ) - (i : ℝ)) * (f i - z i) := by
    unfold prefixF
    have h1' : (x + (n : ℝ)) * (y - ∑ i ∈ Finset.range n, z i) -
        (y - ∑ i ∈ Finset.range n, f i) * (x + (n : ℝ)) =
        (x + (n : ℝ)) * ∑ i ∈ Finset.range n, (f i - z i) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [show (∑ i ∈ Finset.range n, (x + (i : ℝ)) * z i) +
          (x + (n : ℝ)) * (y - ∑ i ∈ Finset.range n, z i) -
          ((∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) +
            (y - ∑ i ∈ Finset.range n, f i) * (x + (n : ℝ))) =
          ((x + (n : ℝ)) * (y - ∑ i ∈ Finset.range n, z i) -
            (y - ∑ i ∈ Finset.range n, f i) * (x + (n : ℝ))) -
          ((∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) -
            (∑ i ∈ Finset.range n, (x + (i : ℝ)) * z i)) by ring,
        h1', Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have htail_eq : ∑' k : ℕ, z (k + n) = y - ∑ i ∈ Finset.range n, z i := by linarith
  rw [htail_eq] at htail_ge
  rw [← hsplit_xz]
  linarith

/-- **Theorem 2(3) (No Macroscopic Second-Moment Wall in the Free Phase):**
For every `u > 0`, every `x ∈ (x_c(u), u)` (in particular `x_c(u) < x < min 1 u`), and every
overlap fraction `y ∈ (0, 1)`, the macroscopic pair exponent is strictly negative:
`I(y) - (1 / u) * ∫_0^y (x + Q(v)) dv < 0`. -/
theorem free_phase_macroPairExp_neg {u x y : ℝ} (hu : 0 < u)
    (hx_lo : critPhase u < x) (hx_hi : x < u) (hy0 : 0 < y) (hy1 : y < 1) :
    macroPairExp u x (dgP u (u - x)) y < 0 := by
  set m := u - x
  set z := dgTilt u m
  set f := dgP u m
  have hf_pos : ∀ i : ℕ, 0 < f i := fun i => dgProb_pos hu z i
  have hf_sum : Summable f := summable_dgProb hu z
  have hf_one : ∑' i : ℕ, f i = 1 := tsum_dgProb hu z
  obtain ⟨n, ⟨hlo, hhi⟩, _⟩ := existsUnique_layer_of_mem_Ico hf_pos hf_sum hf_one hy0.le hy1
  unfold macroPairExp
  rw [intervalIntegral_quantileF hf_pos x hlo hhi.le]
  -- Evaluate at layer endpoints a = F(n) and b = F(n + 1)
  set a := prefixF f n
  set b := prefixF f (n + 1)
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun i _ => (hf_pos i).le)
  have hb1 : b < 1 := prefixF_lt_one hf_pos hf_sum hf_one (n + 1)
  have hab : a < b := prefixF_strictMono hf_pos (Nat.lt_succ_self n)
  have ha_le : packI a - (1 / u) * (∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) ≤ 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [a, prefixF_zero, packI_zero]
    · have hslack := (free_phase_all_prefixes_pos hu hx_lo hx_hi hnpos).2
      unfold prefixSlack at hslack
      have h1 : u * packI a < ∑ i ∈ Finset.range n, f i * (x + (i : ℝ)) := by
        change u * packI (prefixF f n) < _; linarith
      have h2 := (div_lt_div_iff_of_pos_right hu).mpr h1
      have hl : u * packI a / u = packI a := by field_simp [hu.ne']
      rw [hl, div_eq_inv_mul, ← one_div] at h2
      linarith
  have hb_lt : packI b - (1 / u) * ((∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) +
      (b - a) * (x + (n : ℝ))) < 0 := by
    have hslack := (free_phase_all_prefixes_pos hu hx_lo hx_hi (Nat.succ_pos n)).2
    unfold prefixSlack at hslack
    have hsum_succ : (∑ i ∈ Finset.range (n + 1), f i * (x + (i : ℝ))) =
        (∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) + (b - a) * (x + (n : ℝ)) := by
      rw [Finset.sum_range_succ]
      have hba : b - a = f n := by simp only [a, b, prefixF_succ]; ring
      rw [hba]
    rw [hsum_succ] at hslack
    have h1 : u * packI b < (∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) +
        (b - a) * (x + (n : ℝ)) := by
      change u * packI (prefixF f (n + 1)) < _; linarith
    have h2 := (div_lt_div_iff_of_pos_right hu).mpr h1
    have hl : u * packI b / u = packI b := by field_simp [hu.ne']
    rw [hl, div_eq_inv_mul, ← one_div] at h2
    linarith
  -- Case split on y = a vs a < y < b
  rcases eq_or_lt_of_le hlo with rfl | hay
  · -- y = a > 0 implies n ≥ 1, so ha_le is actually strict!
    have hn_pos : 1 ≤ n := by
      by_contra h0; have hn0 : n = 0 := by omega
      have ha_zero : a = 0 := by simp only [a, hn0, prefixF_zero]
      linarith
    have hslack := (free_phase_all_prefixes_pos hu hx_lo hx_hi hn_pos).2
    unfold prefixSlack at hslack
    have h1 : u * packI a < ∑ i ∈ Finset.range n, f i * (x + (i : ℝ)) := by
      change u * packI (prefixF f n) < _; linarith
    have h2 := (div_lt_div_iff_of_pos_right hu).mpr h1
    have hl : u * packI a / u = packI a := by field_simp [hu.ne']
    rw [hl, div_eq_inv_mul, ← one_div] at h2
    have hzero : (a - a) * (x + (n : ℝ)) = 0 := by ring
    change packI a - 1 / u * ((∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) +
        (a - a) * (x + (n : ℝ))) < 0
    rw [hzero, add_zero]; linarith
  · -- Strict convex combination y = α * a + β * b with α, β > 0
    set α : ℝ := (b - y) / (b - a)
    set β : ℝ := (y - a) / (b - a)
    have hba : 0 < b - a := by linarith
    have hα : 0 < α := div_pos (by linarith) hba
    have hβ : 0 < β := div_pos (by linarith) hba
    have hαβ : α + β = 1 := by simp only [α, β]; rw [← add_div, div_eq_one_iff_eq hba.ne']; ring
    have hy_comb : α * a + β * b = y := by
      simp only [α, β]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_eq_iff hba.ne']; ring
    have hI_strict := packI_strictConvexOn.2 ⟨ha0, hab.trans hb1⟩ ⟨ha0.trans hab.le, hb1⟩
      hab.ne hα hβ hαβ
    simp only [smul_eq_mul, hy_comb] at hI_strict
    have hlin_comb : (∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) + (y - a) * (x + (n : ℝ)) =
        α * (∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) +
          β * ((∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) + (b - a) * (x + (n : ℝ))) := by
      have hya : y - a = β * (b - a) := by simp only [β]; field_simp [hba.ne']
      rw [hya]
      have h1' : (α + β) * (∑ i ∈ Finset.range n, f i * (x + (i : ℝ))) =
          ∑ i ∈ Finset.range n, f i * (x + (i : ℝ)) := by rw [hαβ, one_mul]
      linarith
    rw [hlin_comb]
    nlinarith

/-- **Corollary (Theorem 2(3) for every feasible overlap pattern):**
Throughout the free phase `x_c(u) < x < min 1 u`, for every `y ∈ (0, 1)` and every overlap
pattern `0 ≤ z_i ≤ P_{u, u - x}(i)` summing to `y`, the pair exponent is strictly negative. -/
theorem free_phase_any_overlap_pattern_neg {u x y : ℝ} {z : ℕ → ℝ} (hu : 0 < u)
    (hx_lo : critPhase u < x) (hx_hi : x < u) (hy0 : 0 < y) (hy1 : y < 1)
    (hz_nn : ∀ i : ℕ, 0 ≤ z i) (hz_le : ∀ i : ℕ, z i ≤ dgP u (u - x) i)
    (hy_sum : ∑' i : ℕ, z i = y) :
    packI y - (1 / u) * (∑' i : ℕ, (x + (i : ℝ)) * z i) < 0 := by
  have hbat := bathtub_le_tsum (fun i => dgProb_pos hu (dgTilt u (u - x)) i)
    (summable_dgProb hu _) (summable_mul_dgProb hu _) (tsum_dgProb hu _) x
    hz_nn hz_le hy0.le hy1 hy_sum
  have hneg := free_phase_macroPairExp_neg hu hx_lo hx_hi hy0 hy1
  unfold macroPairExp at hneg
  have hmul : (1 / u) * ∫ v in (0 : ℝ)..y, (x + quantileF (dgP u (u - x)) v) ≤
      (1 / u) * ∑' i : ℕ, (x + (i : ℝ)) * z i :=
    mul_le_mul_of_nonneg_left hbat (one_div_pos.mpr hu).le
  linarith

end ChiGnp.PhaseDiagramAllP
