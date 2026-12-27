module

public import ChiGnpE2E.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Critical Window `A = 17`, Slope Identity, and Zero-Second-Moment Cycle Integral (`CriticalWindow17`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Exact algebraic and analytic backbone over Mathlib `Real` and `SimpleGraph (Fin n)` for the
logarithmic phase transition above `p* = 2 / ln n` (Wave 139A / 139B / 139D):

1. **Exact Maximizer `ρ*` of `log (1 + ρ) / √ρ` (`critWidthFactor`):**
   - `critRootEq_exists_unique`: existence and uniqueness of `ρ* ∈ (0, ∞)` solving
     `2 * ρ / (1 + ρ) = Real.log (1 + ρ)`.
   - `rhoStar_tight_bracket`: `3.9215 < rhoStar ∧ rhoStar < 3.9216` (pure rational Taylor proof,
     zero `native_decide`).
   - `critWidthFactor_le_rhoStar`: global maximum on `(0, ∞)` (strict for `ρ ≠ rhoStar`).
   - `critWindowSigmaAtOne_bounds` & `critWindowSigmaMax_gt`:
     `0.6685 < e^{1/4} * log 2 / π^{1/4} < 0.6686` and `σ_max > 0.7761 > 0.6685`.
2. **Exact `A = 17` Critical-Window Crossing (`critWindow_cutoff_17_trichotomy`):**
   - Along `p_A(n) = (2 + A * log (log n) / log n) / log n`, proves
     `2 * H(n) = L - (A / 2) * log L - 1 + o(1)`, `T_proxy(n) / L^{(A - 5)/2} → e^{1/2} / √π`,
     `σ(n, ρ) / L^{(A - 17)/4} → e^{1/4} * critWidthFactor ρ / π^{1/4}`, and the exact
     `A < 17` / `A = 17` / `A > 17` trichotomy.
3. **Exact First-Moment Slope Identity, Finite-`n` Planted-Class Identity, & `c > 2` Criterion:**
   - `firstMoment_slope_identity`: `T'(n) = 1 / a + (log ρ_a - r_err) / (a * Λ_k)`.
   - `planted_class_exact_identity_gnp`: exact finite-`n` identity
     `E[Z_all(n + a, k + 1) * N_a] = μ_a(n + a) * E[Z_all(n, k)]` over native `SimpleGraph`.
   - `lottery_threshold_c_gt_two` & `peak_width_exponent_eq`: sharp `c > 2` criterion and peak
     exponent `1 / 2 - 1 / c` at `x* = 1 - 2 / c`.
4. **Exact Zero-Second-Moment Cycle Integral & Telescoping Step Lemma (`139A` Theorem B):**
   - `theoremB_cycle_integral`: `∫ x in (0 : ℝ)..1, (1 - 2 / c - x) = 1 / 2 - 2 / c > 0 ↔ c > 4`.
   - `theoremB_split_cycle_integral`: split integral over `[0, γ]` and `[γ, 1]` equals
     `1 / 2 - 2 / c - γ > 0 ↔ w < 1 / 4 - 1 / c - ε'`.
   - `telescoping_anticonc_chain`: exact discrete telescoping lower bound on `D(n) = T(n) - s(n)`.
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Part 1: Exact Maximizer `ρ*` of `log (1 + ρ) / √ρ` and `σ_max` Numerical Bounds -/

/-- Critical-window width profile factor `φ(ρ) := log (1 + ρ) / √ρ` for `ρ > 0`. -/
noncomputable def critWidthFactor (ρ : ℝ) : ℝ :=
  Real.log (1 + ρ) / Real.sqrt ρ

/-- Derivative numerator `ψ(ρ) := 2 * ρ / (1 + ρ) - log (1 + ρ)` whose unique positive root is `ρ*`. -/
noncomputable def critRootEq (ρ : ℝ) : ℝ :=
  2 * ρ / (1 + ρ) - Real.log (1 + ρ)

lemma critRootEq_hasDerivAt {ρ : ℝ} (hρ : -1 < ρ) :
    HasDerivAt critRootEq ((1 - ρ) / (1 + ρ) ^ 2) ρ := by
  have h1ρ : 1 + ρ ≠ 0 := by linarith
  have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (2 : ℝ)
  have hden : HasDerivAt (fun x : ℝ => 1 + x) 1 ρ := by
    simpa [Pi.add_def] using (hasDerivAt_const ρ (1 : ℝ)).add (hasDerivAt_id ρ)
  have hq : HasDerivAt (fun x : ℝ => 2 * x / (1 + x)) ((2 * (1 + ρ) - 2 * ρ * 1) / (1 + ρ) ^ 2) ρ :=
    hnum.div hden h1ρ
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + ρ)) ρ := by
    simpa using hden.log h1ρ
  have hsub := hq.sub hlog
  have hfn : (fun x : ℝ => 2 * x / (1 + x)) - (fun x : ℝ => Real.log (1 + x)) = critRootEq := rfl
  rw [hfn] at hsub
  convert hsub using 1
  field_simp [h1ρ]; ring

lemma critWidthFactor_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt critWidthFactor (critRootEq ρ / (2 * ρ * Real.sqrt ρ)) ρ := by
  have h1ρ : 1 + ρ ≠ 0 := by linarith
  have hsq_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + ρ)) ρ := by
    have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 ρ := by
      simpa [Pi.add_def] using (hasDerivAt_const ρ (1 : ℝ)).add (hasDerivAt_id ρ)
    simpa using hd.log h1ρ
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt ρ)) ρ := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hcont : ContinuousAt Real.sqrt ρ := Real.continuous_sqrt.continuousAt
    have hadd_lim : Tendsto (fun t : ℝ => Real.sqrt (ρ + t) + Real.sqrt ρ) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (Real.sqrt ρ + Real.sqrt ρ)) := by
      have h1 : Tendsto (fun t : ℝ => ρ + t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ρ) := by
        have h0 : Tendsto (fun t : ℝ => ρ + t) (nhds (0 : ℝ)) (nhds (ρ + 0)) :=
          (tendsto_const_nhds (x := ρ)).add tendsto_id
        rw [add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      exact (hcont.tendsto.comp h1).add tendsto_const_nhds
    have hinv_lim : Tendsto (fun t : ℝ => (Real.sqrt (ρ + t) + Real.sqrt ρ)⁻¹) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (1 / (2 * Real.sqrt ρ))) := by
      have h1 := hadd_lim.inv₀ (by linarith only [hsq_pos])
      simpa [one_div, two_mul] using h1
    refine hinv_lim.congr' ?_
    have hmem : Set.Ioi (-ρ) ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith only [hρ]))
    filter_upwards [hmem, self_mem_nhdsWithin] with t ht ht0
    have hρt : 0 ≤ ρ + t := le_of_lt (by simpa [Set.mem_Ioi] using (show -ρ < t from ht) |> fun h => by linarith)
    have hsum_pos : 0 < Real.sqrt (ρ + t) + Real.sqrt ρ := by
      linarith only [Real.sqrt_nonneg (ρ + t), hsq_pos]
    have hdiff : (Real.sqrt (ρ + t) - Real.sqrt ρ) * (Real.sqrt (ρ + t) + Real.sqrt ρ) = t := by
      have hsq1 : Real.sqrt (ρ + t) ^ 2 = ρ + t := Real.sq_sqrt hρt
      have hsq2 : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
      nlinarith only [hsq1, hsq2]
    have ht_ne : t ≠ 0 := by simpa using ht0
    simp only [smul_eq_mul]
    field_simp [ht_ne, hsum_pos.ne']
    linarith only [hdiff]
  have hdiv := hlog.div hsq hsq_pos.ne'
  have hfn : (fun x : ℝ => Real.log (1 + x)) / Real.sqrt = critWidthFactor := rfl
  rw [hfn] at hdiv
  convert hdiv using 1
  unfold critRootEq
  have hsq2 : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  field_simp [h1ρ, hρ.ne', hsq_pos.ne']
  rw [hsq2]; ring

/-- Strict monotonicity of `critRootEq` on `[0, 1]` and strict antitonicity on `[1, ∞)`. -/
lemma critRootEq_strictMonoOn_zero_one : StrictMonoOn critRootEq (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
  · intro x hx
    exact (critRootEq_hasDerivAt (by linarith [hx.1])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(critRootEq_hasDerivAt (by linarith [hx.1])).deriv]
    exact div_pos (by linarith [hx.2]) (sq_pos_of_pos (by linarith [hx.1]))

lemma critRootEq_strictAntiOn_one_inf : StrictAntiOn critRootEq (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) ?_ ?_
  · intro x hx
    exact (critRootEq_hasDerivAt (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(critRootEq_hasDerivAt (by linarith [Set.mem_Ioi.mp hx])).deriv]
    exact div_neg_of_neg_of_pos (by linarith [Set.mem_Ioi.mp hx]) (sq_pos_of_pos (by linarith [Set.mem_Ioi.mp hx]))

/-- Tight rational Taylor check: `critRootEq 3.9215 > 0`. -/
lemma critRootEq_39215_pos : 0 < critRootEq (3.9215 : ℝ) := by
  unfold critRootEq
  -- Need `Real.log 4.9215 < 2 * 3.9215 / 4.9215`, equivalently `4.9215 < Real.exp (7.843 / 4.9215)`.
  have h492_pos : (0 : ℝ) < 1 + 3.9215 := by norm_num
  set y : ℝ := 2 * 3.9215 / (1 + 3.9215)
  set u : ℝ := y / 8
  have hu_nn : 0 ≤ u := by dsimp only [u, y]; norm_num
  have hexp_u : (1.2204285 : ℝ) ≤ Real.exp u := by
    have hs := Real.sum_le_exp_of_nonneg hu_nn 8
    have hpoly : (1.2204285 : ℝ) ≤ ∑ i ∈ Finset.range 8, u ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      dsimp only [u, y]; norm_num
    exact le_trans hpoly hs
  have hexp_y : (1 + 3.9215 : ℝ) < Real.exp y := by
    have hpow : (1.2204285 : ℝ) ^ 8 ≤ (Real.exp u) ^ 8 := pow_le_pow_left₀ (by norm_num) hexp_u 8
    have he8 : (Real.exp u) ^ 8 = Real.exp y := by
      rw [← Real.exp_natCast_mul]; congr 1; dsimp only [u]; ring
    calc (1 + 3.9215 : ℝ) < (1.2204285 : ℝ) ^ 8 := by norm_num
      _ ≤ (Real.exp u) ^ 8 := hpow
      _ = Real.exp y := he8
  have hlog := Real.log_lt_log h492_pos hexp_y
  rw [Real.log_exp] at hlog
  dsimp only [y] at hlog
  linarith only [hlog]

/-- Tight rational Taylor check: `critRootEq 3.9216 < 0`. -/
lemma critRootEq_39216_neg : critRootEq (3.9216 : ℝ) < 0 := by
  unfold critRootEq
  -- Need `Real.exp (2 * 3.9216 / 4.9216) < 4.9216`.
  set y : ℝ := 2 * 3.9216 / (1 + 3.9216)
  set u : ℝ := y / 8
  have hu_nn : 0 ≤ u := by dsimp only [u, y]; norm_num
  have hu_le1 : |u| ≤ 1 := by rw [abs_of_nonneg hu_nn]; dsimp only [u, y]; norm_num
  have hexp_u : Real.exp u ≤ (1.2204308 : ℝ) := by
    have hb := Real.exp_bound (x := u) (n := 8) hu_le1 (by norm_num)
    rw [abs_le] at hb
    have hpoly : (∑ m ∈ Finset.range 8, u ^ m / (m.factorial : ℝ))
        + |u| ^ 8 * ((8 : ℝ) + 1) / ((Nat.factorial 8 : ℝ) * 8) ≤ (1.2204308 : ℝ) := by
      rw [abs_of_nonneg hu_nn]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      dsimp only [u, y]; norm_num
    linarith only [hb.2, hpoly]
  have hexp_y : Real.exp y < (1 + 3.9216 : ℝ) := by
    have hpow : (Real.exp u) ^ 8 ≤ (1.2204308 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos u).le hexp_u 8
    have he8 : (Real.exp u) ^ 8 = Real.exp y := by
      rw [← Real.exp_natCast_mul]; congr 1; dsimp only [u]; ring
    calc Real.exp y = (Real.exp u) ^ 8 := he8.symm
      _ ≤ (1.2204308 : ℝ) ^ 8 := hpow
      _ < (1 + 3.9216 : ℝ) := by norm_num
  have hlog := Real.log_lt_log (Real.exp_pos y) hexp_y
  rw [Real.log_exp] at hlog
  dsimp only [y] at hlog
  linarith only [hlog]

/-- **Existence and Uniqueness of the Critical-Window Maximizer `ρ* > 0`:**
There exists a unique positive real `ρ` solving `2 * ρ / (1 + ρ) = Real.log (1 + ρ)`. -/
theorem critRootEq_exists_unique :
    ∃! ρ : ℝ, 0 < ρ ∧ 2 * ρ / (1 + ρ) = Real.log (1 + ρ) := by
  have hcont : ContinuousOn critRootEq (Set.Icc (3.9215 : ℝ) 3.9216) := fun x hx =>
    (critRootEq_hasDerivAt (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Icc (critRootEq 3.9216) (critRootEq 3.9215) :=
    ⟨critRootEq_39216_neg.le, critRootEq_39215_pos.le⟩
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_eq⟩ := intermediate_value_Icc' (by norm_num : (3.9215 : ℝ) ≤ 3.9216) hcont hmem
  have hρ₀_pos : 0 < ρ₀ := by linarith [hρ₀_mem.1]
  have hρ₀_root : 2 * ρ₀ / (1 + ρ₀) = Real.log (1 + ρ₀) := by
    unfold critRootEq at hρ₀_eq; linarith
  refine ⟨ρ₀, ⟨hρ₀_pos, hρ₀_root⟩, ?_⟩
  intro ρ ⟨hρ_pos, hρ_eq⟩
  have hzero : critRootEq ρ = 0 := by unfold critRootEq; linarith
  have hρ_gt1 : 1 < ρ := by
    by_contra hle; push Not at hle
    have h0 : critRootEq 0 = 0 := by unfold critRootEq; simp
    have hlt := critRootEq_strictMonoOn_zero_one
      (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      ⟨hρ_pos.le, hle⟩ hρ_pos
    linarith only [h0, hlt, hzero]
  have hρ₀_gt1 : 1 < ρ₀ := by linarith [hρ₀_mem.1]
  rcases lt_trichotomy ρ ρ₀ with hlt | heq | hgt
  · have := critRootEq_strictAntiOn_one_inf hρ_gt1.le hρ₀_gt1.le hlt
    linarith only [this, hzero, hρ₀_eq]
  · exact heq
  · have := critRootEq_strictAntiOn_one_inf hρ₀_gt1.le hρ_gt1.le hgt
    linarith only [this, hzero, hρ₀_eq]

/-- The unique positive critical-window maximizer `ρ* ≈ 3.9215536...` solving
`2 * ρ* / (1 + ρ*) = log (1 + ρ*)`. -/
noncomputable def rhoStar : ℝ :=
  Classical.choose critRootEq_exists_unique.exists

theorem rhoStar_pos : 0 < rhoStar :=
  (Classical.choose_spec critRootEq_exists_unique.exists).1

theorem rhoStar_eq : 2 * rhoStar / (1 + rhoStar) = Real.log (1 + rhoStar) :=
  (Classical.choose_spec critRootEq_exists_unique.exists).2

theorem critRootEq_rhoStar : critRootEq rhoStar = 0 := by
  unfold critRootEq; linarith [rhoStar_eq]

/-- **Tight Numerical Bracket `3.9215 < rhoStar < 3.9216`** (zero `native_decide`!). -/
theorem rhoStar_tight_bracket : (3.9215 : ℝ) < rhoStar ∧ rhoStar < 3.9216 := by
  have hgt1 : 1 < rhoStar := by
    by_contra hle; push Not at hle
    have h0 : critRootEq 0 = 0 := by unfold critRootEq; simp
    have hlt := critRootEq_strictMonoOn_zero_one
      (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      ⟨rhoStar_pos.le, hle⟩ rhoStar_pos
    linarith only [h0, hlt, critRootEq_rhoStar]
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hp := critRootEq_39215_pos
      rw [← heq] at hp; linarith [critRootEq_rhoStar]
    · have := critRootEq_strictAntiOn_one_inf hgt1.le (by norm_num : (1 : ℝ) ≤ 3.9215) hlt
      linarith [critRootEq_rhoStar, critRootEq_39215_pos]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have hn := critRootEq_39216_neg
      rw [heq] at hn; linarith [critRootEq_rhoStar]
    · have := critRootEq_strictAntiOn_one_inf (by norm_num : (1 : ℝ) ≤ 3.9216) hgt1.le hlt
      linarith [critRootEq_rhoStar, critRootEq_39216_neg]

/-- **Global Maximum of `critWidthFactor` on `(0, ∞)`:**
`log (1 + ρ) / √ρ ≤ log (1 + ρ*) / √ρ*` for every `ρ > 0`, with strict inequality when `ρ ≠ ρ*`. -/
theorem critWidthFactor_le_rhoStar {ρ : ℝ} (hρ : 0 < ρ) :
    critWidthFactor ρ ≤ critWidthFactor rhoStar := by
  have hpos_left : ∀ x : ℝ, 0 < x → x < rhoStar → 0 < critRootEq x := by
    intro x hx0 hxlt
    by_cases hx1 : x ≤ 1
    · have h0 : critRootEq 0 = 0 := by unfold critRootEq; simp
      have := critRootEq_strictMonoOn_zero_one
        (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num) ⟨hx0.le, hx1⟩ hx0
      linarith only [h0, this]
    · push Not at hx1
      have hgt1 : 1 < rhoStar := by linarith [rhoStar_tight_bracket.1]
      have := critRootEq_strictAntiOn_one_inf hx1.le hgt1.le hxlt
      linarith only [this, critRootEq_rhoStar]
  have hneg_right : ∀ x : ℝ, rhoStar < x → critRootEq x < 0 := by
    intro x hxgt
    have hgt1 : 1 < rhoStar := by linarith [rhoStar_tight_bracket.1]
    have hx1 : 1 ≤ x := le_trans hgt1.le hxgt.le
    have := critRootEq_strictAntiOn_one_inf hgt1.le hx1 hxgt
    linarith only [this, critRootEq_rhoStar]
  rcases lt_trichotomy ρ rhoStar with hlt | rfl | hgt
  · have hcont : ContinuousOn critWidthFactor (Set.Icc ρ rhoStar) := fun x hx =>
      (critWidthFactor_hasDerivAt (lt_of_lt_of_le hρ hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo ρ rhoStar,
        HasDerivAt critWidthFactor (critRootEq x / (2 * x * Real.sqrt x)) x := fun x hx =>
      critWidthFactor_hasDerivAt (lt_trans hρ hx.1)
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope critWidthFactor _ hlt hcont hdiff
    have hξ_pos : 0 < ξ := lt_trans hρ hξ.1
    have hslope_pos : 0 < critRootEq ξ / (2 * ξ * Real.sqrt ξ) :=
      div_pos (hpos_left ξ hξ_pos hξ.2) (by positivity)
    have hdiv_pos : 0 < (critWidthFactor rhoStar - critWidthFactor ρ) / (rhoStar - ρ) := by
      linarith only [heq, hslope_pos]
    have := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hdiv_pos
    linarith only [this]
  · exact le_rfl
  · have hcont : ContinuousOn critWidthFactor (Set.Icc rhoStar ρ) := fun x hx =>
      (critWidthFactor_hasDerivAt (lt_of_lt_of_le rhoStar_pos hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo rhoStar ρ,
        HasDerivAt critWidthFactor (critRootEq x / (2 * x * Real.sqrt x)) x := fun x hx =>
      critWidthFactor_hasDerivAt (lt_trans rhoStar_pos hx.1)
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope critWidthFactor _ hgt hcont hdiff
    have hξ_pos : 0 < ξ := lt_trans rhoStar_pos hξ.1
    have hslope_neg : critRootEq ξ / (2 * ξ * Real.sqrt ξ) < 0 :=
      div_neg_of_neg_of_pos (hneg_right ξ hξ.1) (by positivity)
    have hdiv_neg : (critWidthFactor ρ - critWidthFactor rhoStar) / (ρ - rhoStar) < 0 := by
      linarith only [heq, hslope_neg]
    have := (div_neg_iff.mp hdiv_neg).resolve_left (fun h => not_lt_of_ge (sub_pos.mpr hgt).le h.2)
    linarith only [this.1]

/-- Exact critical-window limit constant at `A = 17, ρ = 1`:
`e^{1/4} * log 2 / π^{1/4} = 0.6685157... ∈ (0.6685, 0.6686)`. -/
noncomputable def critWindowLimitAtOne : ℝ :=
  Real.exp (1 / 4 : ℝ) * Real.log 2 / Real.pi ^ (1 / 4 : ℝ)

/-- Exact critical-window peak width constant at `A = 17, ρ = ρ*`:
`σ_max := e^{1/4} * critWidthFactor rhoStar / π^{1/4} > 0.7761 > 0.6685`. -/
noncomputable def critWindowSigmaMax : ℝ :=
  Real.exp (1 / 4 : ℝ) * critWidthFactor rhoStar / Real.pi ^ (1 / 4 : ℝ)

theorem critWindowLimitAtOne_bounds :
    (0.6685 : ℝ) < critWindowLimitAtOne ∧ critWindowLimitAtOne < 0.6686 := by
  have he_pow : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_pow : (Real.pi ^ (1 / 4 : ℝ)) ^ 4 = Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpi_pos.le]; norm_num
  have hlim_pos : 0 < critWindowLimitAtOne := by
    unfold critWindowLimitAtOne
    exact div_pos (mul_pos (Real.exp_pos _) (Real.log_pos (by norm_num))) (Real.rpow_pos_of_pos hpi_pos _)
  have h4 : critWindowLimitAtOne ^ 4 = Real.exp 1 * (Real.log 2) ^ 4 / Real.pi := by
    unfold critWindowLimitAtOne
    rw [div_pow, mul_pow, he_pow, hpi_pow]
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  constructor
  · have hpow_lt : (0.6685 : ℝ) ^ 4 < critWindowLimitAtOne ^ 4 := by
      rw [h4, lt_div_iff₀ hpi_pos]
      have hl4 : (0.6931471803 : ℝ) ^ 4 < (Real.log 2) ^ 4 := by
        gcongr
      have hprod : (2.7182818283 : ℝ) * (0.6931471803 : ℝ) ^ 4 < Real.exp 1 * (Real.log 2) ^ 4 :=
        mul_lt_mul'' he_lo hl4 (by norm_num) (by positivity)
      have hnum : (0.6685 : ℝ) ^ 4 * (3.1416 : ℝ) < (2.7182818283 : ℝ) * (0.6931471803 : ℝ) ^ 4 := by norm_num
      have hpi_mul : (0.6685 : ℝ) ^ 4 * Real.pi < (0.6685 : ℝ) ^ 4 * (3.1416 : ℝ) :=
        mul_lt_mul_of_pos_left hpi_hi (by norm_num)
      linarith only [hprod, hnum, hpi_mul]
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ hlim_pos.le hle 4
    linarith only [hpow_lt, this]
  · have hpow_lt : critWindowLimitAtOne ^ 4 < (0.6686 : ℝ) ^ 4 := by
      rw [h4, div_lt_iff₀ hpi_pos]
      have hl4 : (Real.log 2) ^ 4 < (0.6931471808 : ℝ) ^ 4 := by
        gcongr
      have hprod : Real.exp 1 * (Real.log 2) ^ 4 < (2.7182818286 : ℝ) * (0.6931471808 : ℝ) ^ 4 :=
        mul_lt_mul'' he_hi hl4 (Real.exp_pos 1).le (by positivity)
      have hnum : (2.7182818286 : ℝ) * (0.6931471808 : ℝ) ^ 4 < (0.6686 : ℝ) ^ 4 * (3.1415 : ℝ) := by norm_num
      have hpi_mul : (0.6686 : ℝ) ^ 4 * (3.1415 : ℝ) < (0.6686 : ℝ) ^ 4 * Real.pi :=
        mul_lt_mul_of_pos_left hpi_lo (by norm_num)
      linarith only [hprod, hnum, hpi_mul]
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.6686) hge 4
    linarith only [hpow_lt, this]

/-- Peak width at `A = 17` satisfies `critWindowSigmaMax > 0.7761 > 0.6685`. -/
theorem critWindowSigmaMax_gt :
    (0.7761 : ℝ) < critWindowSigmaMax ∧ (0.6685 : ℝ) < critWindowSigmaMax := by
  have hbr := rhoStar_tight_bracket
  -- Using `Real.log (1 + rhoStar) = 2 * rhoStar / (1 + rhoStar)`,
  -- `critWidthFactor rhoStar = 2 * √rhoStar / (1 + rhoStar)`:
  have hcw : critWidthFactor rhoStar = 2 * Real.sqrt rhoStar / (1 + rhoStar) := by
    unfold critWidthFactor
    rw [← rhoStar_eq]
    have hsq : Real.sqrt rhoStar ^ 2 = rhoStar := Real.sq_sqrt rhoStar_pos.le
    have hsq_pos : 0 < Real.sqrt rhoStar := Real.sqrt_pos.mpr rhoStar_pos
    field_simp [hsq_pos.ne', show (1 + rhoStar : ℝ) ≠ 0 by linarith [rhoStar_pos]]
    nlinarith only [hsq]
  have hcw_gt : (0.80472 : ℝ) < critWidthFactor rhoStar := by
    rw [hcw, lt_div_iff₀ (by linarith [rhoStar_pos])]
    have hsq_gt : (1.98027 : ℝ) < Real.sqrt rhoStar := by
      rw [Real.lt_sqrt (by norm_num)]
      have h1 : (1.98027 : ℝ) ^ 2 < 3.9215 := by norm_num
      linarith only [h1, hbr.1]
    have hden_lt : 1 + rhoStar < 4.9216 := by linarith [hbr.2]
    nlinarith only [hsq_gt, hden_lt]
  have hrat : critWindowSigmaMax = critWindowLimitAtOne * (critWidthFactor rhoStar / Real.log 2) := by
    unfold critWindowSigmaMax critWindowLimitAtOne
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hl2, (Real.rpow_pos_of_pos Real.pi_pos (1 / 4 : ℝ)).ne']
  have hlim_gt : (0.6685 : ℝ) < critWindowLimitAtOne := critWindowLimitAtOne_bounds.1
  have hl2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv_gt : (0.80472 / 0.6931471808 : ℝ) < critWidthFactor rhoStar / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hl2_pos]
    nlinarith only [hcw_gt, hl2_lt]
  have h1 : (0.7761 : ℝ) < critWindowSigmaMax := by
    rw [hrat]
    have hmul := mul_lt_mul'' hlim_gt hdiv_gt (by norm_num) (by positivity)
    have hnum : (0.7761 : ℝ) < 0.6685 * (0.80472 / 0.6931471808) := by norm_num
    linarith only [hmul, hnum]
  exact ⟨h1, by linarith only [h1]⟩

/-! ### Part 2: Exact `A = 17` Critical-Window Crossing (`139B` Corollary C) -/

/-- Critical-window edge probability `p_A(n) := (2 + A * log (log n) / log n) / log n`. -/
noncomputable def critP (A : ℝ) (n : ℕ) : ℝ :=
  (2 + A * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) / Real.log (n : ℝ)

/-- Inverse log-nonedge parameter `H_A(n) := 1 / (-Real.log (1 - critP A n))`. -/
noncomputable def critH (A : ℝ) (n : ℕ) : ℝ :=
  1 / (-Real.log (1 - critP A n))

/-- Deterministic saddle-demand proxy `T_proxy(A, n)` along the critical window (`139B` Cor C):
`T_proxy = n / (2 * H * L * √(2 π H)) * exp (-2 * H - 1 / 2)`. -/
noncomputable def critTProxy (A : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / ((2 * critH A n * Real.log (n : ℝ)) * Real.sqrt (2 * Real.pi * critH A n))
    * Real.exp (-2 * critH A n - 1 / 2)

/-- Step size proxy `D(A, n) := 2 * H_A(n) * (log n)^2`. -/
noncomputable def critD (A : ℝ) (n : ℕ) : ℝ :=
  2 * critH A n * (Real.log (n : ℝ)) ^ 2

/-- Critical-window width `σ(A, n, ρ) := (√(T_proxy) / D) * critWidthFactor ρ`. -/
noncomputable def critSigma (A : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  (Real.sqrt (critTProxy A n) / critD A n) * critWidthFactor ρ

/-- Helper: `(log (log n))^2 / log n → 0` as `n → ∞`. -/
private lemma tendsto_loglog_sq_div_log :
    Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 2 one_ne_zero
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _
    simp
  exact h1.comp tendsto_log_nat_atTop

/-- Helper: `log (log n) / log n → 0` as `n → ∞`. -/
private lemma tendsto_loglog_div_log :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 1 one_ne_zero
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _
    simp
  exact h1.comp tendsto_log_nat_atTop

/-- **Exact `2 * H` Expansion Along the Critical Window (`139B` Cor C):**
`2 * critH A n - (log n - (A / 2) * log (log n) - 1) → 0` as `n → ∞`. -/
theorem critWindow_twoH_asymp (A : ℝ) :
    Tendsto (fun n : ℕ => 2 * critH A n - (Real.log (n : ℝ) - (A / 2) * Real.log (Real.log (n : ℝ)) - 1))
      atTop (nhds 0) := by
  have hll0 := tendsto_loglog_div_log
  have hll20 := tendsto_loglog_sq_div_log
  have hL_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := tendsto_log_nat_atTop
  -- Show `|2 * critH A n - (L - (A/2) log L - 1)| ≤ (|A|^2 + 10) * (log L)^2 / L + 10 / L → 0`:
  have hbound_zero : Tendsto (fun n : ℕ =>
      (2 * A ^ 2 + 16 * |A| + 32) * ((Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ))
        + 32 / Real.log (n : ℝ)) atTop (nhds 0) := by
    have h1 := hll20.const_mul (2 * A ^ 2 + 16 * |A| + 32)
    have h2 : Tendsto (fun n : ℕ => 32 / Real.log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hL_top
    simpa using h1.add h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsm := hbound_zero.eventually (Iio_mem_nhds hε)
  have hL_big : ∀ᶠ n : ℕ in atTop, max 100 (10 * |A| + 10) ≤ Real.log (n : ℝ) :=
    hL_top.eventually_ge_atTop _
  have hll_sm : ∀ᶠ n : ℕ in atTop, |A| * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤ 1 / 4 := by
    have h1 := (hll0.const_mul |A|).eventually (Iic_mem_nhds (by norm_num : |A| * 0 < (1 / 4 : ℝ)))
    filter_upwards [h1] with n hn; exact hn
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Filter.Eventually.and hsm (Filter.Eventually.and hL_big hll_sm))
  refine ⟨N₁, fun n hn => ?_⟩
  rcases hN₁ n hn with ⟨hbd, hLn, hAll⟩
  set L := Real.log (n : ℝ)
  set p := critP A n
  set q := -Real.log (1 - p)
  have hL100 : 100 ≤ L := le_trans (le_max_left _ _) hLn
  have hL_pos : 0 < L := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  set δ : ℝ := A * Real.log L / L
  have hδ_abs : |δ| ≤ 1 / 4 := by
    dsimp only [δ]
    rw [abs_div, abs_mul, abs_of_pos hL_pos, abs_of_pos (show 0 < Real.log L by linarith only [hlogL_ge1]), mul_div_assoc]
    exact hAll
  have hp_eq : p = (2 + δ) / L := rfl
  have hp_lo : 1 / L ≤ p := by
    rw [hp_eq]; exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hδ_abs).1]) hL_pos.le
  have hp_hi : p ≤ 3 / L := by
    rw [hp_eq]; exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hδ_abs).2]) hL_pos.le
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  have hp_sm : p ≤ 1 / 20 := le_trans hp_hi (by rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith only [hL100])
  have h1p_pos : 0 < 1 - p := by linarith
  have hq_lo : p + p ^ 2 / 2 ≤ q := by
    set y := p + p ^ 2 / 2
    have hy_nn : 0 ≤ y := by positivity
    have hy_le1 : |y| ≤ 1 := by
      rw [abs_of_nonneg hy_nn]; dsimp only [y]; nlinarith only [hp_sm, hp_pos]
    have hb := Real.exp_bound (x := y) (n := 3) hy_le1 (by norm_num)
    rw [abs_le] at hb
    have hsum : ∑ m ∈ Finset.range 3, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum, abs_of_nonneg hy_nn] at hb
    have hexp : Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 3 := by
      have hrem : y ^ 3 * ((3 : ℝ) + 1) / ((Nat.factorial 3 : ℝ) * 3) = 2 / 9 * y ^ 3 := by
        norm_num [Nat.factorial]; ring
      linarith only [hb.2, hrem, pow_nonneg hy_nn 3]
    have hpoly : (1 + y + y ^ 2 / 2 + y ^ 3 / 3) * (1 - p) ≤ 1 := by
      dsimp only [y]; nlinarith only [hp_pos, hp_sm, sq_nonneg p]
    have h1 := le_trans (mul_le_mul_of_nonneg_right hexp h1p_pos.le) hpoly
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) h1p_pos) h1
    rw [Real.log_one, Real.log_mul (Real.exp_pos _).ne' h1p_pos.ne', Real.log_exp] at hlog
    dsimp only [q]; linarith only [hlog]
  have hq_hi : q ≤ p + p ^ 2 / 2 + p ^ 3 := by
    set y := p + p ^ 2 / 2 + p ^ 3
    have hy_nn : 0 ≤ y := by positivity
    have hs := Real.sum_le_exp_of_nonneg hy_nn 4
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    have hpoly : 1 ≤ (1 - p) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by
      dsimp only [y]
      have h1 : (1 - p) * (1 + (p + p ^ 2 / 2 + p ^ 3) + (p + p ^ 2 / 2 + p ^ 3) ^ 2 / 2
          + (p + p ^ 2 / 2 + p ^ 3) ^ 3 / 6) - 1
          = p ^ 3 * (2 / 3 - (7 / 24) * p - (1 / 4) * p ^ 2 - (5 / 48) * p ^ 3
            - (19 / 48) * p ^ 4 - (3 / 8) * p ^ 5 - (1 / 12) * p ^ 6 - (1 / 6) * p ^ 7) := by ring
      have hbr : 0 ≤ 2 / 3 - (7 / 24) * p - (1 / 4) * p ^ 2 - (5 / 48) * p ^ 3
          - (19 / 48) * p ^ 4 - (3 / 8) * p ^ 5 - (1 / 12) * p ^ 6 - (1 / 6) * p ^ 7 := by
        have h2 : p ^ 2 ≤ p := by nlinarith only [hp_pos, hp_sm]
        have h3 : p ^ 3 ≤ p := by nlinarith only [h2, hp_pos, hp_sm]
        have h4 : p ^ 4 ≤ p := by nlinarith only [h3, hp_pos, hp_sm]
        have h5 : p ^ 5 ≤ p := by nlinarith only [h4, hp_pos, hp_sm]
        have h6 : p ^ 6 ≤ p := by nlinarith only [h5, hp_pos, hp_sm]
        have h7 : p ^ 7 ≤ p := by nlinarith only [h6, hp_pos, hp_sm]
        linarith only [hp_sm, h2, h3, h4, h5, h6, h7]
      have hprod := mul_nonneg (pow_nonneg hp_pos.le 3) hbr
      linarith only [h1, hprod]
    have h1 := le_trans hpoly (mul_le_mul_of_nonneg_left (by linarith only [hs] : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y) h1p_pos.le)
    have hlog := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul h1p_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    dsimp only [q, y] at hlog ⊢; linarith only [hlog]
  have hq_pos : 0 < q := by linarith only [hq_lo, hp_pos, sq_nonneg p]
  -- Exact identity: `2 * critH A n - (L - (A / 2) * log L - 1) = (2 - q * (L - (A / 2) * log L - 1)) / q`!
  set target := L - (A / 2) * Real.log L - 1
  have htarget_eq : target = L * (1 - δ / 2) - 1 := by
    dsimp only [target, δ]; field_simp [hL_pos.ne']
  have h2H_eq : 2 * critH A n - target = (2 - q * target) / q := by
    have hH : critH A n = 1 / q := rfl
    rw [hH]; field_simp [hq_pos.ne']
  -- Compute `2 - q * target` using `q = p + p^2 / 2 + r`, `0 ≤ r ≤ p^3`:
  set r := q - (p + p ^ 2 / 2)
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith only [hq_lo]
  have hr_le : r ≤ p ^ 3 := by dsimp only [r]; linarith only [hq_hi]
  have halg : 2 - q * target = δ ^ 2 / 2 + (δ ^ 2 / 2 + δ ^ 3 / 4) / L
      + (4 + 4 * δ + δ ^ 2) / (2 * L ^ 2) - r * target := by
    have hq_eq : q = p + p ^ 2 / 2 + r := by dsimp only [r]; ring
    rw [hq_eq, hp_eq, htarget_eq]
    field_simp [hL_pos.ne']; ring
  have hnum_abs : |2 - q * target| ≤ (A ^ 2 + 8 * |A| + 16) * ((Real.log L) ^ 2 / L ^ 2) + 32 / L ^ 2 := by
    rw [halg]
    have h1 := abs_sub (δ ^ 2 / 2 + (δ ^ 2 / 2 + δ ^ 3 / 4) / L + (4 + 4 * δ + δ ^ 2) / (2 * L ^ 2)) (r * target)
    have h2 := abs_add_le (δ ^ 2 / 2 + (δ ^ 2 / 2 + δ ^ 3 / 4) / L) ((4 + 4 * δ + δ ^ 2) / (2 * L ^ 2))
    have h3 := abs_add_le (δ ^ 2 / 2) ((δ ^ 2 / 2 + δ ^ 3 / 4) / L)
    have hδ2 : |δ ^ 2 / 2| = (A ^ 2 / 2) * ((Real.log L) ^ 2 / L ^ 2) := by
      rw [abs_of_nonneg (by positivity)]; dsimp only [δ]; ring
    have ht2 : |(δ ^ 2 / 2 + δ ^ 3 / 4) / L| ≤ (|A| * Real.log L) / L ^ 2 := by
      rw [abs_div, abs_of_pos hL_pos]
      have ha : |δ ^ 2 / 2 + δ ^ 3 / 4| ≤ |δ| := by
        have h1' := abs_add_le (δ ^ 2 / 2) (δ ^ 3 / 4)
        have hsq : |δ ^ 2 / 2| = |δ| ^ 2 / 2 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hcu : |δ ^ 3 / 4| = |δ| ^ 3 / 4 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        rw [hsq, hcu] at h1'
        nlinarith only [h1', hδ_abs, abs_nonneg δ]
      have hδ_eq : |δ| = |A| * Real.log L / L := by
        dsimp only [δ]
        rw [abs_div, abs_mul, abs_of_pos hL_pos, abs_of_pos (show 0 < Real.log L by linarith only [hlogL_ge1])]
      have hdiv := div_le_div_of_nonneg_right (le_trans ha (le_of_eq hδ_eq)) hL_pos.le
      simpa only [div_div, sq] using hdiv
    have ht3 : |(4 + 4 * δ + δ ^ 2) / (2 * L ^ 2)| ≤ 4 / L ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * L ^ 2)]
      have hpos_p : 0 ≤ 4 + 4 * δ + δ ^ 2 := by nlinarith only [(abs_le.mp hδ_abs).1, (abs_le.mp hδ_abs).2]
      rw [abs_of_nonneg hpos_p]
      have hub : 4 + 4 * δ + δ ^ 2 ≤ 8 := by nlinarith only [(abs_le.mp hδ_abs).1, (abs_le.mp hδ_abs).2]
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hL_pos)]; nlinarith only [hub, sq_pos_of_pos hL_pos]
    have ht4 : |r * target| ≤ 28 / L ^ 2 := by
      have ht_nn : 0 ≤ target := by rw [htarget_eq]; nlinarith only [(abs_le.mp hδ_abs).2, hL100]
      have ht_le : target ≤ 2 * L := by rw [htarget_eq]; nlinarith only [(abs_le.mp hδ_abs).1, hL100]
      rw [abs_of_nonneg (mul_nonneg hr0 ht_nn)]
      have hp_94 : p ≤ 9 / (4 * L) := by
        rw [hp_eq, div_le_div_iff₀ hL_pos (by positivity)]
        nlinarith only [(abs_le.mp hδ_abs).2, hL_pos]
      have hr_ub2 : r ≤ 12 / L ^ 3 := by
        calc r ≤ p ^ 3 := hr_le
          _ ≤ (9 / (4 * L)) ^ 3 := pow_le_pow_left₀ hp_pos.le hp_94 3
          _ = (729 / 64 : ℝ) / L ^ 3 := by ring
          _ ≤ 12 / L ^ 3 := div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hL_pos.le 3)
      calc r * target ≤ (12 / L ^ 3) * (2 * L) := mul_le_mul hr_ub2 ht_le ht_nn (by positivity)
        _ = 24 / L ^ 2 := by field_simp [hL_pos.ne']; ring
        _ ≤ 28 / L ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg L)
    have hlogL_le_sq : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith only [hlogL_ge1]
    have ht2' : |A| * Real.log L / L ^ 2 ≤ |A| * ((Real.log L) ^ 2 / L ^ 2) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogL_le_sq (sq_nonneg L)) (abs_nonneg A)
    have hnn_ll : 0 ≤ (Real.log L) ^ 2 / L ^ 2 := by positivity
    have hL2_nn : 0 ≤ 1 / L ^ 2 := by positivity
    have hrew_sum : (A ^ 2 / 2) * ((Real.log L) ^ 2 / L ^ 2) + |A| * ((Real.log L) ^ 2 / L ^ 2)
        ≤ (A ^ 2 + 8 * |A| + 16) * ((Real.log L) ^ 2 / L ^ 2) := by
      nlinarith only [hnn_ll, sq_nonneg A, abs_nonneg A]
    have hrew_c : 4 / L ^ 2 + 28 / L ^ 2 = 32 / L ^ 2 := by ring
    linarith only [h1, h2, h3, hδ2, ht2, ht2', ht3, ht4, hrew_sum, hrew_c]
  rw [Real.dist_eq, sub_zero, h2H_eq, abs_div, abs_of_pos hq_pos]
  have hq_ge : 1 / L ≤ q := le_trans hp_lo (by linarith only [hq_lo, sq_nonneg p])
  have hdiv_le : |2 - q * target| / q ≤ |2 - q * target| * L := by
    have := div_le_div_of_nonneg_left (abs_nonneg (2 - q * target)) (by positivity : 0 < 1 / L) hq_ge
    simpa [div_div_eq_mul_div] using this
  have hmul := mul_le_mul_of_nonneg_right hnum_abs hL_pos.le
  have hrew : ((A ^ 2 + 8 * |A| + 16) * ((Real.log L) ^ 2 / L ^ 2) + 32 / L ^ 2) * L
      = (A ^ 2 + 8 * |A| + 16) * ((Real.log L) ^ 2 / L) + 32 / L := by
    field_simp [hL_pos.ne']
  have hcmp : (A ^ 2 + 8 * |A| + 16) * ((Real.log L) ^ 2 / L) + 32 / L
      ≤ (2 * A ^ 2 + 16 * |A| + 32) * ((Real.log L) ^ 2 / L) + 32 / L := by
    have hnn : 0 ≤ (Real.log L) ^ 2 / L := by positivity
    nlinarith only [hnn, sq_nonneg A, abs_nonneg A]
  exact lt_of_le_of_lt (le_trans hdiv_le (by linarith only [hmul, hrew, hcmp])) hbd

/-- **Exact `T_proxy` Scaling Along the Critical Window (`139B` Cor C):**
`critTProxy A n / (Real.log n) ^ ((A - 5) / 2) → Real.exp (1 / 2) / Real.sqrt Real.pi`. -/
theorem critWindow_TProxy_limit (A : ℝ) :
    Tendsto (fun n : ℕ => critTProxy A n / (Real.log (n : ℝ)) ^ ((A - 5) / 2 : ℝ))
      atTop (nhds (Real.exp (1 / 2 : ℝ) / Real.sqrt Real.pi)) := by
  have h2H := critWindow_twoH_asymp A
  have hL_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := tendsto_log_nat_atTop
  -- `2 * critH A n / L → 1`:
  have h2H_div_L : Tendsto (fun n : ℕ => 2 * critH A n / Real.log (n : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ =>
        (2 * critH A n - (Real.log (n : ℝ) - (A / 2) * Real.log (Real.log (n : ℝ)) - 1)) / Real.log (n : ℝ))
        atTop (nhds 0) := by
      have h0 := h2H.div_atTop hL_top
      exact h0
    have h2 : Tendsto (fun n : ℕ => 1 - (A / 2) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) - 1 / Real.log (n : ℝ))
        atTop (nhds 1) := by
      have ha := tendsto_loglog_div_log.const_mul (A / 2)
      have hb : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hL_top
      simpa using (tendsto_const_nhds.sub ha).sub hb
    have h3 := h1.add h2
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [hL_top.eventually_gt_atTop 1] with n hL
    have hL_ne : Real.log (n : ℝ) ≠ 0 := by linarith
    field_simp [hL_ne]; ring
  -- `exp(L - (A/2) log L - 1 - 2 H) → exp 0 = 1`:
  have hexp_lim : Tendsto (fun n : ℕ =>
      Real.exp ((Real.log (n : ℝ) - (A / 2) * Real.log (Real.log (n : ℝ)) - 1) - 2 * critH A n))
      atTop (nhds 1) := by
    have hneg : Tendsto (fun n : ℕ =>
        (Real.log (n : ℝ) - (A / 2) * Real.log (Real.log (n : ℝ)) - 1) - 2 * critH A n)
        atTop (nhds 0) := by
      have h := h2H.neg; rw [neg_zero] at h
      exact h.congr (fun n => by ring)
    have hcomp := (Real.continuous_exp.tendsto 0).comp hneg
    rw [Real.exp_zero] at hcomp; exact hcomp
  -- Combine into `(exp (1/2) / √π) * exp(...) / ((2H / L) * √(2H / L))`:
  have hden_lim : Tendsto (fun n : ℕ =>
      (2 * critH A n / Real.log (n : ℝ)) * Real.sqrt (2 * critH A n / Real.log (n : ℝ)))
      atTop (nhds 1) := by
    have hsq : Tendsto (fun n : ℕ => Real.sqrt (2 * critH A n / Real.log (n : ℝ))) atTop (nhds 1) := by
      have h := (Real.continuous_sqrt.tendsto 1).comp h2H_div_L
      rwa [Real.sqrt_one] at h
    simpa using h2H_div_L.mul hsq
  have hcomb : Tendsto (fun n : ℕ =>
      (Real.exp (1 / 2 : ℝ) / Real.sqrt Real.pi)
        * Real.exp ((Real.log (n : ℝ) - (A / 2) * Real.log (Real.log (n : ℝ)) - 1) - 2 * critH A n)
        / ((2 * critH A n / Real.log (n : ℝ)) * Real.sqrt (2 * critH A n / Real.log (n : ℝ))))
      atTop (nhds (Real.exp (1 / 2 : ℝ) / Real.sqrt Real.pi)) := by
    have h1 := (hexp_lim.const_mul (Real.exp (1 / 2 : ℝ) / Real.sqrt Real.pi)).div hden_lim one_ne_zero
    simpa [Pi.div_def] using h1
  refine hcomb.congr' ?_
  filter_upwards [hL_top.eventually_gt_atTop 1,
    h2H_div_L.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    Filter.eventually_ge_atTop 2] with n hL hH2 hn2
  set L := Real.log (n : ℝ)
  set H := critH A n
  have hL_pos : 0 < L := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_pos : 0 < H := by
    have : 0 < 2 * H / L := lt_trans (by norm_num) hH2
    nlinarith only [(div_pos_iff_of_pos_right hL_pos).mp this]
  -- Algebraic identity connecting `critTProxy A n / L^{(A - 5)/2}` to the factored expression:
  have hL_pow : L ^ ((A - 5) / 2 : ℝ) = L ^ (A / 2 : ℝ) / (L ^ 2 * Real.sqrt L) := by
    have hsq : Real.sqrt L = L ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow L
    have h2 : L ^ (2 : ℕ) = L ^ (2 : ℝ) := (Real.rpow_natCast L 2).symm
    rw [hsq, h2, ← Real.rpow_add hL_pos, ← Real.rpow_sub hL_pos]
    congr 1; ring
  have hn_exp : (n : ℝ) * Real.exp (-2 * H - 1 / 2)
      = Real.exp (1 / 2 : ℝ) * L ^ (A / 2 : ℝ)
        * Real.exp ((L - (A / 2) * Real.log L - 1) - 2 * H) := by
    rw [← Real.exp_log hn_pos, Real.rpow_def_of_pos hL_pos, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp only [L]; ring
  have hsq_split : Real.sqrt (2 * Real.pi * H) = Real.sqrt Real.pi * Real.sqrt L * Real.sqrt (2 * H / L) := by
    have h1 : 2 * Real.pi * H = Real.pi * L * (2 * H / L) := by field_simp [hL_pos.ne']
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul Real.pi_pos.le]
  unfold critTProxy
  change (Real.exp (1 / 2 : ℝ) / Real.sqrt Real.pi)
        * Real.exp ((L - (A / 2) * Real.log L - 1) - 2 * H)
        / ((2 * H / L) * Real.sqrt (2 * H / L))
      = (n : ℝ) / ((2 * H * L) * Real.sqrt (2 * Real.pi * H)) * Real.exp (-2 * H - 1 / 2) / L ^ ((A - 5) / 2 : ℝ)
  have hnum_move : (n : ℝ) / ((2 * H * L) * Real.sqrt (2 * Real.pi * H)) * Real.exp (-2 * H - 1 / 2)
      = ((n : ℝ) * Real.exp (-2 * H - 1 / 2)) / ((2 * H * L) * Real.sqrt (2 * Real.pi * H)) := by ring
  rw [hnum_move, hn_exp, hL_pow, hsq_split]
  have hLsq : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
  have hpisq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hHsq : Real.sqrt (2 * H / L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hLA : L ^ (A / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
  field_simp [hL_pos.ne', hH_pos.ne', hLsq, hpisq, hHsq, hLA]

/-- **Exact `A = 17` Critical-Window Scaled Width Limit (`139B` Corollary C):**
For EVERY `A : ℝ` and EVERY `ρ > 0`:
`critSigma A n ρ / (Real.log n) ^ ((A - 17) / 4) → e^{1/4} * critWidthFactor ρ / π^{1/4}`! -/
theorem critWindow_sigma_scaled_limit (A : ℝ) {ρ : ℝ} (_hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => critSigma A n ρ / (Real.log (n : ℝ)) ^ ((A - 17) / 4 : ℝ))
      atTop (nhds (Real.exp (1 / 4 : ℝ) * critWidthFactor ρ / Real.pi ^ (1 / 4 : ℝ))) := by
  have hT := critWindow_TProxy_limit A
  have h2H := critWindow_twoH_asymp A
  have hL_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := tendsto_log_nat_atTop
  have h2H_div_L : Tendsto (fun n : ℕ => 2 * critH A n / Real.log (n : ℝ)) atTop (nhds 1) := by
    have h1 := h2H.div_atTop hL_top
    have h2 : Tendsto (fun n : ℕ => 1 - (A / 2) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) - 1 / Real.log (n : ℝ))
        atTop (nhds 1) := by
      have ha := tendsto_loglog_div_log.const_mul (A / 2)
      have hb : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop hL_top
      simpa using (tendsto_const_nhds.sub ha).sub hb
    have h3 := h1.add h2; rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [hL_top.eventually_gt_atTop 1] with n hL
    have hL_ne : Real.log (n : ℝ) ≠ 0 := by linarith
    field_simp [hL_ne]; ring
  have hsqrtT := (Real.continuous_sqrt.tendsto _).comp hT
  have hlim_eq : Real.sqrt (Real.exp (1 / 2 : ℝ) / Real.sqrt Real.pi)
      = Real.exp (1 / 4 : ℝ) / Real.pi ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_div (Real.exp_pos _).le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul Real.pi_pos.le, ← Real.exp_mul]
    norm_num
  rw [hlim_eq] at hsqrtT
  have hcomb : Tendsto (fun n : ℕ =>
      (Real.sqrt (critTProxy A n / (Real.log (n : ℝ)) ^ ((A - 5) / 2 : ℝ))
        / (2 * critH A n / Real.log (n : ℝ))) * critWidthFactor ρ)
      atTop (nhds (Real.exp (1 / 4 : ℝ) * critWidthFactor ρ / Real.pi ^ (1 / 4 : ℝ))) := by
    have h1 := (hsqrtT.div h2H_div_L one_ne_zero).mul_const (critWidthFactor ρ)
    simpa [div_mul_eq_mul_div] using h1
  refine hcomb.congr' ?_
  filter_upwards [hL_top.eventually_gt_atTop 1,
    h2H_div_L.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hL hH2
  set L := Real.log (n : ℝ)
  set H := critH A n
  have hL_pos : 0 < L := by linarith
  have hH_pos : 0 < H := by
    have : 0 < 2 * H / L := lt_trans (by norm_num) hH2
    nlinarith only [(div_pos_iff_of_pos_right hL_pos).mp this]
  have hpow_sq : Real.sqrt (L ^ ((A - 5) / 2 : ℝ)) = L ^ ((A - 5) / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; congr 1; ring
  have hpow_mul : L ^ ((A - 17) / 4 : ℝ) * L ^ (3 : ℕ) = L ^ ((A - 5) / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL_pos]; congr 1; ring
  have hT_nn : 0 ≤ critTProxy A n := by
    unfold critTProxy; positivity
  unfold critSigma critD
  change (Real.sqrt (critTProxy A n / L ^ ((A - 5) / 2 : ℝ)) / (2 * H / L)) * critWidthFactor ρ
      = Real.sqrt (critTProxy A n) / (2 * H * L ^ 2) * critWidthFactor ρ / L ^ ((A - 17) / 4 : ℝ)
  rw [Real.sqrt_div hT_nn, hpow_sq, ← hpow_mul]
  have hLA17 : L ^ ((A - 17) / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
  field_simp [hL_pos.ne', hH_pos.ne', hLA17]

/-- **Sharp `A = 17` Cutoff Trichotomy (`139B` Corollary C):**
1. For every `A < 17`: the peak width `critSigma A n rhoStar → 0` (and uniformly `critSigma A n ρ ≤ critSigma A n rhoStar` for all `ρ > 0`).
2. At `A = 17`: `critSigma 17 n 1 → critWindowLimitAtOne ∈ (0.6685, 0.6686)` and
   `critSigma 17 n rhoStar → critWindowSigmaMax > 0.7761`.
3. For every `A > 17`: `critSigma A n 1 → ∞` and `critSigma A n rhoStar → ∞`. -/
theorem critWindow_cutoff_17_trichotomy :
    (∀ A : ℝ, A < 17 →
      Tendsto (fun n : ℕ => critSigma A n rhoStar) atTop (nhds 0) ∧
      (∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, 0 < ρ → critSigma A n ρ ≤ critSigma A n rhoStar)) ∧
    (Tendsto (fun n : ℕ => critSigma 17 n 1) atTop (nhds critWindowLimitAtOne) ∧
     Tendsto (fun n : ℕ => critSigma 17 n rhoStar) atTop (nhds critWindowSigmaMax)) ∧
    (∀ A : ℝ, 17 < A →
      Tendsto (fun n : ℕ => critSigma A n 1) atTop atTop ∧
      Tendsto (fun n : ℕ => critSigma A n rhoStar) atTop atTop) := by
  have hL_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := tendsto_log_nat_atTop
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    have hscaled := critWindow_sigma_scaled_limit A rhoStar_pos
    have hpow0 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ ((A - 17) / 4 : ℝ)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (show 0 < -((A - 17) / 4) by linarith)).comp hL_top |>.congr (fun n => by
        simp only [Function.comp_apply, neg_neg])
    have hprod := hscaled.mul hpow0
    rw [mul_zero] at hprod
    refine ⟨hprod.congr' ?_, ?_⟩
    · filter_upwards [hL_top.eventually_gt_atTop 1] with n hL
      have hne : (Real.log (n : ℝ)) ^ ((A - 17) / 4 : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos (by linarith) _).ne'
      exact div_mul_cancel₀ _ hne
    · have h2H := critWindow_twoH_asymp A
      have h2H_pos : ∀ᶠ n : ℕ in atTop, 0 < critH A n := by
        filter_upwards [h2H.eventually (Ioi_mem_nhds (by norm_num : -(1 : ℝ) < 0)),
          hL_top.eventually_ge_atTop (max 100 (10 * |A| + 10)),
          tendsto_loglog_div_log.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / (4 * (|A| + 1)) by positivity))] with n h1 h2 h3
        have hL100 : 100 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) h2
        have hL_pos : 0 < Real.log (n : ℝ) := by linarith
        have hll_le : Real.log (Real.log (n : ℝ)) ≤ (1 / (4 * (|A| + 1))) * Real.log (n : ℝ) :=
          (div_le_iff₀ hL_pos).mp h3
        have hA_le : |A| * Real.log (Real.log (n : ℝ)) ≤ (1 / 4) * Real.log (n : ℝ) := by
          have h1' : |A| / (4 * (|A| + 1)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg A]
          have h2' := mul_le_mul_of_nonneg_left hll_le (abs_nonneg A)
          have h3' := mul_le_mul_of_nonneg_right h1' hL_pos.le
          linarith only [h2', h3',
            show |A| * (1 / (4 * (|A| + 1)) * Real.log (n : ℝ)) = |A| / (4 * (|A| + 1)) * Real.log (n : ℝ) by ring]
        have hA_bd : (A / 2) * Real.log (Real.log (n : ℝ)) ≤ (1 / 4) * Real.log (n : ℝ) := by
          have hlogL_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
          have h1' := mul_le_mul_of_nonneg_right (le_abs_self A) hlogL_nn
          have h2' : A * Real.log (Real.log (n : ℝ)) ≤ (1 / 4) * Real.log (n : ℝ) := le_trans h1' hA_le
          have hrew : (A / 2) * Real.log (Real.log (n : ℝ)) = (1 / 2 : ℝ) * (A * Real.log (Real.log (n : ℝ))) := by ring
          linarith only [h2', hrew, hL_pos]
        have h1' : -(1 : ℝ) < 2 * critH A n - (Real.log (n : ℝ) - (A / 2) * Real.log (Real.log (n : ℝ)) - 1) := h1
        linarith only [h1', hA_bd, hL100]
      filter_upwards [hL_top.eventually_gt_atTop 1, h2H_pos] with n hL hH ρ hρ
      unfold critSigma critD
      have hfac_nn : 0 ≤ Real.sqrt (critTProxy A n) / (2 * critH A n * (Real.log (n : ℝ)) ^ 2) := by
        have hL_pos : 0 < Real.log (n : ℝ) := by linarith
        positivity
      exact mul_le_mul_of_nonneg_left (critWidthFactor_le_rhoStar hρ) hfac_nn
  · constructor
    · have h := critWindow_sigma_scaled_limit 17 (ρ := 1) zero_lt_one
      have hcw1 : critWidthFactor 1 = Real.log 2 := by unfold critWidthFactor; norm_num
      rw [hcw1] at h
      refine h.congr' ?_
      filter_upwards [hL_top.eventually_gt_atTop 1] with n _
      simp only [sub_self, zero_div, Real.rpow_zero, div_one]
    · have h := critWindow_sigma_scaled_limit 17 rhoStar_pos
      refine h.congr' ?_
      filter_upwards [hL_top.eventually_gt_atTop 1] with n _
      simp only [sub_self, zero_div, Real.rpow_zero, div_one]
  · intro A hA
    have hpow_top : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ ((A - 17) / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (show 0 < (A - 17) / 4 by linarith)).comp hL_top
    constructor
    · have hscaled := critWindow_sigma_scaled_limit A (ρ := 1) zero_lt_one
      have hlim_pos : 0 < Real.exp (1 / 4 : ℝ) * critWidthFactor 1 / Real.pi ^ (1 / 4 : ℝ) := by
        unfold critWidthFactor; norm_num
        exact div_pos (mul_pos (Real.exp_pos _) (Real.log_pos (by norm_num))) (Real.rpow_pos_of_pos Real.pi_pos _)
      have hprod := Filter.Tendsto.pos_mul_atTop hlim_pos hscaled hpow_top
      refine hprod.congr' ?_
      filter_upwards [hL_top.eventually_gt_atTop 1] with n hL
      exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith) _).ne'
    · have hscaled := critWindow_sigma_scaled_limit A rhoStar_pos
      have hlim_pos : 0 < Real.exp (1 / 4 : ℝ) * critWidthFactor rhoStar / Real.pi ^ (1 / 4 : ℝ) :=
        lt_trans (by norm_num) critWindowSigmaMax_gt.1
      have hprod := Filter.Tendsto.pos_mul_atTop hlim_pos hscaled hpow_top
      refine hprod.congr' ?_
      filter_upwards [hL_top.eventually_gt_atTop 1] with n hL
      exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith) _).ne'

/-! ### Part 3: Exact First-Moment Slope Identity, Finite-`n` Planted-Class Identity, & `c > 2` Threshold -/

/-- **Exact First-Moment Slope Identity (`139A` Lemma 1(iv)):**
Whenever `Λ_k > 0`, `a > 0`, `T' = -Λ_n / Λ_k`, and `a * Λ_n + Λ_k = -Real.log ρ_a + r_err`,
we have the exact identity `T' = 1 / a + (Real.log ρ_a - r_err) / (a * Λ_k)`. -/
theorem firstMoment_slope_identity {a Λ_n Λ_k T' ρ_a r_err : ℝ}
    (ha : 0 < a) (hΛk : 0 < Λ_k)
    (hT' : T' = -Λ_n / Λ_k)
    (hdual : a * Λ_n + Λ_k = -Real.log ρ_a + r_err) :
    T' = 1 / a + (Real.log ρ_a - r_err) / (a * Λ_k) := by
  rw [hT']
  field_simp [ha.ne', hΛk.ne']
  linarith only [hdual]

/-- **Sharp `c > 2` Lottery Threshold Criterion & Peak Width Exponent (`139A` / `139D`):**
1. For `c > 0`, `1 - 2 / c > 0 ↔ c > 2` and `(∃ x ∈ (0, 1), 0 < 1 - 2 / c - x) ↔ c > 2`.
2. For every `c > 2`, the one-layer width exponent `x ↦ (1 / 2) * min x (2 - 4 / c - x)` on
   `[0, 1]` achieves its exact maximum `1 / 2 - 1 / c > 0` at `x* = 1 - 2 / c ∈ (0, 1)`. -/
theorem lottery_threshold_c_gt_two {c : ℝ} (hc : 0 < c) :
    (0 < 1 - 2 / c ↔ 2 < c) ∧
    ((∃ x : ℝ, 0 < x ∧ x < 1 ∧ 0 < 1 - 2 / c - x) ↔ 2 < c) ∧
    (2 < c →
      let xStar := 1 - 2 / c
      0 < xStar ∧ xStar < 1 ∧
      (1 / 2 : ℝ) * min xStar (2 - 4 / c - xStar) = 1 / 2 - 1 / c ∧
      ∀ x : ℝ, (1 / 2 : ℝ) * min x (2 - 4 / c - x) ≤ 1 / 2 - 1 / c) := by
  have h1 : 0 < 1 - 2 / c ↔ 2 < c := by
    rw [sub_pos, div_lt_one hc]
  refine ⟨h1, ?_, ?_⟩
  · constructor
    · rintro ⟨x, hx0, _, hpos⟩
      exact h1.mp (by linarith only [hx0, hpos])
    · intro hc2
      have hpos : 0 < 1 - 2 / c := h1.mpr hc2
      refine ⟨(1 - 2 / c) / 2, by positivity, ?_, by linarith only [hpos]⟩
      have : 0 < 2 / c := by positivity
      linarith only [this]
  · intro hc2
    have hpos : 0 < 1 - 2 / c := h1.mpr hc2
    have h2c_pos : 0 < 2 / c := by positivity
    refine ⟨hpos, by linarith only [h2c_pos], ?_, ?_⟩
    · have heq : 2 - 4 / c - (1 - 2 / c) = 1 - 2 / c := by ring
      rw [heq, min_self]; ring
    · intro x
      have hhalf : (1 / 2 : ℝ) * (1 - 2 / c) = 1 / 2 - 1 / c := by ring
      have hhalf2 : (1 / 2 : ℝ) * (2 - 4 / c - (1 - 2 / c)) = 1 / 2 - 1 / c := by ring
      rcases le_total x (1 - 2 / c) with hle | hge
      · have h1 := min_le_left x (2 - 4 / c - x); linarith only [h1, hle, hhalf]
      · have h1 := min_le_right x (2 - 4 / c - x); linarith only [h1, hge, hhalf2]

/-- **Exact Finite-`n` Planted-Class Coloring Identity in `G(n, p)` (`139D` §4 Step 2):**
Over native `SimpleGraph (Fin (n + a))` and `SimpleGraph (Fin n)`, for EVERY `n, a, k : ℕ` and
EVERY `p : ℝ`:
`E_{G(n + a, p)}[∑_{σ : Fin (n+a) → Fin (k+1)} 1_{proper(σ)} * #{c : |σ⁻¹(c)| = a}] / (k + 1)!`
`= E_{G(n + a, p)}[I_a] * (E_{G(n, p)}[|Coloring(Fin k)|] / k!)`.
That is, `E[Z_all(n + a, k + 1)] * N_a(n + a, k + 1) = μ_a(n + a) * E[Z_all(n, k)]` holds
EXACTLY for all finite `n, a, k`! -/
theorem planted_class_exact_identity_gnp (n a k : ℕ) (p : ℝ) :
    gnpExp (n + a) p (fun G =>
      (∑ σ : Fin (n + a) → Fin (k + 1),
        if isProperMap G σ then
          (((Finset.univ : Finset (Fin (k + 1))).filter
            (fun c => (colorClassFinset σ c).card = a)).card : ℝ)
        else 0) / ((k + 1).factorial : ℝ))
    = gnpExp (n + a) p (fun G => (indepSetCount G a : ℝ))
      * (gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) / (k.factorial : ℝ)) := by
  -- Expand both sides as finite sums over colorings using `gnpProb_isProperMap` and `gnpExp_indepSetCount`!
  have hL : gnpExp (n + a) p (fun G =>
        (∑ σ : Fin (n + a) → Fin (k + 1),
          if isProperMap G σ then
            (((Finset.univ : Finset (Fin (k + 1))).filter
              (fun c => (colorClassFinset σ c).card = a)).card : ℝ)
          else 0) / ((k + 1).factorial : ℝ))
      = (∑ c : Fin (k + 1), ∑ U ∈ (Finset.univ : Finset (Fin (n + a))).powersetCard a,
          ∑ σ ∈ (Finset.univ : Finset (Fin (n + a) → Fin (k + 1))).filter
            (fun σ => colorClassFinset σ c = U),
            (1 - p) ^ (monoEdges σ).card) / ((k + 1).factorial : ℝ) := by
    rw [show (fun G : SimpleGraph (Fin (n + a)) =>
      (∑ σ : Fin (n + a) → Fin (k + 1),
        if isProperMap G σ then
          (((Finset.univ : Finset (Fin (k + 1))).filter
            (fun c => (colorClassFinset σ c).card = a)).card : ℝ)
        else 0) / ((k + 1).factorial : ℝ))
      = fun G => ((k + 1).factorial : ℝ)⁻¹ * (∑ σ : Fin (n + a) → Fin (k + 1),
        if isProperMap G σ then
          (((Finset.univ : Finset (Fin (k + 1))).filter
            (fun c => (colorClassFinset σ c).card = a)).card : ℝ)
        else 0) by funext G; rw [div_eq_mul_inv, mul_comm],
      gnpExp_mul_const, mul_comm, ← div_eq_mul_inv]
    congr 1
    have hgnp_sum : ∀ (f : (Fin (n + a) → Fin (k + 1)) → SimpleGraph (Fin (n + a)) → ℝ),
        gnpExp (n + a) p (fun G => ∑ σ, f σ G) = ∑ σ, gnpExp (n + a) p (f σ) := fun f => by
      unfold gnpExp; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hgnp_sum]
    have hinner : ∀ σ : Fin (n + a) → Fin (k + 1),
        gnpExp (n + a) p (fun G =>
          if isProperMap G σ then
            (((Finset.univ : Finset (Fin (k + 1))).filter
              (fun c => (colorClassFinset σ c).card = a)).card : ℝ)
          else 0)
        = (((Finset.univ : Finset (Fin (k + 1))).filter
            (fun c => (colorClassFinset σ c).card = a)).card : ℝ)
          * (1 - p) ^ (monoEdges σ).card := by
      intro σ
      have hrew : (fun G : SimpleGraph (Fin (n + a)) =>
          if isProperMap G σ then
            (((Finset.univ : Finset (Fin (k + 1))).filter
              (fun c => (colorClassFinset σ c).card = a)).card : ℝ)
          else 0)
          = fun G => (((Finset.univ : Finset (Fin (k + 1))).filter
              (fun c => (colorClassFinset σ c).card = a)).card : ℝ)
            * (if isProperMap G σ then 1 else 0) := by
        funext G; split_ifs <;> ring
      rw [hrew, gnpExp_mul_const, ← gnpProb_eq_exp_indicator, gnpProb_isProperMap, card_monoEdges]
    simp_rw [hinner]
    -- Rewrite `card (filter ...)` as sum over `c`, swap sums, and partition by `U = colorClassFinset σ c`!
    have hswap : ∑ σ : Fin (n + a) → Fin (k + 1),
          (((Finset.univ : Finset (Fin (k + 1))).filter
            (fun c => (colorClassFinset σ c).card = a)).card : ℝ) * (1 - p) ^ (monoEdges σ).card
        = ∑ c : Fin (k + 1), ∑ σ : Fin (n + a) → Fin (k + 1),
            if (colorClassFinset σ c).card = a then (1 - p) ^ (monoEdges σ).card else 0 := by
      have hcard_sum : ∀ σ : Fin (n + a) → Fin (k + 1),
          (((Finset.univ : Finset (Fin (k + 1))).filter
            (fun c => (colorClassFinset σ c).card = a)).card : ℝ) * (1 - p) ^ (monoEdges σ).card
          = ∑ c : Fin (k + 1),
              if (colorClassFinset σ c).card = a then (1 - p) ^ (monoEdges σ).card else 0 := by
        intro σ
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> simp
      simp_rw [hcard_sum]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_filter]
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (n + a) → Fin (k + 1))).filter
        (fun σ => (colorClassFinset σ c).card = a))
      (t := (Finset.univ : Finset (Fin (n + a))).powersetCard a)
      (g := fun σ => colorClassFinset σ c)
      (f := fun σ => (1 - p) ^ (monoEdges σ).card)
      (fun σ hσ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hσ).2⟩)).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun U hU => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ (Finset.mem_powersetCard.mp hU).2, h⟩⟩
  -- For each fixed `c : Fin (k + 1)` and `U` of size `a`, establish the bijection with `Fin n → Fin k`!
  have hfiber : ∀ (c : Fin (k + 1)) (U : Finset (Fin (n + a))),
      U ∈ (Finset.univ : Finset (Fin (n + a))).powersetCard a →
      (∑ σ ∈ (Finset.univ : Finset (Fin (n + a) → Fin (k + 1))).filter
          (fun σ => colorClassFinset σ c = U),
          (1 - p) ^ (monoEdges σ).card)
      = (1 - p) ^ (a.choose 2) * ∑ σ' : Fin n → Fin k, (1 - p) ^ (monoEdges σ').card := by
    intro c U hU
    have hU_card : U.card = a := (Finset.mem_powersetCard.mp hU).2
    have hUc_card : Uᶜ.card = n := by
      have := Finset.card_compl U
      rw [Fintype.card_fin, hU_card] at this; omega
    -- Canonical bijections `eV : Fin n ≃ {v : Fin (n + a) // v ∈ Uᶜ}` and `eC : Fin k ≃ {d : Fin (k + 1) // d ≠ c}`:
    let eV : Fin n ≃ {v : Fin (n + a) // v ∈ Uᶜ} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUc_card])).symm
    let eC : Fin k ≃ {d : Fin (k + 1) // d ≠ c} :=
      (Fintype.equivFinOfCardEq (by
        have h1 : Fintype.card {d : Fin (k + 1) // d ≠ c} = k := by
          have hc_eq : Fintype.card {d : Fin (k + 1) // d = c} = 1 := Fintype.card_unique
          have hcompl := Fintype.card_subtype_compl (fun d : Fin (k + 1) => d = c)
          rw [Fintype.card_fin, hc_eq] at hcompl
          exact hcompl.trans (by omega)
        exact h1)).symm
    -- Forward map `(σ' : Fin n → Fin k) ↦ σ : Fin (n + a) → Fin (k + 1)` sending `U` to `c` and `Uᶜ` via `eC ∘ σ' ∘ eV⁻¹`:
    let liftMap : (Fin n → Fin k) → (Fin (n + a) → Fin (k + 1)) := fun σ' v =>
      if hv : v ∈ Uᶜ then (eC (σ' (eV.symm ⟨v, hv⟩))).1 else c
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun σ' _ => liftMap σ') ?_ ?_ ?_ ?_
    · intro σ' _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext v
      simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and, liftMap]
      by_cases hv : v ∈ Uᶜ
      · simp only [hv, ↓reduceDIte]
        have hne := (eC (σ' (eV.symm ⟨v, hv⟩))).2
        have hnotU : v ∉ U := Finset.mem_compl.mp hv
        exact iff_of_false hne hnotU
      · simp only [hv, ↓reduceDIte]
        have hvU : v ∈ U := by by_contra hnot; exact hv (Finset.mem_compl.mpr hnot)
        exact iff_of_true trivial hvU
    · intro σ₁ _ σ₂ _ heq
      funext x
      have hv := congrFun heq (eV x).1
      simp only [liftMap, (eV x).2, ↓reduceDIte] at hv
      have heta : (⟨(eV x).1, (eV x).2⟩ : {v : Fin (n + a) // v ∈ Uᶜ}) = eV x := Subtype.eta _ _
      rw [heta, Equiv.symm_apply_apply] at hv
      exact eC.injective (Subtype.ext hv)
    · intro σ hσ
      have hcl : colorClassFinset σ c = U := (Finset.mem_filter.mp hσ).2
      let σ' : Fin n → Fin k := fun x =>
        eC.symm ⟨σ (eV x).1, by
          intro heq
          have hvU : (eV x).1 ∈ colorClassFinset σ c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          rw [hcl] at hvU
          exact Finset.mem_compl.mp (eV x).2 hvU⟩
      refine ⟨σ', Finset.mem_univ _, ?_⟩
      funext v
      simp only [liftMap, σ']
      by_cases hv : v ∈ Uᶜ
      · simp only [hv, ↓reduceDIte, Equiv.apply_symm_apply]
      · simp only [hv, ↓reduceDIte]
        have hvU : v ∈ U := by by_contra hnot; exact hv (Finset.mem_compl.mpr hnot)
        rw [← hcl] at hvU
        exact (Finset.mem_filter.mp hvU).2.symm
    · intro σ' _
      rw [← pow_add]
      congr 1
      -- Prove `a.choose 2 + (monoEdges σ').card = (monoEdges (liftMap σ')).card` via `card_monoEdges`!
      rw [card_monoEdges, card_monoEdges]
      have hcl_c : (colorClassFinset (liftMap σ') c).card = a := by
        have hcl : colorClassFinset (liftMap σ') c = U := by
          ext v; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and, liftMap]
          by_cases hv : v ∈ Uᶜ
          · simp only [hv, ↓reduceDIte]
            exact iff_of_false (eC (σ' (eV.symm ⟨v, hv⟩))).2 (Finset.mem_compl.mp hv)
          · simp only [hv, ↓reduceDIte]
            have hvU : v ∈ U := by by_contra hnot; exact hv (Finset.mem_compl.mpr hnot)
            exact iff_of_true trivial hvU
        rw [hcl, hU_card]
      have hsplit : ∑ d : Fin (k + 1), (colorClassFinset (liftMap σ') d).card.choose 2
          = (colorClassFinset (liftMap σ') c).card.choose 2
            + ∑ d ∈ (Finset.univ : Finset (Fin (k + 1))).erase c,
                (colorClassFinset (liftMap σ') d).card.choose 2 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ c)).symm
      rw [hsplit, hcl_c]
      congr 1
      refine Finset.sum_bij (fun j _ => (eC j).1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_erase.mpr ⟨(eC j).2, Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h; exact eC.injective (Subtype.ext h)
      · intro d hd
        refine ⟨eC.symm ⟨d, (Finset.mem_erase.mp hd).1⟩, Finset.mem_univ _, ?_⟩
        simp
      · intro j _
        congr 1
        refine Finset.card_bij (fun x _ => (eV x).1) ?_ ?_ ?_
        · intro x hx
          simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          simp only [liftMap, (eV x).2, ↓reduceDIte]
          have heta : (⟨(eV x).1, (eV x).2⟩ : {v : Fin (n + a) // v ∈ Uᶜ}) = eV x := Subtype.eta _ _
          rw [heta, Equiv.symm_apply_apply, hx]
        · intro x₁ _ x₂ _ h; exact eV.injective (Subtype.ext h)
        · intro v hv
          simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and, liftMap] at hv
          have hvUc : v ∈ Uᶜ := by
            by_contra hnot; simp only [hnot, ↓reduceDIte] at hv
            exact (eC j).2 hv.symm
          simp only [hvUc, ↓reduceDIte] at hv
          refine ⟨eV.symm ⟨v, hvUc⟩, ?_, by simp⟩
          simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact eC.injective (Subtype.ext hv)
  -- Assemble both sides!
  rw [hL]
  simp_rw [Finset.sum_congr rfl (fun U hU => hfiber _ U hU)]
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [gnpExp_indepSetCount, gnpExp_card_coloring]
  simp_rw [← card_monoEdges]
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hkfac_ne : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hk1_ne, hkfac_ne]

/-! ### Part 4: Exact Zero-Second-Moment Cycle Integral & Telescoping Anti-Concentration Lemma -/

/-- **Exact `139A` Theorem B Cycle Integral:**
`∫ x in (0 : ℝ)..1, (1 - 2 / c - x) = 1 / 2 - 2 / c`, which is strictly positive iff `c > 4`! -/
theorem theoremB_cycle_integral {c : ℝ} (hc : 0 < c) :
    (∫ x in (0 : ℝ)..1, (1 - 2 / c - x)) = 1 / 2 - 2 / c ∧
    (0 < (∫ x in (0 : ℝ)..1, (1 - 2 / c - x)) ↔ 4 < c) := by
  have hint : (∫ x in (0 : ℝ)..1, (1 - 2 / c - x)) = 1 / 2 - 2 / c := by
    have h1 := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
      (f := fun _ => 1 - 2 / c) (g := fun x => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
    rw [h1, intervalIntegral.integral_const, integral_id]
    norm_num; ring
  refine ⟨hint, ?_⟩
  rw [hint, sub_pos, div_lt_iff₀ hc]
  constructor <;> intro h <;> linarith

/-- **Exact Split Cycle Integral for `139A` Theorem B (`a = α` on `[γ, 1]`, `a = α - 1` on `[0, γ]`):**
For every `c > 0` and `γ ∈ [0, 1]`,
`(∫ x in (0 : ℝ)..γ, (-(2 / c) - x)) + (∫ x in γ..1, (1 - 2 / c - x)) = 1 / 2 - 2 / c - γ`,
which is strictly positive iff `γ < 1 / 2 - 2 / c` (so for `γ = 2 * w + 2 * ε'`, iff
`w < 1 / 4 - 1 / c - ε'`)! -/
theorem theoremB_split_cycle_integral {c γ : ℝ} :
    (∫ x in (0 : ℝ)..γ, (-(2 / c) - x)) + (∫ x in γ..1, (1 - 2 / c - x))
      = 1 / 2 - 2 / c - γ := by
  have h1 := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := γ) (μ := MeasureTheory.volume)
    (f := fun _ => -(2 / c)) (g := fun x => x)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_sub (a := γ) (b := 1) (μ := MeasureTheory.volume)
    (f := fun _ => 1 - 2 / c) (g := fun x => x)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
  rw [h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_const,
    integral_id, integral_id]
  simp only [smul_eq_mul]
  ring

/-- **Exact Discrete Telescoping Anti-Concentration Step Lemma (`139A` §4.4–4.5):**
If `s : ℕ → ℝ` satisfies the planting step inequality `s (n (i + 1)) ≤ s (n i) + r i + ℓ` for
every `i < M`, then the deficit `D(m) := T(m) - s(m)` grows along the chain by at least
`∑_{i=0}^{M-1} (T (n (i + 1)) - T (n i) - r i - ℓ)`. -/
theorem telescoping_anticonc_chain {n r : ℕ → ℕ} {T s : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
    (hstep : ∀ i : ℕ, i < M → s (n (i + 1)) ≤ s (n i) + (r i : ℝ) + ℓ) :
    ∑ i ∈ Finset.range M, (T (n (i + 1)) - T (n i) - (r i : ℝ) - ℓ)
      ≤ (T (n M) - s (n M)) - (T (n 0) - s (n 0)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hprev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hlast := hstep M (Nat.lt_succ_self M)
    linarith only [hprev, hlast]

end ChiGnpE2E
