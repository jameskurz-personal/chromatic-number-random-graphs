module

public import ChiGnpE2E.V3Janson
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-!
# Efron–Stein, Weighted Harris/Janson, `G(n, m)` Monotonicity & 1D Laplace-to-Gaussian CLT (`V3TwoLayerLaplaceCLT`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Self-contained probabilistic & analytic toolkit for Section 12.3–12.4 of Paper 13 v3:
1. **Finite Efron–Stein Inequality (`powersetVar_le_efron_stein`):**
   Exact variance bound on `powersetExp U p` via induction on `U`.
2. **Finite Harris/FKG Inequality (`powersetExp_mul_ge_of_mono`):**
   Positive correlation of monotone functions on `{0, 1}^U`, yielding
   `weighted_harris_lower` and `weighted_janson_upper` for weighted products `∏_B (1 - η_B 1_{Disj T B})`.
3. **Antitonicity of `fixedCardProb` for Decreasing Properties (`fixedCardProb_antitone_of_antitone`):**
   Exact edge-deletion monotonicity `fixedCardProb U (m + 1) E ≤ fixedCardProb U m E`,
   yielding the two-sided $G(n, p_\pm)$ sandwich for $G(n, m)$.
4. **1D Laplace-Transform-to-Gaussian-CDF Theorem (`laplace_tendsto_gaussian_imp_cdf`):**
   Purely elementary proof (zero Cauchy integrals, zero Lévy continuity theorem):
   - Vertical-chain finite-difference Taylor continuation on `|Re z| ≤ 1/4` (`D_n(i ξ) → 0`),
   - Exact Gaussian-smoothing Fourier identity + dominated convergence,
   - Uniform finite Riemann-sum Gaussian sandwich of `1_{(-∞, h]}`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Finite Efron–Stein Inequality on `powersetExp` -/

/-- Exact 1-element decomposition of `powersetExp (insert e S) p f`. -/
theorem powersetExp_insert_v3 {α : Type*} [DecidableEq α] {e : α} {S : Finset α} (he : e ∉ S)
    (p : ℝ) (f : Finset α → ℝ) :
    powersetExp (insert e S) p f
      = p * powersetExp S p (fun T => f (insert e T))
        + (1 - p) * powersetExp S p f := by
  have hsub : ({e} : Finset α) ⊆ insert e S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self e S)
  rw [powersetExp_split (insert e S) {e} hsub p f]
  have hsdiff : insert e S \ {e} = S := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hx, hne⟩; exact (hne rfl).elim; exact hx
    · intro hx; exact ⟨Or.inr hx, fun h => he (h ▸ hx)⟩
  rw [hsdiff]
  have hpow : ({e} : Finset α).powerset = {∅, {e}} := by
    ext U; simp only [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  rw [hpow, Finset.sum_pair (Finset.singleton_nonempty e).ne_empty.symm]
  have hw0 : bernoulliWeight ({e} : Finset α) p ∅ = 1 - p := by
    unfold bernoulliWeight; simp
  have hw1 : bernoulliWeight ({e} : Finset α) p {e} = p := by
    unfold bernoulliWeight; simp
  rw [hw0, hw1]
  have h1 : powersetExp S p (fun V => f (∅ ∪ V)) = powersetExp S p f := by
    unfold powersetExp; refine Finset.sum_congr rfl fun V _ => by simp
  have h2 : powersetExp S p (fun V => f ({e} ∪ V)) = powersetExp S p (fun V => f (insert e V)) := by
    unfold powersetExp; refine Finset.sum_congr rfl fun V _ => by simp
  rw [h1, h2]; ring

private lemma powersetExp_nonneg_v3 {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : Finset α → ℝ} (hf : ∀ T ⊆ S, 0 ≤ f T) :
    0 ≤ powersetExp S p f := by
  unfold powersetExp
  exact Finset.sum_nonneg fun T hT =>
    mul_nonneg (bernoulliWeight_nonneg S hp0 hp1 T) (hf T (Finset.mem_powerset.mp hT))

private lemma powersetExp_mono_v3 {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : Finset α → ℝ} (hfg : ∀ T ⊆ S, f T ≤ g T) :
    powersetExp S p f ≤ powersetExp S p g := by
  unfold powersetExp
  exact Finset.sum_le_sum fun T hT =>
    mul_le_mul_of_nonneg_left (hfg T (Finset.mem_powerset.mp hT)) (bernoulliWeight_nonneg S hp0 hp1 T)

private lemma powersetExp_const_v3 {α : Type*} [DecidableEq α] (S : Finset α) (p c : ℝ) :
    powersetExp S p (fun _ => c) = c := by
  unfold powersetExp
  rw [← Finset.sum_mul, sum_bernoulliWeight S p, one_mul]

private lemma powersetExp_sub_v3 {α : Type*} [DecidableEq α] (S : Finset α) (p : ℝ)
    (f g : Finset α → ℝ) :
    powersetExp S p (fun T => f T - g T) = powersetExp S p f - powersetExp S p g := by
  unfold powersetExp
  simp_rw [mul_sub, Finset.sum_sub_distrib]

private lemma powersetExp_mul_const_v3 {α : Type*} [DecidableEq α] (S : Finset α) (p c : ℝ)
    (f : Finset α → ℝ) :
    powersetExp S p (fun T => c * f T) = c * powersetExp S p f := by
  unfold powersetExp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

private lemma finset_prod_le_prod_v3 {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma finset_prod_le_one_v3 {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using finset_prod_le_prod_v3 s hf0 hf1

private lemma integrable_finset_sum_v3 {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i)) :
    MeasureTheory.Integrable (fun x : ℝ => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfn : (fun x : ℝ => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_v3 {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i)) :
    ∫ x : ℝ, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfn : (fun x : ℝ => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_v3 s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma tendsto_finset_sum_v3 {ι E : Type*} [DecidableEq ι] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → ℕ → E) (l : ι → E)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have hfn : (fun n => ∑ i ∈ insert a s, f i n) = fun n => f a n + ∑ i ∈ s, f i n := by
      ext n; exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Cauchy–Schwarz / Jensen for `powersetExp`: `(E[f])^2 ≤ E[f^2]` when `0 ≤ p ≤ 1`. -/
theorem sq_powersetExp_le {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Finset α → ℝ) :
    (powersetExp S p f) ^ 2 ≤ powersetExp S p (fun T => (f T) ^ 2) := by
  have hnn : 0 ≤ powersetExp S p (fun T => (f T - powersetExp S p f) ^ 2) :=
    powersetExp_nonneg_v3 S hp0 hp1 fun T _ => sq_nonneg _
  have hexp : powersetExp S p (fun T => (f T - powersetExp S p f) ^ 2)
      = powersetExp S p (fun T => (f T) ^ 2) - (powersetExp S p f) ^ 2 := by
    unfold powersetExp
    simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ T ∈ S.powerset, bernoulliWeight S p T * (2 * f T * ∑ U ∈ S.powerset, bernoulliWeight S p U * f U)
        = 2 * (∑ T ∈ S.powerset, bernoulliWeight S p T * f T) ^ 2 := by
      calc ∑ T ∈ S.powerset, bernoulliWeight S p T * (2 * f T * ∑ U ∈ S.powerset, bernoulliWeight S p U * f U)
          = ∑ T ∈ S.powerset, (2 * (bernoulliWeight S p T * f T)) * (∑ U ∈ S.powerset, bernoulliWeight S p U * f U) :=
            Finset.sum_congr rfl fun T _ => by ring
        _ = (∑ T ∈ S.powerset, 2 * (bernoulliWeight S p T * f T)) * (∑ U ∈ S.powerset, bernoulliWeight S p U * f U) :=
            (Finset.sum_mul _ _ _).symm
        _ = (2 * ∑ T ∈ S.powerset, bernoulliWeight S p T * f T) * (∑ U ∈ S.powerset, bernoulliWeight S p U * f U) := by
            rw [← Finset.mul_sum]
        _ = 2 * (∑ T ∈ S.powerset, bernoulliWeight S p T * f T) ^ 2 := by ring
    have h2 : ∑ T ∈ S.powerset, bernoulliWeight S p T * (∑ U ∈ S.powerset, bernoulliWeight S p U * f U) ^ 2
        = (∑ U ∈ S.powerset, bernoulliWeight S p U * f U) ^ 2 := by
      rw [← Finset.sum_mul, sum_bernoulliWeight S p, one_mul]
    rw [h1, h2]; ring
  linarith only [hnn, hexp]

/-- **Exact Finite Efron–Stein Inequality on `powersetExp`:**
For any finite set `S`, `p ∈ [0, 1]`, and `f : Finset α → ℝ`:
`Var_{S, p}(f) ≤ ∑ e ∈ S, p * (1 - p) * E_{S, p}[(f(insert e T) - f(T.erase e))^2]`. -/
theorem powersetVar_le_efron_stein {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Finset α → ℝ) :
    powersetExp S p (fun T => (f T - powersetExp S p f) ^ 2)
      ≤ ∑ e ∈ S, p * (1 - p) * powersetExp S p (fun T => (f (insert e T) - f (T.erase e)) ^ 2) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    unfold powersetExp
    simp [bernoulliWeight]
  | @insert e S he ih =>
    let g : Finset α → ℝ := fun T => p * f (insert e T) + (1 - p) * f T
    have hEg : powersetExp S p g = powersetExp (insert e S) p f := by
      rw [powersetExp_insert_v3 he p f]
      unfold powersetExp g
      calc ∑ T ∈ S.powerset, bernoulliWeight S p T * (p * f (insert e T) + (1 - p) * f T)
          = ∑ T ∈ S.powerset, (p * (bernoulliWeight S p T * f (insert e T)) + (1 - p) * (bernoulliWeight S p T * f T)) :=
            Finset.sum_congr rfl fun T _ => by ring
        _ = (∑ T ∈ S.powerset, p * (bernoulliWeight S p T * f (insert e T)))
            + (∑ T ∈ S.powerset, (1 - p) * (bernoulliWeight S p T * f T)) := Finset.sum_add_distrib
        _ = p * ∑ T ∈ S.powerset, bernoulliWeight S p T * f (insert e T)
            + (1 - p) * ∑ T ∈ S.powerset, bernoulliWeight S p T * f T := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    have htot_var :
        powersetExp (insert e S) p (fun T => (f T - powersetExp (insert e S) p f) ^ 2)
          = p * (1 - p) * powersetExp S p (fun T => (f (insert e T) - f T) ^ 2)
            + powersetExp S p (fun T => (g T - powersetExp S p g) ^ 2) := by
      rw [powersetExp_insert_v3 he p (fun T => (f T - powersetExp (insert e S) p f) ^ 2), hEg]
      unfold powersetExp
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      dsimp only [g]; ring
    have he_term : powersetExp (insert e S) p (fun T => (f (insert e T) - f (T.erase e)) ^ 2)
        = powersetExp S p (fun T => (f (insert e T) - f T) ^ 2) := by
      rw [powersetExp_insert_v3 he p]
      have h1 : powersetExp S p (fun T => (f (insert e (insert e T)) - f ((insert e T).erase e)) ^ 2)
          = powersetExp S p (fun T => (f (insert e T) - f T) ^ 2) := by
        unfold powersetExp
        refine Finset.sum_congr rfl fun T hT => ?_
        have heT : e ∉ T := fun h => he (Finset.mem_powerset.mp hT h)
        dsimp only
        rw [Finset.insert_idem, Finset.erase_insert heT]
      have h2 : powersetExp S p (fun T => (f (insert e T) - f (T.erase e)) ^ 2)
          = powersetExp S p (fun T => (f (insert e T) - f T) ^ 2) := by
        unfold powersetExp
        refine Finset.sum_congr rfl fun T hT => ?_
        have heT : e ∉ T := fun h => he (Finset.mem_powerset.mp hT h)
        dsimp only
        rw [Finset.erase_eq_of_notMem heT]
      rw [h1, h2]; ring
    have hrest : ∑ e' ∈ S, p * (1 - p) * powersetExp S p (fun T => (g (insert e' T) - g (T.erase e')) ^ 2)
        ≤ ∑ e' ∈ S, p * (1 - p) * powersetExp (insert e S) p (fun T => (f (insert e' T) - f (T.erase e')) ^ 2) := by
      refine Finset.sum_le_sum fun e' he' => ?_
      have hne : e ≠ e' := fun h => he (h ▸ he')
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp0 (by linarith only [hp1]))
      rw [powersetExp_insert_v3 he p]
      unfold powersetExp
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun T _ => ?_
      have hw_nn : 0 ≤ bernoulliWeight S p T := bernoulliWeight_nonneg S hp0 hp1 T
      have hcomm1 : insert e (insert e' T) = insert e' (insert e T) := Finset.insert_comm e e' T
      have hcomm2 : insert e (T.erase e') = (insert e T).erase e' := by
        ext x; simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hxne, hxT⟩); exact ⟨hne, Or.inl rfl⟩; exact ⟨hxne, Or.inr hxT⟩
        · rintro ⟨hxne, rfl | hxT⟩; exact Or.inl rfl; exact Or.inr ⟨hxne, hxT⟩
      have hconv : (g (insert e' T) - g (T.erase e')) ^ 2
          ≤ p * (f (insert e' (insert e T)) - f ((insert e T).erase e')) ^ 2
            + (1 - p) * (f (insert e' T) - f (T.erase e')) ^ 2 := by
        dsimp only [g]
        rw [hcomm1, hcomm2]
        set a := f (insert e' (insert e T)) - f ((insert e T).erase e')
        set b := f (insert e' T) - f (T.erase e')
        have hrew : p * f (insert e' (insert e T)) + (1 - p) * f (insert e' T)
            - (p * f ((insert e T).erase e') + (1 - p) * f (T.erase e')) = p * a + (1 - p) * b := by
          dsimp only [a, b]; ring
        rw [hrew]
        have hdiff : (p * a ^ 2 + (1 - p) * b ^ 2) - (p * a + (1 - p) * b) ^ 2
            = p * (1 - p) * (a - b) ^ 2 := by ring
        have hnn : 0 ≤ p * (1 - p) * (a - b) ^ 2 := mul_nonneg (mul_nonneg hp0 (by linarith only [hp1])) (sq_nonneg _)
        linarith only [hdiff, hnn]
      have hmul := mul_le_mul_of_nonneg_left hconv hw_nn
      linarith only [hmul, show bernoulliWeight S p T * (p * (f (insert e' (insert e T)) - f ((insert e T).erase e')) ^ 2 +
          (1 - p) * (f (insert e' T) - f (T.erase e')) ^ 2)
        = p * (bernoulliWeight S p T * (f (insert e' (insert e T)) - f ((insert e T).erase e')) ^ 2)
          + (1 - p) * (bernoulliWeight S p T * (f (insert e' T) - f (T.erase e')) ^ 2) by ring]
    rw [htot_var, Finset.sum_insert he, he_term]
    linarith only [ih g, hrest]

/-! ### Part 2: Finite Harris/FKG Inequality & Weighted Janson Inequality -/

/-- **Finite Harris / FKG Inequality on `powersetExp`:**
If `f, g : Finset α → ℝ` are both monotone (`T₁ ⊆ T₂ → f T₁ ≤ f T₂`), then
`E[f] * E[g] ≤ E[f * g]`. -/
theorem powersetExp_mul_ge_of_mono {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : Finset α → ℝ}
    (hf : ∀ T₁ ⊆ S, ∀ T₂ ⊆ S, T₁ ⊆ T₂ → f T₁ ≤ f T₂)
    (hg : ∀ T₁ ⊆ S, ∀ T₂ ⊆ S, T₁ ⊆ T₂ → g T₁ ≤ g T₂) :
    powersetExp S p f * powersetExp S p g ≤ powersetExp S p (fun T => f T * g T) := by
  induction S using Finset.induction_on generalizing f g with
  | empty =>
    unfold powersetExp
    simp [bernoulliWeight]
  | @insert e S he ih =>
    rw [powersetExp_insert_v3 he p f, powersetExp_insert_v3 he p g, powersetExp_insert_v3 he p (fun T => f T * g T)]
    let f1 : Finset α → ℝ := fun T => f (insert e T)
    let g1 : Finset α → ℝ := fun T => g (insert e T)
    have hf1 : ∀ T₁ ⊆ S, ∀ T₂ ⊆ S, T₁ ⊆ T₂ → f1 T₁ ≤ f1 T₂ := fun T₁ h1 T₂ h2 hsub =>
      hf _ (Finset.insert_subset_insert e h1) _ (Finset.insert_subset_insert e h2) (Finset.insert_subset_insert e hsub)
    have hg1 : ∀ T₁ ⊆ S, ∀ T₂ ⊆ S, T₁ ⊆ T₂ → g1 T₁ ≤ g1 T₂ := fun T₁ h1 T₂ h2 hsub =>
      hg _ (Finset.insert_subset_insert e h1) _ (Finset.insert_subset_insert e h2) (Finset.insert_subset_insert e hsub)
    have hf0 : ∀ T₁ ⊆ S, ∀ T₂ ⊆ S, T₁ ⊆ T₂ → f T₁ ≤ f T₂ := fun T₁ h1 T₂ h2 hsub =>
      hf _ (h1.trans (Finset.subset_insert e S)) _ (h2.trans (Finset.subset_insert e S)) hsub
    have hg0 : ∀ T₁ ⊆ S, ∀ T₂ ⊆ S, T₁ ⊆ T₂ → g T₁ ≤ g T₂ := fun T₁ h1 T₂ h2 hsub =>
      hg _ (h1.trans (Finset.subset_insert e S)) _ (h2.trans (Finset.subset_insert e S)) hsub
    have hih1 := ih hf1 hg1
    have hih0 := ih hf0 hg0
    have hf_le : powersetExp S p f ≤ powersetExp S p f1 :=
      powersetExp_mono_v3 S hp0 hp1 fun T hT =>
        hf T (hT.trans (Finset.subset_insert e S)) (insert e T) (Finset.insert_subset_insert e hT) (Finset.subset_insert e T)
    have hg_le : powersetExp S p g ≤ powersetExp S p g1 :=
      powersetExp_mono_v3 S hp0 hp1 fun T hT =>
        hg T (hT.trans (Finset.subset_insert e S)) (insert e T) (Finset.insert_subset_insert e hT) (Finset.subset_insert e T)
    -- `p * E[f1] * E[g1] + (1 - p) * E[f] * E[g] - (p E[f1] + (1 - p) E[f])(p E[g1] + (1 - p) E[g]) = p (1 - p) (E[f1] - E[f]) (E[g1] - E[g]) ≥ 0`!
    have hcheb : (p * powersetExp S p f1 + (1 - p) * powersetExp S p f)
          * (p * powersetExp S p g1 + (1 - p) * powersetExp S p g)
        ≤ p * (powersetExp S p f1 * powersetExp S p g1) + (1 - p) * (powersetExp S p f * powersetExp S p g) := by
      have hid : (p * (powersetExp S p f1 * powersetExp S p g1) + (1 - p) * (powersetExp S p f * powersetExp S p g))
            - (p * powersetExp S p f1 + (1 - p) * powersetExp S p f)
              * (p * powersetExp S p g1 + (1 - p) * powersetExp S p g)
          = p * (1 - p) * ((powersetExp S p f1 - powersetExp S p f) * (powersetExp S p g1 - powersetExp S p g)) := by ring
      have hnn : 0 ≤ p * (1 - p) * ((powersetExp S p f1 - powersetExp S p f) * (powersetExp S p g1 - powersetExp S p g)) :=
        mul_nonneg (mul_nonneg hp0 (by linarith only [hp1])) (mul_nonneg (by linarith only [hf_le]) (by linarith only [hg_le]))
      linarith only [hid, hnn]
    have hstep1 : p * (powersetExp S p f1 * powersetExp S p g1) ≤ p * powersetExp S p (fun T => f1 T * g1 T) :=
      mul_le_mul_of_nonneg_left hih1 hp0
    have hstep0 : (1 - p) * (powersetExp S p f * powersetExp S p g) ≤ (1 - p) * powersetExp S p (fun T => f T * g T) :=
      mul_le_mul_of_nonneg_left hih0 (by linarith only [hp1])
    linarith only [hcheb, hstep1, hstep0]

/-- Weierstrass product lower bound: for `∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1`,
`1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i)`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have hih := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hprod_le1 : ∏ i ∈ s, (1 - x i) ≤ 1 :=
      finset_prod_le_one_v3 s (fun i hi => by linarith only [(hx i (Finset.mem_insert_of_mem hi)).2])
        (fun i hi => by linarith only [(hx i (Finset.mem_insert_of_mem hi)).1])
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - x i) :=
      Finset.prod_nonneg fun i hi => by linarith only [(hx i (Finset.mem_insert_of_mem hi)).2]
    nlinarith only [hxa.1, hxa.2, hih, hprod_le1, hprod_nn]

/-- **Weighted Harris Lower Bound:**
For any family `ℬ` of subsets of `S` and weights `η : Finset α → ℝ` in `[0, 1]`:
`∏ B ∈ ℬ, (1 - η B * (1 - p)^|B|) ≤ E_{S, p}[∏ B ∈ ℬ, (1 - if Disjoint T B then η B else 0)]`. -/
theorem weighted_harris_lower {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ℬ : Finset (Finset α)) (hℬ : ∀ B ∈ ℬ, B ⊆ S)
    (η : Finset α → ℝ) (hη : ∀ B ∈ ℬ, 0 ≤ η B ∧ η B ≤ 1) :
    ∏ B ∈ ℬ, (1 - η B * (1 - p) ^ B.card)
      ≤ powersetExp S p (fun T => ∏ B ∈ ℬ, (1 - if Disjoint T B then η B else 0)) := by
  induction ℬ using Finset.induction_on with
  | empty =>
    simp [powersetExp_const_v3]
  | @insert B₀ ℬ' hnot ih =>
    have hB₀ : B₀ ⊆ S := hℬ B₀ (Finset.mem_insert_self B₀ ℬ')
    have hℬ' : ∀ B ∈ ℬ', B ⊆ S := fun B hB => hℬ B (Finset.mem_insert_of_mem hB)
    have hη₀ := hη B₀ (Finset.mem_insert_self B₀ ℬ')
    have hη' : ∀ B ∈ ℬ', 0 ≤ η B ∧ η B ≤ 1 := fun B hB => hη B (Finset.mem_insert_of_mem hB)
    rw [Finset.prod_insert hnot]
    have hfn : (fun T => ∏ B ∈ insert B₀ ℬ', (1 - if Disjoint T B then η B else 0))
        = fun T => (1 - if Disjoint T B₀ then η B₀ else 0)
            * (∏ B ∈ ℬ', (1 - if Disjoint T B then η B else 0)) := by
      ext T; exact Finset.prod_insert hnot
    rw [hfn]
    have hm1 : ∀ T₁ ⊆ S, ∀ T₂ ⊆ S, T₁ ⊆ T₂ →
        (1 - if Disjoint T₁ B₀ then η B₀ else 0) ≤ (1 - if Disjoint T₂ B₀ then η B₀ else 0) := by
      intro T₁ _ T₂ _ hsub
      by_cases h2 : Disjoint T₂ B₀
      · have h1 : Disjoint T₁ B₀ := h2.mono_left hsub
        simp [h1, h2]
      · by_cases h1 : Disjoint T₁ B₀ <;> simp [h1, h2, hη₀.1]
    have hm2 : ∀ T₁ ⊆ S, ∀ T₂ ⊆ S, T₁ ⊆ T₂ →
        (∏ B ∈ ℬ', (1 - if Disjoint T₁ B then η B else 0))
          ≤ (∏ B ∈ ℬ', (1 - if Disjoint T₂ B then η B else 0)) := by
      intro T₁ _ T₂ _ hsub
      refine finset_prod_le_prod_v3 ℬ' (fun B hB => by split_ifs <;> linarith only [(hη' B hB).2])
        fun B hB => ?_
      by_cases h2 : Disjoint T₂ B
      · have h1 : Disjoint T₁ B := h2.mono_left hsub; simp [h1, h2]
      · by_cases h1 : Disjoint T₁ B <;> simp [h1, h2, (hη' B hB).1]
    have hhar := powersetExp_mul_ge_of_mono S hp0 hp1 hm1 hm2
    have hE1 : powersetExp S p (fun T => 1 - if Disjoint T B₀ then η B₀ else 0) = 1 - η B₀ * (1 - p) ^ B₀.card := by
      have h1 : (fun T => 1 - if Disjoint T B₀ then η B₀ else 0)
          = fun T => (1 : ℝ) - η B₀ * (if Disjoint T B₀ then (1 : ℝ) else 0) := by
        ext T; split_ifs <;> ring
      rw [h1, powersetExp_sub_v3, powersetExp_const_v3, powersetExp_mul_const_v3]
      have hdisj : powersetExp S p (fun T => if Disjoint T B₀ then (1 : ℝ) else 0) = (1 - p) ^ B₀.card := by
        rw [← powersetProb_disjoint S B₀ hB₀ p]
        unfold powersetProb powersetExp
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases h : Disjoint T B₀ <;> simp [h]
      rw [hdisj]
    have h1nn : 0 ≤ 1 - η B₀ * (1 - p) ^ B₀.card := by
      have hpow : (1 - p) ^ B₀.card ≤ 1 := pow_le_one₀ (by linarith only [hp1]) (by linarith only [hp0])
      nlinarith only [hη₀.1, hη₀.2, hpow, pow_nonneg (show 0 ≤ 1 - p by linarith only [hp1]) B₀.card]
    have hprod_nn : 0 ≤ ∏ B ∈ ℬ', (1 - η B * (1 - p) ^ B.card) :=
      Finset.prod_nonneg fun B hB => by
        have hpow : (1 - p) ^ B.card ≤ 1 := pow_le_one₀ (by linarith only [hp1]) (by linarith only [hp0])
        nlinarith only [(hη' B hB).1, (hη' B hB).2, hpow, pow_nonneg (show 0 ≤ 1 - p by linarith only [hp1]) B.card]
    calc (1 - η B₀ * (1 - p) ^ B₀.card) * ∏ B ∈ ℬ', (1 - η B * (1 - p) ^ B.card)
        ≤ powersetExp S p (fun T => 1 - if Disjoint T B₀ then η B₀ else 0)
            * powersetExp S p (fun T => ∏ B ∈ ℬ', (1 - if Disjoint T B then η B else 0)) := by
          rw [hE1]; exact mul_le_mul_of_nonneg_left (ih hℬ' hη') h1nn
      _ ≤ powersetExp S p (fun T => (1 - if Disjoint T B₀ then η B₀ else 0)
            * ∏ B ∈ ℬ', (1 - if Disjoint T B then η B else 0)) := hhar

/-- Weighted ordered-pair Janson dependency sum `Δ_η`. -/
noncomputable def weightedJansonDelta {α : Type*} [DecidableEq α]
    (ℬ : Finset (Finset α)) (η : Finset α → ℝ) (p : ℝ) : ℝ :=
  ∑ B₁ ∈ ℬ, ∑ B₂ ∈ ℬ.filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂),
    η B₁ * η B₂ * (1 - p) ^ (B₁ ∪ B₂).card

/-- **Weighted Finite Janson Upper Bound:**
For any family `ℬ` of subsets of `S` and weights `η : Finset α → ℝ` in `[0, 1]`:
`E_{S, p}[∏ B ∈ ℬ, (1 - if Disjoint T B then η B else 0)] ≤ exp(-∑ η_B (1 - p)^|B| + Δ_η / 2)`. -/
theorem weighted_janson_upper {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ℬ : Finset (Finset α)) (hℬ : ∀ B ∈ ℬ, B ⊆ S)
    (η : Finset α → ℝ) (hη : ∀ B ∈ ℬ, 0 ≤ η B ∧ η B ≤ 1) :
    powersetExp S p (fun T => ∏ B ∈ ℬ, (1 - if Disjoint T B then η B else 0))
      ≤ Real.exp (-(∑ B ∈ ℬ, η B * (1 - p) ^ B.card) + weightedJansonDelta ℬ η p / 2) := by
  induction ℬ using Finset.induction_on with
  | empty =>
    simp [powersetExp_const_v3, weightedJansonDelta]
  | @insert B₀ ℬ' hnot ih =>
    have hB₀ : B₀ ⊆ S := hℬ B₀ (Finset.mem_insert_self B₀ ℬ')
    have hℬ' : ∀ B ∈ ℬ', B ⊆ S := fun B hB => hℬ B (Finset.mem_insert_of_mem hB)
    have hη₀ := hη B₀ (Finset.mem_insert_self B₀ ℬ')
    have hη' : ∀ B ∈ ℬ', 0 ≤ η B ∧ η B ≤ 1 := fun B hB => hη B (Finset.mem_insert_of_mem hB)
    let P : Finset (Finset α) → Finset α → ℝ := fun 𝒞 T => ∏ B ∈ 𝒞, (1 - if Disjoint T B then η B else 0)
    let ℬ_ind := ℬ'.filter (fun B => Disjoint B₀ B)
    let ℬ_dep := ℬ'.filter (fun B => ¬ Disjoint B₀ B)
    have hP_split : ∀ T, P ℬ' T = P ℬ_ind T * P ℬ_dep T := by
      intro T
      have hunion : ℬ' = ℬ_ind ∪ ℬ_dep := (Finset.filter_union_filter_not_eq _ _).symm
      have hdisj : Disjoint ℬ_ind ℬ_dep := Finset.disjoint_filter_filter_not _ _ _
      dsimp only [P]; conv_lhs => rw [hunion]; exact Finset.prod_union hdisj
    -- Step 1: Express `E_S[1_{Disj T B₀} * P ℬ' T] = (1 - p)^|B₀| * E_{S \ B₀}[P ℬ' V]` via `powersetExp_split`:
    have hcond_eq : powersetExp S p (fun T => (if Disjoint T B₀ then (1 : ℝ) else 0) * P ℬ' T)
        = (1 - p) ^ B₀.card * powersetExp (S \ B₀) p (P ℬ') := by
      rw [powersetExp_split S B₀ hB₀ p]
      rw [Finset.sum_eq_single (∅ : Finset α)]
      · have hw0 : bernoulliWeight B₀ p ∅ = (1 - p) ^ B₀.card := by unfold bernoulliWeight; simp
        rw [hw0]
        congr 1
        unfold powersetExp
        refine Finset.sum_congr rfl fun V hV => ?_
        have hdisj : Disjoint V B₀ := Finset.disjoint_sdiff.symm.mono_left (Finset.mem_powerset.mp hV)
        simp [hdisj]
      · intro U hU hUne
        have hzero : powersetExp (S \ B₀) p (fun V => (if Disjoint (U ∪ V) B₀ then (1 : ℝ) else 0) * P ℬ' (U ∪ V)) = 0 := by
          unfold powersetExp
          refine Finset.sum_eq_zero fun V _ => ?_
          have hnd : ¬ Disjoint (U ∪ V) B₀ := by
            rcases Finset.ne_empty_iff_nonempty.mp hUne with ⟨e, he⟩
            rw [Finset.not_disjoint_iff]
            exact ⟨e, Finset.mem_union_left V he, Finset.mem_powerset.mp hU he⟩
          simp [hnd]
        rw [hzero, mul_zero]
      · intro hnot0; exact (hnot0 (Finset.empty_mem_powerset B₀)).elim
    -- Step 2: By Harris on `S \ B₀`, `E_{S \ B₀}[P ℬ'] ≥ E_{S \ B₀}[P ℬ_ind] * E_{S \ B₀}[P ℬ_dep]`!
    have hm_sub : ∀ 𝒞 ⊆ ℬ', ∀ T₁ ⊆ S \ B₀, ∀ T₂ ⊆ S \ B₀, T₁ ⊆ T₂ → P 𝒞 T₁ ≤ P 𝒞 T₂ := by
      intro 𝒞 h𝒞 T₁ _ T₂ _ hsub
      refine finset_prod_le_prod_v3 𝒞 (fun B hB => by split_ifs <;> linarith only [(hη' B (h𝒞 hB)).2])
        fun B hB => ?_
      by_cases h2 : Disjoint T₂ B
      · have h1 : Disjoint T₁ B := h2.mono_left hsub; simp [h1, h2]
      · by_cases h1 : Disjoint T₁ B <;> simp [h1, h2, (hη' B (h𝒞 hB)).1]
    have hhar := powersetExp_mul_ge_of_mono (S \ B₀) hp0 hp1
      (hm_sub ℬ_ind (Finset.filter_subset _ _)) (hm_sub ℬ_dep (Finset.filter_subset _ _))
    -- Step 3: `E_{S \ B₀}[P ℬ_ind] = E_S[P ℬ_ind] ≥ E_S[P ℬ']`!
    have hE_ind_ge : powersetExp S p (P ℬ') ≤ powersetExp (S \ B₀) p (P ℬ_ind) := by
      have hmarg : powersetExp S p (P ℬ_ind) = powersetExp (S \ B₀) p (P ℬ_ind) := by
        rw [powersetExp_split S B₀ hB₀ p]
        have hinner : ∀ U ∈ B₀.powerset, powersetExp (S \ B₀) p (fun V => P ℬ_ind (U ∪ V)) = powersetExp (S \ B₀) p (P ℬ_ind) := by
          intro U hU
          unfold powersetExp
          refine Finset.sum_congr rfl fun V _ => ?_
          congr 1; dsimp only [P]
          refine Finset.prod_congr rfl fun B hB => ?_
          have hdisj_UB : Disjoint U B := (Finset.mem_filter.mp hB).2.mono_left (Finset.mem_powerset.mp hU)
          have hiff : Disjoint (U ∪ V) B ↔ Disjoint V B := by
            rw [Finset.disjoint_union_left]; simp [hdisj_UB]
          simp only [hiff]
        rw [Finset.sum_congr rfl fun U hU => by rw [hinner U hU], ← Finset.sum_mul, sum_bernoulliWeight, one_mul]
      rw [← hmarg]
      refine powersetExp_mono_v3 S hp0 hp1 fun T _ => ?_
      rw [hP_split T]
      have hdep_le1 : P ℬ_dep T ≤ 1 := finset_prod_le_one_v3 ℬ_dep
        (fun B hB => by split_ifs <;> linarith only [(hη' B (Finset.filter_subset _ _ hB)).2])
        (fun B hB => by split_ifs <;> linarith only [(hη' B (Finset.filter_subset _ _ hB)).1])
      have hind_nn : 0 ≤ P ℬ_ind T := Finset.prod_nonneg
        fun B hB => by split_ifs <;> linarith only [(hη' B (Finset.filter_subset _ _ hB)).2]
      nlinarith only [hdep_le1, hind_nn]
    -- Step 4: `E_{S \ B₀}[P ℬ_dep] ≥ 1 - ∑_{B ∈ ℬ_dep} η B * (1 - p)^|B \ B₀|` via Weierstrass!
    have hE_dep_ge : 1 - ∑ B ∈ ℬ_dep, η B * (1 - p) ^ (B \ B₀).card ≤ powersetExp (S \ B₀) p (P ℬ_dep) := by
      have hpt : ∀ V ⊆ S \ B₀, 1 - ∑ B ∈ ℬ_dep, (if Disjoint V B then η B else 0) ≤ P ℬ_dep V := by
        intro V _
        exact one_sub_sum_le_prod_one_sub ℬ_dep (fun B => if Disjoint V B then η B else 0)
          fun B hB => by split_ifs; exact hη' B (Finset.filter_subset _ _ hB); exact ⟨le_rfl, zero_le_one⟩
      have hmono := powersetExp_mono_v3 (S \ B₀) hp0 hp1 hpt
      have heval : powersetExp (S \ B₀) p (fun V => 1 - ∑ B ∈ ℬ_dep, (if Disjoint V B then η B else 0))
          = 1 - ∑ B ∈ ℬ_dep, η B * (1 - p) ^ (B \ B₀).card := by
        rw [powersetExp_sub_v3, powersetExp_const_v3]
        congr 1
        unfold powersetExp
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hBsub : B \ B₀ ⊆ S \ B₀ := Finset.sdiff_subset_sdiff (hℬ' B (Finset.filter_subset _ _ hB)) (Subset.refl B₀)
        have hdisj_iff : ∀ V ∈ (S \ B₀).powerset, (Disjoint V B ↔ Disjoint V (B \ B₀)) := by
          intro V hV
          have hVB₀ : Disjoint V B₀ := Finset.disjoint_sdiff.symm.mono_left (Finset.mem_powerset.mp hV)
          constructor
          · intro h; exact h.mono_right Finset.sdiff_subset
          · intro h; rw [Finset.disjoint_left]; intro x hxV hxB
            by_cases hx0 : x ∈ B₀
            · exact Finset.disjoint_left.mp hVB₀ hxV hx0
            · exact Finset.disjoint_left.mp h hxV (Finset.mem_sdiff.mpr ⟨hxB, hx0⟩)
        have hrew : ∑ V ∈ (S \ B₀).powerset, bernoulliWeight (S \ B₀) p V * (if Disjoint V B then η B else 0)
            = η B * powersetProb (S \ B₀) p (fun V => Disjoint V (B \ B₀)) := by
          unfold powersetProb powersetExp
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun V hV => ?_
          by_cases hVB : Disjoint V B
          · have hVB' : Disjoint V (B \ B₀) := (hdisj_iff V hV).mp hVB
            simp [hVB, hVB']; ring
          · have hVB' : ¬ Disjoint V (B \ B₀) := fun h => hVB ((hdisj_iff V hV).mpr h)
            simp [hVB, hVB']
        rw [hrew, powersetProb_disjoint (S \ B₀) (B \ B₀) hBsub p]
      linarith only [hmono, heval]
    -- Step 5: Combine Steps 1–4 into one-step exponential factor!
    have hE_B'_nn : 0 ≤ powersetExp S p (P ℬ') := powersetExp_nonneg_v3 S hp0 hp1 fun T _ =>
      Finset.prod_nonneg fun B hB => by split_ifs <;> linarith only [(hη' B hB).2]
    have hstep_main : powersetExp S p (P (insert B₀ ℬ'))
        ≤ Real.exp (-η B₀ * (1 - p) ^ B₀.card
            + ∑ B ∈ ℬ_dep, η B₀ * η B * (1 - p) ^ (B₀ ∪ B).card)
          * powersetExp S p (P ℬ') := by
      have hexp_eq : powersetExp S p (P (insert B₀ ℬ'))
          = powersetExp S p (P ℬ') - η B₀ * powersetExp S p (fun T => (if Disjoint T B₀ then (1 : ℝ) else 0) * P ℬ' T) := by
        have hfn : P (insert B₀ ℬ') = fun T => P ℬ' T - η B₀ * ((if Disjoint T B₀ then (1 : ℝ) else 0) * P ℬ' T) := by
          ext T; dsimp only [P]; rw [Finset.prod_insert hnot]; split_ifs <;> ring
        rw [hfn, powersetExp_sub_v3, powersetExp_mul_const_v3]
      rw [hexp_eq, hcond_eq]
      have hcard_union : ∀ B ∈ ℬ_dep, B₀.card + (B \ B₀).card = (B₀ ∪ B).card := by
        intro B _
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
      have hprod_ge : powersetExp S p (P ℬ') * (1 - ∑ B ∈ ℬ_dep, η B * (1 - p) ^ (B \ B₀).card)
          ≤ powersetExp (S \ B₀) p (P ℬ') := by
        have hP_fn : P ℬ' = fun V => P ℬ_ind V * P ℬ_dep V := funext hP_split
        conv_rhs => rw [hP_fn]
        have hE_ind_nn : 0 ≤ powersetExp (S \ B₀) p (P ℬ_ind) := powersetExp_nonneg_v3 (S \ B₀) hp0 hp1 fun V _ =>
          Finset.prod_nonneg fun B hB => by split_ifs <;> linarith only [(hη' B (Finset.filter_subset _ _ hB)).2]
        by_cases hdep_nn : 0 ≤ 1 - ∑ B ∈ ℬ_dep, η B * (1 - p) ^ (B \ B₀).card
        · calc powersetExp S p (P ℬ') * (1 - ∑ B ∈ ℬ_dep, η B * (1 - p) ^ (B \ B₀).card)
              ≤ powersetExp (S \ B₀) p (P ℬ_ind) * powersetExp (S \ B₀) p (P ℬ_dep) :=
                mul_le_mul hE_ind_ge hE_dep_ge hdep_nn hE_ind_nn
            _ ≤ powersetExp (S \ B₀) p (fun V => P ℬ_ind V * P ℬ_dep V) := hhar
        · push Not at hdep_nn
          have h1 : powersetExp S p (P ℬ') * (1 - ∑ B ∈ ℬ_dep, η B * (1 - p) ^ (B \ B₀).card) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hE_B'_nn hdep_nn.le
          have h2 : 0 ≤ powersetExp (S \ B₀) p (fun V => P ℬ_ind V * P ℬ_dep V) :=
            powersetExp_nonneg_v3 (S \ B₀) hp0 hp1 fun V _ => by
              rw [← hP_split V]; exact Finset.prod_nonneg fun B hB => by split_ifs <;> linarith only [(hη' B hB).2]
          linarith only [h1, h2]
      have hmul_c : η B₀ * ((1 - p) ^ B₀.card * (powersetExp S p (P ℬ') * (1 - ∑ B ∈ ℬ_dep, η B * (1 - p) ^ (B \ B₀).card)))
          ≤ η B₀ * ((1 - p) ^ B₀.card * powersetExp (S \ B₀) p (P ℬ')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_ge (pow_nonneg (by linarith only [hp1]) _)) hη₀.1
      have hrew_sum : η B₀ * ((1 - p) ^ B₀.card * (∑ B ∈ ℬ_dep, η B * (1 - p) ^ (B \ B₀).card))
          = ∑ B ∈ ℬ_dep, η B₀ * η B * (1 - p) ^ (B₀ ∪ B).card := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [← hcard_union B hB, pow_add]; ring
      have h1_le_exp : 1 + (-η B₀ * (1 - p) ^ B₀.card + ∑ B ∈ ℬ_dep, η B₀ * η B * (1 - p) ^ (B₀ ∪ B).card)
          ≤ Real.exp (-η B₀ * (1 - p) ^ B₀.card + ∑ B ∈ ℬ_dep, η B₀ * η B * (1 - p) ^ (B₀ ∪ B).card) := by
        linarith only [Real.add_one_le_exp (-η B₀ * (1 - p) ^ B₀.card + ∑ B ∈ ℬ_dep, η B₀ * η B * (1 - p) ^ (B₀ ∪ B).card)]
      have hstep_lin : powersetExp S p (P ℬ') - η B₀ * ((1 - p) ^ B₀.card * powersetExp (S \ B₀) p (P ℬ'))
          ≤ (1 + (-η B₀ * (1 - p) ^ B₀.card + ∑ B ∈ ℬ_dep, η B₀ * η B * (1 - p) ^ (B₀ ∪ B).card))
            * powersetExp S p (P ℬ') := by
        have hrew : (1 + (-η B₀ * (1 - p) ^ B₀.card + ∑ B ∈ ℬ_dep, η B₀ * η B * (1 - p) ^ (B₀ ∪ B).card)) * powersetExp S p (P ℬ')
            = powersetExp S p (P ℬ') - η B₀ * ((1 - p) ^ B₀.card * (powersetExp S p (P ℬ') * (1 - ∑ B ∈ ℬ_dep, η B * (1 - p) ^ (B \ B₀).card))) := by
          rw [← hrew_sum]; ring
        linarith only [hmul_c, hrew]
      exact hstep_lin.trans (mul_le_mul_of_nonneg_right h1_le_exp hE_B'_nn)
    -- Step 6: Update `weightedJansonDelta` and conclude by `ih`!
    have hdelta : weightedJansonDelta (insert B₀ ℬ') η p
        = weightedJansonDelta ℬ' η p + 2 * ∑ B ∈ ℬ_dep, η B₀ * η B * (1 - p) ^ (B₀ ∪ B).card := by
      unfold weightedJansonDelta
      rw [Finset.sum_insert hnot]
      have hfirst : (insert B₀ ℬ').filter (fun B₂ => B₂ ≠ B₀ ∧ ¬ Disjoint B₀ B₂) = ℬ_dep := by
        ext B; simp only [ℬ_dep, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hB, hne, hnd⟩; exact (hne rfl).elim; exact ⟨hB, hnd⟩
        · rintro ⟨hB, hnd⟩; exact ⟨Or.inr hB, fun heq => hnot (heq ▸ hB), hnd⟩
      rw [hfirst]
      have hrest :
          ∑ B₁ ∈ ℬ', ∑ B₂ ∈ (insert B₀ ℬ').filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂),
              η B₁ * η B₂ * (1 - p) ^ (B₁ ∪ B₂).card
            = (∑ B₁ ∈ ℬ', ∑ B₂ ∈ ℬ'.filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂),
                η B₁ * η B₂ * (1 - p) ^ (B₁ ∪ B₂).card)
              + ∑ B₁ ∈ ℬ_dep, η B₀ * η B₁ * (1 - p) ^ (B₀ ∪ B₁).card := by
        dsimp only [ℬ_dep]; rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B₁ hB₁ => ?_
        have hne01 : B₀ ≠ B₁ := fun h => hnot (h ▸ hB₁)
        by_cases hnd : ¬ Disjoint B₀ B₁
        · have hnd' : ¬ Disjoint B₁ B₀ := fun hd => hnd hd.symm
          have hfilt : (insert B₀ ℬ').filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂)
              = insert B₀ (ℬ'.filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂)) := by
            ext B; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hB, hne, hd⟩; exact Or.inl rfl; exact Or.inr ⟨hB, hne, hd⟩
            · rintro (rfl | ⟨hB, hne, hd⟩); exact ⟨Or.inl rfl, hne01, hnd'⟩; exact ⟨Or.inr hB, hne, hd⟩
          have hnot_f : B₀ ∉ ℬ'.filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂) := fun hm => hnot (Finset.mem_filter.mp hm).1
          rw [hfilt, Finset.sum_insert hnot_f, Finset.union_comm B₁ B₀, mul_comm (η B₁) (η B₀), add_comm]
          simp only [hnd, not_false_eq_true, ↓reduceIte]
        · have hnd' : Disjoint B₁ B₀ := (not_not.mp hnd).symm
          have hfilt : (insert B₀ ℬ').filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂)
              = ℬ'.filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂) := by
            ext B; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hB, _, hd⟩; exact (hd hnd').elim; exact ⟨hB, ‹_›, hd⟩
            · rintro ⟨hB, hne, hd⟩; exact ⟨Or.inr hB, hne, hd⟩
          rw [hfilt]
          simp only [hnd, ↓reduceIte, add_zero]
      rw [hrest]; ring
    calc powersetExp S p (P (insert B₀ ℬ'))
        ≤ Real.exp (-η B₀ * (1 - p) ^ B₀.card + ∑ B ∈ ℬ_dep, η B₀ * η B * (1 - p) ^ (B₀ ∪ B).card)
            * powersetExp S p (P ℬ') := hstep_main
      _ ≤ Real.exp (-η B₀ * (1 - p) ^ B₀.card + ∑ B ∈ ℬ_dep, η B₀ * η B * (1 - p) ^ (B₀ ∪ B).card)
            * Real.exp (-(∑ B ∈ ℬ', η B * (1 - p) ^ B.card) + weightedJansonDelta ℬ' η p / 2) :=
          mul_le_mul_of_nonneg_left (ih hℬ' hη') (Real.exp_pos _).le
      _ = Real.exp (-(∑ B ∈ insert B₀ ℬ', η B * (1 - p) ^ B.card) + weightedJansonDelta (insert B₀ ℬ') η p / 2) := by
          rw [← Real.exp_add, Finset.sum_insert hnot, hdelta]; congr 1; ring

/-! ### Part 3: Antitonicity of `fixedCardProb` & `G(n, m)` Sandwich Transfer -/

/-- **Exact Edge-Deletion Monotonicity of `fixedCardProb`:**
If `E` is decreasing (`T₁ ⊆ T₂ → E T₂ → E T₁`) and `m < U.card`, then
`fixedCardProb U (m + 1) E ≤ fixedCardProb U m E`. -/
theorem fixedCardProb_succ_le_of_antitone {α : Type*} [DecidableEq α] (U : Finset α) {m : ℕ}
    (hm : m < U.card) {E : Finset α → Prop}
    (hE : ∀ T₁ ⊆ U, ∀ T₂ ⊆ U, T₁ ⊆ T₂ → E T₂ → E T₁) :
    fixedCardProb U (m + 1) E ≤ fixedCardProb U m E := by
  unfold fixedCardProb
  have hpos1 : (0 : ℝ) < (U.card.choose (m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos0 : (0 : ℝ) < (U.card.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_le_div_iff₀ hpos1 hpos0]
  -- Double count pairs `(T, e)` with `T ∈ (U.powersetCard (m + 1)).filter E` and `e ∈ T`!
  -- Each `T` has `m + 1` elements `e`, and `T.erase e ∈ (U.powersetCard m).filter E`!
  -- Conversely, each `S ∈ (U.powersetCard m).filter E` arises from at most `U.card - m` pairs `(insert e S, e)`!
  have hnat : ((U.powersetCard (m + 1)).filter E).card * (m + 1)
      ≤ ((U.powersetCard m).filter E).card * (U.card - m) := by
    let Pairs := ((U.powersetCard (m + 1)).filter E).sigma (fun T => T)
    let Target := ((U.powersetCard m).filter E).sigma (fun S => U \ S)
    have hcard_P : Pairs.card = ((U.powersetCard (m + 1)).filter E).card * (m + 1) := by
      dsimp only [Pairs]
      rw [Finset.card_sigma]
      have hconst : ∑ T ∈ (U.powersetCard (m + 1)).filter E, T.card
          = ∑ _T ∈ (U.powersetCard (m + 1)).filter E, (m + 1) :=
        Finset.sum_congr rfl fun T hT => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
      rw [hconst, Finset.sum_const, smul_eq_mul]
    have hcard_T : Target.card = ((U.powersetCard m).filter E).card * (U.card - m) := by
      dsimp only [Target]
      rw [Finset.card_sigma]
      have hconst : ∑ S ∈ (U.powersetCard m).filter E, (U \ S).card
          = ∑ _S ∈ (U.powersetCard m).filter E, (U.card - m) :=
        Finset.sum_congr rfl fun S hS => by
          have hSm := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
          rw [Finset.card_sdiff_of_subset hSm.1, hSm.2]
      rw [hconst, Finset.sum_const, smul_eq_mul]
    rw [← hcard_P, ← hcard_T]
    refine Finset.card_le_card_of_injOn (fun x => ⟨x.1.erase x.2, x.2⟩) ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
      have hxT := Finset.mem_filter.mp hx1
      have hTp := Finset.mem_powersetCard.mp hxT.1
      rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hTp.1, by
        rw [Finset.card_erase_of_mem hx2, hTp.2]; omega⟩,
        hE _ ((Finset.erase_subset _ _).trans hTp.1) _ hTp.1 (Finset.erase_subset _ _) hxT.2⟩,
        Finset.mem_sdiff.mpr ⟨hTp.1 hx2, Finset.notMem_erase _ _⟩⟩
    · intro x hx y hy heq
      rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hx) with ⟨_, hx2⟩
      rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hy) with ⟨_, hy2⟩
      have h2 : x.2 = y.2 := by simpa using congrArg Sigma.snd heq
      have h1 : x.1.erase x.2 = y.1.erase y.2 := by simpa using congrArg Sigma.fst heq
      have hT : x.1 = y.1 := by
        rw [← Finset.insert_erase hx2, ← Finset.insert_erase hy2, h1, h2]
      cases x; cases y; dsimp only at hT h2; subst hT; subst h2; rfl
  have hch : U.card.choose (m + 1) * (m + 1) = U.card.choose m * (U.card - m) :=
    Nat.choose_succ_right_eq U.card m
  have hnatR : (((U.powersetCard (m + 1)).filter E).card : ℝ) * ((m + 1 : ℕ) : ℝ)
      ≤ (((U.powersetCard m).filter E).card : ℝ) * ((U.card - m : ℕ) : ℝ) := by exact_mod_cast hnat
  have hchR : (U.card.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)
      = (U.card.choose m : ℝ) * ((U.card - m : ℕ) : ℝ) := by exact_mod_cast hch
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hUm_pos : (0 : ℝ) < ((U.card - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith only [hnatR, hchR, hm1_pos, hUm_pos, hpos1, hpos0]

theorem fixedCardProb_antitone_of_antitone {α : Type*} [DecidableEq α] (U : Finset α)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (hm2 : m₂ ≤ U.card) {E : Finset α → Prop}
    (hE : ∀ T₁ ⊆ U, ∀ T₂ ⊆ U, T₁ ⊆ T₂ → E T₂ → E T₁) :
    fixedCardProb U m₂ E ≤ fixedCardProb U m₁ E := by
  induction m₂ with
  | zero =>
    have hm10 : m₁ = 0 := by omega
    subst hm10; exact le_rfl
  | succ m₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (fixedCardProb_succ_le_of_antitone U (by omega) hE).trans (ih (by omega) (by omega))

/-- **Exact `powersetProb` vs `fixedCardProb` Two-Sided Sandwich for Decreasing Events:**
For any decreasing property `E` on `U.powerset`, `p_-, p_+ ∈ [0, 1]`, and `m ≤ U.card`:
1. `fixedCardProb U m E ≤ powersetProb U p_- E + powersetProb U p_- (fun T => m < T.card)`,
2. `powersetProb U p_+ E - powersetProb U p_+ (fun T => T.card < m) ≤ fixedCardProb U m E`. -/
theorem fixedCardProb_sandwich_of_antitone {α : Type*} [DecidableEq α] (U : Finset α)
    {m : ℕ} (hm : m ≤ U.card) {p_lo p_hi : ℝ}
    (hlo0 : 0 ≤ p_lo) (hlo1 : p_lo ≤ 1) (hhi0 : 0 ≤ p_hi) (hhi1 : p_hi ≤ 1)
    {E : Finset α → Prop} (hE : ∀ T₁ ⊆ U, ∀ T₂ ⊆ U, T₁ ⊆ T₂ → E T₂ → E T₁) :
    fixedCardProb U m E ≤ powersetProb U p_lo E + powersetProb U p_lo (fun T => m < T.card) ∧
    powersetProb U p_hi E - powersetProb U p_hi (fun T => T.card < m) ≤ fixedCardProb U m E := by
  -- Decompose `powersetProb U p A = ∑_{j=0}^{|U|} P(|T| = j) * fixedCardProb U j A`!
  have hdecomp : ∀ p : ℝ, ∀ A : Finset α → Prop,
      powersetProb U p A
        = ∑ j ∈ Finset.range (U.card + 1),
            (U.card.choose j : ℝ) * p ^ j * (1 - p) ^ (U.card - j) * fixedCardProb U j A := by
    intro p A
    unfold powersetProb powersetExp fixedCardProb
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (U.card + 1))
      (fun T hT => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT))))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ U.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfilt_eq : U.powerset.filter (fun T => T.card = j) = U.powersetCard j := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    rw [hfilt_eq]
    have hch_ne : (U.card.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj_le).ne'
    have hsum_eq : ∑ T ∈ U.powersetCard j, bernoulliWeight U p T * (if A T then (1 : ℝ) else 0)
        = (p ^ j * (1 - p) ^ (U.card - j)) * (((U.powersetCard j).filter A).card : ℝ) := by
      have hrew : ∑ T ∈ U.powersetCard j, bernoulliWeight U p T * (if A T then (1 : ℝ) else 0)
          = ∑ T ∈ (U.powersetCard j).filter A, bernoulliWeight U p T * 1 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
      have hconst : ∑ T ∈ (U.powersetCard j).filter A, bernoulliWeight U p T * 1
          = ∑ _T ∈ (U.powersetCard j).filter A, (p ^ j * (1 - p) ^ (U.card - j)) :=
        Finset.sum_congr rfl fun T hT => by
          have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
          unfold bernoulliWeight; rw [hc, mul_one]
      rw [hrew, hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum_eq]; field_simp [hch_ne]
  have hsum_bin : ∀ p : ℝ, ∑ j ∈ Finset.range (U.card + 1),
      (U.card.choose j : ℝ) * p ^ j * (1 - p) ^ (U.card - j) = 1 := by
    intro p
    have h := hdecomp p (fun _ => True)
    have h1 : powersetProb U p (fun _ => True) = 1 := by
      unfold powersetProb powersetExp; simp [sum_bernoulliWeight]
    rw [h1] at h
    calc ∑ j ∈ Finset.range (U.card + 1), (U.card.choose j : ℝ) * p ^ j * (1 - p) ^ (U.card - j)
        = ∑ j ∈ Finset.range (U.card + 1),
            (U.card.choose j : ℝ) * p ^ j * (1 - p) ^ (U.card - j) * fixedCardProb U j (fun _ => True) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_le : j ≤ U.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hfc : fixedCardProb U j (fun _ => True) = 1 := by
            unfold fixedCardProb
            simp only [Finset.filter_true]
            rw [Finset.card_powersetCard, div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hj_le).ne')]
          rw [hfc, mul_one]
      _ = 1 := h.symm
  constructor
  · -- Upper bound: for `j ≤ m`, `fixedCardProb U m E ≤ fixedCardProb U j E`; for `j > m`, `fixedCardProb U m E ≤ 1`!
    have h1 : fixedCardProb U m E
        = ∑ j ∈ Finset.range (U.card + 1),
            (U.card.choose j : ℝ) * p_lo ^ j * (1 - p_lo) ^ (U.card - j) * fixedCardProb U m E := by
      rw [← Finset.sum_mul, hsum_bin p_lo, one_mul]
    rw [h1, hdecomp p_lo E, hdecomp p_lo (fun T => m < T.card), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_le : j ≤ U.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hw_nn : 0 ≤ (U.card.choose j : ℝ) * p_lo ^ j * (1 - p_lo) ^ (U.card - j) := by
      have : 0 ≤ 1 - p_lo := by linarith only [hlo1]
      positivity
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hw_nn
    by_cases hjm : j ≤ m
    · linarith only [fixedCardProb_antitone_of_antitone U hjm hm hE, fixedCardProb_nonneg U j (fun T => m < T.card)]
    · have hgt : m < j := by omega
      have hfc1 : fixedCardProb U j (fun T => m < T.card) = 1 := by
        unfold fixedCardProb
        have hcard_f : (@Finset.filter _ (fun T => m < T.card) (fun _ => Classical.propDecidable _) (U.powersetCard j)).card
            = U.card.choose j := by
          rw [← Finset.card_powersetCard]
          congr 1; ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, and_iff_left_iff_imp]
          intro h; omega
        rw [hcard_f]
        exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hj_le).ne')
      rw [hfc1]; linarith only [fixedCardProb_le_one U m E, fixedCardProb_nonneg U j E]
  · -- Lower bound: for `j ≥ m`, `fixedCardProb U j E ≤ fixedCardProb U m E`; for `j < m`, `fixedCardProb U j E ≤ 1`!
    have h1 : fixedCardProb U m E
        = ∑ j ∈ Finset.range (U.card + 1),
            (U.card.choose j : ℝ) * p_hi ^ j * (1 - p_hi) ^ (U.card - j) * fixedCardProb U m E := by
      rw [← Finset.sum_mul, hsum_bin p_hi, one_mul]
    have hsub : powersetProb U p_hi E ≤ fixedCardProb U m E + powersetProb U p_hi (fun T => T.card < m) := by
      rw [h1, hdecomp p_hi E, hdecomp p_hi (fun T => T.card < m), ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le : j ≤ U.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hw_nn : 0 ≤ (U.card.choose j : ℝ) * p_hi ^ j * (1 - p_hi) ^ (U.card - j) := by
        have : 0 ≤ 1 - p_hi := by linarith only [hhi1]
        positivity
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hw_nn
      by_cases hmj : m ≤ j
      · linarith only [fixedCardProb_antitone_of_antitone U hmj hj_le hE, fixedCardProb_nonneg U j (fun T => T.card < m)]
      · have hlt : j < m := by omega
        have hfc1 : fixedCardProb U j (fun T => T.card < m) = 1 := by
          unfold fixedCardProb
          have hcard_f : (@Finset.filter _ (fun T => T.card < m) (fun _ => Classical.propDecidable _) (U.powersetCard j)).card
              = U.card.choose j := by
            rw [← Finset.card_powersetCard]
            congr 1; ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, and_iff_left_iff_imp]
            intro h; omega
          rw [hcard_f]
          exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hj_le).ne')
        rw [hfc1]; linarith only [fixedCardProb_le_one U j E, fixedCardProb_nonneg U m E]
    linarith only [hsub]

/-! ### Part 4: Elementary 1D Laplace-Transform-to-Gaussian-CDF Theorem -/

/-- Exact complex Gaussian Fourier identity: for `τ > 0` and `a : ℝ`,
`(τ / √(2 π)) * ∫ ξ : ℝ, exp(-(τ^2 / 2) ξ^2 - I * ξ * a) = exp(-a^2 / (2 τ^2))`. -/
lemma gaussian_fourier_id {τ : ℝ} (hτ : 0 < τ) (a : ℝ) :
    ((τ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
        * ∫ ξ : ℝ, Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2 - Complex.I * (ξ : ℂ) * (a : ℂ))
      = (Real.exp (-a ^ 2 / (2 * τ ^ 2)) : ℂ) := by
  have hb : (0 : ℝ) < (((τ ^ 2 / 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (a / τ ^ 2)
  have hrew : (fun ξ : ℝ => Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * ((ξ : ℂ) + ((a / τ ^ 2 : ℝ) : ℂ) * Complex.I) ^ 2))
      = fun ξ : ℝ => Complex.exp (((a ^ 2 / (2 * τ ^ 2) : ℝ) : ℂ))
          * Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2 - Complex.I * (ξ : ℂ) * (a : ℂ)) := by
    ext ξ
    rw [← Complex.exp_add]
    congr 1
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    field_simp [hτ_ne]
    ring_nf
    rw [hI2]
    ring
  rw [hrew, MeasureTheory.integral_const_mul] at h1
  have hcpow : ((Real.pi : ℂ) / ((τ ^ 2 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
      = ((Real.sqrt (2 * Real.pi) / τ : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / ((τ ^ 2 / 2 : ℝ) : ℂ) = (((2 * Real.pi / τ ^ 2 : ℝ)) : ℂ) := by
      push_cast; field_simp [hτ.ne']
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi / τ ^ 2)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hτ.le]
  rw [hcpow] at h1
  have hexp_ne : Complex.exp (((a ^ 2 / (2 * τ ^ 2) : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hint_eq : ∫ ξ : ℝ, Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2 - Complex.I * (ξ : ℂ) * (a : ℂ))
      = Complex.exp (-((a ^ 2 / (2 * τ ^ 2) : ℝ) : ℂ)) * ((Real.sqrt (2 * Real.pi) / τ : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hexp_ne
    rw [h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [hint_eq]
  have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [neg_div]
  field_simp [hτ.ne', hsq_ne]

/-- Exact complex Gaussian MGF identity: for ANY `z : ℂ`,
`(1 / √(2 π)) * ∫ x : ℝ, exp(-(1 + z) * x - x^2 / 2) = exp((1 + z)^2 / 2)`. -/
lemma gaussian_mgf_complex (z : ℂ) :
    ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
        * ∫ x : ℝ, Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)
      = Complex.exp ((1 + z) ^ 2 / 2) := by
  have hb : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (1 + z).im
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
    (fun x : ℝ => Complex.exp (-(1 / 2 : ℂ) * ((x : ℂ) + ((1 + z).im : ℂ) * Complex.I) ^ 2)) (1 + z).re
  rw [← hshift] at h1
  have hrew : (fun x : ℝ => Complex.exp (-(1 / 2 : ℂ) * (((x + (1 + z).re : ℝ) : ℂ) + ((1 + z).im : ℂ) * Complex.I) ^ 2))
      = fun x : ℝ => Complex.exp (-((1 + z) ^ 2 / 2)) * Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2) := by
    ext x
    rw [← Complex.exp_add]
    congr 1
    have hz : ((1 + z).re : ℂ) + ((1 + z).im : ℂ) * Complex.I = 1 + z := Complex.re_add_im (1 + z)
    push_cast
    rw [add_assoc, hz]; ring
  rw [hrew, MeasureTheory.integral_const_mul] at h1
  have hcpow : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi)]
    congr 1; rw [← Real.sqrt_eq_rpow]
  rw [hcpow] at h1
  have hsq_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_ne : Complex.exp (-((1 + z) ^ 2 / 2)) ≠ 0 := Complex.exp_ne_zero _
  have hint_eq : ∫ x : ℝ, Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)
      = Complex.exp ((1 + z) ^ 2 / 2) * (Real.sqrt (2 * Real.pi) : ℂ) := by
    apply mul_left_cancel₀ hexp_ne
    rw [h1, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hint_eq]
  push_cast
  field_simp [hsq_ne]

/-- Exact complex Taylor tail bound: for `c ∈ [0, 1]`, `‖w‖ ≤ c / 4`, `x : ℝ`, and `N : ℕ`:
`‖exp (-w * x) - ∑ k ∈ range N, (-w * x)^k / k!‖ ≤ c^N * exp(|x| / 4)`. -/
lemma norm_cexp_sub_sum_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ c / 4) (x : ℝ) (N : ℕ) :
    ‖Complex.exp (-w * (x : ℂ)) - ∑ k ∈ Finset.range N, (-w * (x : ℂ)) ^ k / (k.factorial : ℂ)‖
      ≤ c ^ N * Real.exp (|x| / 4) := by
  set u : ℂ := -w * (x : ℂ)
  have hu_le : ‖u‖ ≤ c * (|x| / 4) := by
    dsimp only [u]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    nlinarith only [hw, abs_nonneg x]
  have hhas : HasSum (fun k : ℕ => u ^ k / (k.factorial : ℂ)) (Complex.exp u) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable u).hasSum
  have hshift := (hasSum_nat_add_iff' N).mpr hhas
  have hsum_norm : Summable (fun k : ℕ => ‖u‖ ^ (k + N) / ((k + N).factorial : ℝ)) :=
    (summable_nat_add_iff N).mpr (NormedSpace.expSeries_div_summable ‖u‖)
  have hle_tsum : ‖Complex.exp u - ∑ k ∈ Finset.range N, u ^ k / (k.factorial : ℂ)‖
      ≤ ∑' k : ℕ, ‖u‖ ^ (k + N) / ((k + N).factorial : ℝ) := by
    rw [← hshift.tsum_eq]
    have hnorm_eq : ∀ k : ℕ, ‖u ^ (k + N) / ((k + N).factorial : ℂ)‖ = ‖u‖ ^ (k + N) / ((k + N).factorial : ℝ) := by
      intro k; rw [norm_div, norm_pow, Complex.norm_natCast]
    have hsn : Summable (fun k : ℕ => ‖u ^ (k + N) / ((k + N).factorial : ℂ)‖) := by
      simpa only [hnorm_eq] using hsum_norm
    simpa only [hnorm_eq] using norm_tsum_le_tsum_norm hsn
  have hterm_le : ∀ k : ℕ, ‖u‖ ^ (k + N) / ((k + N).factorial : ℝ)
      ≤ c ^ N * ((|x| / 4) ^ (k + N) / ((k + N).factorial : ℝ)) := by
    intro k
    have h1 : ‖u‖ ^ (k + N) ≤ (c * (|x| / 4)) ^ (k + N) :=
      pow_le_pow_left₀ (norm_nonneg u) hu_le (k + N)
    rw [mul_pow] at h1
    have h2 : c ^ (k + N) ≤ c ^ N := pow_le_pow_of_le_one hc0 hc1 (by omega)
    have h3 : c ^ (k + N) * (|x| / 4) ^ (k + N) ≤ c ^ N * (|x| / 4) ^ (k + N) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    calc ‖u‖ ^ (k + N) / ((k + N).factorial : ℝ)
        ≤ (c ^ N * (|x| / 4) ^ (k + N)) / ((k + N).factorial : ℝ) :=
          div_le_div_of_nonneg_right (h1.trans h3) (Nat.cast_nonneg _)
      _ = c ^ N * ((|x| / 4) ^ (k + N) / ((k + N).factorial : ℝ)) := by ring
  have hsum_rhs : Summable (fun k : ℕ => (|x| / 4) ^ (k + N) / ((k + N).factorial : ℝ)) :=
    (summable_nat_add_iff N).mpr (NormedSpace.expSeries_div_summable (|x| / 4))
  have htsum_le : ∑' k : ℕ, (|x| / 4) ^ (k + N) / ((k + N).factorial : ℝ) ≤ Real.exp (|x| / 4) := by
    have hfull : HasSum (fun k : ℕ => (|x| / 4) ^ k / (k.factorial : ℝ)) (Real.exp (|x| / 4)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (NormedSpace.expSeries_div_summable (|x| / 4)).hasSum
    have hs := (hasSum_nat_add_iff' N).mpr hfull
    rw [hs.tsum_eq]
    have hfin_nn : 0 ≤ ∑ k ∈ Finset.range N, (|x| / 4) ^ k / (k.factorial : ℝ) :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith only [hfin_nn]
  calc ‖Complex.exp u - ∑ k ∈ Finset.range N, u ^ k / (k.factorial : ℂ)‖
      ≤ ∑' k : ℕ, ‖u‖ ^ (k + N) / ((k + N).factorial : ℝ) := hle_tsum
    _ ≤ ∑' k : ℕ, c ^ N * ((|x| / 4) ^ (k + N) / ((k + N).factorial : ℝ)) :=
        hsum_norm.tsum_le_tsum hterm_le (hsum_rhs.mul_left _)
    _ = c ^ N * ∑' k : ℕ, (|x| / 4) ^ (k + N) / ((k + N).factorial : ℝ) := tsum_mul_left
    _ ≤ c ^ N * Real.exp (|x| / 4) := mul_le_mul_of_nonneg_left htsum_le (pow_nonneg hc0 N)

/-- Pointwise exponential domination on `|z.re| ≤ 1/4`:
`exp(|x| / 4 - (1 + z.re) * x) ≤ exp(-(1/2) * x) + exp(-2 * x)` for all `x : ℝ`. -/
lemma exp_abs_quarter_sub_le {z : ℂ} (hz : |z.re| ≤ 1 / 4) (x : ℝ) :
    Real.exp (|x| / 4 - (1 + z.re) * x) ≤ Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x) := by
  have hlo := (abs_le.mp hz).1
  have hhi := (abs_le.mp hz).2
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have h1 : Real.exp (x / 4 - (1 + z.re) * x) ≤ Real.exp (-(1 / 2 : ℝ) * x) :=
      Real.exp_le_exp.mpr (by nlinarith only [hlo, hx])
    linarith only [h1, Real.exp_pos (-2 * x)]
  · rw [abs_of_nonpos hx]
    have h2 : Real.exp (-x / 4 - (1 + z.re) * x) ≤ Real.exp (-2 * x) :=
      Real.exp_le_exp.mpr (by nlinarith only [hhi, hx])
    linarith only [h2, Real.exp_pos (-(1 / 2 : ℝ) * x)]

/-- Forward finite-difference operator `Δ_h^k f(z) = ∑_{j=0}^k (-1)^(k - j) C(k, j) f(z + j h)`. -/
noncomputable def fwdDiff (k : ℕ) (h : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), ((-1 : ℂ) ^ (k - j)) * (k.choose j : ℂ) * f (z + (j : ℂ) * h)

/-- Exact finite-difference annihilation `∑_{j=0}^k (-1)^{k-j} C(k, j) j^m = 0` for `m < k`. -/
lemma fwdDiff_monomial_zero_of_lt : ∀ k m : ℕ, m < k →
    ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (j : ℂ) ^ m = 0 := by
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    have hsplit : ∑ j ∈ Finset.range (k + 2), (-1 : ℂ) ^ (k + 1 - j) * ((k + 1).choose j : ℂ) * (j : ℂ) ^ m
        = ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (((j + 1 : ℕ) : ℂ) ^ m - (j : ℂ) ^ m) := by
      rw [Finset.sum_range_succ']
      have h0' : ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k + 1 - (j + 1)) * ((k + 1).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) ^ m
          = (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * ((j + 1 : ℕ) : ℂ) ^ m)
            + (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) ^ m) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [h0']
      have hshift : (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) ^ m)
          + (-1 : ℂ) ^ (k + 1 - 0) * ((k + 1).choose 0 : ℂ) * ((0 : ℕ) : ℂ) ^ m
          = - ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (j : ℂ) ^ m := by
        have hk0 : k.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)
        rw [Finset.sum_range_succ, hk0, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ' (f := fun j => (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (j : ℂ) ^ m)]
        rw [neg_add, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hpow : (-1 : ℂ) ^ (k - j) = -((-1 : ℂ) ^ (k - (j + 1))) := by
            have hsub : k - j = (k - (j + 1)) + 1 := by omega
            rw [hsub, pow_succ]; ring
          rw [hpow]; ring
        · simp [pow_succ]
      rw [add_assoc, hshift, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hbin : ∀ j : ℕ, (((j + 1 : ℕ) : ℂ) ^ m - (j : ℂ) ^ m)
        = ∑ r ∈ Finset.range m, (m.choose r : ℂ) * (j : ℂ) ^ r := by
      intro j
      rw [Nat.cast_add, Nat.cast_one, add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hbin, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrk : r < k := by have := Finset.mem_range.mp hr; omega
    have hpull2 : ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * ((m.choose r : ℂ) * (j : ℂ) ^ r)
        = (m.choose r : ℂ) * ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (j : ℂ) ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull2, ih r hrk, mul_zero]

/-- Exact action of `fwdDiff k h` on monomials `(w ↦ (w - z)^m)`:
`0` for `m < k`, and `k! * h^k` for `m = k`! -/
lemma fwdDiff_pow_sub (k m : ℕ) (h z : ℂ) :
    fwdDiff k h (fun w => (w - z) ^ m) z = if m < k then 0 else if m = k then (k.factorial : ℂ) * h ^ k else fwdDiff k h (fun w => (w - z) ^ m) z := by
  by_cases hlt : m < k
  · simp only [hlt, ↓reduceIte]
    unfold fwdDiff
    simp_rw [add_sub_cancel_left, mul_pow]
    have hpull : ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * ((j : ℂ) ^ m * h ^ m)
        = h ^ m * ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (j : ℂ) ^ m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, fwdDiff_monomial_zero_of_lt k m hlt, mul_zero]
  · by_cases heq : m = k
    · subst heq
      simp only [lt_irrefl, ↓reduceIte]
      unfold fwdDiff
      simp_rw [add_sub_cancel_left, mul_pow]
      have hpull : ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ (m - j) * (m.choose j : ℂ) * ((j : ℂ) ^ m * h ^ m)
          = (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ (m - j) * (m.choose j : ℂ) * (j : ℂ) ^ m) * h ^ m := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull]
      congr 1
      clear hlt hpull
      induction m with
      | zero => simp
      | succ k ih =>
        have hsplit : ∑ j ∈ Finset.range (k + 2), (-1 : ℂ) ^ (k + 1 - j) * ((k + 1).choose j : ℂ) * (j : ℂ) ^ (k + 1)
            = ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (((j + 1 : ℕ) : ℂ) ^ (k + 1) - (j : ℂ) ^ (k + 1)) := by
          rw [Finset.sum_range_succ']
          have h0' : ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k + 1 - (j + 1)) * ((k + 1).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) ^ (k + 1)
              = (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * ((j + 1 : ℕ) : ℂ) ^ (k + 1))
                + (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) ^ (k + 1)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]; ring
          rw [h0']
          have hshift : (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) ^ (k + 1))
              + (-1 : ℂ) ^ (k + 1 - 0) * ((k + 1).choose 0 : ℂ) * ((0 : ℕ) : ℂ) ^ (k + 1)
              = - ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (j : ℂ) ^ (k + 1) := by
            have hk0 : k.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)
            rw [Finset.sum_range_succ, hk0, Nat.cast_zero, mul_zero, zero_mul, add_zero]
            rw [Finset.sum_range_succ' (f := fun j => (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (j : ℂ) ^ (k + 1))]
            rw [neg_add, ← Finset.sum_neg_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun j hj => ?_
              have hjk : j < k := Finset.mem_range.mp hj
              have hpow : (-1 : ℂ) ^ (k - j) = -((-1 : ℂ) ^ (k - (j + 1))) := by
                have hsub : k - j = (k - (j + 1)) + 1 := by omega
                rw [hsub, pow_succ]; ring
              rw [hpow]; ring
            · simp [pow_succ]
          rw [add_assoc, hshift, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit]
        have hbin : ∀ j : ℕ, (((j + 1 : ℕ) : ℂ) ^ (k + 1) - (j : ℂ) ^ (k + 1))
            = ((k + 1 : ℕ) : ℂ) * (j : ℂ) ^ k + ∑ r ∈ Finset.range k, ((k + 1).choose r : ℂ) * (j : ℂ) ^ r := by
          intro j
          rw [Nat.cast_add, Nat.cast_one, add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
          simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right,
            Nat.choose_succ_self_right, Nat.cast_add]
          ring_nf
        simp_rw [hbin, mul_add, Finset.sum_add_distrib]
        have hrest0 : ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)
              * ∑ r ∈ Finset.range k, ((k + 1).choose r : ℂ) * (j : ℂ) ^ r = 0 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hpull2 : ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (((k + 1).choose r : ℂ) * (j : ℂ) ^ r)
              = ((k + 1).choose r : ℂ) * ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (j : ℂ) ^ r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hpull2, fwdDiff_monomial_zero_of_lt k r (Finset.mem_range.mp hr), mul_zero]
        rw [hrest0, add_zero]
        have hlead : ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (((k + 1 : ℕ) : ℂ) * (j : ℂ) ^ k)
            = ((k + 1 : ℕ) : ℂ) * ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (j : ℂ) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hlead, ih, Nat.factorial_succ, Nat.cast_mul]
    · simp [hlt, heq]

set_option maxHeartbeats 1200000 in
/-- **1D Laplace-Transform-to-Gaussian-CDF Theorem (`laplace_tendsto_gaussian_imp_cdf`):**
Let `(Ω n, w n)` be finite probability spaces (`w n ≥ 0`, `∑ w n = 1`) and `X n : Ω n → ℝ`.
If `∀ t > 0, E_n[exp(-t * X_n)] → exp(t^2 / 2)`, then for every `h : ℝ`:
`P_n(X_n ≤ h) → (1 / √(2 π)) * ∫ x in Set.Iic h, exp(-x^2 / 2)`. -/
theorem laplace_tendsto_gaussian_imp_cdf
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (w : ∀ n, Ω n → ℝ)
    (hw_nn : ∀ n ω, 0 ≤ w n ω)
    (hw_sum : ∀ n, ∑ ω : Ω n, w n ω = 1)
    (X : ∀ n, Ω n → ℝ)
    (hlap : ∀ t : ℝ, 0 < t →
      Tendsto (fun n => ∑ ω : Ω n, w n ω * Real.exp (-t * X n ω)) atTop (𝓝 (Real.exp (t ^ 2 / 2))))
    (h : ℝ) :
    Tendsto (fun n => ∑ ω ∈ Finset.univ.filter (fun ω => X n ω ≤ h), w n ω)
      atTop (𝓝 ((1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Iic h, Real.exp (-x ^ 2 / 2))) := by
  -- Define tilted Laplace transform `L n z = E_n[exp(-(1 + z) X_n)]`, limit `Linf z = exp((1 + z)^2 / 2)`,
  -- difference `D n z = L n z - Linf z`, and `k`-th formal derivative `Dk n k z`:
  let L : ℕ → ℂ → ℂ := fun n z => ∑ ω : Ω n, (w n ω : ℂ) * Complex.exp (-(1 + z) * (X n ω : ℂ))
  let Linf : ℂ → ℂ := fun z => Complex.exp ((1 + z) ^ 2 / 2)
  let D : ℕ → ℂ → ℂ := fun n z => L n z - Linf z
  let Dk : ℕ → ℕ → ℂ → ℂ := fun n k z =>
    (∑ ω : Ω n, (w n ω : ℂ) * (-(X n ω : ℂ)) ^ k * Complex.exp (-(1 + z) * (X n ω : ℂ)))
    - ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
        * ∫ x : ℝ, (-(x : ℂ)) ^ k * Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)
  -- Uniform domination constant `M n := E_n[exp(-X_n/2) + exp(-2 X_n)]` eventually `≤ 20`!
  let M : ℕ → ℝ := fun n => ∑ ω : Ω n, w n ω * (Real.exp (-(1 / 2 : ℝ) * X n ω) + Real.exp (-2 * X n ω))
  have hM_ev : ∀ᶠ n in atTop, M n ≤ 20 := by
    have h1 := hlap (1 / 2) (by norm_num)
    have h2 := hlap 2 (by norm_num)
    have hadd : Tendsto M atTop (𝓝 (Real.exp ((1 / 2 : ℝ) ^ 2 / 2) + Real.exp ((2 : ℝ) ^ 2 / 2))) := by
      have h := h1.add h2
      refine h.congr fun n => ?_
      dsimp only [M]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    have hlt20 : Real.exp ((1 / 2 : ℝ) ^ 2 / 2) + Real.exp ((2 : ℝ) ^ 2 / 2) < 20 := by
      have h1' : Real.exp ((1 / 2 : ℝ) ^ 2 / 2) ≤ 2 := by
        have := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 / 2) (by norm_num)
        linarith only [this]
      have h2' : Real.exp ((2 : ℝ) ^ 2 / 2) ≤ 9 := by
        rw [show (2 : ℝ) ^ 2 / 2 = 2 by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
        have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
        nlinarith only [he, Real.exp_pos 1]
      linarith only [h1', h2']
    exact (tendsto_order.mp hadd).2 20 hlt20 |>.mono fun n hn => hn.le
  -- Gaussian integral domination `G_M := (1 / √(2 π)) ∫ (exp(-x/2) + exp(-2 x)) exp(-x^2/2) dx ≤ 20`!
  have hGM_int : MeasureTheory.Integrable (fun x : ℝ => (Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2)) := by
    have h1 : ∀ a : ℝ, MeasureTheory.Integrable (fun x : ℝ => Real.exp (a * x) * Real.exp (-x ^ 2 / 2)) := by
      intro a
      have hrew : (fun x : ℝ => Real.exp (a * x) * Real.exp (-x ^ 2 / 2))
          = fun x : ℝ => Real.exp (a ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (x - a) ^ 2) := by
        ext x; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hrew]
      exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right a).const_mul _
    have hadd := (h1 (-(1 / 2))).add (h1 (-2))
    refine hadd.congr (Filter.Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
  have hGM_le20 : (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, (Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2) ≤ 20 := by
    have heval : ∀ a : ℝ, (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, Real.exp (a * x) * Real.exp (-x ^ 2 / 2) = Real.exp (a ^ 2 / 2) := by
      intro a
      have hrew : (fun x : ℝ => Real.exp (a * x) * Real.exp (-x ^ 2 / 2))
          = fun x : ℝ => Real.exp (a ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (x - a) ^ 2) := by
        ext x; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hrew, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) a,
        integral_gaussian (1 / 2 : ℝ)]
      have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
      rw [hpi]
      have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsq_ne]
    have hsplit : ∫ x : ℝ, (Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2)
        = (∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x) * Real.exp (-x ^ 2 / 2))
          + (∫ x : ℝ, Real.exp (-2 * x) * Real.exp (-x ^ 2 / 2)) := by
      have hint1 : ∀ a : ℝ, MeasureTheory.Integrable (fun x : ℝ => Real.exp (a * x) * Real.exp (-x ^ 2 / 2)) := by
        intro a
        have hrew : (fun x : ℝ => Real.exp (a * x) * Real.exp (-x ^ 2 / 2))
            = fun x : ℝ => Real.exp (a ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (x - a) ^ 2) := by
          ext x; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hrew]
        exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right a).const_mul _
      have hadd := MeasureTheory.integral_add (hint1 (-(1 / 2))) (hint1 (-2))
      rw [← hadd]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    rw [hsplit, mul_add, heval (-(1 / 2)), heval (-2)]
    have h1' : Real.exp ((-(1 / 2 : ℝ)) ^ 2 / 2) ≤ 2 := by
      have := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ (-(1 / 2 : ℝ)) ^ 2 / 2) (by norm_num)
      linarith only [this]
    have h2' : Real.exp ((-2 : ℝ) ^ 2 / 2) ≤ 9 := by
      rw [show (-2 : ℝ) ^ 2 / 2 = 2 by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      nlinarith only [he, Real.exp_pos 1]
    linarith only [h1', h2']
  -- Step 1: Uniform Taylor remainder for `D n (z + ζ)` on `|z.re| ≤ 1/4`, `‖ζ‖ ≤ c / 4`, `0 ≤ c ≤ 1/2`!
  have hTaylor : ∀ n, M n ≤ 20 → ∀ c : ℝ, 0 ≤ c → c ≤ 1 / 2 →
      ∀ z ζ : ℂ, |z.re| ≤ 1 / 4 → ‖ζ‖ ≤ c / 4 → ∀ N : ℕ,
      ‖D n (z + ζ) - ∑ k ∈ Finset.range N, (Dk n k z / (k.factorial : ℂ)) * ζ ^ k‖
        ≤ 40 * c ^ N := by
    intro n hMn c hc0 hc1 z ζ hz hζ N
    have hc1' : c ≤ 1 := by linarith only [hc1]
    have hL_part : ‖L n (z + ζ) - ∑ k ∈ Finset.range N,
          ((∑ ω : Ω n, (w n ω : ℂ) * (-(X n ω : ℂ)) ^ k * Complex.exp (-(1 + z) * (X n ω : ℂ))) / (k.factorial : ℂ)) * ζ ^ k‖
        ≤ 20 * c ^ N := by
      have hrew : L n (z + ζ) - ∑ k ∈ Finset.range N,
            ((∑ ω : Ω n, (w n ω : ℂ) * (-(X n ω : ℂ)) ^ k * Complex.exp (-(1 + z) * (X n ω : ℂ))) / (k.factorial : ℂ)) * ζ ^ k
          = ∑ ω : Ω n, (w n ω : ℂ) * Complex.exp (-(1 + z) * (X n ω : ℂ))
              * (Complex.exp (-ζ * (X n ω : ℂ)) - ∑ k ∈ Finset.range N, (-ζ * (X n ω : ℂ)) ^ k / (k.factorial : ℂ)) := by
        dsimp only [L]
        simp_rw [Finset.sum_div, Finset.sum_mul]
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [mul_sub, mul_assoc, ← Complex.exp_add, Finset.mul_sum]
        congr 1
        · congr 2; ring
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hpow : (-ζ * (X n ω : ℂ)) ^ k = (-(X n ω : ℂ)) ^ k * ζ ^ k := by
            rw [← mul_pow]; congr 1; ring
          rw [hpow]; ring
      rw [hrew]
      calc ‖∑ ω : Ω n, (w n ω : ℂ) * Complex.exp (-(1 + z) * (X n ω : ℂ))
              * (Complex.exp (-ζ * (X n ω : ℂ)) - ∑ k ∈ Finset.range N, (-ζ * (X n ω : ℂ)) ^ k / (k.factorial : ℂ))‖
          ≤ ∑ ω : Ω n, ‖(w n ω : ℂ) * Complex.exp (-(1 + z) * (X n ω : ℂ))
              * (Complex.exp (-ζ * (X n ω : ℂ)) - ∑ k ∈ Finset.range N, (-ζ * (X n ω : ℂ)) ^ k / (k.factorial : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ω : Ω n, w n ω * (c ^ N * (Real.exp (-(1 / 2 : ℝ) * X n ω) + Real.exp (-2 * X n ω))) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn n ω), Complex.norm_exp]
            have hre : (-(1 + z) * (X n ω : ℂ)).re = -(1 + z.re) * X n ω := by simp
            rw [hre]
            have ht := norm_cexp_sub_sum_le hc0 hc1' hζ (X n ω) N
            have h1 := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-(1 + z.re) * X n ω)).le
            have h2 : Real.exp (-(1 + z.re) * X n ω) * (c ^ N * Real.exp (|X n ω| / 4))
                = c ^ N * Real.exp (|X n ω| / 4 - (1 + z.re) * X n ω) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
            rw [h2] at h1
            have h3 := (h1.trans (mul_le_mul_of_nonneg_left (exp_abs_quarter_sub_le hz (X n ω)) (pow_nonneg hc0 N)))
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left h3 (hw_nn n ω)
        _ = c ^ N * M n := by
            dsimp only [M]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        _ ≤ 20 * c ^ N := by nlinarith only [hMn, pow_nonneg hc0 N]
    have hLinf_part : ‖Linf (z + ζ) - ∑ k ∈ Finset.range N,
          (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
            * ∫ x : ℝ, (-(x : ℂ)) ^ k * Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)) / (k.factorial : ℂ) * ζ ^ k‖
        ≤ 20 * c ^ N := by
      have hint_k : ∀ k : ℕ, MeasureTheory.Integrable
          (fun x : ℝ => (-(x : ℂ)) ^ k * Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)) := by
        intro k
        refine MeasureTheory.Integrable.mono' (hGM_int.const_mul (4 ^ k * (k.factorial : ℝ)))
          (by fun_prop : Continuous fun x : ℝ => (-(x : ℂ)) ^ k * Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
        rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2).re = -(1 + z.re) * x - x ^ 2 / 2 := by
          simp [pow_two]
        rw [hre, sub_eq_add_neg, Real.exp_add]
        have hpow : |x| ^ k ≤ 4 ^ k * (k.factorial : ℝ) * Real.exp (|x| / 4) := by
          have h1 := Real.pow_div_factorial_le_exp (|x| / 4) (by positivity) k
          rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
          linarith only [h1]
        have hdom := exp_abs_quarter_sub_le hz x
        calc |x| ^ k * (Real.exp (-(1 + z.re) * x) * Real.exp (-(x ^ 2 / 2)))
            ≤ (4 ^ k * (k.factorial : ℝ) * Real.exp (|x| / 4)) * (Real.exp (-(1 + z.re) * x) * Real.exp (-(x ^ 2 / 2))) :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = 4 ^ k * (k.factorial : ℝ) * (Real.exp (|x| / 4 - (1 + z.re) * x) * Real.exp (-x ^ 2 / 2)) := by
              have h1 : Real.exp (|x| / 4) * Real.exp (-(1 + z.re) * x) = Real.exp (|x| / 4 - (1 + z.re) * x) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
              calc (4 ^ k * (k.factorial : ℝ) * Real.exp (|x| / 4)) * (Real.exp (-(1 + z.re) * x) * Real.exp (-x ^ 2 / 2))
                  = 4 ^ k * (k.factorial : ℝ) * ((Real.exp (|x| / 4) * Real.exp (-(1 + z.re) * x)) * Real.exp (-x ^ 2 / 2)) := by ring
                _ = _ := by rw [h1]
          _ ≤ 4 ^ k * (k.factorial : ℝ) * ((Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2)) := by
              gcongr
      have hint_zζ : MeasureTheory.Integrable (fun x : ℝ => Complex.exp (-(1 + (z + ζ)) * (x : ℂ) - (x : ℂ) ^ 2 / 2)) := by
        have hzζ : |(z + ζ).re| ≤ 3 / 8 := by
          rw [Complex.add_re]
          have hζre : |ζ.re| ≤ 1 / 8 := (Complex.abs_re_le_norm ζ).trans (hζ.trans (by linarith only [hc1]))
          linarith only [abs_add_le z.re ζ.re, hz, hζre]
        refine MeasureTheory.Integrable.mono' hGM_int
          (by fun_prop : Continuous fun x : ℝ => Complex.exp (-(1 + (z + ζ)) * (x : ℂ) - (x : ℂ) ^ 2 / 2)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Complex.norm_exp]
        have hre : (-(1 + (z + ζ)) * (x : ℂ) - (x : ℂ) ^ 2 / 2).re = -(1 + (z + ζ).re) * x - x ^ 2 / 2 := by
          simp [pow_two]
        rw [hre, sub_eq_add_neg, Real.exp_add, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rcases le_total 0 x with hx | hx
        · have h1 : Real.exp (-(1 + (z + ζ).re) * x) ≤ Real.exp (-(1 / 2 : ℝ) * x) :=
            Real.exp_le_exp.mpr (by nlinarith only [(abs_le.mp hzζ).1, hx])
          linarith only [h1, Real.exp_pos (-2 * x)]
        · have h2 : Real.exp (-(1 + (z + ζ).re) * x) ≤ Real.exp (-2 * x) :=
            Real.exp_le_exp.mpr (by nlinarith only [(abs_le.mp hzζ).2, hx])
          linarith only [h2, Real.exp_pos (-(1 / 2 : ℝ) * x)]
      have hrew : Linf (z + ζ) - ∑ k ∈ Finset.range N,
            (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
              * ∫ x : ℝ, (-(x : ℂ)) ^ k * Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)) / (k.factorial : ℂ) * ζ ^ k
          = ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∫ x : ℝ,
              Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)
              * (Complex.exp (-ζ * (x : ℂ)) - ∑ k ∈ Finset.range N, (-ζ * (x : ℂ)) ^ k / (k.factorial : ℂ)) := by
        dsimp only [Linf]
        rw [← gaussian_mgf_complex (z + ζ)]
        have hsum_int : ∑ k ∈ Finset.range N,
              (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
                * ∫ x : ℝ, (-(x : ℂ)) ^ k * Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)) / (k.factorial : ℂ) * ζ ^ k
            = ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∫ x : ℝ,
                ∑ k ∈ Finset.range N, Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2) * ((-ζ * (x : ℂ)) ^ k / (k.factorial : ℂ)) := by
          rw [integral_finset_sum_v3 _ _ (fun k _ => by
            have hfn : (fun x : ℝ => Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2) * ((-ζ * (x : ℂ)) ^ k / (k.factorial : ℂ)))
                = fun x : ℝ => (ζ ^ k / (k.factorial : ℂ)) * ((-(x : ℂ)) ^ k * Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)) := by
              ext x; have hpow : (-ζ * (x : ℂ)) ^ k = (-(x : ℂ)) ^ k * ζ ^ k := by rw [← mul_pow]; congr 1; ring
              rw [hpow]; ring
            rw [hfn]; exact (hint_k k).const_mul _)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hfn : (fun x : ℝ => Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2) * ((-ζ * (x : ℂ)) ^ k / (k.factorial : ℂ)))
              = fun x : ℝ => (ζ ^ k / (k.factorial : ℂ)) * ((-(x : ℂ)) ^ k * Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)) := by
            ext x; have hpow : (-ζ * (x : ℂ)) ^ k = (-(x : ℂ)) ^ k * ζ ^ k := by rw [← mul_pow]; congr 1; ring
            rw [hpow]; ring
          rw [hfn, MeasureTheory.integral_const_mul]; ring
        rw [hsum_int, ← mul_sub, ← MeasureTheory.integral_sub hint_zζ]
        · congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only; rw [mul_sub, ← Complex.exp_add, Finset.mul_sum]; congr 1; congr 1; ring
        · refine integrable_finset_sum_v3 _ _ fun k _ => ?_
          have hfn : (fun x : ℝ => Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2) * ((-ζ * (x : ℂ)) ^ k / (k.factorial : ℂ)))
              = fun x : ℝ => (ζ ^ k / (k.factorial : ℂ)) * ((-(x : ℂ)) ^ k * Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)) := by
            ext x; have hpow : (-ζ * (x : ℂ)) ^ k = (-(x : ℂ)) ^ k * ζ ^ k := by rw [← mul_pow]; congr 1; ring
            rw [hpow]; ring
          rw [hfn]; exact (hint_k k).const_mul _
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi))]
      have hnorm_int : ‖∫ x : ℝ, Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)
            * (Complex.exp (-ζ * (x : ℂ)) - ∑ k ∈ Finset.range N, (-ζ * (x : ℂ)) ^ k / (k.factorial : ℂ))‖
          ≤ ∫ x : ℝ, c ^ N * ((Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2)) := by
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hGM_int.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_exp]
        have hre : (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2).re = -(1 + z.re) * x - x ^ 2 / 2 := by
          simp [pow_two]
        rw [hre, sub_eq_add_neg, Real.exp_add, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
        have ht := norm_cexp_sub_sum_le hc0 hc1' hζ x N
        have hdom := exp_abs_quarter_sub_le hz x
        calc Real.exp (-(1 + z.re) * x) * Real.exp (-x ^ 2 / 2)
              * ‖Complex.exp (-ζ * (x : ℂ)) - ∑ k ∈ Finset.range N, (-ζ * (x : ℂ)) ^ k / (k.factorial : ℂ)‖
            ≤ Real.exp (-(1 + z.re) * x) * Real.exp (-x ^ 2 / 2) * (c ^ N * Real.exp (|x| / 4)) :=
              mul_le_mul_of_nonneg_left ht (by positivity)
          _ = c ^ N * (Real.exp (|x| / 4 - (1 + z.re) * x) * Real.exp (-x ^ 2 / 2)) := by
              have h1 : Real.exp (-(1 + z.re) * x) * Real.exp (|x| / 4) = Real.exp (|x| / 4 - (1 + z.re) * x) := by
                rw [← Real.exp_add]; congr 1; ring
              calc Real.exp (-(1 + z.re) * x) * Real.exp (-x ^ 2 / 2) * (c ^ N * Real.exp (|x| / 4))
                  = c ^ N * ((Real.exp (-(1 + z.re) * x) * Real.exp (|x| / 4)) * Real.exp (-x ^ 2 / 2)) := by ring
                _ = _ := by rw [h1]
          _ ≤ c ^ N * ((Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2)) := by
              gcongr
      calc (1 / Real.sqrt (2 * Real.pi)) * ‖∫ x : ℝ, Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)
              * (Complex.exp (-ζ * (x : ℂ)) - ∑ k ∈ Finset.range N, (-ζ * (x : ℂ)) ^ k / (k.factorial : ℂ))‖
          ≤ (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, c ^ N * ((Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hnorm_int (by positivity)
        _ = c ^ N * ((1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, (Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2)) := by
            rw [MeasureTheory.integral_const_mul]; ring
        _ ≤ c ^ N * 20 := mul_le_mul_of_nonneg_left hGM_le20 (pow_nonneg hc0 N)
        _ = 20 * c ^ N := by ring
    have hsplit : D n (z + ζ) - ∑ k ∈ Finset.range N, (Dk n k z / (k.factorial : ℂ)) * ζ ^ k
        = (L n (z + ζ) - ∑ k ∈ Finset.range N,
            ((∑ ω : Ω n, (w n ω : ℂ) * (-(X n ω : ℂ)) ^ k * Complex.exp (-(1 + z) * (X n ω : ℂ))) / (k.factorial : ℂ)) * ζ ^ k)
          - (Linf (z + ζ) - ∑ k ∈ Finset.range N,
            (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
              * ∫ x : ℝ, (-(x : ℂ)) ^ k * Complex.exp (-(1 + z) * (x : ℂ) - (x : ℂ) ^ 2 / 2)) / (k.factorial : ℂ) * ζ ^ k) := by
      dsimp only [D, Dk]
      simp_rw [sub_div, sub_mul, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith only [hL_part, hLinf_part])
  -- Step 2: Vertical-chain induction proving `D n z → 0` on `0 ≤ z.re ≤ 1/16`, `|z.im| ≤ m / 16` for ALL `m : ℕ`!
  have hD_strip : ∀ m : ℕ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 16 → |z.im| ≤ (m : ℝ) / 16 →
      Tendsto (fun n => D n z) atTop (𝓝 0) := by
    intro m
    induction m with
    | zero =>
      intro z hz0 hz16 hzim
      have him0 : z.im = 0 := abs_nonpos_iff.mp (by simpa using hzim)
      have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
      rw [hz_real]
      have ht_pos : 0 < 1 + z.re := by linarith only [hz0]
      have h1 := (Complex.continuous_ofReal.tendsto _).comp (hlap (1 + z.re) ht_pos)
      have hsub := h1.sub tendsto_const_nhds (b := Complex.exp (((1 + z.re : ℝ) : ℂ) ^ 2 / 2))
      have hlim0 : ((Real.exp ((1 + z.re) ^ 2 / 2) : ℝ) : ℂ) - Complex.exp (((1 + z.re : ℝ) : ℂ) ^ 2 / 2) = 0 := by
        rw [Complex.ofReal_exp]; push_cast; ring
      rw [hlim0] at hsub
      refine hsub.congr fun n => ?_
      dsimp only [Function.comp_def, D, L, Linf]
      rw [Complex.ofReal_sum]
      congr 1
      · refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; congr 2
      · push_cast; rfl
    | succ m ih =>
      -- Show `Dk n k z₀ → 0` for every `z₀` with `z₀.re = 0`, `|z₀.im| ≤ m / 16`, and every `k : ℕ`:
      have hDk_zero : ∀ z₀ : ℂ, z₀.re = 0 → |z₀.im| ≤ (m : ℝ) / 16 → ∀ k : ℕ,
          Tendsto (fun n => Dk n k z₀) atTop (𝓝 0) := by
        intro z₀ hz₀re hz₀im k
        rw [Metric.tendsto_atTop]
        intro ε hε
        -- Pick `δ > 0` such that `16 * (k + 1) * δ ≤ 1` and `2^k * 40 * (4 * (k + 1))^{k + 1} * δ < ε / 2`!
        let Ck : ℝ := 2 ^ k * 40 * (4 * ((k + 1 : ℕ) : ℝ)) ^ (k + 1)
        have hCk_pos : 0 < Ck := by dsimp only [Ck]; positivity
        set δ : ℝ := min (1 / (16 * ((k + 1 : ℕ) : ℝ))) (ε / (4 * Ck))
        have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
        have h16k : 16 * ((k + 1 : ℕ) : ℝ) * δ ≤ 1 := by
          have h1 : δ ≤ 1 / (16 * ((k + 1 : ℕ) : ℝ)) := min_le_left _ _
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 16 * ((k + 1 : ℕ) : ℝ) by positivity)
          rwa [mul_one_div_cancel (by positivity : 16 * ((k + 1 : ℕ) : ℝ) ≠ 0)] at h2
        have hCkδ : Ck * δ < ε / 2 := by
          have h1 : δ ≤ ε / (4 * Ck) := min_le_right _ _
          have h2 := mul_le_mul_of_nonneg_left h1 hCk_pos.le
          have h3 : Ck * (ε / (4 * Ck)) = ε / 4 := by field_simp [hCk_pos.ne']
          linarith only [h2, h3, hε]
        -- Since `fwdDiff k δ (D n) z₀ → 0` as `n → ∞`, pick `N₁` so `M n ≤ 20` and `‖fwdDiff k δ (D n) z₀‖ / δ^k < ε / 2`:
        have hfwd_tend : Tendsto (fun n => fwdDiff k (δ : ℂ) (D n) z₀) atTop (𝓝 0) := by
          unfold fwdDiff
          have hzero_sum : (0 : ℂ) = ∑ j ∈ Finset.range (k + 1), ((-1 : ℂ) ^ (k - j)) * (k.choose j : ℂ) * 0 := by simp
          rw [hzero_sum]
          refine tendsto_finset_sum_v3 _ _ _ fun j hj => ?_
          refine Tendsto.const_mul _ (ih (z₀ + (j : ℂ) * (δ : ℂ)) ?_ ?_ ?_)
          · simp [hz₀re]; positivity
          · simp only [Complex.add_re, hz₀re, zero_add, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
              Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero]
            have hj_le : (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ k + 1)
            nlinarith only [hj_le, h16k, hδ_pos]
          · simpa [Complex.add_im, Complex.mul_im] using hz₀im
        have hev_fwd : ∀ᶠ n in atTop, ‖fwdDiff k (δ : ℂ) (D n) z₀‖ / δ ^ k < ε / 2 := by
          have h1 := (Metric.tendsto_atTop.mp hfwd_tend) ((ε / 2) * δ ^ k) (by positivity)
          rw [Filter.eventually_atTop]
          rcases h1 with ⟨N₀, hN₀⟩
          refine ⟨N₀, fun n hn => ?_⟩
          have hlt := hN₀ n hn
          rw [dist_zero_right] at hlt
          exact (div_lt_iff₀ (pow_pos hδ_pos k)).mpr hlt
        rcases Filter.eventually_atTop.mp (hM_ev.and hev_fwd) with ⟨N₀, hN₀⟩
        refine ⟨N₀, fun n hn => ?_⟩
        rw [dist_zero_right]
        obtain ⟨hMn, hfwd_lt⟩ := hN₀ n hn
        -- Exact algebraic identity: `fwdDiff k δ (fun w => ∑_{r ≤ k} (Dk n r z₀ / r!) (w - z₀)^r) z₀ = Dk n k z₀ * δ^k`!
        let P : ℂ → ℂ := fun w => ∑ r ∈ Finset.range (k + 1), (Dk n r z₀ / (r.factorial : ℂ)) * (w - z₀) ^ r
        have hfwd_P : fwdDiff k (δ : ℂ) P z₀ = Dk n k z₀ * (δ : ℂ) ^ k := by
          unfold fwdDiff P
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single k]
          · have hpull : ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)
                  * (Dk n k z₀ / (k.factorial : ℂ) * (z₀ + (j : ℂ) * (δ : ℂ) - z₀) ^ k)
                = (Dk n k z₀ / (k.factorial : ℂ)) * fwdDiff k (δ : ℂ) (fun w => (w - z₀) ^ k) z₀ := by
              unfold fwdDiff; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [hpull, fwdDiff_pow_sub k k (δ : ℂ) z₀]
            simp only [lt_irrefl, ↓reduceIte]
            have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
            field_simp [hfac_ne]
          · intro r hr hrne
            have hlt : r < k := by have := Finset.mem_range.mp hr; omega
            have hpull : ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)
                  * (Dk n r z₀ / (r.factorial : ℂ) * (z₀ + (j : ℂ) * (δ : ℂ) - z₀) ^ r)
                = (Dk n r z₀ / (r.factorial : ℂ)) * fwdDiff k (δ : ℂ) (fun w => (w - z₀) ^ r) z₀ := by
              unfold fwdDiff; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [hpull, fwdDiff_pow_sub k r (δ : ℂ) z₀]
            simp only [hlt, ↓reduceIte, mul_zero]
          · intro hk_not; exact (hk_not (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
        -- Bound `‖fwdDiff k δ (D n) z₀ - fwdDiff k δ P z₀‖ ≤ Ck * δ^{k + 1}`!
        have hdiff_le : ‖fwdDiff k (δ : ℂ) (D n) z₀ - Dk n k z₀ * (δ : ℂ) ^ k‖ ≤ Ck * δ ^ (k + 1) := by
          rw [← hfwd_P]
          unfold fwdDiff
          rw [← Finset.sum_sub_distrib]
          calc ‖∑ j ∈ Finset.range (k + 1), ((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * D n (z₀ + (j : ℂ) * (δ : ℂ))
                  - (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * P (z₀ + (j : ℂ) * (δ : ℂ)))‖
              ≤ ∑ j ∈ Finset.range (k + 1), ‖(-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)
                  * (D n (z₀ + (j : ℂ) * (δ : ℂ)) - P (z₀ + (j : ℂ) * (δ : ℂ)))‖ := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
                rw [← mul_sub]
            _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (40 * (4 * ((k + 1 : ℕ) : ℝ) * δ) ^ (k + 1)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                have hc_le : 4 * ((k + 1 : ℕ) : ℝ) * δ ≤ 1 / 2 := by linarith only [h16k]
                have hw_norm : ‖(j : ℂ) * (δ : ℂ)‖ ≤ (4 * ((k + 1 : ℕ) : ℝ) * δ) / 4 := by
                  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
                  have hj_le : (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ k + 1)
                  nlinarith only [hj_le, hδ_pos]
                have hT := hTaylor n hMn (4 * ((k + 1 : ℕ) : ℝ) * δ) (by positivity) hc_le z₀ ((j : ℂ) * (δ : ℂ))
                  (by simp [hz₀re]) hw_norm (k + 1)
                simpa only [P, add_sub_cancel_left] using hT
            _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) * (40 * (4 * ((k + 1 : ℕ) : ℝ) * δ) ^ (k + 1)) :=
                (Finset.sum_mul _ _ _).symm
            _ = Ck * δ ^ (k + 1) := by
                have hsum2 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) = (2 : ℝ) ^ k := by
                  exact_mod_cast Nat.sum_range_choose k
                rw [hsum2, mul_pow]; dsimp only [Ck]; ring
        -- Divide by `δ^k`:
        have htri : ‖Dk n k z₀‖ * δ ^ k ≤ ‖fwdDiff k (δ : ℂ) (D n) z₀‖ + ‖fwdDiff k (δ : ℂ) (D n) z₀ - Dk n k z₀ * (δ : ℂ) ^ k‖ := by
          have h1 : ‖Dk n k z₀ * (δ : ℂ) ^ k‖ = ‖Dk n k z₀‖ * δ ^ k := by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
          rw [← h1]
          have h2 := norm_sub_le (fwdDiff k (δ : ℂ) (D n) z₀) (fwdDiff k (δ : ℂ) (D n) z₀ - Dk n k z₀ * (δ : ℂ) ^ k)
          simpa using h2
        have hdiv : ‖Dk n k z₀‖ ≤ ‖fwdDiff k (δ : ℂ) (D n) z₀‖ / δ ^ k + Ck * δ := by
          rw [← mul_le_mul_iff_left₀ (pow_pos hδ_pos k), add_mul, div_mul_cancel₀ _ (pow_pos hδ_pos k).ne']
          have hpow : Ck * δ * δ ^ k = Ck * δ ^ (k + 1) := by rw [pow_succ]; ring
          linarith only [htri, hdiff_le, hpow]
        linarith only [hdiv, hfwd_lt, hCkδ]
      -- Now prove `D n z → 0` for any `z` with `0 ≤ z.re ≤ 1/16`, `|z.im| ≤ (m + 1)/16` by expanding around `z₀ = i * y₀`!
      intro z hz0 hz16 hzim
      set y₀ : ℝ := max (-(m : ℝ) / 16) (min ((m : ℝ) / 16) z.im)
      set z₀ : ℂ := (y₀ : ℂ) * Complex.I
      have hz₀re : z₀.re = 0 := by simp [z₀]
      have hz₀im : |z₀.im| ≤ (m : ℝ) / 16 := by
        simp only [z₀, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        dsimp only [y₀]; rw [abs_le]
        constructor
        · rw [neg_div]; exact le_max_left _ _
        · exact max_le (by linarith only [Nat.cast_nonneg (α := ℝ) m]) (min_le_left _ _)
      have hdist_im : |z.im - y₀| ≤ 1 / 16 := by
        have hlo := (abs_le.mp hzim).1
        have hhi := (abs_le.mp hzim).2
        push_cast at hlo hhi
        dsimp only [y₀]
        rw [abs_le]
        constructor
        · by_cases h1 : z.im ≤ (m : ℝ) / 16
          · rw [min_eq_right h1]
            by_cases h2 : -(m : ℝ) / 16 ≤ z.im
            · rw [max_eq_right h2]; linarith
            · push Not at h2; rw [max_eq_left h2.le]; linarith only [hlo]
          · push Not at h1; rw [min_eq_left h1.le, max_eq_right (by linarith only [Nat.cast_nonneg (α := ℝ) m])]; linarith only [h1]
        · by_cases h1 : z.im ≤ (m : ℝ) / 16
          · rw [min_eq_right h1]
            by_cases h2 : -(m : ℝ) / 16 ≤ z.im
            · rw [max_eq_right h2]; linarith
            · push Not at h2; rw [max_eq_left h2.le]; linarith only [h2]
          · push Not at h1; rw [min_eq_left h1.le, max_eq_right (by linarith only [Nat.cast_nonneg (α := ℝ) m])]; linarith only [hhi]
      have hw_norm : ‖z - z₀‖ ≤ 1 / 8 := by
        have hsq : ‖z - z₀‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hre_eq : (z - z₀).re = z.re := by simp [hz₀re]
          have him_eq : (z - z₀).im = z.im - y₀ := by simp [z₀]
          rw [hre_eq, him_eq]
          have h1 : z.re * z.re ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith only [hz0, hz16]
          have h2 : (z.im - y₀) * (z.im - y₀) ≤ (1 / 16 : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hdist_im 2
            rw [sq_abs] at this; linarith only [this, show (z.im - y₀) ^ 2 = (z.im - y₀) * (z.im - y₀) by ring]
          linarith only [h1, h2, show (1 / 16 : ℝ) ^ 2 + (1 / 16 : ℝ) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 by norm_num]
        nlinarith only [hsq, norm_nonneg (z - z₀)]
      rw [Metric.tendsto_atTop]
      intro ε hε
      -- Choose `N` with `40 * (1/2)^N < ε / 2`!
      have hexN : ∃ N : ℕ, 40 * (1 / 2 : ℝ) ^ N < ε / 2 := by
        have ht : Tendsto (fun N : ℕ => 40 * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 40
        rcases (tendsto_order.mp ht).2 (ε / 2) (by linarith only [hε]) |>.exists with ⟨N, hN⟩
        exact ⟨N, hN⟩
      rcases hexN with ⟨N, hN⟩
      have hsum_tend : Tendsto (fun n => ∑ k ∈ Finset.range N, (Dk n k z₀ / (k.factorial : ℂ)) * (z - z₀) ^ k) atTop (𝓝 0) := by
        have h0 : (0 : ℂ) = ∑ k ∈ Finset.range N, (0 / (k.factorial : ℂ)) * (z - z₀) ^ k := by simp
        rw [h0]
        refine tendsto_finset_sum_v3 _ _ _ fun k _ => ?_
        exact ((hDk_zero z₀ hz₀re hz₀im k).div_const _).mul_const _
      have hev_sum : ∀ᶠ n in atTop, ‖∑ k ∈ Finset.range N, (Dk n k z₀ / (k.factorial : ℂ)) * (z - z₀) ^ k‖ < ε / 2 := by
        rcases (Metric.tendsto_atTop.mp hsum_tend) (ε / 2) (by linarith only [hε]) with ⟨N₁, hN₁⟩
        exact Filter.eventually_atTop.mpr ⟨N₁, fun n hn => by simpa [dist_zero_right] using hN₁ n hn⟩
      rcases Filter.eventually_atTop.mp (hM_ev.and hev_sum) with ⟨N₁, hN₁⟩
      refine ⟨N₁, fun n hn => ?_⟩
      rw [dist_zero_right]
      obtain ⟨hMn, hsum_lt⟩ := hN₁ n hn
      have hT := hTaylor n hMn (1 / 2) (by norm_num) le_rfl z₀ (z - z₀) (by simp [hz₀re]) (by linarith only [hw_norm]) N
      rw [add_sub_cancel] at hT
      have htri := norm_le_norm_sub_add (D n z) (∑ k ∈ Finset.range N, (Dk n k z₀ / (k.factorial : ℂ)) * (z - z₀) ^ k)
      linarith only [htri, hT, hsum_lt, hN]
  -- Corollary of Step 2: `D n (I * ξ) → 0` for EVERY `ξ : ℝ`!
  have hD_imag : ∀ ξ : ℝ, Tendsto (fun n => D n (Complex.I * (ξ : ℂ))) atTop (𝓝 0) := by
    intro ξ
    set m := Nat.ceil (16 * |ξ|)
    refine hD_strip m (Complex.I * (ξ : ℂ)) (by simp) (by simp) ?_
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    have hle : 16 * |ξ| ≤ (m : ℝ) := Nat.le_ceil (16 * |ξ|)
    linarith only [hle]
  -- Step 3: Gaussian smoothing convergence `E_n[exp(-(X_n - μ)^2 / (2 τ^2))] → E_Z[exp(-(Z - μ)^2 / (2 τ^2))]`!
  have hgauss_conv : ∀ (μ τ : ℝ), 0 < τ →
      Tendsto (fun n => ∑ ω : Ω n, w n ω * Real.exp (-(X n ω - μ) ^ 2 / (2 * τ ^ 2))) atTop
        (𝓝 ((1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) * Real.exp (-x ^ 2 / 2))) := by
    intro μ τ hτ
    -- Exact Fourier representation of `E_n[exp(-(X_n - μ)^2 / (2 τ^2))] - E_Z[exp(-(Z - μ)^2 / (2 τ^2))]` via `D n (I * ξ)`!
    have hpt_id : ∀ x : ℝ, (Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) : ℂ)
        = (Real.exp (μ + τ ^ 2 / 2) * (τ / Real.sqrt (2 * Real.pi)) : ℝ)
            * ∫ ξ : ℝ, Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
                + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * Complex.exp (-(1 + Complex.I * (ξ : ℂ)) * (x : ℂ)) := by
      intro x
      have hf := gaussian_fourier_id hτ (x - (μ + τ ^ 2))
      have hscale : (Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) : ℂ)
          = (Real.exp (μ + τ ^ 2 / 2) : ℂ) * (Real.exp (-x) : ℂ) * (Real.exp (-(x - (μ + τ ^ 2)) ^ 2 / (2 * τ ^ 2)) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
        congr 2; field_simp [hτ.ne']; ring
      rw [hscale, ← hf]
      have hrew : (fun ξ : ℝ => Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
            + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * Complex.exp (-(1 + Complex.I * (ξ : ℂ)) * (x : ℂ)))
          = fun ξ : ℝ => (Real.exp (-x) : ℂ) * Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
              - Complex.I * (ξ : ℂ) * ((x - (μ + τ ^ 2) : ℝ) : ℂ)) := by
        ext ξ; rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hrew, MeasureTheory.integral_const_mul]
      push_cast; ring
    have hdiff_id : ∀ n,
        ((∑ ω : Ω n, w n ω * Real.exp (-(X n ω - μ) ^ 2 / (2 * τ ^ 2)) : ℝ) : ℂ)
          - (((1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)
        = (Real.exp (μ + τ ^ 2 / 2) * (τ / Real.sqrt (2 * Real.pi)) : ℝ)
            * ∫ ξ : ℝ, Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
                + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * D n (Complex.I * (ξ : ℂ)) := by
      intro n
      have hL_id : ((∑ ω : Ω n, w n ω * Real.exp (-(X n ω - μ) ^ 2 / (2 * τ ^ 2)) : ℝ) : ℂ)
          = (Real.exp (μ + τ ^ 2 / 2) * (τ / Real.sqrt (2 * Real.pi)) : ℝ)
              * ∫ ξ : ℝ, Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
                  + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * L n (Complex.I * (ξ : ℂ)) := by
        rw [Complex.ofReal_sum]
        have hterm : ∀ ω : Ω n, ((w n ω * Real.exp (-(X n ω - μ) ^ 2 / (2 * τ ^ 2)) : ℝ) : ℂ)
            = (Real.exp (μ + τ ^ 2 / 2) * (τ / Real.sqrt (2 * Real.pi)) : ℝ)
                * ∫ ξ : ℝ, (w n ω : ℂ) * (Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
                    + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * Complex.exp (-(1 + Complex.I * (ξ : ℂ)) * (X n ω : ℂ))) := by
          intro ω; rw [Complex.ofReal_mul, hpt_id (X n ω), MeasureTheory.integral_const_mul]; ring
        rw [Finset.sum_congr rfl fun ω _ => hterm ω, ← Finset.mul_sum]
        congr 1
        rw [← integral_finset_sum_v3]
        · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only [L]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        · intro ω _
          refine MeasureTheory.Integrable.mono'
            ((integrable_exp_neg_mul_sq (show 0 < τ ^ 2 / 2 by positivity)).const_mul (|w n ω| * Real.exp (-X n ω)))
            (by fun_prop : Continuous fun ξ : ℝ => (w n ω : ℂ) * (Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
              + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * Complex.exp (-(1 + Complex.I * (ξ : ℂ)) * (X n ω : ℂ)))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ξ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.norm_exp]
          have hre1 : (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)).re = -(τ ^ 2 / 2) * ξ ^ 2 := by
            simp [pow_two]
          have hre2 : (-(1 + Complex.I * (ξ : ℂ)) * (X n ω : ℂ)).re = -X n ω := by simp
          rw [hre1, hre2]; ring_nf; exact le_rfl
      -- Same identity for the Gaussian integral via Fubini (`MeasureTheory.integral_integral_swap`)!
      have hZ_id : (((1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)
          = (Real.exp (μ + τ ^ 2 / 2) * (τ / Real.sqrt (2 * Real.pi)) : ℝ)
              * ∫ ξ : ℝ, Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
                  + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * Linf (Complex.I * (ξ : ℂ)) := by
        -- Direct algebraic calculation of BOTH sides without Fubini!
        -- LHS: `∫ exp(-(x - μ)^2/(2 τ^2) - x^2/2) dx = √(2 π τ^2 / (1 + τ^2)) * exp(-μ^2 / (2 (1 + τ^2)))`!
        -- RHS: `Linf(I ξ) = exp((1 + I ξ)^2 / 2) = exp(1/2 + I ξ - ξ^2/2)`,
        -- so integrand is `exp(1/2) * exp(-((1 + τ^2)/2) ξ^2 + I ξ (1 + μ + τ^2))`!
        -- By `gaussian_fourier_id` with `τ' = √(1 + τ^2)` and `a = -(1 + μ + τ^2)`, RHS evaluates to the EXACT SAME closed form!
        have hτ1 : 0 < Real.sqrt (1 + τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hLHS_val : (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) * Real.exp (-x ^ 2 / 2)
            = (τ / Real.sqrt (1 + τ ^ 2)) * Real.exp (-μ ^ 2 / (2 * (1 + τ ^ 2))) := by
          have hrew : (fun x : ℝ => Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) * Real.exp (-x ^ 2 / 2))
              = fun x : ℝ => Real.exp (-μ ^ 2 / (2 * (1 + τ ^ 2)))
                  * Real.exp (-((1 + τ ^ 2) / (2 * τ ^ 2)) * (x - μ / (1 + τ ^ 2)) ^ 2) := by
            ext x; rw [← Real.exp_add, ← Real.exp_add]
            congr 1; field_simp [hτ.ne', (show 1 + τ ^ 2 ≠ 0 by positivity)]; ring
          rw [hrew, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_sub_right_eq_self (fun x : ℝ => Real.exp (-((1 + τ ^ 2) / (2 * τ ^ 2)) * x ^ 2)) _,
            integral_gaussian ((1 + τ ^ 2) / (2 * τ ^ 2))]
          have hsq : Real.sqrt (Real.pi / ((1 + τ ^ 2) / (2 * τ ^ 2)))
              = Real.sqrt (2 * Real.pi) * (τ / Real.sqrt (1 + τ ^ 2)) := by
            rw [show Real.pi / ((1 + τ ^ 2) / (2 * τ ^ 2)) = (2 * Real.pi) * (τ ^ 2 / (1 + τ ^ 2)) by
              field_simp [hτ.ne', (show 1 + τ ^ 2 ≠ 0 by positivity)],
              Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg τ), Real.sqrt_sq hτ.le]
          rw [hsq]
          have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hsq_ne, hτ1.ne']
        have hRHS_val : (Real.exp (μ + τ ^ 2 / 2) * (τ / Real.sqrt (2 * Real.pi)) : ℝ)
              * ∫ ξ : ℝ, Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
                  + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * Linf (Complex.I * (ξ : ℂ))
            = (((τ / Real.sqrt (1 + τ ^ 2)) * Real.exp (-μ ^ 2 / (2 * (1 + τ ^ 2))) : ℝ) : ℂ) := by
          have hf := gaussian_fourier_id hτ1 (-(1 + μ + τ ^ 2))
          have hrew : (fun ξ : ℝ => Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
                + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * Linf (Complex.I * (ξ : ℂ)))
              = fun ξ : ℝ => (Real.exp (1 / 2) : ℂ) * Complex.exp (-(((Real.sqrt (1 + τ ^ 2)) ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
                  - Complex.I * (ξ : ℂ) * ((-(1 + μ + τ ^ 2) : ℝ) : ℂ)) := by
            ext ξ; dsimp only [Linf]; rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add, Real.sq_sqrt (by positivity)]
            congr 1; push_cast
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            linear_combination ((ξ : ℂ) ^ 2 / 2) * hI2
          rw [hrew, MeasureTheory.integral_const_mul]
          have hint_eq : ∫ ξ : ℝ, Complex.exp (-(((Real.sqrt (1 + τ ^ 2)) ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
                - Complex.I * (ξ : ℂ) * ((-(1 + μ + τ ^ 2) : ℝ) : ℂ))
              = ((Real.sqrt (2 * Real.pi) / Real.sqrt (1 + τ ^ 2) : ℝ) : ℂ)
                  * (Real.exp (-(-(1 + μ + τ ^ 2)) ^ 2 / (2 * (Real.sqrt (1 + τ ^ 2)) ^ 2)) : ℂ) := by
            have hne : ((Real.sqrt (1 + τ ^ 2) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (by positivity)
            apply mul_left_cancel₀ hne
            rw [hf, ← mul_assoc, ← Complex.ofReal_mul]
            have h1 : Real.sqrt (1 + τ ^ 2) / Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) / Real.sqrt (1 + τ ^ 2)) = 1 := by
              have hsq_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
              field_simp [hτ1.ne', hsq_pos.ne']
            rw [h1, Complex.ofReal_one, one_mul]
          rw [hint_eq, Real.sq_sqrt (by positivity)]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have hexp_eq : Real.exp (μ + τ ^ 2 / 2) * Real.exp (1 / 2) * Real.exp (-(-(1 + μ + τ ^ 2)) ^ 2 / (2 * (1 + τ ^ 2)))
              = Real.exp (-μ ^ 2 / (2 * (1 + τ ^ 2))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1
            field_simp [(show 1 + τ ^ 2 ≠ 0 by positivity)]; ring
          calc Real.exp (μ + τ ^ 2 / 2) * (τ / Real.sqrt (2 * Real.pi))
                * (Real.exp (1 / 2) * (Real.sqrt (2 * Real.pi) / Real.sqrt (1 + τ ^ 2)
                    * Real.exp (-(-(1 + μ + τ ^ 2)) ^ 2 / (2 * (1 + τ ^ 2)))))
              = (τ / Real.sqrt (1 + τ ^ 2)) * (Real.exp (μ + τ ^ 2 / 2) * Real.exp (1 / 2)
                  * Real.exp (-(-(1 + μ + τ ^ 2)) ^ 2 / (2 * (1 + τ ^ 2)))) := by field_simp [hsq_ne, hτ1.ne']
            _ = (τ / Real.sqrt (1 + τ ^ 2)) * Real.exp (-μ ^ 2 / (2 * (1 + τ ^ 2))) := by rw [hexp_eq]
        rw [hLHS_val, hRHS_val]
      rw [hL_id, hZ_id, ← mul_sub]
      congr 1
      have hint_L : MeasureTheory.Integrable (fun ξ : ℝ => Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
            + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * L n (Complex.I * (ξ : ℂ))) := by
        refine MeasureTheory.Integrable.mono'
          ((integrable_exp_neg_mul_sq (show 0 < τ ^ 2 / 2 by positivity)).const_mul (∑ ω : Ω n, w n ω * Real.exp (-X n ω)))
          (by fun_prop : Continuous fun ξ : ℝ => Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
            + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * L n (Complex.I * (ξ : ℂ))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => ?_)
        rw [norm_mul, Complex.norm_exp]
        have hre : (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)).re = -(τ ^ 2 / 2) * ξ ^ 2 := by
          simp [pow_two]
        rw [hre]
        have hL_bd : ‖L n (Complex.I * (ξ : ℂ))‖ ≤ ∑ ω : Ω n, w n ω * Real.exp (-X n ω) := by
          dsimp only [L]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn n ω), Complex.norm_exp]
          have hre2 : (-(1 + Complex.I * (ξ : ℂ)) * (X n ω : ℂ)).re = -X n ω := by simp
          rw [hre2]
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hL_bd (Real.exp_pos _).le
      have hint_Linf : MeasureTheory.Integrable (fun ξ : ℝ => Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
            + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * Linf (Complex.I * (ξ : ℂ))) := by
        refine MeasureTheory.Integrable.mono'
          ((integrable_exp_neg_mul_sq (show 0 < τ ^ 2 / 2 by positivity)).const_mul (Real.exp (1 / 2)))
          (by fun_prop : Continuous fun ξ : ℝ => Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
            + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * Linf (Complex.I * (ξ : ℂ))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => ?_)
        rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
        have hre1 : (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)).re = -(τ ^ 2 / 2) * ξ ^ 2 := by
          simp [pow_two]
        have hre2 : ((1 + Complex.I * (ξ : ℂ)) ^ 2 / 2).re = 1 / 2 - ξ ^ 2 / 2 := by
          simp [pow_two]; ring
        rw [hre1, hre2, mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [sq_nonneg ξ])) (Real.exp_pos _).le
      rw [← MeasureTheory.integral_sub hint_L hint_Linf]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp only [D]; ring)
    -- Apply Dominated Convergence to `∫ exp(-(τ^2/2) ξ^2 + I ξ (μ + τ^2)) * D n (I ξ) dξ → 0`!
    have hD_bd_ev : ∀ᶠ n in atTop, ∀ ξ : ℝ, ‖D n (Complex.I * (ξ : ℂ))‖ ≤ 30 := by
      refine hM_ev.mono fun n hMn ξ => ?_
      have hL_bd : ‖L n (Complex.I * (ξ : ℂ))‖ ≤ 20 := by
        dsimp only [L]
        calc ‖∑ ω : Ω n, (w n ω : ℂ) * Complex.exp (-(1 + Complex.I * (ξ : ℂ)) * (X n ω : ℂ))‖
            ≤ ∑ ω : Ω n, w n ω * Real.exp (-X n ω) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn n ω), Complex.norm_exp]
              have hre : (-(1 + Complex.I * (ξ : ℂ)) * (X n ω : ℂ)).re = -X n ω := by simp
              rw [hre]
          _ ≤ M n := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (by
              rcases le_total 0 (X n ω) with hx | hx
              · linarith only [Real.exp_le_exp.mpr (show -X n ω ≤ -(1 / 2 : ℝ) * X n ω by linarith only [hx]), Real.exp_pos (-2 * X n ω)]
              · linarith only [Real.exp_le_exp.mpr (show -X n ω ≤ -2 * X n ω by linarith only [hx]), Real.exp_pos (-(1 / 2 : ℝ) * X n ω)]) (hw_nn n ω)
          _ ≤ 20 := hMn
      have hLinf_bd : ‖Linf (Complex.I * (ξ : ℂ))‖ ≤ 10 := by
        dsimp only [Linf]; rw [Complex.norm_exp]
        have hre : ((1 + Complex.I * (ξ : ℂ)) ^ 2 / 2).re = 1 / 2 - ξ ^ 2 / 2 := by simp [pow_two]; ring
        rw [hre]
        calc Real.exp (1 / 2 - ξ ^ 2 / 2) ≤ Real.exp (1 / 2) :=
              Real.exp_le_exp.mpr (by linarith only [sq_nonneg ξ])
          _ ≤ 10 := by
              have := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
              linarith only [this]
      exact (norm_sub_le _ _).trans (by linarith only [hL_bd, hLinf_bd])
    have hint_tend : Tendsto (fun n => ∫ ξ : ℝ, Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
          + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * D n (Complex.I * (ξ : ℂ))) atTop (𝓝 0) := by
      have h0 : (0 : ℂ) = ∫ _ξ : ℝ, (0 : ℂ) := by simp
      rw [h0]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun ξ : ℝ => 30 * Real.exp (-(τ ^ 2 / 2) * ξ ^ 2))
        (Filter.Eventually.of_forall fun n =>
          (by fun_prop : Continuous fun ξ : ℝ => Complex.exp (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2
            + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)) * D n (Complex.I * (ξ : ℂ))).aestronglyMeasurable)
        (hD_bd_ev.mono fun n hn => Filter.Eventually.of_forall fun ξ => ?_)
        ((integrable_exp_neg_mul_sq (show 0 < τ ^ 2 / 2 by positivity)).const_mul 30)
        (Filter.Eventually.of_forall fun ξ => by simpa using (hD_imag ξ).const_mul _)
      rw [norm_mul, Complex.norm_exp]
      have hre : (-((τ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2 + Complex.I * (ξ : ℂ) * ((μ + τ ^ 2 : ℝ) : ℂ)).re = -(τ ^ 2 / 2) * ξ ^ 2 := by
        simp [pow_two]
      rw [hre, mul_comm]; exact mul_le_mul_of_nonneg_right (hn ξ) (Real.exp_pos _).le
    have hdiff_tend : Tendsto (fun n => ((∑ ω : Ω n, w n ω * Real.exp (-(X n ω - μ) ^ 2 / (2 * τ ^ 2)) : ℝ) : ℂ)
          - (((1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      simpa only [hdiff_id, mul_zero] using hint_tend.const_mul _
    rw [Metric.tendsto_atTop] at hdiff_tend ⊢
    intro ε hε
    rcases hdiff_tend ε hε with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun n hn => ?_⟩
    have hlt := hN₀ n hn
    rw [dist_zero_right, ← Complex.ofReal_sub, Complex.norm_real] at hlt
    simpa [Real.dist_eq] using hlt
  -- Step 4: Uniform finite Riemann-sum Gaussian sandwich of `1_{(-∞, h]}`!
  -- Define Gaussian kernel convolution `φ a b τ x = (1 / (τ √(2 π))) ∫_{a}^{b} exp(-(x - μ)^2 / (2 τ^2)) dμ`
  -- and its `K`-point Riemann sum `g a b τ K x`:
  let gSum : ℝ → ℝ → ℝ → ℕ → ℝ → ℝ := fun a b τ K x =>
    (((b - a) / (K : ℝ)) / (τ * Real.sqrt (2 * Real.pi)))
      * ∑ j ∈ Finset.range K, Real.exp (-(x - (a + (j : ℝ) * ((b - a) / (K : ℝ)))) ^ 2 / (2 * τ ^ 2))
  have hgSum_conv : ∀ (a b τ : ℝ) (K : ℕ), 0 < τ →
      Tendsto (fun n => ∑ ω : Ω n, w n ω * gSum a b τ K (X n ω)) atTop
        (𝓝 ((1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, gSum a b τ K x * Real.exp (-x ^ 2 / 2))) := by
    intro a b τ K hτ
    have h1 : ∀ n, ∑ ω : Ω n, w n ω * gSum a b τ K (X n ω)
        = (((b - a) / (K : ℝ)) / (τ * Real.sqrt (2 * Real.pi)))
            * ∑ j ∈ Finset.range K, ∑ ω : Ω n, w n ω * Real.exp (-(X n ω - (a + (j : ℝ) * ((b - a) / (K : ℝ)))) ^ 2 / (2 * τ ^ 2)) := by
      intro n; dsimp only [gSum]
      simp_rw [← mul_assoc, mul_comm (w n _), mul_assoc, ← Finset.mul_sum]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ => by ring
    have h2 : (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, gSum a b τ K x * Real.exp (-x ^ 2 / 2)
        = (((b - a) / (K : ℝ)) / (τ * Real.sqrt (2 * Real.pi)))
            * ∑ j ∈ Finset.range K, (1 / Real.sqrt (2 * Real.pi))
                * ∫ x : ℝ, Real.exp (-(x - (a + (j : ℝ) * ((b - a) / (K : ℝ)))) ^ 2 / (2 * τ ^ 2)) * Real.exp (-x ^ 2 / 2) := by
      dsimp only [gSum]
      simp_rw [mul_assoc, MeasureTheory.integral_const_mul, Finset.sum_mul]
      rw [integral_finset_sum_v3]
      · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · intro j _
        refine MeasureTheory.Integrable.mono' (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
          (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        have h1 : Real.exp (-(x - (a + (j : ℝ) * ((b - a) / (K : ℝ)))) ^ 2 / (2 * τ ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
        nlinarith only [h1, Real.exp_pos (-x ^ 2 / 2)]
    simp_rw [h1]; rw [h2]
    exact (tendsto_finset_sum_v3 _ _ _ fun j _ => hgauss_conv _ τ hτ).const_mul _
  -- Uniform approximation of `gSum a b τ K x` to `φ a b τ x := (1 / (τ √(2 π))) ∫_a^b exp(-(x - μ)^2 / (2 τ^2)) dμ`:
  have hgSum_approx : ∀ (a b τ : ℝ) (K : ℕ), a ≤ b → 0 < τ → 1 ≤ K → ∀ x : ℝ,
      |gSum a b τ K x - (1 / (τ * Real.sqrt (2 * Real.pi))) * ∫ μ in a..b, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))|
        ≤ (b - a) ^ 2 / ((K : ℝ) * τ ^ 2) := by
    intro a b τ K hab hτ hK x
    set δ := (b - a) / (K : ℝ)
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hδ_nn : 0 ≤ δ := div_nonneg (by linarith only [hab]) hK_pos.le
    -- Lipschitz constant of `μ ↦ exp(-(x - μ)^2 / (2 τ^2))` is `≤ 1 / τ` (since `|t e^{-t^2/2}| ≤ 1` for all `t`)!
    have hlip : ∀ μ₁ μ₂ : ℝ, |Real.exp (-(x - μ₁) ^ 2 / (2 * τ ^ 2)) - Real.exp (-(x - μ₂) ^ 2 / (2 * τ ^ 2))|
        ≤ (1 / τ) * |μ₁ - μ₂| := by
      intro μ₁ μ₂
      let f : ℝ → ℝ := fun μ => Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))
      have hd : ∀ μ : ℝ, HasDerivAt f (((x - μ) / τ ^ 2) * Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))) μ := by
        intro μ
        have h1 : HasDerivAt (fun t : ℝ => -(x - t) ^ 2 / (2 * τ ^ 2)) ((x - μ) / τ ^ 2) μ := by
          have ha : HasDerivAt (fun t : ℝ => x - t) (-1) μ := by
            have h0 := (hasDerivAt_const μ x).sub (hasDerivAt_id' μ)
            simpa only [Pi.sub_def, zero_sub] using h0
          have hb := (ha.pow 2).neg.div_const (2 * τ ^ 2)
          convert hb using 1; field_simp [hτ.ne']; ring
        have h2 := h1.exp
        convert h2 using 1; ring
      have hbd : ∀ μ : ℝ, ‖((x - μ) / τ ^ 2) * Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))‖ ≤ 1 / τ := by
        intro μ
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hτ), abs_of_pos (Real.exp_pos _)]
        set t := |x - μ| / τ
        have ht_nn : 0 ≤ t := by positivity
        have ht_exp : t * Real.exp (-t ^ 2 / 2) ≤ 1 := by
          have h1 : 1 + t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by linarith only [Real.add_one_le_exp (t ^ 2 / 2)]
          have h2 : t ≤ 1 + t ^ 2 / 2 := by nlinarith only [sq_nonneg (t - 1)]
          rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          linarith only [h1, h2]
        have hrew : |x - μ| / τ ^ 2 * Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) = (1 / τ) * (t * Real.exp (-t ^ 2 / 2)) := by
          dsimp only [t]; rw [div_pow, sq_abs]; field_simp [hτ.ne']
        rw [hrew]; nlinarith only [ht_exp, show 0 < 1 / τ by positivity]
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (s := Set.univ) (C := 1 / τ)
        (fun μ _ => (hd μ).hasDerivWithinAt) (fun μ _ => hbd μ) convex_univ (Set.mem_univ μ₂) (Set.mem_univ μ₁)
      simpa [Real.norm_eq_abs, f] using h
    -- Split `∫_a^b = ∑_{j=0}^{K-1} ∫_{a + j δ}^{a + (j+1) δ}`!
    have hint_split : ∫ μ in a..b, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))
        = ∑ j ∈ Finset.range K, ∫ μ in (a + (j : ℝ) * δ)..(a + ((j + 1 : ℕ) : ℝ) * δ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) := by
      have hgen : ∀ m : ℕ, ∫ μ in a..(a + (m : ℝ) * δ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))
          = ∑ j ∈ Finset.range m, ∫ μ in (a + (j : ℝ) * δ)..(a + ((j + 1 : ℕ) : ℝ) * δ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih, intervalIntegral.integral_add_adjacent_intervals
            ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      have hb_eq : a + (K : ℝ) * δ = b := by dsimp only [δ]; field_simp [hK_pos.ne']; ring
      rw [← hb_eq]; exact hgen K
    rw [hint_split]
    dsimp only [gSum]
    have hrew : (δ / (τ * Real.sqrt (2 * Real.pi))) * ∑ j ∈ Finset.range K, Real.exp (-(x - (a + (j : ℝ) * δ)) ^ 2 / (2 * τ ^ 2))
          - (1 / (τ * Real.sqrt (2 * Real.pi))) * ∑ j ∈ Finset.range K, ∫ μ in (a + (j : ℝ) * δ)..(a + ((j + 1 : ℕ) : ℝ) * δ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))
        = (1 / (τ * Real.sqrt (2 * Real.pi))) * ∑ j ∈ Finset.range K,
            (δ * Real.exp (-(x - (a + (j : ℝ) * δ)) ^ 2 / (2 * τ ^ 2))
              - ∫ μ in (a + (j : ℝ) * δ)..(a + ((j + 1 : ℕ) : ℝ) * δ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / (τ * Real.sqrt (2 * Real.pi)))]
    have hstep : ∀ j ∈ Finset.range K,
        |δ * Real.exp (-(x - (a + (j : ℝ) * δ)) ^ 2 / (2 * τ ^ 2))
          - ∫ μ in (a + (j : ℝ) * δ)..(a + ((j + 1 : ℕ) : ℝ) * δ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))|
          ≤ (1 / τ) * δ ^ 2 := by
      intro j _
      set u0 := a + (j : ℝ) * δ
      set u1 := a + ((j + 1 : ℕ) : ℝ) * δ
      have hu01 : u0 ≤ u1 := by dsimp only [u0, u1]; push_cast; linarith only [hδ_nn]
      have hlen : u1 - u0 = δ := by dsimp only [u0, u1]; push_cast; ring
      have hconst : δ * Real.exp (-(x - u0) ^ 2 / (2 * τ ^ 2)) = ∫ _ in u0..u1, Real.exp (-(x - u0) ^ 2 / (2 * τ ^ 2)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := u0) (b := u1) (C := (1 / τ) * δ)
        (f := fun μ => Real.exp (-(x - u0) ^ 2 / (2 * τ ^ 2)) - Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))) fun μ hμ => by
          rw [Set.uIoc_of_le hu01] at hμ
          have hdist : |u0 - μ| ≤ δ := by
            rw [abs_of_nonpos (by linarith only [hμ.1])]; linarith only [hμ.2, hlen]
          simpa [Real.norm_eq_abs] using (hlip u0 μ).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
      rw [Real.norm_eq_abs, hlen, abs_of_nonneg hδ_nn] at h1
      linarith only [h1, show (1 / τ) * δ * δ = (1 / τ) * δ ^ 2 by ring]
    have hsum_le : |∑ j ∈ Finset.range K, (δ * Real.exp (-(x - (a + (j : ℝ) * δ)) ^ 2 / (2 * τ ^ 2))
          - ∫ μ in (a + (j : ℝ) * δ)..(a + ((j + 1 : ℕ) : ℝ) * δ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)))|
        ≤ (K : ℝ) * ((1 / τ) * δ ^ 2) := by
      calc _ ≤ ∑ j ∈ Finset.range K, |δ * Real.exp (-(x - (a + (j : ℝ) * δ)) ^ 2 / (2 * τ ^ 2))
                - ∫ μ in (a + (j : ℝ) * δ)..(a + ((j + 1 : ℕ) : ℝ) * δ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range K, ((1 / τ) * δ ^ 2) := Finset.sum_le_sum hstep
        _ = (K : ℝ) * ((1 / τ) * δ ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsq2pi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; linarith only [Real.pi_gt_three]
    calc (1 / (τ * Real.sqrt (2 * Real.pi))) * |∑ j ∈ Finset.range K, _|
        ≤ (1 / (τ * 1)) * ((K : ℝ) * ((1 / τ) * δ ^ 2)) :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hsq2pi, hτ])) hsum_le (abs_nonneg _) (by positivity)
      _ = (b - a) ^ 2 / ((K : ℝ) * τ ^ 2) := by dsimp only [δ]; field_simp [hτ.ne', hK_pos.ne']
  -- Pointwise bounds on `φ a b τ x = (1 / (τ √(2 π))) ∫_a^b exp(-(x - μ)^2 / (2 τ^2)) dμ`:
  have hphi_bounds : ∀ (a b τ : ℝ), a ≤ b → 0 < τ → ∀ x : ℝ,
      (0 ≤ (1 / (τ * Real.sqrt (2 * Real.pi))) * ∫ μ in a..b, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))) ∧
      ((1 / (τ * Real.sqrt (2 * Real.pi))) * ∫ μ in a..b, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) ≤ 1) ∧
      (∀ L : ℝ, 1 ≤ L → a + L * τ ≤ x → x ≤ b - L * τ →
        1 - 2 * Real.exp (-L ^ 2 / 2) ≤ (1 / (τ * Real.sqrt (2 * Real.pi))) * ∫ μ in a..b, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))) ∧
      (∀ L : ℝ, 1 ≤ L → (x ≤ a - L * τ ∨ b + L * τ ≤ x) →
        (1 / (τ * Real.sqrt (2 * Real.pi))) * ∫ μ in a..b, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) ≤ 2 * Real.exp (-L ^ 2 / 2)) := by
    intro a b τ hab hτ x
    -- Full integral `∫ μ, exp(-(x - μ)^2 / (2 τ^2)) = τ √(2 π)`!
    have hfull : ∫ μ : ℝ, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) = τ * Real.sqrt (2 * Real.pi) := by
      have hrew : (fun μ : ℝ => Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)))
          = fun μ : ℝ => Real.exp (-(1 / (2 * τ ^ 2)) * (μ - x) ^ 2) := by ext μ; congr 1; ring
      rw [hrew, MeasureTheory.integral_sub_right_eq_self (fun μ : ℝ => Real.exp (-(1 / (2 * τ ^ 2)) * μ ^ 2)) x,
        integral_gaussian (1 / (2 * τ ^ 2))]
      rw [show Real.pi / (1 / (2 * τ ^ 2)) = τ ^ 2 * (2 * Real.pi) by field_simp [hτ.ne'],
        Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ.le]
    have hint_f : MeasureTheory.Integrable (fun μ : ℝ => Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))) := by
      have hrew : (fun μ : ℝ => Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)))
          = fun μ : ℝ => Real.exp (-(1 / (2 * τ ^ 2)) * (μ - x) ^ 2) := by ext μ; congr 1; ring
      rw [hrew]; exact (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right x
    have htail_ray : ∀ L : ℝ, 1 ≤ L →
        (1 / (τ * Real.sqrt (2 * Real.pi))) * ∫ μ in Set.Ioi (x + L * τ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) ≤ Real.exp (-L ^ 2 / 2) ∧
        (1 / (τ * Real.sqrt (2 * Real.pi))) * ∫ μ in Set.Iic (x - L * τ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) ≤ Real.exp (-L ^ 2 / 2) := by
      intro L hL
      have h1 : ∫ μ in Set.Ioi (x + L * τ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) ≤ τ * Real.exp (-L ^ 2 / 2) := by
        -- For `μ > x + L τ`, `-(x - μ)^2 / (2 τ^2) ≤ L^2 / 2 - (L / τ) (μ - x)`!
        let dom : ℝ → ℝ := fun μ => Real.exp (L ^ 2 / 2 + (L / τ) * x) * Real.exp (-(L / τ) * μ)
        have hdom_int : MeasureTheory.IntegrableOn dom (Set.Ioi (x + L * τ)) :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity) : -(L / τ) < 0) (x + L * τ)).const_mul _
        have hle : ∫ μ in Set.Ioi (x + L * τ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))
            ≤ ∫ μ in Set.Ioi (x + L * τ), dom μ := by
          refine MeasureTheory.setIntegral_mono_on hint_f.integrableOn hdom_int measurableSet_Ioi fun μ hμ => ?_
          dsimp only [dom]; rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hsq : 0 ≤ ((μ - x) / τ - L) ^ 2 / 2 := by positivity
          have hid : (L ^ 2 / 2 + (L / τ) * x + -(L / τ) * μ) - (-(x - μ) ^ 2 / (2 * τ ^ 2))
              = ((μ - x) / τ - L) ^ 2 / 2 := by field_simp [hτ.ne']; ring
          linarith only [hsq, hid]
        have hdom_eval : ∫ μ in Set.Ioi (x + L * τ), dom μ = (τ / L) * Real.exp (-L ^ 2 / 2) := by
          dsimp only [dom]
          rw [MeasureTheory.integral_const_mul,
            integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity) : -(L / τ) < 0) (x + L * τ)]
          rw [neg_div, div_neg, neg_neg, ← mul_div_assoc, ← Real.exp_add]
          have h1 : L ^ 2 / 2 + L / τ * x + -(L / τ) * (x + L * τ) = -L ^ 2 / 2 := by field_simp [hτ.ne']; ring
          rw [h1]; field_simp [hτ.ne', (show L ≠ 0 by linarith only [hL])]
        have hdiv : τ / L ≤ τ := div_le_self hτ.le hL
        linarith only [hle, hdom_eval, mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-L ^ 2 / 2)).le]
      have h2 : ∫ μ in Set.Iic (x - L * τ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)) ≤ τ * Real.exp (-L ^ 2 / 2) := by
        let dom : ℝ → ℝ := fun μ => Real.exp (L ^ 2 / 2 - (L / τ) * x) * Real.exp ((L / τ) * μ)
        have hdom_int : MeasureTheory.IntegrableOn dom (Set.Iic (x - L * τ)) :=
          (integrableOn_exp_mul_Iic (by positivity : 0 < L / τ) (x - L * τ)).const_mul _
        have hle : ∫ μ in Set.Iic (x - L * τ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))
            ≤ ∫ μ in Set.Iic (x - L * τ), dom μ := by
          refine MeasureTheory.setIntegral_mono_on hint_f.integrableOn hdom_int measurableSet_Iic fun μ hμ => ?_
          dsimp only [dom]; rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hsq : 0 ≤ ((x - μ) / τ - L) ^ 2 / 2 := by positivity
          have hid : (L ^ 2 / 2 - (L / τ) * x + (L / τ) * μ) - (-(x - μ) ^ 2 / (2 * τ ^ 2))
              = ((x - μ) / τ - L) ^ 2 / 2 := by field_simp [hτ.ne']; ring
          linarith only [hsq, hid]
        have hdom_eval : ∫ μ in Set.Iic (x - L * τ), dom μ = (τ / L) * Real.exp (-L ^ 2 / 2) := by
          dsimp only [dom]
          rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic (by positivity : 0 < L / τ) (x - L * τ)]
          rw [← mul_div_assoc, ← Real.exp_add]
          have h1 : L ^ 2 / 2 - L / τ * x + L / τ * (x - L * τ) = -L ^ 2 / 2 := by field_simp [hτ.ne']; ring
          rw [h1]; field_simp [hτ.ne', (show L ≠ 0 by linarith only [hL])]
        have hdiv : τ / L ≤ τ := div_le_self hτ.le hL
        linarith only [hle, hdom_eval, mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-L ^ 2 / 2)).le]
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by rw [Real.le_sqrt zero_le_one (by positivity)]; linarith only [Real.pi_gt_three]
      constructor
      · calc (1 / (τ * Real.sqrt (2 * Real.pi))) * ∫ μ in Set.Ioi (x + L * τ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))
            ≤ (1 / (τ * 1)) * (τ * Real.exp (-L ^ 2 / 2)) :=
              mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hsq1, hτ])) h1
                (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le) (by positivity)
          _ = Real.exp (-L ^ 2 / 2) := by field_simp [hτ.ne']
      · calc (1 / (τ * Real.sqrt (2 * Real.pi))) * ∫ μ in Set.Iic (x - L * τ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))
            ≤ (1 / (τ * 1)) * (τ * Real.exp (-L ^ 2 / 2)) :=
              mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hsq1, hτ])) h2
                (MeasureTheory.setIntegral_nonneg measurableSet_Iic fun _ _ => (Real.exp_pos _).le) (by positivity)
          _ = Real.exp (-L ^ 2 / 2) := by field_simp [hτ.ne']
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab fun _ _ => (Real.exp_pos _).le)
    · rw [intervalIntegral.integral_of_le hab]
      have hle := MeasureTheory.setIntegral_le_integral (s := Set.Ioc a b) hint_f (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      rw [hfull] at hle
      have hpos_den : 0 < τ * Real.sqrt (2 * Real.pi) := by positivity
      calc (1 / (τ * Real.sqrt (2 * Real.pi))) * ∫ μ in Set.Ioc a b, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))
          ≤ (1 / (τ * Real.sqrt (2 * Real.pi))) * (τ * Real.sqrt (2 * Real.pi)) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 := one_div_mul_cancel hpos_den.ne'
    · intro L hL hax hbx
      rw [intervalIntegral.integral_of_le hab]
      have hadd := MeasureTheory.integral_add_compl (s := Set.Ioc a b) measurableSet_Ioc hint_f
      rw [hfull] at hadd
      have hcompl : (Set.Ioc a b)ᶜ ⊆ Set.Iic (x - L * τ) ∪ Set.Ioi (x + L * τ) := by
        intro μ hμ; simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hμ
        rcases hμ with h1 | h2
        · exact Or.inl (by show μ ≤ x - L * τ; linarith only [h1, hax])
        · exact Or.inr (by show x + L * τ < μ; linarith only [h2, hbx])
      have hle_c : ∫ μ in (Set.Ioc a b)ᶜ, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))
          ≤ (∫ μ in Set.Iic (x - L * τ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)))
            + (∫ μ in Set.Ioi (x + L * τ), Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))) := by
        have hsub := MeasureTheory.setIntegral_mono_set hint_f.integrableOn
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (Filter.Eventually.of_forall hcompl)
        have hdisj : Disjoint (Set.Iic (x - L * τ)) (Set.Ioi (x + L * τ)) := by
          rw [Set.disjoint_left]; intro μ h1 h2; nlinarith only [Set.mem_Iic.mp h1, Set.mem_Ioi.mp h2, hL, hτ]
        rwa [MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_f.integrableOn hint_f.integrableOn] at hsub
      have hht := htail_ray L hL
      have hpos_den : 0 < τ * Real.sqrt (2 * Real.pi) := by positivity
      have h1 : (1 / (τ * Real.sqrt (2 * Real.pi))) * ∫ μ in (Set.Ioc a b)ᶜ, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))
          ≤ 2 * Real.exp (-L ^ 2 / 2) := by
        have hm := mul_le_mul_of_nonneg_left hle_c (show 0 ≤ 1 / (τ * Real.sqrt (2 * Real.pi)) by positivity)
        rw [mul_add] at hm; linarith only [hm, hht.1, hht.2]
      have h2 : (1 / (τ * Real.sqrt (2 * Real.pi))) * (∫ μ in Set.Ioc a b, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2)))
          + (1 / (τ * Real.sqrt (2 * Real.pi))) * (∫ μ in (Set.Ioc a b)ᶜ, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))) = 1 := by
        rw [← mul_add, hadd, one_div_mul_cancel hpos_den.ne']
      linarith only [h1, h2]
    · intro L hL hfar
      rw [intervalIntegral.integral_of_le hab]
      have hht := htail_ray L hL
      rcases hfar with hleft | hright
      · have hsub : Set.Ioc a b ⊆ Set.Ioi (x + L * τ) := fun μ hμ => by
          show x + L * τ < μ; linarith only [hμ.1, hleft]
        have hle := MeasureTheory.setIntegral_mono_set hint_f.integrableOn
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (Filter.Eventually.of_forall hsub)
        have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 / (τ * Real.sqrt (2 * Real.pi)) by positivity)
        linarith only [hm, hht.1, Real.exp_pos (-L ^ 2 / 2)]
      · have hsub : Set.Ioc a b ⊆ Set.Iic (x - L * τ) := fun μ hμ => by
          show μ ≤ x - L * τ; linarith only [hμ.2, hright]
        have hle := MeasureTheory.setIntegral_mono_set hint_f.integrableOn
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (Filter.Eventually.of_forall hsub)
        have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 / (τ * Real.sqrt (2 * Real.pi)) by positivity)
        linarith only [hm, hht.2, Real.exp_pos (-L ^ 2 / 2)]
  -- Finally prove `P_n(X_n ≤ h) → Φ(h)` by choosing `ε'`, `L_g`, `τ`, `M_cut`, `K` for any `ε > 0`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  set L_g : ℝ := max 1 (Real.sqrt (2 * Real.log (80 / ε' + 2)))
  have hLg_ge1 : 1 ≤ L_g := le_max_left _ _
  have hLg_exp : 2 * Real.exp (-L_g ^ 2 / 2) ≤ ε' / 40 := by
    have h1 : 2 * Real.log (80 / ε' + 2) ≤ L_g ^ 2 := by
      have h2 : Real.sqrt (2 * Real.log (80 / ε' + 2)) ≤ L_g := le_max_right _ _
      have hlog_nn : 0 ≤ 2 * Real.log (80 / ε' + 2) := by
        have : 1 ≤ 80 / ε' + 2 := by linarith only [show 0 < 80 / ε' by positivity]
        linarith only [Real.log_nonneg this]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rwa [Real.sq_sqrt hlog_nn] at hsq
    calc 2 * Real.exp (-L_g ^ 2 / 2) ≤ 2 * Real.exp (-Real.log (80 / ε' + 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h1])) (by norm_num)
      _ = 2 / (80 / ε' + 2) := by rw [Real.exp_neg, Real.exp_log (by positivity), ← div_eq_mul_inv]
      _ ≤ 2 / (80 / ε') := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = ε' / 40 := by field_simp [hε'_pos.ne']; ring
  set τ : ℝ := ε' / (100 * L_g)
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hLgτ_eq : L_g * τ = ε' / 100 := by
    dsimp only [τ]; field_simp [(show L_g ≠ 0 by linarith only [hLg_ge1])]
  have hLgτ_le1 : L_g * τ ≤ 1 / 100 := by linarith only [hLgτ_eq, hε'_le1]
  set M_cut : ℝ := max (|h| + 10) (Real.log (400 / ε' + 2) + 2)
  have hM_gt : |h| + 10 ≤ M_cut := le_max_left _ _
  have hM_ge10 : 10 ≤ M_cut := by linarith only [hM_gt, abs_nonneg h]
  have hM_exp : 20 * Real.exp (-M_cut) ≤ ε' / 20 := by
    have h1 : Real.log (400 / ε' + 2) ≤ M_cut := le_trans (by linarith) (le_max_right _ _)
    calc 20 * Real.exp (-M_cut) ≤ 20 * Real.exp (-Real.log (400 / ε' + 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h1])) (by norm_num)
      _ = 20 / (400 / ε' + 2) := by rw [Real.exp_neg, Real.exp_log (by positivity), ← div_eq_mul_inv]
      _ ≤ 20 / (400 / ε') := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = ε' / 20 := by field_simp [hε'_pos.ne']; ring
  set a_cut := -M_cut
  set b_lo := h - L_g * τ
  set b_hi := h + L_g * τ
  have hab_lo : a_cut ≤ b_lo := by
    have hh : -|h| ≤ h := neg_abs_le h
    linarith only [hM_gt, hh, hLgτ_le1]
  have hab_hi : a_cut ≤ b_hi := by linarith only [hab_lo, hLgτ_eq, hε'_pos]
  set K : ℕ := Nat.ceil (40 * (b_hi - a_cut) ^ 2 / (ε' * τ ^ 2)) + 1
  have hK_ge1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_err_hi : (b_hi - a_cut) ^ 2 / ((K : ℝ) * τ ^ 2) ≤ ε' / 40 := by
    have hK_ge : 40 * (b_hi - a_cut) ^ 2 / (ε' * τ ^ 2) ≤ (K : ℝ) := by
      have h1 := Nat.le_ceil (40 * (b_hi - a_cut) ^ 2 / (ε' * τ ^ 2))
      have h2 : (Nat.ceil (40 * (b_hi - a_cut) ^ 2 / (ε' * τ ^ 2)) : ℝ) ≤ (K : ℝ) := by
        dsimp only [K]; push_cast; linarith
      exact h1.trans h2
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_ge1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right hK_ge (show 0 ≤ ε' * τ ^ 2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity : ε' * τ ^ 2 ≠ 0)] at hmul
    linarith only [hmul, show ε' * ((K : ℝ) * τ ^ 2) = (K : ℝ) * (ε' * τ ^ 2) by ring]
  have hK_err_lo : (b_lo - a_cut) ^ 2 / ((K : ℝ) * τ ^ 2) ≤ ε' / 40 := by
    have h1 : (b_lo - a_cut) ^ 2 ≤ (b_hi - a_cut) ^ 2 := by
      have hnn : 0 ≤ b_lo - a_cut := by linarith only [hab_lo]
      have hle : b_lo - a_cut ≤ b_hi - a_cut := by linarith only [hLgτ_eq, hε'_pos]
      exact pow_le_pow_left₀ hnn hle 2
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans hK_err_hi
  let φ : ℝ → ℝ → ℝ → ℝ := fun a b x =>
    (1 / (τ * Real.sqrt (2 * Real.pi))) * ∫ μ in a..b, Real.exp (-(x - μ) ^ 2 / (2 * τ ^ 2))
  let IZ : (ℝ → ℝ) → ℝ := fun f => (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, f x * Real.exp (-x ^ 2 / 2)
  have hgauss_int : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) := by
    have hrew : (fun x : ℝ => Real.exp (-x ^ 2 / 2)) = fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x; congr 1; ring
    rw [hrew]; exact integrable_exp_neg_mul_sq (by norm_num)
  have hIZ_one : IZ (fun _ => 1) = 1 := by
    dsimp only [IZ]
    have hrew : (fun x : ℝ => (1 : ℝ) * Real.exp (-x ^ 2 / 2)) = fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x; rw [one_mul]; congr 1; ring
    rw [hrew, integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
      one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne']
  have hIZ_strip : ∀ (u v : ℝ), u ≤ v →
      (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Ioc u v, Real.exp (-x ^ 2 / 2) ≤ v - u := by
    intro u v huv
    have h1 : ∫ x in Set.Ioc u v, Real.exp (-x ^ 2 / 2) ≤ ∫ _ in Set.Ioc u v, (1 : ℝ) := by
      refine MeasureTheory.setIntegral_mono_on hgauss_int.integrableOn
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        measurableSet_Ioc fun x _ => ?_
      exact Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x])
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le huv] at h1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; linarith only [Real.pi_gt_three]
    have hinv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ hsq1 (by positivity)
    have hnn : 0 ≤ ∫ x in Set.Ioc u v, Real.exp (-x ^ 2 / 2) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => (Real.exp_pos _).le
    calc (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Ioc u v, Real.exp (-x ^ 2 / 2)
        ≤ 1 * (v - u) := mul_le_mul hinv h1 hnn zero_le_one
      _ = v - u := one_mul _
  have hphi_int : ∀ a b : ℝ, a ≤ b → MeasureTheory.Integrable (fun x : ℝ => φ a b x * Real.exp (-x ^ 2 / 2)) := by
    intro a b hab
    refine MeasureTheory.Integrable.mono' hgauss_int ?_ (Filter.Eventually.of_forall fun x => ?_)
    · -- `φ a b` is continuous (or measurable as uniform limit of `gSum` — even simpler: `φ a b` is bounded & continuous in `x`!).
      have hcont_phi : Continuous (φ a b) := by
        dsimp only [φ]
        refine continuous_const.mul ?_
        have hcont2 : Continuous (fun p : ℝ × ℝ => Real.exp (-(p.1 - p.2) ^ 2 / (2 * τ ^ 2))) := by fun_prop
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 a b
      exact (hcont_phi.mul (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hb := hphi_bounds a b τ hab hτ_pos x
      rw [abs_of_nonneg hb.1]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hb.2.1
  have hgSum_int : ∀ a b : ℝ, MeasureTheory.Integrable (fun x : ℝ => gSum a b τ K x * Real.exp (-x ^ 2 / 2)) := by
    intro a b
    dsimp only [gSum]
    have hrew : (fun x : ℝ => ((b - a) / (K : ℝ) / (τ * Real.sqrt (2 * Real.pi)) *
          ∑ j ∈ Finset.range K, Real.exp (-(x - (a + (j : ℝ) * ((b - a) / (K : ℝ)))) ^ 2 / (2 * τ ^ 2))) * Real.exp (-x ^ 2 / 2))
        = fun x : ℝ => ((b - a) / (K : ℝ) / (τ * Real.sqrt (2 * Real.pi))) *
          ∑ j ∈ Finset.range K, (Real.exp (-(x - (a + (j : ℝ) * ((b - a) / (K : ℝ)))) ^ 2 / (2 * τ ^ 2)) * Real.exp (-x ^ 2 / 2)) := by
      ext x; rw [mul_assoc, Finset.sum_mul]
    rw [hrew]
    refine MeasureTheory.Integrable.const_mul ?_ _
    refine integrable_finset_sum_v3 _ _ fun j _ => ?_
    refine MeasureTheory.Integrable.mono' hgauss_int (by fun_prop : Continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hle1 : Real.exp (-(x - (a + (j : ℝ) * ((b - a) / (K : ℝ)))) ^ 2 / (2 * τ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    exact mul_le_of_le_one_left (Real.exp_pos _).le hle1
  have hIZ_gSum_approx : ∀ a b : ℝ, a ≤ b → (b - a) ^ 2 / ((K : ℝ) * τ ^ 2) ≤ ε' / 40 →
      |IZ (gSum a b τ K) - IZ (φ a b)| ≤ ε' / 40 := by
    intro a b hab herr
    dsimp only [IZ]
    rw [← mul_sub, ← MeasureTheory.integral_sub (hgSum_int a b) (hphi_int a b hab), abs_mul,
      abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi))]
    have h1 : |∫ x : ℝ, (gSum a b τ K x * Real.exp (-x ^ 2 / 2) - φ a b x * Real.exp (-x ^ 2 / 2))|
        ≤ ∫ x : ℝ, (ε' / 40) * Real.exp (-x ^ 2 / 2) := by
      refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
      refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hgauss_int.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right ((hgSum_approx a b τ K hab hτ_pos hK_ge1 x).trans herr) (Real.exp_pos _).le
    calc (1 / Real.sqrt (2 * Real.pi)) * |∫ x : ℝ, _|
        ≤ (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, (ε' / 40) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (ε' / 40) * IZ (fun _ => 1) := by
          dsimp only [IZ]; rw [MeasureTheory.integral_const_mul]; simp_rw [one_mul]; ring
      _ = ε' / 40 := by rw [hIZ_one, mul_one]
  -- Gaussian comparison bounds for `φ a_cut b_lo` and `φ a_cut b_hi` vs `Φ(h)`:
  have hIZ_phi_lo : (1 / Real.sqrt (2 * Real.pi)) * (∫ x in Set.Iic h, Real.exp (-x ^ 2 / 2)) - ε' / 10 ≤ IZ (φ a_cut b_lo) := by
    -- Pointwise: `1_{Iic h}(x) ≤ φ a_cut b_lo x + ε'/40 + exp(-M_cut) * (exp(-x/2) + exp(-2x)) + 1_{Ioc (h - 2 L_g τ) h}(x)`!
    have hpt : ∀ x : ℝ, (Set.Iic h).indicator (fun x => Real.exp (-x ^ 2 / 2)) x
        ≤ φ a_cut b_lo x * Real.exp (-x ^ 2 / 2)
          + (ε' / 40) * Real.exp (-x ^ 2 / 2)
          + Real.exp (-M_cut) * ((Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2))
          + (Set.Ioc (h - 2 * L_g * τ) h).indicator (fun x => Real.exp (-x ^ 2 / 2)) x := by
      intro x
      have hexp_pos : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
      have hphi_nn : 0 ≤ φ a_cut b_lo x := (hphi_bounds a_cut b_lo τ hab_lo hτ_pos x).1
      have hdom_nn : 0 ≤ Real.exp (-M_cut) * ((Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2)) := by positivity
      have hind_nn : 0 ≤ (Set.Ioc (h - 2 * L_g * τ) h).indicator (fun x => Real.exp (-x ^ 2 / 2)) x :=
        Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      by_cases hxh : x ≤ h
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hxh)]
        by_cases hx_lo : x ≤ a_cut + L_g * τ
        · have hx_neg : M_cut ≤ -2 * x := by linarith only [hx_lo, hLgτ_le1, hM_ge10]
          have h1 : 1 ≤ Real.exp (-M_cut) * Real.exp (-2 * x) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith only [hx_neg])
          have h2 : Real.exp (-x ^ 2 / 2) ≤ Real.exp (-M_cut) * ((Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2)) := by
            have h3 := mul_le_mul_of_nonneg_right h1 hexp_pos.le
            have h4 : 0 ≤ Real.exp (-M_cut) * (Real.exp (-(1 / 2 : ℝ) * x) * Real.exp (-x ^ 2 / 2)) := by positivity
            linarith only [h3, h4, show Real.exp (-M_cut) * ((Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2))
              = Real.exp (-M_cut) * (Real.exp (-(1 / 2 : ℝ) * x) * Real.exp (-x ^ 2 / 2)) + Real.exp (-M_cut) * Real.exp (-2 * x) * Real.exp (-x ^ 2 / 2) by ring]
          linarith only [h2, mul_nonneg hphi_nn hexp_pos.le, mul_nonneg (by positivity : 0 ≤ ε' / 40) hexp_pos.le, hind_nn]
        · push Not at hx_lo
          by_cases hx_mid : x ≤ h - 2 * L_g * τ
          · have hge := (hphi_bounds a_cut b_lo τ hab_lo hτ_pos x).2.2.1 L_g hLg_ge1 hx_lo.le (by linarith only [hx_mid])
            have hge' : 1 ≤ φ a_cut b_lo x + ε' / 40 := by linarith only [hge, hLg_exp]
            have hm := mul_le_mul_of_nonneg_right hge' hexp_pos.le
            linarith only [hm, hdom_nn, hind_nn]
          · push Not at hx_mid
            rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx_mid, hxh⟩)]
            linarith only [mul_nonneg hphi_nn hexp_pos.le, mul_nonneg (by positivity : 0 ≤ ε' / 40) hexp_pos.le, hdom_nn]
      · rw [Set.indicator_of_notMem (by simpa using hxh)]
        linarith only [mul_nonneg hphi_nn hexp_pos.le, mul_nonneg (by positivity : 0 ≤ ε' / 40) hexp_pos.le, hdom_nn, hind_nn]
    have hint_lhs : MeasureTheory.Integrable ((Set.Iic h).indicator (fun x => Real.exp (-x ^ 2 / 2))) :=
      hgauss_int.indicator measurableSet_Iic
    have hint_strip : MeasureTheory.Integrable ((Set.Ioc (h - 2 * L_g * τ) h).indicator (fun x => Real.exp (-x ^ 2 / 2))) :=
      hgauss_int.indicator measurableSet_Ioc
    have hint_rhs : MeasureTheory.Integrable (fun x : ℝ => φ a_cut b_lo x * Real.exp (-x ^ 2 / 2)
          + (ε' / 40) * Real.exp (-x ^ 2 / 2)
          + Real.exp (-M_cut) * ((Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2))
          + (Set.Ioc (h - 2 * L_g * τ) h).indicator (fun x => Real.exp (-x ^ 2 / 2)) x) :=
      (((hphi_int a_cut b_lo hab_lo).add (hgauss_int.const_mul _)).add (hGM_int.const_mul _)).add hint_strip
    have hint_le := MeasureTheory.integral_mono hint_lhs hint_rhs hpt
    rw [MeasureTheory.integral_indicator measurableSet_Iic] at hint_le
    have hsplit_rhs : ∫ x : ℝ, (φ a_cut b_lo x * Real.exp (-x ^ 2 / 2)
          + (ε' / 40) * Real.exp (-x ^ 2 / 2)
          + Real.exp (-M_cut) * ((Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2))
          + (Set.Ioc (h - 2 * L_g * τ) h).indicator (fun x => Real.exp (-x ^ 2 / 2)) x)
        = (∫ x : ℝ, φ a_cut b_lo x * Real.exp (-x ^ 2 / 2))
          + (ε' / 40) * (∫ x : ℝ, Real.exp (-x ^ 2 / 2))
          + Real.exp (-M_cut) * (∫ x : ℝ, (Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2))
          + ∫ x in Set.Ioc (h - 2 * L_g * τ) h, Real.exp (-x ^ 2 / 2) := by
      have ha1 := MeasureTheory.integral_add
        (((hphi_int a_cut b_lo hab_lo).add (hgauss_int.const_mul (ε' / 40))).add (hGM_int.const_mul (Real.exp (-M_cut)))) hint_strip
      have ha2 := MeasureTheory.integral_add
        ((hphi_int a_cut b_lo hab_lo).add (hgauss_int.const_mul (ε' / 40))) (hGM_int.const_mul (Real.exp (-M_cut)))
      have ha3 := MeasureTheory.integral_add (hphi_int a_cut b_lo hab_lo) (hgauss_int.const_mul (ε' / 40))
      simp only [Pi.add_apply] at ha1 ha2 ha3
      rw [ha1, ha2, ha3, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_indicator measurableSet_Ioc]
    rw [hsplit_rhs] at hint_le
    have hm := mul_le_mul_of_nonneg_left hint_le (show 0 ≤ 1 / Real.sqrt (2 * Real.pi) by positivity)
    have ht1 : (1 / Real.sqrt (2 * Real.pi)) * ((ε' / 40) * ∫ x : ℝ, Real.exp (-x ^ 2 / 2)) = ε' / 40 := by
      have h1 : (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, Real.exp (-x ^ 2 / 2) = 1 := by
        simpa [IZ, one_mul] using hIZ_one
      rw [mul_left_comm, h1, mul_one]
    have ht2 : (1 / Real.sqrt (2 * Real.pi)) * (Real.exp (-M_cut) * ∫ x : ℝ, (Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2))
        ≤ ε' / 20 := by
      have h1 := mul_le_mul_of_nonneg_left hGM_le20 (Real.exp_pos (-M_cut)).le
      linarith only [h1, hM_exp, show (1 / Real.sqrt (2 * Real.pi)) * (Real.exp (-M_cut) * ∫ x : ℝ, (Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2))
        = Real.exp (-M_cut) * ((1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, (Real.exp (-(1 / 2 : ℝ) * x) + Real.exp (-2 * x)) * Real.exp (-x ^ 2 / 2)) by ring]
    have ht3 : (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Ioc (h - 2 * L_g * τ) h, Real.exp (-x ^ 2 / 2) ≤ ε' / 50 := by
      have h1 := hIZ_strip (h - 2 * L_g * τ) h (by nlinarith only [hLgτ_eq, hε'_pos])
      linarith only [h1, hLgτ_eq]
    dsimp only [IZ]
    linarith only [hm, ht1, ht2, ht3, hε'_pos]
  have hIZ_phi_hi : IZ (φ a_cut b_hi) ≤ (1 / Real.sqrt (2 * Real.pi)) * (∫ x in Set.Iic h, Real.exp (-x ^ 2 / 2)) + ε' / 20 := by
    have hpt : ∀ x : ℝ, φ a_cut b_hi x * Real.exp (-x ^ 2 / 2)
        ≤ (Set.Iic h).indicator (fun x => Real.exp (-x ^ 2 / 2)) x
          + (Set.Ioc h (h + 2 * L_g * τ)).indicator (fun x => Real.exp (-x ^ 2 / 2)) x
          + (ε' / 40) * Real.exp (-x ^ 2 / 2) := by
      intro x
      have hexp_pos : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
      have hphi_le1 : φ a_cut b_hi x ≤ 1 := (hphi_bounds a_cut b_hi τ hab_hi hτ_pos x).2.1
      have hind1_nn : 0 ≤ (Set.Iic h).indicator (fun x => Real.exp (-x ^ 2 / 2)) x :=
        Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      have hind2_nn : 0 ≤ (Set.Ioc h (h + 2 * L_g * τ)).indicator (fun x => Real.exp (-x ^ 2 / 2)) x :=
        Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      by_cases hxh : x ≤ h
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hxh)]
        have h1 := mul_le_mul_of_nonneg_right hphi_le1 hexp_pos.le
        linarith only [h1, hind2_nn, mul_nonneg (by positivity : 0 ≤ ε' / 40) hexp_pos.le]
      · push Not at hxh
        by_cases hx2 : x ≤ h + 2 * L_g * τ
        · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hxh, hx2⟩)]
          have h1 := mul_le_mul_of_nonneg_right hphi_le1 hexp_pos.le
          linarith only [h1, hind1_nn, mul_nonneg (by positivity : 0 ≤ ε' / 40) hexp_pos.le]
        · push Not at hx2
          have hfar := (hphi_bounds a_cut b_hi τ hab_hi hτ_pos x).2.2.2 L_g hLg_ge1 (Or.inr (by linarith only [hx2]))
          have hle' : φ a_cut b_hi x ≤ ε' / 40 := hfar.trans hLg_exp
          have h1 := mul_le_mul_of_nonneg_right hle' hexp_pos.le
          linarith only [h1, hind1_nn, hind2_nn]
    have hint_rhs : MeasureTheory.Integrable (fun x : ℝ =>
          (Set.Iic h).indicator (fun x => Real.exp (-x ^ 2 / 2)) x
          + (Set.Ioc h (h + 2 * L_g * τ)).indicator (fun x => Real.exp (-x ^ 2 / 2)) x
          + (ε' / 40) * Real.exp (-x ^ 2 / 2)) :=
      ((hgauss_int.indicator measurableSet_Iic).add (hgauss_int.indicator measurableSet_Ioc)).add (hgauss_int.const_mul _)
    have hint_le := MeasureTheory.integral_mono (hphi_int a_cut b_hi hab_hi) hint_rhs hpt
    have hsplit_rhs : ∫ x : ℝ, ((Set.Iic h).indicator (fun x => Real.exp (-x ^ 2 / 2)) x
          + (Set.Ioc h (h + 2 * L_g * τ)).indicator (fun x => Real.exp (-x ^ 2 / 2)) x
          + (ε' / 40) * Real.exp (-x ^ 2 / 2))
        = (∫ x in Set.Iic h, Real.exp (-x ^ 2 / 2))
          + (∫ x in Set.Ioc h (h + 2 * L_g * τ), Real.exp (-x ^ 2 / 2))
          + (ε' / 40) * (∫ x : ℝ, Real.exp (-x ^ 2 / 2)) := by
      have hi1 : MeasureTheory.Integrable ((Set.Iic h).indicator (fun x : ℝ => Real.exp (-x ^ 2 / 2))) :=
        hgauss_int.indicator measurableSet_Iic
      have hi2 : MeasureTheory.Integrable ((Set.Ioc h (h + 2 * L_g * τ)).indicator (fun x : ℝ => Real.exp (-x ^ 2 / 2))) :=
        hgauss_int.indicator measurableSet_Ioc
      have ha1 := MeasureTheory.integral_add (hi1.add hi2) (hgauss_int.const_mul (ε' / 40))
      have ha2 := MeasureTheory.integral_add hi1 hi2
      simp only [Pi.add_apply] at ha1 ha2
      rw [ha1, ha2, MeasureTheory.integral_indicator measurableSet_Iic,
        MeasureTheory.integral_indicator measurableSet_Ioc, MeasureTheory.integral_const_mul]
    rw [hsplit_rhs] at hint_le
    have hm := mul_le_mul_of_nonneg_left hint_le (show 0 ≤ 1 / Real.sqrt (2 * Real.pi) by positivity)
    have ht1 : (1 / Real.sqrt (2 * Real.pi)) * ((ε' / 40) * ∫ x : ℝ, Real.exp (-x ^ 2 / 2)) = ε' / 40 := by
      have h1 : (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, Real.exp (-x ^ 2 / 2) = 1 := by
        simpa [IZ, one_mul] using hIZ_one
      rw [mul_left_comm, h1, mul_one]
    have ht2 : (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Ioc h (h + 2 * L_g * τ), Real.exp (-x ^ 2 / 2) ≤ ε' / 50 := by
      have h1 := hIZ_strip h (h + 2 * L_g * τ) (by nlinarith only [hLgτ_eq, hε'_pos])
      linarith only [h1, hLgτ_eq]
    dsimp only [IZ]
    linarith only [hm, ht1, ht2, hε'_pos]
  -- Now combine `hM_ev`, `hgSum_conv a_cut b_lo`, and `hgSum_conv a_cut b_hi`!
  have hev_lo : ∀ᶠ n in atTop, |(∑ ω : Ω n, w n ω * gSum a_cut b_lo τ K (X n ω)) - IZ (gSum a_cut b_lo τ K)| < ε' / 10 := by
    rcases (Metric.tendsto_atTop.mp (hgSum_conv a_cut b_lo τ K hτ_pos)) (ε' / 10) (by positivity) with ⟨N₁, hN₁⟩
    exact Filter.eventually_atTop.mpr ⟨N₁, fun n hn => by simpa [Real.dist_eq, IZ] using hN₁ n hn⟩
  have hev_hi : ∀ᶠ n in atTop, |(∑ ω : Ω n, w n ω * gSum a_cut b_hi τ K (X n ω)) - IZ (gSum a_cut b_hi τ K)| < ε' / 10 := by
    rcases (Metric.tendsto_atTop.mp (hgSum_conv a_cut b_hi τ K hτ_pos)) (ε' / 10) (by positivity) with ⟨N₂, hN₂⟩
    exact Filter.eventually_atTop.mpr ⟨N₂, fun n hn => by simpa [Real.dist_eq, IZ] using hN₂ n hn⟩
  rcases Filter.eventually_atTop.mp (hM_ev.and (hev_lo.and hev_hi)) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hMn, hconv_lo, hconv_hi⟩ := hN₀ n hn
  rw [Real.dist_eq, abs_lt, Finset.sum_filter]
  -- Lower bound on `P_n(X_n ≤ h)`:
  have hP_lo : (∑ ω : Ω n, w n ω * gSum a_cut b_lo τ K (X n ω)) - ε' / 20
      ≤ ∑ ω : Ω n, if X n ω ≤ h then w n ω else 0 := by
    have hsum_le : ∑ ω : Ω n, w n ω * gSum a_cut b_lo τ K (X n ω)
        ≤ ∑ ω : Ω n, ((if X n ω ≤ h then w n ω else 0) + w n ω * (ε' / 20)) := by
      refine Finset.sum_le_sum fun ω _ => ?_
      have happrox := (abs_le.mp ((hgSum_approx a_cut b_lo τ K hab_lo hτ_pos hK_ge1 (X n ω)).trans hK_err_lo)).2
      have hphi_le : φ a_cut b_lo (X n ω) ≤ (if X n ω ≤ h then 1 else 0) + ε' / 40 := by
        by_cases hxh : X n ω ≤ h
        · simp only [hxh, ↓reduceIte]; linarith only [(hphi_bounds a_cut b_lo τ hab_lo hτ_pos (X n ω)).2.1, hε'_pos]
        · simp only [hxh, ↓reduceIte, zero_add]
          exact ((hphi_bounds a_cut b_lo τ hab_lo hτ_pos (X n ω)).2.2.2 L_g hLg_ge1 (Or.inr (by linarith only [hxh]))).trans hLg_exp
      have hpt : gSum a_cut b_lo τ K (X n ω) ≤ (if X n ω ≤ h then 1 else 0) + ε' / 20 := by
        linarith only [happrox, hphi_le]
      have hm := mul_le_mul_of_nonneg_left hpt (hw_nn n ω)
      by_cases hxh : X n ω ≤ h
      · simp only [hxh, ↓reduceIte] at hm ⊢; linarith only [hm]
      · simp only [hxh, ↓reduceIte] at hm ⊢; linarith only [hm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum n, one_mul] at hsum_le
    linarith only [hsum_le]
  -- Upper bound on `P_n(X_n ≤ h)`:
  have hP_hi : (∑ ω : Ω n, if X n ω ≤ h then w n ω else 0)
      ≤ (∑ ω : Ω n, w n ω * gSum a_cut b_hi τ K (X n ω)) + ε' / 10 := by
    have hsum_le : (∑ ω : Ω n, if X n ω ≤ h then w n ω else 0)
        ≤ ∑ ω : Ω n, (w n ω * gSum a_cut b_hi τ K (X n ω) + w n ω * (ε' / 20)
            + Real.exp (-M_cut) * (w n ω * (Real.exp (-(1 / 2 : ℝ) * X n ω) + Real.exp (-2 * X n ω)))) := by
      refine Finset.sum_le_sum fun ω _ => ?_
      have happrox := (abs_le.mp ((hgSum_approx a_cut b_hi τ K hab_hi hτ_pos hK_ge1 (X n ω)).trans hK_err_hi)).1
      have hdom_nn : 0 ≤ Real.exp (-M_cut) * (w n ω * (Real.exp (-(1 / 2 : ℝ) * X n ω) + Real.exp (-2 * X n ω))) := by
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw_nn n ω) (by positivity))
      by_cases hxh : X n ω ≤ h
      · simp only [hxh, ↓reduceIte]
        by_cases hx_lo : X n ω ≤ a_cut + L_g * τ
        · have hx_neg : M_cut ≤ -2 * X n ω := by linarith only [hx_lo, hLgτ_le1, hM_ge10]
          have h1 : 1 ≤ Real.exp (-M_cut) * Real.exp (-2 * X n ω) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith only [hx_neg])
          have h2 : w n ω ≤ Real.exp (-M_cut) * (w n ω * (Real.exp (-(1 / 2 : ℝ) * X n ω) + Real.exp (-2 * X n ω))) := by
            have hm := mul_le_mul_of_nonneg_left h1 (hw_nn n ω)
            have h3 : 0 ≤ Real.exp (-M_cut) * (w n ω * Real.exp (-(1 / 2 : ℝ) * X n ω)) := by
              exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw_nn n ω) (Real.exp_pos _).le)
            linarith only [hm, h3, show Real.exp (-M_cut) * (w n ω * (Real.exp (-(1 / 2 : ℝ) * X n ω) + Real.exp (-2 * X n ω)))
              = Real.exp (-M_cut) * (w n ω * Real.exp (-(1 / 2 : ℝ) * X n ω)) + w n ω * (Real.exp (-M_cut) * Real.exp (-2 * X n ω)) by ring]
          have hphi_nn : 0 ≤ φ a_cut b_hi (X n ω) := (hphi_bounds a_cut b_hi τ hab_hi hτ_pos (X n ω)).1
          have hg_lb : 0 ≤ gSum a_cut b_hi τ K (X n ω) + ε' / 20 := by linarith only [happrox, hphi_nn, hε'_pos]
          have hmg := mul_nonneg (hw_nn n ω) hg_lb
          linarith only [h2, hmg]
        · push Not at hx_lo
          have hge := (hphi_bounds a_cut b_hi τ hab_hi hτ_pos (X n ω)).2.2.1 L_g hLg_ge1 hx_lo.le (by linarith only [hxh])
          have h1 : 1 ≤ gSum a_cut b_hi τ K (X n ω) + ε' / 20 := by linarith only [hge, hLg_exp, happrox]
          have hm := mul_le_mul_of_nonneg_left h1 (hw_nn n ω)
          linarith only [hm, hdom_nn]
      · simp only [hxh, ↓reduceIte]
        have hphi_nn : 0 ≤ φ a_cut b_hi (X n ω) := (hphi_bounds a_cut b_hi τ hab_hi hτ_pos (X n ω)).1
        have hg_lb : 0 ≤ gSum a_cut b_hi τ K (X n ω) + ε' / 20 := by linarith only [happrox, hphi_nn, hε'_pos]
        have hmg := mul_nonneg (hw_nn n ω) hg_lb
        linarith only [hmg, hdom_nn]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum n, one_mul, ← Finset.mul_sum] at hsum_le
    have hM_term : Real.exp (-M_cut) * M n ≤ ε' / 20 := by
      have h1 := mul_le_mul_of_nonneg_left hMn (Real.exp_pos (-M_cut)).le
      linarith only [h1, hM_exp]
    dsimp only [M] at hM_term
    linarith only [hsum_le, hM_term]
  have hlo_err := (abs_le.mp (hIZ_gSum_approx a_cut b_lo hab_lo hK_err_lo)).1
  have hhi_err := (abs_le.mp (hIZ_gSum_approx a_cut b_hi hab_hi hK_err_hi)).2
  have hc_lo := (abs_lt.mp hconv_lo).1
  have hc_hi := (abs_lt.mp hconv_hi).2
  constructor <;> linarith only [hP_lo, hP_hi, hIZ_phi_lo, hIZ_phi_hi, hlo_err, hhi_err, hc_lo, hc_hi, hε'_pos, hε'_le]

end ChiGnpE2E