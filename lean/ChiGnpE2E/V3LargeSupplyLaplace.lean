module

public import ChiGnpE2E.V3LaplaceCLT
public import ChiGnpE2E.V3Saddle
import Mathlib.Tactic

/-!
# Large-Supply Marked Janson, 3-Case Forced-Pair Excess, and Planted Laplace Law (`V3LargeSupplyLaplace`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Implements Section 11.4 / `139B` §13.1 (Equations (18)–(19)) and the increasing-factor comparison
(`paper_v3_draft.tex` eq. (11.12)) for the large-supply regime (`1 ≤ p log n ≤ 4`, `μ_a > n / L^{50}`):
1. **Marked Janson Inequality** (`marked_janson_upper_exp`, `marked_janson_upper_sdiff_exp`,
   `marked_janson_lower_prod`, `marked_janson_lower_exp`) for `E[(1 - η)^{|{B ∈ ℬ : Disjoint T B}|}]`.
2. **Exact Fixed-`M` Monotonicity & Relative Transfer** for `fixedCardExp U M (markedAvoidVal ℬ η)`,
   lifted in 5 lines from `V3Janson.lean`'s `fixedCardProb` machinery via the exact Bernoulli-marking
   convex-combination identity `markedAvoidVal_eq_sum_bernoulli`.
3. **Elementary 3-Case Forced-Pair Excess Bound** (`Exc_a ≤ O(L^{56})`) for 0, 1, or 2 `a`-capped
   partitions whose distinct classes intersect in `≤ 2` vertices (`140F` Item #4).
4. **Uniform Planted Laplace Bounds (`139B` Eq. (18))**, **Uniform Tilted Normal Tail (`139B` Eq. (19))**
   via `V3LaplaceCLT.laplace_one_sided_uniform_cdf_approx`, and the **Increasing-Factor Comparison**
   (`E_M[exp(-t I_a) | σ, τ proper] ≤ (1 + o(1)) E_M[exp(-t I_a) | σ proper]`).
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Elementary Finset Helpers -/

private theorem v3_prod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private theorem v3_one_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private theorem v3_inter_union_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∩ B) ∪ (A \ B) = A := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

private theorem v3_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep := Nat.choose_succ_right_eq n m
    have h1 : n.choose (m + 1) * (m + 1) ≤ n ^ m * n := by
      have : n - m ≤ n := Nat.sub_le n m
      nlinarith
    have h2 : n ^ m * n = n ^ (m + 1) := (pow_succ n m).symm
    have h3 : n ^ (m + 1) ≤ n ^ (m + 1) * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
    exact Nat.le_of_mul_le_mul_right (h1.trans (h2 ▸ h3)) (Nat.succ_pos m)

private theorem v3_sum_union_le {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) {f : α → ℝ}
    (hf : ∀ x ∈ s₁ ∪ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith

private theorem v3_filter_card_add {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hu : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; by_cases h : p x <;> simp [h]
  have hd : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hd, hu]

/-! ### Part 1: Marked Avoidance Functional & Marked Janson / Harris–FKG Bounds -/

/-- Marked avoidance functional on an edge set `T`:
`markedAvoidVal ℬ η T = ∏_{B ∈ ℬ} (1 - η * 1_{Disjoint T B}) = (1 - η)^{|{B ∈ ℬ : Disjoint T B}|}`. -/
noncomputable def markedAvoidVal {α : Type*} [DecidableEq α]
    (ℬ : Finset (Finset α)) (η : ℝ) (T : Finset α) : ℝ :=
  ∏ B ∈ ℬ, (1 - η * if Disjoint T B then (1 : ℝ) else 0)

theorem markedAvoidVal_eq_pow {α : Type*} [DecidableEq α]
    (ℬ : Finset (Finset α)) (η : ℝ) (T : Finset α) :
    markedAvoidVal ℬ η T = (1 - η) ^ (ℬ.filter (fun B => Disjoint T B)).card := by
  unfold markedAvoidVal
  rw [← Finset.prod_filter_mul_prod_filter_not ℬ (fun B => Disjoint T B)]
  have h1 : ∏ B ∈ ℬ.filter (fun B => Disjoint T B), (1 - η * if Disjoint T B then (1 : ℝ) else 0)
      = (1 - η) ^ (ℬ.filter (fun B => Disjoint T B)).card := by
    calc ∏ B ∈ ℬ.filter (fun B => Disjoint T B), (1 - η * if Disjoint T B then (1 : ℝ) else 0)
        = ∏ _B ∈ ℬ.filter (fun B => Disjoint T B), (1 - η) :=
          Finset.prod_congr rfl fun B hB => by simp [(Finset.mem_filter.mp hB).2]
      _ = (1 - η) ^ (ℬ.filter (fun B => Disjoint T B)).card := Finset.prod_const _
  have h2 : ∏ B ∈ ℬ.filter (fun B => ¬ Disjoint T B), (1 - η * if Disjoint T B then (1 : ℝ) else 0)
      = 1 :=
    Finset.prod_eq_one fun B hB => by simp [(Finset.mem_filter.mp hB).2]
  rw [h1, h2, mul_one]

theorem markedAvoidVal_nonneg {α : Type*} [DecidableEq α]
    (ℬ : Finset (Finset α)) {η : ℝ} (hη1 : η ≤ 1) (T : Finset α) :
    0 ≤ markedAvoidVal ℬ η T := by
  rw [markedAvoidVal_eq_pow]
  have : 0 ≤ 1 - η := by linarith
  positivity

theorem markedAvoidVal_le_one {α : Type*} [DecidableEq α]
    (ℬ : Finset (Finset α)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (T : Finset α) :
    markedAvoidVal ℬ η T ≤ 1 := by
  rw [markedAvoidVal_eq_pow]
  exact pow_le_one₀ (by linarith) (by linarith)

theorem markedAvoidVal_mono {α : Type*} [DecidableEq α]
    (ℬ : Finset (Finset α)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {T₁ T₂ : Finset α} (hsub : T₁ ⊆ T₂) :
    markedAvoidVal ℬ η T₁ ≤ markedAvoidVal ℬ η T₂ := by
  rw [markedAvoidVal_eq_pow, markedAvoidVal_eq_pow]
  have hcard : (ℬ.filter (fun B => Disjoint T₂ B)).card ≤ (ℬ.filter (fun B => Disjoint T₁ B)).card :=
    Finset.card_le_card fun B hB => by
      rw [Finset.mem_filter] at hB ⊢
      exact ⟨hB.1, hB.2.mono_left hsub⟩
  exact pow_le_pow_of_le_one (by linarith) (by linarith) hcard

/-- Exact Bernoulli-marking convex-combination identity:
`markedAvoidVal ℬ η T = ∑_{S ⊆ ℬ} bernoulliWeight ℬ η S * 1_{∀ B ∈ S, ¬ Disjoint T B}`. -/
theorem markedAvoidVal_eq_sum_bernoulli {α : Type*} [DecidableEq α]
    (ℬ : Finset (Finset α)) (η : ℝ) (T : Finset α) :
    markedAvoidVal ℬ η T
      = ∑ S ∈ ℬ.powerset, bernoulliWeight ℬ η S * if (∀ B ∈ S, ¬ Disjoint T B) then (1 : ℝ) else 0 := by
  rw [markedAvoidVal_eq_pow]
  have hdisj := powersetProb_disjoint ℬ (ℬ.filter (fun B => Disjoint T B)) (Finset.filter_subset _ _) η
  rw [← hdisj]
  unfold powersetProb powersetExp
  refine Finset.sum_congr rfl fun S hS => ?_
  have hiff : Disjoint S (ℬ.filter (fun B => Disjoint T B)) ↔ ∀ B ∈ S, ¬ Disjoint T B := by
    rw [Finset.disjoint_left]
    constructor
    · intro h B hBS hd
      exact h hBS (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hS hBS, hd⟩)
    · intro h B hBS hBf
      exact h B hBS (Finset.mem_filter.mp hBf).2
  simp [hiff]

/-- Restoring forced-absent edges increases the expectation of any increasing function `f` under `powersetExp`. -/
theorem powersetExp_sdiff_le_of_increasing {α : Type*} [DecidableEq α] (S F₀ : Finset α)
    (hF₀ : F₀ ⊆ S) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : Finset α → ℝ}
    (hf : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset, T₁ ⊆ T₂ → f T₁ ≤ f T₂) :
    powersetExp (S \ F₀) p f ≤ powersetExp S p f := by
  have hmarg : powersetExp S p (fun T => f (T \ F₀)) = powersetExp (S \ F₀) p f := by
    rw [powersetExp_split S F₀ hF₀ p]
    have hinner : ∀ U ∈ F₀.powerset,
        powersetExp (S \ F₀) p (fun V => f ((U ∪ V) \ F₀)) = powersetExp (S \ F₀) p f := by
      intro U hU
      unfold powersetExp
      refine Finset.sum_congr rfl fun V hV => ?_
      have hUF : U ⊆ F₀ := Finset.mem_powerset.mp hU
      have hVF : Disjoint V F₀ := Finset.disjoint_sdiff.symm.mono_left (Finset.mem_powerset.mp hV)
      have hUV : (U ∪ V) \ F₀ = V := by
        ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨heU | heV, hneF⟩
          · exact (hneF (hUF heU)).elim
          · exact heV
        · intro heV
          exact ⟨Or.inr heV, Finset.disjoint_left.mp hVF heV⟩
      dsimp only; rw [hUV]
    calc ∑ U ∈ F₀.powerset, bernoulliWeight F₀ p U * powersetExp (S \ F₀) p (fun V => f ((U ∪ V) \ F₀))
        = ∑ U ∈ F₀.powerset, bernoulliWeight F₀ p U * powersetExp (S \ F₀) p f :=
          Finset.sum_congr rfl fun U hU => by rw [hinner U hU]
      _ = (∑ U ∈ F₀.powerset, bernoulliWeight F₀ p U) * powersetExp (S \ F₀) p f := (Finset.sum_mul _ _ _).symm
      _ = powersetExp (S \ F₀) p f := by rw [sum_bernoulliWeight F₀ p, one_mul]
  rw [← hmarg]
  unfold powersetExp
  refine Finset.sum_le_sum fun T hT => ?_
  exact mul_le_mul_of_nonneg_left
    (hf (T \ F₀) (Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hT)))
      T hT Finset.sdiff_subset)
    (bernoulliWeight_nonneg S hp0 hp1 T)

/-- Marginalization for `powersetExp`: a function depending only on `T \ B` has the same expectation on `S` and `S \ B`. -/
theorem powersetExp_sdiff_eq {α : Type*} [DecidableEq α] (S B : Finset α) (hB : B ⊆ S)
    (p : ℝ) (f : Finset α → ℝ) :
    powersetExp S p (fun T => f (T \ B)) = powersetExp (S \ B) p f := by
  rw [powersetExp_split S B hB p]
  have hinner : ∀ U ∈ B.powerset,
      powersetExp (S \ B) p (fun V => f ((U ∪ V) \ B)) = powersetExp (S \ B) p f := by
    intro U hU
    unfold powersetExp
    refine Finset.sum_congr rfl fun V hV => ?_
    have hUB : U ⊆ B := Finset.mem_powerset.mp hU
    have hVB : Disjoint V B := Finset.disjoint_sdiff.symm.mono_left (Finset.mem_powerset.mp hV)
    have hUV : (U ∪ V) \ B = V := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨heU | heV, hneB⟩
        · exact (hneB (hUB heU)).elim
        · exact heV
      · intro heV
        exact ⟨Or.inr heV, Finset.disjoint_left.mp hVB heV⟩
    dsimp only; rw [hUV]
  calc ∑ U ∈ B.powerset, bernoulliWeight B p U * powersetExp (S \ B) p (fun V => f ((U ∪ V) \ B))
      = ∑ U ∈ B.powerset, bernoulliWeight B p U * powersetExp (S \ B) p f :=
        Finset.sum_congr rfl fun U hU => by rw [hinner U hU]
    _ = (∑ U ∈ B.powerset, bernoulliWeight B p U) * powersetExp (S \ B) p f := (Finset.sum_mul _ _ _).symm
    _ = powersetExp (S \ B) p f := by rw [sum_bernoulliWeight B p, one_mul]

/-- Exact conditioning of `powersetExp` on `Disjoint T B`: multiplying by `1_{Disjoint T B}`
factors out `(1 - p)^|B|` and restricts to `S \ B`. -/
theorem powersetExp_disjoint_mul {α : Type*} [DecidableEq α] (S B : Finset α) (hB : B ⊆ S)
    (p : ℝ) (f : Finset α → ℝ) :
    powersetExp S p (fun T => (if Disjoint T B then (1 : ℝ) else 0) * f T)
      = (1 - p) ^ B.card * powersetExp (S \ B) p f := by
  rw [powersetExp_split S B hB p]
  rw [Finset.sum_eq_single ∅]
  · have hw0 : bernoulliWeight B p ∅ = (1 - p) ^ B.card := by simp [bernoulliWeight]
    rw [hw0]
    congr 1
    unfold powersetExp
    refine Finset.sum_congr rfl fun V hV => ?_
    have hVB : Disjoint V B := Finset.disjoint_sdiff.symm.mono_left (Finset.mem_powerset.mp hV)
    simp [hVB]
  · intro U hU hUne
    have hUsub : U ⊆ B := Finset.mem_powerset.mp hU
    rcases Finset.ne_empty_iff_nonempty.mp hUne with ⟨e, heU⟩
    refine mul_eq_zero_of_right _ ?_
    unfold powersetExp
    refine Finset.sum_eq_zero fun V _ => ?_
    have hnd : ¬ Disjoint (U ∪ V) B := fun hd =>
      Finset.disjoint_left.mp hd (Finset.mem_union_left V heU) (hUsub heU)
    simp [hnd]
  · intro hmem; exact (hmem (Finset.empty_mem_powerset B)).elim

/-- **Marked Harris–FKG Lower Bound (Product Form):**
For any `ℬ` of subsets of `S` and `p, η ∈ [0, 1]`,
`∏_{B ∈ ℬ} (1 - η * (1 - p)^{|B ∩ S|}) ≤ powersetExp S p (markedAvoidVal ℬ η)`. -/
theorem marked_janson_lower_prod {α : Type*} [DecidableEq α] (S : Finset α) {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ℬ : Finset (Finset α)) :
    ∏ B ∈ ℬ, (1 - η * (1 - p) ^ (B ∩ S).card)
      ≤ powersetExp S p (markedAvoidVal ℬ η) := by
  induction ℬ using Finset.induction_on with
  | empty =>
    simp [markedAvoidVal, powersetExp, sum_bernoulliWeight]
  | @insert B₀ ℬ' hnot ih =>
    rw [Finset.prod_insert hnot]
    have hsplit : markedAvoidVal (insert B₀ ℬ') η
        = fun T => (1 - η * if Disjoint T B₀ then (1 : ℝ) else 0) * markedAvoidVal ℬ' η T := by
      ext T; unfold markedAvoidVal; rw [Finset.prod_insert hnot]
    rw [hsplit]
    have hfkg := harris_fkg_powerset S hp0 hp1
      (f := fun T => 1 - η * if Disjoint T B₀ then (1 : ℝ) else 0)
      (g := markedAvoidVal ℬ' η)
      (fun T₁ _ T₂ _ hsub => by
        by_cases h2 : Disjoint T₂ B₀
        · have h1 : Disjoint T₁ B₀ := h2.mono_left hsub; simp [h1, h2]
        · by_cases h1 : Disjoint T₁ B₀
          · simp [h1, h2, hη0]
          · simp [h1, h2])
      (fun T₁ _ T₂ _ hsub => markedAvoidVal_mono ℬ' hη0 hη1 hsub)
    have hE0 : powersetExp S p (fun T => 1 - η * if Disjoint T B₀ then (1 : ℝ) else 0)
        = 1 - η * (1 - p) ^ (B₀ ∩ S).card := by
      have hrew : powersetExp S p (fun T => 1 - η * if Disjoint T B₀ then (1 : ℝ) else 0)
          = powersetExp S p (fun _ => 1) - η * powersetProb S p (fun T => Disjoint T (B₀ ∩ S)) := by
        unfold powersetProb powersetExp
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTS : T ⊆ S := Finset.mem_powerset.mp hT
        have hiff : Disjoint T B₀ ↔ Disjoint T (B₀ ∩ S) := by
          constructor
          · intro hd; exact hd.mono_right Finset.inter_subset_left
          · intro hd; rw [Finset.disjoint_left] at hd ⊢
            intro e heT heB; exact hd heT (Finset.mem_inter.mpr ⟨heB, hTS heT⟩)
        by_cases hd : Disjoint T (B₀ ∩ S)
        · simp only [hiff, hd, ↓reduceIte]; ring
        · simp only [hiff, hd, ↓reduceIte]; ring
      rw [hrew, powersetProb_disjoint S (B₀ ∩ S) Finset.inter_subset_right p]
      have h1 : powersetExp S p (fun _ => 1) = 1 := by
        unfold powersetExp; simp [sum_bernoulliWeight]
      rw [h1]
    have hnn0 : 0 ≤ 1 - η * (1 - p) ^ (B₀ ∩ S).card := by
      have hpow : (1 - p) ^ (B₀ ∩ S).card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      nlinarith
    calc
      (1 - η * (1 - p) ^ (B₀ ∩ S).card) * ∏ B ∈ ℬ', (1 - η * (1 - p) ^ (B ∩ S).card)
          ≤ (1 - η * (1 - p) ^ (B₀ ∩ S).card) * powersetExp S p (markedAvoidVal ℬ' η) :=
            mul_le_mul_of_nonneg_left ih hnn0
      _ = powersetExp S p (fun T => 1 - η * if Disjoint T B₀ then (1 : ℝ) else 0)
            * powersetExp S p (markedAvoidVal ℬ' η) := by rw [hE0]
      _ ≤ powersetExp S p (fun T => (1 - η * if Disjoint T B₀ then (1 : ℝ) else 0) * markedAvoidVal ℬ' η T) := hfkg

/-- **Marked Harris–FKG Exponential Lower Bound:**
If `η * (1 - p)^{|B ∩ S|} ≤ 1 / 2` for every `B ∈ ℬ`, then
`exp(-η * ∑_{B ∈ ℬ} (1 - p)^{|B ∩ S|} - η² * ∑_{B ∈ ℬ} ((1 - p)^{|B ∩ S|})²) ≤ powersetExp S p (markedAvoidVal ℬ η)`. -/
theorem marked_janson_lower_exp {α : Type*} [DecidableEq α] (S : Finset α) {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ℬ : Finset (Finset α)) (hsmall : ∀ B ∈ ℬ, η * (1 - p) ^ (B ∩ S).card ≤ 1 / 2) :
    Real.exp (-η * (∑ B ∈ ℬ, (1 - p) ^ (B ∩ S).card)
        - η ^ 2 * (∑ B ∈ ℬ, ((1 - p) ^ (B ∩ S).card) ^ 2))
      ≤ powersetExp S p (markedAvoidVal ℬ η) := by
  refine le_trans ?_ (marked_janson_lower_prod S hp0 hp1 hη0 hη1 ℬ)
  have hsum : -η * (∑ B ∈ ℬ, (1 - p) ^ (B ∩ S).card)
      - η ^ 2 * (∑ B ∈ ℬ, ((1 - p) ^ (B ∩ S).card) ^ 2)
      = ∑ B ∈ ℬ, (-(η * (1 - p) ^ (B ∩ S).card) - (η * (1 - p) ^ (B ∩ S).card) ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have h1 : -(∑ B ∈ ℬ, η * (1 - p) ^ (B ∩ S).card) = -η * ∑ B ∈ ℬ, (1 - p) ^ (B ∩ S).card := by
      rw [← Finset.mul_sum]; ring
    have h2 : ∑ B ∈ ℬ, (η * (1 - p) ^ (B ∩ S).card) ^ 2 = η ^ 2 * ∑ B ∈ ℬ, ((1 - p) ^ (B ∩ S).card) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ => mul_pow _ _ _
    rw [h1, h2]
  rw [hsum, Real.exp_sum]
  refine v3_prod_le_prod (fun B _ => (Real.exp_pos _).le) fun B hB => ?_
  set x := η * (1 - p) ^ (B ∩ S).card
  have hx0 : 0 ≤ x := mul_nonneg hη0 (pow_nonneg (by linarith) _)
  have hx12 : x ≤ 1 / 2 := hsmall B hB
  have h1mx : 0 < 1 - x := by linarith
  rw [← Real.exp_log h1mx]
  exact Real.exp_le_exp.mpr (le_log_one_sub_quad hx0 hx12)

/-- Single-step induction for the **Marked Janson Upper Bound**:
`E[markedAvoidVal (insert B₀ ℬ') η] ≤ exp(-η (1 - p)^|B₀| + η² ∑_{B ∈ ℬ', ¬Disj B₀ B} (1 - p)^|B₀ ∪ B|) * E[markedAvoidVal ℬ' η]`. -/
theorem marked_janson_upper_step {α : Type*} [DecidableEq α] (S : Finset α) {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (B₀ : Finset α) (hB₀ : B₀ ⊆ S) (ℬ' : Finset (Finset α)) (hℬ' : ∀ B ∈ ℬ', B ⊆ S)
    (hnot : B₀ ∉ ℬ') :
    powersetExp S p (markedAvoidVal (insert B₀ ℬ') η)
      ≤ Real.exp (-η * (1 - p) ^ B₀.card
          + η ^ 2 * ∑ B ∈ ℬ'.filter (fun B => ¬ Disjoint B₀ B), (1 - p) ^ (B₀ ∪ B).card)
        * powersetExp S p (markedAvoidVal ℬ' η) := by
  let N := ℬ'.filter (fun B => ¬ Disjoint B₀ B)
  let R := ℬ'.filter (fun B => Disjoint B₀ B)
  have hNR_prod : ∀ T, markedAvoidVal ℬ' η T = markedAvoidVal N η T * markedAvoidVal R η T := fun T => by
    unfold markedAvoidVal
    exact (Finset.prod_filter_mul_prod_filter_not ℬ' (fun B => ¬ Disjoint B₀ B) _).symm.trans (by
      congr 1; exact Finset.prod_congr (by ext B; simp [R]) fun _ _ => rfl)
  have hstep_id :
      powersetExp S p (markedAvoidVal (insert B₀ ℬ') η)
        = powersetExp S p (markedAvoidVal ℬ' η)
          - η * powersetExp S p (fun T => (if Disjoint T B₀ then (1 : ℝ) else 0) * markedAvoidVal ℬ' η T) := by
    unfold powersetExp
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    have h1 : markedAvoidVal (insert B₀ ℬ') η T
        = (1 - η * if Disjoint T B₀ then (1 : ℝ) else 0) * markedAvoidVal ℬ' η T := by
      unfold markedAvoidVal; rw [Finset.prod_insert hnot]
    rw [h1]; ring
  -- Lower bound the subtracted term `powersetExp S p (1_{Disjoint T B₀} * markedAvoidVal ℬ' η)`:
  have hcond : powersetExp S p (fun T => (if Disjoint T B₀ then (1 : ℝ) else 0) * markedAvoidVal ℬ' η T)
      = (1 - p) ^ B₀.card * powersetExp (S \ B₀) p (fun T => markedAvoidVal N η T * markedAvoidVal R η T) := by
    rw [powersetExp_disjoint_mul S B₀ hB₀ p (markedAvoidVal ℬ' η)]
    congr 1; unfold powersetExp
    exact Finset.sum_congr rfl fun T _ => by rw [hNR_prod T]
  have hfkg : powersetExp (S \ B₀) p (markedAvoidVal N η) * powersetExp (S \ B₀) p (markedAvoidVal R η)
      ≤ powersetExp (S \ B₀) p (fun T => markedAvoidVal N η T * markedAvoidVal R η T) :=
    harris_fkg_powerset (S \ B₀) hp0 hp1 (f := markedAvoidVal N η) (g := markedAvoidVal R η)
      (fun _ _ _ _ hsub => markedAvoidVal_mono N hη0 hη1 hsub)
      (fun _ _ _ _ hsub => markedAvoidVal_mono R hη0 hη1 hsub)
  -- `markedAvoidVal R η` depends only on `T \ B₀`, so `E_{S \ B₀}[f_R] = E_S[f_R] ≥ E_S[f_{ℬ'}]`:
  have hR_eq : powersetExp (S \ B₀) p (markedAvoidVal R η) = powersetExp S p (markedAvoidVal R η) := by
    rw [← powersetExp_sdiff_eq S B₀ hB₀ p (markedAvoidVal R η)]
    unfold powersetExp
    refine Finset.sum_congr rfl fun T _ => ?_
    congr 1; unfold markedAvoidVal
    refine Finset.prod_congr rfl fun B hB => ?_
    have hdisj_B : Disjoint B₀ B := (Finset.mem_filter.mp hB).2
    have hiff : Disjoint (T \ B₀) B ↔ Disjoint T B := by
      constructor
      · intro hd; rw [Finset.disjoint_left] at hd ⊢
        intro e heT heB
        have hne : e ∉ B₀ := fun h => Finset.disjoint_left.mp hdisj_B h heB
        exact hd (Finset.mem_sdiff.mpr ⟨heT, hne⟩) heB
      · intro hd; exact hd.mono_left Finset.sdiff_subset
    simp [hiff]
  have hR_ge : powersetExp S p (markedAvoidVal ℬ' η) ≤ powersetExp S p (markedAvoidVal R η) := by
    unfold powersetExp
    refine Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg S hp0 hp1 T)
    rw [hNR_prod T]
    have hN1 := markedAvoidVal_le_one N hη0 hη1 T
    have hR0 := markedAvoidVal_nonneg R hη1 T
    nlinarith
  -- Bernoulli lower bound on `markedAvoidVal N η T`: `1 - η * ∑_{B ∈ N} 1_{Disjoint T B} ≤ markedAvoidVal N η T`:
  have hbern : ∀ T, 1 - η * (∑ B ∈ N, if Disjoint T B then (1 : ℝ) else 0) ≤ markedAvoidVal N η T := by
    intro T
    rw [markedAvoidVal_eq_pow]
    have hcard : (∑ B ∈ N, if Disjoint T B then (1 : ℝ) else 0) = ((N.filter (fun B => Disjoint T B)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    -- Standard Bernoulli inequality `1 - m * η ≤ (1 - η)^m`:
    set m := (N.filter (fun B => Disjoint T B)).card
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : 0 ≤ 1 - η := by linarith
      have h2 : (1 - η * (m : ℝ)) * (1 - η) ≤ (1 - η) ^ m * (1 - η) :=
        mul_le_mul_of_nonneg_right ihm h1
      have h3 : 1 - η * ((m : ℝ) + 1) ≤ (1 - η * (m : ℝ)) * (1 - η) := by
        have : 0 ≤ η ^ 2 * (m : ℝ) := by positivity
        nlinarith
      linarith
  have hN_ge : 1 - η * (∑ B ∈ N, (1 - p) ^ (B \ B₀).card)
      ≤ powersetExp (S \ B₀) p (markedAvoidVal N η) := by
    have hsum_exp : powersetExp (S \ B₀) p (fun T => 1 - η * ∑ B ∈ N, if Disjoint T B then (1 : ℝ) else 0)
        = 1 - η * ∑ B ∈ N, (1 - p) ^ (B \ B₀).card := by
      unfold powersetExp
      have hsplit1 :
          ∑ T ∈ (S \ B₀).powerset, bernoulliWeight (S \ B₀) p T * (1 - η * ∑ B ∈ N, if Disjoint T B then (1 : ℝ) else 0)
            = (∑ T ∈ (S \ B₀).powerset, bernoulliWeight (S \ B₀) p T)
              - η * ∑ B ∈ N, powersetProb (S \ B₀) p (fun T => Disjoint T (B \ B₀)) := by
        have hrew2 :
            ∑ T ∈ (S \ B₀).powerset, bernoulliWeight (S \ B₀) p T * (η * ∑ B ∈ N, if Disjoint T B then (1 : ℝ) else 0)
              = η * ∑ B ∈ N, powersetProb (S \ B₀) p (fun T => Disjoint T (B \ B₀)) := by
          simp_rw [← mul_assoc, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ => ?_
          unfold powersetProb powersetExp
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTsub : T ⊆ S \ B₀ := Finset.mem_powerset.mp hT
          have hiff : Disjoint T B ↔ Disjoint T (B \ B₀) := by
            constructor
            · intro hd; exact hd.mono_right Finset.sdiff_subset
            · intro hd; rw [Finset.disjoint_left] at hd ⊢
              intro e heT heB
              exact hd heT (Finset.mem_sdiff.mpr ⟨heB, (Finset.mem_sdiff.mp (hTsub heT)).2⟩)
          by_cases hd : Disjoint T (B \ B₀)
          · simp only [hiff, hd, ↓reduceIte]; ring
          · simp only [hiff, hd, ↓reduceIte]; ring
        rw [← hrew2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun T _ => by ring
      rw [hsplit1, sum_bernoulliWeight]
      congr 2
      refine Finset.sum_congr rfl fun B hB => ?_
      have hBsub : B \ B₀ ⊆ S \ B₀ := Finset.sdiff_subset_sdiff (hℬ' B (Finset.mem_filter.mp hB).1) le_rfl
      exact powersetProb_disjoint (S \ B₀) (B \ B₀) hBsub p
    rw [← hsum_exp]
    unfold powersetExp
    exact Finset.sum_le_sum fun T _ =>
      mul_le_mul_of_nonneg_left (hbern T) (bernoulliWeight_nonneg _ hp0 hp1 T)
  -- Multiply by `(1 - p)^|B₀|` and use `|B₀| + |B \ B₀| = |B₀ ∪ B|`:
  have hmul_N :
      (1 - p) ^ B₀.card * (1 - η * ∑ B ∈ N, (1 - p) ^ (B \ B₀).card)
        = (1 - p) ^ B₀.card - η * ∑ B ∈ N, (1 - p) ^ (B₀ ∪ B).card := by
    rw [mul_sub, mul_one, mul_left_comm, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← pow_add]
    congr 1
    have hu : B₀ ∪ (B \ B₀) = B₀ ∪ B := Finset.union_sdiff_self_eq_union
    rw [← hu, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hEℬ'_nn : 0 ≤ powersetExp S p (markedAvoidVal ℬ' η) :=
    Finset.sum_nonneg fun T _ => mul_nonneg (bernoulliWeight_nonneg S hp0 hp1 T) (markedAvoidVal_nonneg ℬ' hη1 T)
  have hEN_nn : 0 ≤ powersetExp (S \ B₀) p (markedAvoidVal N η) :=
    Finset.sum_nonneg fun T _ => mul_nonneg (bernoulliWeight_nonneg _ hp0 hp1 T) (markedAvoidVal_nonneg N hη1 T)
  have hER_ge : powersetExp S p (markedAvoidVal ℬ' η) ≤ powersetExp (S \ B₀) p (markedAvoidVal R η) := by
    rw [hR_eq]; exact hR_ge
  have hprod_lb :
      ((1 - p) ^ B₀.card - η * ∑ B ∈ N, (1 - p) ^ (B₀ ∪ B).card)
          * powersetExp S p (markedAvoidVal ℬ' η)
        ≤ powersetExp S p (fun T => (if Disjoint T B₀ then (1 : ℝ) else 0) * markedAvoidVal ℬ' η T) := by
    rw [hcond, ← hmul_N, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
    calc
      (1 - η * ∑ B ∈ N, (1 - p) ^ (B \ B₀).card) * powersetExp S p (markedAvoidVal ℬ' η)
          ≤ powersetExp (S \ B₀) p (markedAvoidVal N η) * powersetExp S p (markedAvoidVal ℬ' η) :=
            mul_le_mul_of_nonneg_right hN_ge hEℬ'_nn
      _ ≤ powersetExp (S \ B₀) p (markedAvoidVal N η) * powersetExp (S \ B₀) p (markedAvoidVal R η) :=
            mul_le_mul_of_nonneg_left hER_ge hEN_nn
      _ ≤ powersetExp (S \ B₀) p (fun T => markedAvoidVal N η T * markedAvoidVal R η T) := hfkg
  have hlin : powersetExp S p (markedAvoidVal (insert B₀ ℬ') η)
      ≤ (1 - η * (1 - p) ^ B₀.card + η ^ 2 * ∑ B ∈ N, (1 - p) ^ (B₀ ∪ B).card)
          * powersetExp S p (markedAvoidVal ℬ' η) := by
    rw [hstep_id]
    have := mul_le_mul_of_nonneg_left hprod_lb hη0
    linarith
  have hexp := Real.add_one_le_exp (-η * (1 - p) ^ B₀.card + η ^ 2 * ∑ B ∈ N, (1 - p) ^ (B₀ ∪ B).card)
  have h2 := mul_le_mul_of_nonneg_right (show 1 - η * (1 - p) ^ B₀.card + η ^ 2 * ∑ B ∈ N, (1 - p) ^ (B₀ ∪ B).card
      ≤ Real.exp (-η * (1 - p) ^ B₀.card + η ^ 2 * ∑ B ∈ N, (1 - p) ^ (B₀ ∪ B).card) by linarith) hEℬ'_nn
  linarith

/-- **Unconditional Finite Marked Janson Upper Bound:**
For ANY finite ground set `S`, ANY `p, η ∈ [0, 1]`, and ANY family `ℬ` of subsets of `S`:
`powersetExp S p (markedAvoidVal ℬ η) ≤ exp(-η * ∑_{B ∈ ℬ} (1 - p)^|B| + (η² / 2) * jansonDelta ℬ p)`. -/
theorem marked_janson_upper_exp {α : Type*} [DecidableEq α] (S : Finset α) {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ℬ : Finset (Finset α)) (hℬ : ∀ B ∈ ℬ, B ⊆ S) :
    powersetExp S p (markedAvoidVal ℬ η)
      ≤ Real.exp (-η * (∑ B ∈ ℬ, (1 - p) ^ B.card) + (η ^ 2 / 2) * jansonDelta ℬ p) := by
  induction ℬ using Finset.induction_on with
  | empty =>
    simp [markedAvoidVal, powersetExp, sum_bernoulliWeight, jansonDelta]
  | @insert B₀ ℬ' hnot ih =>
    have hB₀ : B₀ ⊆ S := hℬ B₀ (Finset.mem_insert_self B₀ ℬ')
    have hℬ' : ∀ B ∈ ℬ', B ⊆ S := fun B hB => hℬ B (Finset.mem_insert_of_mem hB)
    have hstep := marked_janson_upper_step S hp0 hp1 hη0 hη1 B₀ hB₀ ℬ' hℬ' hnot
    have hih := ih hℬ'
    have hdelta : jansonDelta (insert B₀ ℬ') p
        = jansonDelta ℬ' p +
          2 * ∑ B ∈ ℬ'.filter (fun B => ¬ Disjoint B₀ B), (1 - p) ^ (B₀ ∪ B).card := by
      unfold jansonDelta
      rw [Finset.sum_insert hnot]
      have hfirst : (insert B₀ ℬ').filter (fun B₂ => B₂ ≠ B₀ ∧ ¬ Disjoint B₀ B₂)
          = ℬ'.filter (fun B₂ => ¬ Disjoint B₀ B₂) := by
        ext B; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hB, hne, hnd⟩
          · exact (hne rfl).elim
          · exact ⟨hB, hnd⟩
        · rintro ⟨hB, hnd⟩
          exact ⟨Or.inr hB, fun heq => hnot (heq ▸ hB), hnd⟩
      rw [hfirst]
      have hrest :
          ∑ B₁ ∈ ℬ', ∑ B₂ ∈ (insert B₀ ℬ').filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂),
              (1 - p) ^ (B₁ ∪ B₂).card
            = (∑ B₁ ∈ ℬ', ∑ B₂ ∈ ℬ'.filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂),
                (1 - p) ^ (B₁ ∪ B₂).card)
              + ∑ B₁ ∈ ℬ'.filter (fun B => ¬ Disjoint B₀ B), (1 - p) ^ (B₀ ∪ B₁).card := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B₁ hB₁ => ?_
        have hne01 : B₀ ≠ B₁ := fun h => hnot (h ▸ hB₁)
        by_cases hnd : ¬ Disjoint B₀ B₁
        · have hnd' : ¬ Disjoint B₁ B₀ := fun hd => hnd hd.symm
          have hfilt : (insert B₀ ℬ').filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂)
              = insert B₀ (ℬ'.filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂)) := by
            ext B; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hB, hne, hd⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hB, hne, hd⟩
            · rintro (rfl | ⟨hB, hne, hd⟩)
              · exact ⟨Or.inl rfl, hne01, hnd'⟩
              · exact ⟨Or.inr hB, hne, hd⟩
          have hnot_filt : B₀ ∉ ℬ'.filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂) :=
            fun hm => hnot (Finset.mem_filter.mp hm).1
          rw [hfilt, Finset.sum_insert hnot_filt, ite_eq_left_iff.mpr (fun h => (h hnd).elim),
            Finset.union_comm B₁ B₀, add_comm]
        · have hnd' : Disjoint B₁ B₀ := (not_not.mp hnd).symm
          have hfilt : (insert B₀ ℬ').filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂)
              = ℬ'.filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂) := by
            ext B; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hB, hne, hd⟩
              · exact (hd hnd').elim
              · exact ⟨hB, hne, hd⟩
            · rintro ⟨hB, hne, hd⟩
              exact ⟨Or.inr hB, hne, hd⟩
          rw [hfilt, ite_eq_right_iff.mpr (fun h => (hnd h).elim), add_zero]
      rw [hrest]; ring
    calc
      powersetExp S p (markedAvoidVal (insert B₀ ℬ') η)
          ≤ Real.exp (-η * (1 - p) ^ B₀.card
              + η ^ 2 * ∑ B ∈ ℬ'.filter (fun B => ¬ Disjoint B₀ B), (1 - p) ^ (B₀ ∪ B).card)
            * powersetExp S p (markedAvoidVal ℬ' η) := hstep
      _ ≤ Real.exp (-η * (1 - p) ^ B₀.card
              + η ^ 2 * ∑ B ∈ ℬ'.filter (fun B => ¬ Disjoint B₀ B), (1 - p) ^ (B₀ ∪ B).card)
            * Real.exp (-η * (∑ B ∈ ℬ', (1 - p) ^ B.card) + (η ^ 2 / 2) * jansonDelta ℬ' p) :=
            mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
      _ = Real.exp (-η * (∑ B ∈ insert B₀ ℬ', (1 - p) ^ B.card)
            + (η ^ 2 / 2) * jansonDelta (insert B₀ ℬ') p) := by
            rw [← Real.exp_add, Finset.sum_insert hnot, hdelta]
            congr 1; ring

/-- **Restored-Edges Marked Janson Upper Bound (`139B` §13.1):**
After forcing `F₀ ⊆ S` absent, `E_{S \ F₀, p}[markedAvoidVal ℬ η]` is bounded above by the
unconditioned marked Janson bound on `S`. -/
theorem marked_janson_upper_sdiff_exp {α : Type*} [DecidableEq α] (S F₀ : Finset α) (hF₀ : F₀ ⊆ S)
    {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ℬ : Finset (Finset α)) (hℬ : ∀ B ∈ ℬ, B ⊆ S) :
    powersetExp (S \ F₀) p (markedAvoidVal ℬ η)
      ≤ Real.exp (-η * (∑ B ∈ ℬ, (1 - p) ^ B.card) + (η ^ 2 / 2) * jansonDelta ℬ p) :=
  (powersetExp_sdiff_le_of_increasing S F₀ hF₀ hp0 hp1 fun _ _ _ _ hsub =>
    markedAvoidVal_mono ℬ hη0 hη1 hsub).trans (marked_janson_upper_exp S hp0 hp1 hη0 hη1 ℬ hℬ)

/-! ### Part 2: Fixed-Card Expectation `fixedCardExp` & Exact Fixed-`M` Transfer -/

/-- Uniform expectation of `f` over `M`-element subsets of an edge universe `U`. -/
noncomputable def fixedCardExp {α : Type*} (U : Finset α) (M : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ T ∈ U.powersetCard M, f T) / (U.card.choose M : ℝ)

theorem fixedCardExp_nonneg {α : Type*} (U : Finset α) (M : ℕ) {f : Finset α → ℝ}
    (hf : ∀ T ∈ U.powersetCard M, 0 ≤ f T) :
    0 ≤ fixedCardExp U M f := by
  unfold fixedCardExp
  exact div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg _)

/-- Exact Bernoulli-marking expansion of `fixedCardExp U M (markedAvoidVal ℬ η)` into `fixedCardProb`. -/
theorem fixedCardExp_markedAvoidVal_eq_sum {α : Type*} [DecidableEq α]
    (U : Finset α) (M : ℕ) (ℬ : Finset (Finset α)) (η : ℝ) :
    fixedCardExp U M (markedAvoidVal ℬ η)
      = ∑ S ∈ ℬ.powerset, bernoulliWeight ℬ η S
          * fixedCardProb U M (fun T => ∀ B ∈ S, ¬ Disjoint T B) := by
  unfold fixedCardExp fixedCardProb
  simp_rw [markedAvoidVal_eq_sum_bernoulli]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]
  congr 2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2; ext T; simp

/-- Exact Bernoulli-marking expansion of `powersetExp U p (markedAvoidVal ℬ η)` into `powersetProb`. -/
theorem powersetExp_markedAvoidVal_eq_sum {α : Type*} [DecidableEq α]
    (U : Finset α) (p : ℝ) (ℬ : Finset (Finset α)) (η : ℝ) :
    powersetExp U p (markedAvoidVal ℬ η)
      = ∑ S ∈ ℬ.powerset, bernoulliWeight ℬ η S
          * powersetProb U p (fun T => ∀ B ∈ S, ¬ Disjoint T B) := by
  unfold powersetProb powersetExp
  simp_rw [markedAvoidVal_eq_sum_bernoulli, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  refine Finset.sum_congr rfl fun T _ => by
    split_ifs <;> ring

/-- Exact Binomial mixture decomposition of `powersetExp U p f` into `fixedCardExp U j f`. -/
theorem powersetExp_eq_sum_fixedCardExp {α : Type*} [DecidableEq α]
    (U : Finset α) (p : ℝ) (f : Finset α → ℝ) :
    powersetExp U p f
      = ∑ j ∈ Finset.range (U.card + 1), binomProb U.card p j * fixedCardExp U j f := by
  unfold powersetExp
  have hpart :
      ∑ T ∈ U.powerset, bernoulliWeight U p T * f T
        = ∑ j ∈ Finset.range (U.card + 1),
            ∑ T ∈ U.powerset.filter (fun T => T.card = j), bernoulliWeight U p T * f T := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (U.card + 1))]
    intro T hT
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT)))
  rw [hpart]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ U.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfilt : U.powerset.filter (fun T => T.card = j) = U.powersetCard j := by
    ext T; simp [Finset.mem_powersetCard, Finset.mem_powerset]
  rw [hfilt]
  have hconst : ∀ T ∈ U.powersetCard j,
      bernoulliWeight U p T * f T = (p ^ j * (1 - p) ^ (U.card - j)) * f T := fun T hT => by
    rw [bernoulliWeight, (Finset.mem_powersetCard.mp hT).2]
  rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
  unfold binomProb fixedCardExp
  have hch : (U.card.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjle).ne'
  field_simp [hch]

/-- Exact monotonicity of `fixedCardExp U M (markedAvoidVal ℬ η)` in `M`! -/
theorem fixedCardExp_markedAvoidVal_mono_card {α : Type*} [DecidableEq α]
    (U : Finset α) {M₁ M₂ : ℕ} (h12 : M₁ ≤ M₂) (h2U : M₂ ≤ U.card)
    (ℬ : Finset (Finset α)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    fixedCardExp U M₁ (markedAvoidVal ℬ η) ≤ fixedCardExp U M₂ (markedAvoidVal ℬ η) := by
  rw [fixedCardExp_markedAvoidVal_eq_sum, fixedCardExp_markedAvoidVal_eq_sum]
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg ℬ hη0 hη1 S)
  exact fixedCardProb_mono_card U h12 h2U fun _ _ _ _ hsub h B hB hd => h B hB (hd.mono_left hsub)

/-- **Fixed-`M` Upper Transfer for `markedAvoidVal` (`139B` §13.1):**
`fixedCardExp U M (markedAvoidVal ℬ η) * P_{U, pHi}(|T| ≥ M) ≤ powersetExp U pHi (markedAvoidVal ℬ η)`. -/
theorem fixedCardExp_markedAvoidVal_mul_tail_le {α : Type*} [DecidableEq α]
    (U : Finset α) {M : ℕ} (hM : M ≤ U.card) {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ℬ : Finset (Finset α)) :
    fixedCardExp U M (markedAvoidVal ℬ η) * powersetProb U p (fun T => M ≤ T.card)
      ≤ powersetExp U p (markedAvoidVal ℬ η) := by
  rw [fixedCardExp_markedAvoidVal_eq_sum, powersetExp_markedAvoidVal_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (fixedCardProb_mul_tail_le_powersetProb U hM hp0 hp1 fun _ _ _ _ hsub h B hB hd =>
      h B hB (hd.mono_left hsub))
    (bernoulliWeight_nonneg ℬ hη0 hη1 S)

/-- **Fixed-`M` Relative Lower Transfer for `markedAvoidVal` (`139B` §13.1):**
For any cutoff `M ≤ M_cut ≤ |U|` and upper bound `g(j)` on `fixedCardExp U j (markedAvoidVal ℬ η)`
for `M < j ≤ M_cut`:
`powersetExp U pLo (markedAvoidVal ℬ η) - ∑_{j ∈ (M, M_cut]} Bin(j) g(j) - P_{U, pLo}(|T| > M_cut)
  ≤ fixedCardExp U M (markedAvoidVal ℬ η)`. -/
theorem fixedCardExp_markedAvoidVal_ge_relative {α : Type*} [DecidableEq α]
    (U : Finset α) {M M_cut : ℕ} (hMM : M ≤ M_cut) (hcut : M_cut ≤ U.card) {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ℬ : Finset (Finset α)) (g : ℕ → ℝ)
    (hg : ∀ j, M < j → j ≤ M_cut → fixedCardExp U j (markedAvoidVal ℬ η) ≤ g j) :
    powersetExp U p (markedAvoidVal ℬ η)
      - (∑ j ∈ Finset.Ioc M M_cut, binomProb U.card p j * g j)
      - powersetProb U p (fun T => M_cut < T.card)
      ≤ fixedCardExp U M (markedAvoidVal ℬ η) := by
  rw [powersetExp_eq_sum_fixedCardExp]
  have htail_eq : powersetProb U p (fun T => M_cut < T.card)
      = ∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => M_cut < j), binomProb U.card p j := by
    rw [powersetProb_eq_sum_fixedCardProb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ U.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hgt : M_cut < j
    · rw [fixedCardProb_eq_one_of_forall U hjle (fun T hT => (Finset.mem_powersetCard.mp hT).2 ▸ hgt)]
      simp [hgt]
    · rw [fixedCardProb_eq_zero_of_forall U j (fun T hT hlt => hgt ((Finset.mem_powersetCard.mp hT).2 ▸ hlt))]
      simp [hgt]
  have hsplit :
      ∑ j ∈ Finset.range (U.card + 1), binomProb U.card p j * fixedCardExp U j (markedAvoidVal ℬ η)
        = (∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => j ≤ M),
            binomProb U.card p j * fixedCardExp U j (markedAvoidVal ℬ η))
        + (∑ j ∈ Finset.Ioc M M_cut,
            binomProb U.card p j * fixedCardExp U j (markedAvoidVal ℬ η))
        + (∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => M_cut < j),
            binomProb U.card p j * fixedCardExp U j (markedAvoidVal ℬ η)) := by
    have hIoc_eq : Finset.Ioc M M_cut
        = (Finset.range (U.card + 1)).filter (fun j => M < j ∧ j ≤ M_cut) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range]; omega
    rw [hIoc_eq, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : j ≤ M
    · have h2 : ¬ (M < j ∧ j ≤ M_cut) := by omega
      have h3 : ¬ (M_cut < j) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : j ≤ M_cut
      · have h12 : M < j ∧ j ≤ M_cut := ⟨by omega, h2⟩
        have h3 : ¬ (M_cut < j) := by omega
        simp [h1, h12, h3]
      · have h12 : ¬ (M < j ∧ j ≤ M_cut) := by omega
        have h3 : M_cut < j := by omega
        simp [h1, h12, h3]
  have hpart1 :
      ∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => j ≤ M),
          binomProb U.card p j * fixedCardExp U j (markedAvoidVal ℬ η)
        ≤ fixedCardExp U M (markedAvoidVal ℬ η) := by
    calc
      _ ≤ ∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => j ≤ M),
            binomProb U.card p j * fixedCardExp U M (markedAvoidVal ℬ η) := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (fixedCardExp_markedAvoidVal_mono_card U (Finset.mem_filter.mp hj).2 (hMM.trans hcut) ℬ hη0 hη1)
            (binomProb_nonneg hp0 hp1)
      _ = (∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => j ≤ M), binomProb U.card p j)
            * fixedCardExp U M (markedAvoidVal ℬ η) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * fixedCardExp U M (markedAvoidVal ℬ η) := by
          refine mul_le_mul_of_nonneg_right ?_ (fixedCardExp_nonneg U M fun _ _ => markedAvoidVal_nonneg ℬ hη1 _)
          have hsum1 : ∑ j ∈ Finset.range (U.card + 1), binomProb U.card p j = 1 := by
            have h := powersetProb_eq_sum_fixedCardProb U p (fun _ => True)
            rw [powersetProb_univ] at h; rw [h]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [fixedCardProb_eq_one_of_forall U (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (fun _ _ => trivial), mul_one]
          rw [← hsum1]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => binomProb_nonneg hp0 hp1
      _ = fixedCardExp U M (markedAvoidVal ℬ η) := one_mul _
  have hpart2 :
      ∑ j ∈ Finset.Ioc M M_cut, binomProb U.card p j * fixedCardExp U j (markedAvoidVal ℬ η)
        ≤ ∑ j ∈ Finset.Ioc M M_cut, binomProb U.card p j * g j :=
    Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hg j (Finset.mem_Ioc.mp hj).1 (Finset.mem_Ioc.mp hj).2) (binomProb_nonneg hp0 hp1)
  have hpart3 :
      ∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => M_cut < j),
          binomProb U.card p j * fixedCardExp U j (markedAvoidVal ℬ η)
        ≤ powersetProb U p (fun T => M_cut < T.card) := by
    rw [htail_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    have hle1 : fixedCardExp U j (markedAvoidVal ℬ η) ≤ 1 := by
      unfold fixedCardExp
      by_cases h0 : (U.card.choose j : ℝ) = 0
      · rw [h0, div_zero]; norm_num
      · have hpos : (0 : ℝ) < (U.card.choose j : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
        rw [div_le_one hpos]
        calc ∑ T ∈ U.powersetCard j, markedAvoidVal ℬ η T
            ≤ ∑ _T ∈ U.powersetCard j, (1 : ℝ) := Finset.sum_le_sum fun T _ => markedAvoidVal_le_one ℬ hη0 hη1 T
          _ = (U.card.choose j : ℝ) := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
    have hbp := binomProb_nonneg (N := U.card) (j := j) hp0 hp1
    nlinarith
  linarith

/-- **Exact Bridge from `G(n, M)` Conditioned on `Disjoint G.edgeFinset F₀` to `fixedCardExp`:**
If `H₀ ⊆ univ.powersetCard a` consists of `a`-sets whose internal pairs are all in `F₀ ⊆ edgePairs n`,
and `a ≥ 2`, `η = 1 - exp(-u)`, then:
`E_{G(n, M)}[1_{Disjoint G F₀} * exp(-u * I_a(G))]
  = P_{G(n, M)}(Disjoint G F₀) * exp(-u * |H₀|) * fixedCardExp (edgePairs n \ F₀) M (markedAvoidVal (extraIndepEdgeFamily n a H₀) η)`. -/
theorem gnmExp_cond_disjoint_exp_neg_indepSetCount {n M a : ℕ} (ha : 2 ≤ a)
    {F₀ : Finset (Sym2 (Fin n))} (hF₀ : F₀ ⊆ edgePairs n)
    (H₀ : Finset (Finset (Fin n)))
    (hH₀_sub : H₀ ⊆ Finset.univ.powersetCard a)
    (hH₀_forced : ∀ W ∈ H₀, indepEdges W ⊆ F₀)
    (u : ℝ) :
    gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ then Real.exp (-u * (indepSetCount G a : ℝ)) else 0)
      = gnmProb n M (fun G => Disjoint G.edgeFinset F₀)
        * Real.exp (-u * (H₀.card : ℝ))
        * fixedCardExp (edgePairs n \ F₀) M (markedAvoidVal (extraIndepEdgeFamily n a H₀) (1 - Real.exp (-u))) := by
  set η : ℝ := 1 - Real.exp (-u)
  have h1mη : 1 - η = Real.exp (-u) := by dsimp only [η]; ring
  have hdisj_prob : gnmProb n M (fun G => Disjoint G.edgeFinset F₀)
      = (((edgePairs n \ F₀).card.choose M : ℝ)) / ((n.choose 2).choose M : ℝ) := by
    have h := gnmProb_sub_edges (n := n) (m := M) ∅ F₀ (Finset.empty_subset _) hF₀
      (Finset.disjoint_empty_left F₀) (Nat.zero_le M)
    have hcard : (edgePairs n \ F₀).card = n.choose 2 - F₀.card := by
      rw [Finset.card_sdiff_of_subset hF₀, card_edgePairs]
    rw [hcard]
    convert h using 1
    · unfold gnmProb; congr 1
      refine congrArg (fun S : Finset (SimpleGraph (Fin n)) => (S.card : ℝ)) ?_
      ext G; simp [disjoint_comm]
    · simp
  -- Pointwise identity for any `G` with `Disjoint G.edgeFinset F₀`:
  have hpt : ∀ G : SimpleGraph (Fin n), Disjoint G.edgeFinset F₀ →
      Real.exp (-u * (indepSetCount G a : ℝ))
        = Real.exp (-u * (H₀.card : ℝ))
          * markedAvoidVal (extraIndepEdgeFamily n a H₀) η G.edgeFinset := by
    intro G hG
    rw [markedAvoidVal_eq_pow, h1mη, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    -- Show `indepSetCount G a = H₀.card + |{B ∈ extraIndepEdgeFamily n a H₀ : Disjoint G.edgeFinset B}|`:
    have hinj : Set.InjOn (indepEdges (n := n)) (((Finset.univ.powersetCard a) \ H₀ : Finset _) : Set _) :=
      (indepEdges_injOn_powersetCard ha).mono (by exact_mod_cast Finset.sdiff_subset)
    have hcard_extra :
        ((extraIndepEdgeFamily n a H₀).filter (fun B => Disjoint G.edgeFinset B)).card
          = (((Finset.univ.powersetCard a) \ H₀).filter (fun W => isIndepSet G W)).card := by
      unfold extraIndepEdgeFamily
      have hfilt : (((Finset.univ.powersetCard a) \ H₀).image indepEdges).filter (fun B => Disjoint G.edgeFinset B)
          = (((Finset.univ.powersetCard a) \ H₀).filter (fun W => isIndepSet G W)).image indepEdges := by
        ext B; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨W, hW, rfl⟩, hd⟩
          exact ⟨W, ⟨hW, (isIndepSet_iff_disjoint_edgeFinset G W).mpr hd.symm⟩, rfl⟩
        · rintro ⟨W, ⟨hW, hi⟩, rfl⟩
          exact ⟨⟨W, hW, rfl⟩, ((isIndepSet_iff_disjoint_edgeFinset G W).mp hi).symm⟩
      rw [hfilt, Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast Finset.filter_subset _ _))]
    have hsplit_indep :
        indepSetCount G a = H₀.card + (((Finset.univ.powersetCard a) \ H₀).filter (fun W => isIndepSet G W)).card := by
      unfold indepSetCount
      have hu : (Finset.univ.powersetCard a).filter (fun W => isIndepSet G W)
          = H₀ ∪ (((Finset.univ.powersetCard a) \ H₀).filter (fun W => isIndepSet G W)) := by
        ext W; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hWa, hi⟩
          by_cases hW : W ∈ H₀
          · exact Or.inl hW
          · exact Or.inr ⟨⟨hWa, hW⟩, hi⟩
        · rintro (hW | ⟨⟨hWa, _⟩, hi⟩)
          · exact ⟨hH₀_sub hW, (isIndepSet_iff_disjoint_edgeFinset G W).mpr (hG.mono_right (hH₀_forced W hW)).symm⟩
          · exact ⟨hWa, hi⟩
      have hd : Disjoint H₀ (((Finset.univ.powersetCard a) \ H₀).filter (fun W => isIndepSet G W)) := by
        rw [Finset.disjoint_left]; intro W hW h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 hW
      rw [hu, Finset.card_union_of_disjoint hd]
    rw [hcard_extra, hsplit_indep, Nat.cast_add]; ring
  rw [hdisj_prob]
  unfold gnmExp fixedCardExp
  by_cases hM : M ≤ (edgePairs n \ F₀).card
  · have hch_ne : ((edgePairs n \ F₀).card.choose M : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hM).ne'
    have hsum_bij :
        ∑ G ∈ graphsWithEdges n M,
            (if Disjoint G.edgeFinset F₀ then Real.exp (-u * (indepSetCount G a : ℝ)) else 0)
          = Real.exp (-u * (H₀.card : ℝ))
              * ∑ E ∈ (edgePairs n \ F₀).powersetCard M,
                  markedAvoidVal (extraIndepEdgeFamily n a H₀) η E := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_ ?_
      · intro G hG
        rw [Finset.mem_filter] at hG
        simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hG
        exact Finset.mem_powersetCard.mpr ⟨fun e he =>
          Finset.mem_sdiff.mpr ⟨edgeFinset_subset_edgePairs G he, Finset.disjoint_left.mp hG.2 he⟩, hG.1⟩
      · intro G₁ _ G₂ _ heq; exact SimpleGraph.edgeFinset_inj.mp heq
      · intro E hE
        rw [Finset.mem_powersetCard] at hE
        have hEsub : E ⊆ edgePairs n := hE.1.trans Finset.sdiff_subset
        refine ⟨graphOfFinset E, ?_, edgeFinset_graphOfFinset hEsub⟩
        rw [Finset.mem_filter]
        simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          edgeFinset_graphOfFinset hEsub]
        exact ⟨hE.2, Finset.disjoint_sdiff.symm.mono_left hE.1⟩
      · intro G hG
        exact hpt G (Finset.mem_filter.mp hG).2
    rw [hsum_bij]
    field_simp [hch_ne]
  · have hch0 : ((edgePairs n \ F₀).card.choose M : ℝ) = 0 := by
      exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hM)
    have hsum0 : ∑ G ∈ graphsWithEdges n M,
        (if Disjoint G.edgeFinset F₀ then Real.exp (-u * (indepSetCount G a : ℝ)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun G hG => ?_
      simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hG
      have hnd : ¬ Disjoint G.edgeFinset F₀ := fun hd => by
        have hsub : G.edgeFinset ⊆ edgePairs n \ F₀ := fun e he =>
          Finset.mem_sdiff.mpr ⟨edgeFinset_subset_edgePairs G he, Finset.disjoint_left.mp hd he⟩
        have hle := Finset.card_le_card hsub
        rw [hG] at hle; exact hM hle
      simp [hnd]
    rw [hch0, hsum0]; simp

/-! ### Part 3: Elementary 3-Case Forced-Pair Excess Bound (`140F` Item #4 / `139B` §13.1) -/

/-- Elementary Stirling upper bound: for all `b ≥ 1`,
`b! ≤ e * b * (b / e)^b`. Proved in 6 lines by induction using `log(1 - 1/(b+1)) ≤ -1/(b+1)`. -/
theorem factorial_le_exp_mul_pow_div_exp :
    ∀ {b : ℕ}, 1 ≤ b → (b.factorial : ℝ) ≤ Real.exp 1 * (b : ℝ) * ((b : ℝ) / Real.exp 1) ^ b := by
  intro b hb
  induction b with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      rw [mul_one_div_cancel he]
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hprev := ih hk1
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      -- Key step: `exp 1 ≤ ((k + 2) / (k + 1)) ^ (k + 2)` from `log(1 - 1/(k+2)) ≤ -1/(k+2)`:
      have hexp_step : Real.exp 1 ≤ (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 2) := by
        have hpos_frac : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos_frac
        have hsub : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -(1 / ((k + 2 : ℕ) : ℝ)) := by
          push_cast; field_simp [hk2pos.ne']; ring
        rw [hsub] at hlog
        have hlog_inv : 1 / ((k + 2 : ℕ) : ℝ) ≤ Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div hkpos.ne' hk2pos.ne'] at hlog
          rw [Real.log_div hk2pos.ne' hkpos.ne']
          linarith
        have hmul : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlog_inv hk2pos.le
          rwa [mul_one_div_cancel hk2pos.ne'] at this
        have hpow_eq : Real.exp (((k + 2 : ℕ) : ℝ) * Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)))
            = (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 2) := by
          rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
        rw [← hpow_eq]
        exact Real.exp_le_exp.mpr hmul
      have hpow_step : ((k + 1 : ℕ) : ℝ) ^ (k + 2) * Real.exp 1 ≤ ((k + 2 : ℕ) : ℝ) ^ (k + 2) := by
        have hmul := mul_le_mul_of_nonneg_left hexp_step (pow_nonneg hkpos.le (k + 2))
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero (k + 2) hkpos.ne')] at hmul
        exact hmul
      rw [Nat.factorial_succ, Nat.cast_mul]
      calc
        ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)
            ≤ ((k + 2 : ℕ) : ℝ) * (Real.exp 1 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left hprev hk2pos.le
        _ = Real.exp 1 * ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (k + 2) * Real.exp 1 / (Real.exp 1) ^ (k + 2)) := by
              rw [div_pow, pow_succ ((k + 1 : ℕ) : ℝ) (k + 1), pow_succ (Real.exp 1) (k + 1)]
              field_simp [he_pos.ne']
        _ ≤ Real.exp 1 * ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) ^ (k + 2) / (Real.exp 1) ^ (k + 2)) := by
              gcongr
        _ = Real.exp 1 * ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) / Real.exp 1) ^ (k + 2) := by
              rw [div_pow]

/-- Elementary binomial ratio bound: for `s ≤ a < n`,
`((n - c).choose (a - s) : ℝ) / (n.choose a : ℝ) ≤ (a / (n - a)) ^ s`. -/
theorem choose_sub_div_choose_le {n a c s : ℕ} (hs : s ≤ a) (han : a < n) :
    (((n - c).choose (a - s) : ℝ)) / (n.choose a : ℝ)
      ≤ ((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ s := by
  have hle_nc : ((n - c).choose (a - s) : ℝ) ≤ (n.choose (a - s) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (a - s) (Nat.sub_le n c)
  have hna_pos : (0 : ℝ) < (n.choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine le_trans (div_le_div_of_nonneg_right hle_nc hna_pos.le) ?_
  clear hle_nc
  induction s with
  | zero => simp [hna_pos.ne']
  | succ m ih =>
    have hm : m ≤ a := by omega
    have hprev := ih hm
    have hstep_nat : n.choose (a - (m + 1)) * (n - (a - (m + 1))) = n.choose (a - m) * (a - m) := by
      have h1 : a - m = (a - (m + 1)) + 1 := by omega
      have h2 := Nat.choose_succ_right_eq n (a - (m + 1))
      rw [← h1] at h2
      linarith
    have hden_ge : ((n - a : ℕ) : ℝ) ≤ ((n - (a - (m + 1)) : ℕ) : ℝ) := by
      exact_mod_cast (show n - a ≤ n - (a - (m + 1)) by omega)
    have hnum_le : ((a - m : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show a - m ≤ a by omega)
    have hna_sub_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep_r : (n.choose (a - (m + 1)) : ℝ) * ((n - (a - (m + 1)) : ℕ) : ℝ)
        = (n.choose (a - m) : ℝ) * ((a - m : ℕ) : ℝ) := by exact_mod_cast hstep_nat
    have hratio : (n.choose (a - (m + 1)) : ℝ)
        ≤ (n.choose (a - m) : ℝ) * ((a : ℝ) / ((n - a : ℕ) : ℝ)) := by
      have h1 : (n.choose (a - (m + 1)) : ℝ) * ((n - a : ℕ) : ℝ)
          ≤ (n.choose (a - m) : ℝ) * (a : ℝ) := by
        calc
          (n.choose (a - (m + 1)) : ℝ) * ((n - a : ℕ) : ℝ)
              ≤ (n.choose (a - (m + 1)) : ℝ) * ((n - (a - (m + 1)) : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg _)
          _ = (n.choose (a - m) : ℝ) * ((a - m : ℕ) : ℝ) := hstep_r
          _ ≤ (n.choose (a - m) : ℝ) * (a : ℝ) :=
                mul_le_mul_of_nonneg_left hnum_le (Nat.cast_nonneg _)
      rw [← mul_div_assoc, le_div_iff₀ hna_sub_pos]
      exact h1
    calc
      (n.choose (a - (m + 1)) : ℝ) / (n.choose a : ℝ)
          ≤ ((n.choose (a - m) : ℝ) * ((a : ℝ) / ((n - a : ℕ) : ℝ))) / (n.choose a : ℝ) :=
            div_le_div_of_nonneg_right hratio hna_pos.le
      _ = ((n.choose (a - m) : ℝ) / (n.choose a : ℝ)) * ((a : ℝ) / ((n - a : ℕ) : ℝ)) := by ring
      _ ≤ ((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ m * ((a : ℝ) / ((n - a : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hprev (by positivity)
      _ = ((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ (m + 1) := by rw [pow_succ]

/-- Elementary product-minus-one expansion bound: for `r i ≥ 0`,
`∏_{i ∈ s} (1 + r i) - 1 ≤ ∑_{i ∈ s} r i * ∏_{j ∈ s.erase i} (1 + r j)`. -/
theorem prod_one_add_sub_one_le {ι : Type*} [DecidableEq ι] (s : Finset ι) {r : ι → ℝ}
    (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∏ i ∈ s, (1 + r i)) - 1 ≤ ∑ i ∈ s, r i * ∏ j ∈ s.erase i, (1 + r j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hra : 0 ≤ r a := hr a (Finset.mem_insert_self a s)
    have hrs : ∀ i ∈ s, 0 ≤ r i := fun i hi => hr i (Finset.mem_insert_of_mem hi)
    have hih := ih hrs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have hterm : ∀ i ∈ s, r i * ∏ j ∈ s.erase i, (1 + r j)
        ≤ r i * ∏ j ∈ (insert a s).erase i, (1 + r j) := fun i hi => by
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have her : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hne
      have hnot : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [her, Finset.prod_insert hnot]
      have hprod_nn : 0 ≤ ∏ j ∈ s.erase i, (1 + r j) :=
        Finset.prod_nonneg fun j hj => by linarith [hrs j (Finset.mem_of_mem_erase hj)]
      have h1 : ∏ j ∈ s.erase i, (1 + r j) ≤ (1 + r a) * ∏ j ∈ s.erase i, (1 + r j) := by nlinarith
      exact mul_le_mul_of_nonneg_left h1 (hrs i hi)
    have hsum_le : ∑ i ∈ s, r i * ∏ j ∈ s.erase i, (1 + r j)
        ≤ ∑ i ∈ s, r i * ∏ j ∈ (insert a s).erase i, (1 + r j) := Finset.sum_le_sum hterm
    linarith

/-- Elementary AM-GM splitting of `exp(X + Y) - 1` and `exp(X + Y)`:
no Cauchy–Schwarz required! -/
theorem exp_add_sub_one_le_half (X Y : ℝ) :
    Real.exp (X + Y) - 1 ≤ (1 / 2) * (Real.exp (2 * X) - 1) + (1 / 2) * (Real.exp (2 * Y) - 1) := by
  have hsq : 0 ≤ (Real.exp X - Real.exp Y) ^ 2 := sq_nonneg _
  have h1 : Real.exp (2 * X) = (Real.exp X) ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h2 : Real.exp (2 * Y) = (Real.exp Y) ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [Real.exp_add, h1, h2]
  nlinarith

theorem exp_add_le_half (X Y : ℝ) :
    Real.exp (X + Y) ≤ (1 / 2) * Real.exp (2 * X) + (1 / 2) * Real.exp (2 * Y) := by
  linarith [exp_add_sub_one_le_half X Y]

/-- Monochromatic edge set generated by a family `PF` of vertex subsets. -/
noncomputable def familyEdges {n : ℕ} (PF : Finset (Finset (Fin n))) : Finset (Sym2 (Fin n)) :=
  PF.biUnion indepEdges

theorem familyEdges_subset_edgePairs {n : ℕ} (PF : Finset (Finset (Fin n))) :
    familyEdges PF ⊆ edgePairs n := by
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨C, _, hC⟩
  exact indepEdges_subset_edgePairs C hC

theorem card_inter_familyEdges_le_sum_choose {n : ℕ} (PF : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) :
    (indepEdges W ∩ familyEdges PF).card ≤ ∑ C ∈ PF, (W ∩ C).card.choose 2 := by
  have hsub : indepEdges W ∩ familyEdges PF ⊆ PF.biUnion (fun C => indepEdges (W ∩ C)) := by
    intro e he
    rw [Finset.mem_inter] at he
    rcases Finset.mem_biUnion.mp he.2 with ⟨C, hC, heC⟩
    refine Finset.mem_biUnion.mpr ⟨C, hC, ?_⟩
    rw [← indepEdges_inter]
    exact Finset.mem_inter.mpr ⟨he.1, heC⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine Finset.sum_le_sum fun C _ => ?_
  rw [card_indepEdges]

/-- Exact product factorization of the exponential generating function over a pairwise-disjoint
family `PF` of subsets of `U`. -/
theorem sum_powerset_prod_disjoint_family {n : ℕ} (U : Finset (Fin n))
    (PF : Finset (Finset (Fin n)))
    (hsub : ∀ C ∈ PF, C ⊆ U)
    (hdisj : (PF : Set (Finset (Fin n))).PairwiseDisjoint id)
    (m₀ : ℕ) (x : ℝ) (f : ℕ → ℝ) (_hf0 : f 0 = 1) :
    ∑ W ∈ U.powerset.filter (fun W => ∀ C ∈ PF, (W ∩ C).card ≤ m₀),
        x ^ W.card * ∏ C ∈ PF, f (W ∩ C).card
      = (1 + x) ^ (U \ PF.biUnion id).card
          * ∏ C ∈ PF, ∑ t ∈ Finset.range (min C.card m₀ + 1), (C.card.choose t : ℝ) * x ^ t * f t := by
  induction PF using Finset.induction_on generalizing U with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, Finset.filter_true,
      Finset.prod_empty, mul_one, Finset.biUnion_empty, Finset.sdiff_empty]
    have hbin : ∑ W ∈ U.powerset, x ^ W.card = (1 + x) ^ U.card := by
      have h := Finset.sum_fiberwise_of_maps_to (s := U.powerset) (t := Finset.range (U.card + 1))
        (g := Finset.card) (f := fun W => x ^ W.card)
        (fun W hW => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hW))))
      rw [← h]
      have hterm : ∀ k ∈ Finset.range (U.card + 1),
          ∑ W ∈ U.powerset.filter (fun W => W.card = k), x ^ W.card
            = (U.card.choose k : ℝ) * x ^ k := fun k _ => by
        have hfilt : U.powerset.filter (fun W => W.card = k) = U.powersetCard k := by
          ext W; simp [Finset.mem_powersetCard, Finset.mem_powerset]
        rw [hfilt]
        calc ∑ W ∈ U.powersetCard k, x ^ W.card
            = ∑ _W ∈ U.powersetCard k, x ^ k :=
              Finset.sum_congr rfl fun W hW => by rw [(Finset.mem_powersetCard.mp hW).2]
          _ = (U.card.choose k : ℝ) * x ^ k := by
              rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hterm]
      have hadd := add_pow x 1 U.card
      rw [add_comm x 1] at hadd
      rw [hadd]
      refine Finset.sum_congr rfl fun k _ => by ring
    exact hbin
  | @insert C₀ PF' hnot ih =>
    have hC₀_sub : C₀ ⊆ U := hsub C₀ (Finset.mem_insert_self C₀ PF')
    have hPF'_sub : ∀ C ∈ PF', C ⊆ U \ C₀ := fun C hC => by
      have hCU : C ⊆ U := hsub C (Finset.mem_insert_of_mem hC)
      have hne : C ≠ C₀ := fun h => hnot (h ▸ hC)
      have hd : Disjoint C C₀ := hdisj (Finset.mem_insert_of_mem hC) (Finset.mem_insert_self C₀ PF') hne
      exact fun v hv => Finset.mem_sdiff.mpr ⟨hCU hv, Finset.disjoint_left.mp hd hv⟩
    have hPF'_disj : (PF' : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hdisj.subset (by intro C hC; exact Finset.mem_insert_of_mem hC)
    have hih := ih (U \ C₀) hPF'_sub hPF'_disj
    -- Biject `W ∈ U.powerset.filter (...)` with `(W₀, W₁) ∈ (C₀.powerset.filter (|W₀| ≤ m₀)) × ((U \ C₀).powerset.filter (...))`:
    let S₀ := C₀.powerset.filter (fun W₀ => W₀.card ≤ m₀)
    let S₁ := (U \ C₀).powerset.filter (fun W₁ => ∀ C ∈ PF', (W₁ ∩ C).card ≤ m₀)
    have hbij :
        ∑ W ∈ U.powerset.filter (fun W => ∀ C ∈ insert C₀ PF', (W ∩ C).card ≤ m₀),
            x ^ W.card * ∏ C ∈ insert C₀ PF', f (W ∩ C).card
          = (∑ W₀ ∈ S₀, x ^ W₀.card * f W₀.card)
              * (∑ W₁ ∈ S₁, x ^ W₁.card * ∏ C ∈ PF', f (W₁ ∩ C).card) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_bij (fun W _ => (W ∩ C₀, W \ C₀)) ?_ ?_ ?_ ?_
      · intro W hW
        rw [Finset.mem_filter, Finset.mem_powerset] at hW
        rw [Finset.mem_product]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          hW.2 C₀ (Finset.mem_insert_self C₀ PF')⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hW.1 le_rfl),
            fun C hC => ?_⟩⟩
        have hdisjC : Disjoint C C₀ :=
          hdisj (Finset.mem_insert_of_mem hC) (Finset.mem_insert_self C₀ PF') (fun h => hnot (h ▸ hC))
        have heq : (W \ C₀) ∩ C = W ∩ C := by
          ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨hvW, _⟩, hvC⟩ => ⟨hvW, hvC⟩,
            fun ⟨hvW, hvC⟩ => ⟨⟨hvW, Finset.disjoint_left.mp hdisjC hvC⟩, hvC⟩⟩
        rw [heq]
        exact hW.2 C (Finset.mem_insert_of_mem hC)
      · intro W₁ _ W₂ _ heq
        have h1 : W₁ ∩ C₀ = W₂ ∩ C₀ := congrArg Prod.fst heq
        have h2 : W₁ \ C₀ = W₂ \ C₀ := congrArg Prod.snd heq
        rw [← v3_inter_union_sdiff W₁ C₀, ← v3_inter_union_sdiff W₂ C₀, h1, h2]
      · intro p hp
        rcases p with ⟨W₀, W₁⟩
        rw [Finset.mem_product] at hp
        have hW₀ := Finset.mem_filter.mp hp.1
        have hW₁ := Finset.mem_filter.mp hp.2
        have hW₀_sub : W₀ ⊆ C₀ := Finset.mem_powerset.mp hW₀.1
        have hW₁_sub : W₁ ⊆ U \ C₀ := Finset.mem_powerset.mp hW₁.1
        have hW₁_disj : Disjoint W₁ C₀ := Finset.disjoint_sdiff.symm.mono_left hW₁_sub
        refine ⟨W₀ ∪ W₁, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.union_subset (hW₀_sub.trans hC₀_sub) (hW₁_sub.trans Finset.sdiff_subset), ?_⟩
          intro C hC
          rcases Finset.mem_insert.mp hC with hCeq | hC'
          · rw [hCeq]
            have heq : (W₀ ∪ W₁) ∩ C₀ = W₀ := by
              ext v; simp only [Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨h, hvC⟩ => h.elim id (fun hv1 => (Finset.disjoint_left.mp hW₁_disj hv1 hvC).elim),
                fun hv0 => ⟨Or.inl hv0, hW₀_sub hv0⟩⟩
            rw [heq]; exact hW₀.2
          · have hdisjC : Disjoint C₀ C :=
              hdisj (Finset.mem_insert_self C₀ PF') (Finset.mem_insert_of_mem hC') (fun h => hnot (h ▸ hC'))
            have heq : (W₀ ∪ W₁) ∩ C = W₁ ∩ C := by
              ext v; simp only [Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨h, hvC⟩ => ⟨h.elim (fun hv0 => (Finset.disjoint_left.mp hdisjC (hW₀_sub hv0) hvC).elim) id, hvC⟩,
                fun ⟨hv1, hvC⟩ => ⟨Or.inr hv1, hvC⟩⟩
            rw [heq]; exact hW₁.2 C hC'
        · ext v
          · simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, hvC⟩ => h.elim id (fun hv1 => (Finset.disjoint_left.mp hW₁_disj hv1 hvC).elim),
              fun hv0 => ⟨Or.inl hv0, hW₀_sub hv0⟩⟩
          · simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨h, hnotC⟩ => h.elim (fun hv0 => (hnotC (hW₀_sub hv0)).elim) id,
              fun hv1 => ⟨Or.inr hv1, Finset.disjoint_left.mp hW₁_disj hv1⟩⟩
      · intro W hW
        have hdisjW : Disjoint (W ∩ C₀) (W \ C₀) := Finset.disjoint_left.mpr fun v h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hcardW : W.card = (W ∩ C₀).card + (W \ C₀).card := by
          conv_lhs => rw [← v3_inter_union_sdiff W C₀]
          exact Finset.card_union_of_disjoint hdisjW
        rw [hcardW, pow_add, Finset.prod_insert hnot]
        have hprod_eq : ∏ C ∈ PF', f (W ∩ C).card = ∏ C ∈ PF', f ((W \ C₀) ∩ C).card := by
          refine Finset.prod_congr rfl fun C hC => ?_
          have hdisjC : Disjoint C C₀ :=
            hdisj (Finset.mem_insert_of_mem hC) (Finset.mem_insert_self C₀ PF') (fun h => hnot (h ▸ hC))
          have heq : (W \ C₀) ∩ C = W ∩ C := by
            ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]
            exact ⟨fun ⟨⟨hvW, _⟩, hvC⟩ => ⟨hvW, hvC⟩,
              fun ⟨hvW, hvC⟩ => ⟨⟨hvW, Finset.disjoint_left.mp hdisjC hvC⟩, hvC⟩⟩
          rw [heq]
        rw [hprod_eq]; ring
    have hS₀_eq : ∑ W₀ ∈ S₀, x ^ W₀.card * f W₀.card
        = ∑ t ∈ Finset.range (min C₀.card m₀ + 1), (C₀.card.choose t : ℝ) * x ^ t * f t := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := S₀) (t := Finset.range (min C₀.card m₀ + 1))
        (g := Finset.card) (f := fun W₀ => x ^ W₀.card * f W₀.card)
        (fun W₀ hW₀ => by
          have hm := Finset.mem_filter.mp hW₀
          have hle1 : W₀.card ≤ C₀.card := Finset.card_le_card (Finset.mem_powerset.mp hm.1)
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hle1 hm.2)))
      rw [← hfib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htle : t ≤ m₀ := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) (min_le_right _ _)
      have hfilt : S₀.filter (fun W₀ => W₀.card = t) = C₀.powersetCard t := by
        ext W₀; simp only [S₀, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨hsub, _⟩, hc⟩ => ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ => ⟨⟨hsub, hc ▸ htle⟩, hc⟩⟩
      rw [hfilt]
      calc ∑ W₀ ∈ C₀.powersetCard t, x ^ W₀.card * f W₀.card
          = ∑ _W₀ ∈ C₀.powersetCard t, (x ^ t * f t) :=
            Finset.sum_congr rfl fun W₀ hW₀ => by rw [(Finset.mem_powersetCard.mp hW₀).2]
        _ = (C₀.card.choose t : ℝ) * x ^ t * f t := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]
    have hsdiff_eq : (U \ C₀) \ PF'.biUnion id = U \ (insert C₀ PF').biUnion id := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, id_eq]
      constructor
      · rintro ⟨⟨hvU, hvC₀⟩, hnot'⟩
        refine ⟨hvU, ?_⟩
        rintro ⟨C, rfl | hC', hvC⟩
        · exact hvC₀ hvC
        · exact hnot' ⟨C, hC', hvC⟩
      · rintro ⟨hvU, hnot'⟩
        exact ⟨⟨hvU, fun hvC₀ => hnot' ⟨C₀, Or.inl rfl, hvC₀⟩⟩,
          fun ⟨C, hC', hvC⟩ => hnot' ⟨C, Or.inr hC', hvC⟩⟩
    rw [hbij, hS₀_eq, hih, hsdiff_eq, Finset.prod_insert hnot]
    ring

/-- **Single-Partition Exponential Generating Function Bound (for any subset size `b ≤ a`):**
If `PF` is a pairwise-disjoint family of subsets of `U` (size `N = U.card`) with `|C| ≤ a`,
`b ≤ a`, `2 * a^2 ≤ N`, `0 ≤ q'`, and the tail-domination hypothesis `hdom` holds for `2 ≤ t ≤ m₀`, then:
`∑_{W ∈ U.powersetCard b, ∀ C ∈ PF, |W ∩ C| ≤ m₀} ∏_{C ∈ PF} exp(2 q' C(|W ∩ C|, 2))
  ≤ 6 * (b + 1) * exp(4 a^4 / N) * C(N, b)`. -/
theorem single_partition_gf_bound {n a b m₀ : ℕ} (U : Finset (Fin n))
    (PF : Finset (Finset (Fin n)))
    (hsub : ∀ C ∈ PF, C ⊆ U)
    (hdisj : (PF : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hcap : ∀ C ∈ PF, C.card ≤ a)
    (ha1 : 1 ≤ a) (hb : b ≤ a) (h2a2 : 2 * a ^ 2 ≤ U.card)
    {q' : ℝ} (_hq' : 0 ≤ q')
    (hdom : ∀ t : ℕ, 2 ≤ t → t ≤ m₀ →
      (((a : ℝ) ^ 2 / (U.card : ℝ)) * Real.exp (q' * ((t - 1 : ℕ) : ℝ))) ^ t
        ≤ 4 * (a : ℝ) ^ 4 / (U.card : ℝ) ^ 2) :
    ∑ W ∈ (U.powersetCard b).filter (fun W => ∀ C ∈ PF, (W ∩ C).card ≤ m₀),
        ∏ C ∈ PF, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))
      ≤ 6 * ((b : ℝ) + 1) * Real.exp (4 * (a : ℝ) ^ 4 / (U.card : ℝ)) * (U.card.choose b : ℝ) := by
  set N := U.card
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  by_cases hb0 : b = 0
  · subst hb0
    have hfilt : (U.powersetCard 0).filter (fun W => ∀ C ∈ PF, (W ∩ C).card ≤ m₀) = {∅} := by
      ext W; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hc⟩, _⟩; exact Finset.card_eq_zero.mp hc
      · rintro rfl; exact ⟨⟨Finset.empty_subset _, Finset.card_empty⟩, fun C _ => by simp⟩
    rw [hfilt, Finset.sum_singleton]
    simp only [Finset.empty_inter, Finset.card_empty, show (0 : ℕ).choose 2 = 0 by decide,
      Nat.cast_zero, mul_zero, Real.exp_zero, Finset.prod_const_one, zero_add, mul_one,
      Nat.choose_zero_right, Nat.cast_one]
    have : (1 : ℝ) ≤ Real.exp (4 * (a : ℝ) ^ 4 / (N : ℝ)) := Real.one_le_exp (by positivity)
    linarith
  have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  set x : ℝ := (b : ℝ) / (N : ℝ)
  have hx_pos : 0 < x := div_pos hb_pos hN_pos
  -- Step 1: Bound the `b`-slice by `x^(-b)` times the full `U.powerset` generating function:
  have hslice :
      ∑ W ∈ (U.powersetCard b).filter (fun W => ∀ C ∈ PF, (W ∩ C).card ≤ m₀),
          ∏ C ∈ PF, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))
        ≤ x⁻¹ ^ b * ∑ W ∈ U.powerset.filter (fun W => ∀ C ∈ PF, (W ∩ C).card ≤ m₀),
            x ^ W.card * ∏ C ∈ PF, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ)) := by
    rw [Finset.mul_sum]
    have hsub_f : (U.powersetCard b).filter (fun W => ∀ C ∈ PF, (W ∩ C).card ≤ m₀)
        ⊆ U.powerset.filter (fun W => ∀ C ∈ PF, (W ∩ C).card ≤ m₀) :=
      Finset.filter_subset_filter _ (fun W hW => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hW).1)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub_f fun W _ _ => by
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hx_pos.le) _)
        (mul_nonneg (pow_nonneg hx_pos.le _) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)))
    refine Finset.sum_le_sum fun W hW => ?_
    have hWb : W.card = b := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).2
    rw [hWb, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx_pos.ne', one_pow, one_mul]
  -- Step 2: Factor the generating function and bound each factor `F_C ≤ exp(|C| x + |C| * 4 a^4 / N^2)`:
  have hfac_eq := sum_powerset_prod_disjoint_family U PF hsub hdisj m₀ x
    (fun t => Real.exp (2 * q' * (t.choose 2 : ℝ))) (by simp)
  have hFC_le : ∀ C ∈ PF,
      ∑ t ∈ Finset.range (min C.card m₀ + 1),
          (C.card.choose t : ℝ) * x ^ t * Real.exp (2 * q' * (t.choose 2 : ℝ))
        ≤ Real.exp ((C.card : ℝ) * x + (C.card : ℝ) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2)) := by
    intro C hC
    have hCa : C.card ≤ a := hcap C hC
    -- Split `t = 0`, `t = 1`, and `2 ≤ t ≤ min |C| m₀`:
    set K := min C.card m₀
    have hsplit_sum :
        ∑ t ∈ Finset.range (K + 1), (C.card.choose t : ℝ) * x ^ t * Real.exp (2 * q' * (t.choose 2 : ℝ))
          ≤ 1 + (C.card : ℝ) * x
            + ∑ t ∈ Finset.Icc 2 K, (C.card.choose t : ℝ) * x ^ t * Real.exp (2 * q' * (t.choose 2 : ℝ)) := by
      have hterm_nn : ∀ t, 0 ≤ (C.card.choose t : ℝ) * x ^ t * Real.exp (2 * q' * (t.choose 2 : ℝ)) :=
        fun t => by positivity
      by_cases hK0 : K = 0
      · rw [hK0]; simp; positivity
      · by_cases hK1 : K = 1
        · rw [hK1]; simp [Finset.sum_range_succ]
        · have hK2 : 2 ≤ K := by omega
          have hr_eq : Finset.range (K + 1) = insert 0 (insert 1 (Finset.Icc 2 K)) := by
            ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hr_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.choose_zero_succ,
            Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, Nat.choose_one_right, pow_one,
            show (1 : ℕ).choose 2 = 0 by decide]
          linarith
    have htail_le :
        ∑ t ∈ Finset.Icc 2 K, (C.card.choose t : ℝ) * x ^ t * Real.exp (2 * q' * (t.choose 2 : ℝ))
          ≤ (C.card : ℝ) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2) := by
      have hpt : ∀ t ∈ Finset.Icc 2 K,
          (C.card.choose t : ℝ) * x ^ t * Real.exp (2 * q' * (t.choose 2 : ℝ))
            ≤ ((C.card : ℝ) / (a : ℝ)) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2) := fun t ht => by
        have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
        have htm : t ≤ m₀ := (Finset.mem_Icc.mp ht).2.trans (min_le_right _ _)
        have hch_le : (C.card.choose t : ℝ) ≤ (C.card : ℝ) * (a : ℝ) ^ (t - 1) := by
          have h1 : C.card.choose t ≤ C.card ^ t := v3_choose_le_pow C.card t
          have h2 : C.card ^ t ≤ C.card * a ^ (t - 1) := by
            conv_lhs => rw [show t = 1 + (t - 1) by omega, pow_add, pow_one]
            exact Nat.mul_le_mul_left C.card (Nat.pow_le_pow_left hCa (t - 1))
          exact_mod_cast h1.trans h2
        have hpow_a : (C.card : ℝ) * (a : ℝ) ^ (t - 1) = ((C.card : ℝ) / (a : ℝ)) * (a : ℝ) ^ t := by
          conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
          field_simp [ha_pos.ne']
        have hx_le : x ≤ (a : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hb) hN_pos.le
        have hch2 : 2 * (t.choose 2 : ℝ) = (t : ℝ) * ((t - 1 : ℕ) : ℝ) := by
          have hnat : 2 * t.choose 2 = t * (t - 1) := Nat.two_mul_choose_two t
          exact_mod_cast hnat
        have hexp_pow : Real.exp (2 * q' * (t.choose 2 : ℝ))
            = (Real.exp (q' * ((t - 1 : ℕ) : ℝ))) ^ t := by
          rw [← Real.exp_natCast_mul]
          congr 1
          calc 2 * q' * (t.choose 2 : ℝ) = q' * (2 * (t.choose 2 : ℝ)) := by ring
            _ = q' * ((t : ℝ) * ((t - 1 : ℕ) : ℝ)) := by rw [hch2]
            _ = (t : ℝ) * (q' * ((t - 1 : ℕ) : ℝ)) := by ring
        calc
          (C.card.choose t : ℝ) * x ^ t * Real.exp (2 * q' * (t.choose 2 : ℝ))
              ≤ ((C.card : ℝ) / (a : ℝ)) * (a : ℝ) ^ t * ((a : ℝ) / (N : ℝ)) ^ t
                  * (Real.exp (q' * ((t - 1 : ℕ) : ℝ))) ^ t := by
                rw [hexp_pow]
                have h1 : (C.card.choose t : ℝ) ≤ ((C.card : ℝ) / (a : ℝ)) * (a : ℝ) ^ t := hpow_a ▸ hch_le
                have h2 : x ^ t ≤ ((a : ℝ) / (N : ℝ)) ^ t := pow_le_pow_left₀ hx_pos.le hx_le t
                have h3 : (C.card.choose t : ℝ) * x ^ t
                    ≤ ((C.card : ℝ) / (a : ℝ)) * (a : ℝ) ^ t * ((a : ℝ) / (N : ℝ)) ^ t :=
                  mul_le_mul h1 h2 (pow_nonneg hx_pos.le t) (by positivity)
                exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (Real.exp_pos _).le t)
          _ = ((C.card : ℝ) / (a : ℝ)) * (((a : ℝ) ^ 2 / (N : ℝ)) * Real.exp (q' * ((t - 1 : ℕ) : ℝ))) ^ t := by
                rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
                congr 2; ring
          _ ≤ ((C.card : ℝ) / (a : ℝ)) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left (hdom t ht2 htm) (by positivity)
      calc
        ∑ t ∈ Finset.Icc 2 K, (C.card.choose t : ℝ) * x ^ t * Real.exp (2 * q' * (t.choose 2 : ℝ))
            ≤ ∑ _t ∈ Finset.Icc 2 K, ((C.card : ℝ) / (a : ℝ)) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2) :=
              Finset.sum_le_sum hpt
        _ = ((Finset.Icc 2 K).card : ℝ) * (((C.card : ℝ) / (a : ℝ)) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (a : ℝ) * (((C.card : ℝ) / (a : ℝ)) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hcard : (Finset.Icc 2 K).card ≤ a := by
                rw [Nat.card_Icc]; have : K ≤ C.card := min_le_left _ _; omega
              exact_mod_cast hcard
        _ = (C.card : ℝ) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2) := by field_simp [ha_pos.ne']
    have h1 : ∑ t ∈ Finset.range (K + 1), (C.card.choose t : ℝ) * x ^ t * Real.exp (2 * q' * (t.choose 2 : ℝ))
        ≤ 1 + (C.card : ℝ) * x + (C.card : ℝ) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2) := by linarith
    exact h1.trans (by linarith [Real.add_one_le_exp ((C.card : ℝ) * x + (C.card : ℝ) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2))])
  -- Multiply all factors together:
  have hprod_le :
      (1 + x) ^ (U \ PF.biUnion id).card
          * ∏ C ∈ PF, ∑ t ∈ Finset.range (min C.card m₀ + 1),
              (C.card.choose t : ℝ) * x ^ t * Real.exp (2 * q' * (t.choose 2 : ℝ))
        ≤ Real.exp ((b : ℝ) + 4 * (a : ℝ) ^ 4 / (N : ℝ)) := by
    have hout_le : (1 + x) ^ (U \ PF.biUnion id).card ≤ Real.exp (((U \ PF.biUnion id).card : ℝ) * x) := by
      calc (1 + x) ^ (U \ PF.biUnion id).card
          ≤ (Real.exp x) ^ (U \ PF.biUnion id).card :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) _
        _ = Real.exp (((U \ PF.biUnion id).card : ℝ) * x) := by rw [← Real.exp_natCast_mul]
    have hin_le :
        ∏ C ∈ PF, ∑ t ∈ Finset.range (min C.card m₀ + 1),
            (C.card.choose t : ℝ) * x ^ t * Real.exp (2 * q' * (t.choose 2 : ℝ))
          ≤ Real.exp (∑ C ∈ PF, ((C.card : ℝ) * x + (C.card : ℝ) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2))) := by
      rw [Real.exp_sum]
      exact v3_prod_le_prod (fun C _ => Finset.sum_nonneg fun _ _ => by positivity) hFC_le
    have hbiU_sub : PF.biUnion id ⊆ U := Finset.biUnion_subset.mpr hsub
    have hcard_biU : (PF.biUnion id).card = ∑ C ∈ PF, C.card := Finset.card_biUnion hdisj
    have hcard_sum : ((U \ PF.biUnion id).card : ℝ) + ∑ C ∈ PF, (C.card : ℝ) = (N : ℝ) := by
      have hnat : (U \ PF.biUnion id).card + (PF.biUnion id).card = U.card := by
        rw [Finset.card_sdiff_of_subset hbiU_sub]
        exact Nat.sub_add_cancel (Finset.card_le_card hbiU_sub)
      rw [hcard_biU] at hnat
      exact_mod_cast hnat
    have hsumC_le : ∑ C ∈ PF, (C.card : ℝ) ≤ (N : ℝ) := by
      have : (0 : ℝ) ≤ ((U \ PF.biUnion id).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hexp_sum :
        ((U \ PF.biUnion id).card : ℝ) * x
          + ∑ C ∈ PF, ((C.card : ℝ) * x + (C.card : ℝ) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2))
          ≤ (b : ℝ) + 4 * (a : ℝ) ^ 4 / (N : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      have h1 : ((U \ PF.biUnion id).card : ℝ) * x + (∑ C ∈ PF, (C.card : ℝ)) * x = (b : ℝ) := by
        rw [← add_mul, hcard_sum]; dsimp only [x]; field_simp [hN_pos.ne']
      have h2 : (∑ C ∈ PF, (C.card : ℝ)) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2)
          ≤ (N : ℝ) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hsumC_le (by positivity)
      have h3 : (N : ℝ) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2) = 4 * (a : ℝ) ^ 4 / (N : ℝ) := by
        field_simp [hN_pos.ne']
      linarith
    calc
      (1 + x) ^ (U \ PF.biUnion id).card * ∏ C ∈ PF, _
          ≤ Real.exp (((U \ PF.biUnion id).card : ℝ) * x)
              * Real.exp (∑ C ∈ PF, ((C.card : ℝ) * x + (C.card : ℝ) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2))) :=
            mul_le_mul hout_le hin_le (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
              (Real.exp_pos _).le
      _ = Real.exp (((U \ PF.biUnion id).card : ℝ) * x
              + ∑ C ∈ PF, ((C.card : ℝ) * x + (C.card : ℝ) * (4 * (a : ℝ) ^ 4 / (N : ℝ) ^ 2))) :=
            (Real.exp_add _ _).symm
      _ ≤ Real.exp ((b : ℝ) + 4 * (a : ℝ) ^ 4 / (N : ℝ)) := Real.exp_le_exp.mpr hexp_sum
  -- Step 3: Compare `x^(-b) * exp(b)` with `C(N, b)` using `factorial_le_exp_mul_pow_div_exp`:
  have hxb_le : x⁻¹ ^ b * Real.exp (b : ℝ) ≤ 6 * ((b : ℝ) + 1) * (N.choose b : ℝ) := by
    have hbN : b ≤ N := by nlinarith
    have hch := pow_sub_div_factorial_le_choose hbN
    have hfac := factorial_le_exp_mul_pow_div_exp hb1
    have hbern : (1 / 2 : ℝ) ≤ (1 - (b : ℝ) / (N : ℝ)) ^ b := by
      have h1 : 1 - (b : ℝ) * ((b : ℝ) / (N : ℝ)) ≤ (1 - (b : ℝ) / (N : ℝ)) ^ b := by
        have hstep : ∀ k : ℕ, 1 - (k : ℝ) * ((b : ℝ) / (N : ℝ)) ≤ (1 - (b : ℝ) / (N : ℝ)) ^ k := by
          intro k; induction k with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, Nat.cast_succ]
            have h1mb : 0 ≤ 1 - (b : ℝ) / (N : ℝ) := by
              rw [sub_nonneg, div_le_one hN_pos]; exact_mod_cast hbN
            have hmul := mul_le_mul_of_nonneg_right ihm h1mb
            have hnn : 0 ≤ (m : ℝ) * ((b : ℝ) / (N : ℝ)) ^ 2 := by positivity
            nlinarith
        exact hstep b
      have hb2N : (b : ℝ) * ((b : ℝ) / (N : ℝ)) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hN_pos]
        have hnat : 2 * b ^ 2 ≤ N := by nlinarith
        have hcast : (2 : ℝ) * (b : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hnat
        linarith
      linarith
    have hNb_pow : (((N - b : ℕ) : ℝ) ^ b) = (N : ℝ) ^ b * (1 - (b : ℝ) / (N : ℝ)) ^ b := by
      rw [← mul_pow, Nat.cast_sub hbN]; congr 1; field_simp [hN_pos.ne']
    have hlow : ((N : ℝ) ^ b / 2) / (Real.exp 1 * (b : ℝ) * ((b : ℝ) / Real.exp 1) ^ b) ≤ (N.choose b : ℝ) := by
      have h1 : ((N : ℝ) ^ b / 2) / (b.factorial : ℝ) ≤ (((N - b : ℕ) : ℝ) ^ b) / (b.factorial : ℝ) := by
        rw [hNb_pow]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        nlinarith [pow_nonneg hN_pos.le b]
      have h2 : ((N : ℝ) ^ b / 2) / (Real.exp 1 * (b : ℝ) * ((b : ℝ) / Real.exp 1) ^ b)
          ≤ ((N : ℝ) ^ b / 2) / (b.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos b)) hfac
      exact (h2.trans h1).trans hch
    have hLHS_eq : x⁻¹ ^ b * Real.exp (b : ℝ)
        = (2 * Real.exp 1 * (b : ℝ)) * (((N : ℝ) ^ b / 2) / (Real.exp 1 * (b : ℝ) * ((b : ℝ) / Real.exp 1) ^ b)) := by
      dsimp only [x]
      rw [inv_div, div_pow, div_pow, show Real.exp (b : ℝ) = (Real.exp 1) ^ b by
        rw [← Real.exp_natCast_mul, mul_one]]
      have he_ne : (Real.exp 1) ^ b ≠ 0 := pow_ne_zero b (Real.exp_pos 1).ne'
      have hb_ne : (b : ℝ) ^ b ≠ 0 := pow_ne_zero b hb_pos.ne'
      field_simp [he_ne, hb_ne, (Real.exp_pos 1).ne', hb_pos.ne']
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc
      x⁻¹ ^ b * Real.exp (b : ℝ)
          ≤ (2 * Real.exp 1 * (b : ℝ)) * (N.choose b : ℝ) := by
            rw [hLHS_eq]; exact mul_le_mul_of_nonneg_left hlow (by positivity)
      _ ≤ (6 * ((b : ℝ) + 1)) * (N.choose b : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            nlinarith
  calc
    ∑ W ∈ (U.powersetCard b).filter (fun W => ∀ C ∈ PF, (W ∩ C).card ≤ m₀),
        ∏ C ∈ PF, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))
        ≤ x⁻¹ ^ b * Real.exp ((b : ℝ) + 4 * (a : ℝ) ^ 4 / (N : ℝ)) := by
          refine hslice.trans ?_
          rw [hfac_eq]
          exact mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (inv_nonneg.mpr hx_pos.le) b)
    _ = (x⁻¹ ^ b * Real.exp (b : ℝ)) * Real.exp (4 * (a : ℝ) ^ 4 / (N : ℝ)) := by
          rw [Real.exp_add]; ring
    _ ≤ (6 * ((b : ℝ) + 1) * (N.choose b : ℝ)) * Real.exp (4 * (a : ℝ) ^ 4 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hxb_le (Real.exp_pos _).le
    _ = 6 * ((b : ℝ) + 1) * Real.exp (4 * (a : ℝ) ^ 4 / (N : ℝ)) * (N.choose b : ℝ) := by ring

/-- **Case 1 Excess Bound for a Single Pairwise-Disjoint Partition:**
`∑_{W ∈ C([n], a), ∀ C ∈ PF, |W ∩ C| ≤ m₀} (∏_{C ∈ PF} exp(2 q' C(|W ∩ C|, 2)) - 1)
  ≤ 200 * (a^5 / n) * C(n, a)`. -/
theorem single_partition_case1_excess_le {n a m₀ : ℕ}
    (PF : Finset (Finset (Fin n)))
    (hdisj : (PF : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hcap : ∀ C ∈ PF, C.card ≤ a)
    (ha2 : 2 ≤ a) (h4a4 : 4 * a ^ 4 ≤ n) (h2a : 2 * a < n)
    {q' : ℝ} (hq' : 0 ≤ q')
    (hdom : ∀ t : ℕ, 2 ≤ t → t ≤ m₀ →
      (((a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ)) * Real.exp (q' * ((t - 1 : ℕ) : ℝ))) ^ t
        ≤ 4 * (a : ℝ) ^ 4 / ((n - a : ℕ) : ℝ) ^ 2) :
    ∑ W ∈ (Finset.univ.powersetCard a).filter (fun W => ∀ C ∈ PF, (W ∩ C).card ≤ m₀),
        ((∏ C ∈ PF, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))) - 1)
      ≤ 800 * ((a : ℝ) ^ 5 / (n : ℝ)) * (n.choose a : ℝ) := by
  have hna_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  let 𝒲 := (Finset.univ.powersetCard a).filter (fun W => ∀ C ∈ PF, (W ∩ C).card ≤ m₀)
  -- Step 1: Apply `prod_one_add_sub_one_le` pointwise to `r(C) = exp(2 q' C(|W ∩ C|, 2)) - 1 ≥ 0`:
  have hpt : ∀ W ∈ 𝒲,
      (∏ C ∈ PF, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))) - 1
        ≤ ∑ C₀ ∈ PF, (if 2 ≤ (W ∩ C₀).card then Real.exp (2 * q' * ((W ∩ C₀).card.choose 2 : ℝ)) else 0)
            * ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ)) := by
    intro W _
    have hprod_eq : ∏ C ∈ PF, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))
        = ∏ C ∈ PF, (1 + (Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ)) - 1)) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [hprod_eq]
    refine (prod_one_add_sub_one_le PF fun C _ => by
      linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * q' * ((W ∩ C).card.choose 2 : ℝ))]).trans ?_
    refine Finset.sum_le_sum fun C₀ _ => ?_
    have hprod_eq2 : ∏ C ∈ PF.erase C₀, (1 + (Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ)) - 1))
        = ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ)) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [hprod_eq2]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    by_cases h2 : 2 ≤ (W ∩ C₀).card
    · simp [h2]
    · have hch0 : (W ∩ C₀).card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h2, hch0]
  -- Step 2: Swap `∑ W ∈ 𝒲` and `∑ C₀ ∈ PF`, fiber by `s = |W ∩ C₀| ∈ [2, min |C₀| m₀]`:
  have hswap :
      ∑ W ∈ 𝒲, ((∏ C ∈ PF, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))) - 1)
        ≤ ∑ C₀ ∈ PF, ∑ s ∈ Finset.Icc 2 (min C₀.card m₀),
            (C₀.card.choose s : ℝ) * Real.exp (2 * q' * (s.choose 2 : ℝ))
              * (∑ W₁ ∈ ((Finset.univ \ C₀).powersetCard (a - s)).filter
                    (fun W₁ => ∀ C ∈ PF.erase C₀, (W₁ ∩ C).card ≤ m₀),
                  ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((W₁ ∩ C).card.choose 2 : ℝ))) := by
    calc
      ∑ W ∈ 𝒲, ((∏ C ∈ PF, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))) - 1)
          ≤ ∑ W ∈ 𝒲, ∑ C₀ ∈ PF,
              (if 2 ≤ (W ∩ C₀).card then Real.exp (2 * q' * ((W ∩ C₀).card.choose 2 : ℝ)) else 0)
                * ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ)) :=
            Finset.sum_le_sum hpt
      _ = ∑ C₀ ∈ PF, ∑ W ∈ 𝒲.filter (fun W => 2 ≤ (W ∩ C₀).card),
            Real.exp (2 * q' * ((W ∩ C₀).card.choose 2 : ℝ))
              * ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun C₀ _ => ?_
            rw [Finset.sum_filter (s := 𝒲) (p := fun W => 2 ≤ (W ∩ C₀).card)]
            refine Finset.sum_congr rfl fun W _ => by
              by_cases h2 : 2 ≤ (W ∩ C₀).card <;> simp [h2]
      _ ≤ _ := by
            refine Finset.sum_le_sum fun C₀ hC₀ => ?_
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun W => (W ∩ C₀).card)
                (t := Finset.Icc 2 (min C₀.card m₀))]
            · refine Finset.sum_le_sum fun s hs => ?_
              have hs_le_a : s ≤ a := (Finset.mem_Icc.mp hs).2.trans ((min_le_left _ _).trans (hcap C₀ hC₀))
              -- Inject `W ↦ (W ∩ C₀, W \ C₀)` into `C₀.powersetCard s × ((univ \ C₀).powersetCard (a - s)).filter (...)`:
              let T₀ := C₀.powersetCard s
              let T₁ := ((Finset.univ \ C₀).powersetCard (a - s)).filter
                (fun W₁ => ∀ C ∈ PF.erase C₀, (W₁ ∩ C).card ≤ m₀)
              have hinj :
                  ∑ W ∈ (𝒲.filter (fun W => 2 ≤ (W ∩ C₀).card)).filter (fun W => (W ∩ C₀).card = s),
                      Real.exp (2 * q' * ((W ∩ C₀).card.choose 2 : ℝ))
                        * ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))
                    ≤ ∑ p ∈ T₀ ×ˢ T₁,
                        Real.exp (2 * q' * (s.choose 2 : ℝ))
                          * ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((p.2 ∩ C).card.choose 2 : ℝ)) := by
                let φ : Finset (Fin n) → Finset (Fin n) × Finset (Fin n) := fun W => (W ∩ C₀, W \ C₀)
                let A := (𝒲.filter (fun W => 2 ≤ (W ∩ C₀).card)).filter (fun W => (W ∩ C₀).card = s)
                have hφ_inj : Set.InjOn φ (A : Set _) := fun W₁ _ W₂ _ heq => by
                  have h1 : W₁ ∩ C₀ = W₂ ∩ C₀ := congrArg Prod.fst heq
                  have h2 : W₁ \ C₀ = W₂ \ C₀ := congrArg Prod.snd heq
                  rw [← v3_inter_union_sdiff W₁ C₀, ← v3_inter_union_sdiff W₂ C₀, h1, h2]
                have hφ_maps : A.image φ ⊆ T₀ ×ˢ T₁ := by
                  intro p hp
                  rcases Finset.mem_image.mp hp with ⟨W, hW, rfl⟩
                  have hWs : (W ∩ C₀).card = s := (Finset.mem_filter.mp hW).2
                  have hW' := Finset.mem_filter.mp (Finset.mem_filter.mp hW).1
                  have hW_mem := Finset.mem_filter.mp hW'.1
                  have hWa : W.card = a := (Finset.mem_powersetCard.mp hW_mem.1).2
                  have hcard_sdiff : (W \ C₀).card = a - s := by
                    have hdisjW : Disjoint (W ∩ C₀) (W \ C₀) := Finset.disjoint_left.mpr fun v h1 h2 =>
                      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
                    have htot : (W ∩ C₀).card + (W \ C₀).card = W.card := by
                      rw [← Finset.card_union_of_disjoint hdisjW, v3_inter_union_sdiff]
                    omega
                  refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hWs⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ W) le_rfl,
                      hcard_sdiff⟩, fun C hC => ?_⟩⟩
                  have hne : C ≠ C₀ := (Finset.mem_erase.mp hC).1
                  have hCPF : C ∈ PF := (Finset.mem_erase.mp hC).2
                  have hdisjC : Disjoint C C₀ := hdisj hCPF hC₀ hne
                  have heq : (W \ C₀) ∩ C = W ∩ C := by
                    ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]
                    exact ⟨fun ⟨⟨hvW, _⟩, hvC⟩ => ⟨hvW, hvC⟩,
                      fun ⟨hvW, hvC⟩ => ⟨⟨hvW, Finset.disjoint_left.mp hdisjC hvC⟩, hvC⟩⟩
                  rw [heq]; exact hW_mem.2 C hCPF
                have hsum_img :
                    ∑ W ∈ A, Real.exp (2 * q' * ((W ∩ C₀).card.choose 2 : ℝ))
                        * ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))
                      = ∑ p ∈ A.image φ, Real.exp (2 * q' * (s.choose 2 : ℝ))
                          * ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((p.2 ∩ C).card.choose 2 : ℝ)) := by
                  rw [Finset.sum_image hφ_inj]
                  refine Finset.sum_congr rfl fun W hW => ?_
                  have hWs : (W ∩ C₀).card = s := (Finset.mem_filter.mp hW).2
                  rw [hWs]
                  congr 1
                  refine Finset.prod_congr rfl fun C hC => ?_
                  have hne : C ≠ C₀ := (Finset.mem_erase.mp hC).1
                  have hCPF : C ∈ PF := (Finset.mem_erase.mp hC).2
                  have hdisjC : Disjoint C C₀ := hdisj hCPF hC₀ hne
                  have heq : (W \ C₀) ∩ C = W ∩ C := by
                    ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]
                    exact ⟨fun ⟨⟨hvW, _⟩, hvC⟩ => ⟨hvW, hvC⟩,
                      fun ⟨hvW, hvC⟩ => ⟨⟨hvW, Finset.disjoint_left.mp hdisjC hvC⟩, hvC⟩⟩
                  rw [heq]
                rw [hsum_img]
                exact Finset.sum_le_sum_of_subset_of_nonneg hφ_maps fun _ _ _ =>
                  mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
              calc
                ∑ W ∈ (𝒲.filter (fun W => 2 ≤ (W ∩ C₀).card)).filter (fun W => (W ∩ C₀).card = s), _
                    ≤ ∑ p ∈ T₀ ×ˢ T₁,
                        Real.exp (2 * q' * (s.choose 2 : ℝ))
                          * ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((p.2 ∩ C).card.choose 2 : ℝ)) := hinj
                _ = (C₀.card.choose s : ℝ) * Real.exp (2 * q' * (s.choose 2 : ℝ))
                      * ∑ W₁ ∈ T₁, ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((W₁ ∩ C).card.choose 2 : ℝ)) := by
                      rw [Finset.sum_product]
                      dsimp only
                      rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
            · intro W hW
              have hm := Finset.mem_filter.mp hW
              have hW' := Finset.mem_filter.mp hm.1
              exact Finset.mem_Icc.mpr ⟨hm.2, le_min (Finset.card_le_card Finset.inter_subset_right) (hW'.2 C₀ hC₀)⟩
  -- Step 3: Bound the inner `W₁` sum via `single_partition_gf_bound`, then apply `choose_sub_div_choose_le` & `hdom`:
  have hinner_bd : ∀ C₀ ∈ PF, ∀ s ∈ Finset.Icc 2 (min C₀.card m₀),
      (C₀.card.choose s : ℝ) * Real.exp (2 * q' * (s.choose 2 : ℝ))
        * (∑ W₁ ∈ ((Finset.univ \ C₀).powersetCard (a - s)).filter
              (fun W₁ => ∀ C ∈ PF.erase C₀, (W₁ ∩ C).card ≤ m₀),
            ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((W₁ ∩ C).card.choose 2 : ℝ)))
        ≤ (C₀.card : ℝ) * (800 * (a : ℝ) ^ 4 / (n : ℝ) ^ 2) * (n.choose a : ℝ) := by
    intro C₀ hC₀ s hs
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsm : s ≤ m₀ := (Finset.mem_Icc.mp hs).2.trans (min_le_right _ _)
    have hC₀a : C₀.card ≤ a := hcap C₀ hC₀
    have hs_le_a : s ≤ a := (Finset.mem_Icc.mp hs).2.trans ((min_le_left _ _).trans hC₀a)
    set U₁ : Finset (Fin n) := Finset.univ \ C₀
    have hU₁_card : U₁.card = n - C₀.card := by
      dsimp only [U₁]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ C₀), Finset.card_univ, Fintype.card_fin]
    have hU₁_ge : n - a ≤ U₁.card := by omega
    have hU₁_pos : (0 : ℝ) < (U₁.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgf := single_partition_gf_bound (n := n) (a := a) (b := a - s) (m₀ := m₀) U₁ (PF.erase C₀)
      (fun C hC => by
        have hne : C ≠ C₀ := (Finset.mem_erase.mp hC).1
        have hCPF : C ∈ PF := (Finset.mem_erase.mp hC).2
        have hd : Disjoint C C₀ := hdisj hCPF hC₀ hne
        exact fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hd hv⟩)
      (hdisj.subset (by intro C hC; exact (Finset.mem_erase.mp hC).2))
      (fun C hC => hcap C (Finset.mem_erase.mp hC).2)
      (by omega) (Nat.sub_le a s)
      (by have h1 : a ^ 2 ≤ a ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by omega) a
          omega) hq'
      (fun t ht2 htm => by
        have h1 : (a : ℝ) ^ 2 / (U₁.card : ℝ) ≤ (a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hna_pos (by exact_mod_cast hU₁_ge)
        have hpow1 : (((a : ℝ) ^ 2 / (U₁.card : ℝ)) * Real.exp (q' * ((t - 1 : ℕ) : ℝ))) ^ t
            ≤ (((a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ)) * Real.exp (q' * ((t - 1 : ℕ) : ℝ))) ^ t :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) t
        -- Wait: `U₁.card ≥ n - a` could make `4 a^4 / U₁.card^2` slightly smaller than `4 a^4 / (n - a)^2`!
        -- Let's check: actually `hdom` uses `n - a`, and `(U₁.card : ℝ) ≤ n`, while `n - a ≥ n / 2`!
        -- Wait: we need `hdom` at `U₁.card`, i.e., `≤ 4 a^4 / U₁.card^2`, so `hpow1` with `(n - a)/U₁.card` works directly!
        have hratio_sq : (((n - a : ℕ) : ℝ) / (U₁.card : ℝ)) ^ t ≤ (((n - a : ℕ) : ℝ) / (U₁.card : ℝ)) ^ 2 :=
          pow_le_pow_of_le_one (by positivity)
            ((div_le_one hU₁_pos).mpr (by exact_mod_cast hU₁_ge)) ht2
        have hrew : ((a : ℝ) ^ 2 / (U₁.card : ℝ)) * Real.exp (q' * ((t - 1 : ℕ) : ℝ))
            = (((n - a : ℕ) : ℝ) / (U₁.card : ℝ))
                * (((a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ)) * Real.exp (q' * ((t - 1 : ℕ) : ℝ))) := by
          field_simp [hU₁_pos.ne', hna_pos.ne']
        rw [hrew, mul_pow]
        calc
          (((n - a : ℕ) : ℝ) / (U₁.card : ℝ)) ^ t
              * (((a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ)) * Real.exp (q' * ((t - 1 : ℕ) : ℝ))) ^ t
              ≤ (((n - a : ℕ) : ℝ) / (U₁.card : ℝ)) ^ 2 * (4 * (a : ℝ) ^ 4 / ((n - a : ℕ) : ℝ) ^ 2) :=
                mul_le_mul hratio_sq (hdom t ht2 htm) (by positivity) (by positivity)
          _ = 4 * (a : ℝ) ^ 4 / (U₁.card : ℝ) ^ 2 := by
                rw [div_pow]; field_simp [hU₁_pos.ne', hna_pos.ne'])
    -- Now combine `hgf` with `choose_sub_div_choose_le`:
    have hexp_a4 : Real.exp (4 * (a : ℝ) ^ 4 / (U₁.card : ℝ)) ≤ 8 := by
      have hle2 : 4 * (a : ℝ) ^ 4 / (U₁.card : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hU₁_pos]
        have hna2 : n ≤ 2 * (n - a) := by omega
        have h1 : 4 * a ^ 4 ≤ 2 * U₁.card := by omega
        exact_mod_cast h1
      have he272 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      have hle8 : Real.exp 2 ≤ 8 := by
        rw [hsq]
        have : (Real.exp 1) ^ 2 ≤ 2.72 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he272 2
        linarith
      exact (Real.exp_le_exp.mpr hle2).trans hle8
    have hch_ratio := choose_sub_div_choose_le (n := n) (a := a) (c := C₀.card) (s := s) hs_le_a (by omega)
    have hna_pos_ch : (0 : ℝ) < (n.choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hU₁_ch : (U₁.card.choose (a - s) : ℝ)
        ≤ ((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ s * (n.choose a : ℝ) := by
      rw [hU₁_card]
      exact (div_le_iff₀ hna_pos_ch).mp hch_ratio
    have hC₀_ch : (C₀.card.choose s : ℝ) ≤ ((C₀.card : ℝ) / (a : ℝ)) * (a : ℝ) ^ s := by
      have h1 : C₀.card.choose s ≤ C₀.card ^ s := v3_choose_le_pow C₀.card s
      have h2 : C₀.card ^ s ≤ C₀.card * a ^ (s - 1) := by
        conv_lhs => rw [show s = 1 + (s - 1) by omega, pow_add, pow_one]
        exact Nat.mul_le_mul_left C₀.card (Nat.pow_le_pow_left hC₀a (s - 1))
      have h3 : (C₀.card.choose s : ℝ) ≤ (C₀.card : ℝ) * (a : ℝ) ^ (s - 1) := by exact_mod_cast h1.trans h2
      have h4 : (C₀.card : ℝ) * (a : ℝ) ^ (s - 1) = ((C₀.card : ℝ) / (a : ℝ)) * (a : ℝ) ^ s := by
        conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
        field_simp [ha_pos.ne']
      linarith
    have hch2 : 2 * (s.choose 2 : ℝ) = (s : ℝ) * ((s - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.two_mul_choose_two s
    have hexp_s : Real.exp (2 * q' * (s.choose 2 : ℝ))
        = (Real.exp (q' * ((s - 1 : ℕ) : ℝ))) ^ s := by
      rw [← Real.exp_natCast_mul]; congr 1
      calc 2 * q' * (s.choose 2 : ℝ) = q' * (2 * (s.choose 2 : ℝ)) := by ring
        _ = q' * ((s : ℝ) * ((s - 1 : ℕ) : ℝ)) := by rw [hch2]
        _ = (s : ℝ) * (q' * ((s - 1 : ℕ) : ℝ)) := by ring
    have has_le : (((a - s : ℕ) : ℝ) + 1) ≤ (a : ℝ) := by
      have : a - s + 1 ≤ a := by omega
      exact_mod_cast this
    have hna_ge_half : (n : ℝ) / 2 ≤ ((n - a : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - a) := by omega
      have hcast : (n : ℝ) ≤ 2 * ((n - a : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hinv_na_sq : 4 * (a : ℝ) ^ 4 / ((n - a : ℕ) : ℝ) ^ 2 ≤ 16 * (a : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
      have hsq : (n : ℝ) ^ 2 / 4 ≤ ((n - a : ℕ) : ℝ) ^ 2 := by nlinarith
      calc 4 * (a : ℝ) ^ 4 / ((n - a : ℕ) : ℝ) ^ 2
          ≤ 4 * (a : ℝ) ^ 4 / ((n : ℝ) ^ 2 / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
        _ = 16 * (a : ℝ) ^ 4 / (n : ℝ) ^ 2 := by ring
    have hgf_le :
        ∑ W₁ ∈ ((Finset.univ \ C₀).powersetCard (a - s)).filter
            (fun W₁ => ∀ C ∈ PF.erase C₀, (W₁ ∩ C).card ≤ m₀),
          ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((W₁ ∩ C).card.choose 2 : ℝ))
          ≤ 48 * (a : ℝ) * (((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ s * (n.choose a : ℝ)) := by
      calc
        _ ≤ 6 * (((a - s : ℕ) : ℝ) + 1) * Real.exp (4 * (a : ℝ) ^ 4 / (U₁.card : ℝ))
              * (U₁.card.choose (a - s) : ℝ) := hgf
        _ ≤ 6 * (a : ℝ) * 8 * (((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ s * (n.choose a : ℝ)) := by
              have h1 : 6 * (((a - s : ℕ) : ℝ) + 1) * Real.exp (4 * (a : ℝ) ^ 4 / (U₁.card : ℝ))
                  ≤ 6 * (a : ℝ) * 8 :=
                mul_le_mul (by linarith) hexp_a4 (Real.exp_pos _).le (by positivity)
              exact mul_le_mul h1 hU₁_ch (Nat.cast_nonneg _) (by positivity)
        _ = 48 * (a : ℝ) * (((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ s * (n.choose a : ℝ)) := by ring
    calc
      (C₀.card.choose s : ℝ) * Real.exp (2 * q' * (s.choose 2 : ℝ))
          * (∑ W₁ ∈ ((Finset.univ \ C₀).powersetCard (a - s)).filter
                (fun W₁ => ∀ C ∈ PF.erase C₀, (W₁ ∩ C).card ≤ m₀),
              ∏ C ∈ PF.erase C₀, Real.exp (2 * q' * ((W₁ ∩ C).card.choose 2 : ℝ)))
          ≤ (((C₀.card : ℝ) / (a : ℝ)) * (a : ℝ) ^ s) * (Real.exp (q' * ((s - 1 : ℕ) : ℝ))) ^ s
              * (48 * (a : ℝ) * (((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ s * (n.choose a : ℝ))) := by
            rw [hexp_s]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hC₀_ch (pow_nonneg (Real.exp_pos _).le s))
              hgf_le (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
              (by positivity)
      _ = 48 * (C₀.card : ℝ)
            * (((a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ)) * Real.exp (q' * ((s - 1 : ℕ) : ℝ))) ^ s
            * (n.choose a : ℝ) := by
            rw [mul_pow, div_pow, div_pow, show ((a : ℝ) ^ 2) ^ s = (a : ℝ) ^ s * (a : ℝ) ^ s by rw [sq, mul_pow]]
            field_simp [ha_pos.ne', hna_pos.ne']
      _ ≤ 48 * (C₀.card : ℝ) * (16 * (a : ℝ) ^ 4 / (n : ℝ) ^ 2) * (n.choose a : ℝ) := by
            have hstep := (hdom s hs2 hsm).trans hinv_na_sq
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hstep (by positivity)) (Nat.cast_nonneg _)
      _ ≤ (C₀.card : ℝ) * (800 * (a : ℝ) ^ 4 / (n : ℝ) ^ 2) * (n.choose a : ℝ) := by
            have hnn : 0 ≤ (C₀.card : ℝ) * ((a : ℝ) ^ 4 / (n : ℝ) ^ 2) * (n.choose a : ℝ) := by positivity
            have h1 : 48 * (C₀.card : ℝ) * (16 * (a : ℝ) ^ 4 / (n : ℝ) ^ 2) * (n.choose a : ℝ)
                = 768 * ((C₀.card : ℝ) * ((a : ℝ) ^ 4 / (n : ℝ) ^ 2) * (n.choose a : ℝ)) := by ring
            have h2 : (C₀.card : ℝ) * (800 * (a : ℝ) ^ 4 / (n : ℝ) ^ 2) * (n.choose a : ℝ)
                = 800 * ((C₀.card : ℝ) * ((a : ℝ) ^ 4 / (n : ℝ) ^ 2) * (n.choose a : ℝ)) := by ring
            linarith
  have hsumC : ∑ C₀ ∈ PF, (C₀.card : ℝ) ≤ (n : ℝ) := by
    have hnat : ∑ C₀ ∈ PF, C₀.card ≤ n := by
      change ∑ C₀ ∈ PF, (id C₀).card ≤ n
      rw [← Finset.card_biUnion hdisj]
      calc (PF.biUnion id).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    exact_mod_cast hnat
  calc
    ∑ W ∈ 𝒲, ((∏ C ∈ PF, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))) - 1)
        ≤ ∑ C₀ ∈ PF, ∑ s ∈ Finset.Icc 2 (min C₀.card m₀),
            (C₀.card : ℝ) * (800 * (a : ℝ) ^ 4 / (n : ℝ) ^ 2) * (n.choose a : ℝ) :=
          hswap.trans (Finset.sum_le_sum fun C₀ hC₀ => Finset.sum_le_sum fun s hs => hinner_bd C₀ hC₀ s hs)
    _ ≤ ∑ C₀ ∈ PF, (a : ℝ) * ((C₀.card : ℝ) * (800 * (a : ℝ) ^ 4 / (n : ℝ) ^ 2) * (n.choose a : ℝ)) := by
          refine Finset.sum_le_sum fun C₀ hC₀ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.Icc 2 (min C₀.card m₀)).card ≤ a := by
            rw [Nat.card_Icc]; have h1 : min C₀.card m₀ ≤ C₀.card := min_le_left _ _
            have h2 := hcap C₀ hC₀; omega
          exact_mod_cast hcard
    _ = (∑ C₀ ∈ PF, (C₀.card : ℝ)) * (800 * (a : ℝ) ^ 5 / (n : ℝ) ^ 2 * (n.choose a : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun C₀ _ => by ring
    _ ≤ (n : ℝ) * (800 * (a : ℝ) ^ 5 / (n : ℝ) ^ 2 * (n.choose a : ℝ)) :=
          mul_le_mul_of_nonneg_right hsumC (by positivity)
    _ = 800 * ((a : ℝ) ^ 5 / (n : ℝ)) * (n.choose a : ℝ) := by field_simp [hn_pos.ne']

/-- **Degree-at-Most-4 Lemma for Outside Vertices (`140F` §13 / 2-Partition Clique Family):**
If `PF₁, PF₂` are pairwise-disjoint families of subsets of `Fin n` such that every pair of
distinct cliques `K₁ ≠ K₂` in `𝒦 := PF₁ ∪ PF₂` intersects in `≤ 2` vertices, then for any
`K₁ ∈ 𝒦` and any vertex `v ∉ K₁`, at most `4` vertices `u ∈ K₁` satisfy `s(v, u) ∈ familyEdges 𝒦`. -/
theorem forced_neighbors_le_four {n : ℕ}
    (PF₁ PF₂ : Finset (Finset (Fin n)))
    (hdisj₁ : (PF₁ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hdisj₂ : (PF₂ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hinter : ∀ C ∈ PF₁, ∀ D ∈ PF₂, C ≠ D → (C ∩ D).card ≤ 2)
    {K₁ : Finset (Fin n)} (hK₁ : K₁ ∈ PF₁ ∪ PF₂)
    {v : Fin n} (hv : v ∉ K₁) :
    (K₁.filter (fun u => s(v, u) ∈ familyEdges (PF₁ ∪ PF₂))).card ≤ 4 := by
  have hK_inter : ∀ K ∈ PF₁ ∪ PF₂, K ≠ K₁ → (K ∩ K₁).card ≤ 2 := by
    intro K hK hne
    rcases Finset.mem_union.mp hK with h1 | h2 <;> rcases Finset.mem_union.mp hK₁ with h1' | h2'
    · have hd : Disjoint K K₁ := hdisj₁ h1 h1' hne
      rw [Finset.disjoint_iff_inter_eq_empty.mp hd]; simp
    · exact hinter K h1 K₁ h2' hne
    · rw [Finset.inter_comm]; exact hinter K₁ h1' K h2 hne.symm
    · have hd : Disjoint K K₁ := hdisj₂ h2 h2' hne
      rw [Finset.disjoint_iff_inter_eq_empty.mp hd]; simp
  let N₁ := (PF₁.filter (fun K => v ∈ K)).biUnion (fun K => K ∩ K₁)
  let N₂ := (PF₂.filter (fun K => v ∈ K)).biUnion (fun K => K ∩ K₁)
  have hsub : K₁.filter (fun u => s(v, u) ∈ familyEdges (PF₁ ∪ PF₂)) ⊆ N₁ ∪ N₂ := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases Finset.mem_biUnion.mp hu.2 with ⟨K, hK, heK⟩
    rw [mem_indepEdges_iff] at heK
    have hvK : v ∈ K := heK.2 v (Sym2.mem_mk_left v u)
    have huK : u ∈ K := heK.2 u (Sym2.mem_mk_right v u)
    rcases Finset.mem_union.mp hK with hK1 | hK2
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hK1, hvK⟩,
        Finset.mem_inter.mpr ⟨huK, hu.1⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hK2, hvK⟩,
        Finset.mem_inter.mpr ⟨huK, hu.1⟩⟩)
  have hN₁_card : N₁.card ≤ 2 := by
    by_cases he : (PF₁.filter (fun K => v ∈ K)).Nonempty
    · rcases he with ⟨K, hK⟩
      have huniq : PF₁.filter (fun K' => v ∈ K') = {K} := by
        ext K'; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro ⟨hK'1, hvK'⟩
          by_contra hne
          have hd := hdisj₁ hK'1 (Finset.mem_filter.mp hK).1 hne
          exact Finset.disjoint_left.mp hd hvK' (Finset.mem_filter.mp hK).2
        · rintro rfl; exact Finset.mem_filter.mp hK
      have hne : K ≠ K₁ := fun h => hv (h ▸ (Finset.mem_filter.mp hK).2)
      dsimp only [N₁]; rw [huniq, Finset.singleton_biUnion]
      exact hK_inter K (Finset.mem_union_left _ (Finset.mem_filter.mp hK).1) hne
    · have hemp := Finset.not_nonempty_iff_eq_empty.mp he
      dsimp only [N₁]; rw [hemp]; simp
  have hN₂_card : N₂.card ≤ 2 := by
    by_cases he : (PF₂.filter (fun K => v ∈ K)).Nonempty
    · rcases he with ⟨K, hK⟩
      have huniq : PF₂.filter (fun K' => v ∈ K') = {K} := by
        ext K'; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro ⟨hK'2, hvK'⟩
          by_contra hne
          have hd := hdisj₂ hK'2 (Finset.mem_filter.mp hK).1 hne
          exact Finset.disjoint_left.mp hd hvK' (Finset.mem_filter.mp hK).2
        · rintro rfl; exact Finset.mem_filter.mp hK
      have hne : K ≠ K₁ := fun h => hv (h ▸ (Finset.mem_filter.mp hK).2)
      dsimp only [N₂]; rw [huniq, Finset.singleton_biUnion]
      exact hK_inter K (Finset.mem_union_right _ (Finset.mem_filter.mp hK).1) hne
    · have hemp := Finset.not_nonempty_iff_eq_empty.mp he
      dsimp only [N₂]; rw [hemp]; simp
  calc
    (K₁.filter (fun u => s(v, u) ∈ familyEdges (PF₁ ∪ PF₂))).card
        ≤ (N₁ ∪ N₂).card := Finset.card_le_card hsub
    _ ≤ N₁.card + N₂.card := Finset.card_union_le N₁ N₂
    _ ≤ 4 := by omega

/-- **Edge-Split Bound Relative to Any Clique `K₁ ∈ PF₁ ∪ PF₂`:**
`(indepEdges W ∩ familyEdges (PF₁ ∪ PF₂)).card
  ≤ (W ∩ K₁).card.choose 2 + 4 * (W \ K₁).card + (indepEdges (W \ K₁) ∩ familyEdges (PF₁ ∪ PF₂)).card`. -/
theorem card_inter_F0_split_clique {n : ℕ}
    (PF₁ PF₂ : Finset (Finset (Fin n)))
    (hdisj₁ : (PF₁ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hdisj₂ : (PF₂ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hinter : ∀ C ∈ PF₁, ∀ D ∈ PF₂, C ≠ D → (C ∩ D).card ≤ 2)
    {K₁ : Finset (Fin n)} (hK₁ : K₁ ∈ PF₁ ∪ PF₂) (W : Finset (Fin n)) :
    (indepEdges W ∩ familyEdges (PF₁ ∪ PF₂)).card
      ≤ (W ∩ K₁).card.choose 2 + 4 * (W \ K₁).card
        + (indepEdges (W \ K₁) ∩ familyEdges (PF₁ ∪ PF₂)).card := by
  let F₀ := familyEdges (PF₁ ∪ PF₂)
  let E_cross := (W \ K₁).biUnion (fun v => (K₁.filter (fun u => s(v, u) ∈ F₀)).image (fun u => s(v, u)))
  have hsub : indepEdges W ∩ F₀ ⊆ indepEdges (W ∩ K₁) ∪ E_cross ∪ (indepEdges (W \ K₁) ∩ F₀) := by
    intro e he
    rw [Finset.mem_inter] at he
    rcases he with ⟨heW, heF⟩
    rw [mem_indepEdges_iff] at heW
    rcases e with ⟨x, y⟩
    have hne : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using heW.1
    have hxW : x ∈ W := heW.2 x (Sym2.mem_mk_left x y)
    have hyW : y ∈ W := heW.2 y (Sym2.mem_mk_right x y)
    by_cases hxK : x ∈ K₁
    · by_cases hyK : y ∈ K₁
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        rw [mem_indepEdges_iff]
        refine ⟨heW.1, fun v hv => ?_⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hxW, hxK⟩
        · exact Finset.mem_inter.mpr ⟨hyW, hyK⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyW, hyK⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxK, ?_⟩, Sym2.eq_swap⟩
        rwa [Sym2.eq_swap]
    · by_cases hyK : y ∈ K₁
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxW, hxK⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyK, heF⟩, rfl⟩
      · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, heF⟩)
        rw [mem_indepEdges_iff]
        refine ⟨heW.1, fun v hv => ?_⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hxW, hxK⟩
        · exact Finset.mem_sdiff.mpr ⟨hyW, hyK⟩
  have hcross_card : E_cross.card ≤ 4 * (W \ K₁).card := by
    calc E_cross.card
        ≤ ∑ v ∈ W \ K₁, ((K₁.filter (fun u => s(v, u) ∈ F₀)).image (fun u => s(v, u))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ v ∈ W \ K₁, (K₁.filter (fun u => s(v, u) ∈ F₀)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _v ∈ W \ K₁, 4 :=
          Finset.sum_le_sum fun v hv => forced_neighbors_le_four PF₁ PF₂ hdisj₁ hdisj₂ hinter hK₁ (Finset.mem_sdiff.mp hv).2
      _ = 4 * (W \ K₁).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc (indepEdges W ∩ F₀).card
      ≤ (indepEdges (W ∩ K₁) ∪ E_cross ∪ (indepEdges (W \ K₁) ∩ F₀)).card := Finset.card_le_card hsub
    _ ≤ (indepEdges (W ∩ K₁) ∪ E_cross).card + (indepEdges (W \ K₁) ∩ F₀).card := Finset.card_union_le _ _
    _ ≤ (indepEdges (W ∩ K₁)).card + E_cross.card + (indepEdges (W \ K₁) ∩ F₀).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (W ∩ K₁).card.choose 2 + 4 * (W \ K₁).card + (indepEdges (W \ K₁) ∩ F₀).card := by
        rw [card_indepEdges]; omega

/-- **Non-Forced Edge Lower Bound When `W` Hits Two Distinct Cliques `K₁ ≠ K₂`:**
`(indepEdges W).card - (indepEdges W ∩ familyEdges (PF₁ ∪ PF₂)).card
  ≥ ((W ∩ K₁).card - 6) * ((W ∩ K₂).card - 2)`. -/
theorem card_sdiff_F0_two_cliques {n : ℕ}
    (PF₁ PF₂ : Finset (Finset (Fin n)))
    (hdisj₁ : (PF₁ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hdisj₂ : (PF₂ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hinter : ∀ C ∈ PF₁, ∀ D ∈ PF₂, C ≠ D → (C ∩ D).card ≤ 2)
    {K₁ K₂ : Finset (Fin n)} (hK₁ : K₁ ∈ PF₁ ∪ PF₂) (hK₂ : K₂ ∈ PF₁ ∪ PF₂) (hne : K₁ ≠ K₂)
    (W : Finset (Fin n)) :
    ((W ∩ K₁).card - 6) * ((W ∩ K₂).card - 2)
      ≤ (indepEdges W).card - (indepEdges W ∩ familyEdges (PF₁ ∪ PF₂)).card := by
  let F₀ := familyEdges (PF₁ ∪ PF₂)
  have hK₁K₂ : (K₁ ∩ K₂).card ≤ 2 := by
    rcases Finset.mem_union.mp hK₁ with h1 | h2 <;> rcases Finset.mem_union.mp hK₂ with h1' | h2'
    · have hd : Disjoint K₁ K₂ := hdisj₁ h1 h1' hne
      rw [Finset.disjoint_iff_inter_eq_empty.mp hd]; simp
    · exact hinter K₁ h1 K₂ h2' hne
    · rw [Finset.inter_comm]; exact hinter K₂ h1' K₁ h2 hne.symm
    · have hd : Disjoint K₁ K₂ := hdisj₂ h2 h2' hne
      rw [Finset.disjoint_iff_inter_eq_empty.mp hd]; simp
  let A₁ := (W ∩ K₁) \ K₂
  let A₂ := (W ∩ K₂) \ K₁
  have hA₁_ge : (W ∩ K₁).card - 2 ≤ A₁.card := by
    have h1 : A₁ = (W ∩ K₁) \ (W ∩ (K₁ ∩ K₂)) := by
      dsimp only [A₁]; ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h2 : (W ∩ (K₁ ∩ K₂)).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hK₁K₂
    have h3 : (W ∩ K₁).card - (W ∩ (K₁ ∩ K₂)).card ≤ ((W ∩ K₁) \ (W ∩ (K₁ ∩ K₂))).card :=
      Finset.le_card_sdiff _ _
    rw [← h1] at h3; omega
  have hA₂_ge : (W ∩ K₂).card - 2 ≤ A₂.card := by
    have h1 : A₂ = (W ∩ K₂) \ (W ∩ (K₁ ∩ K₂)) := by
      dsimp only [A₂]; ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h2 : (W ∩ (K₁ ∩ K₂)).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hK₁K₂
    have h3 : (W ∩ K₂).card - (W ∩ (K₁ ∩ K₂)).card ≤ ((W ∩ K₂) \ (W ∩ (K₁ ∩ K₂))).card :=
      Finset.le_card_sdiff _ _
    rw [← h1] at h3; omega
  have hdisjA : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun v h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2
  -- Map non-forced pairs `(u, v) ∈ (A₁ × A₂).filter (s(v, u) ∉ F₀)` injectively into `indepEdges W \ F₀`:
  let P := (A₁ ×ˢ A₂).filter (fun p => s(p.2, p.1) ∉ F₀)
  have hP_le : P.card ≤ (indepEdges W \ F₀).card := by
    have hinj : Set.InjOn (fun p : Fin n × Fin n => s(p.2, p.1)) (P : Set _) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
      have hp₂' := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
      rcases Sym2.eq_iff.mp heq with ⟨h2, h1⟩ | ⟨h21, _⟩
      · exact Prod.ext h1 h2
      · exact (Finset.disjoint_left.mp hdisjA hp₂'.1 (h21 ▸ hp₁'.2)).elim
    have hmaps : P.image (fun p => s(p.2, p.1)) ⊆ indepEdges W \ F₀ := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
      have hpf := Finset.mem_filter.mp hp
      have hpp := Finset.mem_product.mp hpf.1
      have hp1W : p.1 ∈ W := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hpp.1).1).1
      have hp2W : p.2 ∈ W := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hpp.2).1).1
      have hne_p : p.2 ≠ p.1 := fun h => Finset.disjoint_left.mp hdisjA hpp.1 (h ▸ hpp.2)
      refine Finset.mem_sdiff.mpr ⟨?_, hpf.2⟩
      rw [mem_indepEdges_iff]
      refine ⟨by simpa [Sym2.mk_isDiag_iff] using hne_p, fun v hv => ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hmaps
  have hP_ge : ((W ∩ K₁).card - 6) * ((W ∩ K₂).card - 2) ≤ P.card := by
    -- Fiber `P` by `v ∈ A₂`: for each `v ∈ A₂`, at most 4 elements `u ∈ A₁` have `s(v, u) ∈ F₀`!
    have hcard_P : P.card = ∑ v ∈ A₂, (A₁.filter (fun u => s(v, u) ∉ F₀)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        have hpf := Finset.mem_filter.mp hp
        have hpp := Finset.mem_product.mp hpf.1
        exact Finset.mem_sigma.mpr ⟨hpp.2, Finset.mem_filter.mpr ⟨hpp.1, hpf.2⟩⟩
      · intro p₁ _ p₂ _ heq
        have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
        have h1 : p₁.1 = p₂.1 := by
          cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; exact heq.2
        exact Prod.ext h1 h2
      · intro q hq
        have hqs := Finset.mem_sigma.mp hq
        have hqf := Finset.mem_filter.mp hqs.2
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqf.1, hqs.1⟩, hqf.2⟩, rfl⟩
    rw [hcard_P]
    have hfib : ∀ v ∈ A₂, (W ∩ K₁).card - 6 ≤ (A₁.filter (fun u => s(v, u) ∉ F₀)).card := fun v hv => by
      have hv_notK₁ : v ∉ K₁ := (Finset.mem_sdiff.mp hv).2
      have hbad_sub : A₁.filter (fun u => s(v, u) ∈ F₀) ⊆ K₁.filter (fun u => s(v, u) ∈ F₀) :=
        Finset.filter_subset_filter _ (Finset.sdiff_subset.trans Finset.inter_subset_right)
      have hbad_le : (A₁.filter (fun u => s(v, u) ∈ F₀)).card ≤ 4 :=
        (Finset.card_le_card hbad_sub).trans (forced_neighbors_le_four PF₁ PF₂ hdisj₁ hdisj₂ hinter hK₁ hv_notK₁)
      have hadd : (A₁.filter (fun u => s(v, u) ∈ F₀)).card + (A₁.filter (fun u => s(v, u) ∉ F₀)).card = A₁.card := by
        have hu : A₁.filter (fun u => s(v, u) ∈ F₀) ∪ A₁.filter (fun u => s(v, u) ∉ F₀) = A₁ := by
          ext u; by_cases h : s(v, u) ∈ F₀ <;> simp [h]
        have hd : Disjoint (A₁.filter (fun u => s(v, u) ∈ F₀)) (A₁.filter (fun u => s(v, u) ∉ F₀)) :=
          Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        rw [← Finset.card_union_of_disjoint hd, hu]
      omega
    calc ((W ∩ K₁).card - 6) * ((W ∩ K₂).card - 2)
        ≤ ((W ∩ K₁).card - 6) * A₂.card := Nat.mul_le_mul_left _ hA₂_ge
      _ = ∑ _v ∈ A₂, ((W ∩ K₁).card - 6) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ A₂, (A₁.filter (fun u => s(v, u) ∉ F₀)).card := Finset.sum_le_sum hfib
  have hsdiff_eq : (indepEdges W \ F₀).card = (indepEdges W).card - (indepEdges W ∩ F₀).card := by
    have := Finset.card_sdiff_add_card_inter (indepEdges W) F₀
    omega
  dsimp only [F₀] at hP_le hsdiff_eq
  omega

/-- Elementary convex quadratic endpoint bound: for `A ≥ 0` and `x₁ ≤ x ≤ x₂`,
`A * x^2 + B * x ≤ max (A * x₁^2 + B * x₁) (A * x₂^2 + B * x₂)`. -/
theorem quad_le_max_endpoints {A B x₁ x₂ x : ℝ} (hA : 0 ≤ A) (h1 : x₁ ≤ x) (h2 : x ≤ x₂) :
    A * x ^ 2 + B * x ≤ max (A * x₁ ^ 2 + B * x₁) (A * x₂ ^ 2 + B * x₂) := by
  by_cases h12 : x₁ = x₂
  · subst h12; have hx : x = x₁ := le_antisymm h2 h1; subst hx; simp
  have hlt : x₁ < x₂ := lt_of_le_of_ne (h1.trans h2) h12
  set θ : ℝ := (x₂ - x) / (x₂ - x₁)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hx_eq : x = θ * x₁ + (1 - θ) * x₂ := by dsimp only [θ]; field_simp [(sub_ne_zero.mpr hlt.ne')]; ring
  have hsq : x ^ 2 ≤ θ * x₁ ^ 2 + (1 - θ) * x₂ ^ 2 := by
    have hdiff : θ * x₁ ^ 2 + (1 - θ) * x₂ ^ 2 - (θ * x₁ + (1 - θ) * x₂) ^ 2
        = θ * (1 - θ) * (x₁ - x₂) ^ 2 := by ring
    rw [hx_eq]
    have hnn : 0 ≤ θ * (1 - θ) * (x₁ - x₂) ^ 2 := by nlinarith [sq_nonneg (x₁ - x₂)]
    linarith
  have hlin : A * x ^ 2 + B * x ≤ θ * (A * x₁ ^ 2 + B * x₁) + (1 - θ) * (A * x₂ ^ 2 + B * x₂) := by
    have h1' : A * x ^ 2 ≤ A * (θ * x₁ ^ 2 + (1 - θ) * x₂ ^ 2) := mul_le_mul_of_nonneg_left hsq hA
    have h2' : B * x = θ * (B * x₁) + (1 - θ) * (B * x₂) := by rw [hx_eq]; ring
    linarith
  have hmax : θ * (A * x₁ ^ 2 + B * x₁) + (1 - θ) * (A * x₂ ^ 2 + B * x₂)
      ≤ max (A * x₁ ^ 2 + B * x₁) (A * x₂ ^ 2 + B * x₂) := by
    have hle1 := le_max_left (A * x₁ ^ 2 + B * x₁) (A * x₂ ^ 2 + B * x₂)
    have hle2 := le_max_right (A * x₁ ^ 2 + B * x₁) (A * x₂ ^ 2 + B * x₂)
    nlinarith
  linarith

/-- Forced-pair excess sum over all non-planted `a`-sets `W ∈ C([n], a) \ H₀`. -/
noncomputable def forcedPairExcess {n : ℕ} (a : ℕ) (F₀ : Finset (Sym2 (Fin n)))
    (H₀ : Finset (Finset (Fin n))) (p : ℝ) : ℝ :=
  ∑ W ∈ (Finset.univ.powersetCard a) \ H₀,
    (1 - p) ^ (a.choose 2) * ((1 - p) ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)

/-- Exact identity relating `∑_{B ∈ extraIndepEdgeFamily n a H₀} (1 - p)^|B ∩ (edgePairs n \ F₀)|`
to `μ(p) - |H₀| (1 - p)^{B_a} + forcedPairExcess a F₀ H₀ p`. -/
theorem sum_extraIndepEdgeFamily_sdiff_eq {n a : ℕ} (ha : 2 ≤ a)
    {F₀ : Finset (Sym2 (Fin n))} (_hF₀ : F₀ ⊆ edgePairs n)
    (H₀ : Finset (Finset (Fin n))) (hH₀ : H₀ ⊆ Finset.univ.powersetCard a)
    {p : ℝ} (hp1 : p < 1) :
    ∑ B ∈ extraIndepEdgeFamily n a H₀, (1 - p) ^ (B ∩ (edgePairs n \ F₀)).card
      = (n.choose a : ℝ) * (1 - p) ^ (a.choose 2)
        - (H₀.card : ℝ) * (1 - p) ^ (a.choose 2)
        + forcedPairExcess a F₀ H₀ p := by
  have h1p_pos : 0 < 1 - p := by linarith
  have hinj : Set.InjOn (indepEdges (n := n)) (((Finset.univ.powersetCard a) \ H₀ : Finset _) : Set _) :=
    (indepEdges_injOn_powersetCard ha).mono (by exact_mod_cast Finset.sdiff_subset)
  unfold extraIndepEdgeFamily forcedPairExcess
  rw [Finset.sum_image hinj]
  have hpt : ∀ W ∈ (Finset.univ.powersetCard a) \ H₀,
      (1 - p) ^ (indepEdges W ∩ (edgePairs n \ F₀)).card
        = (1 - p) ^ (a.choose 2)
          + (1 - p) ^ (a.choose 2) * ((1 - p) ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1) := by
    intro W hW
    have hWa : W.card = a := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hW).1).2
    have hsubE : indepEdges W ⊆ edgePairs n := indepEdges_subset_edgePairs W
    have hEq : indepEdges W ∩ (edgePairs n \ F₀) = indepEdges W \ F₀ := by
      ext e; simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hsubE h1, h3⟩⟩
    have hcard_sd : (indepEdges W \ F₀).card = a.choose 2 - (indepEdges W ∩ F₀).card := by
      have h1 := Finset.card_sdiff_add_card_inter (indepEdges W) F₀
      rw [card_indepEdges, hWa] at h1; omega
    rw [hEq, hcard_sd]
    have hle : (indepEdges W ∩ F₀).card ≤ a.choose 2 := by
      calc (indepEdges W ∩ F₀).card ≤ (indepEdges W).card := Finset.card_le_card Finset.inter_subset_left
        _ = a.choose 2 := by rw [card_indepEdges, hWa]
    rw [mul_sub, mul_one, add_sub_cancel, zpow_neg, zpow_natCast]
    have hpow : (1 - p) ^ (a.choose 2)
        = (1 - p) ^ (a.choose 2 - (indepEdges W ∩ F₀).card) * (1 - p) ^ (indepEdges W ∩ F₀).card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h1p_pos.ne'), mul_one]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_sdiff_of_subset hH₀, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by
      calc H₀.card ≤ (Finset.univ.powersetCard a : Finset (Finset (Fin n))).card := Finset.card_le_card hH₀
        _ = n.choose a := by simp)]
  ring

set_option maxHeartbeats 1200000 in
/-- **Master 3-Case Forced-Pair Excess Bound (`140F` Item #4 / `139B` §13.1):**
For ANY two pairwise-disjoint `a`-capped families `PF₁, PF₂` whose distinct cliques intersect in `≤ 2`
vertices, let `𝒦 = PF₁ ∪ PF₂`, `F₀ = familyEdges 𝒦`, `H₀ = 𝒦.filter (·.card = a)`, `m₀ = (9 * a) / 20`,
`q' = -log(1 - p')`. Under the Case 1 tail domination `hdom`, `forcedPairExcess F₀ H₀ p'` is bounded
explicitly by the sum of the 4 elementary terms (Case 1, Case 2a, Case 2b, Case 3)! -/
theorem forced_pair_excess_bound {n a : ℕ}
    (PF₁ PF₂ : Finset (Finset (Fin n)))
    (hdisj₁ : (PF₁ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hdisj₂ : (PF₂ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hcap₁ : ∀ C ∈ PF₁, C.card ≤ a) (hcap₂ : ∀ D ∈ PF₂, D.card ≤ a)
    (hinter : ∀ C ∈ PF₁, ∀ D ∈ PF₂, C ≠ D → (C ∩ D).card ≤ 2)
    (ha20 : 20 ≤ a) (h4a4 : 4 * a ^ 4 ≤ n) (h2a : 2 * a < n)
    {p' : ℝ} (hp'0 : 0 ≤ p') (hp'1 : p' < 1)
    (hdom : ∀ t : ℕ, 2 ≤ t → t ≤ (9 * a) / 20 →
      (((a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ)) * Real.exp (-Real.log (1 - p') * ((t - 1 : ℕ) : ℝ))) ^ t
        ≤ 4 * (a : ℝ) ^ 4 / ((n - a : ℕ) : ℝ) ^ 2) :
    let 𝒦 := PF₁ ∪ PF₂
    let F₀ := familyEdges 𝒦
    let H₀ := 𝒦.filter (fun K => K.card = a)
    let m₀ := (9 * a) / 20
    let R_max := a - m₀ - 1
    let q' := -Real.log (1 - p')
    let μ' := (n.choose a : ℝ) * (1 - p') ^ (a.choose 2)
    forcedPairExcess a F₀ H₀ p'
      ≤ 800 * ((a : ℝ) ^ 5 / (n : ℝ)) * μ'
        + 4 * (n : ℝ) ^ 2 * Real.exp (-q' * ((a : ℝ) - 5))
        + 96 * (a : ℝ) ^ 2 * (n : ℝ)
            * max (Real.exp (2 * Real.log ((a : ℝ) * (n : ℝ)) - q' * (2 * (a : ℝ) - 11)))
                  (Real.exp ((R_max : ℝ) * Real.log ((a : ℝ) * (n : ℝ))
                      - q' * ((R_max : ℝ) * (a : ℝ) - (R_max : ℝ) * ((R_max : ℝ) + 1) / 2 - 4 * (R_max : ℝ))))
        + 4 * ((a : ℝ) + 1) * (n : ℝ) ^ 2 * (4 : ℝ) ^ a * (n : ℝ) ^ (a - 2 * m₀ + 2)
            * Real.exp (-q' * ((((m₀ - 5) * (m₀ - 1) : ℕ) : ℝ))) := by
  intro 𝒦 F₀ H₀ m₀ R_max q' μ'
  have h1p_pos : 0 < 1 - p' := by linarith
  have hq'_nn : 0 ≤ q' := by
    dsimp only [q']
    have : Real.log (1 - p') ≤ 0 := Real.log_nonpos h1p_pos.le (by linarith)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hna_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Express `(1 - p') ^ (-k : ℤ) = exp (q' * k)` and `(1 - p') ^ k = exp (-q' * k)`:
  have hpow_exp : ∀ k : ℕ, (1 - p') ^ k = Real.exp (-q' * (k : ℝ)) := fun k => by
    dsimp only [q']; rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1p_pos]
  have hzpow_exp : ∀ k : ℕ, (1 - p') ^ (-(k : ℤ)) = Real.exp (q' * (k : ℝ)) := fun k => by
    dsimp only [q']; rw [zpow_neg, zpow_natCast, mul_comm, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log h1p_pos, inv_pow]
  -- Partition `𝒲 := (univ.powersetCard a) \ H₀` into 4 sets: `S1`, `S2a`, `S2b`, `S3`:
  let 𝒲 := (Finset.univ.powersetCard a) \ H₀
  let bigCliques : Finset (Fin n) → Finset (Finset (Fin n)) := fun W => 𝒦.filter (fun K => m₀ < (W ∩ K).card)
  let S1 := 𝒲.filter (fun W => (bigCliques W).card = 0)
  let S2a := 𝒲.filter (fun W => (bigCliques W).card = 1 ∧ ∃ K ∈ bigCliques W, (W ∩ K).card = a - 1)
  let S2b := 𝒲.filter (fun W => (bigCliques W).card = 1 ∧ ∀ K ∈ bigCliques W, (W ∩ K).card ≠ a - 1)
  let S3 := 𝒲.filter (fun W => 2 ≤ (bigCliques W).card)
  have hterm_nn : ∀ W ∈ 𝒲, 0 ≤ (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1) := by
    intro W _
    rw [hzpow_exp]
    exact mul_nonneg (pow_nonneg h1p_pos.le _) (by linarith [Real.one_le_exp (by positivity : 0 ≤ q' * ((indepEdges W ∩ F₀).card : ℝ))])
  have hsplit_𝒲 : forcedPairExcess a F₀ H₀ p'
      ≤ (∑ W ∈ S1, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1))
        + (∑ W ∈ S2a, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1))
        + (∑ W ∈ S2b, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1))
        + (∑ W ∈ S3, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)) := by
    unfold forcedPairExcess
    have hcov : 𝒲 ⊆ S1 ∪ S2a ∪ S2b ∪ S3 := by
      intro W hW
      by_cases h0 : (bigCliques W).card = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hW, h0⟩)))
      · by_cases h1 : (bigCliques W).card = 1
        · by_cases ha1 : ∃ K ∈ bigCliques W, (W ∩ K).card = a - 1
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hW, h1, ha1⟩)))
          · push Not at ha1
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hW, h1, ha1⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hW, by omega⟩)
    have hsum_u := Finset.sum_le_sum_of_subset_of_nonneg hcov fun W hW _ => by
      have hW' : W ∈ 𝒲 := by
        simp only [Finset.mem_union, S1, S2a, S2b, S3, Finset.mem_filter] at hW
        rcases hW with ((h | h) | h) | h <;> exact h.1
      exact hterm_nn W hW'
    refine hsum_u.trans ?_
    have hle1 := v3_sum_union_le (s₁ := S1 ∪ S2a ∪ S2b) (s₂ := S3)
      (f := fun W => (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1))
      (fun W hW => by
        simp only [Finset.mem_union, S1, S2a, S2b, S3, Finset.mem_filter] at hW
        rcases hW with (((h | h) | h) | h) <;> exact hterm_nn W h.1)
    have hle2 := v3_sum_union_le (s₁ := S1 ∪ S2a) (s₂ := S2b)
      (f := fun W => (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1))
      (fun W hW => by
        simp only [Finset.mem_union, S1, S2a, S2b, Finset.mem_filter] at hW
        rcases hW with ((h | h) | h) <;> exact hterm_nn W h.1)
    have hle3 := v3_sum_union_le (s₁ := S1) (s₂ := S2a)
      (f := fun W => (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1))
      (fun W hW => by
        simp only [Finset.mem_union, S1, S2a, Finset.mem_filter] at hW
        rcases hW with h | h <;> exact hterm_nn W h.1)
    linarith
  -- === CASE 1: `S1` ===
  have hCase1 :
      ∑ W ∈ S1, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
        ≤ 800 * ((a : ℝ) ^ 5 / (n : ℝ)) * μ' := by
    have hpt1 : ∀ W ∈ S1,
        (1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1
          ≤ (1 / 2) * ((∏ C ∈ PF₁, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))) - 1)
            + (1 / 2) * ((∏ D ∈ PF₂, Real.exp (2 * q' * ((W ∩ D).card.choose 2 : ℝ))) - 1) := by
      intro W _
      rw [hzpow_exp]
      have hedge : (indepEdges W ∩ F₀).card
          ≤ (∑ C ∈ PF₁, (W ∩ C).card.choose 2) + (∑ D ∈ PF₂, (W ∩ D).card.choose 2) := by
        have hF_eq : F₀ = familyEdges PF₁ ∪ familyEdges PF₂ := by
          dsimp only [F₀, 𝒦, familyEdges]; exact Finset.union_biUnion
        have hsub : indepEdges W ∩ F₀ ⊆ (indepEdges W ∩ familyEdges PF₁) ∪ (indepEdges W ∩ familyEdges PF₂) := by
          rw [hF_eq, Finset.inter_union_distrib_left]
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (card_inter_familyEdges_le_sum_choose PF₁ W) (card_inter_familyEdges_le_sum_choose PF₂ W)))
      have hedge_r : q' * ((indepEdges W ∩ F₀).card : ℝ)
          ≤ (∑ C ∈ PF₁, q' * ((W ∩ C).card.choose 2 : ℝ)) + (∑ D ∈ PF₂, q' * ((W ∩ D).card.choose 2 : ℝ)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hedge) hq'_nn
      have h1 := Real.exp_le_exp.mpr hedge_r
      have h2 := exp_add_sub_one_le_half (∑ C ∈ PF₁, q' * ((W ∩ C).card.choose 2 : ℝ))
        (∑ D ∈ PF₂, q' * ((W ∩ D).card.choose 2 : ℝ))
      have he1 : Real.exp (2 * ∑ C ∈ PF₁, q' * ((W ∩ C).card.choose 2 : ℝ))
          = ∏ C ∈ PF₁, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ)) := by
        rw [Finset.mul_sum, Real.exp_sum]; refine Finset.prod_congr rfl fun C _ => by ring_nf
      have he2 : Real.exp (2 * ∑ D ∈ PF₂, q' * ((W ∩ D).card.choose 2 : ℝ))
          = ∏ D ∈ PF₂, Real.exp (2 * q' * ((W ∩ D).card.choose 2 : ℝ)) := by
        rw [Finset.mul_sum, Real.exp_sum]; refine Finset.prod_congr rfl fun D _ => by ring_nf
      rw [he1, he2] at h2
      linarith
    have hS1_sub1 : S1 ⊆ (Finset.univ.powersetCard a).filter (fun W => ∀ C ∈ PF₁, (W ∩ C).card ≤ m₀) := by
      intro W hW
      have hm := Finset.mem_filter.mp hW
      have h0 := Finset.card_eq_zero.mp hm.2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm.1).1, fun C hC => ?_⟩
      by_contra hgt; push Not at hgt
      have : C ∈ bigCliques W := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hC, hgt⟩
      rw [h0] at this; exact Finset.notMem_empty C this
    have hS1_sub2 : S1 ⊆ (Finset.univ.powersetCard a).filter (fun W => ∀ D ∈ PF₂, (W ∩ D).card ≤ m₀) := by
      intro W hW
      have hm := Finset.mem_filter.mp hW
      have h0 := Finset.card_eq_zero.mp hm.2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm.1).1, fun D hD => ?_⟩
      by_contra hgt; push Not at hgt
      have : D ∈ bigCliques W := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hD, hgt⟩
      rw [h0] at this; exact Finset.notMem_empty D this
    have hprod_ge1 : ∀ (PF : Finset (Finset (Fin n))) (W : Finset (Fin n)),
        0 ≤ (∏ C ∈ PF, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))) - 1 := fun PF W => by
      have : (1 : ℝ) ≤ ∏ C ∈ PF, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ)) :=
        v3_one_le_prod fun C _ => Real.one_le_exp (by positivity)
      linarith
    have hb1 := single_partition_case1_excess_le PF₁ hdisj₁ hcap₁ (by omega) h4a4 h2a hq'_nn hdom
    have hb2 := single_partition_case1_excess_le PF₂ hdisj₂ hcap₂ (by omega) h4a4 h2a hq'_nn hdom
    calc
      ∑ W ∈ S1, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
          = (1 - p') ^ (a.choose 2) * ∑ W ∈ S1, ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (1 - p') ^ (a.choose 2) *
            ((1 / 2) * (∑ W ∈ S1, ((∏ C ∈ PF₁, Real.exp (2 * q' * ((W ∩ C).card.choose 2 : ℝ))) - 1))
              + (1 / 2) * (∑ W ∈ S1, ((∏ D ∈ PF₂, Real.exp (2 * q' * ((W ∩ D).card.choose 2 : ℝ))) - 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1p_pos.le _)
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum hpt1
      _ ≤ (1 - p') ^ (a.choose 2) *
            ((1 / 2) * (800 * ((a : ℝ) ^ 5 / (n : ℝ)) * (n.choose a : ℝ))
              + (1 / 2) * (800 * ((a : ℝ) ^ 5 / (n : ℝ)) * (n.choose a : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1p_pos.le _)
            have hle1 := (Finset.sum_le_sum_of_subset_of_nonneg hS1_sub1 fun W _ _ => hprod_ge1 PF₁ W).trans hb1
            have hle2 := (Finset.sum_le_sum_of_subset_of_nonneg hS1_sub2 fun W _ _ => hprod_ge1 PF₂ W).trans hb2
            linarith
      _ = 800 * ((a : ℝ) ^ 5 / (n : ℝ)) * μ' := by dsimp only [μ']; ring
  -- === CASE 2a: `S2a` (`r = 1`, unique `K₁` with `|W ∩ K₁| = a - 1`) ===
  have hCase2a :
      ∑ W ∈ S2a, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
        ≤ 4 * (n : ℝ) ^ 2 * Real.exp (-q' * ((a : ℝ) - 5)) := by
    have hpt2a : ∀ W ∈ S2a,
        (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
          ≤ Real.exp (-q' * ((a : ℝ) - 5)) := by
      intro W hW
      have hW_mem := Finset.mem_filter.mp hW
      have hWa : W.card = a := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hW_mem.1).1).2
      rcases hW_mem.2.2 with ⟨K₁, hK₁_big, hWK₁⟩
      have hK₁ : K₁ ∈ 𝒦 := (Finset.mem_filter.mp hK₁_big).1
      have hWdiff : (W \ K₁).card = 1 := by
        have hd : Disjoint (W ∩ K₁) (W \ K₁) := Finset.disjoint_left.mpr fun v h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have htot : (W ∩ K₁).card + (W \ K₁).card = W.card := by
          rw [← Finset.card_union_of_disjoint hd, v3_inter_union_sdiff]
        omega
      have hsplit := card_inter_F0_split_clique PF₁ PF₂ hdisj₁ hdisj₂ hinter hK₁ W
      have hdiff_edges : (indepEdges (W \ K₁) ∩ F₀).card = 0 := by
        have h1 : (indepEdges (W \ K₁) ∩ F₀).card ≤ (indepEdges (W \ K₁)).card :=
          Finset.card_le_card Finset.inter_subset_left
        rw [card_indepEdges, hWdiff] at h1
        have h0 : (1 : ℕ).choose 2 = 0 := by decide
        omega
      have hedge_le : (indepEdges W ∩ F₀).card ≤ (a - 1).choose 2 + 4 := by
        rw [hWK₁, hWdiff, hdiff_edges] at hsplit; omega
      have hch_diff : (a.choose 2 : ℝ) - ((a - 1).choose 2 : ℝ) = (a : ℝ) - 1 := by
        have hnat : a.choose 2 = (a - 1).choose 2 + (a - 1) := by
          conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
          ring
        have hcast : (a.choose 2 : ℝ) = ((a - 1).choose 2 : ℝ) + ((a - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at hcast
        linarith
      rw [hpow_exp, hzpow_exp]
      have h1 : Real.exp (-q' * (a.choose 2 : ℝ)) * (Real.exp (q' * ((indepEdges W ∩ F₀).card : ℝ)) - 1)
          ≤ Real.exp (-q' * (a.choose 2 : ℝ)) * Real.exp (q' * ((indepEdges W ∩ F₀).card : ℝ)) := by
        nlinarith [Real.exp_pos (-q' * (a.choose 2 : ℝ))]
      refine h1.trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hle_r : ((indepEdges W ∩ F₀).card : ℝ) ≤ ((a - 1).choose 2 : ℝ) + 4 := by exact_mod_cast hedge_le
      nlinarith
    -- Count `|S2a| ≤ 4 * n^2`: each `W ∈ S2a` has `K₁ ∈ 𝒦` with `|K₁| ≥ a - 1`, `W ∩ K₁` of size `a - 1`, and `v ∈ W \ K₁`!
    let 𝒦_big := 𝒦.filter (fun K => a - 1 ≤ K.card)
    have h𝒦_big_card : 𝒦_big.card * (a - 1) ≤ 2 * n := by
      have hsub_u : 𝒦_big ⊆ PF₁.filter (fun K => a - 1 ≤ K.card) ∪ PF₂.filter (fun K => a - 1 ≤ K.card) := by
        intro K hK
        have hm := Finset.mem_filter.mp hK
        rcases Finset.mem_union.mp hm.1 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hm.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hm.2⟩)
      have hb1 : (PF₁.filter (fun K => a - 1 ≤ K.card)).card * (a - 1) ≤ n := by
        calc (PF₁.filter (fun K => a - 1 ≤ K.card)).card * (a - 1)
            = ∑ _K ∈ PF₁.filter (fun K => a - 1 ≤ K.card), (a - 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ K ∈ PF₁.filter (fun K => a - 1 ≤ K.card), K.card := Finset.sum_le_sum fun K hK => (Finset.mem_filter.mp hK).2
          _ ≤ ∑ K ∈ PF₁, K.card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = (PF₁.biUnion id).card := (Finset.card_biUnion hdisj₁).symm
          _ ≤ n := by calc (PF₁.biUnion id).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
              _ = n := by simp
      have hb2 : (PF₂.filter (fun K => a - 1 ≤ K.card)).card * (a - 1) ≤ n := by
        calc (PF₂.filter (fun K => a - 1 ≤ K.card)).card * (a - 1)
            = ∑ _K ∈ PF₂.filter (fun K => a - 1 ≤ K.card), (a - 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ K ∈ PF₂.filter (fun K => a - 1 ≤ K.card), K.card := Finset.sum_le_sum fun K hK => (Finset.mem_filter.mp hK).2
          _ ≤ ∑ K ∈ PF₂, K.card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = (PF₂.biUnion id).card := (Finset.card_biUnion hdisj₂).symm
          _ ≤ n := by calc (PF₂.biUnion id).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
              _ = n := by simp
      have hcard_u : 𝒦_big.card ≤ (PF₁.filter (fun K => a - 1 ≤ K.card)).card + (PF₂.filter (fun K => a - 1 ≤ K.card)).card :=
        (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
      nlinarith
    have hS2a_card : (S2a.card : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      have hcov : S2a ⊆ 𝒦_big.biUnion (fun K => (K.powersetCard (a - 1)).biUnion
          (fun A => Finset.univ.image (fun v : Fin n => insert v A))) := by
        intro W hW
        have hWm := Finset.mem_filter.mp hW
        have hWa : W.card = a := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hWm.1).1).2
        rcases hWm.2.2 with ⟨K, hKbig, hWK⟩
        have hK𝒦 : K ∈ 𝒦 := (Finset.mem_filter.mp hKbig).1
        have hK_ge : a - 1 ≤ K.card := by
          calc a - 1 = (W ∩ K).card := hWK.symm
            _ ≤ K.card := Finset.card_le_card Finset.inter_subset_right
        have hWdiff_card : (W \ K).card = 1 := by
          have hd : Disjoint (W ∩ K) (W \ K) := Finset.disjoint_left.mpr fun v h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have htot : (W ∩ K).card + (W \ K).card = W.card := by
            rw [← Finset.card_union_of_disjoint hd, v3_inter_union_sdiff]
          omega
        rcases Finset.card_eq_one.mp hWdiff_card with ⟨v, hv⟩
        refine Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hK𝒦, hK_ge⟩,
          Finset.mem_biUnion.mpr ⟨W ∩ K, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hWK⟩,
            Finset.mem_image.mpr ⟨v, Finset.mem_univ v, ?_⟩⟩⟩
        rw [← Finset.union_singleton, ← hv, v3_inter_union_sdiff]
      have hnat : S2a.card ≤ 𝒦_big.card * a * n := by
        calc S2a.card
            ≤ ∑ K ∈ 𝒦_big, ((K.powersetCard (a - 1)).biUnion
                (fun A => Finset.univ.image (fun v : Fin n => insert v A))).card :=
              (Finset.card_le_card hcov).trans Finset.card_biUnion_le
          _ ≤ ∑ K ∈ 𝒦_big, (K.card.choose (a - 1)) * n := by
              refine Finset.sum_le_sum fun K _ => ?_
              calc ((K.powersetCard (a - 1)).biUnion (fun A => Finset.univ.image (fun v : Fin n => insert v A))).card
                  ≤ ∑ A ∈ K.powersetCard (a - 1), (Finset.univ.image (fun v : Fin n => insert v A)).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _A ∈ K.powersetCard (a - 1), n :=
                    Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
                _ = (K.card.choose (a - 1)) * n := by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
          _ ≤ ∑ _K ∈ 𝒦_big, a * n := by
              refine Finset.sum_le_sum fun K hK => Nat.mul_le_mul_right n ?_
              have hKa : K.card ≤ a := by
                rcases Finset.mem_union.mp (Finset.mem_filter.mp hK).1 with h1 | h2
                · exact hcap₁ K h1
                · exact hcap₂ K h2
              calc K.card.choose (a - 1) ≤ a.choose (a - 1) := Nat.choose_le_choose _ hKa
                _ = a := by
                  rw [← Nat.choose_symm (by omega : a - 1 ≤ a), show a - (a - 1) = 1 by omega, Nat.choose_one_right]
          _ = 𝒦_big.card * a * n := by rw [Finset.sum_const, smul_eq_mul, mul_assoc]
      have ha_le_2 : a ≤ 2 * (a - 1) := by omega
      have htot : S2a.card ≤ 4 * n * n := by
        have h1 : 𝒦_big.card * a ≤ 4 * n := by
          calc 𝒦_big.card * a ≤ 𝒦_big.card * (2 * (a - 1)) := Nat.mul_le_mul_left _ ha_le_2
            _ = 2 * (𝒦_big.card * (a - 1)) := by ring
            _ ≤ 2 * (2 * n) := Nat.mul_le_mul_left 2 h𝒦_big_card
            _ = 4 * n := by ring
        exact hnat.trans (Nat.mul_le_mul_right n h1)
      have hcast : (S2a.card : ℝ) ≤ (4 * n * n : ℕ) := by exact_mod_cast htot
      push_cast at hcast; linarith
    calc
      ∑ W ∈ S2a, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
          ≤ ∑ _W ∈ S2a, Real.exp (-q' * ((a : ℝ) - 5)) := Finset.sum_le_sum hpt2a
      _ = (S2a.card : ℝ) * Real.exp (-q' * ((a : ℝ) - 5)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (n : ℝ) ^ 2 * Real.exp (-q' * ((a : ℝ) - 5)) :=
            mul_le_mul_of_nonneg_right hS2a_card (Real.exp_pos _).le
  -- === CASE 2b: `S2b` (`2 ≤ r ≤ R_max = a - m₀ - 1`) ===
  have hCase2b :
      ∑ W ∈ S2b, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
        ≤ 96 * (a : ℝ) ^ 2 * (n : ℝ)
            * max (Real.exp (2 * Real.log ((a : ℝ) * (n : ℝ)) - q' * (2 * (a : ℝ) - 11)))
                  (Real.exp ((R_max : ℝ) * Real.log ((a : ℝ) * (n : ℝ))
                      - q' * ((R_max : ℝ) * (a : ℝ) - (R_max : ℝ) * ((R_max : ℝ) + 1) / 2 - 4 * (R_max : ℝ)))) := by
    let 𝒦_ne := 𝒦.filter (fun K => K.Nonempty)
    have h𝒦_ne_card : 𝒦_ne.card ≤ 2 * n := by
      have hsub_u : 𝒦_ne ⊆ PF₁.filter Finset.Nonempty ∪ PF₂.filter Finset.Nonempty := by
        intro K hK; have hm := Finset.mem_filter.mp hK
        rcases Finset.mem_union.mp hm.1 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hm.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hm.2⟩)
      have hb1 : (PF₁.filter Finset.Nonempty).card ≤ n := by
        calc (PF₁.filter Finset.Nonempty).card
            = ∑ _K ∈ PF₁.filter Finset.Nonempty, 1 := by simp
          _ ≤ ∑ K ∈ PF₁.filter Finset.Nonempty, K.card :=
              Finset.sum_le_sum fun K hK => Finset.card_pos.mpr (Finset.mem_filter.mp hK).2
          _ ≤ ∑ K ∈ PF₁, K.card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = (PF₁.biUnion id).card := (Finset.card_biUnion hdisj₁).symm
          _ ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
      have hb2 : (PF₂.filter Finset.Nonempty).card ≤ n := by
        calc (PF₂.filter Finset.Nonempty).card
            = ∑ _K ∈ PF₂.filter Finset.Nonempty, 1 := by simp
          _ ≤ ∑ K ∈ PF₂.filter Finset.Nonempty, K.card :=
              Finset.sum_le_sum fun K hK => Finset.card_pos.mpr (Finset.mem_filter.mp hK).2
          _ ≤ ∑ K ∈ PF₂, K.card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = (PF₂.biUnion id).card := (Finset.card_biUnion hdisj₂).symm
          _ ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
      exact (Finset.card_le_card hsub_u).trans ((Finset.card_union_le _ _).trans (by omega))
    -- Set maximum exponential endpoint value `M_end`:
    set M_end : ℝ :=
      max (Real.exp (2 * Real.log ((a : ℝ) * (n : ℝ)) - q' * (2 * (a : ℝ) - 11)))
          (Real.exp ((R_max : ℝ) * Real.log ((a : ℝ) * (n : ℝ))
              - q' * ((R_max : ℝ) * (a : ℝ) - (R_max : ℝ) * ((R_max : ℝ) + 1) / 2 - 4 * (R_max : ℝ))))
    have hM_end_nn : 0 ≤ M_end := le_trans (Real.exp_pos _).le (le_max_left _ _)
    -- For each `K₁ ∈ 𝒦_ne` and `r ∈ Icc 2 R_max`, define `S2b_Kr K₁ r`:
    let S2b_Kr : Finset (Fin n) → ℕ → Finset (Finset (Fin n)) := fun K₁ r =>
      S2b.filter (fun W => K₁ ∈ bigCliques W ∧ (W \ K₁).card = r)
    have hS2b_cov :
        ∑ W ∈ S2b, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
          ≤ ∑ K₁ ∈ 𝒦_ne, ∑ r ∈ Finset.Icc 2 R_max,
              ∑ W ∈ S2b_Kr K₁ r, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1) := by
      have hpt_cov : ∀ W ∈ S2b,
          (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
            ≤ ∑ K₁ ∈ 𝒦_ne, ∑ r ∈ Finset.Icc 2 R_max,
                if W ∈ S2b_Kr K₁ r then
                  (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
                else 0 := by
        intro W hW
        have hWm := Finset.mem_filter.mp hW
        have hWa : W.card = a := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hWm.1).1).2
        have hWnotH₀ : W ∉ H₀ := (Finset.mem_sdiff.mp hWm.1).2
        rcases Finset.card_eq_one.mp hWm.2.1 with ⟨K₁, hK₁_eq⟩
        have hK₁_big : K₁ ∈ bigCliques W := by rw [hK₁_eq]; exact Finset.mem_singleton_self K₁
        have hK₁_𝒦 : K₁ ∈ 𝒦 := (Finset.mem_filter.mp hK₁_big).1
        have hWK₁_gt : m₀ < (W ∩ K₁).card := (Finset.mem_filter.mp hK₁_big).2
        have hK₁_ne : K₁ ∈ 𝒦_ne := Finset.mem_filter.mpr ⟨hK₁_𝒦,
          Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < (W ∩ K₁).card) (Finset.card_le_card Finset.inter_subset_right))⟩
        have hK₁_cap : K₁.card ≤ a := by
          rcases Finset.mem_union.mp hK₁_𝒦 with h1 | h2
          · exact hcap₁ K₁ h1
          · exact hcap₂ K₁ h2
        have hWK₁_ne_a : (W ∩ K₁).card ≠ a := by
          intro heq
          have hWsub : W ⊆ K₁ := by
            have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega : W.card ≤ (W ∩ K₁).card)
            rw [← h1]; exact Finset.inter_subset_right
          have hWK_eq : W = K₁ := Finset.eq_of_subset_of_card_le hWsub (by omega)
          exact hWnotH₀ (Finset.mem_filter.mpr ⟨hWK_eq ▸ hK₁_𝒦, hWa⟩)
        have hWK₁_ne_a1 : (W ∩ K₁).card ≠ a - 1 := hWm.2.2 K₁ hK₁_big
        have hd : Disjoint (W ∩ K₁) (W \ K₁) := Finset.disjoint_left.mpr fun v h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have htot : (W ∩ K₁).card + (W \ K₁).card = a := by
          rw [← Finset.card_union_of_disjoint hd, v3_inter_union_sdiff, hWa]
        have hr_mem : (W \ K₁).card ∈ Finset.Icc 2 R_max := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hW_in : W ∈ S2b_Kr K₁ (W \ K₁).card := Finset.mem_filter.mpr ⟨hW, hK₁_big, rfl⟩
        have hsingle : (if W ∈ S2b_Kr K₁ (W \ K₁).card then
              (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
            else 0)
            ≤ ∑ K ∈ 𝒦_ne, ∑ r ∈ Finset.Icc 2 R_max,
                if W ∈ S2b_Kr K r then
                  (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
                else 0 := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun K => ∑ r ∈ Finset.Icc 2 R_max,
            if W ∈ S2b_Kr K r then (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1) else 0)
            (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hterm_nn W hWm.1; exact le_rfl) hK₁_ne)
          exact Finset.single_le_sum (f := fun r =>
            if W ∈ S2b_Kr K₁ r then (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1) else 0)
            (fun _ _ => by split_ifs; exact hterm_nn W hWm.1; exact le_rfl) hr_mem
        simpa [hW_in] using hsingle
      calc
        ∑ W ∈ S2b, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
            ≤ ∑ W ∈ S2b, ∑ K₁ ∈ 𝒦_ne, ∑ r ∈ Finset.Icc 2 R_max,
                if W ∈ S2b_Kr K₁ r then
                  (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
                else 0 := Finset.sum_le_sum hpt_cov
        _ = ∑ K₁ ∈ 𝒦_ne, ∑ r ∈ Finset.Icc 2 R_max,
              ∑ W ∈ S2b_Kr K₁ r, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun K₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.sum_filter]
              congr 1; ext W; simp only [S2b_Kr, Finset.mem_filter]; tauto
    -- Bound each `(K₁, r)` block by `48 * a * M_end`:
    have hKr_bd : ∀ K₁ ∈ 𝒦_ne, ∀ r ∈ Finset.Icc 2 R_max,
        ∑ W ∈ S2b_Kr K₁ r, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
          ≤ 48 * (a : ℝ) * M_end := by
      intro K₁ hK₁_ne r hr
      have hK₁_𝒦 : K₁ ∈ 𝒦 := (Finset.mem_filter.mp hK₁_ne).1
      have hK₁_cap : K₁.card ≤ a := by
        rcases Finset.mem_union.mp hK₁_𝒦 with h1 | h2
        · exact hcap₁ K₁ h1
        · exact hcap₂ K₁ h2
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrR : r ≤ R_max := (Finset.mem_Icc.mp hr).2
      have hra : r ≤ a := by omega
      -- Restrict `PF₁` and `PF₂` to `U₁ := univ \ K₁`:
      set U₁ : Finset (Fin n) := Finset.univ \ K₁
      have hU₁_card : U₁.card = n - K₁.card := by
        dsimp only [U₁]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ K₁), Finset.card_univ, Fintype.card_fin]
      have hU₁_ge : n - a ≤ U₁.card := by omega
      have hU₁_pos : (0 : ℝ) < (U₁.card : ℝ) := Nat.cast_pos.mpr (by omega)
      -- Helper: given a pairwise-disjoint `a`-capped family `PF`, restrict to `U₁ = univ \ K₁` and bound the GF sum:
      have hgf_restrict : ∀ (PF : Finset (Finset (Fin n))),
          (PF : Set (Finset (Fin n))).PairwiseDisjoint id → (∀ C ∈ PF, C.card ≤ a) →
          ∑ W' ∈ (U₁.powersetCard r).filter (fun W' => ∀ C ∈ PF.erase K₁, (W' ∩ C).card ≤ m₀),
              ∏ C ∈ PF, Real.exp (2 * q' * ((W' ∩ C).card.choose 2 : ℝ))
            ≤ 48 * (a : ℝ) * (n : ℝ) ^ r := by
        intro PF hdisjPF hcapPF
        let PF_res := (PF.filter (fun C => (C \ K₁).Nonempty)).image (fun C => C \ K₁)
        have hres_sub : ∀ C' ∈ PF_res, C' ⊆ U₁ := by
          intro C' hC'
          rcases Finset.mem_image.mp hC' with ⟨C, _, rfl⟩
          exact Finset.sdiff_subset_sdiff (Finset.subset_univ C) le_rfl
        have hres_disj : (PF_res : Set (Finset (Fin n))).PairwiseDisjoint id := by
          intro A hA B hB hne
          rcases Finset.mem_image.mp hA with ⟨C₁, hC₁, rfl⟩
          rcases Finset.mem_image.mp hB with ⟨C₂, hC₂, rfl⟩
          have hneC : C₁ ≠ C₂ := fun h => hne (by rw [h])
          have hd := hdisjPF (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1 hneC
          exact hd.mono Finset.sdiff_subset Finset.sdiff_subset
        have hres_cap : ∀ C' ∈ PF_res, C'.card ≤ a := by
          intro C' hC'
          rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
          exact (Finset.card_le_card Finset.sdiff_subset).trans (hcapPF C (Finset.mem_filter.mp hC).1)
        have hdom_U₁ : ∀ t : ℕ, 2 ≤ t → t ≤ m₀ →
            (((a : ℝ) ^ 2 / (U₁.card : ℝ)) * Real.exp (q' * ((t - 1 : ℕ) : ℝ))) ^ t
              ≤ 4 * (a : ℝ) ^ 4 / (U₁.card : ℝ) ^ 2 := fun t ht2 htm => by
          have hratio_sq : (((n - a : ℕ) : ℝ) / (U₁.card : ℝ)) ^ t ≤ (((n - a : ℕ) : ℝ) / (U₁.card : ℝ)) ^ 2 :=
            pow_le_pow_of_le_one (by positivity) ((div_le_one hU₁_pos).mpr (by exact_mod_cast hU₁_ge)) ht2
          have hrew : ((a : ℝ) ^ 2 / (U₁.card : ℝ)) * Real.exp (q' * ((t - 1 : ℕ) : ℝ))
              = (((n - a : ℕ) : ℝ) / (U₁.card : ℝ))
                  * (((a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ)) * Real.exp (q' * ((t - 1 : ℕ) : ℝ))) := by
            field_simp [hU₁_pos.ne', hna_pos.ne']
          rw [hrew, mul_pow]
          calc _ ≤ (((n - a : ℕ) : ℝ) / (U₁.card : ℝ)) ^ 2 * (4 * (a : ℝ) ^ 4 / ((n - a : ℕ) : ℝ) ^ 2) :=
                mul_le_mul hratio_sq (hdom t ht2 htm) (by positivity) (by positivity)
            _ = 4 * (a : ℝ) ^ 4 / (U₁.card : ℝ) ^ 2 := by rw [div_pow]; field_simp [hU₁_pos.ne', hna_pos.ne']
        have hgf := single_partition_gf_bound (n := n) (a := a) (b := r) (m₀ := m₀)
          U₁ PF_res hres_sub hres_disj hres_cap (by omega) hra
          (by have h1 : a ^ 2 ≤ a ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
              have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by omega) a
              omega) hq'_nn hdom_U₁
        have hsub_f :
            (U₁.powersetCard r).filter (fun W' => ∀ C ∈ PF.erase K₁, (W' ∩ C).card ≤ m₀)
              ⊆ (U₁.powersetCard r).filter (fun W' => ∀ C' ∈ PF_res, (W' ∩ C').card ≤ m₀) := by
          intro W' hW'
          have hm := Finset.mem_filter.mp hW'
          refine Finset.mem_filter.mpr ⟨hm.1, fun C' hC' => ?_⟩
          rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
          have hCf := Finset.mem_filter.mp hC
          have hne : C ≠ K₁ := fun h => by subst h; simp at hCf
          exact (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)).trans
            (hm.2 C (Finset.mem_erase.mpr ⟨hne, hCf.1⟩))
        have hprod_eq : ∀ W' ∈ (U₁.powersetCard r).filter (fun W' => ∀ C ∈ PF.erase K₁, (W' ∩ C).card ≤ m₀),
            ∏ C ∈ PF, Real.exp (2 * q' * ((W' ∩ C).card.choose 2 : ℝ))
              = ∏ C' ∈ PF_res, Real.exp (2 * q' * ((W' ∩ C').card.choose 2 : ℝ)) := by
          intro W' hW'
          have hW'sub : W' ⊆ U₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW').1).1
          have hinj_res : Set.InjOn (fun C => C \ K₁) ((PF.filter (fun C => (C \ K₁).Nonempty) : Finset _) : Set _) := by
            intro C₁ hC₁ C₂ hC₂ heq
            by_contra hne
            rcases (Finset.mem_filter.mp hC₁).2 with ⟨v, hv⟩
            have hv2 : v ∈ C₂ \ K₁ := by dsimp only at heq; rw [← heq]; exact hv
            have hd := hdisjPF (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1 hne
            exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv2).1
          rw [Finset.prod_image hinj_res]
          rw [← Finset.prod_filter_mul_prod_filter_not PF (fun C => (C \ K₁).Nonempty)]
          have hzero : ∏ C ∈ PF.filter (fun C => ¬ (C \ K₁).Nonempty),
              Real.exp (2 * q' * ((W' ∩ C).card.choose 2 : ℝ)) = 1 := by
            refine Finset.prod_eq_one fun C hC => ?_
            have hemp : C \ K₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hC).2
            have hinter_emp : W' ∩ C = ∅ := by
              ext v; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
              intro hvW' hvC
              have hvnotK : v ∉ K₁ := (Finset.mem_sdiff.mp (hW'sub hvW')).2
              have : v ∈ C \ K₁ := Finset.mem_sdiff.mpr ⟨hvC, hvnotK⟩
              rw [hemp] at this; exact Finset.notMem_empty v this
            simp [hinter_emp]
          rw [hzero, mul_one]
          refine Finset.prod_congr rfl fun C _ => ?_
          have heq_inter : W' ∩ C = W' ∩ (C \ K₁) := by
            ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]
            exact ⟨fun ⟨hvW', hvC⟩ => ⟨hvW', hvC, (Finset.mem_sdiff.mp (hW'sub hvW')).2⟩,
              fun ⟨hvW', hvC, _⟩ => ⟨hvW', hvC⟩⟩
          rw [heq_inter]
        have hexp_a4 : Real.exp (4 * (a : ℝ) ^ 4 / (U₁.card : ℝ)) ≤ 8 := by
          have hle2 : 4 * (a : ℝ) ^ 4 / (U₁.card : ℝ) ≤ 2 := by
            rw [div_le_iff₀ hU₁_pos]
            have hna2 : n ≤ 2 * (n - a) := by omega
            have : 4 * a ^ 4 ≤ 2 * U₁.card := by omega
            exact_mod_cast this
          have he272 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
          have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
          have hle8 : Real.exp 2 ≤ 8 := by
            rw [hsq]
            have : (Real.exp 1) ^ 2 ≤ 2.72 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he272 2
            linarith
          exact (Real.exp_le_exp.mpr hle2).trans hle8
        have hch_le : (U₁.card.choose r : ℝ) ≤ (n : ℝ) ^ r := by
          have h1 : U₁.card.choose r ≤ n.choose r := Nat.choose_le_choose r (by omega)
          have h2 : n.choose r ≤ n ^ r := v3_choose_le_pow n r
          exact_mod_cast h1.trans h2
        have hr1_le : ((r : ℝ) + 1) ≤ (a : ℝ) := by exact_mod_cast (show r + 1 ≤ a by omega)
        calc
          ∑ W' ∈ (U₁.powersetCard r).filter (fun W' => ∀ C ∈ PF.erase K₁, (W' ∩ C).card ≤ m₀),
              ∏ C ∈ PF, Real.exp (2 * q' * ((W' ∩ C).card.choose 2 : ℝ))
              = ∑ W' ∈ (U₁.powersetCard r).filter (fun W' => ∀ C ∈ PF.erase K₁, (W' ∩ C).card ≤ m₀),
                  ∏ C' ∈ PF_res, Real.exp (2 * q' * ((W' ∩ C').card.choose 2 : ℝ)) :=
                Finset.sum_congr rfl hprod_eq
          _ ≤ ∑ W' ∈ (U₁.powersetCard r).filter (fun W' => ∀ C' ∈ PF_res, (W' ∩ C').card ≤ m₀),
                ∏ C' ∈ PF_res, Real.exp (2 * q' * ((W' ∩ C').card.choose 2 : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_f fun _ _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
          _ ≤ 6 * ((r : ℝ) + 1) * Real.exp (4 * (a : ℝ) ^ 4 / (U₁.card : ℝ)) * (U₁.card.choose r : ℝ) := hgf
          _ ≤ 6 * (a : ℝ) * 8 * (n : ℝ) ^ r := by
              have h1 : 6 * ((r : ℝ) + 1) * Real.exp (4 * (a : ℝ) ^ 4 / (U₁.card : ℝ)) ≤ 6 * (a : ℝ) * 8 :=
                mul_le_mul (by linarith) hexp_a4 (Real.exp_pos _).le (by positivity)
              exact mul_le_mul h1 hch_le (Nat.cast_nonneg _) (by positivity)
          _ = 48 * (a : ℝ) * (n : ℝ) ^ r := by ring
      -- Map `W ∈ S2b_Kr K₁ r` injectively to `(W ∩ K₁, W \ K₁) ∈ K₁.powersetCard (a - r) × T₁`:
      let T₀ := K₁.powersetCard (a - r)
      let T₁ := (U₁.powersetCard r).filter (fun W' => ∀ K ∈ 𝒦.erase K₁, (W' ∩ K).card ≤ m₀)
      let φ : Finset (Fin n) → Finset (Fin n) × Finset (Fin n) := fun W => (W ∩ K₁, W \ K₁)
      have hφ_inj : Set.InjOn φ (S2b_Kr K₁ r : Set _) := fun W₁ _ W₂ _ heq => by
        have h1 : W₁ ∩ K₁ = W₂ ∩ K₁ := congrArg Prod.fst heq
        have h2 : W₁ \ K₁ = W₂ \ K₁ := congrArg Prod.snd heq
        rw [← v3_inter_union_sdiff W₁ K₁, ← v3_inter_union_sdiff W₂ K₁, h1, h2]
      have hφ_maps : (S2b_Kr K₁ r).image φ ⊆ T₀ ×ˢ T₁ := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨W, hW, rfl⟩
        have hWf := Finset.mem_filter.mp hW
        have hWm := Finset.mem_filter.mp hWf.1
        have hWa : W.card = a := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hWm.1).1).2
        have hd : Disjoint (W ∩ K₁) (W \ K₁) := Finset.disjoint_left.mpr fun v h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have htot : (W ∩ K₁).card + (W \ K₁).card = a := by
          rw [← Finset.card_union_of_disjoint hd, v3_inter_union_sdiff, hWa]
        have hWK₁_card : (W ∩ K₁).card = a - r := by omega
        refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hWK₁_card⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ W) le_rfl, hWf.2.2⟩,
            fun K hK => ?_⟩⟩
        have hne : K ≠ K₁ := (Finset.mem_erase.mp hK).1
        have hK𝒦 : K ∈ 𝒦 := (Finset.mem_erase.mp hK).2
        by_contra hgt; push Not at hgt
        have hK_big : K ∈ bigCliques W := Finset.mem_filter.mpr ⟨hK𝒦,
          lt_of_lt_of_le hgt (Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset))⟩
        rcases Finset.card_eq_one.mp hWm.2.1 with ⟨K', hK'_eq⟩
        have h1 : K₁ = K' := Finset.mem_singleton.mp (hK'_eq ▸ hWf.2.1)
        have h2 : K = K' := Finset.mem_singleton.mp (hK'_eq ▸ hK_big)
        exact hne (h2.trans h1.symm)
      have hch_diff_r : (a.choose 2 : ℝ) - ((a - r).choose 2 : ℝ) - 4 * (r : ℝ)
          = (r : ℝ) * (a : ℝ) - (r : ℝ) * ((r : ℝ) + 1) / 2 - 4 * (r : ℝ) := by
        have h1 : 2 * (a.choose 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
          have hnat := Nat.two_mul_choose_two a
          have hcast : (2 * a.choose 2 : ℝ) = (a : ℝ) * ((a - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at hcast; linarith
        have h2 : 2 * ((a - r).choose 2 : ℝ) = ((a : ℝ) - (r : ℝ)) * ((a : ℝ) - (r : ℝ) - 1) := by
          have har1 : 1 ≤ a - r := by omega
          have hnat := Nat.two_mul_choose_two (a - r)
          have hcast : (2 * (a - r).choose 2 : ℝ) = ((a - r : ℕ) : ℝ) * (((a - r) - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub har1, Nat.cast_sub hra, Nat.cast_one] at hcast; linarith
        linarith
      -- Pointwise bound on each `W ∈ S2b_Kr K₁ r`:
      set E_r : ℝ := Real.exp (-q' * ((r : ℝ) * (a : ℝ) - (r : ℝ) * ((r : ℝ) + 1) / 2 - 4 * (r : ℝ)))
      have hpt_Kr : ∀ W ∈ S2b_Kr K₁ r,
          (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
            ≤ E_r * ((1 / 2) * (∏ C ∈ PF₁, Real.exp (2 * q' * (((W \ K₁) ∩ C).card.choose 2 : ℝ)))
                   + (1 / 2) * (∏ D ∈ PF₂, Real.exp (2 * q' * (((W \ K₁) ∩ D).card.choose 2 : ℝ)))) := by
        intro W hW
        have hWf := Finset.mem_filter.mp hW
        have hWm := Finset.mem_filter.mp hWf.1
        have hWa : W.card = a := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hWm.1).1).2
        have hd : Disjoint (W ∩ K₁) (W \ K₁) := Finset.disjoint_left.mpr fun v h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have htot : (W ∩ K₁).card + (W \ K₁).card = a := by
          rw [← Finset.card_union_of_disjoint hd, v3_inter_union_sdiff, hWa]
        have hWK₁ : (W ∩ K₁).card = a - r := by omega
        have hsplit := card_inter_F0_split_clique PF₁ PF₂ hdisj₁ hdisj₂ hinter hK₁_𝒦 W
        rw [hWK₁, hWf.2.2] at hsplit
        have hF_rem : (indepEdges (W \ K₁) ∩ F₀).card
            ≤ (∑ C ∈ PF₁, ((W \ K₁) ∩ C).card.choose 2) + (∑ D ∈ PF₂, ((W \ K₁) ∩ D).card.choose 2) := by
          have hF_eq : F₀ = familyEdges PF₁ ∪ familyEdges PF₂ := by
            dsimp only [F₀, 𝒦, familyEdges]; exact Finset.union_biUnion
          have hsub : indepEdges (W \ K₁) ∩ F₀
              ⊆ (indepEdges (W \ K₁) ∩ familyEdges PF₁) ∪ (indepEdges (W \ K₁) ∩ familyEdges PF₂) := by
            rw [hF_eq, Finset.inter_union_distrib_left]
          exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add (card_inter_familyEdges_le_sum_choose PF₁ (W \ K₁))
              (card_inter_familyEdges_le_sum_choose PF₂ (W \ K₁))))
        rw [hpow_exp, hzpow_exp]
        have hstep1 : Real.exp (-q' * (a.choose 2 : ℝ)) * (Real.exp (q' * ((indepEdges W ∩ F₀).card : ℝ)) - 1)
            ≤ Real.exp (-q' * (a.choose 2 : ℝ)) * Real.exp (q' * ((indepEdges W ∩ F₀).card : ℝ)) := by
          nlinarith [Real.exp_pos (-q' * (a.choose 2 : ℝ))]
        refine hstep1.trans ?_
        rw [← Real.exp_add]
        have hexp_le : -q' * (a.choose 2 : ℝ) + q' * ((indepEdges W ∩ F₀).card : ℝ)
            ≤ -q' * ((r : ℝ) * (a : ℝ) - (r : ℝ) * ((r : ℝ) + 1) / 2 - 4 * (r : ℝ))
              + ((∑ C ∈ PF₁, q' * (((W \ K₁) ∩ C).card.choose 2 : ℝ))
                 + (∑ D ∈ PF₂, q' * (((W \ K₁) ∩ D).card.choose 2 : ℝ))) := by
          have hcast1 : ((indepEdges W ∩ F₀).card : ℝ)
              ≤ ((a - r).choose 2 : ℝ) + 4 * (r : ℝ) + ((indepEdges (W \ K₁) ∩ F₀).card : ℝ) := by
            exact_mod_cast hsplit
          have hcast2 : ((indepEdges (W \ K₁) ∩ F₀).card : ℝ)
              ≤ (∑ C ∈ PF₁, (((W \ K₁) ∩ C).card.choose 2 : ℝ)) + (∑ D ∈ PF₂, (((W \ K₁) ∩ D).card.choose 2 : ℝ)) := by
            exact_mod_cast hF_rem
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          nlinarith
        refine (Real.exp_le_exp.mpr hexp_le).trans ?_
        rw [Real.exp_add]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hhalf := exp_add_le_half (∑ C ∈ PF₁, q' * (((W \ K₁) ∩ C).card.choose 2 : ℝ))
          (∑ D ∈ PF₂, q' * (((W \ K₁) ∩ D).card.choose 2 : ℝ))
        have he1 : Real.exp (2 * ∑ C ∈ PF₁, q' * (((W \ K₁) ∩ C).card.choose 2 : ℝ))
            = ∏ C ∈ PF₁, Real.exp (2 * q' * (((W \ K₁) ∩ C).card.choose 2 : ℝ)) := by
          rw [Finset.mul_sum, Real.exp_sum]; refine Finset.prod_congr rfl fun C _ => by ring_nf
        have he2 : Real.exp (2 * ∑ D ∈ PF₂, q' * (((W \ K₁) ∩ D).card.choose 2 : ℝ))
            = ∏ D ∈ PF₂, Real.exp (2 * q' * (((W \ K₁) ∩ D).card.choose 2 : ℝ)) := by
          rw [Finset.mul_sum, Real.exp_sum]; refine Finset.prod_congr rfl fun D _ => by ring_nf
        rwa [he1, he2] at hhalf
      -- Sum over `S2b_Kr K₁ r`, inject into `T₀ ×ˢ T₁`, apply `hgf_restrict`, and apply `quad_le_max_endpoints`:
      have hT₀_card : (T₀.card : ℝ) ≤ (a : ℝ) ^ r := by
        have h1 : T₀.card = K₁.card.choose (a - r) := Finset.card_powersetCard _ _
        have h2 : K₁.card.choose (a - r) ≤ a.choose (a - r) := Nat.choose_le_choose _ hK₁_cap
        have h3 : a.choose (a - r) = a.choose r := Nat.choose_symm hra
        have h4 : a.choose r ≤ a ^ r := v3_choose_le_pow a r
        exact_mod_cast (h1 ▸ (h2.trans (h3 ▸ h4)))
      have hT₁_sub1 : T₁ ⊆ (U₁.powersetCard r).filter (fun W' => ∀ C ∈ PF₁.erase K₁, (W' ∩ C).card ≤ m₀) := by
        intro W' hW'
        have hm := Finset.mem_filter.mp hW'
        exact Finset.mem_filter.mpr ⟨hm.1, fun C hC =>
          hm.2 C (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hC).1, Finset.mem_union_left _ (Finset.mem_erase.mp hC).2⟩)⟩
      have hT₁_sub2 : T₁ ⊆ (U₁.powersetCard r).filter (fun W' => ∀ D ∈ PF₂.erase K₁, (W' ∩ D).card ≤ m₀) := by
        intro W' hW'
        have hm := Finset.mem_filter.mp hW'
        exact Finset.mem_filter.mpr ⟨hm.1, fun D hD =>
          hm.2 D (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hD).1, Finset.mem_union_right _ (Finset.mem_erase.mp hD).2⟩)⟩
      have hsum_T₁ :
          ∑ W' ∈ T₁, ((1 / 2) * (∏ C ∈ PF₁, Real.exp (2 * q' * ((W' ∩ C).card.choose 2 : ℝ)))
                     + (1 / 2) * (∏ D ∈ PF₂, Real.exp (2 * q' * ((W' ∩ D).card.choose 2 : ℝ))))
            ≤ 48 * (a : ℝ) * (n : ℝ) ^ r := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hb1 := (Finset.sum_le_sum_of_subset_of_nonneg hT₁_sub1 fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le).trans (hgf_restrict PF₁ hdisj₁ hcap₁)
        have hb2 := (Finset.sum_le_sum_of_subset_of_nonneg hT₁_sub2 fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le).trans (hgf_restrict PF₂ hdisj₂ hcap₂)
        linarith
      have hprod_bound : (a : ℝ) ^ r * (n : ℝ) ^ r * E_r ≤ M_end := by
        have han_pos : 0 < (a : ℝ) * (n : ℝ) := mul_pos ha_pos hn_pos
        have hrew_an : (a : ℝ) ^ r * (n : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log ((a : ℝ) * (n : ℝ))) := by
          rw [← mul_pow, Real.exp_natCast_mul, Real.exp_log han_pos]
        rw [hrew_an, ← Real.exp_add]
        have hquad := quad_le_max_endpoints (A := q' / 2) (B := Real.log ((a : ℝ) * (n : ℝ)) - q' * ((a : ℝ) - 9 / 2))
          (x₁ := 2) (x₂ := (R_max : ℝ)) (x := (r : ℝ)) (by linarith) (by exact_mod_cast hr2) (by exact_mod_cast hrR)
        have h_lhs : (r : ℝ) * Real.log ((a : ℝ) * (n : ℝ))
              + -q' * ((r : ℝ) * (a : ℝ) - (r : ℝ) * ((r : ℝ) + 1) / 2 - 4 * (r : ℝ))
            = (q' / 2) * (r : ℝ) ^ 2 + (Real.log ((a : ℝ) * (n : ℝ)) - q' * ((a : ℝ) - 9 / 2)) * (r : ℝ) := by ring
        have h_e1 : (q' / 2) * (2 : ℝ) ^ 2 + (Real.log ((a : ℝ) * (n : ℝ)) - q' * ((a : ℝ) - 9 / 2)) * 2
            = 2 * Real.log ((a : ℝ) * (n : ℝ)) - q' * (2 * (a : ℝ) - 11) := by ring
        have h_e2 : (q' / 2) * (R_max : ℝ) ^ 2 + (Real.log ((a : ℝ) * (n : ℝ)) - q' * ((a : ℝ) - 9 / 2)) * (R_max : ℝ)
            = (R_max : ℝ) * Real.log ((a : ℝ) * (n : ℝ))
              - q' * ((R_max : ℝ) * (a : ℝ) - (R_max : ℝ) * ((R_max : ℝ) + 1) / 2 - 4 * (R_max : ℝ)) := by ring
        rw [h_lhs]
        rcases le_max_iff.mp hquad with h1 | h2
        · rw [h_e1] at h1
          exact (Real.exp_le_exp.mpr h1).trans (le_max_left _ _)
        · rw [h_e2] at h2
          exact (Real.exp_le_exp.mpr h2).trans (le_max_right _ _)
      calc
        ∑ W ∈ S2b_Kr K₁ r, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
            ≤ ∑ W ∈ S2b_Kr K₁ r, E_r * ((1 / 2) * (∏ C ∈ PF₁, Real.exp (2 * q' * (((W \ K₁) ∩ C).card.choose 2 : ℝ)))
                     + (1 / 2) * (∏ D ∈ PF₂, Real.exp (2 * q' * (((W \ K₁) ∩ D).card.choose 2 : ℝ)))) :=
              Finset.sum_le_sum hpt_Kr
        _ = ∑ p ∈ (S2b_Kr K₁ r).image φ, E_r * ((1 / 2) * (∏ C ∈ PF₁, Real.exp (2 * q' * ((p.2 ∩ C).card.choose 2 : ℝ)))
                     + (1 / 2) * (∏ D ∈ PF₂, Real.exp (2 * q' * ((p.2 ∩ D).card.choose 2 : ℝ)))) := by
              rw [Finset.sum_image hφ_inj]
        _ ≤ ∑ p ∈ T₀ ×ˢ T₁, E_r * ((1 / 2) * (∏ C ∈ PF₁, Real.exp (2 * q' * ((p.2 ∩ C).card.choose 2 : ℝ)))
                     + (1 / 2) * (∏ D ∈ PF₂, Real.exp (2 * q' * ((p.2 ∩ D).card.choose 2 : ℝ)))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hφ_maps fun _ _ _ =>
                mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
                  (mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)))
        _ = (T₀.card : ℝ) * E_r * ∑ W' ∈ T₁, ((1 / 2) * (∏ C ∈ PF₁, Real.exp (2 * q' * ((W' ∩ C).card.choose 2 : ℝ)))
                     + (1 / 2) * (∏ D ∈ PF₂, Real.exp (2 * q' * ((W' ∩ D).card.choose 2 : ℝ)))) := by
              rw [Finset.sum_product]
              dsimp only
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
        _ ≤ ((a : ℝ) ^ r * E_r) * (48 * (a : ℝ) * (n : ℝ) ^ r) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_right hT₀_card (Real.exp_pos _).le) hsum_T₁
                (Finset.sum_nonneg fun _ _ => add_nonneg
                  (mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
                  (mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)))
                (by positivity)
        _ = 48 * (a : ℝ) * ((a : ℝ) ^ r * (n : ℝ) ^ r * E_r) := by ring
        _ ≤ 48 * (a : ℝ) * M_end := mul_le_mul_of_nonneg_left hprod_bound (by positivity)
    calc
      ∑ W ∈ S2b, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
          ≤ ∑ K₁ ∈ 𝒦_ne, ∑ _r ∈ Finset.Icc 2 R_max, (48 * (a : ℝ) * M_end) :=
            hS2b_cov.trans (Finset.sum_le_sum fun K₁ hK₁ => Finset.sum_le_sum fun r hr => hKr_bd K₁ hK₁ r hr)
      _ = (𝒦_ne.card : ℝ) * ((Finset.Icc 2 R_max).card : ℝ) * (48 * (a : ℝ) * M_end) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * (n : ℝ)) * (a : ℝ) * (48 * (a : ℝ) * M_end) := by
            have h1 : (𝒦_ne.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h𝒦_ne_card
            have h2 : ((Finset.Icc 2 R_max).card : ℝ) ≤ (a : ℝ) := by
              have : (Finset.Icc 2 R_max).card ≤ a := by rw [Nat.card_Icc]; omega
              exact_mod_cast this
            exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 96 * (a : ℝ) ^ 2 * (n : ℝ) * M_end := by ring
  -- === CASE 3: `S3` (`∃ K₁ ≠ K₂ ∈ 𝒦` hitting `> m₀`) ===
  have hCase3 :
      ∑ W ∈ S3, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
        ≤ 4 * ((a : ℝ) + 1) * (n : ℝ) ^ 2 * (4 : ℝ) ^ a * (n : ℝ) ^ (a - 2 * m₀ + 2)
            * Real.exp (-q' * ((((m₀ - 5) * (m₀ - 1) : ℕ) : ℝ))) := by
    have hpt3 : ∀ W ∈ S3,
        (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
          ≤ Real.exp (-q' * ((((m₀ - 5) * (m₀ - 1) : ℕ) : ℝ))) := by
      intro W hW
      have hWm := Finset.mem_filter.mp hW
      have hWa : W.card = a := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hWm.1).1).2
      rcases Finset.one_lt_card.mp (by omega : 1 < (bigCliques W).card) with ⟨K₁, hK₁, K₂, hK₂, hne⟩
      have hbd := card_sdiff_F0_two_cliques PF₁ PF₂ hdisj₁ hdisj₂ hinter
        (Finset.mem_filter.mp hK₁).1 (Finset.mem_filter.mp hK₂).1 hne W
      rw [card_indepEdges, hWa] at hbd
      have h1 : m₀ - 5 ≤ (W ∩ K₁).card - 6 := by have := (Finset.mem_filter.mp hK₁).2; omega
      have h2 : m₀ - 1 ≤ (W ∩ K₂).card - 2 := by have := (Finset.mem_filter.mp hK₂).2; omega
      have h3 : (m₀ - 5) * (m₀ - 1) ≤ a.choose 2 - (indepEdges W ∩ F₀).card :=
        (Nat.mul_le_mul h1 h2).trans hbd
      have hle_ch : (indepEdges W ∩ F₀).card ≤ a.choose 2 := by
        calc (indepEdges W ∩ F₀).card ≤ (indepEdges W).card := Finset.card_le_card Finset.inter_subset_left
          _ = a.choose 2 := by rw [card_indepEdges, hWa]
      have hcast : (((m₀ - 5) * (m₀ - 1) : ℕ) : ℝ) ≤ (a.choose 2 : ℝ) - ((indepEdges W ∩ F₀).card : ℝ) := by
        rw [← Nat.cast_sub hle_ch]; exact_mod_cast h3
      rw [hpow_exp, hzpow_exp]
      have hstep : Real.exp (-q' * (a.choose 2 : ℝ)) * (Real.exp (q' * ((indepEdges W ∩ F₀).card : ℝ)) - 1)
          ≤ Real.exp (-q' * (a.choose 2 : ℝ)) * Real.exp (q' * ((indepEdges W ∩ F₀).card : ℝ)) := by
        nlinarith [Real.exp_pos (-q' * (a.choose 2 : ℝ))]
      refine hstep.trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    -- Count `|S3| ≤ 4 (a + 1) n^2 * 4^a * n^{a - 2 m₀ + 2}`:
    let 𝒦_ne := 𝒦.filter (fun K => K.Nonempty)
    have h𝒦_ne_card : 𝒦_ne.card ≤ 2 * n := by
      have hsub_u : 𝒦_ne ⊆ PF₁.filter Finset.Nonempty ∪ PF₂.filter Finset.Nonempty := by
        intro K hK; have hm := Finset.mem_filter.mp hK
        rcases Finset.mem_union.mp hm.1 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hm.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hm.2⟩)
      have hb1 : (PF₁.filter Finset.Nonempty).card ≤ n := by
        calc (PF₁.filter Finset.Nonempty).card = ∑ _K ∈ PF₁.filter Finset.Nonempty, 1 := by simp
          _ ≤ ∑ K ∈ PF₁.filter Finset.Nonempty, K.card :=
              Finset.sum_le_sum fun K hK => Finset.card_pos.mpr (Finset.mem_filter.mp hK).2
          _ ≤ ∑ K ∈ PF₁, K.card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = (PF₁.biUnion id).card := (Finset.card_biUnion hdisj₁).symm
          _ ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
      have hb2 : (PF₂.filter Finset.Nonempty).card ≤ n := by
        calc (PF₂.filter Finset.Nonempty).card = ∑ _K ∈ PF₂.filter Finset.Nonempty, 1 := by simp
          _ ≤ ∑ K ∈ PF₂.filter Finset.Nonempty, K.card :=
              Finset.sum_le_sum fun K hK => Finset.card_pos.mpr (Finset.mem_filter.mp hK).2
          _ ≤ ∑ K ∈ PF₂, K.card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = (PF₂.biUnion id).card := (Finset.card_biUnion hdisj₂).symm
          _ ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
      exact (Finset.card_le_card hsub_u).trans ((Finset.card_union_le _ _).trans (by omega))
    let Out := (Finset.range (a - 2 * m₀ + 3)).biUnion (fun s => (Finset.univ : Finset (Fin n)).powersetCard s)
    have hOut_card : Out.card ≤ (a + 1) * n ^ (a - 2 * m₀ + 2) := by
      calc Out.card
          ≤ ∑ s ∈ Finset.range (a - 2 * m₀ + 3), ((Finset.univ : Finset (Fin n)).powersetCard s).card :=
            Finset.card_biUnion_le
        _ = ∑ s ∈ Finset.range (a - 2 * m₀ + 3), n.choose s := by
            refine Finset.sum_congr rfl fun s _ => by simp
        _ ≤ ∑ _s ∈ Finset.range (a - 2 * m₀ + 3), n ^ (a - 2 * m₀ + 2) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hsl : s ≤ a - 2 * m₀ + 2 := by have := Finset.mem_range.mp hs; omega
            have h1 : n.choose s ≤ n ^ s := v3_choose_le_pow n s
            exact h1.trans (Nat.pow_le_pow_right (by omega : 1 ≤ n) hsl)
        _ = (a - 2 * m₀ + 3) * n ^ (a - 2 * m₀ + 2) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ (a + 1) * n ^ (a - 2 * m₀ + 2) := Nat.mul_le_mul_right _ (by omega)
    have hS3_cov : S3 ⊆ (𝒦_ne ×ˢ 𝒦_ne).biUnion (fun p =>
        ((p.1 ∪ p.2).powerset ×ˢ Out).image (fun q => q.1 ∪ q.2)) := by
      intro W hW
      have hWm := Finset.mem_filter.mp hW
      have hWa : W.card = a := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hWm.1).1).2
      rcases Finset.one_lt_card.mp (by omega : 1 < (bigCliques W).card) with ⟨K₁, hK₁, K₂, hK₂, hne⟩
      have hK₁_𝒦 : K₁ ∈ 𝒦 := (Finset.mem_filter.mp hK₁).1
      have hK₂_𝒦 : K₂ ∈ 𝒦 := (Finset.mem_filter.mp hK₂).1
      have hK₁_ne : K₁ ∈ 𝒦_ne := Finset.mem_filter.mpr ⟨hK₁_𝒦,
        Finset.card_pos.mp (lt_of_lt_of_le (show 0 < (W ∩ K₁).card by have := (Finset.mem_filter.mp hK₁).2; omega)
          (Finset.card_le_card Finset.inter_subset_right))⟩
      have hK₂_ne : K₂ ∈ 𝒦_ne := Finset.mem_filter.mpr ⟨hK₂_𝒦,
        Finset.card_pos.mp (lt_of_lt_of_le (show 0 < (W ∩ K₂).card by have := (Finset.mem_filter.mp hK₂).2; omega)
          (Finset.card_le_card Finset.inter_subset_right))⟩
      have hK₁K₂ : (K₁ ∩ K₂).card ≤ 2 := by
        rcases Finset.mem_union.mp hK₁_𝒦 with h1 | h2 <;> rcases Finset.mem_union.mp hK₂_𝒦 with h1' | h2'
        · have hd : Disjoint K₁ K₂ := hdisj₁ h1 h1' hne
          rw [Finset.disjoint_iff_inter_eq_empty.mp hd]; simp
        · exact hinter K₁ h1 K₂ h2' hne
        · rw [Finset.inter_comm]; exact hinter K₂ h1' K₁ h2 hne.symm
        · have hd : Disjoint K₁ K₂ := hdisj₂ h2 h2' hne
          rw [Finset.disjoint_iff_inter_eq_empty.mp hd]; simp
      have hin_ge : 2 * m₀ ≤ (W ∩ (K₁ ∪ K₂)).card := by
        have hu : W ∩ (K₁ ∪ K₂) = (W ∩ K₁) ∪ (W ∩ K₂) := Finset.inter_union_distrib_left W K₁ K₂
        have hi : (W ∩ K₁) ∩ (W ∩ K₂) = W ∩ (K₁ ∩ K₂) := by
          ext v; simp only [Finset.mem_inter]; tauto
        have hcu := Finset.card_union_add_card_inter (W ∩ K₁) (W ∩ K₂)
        rw [← hu, hi] at hcu
        have hle2 : (W ∩ (K₁ ∩ K₂)).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hK₁K₂
        have h1 := (Finset.mem_filter.mp hK₁).2
        have h2 := (Finset.mem_filter.mp hK₂).2
        omega
      have hout_le : (W \ (K₁ ∪ K₂)).card ≤ a - 2 * m₀ + 2 := by
        have hd : Disjoint (W ∩ (K₁ ∪ K₂)) (W \ (K₁ ∪ K₂)) := Finset.disjoint_left.mpr fun v h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have htot : (W ∩ (K₁ ∪ K₂)).card + (W \ (K₁ ∪ K₂)).card = a := by
          rw [← Finset.card_union_of_disjoint hd, v3_inter_union_sdiff, hWa]
        omega
      refine Finset.mem_biUnion.mpr ⟨(K₁, K₂), Finset.mem_product.mpr ⟨hK₁_ne, hK₂_ne⟩,
        Finset.mem_image.mpr ⟨(W ∩ (K₁ ∪ K₂), W \ (K₁ ∪ K₂)), Finset.mem_product.mpr ⟨
          Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_biUnion.mpr ⟨(W \ (K₁ ∪ K₂)).card, Finset.mem_range.mpr (by omega),
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩⟩, v3_inter_union_sdiff W (K₁ ∪ K₂)⟩⟩
    have hS3_card_nat : S3.card ≤ 4 * (a + 1) * n ^ 2 * 4 ^ a * n ^ (a - 2 * m₀ + 2) := by
      calc S3.card
          ≤ ∑ p ∈ 𝒦_ne ×ˢ 𝒦_ne, (((p.1 ∪ p.2).powerset ×ˢ Out).image (fun q => q.1 ∪ q.2)).card :=
            (Finset.card_le_card hS3_cov).trans Finset.card_biUnion_le
        _ ≤ ∑ p ∈ 𝒦_ne ×ˢ 𝒦_ne, 4 ^ a * Out.card := by
            refine Finset.sum_le_sum fun p hp => ?_
            refine Finset.card_image_le.trans ?_
            rw [Finset.card_product, Finset.card_powerset]
            refine Nat.mul_le_mul_right Out.card ?_
            have h1 : p.1.card ≤ a := by
              rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1 with h | h
              · exact hcap₁ _ h
              · exact hcap₂ _ h
            have h2 : p.2.card ≤ a := by
              rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1 with h | h
              · exact hcap₁ _ h
              · exact hcap₂ _ h
            have hu : (p.1 ∪ p.2).card ≤ 2 * a := (Finset.card_union_le p.1 p.2).trans (by omega)
            calc 2 ^ (p.1 ∪ p.2).card ≤ 2 ^ (2 * a) := Nat.pow_le_pow_right (by norm_num) hu
              _ = 4 ^ a := by rw [pow_mul]; norm_num
        _ = (𝒦_ne.card * 𝒦_ne.card) * (4 ^ a * Out.card) := by
            rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
        _ ≤ (2 * n * (2 * n)) * (4 ^ a * ((a + 1) * n ^ (a - 2 * m₀ + 2))) :=
            Nat.mul_le_mul (Nat.mul_le_mul h𝒦_ne_card h𝒦_ne_card) (Nat.mul_le_mul_left _ hOut_card)
        _ = 4 * (a + 1) * n ^ 2 * 4 ^ a * n ^ (a - 2 * m₀ + 2) := by ring
    have hS3_card_r : (S3.card : ℝ) ≤ 4 * ((a : ℝ) + 1) * (n : ℝ) ^ 2 * (4 : ℝ) ^ a * (n : ℝ) ^ (a - 2 * m₀ + 2) := by
      have hcast : (S3.card : ℝ) ≤ ((4 * (a + 1) * n ^ 2 * 4 ^ a * n ^ (a - 2 * m₀ + 2) : ℕ) : ℝ) := by
        exact_mod_cast hS3_card_nat
      push_cast at hcast; linarith
    calc
      ∑ W ∈ S3, (1 - p') ^ (a.choose 2) * ((1 - p') ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)
          ≤ ∑ _W ∈ S3, Real.exp (-q' * ((((m₀ - 5) * (m₀ - 1) : ℕ) : ℝ))) := Finset.sum_le_sum hpt3
      _ = (S3.card : ℝ) * Real.exp (-q' * ((((m₀ - 5) * (m₀ - 1) : ℕ) : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * ((a : ℝ) + 1) * (n : ℝ) ^ 2 * (4 : ℝ) ^ a * (n : ℝ) ^ (a - 2 * m₀ + 2)
            * Real.exp (-q' * ((((m₀ - 5) * (m₀ - 1) : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hS3_card_r (Real.exp_pos _).le
  linarith

/-! ### Part 4: Finite-Sample Planted Laplace Bounds (`139B` Eq. (18)) & Uniform Tilted Normal Tail (`139B` Eq. (19)) -/

/-- **Second-Order Marked-Janson Sum Bound:**
`∑_{B ∈ extraIndepEdgeFamily n a H₀} ((1 - p)^|B ∩ (edgePairs n \ F₀)|)²
  ≤ μ(p) * (1 - p)^{B_a} + (1 / p) * forcedPairExcess F₀ H₀ p`.
Splits `W ∈ C([n], a) \ H₀` into `e(F₀, W) = 0` (exact `(1 - p)^{2 B_a}`) and `e(F₀, W) ≥ 1`
(where `(1 - p)^{B_a - e} ≤ (1 / p) * (1 - p)^{B_a} ((1 - p)^{-e} - 1)`). -/
theorem sum_extraIndepEdgeFamily_sq_sdiff_le {n a : ℕ} (ha : 2 ≤ a)
    {F₀ : Finset (Sym2 (Fin n))} (_hF₀ : F₀ ⊆ edgePairs n)
    (H₀ : Finset (Finset (Fin n))) (_hH₀ : H₀ ⊆ Finset.univ.powersetCard a)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ B ∈ extraIndepEdgeFamily n a H₀, ((1 - p) ^ (B ∩ (edgePairs n \ F₀)).card) ^ 2
      ≤ (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) * (1 - p) ^ (a.choose 2)
        + (1 / p) * forcedPairExcess a F₀ H₀ p := by
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_le1 : 1 - p ≤ 1 := by linarith
  have hinj : Set.InjOn (indepEdges (n := n)) (((Finset.univ.powersetCard a) \ H₀ : Finset _) : Set _) :=
    (indepEdges_injOn_powersetCard ha).mono (by exact_mod_cast Finset.sdiff_subset)
  unfold extraIndepEdgeFamily forcedPairExcess
  rw [Finset.sum_image hinj]
  have hpt : ∀ W ∈ (Finset.univ.powersetCard a) \ H₀,
      ((1 - p) ^ (indepEdges W ∩ (edgePairs n \ F₀)).card) ^ 2
        ≤ ((1 - p) ^ (a.choose 2)) ^ 2
          + (1 / p) * ((1 - p) ^ (a.choose 2) * ((1 - p) ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1)) := by
    intro W hW
    have hWa : W.card = a := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hW).1).2
    have hsubE : indepEdges W ⊆ edgePairs n := indepEdges_subset_edgePairs W
    have hEq : indepEdges W ∩ (edgePairs n \ F₀) = indepEdges W \ F₀ := by
      ext e; simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hsubE h1, h3⟩⟩
    have hcard_sd : (indepEdges W \ F₀).card = a.choose 2 - (indepEdges W ∩ F₀).card := by
      have h1 := Finset.card_sdiff_add_card_inter (indepEdges W) F₀
      rw [card_indepEdges, hWa] at h1; omega
    rw [hEq, hcard_sd]
    set e := (indepEdges W ∩ F₀).card
    have he_le : e ≤ a.choose 2 := by
      calc e ≤ (indepEdges W).card := Finset.card_le_card Finset.inter_subset_left
        _ = a.choose 2 := by rw [card_indepEdges, hWa]
    by_cases he0 : e = 0
    · rw [he0, Nat.sub_zero, Nat.cast_zero, neg_zero, zpow_zero, sub_self, mul_zero, mul_zero, add_zero]
    · have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he0
      have hsq_le : ((1 - p) ^ (a.choose 2 - e)) ^ 2 ≤ (1 - p) ^ (a.choose 2 - e) := by
        have hle1 : (1 - p) ^ (a.choose 2 - e) ≤ 1 := pow_le_one₀ h1p_pos.le h1p_le1
        have hnn : 0 ≤ (1 - p) ^ (a.choose 2 - e) := pow_nonneg h1p_pos.le _
        nlinarith
      have hpow_le : (1 - p) ^ e ≤ 1 - p := by
        calc (1 - p) ^ e ≤ (1 - p) ^ 1 := pow_le_pow_of_le_one h1p_pos.le h1p_le1 he1
          _ = 1 - p := pow_one _
      have hexcess_eq : (1 - p) ^ (a.choose 2) * ((1 - p) ^ (-(e : ℤ)) - 1)
          = (1 - p) ^ (a.choose 2 - e) * (1 - (1 - p) ^ e) := by
        have hsplit : (1 - p) ^ (a.choose 2) = (1 - p) ^ (a.choose 2 - e) * (1 - p) ^ e := by
          rw [← pow_add, Nat.sub_add_cancel he_le]
        rw [hsplit, mul_sub, mul_one, zpow_neg, zpow_natCast, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero e h1p_pos.ne'), mul_one]
        ring
      have hmul_p : p * (1 - p) ^ (a.choose 2 - e) ≤ (1 - p) ^ (a.choose 2) * ((1 - p) ^ (-(e : ℤ)) - 1) := by
        rw [hexcess_eq, mul_comm p]
        exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg h1p_pos.le _)
      have hdiv_p : (1 - p) ^ (a.choose 2 - e) ≤ (1 / p) * ((1 - p) ^ (a.choose 2) * ((1 - p) ^ (-(e : ℤ)) - 1)) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hp0]
        linarith
      have hnn_sq : 0 ≤ ((1 - p) ^ (a.choose 2)) ^ 2 := sq_nonneg _
      linarith
  calc
    ∑ W ∈ (Finset.univ.powersetCard a) \ H₀, ((1 - p) ^ (indepEdges W ∩ (edgePairs n \ F₀)).card) ^ 2
        ≤ ∑ W ∈ (Finset.univ.powersetCard a) \ H₀,
            (((1 - p) ^ (a.choose 2)) ^ 2
              + (1 / p) * ((1 - p) ^ (a.choose 2) * ((1 - p) ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1))) :=
          Finset.sum_le_sum hpt
    _ = (((Finset.univ.powersetCard a) \ H₀).card : ℝ) * ((1 - p) ^ (a.choose 2)) ^ 2
          + (1 / p) * ∑ W ∈ (Finset.univ.powersetCard a) \ H₀,
              (1 - p) ^ (a.choose 2) * ((1 - p) ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) * (1 - p) ^ (a.choose 2)
          + (1 / p) * ∑ W ∈ (Finset.univ.powersetCard a) \ H₀,
              (1 - p) ^ (a.choose 2) * ((1 - p) ^ (-(indepEdges W ∩ F₀).card : ℤ) - 1) := by
          have hcard : (((Finset.univ.powersetCard a) \ H₀).card : ℝ) ≤ (n.choose a : ℝ) := by
            have h1 : ((Finset.univ.powersetCard a) \ H₀).card ≤ (Finset.univ.powersetCard a : Finset (Finset (Fin n))).card :=
              Finset.card_le_card Finset.sdiff_subset
            simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
            exact_mod_cast h1
          have h1 : (((Finset.univ.powersetCard a) \ H₀).card : ℝ) * ((1 - p) ^ (a.choose 2)) ^ 2
              ≤ (n.choose a : ℝ) * ((1 - p) ^ (a.choose 2)) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
          rw [sq] at h1
          linarith

/-- Reusable helper: exact sum of `(1 - p)^|B|` over `extraIndepEdgeFamily n a H₀`. -/
theorem sum_extraIndepEdgeFamily_pow {n a : ℕ} (ha : 2 ≤ a)
    (H₀ : Finset (Finset (Fin n))) (hH₀ : H₀ ⊆ Finset.univ.powersetCard a) (p : ℝ) :
    ∑ B ∈ extraIndepEdgeFamily n a H₀, (1 - p) ^ B.card
      = ((n.choose a : ℝ) - (H₀.card : ℝ)) * (1 - p) ^ (a.choose 2) := by
  have hinj : Set.InjOn (indepEdges (n := n)) (((Finset.univ.powersetCard a) \ H₀ : Finset _) : Set _) :=
    (indepEdges_injOn_powersetCard ha).mono (by exact_mod_cast Finset.sdiff_subset)
  unfold extraIndepEdgeFamily
  rw [Finset.sum_image hinj]
  have hconst : ∀ W ∈ (Finset.univ.powersetCard a) \ H₀, (1 - p) ^ (indepEdges W).card = (1 - p) ^ (a.choose 2) := by
    intro W hW
    rw [card_indepEdges, (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hW).1).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset hH₀, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (by
      calc H₀.card ≤ (Finset.univ.powersetCard a : Finset (Finset (Fin n))).card := Finset.card_le_card hH₀
        _ = n.choose a := by simp)]

/-- **Fixed-Card Upper Bound for `extraIndepEdgeFamily` (used in BOTH Eq. (18) upper and lower transfer):**
For any `F₀ ⊆ edgePairs n`, `H₀ ⊆ univ.powersetCard a`, `M ≤ U.card` (`U = edgePairs n \ F₀`),
`0 ≤ u`, and `pHi ∈ (0, 1]` with `M ≤ U.card * pHi` and `exp(-(U.card * pHi - M)² / (2 U.card pHi)) < 1`:
`fixedCardExp U M (markedAvoidVal (extraIndepEdgeFamily n a H₀) (1 - exp(-u)))` is bounded by
`(1 - exp(-tHi² / (2 U.card pHi)))⁻¹ * exp(-η * (C(n, a) - |H₀|) (1 - pHi)^{B_a} + (η² / 2) * jansonDelta)`. -/
theorem fixedCardExp_extraIndep_upper {n M a : ℕ} (ha : 2 ≤ a)
    {F₀ : Finset (Sym2 (Fin n))} (hF₀ : F₀ ⊆ edgePairs n)
    (H₀ : Finset (Finset (Fin n))) (hH₀ : H₀ ⊆ Finset.univ.powersetCard a)
    {u pHi : ℝ} (hu : 0 ≤ u) (hpHi0 : 0 < pHi) (hpHi1 : pHi ≤ 1)
    (hM_le : M ≤ (edgePairs n \ F₀).card) (hU_pos : 0 < (edgePairs n \ F₀).card)
    (hMpHi : (M : ℝ) ≤ ((edgePairs n \ F₀).card : ℝ) * pHi)
    (htail_lt1 : Real.exp (-((((edgePairs n \ F₀).card : ℝ) * pHi - (M : ℝ)) ^ 2)
      / (2 * ((edgePairs n \ F₀).card : ℝ) * pHi)) < 1) :
    let U := edgePairs n \ F₀
    let η := 1 - Real.exp (-u)
    let tHi := (U.card : ℝ) * pHi - (M : ℝ)
    fixedCardExp U M (markedAvoidVal (extraIndepEdgeFamily n a H₀) η)
      ≤ (1 - Real.exp (-(tHi ^ 2) / (2 * (U.card : ℝ) * pHi)))⁻¹
        * Real.exp (-η * (((n.choose a : ℝ) - (H₀.card : ℝ)) * (1 - pHi) ^ (a.choose 2))
            + (η ^ 2 / 2) * jansonDelta (extraIndepEdgeFamily n a H₀) pHi) := by
  intro U η tHi
  have hη0 : 0 ≤ η := by dsimp only [η]; linarith [Real.exp_le_one_iff.mpr (show -u ≤ 0 by linarith)]
  have hη1 : η ≤ 1 := by dsimp only [η]; linarith [Real.exp_pos (-u)]
  have hℬ_sub : ∀ B ∈ extraIndepEdgeFamily n a H₀, B ⊆ edgePairs n := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨W, _, rfl⟩
    exact indepEdges_subset_edgePairs W
  have hmul := fixedCardExp_markedAvoidVal_mul_tail_le U hM_le hpHi0.le hpHi1 hη0 hη1
    (extraIndepEdgeFamily n a H₀)
  have hjanson := marked_janson_upper_sdiff_exp (edgePairs n) F₀ hF₀ hpHi0.le hpHi1 hη0 hη1
    (extraIndepEdgeFamily n a H₀) hℬ_sub
  rw [sum_extraIndepEdgeFamily_pow ha H₀ hH₀ pHi] at hjanson
  -- Lower bound `powersetProb U pHi (fun T => M ≤ T.card)` by `1 - exp(-tHi² / (2 U.card pHi))`:
  have hsubg := powersetProb_card_lower_subgaussian U hpHi0 hpHi1 (show 0 ≤ tHi by dsimp only [tHi]; linarith) hU_pos
  have htail_ge : 1 - Real.exp (-(tHi ^ 2) / (2 * (U.card : ℝ) * pHi))
      ≤ powersetProb U pHi (fun T => M ≤ T.card) := by
    have hcompl := powersetProb_compl U pHi (fun T => M ≤ T.card)
    have hlt_le : powersetProb U pHi (fun T => ¬ M ≤ T.card)
        ≤ powersetProb U pHi (fun T => (T.card : ℝ) ≤ (U.card : ℝ) * pHi - tHi) := by
      refine powersetProb_mono hpHi0.le hpHi1 fun T _ hlt => ?_
      have h1 : T.card ≤ M := by omega
      have h2 : (T.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
      dsimp only [tHi]; linarith
    linarith [hcompl, hlt_le, hsubg]
  have hden_pos : 0 < 1 - Real.exp (-(tHi ^ 2) / (2 * (U.card : ℝ) * pHi)) := by linarith
  have hfc_nn : 0 ≤ fixedCardExp U M (markedAvoidVal (extraIndepEdgeFamily n a H₀) η) :=
    fixedCardExp_nonneg U M fun _ _ => markedAvoidVal_nonneg _ hη1 _
  have hstep : fixedCardExp U M (markedAvoidVal (extraIndepEdgeFamily n a H₀) η)
      * (1 - Real.exp (-(tHi ^ 2) / (2 * (U.card : ℝ) * pHi)))
      ≤ Real.exp (-η * (((n.choose a : ℝ) - (H₀.card : ℝ)) * (1 - pHi) ^ (a.choose 2))
          + (η ^ 2 / 2) * jansonDelta (extraIndepEdgeFamily n a H₀) pHi) := by
    calc _ ≤ fixedCardExp U M (markedAvoidVal (extraIndepEdgeFamily n a H₀) η)
              * powersetProb U pHi (fun T => M ≤ T.card) := mul_le_mul_of_nonneg_left htail_ge hfc_nn
      _ ≤ powersetExp U pHi (markedAvoidVal (extraIndepEdgeFamily n a H₀) η) := hmul
      _ ≤ _ := hjanson
  rw [inv_mul_eq_div, le_div_iff₀' hden_pos]
  linarith

/-- **Finite-Sample Planted Laplace Upper Bound (`139B` Eq. (18), Upper Side — holds for ANY `F₀`, `H₀`!):** -/
theorem gnm_planted_laplace_upper {n M a : ℕ} (ha : 2 ≤ a)
    {F₀ : Finset (Sym2 (Fin n))} (hF₀ : F₀ ⊆ edgePairs n)
    (H₀ : Finset (Finset (Fin n))) (hH₀_sub : H₀ ⊆ Finset.univ.powersetCard a)
    (hH₀_forced : ∀ W ∈ H₀, indepEdges W ⊆ F₀)
    {u pHi : ℝ} (hu : 0 ≤ u) (hpHi0 : 0 < pHi) (hpHi1 : pHi ≤ 1)
    (hM_le : M ≤ (edgePairs n \ F₀).card) (hU_pos : 0 < (edgePairs n \ F₀).card)
    (hMpHi : (M : ℝ) ≤ ((edgePairs n \ F₀).card : ℝ) * pHi)
    (htail_lt1 : Real.exp (-((((edgePairs n \ F₀).card : ℝ) * pHi - (M : ℝ)) ^ 2)
      / (2 * ((edgePairs n \ F₀).card : ℝ) * pHi)) < 1) :
    let U := edgePairs n \ F₀
    let η := 1 - Real.exp (-u)
    let tHi := (U.card : ℝ) * pHi - (M : ℝ)
    gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ then Real.exp (-u * (indepSetCount G a : ℝ)) else 0)
      ≤ gnmProb n M (fun G => Disjoint G.edgeFinset F₀)
        * Real.exp (-u * (H₀.card : ℝ))
        * (1 - Real.exp (-(tHi ^ 2) / (2 * (U.card : ℝ) * pHi)))⁻¹
        * Real.exp (-η * (((n.choose a : ℝ) - (H₀.card : ℝ)) * (1 - pHi) ^ (a.choose 2))
            + (η ^ 2 / 2) * jansonDelta (extraIndepEdgeFamily n a H₀) pHi) := by
  intro U η tHi
  rw [gnmExp_cond_disjoint_exp_neg_indepSetCount ha hF₀ H₀ hH₀_sub hH₀_forced u]
  have hfc := fixedCardExp_extraIndep_upper ha hF₀ H₀ hH₀_sub hu hpHi0 hpHi1 hM_le hU_pos hMpHi htail_lt1
  have hprob_nn : 0 ≤ gnmProb n M (fun G => Disjoint G.edgeFinset F₀) := gnmProb_nonneg n M _
  calc
    gnmProb n M (fun G => Disjoint G.edgeFinset F₀) * Real.exp (-u * (H₀.card : ℝ))
        * fixedCardExp U M (markedAvoidVal (extraIndepEdgeFamily n a H₀) η)
        ≤ gnmProb n M (fun G => Disjoint G.edgeFinset F₀) * Real.exp (-u * (H₀.card : ℝ))
            * ((1 - Real.exp (-(tHi ^ 2) / (2 * (U.card : ℝ) * pHi)))⁻¹
                * Real.exp (-η * (((n.choose a : ℝ) - (H₀.card : ℝ)) * (1 - pHi) ^ (a.choose 2))
                    + (η ^ 2 / 2) * jansonDelta (extraIndepEdgeFamily n a H₀) pHi)) :=
          mul_le_mul_of_nonneg_left hfc (mul_nonneg hprob_nn (Real.exp_pos _).le)
    _ = _ := by ring

/-- **Finite-Sample Planted Laplace Lower Bound (`139B` Eq. (18), Lower Side with Relative Transfer):** -/
theorem gnm_planted_laplace_lower {n M M_cut a : ℕ} (ha : 2 ≤ a)
    {F₀ : Finset (Sym2 (Fin n))} (hF₀ : F₀ ⊆ edgePairs n)
    (H₀ : Finset (Finset (Fin n))) (hH₀_sub : H₀ ⊆ Finset.univ.powersetCard a)
    (hH₀_forced : ∀ W ∈ H₀, indepEdges W ⊆ F₀)
    {u pLo p_cut : ℝ} (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 2)
    (hpLo0 : 0 < pLo) (hpLo1 : pLo < 1)
    (hpc0 : 0 < p_cut) (hpc1 : p_cut ≤ 1)
    (hMM : M ≤ M_cut) (hcut_le : M_cut ≤ (edgePairs n \ F₀).card) (hU_pos : 0 < (edgePairs n \ F₀).card)
    (hMpLo : ((edgePairs n \ F₀).card : ℝ) * pLo ≤ (M : ℝ))
    (htLo_le : (M : ℝ) - ((edgePairs n \ F₀).card : ℝ) * pLo ≤ ((edgePairs n \ F₀).card : ℝ) * pLo)
    (htcut_le : (M_cut : ℝ) - ((edgePairs n \ F₀).card : ℝ) * pLo ≤ ((edgePairs n \ F₀).card : ℝ) * pLo)
    (hMcut_pc : (M_cut : ℝ) ≤ ((edgePairs n \ F₀).card : ℝ) * p_cut)
    (htail_c : Real.exp (-((((edgePairs n \ F₀).card : ℝ) * p_cut - (M_cut : ℝ)) ^ 2)
      / (2 * ((edgePairs n \ F₀).card : ℝ) * p_cut)) < 1) :
    let U := edgePairs n \ F₀
    let η := 1 - Real.exp (-u)
    let tLo := (M : ℝ) - (U.card : ℝ) * pLo
    let t_cut := (M_cut : ℝ) - (U.card : ℝ) * pLo
    let t_c := (U.card : ℝ) * p_cut - (M_cut : ℝ)
    let μLo := (n.choose a : ℝ) * (1 - pLo) ^ (a.choose 2)
    let U_cut := (1 - Real.exp (-(t_c ^ 2) / (2 * (U.card : ℝ) * p_cut)))⁻¹
        * Real.exp (-η * (((n.choose a : ℝ) - (H₀.card : ℝ)) * (1 - p_cut) ^ (a.choose 2))
            + (η ^ 2 / 2) * jansonDelta (extraIndepEdgeFamily n a H₀) p_cut)
    gnmProb n M (fun G => Disjoint G.edgeFinset F₀)
      * Real.exp (-u * (H₀.card : ℝ))
      * (Real.exp (-η * (μLo - (H₀.card : ℝ) * (1 - pLo) ^ (a.choose 2) + forcedPairExcess a F₀ H₀ pLo)
            - η ^ 2 * (μLo * (1 - pLo) ^ (a.choose 2) + (1 / pLo) * forcedPairExcess a F₀ H₀ pLo))
          - Real.exp (-(tLo ^ 2) / (4 * (U.card : ℝ) * pLo)) * U_cut
          - Real.exp (-(t_cut ^ 2) / (4 * (U.card : ℝ) * pLo)))
      ≤ gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ then Real.exp (-u * (indepSetCount G a : ℝ)) else 0) := by
  intro U η tLo t_cut t_c μLo U_cut
  rw [gnmExp_cond_disjoint_exp_neg_indepSetCount ha hF₀ H₀ hH₀_sub hH₀_forced u]
  have hprob_nn : 0 ≤ gnmProb n M (fun G => Disjoint G.edgeFinset F₀) := gnmProb_nonneg n M _
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hprob_nn (Real.exp_pos _).le)
  have hη0 : 0 ≤ η := by dsimp only [η]; linarith [Real.exp_le_one_iff.mpr (show -u ≤ 0 by linarith)]
  have hη_le_u : η ≤ u := by dsimp only [η]; linarith [Real.add_one_le_exp (-u)]
  have hη12 : η ≤ 1 / 2 := by linarith
  have hη1 : η ≤ 1 := by linarith
  -- Step 1: Apply `fixedCardExp_markedAvoidVal_ge_relative` with constant `g(j) = U_cut`:
  have hfc_cut := fixedCardExp_extraIndep_upper ha hF₀ H₀ hH₀_sub hu0 hpc0 hpc1 hcut_le hU_pos hMcut_pc htail_c
  have hg : ∀ j, M < j → j ≤ M_cut →
      fixedCardExp U j (markedAvoidVal (extraIndepEdgeFamily n a H₀) η) ≤ U_cut := fun j _ hj =>
    (fixedCardExp_markedAvoidVal_mono_card U hj hcut_le _ hη0 hη1).trans hfc_cut
  have hrel := fixedCardExp_markedAvoidVal_ge_relative U hMM hcut_le hpLo0.le hpLo1.le hη0 hη1
    (extraIndepEdgeFamily n a H₀) (fun _ => U_cut) hg
  -- Step 2: Lower bound `powersetExp U pLo` via `marked_janson_lower_exp`:
  have hsmall : ∀ B ∈ extraIndepEdgeFamily n a H₀, η * (1 - pLo) ^ (B ∩ U).card ≤ 1 / 2 := by
    intro B _
    have hpow : (1 - pLo) ^ (B ∩ U).card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  have hj_lo := marked_janson_lower_exp U hpLo0.le hpLo1.le hη0 hη1 (extraIndepEdgeFamily n a H₀) hsmall
  have hsum1 := sum_extraIndepEdgeFamily_sdiff_eq ha hF₀ H₀ hH₀_sub hpLo1
  have hsum2 := sum_extraIndepEdgeFamily_sq_sdiff_le ha hF₀ H₀ hH₀_sub hpLo0 hpLo1
  have hE_lo : Real.exp (-η * (μLo - (H₀.card : ℝ) * (1 - pLo) ^ (a.choose 2) + forcedPairExcess a F₀ H₀ pLo)
        - η ^ 2 * (μLo * (1 - pLo) ^ (a.choose 2) + (1 / pLo) * forcedPairExcess a F₀ H₀ pLo))
      ≤ powersetExp U pLo (markedAvoidVal (extraIndepEdgeFamily n a H₀) η) := by
    refine le_trans ?_ hj_lo
    rw [hsum1]
    refine Real.exp_le_exp.mpr ?_
    have hsq_nn : 0 ≤ η ^ 2 := sq_nonneg η
    dsimp only [μLo]
    nlinarith [hsum2]
  -- Step 3: Upper bound `∑_{j ∈ Ioc M M_cut} binomProb * U_cut ≤ exp(-tLo² / (4 U.card pLo)) * U_cut`:
  have hU_cut_nn : 0 ≤ U_cut := by
    dsimp only [U_cut]
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.exp_pos _).le
  have hmid_le : ∑ j ∈ Finset.Ioc M M_cut, binomProb U.card pLo j * U_cut
      ≤ Real.exp (-(tLo ^ 2) / (4 * (U.card : ℝ) * pLo)) * U_cut := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hU_cut_nn
    have hprob_eq : powersetProb U pLo (fun T => (U.card : ℝ) * pLo + tLo ≤ (T.card : ℝ))
        = ∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => M ≤ j), binomProb U.card pLo j := by
      rw [powersetProb_eq_sum_fixedCardProb, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ U.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hiff : ∀ T ∈ U.powersetCard j, ((U.card : ℝ) * pLo + tLo ≤ (T.card : ℝ)) ↔ M ≤ j := fun T hT => by
        rw [(Finset.mem_powersetCard.mp hT).2]
        have heq : (U.card : ℝ) * pLo + tLo = (M : ℝ) := by dsimp only [tLo]; ring
        rw [heq]; exact_mod_cast Iff.rfl
      by_cases hMj : M ≤ j
      · rw [fixedCardProb_eq_one_of_forall U hjle (fun T hT => (hiff T hT).mpr hMj)]; simp [hMj]
      · rw [fixedCardProb_eq_zero_of_forall U j (fun T hT h => hMj ((hiff T hT).mp h))]; simp [hMj]
    have hsub_ioc : Finset.Ioc M M_cut ⊆ (Finset.range (U.card + 1)).filter (fun j => M ≤ j) := by
      intro j hj; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range] at hj ⊢
      dsimp only [U] at hcut_le ⊢
      exact ⟨by omega, by omega⟩
    have hsum_le_p := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => binomProb U.card pLo j)
      hsub_ioc fun _ _ _ => binomProb_nonneg hpLo0.le hpLo1.le
    rw [← hprob_eq] at hsum_le_p
    exact hsum_le_p.trans (powersetProb_card_upper_subgaussian U hpLo0 hpLo1.le
      (show 0 ≤ tLo by dsimp only [tLo]; linarith) htLo_le hU_pos)
  -- Step 4: Upper bound `powersetProb U pLo (M_cut < T.card) ≤ exp(-t_cut² / (4 U.card pLo))`:
  have hfar_le : powersetProb U pLo (fun T => M_cut < T.card)
      ≤ Real.exp (-(t_cut ^ 2) / (4 * (U.card : ℝ) * pLo)) := by
    have hmono : powersetProb U pLo (fun T => M_cut < T.card)
        ≤ powersetProb U pLo (fun T => (U.card : ℝ) * pLo + t_cut ≤ (T.card : ℝ)) := by
      refine powersetProb_mono hpLo0.le hpLo1.le fun T _ hlt => ?_
      have hheq : (U.card : ℝ) * pLo + t_cut = (M_cut : ℝ) := by dsimp only [t_cut]; ring
      rw [hheq]; exact_mod_cast hlt.le
    exact hmono.trans (powersetProb_card_upper_subgaussian U hpLo0 hpLo1.le
      (show 0 ≤ t_cut by dsimp only [t_cut]; linarith [show (M : ℝ) ≤ (M_cut : ℝ) by exact_mod_cast hMM])
      htcut_le hU_pos)
  linarith

/-- **Elementary Taylor Bound on `exp(-s) - 1 + s` for `s ≥ 0`:**
`s² / 2 - s³ / 6 ≤ exp(-s) - 1 + s ≤ s² / 2`. -/
theorem exp_neg_sub_one_add_bounds {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 / 2 - s ^ 3 / 6 ≤ Real.exp (-s) - 1 + s ∧ Real.exp (-s) - 1 + s ≤ s ^ 2 / 2 := by
  constructor
  · -- Show `f(s) = exp(-s) - 1 + s - s²/2 + s³/6` is monotone on `[0, ∞)`:
    let f : ℝ → ℝ := fun x => Real.exp (-x) - 1 + x - x ^ 2 / 2 + x ^ 3 / 6
    have hderiv : ∀ x : ℝ, HasDerivAt f (-Real.exp (-x) + 1 - x + x ^ 2 / 2) x := fun x => by
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        convert (hasDerivAt_neg x).exp using 1; ring
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
        convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
      have hsum_d := (((h1.sub_const 1).add (hasDerivAt_id x)).sub h2).add h3
      have hfeq : (((fun y : ℝ => Real.exp (-y) - 1) + id - fun y => y ^ 2 / 2) + fun y => y ^ 3 / 6) = f := by
        ext y; dsimp only [f]; simp
      rw [hfeq] at hsum_d
      exact hsum_d
    have hmono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [(hderiv x).deriv]
      have hx0 : 0 ≤ x := interior_subset hx
      linarith [exp_neg_le_one_sub_add_sq_div_two hx0]
    have h0 := hmono (le_refl 0) hs hs
    dsimp only [f] at h0; norm_num at h0; linarith
  · linarith [exp_neg_le_one_sub_add_sq_div_two hs]

set_option maxHeartbeats 600000 in
/-- **Uniform Tilted Normal Tail Theorem (`139B` Eq. (19) — Finite-Sample Quantitative Form):**
For any `z : ℝ` and `ε > 0`, there exist a finite set `S ⊂ [0, 2]` and `δ₀ > 0` such that
for ANY `n, M, a`, ANY forced edge set `F₀`, ANY `μ > 0`, ANY `u ≥ 0`, and ANY `h₀ : ℝ`,
if `gnmProb n M (Disjoint · F₀) > 0`, `u ≤ δ₀`, `1 / √μ ≤ δ₀`,
`|μ - h₀ - μ * exp(-u)| / √μ ≤ δ₀`, and for every `y ∈ insert 0 S` the tilted partition function
`Z(u') := gnmExp n M (if Disjoint G F₀ then exp(-u' * I_a(G)) else 0)` at `u' = u + y / √μ`
satisfies `exp(-δ₀) * E_0(u') ≤ Z(u') ≤ exp(δ₀) * E_0(u')` where
`E_0(u') = P_disj * exp(-u' * h₀ - μ * (1 - exp(-u')))`, then BOTH:
- `|gnmExp n M (if Disjoint G F₀ ∧ V(G) ≤ z then exp(-u * I_a) else 0) / Z(u) - v3StdNormalCDF z| ≤ ε`
- `|gnmExp n M (if Disjoint G F₀ ∧ z ≤ V(G) then exp(-u * I_a) else 0) / Z(u) - (1 - v3StdNormalCDF z)| ≤ ε`
where `V(G) = ((indepSetCount G a : ℝ) - μ) / √μ`! -/
theorem gnm_tilted_normal_tail_approx (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℝ) (δ₀ : ℝ), (∀ y ∈ S, 0 ≤ y ∧ y ≤ 2) ∧ 0 < δ₀ ∧
      ∀ {n M a : ℕ} (F₀ : Finset (Sym2 (Fin n))) {μ u h₀ : ℝ},
        0 < μ → 0 ≤ u → u ≤ δ₀ → 1 / Real.sqrt μ ≤ δ₀ →
        |μ - h₀ - μ * Real.exp (-u)| / Real.sqrt μ ≤ δ₀ →
        0 < gnmProb n M (fun G => Disjoint G.edgeFinset F₀) →
        (∀ y ∈ insert (0 : ℝ) S,
          let u' := u + y / Real.sqrt μ
          let E₀ := gnmProb n M (fun G => Disjoint G.edgeFinset F₀)
              * Real.exp (-u' * h₀ - μ * (1 - Real.exp (-u')))
          let Z := gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ then Real.exp (-u' * (indepSetCount G a : ℝ)) else 0)
          Real.exp (-δ₀) * E₀ ≤ Z ∧ Z ≤ Real.exp δ₀ * E₀) →
        let Z_u := gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ then Real.exp (-u * (indepSetCount G a : ℝ)) else 0)
        let V : SimpleGraph (Fin n) → ℝ := fun G => ((indepSetCount G a : ℝ) - μ) / Real.sqrt μ
        |(gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ ∧ V G ≤ z then Real.exp (-u * (indepSetCount G a : ℝ)) else 0)) / Z_u
            - v3StdNormalCDF z| ≤ ε
        ∧ |(gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ ∧ z ≤ V G then Real.exp (-u * (indepSetCount G a : ℝ)) else 0)) / Z_u
            - (1 - v3StdNormalCDF z)| ≤ ε := by
  obtain ⟨S, η, hS, hη, hcdf⟩ := laplace_one_sided_uniform_cdf_approx z hε
  -- Choose `δ₀ > 0` small enough that for `y ∈ [0, 2]`, `|exp(y²/2 + err) - exp(y²/2)| ≤ η`
  -- whenever `|err| ≤ 8 * δ₀` (`exp(2) ≤ 8`, `|exp(r) - 1| ≤ 2 |r|` for `|r| ≤ 1/2`):
  set δ₀ : ℝ := min (1 / 16) (η / 200)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_16 : δ₀ ≤ 1 / 16 := min_le_left _ _
  have hδ₀_η : δ₀ ≤ η / 200 := min_le_right _ _
  refine ⟨S, δ₀, hS, hδ₀_pos, fun {n M a} F₀ {μ u h₀} hμ hu huδ hsqrtδ hlin hPpos hZ => ?_⟩
  intro Z_u V
  have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  -- First show `Z_u > 0` from `hZ 0`:
  have hZ0 := hZ 0 (Finset.mem_insert_self 0 S)
  have hZu_pos : 0 < Z_u := by
    have hE0_pos : 0 < gnmProb n M (fun G => Disjoint G.edgeFinset F₀)
        * Real.exp (-(u + 0 / Real.sqrt μ) * h₀ - μ * (1 - Real.exp (-(u + 0 / Real.sqrt μ)))) :=
      mul_pos hPpos (Real.exp_pos _)
    have h1 : 0 < Real.exp (-δ₀) * (gnmProb n M (fun G => Disjoint G.edgeFinset F₀)
        * Real.exp (-(u + 0 / Real.sqrt μ) * h₀ - μ * (1 - Real.exp (-(u + 0 / Real.sqrt μ))))) :=
      mul_pos (Real.exp_pos _) hE0_pos
    have hZeq : Z_u = gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ then
        Real.exp (-(u + 0 / Real.sqrt μ) * (indepSetCount G a : ℝ)) else 0) := by
      dsimp only [Z_u]; simp
    linarith [hZ0.1]
  -- Define finite probability weights `w` on `Ω := {G // G ∈ graphsWithEdges n M}`:
  let Ω := {G : SimpleGraph (Fin n) // G ∈ graphsWithEdges n M}
  have hN_ne : ((n.choose 2).choose M : ℝ) ≠ 0 := by
    intro h0
    have hZu0 : Z_u = 0 := by dsimp only [Z_u, gnmExp]; rw [h0, div_zero]
    linarith
  have hN_pos : (0 : ℝ) < ((n.choose 2).choose M : ℝ) :=
    lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hN_ne)
  let w : Ω → ℝ := fun G =>
    ((if Disjoint G.1.edgeFinset F₀ then Real.exp (-u * (indepSetCount G.1 a : ℝ)) else 0)
      / ((n.choose 2).choose M : ℝ)) / Z_u
  have hw_nn : ∀ G : Ω, 0 ≤ w G := fun G => by
    dsimp only [w]
    refine div_nonneg (div_nonneg ?_ hN_pos.le) hZu_pos.le
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hw_sum1 : ∑ G : Ω, w G = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, ← Finset.sum_div]
    have hsum_eq : ∑ G : Ω, (if Disjoint G.1.edgeFinset F₀ then Real.exp (-u * (indepSetCount G.1 a : ℝ)) else 0)
        = ∑ G ∈ graphsWithEdges n M, (if Disjoint G.edgeFinset F₀ then Real.exp (-u * (indepSetCount G a : ℝ)) else 0) :=
      Finset.sum_coe_sort (graphsWithEdges n M) (fun G => if Disjoint G.edgeFinset F₀ then Real.exp (-u * (indepSetCount G a : ℝ)) else 0)
    rw [hsum_eq]
    exact div_self hZu_pos.ne'
  -- Verify Laplace proximity `|∑ w G * exp(-y * V G.1) - exp(y² / 2)| ≤ η` for every `y ∈ S`:
  have hlap : ∀ y ∈ S, |(∑ G : Ω, w G * Real.exp (-y * V G.1)) - Real.exp (y ^ 2 / 2)| ≤ η := by
    intro y hy
    have hy_bd := hS y hy
    set s : ℝ := y / Real.sqrt μ
    have hs0 : 0 ≤ s := div_nonneg hy_bd.1 hsqrt_pos.le
    set u' : ℝ := u + s
    set Z_y := gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ then Real.exp (-u' * (indepSetCount G a : ℝ)) else 0)
    -- Exact identity `∑ w G * exp(-y * V G.1) = exp(y * √μ) * Z_y / Z_u`:
    have hsum_lap : ∑ G : Ω, w G * Real.exp (-y * V G.1) = Real.exp (y * Real.sqrt μ) * Z_y / Z_u := by
      have hterm : ∀ G : Ω, w G * Real.exp (-y * V G.1)
          = (Real.exp (y * Real.sqrt μ)
              * ((if Disjoint G.1.edgeFinset F₀ then Real.exp (-u' * (indepSetCount G.1 a : ℝ)) else 0)
                  / ((n.choose 2).choose M : ℝ))) / Z_u := fun G => by
        dsimp only [w, V, u', s]
        by_cases hD : Disjoint G.1.edgeFinset F₀
        · simp only [hD, ↓reduceIte]
          have hexp_eq : Real.exp (-u * (indepSetCount G.1 a : ℝ)) * Real.exp (-y * (((indepSetCount G.1 a : ℝ) - μ) / Real.sqrt μ))
              = Real.exp (y * Real.sqrt μ) * Real.exp (-(u + y / Real.sqrt μ) * (indepSetCount G.1 a : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
            field_simp [hsqrt_pos.ne']
            nlinarith [hsq]
          calc Real.exp (-u * (indepSetCount G.1 a : ℝ)) / ((n.choose 2).choose M : ℝ) / Z_u
                * Real.exp (-y * (((indepSetCount G.1 a : ℝ) - μ) / Real.sqrt μ))
              = (Real.exp (-u * (indepSetCount G.1 a : ℝ))
                  * Real.exp (-y * (((indepSetCount G.1 a : ℝ) - μ) / Real.sqrt μ)))
                / ((n.choose 2).choose M : ℝ) / Z_u := by ring
            _ = _ := by rw [hexp_eq]; ring
        · simp [hD]
      simp_rw [hterm]
      rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div]
      have hsum_coe : ∑ G : Ω, (if Disjoint G.1.edgeFinset F₀ then Real.exp (-u' * (indepSetCount G.1 a : ℝ)) else 0)
          = ∑ G ∈ graphsWithEdges n M, (if Disjoint G.edgeFinset F₀ then Real.exp (-u' * (indepSetCount G a : ℝ)) else 0) :=
        Finset.sum_coe_sort (graphsWithEdges n M) (fun G => if Disjoint G.edgeFinset F₀ then Real.exp (-u' * (indepSetCount G a : ℝ)) else 0)
      rw [hsum_coe]; dsimp only [Z_y, gnmExp]
    rw [hsum_lap]
    -- Compare `exp(y * √μ) * Z_y / Z_u` with `exp(y² / 2)`:
    have hZy := hZ y (Finset.mem_insert_of_mem hy)
    set E₀_u := gnmProb n M (fun G => Disjoint G.edgeFinset F₀) * Real.exp (-u * h₀ - μ * (1 - Real.exp (-u)))
    set E₀_y := gnmProb n M (fun G => Disjoint G.edgeFinset F₀) * Real.exp (-u' * h₀ - μ * (1 - Real.exp (-u')))
    have hE₀u_pos : 0 < E₀_u := mul_pos hPpos (Real.exp_pos _)
    have hE₀y_pos : 0 < E₀_y := mul_pos hPpos (Real.exp_pos _)
    have hZ0_u : Real.exp (-δ₀) * E₀_u ≤ Z_u ∧ Z_u ≤ Real.exp δ₀ * E₀_u := by
      simpa only [zero_div, add_zero, Z_u, E₀_u] using hZ0
    -- Compute `exp(y * √μ) * E₀_y / E₀_u = exp(y * (μ - h₀ - μ e^{-u}) / √μ + μ e^{-u} (e^{-s} - 1 + s))`:
    set A_exp : ℝ := y * ((μ - h₀ - μ * Real.exp (-u)) / Real.sqrt μ)
        + μ * Real.exp (-u) * (Real.exp (-s) - 1 + s)
    have hratio_E : Real.exp (y * Real.sqrt μ) * E₀_y / E₀_u = Real.exp A_exp := by
      dsimp only [E₀_y, E₀_u, A_exp, u', s]
      have hcancel : Real.exp (y * Real.sqrt μ) * (gnmProb n M (fun G => Disjoint G.edgeFinset F₀)
              * Real.exp (-(u + y / Real.sqrt μ) * h₀ - μ * (1 - Real.exp (-(u + y / Real.sqrt μ)))))
            / (gnmProb n M (fun G => Disjoint G.edgeFinset F₀) * Real.exp (-u * h₀ - μ * (1 - Real.exp (-u))))
          = Real.exp (y * Real.sqrt μ + (-(u + y / Real.sqrt μ) * h₀ - μ * (1 - Real.exp (-(u + y / Real.sqrt μ))))
              - (-u * h₀ - μ * (1 - Real.exp (-u)))) := by
        set P := gnmProb n M (fun G => Disjoint G.edgeFinset F₀)
        set X := -(u + y / Real.sqrt μ) * h₀ - μ * (1 - Real.exp (-(u + y / Real.sqrt μ)))
        set Y := -u * h₀ - μ * (1 - Real.exp (-u))
        calc Real.exp (y * Real.sqrt μ) * (P * Real.exp X) / (P * Real.exp Y)
            = (P / P) * (Real.exp (y * Real.sqrt μ) * Real.exp X / Real.exp Y) := by ring
          _ = Real.exp (y * Real.sqrt μ + X - Y) := by
                rw [div_self hPpos.ne', one_mul, ← Real.exp_add, ← Real.exp_sub]
      rw [hcancel]; congr 1
      have hexp_split : Real.exp (-(u + y / Real.sqrt μ)) = Real.exp (-u) * Real.exp (-(y / Real.sqrt μ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
      rw [hexp_split]
      field_simp [hsqrt_pos.ne']
      nlinarith [hsq]
    -- Bound `|A_exp - y² / 2| ≤ 6 * δ₀`:
    have hA_close : |A_exp - y ^ 2 / 2| ≤ 6 * δ₀ := by
      have hT := exp_neg_sub_one_add_bounds hs0
      have hlin_bd : |y * ((μ - h₀ - μ * Real.exp (-u)) / Real.sqrt μ)| ≤ 2 * δ₀ := by
        rw [abs_mul, abs_of_nonneg hy_bd.1, abs_div, abs_of_pos hsqrt_pos]
        nlinarith [hy_bd.2, hlin]
      have hμs2 : μ * (s ^ 2 / 2) = y ^ 2 / 2 := by
        dsimp only [s]; rw [div_pow, Real.sq_sqrt hμ.le]; field_simp [hμ.ne']
      have hμs3 : μ * (s ^ 3 / 6) = y ^ 3 / (6 * Real.sqrt μ) := by
        dsimp only [s]; rw [div_pow, show Real.sqrt μ ^ 3 = μ * Real.sqrt μ by
          rw [pow_succ, Real.sq_sqrt hμ.le]]
        field_simp [hμ.ne', hsqrt_pos.ne']
      have heu_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have heu_ge : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have h1meu_le : 0 ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ δ₀ := ⟨by linarith, by linarith⟩
      have hterm2_hi : μ * Real.exp (-u) * (Real.exp (-s) - 1 + s) - y ^ 2 / 2 ≤ 0 := by
        have h1 : μ * Real.exp (-u) * (Real.exp (-s) - 1 + s) ≤ μ * 1 * (s ^ 2 / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left heu_le1 hμ.le) hT.2 (by linarith only [Real.add_one_le_exp (-s)]) (by linarith only [hμ])
        linarith only [h1, hμs2]
      have hterm2_lo : -(4 * δ₀) ≤ μ * Real.exp (-u) * (Real.exp (-s) - 1 + s) - y ^ 2 / 2 := by
        have h1 : μ * Real.exp (-u) * (s ^ 2 / 2 - s ^ 3 / 6)
            ≤ μ * Real.exp (-u) * (Real.exp (-s) - 1 + s) :=
          mul_le_mul_of_nonneg_left hT.1 (mul_nonneg hμ.le (Real.exp_pos _).le)
        have h2 : μ * Real.exp (-u) * (s ^ 2 / 2 - s ^ 3 / 6)
            = Real.exp (-u) * (y ^ 2 / 2) - Real.exp (-u) * (y ^ 3 / (6 * Real.sqrt μ)) := by
          have : μ * Real.exp (-u) * (s ^ 2 / 2 - s ^ 3 / 6)
              = Real.exp (-u) * (μ * (s ^ 2 / 2)) - Real.exp (-u) * (μ * (s ^ 3 / 6)) := by ring
          rw [this, hμs2, hμs3]
        have hy2 : y ^ 2 / 2 ≤ 2 := by nlinarith only [hy_bd.1, hy_bd.2]
        have hy3 : y ^ 3 / (6 * Real.sqrt μ) ≤ 2 * δ₀ := by
          have hy3_le : y ^ 3 ≤ 8 := by nlinarith only [hy_bd.1, hy_bd.2, sq_nonneg y]
          have hrew : y ^ 3 / (6 * Real.sqrt μ) = (y ^ 3 / 6) * (1 / Real.sqrt μ) := by ring
          rw [hrew]; nlinarith only [hsqrtδ, hy3_le, pow_nonneg hy_bd.1 3, hδ₀_pos]
        have h3 : (1 - Real.exp (-u)) * (y ^ 2 / 2) ≤ 2 * δ₀ := by nlinarith only [h1meu_le.1, h1meu_le.2, hy2, sq_nonneg y]
        have h4 : Real.exp (-u) * (y ^ 3 / (6 * Real.sqrt μ)) ≤ 2 * δ₀ := by
          have hnn : 0 ≤ y ^ 3 / (6 * Real.sqrt μ) :=
            div_nonneg (pow_nonneg hy_bd.1 3) (mul_nonneg (by norm_num) hsqrt_pos.le)
          nlinarith only [heu_le1, hy3, hnn]
        linarith only [h1, h2, h3, h4]
      dsimp only [A_exp]
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp hlin_bd).1, (abs_le.mp hlin_bd).2, hterm2_hi, hterm2_lo]
    -- Now sandwich `exp(y * √μ) * Z_y / Z_u` between `exp(y²/2 - 8 δ₀)` and `exp(y²/2 + 8 δ₀)`:
    have hhi : Real.exp (y * Real.sqrt μ) * Z_y / Z_u ≤ Real.exp (y ^ 2 / 2 + 8 * δ₀) := by
      have h1 : Real.exp (y * Real.sqrt μ) * Z_y / Z_u
          ≤ Real.exp (y * Real.sqrt μ) * (Real.exp δ₀ * E₀_y) / (Real.exp (-δ₀) * E₀_u) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hZy.2 (Real.exp_pos _).le)
          (mul_pos (Real.exp_pos _) hE₀u_pos) hZ0_u.1
      have h2 : Real.exp (y * Real.sqrt μ) * (Real.exp δ₀ * E₀_y) / (Real.exp (-δ₀) * E₀_u)
          = Real.exp (2 * δ₀) * (Real.exp (y * Real.sqrt μ) * E₀_y / E₀_u) := by
        rw [Real.exp_neg, show Real.exp (2 * δ₀) = Real.exp δ₀ * Real.exp δ₀ by rw [← Real.exp_add]; ring_nf]
        field_simp [(Real.exp_pos δ₀).ne', hE₀u_pos.ne']
      rw [h2, hratio_E, ← Real.exp_add] at h1
      exact h1.trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hA_close).2]))
    have hlo : Real.exp (y ^ 2 / 2 - 8 * δ₀) ≤ Real.exp (y * Real.sqrt μ) * Z_y / Z_u := by
      have h1 : Real.exp (y * Real.sqrt μ) * (Real.exp (-δ₀) * E₀_y) / (Real.exp δ₀ * E₀_u)
          ≤ Real.exp (y * Real.sqrt μ) * Z_y / Z_u := by
        refine div_le_div₀
          (mul_nonneg (Real.exp_pos _).le (le_trans (mul_nonneg (Real.exp_pos _).le hE₀y_pos.le) hZy.1))
          (mul_le_mul_of_nonneg_left hZy.1 (Real.exp_pos _).le)
          hZu_pos hZ0_u.2
      have h2 : Real.exp (y * Real.sqrt μ) * (Real.exp (-δ₀) * E₀_y) / (Real.exp δ₀ * E₀_u)
          = Real.exp (-(2 * δ₀)) * (Real.exp (y * Real.sqrt μ) * E₀_y / E₀_u) := by
        rw [show Real.exp (-(2 * δ₀)) = Real.exp (-δ₀) / Real.exp δ₀ by rw [← Real.exp_sub]; congr 1; ring]
        field_simp [(Real.exp_pos δ₀).ne', hE₀u_pos.ne']
      rw [h2, hratio_E, ← Real.exp_add] at h1
      exact (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hA_close).1])).trans h1
    -- Convert `exp(y²/2 ± 8 δ₀)` to `|· - exp(y²/2)| ≤ 16 * 8 * δ₀ ≤ η`:
    have hey2 : Real.exp (y ^ 2 / 2) ≤ 8 := by
      have hle2 : y ^ 2 / 2 ≤ 2 := by nlinarith [hy_bd.1, hy_bd.2]
      have he272 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      have hle8 : Real.exp 2 ≤ 8 := by
        rw [hsq]; have := pow_le_pow_left₀ (Real.exp_pos 1).le he272 2; linarith
      exact (Real.exp_le_exp.mpr hle2).trans hle8
    have he8_hi : Real.exp (8 * δ₀) ≤ 1 + 16 * δ₀ := by
      have h1 : 1 - 8 * δ₀ ≤ Real.exp (-(8 * δ₀)) := by linarith [Real.add_one_le_exp (-(8 * δ₀))]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (8 * δ₀)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      nlinarith [Real.exp_pos (8 * δ₀), hδ₀_16, hδ₀_pos]
    have he8_lo : 1 - 8 * δ₀ ≤ Real.exp (-(8 * δ₀)) := by linarith [Real.add_one_le_exp (-(8 * δ₀))]
    have hhi2 : Real.exp (y ^ 2 / 2 + 8 * δ₀) - Real.exp (y ^ 2 / 2) ≤ η := by
      rw [Real.exp_add]
      have : Real.exp (y ^ 2 / 2) * Real.exp (8 * δ₀) - Real.exp (y ^ 2 / 2)
          = Real.exp (y ^ 2 / 2) * (Real.exp (8 * δ₀) - 1) := by ring
      rw [this]
      nlinarith [Real.exp_pos (y ^ 2 / 2), hey2, he8_hi, hδ₀_η, hδ₀_pos]
    have hlo2 : -η ≤ Real.exp (y ^ 2 / 2 - 8 * δ₀) - Real.exp (y ^ 2 / 2) := by
      rw [show y ^ 2 / 2 - 8 * δ₀ = y ^ 2 / 2 + -(8 * δ₀) by ring, Real.exp_add]
      have : Real.exp (y ^ 2 / 2) * Real.exp (-(8 * δ₀)) - Real.exp (y ^ 2 / 2)
          = Real.exp (y ^ 2 / 2) * (Real.exp (-(8 * δ₀)) - 1) := by ring
      rw [this]
      nlinarith [Real.exp_pos (y ^ 2 / 2), hey2, he8_lo, hδ₀_η, hδ₀_pos]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Apply `hcdf` to `(Ω, w, fun G => V G.1)` and translate sums back to `gnmExp`:
  have hres := hcdf w hw_nn hw_sum1 (fun G => V G.1) hlap
  have hsum_le_eq :
      ∑ G ∈ Finset.univ.filter (fun G : Ω => V G.1 ≤ z), w G
        = (gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ ∧ V G ≤ z then Real.exp (-u * (indepSetCount G a : ℝ)) else 0)) / Z_u := by
    dsimp only [w, gnmExp]
    rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_filter]
    congr 2
    rw [Finset.sum_coe_sort (graphsWithEdges n M) (fun G =>
      if V G ≤ z then (if Disjoint G.edgeFinset F₀ then Real.exp (-u * (indepSetCount G a : ℝ)) else 0) else 0)]
    refine Finset.sum_congr rfl fun G _ => by by_cases h1 : Disjoint G.edgeFinset F₀ <;> by_cases h2 : V G ≤ z <;> simp [h1, h2]
  have hsum_ge_eq :
      ∑ G ∈ Finset.univ.filter (fun G : Ω => z ≤ V G.1), w G
        = (gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ ∧ z ≤ V G then Real.exp (-u * (indepSetCount G a : ℝ)) else 0)) / Z_u := by
    dsimp only [w, gnmExp]
    rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_filter]
    congr 2
    rw [Finset.sum_coe_sort (graphsWithEdges n M) (fun G =>
      if z ≤ V G then (if Disjoint G.edgeFinset F₀ then Real.exp (-u * (indepSetCount G a : ℝ)) else 0) else 0)]
    refine Finset.sum_congr rfl fun G _ => by by_cases h1 : Disjoint G.edgeFinset F₀ <;> by_cases h2 : z ≤ V G <;> simp [h1, h2]
  rw [← hsum_le_eq, ← hsum_ge_eq]
  exact hres

end ChiGnpE2E
