module

public import ChiGnpE2E.GraphProb
public import ChiGnpE2E.ColoringBridge
public import ChiGnpE2E.Asymptotics
public import ChiGnpE2E.Engine2Asymptotics
import Mathlib.Tactic

/-!
# Finite Janson Inequality & Relative Fixed-`M` Edge-Count Transfer (`V3Janson`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Foundation module (Part 2A-1) for `ChiGnpE2E v3`:
1. Exact probability calculus `powersetProb` on Bernoulli powerset lattices `S.powerset`.
2. Unconditional finite **Janson's inequality** (`janson_upper_exp`, `janson_lower_prod`,
   `janson_lower_exp`, and restored-edge `janson_upper_sdiff_exp`), proved cleanly from
   `harris_fkg_powerset` with zero ε-loss and zero division.
3. Exact fixed-edge-count law `fixedCardProb U M` on arbitrary edge universes `U ⊆ edgePairs n`,
   exact monotonicity `fixedCardProb_mono_card` for increasing events, Binomial mixture
   decomposition, sub-Gaussian Chernoff tails, and the **relative fixed-`M` transfer lemma**
   (`139B` §6: `fixedCardProb_le_of_powersetProb`, `fixedCardProb_ge_of_powersetProb_relative`).
4. Independent-set overlap-pair bound (`139B` (4)) for Janson dependency sums `Δ`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Powerset Probability Calculus -/

/-- Event probability on `S.powerset` under independent Bernoulli(`p`) inclusion. -/
noncomputable def powersetProb {α : Type*} (S : Finset α) (p : ℝ) (E : Finset α → Prop) : ℝ :=
  powersetExp S p (fun T => if E T then 1 else 0)

/-- Binomial probability `C(N, j) * p^j * (1 - p)^(N - j)`. -/
noncomputable def binomProb (N : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)

theorem binomProb_nonneg {N j : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomProb N p j := by
  unfold binomProb
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

theorem powersetProb_eq_sum_filter {α : Type*} (S : Finset α) (p : ℝ) (E : Finset α → Prop) :
    powersetProb S p E = ∑ T ∈ S.powerset.filter E, bernoulliWeight S p T := by
  unfold powersetProb powersetExp
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h : E T <;> simp [h]

theorem powersetProb_nonneg {α : Type*} {S : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Finset α → Prop) : 0 ≤ powersetProb S p E := by
  rw [powersetProb_eq_sum_filter]
  exact Finset.sum_nonneg fun T _ => bernoulliWeight_nonneg S hp0 hp1 T

theorem powersetProb_univ {α : Type*} [DecidableEq α] (S : Finset α) (p : ℝ) :
    powersetProb S p (fun _ => True) = 1 := by
  rw [powersetProb_eq_sum_filter]
  simpa using sum_bernoulliWeight S p

theorem powersetProb_mono {α : Type*} {S : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : Finset α → Prop} (h : ∀ T ∈ S.powerset, E₁ T → E₂ T) :
    powersetProb S p E₁ ≤ powersetProb S p E₂ := by
  unfold powersetProb powersetExp
  refine Finset.sum_le_sum fun T hT => ?_
  have hw := bernoulliWeight_nonneg S hp0 hp1 T
  by_cases h1 : E₁ T
  · simp [h1, h T hT h1]
  · by_cases h2 : E₂ T <;> simp [h1, h2, hw]

theorem powersetProb_congr {α : Type*} {S : Finset α} {p : ℝ}
    {E₁ E₂ : Finset α → Prop} (h : ∀ T ∈ S.powerset, E₁ T ↔ E₂ T) :
    powersetProb S p E₁ = powersetProb S p E₂ := by
  unfold powersetProb powersetExp
  refine Finset.sum_congr rfl fun T hT => ?_
  by_cases h1 : E₁ T
  · simp [h1, (h T hT).mp h1]
  · have h2 : ¬ E₂ T := fun h2 => h1 ((h T hT).mpr h2)
    simp [h1, h2]

theorem powersetProb_le_one {α : Type*} [DecidableEq α] {S : Finset α} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : Finset α → Prop) :
    powersetProb S p E ≤ 1 := by
  rw [← powersetProb_univ S p]
  exact powersetProb_mono hp0 hp1 fun _ _ _ => trivial

theorem powersetProb_compl {α : Type*} [DecidableEq α] (S : Finset α) (p : ℝ)
    (E : Finset α → Prop) :
    powersetProb S p (fun T => ¬ E T) = 1 - powersetProb S p E := by
  have hadd : powersetProb S p E + powersetProb S p (fun T => ¬ E T) = 1 := by
    rw [← powersetProb_univ S p]
    unfold powersetProb powersetExp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : E T <;> simp [h]
  linarith

theorem powersetProb_and_add_not {α : Type*} (S : Finset α) (p : ℝ)
    (A B : Finset α → Prop) :
    powersetProb S p (fun T => A T ∧ B T) + powersetProb S p (fun T => ¬ A T ∧ B T)
      = powersetProb S p B := by
  unfold powersetProb powersetExp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hA : A T <;> by_cases hB : B T <;> simp [hA, hB]

theorem powersetProb_finset_exists_le {α ι : Type*} {S : Finset α} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (I : Finset ι) (E : ι → Finset α → Prop) :
    powersetProb S p (fun T => ∃ i ∈ I, E i T) ≤ ∑ i ∈ I, powersetProb S p (E i) := by
  unfold powersetProb powersetExp
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun T _ => ?_
  have hw := bernoulliWeight_nonneg S hp0 hp1 T
  by_cases hex : ∃ i ∈ I, E i T
  · rcases hex with ⟨i₀, hi₀, hE₀⟩
    have hhex : ∃ i ∈ I, E i T := ⟨i₀, hi₀, hE₀⟩
    simp only [hhex, ↓reduceIte]
    calc
      bernoulliWeight S p T * 1
          = bernoulliWeight S p T * (if E i₀ T then 1 else 0) := by simp [hE₀]
      _ ≤ ∑ i ∈ I, bernoulliWeight S p T * (if E i T then 1 else 0) :=
          Finset.single_le_sum (f := fun i => bernoulliWeight S p T * (if E i T then 1 else 0))
            (fun i _ => by by_cases h : E i T <;> simp [h, hw]) hi₀
  · simp only [hex, ↓reduceIte, mul_zero]
    exact Finset.sum_nonneg fun i _ => by by_cases h : E i T <;> simp [h, hw]

/-- Event-level Harris–FKG inequality on `S.powerset` for increasing events. -/
theorem powersetProb_harris_increasing {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {A B : Finset α → Prop}
    (hA : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset, T₁ ⊆ T₂ → A T₁ → A T₂)
    (hB : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset, T₁ ⊆ T₂ → B T₁ → B T₂) :
    powersetProb S p A * powersetProb S p B ≤ powersetProb S p (fun T => A T ∧ B T) := by
  have h := harris_fkg_powerset S hp0 hp1
    (fun T => if A T then (1 : ℝ) else 0) (fun T => if B T then (1 : ℝ) else 0)
    (fun T₁ hT₁ T₂ hT₂ hsub => by
      by_cases h1 : A T₁
      · simp [h1, hA T₁ hT₁ T₂ hT₂ hsub h1]
      · by_cases h2 : A T₂ <;> simp [h1, h2])
    (fun T₁ hT₁ T₂ hT₂ hsub => by
      by_cases h1 : B T₁
      · simp [h1, hB T₁ hT₁ T₂ hT₂ hsub h1]
      · by_cases h2 : B T₂ <;> simp [h1, h2])
  have hrhs : powersetExp S p (fun T => (if A T then (1 : ℝ) else 0) * (if B T then (1 : ℝ) else 0))
      = powersetProb S p (fun T => A T ∧ B T) := by
    unfold powersetProb powersetExp
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases ha : A T <;> by_cases hb : B T <;> simp [ha, hb]
  simpa only [powersetProb, hrhs] using h

/-- Exact factorization of `bernoulliWeight` when splitting `S` into `B ⊆ S` and `S \ B`. -/
theorem powersetExp_split {α : Type*} [DecidableEq α] (S B : Finset α) (hB : B ⊆ S) (p : ℝ)
    (f : Finset α → ℝ) :
    powersetExp S p f
      = ∑ U ∈ B.powerset, bernoulliWeight B p U *
          powersetExp (S \ B) p (fun V => f (U ∪ V)) := by
  unfold powersetExp
  have hcard : B.card + (S \ B).card = S.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hB
  have hdisj : Disjoint B (S \ B) := Finset.disjoint_sdiff
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij (fun x : Finset α × Finset α => x.1 ∪ x.2) ?_ ?_ ?_ ?_).symm
  · intro x hx
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hx
    rw [Finset.mem_powerset]
    exact Finset.union_subset (hx.1.trans hB) (hx.2.trans Finset.sdiff_subset)
  · intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hx₁ hx₂
    have h1 : x₁.1 = (x₁.1 ∪ x₁.2) ∩ B := by
      ext e; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · intro he; exact ⟨Or.inl he, hx₁.1 he⟩
      · rintro ⟨he | he, heB⟩
        · exact he
        · exact ((Finset.mem_sdiff.mp (hx₁.2 he)).2 heB).elim
    have h2 : x₂.1 = (x₂.1 ∪ x₂.2) ∩ B := by
      ext e; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · intro he; exact ⟨Or.inl he, hx₂.1 he⟩
      · rintro ⟨he | he, heB⟩
        · exact he
        · exact ((Finset.mem_sdiff.mp (hx₂.2 he)).2 heB).elim
    have h3 : x₁.2 = (x₁.1 ∪ x₁.2) \ B := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro he; exact ⟨Or.inr he, (Finset.mem_sdiff.mp (hx₁.2 he)).2⟩
      · rintro ⟨he | he, hneB⟩
        · exact (hneB (hx₁.1 he)).elim
        · exact he
    have h4 : x₂.2 = (x₂.1 ∪ x₂.2) \ B := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro he; exact ⟨Or.inr he, (Finset.mem_sdiff.mp (hx₂.2 he)).2⟩
      · rintro ⟨he | he, hneB⟩
        · exact (hneB (hx₂.1 he)).elim
        · exact he
    exact Prod.ext (by rw [h1, h2, heq]) (by rw [h3, h4, heq])
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_powerset] at hT
    refine ⟨(T ∩ B, T \ B), ?_, by ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto⟩
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.sdiff_subset_sdiff hT (Subset.refl B)⟩
  · intro x hx
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hx
    have hxd : Disjoint x.1 x.2 := hdisj.mono hx.1 hx.2
    have hcu : (x.1 ∪ x.2).card = x.1.card + x.2.card := Finset.card_union_of_disjoint hxd
    have hle1 : x.1.card ≤ B.card := Finset.card_le_card hx.1
    have hle2 : x.2.card ≤ (S \ B).card := Finset.card_le_card hx.2
    have hsub : S.card - (x.1 ∪ x.2).card = (B.card - x.1.card) + ((S \ B).card - x.2.card) := by
      omega
    unfold bernoulliWeight
    rw [hsub, hcu, pow_add, pow_add]
    ring

/-- Marginalization: an event depending only on `T \ F₀` has the same probability on `S` and `S \ F₀`. -/
theorem powersetProb_sdiff_eq {α : Type*} [DecidableEq α] (S F₀ : Finset α) (hF₀ : F₀ ⊆ S)
    (p : ℝ) (E : Finset α → Prop) :
    powersetProb S p (fun T => E (T \ F₀)) = powersetProb (S \ F₀) p E := by
  unfold powersetProb
  rw [powersetExp_split S F₀ hF₀ p]
  have hinner : ∀ U ∈ F₀.powerset,
      powersetExp (S \ F₀) p (fun V => if E ((U ∪ V) \ F₀) then (1 : ℝ) else 0)
        = powersetExp (S \ F₀) p (fun V => if E V then (1 : ℝ) else 0) := by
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
  rw [Finset.sum_congr rfl fun U hU => by rw [hinner U hU], ← Finset.sum_mul,
    sum_bernoulliWeight F₀ p, one_mul]

/-- **Restoring forced-absent edges increases the probability of any increasing event:**
If `E` is monotone on `S.powerset` and `F₀ ⊆ S`, then `P_{S \ F₀}(E) ≤ P_S(E)`. -/
theorem powersetProb_sdiff_le_of_increasing {α : Type*} [DecidableEq α] (S F₀ : Finset α)
    (hF₀ : F₀ ⊆ S) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {E : Finset α → Prop}
    (hE : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset, T₁ ⊆ T₂ → E T₁ → E T₂) :
    powersetProb (S \ F₀) p E ≤ powersetProb S p E := by
  rw [← powersetProb_sdiff_eq S F₀ hF₀ p E]
  refine powersetProb_mono hp0 hp1 fun T hT hEs => ?_
  exact hE (T \ F₀) (Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hT)))
    T hT Finset.sdiff_subset hEs

/-- Exact conditioning on `Disjoint T B`: restricting `T` to avoid `B ⊆ S` multiplies by `(1 - p)^|B|`. -/
theorem powersetProb_disjoint_and {α : Type*} [DecidableEq α] (S B : Finset α) (hB : B ⊆ S)
    (p : ℝ) (E : Finset α → Prop) :
    powersetProb S p (fun T => Disjoint T B ∧ E T)
      = (1 - p) ^ B.card * powersetProb (S \ B) p E := by
  unfold powersetProb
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
    have hne : U.Nonempty := Finset.ne_empty_iff_nonempty.mp hUne
    rcases hne with ⟨e, heU⟩
    refine mul_eq_zero_of_right _ ?_
    unfold powersetExp
    refine Finset.sum_eq_zero fun V _ => ?_
    have hnd : ¬ Disjoint (U ∪ V) B := fun hd =>
      Finset.disjoint_left.mp hd (Finset.mem_union_left V heU) (hUsub heU)
    simp [hnd]
  · intro hmem
    exact (hmem (Finset.empty_mem_powerset B)).elim

theorem powersetProb_disjoint {α : Type*} [DecidableEq α] (S B : Finset α) (hB : B ⊆ S) (p : ℝ) :
    powersetProb S p (fun T => Disjoint T B) = (1 - p) ^ B.card := by
  have h := powersetProb_disjoint_and S B hB p (fun _ => True)
  simp only [and_true] at h
  rw [h, powersetProb_univ, mul_one]

/-! ### Part 2: Unconditional Finite Janson Inequality (Lower & Upper) -/

/-- **Harris–FKG Lower Bound (Product Form):**
For any finite family `ℬ` of subsets of `S`,
`∏_{B ∈ ℬ} (1 - (1 - p)^|B|) ≤ P_S(∀ B ∈ ℬ, ¬ Disjoint T B)`. -/
theorem janson_lower_prod {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ℬ : Finset (Finset α)) (hℬ : ∀ B ∈ ℬ, B ⊆ S) :
    ∏ B ∈ ℬ, (1 - (1 - p) ^ B.card)
      ≤ powersetProb S p (fun T => ∀ B ∈ ℬ, ¬ Disjoint T B) := by
  induction ℬ using Finset.induction_on with
  | empty =>
    simp [powersetProb_univ]
  | @insert B₀ ℬ' hnot ih =>
    rw [Finset.prod_insert hnot]
    have hB₀ : B₀ ⊆ S := hℬ B₀ (Finset.mem_insert_self B₀ ℬ')
    have hℬ' : ∀ B ∈ ℬ', B ⊆ S := fun B hB => hℬ B (Finset.mem_insert_of_mem hB)
    have h1 : powersetProb S p (fun T => ¬ Disjoint T B₀) = 1 - (1 - p) ^ B₀.card := by
      rw [powersetProb_compl, powersetProb_disjoint S B₀ hB₀ p]
    have hfkg := powersetProb_harris_increasing S hp0 hp1
      (A := fun T => ¬ Disjoint T B₀)
      (B := fun T => ∀ B ∈ ℬ', ¬ Disjoint T B)
      (fun T₁ _ T₂ _ hsub hnd hd => hnd (hd.mono_left hsub))
      (fun T₁ _ T₂ _ hsub hall B hB hd => hall B hB (hd.mono_left hsub))
    have heq : powersetProb S p (fun T => ¬ Disjoint T B₀ ∧ ∀ B ∈ ℬ', ¬ Disjoint T B)
        = powersetProb S p (fun T => ∀ B ∈ insert B₀ ℬ', ¬ Disjoint T B) := by
      refine powersetProb_congr fun T _ => ?_
      simp [Finset.mem_insert]
    rw [heq] at hfkg
    have hnonneg : 0 ≤ 1 - (1 - p) ^ B₀.card := by
      have h1p0 : 0 ≤ 1 - p := by linarith
      have h1p1 : 1 - p ≤ 1 := by linarith
      have hpow : (1 - p) ^ B₀.card ≤ 1 := pow_le_one₀ h1p0 h1p1
      linarith
    calc
      (1 - (1 - p) ^ B₀.card) * ∏ B ∈ ℬ', (1 - (1 - p) ^ B.card)
          ≤ (1 - (1 - p) ^ B₀.card) * powersetProb S p (fun T => ∀ B ∈ ℬ', ¬ Disjoint T B) :=
            mul_le_mul_of_nonneg_left (ih hℬ') hnonneg
      _ = powersetProb S p (fun T => ¬ Disjoint T B₀) *
            powersetProb S p (fun T => ∀ B ∈ ℬ', ¬ Disjoint T B) := by rw [h1]
      _ ≤ powersetProb S p (fun T => ∀ B ∈ insert B₀ ℬ', ¬ Disjoint T B) := hfkg

/-- **Harris–FKG Exponential Lower Bound:**
If `(1 - p)^|B| ≤ 1 / 2` for every `B ∈ ℬ`, then
`exp(-μ - ∑_{B ∈ ℬ} ((1 - p)^|B|)^2) ≤ P_S(∀ B ∈ ℬ, ¬ Disjoint T B)`. -/
theorem janson_lower_exp {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ℬ : Finset (Finset α)) (hℬ : ∀ B ∈ ℬ, B ⊆ S)
    (hsmall : ∀ B ∈ ℬ, (1 - p) ^ B.card ≤ 1 / 2) :
    Real.exp (-(∑ B ∈ ℬ, (1 - p) ^ B.card) - ∑ B ∈ ℬ, ((1 - p) ^ B.card) ^ 2)
      ≤ powersetProb S p (fun T => ∀ B ∈ ℬ, ¬ Disjoint T B) := by
  refine le_trans ?_ (janson_lower_prod S hp0 hp1 ℬ hℬ)
  have hpt : ∀ B ∈ ℬ,
      Real.exp (-((1 - p) ^ B.card) - ((1 - p) ^ B.card) ^ 2) ≤ 1 - (1 - p) ^ B.card := by
    intro B hB
    set x := (1 - p) ^ B.card
    have hx0 : 0 ≤ x := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    have hx12 : x ≤ 1 / 2 := hsmall B hB
    have h1mx_pos : 0 < 1 - x := by linarith
    have hlog := le_log_one_sub_quad hx0 hx12
    rw [← Real.exp_log h1mx_pos]
    exact Real.exp_le_exp.mpr hlog
  have hsum : -(∑ B ∈ ℬ, (1 - p) ^ B.card) - ∑ B ∈ ℬ, ((1 - p) ^ B.card) ^ 2
      = ∑ B ∈ ℬ, (-((1 - p) ^ B.card) - ((1 - p) ^ B.card) ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hsum, Real.exp_sum]
  clear hℬ hsmall hsum
  induction ℬ using Finset.induction_on with
  | empty => simp
  | @insert B₀ ℬ' hnot ih =>
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot]
    have h1 := hpt B₀ (Finset.mem_insert_self B₀ ℬ')
    have h2 := ih (fun B hB => hpt B (Finset.mem_insert_of_mem hB))
    have hnn1 : 0 ≤ Real.exp (-((1 - p) ^ B₀.card) - ((1 - p) ^ B₀.card) ^ 2) :=
      (Real.exp_pos _).le
    have hnn2 : 0 ≤ ∏ B ∈ ℬ', Real.exp (-((1 - p) ^ B.card) - ((1 - p) ^ B.card) ^ 2) :=
      Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have hnn3 : 0 ≤ 1 - (1 - p) ^ B₀.card := le_trans hnn1 h1
    exact mul_le_mul h1 h2 hnn2 hnn3

/-- Single-step induction inequality for Janson's upper bound (Boppana–Spencer via Harris–FKG):
for any `B₀ ⊆ S` and `ℬ'`,
`P_S(¬ Disjoint T B₀ ∧ ∀ B ∈ ℬ', ¬ Disjoint T B) ≤ exp(-P(E₀) + ∑_{B ∈ ℬ', ¬Disj B₀ B} P(E₀ ∧ E_B)) * P_S(∀ B ∈ ℬ', ¬ Disjoint T B)`. -/
theorem janson_upper_step {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (B₀ : Finset α) (hB₀ : B₀ ⊆ S)
    (ℬ' : Finset (Finset α)) (hℬ' : ∀ B ∈ ℬ', B ⊆ S) :
    powersetProb S p (fun T => ¬ Disjoint T B₀ ∧ ∀ B ∈ ℬ', ¬ Disjoint T B)
      ≤ Real.exp (-(1 - p) ^ B₀.card +
          ∑ B ∈ ℬ'.filter (fun B => ¬ Disjoint B₀ B), (1 - p) ^ (B₀ ∪ B).card)
        * powersetProb S p (fun T => ∀ B ∈ ℬ', ¬ Disjoint T B) := by
  let N := ℬ'.filter (fun B => ¬ Disjoint B₀ B)
  let R := ℬ'.filter (fun B => Disjoint B₀ B)
  let A : Finset α → Prop := fun T => ∀ B ∈ N, ¬ Disjoint T B
  let C : Finset α → Prop := fun T => ∀ B ∈ R, ¬ Disjoint T B
  have hAC_iff : ∀ T, (∀ B ∈ ℬ', ¬ Disjoint T B) ↔ (A T ∧ C T) := by
    intro T
    constructor
    · intro h
      exact ⟨fun B hB => h B (Finset.mem_filter.mp hB).1,
        fun B hB => h B (Finset.mem_filter.mp hB).1⟩
    · rintro ⟨hA, hC⟩ B hB
      by_cases hd : Disjoint B₀ B
      · exact hC B (Finset.mem_filter.mpr ⟨hB, hd⟩)
      · exact hA B (Finset.mem_filter.mpr ⟨hB, hd⟩)
  -- Step 1: Lower bound `P(Disjoint T B₀ ∧ A T ∧ C T)` via factorization + Harris-FKG on `S \ B₀`.
  have hsplit : powersetProb S p (fun T => Disjoint T B₀ ∧ (A T ∧ C T))
      = (1 - p) ^ B₀.card * powersetProb (S \ B₀) p (fun T => A T ∧ C T) :=
    powersetProb_disjoint_and S B₀ hB₀ p (fun T => A T ∧ C T)
  have hfkg : powersetProb (S \ B₀) p A * powersetProb (S \ B₀) p C
      ≤ powersetProb (S \ B₀) p (fun T => A T ∧ C T) :=
    powersetProb_harris_increasing (S \ B₀) hp0 hp1
      (fun T₁ _ T₂ _ hsub h1 B hB hd => h1 B hB (hd.mono_left hsub))
      (fun T₁ _ T₂ _ hsub h1 B hB hd => h1 B hB (hd.mono_left hsub))
  -- `C` depends only on edges outside `B₀`, so `P_{S \ B₀}(C) = P_S(C) ≥ P_S(A ∧ C)`.
  have hC_sdiff : powersetProb (S \ B₀) p C = powersetProb S p C := by
    rw [← powersetProb_sdiff_eq S B₀ hB₀ p C]
    refine powersetProb_congr fun T _ => ?_
    constructor
    · intro h B hB hd
      exact h B hB (hd.mono_left Finset.sdiff_subset)
    · intro h B hB hd
      have hdisj_B₀B : Disjoint B₀ B := (Finset.mem_filter.mp hB).2
      apply h B hB
      rw [Finset.disjoint_left]
      intro e heT heB
      have hneB₀ : e ∉ B₀ := fun heB₀ => Finset.disjoint_left.mp hdisj_B₀B heB₀ heB
      exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨heT, hneB₀⟩) heB
  have hC_ge : powersetProb S p (fun T => A T ∧ C T) ≤ powersetProb S p C :=
    powersetProb_mono hp0 hp1 fun _ _ h => h.2
  -- Union bound on `P_{S \ B₀}(¬ A)`:
  have hA_compl : powersetProb (S \ B₀) p (fun T => ¬ A T)
      ≤ ∑ B ∈ N, (1 - p) ^ (B \ B₀).card := by
    have hnotA : powersetProb (S \ B₀) p (fun T => ¬ A T)
        = powersetProb (S \ B₀) p (fun T => ∃ B ∈ N, Disjoint T B) := by
      refine powersetProb_congr fun T _ => ?_
      simp [A]
    rw [hnotA]
    refine le_trans (powersetProb_finset_exists_le hp0 hp1 N (fun B T => Disjoint T B)) ?_
    refine Finset.sum_le_sum fun B hB => ?_
    have hBsub : B ⊆ S := hℬ' B (Finset.mem_filter.mp hB).1
    have hBsdiff_sub : B \ B₀ ⊆ S \ B₀ := Finset.sdiff_subset_sdiff hBsub (Subset.refl B₀)
    have hdisj_eq : powersetProb (S \ B₀) p (fun T => Disjoint T B)
        = powersetProb (S \ B₀) p (fun T => Disjoint T (B \ B₀)) := by
      refine powersetProb_congr fun T hT => ?_
      have hTs : T ⊆ S \ B₀ := Finset.mem_powerset.mp hT
      constructor
      · intro hd; exact hd.mono_right Finset.sdiff_subset
      · intro hd
        rw [Finset.disjoint_left]
        intro e heT heB
        have hne : e ∉ B₀ := (Finset.mem_sdiff.mp (hTs heT)).2
        exact Finset.disjoint_left.mp hd heT (Finset.mem_sdiff.mpr ⟨heB, hne⟩)
    rw [hdisj_eq, powersetProb_disjoint (S \ B₀) (B \ B₀) hBsdiff_sub p]
  have hA_lo : 1 - ∑ B ∈ N, (1 - p) ^ (B \ B₀).card ≤ powersetProb (S \ B₀) p A := by
    have hc := powersetProb_compl (S \ B₀) p A
    linarith
  have h1p0 : 0 ≤ 1 - p := by linarith
  have hpow0 : 0 ≤ (1 - p) ^ B₀.card := pow_nonneg h1p0 _
  have hPAC0 : 0 ≤ powersetProb S p (fun T => A T ∧ C T) := powersetProb_nonneg hp0 hp1 _
  have hPA0 : 0 ≤ powersetProb (S \ B₀) p A := powersetProb_nonneg hp0 hp1 _
  -- Combine into lower bound on `P_S(Disjoint T B₀ ∧ A T ∧ C T)`:
  have hmul_sum :
      (1 - p) ^ B₀.card * (1 - ∑ B ∈ N, (1 - p) ^ (B \ B₀).card)
        = (1 - p) ^ B₀.card - ∑ B ∈ N, (1 - p) ^ (B₀ ∪ B).card := by
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← pow_add]
    congr 1
    have hdisj_u : Disjoint B₀ (B \ B₀) := Finset.disjoint_sdiff
    have hunion : B₀ ∪ (B \ B₀) = B₀ ∪ B := Finset.union_sdiff_self_eq_union
    rw [← Finset.card_union_of_disjoint hdisj_u, hunion]
  have hlower :
      ((1 - p) ^ B₀.card - ∑ B ∈ N, (1 - p) ^ (B₀ ∪ B).card)
        * powersetProb S p (fun T => A T ∧ C T)
        ≤ powersetProb S p (fun T => Disjoint T B₀ ∧ (A T ∧ C T)) := by
    rw [hsplit, ← hmul_sum]
    calc
      (1 - p) ^ B₀.card * (1 - ∑ B ∈ N, (1 - p) ^ (B \ B₀).card)
          * powersetProb S p (fun T => A T ∧ C T)
          ≤ (1 - p) ^ B₀.card * powersetProb (S \ B₀) p A
              * powersetProb S p (fun T => A T ∧ C T) := by
            apply mul_le_mul_of_nonneg_right _ hPAC0
            exact mul_le_mul_of_nonneg_left hA_lo hpow0
      _ ≤ (1 - p) ^ B₀.card * powersetProb (S \ B₀) p A * powersetProb (S \ B₀) p C := by
            rw [hC_sdiff]
            apply mul_le_mul_of_nonneg_left hC_ge (mul_nonneg hpow0 hPA0)
      _ = (1 - p) ^ B₀.card * (powersetProb (S \ B₀) p A * powersetProb (S \ B₀) p C) := by ring
      _ ≤ (1 - p) ^ B₀.card * powersetProb (S \ B₀) p (fun T => A T ∧ C T) :=
            mul_le_mul_of_nonneg_left hfkg hpow0
  -- Subtract from `P_S(A ∧ C)` and apply `1 + u ≤ exp u`!
  have hsum_eq := powersetProb_and_add_not S p (fun T => Disjoint T B₀) (fun T => A T ∧ C T)
  have hrew1 : powersetProb S p (fun T => ¬ Disjoint T B₀ ∧ ∀ B ∈ ℬ', ¬ Disjoint T B)
      = powersetProb S p (fun T => ¬ Disjoint T B₀ ∧ (A T ∧ C T)) :=
    powersetProb_congr fun T _ => by simp [hAC_iff]
  have hrew2 : powersetProb S p (fun T => ∀ B ∈ ℬ', ¬ Disjoint T B)
      = powersetProb S p (fun T => A T ∧ C T) :=
    powersetProb_congr fun T _ => hAC_iff T
  rw [hrew1, hrew2]
  set u := -(1 - p) ^ B₀.card + ∑ B ∈ N, (1 - p) ^ (B₀ ∪ B).card
  have h1u : 1 + u ≤ Real.exp u := by
    have := Real.add_one_le_exp u
    linarith
  have hstep : powersetProb S p (fun T => ¬ Disjoint T B₀ ∧ (A T ∧ C T))
      ≤ (1 + u) * powersetProb S p (fun T => A T ∧ C T) := by
    have : (1 + u) * powersetProb S p (fun T => A T ∧ C T)
        = powersetProb S p (fun T => A T ∧ C T)
          - ((1 - p) ^ B₀.card - ∑ B ∈ N, (1 - p) ^ (B₀ ∪ B).card)
            * powersetProb S p (fun T => A T ∧ C T) := by
      dsimp only [u]; ring
    linarith
  exact le_trans hstep (mul_le_mul_of_nonneg_right h1u hPAC0)

/-- Ordered-pair Janson dependency sum `Δ = ∑_{B₁ ≠ B₂, B₁ ∩ B₂ ≠ ∅} (1 - p)^{|B₁ ∪ B₂|}`. -/
noncomputable def jansonDelta {α : Type*} [DecidableEq α] (ℬ : Finset (Finset α)) (p : ℝ) : ℝ :=
  ∑ B₁ ∈ ℬ, ∑ B₂ ∈ ℬ.filter (fun B₂ => B₂ ≠ B₁ ∧ ¬ Disjoint B₁ B₂),
    (1 - p) ^ (B₁ ∪ B₂).card

/-- **Unconditional Finite Janson Inequality (Upper Bound):**
For ANY finite ground set `S`, ANY `p ∈ [0, 1]`, and ANY family `ℬ` of subsets of `S`:
`P_S(∀ B ∈ ℬ, ¬ Disjoint T B) ≤ exp(- ∑_{B ∈ ℬ} (1 - p)^|B| + jansonDelta ℬ p / 2)`. -/
theorem janson_upper_exp {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ℬ : Finset (Finset α)) (hℬ : ∀ B ∈ ℬ, B ⊆ S) :
    powersetProb S p (fun T => ∀ B ∈ ℬ, ¬ Disjoint T B)
      ≤ Real.exp (-(∑ B ∈ ℬ, (1 - p) ^ B.card) + jansonDelta ℬ p / 2) := by
  induction ℬ using Finset.induction_on with
  | empty =>
    simp [powersetProb_univ, jansonDelta]
  | @insert B₀ ℬ' hnot ih =>
    have hB₀ : B₀ ⊆ S := hℬ B₀ (Finset.mem_insert_self B₀ ℬ')
    have hℬ' : ∀ B ∈ ℬ', B ⊆ S := fun B hB => hℬ B (Finset.mem_insert_of_mem hB)
    have hstep := janson_upper_step S hp0 hp1 B₀ hB₀ ℬ' hℬ'
    have hih := ih hℬ'
    have hrew : powersetProb S p (fun T => ∀ B ∈ insert B₀ ℬ', ¬ Disjoint T B)
        = powersetProb S p (fun T => ¬ Disjoint T B₀ ∧ ∀ B ∈ ℬ', ¬ Disjoint T B) := by
      refine powersetProb_congr fun T _ => ?_
      simp [Finset.mem_insert]
    rw [hrew]
    -- Show `jansonDelta (insert B₀ ℬ') p = jansonDelta ℬ' p + 2 * ∑_{B ∈ ℬ', ¬Disj B₀ B} (1-p)^|B₀ ∪ B|`.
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
          rw [hfilt, Finset.sum_insert hnot_filt, ite_eq_left_iff.mpr (fun h => (h hnd).elim), Finset.union_comm B₁ B₀, add_comm]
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
      rw [hrest]
      ring
    calc
      powersetProb S p (fun T => ¬ Disjoint T B₀ ∧ ∀ B ∈ ℬ', ¬ Disjoint T B)
          ≤ Real.exp (-(1 - p) ^ B₀.card +
              ∑ B ∈ ℬ'.filter (fun B => ¬ Disjoint B₀ B), (1 - p) ^ (B₀ ∪ B).card)
            * powersetProb S p (fun T => ∀ B ∈ ℬ', ¬ Disjoint T B) := hstep
      _ ≤ Real.exp (-(1 - p) ^ B₀.card +
              ∑ B ∈ ℬ'.filter (fun B => ¬ Disjoint B₀ B), (1 - p) ^ (B₀ ∪ B).card)
            * Real.exp (-(∑ B ∈ ℬ', (1 - p) ^ B.card) + jansonDelta ℬ' p / 2) :=
            mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
      _ = Real.exp (-(∑ B ∈ insert B₀ ℬ', (1 - p) ^ B.card) + jansonDelta (insert B₀ ℬ') p / 2) := by
            rw [← Real.exp_add, Finset.sum_insert hnot, hdelta]
            congr 1; ring

/-- **Restored-Edges Janson Upper Bound (`139B` §6):**
After forcing any set `F₀ ⊆ S` of pairs absent, the probability of avoiding all `B ∈ ℬ`
is bounded above by the unconditioned Janson bound on `S`. -/
theorem janson_upper_sdiff_exp {α : Type*} [DecidableEq α] (S F₀ : Finset α) (hF₀ : F₀ ⊆ S)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ℬ : Finset (Finset α)) (hℬ : ∀ B ∈ ℬ, B ⊆ S) :
    powersetProb (S \ F₀) p (fun T => ∀ B ∈ ℬ, ¬ Disjoint T B)
      ≤ Real.exp (-(∑ B ∈ ℬ, (1 - p) ^ B.card) + jansonDelta ℬ p / 2) := by
  refine le_trans (powersetProb_sdiff_le_of_increasing S F₀ hF₀ hp0 hp1 ?_)
    (janson_upper_exp S hp0 hp1 ℬ hℬ)
  intro T₁ _ T₂ _ hsub h1 B hB hd
  exact h1 B hB (hd.mono_left hsub)

/-! ### Part 3: Fixed-Edge-Count Law `fixedCardProb` & Relative Transfer (`139B` §6) -/

/-- Uniform probability over `M`-element subsets of an arbitrary edge universe `U`. -/
noncomputable def fixedCardProb {α : Type*} (U : Finset α) (M : ℕ) (E : Finset α → Prop) : ℝ :=
  (((U.powersetCard M).filter E).card : ℝ) / (U.card.choose M : ℝ)

theorem fixedCardProb_nonneg {α : Type*} (U : Finset α) (M : ℕ) (E : Finset α → Prop) :
    0 ≤ fixedCardProb U M E := by
  unfold fixedCardProb; positivity

theorem fixedCardProb_le_one {α : Type*} (U : Finset α) (M : ℕ) (E : Finset α → Prop) :
    fixedCardProb U M E ≤ 1 := by
  unfold fixedCardProb
  by_cases h0 : (U.card.choose M : ℝ) = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : (0 : ℝ) < (U.card.choose M : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    rw [div_le_one hpos]
    have hle : ((U.powersetCard M).filter E).card ≤ (U.powersetCard M).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_powersetCard] at hle
    exact_mod_cast hle

theorem fixedCardProb_mono_event {α : Type*} (U : Finset α) (M : ℕ)
    {E₁ E₂ : Finset α → Prop} (h : ∀ T ∈ U.powersetCard M, E₁ T → E₂ T) :
    fixedCardProb U M E₁ ≤ fixedCardProb U M E₂ := by
  unfold fixedCardProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun T hT => by
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, h T hT.1 hT.2⟩)

theorem fixedCardProb_eq_one_of_forall {α : Type*} (U : Finset α) {M : ℕ}
    (hM : M ≤ U.card) {E : Finset α → Prop} (h : ∀ T ∈ U.powersetCard M, E T) :
    fixedCardProb U M E = 1 := by
  unfold fixedCardProb
  have hf : (U.powersetCard M).filter E = U.powersetCard M :=
    Finset.filter_true_of_mem h
  rw [hf, Finset.card_powersetCard]
  have hne : (U.card.choose M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hM).ne'
  exact div_self hne

theorem fixedCardProb_eq_zero_of_forall {α : Type*} (U : Finset α) (M : ℕ)
    {E : Finset α → Prop} (h : ∀ T ∈ U.powersetCard M, ¬ E T) :
    fixedCardProb U M E = 0 := by
  unfold fixedCardProb
  have hf : (U.powersetCard M).filter E = ∅ :=
    Finset.filter_false_of_mem h
  rw [hf]
  simp

theorem fixedCardProb_congr {α : Type*} (U : Finset α) (M : ℕ)
    {E₁ E₂ : Finset α → Prop} (h : ∀ T ∈ U.powersetCard M, E₁ T ↔ E₂ T) :
    fixedCardProb U M E₁ = fixedCardProb U M E₂ := by
  unfold fixedCardProb
  congr 1
  exact_mod_cast congrArg Finset.card (Finset.filter_congr h)

/-- **Exact Monotonicity of `fixedCardProb U M E` in `M` for Increasing Events:**
Proved by exact double-counting of pairs `(T, e)` with `|T| = M` and `e ∈ U \ T`. -/
theorem fixedCardProb_mono_card_step {α : Type*} [DecidableEq α] (U : Finset α) {M : ℕ}
    (hM : M + 1 ≤ U.card) {E : Finset α → Prop}
    (hE : ∀ T₁ ∈ U.powerset, ∀ T₂ ∈ U.powerset, T₁ ⊆ T₂ → E T₁ → E T₂) :
    fixedCardProb U M E ≤ fixedCardProb U (M + 1) E := by
  unfold fixedCardProb
  have hpos1 : (0 : ℝ) < (U.card.choose M : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos2 : (0 : ℝ) < (U.card.choose (M + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hM)
  rw [div_le_div_iff₀ hpos1 hpos2]
  -- Combinatorial double count: `(U.card - M) * |A_M| ≤ (M + 1) * |A_{M+1}|`.
  let AM := (U.powersetCard M).filter E
  let AM1 := (U.powersetCard (M + 1)).filter E
  let P := (AM.biUnion fun T => (U \ T).image fun e => (T, e))
  let Q := (AM1.biUnion fun T' => T'.image fun e => (T'.erase e, e))
  have hP_sub_Q : P ⊆ Q := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨T, hT, hpT⟩
    rw [Finset.mem_image] at hpT
    rcases hpT with ⟨e, he, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rw [Finset.mem_sdiff] at he
    have hT'sub : insert e T ⊆ U := Finset.insert_subset he.1 hT.1.1
    have hT'card : (insert e T).card = M + 1 := by
      rw [Finset.card_insert_of_notMem he.2, hT.1.2]
    have hT'E : E (insert e T) :=
      hE T (Finset.mem_powerset.mpr hT.1.1) (insert e T) (Finset.mem_powerset.mpr hT'sub)
        (Finset.subset_insert e T) hT.2
    rw [Finset.mem_biUnion]
    refine ⟨insert e T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hT'sub, hT'card⟩, hT'E⟩, ?_⟩
    rw [Finset.mem_image]
    exact ⟨e, Finset.mem_insert_self e T, by simp [Finset.erase_insert he.2]⟩
  have hcard_P : P.card = AM.card * (U.card - M) := by
    rw [Finset.card_biUnion]
    · have hconst : ∀ T ∈ AM, ((U \ T).image fun e => (T, e)).card = U.card - M := by
        intro T hT
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
        rw [Finset.card_sdiff_of_subset hT.1.1, hT.1.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    · intro T₁ _ T₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨e₁, _, rfl⟩
      rcases hp2 with ⟨e₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hcard_Q : Q.card ≤ AM1.card * (M + 1) := by
    refine le_trans (Finset.card_biUnion_le) ?_
    have hconst : ∀ T' ∈ AM1, (T'.image fun e => (T'.erase e, e)).card ≤ M + 1 := by
      intro T' hT'
      refine le_trans Finset.card_image_le ?_
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT'
      exact hT'.1.2.le
    calc
      ∑ T' ∈ AM1, (T'.image fun e => (T'.erase e, e)).card
          ≤ ∑ _T' ∈ AM1, (M + 1) := Finset.sum_le_sum hconst
      _ = AM1.card * (M + 1) := by simp
  have hnat_ineq : AM.card * (U.card - M) ≤ AM1.card * (M + 1) := by
    rw [← hcard_P]
    exact (Finset.card_le_card hP_sub_Q).trans hcard_Q
  -- Identity: `(M + 1) * C(U, M + 1) = (U - M) * C(U, M)`.
  have hbinom : (M + 1) * U.card.choose (M + 1) = (U.card - M) * U.card.choose M := by
    have h := Nat.add_one_mul_choose_eq U.card M
    have hsub : U.card - M = (U.card - M - 1) + 1 := by omega
    have h1 := Nat.choose_succ_right_eq U.card M
    -- `Nat.choose_succ_right_eq : C(n, k+1) * (k+1) = C(n, k) * (n - k)`
    linarith
  have hpos_UM : (0 : ℝ) < ((U.card - M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnat_r : (AM.card : ℝ) * ((U.card - M : ℕ) : ℝ) ≤ (AM1.card : ℝ) * ((M + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat_ineq
  have hbinom_r : ((M + 1 : ℕ) : ℝ) * (U.card.choose (M + 1) : ℝ)
      = ((U.card - M : ℕ) : ℝ) * (U.card.choose M : ℝ) := by
    exact_mod_cast hbinom
  nlinarith

theorem fixedCardProb_mono_card {α : Type*} [DecidableEq α] (U : Finset α) {M₁ M₂ : ℕ}
    (h12 : M₁ ≤ M₂) (h2U : M₂ ≤ U.card) {E : Finset α → Prop}
    (hE : ∀ T₁ ∈ U.powerset, ∀ T₂ ∈ U.powerset, T₁ ⊆ T₂ → E T₁ → E T₂) :
    fixedCardProb U M₁ E ≤ fixedCardProb U M₂ E := by
  induction M₂ with
  | zero =>
    have : M₁ = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    by_cases hlt : M₁ ≤ k
    · exact (ih hlt (by omega)).trans (fixedCardProb_mono_card_step U h2U hE)
    · have : M₁ = k + 1 := by omega
      subst this; exact le_rfl

/-- Exact Binomial mixture decomposition of `powersetProb U p E` into `fixedCardProb U j E`. -/
theorem powersetProb_eq_sum_fixedCardProb {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ)
    (E : Finset α → Prop) :
    powersetProb U p E
      = ∑ j ∈ Finset.range (U.card + 1), binomProb U.card p j * fixedCardProb U j E := by
  rw [powersetProb_eq_sum_filter]
  have hpart :
      ∑ T ∈ U.powerset.filter E, bernoulliWeight U p T
        = ∑ j ∈ Finset.range (U.card + 1),
            ∑ T ∈ (U.powerset.filter E).filter (fun T => T.card = j),
              bernoulliWeight U p T := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (U.card + 1))]
    intro T hT
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1))
  rw [hpart]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ U.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfilt : (U.powerset.filter E).filter (fun T => T.card = j)
      = (U.powersetCard j).filter E := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    tauto
  rw [hfilt]
  have hconst : ∀ T ∈ (U.powersetCard j).filter E,
      bernoulliWeight U p T = p ^ j * (1 - p) ^ (U.card - j) := by
    intro T hT
    have hcard : T.card = j := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
    simp [bernoulliWeight, hcard]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  unfold binomProb fixedCardProb
  have hch_ne : (U.card.choose j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hjle).ne'
  field_simp [hch_ne]

/-- Exact Binomial probability of `{|T| = j}` under `powersetProb U p`. -/
theorem powersetProb_card_eq {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ) (j : ℕ)
    (hj : j ≤ U.card) :
    powersetProb U p (fun T => T.card = j) = binomProb U.card p j := by
  rw [powersetProb_eq_sum_fixedCardProb]
  rw [Finset.sum_eq_single j]
  · rw [fixedCardProb_eq_one_of_forall U hj (fun T hT => (Finset.mem_powersetCard.mp hT).2), mul_one]
  · intro i _ hne
    rw [fixedCardProb_eq_zero_of_forall U i (fun T hT heq => hne ((Finset.mem_powersetCard.mp hT).2.symm.trans heq)),
      mul_zero]
  · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim

/-- Link between `gnmProb n M` and `fixedCardProb (edgePairs n) M`. -/
theorem fixedCardProb_edgePairs_eq_gnmProb {n M : ℕ} (P : SimpleGraph (Fin n) → Prop) :
    fixedCardProb (edgePairs n) M (fun E => P (graphOfFinset E)) = gnmProb n M P := by
  unfold fixedCardProb gnmProb
  rw [card_edgePairs]
  congr 1
  exact_mod_cast (Finset.card_bij (fun E _ => graphOfFinset E)
    (fun E hE => by
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hE
      simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        edgeFinset_graphOfFinset hE.1.1]
      exact ⟨hE.1.2, hE.2⟩)
    (fun E₁ hE₁ E₂ hE₂ heq => by
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hE₁ hE₂
      have h1 := edgeFinset_graphOfFinset hE₁.1.1
      have h2 := edgeFinset_graphOfFinset hE₂.1.1
      rw [← h1, ← h2, heq])
    (fun G hG => by
      simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hG
      exact ⟨G.edgeFinset,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨edgeFinset_subset_edgePairs G, hG.1⟩,
          by simpa [graphOfFinset_edgeFinset] using hG.2⟩,
        graphOfFinset_edgeFinset G⟩))

/-- Exact conditioning of `G(n, M)` on `Disjoint G.edgeFinset F₀`: the remaining `M` edges are
uniform over `M`-subsets of `edgePairs n \ F₀`. -/
theorem gnmProb_cond_disjoint_eq_fixedCardProb {n M : ℕ} {F₀ : Finset (Sym2 (Fin n))}
    (hF₀ : F₀ ⊆ edgePairs n) (P : SimpleGraph (Fin n) → Prop) :
    gnmProb n M (fun G => Disjoint G.edgeFinset F₀ ∧ P G)
      = gnmProb n M (fun G => Disjoint G.edgeFinset F₀)
        * fixedCardProb (edgePairs n \ F₀) M (fun E => P (graphOfFinset E)) := by
  have hdisj : gnmProb n M (fun G => Disjoint G.edgeFinset F₀)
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
  rw [hdisj]
  unfold gnmProb fixedCardProb
  by_cases hM : M ≤ (edgePairs n \ F₀).card
  · have hch_ne : ((edgePairs n \ F₀).card.choose M : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hM).ne'
    have hcard_eq :
        ∀ (d1 : DecidablePred (fun G : SimpleGraph (Fin n) => Disjoint G.edgeFinset F₀ ∧ P G))
          (d2 : DecidablePred (fun E : Finset (Sym2 (Fin n)) => P (graphOfFinset E))),
          ((@Finset.filter _ (fun G => Disjoint G.edgeFinset F₀ ∧ P G) d1 (graphsWithEdges n M)).card : ℝ)
            = ((@Finset.filter _ (fun E => P (graphOfFinset E)) d2 ((edgePairs n \ F₀).powersetCard M)).card : ℝ) := by
      intro d1 d2
      have hbij :
          (@Finset.filter _ (fun G => Disjoint G.edgeFinset F₀ ∧ P G) d1 (graphsWithEdges n M)).card
            = (@Finset.filter _ (fun E => P (graphOfFinset E)) d2 ((edgePairs n \ F₀).powersetCard M)).card := by
        refine Finset.card_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_
        · intro G hG
          simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hG
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨?_, hG.1⟩, by simpa [graphOfFinset_edgeFinset] using hG.2.2⟩
          intro e he
          exact Finset.mem_sdiff.mpr ⟨edgeFinset_subset_edgePairs G he,
            Finset.disjoint_left.mp hG.2.1 he⟩
        · intro G₁ _ G₂ _ heq
          exact SimpleGraph.edgeFinset_inj.mp heq
        · intro E hE
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hE
          have hEsub : E ⊆ edgePairs n := hE.1.1.trans Finset.sdiff_subset
          refine ⟨graphOfFinset E, ?_, edgeFinset_graphOfFinset hEsub⟩
          simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and,
            edgeFinset_graphOfFinset hEsub]
          exact ⟨hE.1.2, Finset.disjoint_sdiff.symm.mono_left hE.1.1, hE.2⟩
      exact_mod_cast hbij
    rw [hcard_eq _ _]
    field_simp [hch_ne]
  · have hch0 : ((edgePairs n \ F₀).card.choose M : ℝ) = 0 := by
      exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hM)
    have hfilt0 :
        ∀ (d1 : DecidablePred (fun G : SimpleGraph (Fin n) => Disjoint G.edgeFinset F₀ ∧ P G)),
          ((@Finset.filter _ (fun G => Disjoint G.edgeFinset F₀ ∧ P G) d1 (graphsWithEdges n M)).card : ℝ) = 0 := by
      intro d1
      have h0 : (@Finset.filter _ (fun G => Disjoint G.edgeFinset F₀ ∧ P G) d1 (graphsWithEdges n M)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro G hG
        simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hG
        have hsub : G.edgeFinset ⊆ edgePairs n \ F₀ := fun e he =>
          Finset.mem_sdiff.mpr ⟨edgeFinset_subset_edgePairs G he, Finset.disjoint_left.mp hG.2.1 he⟩
        have hle := Finset.card_le_card hsub
        rw [hG.1] at hle
        exact hM hle
      exact_mod_cast h0
    rw [hch0, hfilt0 _]; simp

/-! ### Part 4: Sub-Gaussian Chernoff Tails & Fixed-`M` Transfer (`139B` §6) -/

/-- Upper Chernoff bound for `|T|` under `powersetProb U p`. -/
theorem powersetProb_card_upper_chernoff {α : Type*} [DecidableEq α] (U : Finset α)
    {p θ u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : 0 < θ) :
    powersetProb U p (fun T => u ≤ (T.card : ℝ))
      ≤ Real.exp (-θ * u) * (1 - p + p * Real.exp θ) ^ U.card := by
  have h1 : Real.exp (θ * u) * powersetProb U p (fun T => u ≤ (T.card : ℝ))
      ≤ powersetExp U p (fun T => Real.exp (θ * (T.card : ℝ))) := by
    unfold powersetProb powersetExp
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ => ?_
    have hw := bernoulliWeight_nonneg U hp0 hp1 T
    by_cases h : u ≤ (T.card : ℝ)
    · simp only [h, ↓reduceIte, mul_one]
      have hexp : Real.exp (θ * u) ≤ Real.exp (θ * (T.card : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hθ.le)
      nlinarith
    · simp only [h, ↓reduceIte, mul_zero]
      exact mul_nonneg hw (Real.exp_pos _).le
  rw [powersetExp_exp_card] at h1
  have hpos := Real.exp_pos (θ * u)
  calc
    powersetProb U p (fun T => u ≤ (T.card : ℝ))
        = Real.exp (-θ * u) * (Real.exp (θ * u) * powersetProb U p (fun T => u ≤ (T.card : ℝ))) := by
          rw [← mul_assoc, ← Real.exp_add, show -θ * u + θ * u = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-θ * u) * (1 - p + p * Real.exp θ) ^ U.card :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- Lower Chernoff bound for `|T|` under `powersetProb U p`. -/
theorem powersetProb_card_lower_chernoff {α : Type*} [DecidableEq α] (U : Finset α)
    {p θ u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : 0 < θ) :
    powersetProb U p (fun T => (T.card : ℝ) ≤ u)
      ≤ Real.exp (θ * u) * (1 - p + p * Real.exp (-θ)) ^ U.card := by
  have h1 : Real.exp (-θ * u) * powersetProb U p (fun T => (T.card : ℝ) ≤ u)
      ≤ powersetExp U p (fun T => Real.exp ((-θ) * (T.card : ℝ))) := by
    unfold powersetProb powersetExp
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ => ?_
    have hw := bernoulliWeight_nonneg U hp0 hp1 T
    by_cases h : (T.card : ℝ) ≤ u
    · simp only [h, ↓reduceIte, mul_one]
      have hexp : Real.exp (-θ * u) ≤ Real.exp ((-θ) * (T.card : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      nlinarith
    · simp only [h, ↓reduceIte, mul_zero]
      exact mul_nonneg hw (Real.exp_pos _).le
  rw [powersetExp_exp_card] at h1
  calc
    powersetProb U p (fun T => (T.card : ℝ) ≤ u)
        = Real.exp (θ * u) * (Real.exp (-θ * u) * powersetProb U p (fun T => (T.card : ℝ) ≤ u)) := by
          rw [← mul_assoc, ← Real.exp_add, show θ * u + -θ * u = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (θ * u) * (1 - p + p * Real.exp (-θ)) ^ U.card :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- Elementary quadratic upper bound `exp θ ≤ 1 + θ + θ^2` for `0 ≤ θ ≤ 1`. -/
theorem exp_le_one_add_add_sq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.exp θ ≤ 1 + θ + θ ^ 2 := by
  have h := Real.exp_bound' h0 h1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h
  have hsq : θ ^ 3 ≤ θ ^ 2 := by nlinarith
  nlinarith

/-- Elementary quadratic upper bound `exp (-θ) ≤ 1 - θ + θ^2 / 2` for `0 ≤ θ`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {θ : ℝ} (h0 : 0 ≤ θ) :
    Real.exp (-θ) ≤ 1 - θ + θ ^ 2 / 2 := by
  -- Proof via derivative of `f(t) = 1 - t + t^2 / 2 - exp(-t)`: `f(0) = 0`, `f'(t) = -1 + t + exp(-t) ≥ 0`.
  have hf : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - t + t ^ 2 / 2 - Real.exp (-t) := by
    intro t ht
    let g : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
    have hderiv : ∀ x : ℝ, HasDerivAt g (-1 + x + Real.exp (-x)) x := fun x => by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have h3 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
        (hasDerivAt_id x).neg.exp
      have h4 := (h1.add h2).sub h3
      convert h4 using 1
      ring
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
      intro x _
      rw [(hderiv x).deriv]
      have := Real.add_one_le_exp (-x)
      linarith
    have h0le := hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) ht ht
    simpa [g] using h0le
  linarith [hf θ h0]

/-- **Sub-Gaussian Upper Tail for `Bin(|U|, p)`:**
For `0 < p ≤ 1` and `0 ≤ t ≤ U.card * p`,
`P(|T| ≥ U p + t) ≤ exp(- t^2 / (4 * U * p))`. -/
theorem powersetProb_card_upper_subgaussian {α : Type*} [DecidableEq α] (U : Finset α)
    {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht_le : t ≤ (U.card : ℝ) * p)
    (hU : 0 < U.card) :
    powersetProb U p (fun T => (U.card : ℝ) * p + t ≤ (T.card : ℝ))
      ≤ Real.exp (-(t ^ 2) / (4 * (U.card : ℝ) * p)) := by
  by_cases ht_eq : t = 0
  · subst ht_eq; simp [powersetProb_le_one hp0.le hp1]
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
  have hUp_pos : 0 < (U.card : ℝ) * p := by positivity
  set θ := t / (2 * (U.card : ℝ) * p)
  have hθ_pos : 0 < θ := by positivity
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [div_le_one (by positivity)]
    linarith
  have hch := powersetProb_card_upper_chernoff U hp0.le hp1 hθ_pos
    (u := (U.card : ℝ) * p + t)
  have hexp_b : 1 - p + p * Real.exp θ ≤ Real.exp (p * (θ + θ ^ 2)) := by
    have h1 := exp_le_one_add_add_sq hθ_pos.le hθ_le1
    have h2 : 1 - p + p * Real.exp θ ≤ 1 + p * (θ + θ ^ 2) := by nlinarith
    exact h2.trans (by linarith [Real.add_one_le_exp (p * (θ + θ ^ 2))])
  have hbase_nn : 0 ≤ 1 - p + p * Real.exp θ := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hpow_le : (1 - p + p * Real.exp θ) ^ U.card
      ≤ Real.exp ((U.card : ℝ) * (p * (θ + θ ^ 2))) := by
    calc
      (1 - p + p * Real.exp θ) ^ U.card
          ≤ (Real.exp (p * (θ + θ ^ 2))) ^ U.card := pow_le_pow_left₀ hbase_nn hexp_b _
      _ = Real.exp ((U.card : ℝ) * (p * (θ + θ ^ 2))) := by rw [← Real.exp_natCast_mul]
  calc
    powersetProb U p (fun T => (U.card : ℝ) * p + t ≤ (T.card : ℝ))
        ≤ Real.exp (-θ * ((U.card : ℝ) * p + t)) * Real.exp ((U.card : ℝ) * (p * (θ + θ ^ 2))) :=
          le_trans hch (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
    _ = Real.exp (-(t ^ 2) / (4 * (U.card : ℝ) * p)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [θ]
          field_simp [ne_of_gt hUp_pos, ne_of_gt hp0]
          ring

/-- **Sub-Gaussian Lower Tail for `Bin(|U|, p)`:**
For `0 < p ≤ 1` and `0 ≤ t`,
`P(|T| ≤ U p - t) ≤ exp(- t^2 / (2 * U * p))`. -/
theorem powersetProb_card_lower_subgaussian {α : Type*} [DecidableEq α] (U : Finset α)
    {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (hU : 0 < U.card) :
    powersetProb U p (fun T => (T.card : ℝ) ≤ (U.card : ℝ) * p - t)
      ≤ Real.exp (-(t ^ 2) / (2 * (U.card : ℝ) * p)) := by
  by_cases ht_eq : t = 0
  · subst ht_eq; simp [powersetProb_le_one hp0.le hp1]
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
  have hUp_pos : 0 < (U.card : ℝ) * p := by positivity
  set θ := t / ((U.card : ℝ) * p)
  have hθ_pos : 0 < θ := by positivity
  have hch := powersetProb_card_lower_chernoff U hp0.le hp1 hθ_pos
    (u := (U.card : ℝ) * p - t)
  have hexp_b : 1 - p + p * Real.exp (-θ) ≤ Real.exp (p * (-θ + θ ^ 2 / 2)) := by
    have h1 := exp_neg_le_one_sub_add_sq_div_two hθ_pos.le
    have h2 : 1 - p + p * Real.exp (-θ) ≤ 1 + p * (-θ + θ ^ 2 / 2) := by nlinarith
    exact h2.trans (by linarith [Real.add_one_le_exp (p * (-θ + θ ^ 2 / 2))])
  have hbase_nn : 0 ≤ 1 - p + p * Real.exp (-θ) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hpow_le : (1 - p + p * Real.exp (-θ)) ^ U.card
      ≤ Real.exp ((U.card : ℝ) * (p * (-θ + θ ^ 2 / 2))) := by
    calc
      (1 - p + p * Real.exp (-θ)) ^ U.card
          ≤ (Real.exp (p * (-θ + θ ^ 2 / 2))) ^ U.card := pow_le_pow_left₀ hbase_nn hexp_b _
      _ = Real.exp ((U.card : ℝ) * (p * (-θ + θ ^ 2 / 2))) := by rw [← Real.exp_natCast_mul]
  calc
    powersetProb U p (fun T => (T.card : ℝ) ≤ (U.card : ℝ) * p - t)
        ≤ Real.exp (θ * ((U.card : ℝ) * p - t)) * Real.exp ((U.card : ℝ) * (p * (-θ + θ ^ 2 / 2))) :=
          le_trans hch (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
    _ = Real.exp (-(t ^ 2) / (2 * (U.card : ℝ) * p)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [θ]
          field_simp [ne_of_gt hUp_pos, ne_of_gt hp0]
          ring

/-- **Fixed-`M` Upper Transfer (`139B` §6):**
For any increasing event `E` on `U.powerset` and any `p₊ ∈ [0, 1]`:
`P_{U, M}(E) * P_{U, p₊}(|T| ≥ M) ≤ P_{U, p₊}(E)`. -/
theorem fixedCardProb_mul_tail_le_powersetProb {α : Type*} [DecidableEq α] (U : Finset α)
    {M : ℕ} (_hM : M ≤ U.card) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E : Finset α → Prop}
    (hE : ∀ T₁ ∈ U.powerset, ∀ T₂ ∈ U.powerset, T₁ ⊆ T₂ → E T₁ → E T₂) :
    fixedCardProb U M E * powersetProb U p (fun T => M ≤ T.card)
      ≤ powersetProb U p E := by
  rw [powersetProb_eq_sum_fixedCardProb U p E,
    powersetProb_eq_sum_fixedCardProb U p (fun T => M ≤ T.card), Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjle : j ≤ U.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hbp := binomProb_nonneg (N := U.card) (j := j) hp0 hp1
  by_cases hMj : M ≤ j
  · rw [fixedCardProb_eq_one_of_forall U hjle (fun T hT => (Finset.mem_powersetCard.mp hT).2 ▸ hMj),
      mul_one, mul_comm (fixedCardProb U M E)]
    exact mul_le_mul_of_nonneg_left (fixedCardProb_mono_card U hMj hjle hE) hbp
  · rw [fixedCardProb_eq_zero_of_forall U j (fun T hT hge => hMj ((Finset.mem_powersetCard.mp hT).2 ▸ hge)),
      mul_zero, mul_zero]
    exact mul_nonneg hbp (fixedCardProb_nonneg U j E)

theorem fixedCardProb_le_of_powersetProb {α : Type*} [DecidableEq α] (U : Finset α)
    {M : ℕ} (hM : M ≤ U.card) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E : Finset α → Prop}
    (hE : ∀ T₁ ∈ U.powerset, ∀ T₂ ∈ U.powerset, T₁ ⊆ T₂ → E T₁ → E T₂)
    (htail : 0 < powersetProb U p (fun T => M ≤ T.card)) :
    fixedCardProb U M E
      ≤ powersetProb U p E / powersetProb U p (fun T => M ≤ T.card) := by
  rw [le_div_iff₀ htail]
  exact fixedCardProb_mul_tail_le_powersetProb U hM hp0 hp1 hE

/-- **Fixed-`M` Relative Lower Transfer (`139B` §6):**
For any increasing event `E`, any `p₋ ∈ [0, 1]`, any cutoff `M ≤ M_cut ≤ U.card`,
and any upper bound `g(j)` on `fixedCardProb U j E` for `M < j ≤ M_cut`:
`P_{U, p₋}(E) - ∑_{j ∈ (M, M_cut]} Bin(j) g(j) - P_{U, p₋}(|T| > M_cut) ≤ P_{U, M}(E)`. -/
theorem fixedCardProb_ge_of_powersetProb_relative {α : Type*} [DecidableEq α] (U : Finset α)
    {M M_cut : ℕ} (hMM : M ≤ M_cut) (hcut : M_cut ≤ U.card) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {E : Finset α → Prop}
    (hE : ∀ T₁ ∈ U.powerset, ∀ T₂ ∈ U.powerset, T₁ ⊆ T₂ → E T₁ → E T₂)
    (g : ℕ → ℝ) (hg : ∀ j, M < j → j ≤ M_cut → fixedCardProb U j E ≤ g j) :
    powersetProb U p E
      - (∑ j ∈ Finset.Ioc M M_cut, binomProb U.card p j * g j)
      - powersetProb U p (fun T => M_cut < T.card)
      ≤ fixedCardProb U M E := by
  have hdecomp := powersetProb_eq_sum_fixedCardProb U p E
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
  -- Split `range (U.card + 1)` into `j ≤ M`, `M < j ≤ M_cut`, `M_cut < j`.
  have hsplit :
      ∑ j ∈ Finset.range (U.card + 1), binomProb U.card p j * fixedCardProb U j E
        = (∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => j ≤ M),
            binomProb U.card p j * fixedCardProb U j E)
        + (∑ j ∈ Finset.Ioc M M_cut,
            binomProb U.card p j * fixedCardProb U j E)
        + (∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => M_cut < j),
            binomProb U.card p j * fixedCardProb U j E) := by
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
  -- Bound each of the 3 pieces:
  have hpart1 :
      ∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => j ≤ M),
          binomProb U.card p j * fixedCardProb U j E
        ≤ fixedCardProb U M E := by
    calc
      ∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => j ≤ M),
          binomProb U.card p j * fixedCardProb U j E
          ≤ ∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => j ≤ M),
              binomProb U.card p j * fixedCardProb U M E := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjle : j ≤ M := (Finset.mem_filter.mp hj).2
            exact mul_le_mul_of_nonneg_left
              (fixedCardProb_mono_card U hjle (hMM.trans hcut) hE) (binomProb_nonneg hp0 hp1)
      _ = (∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => j ≤ M), binomProb U.card p j)
            * fixedCardProb U M E := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * fixedCardProb U M E := by
            refine mul_le_mul_of_nonneg_right ?_ (fixedCardProb_nonneg U M E)
            have hsum1 : ∑ j ∈ Finset.range (U.card + 1), binomProb U.card p j = 1 := by
              have h := powersetProb_eq_sum_fixedCardProb U p (fun _ => True)
              rw [powersetProb_univ] at h
              rw [h]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [fixedCardProb_eq_one_of_forall U hjle (fun _ _ => trivial), mul_one]
            rw [← hsum1]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun j _ _ => binomProb_nonneg hp0 hp1
      _ = fixedCardProb U M E := one_mul _
  have hpart2 :
      ∑ j ∈ Finset.Ioc M M_cut, binomProb U.card p j * fixedCardProb U j E
        ≤ ∑ j ∈ Finset.Ioc M M_cut, binomProb U.card p j * g j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hmem := Finset.mem_Ioc.mp hj
    exact mul_le_mul_of_nonneg_left (hg j hmem.1 hmem.2) (binomProb_nonneg hp0 hp1)
  have hpart3 :
      ∑ j ∈ (Finset.range (U.card + 1)).filter (fun j => M_cut < j),
          binomProb U.card p j * fixedCardProb U j E
        ≤ powersetProb U p (fun T => M_cut < T.card) := by
    rw [htail_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      binomProb U.card p j * fixedCardProb U j E
          ≤ binomProb U.card p j * 1 :=
            mul_le_mul_of_nonneg_left (fixedCardProb_le_one U j E) (binomProb_nonneg hp0 hp1)
      _ = binomProb U.card p j := mul_one _
  linarith

/-! ### Part 5: Independent-Set Janson Dependency Sum (`139B` (4)) -/

/-- The family of edge sets `indepEdges W` for all `a`-subsets `W ⊆ Fin n` excluding a forbidden
subfamily `F` (e.g., the already-exposed labels). -/
noncomputable def extraIndepEdgeFamily (n a : ℕ) (F : Finset (Finset (Fin n))) :
    Finset (Finset (Sym2 (Fin n))) :=
  ((Finset.univ.powersetCard a) \ F).image indepEdges

/-- For `a ≥ 2`, `indepEdges` is injective on `a`-subsets of `Fin n`. -/
theorem indepEdges_injOn_powersetCard {n a : ℕ} (ha : 2 ≤ a) :
    Set.InjOn (indepEdges (n := n)) ((Finset.univ.powersetCard a : Finset (Finset (Fin n))) : Set _) := by
  intro S₁ hS₁ S₂ hS₂ heq
  have hc₁ : S₁.card = a := (Finset.mem_powersetCard.mp hS₁).2
  have hc₂ : S₂.card = a := (Finset.mem_powersetCard.mp hS₂).2
  ext v
  constructor
  · intro hv
    have hne : (S₁.erase v).Nonempty := by
      have : 0 < (S₁.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
      exact Finset.card_pos.mp this
    rcases hne with ⟨w, hw⟩
    have hwS₁ : w ∈ S₁ := Finset.mem_of_mem_erase hw
    have hvw : v ≠ w := (Finset.ne_of_mem_erase hw).symm
    have hmem : s(v, w) ∈ indepEdges S₁ := by
      rw [mem_indepEdges_iff]
      refine ⟨by simpa [Sym2.mk_isDiag_iff] using hvw, fun u hu => ?_⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
    rw [heq, mem_indepEdges_iff] at hmem
    exact hmem.2 v (Sym2.mem_mk_left v w)
  · intro hv
    have hne : (S₂.erase v).Nonempty := by
      have : 0 < (S₂.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
      exact Finset.card_pos.mp this
    rcases hne with ⟨w, hw⟩
    have hwS₂ : w ∈ S₂ := Finset.mem_of_mem_erase hw
    have hvw : v ≠ w := (Finset.ne_of_mem_erase hw).symm
    have hmem : s(v, w) ∈ indepEdges S₂ := by
      rw [mem_indepEdges_iff]
      refine ⟨by simpa [Sym2.mk_isDiag_iff] using hvw, fun u hu => ?_⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
    rw [← heq, mem_indepEdges_iff] at hmem
    exact hmem.2 v (Sym2.mem_mk_left v w)

/-- Two `a`-sets `S₁, S₂` have `¬ Disjoint (indepEdges S₁) (indepEdges S₂)` iff `2 ≤ (S₁ ∩ S₂).card`. -/
theorem not_disjoint_indepEdges_iff {n : ℕ} (S₁ S₂ : Finset (Fin n)) :
    ¬ Disjoint (indepEdges S₁) (indepEdges S₂) ↔ 2 ≤ (S₁ ∩ S₂).card := by
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨e, he1, he2⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_indepEdges_iff] at he1 he2
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he1.1
      have hu1 : u ∈ S₁ := he1.2 u (Sym2.mem_mk_left u v)
      have hv1 : v ∈ S₁ := he1.2 v (Sym2.mem_mk_right u v)
      have hu2 : u ∈ S₂ := he2.2 u (Sym2.mem_mk_left u v)
      have hv2 : v ∈ S₂ := he2.2 v (Sym2.mem_mk_right u v)
      have hsub : ({u, v} : Finset (Fin n)) ⊆ S₁ ∩ S₂ := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨‹_›, ‹_›⟩
      have hcard : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
      exact hcard ▸ Finset.card_le_card hsub
  · intro h2
    rcases Finset.one_lt_card.mp (by omega : 1 < (S₁ ∩ S₂).card) with ⟨u, hu, v, hv, huv⟩
    rw [Finset.mem_inter] at hu hv
    refine ⟨s(u, v), ?_, ?_⟩
    · rw [mem_indepEdges_iff]
      refine ⟨by simpa [Sym2.mk_isDiag_iff] using huv, fun w hw => ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact hu.1; exact hv.1]
    · rw [mem_indepEdges_iff]
      refine ⟨by simpa [Sym2.mk_isDiag_iff] using huv, fun w hw => ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact hu.2; exact hv.2]

/-- Exact cardinality of `indepEdges S₁ ∪ indepEdges S₂` for `a`-sets intersecting in `r` vertices. -/
theorem card_union_indepEdges {n : ℕ} (S₁ S₂ : Finset (Fin n)) :
    (indepEdges S₁ ∪ indepEdges S₂).card
      = S₁.card.choose 2 + S₂.card.choose 2 - (S₁ ∩ S₂).card.choose 2 := by
  have hinter : indepEdges S₁ ∩ indepEdges S₂ = indepEdges (S₁ ∩ S₂) := by
    ext e
    simp only [Finset.mem_inter, mem_indepEdges_iff]
    constructor
    · rintro ⟨⟨hnd, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hnd, fun v hv => ⟨h1 v hv, h2 v hv⟩⟩
    · rintro ⟨hnd, h⟩
      exact ⟨⟨hnd, fun v hv => (h v hv).1⟩, ⟨hnd, fun v hv => (h v hv).2⟩⟩
  have h1 := Finset.card_union_add_card_inter (indepEdges S₁) (indepEdges S₂)
  rw [hinter, card_indepEdges, card_indepEdges, card_indepEdges] at h1
  omega

/-- Exact Janson `Δ` for all `a`-sets excluding `F` is bounded by the full overlap sum
`∑_{r=2}^{a-1} C(n, a) C(a, r) C(n - a, a - r) (1 - p)^(2 B_a - B_r)`. -/
theorem jansonDelta_extraIndepEdgeFamily_le {n a : ℕ} (ha : 2 ≤ a) {p : ℝ}
    (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset (Finset (Fin n))) :
    jansonDelta (extraIndepEdgeFamily n a F) p
      ≤ ∑ r ∈ Finset.Icc 2 (a - 1),
          (n.choose a : ℝ) * (a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ)
            * (1 - p) ^ (2 * a.choose 2 - r.choose 2) := by
  have h1p0 : 0 ≤ 1 - p := by linarith
  let 𝒰 := (Finset.univ.powersetCard a : Finset (Finset (Fin n)))
  let 𝒲 := 𝒰 \ F
  have h𝒲_sub : 𝒲 ⊆ 𝒰 := Finset.sdiff_subset
  have hinj : Set.InjOn (indepEdges (n := n)) (𝒲 : Set _) :=
    (indepEdges_injOn_powersetCard ha).mono (by exact_mod_cast h𝒲_sub)
  -- Pull `jansonDelta` back from `extraIndepEdgeFamily` to ordered pairs `(S₁, S₂) ∈ 𝒲 × 𝒲`.
  unfold jansonDelta extraIndepEdgeFamily
  rw [Finset.sum_image hinj]
  have hinner_le : ∀ S₁ ∈ 𝒲,
      ∑ B₂ ∈ (𝒲.image indepEdges).filter (fun B₂ => B₂ ≠ indepEdges S₁ ∧ ¬ Disjoint (indepEdges S₁) B₂),
          (1 - p) ^ (indepEdges S₁ ∪ B₂).card
        ≤ ∑ r ∈ Finset.Icc 2 (a - 1),
            (a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ)
              * (1 - p) ^ (2 * a.choose 2 - r.choose 2) := by
    intro S₁ hS₁
    have hS₁c : S₁.card = a := (Finset.mem_powersetCard.mp (h𝒲_sub hS₁)).2
    have hfilt_eq :
        (𝒲.image indepEdges).filter (fun B₂ => B₂ ≠ indepEdges S₁ ∧ ¬ Disjoint (indepEdges S₁) B₂)
          = (𝒲.filter (fun S₂ => S₂ ≠ S₁ ∧ 2 ≤ (S₁ ∩ S₂).card)).image indepEdges := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨S₂, hS₂, rfl⟩, hne, hnd⟩
        refine ⟨S₂, ⟨hS₂, fun heq => hne (by rw [heq]), (not_disjoint_indepEdges_iff S₁ S₂).mp hnd⟩, rfl⟩
      · rintro ⟨S₂, ⟨hS₂, hne, h2⟩, rfl⟩
        refine ⟨⟨S₂, hS₂, rfl⟩, fun heq => hne (hinj hS₂ hS₁ heq),
          (not_disjoint_indepEdges_iff S₁ S₂).mpr h2⟩
    rw [hfilt_eq, Finset.sum_image (hinj.mono (by exact_mod_cast Finset.filter_subset _ _))]
    have hsub_full :
        ∑ S₂ ∈ 𝒲.filter (fun S₂ => S₂ ≠ S₁ ∧ 2 ≤ (S₁ ∩ S₂).card),
            (1 - p) ^ (indepEdges S₁ ∪ indepEdges S₂).card
          ≤ ∑ S₂ ∈ 𝒰.filter (fun S₂ => S₂ ≠ S₁ ∧ 2 ≤ (S₁ ∩ S₂).card),
              (1 - p) ^ (indepEdges S₁ ∪ indepEdges S₂).card := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ h𝒲_sub) fun _ _ _ => pow_nonneg h1p0 _
    refine le_trans hsub_full ?_
    -- Fiber over `r = (S₁ ∩ S₂).card ∈ Icc 2 (a - 1)`.
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S₂ => (S₁ ∩ S₂).card) (t := Finset.Icc 2 (a - 1))]
    · refine Finset.sum_le_sum fun r hr => ?_
      have hterm : ∀ S₂ ∈ (𝒰.filter (fun S₂ => S₂ ≠ S₁ ∧ 2 ≤ (S₁ ∩ S₂).card)).filter
          (fun S₂ => (S₁ ∩ S₂).card = r),
          (1 - p) ^ (indepEdges S₁ ∪ indepEdges S₂).card
            = (1 - p) ^ (2 * a.choose 2 - r.choose 2) := by
        intro S₂ hS₂
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hS₂
        rw [card_union_indepEdges, hS₁c, hS₂.1.1.2, hS₂.2, two_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard_le :
          ((𝒰.filter (fun S₂ => S₂ ≠ S₁ ∧ 2 ≤ (S₁ ∩ S₂).card)).filter
            (fun S₂ => (S₁ ∩ S₂).card = r)).card
            ≤ a.choose r * (n - a).choose (a - r) := by
        have hsub' :
            (𝒰.filter (fun S₂ => S₂ ≠ S₁ ∧ 2 ≤ (S₁ ∩ S₂).card)).filter
              (fun S₂ => (S₁ ∩ S₂).card = r)
              ⊆ 𝒰.filter (fun S₂ => (S₁ ∩ S₂).card = r) := by
          intro S₂ hS₂
          rw [Finset.mem_filter, Finset.mem_filter] at hS₂
          exact Finset.mem_filter.mpr ⟨hS₂.1.1, hS₂.2⟩
        refine (Finset.card_le_card hsub').trans ?_
        have hcnt := card_powersetCard_inter_card_eq (n := n) (a := a) (ℓ := r) hS₁c
        have heq_f : 𝒰.filter (fun S₂ => (S₁ ∩ S₂).card = r)
            = (Finset.univ.powersetCard a).filter (fun S₂ => (S₁ ∩ S₂).card = r) := rfl
        rw [heq_f, hcnt]
      have hcard_r : (((𝒰.filter (fun S₂ => S₂ ≠ S₁ ∧ 2 ≤ (S₁ ∩ S₂).card)).filter
          (fun S₂ => (S₁ ∩ S₂).card = r)).card : ℝ)
          ≤ (a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ) := by
        exact_mod_cast hcard_le
      exact mul_le_mul_of_nonneg_right hcard_r (pow_nonneg h1p0 _)
    · intro S₂ hS₂
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS₂
      rw [Finset.mem_Icc]
      refine ⟨hS₂.2.2, ?_⟩
      have hle : (S₁ ∩ S₂).card ≤ a := by
        calc (S₁ ∩ S₂).card ≤ S₁.card := Finset.card_le_card Finset.inter_subset_left
          _ = a := hS₁c
      have hne_eq : (S₁ ∩ S₂).card ≠ a := by
        intro heq
        have hsub1 : S₁ ∩ S₂ = S₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hsub2 : S₁ ∩ S₂ = S₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hS₂.2.1 (hsub2.symm.trans hsub1)
      omega
  calc
    ∑ S₁ ∈ 𝒲, ∑ B₂ ∈ (𝒲.image indepEdges).filter (fun B₂ => B₂ ≠ indepEdges S₁ ∧ ¬ Disjoint (indepEdges S₁) B₂),
        (1 - p) ^ (indepEdges S₁ ∪ B₂).card
        ≤ ∑ _S₁ ∈ 𝒲, ∑ r ∈ Finset.Icc 2 (a - 1),
            (a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ)
              * (1 - p) ^ (2 * a.choose 2 - r.choose 2) := Finset.sum_le_sum hinner_le
    _ = (𝒲.card : ℝ) * ∑ r ∈ Finset.Icc 2 (a - 1),
          (a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ)
            * (1 - p) ^ (2 * a.choose 2 - r.choose 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n.choose a : ℝ) * ∑ r ∈ Finset.Icc 2 (a - 1),
          (a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ)
            * (1 - p) ^ (2 * a.choose 2 - r.choose 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun r _ => by positivity)
          have hcard_le : 𝒲.card ≤ n.choose a := by
            calc 𝒲.card ≤ 𝒰.card := Finset.card_le_card h𝒲_sub
              _ = n.choose a := by simp [𝒰]
          exact_mod_cast hcard_le
    _ = ∑ r ∈ Finset.Icc 2 (a - 1),
          (n.choose a : ℝ) * (a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ)
            * (1 - p) ^ (2 * a.choose 2 - r.choose 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring

/-- **Explicit Overlap-Pair Bound (`139B` (4)):**
Under standard independent-set scaling (`2 a ≤ n`, `a ≥ 6`, `0 < p ≤ 1/2`, and
`(a : ℝ)^2 * exp(q a / 3) ≤ (n : ℝ) / 4` with `q = -log(1 - p)`, and
`a * (n - a) * (1 - p)^(a - 1) ≤ C_top`), the full overlap sum satisfies:
`∑_{r=2}^{a-1} C(n, a) C(a, r) C(n - a, a - r) (1 - p)^(2 B_a - B_r)
  ≤ 8 * μ^2 * a^4 / n^2 * exp(q) + 4 * μ * a * n * (1 - p)^(a - 1)`
where `μ = C(n, a) * (1 - p)^(B_a)`. -/
theorem indepSet_overlap_sum_bound {n a : ℕ} {p : ℝ}
    (ha : 6 ≤ a) (h2a : 2 * a < n) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hstep_lo : ((a : ℝ) ^ 2 / ((n - 2 * a : ℕ) : ℝ)) * Real.exp (-Real.log (1 - p) * ((a : ℝ) / 3)) ≤ 1 / 4)
    (hstep_hi : (1 / ((a : ℝ) * (n : ℝ))) * Real.exp (-Real.log (1 - p) * (2 * (a : ℝ) / 3)) ≥ 4)
    (hmid : ∀ r : ℕ, a / 3 ≤ r → r ≤ 2 * a / 3 →
      ((a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ) / (n.choose a : ℝ))
        * Real.exp (-Real.log (1 - p) * (r.choose 2 : ℝ))
        ≤ (a : ℝ) ^ 4 / (n : ℝ) ^ 2) :
    ∑ r ∈ Finset.Icc 2 (a - 1),
        (n.choose a : ℝ) * (a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ)
          * (1 - p) ^ (2 * a.choose 2 - r.choose 2)
      ≤ 4 * ((n.choose a : ℝ) * (1 - p) ^ (a.choose 2)) ^ 2
            * ((a : ℝ) ^ 4 / ((n - 2 * a : ℕ) : ℝ) ^ 2) * Real.exp (-Real.log (1 - p))
        + 4 * ((n.choose a : ℝ) * (1 - p) ^ (a.choose 2))
            * (a : ℝ) * (n : ℝ) * (1 - p) ^ (a - 1)
        + (a : ℝ) * ((n.choose a : ℝ) * (1 - p) ^ (a.choose 2)) ^ 2
            * ((a : ℝ) ^ 4 / (n : ℝ) ^ 2) := by
  set q := -Real.log (1 - p)
  set μ := (n.choose a : ℝ) * (1 - p) ^ (a.choose 2)
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_le : 1 - p ≤ 1 := by linarith
  have hq_pos : 0 < q := by
    dsimp only [q]
    have : Real.log (1 - p) < 0 := Real.log_neg h1p_pos (by linarith)
    linarith
  have hna_pos : (0 : ℝ) < (n.choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hμ_nn : 0 ≤ μ := by positivity
  have hn2a_pos : (0 : ℝ) < ((n - 2 * a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2a_lt_n : 2 * a < n := h2a
  -- Define the exact term `f r = C(n, a) C(a, r) C(n - a, a - r) (1 - p)^(2 B_a - B_r)`.
  let f : ℕ → ℝ := fun r =>
    (n.choose a : ℝ) * (a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ)
      * (1 - p) ^ (2 * a.choose 2 - r.choose 2)
  -- Express `f r = μ^2 * (C(a, r) C(n - a, a - r) / C(n, a)) * exp(q * B_r)`.
  have hf_eq : ∀ r ≤ a,
      f r = μ ^ 2 * ((a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ) / (n.choose a : ℝ))
              * Real.exp (q * (r.choose 2 : ℝ)) := by
    intro r hr
    dsimp only [f, μ, q]
    have hBr_le : r.choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 hr
    have hexp : Real.exp (-Real.log (1 - p) * (r.choose 2 : ℝ))
        = ((1 - p) ^ (r.choose 2))⁻¹ := by
      rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1p_pos]
    rw [hexp, mul_pow, ← pow_mul, show a.choose 2 * 2 = 2 * a.choose 2 by ring]
    have hpow_split : (1 - p) ^ (2 * a.choose 2)
        = (1 - p) ^ (2 * a.choose 2 - r.choose 2) * (1 - p) ^ (r.choose 2) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow_split]
    field_simp [ne_of_gt hna_pos, ne_of_gt (pow_pos h1p_pos (r.choose 2))]
  -- Consecutive ratio `f (r + 1) / f r = ((a - r)^2 / ((r + 1) * (n - 2 a + r + 1))) * exp(q * r)`.
  have hf_ratio : ∀ r, r < a →
      f (r + 1) * (((r + 1 : ℕ) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ))
        = f r * (((a - r : ℕ) : ℝ) ^ 2 * Real.exp (q * (r : ℝ))) := by
    intro r hr
    dsimp only [f, q]
    have hch1 : (a.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)
        = (a.choose r : ℝ) * ((a - r : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq a r
    have hsub_ar : a - r = (a - (r + 1)) + 1 := by omega
    have hch2 : ((n - a).choose (a - r) : ℝ) * ((a - r : ℕ) : ℝ)
        = ((n - a).choose (a - (r + 1)) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ) := by
      have h := Nat.choose_succ_right_eq (n - a) (a - (r + 1))
      have h1 : (n - a) - (a - (r + 1)) = n - 2 * a + r + 1 := by omega
      rw [← hsub_ar, h1] at h
      exact_mod_cast h
    have hBr : (r + 1).choose 2 = r.choose 2 + r := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hBr_le : (r + 1).choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 (by omega)
    have hpow : (1 - p) ^ (2 * a.choose 2 - r.choose 2)
        = (1 - p) ^ (2 * a.choose 2 - (r + 1).choose 2) * (1 - p) ^ r := by
      rw [← pow_add]
      congr 1; omega
    have hexp : Real.exp (-Real.log (1 - p) * (r : ℝ)) = ((1 - p) ^ r)⁻¹ := by
      rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1p_pos]
    rw [hpow, hexp]
    have h1pr_ne : (1 - p) ^ r ≠ 0 := (pow_pos h1p_pos r).ne'
    have har_ne : ((a - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep1 : (a.choose (r + 1) : ℝ) * ((n - a).choose (a - (r + 1)) : ℝ)
        * (((r + 1 : ℕ) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ))
        = (a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ) * ((a - r : ℕ) : ℝ) ^ 2 := by
      have hmul :
          ((a.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ))
            * (((n - a).choose (a - (r + 1)) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ))
          = ((a.choose r : ℝ) * ((a - r : ℕ) : ℝ))
            * (((n - a).choose (a - r) : ℝ) * ((a - r : ℕ) : ℝ)) := by
        rw [hch1, ← hch2]
      linarith
    calc
      (n.choose a : ℝ) * (a.choose (r + 1) : ℝ) * ((n - a).choose (a - (r + 1)) : ℝ)
          * (1 - p) ^ (2 * a.choose 2 - (r + 1).choose 2)
          * (((r + 1 : ℕ) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ))
          = (n.choose a : ℝ) * (1 - p) ^ (2 * a.choose 2 - (r + 1).choose 2)
            * ((a.choose (r + 1) : ℝ) * ((n - a).choose (a - (r + 1)) : ℝ)
              * (((r + 1 : ℕ) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ))) := by ring
      _ = (n.choose a : ℝ) * (1 - p) ^ (2 * a.choose 2 - (r + 1).choose 2)
            * ((a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ) * ((a - r : ℕ) : ℝ) ^ 2) := by
          rw [hstep1]
      _ = (n.choose a : ℝ) * (a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ)
            * ((1 - p) ^ (2 * a.choose 2 - (r + 1).choose 2) * (1 - p) ^ r)
            * (((a - r : ℕ) : ℝ) ^ 2 * ((1 - p) ^ r)⁻¹) := by
          field_simp [h1pr_ne]
  -- Split `Icc 2 (a - 1)` into three intervals: `[2, a/3)`, `[a/3, 2a/3]`, `(2a/3, a-1]`.
  have hsplit_sum :
      ∑ r ∈ Finset.Icc 2 (a - 1), f r
        = (∑ r ∈ Finset.Ico 2 (a / 3), f r)
        + (∑ r ∈ Finset.Icc (a / 3) (2 * a / 3), f r)
        + (∑ r ∈ Finset.Ioc (2 * a / 3) (a - 1), f r) := by
    have h1 : Finset.Icc 2 (a - 1) = (Finset.Ico 2 (a / 3) ∪ Finset.Icc (a / 3) (2 * a / 3))
        ∪ Finset.Ioc (2 * a / 3) (a - 1) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Ico 2 (a / 3)) (Finset.Icc (a / 3) (2 * a / 3)) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
    have hd2 : Disjoint (Finset.Ico 2 (a / 3) ∪ Finset.Icc (a / 3) (2 * a / 3))
        (Finset.Ioc (2 * a / 3) (a - 1)) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [h1, Finset.sum_union hd2, Finset.sum_union hd1]
  rw [show (∑ r ∈ Finset.Icc 2 (a - 1),
        (n.choose a : ℝ) * (a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ)
          * (1 - p) ^ (2 * a.choose 2 - r.choose 2)) = ∑ r ∈ Finset.Icc 2 (a - 1), f r from rfl]
  rw [hsplit_sum]
  -- Bound 1: Low range `2 ≤ r < a / 3`, geometric ratio `≤ 1 / 4`.
  have hlow_step : ∀ r, r < a / 3 → f (r + 1) ≤ (1 / 4 : ℝ) * f r := by
    intro r hr
    have hr_lt : r < a := by omega
    have hden_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ) := by positivity
    have hden_ge : ((n - 2 * a : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 1 by omega)
      have h2 : ((n - 2 * a : ℕ) : ℝ) ≤ ((n - 2 * a + r + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show n - 2 * a ≤ n - 2 * a + r + 1 by omega)
      nlinarith
    have har_le : ((a - r : ℕ) : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
      have : ((a - r : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.sub_le a r
      nlinarith [Nat.cast_nonneg (α := ℝ) (a - r)]
    have hexp_le : Real.exp (q * (r : ℝ)) ≤ Real.exp (q * ((a : ℝ) / 3)) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hq_pos.le)
      have : 3 * r ≤ a := by omega
      have : (3 : ℝ) * (r : ℝ) ≤ (a : ℝ) := by exact_mod_cast this
      linarith
    have hfrac_le :
        ((a - r : ℕ) : ℝ) ^ 2 * Real.exp (q * (r : ℝ))
          ≤ (1 / 4 : ℝ) * (((r + 1 : ℕ) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ)) := by
      have hnum : ((a - r : ℕ) : ℝ) ^ 2 * Real.exp (q * (r : ℝ))
          ≤ (a : ℝ) ^ 2 * Real.exp (q * ((a : ℝ) / 3)) :=
        mul_le_mul har_le hexp_le (Real.exp_pos _).le (by positivity)
      have hst : (a : ℝ) ^ 2 * Real.exp (q * ((a : ℝ) / 3)) ≤ (1 / 4 : ℝ) * ((n - 2 * a : ℕ) : ℝ) := by
        have := (div_le_iff₀ hn2a_pos).mp (show ((a : ℝ) ^ 2 * Real.exp (q * ((a : ℝ) / 3))) / ((n - 2 * a : ℕ) : ℝ) ≤ 1 / 4 by
          simpa [div_mul_eq_mul_div, q] using hstep_lo)
        linarith
      nlinarith
    have hfr_nn : 0 ≤ f r := by dsimp only [f]; positivity
    have hmul := hf_ratio r hr_lt
    nlinarith
  have hlow_geom : ∀ k : ℕ, 2 + k < a / 3 → f (2 + k) ≤ (1 / 4 : ℝ) ^ k * f 2 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      calc
        f (2 + (k + 1)) = f ((2 + k) + 1) := by ring_nf
        _ ≤ (1 / 4 : ℝ) * f (2 + k) := hlow_step (2 + k) (by omega)
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k * f 2) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = (1 / 4 : ℝ) ^ (k + 1) * f 2 := by rw [pow_succ]; ring
  have hlow_sum : ∑ r ∈ Finset.Ico 2 (a / 3), f r ≤ 4 * f 2 := by
    have hbij : ∑ r ∈ Finset.Ico 2 (a / 3), f r = ∑ k ∈ Finset.range (a / 3 - 2), f (2 + k) := by
      refine Finset.sum_nbij (fun r => r - 2) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
      · intro r₁ h₁ r₂ h₂ heq
        rw [Finset.mem_coe, Finset.mem_Ico] at h₁ h₂; dsimp only at heq; omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨2 + k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro r hr
        rw [Finset.mem_Ico] at hr
        congr 1; omega
    rw [hbij]
    have h1 : ∑ k ∈ Finset.range (a / 3 - 2), f (2 + k)
        ≤ ∑ k ∈ Finset.range (a / 3 - 2), (1 / 4 : ℝ) ^ k * f 2 := by
      refine Finset.sum_le_sum fun k hk => hlow_geom k (by rw [Finset.mem_range] at hk; omega)
    rw [← Finset.sum_mul] at h1
    have hgeom : ∑ k ∈ Finset.range (a / 3 - 2), (1 / 4 : ℝ) ^ k ≤ 4 := by
      rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have hpos_p : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (a / 3 - 2) := by positivity
      have hrew : ((1 / 4 : ℝ) ^ (a / 3 - 2) - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (a / 3 - 2)) := by ring
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hgeom (by dsimp only [f]; positivity))
  -- Bound `f 2 ≤ μ^2 * (a^4 / (n - 2 a)^2) * exp(q)`.
  have hf2_le : f 2 ≤ μ ^ 2 * ((a : ℝ) ^ 4 / ((n - 2 * a : ℕ) : ℝ) ^ 2) * Real.exp q := by
    rw [hf_eq 2 (by omega)]
    have hB2 : (2 : ℕ).choose 2 = 1 := by decide
    rw [hB2, Nat.cast_one, mul_one]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg μ)) (Real.exp_pos q).le
    -- `C(a, 2) * C(n - a, a - 2) / C(n, a) ≤ a^4 / (n - 2 a)^2`.
    have h1 : (a.choose 2 : ℝ) ≤ (a : ℝ) ^ 2 := by
      rw [choose_two_cast]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    have h2 : ((n - a).choose (a - 2) : ℝ) / (n.choose a : ℝ)
        ≤ (a : ℝ) ^ 2 / ((n - 2 * a : ℕ) : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hna_pos (sq_pos_of_pos hn2a_pos)]
      -- `C(n - a, a - 2) * (n - 2 a)^2 ≤ C(n, a) * a^2` via `C(n, a) ≥ C(n - a, a - 2) * (n - 2 a)^2 / a^2`.
      -- Exact identity: `C(n, a) * a * (a - 1) = n * (n - 1) * C(n - 2, a - 2) ≥ (n - 2 a)^2 * C(n - a, a - 2)`!
      have hid : n.choose a * a * (a - 1) = n * (n - 1) * (n - 2).choose (a - 2) := by
        have hstep1 := Nat.add_one_mul_choose_eq (n - 1) (a - 1)
        have hstep2 := Nat.add_one_mul_choose_eq (n - 2) (a - 2)
        have ha1 : a - 1 + 1 = a := by omega
        have ha2 : a - 2 + 1 = a - 1 := by omega
        have hn1 : n - 1 + 1 = n := by omega
        have hn2 : n - 2 + 1 = n - 1 := by omega
        rw [ha1, hn1] at hstep1
        rw [ha2, hn2] at hstep2
        -- `hstep1 : n * C(n-1, a-1) = C(n, a) * a`, `hstep2 : (n-1) * C(n-2, a-2) = C(n-1, a-1) * (a-1)`
        calc
          n.choose a * a * (a - 1) = n * (n - 1).choose (a - 1) * (a - 1) := by rw [← hstep1]
          _ = n * ((n - 1).choose (a - 1) * (a - 1)) := by ring
          _ = n * ((n - 1) * (n - 2).choose (a - 2)) := by rw [← hstep2]
          _ = n * (n - 1) * (n - 2).choose (a - 2) := by ring
      have hmono_c : (n - a).choose (a - 2) ≤ (n - 2).choose (a - 2) :=
        Nat.choose_le_choose (a - 2) (by omega)
      have hnat_le : (n - a).choose (a - 2) * (n - 2 * a) ^ 2 ≤ n.choose a * a ^ 2 := by
        have hsq : (n - 2 * a) ^ 2 ≤ n * (n - 1) := by
          rw [sq]
          exact Nat.mul_le_mul (by omega) (by omega)
        have ha_sq : a * (a - 1) ≤ a ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left a (Nat.sub_le a 1)
        calc
          (n - a).choose (a - 2) * (n - 2 * a) ^ 2
              ≤ (n - 2).choose (a - 2) * (n * (n - 1)) := Nat.mul_le_mul hmono_c hsq
          _ = n * (n - 1) * (n - 2).choose (a - 2) := by ring
          _ = n.choose a * a * (a - 1) := hid.symm
          _ = n.choose a * (a * (a - 1)) := by ring
          _ ≤ n.choose a * a ^ 2 := Nat.mul_le_mul_left _ ha_sq
      rw [mul_comm ((a : ℝ) ^ 2)]
      exact_mod_cast hnat_le
    calc
      (a.choose 2 : ℝ) * ((n - a).choose (a - 2) : ℝ) / (n.choose a : ℝ)
          = (a.choose 2 : ℝ) * (((n - a).choose (a - 2) : ℝ) / (n.choose a : ℝ)) := by ring
      _ ≤ (a : ℝ) ^ 2 * ((a : ℝ) ^ 2 / ((n - 2 * a : ℕ) : ℝ) ^ 2) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (a : ℝ) ^ 4 / ((n - 2 * a : ℕ) : ℝ) ^ 2 := by ring
  -- Bound 2: Mid range `a / 3 ≤ r ≤ 2 * a / 3` using `hmid`.
  have hmid_sum : ∑ r ∈ Finset.Icc (a / 3) (2 * a / 3), f r
      ≤ (a : ℝ) * μ ^ 2 * ((a : ℝ) ^ 4 / (n : ℝ) ^ 2) := by
    calc
      ∑ r ∈ Finset.Icc (a / 3) (2 * a / 3), f r
          ≤ ∑ _r ∈ Finset.Icc (a / 3) (2 * a / 3), μ ^ 2 * ((a : ℝ) ^ 4 / (n : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hmem := Finset.mem_Icc.mp hr
            rw [hf_eq r (by omega), mul_assoc]
            exact mul_le_mul_of_nonneg_left (hmid r hmem.1 hmem.2) (sq_nonneg μ)
      _ = ((Finset.Icc (a / 3) (2 * a / 3)).card : ℝ) * (μ ^ 2 * ((a : ℝ) ^ 4 / (n : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (a : ℝ) * (μ ^ 2 * ((a : ℝ) ^ 4 / (n : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : (Finset.Icc (a / 3) (2 * a / 3)).card ≤ a := by
              rw [Nat.card_Icc]; omega
            exact_mod_cast hc
      _ = (a : ℝ) * μ ^ 2 * ((a : ℝ) ^ 4 / (n : ℝ) ^ 2) := by ring
  -- Bound 3: High range `2 * a / 3 < r ≤ a - 1`, backward geometric ratio `f r ≤ (1 / 4) * f (r + 1)`.
  have hhigh_step : ∀ r, 2 * a / 3 < r → r ≤ a - 2 → f r ≤ (1 / 4 : ℝ) * f (r + 1) := by
    intro r hr_lo hr_hi
    have hr_lt : r < a := by omega
    have h1_le_ar : (1 : ℝ) ≤ ((a - r : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((a - r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ a - r by omega)
      nlinarith
    have hden_le : ((r + 1 : ℕ) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ) ≤ (a : ℝ) * (n : ℝ) := by
      have h1 : ((r + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show r + 1 ≤ a by omega)
      have h2 : ((n - 2 * a + r + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show n - 2 * a + r + 1 ≤ n by omega)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hexp_ge : Real.exp (q * (2 * (a : ℝ) / 3)) ≤ Real.exp (q * (r : ℝ)) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hq_pos.le)
      have : 2 * a ≤ 3 * r := by omega
      have : (2 : ℝ) * (a : ℝ) ≤ (3 : ℝ) * (r : ℝ) := by exact_mod_cast this
      linarith
    have han_pos : (0 : ℝ) < (a : ℝ) * (n : ℝ) := by
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      positivity
    have h4_le : 4 * ((a : ℝ) * (n : ℝ)) ≤ Real.exp (q * (2 * (a : ℝ) / 3)) := by
      have h := hstep_hi
      rw [one_div_mul_eq_div, ge_iff_le, le_div_iff₀ han_pos] at h
      simpa [q] using h
    have hnum_ge : 4 * (((r + 1 : ℕ) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ))
        ≤ ((a - r : ℕ) : ℝ) ^ 2 * Real.exp (q * (r : ℝ)) := by
      calc
        4 * (((r + 1 : ℕ) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ))
            ≤ 4 * ((a : ℝ) * (n : ℝ)) := by linarith
        _ ≤ Real.exp (q * (2 * (a : ℝ) / 3)) := h4_le
        _ ≤ Real.exp (q * (r : ℝ)) := hexp_ge
        _ = 1 * Real.exp (q * (r : ℝ)) := (one_mul _).symm
        _ ≤ ((a - r : ℕ) : ℝ) ^ 2 * Real.exp (q * (r : ℝ)) :=
            mul_le_mul_of_nonneg_right h1_le_ar (Real.exp_pos _).le
    have hfr_nn : 0 ≤ f r := by dsimp only [f]; positivity
    have hfr1_nn : 0 ≤ f (r + 1) := by dsimp only [f]; positivity
    have hden_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ) := by positivity
    have hmul := hf_ratio r hr_lt
    have hkey : 4 * f r * (((r + 1 : ℕ) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ))
        ≤ f (r + 1) * (((r + 1 : ℕ) : ℝ) * ((n - 2 * a + r + 1 : ℕ) : ℝ)) := by
      rw [hmul]
      nlinarith
    have h4 : 4 * f r ≤ f (r + 1) := le_of_mul_le_mul_right hkey hden_pos
    linarith
  have hhigh_geom : ∀ k : ℕ, 2 * a / 3 < a - 1 - k → f (a - 1 - k) ≤ (1 / 4 : ℝ) ^ k * f (a - 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hsucc : a - 1 - (k + 1) + 1 = a - 1 - k := by omega
      calc
        f (a - 1 - (k + 1))
            ≤ (1 / 4 : ℝ) * f (a - 1 - (k + 1) + 1) := hhigh_step (a - 1 - (k + 1)) hk (by omega)
        _ = (1 / 4 : ℝ) * f (a - 1 - k) := by rw [hsucc]
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k * f (a - 1)) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = (1 / 4 : ℝ) ^ (k + 1) * f (a - 1) := by rw [pow_succ]; ring
  have hhigh_sum : ∑ r ∈ Finset.Ioc (2 * a / 3) (a - 1), f r ≤ 4 * f (a - 1) := by
    have hbij : ∑ r ∈ Finset.Ioc (2 * a / 3) (a - 1), f r
        = ∑ k ∈ Finset.range (a - 1 - 2 * a / 3), f (a - 1 - k) := by
      refine Finset.sum_nbij (fun r => a - 1 - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ioc] at hr; rw [Finset.mem_range]; omega
      · intro r₁ h₁ r₂ h₂ heq
        rw [Finset.mem_coe, Finset.mem_Ioc] at h₁ h₂; dsimp only at heq; omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨a - 1 - k, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro r hr
        rw [Finset.mem_Ioc] at hr
        congr 1; omega
    rw [hbij]
    have h1 : ∑ k ∈ Finset.range (a - 1 - 2 * a / 3), f (a - 1 - k)
        ≤ ∑ k ∈ Finset.range (a - 1 - 2 * a / 3), (1 / 4 : ℝ) ^ k * f (a - 1) := by
      refine Finset.sum_le_sum fun k hk => hhigh_geom k (by rw [Finset.mem_range] at hk; omega)
    rw [← Finset.sum_mul] at h1
    have hgeom : ∑ k ∈ Finset.range (a - 1 - 2 * a / 3), (1 / 4 : ℝ) ^ k ≤ 4 := by
      rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have hpos_p : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (a - 1 - 2 * a / 3) := by positivity
      have hrew : ((1 / 4 : ℝ) ^ (a - 1 - 2 * a / 3) - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (a - 1 - 2 * a / 3)) := by ring
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hgeom (by dsimp only [f]; positivity))
  -- Bound `f (a - 1) ≤ μ * a * n * (1 - p)^(a - 1)`.
  have hfa1_le : f (a - 1) ≤ μ * (a : ℝ) * (n : ℝ) * (1 - p) ^ (a - 1) := by
    dsimp only [f, μ]
    have hsub1 : a - (a - 1) = 1 := by omega
    have hca : a.choose (a - 1) = a := by
      rw [← Nat.choose_symm (by omega : a - 1 ≤ a), hsub1, Nat.choose_one_right]
    have hcn : (n - a).choose (a - (a - 1)) = n - a := by
      rw [hsub1, Nat.choose_one_right]
    have hB : 2 * a.choose 2 - (a - 1).choose 2 = a.choose 2 + (a - 1) := by
      have hstep : a.choose 2 = (a - 1).choose 2 + (a - 1) := by
        have h1 : (a - 1 + 1).choose 2 = (a - 1).choose 1 + (a - 1).choose 2 :=
          Nat.choose_succ_succ (a - 1) 1
        have ha1 : a - 1 + 1 = a := by omega
        rw [ha1, Nat.choose_one_right] at h1
        omega
      omega
    rw [hca, hcn, hB, pow_add]
    have hna_le : ((n - a : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n a
    have hfac_nn : 0 ≤ (n.choose a : ℝ) * (a : ℝ) * (1 - p) ^ (a.choose 2) * (1 - p) ^ (a - 1) := by
      positivity
    calc
      (n.choose a : ℝ) * (a : ℝ) * ((n - a : ℕ) : ℝ) * ((1 - p) ^ (a.choose 2) * (1 - p) ^ (a - 1))
          = ((n.choose a : ℝ) * (a : ℝ) * (1 - p) ^ (a.choose 2) * (1 - p) ^ (a - 1)) * ((n - a : ℕ) : ℝ) := by ring
      _ ≤ ((n.choose a : ℝ) * (a : ℝ) * (1 - p) ^ (a.choose 2) * (1 - p) ^ (a - 1)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hna_le hfac_nn
      _ = (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) * (a : ℝ) * (n : ℝ) * (1 - p) ^ (a - 1) := by ring
  linarith [hlow_sum, hf2_le, hmid_sum, hhigh_sum, hfa1_le]


/-! ### Part 4: Fixed-`M` Forbidden-Pair Log-Probability `(8)` (`139B` §4) -/

/-- Exact falling-factorial product identity for hypergeometric avoidance probability:
`(U - F).choose M / U.choose M = ∏_{t=0}^{F-1} (1 - M / (U - t))` for `M + F ≤ U`. -/
theorem choose_sub_div_choose_eq_prod {U F M : ℕ} (h : M + F ≤ U) :
    (((U - F).choose M : ℝ)) / (U.choose M : ℝ)
      = ∏ t ∈ Finset.range F, (1 - (M : ℝ) / ((U - t : ℕ) : ℝ)) := by
  induction F with
  | zero =>
    have hne : (U.choose M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : M ≤ U)).ne'
    simp [div_self hne]
  | succ F ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hch1 : (U - F).choose M * (U - F - M) = (U - F) * (U - (F + 1)).choose M := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show M ≤ U - F by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show M ≤ U - (F + 1) by omega)
      have hsub1 : U - F = (U - (F + 1)) + 1 := by omega
      have hsub2 : U - F - M = (U - (F + 1) - M) + 1 := by omega
      have hfac1 : (U - F).factorial = (U - F) * (U - (F + 1)).factorial := by
        conv_lhs => rw [hsub1, Nat.factorial_succ, ← hsub1]
      have hfac2 : (U - F - M).factorial = (U - F - M) * (U - (F + 1) - M).factorial := by
        conv_lhs => rw [hsub2, Nat.factorial_succ, ← hsub2]
      have hpos : 0 < M.factorial * (U - (F + 1) - M).factorial :=
        Nat.mul_pos (Nat.factorial_pos M) (Nat.factorial_pos _)
      have hmul : (U - F).choose M * (U - F - M) * (M.factorial * (U - (F + 1) - M).factorial)
          = (U - F) * (U - (F + 1)).choose M * (M.factorial * (U - (F + 1) - M).factorial) := by
        calc
          (U - F).choose M * (U - F - M) * (M.factorial * (U - (F + 1) - M).factorial)
              = (U - F).choose M * M.factorial * ((U - F - M) * (U - (F + 1) - M).factorial) := by ring
          _ = (U - F).choose M * M.factorial * (U - F - M).factorial := by rw [← hfac2]
          _ = (U - F).factorial := h1
          _ = (U - F) * (U - (F + 1)).factorial := hfac1
          _ = (U - F) * ((U - (F + 1)).choose M * M.factorial * (U - (F + 1) - M).factorial) := by rw [← h2]
          _ = (U - F) * (U - (F + 1)).choose M * (M.factorial * (U - (F + 1) - M).factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    have hUF_pos : (0 : ℝ) < ((U - F : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hUch_ne : (U.choose M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hch1_r : ((U - F).choose M : ℝ) * (((U - F : ℕ) : ℝ) - (M : ℝ))
        = ((U - F : ℕ) : ℝ) * ((U - (F + 1)).choose M : ℝ) := by
      have hcast : ((U - F - M : ℕ) : ℝ) = ((U - F : ℕ) : ℝ) - (M : ℝ) :=
        Nat.cast_sub (by omega)
      rw [← hcast]
      exact_mod_cast hch1
    field_simp [hUF_pos.ne', hUch_ne]
    linarith [hch1_r]

/-- **Fixed-`M` Forbidden-Pair Log-Probability Bounds (`139B` (8)):**
For `U ≥ 4`, `F ≤ U / 4`, `M ≤ U / 2` (so `p_U = M / U ≤ 1 / 2`, `q_U = -log(1 - p_U)`):
`log (C(U - F, M) / C(U, M))` satisfies BOTH:
- Upper bound: `≤ -q_U * F - (p_U / (1 - p_U)) * (F * (F - 1) / (2 * U))`
- Lower bound: `≥ -q_U * F - (p_U / (1 - p_U)) * (F^2 / (2 * U)) - 8 * p_U * F^3 / U^2`. -/
theorem v3_log_fixedM_avoid_bounds {U F M : ℕ}
    (hU : 4 ≤ U) (hF : 4 * F ≤ U) (hM : 2 * M ≤ U) :
    let pU : ℝ := (M : ℝ) / (U : ℝ)
    let qU : ℝ := -Real.log (1 - pU)
    (-qU * (F : ℝ) - (pU / (1 - pU)) * ((F : ℝ) ^ 2 / (2 * (U : ℝ)))
        - 8 * pU * (F : ℝ) ^ 3 / (U : ℝ) ^ 2
      ≤ Real.log (((U - F).choose M : ℝ) / (U.choose M : ℝ))
    ∧ Real.log (((U - F).choose M : ℝ) / (U.choose M : ℝ))
      ≤ -qU * (F : ℝ) - (pU / (1 - pU)) * ((F : ℝ) * ((F : ℝ) - 1) / (2 * (U : ℝ)))) := by
  intro pU qU
  have hMF : M + F ≤ U := by omega
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpU_nn : 0 ≤ pU := by dsimp only [pU]; positivity
  have hpU_le : pU ≤ 1 / 2 := by
    dsimp only [pU]; rw [div_le_iff₀ hU_pos]
    have : (2 : ℝ) * (M : ℝ) ≤ (U : ℝ) := by exact_mod_cast hM
    linarith
  have h1mpU_ge : 1 / 2 ≤ 1 - pU := by linarith
  have h1mpU_pos : 0 < 1 - pU := by linarith
  rw [choose_sub_div_choose_eq_prod hMF]
  have hfac_pos : ∀ t ∈ Finset.range F, 0 < 1 - (M : ℝ) / ((U - t : ℕ) : ℝ) := by
    intro t ht
    have htF : t < F := Finset.mem_range.mp ht
    have hUt_pos : (0 : ℝ) < ((U - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_lt : (M : ℝ) < ((U - t : ℕ) : ℝ) := by exact_mod_cast (show M < U - t by omega)
    rw [sub_pos, div_lt_one hUt_pos]
    exact hM_lt
  rw [Real.log_prod fun t ht => (hfac_pos t ht).ne']
  have hterm_id : ∀ t ∈ Finset.range F,
      Real.log (1 - (M : ℝ) / ((U - t : ℕ) : ℝ))
        = -qU + Real.log (1 - pU * (t : ℝ) / ((1 - pU) * ((U - t : ℕ) : ℝ))) := by
    intro t ht
    have htF : t < F := Finset.mem_range.mp ht
    have hUt_pos : (0 : ℝ) < ((U - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hUt_cast : ((U - t : ℕ) : ℝ) = (U : ℝ) - (t : ℝ) := Nat.cast_sub (by omega)
    have hprod_eq :
        1 - (M : ℝ) / ((U - t : ℕ) : ℝ)
          = (1 - pU) * (1 - pU * (t : ℝ) / ((1 - pU) * ((U - t : ℕ) : ℝ))) := by
      dsimp only [pU]
      have hUt_ne : ((U - t : ℕ) : ℝ) ≠ 0 := hUt_pos.ne'
      have h1mp_ne : (1 - (M : ℝ) / (U : ℝ)) ≠ 0 := h1mpU_pos.ne'
      have hUM_ne : (U : ℝ) - (M : ℝ) ≠ 0 := by
        have : (2 : ℝ) * (M : ℝ) ≤ (U : ℝ) := by exact_mod_cast hM
        linarith
      rw [hUt_cast] at hUt_ne ⊢
      field_simp [hUt_ne, hU_pos.ne', h1mp_ne, hUM_ne]
      ring
    have h2_pos : 0 < 1 - pU * (t : ℝ) / ((1 - pU) * ((U - t : ℕ) : ℝ)) := by
      have hp := hfac_pos t ht
      rw [hprod_eq] at hp
      exact pos_of_mul_pos_right hp h1mpU_pos.le
    rw [hprod_eq, Real.log_mul h1mpU_pos.ne' h2_pos.ne']
    dsimp only [qU]; ring
  rw [Finset.sum_congr rfl hterm_id, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hsum_t : ∑ t ∈ Finset.range F, (t : ℝ) = (F : ℝ) * ((F : ℝ) - 1) / 2 := by
    have hnat := Finset.sum_range_id F
    have hr : (∑ t ∈ Finset.range F, (t : ℝ)) = ((F * (F - 1) / 2 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, hnat]
    rw [hr]
    have heven : 2 ∣ F * (F - 1) := (Nat.even_mul_pred_self F).two_dvd
    have hcast_div : ((F * (F - 1) / 2 : ℕ) : ℝ) = ((F * (F - 1) : ℕ) : ℝ) / 2 :=
      Nat.cast_div heven (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)
    rw [hcast_div, Nat.cast_mul]
    cases F with
    | zero => simp
    | succ k => rw [Nat.cast_sub (by omega : 1 ≤ k + 1), Nat.cast_one]
  have hx_bounds : ∀ t ∈ Finset.range F,
      let xt := pU * (t : ℝ) / ((1 - pU) * ((U - t : ℕ) : ℝ))
      pU * (t : ℝ) / ((1 - pU) * (U : ℝ)) ≤ xt
      ∧ xt ≤ 1 / 2
      ∧ xt ≤ pU * (t : ℝ) / ((1 - pU) * (U : ℝ)) + 4 * pU * (t : ℝ) ^ 2 / (U : ℝ) ^ 2
      ∧ xt ^ 2 ≤ 4 * pU * (t : ℝ) ^ 2 / (U : ℝ) ^ 2 := by
    intro t ht xt
    have htF : t < F := Finset.mem_range.mp ht
    have hUt_pos : (0 : ℝ) < ((U - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hUt_le : ((U - t : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast Nat.sub_le U t
    have hUt_ge : (3 / 4 : ℝ) * (U : ℝ) ≤ ((U - t : ℕ) : ℝ) := by
      have h1 : 4 * (U - t) ≥ 3 * U := by omega
      have h2 : (3 : ℝ) * (U : ℝ) ≤ (4 : ℝ) * ((U - t : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have ht_le : (t : ℝ) ≤ (U : ℝ) / 4 := by
      have : (4 : ℝ) * (t : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 4 * t ≤ U by omega)
      linarith
    have h1 : pU * (t : ℝ) / ((1 - pU) * (U : ℝ)) ≤ xt := by
      dsimp only [xt]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hUt_le h1mpU_pos.le)
    have h2 : xt ≤ 1 / 2 := by
      dsimp only [xt]
      rw [div_le_iff₀ (by positivity)]
      have : pU * (t : ℝ) ≤ (1 / 2) * ((U : ℝ) / 4) := by nlinarith
      have : (1 - pU) * ((U - t : ℕ) : ℝ) ≥ (1 / 2) * ((3 / 4) * (U : ℝ)) := by nlinarith
      nlinarith
    have hUt_cast : ((U - t : ℕ) : ℝ) = (U : ℝ) - (t : ℝ) := Nat.cast_sub (by omega)
    have h3 : xt ≤ pU * (t : ℝ) / ((1 - pU) * (U : ℝ)) + 4 * pU * (t : ℝ) ^ 2 / (U : ℝ) ^ 2 := by
      have hdiff : xt - pU * (t : ℝ) / ((1 - pU) * (U : ℝ))
          = pU * (t : ℝ) ^ 2 / ((1 - pU) * (U : ℝ) * ((U - t : ℕ) : ℝ)) := by
        dsimp only [xt]
        field_simp [h1mpU_pos.ne', hU_pos.ne', hUt_pos.ne']
        rw [hUt_cast]; ring
      have hden_ge : (1 / 4 : ℝ) * (U : ℝ) ^ 2 ≤ (1 - pU) * (U : ℝ) * ((U - t : ℕ) : ℝ) := by
        nlinarith [mul_nonneg h1mpU_pos.le hU_pos.le]
      have hfrac : pU * (t : ℝ) ^ 2 / ((1 - pU) * (U : ℝ) * ((U - t : ℕ) : ℝ))
          ≤ 4 * pU * (t : ℝ) ^ 2 / (U : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hU_pos)]
        nlinarith [mul_nonneg hpU_nn (sq_nonneg (t : ℝ))]
      linarith
    have h4 : xt ^ 2 ≤ 4 * pU * (t : ℝ) ^ 2 / (U : ℝ) ^ 2 := by
      dsimp only [xt]
      rw [div_pow, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hU_pos)]
      have hden_ge : (9 / 64 : ℝ) * (U : ℝ) ^ 2 ≤ ((1 - pU) * ((U - t : ℕ) : ℝ)) ^ 2 := by
        have hprod : (3 / 8 : ℝ) * (U : ℝ) ≤ (1 - pU) * ((U - t : ℕ) : ℝ) := by nlinarith
        nlinarith
      have hpU_sq : pU ^ 2 ≤ (1 / 2) * pU := by nlinarith
      have hnum : (pU * (t : ℝ)) ^ 2 * (U : ℝ) ^ 2 ≤ (1 / 2) * pU * (t : ℝ) ^ 2 * (U : ℝ) ^ 2 := by
        rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg (t : ℝ)) (sq_nonneg (U : ℝ))]
      nlinarith [mul_nonneg hpU_nn (sq_nonneg (t : ℝ)), sq_nonneg (U : ℝ)]
    exact ⟨h1, h2, h3, h4⟩
  constructor
  · have hsum_lo :
        ∑ t ∈ Finset.range F,
            (-(pU * (t : ℝ) / ((1 - pU) * (U : ℝ))) - 8 * pU * (t : ℝ) ^ 2 / (U : ℝ) ^ 2)
          ≤ ∑ t ∈ Finset.range F,
              Real.log (1 - pU * (t : ℝ) / ((1 - pU) * ((U - t : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have hb := hx_bounds t ht
      have hxt_nn : 0 ≤ pU * (t : ℝ) / ((1 - pU) * ((U - t : ℕ) : ℝ)) := by
        have : 0 < ((U - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := Finset.mem_range.mp ht; omega)
        positivity
      dsimp only at hb
      have hlog := le_log_one_sub_quad hxt_nn hb.2.1
      have h8 : 8 * pU * (t : ℝ) ^ 2 / (U : ℝ) ^ 2
          = 4 * pU * (t : ℝ) ^ 2 / (U : ℝ) ^ 2 + 4 * pU * (t : ℝ) ^ 2 / (U : ℝ) ^ 2 := by ring
      linarith only [hlog, hb.2.2.1, hb.2.2.2, h8]
    have hsum_t2_le : ∑ t ∈ Finset.range F, (t : ℝ) ^ 2 ≤ (F : ℝ) ^ 3 := by
      calc
        ∑ t ∈ Finset.range F, (t : ℝ) ^ 2
            ≤ ∑ _t ∈ Finset.range F, (F : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun t ht => ?_
              have hlt : (t : ℝ) ≤ (F : ℝ) := by exact_mod_cast (Finset.mem_range.mp ht).le
              nlinarith [Nat.cast_nonneg (α := ℝ) t]
        _ = (F : ℝ) ^ 3 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have heval :
        ∑ t ∈ Finset.range F,
            (-(pU * (t : ℝ) / ((1 - pU) * (U : ℝ))) - 8 * pU * (t : ℝ) ^ 2 / (U : ℝ) ^ 2)
          = -(pU / (1 - pU)) * ((F : ℝ) * ((F : ℝ) - 1) / (2 * (U : ℝ)))
            - (8 * pU / (U : ℝ) ^ 2) * ∑ t ∈ Finset.range F, (t : ℝ) ^ 2 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ t ∈ Finset.range F, pU * (t : ℝ) / ((1 - pU) * (U : ℝ))
          = (pU / ((1 - pU) * (U : ℝ))) * ∑ t ∈ Finset.range F, (t : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      have h2 : ∑ t ∈ Finset.range F, 8 * pU * (t : ℝ) ^ 2 / (U : ℝ) ^ 2
          = (8 * pU / (U : ℝ) ^ 2) * ∑ t ∈ Finset.range F, (t : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      rw [Finset.sum_neg_distrib, h1, h2, hsum_t]
      field_simp [h1mpU_pos.ne', hU_pos.ne']
    have hff : (F : ℝ) * ((F : ℝ) - 1) / (2 * (U : ℝ)) ≤ (F : ℝ) ^ 2 / (2 * (U : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) F]
    have hcoeff_nn : 0 ≤ pU / (1 - pU) := div_nonneg hpU_nn h1mpU_pos.le
    have h8_nn : 0 ≤ 8 * pU / (U : ℝ) ^ 2 := by positivity
    have hbound1 : (8 * pU / (U : ℝ) ^ 2) * ∑ t ∈ Finset.range F, (t : ℝ) ^ 2
        ≤ 8 * pU * (F : ℝ) ^ 3 / (U : ℝ) ^ 2 := by
      calc
        (8 * pU / (U : ℝ) ^ 2) * ∑ t ∈ Finset.range F, (t : ℝ) ^ 2
            ≤ (8 * pU / (U : ℝ) ^ 2) * (F : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hsum_t2_le h8_nn
        _ = 8 * pU * (F : ℝ) ^ 3 / (U : ℝ) ^ 2 := by ring
    nlinarith [hsum_lo, heval, mul_le_mul_of_nonneg_left hff hcoeff_nn, hbound1]
  · have hsum_hi :
        ∑ t ∈ Finset.range F, Real.log (1 - pU * (t : ℝ) / ((1 - pU) * ((U - t : ℕ) : ℝ)))
          ≤ ∑ t ∈ Finset.range F, -(pU * (t : ℝ) / ((1 - pU) * (U : ℝ))) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have hb := hx_bounds t ht
      have hlog := log_one_sub_le (by linarith [hb.2.1] : pU * (t : ℝ) / ((1 - pU) * ((U - t : ℕ) : ℝ)) < 1)
      linarith [hb.1]
    have heval :
        ∑ t ∈ Finset.range F, -(pU * (t : ℝ) / ((1 - pU) * (U : ℝ)))
          = -(pU / (1 - pU)) * ((F : ℝ) * ((F : ℝ) - 1) / (2 * (U : ℝ))) := by
      rw [Finset.sum_neg_distrib]
      have h1 : ∑ t ∈ Finset.range F, pU * (t : ℝ) / ((1 - pU) * (U : ℝ))
          = (pU / ((1 - pU) * (U : ℝ))) * ∑ t ∈ Finset.range F, (t : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      rw [h1, hsum_t]
      field_simp [h1mpU_pos.ne', hU_pos.ne']
    linarith [hsum_hi, heval]


/-! ### Part 1: General-Universe Fixed-`M` Pair Kernel `(12)` & Near-Equality Bound -/

/-- Exact avoidance probability on an arbitrary finite universe `U`:
`fixedCardProb U M (fun E => Disjoint E F) = C(|U| - |F|, M) / C(|U|, M)` for `F ⊆ U`. -/
theorem fixedCardProb_disjoint_eq {α : Type*} [DecidableEq α] (U F : Finset α) (hF : F ⊆ U) (M : ℕ) :
    fixedCardProb U M (fun E => Disjoint E F)
      = ((U.card - F.card).choose M : ℝ) / (U.card.choose M : ℝ) := by
  unfold fixedCardProb
  congr 1
  have hcard_sdiff : (U \ F).card = U.card - F.card := Finset.card_sdiff_of_subset hF
  rw [← hcard_sdiff, ← Finset.card_powersetCard]
  have hcard : ∀ (d : DecidablePred (fun E : Finset α => Disjoint E F)),
      (@Finset.filter _ (fun E => Disjoint E F) d (U.powersetCard M)).card = ((U \ F).powersetCard M).card := by
    intro d
    refine congrArg Finset.card ?_
    ext E
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hEU, hEc⟩, hdisj⟩
      exact ⟨fun e he => Finset.mem_sdiff.mpr ⟨hEU he, Finset.disjoint_left.mp hdisj he⟩, hEc⟩
    · rintro ⟨hEs, hEc⟩
      exact ⟨⟨hEs.trans Finset.sdiff_subset, hEc⟩, Finset.disjoint_sdiff.symm.mono_left hEs⟩
  exact_mod_cast hcard _

/-- **Exact Sampling-Without-Replacement Conditional Bound (`139B` §8):**
For any `F₁, F₂ ⊆ U` with `M + (F₁ ∪ F₂).card ≤ U.card`:
`P_{U, M}(Disjoint E (F₁ ∪ F₂)) / P_{U, M}(Disjoint E F₁) ≤ (1 - M / |U|)^{|F₂ \ F₁|}`
with ZERO error term! -/
theorem v3_fixedCardProb_cond_new_le {α : Type*} [DecidableEq α] (U F₁ F₂ : Finset α)
    (hF₁ : F₁ ⊆ U) (hF₂ : F₂ ⊆ U) {M : ℕ} (hMU : M + (F₁ ∪ F₂).card ≤ U.card) :
    fixedCardProb U M (fun E => Disjoint E (F₁ ∪ F₂))
        / fixedCardProb U M (fun E => Disjoint E F₁)
      ≤ (1 - (M : ℝ) / (U.card : ℝ)) ^ (F₂ \ F₁).card := by
  have hU_sub : F₁ ∪ F₂ ⊆ U := Finset.union_subset hF₁ hF₂
  rw [fixedCardProb_disjoint_eq U (F₁ ∪ F₂) hU_sub M,
    fixedCardProb_disjoint_eq U F₁ hF₁ M]
  have hcard_u : (F₁ ∪ F₂).card = F₁.card + (F₂ \ F₁).card := by
    have h1 : F₁ ∪ (F₂ \ F₁) = F₁ ∪ F₂ := Finset.union_sdiff_self_eq_union
    rw [← h1, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hUch_ne : (U.card.choose M : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hratio :
      (((U.card - (F₁ ∪ F₂).card).choose M : ℝ) / (U.card.choose M : ℝ))
          / (((U.card - F₁.card).choose M : ℝ) / (U.card.choose M : ℝ))
        = (((U.card - F₁.card) - (F₂ \ F₁).card).choose M : ℝ)
            / ((U.card - F₁.card).choose M : ℝ) := by
    have hsub : U.card - (F₁ ∪ F₂).card = (U.card - F₁.card) - (F₂ \ F₁).card := by omega
    rw [hsub, div_div_div_cancel_right₀ hUch_ne]
  rw [hratio, choose_sub_div_choose_eq_prod (by omega)]
  have haux : ∀ k : ℕ, (∀ t < k,
      0 ≤ 1 - (M : ℝ) / (((U.card - F₁.card) - t : ℕ) : ℝ)
      ∧ 1 - (M : ℝ) / (((U.card - F₁.card) - t : ℕ) : ℝ) ≤ 1 - (M : ℝ) / (U.card : ℝ)) →
      ∏ t ∈ Finset.range k, (1 - (M : ℝ) / (((U.card - F₁.card) - t : ℕ) : ℝ))
        ≤ ∏ _t ∈ Finset.range k, (1 - (M : ℝ) / (U.card : ℝ)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h1 := ih (fun t ht => hk t (Nat.lt_succ_of_lt ht))
      have h2 := hk k (Nat.lt_succ_self k)
      have hnn1 : 0 ≤ ∏ t ∈ Finset.range k, (1 - (M : ℝ) / (((U.card - F₁.card) - t : ℕ) : ℝ)) :=
        Finset.prod_nonneg fun t ht => (hk t (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))).1
      exact mul_le_mul h1 h2.2 h2.1 (le_trans hnn1 h1)
  have hprod_le :
      ∏ t ∈ Finset.range (F₂ \ F₁).card, (1 - (M : ℝ) / (((U.card - F₁.card) - t : ℕ) : ℝ))
        ≤ ∏ _t ∈ Finset.range (F₂ \ F₁).card, (1 - (M : ℝ) / (U.card : ℝ)) := by
    refine haux _ fun t ht => ?_
    have hden_pos : (0 : ℝ) < (((U.card - F₁.card) - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_le : (((U.card - F₁.card) - t : ℕ) : ℝ) ≤ (U.card : ℝ) := by
      exact_mod_cast (by omega : U.card - F₁.card - t ≤ U.card)
    have hM_le : (M : ℝ) ≤ (((U.card - F₁.card) - t : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M ≤ U.card - F₁.card - t)
    constructor
    · rw [sub_nonneg, div_le_one hden_pos]; exact hM_le
    · have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) M) hden_pos hden_le
      linarith
  simpa [Finset.prod_const] using hprod_le

/-- **General-Universe Fixed-`M` Pair Kernel `(12)` (`139B` §7):**
For `F₁, F₂ ⊆ U` with `4 * (|F₁| + |F₂|) ≤ |U|`, `2 * M ≤ |U|`, `|U| ≥ 4`, and `C = |F₁ ∩ F₂|`:
`P_{U, M}(Disjoint E (F₁ ∪ F₂)) / (P_{U, M}(Disjoint E F₁) * P_{U, M}(Disjoint E F₂))`
`≤ exp(- (p_U / (1 - p_U)) * |F₁| |F₂| / |U| + θ * C + err)`. -/
theorem v3_fixedCardProb_pair_ratio_le {α : Type*} [DecidableEq α] (U F₁ F₂ : Finset α)
    (hF₁ : F₁ ⊆ U) (hF₂ : F₂ ⊆ U) {M : ℕ}
    (hU : 4 ≤ U.card) (hFsum : 4 * (F₁.card + F₂.card) ≤ U.card) (hM : 2 * M ≤ U.card) :
    let pU : ℝ := (M : ℝ) / (U.card : ℝ)
    let qU : ℝ := -Real.log (1 - pU)
    let θ : ℝ := qU + (pU / (1 - pU)) * (((F₁.card : ℝ) + (F₂.card : ℝ)) / (U.card : ℝ))
    let err : ℝ := (pU / (1 - pU)) * (((F₁.card : ℝ) + (F₂.card : ℝ)) / (2 * (U.card : ℝ)))
        + 8 * pU * ((F₁.card : ℝ) ^ 3 + (F₂.card : ℝ) ^ 3) / (U.card : ℝ) ^ 2
    fixedCardProb U M (fun E => Disjoint E (F₁ ∪ F₂))
        / (fixedCardProb U M (fun E => Disjoint E F₁) * fixedCardProb U M (fun E => Disjoint E F₂))
      ≤ Real.exp (-(pU / (1 - pU)) * ((F₁.card : ℝ) * (F₂.card : ℝ) / (U.card : ℝ))
          + θ * ((F₁ ∩ F₂).card : ℝ) + err) := by
  intro pU qU θ err
  have hU_sub : F₁ ∪ F₂ ⊆ U := Finset.union_subset hF₁ hF₂
  have hFu_le : (F₁ ∪ F₂).card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
  have hcard_ui : (F₁ ∪ F₂).card + (F₁ ∩ F₂).card = F₁.card + F₂.card :=
    Finset.card_union_add_card_inter F₁ F₂
  rw [fixedCardProb_disjoint_eq U (F₁ ∪ F₂) hU_sub M,
    fixedCardProb_disjoint_eq U F₁ hF₁ M,
    fixedCardProb_disjoint_eq U F₂ hF₂ M]
  have hpos_u : 0 < (((U.card - (F₁ ∪ F₂).card).choose M : ℝ) / (U.card.choose M : ℝ)) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hpos_1 : 0 < (((U.card - F₁.card).choose M : ℝ) / (U.card.choose M : ℝ)) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hpos_2 : 0 < (((U.card - F₂.card).choose M : ℝ) / (U.card.choose M : ℝ)) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  rw [← Real.exp_log (div_pos hpos_u (mul_pos hpos_1 hpos_2))]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_div hpos_u.ne' (mul_pos hpos_1 hpos_2).ne', Real.log_mul hpos_1.ne' hpos_2.ne']
  have hb_u := (v3_log_fixedM_avoid_bounds (U := U.card) (F := (F₁ ∪ F₂).card) (M := M) hU (by omega) hM).2
  have hb_1 := (v3_log_fixedM_avoid_bounds (U := U.card) (F := F₁.card) (M := M) hU (by omega) hM).1
  have hb_2 := (v3_log_fixedM_avoid_bounds (U := U.card) (F := F₂.card) (M := M) hU (by omega) hM).1
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpU_nn : 0 ≤ pU := by dsimp only [pU]; positivity
  have hpU_le : pU ≤ 1 / 2 := by
    dsimp only [pU]; rw [div_le_iff₀ hU_pos]
    have : (2 : ℝ) * (M : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hM
    linarith
  have h1mpU_pos : 0 < 1 - pU := by linarith
  have hcoeff_nn : 0 ≤ pU / (1 - pU) := div_nonneg hpU_nn h1mpU_pos.le
  set f1 : ℝ := (F₁.card : ℝ)
  set f2 : ℝ := (F₂.card : ℝ)
  set c : ℝ := ((F₁ ∩ F₂).card : ℝ)
  set fu : ℝ := ((F₁ ∪ F₂).card : ℝ)
  have hfu_eq : fu = f1 + f2 - c := by
    have : fu + c = f1 + f2 := by dsimp only [fu, c, f1, f2]; exact_mod_cast hcard_ui
    linarith
  have hc_sq_nn : 0 ≤ (pU / (1 - pU)) * (c ^ 2 / (2 * (U.card : ℝ))) := by positivity
  have hfu_le_sum : fu ≤ f1 + f2 := by linarith [Nat.cast_nonneg (α := ℝ) (F₁ ∩ F₂).card]
  have halg :
      -qU * fu - (pU / (1 - pU)) * (fu * (fu - 1) / (2 * (U.card : ℝ)))
        - (-qU * f1 - (pU / (1 - pU)) * (f1 ^ 2 / (2 * (U.card : ℝ))) - 8 * pU * f1 ^ 3 / (U.card : ℝ) ^ 2)
        - (-qU * f2 - (pU / (1 - pU)) * (f2 ^ 2 / (2 * (U.card : ℝ))) - 8 * pU * f2 ^ 3 / (U.card : ℝ) ^ 2)
        = -(pU / (1 - pU)) * (f1 * f2 / (U.card : ℝ))
          + (qU + (pU / (1 - pU)) * ((f1 + f2) / (U.card : ℝ))) * c
          - (pU / (1 - pU)) * (c ^ 2 / (2 * (U.card : ℝ)))
          + (pU / (1 - pU)) * (fu / (2 * (U.card : ℝ)))
          + 8 * pU * (f1 ^ 3 + f2 ^ 3) / (U.card : ℝ) ^ 2 := by
    rw [hfu_eq]; ring
  have hfu_term : (pU / (1 - pU)) * (fu / (2 * (U.card : ℝ)))
      ≤ (pU / (1 - pU)) * ((f1 + f2) / (2 * (U.card : ℝ))) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfu_le_sum (by positivity)) hcoeff_nn
  dsimp only [θ, err]
  linarith only [hb_u, hb_1, hb_2, halg, hc_sq_nn, hfu_term]

/-! ### Part 2: Universal Light-Table Bound (`139B` §7, ALL `0 ≤ θ ≤ 1`) -/

set_option maxHeartbeats 600000 in
/-- **Universal Light-Table Bound (ALL `0 ≤ θ ≤ 1`, valid up to `p = 1/2`!):**
Reuses `engine2_perm_exp_tilt_bound` with `C_max = 10 * s_max^2`, `Q_max = 40 * √w' * s_max^3`,
`q_cut = w' / 10` to obtain a clean `(1 + o(1)) * exp(lam' * (exp θ - 1))` bound for ALL `0 ≤ θ ≤ 1`
(covering every `p ∈ (0, 1/2]` with ZERO `p ≤ 4 / log n` restriction!). -/
theorem v3_light_table_exp_le {w' k s_max : ℕ} {θ : ℝ}
    (hw' : 10000 ≤ w') (hs : 1 ≤ s_max)
    (σ' τ' : Fin w' → Fin k)
    (hσ' : ∀ i : Fin k, (colorClassFinset σ' i).card ≤ s_max)
    (hτ' : ∀ j : Fin k, (colorClassFinset τ' j).card ≤ s_max)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hs_w : (s_max : ℝ) ^ 8 ≤ (w' : ℝ) / (10 : ℝ) ^ 12) :
    let lam' : ℝ := ((monoEdges σ').card : ℝ) * ((monoEdges τ').card : ℝ) / (w'.choose 2 : ℝ)
    (∑ π : Equiv.Perm (Fin w'),
        if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π w)) i j ≤ 2
        then Real.exp (θ * (overlapBadEdges σ' (fun w => τ' (π w)) : ℝ)) else 0)
      / (w'.factorial : ℝ)
      ≤ (1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ))
          * Real.exp (lam' * (Real.exp θ - 1))
        + 4 * Real.exp (-((s_max : ℝ) ^ 2)) := by
  intro lam'
  have hw'_pos : (0 : ℝ) < (w' : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s_max : ℝ) := by positivity
  have hs_ge1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs
  have hsqrtw_pos : 0 < Real.sqrt (w' : ℝ) := Real.sqrt_pos.mpr hw'_pos
  -- Choose `C_max = 10 * s_max^2`, `q_cut = w' / 10`, `Q_max = 40 * √w' * s_max^3`!
  set C_max : ℕ := 20 * s_max ^ 2
  set q_cut : ℕ := w' / 10
  set Q_max : ℝ := 80 * Real.sqrt (w' : ℝ) * (s_max : ℝ) ^ 3
  -- Quick size checks from `s_max^8 ≤ w' / 10^12`:
  have hs_sq_le_sqrtw : (s_max : ℝ) ^ 4 ≤ Real.sqrt (w' : ℝ) / (10 : ℝ) ^ 6 := by
    have h1 : ((s_max : ℝ) ^ 4) ^ 2 ≤ (Real.sqrt (w' : ℝ) / (10 : ℝ) ^ 6) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hw'_pos.le]
      have : ((s_max : ℝ) ^ 4) ^ 2 = (s_max : ℝ) ^ 8 := by ring
      have : ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 := by norm_num
      linarith
    have hnn : 0 ≤ Real.sqrt (w' : ℝ) / (10 : ℝ) ^ 6 := by positivity
    nlinarith [sq_nonneg ((s_max : ℝ) ^ 4 - Real.sqrt (w' : ℝ) / (10 : ℝ) ^ 6)]
  have hs_le_pow4 : (s_max : ℝ) ≤ (s_max : ℝ) ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hs_ge1 (by omega : 1 ≤ 4)
  have hs2_le_pow4 : (s_max : ℝ) ^ 2 ≤ (s_max : ℝ) ^ 4 := pow_le_pow_right₀ hs_ge1 (by omega : 2 ≤ 4)
  have hs3_le_pow4 : (s_max : ℝ) ^ 3 ≤ (s_max : ℝ) ^ 4 := pow_le_pow_right₀ hs_ge1 (by omega : 3 ≤ 4)
  have hsqrtw_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt (w' : ℝ) := by nlinarith
  have hw'_ge12 : (10 : ℝ) ^ 12 ≤ (w' : ℝ) := by
    have h := sq_nonneg (Real.sqrt (w' : ℝ) - (10 : ℝ) ^ 6)
    rw [← Real.sq_sqrt hw'_pos.le]; nlinarith
  have hQ_pos : 0 < Q_max := by dsimp only [Q_max]; positivity
  have hQ_half : (C_max : ℝ) * (s_max : ℝ) ^ 2 ≤ Q_max / 2 := by
    dsimp only [C_max, Q_max]; push_cast
    have : (s_max : ℝ) ^ 4 ≤ Real.sqrt (w' : ℝ) * (s_max : ℝ) ^ 3 := by
      have : (s_max : ℝ) ≤ Real.sqrt (w' : ℝ) := by linarith
      nlinarith [pow_nonneg hs_pos.le 3]
    nlinarith
  have hCq : C_max < q_cut := by
    have h1 : (C_max : ℝ) < (q_cut : ℝ) := by
      dsimp only [C_max, q_cut]
      have hq_ge : (w' : ℝ) / 10 - 1 ≤ ((w' / 10 : ℕ) : ℝ) := by
        have hnat : w' ≤ 10 * (w' / 10) + 9 := by omega
        have hR : (w' : ℝ) ≤ 10 * ((w' / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast hnat
        linarith
      have hc_le : ((20 * s_max ^ 2 : ℕ) : ℝ) ≤ (w' : ℝ) / (10 : ℝ) ^ 10 := by
        push_cast
        have h2 : (s_max : ℝ) ^ 2 ≤ (s_max : ℝ) ^ 8 := pow_le_pow_right₀ hs_ge1 (by omega : 2 ≤ 8)
        linarith
      linarith
    exact_mod_cast h1
  have hqn : 2 * q_cut < w' := by dsimp only [q_cut]; omega
  have hF_pos : 0 < (w' : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2 := by
    have hq_le : (q_cut : ℝ) ≤ (w' : ℝ) / 10 := by
      have hnat : 10 * (w' / 10) ≤ w' := Nat.mul_div_le w' 10
      have hR : 10 * ((w' / 10 : ℕ) : ℝ) ≤ (w' : ℝ) := by exact_mod_cast hnat
      dsimp only [q_cut]; linarith
    have hs2_le : (s_max : ℝ) ^ 2 ≤ (w' : ℝ) / (10 : ℝ) ^ 12 := by
      have : (s_max : ℝ) ^ 2 ≤ (s_max : ℝ) ^ 8 := pow_le_pow_right₀ hs_ge1 (by omega : 2 ≤ 8)
      linarith
    linarith
  have hmain := engine2_perm_exp_tilt_bound (n := w') (k := k) (s_max := s_max)
    (C_max := C_max) (q_cut := q_cut) (by omega) hs σ' τ' hσ' hτ' hθ0 hQ_pos hQ_half hCq hqn hF_pos
  dsimp only at hmain
  -- Now bound each of the 4 terms on the RHS of `hmain`!
  set f_den : ℝ := 2 * ((w' : ℝ) - 2 * (C_max : ℝ) - 2 * (s_max : ℝ) ^ 2)
  set α₂ : ℝ := (2 * lam' * ((w' : ℝ) - 1) + Q_max) / f_den
  set α_mid : ℝ := (w' : ℝ) * (s_max : ℝ) ^ 2 / (2 * ((w' : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2))
  -- Bounds on `monoEdges` and `lam'`:
  have hFσ : ((monoEdges σ').card : ℝ) ≤ (w' : ℝ) * (s_max : ℝ) / 2 := by
    rw [card_monoEdges]
    have hsum : ∑ i : Fin k, (colorClassFinset σ' i).card = w' := sum_card_colorClassFinset σ'
    have hle : ∑ i : Fin k, ((colorClassFinset σ' i).card.choose 2 : ℝ)
        ≤ ∑ i : Fin k, ((colorClassFinset σ' i).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [choose_two_cast]
      have hi : ((colorClassFinset σ' i).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hσ' i
      nlinarith [Nat.cast_nonneg (α := ℝ) (colorClassFinset σ' i).card]
    rw [← Finset.sum_div, ← Finset.sum_mul] at hle
    have hsum_r : ∑ i : Fin k, ((colorClassFinset σ' i).card : ℝ) = (w' : ℝ) := by exact_mod_cast hsum
    rw [hsum_r] at hle
    rw [Nat.cast_sum]; exact hle
  have hFτ : ((monoEdges τ').card : ℝ) ≤ (w' : ℝ) * (s_max : ℝ) / 2 := by
    rw [card_monoEdges]
    have hsum : ∑ j : Fin k, (colorClassFinset τ' j).card = w' := sum_card_colorClassFinset τ'
    have hle : ∑ j : Fin k, ((colorClassFinset τ' j).card.choose 2 : ℝ)
        ≤ ∑ j : Fin k, ((colorClassFinset τ' j).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [choose_two_cast]
      have hj : ((colorClassFinset τ' j).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hτ' j
      nlinarith [Nat.cast_nonneg (α := ℝ) (colorClassFinset τ' j).card]
    rw [← Finset.sum_div, ← Finset.sum_mul] at hle
    have hsum_r : ∑ j : Fin k, ((colorClassFinset τ' j).card : ℝ) = (w' : ℝ) := by exact_mod_cast hsum
    rw [hsum_r] at hle
    rw [Nat.cast_sum]; exact hle
  have hlam'_nn : 0 ≤ lam' := by dsimp only [lam']; positivity
  have hlam'_le : lam' ≤ (s_max : ℝ) ^ 2 := by
    dsimp only [lam']
    rw [choose_two_cast]
    have hden_pos : 0 < (w' : ℝ) * ((w' : ℝ) - 1) / 2 := by nlinarith
    rw [div_le_iff₀ hden_pos]
    have hprod : ((monoEdges σ').card : ℝ) * ((monoEdges τ').card : ℝ)
        ≤ ((w' : ℝ) * (s_max : ℝ) / 2) * ((w' : ℝ) * (s_max : ℝ) / 2) :=
      mul_le_mul hFσ hFτ (Nat.cast_nonneg _) (by positivity)
    nlinarith [sq_nonneg (s_max : ℝ)]
  have hexpθ_sub : 0 ≤ Real.exp θ - 1 ∧ Real.exp θ - 1 ≤ 2 := by
    constructor
    · linarith only [hθ0, Real.add_one_le_exp θ]
    · nlinarith only [hθ0, hθ1, exp_le_one_add_add_sq hθ0 hθ1]
  -- Bound on `f_den` and `α₂`:
  have hf_den_ge : 2 * (w' : ℝ) * (1 - 44 * (s_max : ℝ) ^ 2 / (w' : ℝ)) ≤ f_den := by
    dsimp only [f_den, C_max]; push_cast
    field_simp [hw'_pos.ne']; linarith
  have h24 : 44 * (s_max : ℝ) ^ 2 / (w' : ℝ) ≤ 1 / 100 := by
    rw [div_le_iff₀ hw'_pos]
    have : (s_max : ℝ) ^ 2 ≤ (s_max : ℝ) ^ 8 := pow_le_pow_right₀ hs_ge1 (by omega : 2 ≤ 8)
    linarith
  have hf_den_pos : 0 < f_den := by nlinarith only [hf_den_ge, h24, hw'_pos]
  have hα₂_nn : 0 ≤ α₂ := div_nonneg (by nlinarith only [hlam'_nn, hw'_ge12, hQ_pos]) hf_den_pos.le
  -- `α₂ ≤ lam' + 50 * s_max^3 / √w'`!
  have hα₂_le : α₂ ≤ lam' + 90 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ) := by
    dsimp only [α₂]
    rw [div_le_iff₀ hf_den_pos]
    have h1 : 2 * lam' * ((w' : ℝ) - 1) ≤ 2 * (w' : ℝ) * lam' := by nlinarith only [hlam'_nn]
    have h2 : 88 * (s_max : ℝ) ^ 2 * lam' ≤ 88 * (s_max : ℝ) ^ 4 := by
      have hsq := mul_le_mul_of_nonneg_left hlam'_le (sq_nonneg (s_max : ℝ))
      nlinarith only [hsq]
    have h3 : (s_max : ℝ) ^ 4 ≤ Real.sqrt (w' : ℝ) * (s_max : ℝ) ^ 3 / (10 : ℝ) ^ 6 := by
      have hmul := mul_le_mul_of_nonneg_right hs_sq_le_sqrtw (pow_nonneg hs_pos.le 3)
      have h13 : (1 : ℝ) ≤ (s_max : ℝ) ^ 3 := one_le_pow₀ hs_ge1
      have hle4 : (s_max : ℝ) ^ 4 ≤ (s_max : ℝ) ^ 4 * (s_max : ℝ) ^ 3 :=
        le_mul_of_one_le_right (pow_nonneg hs_pos.le 4) h13
      linarith only [hmul, hle4]
    have h4 : (198 / 100 : ℝ) * (w' : ℝ) ≤ f_den := by nlinarith only [hf_den_ge, h24, hw'_pos]
    have h5 : 178 * Real.sqrt (w' : ℝ) * (s_max : ℝ) ^ 3
        ≤ (90 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ)) * f_den := by
      have hrew : (90 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ)) * ((198 / 100 : ℝ) * (w' : ℝ))
          = (1782 / 10 : ℝ) * Real.sqrt (w' : ℝ) * (s_max : ℝ) ^ 3 := by
        have hsq : Real.sqrt (w' : ℝ) * Real.sqrt (w' : ℝ) = (w' : ℝ) := Real.mul_self_sqrt hw'_pos.le
        field_simp [hsqrtw_pos.ne']
        nlinarith only [hsq]
      have hmul := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 90 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ) by positivity)
      have hnn : 0 ≤ Real.sqrt (w' : ℝ) * (s_max : ℝ) ^ 3 := by positivity
      linarith only [hmul, hrew, hnn]
    have h7 : 2 * (w' : ℝ) * lam' - 88 * (s_max : ℝ) ^ 4 ≤ lam' * f_den := by
      have hmul := mul_le_mul_of_nonneg_left hf_den_ge hlam'_nn
      have hrew : lam' * (2 * (w' : ℝ) * (1 - 44 * (s_max : ℝ) ^ 2 / (w' : ℝ)))
          = 2 * (w' : ℝ) * lam' - 88 * (s_max : ℝ) ^ 2 * lam' := by field_simp [hw'_pos.ne']; ring
      linarith only [hmul, hrew, h2]
    dsimp only [Q_max]
    have hnn3 : 0 ≤ Real.sqrt (w' : ℝ) * (s_max : ℝ) ^ 3 := by positivity
    linarith only [h1, h3, h5, h7, hnn3]
  have hα₂_le_2s2 : α₂ ≤ 2 * (s_max : ℝ) ^ 2 := by
    have : 90 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ) ≤ (s_max : ℝ) ^ 2 := by
      rw [div_le_iff₀ hsqrtw_pos]
      have hle_s : (s_max : ℝ) ≤ Real.sqrt (w' : ℝ) / (10 : ℝ) ^ 6 := by linarith only [hs_le_pow4, hs_sq_le_sqrtw]
      have hmul := mul_le_mul_of_nonneg_left hle_s (sq_nonneg (s_max : ℝ))
      nlinarith only [hmul, hsqrtw_pos, hs_pos]
    linarith
  -- Term 1: `exp(α₂ (exp θ - 1)) / poisson_prefix ≤ (1 + 1/s_max + 400 s_max^3 / √w') * exp(lam' (exp θ - 1))`.
  have h4α₂ : 4 * α₂ ≤ ((C_max + 1 : ℕ) : ℝ) := by
    dsimp only [C_max]; push_cast; linarith
  have hpref := poisson_prefix_ge C_max hα₂_nn h4α₂
  have hpow_pref : 4 * (3 / 4 : ℝ) ^ (C_max + 1) ≤ 1 / (2 * (s_max : ℝ) + 2) := by
    have h34_exp : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith only [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hpow_exp : (3 / 4 : ℝ) ^ (C_max + 1) ≤ Real.exp (-((C_max + 1 : ℕ) : ℝ) / 4) := by
      calc
        (3 / 4 : ℝ) ^ (C_max + 1)
            ≤ (Real.exp (-(1 / 4 : ℝ))) ^ (C_max + 1) := pow_le_pow_left₀ (by norm_num) h34_exp _
        _ = Real.exp (-((C_max + 1 : ℕ) : ℝ) / 4) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have hC_ge : 5 * (s_max : ℝ) ^ 2 ≤ ((C_max + 1 : ℕ) : ℝ) / 4 := by
      dsimp only [C_max]; push_cast; linarith
    have hexp_le : Real.exp (-((C_max + 1 : ℕ) : ℝ) / 4) ≤ Real.exp (-(5 * (s_max : ℝ) ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    -- `exp(u) ≥ 1 + u + u^2 / 2` for `u ≥ 0` (via `Real.sum_le_exp_of_nonneg`):
    have hquad : 1 + 5 * (s_max : ℝ) ^ 2 + (5 * (s_max : ℝ) ^ 2) ^ 2 / 2
        ≤ Real.exp (5 * (s_max : ℝ) ^ 2) := by
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 5 * (s_max : ℝ) ^ 2 by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at h
      linarith
    have hden_ge : 4 * (2 * (s_max : ℝ) + 2) ≤ Real.exp (5 * (s_max : ℝ) ^ 2) := by
      have hs2 : (s_max : ℝ) ≤ (s_max : ℝ) ^ 2 := by nlinarith only [hs_ge1]
      have hs4 : (s_max : ℝ) ^ 2 ≤ (s_max : ℝ) ^ 4 := hs2_le_pow4
      have hsq : (5 * (s_max : ℝ) ^ 2) ^ 2 / 2 = 25 / 2 * (s_max : ℝ) ^ 4 := by ring
      nlinarith only [hquad, hsq, hs_ge1, hs2, hs4]
    have hinv_le : 4 * Real.exp (-(5 * (s_max : ℝ) ^ 2)) ≤ 1 / (2 * (s_max : ℝ) + 2) := by
      rw [Real.exp_neg, le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hden_ge (inv_nonneg.mpr (Real.exp_pos (5 * (s_max : ℝ) ^ 2)).le)
      rw [mul_inv_cancel₀ (Real.exp_pos (5 * (s_max : ℝ) ^ 2)).ne'] at hmul
      linarith only [hmul]
    linarith only [hpow_exp, hexp_le, hinv_le]
  have hpref_ge : 1 - 1 / (2 * (s_max : ℝ) + 2) ≤
      ∑ m ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ m / (m.factorial : ℝ) := by
    linarith only [hpref, hpow_pref]
  have hpref_pos : 0 < 1 - 1 / (2 * (s_max : ℝ) + 2) := by
    have : 1 / (2 * (s_max : ℝ) + 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hinv_pref : (1 - 1 / (2 * (s_max : ℝ) + 2))⁻¹ ≤ 1 + 1 / (s_max : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hpref_pos]
    have h2ne : 2 * (s_max : ℝ) + 2 ≠ 0 := by positivity
    have hmul : (1 + 1 / (s_max : ℝ)) * (1 - 1 / (2 * (s_max : ℝ) + 2))
        = (2 * (s_max : ℝ) ^ 2 + 3 * (s_max : ℝ) + 1) / ((s_max : ℝ) * (2 * (s_max : ℝ) + 2)) := by
      field_simp [hs_pos.ne', h2ne]; ring
    rw [hmul, one_le_div (by positivity)]
    nlinarith only [hs_ge1]
  have hδ_small : 180 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hsqrtw_pos]; linarith
  have hexp_diff : Real.exp (α₂ * (Real.exp θ - 1))
      ≤ (1 + 360 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ)) * Real.exp (lam' * (Real.exp θ - 1)) := by
    set δ := 180 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ)
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
    have h1a := mul_le_mul_of_nonneg_right hα₂_le hexpθ_sub.1
    have h1b : (90 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ)) * (Real.exp θ - 1) ≤ δ := by
      have hhalf : 90 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ) = δ / 2 := by dsimp only [δ]; ring
      rw [hhalf]
      nlinarith only [hδ_nn, hexpθ_sub.2]
    have h1 : α₂ * (Real.exp θ - 1) ≤ lam' * (Real.exp θ - 1) + δ := by
      have hexp_d : (lam' + 90 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ)) * (Real.exp θ - 1)
          = lam' * (Real.exp θ - 1) + (90 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ)) * (Real.exp θ - 1) := by ring
      linarith only [h1a, h1b, hexp_d]
    have h2 : Real.exp δ ≤ 1 + 2 * δ := by
      have hb := exp_le_one_add_add_sq hδ_nn hδ_small
      have hsq : δ ^ 2 ≤ δ := by nlinarith only [hδ_nn, hδ_small]
      linarith only [hb, hsq]
    have h2δ : 2 * δ = 360 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ) := by dsimp only [δ]; ring
    rw [h2δ] at h2
    calc
      Real.exp (α₂ * (Real.exp θ - 1))
          ≤ Real.exp (lam' * (Real.exp θ - 1) + δ) := Real.exp_le_exp.mpr h1
      _ = Real.exp δ * Real.exp (lam' * (Real.exp θ - 1)) := by rw [Real.exp_add, mul_comm]
      _ ≤ (1 + 360 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ)) * Real.exp (lam' * (Real.exp θ - 1)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hterm1 :
      Real.exp (α₂ * (Real.exp θ - 1))
          / (∑ m ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ m / (m.factorial : ℝ))
        ≤ (1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ))
            * Real.exp (lam' * (Real.exp θ - 1)) := by
    have hmul_prod : (1 + 1 / (s_max : ℝ)) * (1 + 360 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ))
        ≤ 1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ) := by
      set γ := 360 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ)
      have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
      have hinv1 : 1 / (s_max : ℝ) ≤ 1 := by rw [div_le_one hs_pos]; exact hs_ge1
      have hprod_le : (1 / (s_max : ℝ)) * γ ≤ γ := by nlinarith only [hinv1, hγ_nn]
      have h800 : 2 * γ ≤ 800 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ) := by
        have h720 : 2 * γ = 720 * ((s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ)) := by dsimp only [γ]; ring
        have h800r : 800 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ)
            = 800 * ((s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ)) := by ring
        rw [h720, h800r]
        have hnn : 0 ≤ (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ) := by positivity
        linarith only [hnn]
      have hexp : (1 + 1 / (s_max : ℝ)) * (1 + γ) = 1 + 1 / (s_max : ℝ) + γ + (1 / (s_max : ℝ)) * γ := by ring
      linarith only [hexp, hprod_le, h800]
    calc
      Real.exp (α₂ * (Real.exp θ - 1))
          / (∑ m ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ m / (m.factorial : ℝ))
          ≤ Real.exp (α₂ * (Real.exp θ - 1)) / (1 - 1 / (2 * (s_max : ℝ) + 2)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hpref_pos hpref_ge
      _ = (1 - 1 / (2 * (s_max : ℝ) + 2))⁻¹ * Real.exp (α₂ * (Real.exp θ - 1)) := by ring
      _ ≤ (1 + 1 / (s_max : ℝ)) * ((1 + 360 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ))
            * Real.exp (lam' * (Real.exp θ - 1))) :=
            mul_le_mul hinv_pref hexp_diff (Real.exp_pos _).le (by positivity)
      _ = ((1 + 1 / (s_max : ℝ)) * (1 + 360 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ)))
            * Real.exp (lam' * (Real.exp θ - 1)) := by ring
      _ ≤ (1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt (w' : ℝ))
            * Real.exp (lam' * (Real.exp θ - 1)) :=
            mul_le_mul_of_nonneg_right hmul_prod (Real.exp_pos _).le
  -- Term 2: McDiarmid tail `2 * exp(θ * C_max - Q_max^2 / (2 w' s_max^4)) ≤ 2 * exp(-s_max^2)`.
  have hterm2 :
      2 * Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (w' : ℝ) * (s_max : ℝ) ^ 4))
        ≤ 2 * Real.exp (-((s_max : ℝ) ^ 2)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hQ2 : Q_max ^ 2 / (2 * (w' : ℝ) * (s_max : ℝ) ^ 4) = 3200 * (s_max : ℝ) ^ 2 := by
      dsimp only [Q_max]
      rw [mul_pow, mul_pow, Real.sq_sqrt hw'_pos.le]
      field_simp [hw'_pos.ne', hs_pos.ne']; ring
    have hθC : θ * (C_max : ℝ) ≤ 20 * (s_max : ℝ) ^ 2 := by
      dsimp only [C_max]; push_cast; nlinarith only [hθ1, sq_nonneg (s_max : ℝ)]
    linarith
  -- Term 3: Mid tail `∑_{m=C_max+1}^{q_cut-1} (α_mid e^θ)^m / m! ≤ exp(-s_max^2)`.
  have hterm3 :
      ∑ m ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp θ) ^ m / (m.factorial : ℝ)
        ≤ Real.exp (-((s_max : ℝ) ^ 2)) := by
    have hα_mid_le : α_mid ≤ (s_max : ℝ) ^ 2 := by
      dsimp only [α_mid]
      rw [div_le_iff₀ (by positivity)]
      have hq_le : (q_cut : ℝ) ≤ (w' : ℝ) / 10 := by
        have hnat : 10 * (w' / 10) ≤ w' := Nat.mul_div_le w' 10
        have hR : 10 * ((w' / 10 : ℕ) : ℝ) ≤ (w' : ℝ) := by exact_mod_cast hnat
        dsimp only [q_cut]; linarith
      have hs2_le : (s_max : ℝ) ^ 2 ≤ (w' : ℝ) / (10 : ℝ) ^ 12 := by
        have : (s_max : ℝ) ^ 2 ≤ (s_max : ℝ) ^ 8 := pow_le_pow_right₀ hs_ge1 (by omega : 2 ≤ 8)
        linarith
      have hs2_nn := sq_nonneg (s_max : ℝ); nlinarith only [hq_le, hs2_le, hw'_ge12, hs2_nn]
    have hαe_nn : 0 ≤ α_mid * Real.exp θ := by
      have : 0 ≤ α_mid := by dsimp only [α_mid]; positivity
      positivity
    have hαe_le : α_mid * Real.exp θ ≤ 3 * (s_max : ℝ) ^ 2 := by
      have he3 : Real.exp θ ≤ 3 := by nlinarith only [hθ0, hθ1, exp_le_one_add_add_sq hθ0 hθ1]
      have hα_nn : 0 ≤ α_mid := by dsimp only [α_mid]; positivity
      have he_nn : 0 ≤ Real.exp θ := (Real.exp_pos θ).le
      exact mul_le_mul hα_mid_le he3 he_nn (sq_nonneg _) |>.trans (by ring_nf; exact le_rfl)
    have h4αe : 4 * (α_mid * Real.exp θ) ≤ ((C_max + 1 : ℕ) : ℝ) := by
      dsimp only [C_max]; push_cast; linarith
    have htail := poisson_tail_le_geom C_max q_cut hαe_nn h4αe
    -- `4 * (3/4)^(20 s^2 + 1) ≤ exp(-s^2)`: since `3/4 ≤ exp(-1/4)` (from `1 - 1/4 ≤ exp(-1/4)`),
    -- `(3/4)^(20 s^2 + 1) ≤ exp(-5 s^2 - 1/4)`, and `4 ≤ exp(4)` since `exp(1) ≥ 2` ⇒ `exp(4) ≥ 16 ≥ 4`!
    have h34_exp : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hpow_exp : (3 / 4 : ℝ) ^ (C_max + 1) ≤ Real.exp (-((C_max + 1 : ℕ) : ℝ) / 4) := by
      calc
        (3 / 4 : ℝ) ^ (C_max + 1)
            ≤ (Real.exp (-(1 / 4 : ℝ))) ^ (C_max + 1) := pow_le_pow_left₀ (by norm_num) h34_exp _
        _ = Real.exp (-((C_max + 1 : ℕ) : ℝ) / 4) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
    have h4_le_exp4 : (4 : ℝ) ≤ Real.exp 4 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h1 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he2 4
      rw [← Real.exp_natCast_mul] at h1
      norm_num at h1; linarith
    have hC_ge_20 : 20 * (s_max : ℝ) ^ 2 ≤ ((C_max + 1 : ℕ) : ℝ) := by
      dsimp only [C_max]; push_cast; linarith
    calc
      ∑ m ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp θ) ^ m / (m.factorial : ℝ)
          ≤ 4 * (3 / 4 : ℝ) ^ (C_max + 1) := htail
      _ ≤ Real.exp 4 * Real.exp (-((C_max + 1 : ℕ) : ℝ) / 4) :=
            mul_le_mul h4_le_exp4 hpow_exp (by positivity) (Real.exp_pos 4).le
      _ = Real.exp (4 - ((C_max + 1 : ℕ) : ℝ) / 4) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-((s_max : ℝ) ^ 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hs2_ge1 : (1 : ℝ) ≤ (s_max : ℝ) ^ 2 := by nlinarith only [hs_ge1]
            linarith
  -- Term 4: Extreme tail `exp(θ w' / 2) * C(F₁, q_cut) * (s_max / (w' - 2 q_cut))^{q_cut} ≤ exp(-s_max^2)`.
  have hterm4 :
      Real.exp (θ * ((w' : ℝ) / 2))
          * (((monoEdges σ').card.choose q_cut : ℕ) : ℝ)
          * ((s_max : ℝ) / ((w' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut
        ≤ Real.exp (-((s_max : ℝ) ^ 2)) := by
    have hq_pos : 1 ≤ q_cut := by dsimp only [q_cut]; omega
    have hq_ge : (w' : ℝ) / 11 ≤ (q_cut : ℝ) := by
      have hnat : w' ≤ 10 * (w' / 10) + 9 := by omega
      have hR : (w' : ℝ) ≤ 10 * ((w' / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast hnat
      dsimp only [q_cut]; linarith
    have hw2q_ge : (w' : ℝ) / 2 ≤ ((w' - 2 * q_cut : ℕ) : ℝ) := by
      have hnat : w' ≤ 2 * (w' - 2 * q_cut) := by dsimp only [q_cut]; omega
      have hR : (w' : ℝ) ≤ 2 * ((w' - 2 * q_cut : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hch_st := choose_le_stirling (monoEdges σ').card hq_pos
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (q_cut : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hq1 : (1 : ℝ) ≤ (q_cut : ℝ) := by exact_mod_cast hq_pos
      nlinarith only [hpi, hq1]
    have hch_le : (((monoEdges σ').card.choose q_cut : ℕ) : ℝ)
        ≤ (Real.exp 1 * ((w' : ℝ) * (s_max : ℝ) / 2) / (q_cut : ℝ)) ^ q_cut := by
      refine hch_st.trans ?_
      have h1 : (Real.exp 1 * ((monoEdges σ').card : ℝ) / (q_cut : ℝ)) ^ q_cut
          / Real.sqrt (2 * Real.pi * (q_cut : ℝ))
          ≤ (Real.exp 1 * ((monoEdges σ').card : ℝ) / (q_cut : ℝ)) ^ q_cut :=
        div_le_self (by positivity) hsqrt_ge1
      refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ q_cut)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFσ (Real.exp_pos 1).le) (by positivity)
    have hbase_le :
        (Real.exp 1 * ((w' : ℝ) * (s_max : ℝ) / 2) / (q_cut : ℝ))
          * ((s_max : ℝ) / ((w' - 2 * q_cut : ℕ) : ℝ))
        ≤ 1 / (10 : ℝ) ^ 4 := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)]
      have h1 : Real.exp 1 * ((w' : ℝ) * (s_max : ℝ) / 2) / (q_cut : ℝ) ≤ 17 * (s_max : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hq_ge (show (0 : ℝ) ≤ 17 * (s_max : ℝ) by positivity)
        have hnn := mul_nonneg hw'_pos.le hs_pos.le; nlinarith only [he3, hmul, hnn]
      have h2 : (s_max : ℝ) / ((w' - 2 * q_cut : ℕ) : ℝ) ≤ 2 * (s_max : ℝ) / (w' : ℝ) := by
        rw [div_le_div_iff₀ (show (0 : ℝ) < ((w' - 2 * q_cut : ℕ) : ℝ) by linarith only [hw2q_ge, hw'_pos]) hw'_pos]
        nlinarith only [hw2q_ge, hs_pos]
      have hprod : (17 * (s_max : ℝ)) * (2 * (s_max : ℝ) / (w' : ℝ)) = 34 * (s_max : ℝ) ^ 2 / (w' : ℝ) := by ring
      have h34 : 34 * (s_max : ℝ) ^ 2 / (w' : ℝ) ≤ 1 / (10 : ℝ) ^ 4 := by
        rw [div_le_div_iff₀ hw'_pos (by norm_num)]
        have : (s_max : ℝ) ^ 2 ≤ (s_max : ℝ) ^ 8 := pow_le_pow_right₀ hs_ge1 (by omega : 2 ≤ 8)
        linarith
      calc
        (Real.exp 1 * ((w' : ℝ) * (s_max : ℝ) / 2) / (q_cut : ℝ))
            * ((s_max : ℝ) / ((w' - 2 * q_cut : ℕ) : ℝ))
            ≤ (17 * (s_max : ℝ)) * (2 * (s_max : ℝ) / (w' : ℝ)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 34 * (s_max : ℝ) ^ 2 / (w' : ℝ) := hprod
        _ ≤ 1 / (10 : ℝ) ^ 4 := h34
    have hbase_exp : (1 / (10 : ℝ) ^ 4) ≤ Real.exp (-8 : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)]
      have h8 : Real.exp 8 ≤ 3 ^ 8 := by
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le he3 8
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 8)]
      norm_num at h8 ⊢; linarith
    have hprod_pow :
        (((monoEdges σ').card.choose q_cut : ℕ) : ℝ)
            * ((s_max : ℝ) / ((w' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut
          ≤ Real.exp (-8 * (q_cut : ℝ)) := by
      calc
        (((monoEdges σ').card.choose q_cut : ℕ) : ℝ)
            * ((s_max : ℝ) / ((w' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut
            ≤ (Real.exp 1 * ((w' : ℝ) * (s_max : ℝ) / 2) / (q_cut : ℝ)) ^ q_cut
                * ((s_max : ℝ) / ((w' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut :=
              mul_le_mul_of_nonneg_right hch_le (by positivity)
        _ = ((Real.exp 1 * ((w' : ℝ) * (s_max : ℝ) / 2) / (q_cut : ℝ))
              * ((s_max : ℝ) / ((w' - 2 * q_cut : ℕ) : ℝ))) ^ q_cut := (mul_pow _ _ _).symm
        _ ≤ (Real.exp (-8 : ℝ)) ^ q_cut :=
              pow_le_pow_left₀ (by positivity) (hbase_le.trans hbase_exp) _
        _ = Real.exp (-8 * (q_cut : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have hs2_le_w : (s_max : ℝ) ^ 2 ≤ (w' : ℝ) / 100 := by
      have : (s_max : ℝ) ^ 2 ≤ (s_max : ℝ) ^ 8 := pow_le_pow_right₀ hs_ge1 (by omega : 2 ≤ 8)
      linarith
    calc
      Real.exp (θ * ((w' : ℝ) / 2))
          * (((monoEdges σ').card.choose q_cut : ℕ) : ℝ)
          * ((s_max : ℝ) / ((w' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut
          = Real.exp (θ * ((w' : ℝ) / 2))
              * ((((monoEdges σ').card.choose q_cut : ℕ) : ℝ)
                * ((s_max : ℝ) / ((w' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut) := by ring
      _ ≤ Real.exp (θ * ((w' : ℝ) / 2)) * Real.exp (-8 * (q_cut : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_pow (Real.exp_pos _).le
      _ = Real.exp (θ * ((w' : ℝ) / 2) - 8 * (q_cut : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-((s_max : ℝ) ^ 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hθw : θ * ((w' : ℝ) / 2) ≤ (w' : ℝ) / 2 := by nlinarith only [hθ1, hw'_pos]
            linarith
  linarith only [hmain, hterm1, hterm2, hterm3, hterm4]


/-- Exact fixed-`M` hypergeometric pair ratio on an edge universe of size `U_card`,
for two monochromatic edge counts `F₁, F₂` with overlap `C = |F₁ ∩ F₂|`. -/
noncomputable def v3PairRatio (U_card M F₁ F₂ C : ℕ) : ℝ :=
  (((U_card - (F₁ + F₂ - C)).choose M : ℝ) / ((U_card - F₁).choose M : ℝ))
    * ((U_card.choose M : ℝ) / ((U_card - F₂).choose M : ℝ))

theorem v3PairRatio_nonneg (U_card M F₁ F₂ C : ℕ) : 0 ≤ v3PairRatio U_card M F₁ F₂ C := by
  unfold v3PairRatio; positivity

theorem v3PairRatio_mono_C {U_card M F₁ F₂ C₁ C₂ : ℕ}
    (hC : C₁ ≤ C₂) :
    v3PairRatio U_card M F₁ F₂ C₁ ≤ v3PairRatio U_card M F₁ F₂ C₂ := by
  unfold v3PairRatio
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.choose_le_choose M (by omega)

theorem v3PairRatio_eq_fixedCardProb {α : Type*} [DecidableEq α] (U F₁ F₂ : Finset α)
    (hF₁ : F₁ ⊆ U) (hF₂ : F₂ ⊆ U) (M : ℕ) :
    fixedCardProb U M (fun E => Disjoint E (F₁ ∪ F₂))
        / (fixedCardProb U M (fun E => Disjoint E F₁) * fixedCardProb U M (fun E => Disjoint E F₂))
      = v3PairRatio U.card M F₁.card F₂.card (F₁ ∩ F₂).card := by
  have hU_sub : F₁ ∪ F₂ ⊆ U := Finset.union_subset hF₁ hF₂
  have hcard : (F₁ ∪ F₂).card = F₁.card + F₂.card - (F₁ ∩ F₂).card := by
    have := Finset.card_union_add_card_inter F₁ F₂; omega
  rw [fixedCardProb_disjoint_eq U (F₁ ∪ F₂) hU_sub M,
    fixedCardProb_disjoint_eq U F₁ hF₁ M,
    fixedCardProb_disjoint_eq U F₂ hF₂ M, hcard]
  unfold v3PairRatio
  by_cases hU0 : (U.card.choose M : ℝ) = 0
  · simp [hU0]
  · field_simp [hU0]

theorem v3PairRatio_le_exp {U_card M F₁ F₂ C : ℕ}
    (hU : 4 ≤ U_card) (hFsum : 4 * (F₁ + F₂) ≤ U_card) (hM : 2 * M ≤ U_card)
    (hC : C ≤ F₁ + F₂) :
    let pU : ℝ := (M : ℝ) / (U_card : ℝ)
    let qU : ℝ := -Real.log (1 - pU)
    let θ : ℝ := qU + (pU / (1 - pU)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (U_card : ℝ))
    let err : ℝ := (pU / (1 - pU)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (2 * (U_card : ℝ)))
        + 8 * pU * ((F₁ : ℝ) ^ 3 + (F₂ : ℝ) ^ 3) / (U_card : ℝ) ^ 2
    v3PairRatio U_card M F₁ F₂ C
      ≤ Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ))
          + θ * (C : ℝ) + err) := by
  intro pU qU θ err
  set Fu : ℕ := F₁ + F₂ - C
  have hFu_le : Fu ≤ F₁ + F₂ := Nat.sub_le _ _
  have hpos_u : (0 : ℝ) < ((U_card - Fu).choose M : ℝ) / (U_card.choose M : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hpos_1 : (0 : ℝ) < ((U_card - F₁).choose M : ℝ) / (U_card.choose M : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hpos_2 : (0 : ℝ) < ((U_card - F₂).choose M : ℝ) / (U_card.choose M : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hrew : v3PairRatio U_card M F₁ F₂ C
      = (((U_card - Fu).choose M : ℝ) / (U_card.choose M : ℝ))
          / ((((U_card - F₁).choose M : ℝ) / (U_card.choose M : ℝ))
              * (((U_card - F₂).choose M : ℝ) / (U_card.choose M : ℝ))) := by
    unfold v3PairRatio
    have hUpos : (U_card.choose M : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
    field_simp [hUpos]; rfl
  rw [hrew, ← Real.exp_log (div_pos hpos_u (mul_pos hpos_1 hpos_2))]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_div hpos_u.ne' (mul_pos hpos_1 hpos_2).ne', Real.log_mul hpos_1.ne' hpos_2.ne']
  have hb_u := (v3_log_fixedM_avoid_bounds (U := U_card) (F := Fu) (M := M) hU (by omega) hM).2
  have hb_1 := (v3_log_fixedM_avoid_bounds (U := U_card) (F := F₁) (M := M) hU (by omega) hM).1
  have hb_2 := (v3_log_fixedM_avoid_bounds (U := U_card) (F := F₂) (M := M) hU (by omega) hM).1
  have hU_pos : (0 : ℝ) < (U_card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpU_nn : 0 ≤ pU := by dsimp only [pU]; positivity
  have hpU_le : pU ≤ 1 / 2 := by
    dsimp only [pU]; rw [div_le_iff₀ hU_pos]
    have : (2 : ℝ) * (M : ℝ) ≤ (U_card : ℝ) := by exact_mod_cast hM
    linarith
  have h1mpU_pos : 0 < 1 - pU := by linarith
  have hcoeff_nn : 0 ≤ pU / (1 - pU) := div_nonneg hpU_nn h1mpU_pos.le
  set f1 : ℝ := (F₁ : ℝ)
  set f2 : ℝ := (F₂ : ℝ)
  set c : ℝ := (C : ℝ)
  set fu : ℝ := (Fu : ℝ)
  have hfu_eq : fu = f1 + f2 - c := by
    have : Fu + C = F₁ + F₂ := Nat.sub_add_cancel hC
    have hcast : fu + c = f1 + f2 := by dsimp only [fu, c, f1, f2]; exact_mod_cast this
    linarith
  have hc_sq_nn : 0 ≤ (pU / (1 - pU)) * (c ^ 2 / (2 * (U_card : ℝ))) := by positivity
  have hfu_le_sum : fu ≤ f1 + f2 := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have halg :
      -qU * fu - (pU / (1 - pU)) * (fu * (fu - 1) / (2 * (U_card : ℝ)))
        - (-qU * f1 - (pU / (1 - pU)) * (f1 ^ 2 / (2 * (U_card : ℝ))) - 8 * pU * f1 ^ 3 / (U_card : ℝ) ^ 2)
        - (-qU * f2 - (pU / (1 - pU)) * (f2 ^ 2 / (2 * (U_card : ℝ))) - 8 * pU * f2 ^ 3 / (U_card : ℝ) ^ 2)
        = -(pU / (1 - pU)) * (f1 * f2 / (U_card : ℝ))
          + (qU + (pU / (1 - pU)) * ((f1 + f2) / (U_card : ℝ))) * c
          - (pU / (1 - pU)) * (c ^ 2 / (2 * (U_card : ℝ)))
          + (pU / (1 - pU)) * (fu / (2 * (U_card : ℝ)))
          + 8 * pU * (f1 ^ 3 + f2 ^ 3) / (U_card : ℝ) ^ 2 := by
    rw [hfu_eq]; ring
  have hfu_term : (pU / (1 - pU)) * (fu / (2 * (U_card : ℝ)))
      ≤ (pU / (1 - pU)) * ((f1 + f2) / (2 * (U_card : ℝ))) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfu_le_sum (by positivity)) hcoeff_nn
  dsimp only [θ, err]
  linarith only [hb_u, hb_1, hb_2, halg, hc_sq_nn, hfu_term]




end ChiGnpE2E
