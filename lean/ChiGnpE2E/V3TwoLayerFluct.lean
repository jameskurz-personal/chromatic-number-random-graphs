module

public import ChiGnpE2E.V3TwoLayerSetup
public import ChiGnpE2E.V3TwoLayerLaplaceCLT
public import ChiGnpE2E.Theorem15Part1LLNAndCLT
import Mathlib.Tactic

/-!
# Fluctuations of the Two-Layer Normalizer (`V3TwoLayerFluct`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Paper 13 v3, "Fluctuations of the Normalizer": insertion linearization of `log ℜ_k`, mixed-size
overlap sums, the Efron–Stein bound for the linearization error, the variance bound
`v3_twoLayer_logR_variance_le`, and the Gaussian limit `v3_twoLayer_logR_clt`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Linear calculus of `powersetExp` -/

theorem fl_exp_mono {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : Finset α → ℝ} (hfg : ∀ T ⊆ S, f T ≤ g T) :
    powersetExp S p f ≤ powersetExp S p g := by
  unfold powersetExp
  exact Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (hfg T (Finset.mem_powerset.mp hT))
    (bernoulliWeight_nonneg S hp0 hp1 T)

theorem fl_exp_congr {α : Type*} [DecidableEq α] (S : Finset α) (p : ℝ)
    {f g : Finset α → ℝ} (hfg : ∀ T ⊆ S, f T = g T) :
    powersetExp S p f = powersetExp S p g := by
  unfold powersetExp
  exact Finset.sum_congr rfl fun T hT => by rw [hfg T (Finset.mem_powerset.mp hT)]

theorem fl_exp_const {α : Type*} [DecidableEq α] (S : Finset α) (p c : ℝ) :
    powersetExp S p (fun _ => c) = c := by
  unfold powersetExp
  rw [← Finset.sum_mul, sum_bernoulliWeight, one_mul]

theorem fl_exp_add {α : Type*} [DecidableEq α] (S : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    powersetExp S p (fun T => f T + g T) = powersetExp S p f + powersetExp S p g := by
  unfold powersetExp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun T _ => by ring

theorem fl_exp_const_mul {α : Type*} [DecidableEq α] (S : Finset α) (p c : ℝ)
    (f : Finset α → ℝ) :
    powersetExp S p (fun T => c * f T) = c * powersetExp S p f := by
  unfold powersetExp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

theorem fl_exp_sum {α ι : Type*} [DecidableEq α] (S : Finset α) (p : ℝ) (s : Finset ι)
    (f : ι → Finset α → ℝ) :
    powersetExp S p (fun T => ∑ i ∈ s, f i T) = ∑ i ∈ s, powersetExp S p (f i) := by
  unfold powersetExp
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ => by rw [Finset.mul_sum]

theorem fl_exp_disj {α : Type*} [DecidableEq α] {S B : Finset α} (hB : B ⊆ S) (p : ℝ) :
    powersetExp S p (fun T => if Disjoint B T then (1 : ℝ) else 0) = (1 - p) ^ B.card := by
  rw [← powersetProb_disjoint S B hB p]
  unfold powersetProb
  refine fl_exp_congr S p fun T _ => ?_
  simp only [disjoint_comm]

theorem fl_exp_erase {α : Type*} [DecidableEq α] {S : Finset α} {e : α} (he : e ∈ S) (p : ℝ)
    (f : Finset α → ℝ) :
    (1 - p) * powersetExp S p (fun T => f (T.erase e))
      = powersetExp S p (fun T => if e ∈ T then 0 else f T) := by
  have hS : insert e (S.erase e) = S := Finset.insert_erase he
  have hne : e ∉ S.erase e := Finset.notMem_erase e S
  rw [← hS, powersetExp_insert hne, powersetExp_insert hne]
  have h1 : powersetExp (S.erase e) p (fun T => f (T.erase e)) = powersetExp (S.erase e) p f :=
    fl_exp_congr _ p fun T hT => by rw [Finset.erase_eq_of_notMem fun h => hne (hT h)]
  have h2 : powersetExp (S.erase e) p (fun T => f ((insert e T).erase e))
      = powersetExp (S.erase e) p f :=
    fl_exp_congr _ p fun T hT => by rw [Finset.erase_insert fun h => hne (hT h)]
  have h3 : powersetExp (S.erase e) p (fun T => if e ∈ T then 0 else f T)
      = powersetExp (S.erase e) p f :=
    fl_exp_congr _ p fun T hT => ite_eq_right fun h => hne (hT h)
  have h4 : powersetExp (S.erase e) p (fun T => if e ∈ insert e T then 0 else f (insert e T))
      = 0 := by
    refine Eq.trans ?_ (fl_exp_const (S.erase e) p 0)
    exact fl_exp_congr _ p fun T _ => ite_eq_left (Finset.mem_insert_self e T)
  rw [h1, h2, h3, h4]
  ring

/-! ### Part 2: Insertion calculus for matching partition functions -/

/-- Partition function over matchings with at most `m` members, with weights `w`. -/
noncomputable def flZ {n : ℕ} (m : ℕ) (w : Finset (Finset (Fin n)) → ℝ)
    (F : Finset (Finset (Fin n))) : ℝ :=
  ∑ 𝒮 ∈ matchingsIn m F, w 𝒮

/-- Insertion hypotheses: adding a disjoint label `W` multiplies the weight by `ρ_W e^{± δ}`. -/
structure FlIns {n : ℕ} (m : ℕ) (w : Finset (Finset (Fin n)) → ℝ) (Lam : Finset (Finset (Fin n)))
    (ρ : Finset (Fin n) → ℝ) (δ : ℝ) : Prop where
  hm : 1 ≤ m
  hδ0 : 0 ≤ δ
  hδ1 : δ ≤ 1
  hw : ∀ 𝒮, 0 < w 𝒮
  hρ : ∀ W, 0 ≤ ρ W
  hins : ∀ 𝒮 ∈ matchingsIn m Lam, ∀ W ∈ Lam, W ∉ 𝒮 → (∀ U ∈ 𝒮, Disjoint U W) → 𝒮.card + 1 ≤ m →
    ρ W * Real.exp (-δ) * w 𝒮 ≤ w (insert W 𝒮) ∧ w (insert W 𝒮) ≤ ρ W * Real.exp δ * w 𝒮

/-- Order-free bound for the probability that the random matching blocks the insertion of `W`. -/
noncomputable def flKappa {n : ℕ} (m : ℕ) (ρ : Finset (Fin n) → ℝ) (δ : ℝ) (W : Finset (Fin n))
    (F : Finset (Finset (Fin n))) : ℝ :=
  min 1 ((∑ U ∈ F.filter (fun U => ¬ Disjoint U W), ρ U * Real.exp δ)
    + (1 / (m : ℝ)) * ∑ U ∈ F, ρ U * Real.exp δ)

theorem mem_matchingsIn_iff {n m : ℕ} {F 𝒮 : Finset (Finset (Fin n))} :
    𝒮 ∈ matchingsIn m F ↔
      𝒮 ⊆ F ∧ (𝒮 : Set (Finset (Fin n))).PairwiseDisjoint id ∧ 𝒮.card ≤ m := by
  simp only [matchingsIn, Finset.mem_filter, Finset.mem_powerset]

theorem matchingsIn_mono_fl {n m : ℕ} {F F' : Finset (Finset (Fin n))} (h : F ⊆ F') :
    matchingsIn m F ⊆ matchingsIn m F' := by
  intro 𝒮 h𝒮
  rw [mem_matchingsIn_iff] at h𝒮 ⊢
  exact ⟨h𝒮.1.trans h, h𝒮.2⟩

theorem erase_mem_matchingsIn {n m : ℕ} {F 𝒮 : Finset (Finset (Fin n))} (W : Finset (Fin n))
    (h : 𝒮 ∈ matchingsIn m F) : 𝒮.erase W ∈ matchingsIn m F := by
  rw [mem_matchingsIn_iff] at h ⊢
  exact ⟨(Finset.erase_subset W 𝒮).trans h.1, h.2.1.subset (Finset.erase_subset W 𝒮),
    Finset.card_erase_le.trans h.2.2⟩

theorem flKappa_mono {n : ℕ} {m : ℕ} {ρ : Finset (Fin n) → ℝ} {δ : ℝ} (hρ : ∀ W, 0 ≤ ρ W)
    (W : Finset (Fin n)) {F F' : Finset (Finset (Fin n))} (h : F ⊆ F') :
    flKappa m ρ δ W F ≤ flKappa m ρ δ W F' := by
  have hnn : ∀ U, 0 ≤ ρ U * Real.exp δ := fun U => mul_nonneg (hρ U) (Real.exp_pos δ).le
  unfold flKappa
  refine min_le_min le_rfl (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h) fun U _ _ => hnn U
  · exact Finset.sum_le_sum_of_subset_of_nonneg h fun U _ _ => hnn U

theorem flKappa_nonneg {n : ℕ} {m : ℕ} {ρ : Finset (Fin n) → ℝ} {δ : ℝ} (hρ : ∀ W, 0 ≤ ρ W)
    (W : Finset (Fin n)) (F : Finset (Finset (Fin n))) : 0 ≤ flKappa m ρ δ W F := by
  have hnn : ∀ U, 0 ≤ ρ U * Real.exp δ := fun U => mul_nonneg (hρ U) (Real.exp_pos δ).le
  unfold flKappa
  exact le_min zero_le_one (add_nonneg (Finset.sum_nonneg fun U _ => hnn U)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun U _ => hnn U)))

theorem flKappa_le_one {n : ℕ} (m : ℕ) (ρ : Finset (Fin n) → ℝ) (δ : ℝ)
    (W : Finset (Fin n)) (F : Finset (Finset (Fin n))) : flKappa m ρ δ W F ≤ 1 :=
  min_le_left _ _

/-- Exact insertion recursion. -/
theorem flZ_insert {n m : ℕ} (w : Finset (Finset (Fin n)) → ℝ) {F : Finset (Finset (Fin n))}
    {W : Finset (Fin n)} (hW : W ∉ F) :
    flZ m w (insert W F) = flZ m w F
      + ∑ 𝒮 ∈ (matchingsIn m F).filter (fun 𝒮 => (∀ U ∈ 𝒮, Disjoint U W) ∧ 𝒮.card + 1 ≤ m),
          w (insert W 𝒮) := by
  unfold flZ
  rw [← Finset.sum_filter_add_sum_filter_not (matchingsIn m (insert W F)) (fun 𝒮 => W ∉ 𝒮) w]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext 𝒮
    simp only [Finset.mem_filter, mem_matchingsIn_iff]
    constructor
    · rintro ⟨⟨hsub, hrest⟩, hnot⟩
      exact ⟨(Finset.subset_insert_iff_of_notMem hnot).mp hsub, hrest⟩
    · rintro ⟨hsub, hrest⟩
      exact ⟨⟨hsub.trans (Finset.subset_insert W F), hrest⟩, fun hmem => hW (hsub hmem)⟩
  · refine (Finset.sum_nbij (fun 𝒮 => insert W 𝒮) ?_ ?_ ?_ ?_).symm
    · intro 𝒮 h𝒮
      simp only [Finset.mem_filter, mem_matchingsIn_iff, not_not] at h𝒮 ⊢
      have hWn : W ∉ 𝒮 := fun hm => hW (h𝒮.1.1 hm)
      refine ⟨⟨Finset.insert_subset_insert W h𝒮.1.1, ?_, ?_⟩, Finset.mem_insert_self W 𝒮⟩
      · rw [Finset.coe_insert]
        exact h𝒮.1.2.1.insert fun U hU _ => (h𝒮.2.1 U hU).symm
      · rw [Finset.card_insert_of_notMem hWn]
        exact h𝒮.2.2
    · intro 𝒮₁ h₁ 𝒮₂ h₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, mem_matchingsIn_iff] at h₁ h₂
      have hW₁ : W ∉ 𝒮₁ := fun hm => hW (h₁.1.1 hm)
      have hW₂ : W ∉ 𝒮₂ := fun hm => hW (h₂.1.1 hm)
      have := congrArg (fun T => T.erase W) heq
      simpa [Finset.erase_insert hW₁, Finset.erase_insert hW₂] using this
    · intro 𝒮 h𝒮
      simp only [Finset.mem_coe, Finset.mem_filter, mem_matchingsIn_iff, not_not] at h𝒮
      refine ⟨𝒮.erase W, ?_, Finset.insert_erase h𝒮.2⟩
      simp only [Finset.mem_coe, Finset.mem_filter, mem_matchingsIn_iff]
      refine ⟨⟨Finset.subset_insert_iff.mp h𝒮.1.1, h𝒮.1.2.1.subset (Finset.erase_subset W 𝒮),
        Finset.card_erase_le.trans h𝒮.1.2.2⟩, ?_, ?_⟩
      · intro U hU
        have hUe := Finset.mem_erase.mp hU
        exact h𝒮.1.2.1 hUe.2 h𝒮.2 hUe.1
      · rw [Finset.card_erase_of_mem h𝒮.2]
        have hpos : 1 ≤ 𝒮.card := Finset.card_pos.mpr ⟨W, h𝒮.2⟩
        have := h𝒮.1.2.2
        omega
    · intro _ _; rfl

theorem flZ_pos {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} (hw : ∀ 𝒮, 0 < w 𝒮)
    (F : Finset (Finset (Fin n))) : 0 < flZ m w F := by
  unfold flZ
  exact Finset.sum_pos (fun 𝒮 _ => hw 𝒮) ⟨∅, empty_mem_matchingsIn m F⟩

/-- A given label belongs to the random matching with probability at most `ρ_U e^δ`. -/
theorem flZ_member_le {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} {Lam : Finset (Finset (Fin n))}
    {ρ : Finset (Fin n) → ℝ} {δ : ℝ} (h : FlIns m w Lam ρ δ) {F : Finset (Finset (Fin n))}
    (hF : F ⊆ Lam) (U : Finset (Fin n)) (hU : U ∈ F) :
    ∑ 𝒮 ∈ (matchingsIn m F).filter (fun 𝒮 => U ∈ 𝒮), w 𝒮 ≤ ρ U * Real.exp δ * flZ m w F := by
  have hinj : Set.InjOn (fun 𝒮 : Finset (Finset (Fin n)) => 𝒮.erase U)
      ((matchingsIn m F).filter (fun 𝒮 => U ∈ 𝒮) : Set (Finset (Finset (Fin n)))) := by
    intro 𝒮₁ h₁ 𝒮₂ h₂ heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
    dsimp only at heq
    rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
  have hstep : ∀ 𝒮 ∈ (matchingsIn m F).filter (fun 𝒮 => U ∈ 𝒮),
      w 𝒮 ≤ ρ U * Real.exp δ * w (𝒮.erase U) := by
    intro 𝒮 h𝒮
    have h1 := Finset.mem_filter.mp h𝒮
    have h2 := mem_matchingsIn_iff.mp h1.1
    have h3 := (h.hins (𝒮.erase U) (matchingsIn_mono_fl hF (erase_mem_matchingsIn U h1.1)) U (hF hU)
      (Finset.notMem_erase U 𝒮) ?_ ?_).2
    · rwa [Finset.insert_erase h1.2] at h3
    · intro V hV
      have hVe := Finset.mem_erase.mp hV
      exact h2.2.1 hVe.2 h1.2 hVe.1
    · rw [Finset.card_erase_of_mem h1.2]
      have hpos : 1 ≤ 𝒮.card := Finset.card_pos.mpr ⟨U, h1.2⟩
      have := h2.2.2
      omega
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (h.hρ U) (Real.exp_pos δ).le)
  rw [← Finset.sum_image (f := w) hinj]
  unfold flZ
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun 𝒮 _ _ => (h.hw 𝒮).le
  intro 𝒮 h𝒮
  obtain ⟨𝒮', h1, rfl⟩ := Finset.mem_image.mp h𝒮
  exact erase_mem_matchingsIn U (Finset.mem_filter.mp h1).1

/-- The matchings that block `W` have relative weight at most `κ_W`. -/
theorem flZ_blocked_le {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} {Lam : Finset (Finset (Fin n))}
    {ρ : Finset (Fin n) → ℝ} {δ : ℝ} (h : FlIns m w Lam ρ δ) {F : Finset (Finset (Fin n))}
    (hF : F ⊆ Lam) (W : Finset (Fin n)) :
    (1 - flKappa m ρ δ W F) * flZ m w F
      ≤ ∑ 𝒮 ∈ (matchingsIn m F).filter (fun 𝒮 => (∀ U ∈ 𝒮, Disjoint U W) ∧ 𝒮.card + 1 ≤ m), w 𝒮 := by
  have hZ := flZ_pos h.hw (m := m) F
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr h.hm
  set good := (matchingsIn m F).filter (fun 𝒮 => (∀ U ∈ 𝒮, Disjoint U W) ∧ 𝒮.card + 1 ≤ m)
  have hgood0 : 0 ≤ ∑ 𝒮 ∈ good, w 𝒮 := Finset.sum_nonneg fun 𝒮 _ => (h.hw 𝒮).le
  set X := (∑ U ∈ F.filter (fun U => ¬ Disjoint U W), ρ U * Real.exp δ)
    + (1 / (m : ℝ)) * ∑ U ∈ F, ρ U * Real.exp δ with hX
  have hbad : ∑ 𝒮 ∈ (matchingsIn m F).filter
        (fun 𝒮 => ¬ ((∀ U ∈ 𝒮, Disjoint U W) ∧ 𝒮.card + 1 ≤ m)), w 𝒮 ≤ X * flZ m w F := by
    have hpt : ∀ 𝒮 ∈ (matchingsIn m F).filter
        (fun 𝒮 => ¬ ((∀ U ∈ 𝒮, Disjoint U W) ∧ 𝒮.card + 1 ≤ m)),
        w 𝒮 ≤ (∑ U ∈ F.filter (fun U => ¬ Disjoint U W), if U ∈ 𝒮 then w 𝒮 else 0)
          + (1 / (m : ℝ)) * ∑ U ∈ F, if U ∈ 𝒮 then w 𝒮 else 0 := by
      intro 𝒮 h𝒮
      have h1 := Finset.mem_filter.mp h𝒮
      have hsub := (mem_matchingsIn_iff.mp h1.1).1
      have hw0 := (h.hw 𝒮).le
      have hnn1 : 0 ≤ ∑ U ∈ F.filter (fun U => ¬ Disjoint U W), if U ∈ 𝒮 then w 𝒮 else 0 :=
        Finset.sum_nonneg fun U _ => by split_ifs <;> [exact hw0; exact le_rfl]
      have hnn2 : 0 ≤ ∑ U ∈ F, if U ∈ 𝒮 then w 𝒮 else 0 :=
        Finset.sum_nonneg fun U _ => by split_ifs <;> [exact hw0; exact le_rfl]
      by_cases hd : ∀ U ∈ 𝒮, Disjoint U W
      · have hc : m ≤ 𝒮.card := by
          by_contra hlt
          exact h1.2 ⟨hd, by omega⟩
        have hsum : ∑ U ∈ F, (if U ∈ 𝒮 then w 𝒮 else 0) = (𝒮.card : ℝ) * w 𝒮 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
            Finset.sum_const, nsmul_eq_mul]
        rw [hsum]
        have hc' : (m : ℝ) ≤ (𝒮.card : ℝ) := by exact_mod_cast hc
        have h2 : w 𝒮 ≤ (1 / (m : ℝ)) * ((𝒮.card : ℝ) * w 𝒮) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hm0, mul_comm]
          exact mul_le_mul_of_nonneg_right hc' hw0
        linarith only [h2, hnn1]
      · push Not at hd
        obtain ⟨U, hU, hUW⟩ := hd
        have h2 : w 𝒮 ≤ ∑ U ∈ F.filter (fun U => ¬ Disjoint U W), if U ∈ 𝒮 then w 𝒮 else 0 := by
          have h3 := Finset.single_le_sum
            (f := fun U => if U ∈ 𝒮 then w 𝒮 else 0) (s := F.filter (fun U => ¬ Disjoint U W))
            (fun U _ => by split_ifs <;> [exact hw0; exact le_rfl])
            (Finset.mem_filter.mpr ⟨hsub hU, hUW⟩)
          simpa only [hU, ite_true] using h3
        have h3 : 0 ≤ (1 / (m : ℝ)) * ∑ U ∈ F, if U ∈ 𝒮 then w 𝒮 else 0 :=
          mul_nonneg (by positivity) hnn2
        linarith only [h2, h3]
    have hmem : ∀ U ∈ F, ∑ 𝒮 ∈ matchingsIn m F, (if U ∈ 𝒮 then w 𝒮 else 0)
        ≤ ρ U * Real.exp δ * flZ m w F := by
      intro U hU
      rw [← Finset.sum_filter]
      exact flZ_member_le h hF U hU
    refine (Finset.sum_le_sum hpt).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ (matchingsIn m F))
      fun 𝒮 _ _ => ?_).trans ?_
    · have hw0 := (h.hw 𝒮).le
      exact add_nonneg (Finset.sum_nonneg fun U _ => by split_ifs <;> [exact hw0; exact le_rfl])
        (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun U _ => by split_ifs <;> [exact hw0; exact le_rfl]))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_comm (s := matchingsIn m F) (t := F), hX, add_mul, mul_assoc,
      Finset.sum_mul, Finset.sum_mul]
    refine add_le_add (Finset.sum_le_sum fun U hU => hmem U (Finset.mem_filter.mp hU).1)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun U hU => hmem U hU) (by positivity))
  have hsplit : flZ m w F = (∑ 𝒮 ∈ good, w 𝒮) + ∑ 𝒮 ∈ (matchingsIn m F).filter
        (fun 𝒮 => ¬ ((∀ U ∈ 𝒮, Disjoint U W) ∧ 𝒮.card + 1 ≤ m)), w 𝒮 :=
    (Finset.sum_filter_add_sum_filter_not (matchingsIn m F)
      (fun 𝒮 => (∀ U ∈ 𝒮, Disjoint U W) ∧ 𝒮.card + 1 ≤ m) w).symm
  unfold flKappa
  rw [← hX]
  rcases le_total 1 X with h1 | h1
  · rw [min_eq_left h1, sub_self, zero_mul]; exact hgood0
  · rw [min_eq_right h1]
    linarith only [hsplit, hbad]

theorem fl_log_one_add_mul_le {x c : ℝ} (hx : 0 ≤ x) (hc : 1 ≤ c) :
    Real.log (1 + c * x) ≤ c * Real.log (1 + x) := by
  have h := one_add_mul_self_le_rpow_one_add (s := x) (by linarith only [hx]) hc
  have h1 : 0 < 1 + c * x := by nlinarith only [hx, hc]
  have h2 := Real.log_le_log h1 h
  rwa [Real.log_rpow (by linarith only [hx])] at h2

theorem fl_le_log_one_add_mul {x c : ℝ} (hx : 0 ≤ x) (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    c * Real.log (1 + x) ≤ Real.log (1 + c * x) := by
  have h := rpow_one_add_le_one_add_mul_self (s := x) (by linarith only [hx]) hc0 hc
  have h1 : 0 < 1 + x := by linarith only [hx]
  have h2 := Real.log_le_log (Real.rpow_pos_of_pos h1 c) h
  rwa [Real.log_rpow h1] at h2

/-- **Single insertion:** `log Z` increases by `log (1 + ρ_W)` up to a relative error `2δ + κ_W`. -/
theorem flZ_log_insert {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} {Lam : Finset (Finset (Fin n))}
    {ρ : Finset (Fin n) → ℝ} {δ : ℝ} (h : FlIns m w Lam ρ δ) {F : Finset (Finset (Fin n))}
    (hF : F ⊆ Lam) {W : Finset (Fin n)} (hWL : W ∈ Lam) (hW : W ∉ F) :
    |Real.log (flZ m w (insert W F)) - Real.log (flZ m w F) - Real.log (1 + ρ W)|
      ≤ Real.log (1 + ρ W) * (2 * δ + flKappa m ρ δ W F) := by
  have hZ := flZ_pos h.hw (m := m) F
  have hρ := h.hρ W
  have hβ : 0 ≤ Real.log (1 + ρ W) := Real.log_nonneg (by linarith only [hρ])
  set κ := flKappa m ρ δ W F
  have hκ0 : 0 ≤ κ := flKappa_nonneg h.hρ W F
  have hκ1 : κ ≤ 1 := flKappa_le_one m ρ δ W F
  have hblock := flZ_blocked_le h hF W
  have hrec := flZ_insert (m := m) w hW
  set good := (matchingsIn m F).filter (fun 𝒮 => (∀ U ∈ 𝒮, Disjoint U W) ∧ 𝒮.card + 1 ≤ m)
  have hgood_le : ∑ 𝒮 ∈ good, w 𝒮 ≤ flZ m w F :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun 𝒮 _ _ => (h.hw 𝒮).le
  have hpt : ∀ 𝒮 ∈ good, ρ W * Real.exp (-δ) * w 𝒮 ≤ w (insert W 𝒮)
      ∧ w (insert W 𝒮) ≤ ρ W * Real.exp δ * w 𝒮 := by
    intro 𝒮 h𝒮
    have h1 := Finset.mem_filter.mp h𝒮
    exact h.hins 𝒮 (matchingsIn_mono_fl hF h1.1) W hWL
      (fun hm => hW ((mem_matchingsIn_iff.mp h1.1).1 hm)) h1.2.1 h1.2.2
  have hup : ∑ 𝒮 ∈ good, w (insert W 𝒮) ≤ ρ W * Real.exp δ * flZ m w F := by
    refine (Finset.sum_le_sum fun 𝒮 h𝒮 => (hpt 𝒮 h𝒮).2).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hgood_le (mul_nonneg hρ (Real.exp_pos δ).le)
  have hlo : ρ W * Real.exp (-δ) * ((1 - κ) * flZ m w F) ≤ ∑ 𝒮 ∈ good, w (insert W 𝒮) := by
    refine le_trans ?_ (Finset.sum_le_sum fun 𝒮 h𝒮 => (hpt 𝒮 h𝒮).1)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hblock (mul_nonneg hρ (Real.exp_pos _).le)
  have hZ' := flZ_pos h.hw (m := m) (insert W F)
  have hc1 : 1 ≤ Real.exp δ := Real.one_le_exp h.hδ0
  have hc2 : Real.exp δ ≤ 1 + 2 * δ := by
    have := Real.abs_exp_sub_one_le (x := δ) (by rw [abs_of_nonneg h.hδ0]; exact h.hδ1)
    rw [abs_of_nonneg h.hδ0] at this
    linarith only [le_abs_self (Real.exp δ - 1), this]
  have he0 : 0 < Real.exp (-δ) := Real.exp_pos _
  have he1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [h.hδ0])
  have he2 : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  rw [← Real.log_div hZ'.ne' hZ.ne']
  have hU : Real.log (flZ m w (insert W F) / flZ m w F) ≤ Real.exp δ * Real.log (1 + ρ W) := by
    refine le_trans (Real.log_le_log (div_pos hZ' hZ) ?_) (fl_log_one_add_mul_le hρ hc1)
    rw [div_le_iff₀ hZ, hrec]
    linarith only [hup]
  have hc0 : 0 ≤ Real.exp (-δ) * (1 - κ) := mul_nonneg he0.le (by linarith only [hκ1])
  have hc3 : Real.exp (-δ) * (1 - κ) ≤ 1 := by nlinarith only [he0, he1, hκ0, hκ1]
  have hL : Real.exp (-δ) * (1 - κ) * Real.log (1 + ρ W)
      ≤ Real.log (flZ m w (insert W F) / flZ m w F) := by
    refine le_trans (fl_le_log_one_add_mul hρ hc0 hc3) (Real.log_le_log ?_ ?_)
    · have := mul_nonneg hc0 hρ
      linarith only [this]
    · rw [le_div_iff₀ hZ, hrec]
      linarith only [hlo]
  have hc4 : 1 - (2 * δ + κ) ≤ Real.exp (-δ) * (1 - κ) := by
    nlinarith only [he0, he1, he2, hκ0, hκ1, h.hδ0]
  rw [abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_right hc4 hβ
    linarith only [this, hL]
  · have h1 := mul_le_mul_of_nonneg_right hc2 hβ
    have h2 := mul_nonneg hβ hκ0
    linarith only [h1, h2, hU]

/-- **Linearization over a set of insertions**, with an order-free error. -/
theorem flZ_log_union {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} {Lam : Finset (Finset (Fin n))}
    {ρ : Finset (Fin n) → ℝ} {δ : ℝ} (h : FlIns m w Lam ρ δ) {F D G : Finset (Finset (Fin n))}
    (hG : G ⊆ Lam) (hFG : F ⊆ G) (hDG : D ⊆ G) (hd : Disjoint F D) :
    |Real.log (flZ m w (F ∪ D)) - Real.log (flZ m w F) - ∑ W ∈ D, Real.log (1 + ρ W)|
      ≤ ∑ W ∈ D, Real.log (1 + ρ W) * (2 * δ + flKappa m ρ δ W (G.erase W)) := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert W D hWD ih =>
    have hWG : W ∈ G := hDG (Finset.mem_insert_self W D)
    have hDG' : D ⊆ G := (Finset.subset_insert W D).trans hDG
    have hd' : Disjoint F D := hd.mono_right (Finset.subset_insert W D)
    have hWF : W ∉ F := fun hm => (Finset.disjoint_left.mp hd hm) (Finset.mem_insert_self W D)
    have hWn : W ∉ F ∪ D := by
      rw [Finset.mem_union]; exact fun hm => hm.elim hWF hWD
    have hsub : F ∪ D ⊆ G.erase W := by
      intro U hU
      exact Finset.mem_erase.mpr ⟨fun he => hWn (he ▸ hU), Finset.union_subset hFG hDG' hU⟩
    have hβ : 0 ≤ Real.log (1 + ρ W) := Real.log_nonneg (by linarith only [h.hρ W])
    have h1 := flZ_log_insert h ((Finset.union_subset hFG hDG').trans hG) (hG hWG) hWn
    have h2 := mul_le_mul_of_nonneg_left (flKappa_mono (m := m) (δ := δ) h.hρ W hsub) hβ
    have h3 := ih hDG' hd'
    rw [Finset.union_insert, Finset.sum_insert hWD, Finset.sum_insert hWD]
    rw [abs_le] at h1 h3 ⊢
    constructor <;> linarith only [h1.1, h1.2, h2, h3.1, h3.2]

/-! ### Part 3: Mixed-size overlap sums -/

theorem fl_descFactorial_ratio {t n : ℕ} (ht : t ≤ n) (r : ℕ) :
    t.descFactorial r * n ^ r ≤ n.descFactorial r * t ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h1 : (t - r) * n ≤ (n - r) * t := by
      rw [Nat.sub_mul, Nat.sub_mul, mul_comm n t]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left r ht) _
    calc (t - r) * t.descFactorial r * (n ^ r * n)
        = ((t - r) * n) * (t.descFactorial r * n ^ r) := by ring
      _ ≤ ((n - r) * t) * (n.descFactorial r * t ^ r) := Nat.mul_le_mul h1 ih
      _ = (n - r) * n.descFactorial r * (t ^ r * t) := by ring

theorem fl_choose_ratio {t n : ℕ} (ht : t ≤ n) (r : ℕ) :
    t.choose r * n ^ r ≤ n.choose r * t ^ r := by
  have h := fl_descFactorial_ratio ht r
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos r)

theorem fl_hypergeom_le {n t t' r : ℕ} (ht : t ≤ n) (hrt : r ≤ t) (hrt' : r ≤ t') :
    t.choose r * (n - t).choose (t' - r) * n ^ r ≤ n.choose t' * t'.choose r * t ^ r := by
  rw [Nat.choose_mul hrt']
  have h1 : (n - t).choose (t' - r) ≤ (n - r).choose (t' - r) :=
    Nat.choose_le_choose _ (by omega)
  calc t.choose r * (n - t).choose (t' - r) * n ^ r
      = (t.choose r * n ^ r) * (n - t).choose (t' - r) := by ring
    _ ≤ (n.choose r * t ^ r) * (n - r).choose (t' - r) := Nat.mul_le_mul (fl_choose_ratio ht r) h1
    _ = n.choose r * (n - r).choose (t' - r) * t ^ r := by ring

/-- Numerical scale facts used by the overlap sums. -/
structure FlNum (n a : ℕ) (p : ℝ) : Prop where
  ha : 10 ≤ a
  hp0 : 0 < p
  hp1 : p ≤ 1 / 2
  han : (a : ℝ) ^ 20 ≤ (n : ℝ)
  hlo : (1 - p) ^ (a - 2) ≤ ((a : ℝ) / (n : ℝ)) ^ 2
  hhi : 1 ≤ (1 - p) ^ a * (n : ℝ) ^ 2

theorem FlNum.ha' {n a : ℕ} {p : ℝ} (h : FlNum n a p) : (10 : ℝ) ≤ (a : ℝ) := by
  exact_mod_cast h.ha

theorem FlNum.hn0 {n a : ℕ} {p : ℝ} (h : FlNum n a p) : (0 : ℝ) < (n : ℝ) :=
  lt_of_lt_of_le (pow_pos (lt_of_lt_of_le (by norm_num) h.ha') 20) h.han

theorem FlNum.pow_le {n a : ℕ} {p : ℝ} (h : FlNum n a p) {i : ℕ} (hi : i ≤ 20) :
    (a : ℝ) ^ i ≤ (n : ℝ) :=
  (pow_le_pow_right₀ (by linarith only [h.ha']) hi).trans h.han

theorem FlNum.han' {n a : ℕ} {p : ℝ} (h : FlNum n a p) : a ≤ n := by
  have := h.pow_le (i := 1) (by norm_num)
  rw [pow_one] at this
  exact_mod_cast this

/-- Low overlaps: `(a² / n)^r (1 - p)^{-B_r} ≤ a^8 / n²` for `2 ≤ r ≤ a / 2`. -/
theorem fl_low_factor {n a r : ℕ} {p : ℝ} (h : FlNum n a p) (hr2 : 2 ≤ r) (hra : 2 * r ≤ a) :
    ((a : ℝ) ^ 2 / (n : ℝ)) ^ r ≤ ((a : ℝ) ^ 8 / (n : ℝ) ^ 2) * (1 - p) ^ (r.choose 2) := by
  have ha := h.ha'
  have hn := h.hn0
  have hx0 : (1 / 2 : ℝ) ≤ 1 - p := by linarith only [h.hp1]
  have hx1 : 1 - p ≤ 1 := by linarith only [h.hp0]
  have hxp : 0 < 1 - p := by linarith only [hx0]
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith only [ha]
  have hy0 : 0 ≤ (a : ℝ) ^ 2 / (n : ℝ) := by positivity
  rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | hr4
  · have hB : (2 : ℕ).choose 2 = 1 := by decide
    rw [hB, pow_one, div_pow, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 4 := one_le_pow₀ (by linarith only [ha])
    have h2 : (2 : ℝ) ≤ (a : ℝ) ^ 4 := by
      calc (2 : ℝ) ≤ (a : ℝ) ^ 1 := by rw [pow_one]; linarith only [ha]
        _ ≤ (a : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith only [ha]) (by norm_num)
    have h3 : 0 ≤ (a : ℝ) ^ 4 := by positivity
    have h4 : (2 : ℝ) * (1 / 2) ≤ (a : ℝ) ^ 4 * (1 - p) := mul_le_mul h2 hx0 (by norm_num) h3
    calc ((a : ℝ) ^ 2) ^ 2 = (a : ℝ) ^ 4 * 1 := by ring
      _ ≤ (a : ℝ) ^ 4 * ((a : ℝ) ^ 4 * (1 - p)) := mul_le_mul_of_nonneg_left (by linarith only [h4]) h3
      _ = (a : ℝ) ^ 8 * (1 - p) := by ring
  · have hB : (3 : ℕ).choose 2 = 3 := by decide
    have h8 : (1 / 2 : ℝ) ^ 3 ≤ (1 - p) ^ 3 := pow_le_pow_left₀ (by norm_num) hx0 3
    have h2n : (8 : ℝ) ≤ (n : ℝ) := by
      have := h.pow_le (i := 1) (by norm_num)
      rw [pow_one] at this; linarith only [this, ha]
    rw [hB, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 0 ≤ (a : ℝ) ^ 6 * (n : ℝ) ^ 2 := by positivity
    have h5 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := one_le_pow₀ (by linarith only [ha])
    have h6 : (1 : ℝ) ≤ (1 - p) ^ 3 * (n : ℝ) := by
      calc (1 : ℝ) = (1 / 2 : ℝ) ^ 3 * 8 := by norm_num
        _ ≤ (1 - p) ^ 3 * (n : ℝ) := mul_le_mul h8 h2n (by norm_num) (by positivity)
    have h7 : (1 : ℝ) * 1 ≤ (a : ℝ) ^ 2 * ((1 - p) ^ 3 * (n : ℝ)) :=
      mul_le_mul h5 h6 (by norm_num) (by positivity)
    calc ((a : ℝ) ^ 2) ^ 3 * (n : ℝ) ^ 2 = ((a : ℝ) ^ 6 * (n : ℝ) ^ 2) * 1 := by ring
      _ ≤ ((a : ℝ) ^ 6 * (n : ℝ) ^ 2) * ((a : ℝ) ^ 2 * ((1 - p) ^ 3 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith only [h7]) h3
      _ = (a : ℝ) ^ 8 * (1 - p) ^ 3 * (n : ℝ) ^ 3 := by ring
  · set z := Real.sqrt (n : ℝ) with hz
    have hz0 : 0 < z := Real.sqrt_pos.mpr hn
    have hzz : z ^ 2 = (n : ℝ) := Real.sq_sqrt hn.le
    have hB4 : 4 * r.choose 2 ≤ a * r := by
      have h1 : r.choose 2 * 2 = r * (r - 1) := by
        rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self r).two_dvd
      have h2 : r * (r - 1) * 2 ≤ r * a := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left r (by omega)
      rw [mul_comm a r]; omega
    have hkey : 1 ≤ (1 - p) ^ (r.choose 2) * z ^ r := by
      by_contra hlt
      push Not at hlt
      have hnn : 0 ≤ (1 - p) ^ (r.choose 2) * z ^ r := by positivity
      have h1 : ((1 - p) ^ (r.choose 2) * z ^ r) ^ 4 < 1 := pow_lt_one₀ hnn hlt (by norm_num)
      have h2 : 1 ≤ ((1 - p) ^ a * (n : ℝ) ^ 2) ^ r := one_le_pow₀ h.hhi
      have h3 : ((1 - p) ^ a * (n : ℝ) ^ 2) ^ r ≤ ((1 - p) ^ (r.choose 2) * z ^ r) ^ 4 := by
        have h4 : ((1 - p) ^ (r.choose 2) * z ^ r) ^ 4
            = (1 - p) ^ (4 * r.choose 2) * ((n : ℝ) ^ 2) ^ r := by
          rw [← hzz]; ring
        rw [h4, mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hxp.le hx1 hB4) (by positivity)
      linarith only [h1, h2, h3]
    have hu1 : (a : ℝ) ^ 2 / (n : ℝ) * z ≤ 1 := by
      have h1 : (a : ℝ) ^ 2 ≤ z := by
        rw [hz]
        refine Real.le_sqrt_of_sq_le ?_
        rw [← pow_mul]; exact h.pow_le (by norm_num)
      rw [div_mul_eq_mul_div, div_le_one hn, ← hzz, sq z]
      exact mul_le_mul_of_nonneg_right h1 hz0.le
    have hu0 : 0 ≤ (a : ℝ) ^ 2 / (n : ℝ) * z := by positivity
    have h5 : ((a : ℝ) ^ 2 / (n : ℝ) * z) ^ r ≤ ((a : ℝ) ^ 2 / (n : ℝ) * z) ^ 4 :=
      pow_le_pow_of_le_one hu0 hu1 hr4
    have h6 : ((a : ℝ) ^ 2 / (n : ℝ) * z) ^ 4 = (a : ℝ) ^ 8 / (n : ℝ) ^ 2 := by
      have : z ^ 4 = (n : ℝ) ^ 2 := by rw [← hzz]; ring
      rw [mul_pow, div_pow, this]
      field_simp
    calc ((a : ℝ) ^ 2 / (n : ℝ)) ^ r
        ≤ ((a : ℝ) ^ 2 / (n : ℝ)) ^ r * ((1 - p) ^ (r.choose 2) * z ^ r) :=
          le_mul_of_one_le_right (by positivity) hkey
      _ = ((a : ℝ) ^ 2 / (n : ℝ) * z) ^ r * (1 - p) ^ (r.choose 2) := by rw [mul_pow]; ring
      _ ≤ ((a : ℝ) ^ 8 / (n : ℝ) ^ 2) * (1 - p) ^ (r.choose 2) :=
          mul_le_mul_of_nonneg_right (h5.trans h6.le) (by positivity)

/-- Low overlaps: a hypergeometric term is at most `μ_{t'} (a² / n)^r (1 - p)^{-B_r}`. -/
theorem fl_term_low {n a t t' r : ℕ} {p : ℝ} (h : FlNum n a p) (hta : t ≤ a) (hta' : t' ≤ a)
    (hrt : r ≤ t) (hrt' : r ≤ t') {C : ℝ}
    (hC : ((a : ℝ) ^ 2 / (n : ℝ)) ^ r ≤ C * (1 - p) ^ (r.choose 2)) :
    (t.choose r : ℝ) * ((n - t).choose (t' - r) : ℝ) * (1 - p) ^ (t'.choose 2 - r.choose 2)
      ≤ v3Mu n p t' * C := by
  have hn := h.hn0
  have hxp : 0 < 1 - p := by linarith only [h.hp1]
  have han := h.han'
  have h1 : (t.choose r : ℝ) * ((n - t).choose (t' - r) : ℝ) * (n : ℝ) ^ r
      ≤ (n.choose t' : ℝ) * (t'.choose r : ℝ) * (t : ℝ) ^ r := by
    exact_mod_cast fl_hypergeom_le (hta.trans han) hrt hrt'
  have h2 : (t'.choose r : ℝ) * (t : ℝ) ^ r ≤ ((a : ℝ) ^ 2) ^ r := by
    have h3 : (t'.choose r : ℝ) ≤ (a : ℝ) ^ r := by
      have h4 : (t'.choose r : ℝ) ≤ (t' : ℝ) ^ r := by exact_mod_cast Nat.choose_le_pow t' r
      exact h4.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hta') r)
    have h5 : (t : ℝ) ^ r ≤ (a : ℝ) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hta) r
    calc (t'.choose r : ℝ) * (t : ℝ) ^ r ≤ (a : ℝ) ^ r * (a : ℝ) ^ r :=
          mul_le_mul h3 h5 (by positivity) (by positivity)
      _ = ((a : ℝ) ^ 2) ^ r := by ring
  have h6 : (t.choose r : ℝ) * ((n - t).choose (t' - r) : ℝ)
      ≤ (n.choose t' : ℝ) * ((a : ℝ) ^ 2 / (n : ℝ)) ^ r := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hBr : r.choose 2 ≤ t'.choose 2 := Nat.choose_le_choose 2 hrt'
  have hsplit : (1 - p) ^ (r.choose 2) * (1 - p) ^ (t'.choose 2 - r.choose 2)
      = (1 - p) ^ (t'.choose 2) := by
    rw [← pow_add]; congr 1; omega
  have hq0 : 0 ≤ (1 - p) ^ (t'.choose 2 - r.choose 2) := by positivity
  calc (t.choose r : ℝ) * ((n - t).choose (t' - r) : ℝ) * (1 - p) ^ (t'.choose 2 - r.choose 2)
      ≤ (n.choose t' : ℝ) * (C * (1 - p) ^ (r.choose 2)) * (1 - p) ^ (t'.choose 2 - r.choose 2) :=
        mul_le_mul_of_nonneg_right
          (h6.trans (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _))) hq0
    _ = (n.choose t' : ℝ) * ((1 - p) ^ (r.choose 2) * (1 - p) ^ (t'.choose 2 - r.choose 2)) * C := by
        ring
    _ = v3Mu n p t' * C := by rw [hsplit]; rfl

theorem fl_add_choose_two (r j : ℕ) : (r + j).choose 2 = r.choose 2 + r * j + j.choose 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (r + j + 1).choose 2 = (r + j).choose 1 + (r + j).choose 2 := Nat.choose_succ_succ _ 1
    have h2 : (j + 1).choose 2 = j.choose 1 + j.choose 2 := Nat.choose_succ_succ _ 1
    rw [← add_assoc, h1, h2, ih, Nat.choose_one_right, Nat.choose_one_right]
    ring

/-- High overlaps: every hypergeometric term with `t' / 2 ≤ r < t'` is at most `a^6 / n`. -/
theorem fl_term_high {n a t t' r : ℕ} {p : ℝ} (h : FlNum n a p) (hta : t ≤ a)
    (hta1' : a - 1 ≤ t') (hta' : t' ≤ a) (hrt : r ≤ t) (hr : r < t') (hr2 : t' ≤ 2 * r) :
    (t.choose r : ℝ) * ((n - t).choose (t' - r) : ℝ) * (1 - p) ^ (t'.choose 2 - r.choose 2)
      ≤ (a : ℝ) ^ 6 / (n : ℝ) := by
  have hn := h.hn0
  have ha := h.ha'
  have ha10 := h.ha
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith only [ha]
  have hx1 : 1 - p ≤ 1 := by linarith only [h.hp0]
  have hxp : 0 < 1 - p := by linarith only [h.hp1]
  obtain ⟨j, hj⟩ : ∃ j, t' = r + j := ⟨t' - r, by omega⟩
  have hj1 : 1 ≤ j := by omega
  have hsub : t' - r = j := by omega
  have hc1 : (t.choose r : ℝ) ≤ (a : ℝ) ^ (j + 1) := by
    have h1 : (t.choose r : ℝ) ≤ (t : ℝ) ^ (t - r) := by
      rw [← Nat.choose_symm hrt]; exact_mod_cast Nat.choose_le_pow t (t - r)
    refine (h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hta) _)).trans ?_
    exact pow_le_pow_right₀ (by linarith only [ha]) (by omega)
  have hc2 : ((n - t).choose (t' - r) : ℝ) ≤ (n : ℝ) ^ j := by
    rw [hsub]
    have h1 : ((n - t).choose j : ℝ) ≤ ((n - t : ℕ) : ℝ) ^ j := by
      exact_mod_cast Nat.choose_le_pow (n - t) j
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n t) j)
  have hc3 : (t.choose r : ℝ) * ((n - t).choose (t' - r) : ℝ) ≤ (a : ℝ) ^ (j + 1) * (n : ℝ) ^ j :=
    mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
  have hq0 : 0 ≤ (1 - p) ^ (t'.choose 2 - r.choose 2) := by positivity
  refine (mul_le_mul_of_nonneg_right hc3 hq0).trans ?_
  have hB1 : t'.choose 2 = r.choose 2 + (r * j + j.choose 2) := by
    rw [hj, fl_add_choose_two]
    ring
  have hD : t'.choose 2 - r.choose 2 = r * j + j.choose 2 := by omega
  rw [hD]
  rcases (by omega : j = 1 ∨ 2 ≤ j) with rfl | hj2
  · have h1 : (1 - p) ^ (r * 1 + (1 : ℕ).choose 2) ≤ ((a : ℝ) / (n : ℝ)) ^ 2 :=
      (pow_le_pow_of_le_one hxp.le hx1 (by
        have : (1 : ℕ).choose 2 = 0 := by decide
        rw [this]; omega)).trans h.hlo
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have h2 : (a : ℝ) ^ (1 + 1) * (n : ℝ) ^ 1 * ((a : ℝ) / (n : ℝ)) ^ 2 = (a : ℝ) ^ 4 / (n : ℝ) := by
      field_simp
    rw [h2]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [ha]) (by norm_num)) hn.le
  · set y := Real.sqrt ((a : ℝ) / (n : ℝ)) with hy
    have hy0 : 0 < y := Real.sqrt_pos.mpr (by positivity)
    have hyy : y ^ 2 = (a : ℝ) / (n : ℝ) := Real.sq_sqrt (by positivity)
    have hexp : (a - 2) * (3 * j) ≤ 4 * (r * j + j.choose 2) := by
      have h1 : j.choose 2 * 2 = j * (j - 1) := by
        rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self j).two_dvd
      have h2 : j * (3 * (a - 2)) ≤ j * (4 * r + 2 * (j - 1)) := Nat.mul_le_mul_left j (by omega)
      have h3 : j * (4 * r + 2 * (j - 1)) = 4 * (r * j) + 2 * (j * (j - 1)) := by ring
      have h4 : (a - 2) * (3 * j) = j * (3 * (a - 2)) := by ring
      omega
    have h1 : (1 - p) ^ (r * j + j.choose 2) ≤ y ^ (3 * j) := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      calc ((1 - p) ^ (r * j + j.choose 2)) ^ 4 = (1 - p) ^ (4 * (r * j + j.choose 2)) := by
            rw [← pow_mul]; ring_nf
        _ ≤ (1 - p) ^ ((a - 2) * (3 * j)) := pow_le_pow_of_le_one hxp.le hx1 hexp
        _ = ((1 - p) ^ (a - 2)) ^ (3 * j) := pow_mul _ _ _
        _ ≤ (((a : ℝ) / (n : ℝ)) ^ 2) ^ (3 * j) := pow_le_pow_left₀ (by positivity) h.hlo _
        _ = (y ^ (3 * j)) ^ 4 := by rw [← hyy]; ring
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have hu : (a : ℝ) * (n : ℝ) * y ^ 3 = (a : ℝ) ^ 2 * y := by
      have : y ^ 3 = y ^ 2 * y := by ring
      rw [this, hyy]; field_simp
    have hu1 : (a : ℝ) ^ 2 * y ≤ 1 := by
      have h2 : ((a : ℝ) ^ 2 * y) ^ 2 ≤ 1 := by
        rw [mul_pow, hyy, ← mul_div_assoc, div_le_one hn]
        have h3 : ((a : ℝ) ^ 2) ^ 2 * (a : ℝ) = (a : ℝ) ^ 5 := by ring
        rw [h3]; exact h.pow_le (by norm_num)
      exact (sq_le_one_iff₀ (by positivity)).mp h2
    calc (a : ℝ) ^ (j + 1) * (n : ℝ) ^ j * y ^ (3 * j)
        = (a : ℝ) * ((a : ℝ) * (n : ℝ) * y ^ 3) ^ j := by rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ = (a : ℝ) * ((a : ℝ) ^ 2 * y) ^ j := by rw [hu]
      _ ≤ (a : ℝ) * ((a : ℝ) ^ 2 * y) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hu1 hj2) ha0.le
      _ = (a : ℝ) ^ 6 / (n : ℝ) := by rw [mul_pow, hyy]; ring

/-- Number of `t'`-sets meeting a fixed `t`-set in exactly `r` vertices. -/
theorem fl_card_inter_le {n t t' r : ℕ} (W : Finset (Fin n)) (hW : W.card = t) :
    (((Finset.univ : Finset (Fin n)).powersetCard t').filter (fun U => (W ∩ U).card = r)).card
      ≤ t.choose r * (n - t).choose (t' - r) := by
  have h1 : (W.powersetCard r ×ˢ Wᶜ.powersetCard (t' - r)).card
      = t.choose r * (n - t).choose (t' - r) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hW,
      Finset.card_compl, Fintype.card_fin, hW]
  rw [← h1]
  refine Finset.card_le_card_of_injOn (fun U => (W ∩ U, U \ W)) ?_ ?_
  · intro U hU
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hU)
    have h3 := (Finset.mem_powersetCard.mp h2.1).2
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_left, h2.2⟩, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩)
    · intro v hv
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2
    · have h4 := Finset.card_sdiff_add_card_inter U W
      rw [Finset.inter_comm] at h4
      have h5 := h2.2
      dsimp only
      omega
  · intro U _ V _ heq
    simp only [Prod.mk.injEq] at heq
    ext v
    have h2 := congrArg (fun S => v ∈ S) heq.1
    have h3 := congrArg (fun S => v ∈ S) heq.2
    simp only [Finset.mem_inter, Finset.mem_sdiff, eq_iff_iff] at h2 h3
    tauto

/-- Bound for the contribution of overlap `r`. -/
noncomputable def flUb (n a : ℕ) (p : ℝ) (t t' r : ℕ) : ℝ :=
  if r = 0 then v3Mu n p t'
  else if r = 1 then v3Mu n p t' * ((a : ℝ) ^ 2 / (n : ℝ))
  else v3Mu n p t' * ((a : ℝ) ^ 8 / (n : ℝ) ^ 2) + (a : ℝ) ^ 6 / (n : ℝ)
    + if r = t' ∧ t' < t then (a : ℝ) else 0

theorem flUb_nonneg {n a : ℕ} {p : ℝ} (h : FlNum n a p) (t t' r : ℕ) :
    0 ≤ flUb n a p t t' r := by
  have hμ : 0 ≤ v3Mu n p t' := v3Mu_nonneg n t' (by linarith only [h.hp1])
  unfold flUb
  split_ifs <;> positivity

/-- Contribution of the pairs with overlap exactly `r`. -/
theorem fl_fiber_le {n a t t' : ℕ} {p : ℝ} (h : FlNum n a p) (hta1 : a - 1 ≤ t) (hta : t ≤ a)
    (hta1' : a - 1 ≤ t') (hta' : t' ≤ a) {W : Finset (Fin n)} (hW : W.card = t) (r : ℕ) :
    ∑ U ∈ ((Finset.univ : Finset (Fin n)).powersetCard t').filter
        (fun U => U ≠ W ∧ (W ∩ U).card = r), (1 - p) ^ (indepEdges W ∪ indepEdges U).card
      ≤ (1 - p) ^ (t.choose 2) * flUb n a p t t' r := by
  have hxp : 0 < 1 - p := by linarith only [h.hp1]
  have ha10 := h.ha
  set 𝒟 := ((Finset.univ : Finset (Fin n)).powersetCard t').filter
        (fun U => U ≠ W ∧ (W ∩ U).card = r)
  have hub := flUb_nonneg h t t' r
  have hrhs : 0 ≤ (1 - p) ^ (t.choose 2) * flUb n a p t t' r := by positivity
  rcases Finset.eq_empty_or_nonempty 𝒟 with he | ⟨U₀, hU₀⟩
  · rw [he, Finset.sum_empty]; exact hrhs
  have h0 := Finset.mem_filter.mp hU₀
  have hU₀c := (Finset.mem_powersetCard.mp h0.1).2
  have hrt : r ≤ t := by rw [← h0.2.2, ← hW]; exact Finset.card_le_card Finset.inter_subset_left
  have hrt' : r ≤ t' := by rw [← h0.2.2, ← hU₀c]; exact Finset.card_le_card Finset.inter_subset_right
  have hBr : r.choose 2 ≤ t'.choose 2 := Nat.choose_le_choose 2 hrt'
  have hterm : ∀ U ∈ 𝒟, (1 - p) ^ (indepEdges W ∪ indepEdges U).card
      = (1 - p) ^ (t.choose 2) * (1 - p) ^ (t'.choose 2 - r.choose 2) := by
    intro U hU
    have h1 := Finset.mem_filter.mp hU
    have h2 := (Finset.mem_powersetCard.mp h1.1).2
    rw [card_union_indepEdges, h1.2.2, hW, h2, ← pow_add]
    congr 1; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (𝒟.card : ℝ) ≤ (t.choose r : ℝ) * ((n - t).choose (t' - r) : ℝ) := by
    have h1 : 𝒟.card ≤ (((Finset.univ : Finset (Fin n)).powersetCard t').filter
        (fun U => (W ∩ U).card = r)).card :=
      Finset.card_le_card (Finset.monotone_filter_right _ fun U _ hU => hU.2)
    exact_mod_cast h1.trans (fl_card_inter_le W hW)
  have hq0 : 0 ≤ (1 - p) ^ (t'.choose 2 - r.choose 2) := by positivity
  have hgoal : (t.choose r : ℝ) * ((n - t).choose (t' - r) : ℝ)
      * (1 - p) ^ (t'.choose 2 - r.choose 2) ≤ flUb n a p t t' r := by
    have hμ : 0 ≤ v3Mu n p t' := v3Mu_nonneg n t' (by linarith only [h.hp1])
    have hnn1 : 0 ≤ v3Mu n p t' * ((a : ℝ) ^ 8 / (n : ℝ) ^ 2) := by positivity
    have hnn2 : 0 ≤ (a : ℝ) ^ 6 / (n : ℝ) := by positivity
    unfold flUb
    by_cases hr0 : r = 0
    · rw [ite_eq_left hr0]
      have := fl_term_low h hta hta' hrt hrt' (C := 1) (by subst hr0; simp)
      rwa [mul_one] at this
    rw [ite_eq_right hr0]
    by_cases hr1 : r = 1
    · rw [ite_eq_left hr1]
      exact fl_term_low h hta hta' hrt hrt' (by
        subst hr1
        have : (1 : ℕ).choose 2 = 0 := by decide
        rw [this, pow_one, pow_zero, mul_one])
    rw [ite_eq_right hr1]
    by_cases hrT : r = t'
    · have hlt : t' < t := by
        rcases lt_or_ge t' t with hlt | hge
        · exact hlt
        · exfalso
          have h1 : W ∩ U₀ = U₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [h0.2.2, hU₀c, hrT])
          have h2 : W ∩ U₀ = W := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [h0.2.2, hW, hrT]; exact hge)
          exact h0.2.1 (h1.symm.trans h2)
      rw [ite_eq_left ⟨hrT, hlt⟩, hrT, Nat.sub_self, Nat.sub_self, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, mul_one]
      have hct : (t.choose t' : ℝ) ≤ (a : ℝ) := by
        have h1 : t.choose t' = t := by
          have : t' = t - 1 := by omega
          rw [this, Nat.choose_symm (by omega : 1 ≤ t), Nat.choose_one_right]
        rw [h1]; exact_mod_cast hta
      linarith only [hct, hnn1, hnn2]
    · have hnn3 : (0 : ℝ) ≤ if r = t' ∧ t' < t then (a : ℝ) else 0 := by split_ifs <;> positivity
      rcases le_total (2 * r) t' with hlow | hhigh
      · have := fl_term_low h hta hta' hrt hrt' (fl_low_factor h (by omega) (by omega))
        linarith only [this, hnn2, hnn3]
      · have := fl_term_high h hta hta1' hta' hrt (by omega) hhigh
        linarith only [this, hnn1, hnn3]
  calc (𝒟.card : ℝ) * ((1 - p) ^ (t.choose 2) * (1 - p) ^ (t'.choose 2 - r.choose 2))
      ≤ (t.choose r : ℝ) * ((n - t).choose (t' - r) : ℝ)
          * ((1 - p) ^ (t.choose 2) * (1 - p) ^ (t'.choose 2 - r.choose 2)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (1 - p) ^ (t.choose 2) * ((t.choose r : ℝ) * ((n - t).choose (t' - r) : ℝ)
          * (1 - p) ^ (t'.choose 2 - r.choose 2)) := by ring
    _ ≤ (1 - p) ^ (t.choose 2) * flUb n a p t t' r :=
        mul_le_mul_of_nonneg_left hgoal (by positivity)

/-- Summation over a range of overlaps. -/
theorem fl_overlap_range {n a t t' : ℕ} {p : ℝ} (h : FlNum n a p) (hta1 : a - 1 ≤ t) (hta : t ≤ a)
    (hta1' : a - 1 ≤ t') (hta' : t' ≤ a) {W : Finset (Fin n)} (hW : W.card = t) (J : Finset ℕ) :
    ∑ U ∈ ((Finset.univ : Finset (Fin n)).powersetCard t').filter
        (fun U => U ≠ W ∧ (W ∩ U).card ∈ J), (1 - p) ^ (indepEdges W ∪ indepEdges U).card
      ≤ (1 - p) ^ (t.choose 2) * ∑ r ∈ J, flUb n a p t t' r := by
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun r _ => fl_fiber_le h hta1 hta hta1' hta' hW r)
  rw [← Finset.sum_fiberwise_of_maps_to (t := J) (g := fun U => (W ∩ U).card)
    (fun U hU => (Finset.mem_filter.mp hU).2.2)]
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr ?_ fun _ _ => rfl
  ext U
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2, _⟩, h4⟩; exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩; exact ⟨⟨h1, h2, h4 ▸ hr⟩, h4⟩

/-- `∑_{2 ≤ r ≤ a}` of the overlap bounds. -/
theorem flUb_sum_two {n a : ℕ} {p : ℝ} (h : FlNum n a p) (t t' : ℕ) :
    ∑ r ∈ Finset.Icc 2 a, flUb n a p t t' r
      ≤ v3Mu n p t' * ((a : ℝ) ^ 9 / (n : ℝ) ^ 2) + (a : ℝ) ^ 7 / (n : ℝ)
        + if t' < t then (a : ℝ) else 0 := by
  have ha := h.ha'
  have hn := h.hn0
  have hμ : 0 ≤ v3Mu n p t' := v3Mu_nonneg n t' (by linarith only [h.hp1])
  have hite : (0 : ℝ) ≤ if t' < t then (a : ℝ) else 0 := by split_ifs <;> positivity
  have h1 : ∀ r ∈ Finset.Icc 2 a, flUb n a p t t' r
      = (v3Mu n p t' * ((a : ℝ) ^ 8 / (n : ℝ) ^ 2) + (a : ℝ) ^ 6 / (n : ℝ))
        + if r = t' then (if t' < t then (a : ℝ) else 0) else 0 := by
    intro r hr
    have h2 := (Finset.mem_Icc.mp hr).1
    unfold flUb
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    by_cases h3 : r = t' <;> by_cases h4 : t' < t <;> simp [h3, h4]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite_eq']
  have hc : ((Finset.Icc 2 a).card : ℝ) ≤ (a : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : a + 1 - 2 ≤ a)
  have h5 : ((Finset.Icc 2 a).card : ℝ)
      * (v3Mu n p t' * ((a : ℝ) ^ 8 / (n : ℝ) ^ 2) + (a : ℝ) ^ 6 / (n : ℝ))
      ≤ (a : ℝ) * (v3Mu n p t' * ((a : ℝ) ^ 8 / (n : ℝ) ^ 2) + (a : ℝ) ^ 6 / (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have h6 : (a : ℝ) * (v3Mu n p t' * ((a : ℝ) ^ 8 / (n : ℝ) ^ 2) + (a : ℝ) ^ 6 / (n : ℝ))
      = v3Mu n p t' * ((a : ℝ) ^ 9 / (n : ℝ) ^ 2) + (a : ℝ) ^ 7 / (n : ℝ) := by ring
  have h7 : (if t' ∈ Finset.Icc 2 a then (if t' < t then (a : ℝ) else 0) else 0)
      ≤ if t' < t then (a : ℝ) else 0 := by
    by_cases h8 : t' ∈ Finset.Icc 2 a
    · rw [ite_eq_left h8]
    · rw [ite_eq_right h8]; exact hite
  linarith only [h5, h6, h7]

/-- `∑_{1 ≤ r ≤ a}` of the overlap bounds. -/
theorem flUb_sum_one {n a : ℕ} {p : ℝ} (h : FlNum n a p) (t t' : ℕ) :
    ∑ r ∈ Finset.Icc 1 a, flUb n a p t t' r
      ≤ v3Mu n p t' * (2 * (a : ℝ) ^ 2 / (n : ℝ)) + (a : ℝ) ^ 7 / (n : ℝ)
        + if t' < t then (a : ℝ) else 0 := by
  have ha10 := h.ha
  have ha := h.ha'
  have hn := h.hn0
  have hμ : 0 ≤ v3Mu n p t' := v3Mu_nonneg n t' (by linarith only [h.hp1])
  have hJ : Finset.Icc 1 a = insert 1 (Finset.Icc 2 a) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hJ, Finset.sum_insert (by simp)]
  have h1 := flUb_sum_two h t t'
  have h2 : flUb n a p t t' 1 = v3Mu n p t' * ((a : ℝ) ^ 2 / (n : ℝ)) := by simp [flUb]
  have h3 : (a : ℝ) ^ 9 / (n : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 / (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hn]
    have h4 := mul_le_mul_of_nonneg_left (h.pow_le (i := 7) (by norm_num))
      (by positivity : 0 ≤ (a : ℝ) ^ 2 * (n : ℝ))
    calc (a : ℝ) ^ 9 * (n : ℝ) = (a : ℝ) ^ 2 * (n : ℝ) * (a : ℝ) ^ 7 := by ring
      _ ≤ _ := h4
      _ = (a : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
  have h5 := mul_le_mul_of_nonneg_left h3 hμ
  have h6 : v3Mu n p t' * (2 * (a : ℝ) ^ 2 / (n : ℝ))
      = v3Mu n p t' * ((a : ℝ) ^ 2 / (n : ℝ)) + v3Mu n p t' * ((a : ℝ) ^ 2 / (n : ℝ)) := by ring
  linarith only [h1, h2, h5, h6]

/-- Overlap sum over pairs sharing at least one edge slot. -/
theorem fl_overlap_two {n a t t' : ℕ} {p : ℝ} (h : FlNum n a p) (hta1 : a - 1 ≤ t) (hta : t ≤ a)
    (hta1' : a - 1 ≤ t') (hta' : t' ≤ a) {W : Finset (Fin n)} (hW : W.card = t) :
    ∑ U ∈ ((Finset.univ : Finset (Fin n)).powersetCard t').filter
        (fun U => U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U)),
        (1 - p) ^ (indepEdges W ∪ indepEdges U).card
      ≤ (1 - p) ^ (t.choose 2) * (v3Mu n p t' * ((a : ℝ) ^ 9 / (n : ℝ) ^ 2) + (a : ℝ) ^ 7 / (n : ℝ)
        + if t' < t then (a : ℝ) else 0) := by
  have hxp : 0 < 1 - p := by linarith only [h.hp1]
  refine le_trans (le_of_eq ?_) ((fl_overlap_range h hta1 hta hta1' hta' hW (Finset.Icc 2 a)).trans
    (mul_le_mul_of_nonneg_left (flUb_sum_two h t t') (by positivity)))
  refine Finset.sum_congr (Finset.filter_congr fun U hU => ?_) fun _ _ => rfl
  rw [not_disjoint_indepEdges_iff, Finset.mem_Icc]
  have : (W ∩ U).card ≤ a := (Finset.card_le_card Finset.inter_subset_left).trans (hW.le.trans hta)
  tauto

/-- Overlap sum over pairs sharing at least one vertex. -/
theorem fl_overlap_one {n a t t' : ℕ} {p : ℝ} (h : FlNum n a p) (hta1 : a - 1 ≤ t) (hta : t ≤ a)
    (hta1' : a - 1 ≤ t') (hta' : t' ≤ a) {W : Finset (Fin n)} (hW : W.card = t) :
    ∑ U ∈ ((Finset.univ : Finset (Fin n)).powersetCard t').filter
        (fun U => U ≠ W ∧ ¬ Disjoint U W),
        (1 - p) ^ (indepEdges W ∪ indepEdges U).card
      ≤ (1 - p) ^ (t.choose 2) * (v3Mu n p t' * (2 * (a : ℝ) ^ 2 / (n : ℝ)) + (a : ℝ) ^ 7 / (n : ℝ)
        + if t' < t then (a : ℝ) else 0) := by
  have hxp : 0 < 1 - p := by linarith only [h.hp1]
  refine le_trans (le_of_eq ?_) ((fl_overlap_range h hta1 hta hta1' hta' hW (Finset.Icc 1 a)).trans
    (mul_le_mul_of_nonneg_left (flUb_sum_one h t t') (by positivity)))
  refine Finset.sum_congr (Finset.filter_congr fun U hU => ?_) fun _ _ => rfl
  have h1 : (W ∩ U).card ≤ a := (Finset.card_le_card Finset.inter_subset_left).trans (hW.le.trans hta)
  have h2 : ¬ Disjoint U W ↔ 1 ≤ (W ∩ U).card := by
    rw [disjoint_comm, Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]; omega
  rw [h2, Finset.mem_Icc]
  tauto

/-- Overlap sum over all pairs of different sets. -/
theorem fl_overlap_all {n a t t' : ℕ} {p : ℝ} (h : FlNum n a p) (hta1 : a - 1 ≤ t) (hta : t ≤ a)
    (hta1' : a - 1 ≤ t') (hta' : t' ≤ a) {W : Finset (Fin n)} (hW : W.card = t) :
    ∑ U ∈ ((Finset.univ : Finset (Fin n)).powersetCard t').filter (fun U => U ≠ W),
        (1 - p) ^ (indepEdges W ∪ indepEdges U).card
      ≤ (1 - p) ^ (t.choose 2) * (2 * v3Mu n p t' + 2 * (a : ℝ)) := by
  have hxp : 0 < 1 - p := by linarith only [h.hp1]
  have ha := h.ha'
  have hn := h.hn0
  have hμ : 0 ≤ v3Mu n p t' := v3Mu_nonneg n t' (by linarith only [h.hp1])
  have hJ : Finset.Icc 0 a = insert 0 (Finset.Icc 1 a) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hub : ∑ r ∈ Finset.Icc 0 a, flUb n a p t t' r ≤ 2 * v3Mu n p t' + 2 * (a : ℝ) := by
    rw [hJ, Finset.sum_insert (by simp)]
    have h1 := flUb_sum_one h t t'
    have h2 : flUb n a p t t' 0 = v3Mu n p t' := by simp [flUb]
    have h3 : 2 * (a : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn]
      refine le_trans ?_ (h.pow_le (i := 3) (by norm_num))
      have := mul_le_mul_of_nonneg_left (by linarith only [ha] : (2 : ℝ) ≤ (a : ℝ))
        (by positivity : 0 ≤ (a : ℝ) ^ 2)
      calc 2 * (a : ℝ) ^ 2 = (a : ℝ) ^ 2 * 2 := by ring
        _ ≤ _ := this
        _ = (a : ℝ) ^ 3 := by ring
    have h4 : (a : ℝ) ^ 7 / (n : ℝ) ≤ 1 := (div_le_one hn).mpr (h.pow_le (by norm_num))
    have h5 := mul_le_mul_of_nonneg_left h3 hμ
    have h6 : (if t' < t then (a : ℝ) else 0) ≤ (a : ℝ) := by
      split_ifs <;> linarith only [ha]
    linarith only [h1, h2, h4, h5, h6, ha]
  refine le_trans (le_of_eq ?_) ((fl_overlap_range h hta1 hta hta1' hta' hW (Finset.Icc 0 a)).trans
    (mul_le_mul_of_nonneg_left hub (by positivity)))
  refine Finset.sum_congr (Finset.filter_congr fun U hU => ?_) fun _ _ => rfl
  have h1 : (W ∩ U).card ≤ a := (Finset.card_le_card Finset.inter_subset_left).trans (hW.le.trans hta)
  rw [Finset.mem_Icc]
  exact ⟨fun h2 => ⟨h2, Nat.zero_le _, h1⟩, fun h2 => h2.1⟩

/-! ### Part 4: Numerical data at the canonical two-layer parameters -/

/-- Insertion ratio `ρ_u = k π_u / μ_u`. -/
noncomputable def flRho (n k : ℕ) (p : ℝ) (u : ℕ) : ℝ :=
  (k : ℝ) * v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) u / v3Mu n p u

/-- Everything the fluctuation argument needs about the parameters, with `ε = e^{-H}`. -/
structure FlData (n a m : ℕ) (p L ε : ℝ) (ρ : ℕ → ℝ) : Prop where
  num : FlNum n a p
  hL : (10 : ℝ) ^ 110 ≤ L
  haL : (a : ℝ) ≤ L ^ 3
  hε0 : 0 < ε
  hε : L ^ 100 * ε ≤ 1
  hn : 1 / (n : ℝ) ≤ ε ^ 2
  hm : 1 ≤ m
  hmL : 1 / (m : ℝ) ≤ 2 / ((n : ℝ) * ε)
  hρ0 : ∀ u, 0 ≤ ρ u
  hρμ : ∀ u, u = a ∨ u = a - 1 → ρ u * v3Mu n p u ≤ L * ((n : ℝ) * ε ^ 2)
  hρa : ∀ u, u = a ∨ u = a - 1 → ρ u ≤ L ^ 2 * ((n : ℝ) * ε ^ 2)
  hρb : ρ (a - 1) ≤ L ^ 5 * ε ^ 2
  hμab : v3Mu n p a ≤ L ^ 3 / (n : ℝ) * v3Mu n p (a - 1)
  hβ : ∀ u, u = a ∨ u = a - 1 → Real.log (1 + ρ u) ≤ 2 * L

/-- Relative error of the proxies `T_u` for `k π_u`. -/
noncomputable def flTheta (n : ℕ) (p : ℝ) : ℝ :=
  (10 : ℝ) ^ 11 * (1 / Real.sqrt (v3H p) + (v3L n) ^ (-(1 / 3 : ℝ)))

theorem flTheta_nonneg {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) : 0 ≤ flTheta n p := by
  have hL : 0 < v3L n := lt_of_lt_of_le (by norm_num) hR.hL
  unfold flTheta
  positivity

theorem flTheta_le {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) : flTheta n p ≤ 1 / 100 := by
  have hL : 0 < v3L n := lt_of_lt_of_le (by norm_num) hR.hL
  have hH : (10 : ℝ) ^ 100 ≤ v3H p := (le_max_left _ _).trans hR.hH_lo
  have h1 : 1 / Real.sqrt (v3H p) ≤ 1 / (10 : ℝ) ^ 50 := by
    refine one_div_le_one_div_of_le (by positivity) (Real.le_sqrt_of_sq_le ?_)
    refine le_trans (by norm_num) hH
  have h2 : (v3L n) ^ (-(1 / 3 : ℝ)) ≤ 1 / (10 : ℝ) ^ 30 := by
    rw [Real.rpow_neg hL.le, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h3 : ((10 : ℝ) ^ 90) ^ (1 / 3 : ℝ) = (10 : ℝ) ^ 30 := by
      rw [show (10 : ℝ) ^ 90 = ((10 : ℝ) ^ 30) ^ 3 by norm_num, ← Real.rpow_natCast ((10 : ℝ) ^ 30) 3,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [← h3]
    exact Real.rpow_le_rpow (by positivity) (le_trans (by norm_num) hR.hL) (by norm_num)
  unfold flTheta
  calc (10 : ℝ) ^ 11 * (1 / Real.sqrt (v3H p) + (v3L n) ^ (-(1 / 3 : ℝ)))
      ≤ (10 : ℝ) ^ 11 * (1 / (10 : ℝ) ^ 50 + 1 / (10 : ℝ) ^ 30) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ ≤ 1 / 100 := by norm_num

theorem V3Reg.hH_lo14 {n k : ℕ} {p : ℝ} (h : V3Reg n k p) :
    max (10 ^ 14 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p :=
  max_le (le_trans (by norm_num) ((le_max_left _ _).trans h.hH_lo)) ((le_max_right _ _).trans h.hH_lo)

/-- Basic size facts. -/
theorem fl_basic {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) :
    1 ≤ Real.log (v3L n) ∧ Real.log (v3L n) ≤ v3L n / 200 ∧ (n : ℝ) = Real.exp (v3L n) ∧
    (v3L n) ^ 100 * Real.exp (-v3H p) ≤ 1 ∧ 1 / (n : ℝ) ≤ Real.exp (-v3H p) ^ 2 ∧
    (v3L n) ^ 60 ≤ (n : ℝ) := by
  have hL110 := hR.hL
  have hL : 0 < v3L n := lt_of_lt_of_le (by norm_num) hR.hL
  have hH1 : 100 * Real.log (v3L n) ≤ v3H p := (le_max_right _ _).trans hR.hH_lo
  have hH2 := hR.hH_hi
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hR.hL_n
  have hn : (n : ℝ) = Real.exp (v3L n) := by unfold v3L; rw [Real.exp_log hn0]
  have hlog1 : 1 ≤ Real.log (v3L n) := by
    rw [Real.le_log_iff_exp_le hL]
    have := Real.exp_one_lt_d9
    refine le_trans this.le (le_trans (by norm_num) hL110)
  have hlogL : Real.log (v3L n) ≤ v3L n / 200 := by linarith only [hH1, hH2]
  have hpow : ∀ i : ℕ, (v3L n) ^ i = Real.exp ((i : ℝ) * Real.log (v3L n)) := by
    intro i
    rw [Real.exp_natCast_mul, Real.exp_log hL]
  refine ⟨hlog1, hlogL, hn, ?_, ?_, ?_⟩
  · rw [hpow, ← Real.exp_add, Real.exp_le_one_iff]
    push_cast
    linarith only [hH1]
  · rw [hn, ← Real.exp_natCast_mul, one_div, ← Real.exp_neg, Real.exp_le_exp]
    push_cast
    linarith only [hH2]
  · rw [hpow, hn, Real.exp_le_exp]
    push_cast
    linarith only [hlogL, hL]

theorem fl_one_sub_pow {p : ℝ} (hp1 : p < 1) (i : ℕ) :
    (1 - p) ^ i = Real.exp (-(v3q p * (i : ℝ))) := by
  have h : 0 < 1 - p := by linarith only [hp1]
  unfold v3q
  rw [show -(-Real.log (1 - p) * (i : ℝ)) = (i : ℝ) * Real.log (1 - p) by ring, Real.exp_natCast_mul,
    Real.exp_log h]

theorem fl_num {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) :
    FlNum n (v3ACut n p) p ∧ (v3ACut n p : ℝ) ≤ (v3L n) ^ 3 ∧ 0 < v3S0 n p ∧
      v3S0 n p ≤ (v3L n) ^ 2 := by
  obtain ⟨hlog1, hlogL, hn, -, -, h60⟩ := fl_basic hR
  have hL110 := hR.hL
  have hL : 0 < v3L n := lt_of_lt_of_le (by norm_num) hR.hL
  have hL1 : (1000 : ℝ) ≤ v3L n := le_trans (by norm_num) hL110
  have hH1 : (10 : ℝ) ^ 100 ≤ v3H p := (le_max_left _ _).trans hR.hH_lo
  have hH2 := hR.hH_hi
  have hH0 : 0 < v3H p := lt_of_lt_of_le (by positivity) hH1
  have hp1 : p < 1 := by linarith only [hR.hp1]
  have hn0 : (0 : ℝ) < (n : ℝ) := by rw [hn]; exact Real.exp_pos _
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (v3L n) ^ 4 := one_le_pow₀ (by linarith only [hL1])
      linarith only [h1, hR.hL_n]
    exact_mod_cast this
  obtain ⟨hs0, hsn, hseq⟩ := v3S0_spec hn2 hR.hp0 hp1
  have hsb := v3S0_and_v3D_bounds (n := n) (p := p) (le_trans (by norm_num) hL110) hR.hp0 hR.hp1
    ((le_max_right _ _).trans hR.hH_lo) (by linarith only [hH2, hL])
  have hloc := (v3ACut_location_bounds (n := n) (p := p) (le_trans (by norm_num) hL110) hR.hp0
    hR.hp1 ((le_max_right _ _).trans hR.hH_lo) (by linarith only [hH2, hL]) hR.hL_n).1
  dsimp only at hsb hloc
  have hs2 : v3S0 n p ≤ (v3L n) ^ 2 := by
    refine hsb.2.1.trans ?_
    nlinarith only [hH2, hL]
  have hslo : (10 : ℝ) ^ 100 ≤ v3S0 n p := by
    refine le_trans ?_ hsb.1
    have h1 : (1 : ℝ) ≤ v3L n - 3 * Real.log (v3L n) := by linarith only [hlogL, hL1]
    nlinarith only [h1, hH1, hH0]
  have haL : (v3ACut n p : ℝ) ≤ (v3L n) ^ 3 := by
    refine hloc.2.trans ?_
    have h1 : v3S0 n p + 2 * v3H p + 4 ≤ (v3L n) ^ 2 + v3L n + 4 := by
      linarith only [hs2, hH2]
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ (v3L n) ^ 2)
    nlinarith only [h2, hL1]
  have ha10r : (10 : ℝ) ≤ (v3ACut n p : ℝ) := by
    refine le_trans ?_ hloc.1
    have : (10 : ℝ) ^ 100 ≥ 100 := by norm_num
    linarith only [this, hslo, hH0]
  have ha10 : 10 ≤ v3ACut n p := by exact_mod_cast ha10r
  have hq : v3q p = 1 / v3H p := by unfold v3H; rw [one_div_one_div]
  have hqs : v3q p * v3S0 n p = 2 * Real.log ((n : ℝ) / v3S0 n p) := by
    have h1 : v3q p * v3S0 n p = v3q p * (2 * v3H p * Real.log ((n : ℝ) / v3S0 n p)) := by
      rw [← hseq]
    rw [h1, hq]; field_simp
  have hq0 : 0 < v3q p := v3q_pos hR.hp0 hp1
  have hexp2 : Real.exp (-(2 * Real.log ((n : ℝ) / v3S0 n p))) = (v3S0 n p / (n : ℝ)) ^ 2 := by
    have h1 : -(2 * Real.log ((n : ℝ) / v3S0 n p)) = (2 : ℕ) * Real.log (v3S0 n p / (n : ℝ)) := by
      rw [← inv_div (v3S0 n p) (n : ℝ), Real.log_inv]; push_cast; ring
    rw [h1, Real.exp_natCast_mul, Real.exp_log (by positivity)]
  have hsa : v3S0 n p ≤ (v3ACut n p : ℝ) := by
    have : (10 : ℝ) ^ 100 ≥ 100 := by norm_num
    linarith only [hloc.1, this, hH1]
  refine ⟨⟨ha10, hR.hp0, hR.hp1, ?_, ?_, ?_⟩, haL, hs0, hs2⟩
  · calc (v3ACut n p : ℝ) ^ 20 ≤ ((v3L n) ^ 3) ^ 20 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) haL 20
      _ = (v3L n) ^ 60 := by ring
      _ ≤ (n : ℝ) := h60
  · rw [fl_one_sub_pow hp1]
    have h1 : ((v3ACut n p - 2 : ℕ) : ℝ) = (v3ACut n p : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have h2 : v3S0 n p ≤ ((v3ACut n p - 2 : ℕ) : ℝ) := by
      have : (10 : ℝ) ^ 100 ≥ 100 := by norm_num
      rw [h1]; linarith only [hloc.1, this, hH1]
    calc Real.exp (-(v3q p * ((v3ACut n p - 2 : ℕ) : ℝ)))
        ≤ Real.exp (-(2 * Real.log ((n : ℝ) / v3S0 n p))) := by
          rw [Real.exp_le_exp, ← hqs]
          linarith only [mul_le_mul_of_nonneg_left h2 hq0.le]
      _ = (v3S0 n p / (n : ℝ)) ^ 2 := hexp2
      _ ≤ ((v3ACut n p : ℝ) / (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hsa hn0.le) 2
  · rw [fl_one_sub_pow hp1]
    have h1 : v3q p * (v3ACut n p : ℝ) ≤ 2 * Real.log ((n : ℝ) / v3S0 n p) + 6 := by
      have h2 := mul_le_mul_of_nonneg_left hloc.2 hq0.le
      have h3 : v3q p * (v3S0 n p + 2 * v3H p + 4) = v3q p * v3S0 n p + 2 + 4 * v3q p := by
        rw [hq]; field_simp
      have h4 : v3q p ≤ 1 := by
        rw [hq, div_le_one hH0]; exact le_trans (by norm_num) hH1
      linarith only [h2, h3, h4, hqs]
    have h5 : (3 : ℝ) ≤ Real.log (v3S0 n p) := by
      rw [Real.le_log_iff_exp_le hs0]
      refine le_trans ?_ hslo
      have h6 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h6]
      calc Real.exp 1 ^ 3 ≤ 3 ^ 3 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 3
        _ ≤ (10 : ℝ) ^ 100 := by norm_num
    have h7 : Real.log ((n : ℝ) / v3S0 n p) = v3L n - Real.log (v3S0 n p) := by
      rw [Real.log_div hn0.ne' hs0.ne']; rfl
    have h8 : (n : ℝ) ^ 2 = Real.exp (2 * v3L n) := by
      rw [hn]; conv_lhs => rw [← hn]
      rw [show (2 : ℝ) * v3L n = (2 : ℕ) * v3L n by norm_num, Real.exp_natCast_mul, ← hn]
    rw [h8, ← Real.exp_add]
    refine Real.one_le_exp ?_
    linarith only [h1, h5, h7]

theorem fl_nu_pos (A₀ : ℕ) (q s : ℝ) : 0 < v3SaddleNu A₀ q s := by
  unfold v3SaddleNu
  split_ifs with h
  · exact (exists_tiltedMean_eq h.1 q h.2.1 h.2.2).choose_spec.1
  · exact one_pos

theorem fl_pi_pos (A₀ : ℕ) (q s : ℝ) (u : ℕ) : 0 < v3PiExtrap A₀ q s u := by
  unfold v3PiExtrap
  exact div_pos (tiltedWeight_pos (fl_nu_pos A₀ q s) q u) (tiltedZ_pos A₀ (fl_nu_pos A₀ q s) q)

theorem flRho_nonneg {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) (u : ℕ) : 0 ≤ flRho n k p u := by
  unfold flRho
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (fl_pi_pos _ _ _ _).le)
    (v3Mu_nonneg n u (by linarith only [hR.hp1]))

/-- `k π_u = T_u e^{± θ}`. -/
theorem flRho_proxy {n k u : ℕ} {p : ℝ} (hR : V3Reg n k p)
    (hu : u = v3ACut n p ∨ u = v3ACut n p - 1) :
    0 < v3Mu n p u ∧ 0 < v3TProxy n p u ∧ 0 < flRho n k p u ∧
    Real.exp (-flTheta n p) * (v3TProxy n p u / v3Mu n p u) ≤ flRho n k p u ∧
    flRho n k p u ≤ Real.exp (flTheta n p) * (v3TProxy n p u / v3Mu n p u) := by
  obtain ⟨hnum, -, hs0, -⟩ := fl_num hR
  have hp1 : p < 1 := by linarith only [hR.hp1]
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hR.hk1
  have hun : u ≤ n := by have := hnum.han'; omega
  have hμ : 0 < v3Mu n p u := by
    unfold v3Mu
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hun)) (pow_pos (by linarith only [hp1]) _)
  have hT : 0 < v3TProxy n p u := by
    have hH := v3H_pos hR.hp0 hp1
    have hn := hnum.hn0
    unfold v3TProxy
    exact mul_pos (div_pos hn (mul_pos hs0 (Real.sqrt_pos.mpr (by positivity)))) (Real.exp_pos _)
  have h := v3PiExtrap_asymp_TProxy (u := u) hR.hL6 hR.hp0 hR.hp1 hR.hH_lo14 hR.hH_hi hR.hL_n hR.hk1
    hR.hk_band (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  dsimp only at h
  have hπ := fl_pi_pos (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) u
  set P := (k : ℝ) * v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) u with hP
  have hP0 : 0 < P := mul_pos hk0 hπ
  have hdef : flRho n k p u = P / v3Mu n p u := rfl
  have hθ : flTheta n p = (10 : ℝ) ^ 11 * (1 / Real.sqrt (v3H p) + (v3L n) ^ (-(1 / 3 : ℝ))) := rfl
  rw [← hθ, abs_le] at h
  have hratio : 0 < P / v3TProxy n p u := div_pos hP0 hT
  have h1 := (Real.le_log_iff_exp_le hratio).mp h.1
  have h2 := (Real.log_le_iff_le_exp hratio).mp h.2
  rw [le_div_iff₀ hT] at h1
  rw [div_le_iff₀ hT] at h2
  refine ⟨hμ, hT, by rw [hdef]; exact div_pos hP0 hμ, ?_, ?_⟩
  · rw [hdef, ← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 hμ.le
  · rw [hdef, ← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 hμ.le

theorem fl_data {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) :
    FlData n (v3ACut n p) (v3TwoLayerMCap n p) p (v3L n) (Real.exp (-v3H p)) (flRho n k p) := by
  obtain ⟨hnum, haL, hs0, hs2⟩ := fl_num hR
  obtain ⟨hlog1, hlogL, hnexp, h100, h1n, -⟩ := fl_basic hR
  have hL110 := hR.hL
  have hL : 0 < v3L n := lt_of_lt_of_le (by norm_num) hR.hL
  have hL1 : (10 : ℝ) ^ 7 ≤ v3L n := le_trans (by norm_num) hL110
  have hLone : (1 : ℝ) ≤ v3L n := le_trans (by norm_num) hL110
  have hH1 : (10 : ℝ) ^ 100 ≤ v3H p := (le_max_left _ _).trans hR.hH_lo
  have hH0 : 0 < v3H p := lt_of_lt_of_le (by positivity) hH1
  have hH2 := hR.hH_hi
  have hn := hnum.hn0
  set a := v3ACut n p with ha
  set L := v3L n with hLdef
  set ε := Real.exp (-v3H p) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hH0])
  have hloc := v3ACut_location_bounds (n := n) (p := p) (le_trans (by norm_num) hL110) hR.hp0
    hR.hp1 ((le_max_right _ _).trans hR.hH_lo) (by linarith only [hH2, hL]) hR.hL_n
  dsimp only at hloc
  rw [← ha, ← hLdef] at hloc
  obtain ⟨-, hloc2, hloc3, hloc4, hloc5, -⟩ := hloc
  have hT : v3TwoLayerT n p ≤ (n : ℝ) * ε ^ 2 := by
    have h1 : Real.exp (-2 * v3H p) = ε ^ 2 := by
      rw [hε, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    unfold v3TwoLayerT
    rw [h1, ← hLdef]
    refine div_le_self (by positivity) ?_
    have h2 : (1 : ℝ) ≤ (v3H p) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (le_trans (by norm_num) hH1) (by norm_num)
    nlinarith only [h2, hLone]
  have hT0 : 0 ≤ v3TwoLayerT n p := by unfold v3TwoLayerT; positivity
  have hprox : ∀ u, u = a ∨ u = a - 1 → 0 < v3Mu n p u ∧
      flRho n k p u * v3Mu n p u ≤ L * ((n : ℝ) * ε ^ 2) := by
    intro u hu
    obtain ⟨hμ, hT', -, -, hup⟩ := flRho_proxy hR hu
    refine ⟨hμ, ?_⟩
    have h1 := (hloc5 u (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)).2
    have h2 := mul_le_mul_of_nonneg_right hup hμ.le
    have h3 : Real.exp (flTheta n p) * (v3TProxy n p u / v3Mu n p u) * v3Mu n p u
        = Real.exp (flTheta n p) * v3TProxy n p u := by field_simp
    rw [h3] at h2
    have h4 : Real.exp (flTheta n p) * Real.exp 12 ≤ L := by
      rw [← Real.exp_add]
      have h5 : Real.exp (flTheta n p + 12) ≤ Real.exp 1 ^ 13 := by
        rw [← Real.exp_natCast_mul, Real.exp_le_exp]
        have := flTheta_le hR
        push_cast; linarith only [this]
      refine h5.trans (le_trans ?_ hL1)
      calc Real.exp 1 ^ 13 ≤ 3 ^ 13 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 13
        _ ≤ (10 : ℝ) ^ 7 := by norm_num
    calc flRho n k p u * v3Mu n p u ≤ Real.exp (flTheta n p) * v3TProxy n p u := h2
      _ ≤ Real.exp (flTheta n p) * (Real.exp 12 * v3TwoLayerT n p) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (Real.exp (flTheta n p) * Real.exp 12) * v3TwoLayerT n p := by ring
      _ ≤ L * ((n : ℝ) * ε ^ 2) := mul_le_mul h4 hT hT0 hL.le
  have hdiv : ∀ u, u = a ∨ u = a - 1 → ∀ M : ℝ, 0 ≤ M → 1 ≤ M * v3Mu n p u →
      flRho n k p u ≤ M * (L * ((n : ℝ) * ε ^ 2)) := by
    intro u hu M hM hMμ
    have h1 := (hprox u hu).2
    have h2 := flRho_nonneg hR u
    calc flRho n k p u = flRho n k p u * 1 := (mul_one _).symm
      _ ≤ flRho n k p u * (M * v3Mu n p u) := mul_le_mul_of_nonneg_left hMμ h2
      _ = M * (flRho n k p u * v3Mu n p u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hM
  have hlogL' : Real.log L ≤ L := by linarith only [hlogL, hL]
  have hL2 : (2 : ℝ) ≤ L := le_trans (by norm_num) hL1
  have hρb : flRho n k p (a - 1) ≤ L ^ 5 * ε ^ 2 := by
    have h1 : v3S0 n p * Real.log L ≤ L ^ 2 * L := mul_le_mul hs2 hlogL' (by linarith only [hlog1])
      (by positivity)
    have h2 : 1 ≤ (2 * (L ^ 2 * L) / (n : ℝ)) * v3Mu n p (a - 1) := by
      have h3 := hloc4.2.1
      have hpos : 0 < v3S0 n p * Real.log L := mul_pos hs0 (by linarith only [hlog1])
      rw [div_le_iff₀ hpos] at h3
      rw [div_mul_eq_mul_div, le_div_iff₀ hn]
      have h4 := mul_le_mul_of_nonneg_left h1 (hprox (a - 1) (Or.inr rfl)).1.le
      linarith only [h3, h4]
    have h5 := hdiv (a - 1) (Or.inr rfl) _ (by positivity) h2
    refine h5.trans ?_
    have h6 : 2 * (L ^ 2 * L) / (n : ℝ) * (L * ((n : ℝ) * ε ^ 2)) = 2 * (L ^ 4 * ε ^ 2) := by
      field_simp
    rw [h6]
    have h7 := mul_le_mul_of_nonneg_right hL2 (by positivity : 0 ≤ L ^ 4 * ε ^ 2)
    calc 2 * (L ^ 4 * ε ^ 2) ≤ L * (L ^ 4 * ε ^ 2) := h7
      _ = L ^ 5 * ε ^ 2 := by ring
  have hρa : ∀ u, u = a ∨ u = a - 1 → flRho n k p u ≤ L ^ 2 * ((n : ℝ) * ε ^ 2) := by
    intro u hu
    rcases hu with rfl | rfl
    · have h1 : 1 ≤ L * v3Mu n p a := by
        have h2 := hloc2.1
        rw [div_le_iff₀ (by linarith only [hlog1])] at h2
        have h3 := mul_le_mul_of_nonneg_left hlogL' (hprox a (Or.inl rfl)).1.le
        linarith only [h2, h3]
      refine (hdiv a (Or.inl rfl) L hL.le h1).trans (le_of_eq (by ring))
    · refine hρb.trans ?_
      have h1 : L ^ 3 ≤ (n : ℝ) := by
        refine le_trans (pow_le_pow_right₀ hLone (by norm_num : 3 ≤ 4)) ?_
        have := hR.hL_n
        have h2 : 0 ≤ L ^ 4 := by positivity
        linarith only [this, h2]
      calc L ^ 5 * ε ^ 2 = L ^ 2 * ε ^ 2 * L ^ 3 := by ring
        _ ≤ L ^ 2 * ε ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = L ^ 2 * ((n : ℝ) * ε ^ 2) := by ring
  have hnε : 2 ≤ (n : ℝ) * ε := by
    have h1 : 1 ≤ (n : ℝ) * ε ^ 2 := by
      rw [div_le_iff₀ hn] at h1n; linarith only [h1n]
    have h2 : 2 * ε ≤ 1 := by
      have h3 : (2 : ℝ) ≤ L ^ 100 := hL2.trans (le_self_pow₀ hLone (by norm_num))
      exact (mul_le_mul_of_nonneg_right h3 hε0.le).trans h100
    have h4 : (n : ℝ) * ε ^ 2 * 2 = (n : ℝ) * ε * (2 * ε) := by ring
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (n : ℝ) * ε)
    linarith only [h1, h4, h5]
  have hmr : (n : ℝ) * ε / 2 ≤ (v3TwoLayerMCap n p : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((n : ℝ) * ε)
    have h2 : v3TwoLayerMCap n p = Nat.floor ((n : ℝ) * ε) := rfl
    rw [h2]; linarith only [h1, hnε]
  have hm0 : (0 : ℝ) < (v3TwoLayerMCap n p : ℝ) := by linarith only [hmr, hnε]
  refine ⟨hnum, hL110, haL, hε0, h100, h1n, by exact_mod_cast hm0, ?_, flRho_nonneg hR,
    fun u hu => (hprox u hu).2, hρa, hρb, ?_, ?_⟩
  · rw [div_le_div_iff₀ hm0 (by positivity)]; linarith only [hmr]
  · have h1 := hloc3.1
    have h2 : v3Mu n p a = 2 * v3S0 n p / (n : ℝ) * (1 / 2 * ((n : ℝ) / v3S0 n p) * v3Mu n p a) := by
      field_simp
    rw [h2]
    have h3 : 2 * v3S0 n p ≤ L ^ 3 := by
      have h4 := mul_le_mul hL2 hs2 hs0.le hL.le
      calc 2 * v3S0 n p ≤ L * L ^ 2 := h4
        _ = L ^ 3 := by ring
    exact mul_le_mul (div_le_div_of_nonneg_right h3 hn.le) h1
      (by have := (hprox a (Or.inl rfl)).1; positivity) (by positivity)
  · intro u hu
    have h1 := hρa u hu
    have h2 := flRho_nonneg hR u
    have h3 : 1 + flRho n k p u ≤ (n : ℝ) ^ 2 := by
      have h4 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
      have h5 : L ^ 2 * ((n : ℝ) * ε ^ 2) ≤ L ^ 2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [h4, hn]) (by positivity)
      have h6 : L ^ 2 + 1 ≤ (n : ℝ) := by
        have h7 := hR.hL_n
        have h8 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hLone (by norm_num)
        have h9 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hLone
        linarith only [h7, h8, h9]
      have h10 := mul_le_mul_of_nonneg_right h6 hn.le
      have h11 : (1 : ℝ) ≤ (n : ℝ) := by
        have : 0 ≤ L ^ 2 := by positivity
        linarith only [h6, this]
      nlinarith only [h1, h5, h10, h11]
    have h4 := Real.log_le_log (by linarith only [h2]) h3
    rw [Real.log_pow] at h4
    have h5 : Real.log (n : ℝ) = L := rfl
    rw [h5] at h4; exact_mod_cast h4

theorem fl_ins {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) :
    FlIns (n := n) (v3TwoLayerMCap n p) (matchingWeight n k (v3ACut n p) (v3q p))
      (twoLayerLabels n (v3ACut n p)) (fun W => flRho n k p W.card)
      ((v3L n) ^ 8 * Real.exp (-v3H p)) := by
  have hD := fl_data hR
  have hL : 0 < v3L n := lt_of_lt_of_le (by norm_num) hR.hL
  have hLone : (1 : ℝ) ≤ v3L n := le_trans (by norm_num) hR.hL
  have hlab : ∀ W ∈ twoLayerLabels n (v3ACut n p),
      W.card = v3ACut n p ∨ W.card = v3ACut n p - 1 := by
    intro W hW
    unfold twoLayerLabels at hW
    rcases Finset.mem_union.mp hW with h | h
    · exact Or.inl (Finset.mem_powersetCard.mp h).2
    · exact Or.inr (Finset.mem_powersetCard.mp h).2
  refine ⟨hD.hm, by positivity, ?_, matchingWeight_pos n k _ _, fun W => flRho_nonneg hR _, ?_⟩
  · refine le_trans ?_ hD.hε
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hLone (by norm_num)) (Real.exp_pos _).le
  · intro 𝒮 h𝒮 W hW hWn hdisj hcard
    have hmem := mem_matchingsIn_iff.mp h𝒮
    have hy : (matchingVerts 𝒮).card ≤ v3ACut n p * 𝒮.card := by
      unfold matchingVerts
      refine (Finset.card_biUnion_le_card_mul 𝒮 id (v3ACut n p) fun U hU => ?_).trans
        (le_of_eq (mul_comm _ _))
      rcases hlab U (hmem.1 hU) with h | h <;> simp only [id_eq] <;> omega
    have hid := (v3_twoLayer_insertion_identity (r := 𝒮.card) (y := (matchingVerts 𝒮).card)
      (u := W.card) hR.hL6 hR.hp0 hR.hp1 hR.hH_lo8 hR.hH_hi hR.hL_n hR.hk1 hR.hk_band
      (by omega) hy (hlab W hW)).2.2.1
    have hρ : 0 < flRho n k p W.card := (flRho_proxy hR (hlab W hW)).2.2.1
    have hverts : (matchingVerts (insert W 𝒮)).card = (matchingVerts 𝒮).card + W.card := by
      unfold matchingVerts
      rw [Finset.biUnion_insert, id_eq, Finset.card_union_of_disjoint, add_comm]
      rw [Finset.disjoint_biUnion_right]
      exact fun U hU => (hdisj U hU).symm
    have hdef : (k : ℝ) * v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) W.card
        / v3Mu n p W.card = flRho n k p W.card := rfl
    rw [hdef, Nat.sub_sub, Nat.sub_sub, abs_le] at hid
    unfold matchingWeight
    rw [hverts, Finset.card_insert_of_notMem hWn]
    set S1 := v3SInt (v3ACut n p - 2) (v3q p) (n - ((matchingVerts 𝒮).card + W.card)) (k - (𝒮.card + 1))
    set S0 := v3SInt (v3ACut n p - 2) (v3q p) (n - (matchingVerts 𝒮).card) (k - 𝒮.card)
    have hρe : flRho n k p W.card = Real.exp (Real.log (flRho n k p W.card)) :=
      (Real.exp_log hρ).symm
    constructor
    · rw [hρe, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hid.1]
    · rw [hρe, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hid.2]

/-- `A_k² = μ_a β_a² + μ_b β_b²`. -/
noncomputable def flQ (n a : ℕ) (p : ℝ) (ρ : ℕ → ℝ) : ℝ :=
  v3Mu n p a * Real.log (1 + ρ a) ^ 2 + v3Mu n p (a - 1) * Real.log (1 + ρ (a - 1)) ^ 2

theorem fl_beta_compare {n k u : ℕ} {p : ℝ} (hR : V3Reg n k p)
    (hu : u = v3ACut n p ∨ u = v3ACut n p - 1) :
    Real.exp (-(2 * flTheta n p)) * Real.log (1 + v3TProxy n p u / v3Mu n p u) ^ 2
        ≤ Real.log (1 + flRho n k p u) ^ 2 ∧
    Real.log (1 + flRho n k p u) ^ 2
        ≤ Real.exp (2 * flTheta n p) * Real.log (1 + v3TProxy n p u / v3Mu n p u) ^ 2 := by
  obtain ⟨hμ, hT, hρ, hlo, hup⟩ := flRho_proxy hR hu
  have hθ := flTheta_nonneg hR
  have hx : 0 ≤ v3TProxy n p u / v3Mu n p u := (div_pos hT hμ).le
  set x := v3TProxy n p u / v3Mu n p u
  have hlx : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith only [hx])
  have h1 : Real.exp (-flTheta n p) * Real.log (1 + x) ≤ Real.log (1 + flRho n k p u) := by
    refine (fl_le_log_one_add_mul hx (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith only [hθ]))).trans (Real.log_le_log ?_ ?_)
    · have := mul_nonneg (Real.exp_pos (-flTheta n p)).le hx
      linarith only [this]
    · linarith only [hlo]
  have h2 : Real.log (1 + flRho n k p u) ≤ Real.exp (flTheta n p) * Real.log (1 + x) := by
    refine le_trans (Real.log_le_log (by linarith only [hρ]) ?_)
      (fl_log_one_add_mul_le hx (Real.one_le_exp hθ))
    linarith only [hup]
  have h3 : 0 ≤ Real.exp (-flTheta n p) * Real.log (1 + x) := mul_nonneg (Real.exp_pos _).le hlx
  constructor
  · have h4 := pow_le_pow_left₀ h3 h1 2
    rw [mul_pow, ← Real.exp_natCast_mul] at h4
    refine le_trans (le_of_eq ?_) h4
    congr 2; push_cast; ring
  · have h4 := pow_le_pow_left₀ (h3.trans h1) h2 2
    rw [mul_pow, ← Real.exp_natCast_mul] at h4
    exact_mod_cast h4

theorem flQ_compare {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) :
    Real.exp (-(2 * flTheta n p)) * (v3TwoLayerA n p) ^ 2 ≤ flQ n (v3ACut n p) p (flRho n k p) ∧
    flQ n (v3ACut n p) p (flRho n k p) ≤ Real.exp (2 * flTheta n p) * (v3TwoLayerA n p) ^ 2 := by
  have ha := fl_beta_compare hR (Or.inl rfl)
  have hb := fl_beta_compare hR (Or.inr rfl)
  have hμa := (flRho_proxy hR (Or.inl rfl)).1
  have hμb := (flRho_proxy hR (Or.inr rfl)).1
  have hA : (v3TwoLayerA n p) ^ 2
      = v3Mu n p (v3ACut n p)
          * Real.log (1 + v3TProxy n p (v3ACut n p) / v3Mu n p (v3ACut n p)) ^ 2
        + v3Mu n p (v3ACut n p - 1)
          * Real.log (1 + v3TProxy n p (v3ACut n p - 1) / v3Mu n p (v3ACut n p - 1)) ^ 2 := by
    unfold v3TwoLayerA
    exact Real.sq_sqrt (by positivity)
  rw [hA]
  unfold flQ
  constructor
  · have h1 := mul_le_mul_of_nonneg_left ha.1 hμa.le
    have h2 := mul_le_mul_of_nonneg_left hb.1 hμb.le
    linarith only [h1, h2]
  · have h1 := mul_le_mul_of_nonneg_left ha.2 hμa.le
    have h2 := mul_le_mul_of_nonneg_left hb.2 hμb.le
    linarith only [h1, h2]

/-! ### Part 5: Pair sums over labels -/

/-- Labels that are independent in the graph with edge set `T`. -/
noncomputable def flFam (n a : ℕ) (T : Finset (Sym2 (Fin n))) : Finset (Finset (Fin n)) :=
  (twoLayerLabels n a).filter (fun W => Disjoint (indepEdges W) T)

/-- `β_W = log (1 + ρ_W)`. -/
noncomputable def flB {n : ℕ} (ρ : ℕ → ℝ) (W : Finset (Fin n)) : ℝ := Real.log (1 + ρ W.card)

theorem flB_nonneg {n : ℕ} {ρ : ℕ → ℝ} (hρ : ∀ u, 0 ≤ ρ u) (W : Finset (Fin n)) :
    0 ≤ flB ρ W := Real.log_nonneg (by linarith only [hρ W.card])

theorem fl_label_card {n a : ℕ} {W : Finset (Fin n)} (hW : W ∈ twoLayerLabels n a) :
    W.card = a ∨ W.card = a - 1 := by
  unfold twoLayerLabels at hW
  rcases Finset.mem_union.mp hW with h | h
  · exact Or.inl (Finset.mem_powersetCard.mp h).2
  · exact Or.inr (Finset.mem_powersetCard.mp h).2

theorem fl_sum_labels {n a : ℕ} (ha : 1 ≤ a) (P : Finset (Fin n) → Prop) [DecidablePred P]
    (f : Finset (Fin n) → ℝ) :
    ∑ W ∈ (twoLayerLabels n a).filter P, f W
      = ∑ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard a).filter P, f W
        + ∑ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard (a - 1)).filter P, f W := by
  unfold twoLayerLabels
  rw [Finset.filter_union, Finset.sum_union]
  refine Finset.disjoint_filter_filter ?_
  rw [Finset.disjoint_left]
  intro W h1 h2
  have h3 := (Finset.mem_powersetCard.mp h1).2
  have h4 := (Finset.mem_powersetCard.mp h2).2
  omega

/-- `∑_W (1 - p)^{|E(W)|} h(|W|) = μ_a h(a) + μ_{a-1} h(a-1)`. -/
theorem fl_sum_labels_mu {n a : ℕ} (ha : 1 ≤ a) (p : ℝ) (h : ℕ → ℝ) :
    ∑ W ∈ twoLayerLabels n a, (1 - p) ^ (indepEdges W).card * h W.card
      = v3Mu n p a * h a + v3Mu n p (a - 1) * h (a - 1) := by
  have key : ∀ u : ℕ, ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
      (1 - p) ^ (indepEdges W).card * h W.card = v3Mu n p u * h u := by
    intro u
    have h1 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
        (1 - p) ^ (indepEdges W).card * h W.card = (1 - p) ^ (u.choose 2) * h u := by
      intro W hW
      rw [card_indepEdges, (Finset.mem_powersetCard.mp hW).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    unfold v3Mu
    ring
  have h2 := fl_sum_labels (n := n) ha (fun _ => True)
    (fun W => (1 - p) ^ (indepEdges W).card * h W.card)
  simp only [Finset.filter_true] at h2
  rw [h2, key, key]

/-- Splitting a filtered pair sum into the two sizes, weighted by a function of the size. -/
theorem fl_pair_split {n a : ℕ} (ha : 1 ≤ a) (p : ℝ) (P : Finset (Fin n) → Prop) [DecidablePred P]
    (g : ℕ → ℝ)
    (W : Finset (Fin n)) :
    ∑ U ∈ (twoLayerLabels n a).filter P, g U.card * (1 - p) ^ (indepEdges W ∪ indepEdges U).card
      = g a * ∑ U ∈ ((Finset.univ : Finset (Fin n)).powersetCard a).filter P,
            (1 - p) ^ (indepEdges W ∪ indepEdges U).card
        + g (a - 1) * ∑ U ∈ ((Finset.univ : Finset (Fin n)).powersetCard (a - 1)).filter P,
            (1 - p) ^ (indepEdges W ∪ indepEdges U).card := by
  rw [fl_sum_labels ha, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun U hU => ?_ <;>
    rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2]

/-- Basic consequences of `FlData` used in the numerical estimates. -/
theorem FlData.basic {n a m : ℕ} {p L ε : ℝ} {ρ : ℕ → ℝ} (h : FlData n a m p L ε ρ) :
    (10 : ℝ) ^ 7 ≤ L ∧ 1 ≤ L ∧ ε ≤ 1 ∧ (∀ i ≤ 80, L ^ i * ε ≤ 1 / L ^ 20) ∧
    (a : ℝ) ^ 9 / (n : ℝ) ^ 2 ≤ L ^ 27 * ε ^ 2 / (n : ℝ) ∧ (a : ℝ) ^ 9 / (n : ℝ) ^ 2 ≤ L ^ 27 / (n : ℝ) ^ 2 ∧
    (a : ℝ) ^ 7 / (n : ℝ) ≤ L ^ 21 / (n : ℝ) ∧ (a : ℝ) ^ 2 ≤ L ^ 6 := by
  have hL7 : (10 : ℝ) ^ 7 ≤ L := le_trans (by norm_num) h.hL
  have hL1 : (1 : ℝ) ≤ L := le_trans (by norm_num) hL7
  have hL0 : 0 < L := by linarith only [hL1]
  have hn := h.num.hn0
  have hε0 := h.hε0
  have hapow : ∀ i : ℕ, (a : ℝ) ^ i ≤ L ^ (3 * i) := fun i => by
    rw [pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h.haL i
  refine ⟨hL7, hL1, ?_, ?_, ?_, ?_, ?_, hapow 2⟩
  · refine le_trans ?_ h.hε
    exact le_mul_of_one_le_left hε0.le (one_le_pow₀ hL1)
  · intro i hi
    rw [le_div_iff₀ (by positivity)]
    calc L ^ i * ε * L ^ 20 = L ^ (i + 20) * ε := by rw [pow_add]; ring
      _ ≤ L ^ 100 * ε := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) hε0.le
      _ ≤ 1 := h.hε
  · have h1 : L ^ 27 * (1 / (n : ℝ)) ≤ L ^ 27 * ε ^ 2 :=
      mul_le_mul_of_nonneg_left h.hn (by positivity)
    calc (a : ℝ) ^ 9 / (n : ℝ) ^ 2 ≤ L ^ 27 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (hapow 9) (by positivity)
      _ = L ^ 27 * (1 / (n : ℝ)) / (n : ℝ) := by field_simp
      _ ≤ L ^ 27 * ε ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right h1 hn.le
  · exact div_le_div_of_nonneg_right (hapow 9) (by positivity)
  · exact div_le_div_of_nonneg_right (hapow 7) hn.le

theorem FlData.mu_nonneg {n a m : ℕ} {p L ε : ℝ} {ρ : ℕ → ℝ} (h : FlData n a m p L ε ρ) (u : ℕ) :
    0 ≤ v3Mu n p u := v3Mu_nonneg n u (by linarith only [h.num.hp1])

theorem flQ_nonneg {n a m : ℕ} {p L ε : ℝ} {ρ : ℕ → ℝ} (h : FlData n a m p L ε ρ) :
    0 ≤ flQ n a p ρ := by
  have h1 := h.mu_nonneg a
  have h2 := h.mu_nonneg (a - 1)
  unfold flQ
  positivity

/-- Numerical part of the weighted pair sum. -/
theorem fl_delta_num {n a m : ℕ} {p L ε : ℝ} {ρ : ℕ → ℝ} (h : FlData n a m p L ε ρ) {A B : ℝ}
    (hA : A = Real.log (1 + ρ a)) (hB : B = Real.log (1 + ρ (a - 1))) :
    v3Mu n p a * (A * (A * (v3Mu n p a * ((a : ℝ) ^ 9 / (n : ℝ) ^ 2) + (a : ℝ) ^ 7 / (n : ℝ))
        + B * (v3Mu n p (a - 1) * ((a : ℝ) ^ 9 / (n : ℝ) ^ 2) + (a : ℝ) ^ 7 / (n : ℝ) + (a : ℝ))))
      + v3Mu n p (a - 1) * (B * (A * (v3Mu n p a * ((a : ℝ) ^ 9 / (n : ℝ) ^ 2)
          + (a : ℝ) ^ 7 / (n : ℝ))
        + B * (v3Mu n p (a - 1) * ((a : ℝ) ^ 9 / (n : ℝ) ^ 2) + (a : ℝ) ^ 7 / (n : ℝ))))
      ≤ (flQ n a p ρ + 1) / L ^ 20 := by
  obtain ⟨hL7, hL1, hε1, hsm, -, hc1, hc2, -⟩ := h.basic
  have hL0 : 0 < L := by linarith only [hL1]
  have hn := h.num.hn0
  have hε0 := h.hε0
  have hQ : flQ n a p ρ = v3Mu n p a * A ^ 2 + v3Mu n p (a - 1) * B ^ 2 := by rw [hA, hB]; rfl
  have hA0 : 0 ≤ A := by rw [hA]; exact Real.log_nonneg (by linarith only [h.hρ0 a])
  have hB0 : 0 ≤ B := by rw [hB]; exact Real.log_nonneg (by linarith only [h.hρ0 (a - 1)])
  have hA2 : A ≤ 2 * L := by rw [hA]; exact h.hβ a (Or.inl rfl)
  have hB2 : B ≤ 2 * L := by rw [hB]; exact h.hβ (a - 1) (Or.inr rfl)
  have hAρ : A ≤ ρ a := by
    rw [hA]; linarith only [Real.log_le_sub_one_of_pos (by linarith only [h.hρ0 a] : 0 < 1 + ρ a)]
  have hBρ : B ≤ ρ (a - 1) := by
    rw [hB]
    linarith only [Real.log_le_sub_one_of_pos
      (by linarith only [h.hρ0 (a - 1)] : 0 < 1 + ρ (a - 1))]
  have hμa := h.mu_nonneg a
  have hμb := h.mu_nonneg (a - 1)
  have hXa := (mul_le_mul_of_nonneg_right hAρ hμa).trans (h.hρμ a (Or.inl rfl))
  have hXb := (mul_le_mul_of_nonneg_right hBρ hμb).trans (h.hρμ (a - 1) (Or.inr rfl))
  have hab := h.hμab
  have haL := h.haL
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
  have h1n := h.hn
  rw [hQ]
  set μa := v3Mu n p a
  set μb := v3Mu n p (a - 1)
  set c1 := (a : ℝ) ^ 9 / (n : ℝ) ^ 2
  set c2 := (a : ℝ) ^ 7 / (n : ℝ)
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  set X := A * μa + B * μb with hX
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ 2 * L * ((n : ℝ) * ε ^ 2) := by rw [hX]; linarith only [hXa, hXb]
  have hid : μa * (A * (A * (μa * c1 + c2) + B * (μb * c1 + c2 + (a : ℝ))))
      + μb * (B * (A * (μa * c1 + c2) + B * (μb * c1 + c2)))
      = c1 * X ^ 2 + c2 * X * (A + B) + (a : ℝ) * (μa * A * B) := by rw [hX]; ring
  rw [hid]
  have hεsq : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
  have hε4 : ε ^ 4 ≤ ε := by
    calc ε ^ 4 = ε ^ 3 * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (pow_le_one₀ hε0.le hε1) hε0.le
      _ = ε := one_mul ε
  have hfour : (4 : ℝ) ≤ L := le_trans (by norm_num) hL7
  have hstep : ∀ i ≤ 78, 16 * (L ^ i * ε) ≤ 1 / L ^ 20 := by
    intro i hi
    refine le_trans ?_ (hsm (i + 2) (by omega))
    have h1 : (16 : ℝ) ≤ L ^ 2 := by nlinarith only [hfour]
    calc 16 * (L ^ i * ε) ≤ L ^ 2 * (L ^ i * ε) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = L ^ (i + 2) * ε := by rw [pow_add]; ring
  have t1 : c1 * X ^ 2 ≤ 4 * (L ^ 29 * ε) := by
    calc c1 * X ^ 2 ≤ L ^ 27 / (n : ℝ) ^ 2 * (2 * L * ((n : ℝ) * ε ^ 2)) ^ 2 :=
          mul_le_mul hc1 (pow_le_pow_left₀ hX0 hX1 2) (by positivity) (by positivity)
      _ = 4 * (L ^ 29 * ε ^ 4) := by field_simp; ring
      _ ≤ 4 * (L ^ 29 * ε) := by
          have := mul_le_mul_of_nonneg_left hε4 (by positivity : 0 ≤ L ^ 29)
          linarith only [this]
  have t2 : c2 * X * (A + B) ≤ 8 * (L ^ 23 * ε) := by
    have h1 : c2 * X ≤ L ^ 21 / (n : ℝ) * (2 * L * ((n : ℝ) * ε ^ 2)) :=
      mul_le_mul hc2 hX1 hX0 (by positivity)
    calc c2 * X * (A + B) ≤ L ^ 21 / (n : ℝ) * (2 * L * ((n : ℝ) * ε ^ 2)) * (4 * L) :=
          mul_le_mul h1 (by linarith only [hA2, hB2]) (by positivity) (by positivity)
      _ = 8 * (L ^ 23 * ε ^ 2) := by field_simp; ring
      _ ≤ 8 * (L ^ 23 * ε) := by
          have := mul_le_mul_of_nonneg_left hεsq (by positivity : 0 ≤ L ^ 23)
          linarith only [this]
  have t3 : (a : ℝ) * (μa * A * B) ≤ (μa * A ^ 2 + μb * B ^ 2) / L ^ 20 := by
    have h1 : 2 * (A * B) ≤ 1 / L ^ 25 * A ^ 2 + L ^ 25 * B ^ 2 := by
      have h2 := sq_nonneg (A - L ^ 25 * B)
      have h3 : 0 ≤ 1 / L ^ 25 * (A - L ^ 25 * B) ^ 2 := by positivity
      have h4 : 1 / L ^ 25 * (A - L ^ 25 * B) ^ 2
          = 1 / L ^ 25 * A ^ 2 + L ^ 25 * B ^ 2 - 2 * (A * B) := by field_simp; ring
      linarith only [h3, h4]
    have h5 : μa * (L ^ 25 * B ^ 2) ≤ L ^ 28 * ε * (μb * B ^ 2) := by
      have h6 : μa ≤ L ^ 3 * ε * μb := by
        refine hab.trans (mul_le_mul_of_nonneg_right ?_ hμb)
        calc L ^ 3 / (n : ℝ) = L ^ 3 * (1 / (n : ℝ)) := by ring
          _ ≤ L ^ 3 * ε := mul_le_mul_of_nonneg_left (h1n.trans hεsq) (by positivity)
      calc μa * (L ^ 25 * B ^ 2) ≤ L ^ 3 * ε * μb * (L ^ 25 * B ^ 2) :=
            mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = L ^ 28 * ε * (μb * B ^ 2) := by ring
    have h7 : 2 * (μa * A * B) ≤ 1 / L ^ 25 * (μa * A ^ 2) + L ^ 28 * ε * (μb * B ^ 2) := by
      have := mul_le_mul_of_nonneg_left h1 hμa
      linarith only [this, h5]
    have h8 : (a : ℝ) * (2 * (μa * A * B))
        ≤ L ^ 3 * (1 / L ^ 25 * (μa * A ^ 2) + L ^ 28 * ε * (μb * B ^ 2)) :=
      mul_le_mul haL h7 (by positivity) (by positivity)
    have h9 : L ^ 3 * (1 / L ^ 25) ≤ 1 / L ^ 20 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ hL1 (by norm_num)
    have h10 : L ^ 3 * (L ^ 28 * ε) ≤ 1 / L ^ 20 := by
      rw [← mul_assoc, ← pow_add]; exact hsm 31 (by norm_num)
    have h11 := mul_le_mul_of_nonneg_right h9 (by positivity : 0 ≤ μa * A ^ 2)
    have h12 := mul_le_mul_of_nonneg_right h10 (by positivity : 0 ≤ μb * B ^ 2)
    have h13 : (μa * A ^ 2 + μb * B ^ 2) / L ^ 20
        = 1 / L ^ 20 * (μa * A ^ 2) + 1 / L ^ 20 * (μb * B ^ 2) := by ring
    have h14 : 0 ≤ (a : ℝ) * (μa * A * B) := by positivity
    rw [h13]
    linarith only [h8, h11, h12, h14]
  have s1 := hstep 29 (by norm_num)
  have s2 := hstep 23 (by norm_num)
  have h15 : 0 < 1 / L ^ 20 := by positivity
  rw [add_div]
  linarith only [t1, t2, t3, s1, s2, h15]

/-- The weighted pair sum `Δ₀ = ∑_{W ≠ U, |W ∩ U| ≥ 2} β_W β_U P(W, U independent)` is negligible. -/
theorem fl_delta_le {n a m : ℕ} {p L ε : ℝ} {ρ : ℕ → ℝ} (h : FlData n a m p L ε ρ) :
    ∑ W ∈ twoLayerLabels n a, ∑ U ∈ (twoLayerLabels n a).filter
        (fun U => U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U)),
        flB ρ W * flB ρ U * (1 - p) ^ (indepEdges W ∪ indepEdges U).card
      ≤ (flQ n a p ρ + 1) / L ^ 20 := by
  have ha10 := h.num.ha
  have hxp : 0 < 1 - p := by linarith only [h.num.hp1]
  have hA0 : 0 ≤ Real.log (1 + ρ a) := Real.log_nonneg (by linarith only [h.hρ0 a])
  have hB0 : 0 ≤ Real.log (1 + ρ (a - 1)) := Real.log_nonneg (by linarith only [h.hρ0 (a - 1)])
  refine le_trans ?_ (fl_delta_num h rfl rfl)
  let H : ℕ → ℝ := fun t => Real.log (1 + ρ t)
    * (Real.log (1 + ρ a) * (v3Mu n p a * ((a : ℝ) ^ 9 / (n : ℝ) ^ 2) + (a : ℝ) ^ 7 / (n : ℝ)
        + if a < t then (a : ℝ) else 0)
      + Real.log (1 + ρ (a - 1)) * (v3Mu n p (a - 1) * ((a : ℝ) ^ 9 / (n : ℝ) ^ 2)
        + (a : ℝ) ^ 7 / (n : ℝ) + if a - 1 < t then (a : ℝ) else 0))
  have h1 : ∀ W ∈ twoLayerLabels n a, ∑ U ∈ (twoLayerLabels n a).filter
        (fun U => U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U)),
        flB ρ W * flB ρ U * (1 - p) ^ (indepEdges W ∪ indepEdges U).card
      ≤ (1 - p) ^ (indepEdges W).card * H W.card := by
    intro W hW
    have hc := fl_label_card hW
    have h2 := fl_pair_split (n := n) (by omega : 1 ≤ a) p
      (fun U => U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U)) (fun t => Real.log (1 + ρ t)) W
    have h3 := fl_overlap_two h.num (t' := a) (by omega) (by omega) (by omega) le_rfl (rfl : W.card = _)
    have h4 := fl_overlap_two h.num (t' := a - 1) (by omega) (by omega) le_rfl (by omega)
      (rfl : W.card = _)
    have h5 : ∑ U ∈ (twoLayerLabels n a).filter
        (fun U => U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U)),
        flB ρ W * flB ρ U * (1 - p) ^ (indepEdges W ∪ indepEdges U).card
        = flB ρ W * ∑ U ∈ (twoLayerLabels n a).filter
        (fun U => U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U)),
        Real.log (1 + ρ U.card) * (1 - p) ^ (indepEdges W ∪ indepEdges U).card := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun U _ => by unfold flB; ring
    rw [h5, h2, card_indepEdges]
    have h6 := mul_le_mul_of_nonneg_left h3 hA0
    have h7 := mul_le_mul_of_nonneg_left h4 hB0
    refine (mul_le_mul_of_nonneg_left (add_le_add h6 h7) (flB_nonneg h.hρ0 W)).trans (le_of_eq ?_)
    dsimp only [H, flB]
    ring
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [fl_sum_labels_mu (by omega) p H]
  dsimp only [H]
  rw [ite_eq_right (lt_irrefl a), ite_eq_left (by omega : a - 1 < a), ite_eq_right (by omega : ¬ a < a - 1),
    ite_eq_right (lt_irrefl (a - 1))]
  ring

/-! ### Part 6: Conditional expectation of the blocking error -/

theorem fl_exp_pair {n : ℕ} (p : ℝ) (W U : Finset (Fin n)) :
    powersetExp (edgePairs n) p (fun T => (if Disjoint (indepEdges W) T then (1 : ℝ) else 0)
        * (if Disjoint (indepEdges U) T then (1 : ℝ) else 0))
      = (1 - p) ^ (indepEdges W ∪ indepEdges U).card := by
  rw [← fl_exp_disj (Finset.union_subset (indepEdges_subset_edgePairs W)
    (indepEdges_subset_edgePairs U)) p]
  refine fl_exp_congr _ p fun T _ => ?_
  by_cases h1 : Disjoint (indepEdges W) T <;> by_cases h2 : Disjoint (indepEdges U) T <;>
    simp [h1, h2]

/-- Total relative error of the insertion of `W`. -/
noncomputable def flXi {n : ℕ} (a m : ℕ) (ρ : ℕ → ℝ) (δ : ℝ) (W : Finset (Fin n))
    (T : Finset (Sym2 (Fin n))) : ℝ :=
  2 * δ + flKappa m (fun U => ρ U.card) δ W ((flFam n a T).erase W)

theorem flXi_bounds {n a m : ℕ} {ρ : ℕ → ℝ} {δ : ℝ} (hρ : ∀ u, 0 ≤ ρ u) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (W : Finset (Fin n)) (T : Finset (Sym2 (Fin n))) :
    0 ≤ flXi a m ρ δ W T ∧ flXi a m ρ δ W T ≤ 3 := by
  have h1 := flKappa_nonneg (m := m) (δ := δ) (ρ := fun U : Finset (Fin n) => ρ U.card)
    (fun U => hρ _) W ((flFam n a T).erase W)
  have h2 := flKappa_le_one m (fun U : Finset (Fin n) => ρ U.card) δ W ((flFam n a T).erase W)
  unfold flXi
  constructor <;> linarith only [h1, h2, hδ0, hδ1]

theorem fl_xi_num {n a m : ℕ} {p L ε : ℝ} {ρ : ℕ → ℝ} (h : FlData n a m p L ε ρ) (t : ℕ)
    (ht : t = a ∨ t = a - 1) :
    2 * (L ^ 8 * ε) + 3 * (ρ a * (v3Mu n p a * (2 * (a : ℝ) ^ 2 / (n : ℝ)) + (a : ℝ) ^ 7 / (n : ℝ)
          + if a < t then (a : ℝ) else 0)
        + ρ (a - 1) * (v3Mu n p (a - 1) * (2 * (a : ℝ) ^ 2 / (n : ℝ)) + (a : ℝ) ^ 7 / (n : ℝ)
          + if a - 1 < t then (a : ℝ) else 0))
      + 1 / (m : ℝ) * (3 * (ρ a * (2 * v3Mu n p a + 2 * (a : ℝ))
        + ρ (a - 1) * (2 * v3Mu n p (a - 1) + 2 * (a : ℝ)))) ≤ 1 / L ^ 20 := by
  obtain ⟨hL7, hL1, hε1, hsm, -, -, hc2, ha2⟩ := h.basic
  have hL0 : 0 < L := by linarith only [hL1]
  have hn := h.num.hn0
  have hε0 := h.hε0
  have hεsq : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr h.hm
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
  have hite : (if a < t then (a : ℝ) else 0) = 0 := ite_eq_right (by omega)
  have hite2 : (if a - 1 < t then (a : ℝ) else 0) ≤ (a : ℝ) := by
    split_ifs <;> [exact le_rfl; exact ha0]
  have hone : ∀ u, u = a ∨ u = a - 1 →
      ρ u * (v3Mu n p u * (2 * (a : ℝ) ^ 2 / (n : ℝ)) + (a : ℝ) ^ 7 / (n : ℝ)) ≤ 3 * (L ^ 23 * ε) := by
    intro u hu
    have h1 : ρ u * v3Mu n p u * (2 * (a : ℝ) ^ 2 / (n : ℝ))
        ≤ L * ((n : ℝ) * ε ^ 2) * (2 * L ^ 6 / (n : ℝ)) :=
      mul_le_mul (h.hρμ u hu) (div_le_div_of_nonneg_right (by linarith only [ha2]) hn.le)
        (by positivity) (by positivity)
    have h2 : ρ u * ((a : ℝ) ^ 7 / (n : ℝ)) ≤ L ^ 2 * ((n : ℝ) * ε ^ 2) * (L ^ 21 / (n : ℝ)) :=
      mul_le_mul (h.hρa u hu) hc2 (by positivity) (by positivity)
    have h3 : L * ((n : ℝ) * ε ^ 2) * (2 * L ^ 6 / (n : ℝ)) = 2 * (L ^ 7 * ε ^ 2) := by field_simp
    have h4 : L ^ 2 * ((n : ℝ) * ε ^ 2) * (L ^ 21 / (n : ℝ)) = L ^ 23 * ε ^ 2 := by field_simp
    have h5 : L ^ 7 * ε ^ 2 ≤ L ^ 23 * ε ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left hεsq (by positivity : 0 ≤ L ^ 23)
    linarith only [h1, h2, h3, h4, h5, h6]
  have hcont : ρ (a - 1) * (if a - 1 < t then (a : ℝ) else 0) ≤ L ^ 23 * ε := by
    calc ρ (a - 1) * (if a - 1 < t then (a : ℝ) else 0) ≤ L ^ 5 * ε ^ 2 * L ^ 3 :=
          mul_le_mul h.hρb (hite2.trans h.haL) (by split_ifs <;> positivity) (by positivity)
      _ = L ^ 8 * ε ^ 2 := by ring
      _ ≤ L ^ 23 * ε := mul_le_mul (pow_le_pow_right₀ hL1 (by norm_num)) hεsq
          (by positivity) (by positivity)
  have hcap : ∀ u, u = a ∨ u = a - 1 →
      1 / (m : ℝ) * (ρ u * (2 * v3Mu n p u + 2 * (a : ℝ))) ≤ 8 * (L ^ 23 * ε) := by
    intro u hu
    have h1 : ρ u * (2 * v3Mu n p u + 2 * (a : ℝ)) ≤ 4 * (L ^ 5 * ((n : ℝ) * ε ^ 2)) := by
      have h2 := h.hρμ u hu
      have h3 : ρ u * (a : ℝ) ≤ L ^ 2 * ((n : ℝ) * ε ^ 2) * L ^ 3 :=
        mul_le_mul (h.hρa u hu) h.haL ha0 (by positivity)
      have h4 : L * ((n : ℝ) * ε ^ 2) ≤ L ^ 5 * ((n : ℝ) * ε ^ 2) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hL1 (by norm_num)) (by positivity)
      linarith only [h2, h3, h4]
    have h0 : 0 ≤ ρ u * (2 * v3Mu n p u + 2 * (a : ℝ)) :=
      mul_nonneg (h.hρ0 u) (by linarith only [h.mu_nonneg u, ha0])
    calc 1 / (m : ℝ) * (ρ u * (2 * v3Mu n p u + 2 * (a : ℝ)))
        ≤ 2 / ((n : ℝ) * ε) * (4 * (L ^ 5 * ((n : ℝ) * ε ^ 2))) :=
          mul_le_mul h.hmL h1 h0 (by positivity)
      _ = 8 * (L ^ 5 * ε) := by field_simp; ring
      _ ≤ 8 * (L ^ 23 * ε) := by
          have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num : 5 ≤ 23)) hε0.le
          linarith only [this]
  have h1 := hone a (Or.inl rfl)
  have h2 := hone (a - 1) (Or.inr rfl)
  have h3 := hcap a (Or.inl rfl)
  have h4 := hcap (a - 1) (Or.inr rfl)
  have h5 : L ^ 8 * ε ≤ L ^ 23 * ε :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hε0.le
  have h6 : 100 * (L ^ 23 * ε) ≤ 1 / L ^ 20 := by
    refine le_trans ?_ (hsm 24 (by norm_num))
    calc 100 * (L ^ 23 * ε) ≤ L * (L ^ 23 * ε) :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) hL7) (by positivity)
      _ = L ^ 24 * ε := by ring
  have h7 : 0 ≤ L ^ 23 * ε := by positivity
  rw [hite, add_zero]
  linarith only [h1, h2, h3, h4, h5, h6, h7, hcont]

/-- Given that `W` is independent, the insertion error of `W` is small on average. -/
theorem fl_exp_xi_le {n a m : ℕ} {p L ε : ℝ} {ρ : ℕ → ℝ} (h : FlData n a m p L ε ρ)
    {W : Finset (Fin n)} (hW : W ∈ twoLayerLabels n a) :
    powersetExp (edgePairs n) p (fun T => (if Disjoint (indepEdges W) T then (1 : ℝ) else 0)
        * flXi a m ρ (L ^ 8 * ε) W T)
      ≤ (1 - p) ^ (indepEdges W).card * (1 / L ^ 20) := by
  obtain ⟨-, hL1, hε1, hsm, -⟩ := h.basic
  have hL0 : 0 < L := by linarith only [hL1]
  have ha10 := h.num.ha
  have hε0 := h.hε0
  have hxp : 0 < 1 - p := by linarith only [h.num.hp1]
  have hp0 := h.num.hp0
  set δ := L ^ 8 * ε with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := (hsm 8 (by norm_num)).trans
    ((div_le_one (by positivity)).mpr (one_le_pow₀ hL1))
  have he3 : Real.exp δ ≤ 3 := by
    refine (Real.exp_le_exp.mpr hδ1).trans ?_
    linarith only [Real.exp_one_lt_d9]
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr h.hm
  let I : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ :=
    fun U T => if Disjoint (indepEdges U) T then (1 : ℝ) else 0
  have hI0 : ∀ U T, 0 ≤ I U T := fun U T => by dsimp only [I]; split_ifs <;> norm_num
  let N1 := (twoLayerLabels n a).filter (fun U => U ≠ W ∧ ¬ Disjoint U W)
  let N2 := (twoLayerLabels n a).filter (fun U => U ≠ W)
  have hpt : ∀ T ⊆ edgePairs n, I W T * flXi a m ρ δ W T
      ≤ 2 * δ * I W T + ((3 * ∑ U ∈ N1, ρ U.card * (I W T * I U T))
        + 1 / (m : ℝ) * (3 * ∑ U ∈ N2, ρ U.card * (I W T * I U T))) := by
    intro T _
    have hs1 : ∑ U ∈ ((flFam n a T).erase W).filter (fun U => ¬ Disjoint U W), ρ U.card * Real.exp δ
        = Real.exp δ * ∑ U ∈ N1, ρ U.card * I U T := by
      have hset : ((flFam n a T).erase W).filter (fun U => ¬ Disjoint U W)
          = N1.filter (fun U => Disjoint (indepEdges U) T) := by
        ext U
        simp only [flFam, N1, Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [hset, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      dsimp only [I]
      split_ifs <;> ring
    have hs2 : ∑ U ∈ (flFam n a T).erase W, ρ U.card * Real.exp δ
        = Real.exp δ * ∑ U ∈ N2, ρ U.card * I U T := by
      have hset : (flFam n a T).erase W = N2.filter (fun U => Disjoint (indepEdges U) T) := by
        ext U
        simp only [flFam, N2, Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [hset, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      dsimp only [I]
      split_ifs <;> ring
    have hk : flKappa m (fun U => ρ U.card) δ W ((flFam n a T).erase W)
        ≤ Real.exp δ * ∑ U ∈ N1, ρ U.card * I U T
          + 1 / (m : ℝ) * (Real.exp δ * ∑ U ∈ N2, ρ U.card * I U T) := by
      unfold flKappa
      rw [← hs1, ← hs2]
      exact min_le_right _ _
    have hn1 : 0 ≤ ∑ U ∈ N1, ρ U.card * I U T :=
      Finset.sum_nonneg fun U _ => mul_nonneg (h.hρ0 _) (hI0 U T)
    have hn2 : 0 ≤ ∑ U ∈ N2, ρ U.card * I U T :=
      Finset.sum_nonneg fun U _ => mul_nonneg (h.hρ0 _) (hI0 U T)
    have h1 := mul_le_mul_of_nonneg_right he3 hn1
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he3 hn2)
      (by positivity : 0 ≤ 1 / (m : ℝ))
    have h3 : flXi a m ρ δ W T ≤ 2 * δ + (3 * ∑ U ∈ N1, ρ U.card * I U T
        + 1 / (m : ℝ) * (3 * ∑ U ∈ N2, ρ U.card * I U T)) := by
      unfold flXi; linarith only [hk, h1, h2]
    have h4 := mul_le_mul_of_nonneg_left h3 (hI0 W T)
    refine h4.trans (le_of_eq ?_)
    have h5 : ∀ N : Finset (Finset (Fin n)), ∑ U ∈ N, ρ U.card * (I W T * I U T)
        = I W T * ∑ U ∈ N, ρ U.card * I U T := fun N => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun U _ => by ring
    rw [h5, h5]; ring
  refine (fl_exp_mono (edgePairs n) hp0.le (by linarith only [h.num.hp1]) hpt).trans ?_
  have hE : ∀ N : Finset (Finset (Fin n)),
      powersetExp (edgePairs n) p (fun T => ∑ U ∈ N, ρ U.card * (I W T * I U T))
        = ∑ U ∈ N, ρ U.card * (1 - p) ^ (indepEdges W ∪ indepEdges U).card := by
    intro N
    rw [fl_exp_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [fl_exp_const_mul, fl_exp_pair]
  rw [fl_exp_add, fl_exp_add, fl_exp_const_mul, fl_exp_const_mul, fl_exp_const_mul, fl_exp_const_mul,
    hE, hE, fl_exp_disj (indepEdges_subset_edgePairs W)]
  have hc := fl_label_card hW
  have h1a := fl_overlap_one h.num (t' := a) (by omega) (by omega) (by omega) le_rfl (rfl : W.card = _)
  have h1b := fl_overlap_one h.num (t' := a - 1) (by omega) (by omega) le_rfl (by omega)
    (rfl : W.card = _)
  have h2a := fl_overlap_all h.num (t' := a) (by omega) (by omega) (by omega) le_rfl (rfl : W.card = _)
  have h2b := fl_overlap_all h.num (t' := a - 1) (by omega) (by omega) le_rfl (by omega)
    (rfl : W.card = _)
  dsimp only [N1, N2]
  rw [fl_pair_split (by omega : 1 ≤ a) p (fun U => U ≠ W ∧ ¬ Disjoint U W) ρ W,
    fl_pair_split (by omega : 1 ≤ a) p (fun U => U ≠ W) ρ W, card_indepEdges]
  have g1a := mul_le_mul_of_nonneg_left h1a (h.hρ0 a)
  have g1b := mul_le_mul_of_nonneg_left h1b (h.hρ0 (a - 1))
  have g2a := mul_le_mul_of_nonneg_left h2a (h.hρ0 a)
  have g2b := mul_le_mul_of_nonneg_left h2b (h.hρ0 (a - 1))
  have g2 := mul_le_mul_of_nonneg_left (add_le_add g2a g2b) (by positivity : 0 ≤ 1 / (m : ℝ) * 3)
  have hnum := mul_le_mul_of_nonneg_left (fl_xi_num h W.card hc)
    (by positivity : 0 ≤ (1 - p) ^ (W.card.choose 2))
  refine le_trans ?_ hnum
  rw [← hδ]
  linarith only [g1a, g1b, g2]

/-! ### Part 7: Efron–Stein for the linearization error, and the linear statistic -/

/-- Linear statistic `∑_W β_W 1_W = β_a I_a + β_b I_b`. -/
noncomputable def flLin (n a : ℕ) (ρ : ℕ → ℝ) (T : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ W ∈ flFam n a T, flB ρ W

/-- Linearization error `log Z - ∑_W β_W 1_W`. -/
noncomputable def flG (n a m : ℕ) (w : Finset (Finset (Fin n)) → ℝ) (ρ : ℕ → ℝ)
    (T : Finset (Sym2 (Fin n))) : ℝ :=
  Real.log (flZ m w (flFam n a T)) - flLin n a ρ T

/-- One-edge difference of the linearization error. -/
theorem flG_diff_le {n a m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} {ρ : ℕ → ℝ} {δ : ℝ}
    (h : FlIns m w (twoLayerLabels n a) (fun W => ρ W.card) δ) (T : Finset (Sym2 (Fin n)))
    (e : Sym2 (Fin n)) :
    |flG n a m w ρ (insert e T) - flG n a m w ρ (T.erase e)|
      ≤ ∑ W ∈ (flFam n a (T.erase e)).filter (fun W => e ∈ indepEdges W),
          flB ρ W * flXi a m ρ δ W (T.erase e) := by
  set F := flFam n a (insert e T) with hF
  set G := flFam n a (T.erase e) with hG
  set D := G.filter (fun W => e ∈ indepEdges W) with hD
  have hdisj : ∀ W, Disjoint (indepEdges W) (insert e T)
      ↔ e ∉ indepEdges W ∧ Disjoint (indepEdges W) (T.erase e) := by
    intro W
    rw [Finset.disjoint_insert_right]
    refine and_congr_right fun he => ?_
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h1 x hx hxT; exact h1 hx (Finset.mem_of_mem_erase hxT)
    · intro h1 x hx hxT
      exact h1 hx (Finset.mem_erase.mpr ⟨fun hxe => he (hxe ▸ hx), hxT⟩)
  have hFG : F ⊆ G := by
    intro W hW
    have h1 := Finset.mem_filter.mp hW
    exact Finset.mem_filter.mpr ⟨h1.1, ((hdisj W).mp h1.2).2⟩
  have hFD : F ∪ D = G := by
    ext W
    simp only [hF, hD, hG, flFam, Finset.mem_union, Finset.mem_filter, hdisj]
    tauto
  have hd : Disjoint F D := by
    rw [Finset.disjoint_left]
    intro W h1 h2
    exact ((hdisj W).mp (Finset.mem_filter.mp h1).2).1 (Finset.mem_filter.mp h2).2
  have h1 := flZ_log_union h (G := G) (Finset.filter_subset _ _) hFG (Finset.filter_subset _ _) hd
  rw [hFD] at h1
  have h2 : flLin n a ρ (T.erase e) = flLin n a ρ (insert e T) + ∑ W ∈ D, flB ρ W := by
    unfold flLin
    rw [← hG, ← hF, ← hFD, Finset.sum_union hd]
  have h3 : flG n a m w ρ (insert e T) - flG n a m w ρ (T.erase e)
      = -(Real.log (flZ m w G) - Real.log (flZ m w F) - ∑ W ∈ D, Real.log (1 + ρ W.card)) := by
    unfold flG
    rw [h2, ← hG, ← hF]
    unfold flB
    ring
  rw [h3, abs_neg]
  exact h1

/-- Pointwise bound for the sum of squares over edge slots. -/
theorem fl_sq_sum_le {n a : ℕ} (ha : 1 ≤ a) (F : Finset (Finset (Fin n)))
    (hF : F ⊆ twoLayerLabels n a) (c : Finset (Fin n) → ℝ) (hc : ∀ W, 0 ≤ c W) :
    ∑ e ∈ edgePairs n, (∑ W ∈ F.filter (fun W => e ∈ indepEdges W), c W) ^ 2
      ≤ (a : ℝ) ^ 2 * (∑ W ∈ F, c W ^ 2 + ∑ W ∈ F, ∑ U ∈ F.filter
          (fun U => U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U)), c W * c U) := by
  have h1 : ∀ e, (∑ W ∈ F.filter (fun W => e ∈ indepEdges W), c W) ^ 2
      = ∑ W ∈ F, ∑ U ∈ F, if e ∈ indepEdges W ∩ indepEdges U then c W * c U else 0 := by
    intro e
    rw [sq, Finset.sum_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun U _ => ?_
    by_cases h2 : e ∈ indepEdges W <;> by_cases h3 : e ∈ indepEdges U <;> simp [h2, h3]
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_comm, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun W hW => ?_
  rw [Finset.sum_comm]
  have hcard : ∀ U ∈ F, ∑ e ∈ edgePairs n, (if e ∈ indepEdges W ∩ indepEdges U then c W * c U else 0)
      ≤ (if U = W then (a : ℝ) ^ 2 * c W ^ 2 else 0)
        + if U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U) then (a : ℝ) ^ 2 * (c W * c U)
          else 0 := by
    intro U _
    have hsub : indepEdges W ∩ indepEdges U ⊆ edgePairs n :=
      Finset.inter_subset_left.trans (indepEdges_subset_edgePairs W)
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
      Finset.sum_const, nsmul_eq_mul]
    have hcc : 0 ≤ c W * c U := mul_nonneg (hc W) (hc U)
    have hle : ((indepEdges W ∩ indepEdges U).card : ℝ) ≤ (a : ℝ) ^ 2 := by
      have h4 : (indepEdges W ∩ indepEdges U).card ≤ W.card.choose 2 := by
        rw [← card_indepEdges]; exact Finset.card_le_card Finset.inter_subset_left
      have h5 : W.card ≤ a := by have := fl_label_card (hF hW); omega
      have h6 : W.card.choose 2 ≤ a ^ 2 :=
        (Nat.choose_le_pow _ 2).trans (Nat.pow_le_pow_left h5 2)
      exact_mod_cast h4.trans h6
    have h7 := mul_le_mul_of_nonneg_right hle hcc
    by_cases h8 : U = W
    · subst h8
      rw [ite_eq_left rfl, ite_eq_right (fun h9 => h9.1 rfl), add_zero, sq (c U)]
      exact h7
    · by_cases h9 : Disjoint (indepEdges W) (indepEdges U)
      · rw [Finset.disjoint_iff_inter_eq_empty.mp h9, ite_eq_right h8,
          ite_eq_right (fun h10 => h10.2 (Finset.disjoint_iff_inter_eq_empty.mpr
            (Finset.disjoint_iff_inter_eq_empty.mp h9)))]
        simp
      · rw [ite_eq_right h8, ite_eq_left ⟨h8, h9⟩, zero_add]
        exact h7
  refine (Finset.sum_le_sum hcard).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hW, ← Finset.sum_filter, mul_add,
    Finset.mul_sum]

theorem fl_exp_fam_sum {n a : ℕ} (p : ℝ) (f : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ) :
    powersetExp (edgePairs n) p (fun T => ∑ W ∈ flFam n a T, f W T)
      = ∑ W ∈ twoLayerLabels n a, powersetExp (edgePairs n) p
          (fun T => (if Disjoint (indepEdges W) T then (1 : ℝ) else 0) * f W T) := by
  rw [← fl_exp_sum]
  refine fl_exp_congr _ p fun T _ => ?_
  unfold flFam
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun W _ => by split_ifs <;> ring

theorem fl_exp_pair_sum {n a : ℕ} (p : ℝ) (P : Finset (Fin n) → Finset (Fin n) → Prop)
    [∀ W, DecidablePred (P W)]
    (g : Finset (Fin n) → Finset (Fin n) → ℝ) :
    powersetExp (edgePairs n) p (fun T => ∑ W ∈ flFam n a T, ∑ U ∈ (flFam n a T).filter (P W), g W U)
      = ∑ W ∈ twoLayerLabels n a, ∑ U ∈ (twoLayerLabels n a).filter (P W),
          g W U * (1 - p) ^ (indepEdges W ∪ indepEdges U).card := by
  rw [fl_exp_fam_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [Finset.sum_congr rfl fun U _ => by rw [← fl_exp_pair p W U, ← fl_exp_const_mul], ← fl_exp_sum]
  refine fl_exp_congr _ p fun T _ => ?_
  have h1 : (flFam n a T).filter (P W)
      = ((twoLayerLabels n a).filter (P W)).filter (fun U => Disjoint (indepEdges U) T) := by
    unfold flFam; rw [Finset.filter_filter, Finset.filter_filter]
    exact Finset.filter_congr fun U _ => and_comm
  rw [h1, Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun U _ => by split_ifs <;> ring

/-- `∑_W β_W² (1 - p)^{|E(W)|} = A_k²`. -/
theorem fl_sum_sq_eq {n a : ℕ} (ha : 1 ≤ a) (p : ℝ) (ρ : ℕ → ℝ) :
    ∑ W ∈ twoLayerLabels n a, (1 - p) ^ (indepEdges W).card * flB ρ W ^ 2 = flQ n a p ρ :=
  fl_sum_labels_mu ha p (fun t => Real.log (1 + ρ t) ^ 2)

/-- **Linearization (Lemma 12.6), quantitative form.** -/
theorem flG_variance_le {n a m : ℕ} {p L ε : ℝ} {ρ : ℕ → ℝ} (h : FlData n a m p L ε ρ)
    {w : Finset (Finset (Fin n)) → ℝ}
    (hI : FlIns m w (twoLayerLabels n a) (fun W => ρ W.card) (L ^ 8 * ε)) :
    powersetExp (edgePairs n) p
        (fun T => (flG n a m w ρ T - powersetExp (edgePairs n) p (flG n a m w ρ)) ^ 2)
      ≤ (flQ n a p ρ + 1) / L ^ 10 := by
  obtain ⟨hL7, hL1, -, -, -, -, -, ha2⟩ := h.basic
  have hL0 : 0 < L := by linarith only [hL1]
  have ha10 := h.num.ha
  have hp0 := h.num.hp0
  have hp1 : p ≤ 1 := by linarith only [h.num.hp1]
  have hQ := flQ_nonneg h
  set δ := L ^ 8 * ε
  let c : Finset (Sym2 (Fin n)) → Finset (Fin n) → ℝ := fun T W => flB ρ W * flXi a m ρ δ W T
  have hξ : ∀ (W : Finset (Fin n)) (T : Finset (Sym2 (Fin n))), 0 ≤ flXi a m ρ δ W T ∧ flXi a m ρ δ W T ≤ 3 :=
    fun W T => flXi_bounds h.hρ0 hI.hδ0 hI.hδ1 W T
  have hβ : ∀ W : Finset (Fin n), 0 ≤ flB ρ W := flB_nonneg h.hρ0
  have hc0 : ∀ T W, 0 ≤ c T W := fun T W => mul_nonneg (hβ W) (hξ W T).1
  let he : Sym2 (Fin n) → Finset (Sym2 (Fin n)) → ℝ :=
    fun e T => ∑ W ∈ (flFam n a T).filter (fun W => e ∈ indepEdges W), c T W
  refine (powersetVar_le_efron_stein (edgePairs n) hp0.le hp1 _).trans ?_
  have h1 : ∀ e ∈ edgePairs n, p * (1 - p) * powersetExp (edgePairs n) p
      (fun T => (flG n a m w ρ (insert e T) - flG n a m w ρ (T.erase e)) ^ 2)
      ≤ powersetExp (edgePairs n) p (fun T => he e T ^ 2) := by
    intro e hemem
    have h2 : powersetExp (edgePairs n) p
        (fun T => (flG n a m w ρ (insert e T) - flG n a m w ρ (T.erase e)) ^ 2)
        ≤ powersetExp (edgePairs n) p (fun T => (fun T => he e T ^ 2) (T.erase e)) := by
      refine fl_exp_mono _ hp0.le hp1 fun T _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (flG_diff_le hI T e) 2
    have h3 := fl_exp_erase hemem p (fun T => he e T ^ 2)
    have h4 : powersetExp (edgePairs n) p (fun T => if e ∈ T then 0 else he e T ^ 2)
        ≤ powersetExp (edgePairs n) p (fun T => he e T ^ 2) := by
      refine fl_exp_mono _ hp0.le hp1 fun T _ => ?_
      split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    have h5 : 0 ≤ powersetExp (edgePairs n) p (fun T => if e ∈ T then 0 else he e T ^ 2) := by
      refine (le_of_eq (fl_exp_const (edgePairs n) p 0).symm).trans
        (fl_exp_mono _ hp0.le hp1 fun T _ => ?_)
      split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    have h6 := mul_le_mul_of_nonneg_left h2 (by linarith only [hp1] : 0 ≤ 1 - p)
    rw [h3] at h6
    calc p * (1 - p) * powersetExp (edgePairs n) p
          (fun T => (flG n a m w ρ (insert e T) - flG n a m w ρ (T.erase e)) ^ 2)
        = p * ((1 - p) * powersetExp (edgePairs n) p
          (fun T => (flG n a m w ρ (insert e T) - flG n a m w ρ (T.erase e)) ^ 2)) := by ring
      _ ≤ p * powersetExp (edgePairs n) p (fun T => if e ∈ T then 0 else he e T ^ 2) :=
          mul_le_mul_of_nonneg_left h6 hp0.le
      _ ≤ 1 * powersetExp (edgePairs n) p (fun T => if e ∈ T then 0 else he e T ^ 2) :=
          mul_le_mul_of_nonneg_right hp1 h5
      _ ≤ _ := by rw [one_mul]; exact h4
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← fl_exp_sum]
  have h7 : ∀ T ⊆ edgePairs n, ∑ e ∈ edgePairs n, he e T ^ 2
      ≤ (a : ℝ) ^ 2 * (3 * (∑ W ∈ flFam n a T, flB ρ W ^ 2 * flXi a m ρ δ W T)
        + 9 * ∑ W ∈ flFam n a T, ∑ U ∈ (flFam n a T).filter
          (fun U => U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U)), flB ρ W * flB ρ U) := by
    intro T _
    refine (fl_sq_sum_le (by omega) (flFam n a T) (Finset.filter_subset _ _) (c T) (hc0 T)).trans
      (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun W _ => ?_
      have h8 := mul_le_mul_of_nonneg_left (hξ W T).2
        (mul_nonneg (sq_nonneg (flB ρ W)) (hξ W T).1)
      dsimp only [c]
      linarith only [h8]
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun W _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun U _ => ?_
      have h9 := mul_le_mul (hξ W T).2 (hξ U T).2 (hξ U T).1 (by norm_num)
      have h10 := mul_le_mul_of_nonneg_left h9 (mul_nonneg (hβ W) (hβ U))
      dsimp only [c]
      linarith only [h10]
  refine (fl_exp_mono _ hp0.le hp1 h7).trans ?_
  rw [fl_exp_const_mul, fl_exp_add, fl_exp_const_mul, fl_exp_const_mul, fl_exp_pair_sum,
    fl_exp_fam_sum]
  have h11 := fl_delta_le h
  have h12 : ∑ W ∈ twoLayerLabels n a, powersetExp (edgePairs n) p
      (fun T => (if Disjoint (indepEdges W) T then (1 : ℝ) else 0)
        * (flB ρ W ^ 2 * flXi a m ρ δ W T)) ≤ flQ n a p ρ / L ^ 20 := by
    rw [← fl_sum_sq_eq (by omega : 1 ≤ a), Finset.sum_div]
    refine Finset.sum_le_sum fun W hW => ?_
    have h13 := mul_le_mul_of_nonneg_left (fl_exp_xi_le h hW) (sq_nonneg (flB ρ W))
    rw [← fl_exp_const_mul] at h13
    calc powersetExp (edgePairs n) p (fun T => (if Disjoint (indepEdges W) T then (1 : ℝ) else 0)
          * (flB ρ W ^ 2 * flXi a m ρ δ W T))
        = powersetExp (edgePairs n) p (fun T => flB ρ W ^ 2
          * ((if Disjoint (indepEdges W) T then (1 : ℝ) else 0) * flXi a m ρ δ W T)) :=
          fl_exp_congr _ p fun T _ => by ring
      _ ≤ _ := h13
      _ = _ := by ring
  have h14 : 3 * (flQ n a p ρ / L ^ 20) + 9 * ((flQ n a p ρ + 1) / L ^ 20)
      ≤ 12 * ((flQ n a p ρ + 1) / L ^ 20) := by
    have : flQ n a p ρ / L ^ 20 ≤ (flQ n a p ρ + 1) / L ^ 20 :=
      div_le_div_of_nonneg_right (by linarith only []) (by positivity)
    linarith only [this]
  have h15 : 0 ≤ (flQ n a p ρ + 1) / L ^ 20 := by positivity
  calc _ ≤ (a : ℝ) ^ 2 * (12 * ((flQ n a p ρ + 1) / L ^ 20)) :=
        mul_le_mul_of_nonneg_left (by linarith only [h11, h12, h14]) (by positivity)
    _ ≤ L ^ 6 * (L * ((flQ n a p ρ + 1) / L ^ 20)) :=
        mul_le_mul ha2 (mul_le_mul_of_nonneg_right (le_trans (by norm_num) hL7) h15)
          (by positivity) (by positivity)
    _ = (flQ n a p ρ + 1) / L ^ 13 := by field_simp
    _ ≤ (flQ n a p ρ + 1) / L ^ 10 :=
        div_le_div_of_nonneg_left (by linarith only [hQ]) (by positivity)
          (pow_le_pow_right₀ hL1 (by norm_num))

/-- Mean of the linear statistic. -/
theorem flLin_mean {n a : ℕ} (p : ℝ) (ρ : ℕ → ℝ) :
    powersetExp (edgePairs n) p (flLin n a ρ)
      = ∑ W ∈ twoLayerLabels n a, (1 - p) ^ (indepEdges W).card * flB ρ W := by
  unfold flLin
  rw [fl_exp_fam_sum p (fun W _ => flB ρ W)]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [← fl_exp_disj (indepEdges_subset_edgePairs W) p, mul_comm, ← fl_exp_const_mul]
  exact fl_exp_congr _ p fun T _ => mul_comm _ _

/-- Variance of the linear statistic. -/
theorem flLin_variance_le {n a m : ℕ} {p L ε : ℝ} {ρ : ℕ → ℝ} (h : FlData n a m p L ε ρ) :
    powersetExp (edgePairs n) p
        (fun T => (flLin n a ρ T - powersetExp (edgePairs n) p (flLin n a ρ)) ^ 2)
      ≤ flQ n a p ρ + (flQ n a p ρ + 1) / L ^ 20 := by
  have ha10 := h.num.ha
  have hxp : 0 < 1 - p := by linarith only [h.num.hp1]
  set M := powersetExp (edgePairs n) p (flLin n a ρ) with hM
  have h1 : powersetExp (edgePairs n) p (fun T => (flLin n a ρ T - M) ^ 2)
      = powersetExp (edgePairs n) p (fun T => flLin n a ρ T ^ 2) - M ^ 2 := by
    have h2 : ∀ T ⊆ edgePairs n, (flLin n a ρ T - M) ^ 2
        = flLin n a ρ T ^ 2 + ((-2 * M) * flLin n a ρ T + M ^ 2) := fun T _ => by ring
    rw [fl_exp_congr _ p h2, fl_exp_add, fl_exp_add, fl_exp_const_mul, fl_exp_const, ← hM]
    ring
  have h3 : powersetExp (edgePairs n) p (fun T => flLin n a ρ T ^ 2)
      = ∑ W ∈ twoLayerLabels n a, ∑ U ∈ twoLayerLabels n a,
          flB ρ W * flB ρ U * (1 - p) ^ (indepEdges W ∪ indepEdges U).card := by
    have h4 := fl_exp_pair_sum (n := n) (a := a) p (fun _ _ => True) (fun W U => flB ρ W * flB ρ U)
    simp only [Finset.filter_true] at h4
    rw [← h4]
    refine fl_exp_congr _ p fun T _ => ?_
    unfold flLin
    rw [sq, Finset.sum_mul_sum]
  have h5 : M ^ 2 = ∑ W ∈ twoLayerLabels n a, ∑ U ∈ twoLayerLabels n a,
      flB ρ W * flB ρ U * ((1 - p) ^ (indepEdges W).card * (1 - p) ^ (indepEdges U).card) := by
    rw [hM, flLin_mean, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun U _ => by ring
  rw [h1, h3, h5, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (add_le_add (le_of_eq (fl_sum_sq_eq (by omega : 1 ≤ a) p ρ)) (fl_delta_le h))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun W hW => ?_
  rw [← Finset.sum_sub_distrib]
  have h6 : ∀ U ∈ twoLayerLabels n a,
      flB ρ W * flB ρ U * (1 - p) ^ (indepEdges W ∪ indepEdges U).card
        - flB ρ W * flB ρ U * ((1 - p) ^ (indepEdges W).card * (1 - p) ^ (indepEdges U).card)
      ≤ (if U = W then (1 - p) ^ (indepEdges W).card * flB ρ W ^ 2 else 0)
        + if U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U) then
            flB ρ W * flB ρ U * (1 - p) ^ (indepEdges W ∪ indepEdges U).card else 0 := by
    intro U _
    have hnn : 0 ≤ flB ρ W * flB ρ U * ((1 - p) ^ (indepEdges W).card
        * (1 - p) ^ (indepEdges U).card) :=
      mul_nonneg (mul_nonneg (flB_nonneg h.hρ0 W) (flB_nonneg h.hρ0 U)) (by positivity)
    by_cases h8 : U = W
    · subst h8
      rw [ite_eq_left rfl, ite_eq_right (fun h9 => h9.1 rfl), Finset.union_self, add_zero]
      linarith only [hnn]
    · by_cases h9 : Disjoint (indepEdges W) (indepEdges U)
      · rw [ite_eq_right h8, ite_eq_right (fun h10 => h10.2 h9), Finset.card_union_of_disjoint h9,
          pow_add]
        linarith only []
      · rw [ite_eq_right h8, ite_eq_left ⟨h8, h9⟩, zero_add]
        linarith only [hnn]
  refine (Finset.sum_le_sum h6).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hW, ← Finset.sum_filter]

/-! ### Part 8: Laplace transform of the linear statistic -/

theorem fl_indepEdges_injOn {n a : ℕ} (ha : 10 ≤ a) :
    Set.InjOn (indepEdges (n := n)) (twoLayerLabels n a : Set (Finset (Fin n))) := by
  intro W hW U hU heq
  have h1 := fl_label_card (Finset.mem_coe.mp hW)
  have h2 := fl_label_card (Finset.mem_coe.mp hU)
  have h3 : W.card.choose 2 = U.card.choose 2 := by
    rw [← card_indepEdges, ← card_indepEdges, heq]
  have h4 : a.choose 2 = (a - 1).choose 2 + (a - 1) := by
    have h5 := fl_add_choose_two (a - 1) 1
    have h6 : (1 : ℕ).choose 2 = 0 := by decide
    rw [show a - 1 + 1 = a by omega, h6] at h5
    omega
  have h7 : W.card = U.card := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h3 ⊢ <;> omega
  refine indepEdges_injOn_powersetCard (a := W.card) (by omega) ?_ ?_ heq
  · exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩)
  · exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h7.symm⟩)

/-- Mark probability `1 - e^{-c β_B}` as a function of the edge set of a label. -/
noncomputable def flEta (n a : ℕ) (ρ : ℕ → ℝ) (c : ℝ) (B : Finset (Sym2 (Fin n))) : ℝ :=
  1 - Real.exp (-(c * Real.log (1 + ρ (if B.card = a.choose 2 then a else a - 1))))

theorem flEta_eq {n a : ℕ} (ha : 10 ≤ a) (ρ : ℕ → ℝ) (c : ℝ) {W : Finset (Fin n)}
    (hW : W ∈ twoLayerLabels n a) :
    flEta n a ρ c (indepEdges W) = 1 - Real.exp (-(c * flB ρ W)) := by
  unfold flEta flB
  have h1 := fl_label_card hW
  have h4 : a.choose 2 = (a - 1).choose 2 + (a - 1) := by
    have h5 := fl_add_choose_two (a - 1) 1
    have h6 : (1 : ℕ).choose 2 = 0 := by decide
    rw [show a - 1 + 1 = a by omega, h6] at h5
    omega
  rw [card_indepEdges]
  rcases h1 with h1 | h1
  · rw [h1, ite_eq_left rfl]
  · rw [h1, ite_eq_right (by omega)]

theorem flEta_mem {n a : ℕ} {ρ : ℕ → ℝ} (hρ : ∀ u, 0 ≤ ρ u) {c : ℝ} (hc : 0 ≤ c)
    (B : Finset (Sym2 (Fin n))) : 0 ≤ flEta n a ρ c B ∧ flEta n a ρ c B ≤ 1 := by
  unfold flEta
  have h1 : 0 ≤ Real.log (1 + ρ (if B.card = a.choose 2 then a else a - 1)) :=
    Real.log_nonneg (by linarith only [hρ (if B.card = a.choose 2 then a else a - 1)])
  have h2 := Real.exp_pos (-(c * Real.log (1 + ρ (if B.card = a.choose 2 then a else a - 1))))
  have h3 := Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg hc h1] :
    -(c * Real.log (1 + ρ (if B.card = a.choose 2 then a else a - 1))) ≤ 0)
  constructor <;> linarith only [h2, h3]

theorem fl_prod_eq {n a : ℕ} (ha : 10 ≤ a) (ρ : ℕ → ℝ) (c : ℝ) (T : Finset (Sym2 (Fin n))) :
    ∏ B ∈ (twoLayerLabels n a).image indepEdges, (1 - if Disjoint T B then flEta n a ρ c B else 0)
      = Real.exp (-(c * flLin n a ρ T)) := by
  rw [Finset.prod_image (fl_indepEdges_injOn ha)]
  unfold flLin flFam
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun W hW => ?_
  by_cases h : Disjoint (indepEdges W) T
  · rw [ite_eq_left (disjoint_comm.mp h), ite_eq_left h, flEta_eq ha ρ c hW]; ring
  · rw [ite_eq_right (fun h1 => h (disjoint_comm.mp h1)), ite_eq_right h]; simp

/-- Laplace transform of the centred linear statistic. -/
noncomputable def flLap (n a : ℕ) (p : ℝ) (ρ : ℕ → ℝ) (c : ℝ) : ℝ :=
  powersetExp (edgePairs n) p
    (fun T => Real.exp (-(c * (flLin n a ρ T - powersetExp (edgePairs n) p (flLin n a ρ)))))

theorem flLap_eq {n a : ℕ} (ha : 10 ≤ a) (p : ℝ) (ρ : ℕ → ℝ) (c : ℝ) :
    flLap n a p ρ c
      = Real.exp (∑ W ∈ twoLayerLabels n a, (1 - p) ^ (indepEdges W).card * (c * flB ρ W))
        * powersetExp (edgePairs n) p (fun T => ∏ B ∈ (twoLayerLabels n a).image indepEdges,
            (1 - if Disjoint T B then flEta n a ρ c B else 0)) := by
  unfold flLap
  rw [← fl_exp_const_mul]
  refine fl_exp_congr _ p fun T _ => ?_
  rw [fl_prod_eq ha, ← Real.exp_add, flLin_mean]
  congr 1
  have : ∑ W ∈ twoLayerLabels n a, (1 - p) ^ (indepEdges W).card * (c * flB ρ W)
      = c * ∑ W ∈ twoLayerLabels n a, (1 - p) ^ (indepEdges W).card * flB ρ W := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun W _ => by ring
  rw [this]; ring

theorem fl_label_prob_le {n a m : ℕ} {p L ε : ℝ} {ρ : ℕ → ℝ} (h : FlData n a m p L ε ρ)
    {W : Finset (Fin n)} (hW : W ∈ twoLayerLabels n a) :
    (1 - p) ^ (indepEdges W).card ≤ 1 / L ∧ (1 - p) ^ (indepEdges W).card ≤ 1 / 2 := by
  obtain ⟨hL7, hL1, hε1, hsm, -⟩ := h.basic
  have hL0 : 0 < L := by linarith only [hL1]
  have hn := h.num.hn0
  have ha10 := h.num.ha
  have hxp : 0 < 1 - p := by linarith only [h.num.hp1]
  have hx1 : 1 - p ≤ 1 := by linarith only [h.num.hp0]
  have hε0 := h.hε0
  have h1 : a - 2 ≤ (indepEdges W).card := by
    rw [card_indepEdges]
    have hc := fl_label_card hW
    have h5 := fl_add_choose_two (W.card - 1) 1
    rw [show W.card - 1 + 1 = W.card by omega] at h5
    omega
  have h2 : (1 - p) ^ (indepEdges W).card ≤ 1 / L := by
    refine (pow_le_pow_of_le_one hxp.le hx1 h1).trans (h.num.hlo.trans ?_)
    have h3 : ((a : ℝ) / (n : ℝ)) ^ 2 = (a : ℝ) ^ 2 / (n : ℝ) * (1 / (n : ℝ)) := by field_simp
    have h4 : (a : ℝ) ^ 2 / (n : ℝ) ≤ 1 := (div_le_one hn).mpr (h.num.pow_le (by norm_num))
    rw [h3]
    calc (a : ℝ) ^ 2 / (n : ℝ) * (1 / (n : ℝ)) ≤ 1 * ε ^ 2 :=
          mul_le_mul h4 h.hn (by positivity) (by norm_num)
      _ ≤ L ^ 0 * ε := by nlinarith only [hε0, hε1]
      _ ≤ 1 / L ^ 20 := hsm 0 (by norm_num)
      _ ≤ 1 / L := one_div_le_one_div_of_le hL0 (le_self_pow₀ hL1 (by norm_num))
  refine ⟨h2, h2.trans (one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) hL7))⟩

/-- Lower bound for the Laplace transform (Harris). -/
theorem flLap_ge {n a m : ℕ} {p L ε : ℝ} {ρ : ℕ → ℝ} (h : FlData n a m p L ε ρ) {c : ℝ}
    (hc : 0 ≤ c) :
    Real.exp (c ^ 2 * flQ n a p ρ * (1 / 2 - 2 * (c * L) - 1 / L)) ≤ flLap n a p ρ c := by
  obtain ⟨-, hL1, -⟩ := h.basic
  have hL0 : 0 < L := by linarith only [hL1]
  have ha10 := h.num.ha
  have hp0 := h.num.hp0
  have hp1 : p ≤ 1 := by linarith only [h.num.hp1]
  have hxp : 0 < 1 - p := by linarith only [h.num.hp1]
  have hharris := weighted_harris_lower (edgePairs n) hp0.le hp1
    ((twoLayerLabels n a).image indepEdges)
    (fun B hB => by
      obtain ⟨W, -, rfl⟩ := Finset.mem_image.mp hB; exact indepEdges_subset_edgePairs W)
    (flEta n a ρ c) (fun B _ => flEta_mem h.hρ0 hc B)
  rw [flLap_eq ha10]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hharris (Real.exp_pos _).le)
  rw [Finset.prod_image (fl_indepEdges_injOn ha10), Real.exp_sum, ← Finset.prod_mul_distrib,
    ← fl_sum_sq_eq (by omega : 1 ≤ a) p ρ, Finset.mul_sum, Finset.sum_mul, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun W _ => (Real.exp_pos _).le) fun W hW => ?_
  obtain ⟨hP1, hP2⟩ := fl_label_prob_le h hW
  set P := (1 - p) ^ (indepEdges W).card with hP
  have hP0 : 0 < P := by positivity
  have hβ := flB_nonneg h.hρ0 W
  have hβL : flB ρ W ≤ 2 * L := h.hβ W.card (fl_label_card hW)
  rw [flEta_eq ha10 ρ c hW]
  set s := c * flB ρ W with hs
  have hs0 : 0 ≤ s := mul_nonneg hc hβ
  have hη0 : 0 ≤ 1 - Real.exp (-s) := by
    linarith only [Real.exp_le_one_iff.mpr (by linarith only [hs0] : -s ≤ 0)]
  have hη1 : 1 - Real.exp (-s) ≤ s := by linarith only [Real.add_one_le_exp (-s)]
  have hη1' : 1 - Real.exp (-s) ≤ 1 := by linarith only [Real.exp_pos (-s)]
  have hη3 : 1 - Real.exp (-s) ≤ s - s ^ 2 / 2 + s ^ 3 := by
    have h1 := abs_exp_sub_quad_le (u := -s) (by linarith only [hs0])
    rw [abs_neg, abs_of_nonneg hs0] at h1
    have h2 := (abs_le.mp h1).1
    linarith only [h2]
  set y := (1 - Real.exp (-s)) * P with hy
  have hy0 : 0 ≤ y := mul_nonneg hη0 hP0.le
  have hy2 : y ≤ 1 / 2 := by
    calc y ≤ 1 * P := mul_le_mul_of_nonneg_right hη1' hP0.le
      _ ≤ 1 / 2 := by rw [one_mul]; exact hP2
  have hexp : Real.exp (-y - y ^ 2) ≤ 1 - y := by
    have h1 := le_log_one_sub_quad hy0 hy2
    rw [← Real.exp_log (by linarith only [hy2] : 0 < 1 - y)]
    exact Real.exp_le_exp.mpr h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  have hs3 : s ^ 3 ≤ s ^ 2 * (2 * (c * L)) := by
    have h1 : s ≤ 2 * (c * L) := by
      have := mul_le_mul_of_nonneg_left hβL hc
      linarith only [this]
    calc s ^ 3 = s ^ 2 * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
  have hysq : y ^ 2 ≤ P * (s ^ 2 * (1 / L)) := by
    have h1 : (1 - Real.exp (-s)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hη0 hη1 2
    calc y ^ 2 = P * ((1 - Real.exp (-s)) ^ 2 * P) := by rw [hy]; ring
      _ ≤ P * (s ^ 2 * (1 / L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 hP1 hP0.le (sq_nonneg s)) hP0.le
  have hy1 : y ≤ P * (s - s ^ 2 / 2 + s ^ 2 * (2 * (c * L))) := by
    calc y = P * (1 - Real.exp (-s)) := by rw [hy]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hη3, hs3]) hP0.le
  have hss : c ^ 2 * (P * flB ρ W ^ 2) * (1 / 2 - 2 * (c * L) - 1 / L)
      = P * s - P * (s - s ^ 2 / 2 + s ^ 2 * (2 * (c * L))) - P * (s ^ 2 * (1 / L)) := by
    rw [hs]; ring
  rw [hss]
  linarith only [hy1, hysq]

/-- Upper bound for the Laplace transform (Janson). -/
theorem flLap_le {n a m : ℕ} {p L ε : ℝ} {ρ : ℕ → ℝ} (h : FlData n a m p L ε ρ) {c : ℝ}
    (hc : 0 ≤ c) :
    flLap n a p ρ c
      ≤ Real.exp (c ^ 2 * flQ n a p ρ / 2 + c ^ 2 * ((flQ n a p ρ + 1) / L ^ 20) / 2) := by
  have ha10 := h.num.ha
  have hp0 := h.num.hp0
  have hp1 : p ≤ 1 := by linarith only [h.num.hp1]
  have hxp : 0 < 1 - p := by linarith only [h.num.hp1]
  have hinj := fl_indepEdges_injOn (n := n) ha10
  have hjan := weighted_janson_upper (edgePairs n) hp0.le hp1
    ((twoLayerLabels n a).image indepEdges)
    (fun B hB => by
      obtain ⟨W, -, rfl⟩ := Finset.mem_image.mp hB; exact indepEdges_subset_edgePairs W)
    (flEta n a ρ c) (fun B _ => flEta_mem h.hρ0 hc B)
  have hη1 : ∀ W ∈ twoLayerLabels n a, flEta n a ρ c (indepEdges W) ≤ c * flB ρ W := by
    intro W hW
    rw [flEta_eq ha10 ρ c hW]
    linarith only [Real.add_one_le_exp (-(c * flB ρ W))]
  have hΔ : weightedJansonDelta ((twoLayerLabels n a).image indepEdges) (flEta n a ρ c) p
      ≤ c ^ 2 * ((flQ n a p ρ + 1) / L ^ 20) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fl_delta_le h) (sq_nonneg c))
    unfold weightedJansonDelta
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_le_sum fun W hW => ?_
    have hset : ((twoLayerLabels n a).image indepEdges).filter
          (fun B => B ≠ indepEdges W ∧ ¬ Disjoint (indepEdges W) B)
        = ((twoLayerLabels n a).filter
          (fun U => U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U))).image indepEdges := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨U, hU, rfl⟩, h1, h2⟩
        exact ⟨U, ⟨hU, fun h3 => h1 (by rw [h3]), h2⟩, rfl⟩
      · rintro ⟨U, ⟨hU, h1, h2⟩, rfl⟩
        exact ⟨⟨U, hU, rfl⟩, fun h3 => h1 (hinj (Finset.mem_coe.mpr hU) (Finset.mem_coe.mpr hW) h3), h2⟩
    rw [hset, Finset.sum_image (hinj.mono (by exact_mod_cast Finset.filter_subset _ _)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun U hU => ?_
    have hU' := (Finset.mem_filter.mp hU).1
    have h1 := mul_le_mul (hη1 W hW) (hη1 U hU') (flEta_mem h.hρ0 hc _).1
      (mul_nonneg hc (flB_nonneg h.hρ0 W))
    have h2 := mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ (1 - p) ^ (indepEdges W ∪ indepEdges U).card)
    refine h2.trans (le_of_eq (by ring))
  rw [flLap_eq ha10]
  refine (mul_le_mul_of_nonneg_left hjan (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, Finset.sum_image hinj]
  have hmain : ∑ W ∈ twoLayerLabels n a, (1 - p) ^ (indepEdges W).card * (c * flB ρ W)
      ≤ (∑ W ∈ twoLayerLabels n a, flEta n a ρ c (indepEdges W) * (1 - p) ^ (indepEdges W).card)
        + c ^ 2 * flQ n a p ρ / 2 := by
    rw [← fl_sum_sq_eq (by omega : 1 ≤ a) p ρ, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun W hW => ?_
    have hP0 : 0 ≤ (1 - p) ^ (indepEdges W).card := by positivity
    rw [flEta_eq ha10 ρ c hW]
    have h1 := exp_neg_le_one_sub_add_sq_div_two (mul_nonneg hc (flB_nonneg h.hρ0 W))
    have h2 := mul_le_mul_of_nonneg_left h1 hP0
    linarith only [h2]
  linarith only [hmain, hΔ]

/-! ### Part 9: Transfer to `G(n, p)` and the variance bound -/

/-- `log ℜ_k` as a function of the edge set. -/
theorem fl_logR_eq (n k : ℕ) (p : ℝ) {T : Finset (Sym2 (Fin n))} (hT : T ⊆ edgePairs n) :
    v3LogR n k p (graphOfFinset T)
      = flG n (v3ACut n p) (v3TwoLayerMCap n p) (matchingWeight n k (v3ACut n p) (v3q p))
          (flRho n k p) T + flLin n (v3ACut n p) (flRho n k p) T := by
  have h1 : twoLayerLabelsOf (v3ACut n p) (graphOfFinset T) = flFam n (v3ACut n p) T := by
    unfold twoLayerLabelsOf flFam
    refine Finset.filter_congr fun W _ => ?_
    rw [isIndepSet_iff_disjoint_edgeFinset, edgeFinset_graphOfFinset hT]
  unfold v3LogR v3Rk flG
  rw [h1]
  have h2 : v3RkFamily n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) (flFam n (v3ACut n p) T)
      = flZ (v3TwoLayerMCap n p) (matchingWeight n k (v3ACut n p) (v3q p))
          (flFam n (v3ACut n p) T) := rfl
  rw [h2]
  ring

/-- `E[log ℜ_k]` splits into the two means. -/
theorem fl_meanLogR_eq (n k : ℕ) (p : ℝ) :
    v3MeanLogR n k p
      = powersetExp (edgePairs n) p (flG n (v3ACut n p) (v3TwoLayerMCap n p)
          (matchingWeight n k (v3ACut n p) (v3q p)) (flRho n k p))
        + powersetExp (edgePairs n) p (flLin n (v3ACut n p) (flRho n k p)) := by
  unfold v3MeanLogR
  rw [gnpExp_eq_powersetExp, ← fl_exp_add]
  exact fl_exp_congr _ p fun T hT => fl_logR_eq n k p hT



/-- **Tightness (`eq:v3-tl-tight`).** -/
theorem v3_twoLayer_logR_variance_le {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) :
    gnpExp n p (fun G => (v3LogR n k p G - v3MeanLogR n k p) ^ 2)
      ≤ 100 * (v3TwoLayerA n p) ^ 2 + 1 := by
  have hD := fl_data hR
  have hG := flG_variance_le hD (fl_ins hR)
  have hLv := flLin_variance_le hD
  obtain ⟨hL7, hL1, -⟩ := hD.basic
  have hL0 : 0 < v3L n := by linarith only [hL1]
  have hp1 : p ≤ 1 := by linarith only [hR.hp1]
  have hQ0 := flQ_nonneg hD
  have hQ : flQ n (v3ACut n p) p (flRho n k p) ≤ 2 * (v3TwoLayerA n p) ^ 2 := by
    refine (flQ_compare hR).2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have h0 : |2 * flTheta n p| = 2 * flTheta n p :=
      abs_of_nonneg (by linarith only [flTheta_nonneg hR])
    have h1 := Real.abs_exp_sub_one_le (x := 2 * flTheta n p) (by
      rw [h0]; linarith only [flTheta_le hR])
    rw [h0] at h1
    linarith only [(abs_le.mp h1).2, flTheta_le hR]
  rw [gnpExp_eq_powersetExp, fl_meanLogR_eq]
  set g := flG n (v3ACut n p) (v3TwoLayerMCap n p) (matchingWeight n k (v3ACut n p) (v3q p))
    (flRho n k p)
  set l := flLin n (v3ACut n p) (flRho n k p)
  set Q := flQ n (v3ACut n p) p (flRho n k p)
  have h2 : powersetExp (edgePairs n) p (fun T => (v3LogR n k p (graphOfFinset T)
        - (powersetExp (edgePairs n) p g + powersetExp (edgePairs n) p l)) ^ 2)
      ≤ powersetExp (edgePairs n) p (fun T => 2 * (g T - powersetExp (edgePairs n) p g) ^ 2
        + 2 * (l T - powersetExp (edgePairs n) p l) ^ 2) := by
    refine fl_exp_mono _ hR.hp0.le hp1 fun T hT => ?_
    rw [fl_logR_eq n k p hT]
    have h3 := sq_nonneg ((g T - powersetExp (edgePairs n) p g)
      - (l T - powersetExp (edgePairs n) p l))
    linarith only [h3]
  refine h2.trans ?_
  rw [fl_exp_add, fl_exp_const_mul, fl_exp_const_mul]
  have h4 : ∀ i : ℕ, 1 ≤ i → (Q + 1) / (v3L n) ^ i ≤ (Q + 1) / 10 := by
    intro i hi
    refine div_le_div_of_nonneg_left (by linarith only [hQ0]) (by norm_num) ?_
    exact (le_trans (by norm_num) hL7).trans (le_self_pow₀ hL1 (by omega))
  have h5 := h4 10 (by norm_num)
  have h6 := h4 20 (by norm_num)
  linarith only [hG, hLv, h5, h6, hQ, hQ0]

/-! ### Part 10: The Gaussian limit -/

/-- All deterministic limits used in the Gaussian limit theorem. -/
theorem fl_limits (N : ℕ → ℕ) (K : ℕ → ℕ) (P : ℕ → ℝ)
    (hR : ∀ j, V3Reg (N j) (K j) (P j))
    (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun j => v3H (P j) / Real.log (v3L (N j))) atTop atTop)
    (hA : Tendsto (fun j => v3TwoLayerA (N j) (P j) / v3L (N j)) atTop atTop) :
    (∀ᶠ j in atTop, 0 < v3TwoLayerA (N j) (P j)) ∧
    Tendsto (fun j => 1 / v3L (N j)) atTop (𝓝 0) ∧
    Tendsto (fun j => v3L (N j) / v3TwoLayerA (N j) (P j)) atTop (𝓝 0) ∧
    Tendsto (fun j => 1 / v3TwoLayerA (N j) (P j) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun j => flQ (N j) (v3ACut (N j) (P j)) (P j) (flRho (N j) (K j) (P j))
      / v3TwoLayerA (N j) (P j) ^ 2) atTop (𝓝 1) := by
  have hL1 : ∀ j, 1 ≤ v3L (N j) := fun j => le_trans (by norm_num) (hR j).hL
  have hL : Tendsto (fun j => v3L (N j)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hApos : ∀ᶠ j in atTop, 0 < v3TwoLayerA (N j) (P j) := by
    filter_upwards [hA.eventually_gt_atTop 0] with j hj
    exact (div_pos_iff_of_pos_right (by linarith only [hL1 j])).mp hj
  have hAinf : Tendsto (fun j => v3TwoLayerA (N j) (P j)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hA
    filter_upwards [hApos] with j hj
    exact div_le_self hj.le (hL1 j)
  have hHinf : Tendsto (fun j => v3H (P j)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) hH
    have h1 := (fl_basic (hR j)).1
    exact div_le_self (v3H_pos (hR j).hp0 (by linarith only [(hR j).hp1])).le h1
  have hθ : Tendsto (fun j => flTheta (N j) (P j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => 1 / Real.sqrt (v3H (P j))) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hHinf)
    have h2 : Tendsto (fun j => (v3L (N j)) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hL
    have h3 := (h1.add h2).const_mul ((10 : ℝ) ^ 11)
    rw [add_zero, mul_zero] at h3
    exact h3
  refine ⟨hApos, ?_, ?_, ?_, ?_⟩
  · simp only [one_div]; exact tendsto_inv_atTop_zero.comp hL
  · have h1 := tendsto_inv_atTop_zero.comp hA
    refine h1.congr fun j => ?_
    simp only [Function.comp_apply, inv_div]
  · simp only [one_div]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hAinf)
  · have h1 : Tendsto (fun j => Real.exp (-(2 * flTheta (N j) (P j)))) atTop (𝓝 1) := by
      have h2 := (Real.continuous_exp.tendsto _).comp ((hθ.const_mul 2).neg)
      rw [mul_zero, neg_zero, Real.exp_zero] at h2
      exact h2
    have h3 : Tendsto (fun j => Real.exp (2 * flTheta (N j) (P j))) atTop (𝓝 1) := by
      have h2 := (Real.continuous_exp.tendsto _).comp (hθ.const_mul 2)
      rw [mul_zero, Real.exp_zero] at h2
      exact h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h3 ?_ ?_
    · filter_upwards [hApos] with j hj
      rw [le_div_iff₀ (by positivity)]
      exact (flQ_compare (hR j)).1
    · filter_upwards [hApos] with j hj
      rw [div_le_iff₀ (by positivity)]
      exact (flQ_compare (hR j)).2

/-- Convergence of the Laplace transform of the normalized linear statistic. -/
theorem fl_laplace_limit (N : ℕ → ℕ) (K : ℕ → ℕ) (P : ℕ → ℝ)
    (hR : ∀ j, V3Reg (N j) (K j) (P j))
    (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun j => v3H (P j) / Real.log (v3L (N j))) atTop atTop)
    (hA : Tendsto (fun j => v3TwoLayerA (N j) (P j) / v3L (N j)) atTop atTop) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun j => flLap (N j) (v3ACut (N j) (P j)) (P j) (flRho (N j) (K j) (P j))
      (t / v3TwoLayerA (N j) (P j))) atTop (𝓝 (Real.exp (t ^ 2 / 2))) := by
  obtain ⟨hApos, hLinv, hLA, hA2, hQA⟩ := fl_limits N K P hR hN hH hA
  have hlo : Tendsto (fun j => Real.exp (t ^ 2
      * (flQ (N j) (v3ACut (N j) (P j)) (P j) (flRho (N j) (K j) (P j))
        / v3TwoLayerA (N j) (P j) ^ 2)
      * (1 / 2 - 2 * (t * (v3L (N j) / v3TwoLayerA (N j) (P j))) - 1 / v3L (N j)))) atTop
      (𝓝 (Real.exp (t ^ 2 / 2))) := by
    refine (Real.continuous_exp.tendsto _).comp ?_
    have h1 := (hQA.const_mul (t ^ 2)).mul
      (((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub ((hLA.const_mul t).const_mul 2)).sub hLinv)
    refine h1.trans (le_of_eq ?_)
    congr 1; ring
  have hhi : Tendsto (fun j => Real.exp (t ^ 2
      * (flQ (N j) (v3ACut (N j) (P j)) (P j) (flRho (N j) (K j) (P j))
        / v3TwoLayerA (N j) (P j) ^ 2) / 2
      + t ^ 2 * ((flQ (N j) (v3ACut (N j) (P j)) (P j) (flRho (N j) (K j) (P j))
        / v3TwoLayerA (N j) (P j) ^ 2 + 1 / v3TwoLayerA (N j) (P j) ^ 2)
          * (1 / v3L (N j)) ^ 20) / 2)) atTop (𝓝 (Real.exp (t ^ 2 / 2))) := by
    refine (Real.continuous_exp.tendsto _).comp ?_
    have h1 := ((hQA.const_mul (t ^ 2)).div_const 2).add
      ((((hQA.add hA2).mul (hLinv.pow 20)).const_mul (t ^ 2)).div_const 2)
    refine h1.trans (le_of_eq ?_)
    congr 1; norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hApos] with j hj
    refine le_trans (le_of_eq ?_) (flLap_ge (fl_data (hR j)) (div_pos ht hj).le)
    congr 1; ring
  · filter_upwards [hApos] with j hj
    refine (flLap_le (fl_data (hR j)) (div_pos ht hj).le).trans (le_of_eq ?_)
    congr 1; ring

/-- Gaussian limit of the normalized linear statistic. -/
theorem fl_lin_clt (N : ℕ → ℕ) (K : ℕ → ℕ) (P : ℕ → ℝ)
    (hR : ∀ j, V3Reg (N j) (K j) (P j))
    (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun j => v3H (P j) / Real.log (v3L (N j))) atTop atTop)
    (hA : Tendsto (fun j => v3TwoLayerA (N j) (P j) / v3L (N j)) atTop atTop) (x : ℝ) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
        (flLin (N j) (v3ACut (N j) (P j)) (flRho (N j) (K j) (P j)) G.edgeFinset
          - powersetExp (edgePairs (N j)) (P j)
              (flLin (N j) (v3ACut (N j) (P j)) (flRho (N j) (K j) (P j))))
          / v3TwoLayerA (N j) (P j) ≤ x)) atTop (𝓝 (stdNormalCDF x)) := by
  have h := laplace_tendsto_gaussian_imp_cdf (Ω := fun j => SimpleGraph (Fin (N j)))
    (fun j G => gnpWeight (N j) (P j) G)
    (fun j G => gnpWeight_nonneg (hR j).hp0.le (by linarith only [(hR j).hp1]) G)
    (fun j => sum_gnpWeight (N j) (P j))
    (fun j G => (flLin (N j) (v3ACut (N j) (P j)) (flRho (N j) (K j) (P j)) G.edgeFinset
          - powersetExp (edgePairs (N j)) (P j)
              (flLin (N j) (v3ACut (N j) (P j)) (flRho (N j) (K j) (P j))))
          / v3TwoLayerA (N j) (P j)) (fun t ht => ?_) x
  · have hΦ : stdNormalCDF x
        = (1 / Real.sqrt (2 * Real.pi)) * ∫ y in Set.Iic x, Real.exp (-y ^ 2 / 2) := by
      unfold stdNormalCDF stdNormalPDF
      exact MeasureTheory.integral_const_mul _ _
    rw [hΦ]
    exact h
  · refine (fl_laplace_limit N K P hR hN hH hA ht).congr fun j => ?_
    have h1 := gnpExp_eq_powersetExp (n := N j) (P j) (fun G => Real.exp (-t
      * ((flLin (N j) (v3ACut (N j) (P j)) (flRho (N j) (K j) (P j)) G.edgeFinset
          - powersetExp (edgePairs (N j)) (P j)
              (flLin (N j) (v3ACut (N j) (P j)) (flRho (N j) (K j) (P j))))
          / v3TwoLayerA (N j) (P j))))
    unfold gnpExp at h1
    rw [h1]
    unfold flLap
    refine fl_exp_congr _ _ fun T hT => ?_
    rw [edgeFinset_graphOfFinset hT]
    congr 1; ring

/-- Chebyshev bound for the normalized linearization error. -/
theorem fl_error_prob {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) (hA : 0 < v3TwoLayerA n p) {η : ℝ}
    (hη : 0 < η) :
    gnpProb n p (fun G => η ^ 2 ≤ ((flG n (v3ACut n p) (v3TwoLayerMCap n p)
        (matchingWeight n k (v3ACut n p) (v3q p)) (flRho n k p) G.edgeFinset
        - powersetExp (edgePairs n) p (flG n (v3ACut n p) (v3TwoLayerMCap n p)
          (matchingWeight n k (v3ACut n p) (v3q p)) (flRho n k p))) / v3TwoLayerA n p) ^ 2)
      ≤ (flQ n (v3ACut n p) p (flRho n k p) / v3TwoLayerA n p ^ 2 + 1 / v3TwoLayerA n p ^ 2)
          * (1 / v3L n) ^ 10 / η ^ 2 := by
  refine (gnpExp_markov hR.hp0.le (by linarith only [hR.hp1]) (by positivity : 0 < η ^ 2) _
    (fun G => sq_nonneg _)).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [gnpExp_eq_powersetExp]
  have h1 := flG_variance_le (fl_data hR) (fl_ins hR)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / v3TwoLayerA n p ^ 2)
  rw [← fl_exp_const_mul] at h2
  refine (le_of_eq (fl_exp_congr _ p fun T hT => ?_)).trans (h2.trans (le_of_eq (by ring)))
  rw [edgeFinset_graphOfFinset hT]
  ring

/-- **Normal limit of the normalizer (Corollary 12.7).** -/
theorem v3_twoLayer_logR_clt (N : ℕ → ℕ) (K : ℕ → ℕ) (P : ℕ → ℝ)
    (hR : ∀ j, V3Reg (N j) (K j) (P j))
    (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun j => v3H (P j) / Real.log (v3L (N j))) atTop atTop)
    (hA : Tendsto (fun j => v3TwoLayerA (N j) (P j) / v3L (N j)) atTop atTop) (x : ℝ) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
        v3LogR (N j) (K j) (P j) G - v3MeanLogR (N j) (K j) (P j) ≤ x * v3TwoLayerA (N j) (P j)))
      atTop (𝓝 (stdNormalCDF x)) := by
  obtain ⟨hApos, hLinv, -, hA2, hQA⟩ := fl_limits N K P hR hN hH hA
  have hlin := fl_lin_clt N K P hR hN hH hA
  rw [Metric.tendsto_atTop']
  intro e he
  have hη : 0 < e / 4 := by linarith only [he]
  have herr : Tendsto (fun j => (flQ (N j) (v3ACut (N j) (P j)) (P j) (flRho (N j) (K j) (P j))
      / v3TwoLayerA (N j) (P j) ^ 2 + 1 / v3TwoLayerA (N j) (P j) ^ 2)
        * (1 / v3L (N j)) ^ 10 / (e / 4) ^ 2) atTop (𝓝 0) := by
    have h1 := ((hQA.add hA2).mul (hLinv.pow 10)).div_const ((e / 4) ^ 2)
    refine h1.trans (le_of_eq ?_)
    congr 1; norm_num
  have h1 := (hlin (x + e / 4)).eventually (Metric.ball_mem_nhds _ hη)
  have h2 := (hlin (x - e / 4)).eventually (Metric.ball_mem_nhds _ hη)
  have h3 := herr.eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨J, hJ⟩ := ((hApos.and (h1.and (h2.and h3)))).exists_forall_of_atTop
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨hAj, h1j, h2j, h3j⟩ := hJ j hj.le
  rw [Real.dist_eq, abs_lt] at h1j h2j h3j
  have hp0 := (hR j).hp0.le
  have hp1 : P j ≤ 1 := by linarith only [(hR j).hp1]
  have hcheb := fl_error_prob (hR j) hAj hη
  have hΦ1 := abs_le.mp (stdNormalCDF_sub_le_abs (x + e / 4) x)
  have hΦ2 := abs_le.mp (stdNormalCDF_sub_le_abs (x - e / 4) x)
  have ha1 : |x + e / 4 - x| = e / 4 := by
    rw [show x + e / 4 - x = e / 4 by ring, abs_of_pos hη]
  have ha2 : |x - e / 4 - x| = e / 4 := by
    rw [show x - e / 4 - x = -(e / 4) by ring, abs_neg, abs_of_pos hη]
  rw [ha1] at hΦ1
  rw [ha2] at hΦ2
  have hdec : ∀ G : SimpleGraph (Fin (N j)), v3LogR (N j) (K j) (P j) G
      = flG (N j) (v3ACut (N j) (P j)) (v3TwoLayerMCap (N j) (P j))
          (matchingWeight (N j) (K j) (v3ACut (N j) (P j)) (v3q (P j)))
          (flRho (N j) (K j) (P j)) G.edgeFinset
        + flLin (N j) (v3ACut (N j) (P j)) (flRho (N j) (K j) (P j)) G.edgeFinset := by
    intro G
    have h4 := fl_logR_eq (N j) (K j) (P j) (edgeFinset_subset_edgePairs G)
    rwa [graphOfFinset_edgeFinset] at h4
  have hmean := fl_meanLogR_eq (N j) (K j) (P j)
  have hA0 := hAj
  set A := v3TwoLayerA (N j) (P j)
  set Mg := powersetExp (edgePairs (N j)) (P j) (flG (N j) (v3ACut (N j) (P j))
    (v3TwoLayerMCap (N j) (P j)) (matchingWeight (N j) (K j) (v3ACut (N j) (P j)) (v3q (P j)))
    (flRho (N j) (K j) (P j)))
  set Ml := powersetExp (edgePairs (N j)) (P j)
    (flLin (N j) (v3ACut (N j) (P j)) (flRho (N j) (K j) (P j)))
  let Y : SimpleGraph (Fin (N j)) → ℝ := fun G => (flG (N j) (v3ACut (N j) (P j))
    (v3TwoLayerMCap (N j) (P j)) (matchingWeight (N j) (K j) (v3ACut (N j) (P j)) (v3q (P j)))
    (flRho (N j) (K j) (P j)) G.edgeFinset - Mg) / A
  let X : SimpleGraph (Fin (N j)) → ℝ := fun G =>
    (flLin (N j) (v3ACut (N j) (P j)) (flRho (N j) (K j) (P j)) G.edgeFinset - Ml) / A
  have hev : ∀ G, (v3LogR (N j) (K j) (P j) G - v3MeanLogR (N j) (K j) (P j) ≤ x * A)
      ↔ X G + Y G ≤ x := by
    intro G
    rw [hdec G, hmean, ← div_le_iff₀ hA0]
    dsimp only [X, Y]
    rw [← add_div]
    refine iff_of_eq ?_
    congr 2; ring
  have hsmall : ∀ G, ¬ ((e / 4) ^ 2 ≤ Y G ^ 2) → -(e / 4) < Y G ∧ Y G < e / 4 := by
    intro G hG
    exact abs_lt.mp ((sq_lt_sq₀ (abs_nonneg _) hη.le).mp (by rw [sq_abs]; exact not_le.mp hG))
  have hup : gnpProb (N j) (P j) (fun G =>
        v3LogR (N j) (K j) (P j) G - v3MeanLogR (N j) (K j) (P j) ≤ x * A)
      ≤ gnpProb (N j) (P j) (fun G => X G ≤ x + e / 4)
        + gnpProb (N j) (P j) (fun G => (e / 4) ^ 2 ≤ Y G ^ 2) := by
    refine le_trans (gnpProb_mono hp0 hp1 fun G hG => ?_) (gnpProb_union_le hp0 hp1 _ _)
    by_cases h5 : (e / 4) ^ 2 ≤ Y G ^ 2
    · exact Or.inr h5
    · left
      have h6 := (hev G).mp hG
      linarith only [h6, (hsmall G h5).1]
  have hdn : gnpProb (N j) (P j) (fun G => X G ≤ x - e / 4)
      ≤ gnpProb (N j) (P j) (fun G =>
        v3LogR (N j) (K j) (P j) G - v3MeanLogR (N j) (K j) (P j) ≤ x * A)
        + gnpProb (N j) (P j) (fun G => (e / 4) ^ 2 ≤ Y G ^ 2) := by
    refine le_trans (gnpProb_mono hp0 hp1 fun G hG => ?_) (gnpProb_union_le hp0 hp1 _ _)
    by_cases h5 : (e / 4) ^ 2 ≤ Y G ^ 2
    · exact Or.inr h5
    · left
      refine (hev G).mpr ?_
      linarith only [hG, (hsmall G h5).2]
  have hcheb' : gnpProb (N j) (P j) (fun G => (e / 4) ^ 2 ≤ Y G ^ 2) < e / 4 := by
    refine lt_of_le_of_lt hcheb ?_
    have h6 := h3j.2
    rwa [sub_zero] at h6
  have h1j' : gnpProb (N j) (P j) (fun G => X G ≤ x + e / 4) - stdNormalCDF (x + e / 4) < e / 4 :=
    h1j.2
  have h2j' : -(e / 4) < gnpProb (N j) (P j) (fun G => X G ≤ x - e / 4)
      - stdNormalCDF (x - e / 4) := h2j.1
  have hfin : ∀ {F Xu Xd E Φ Φu Φd : ℝ}, F ≤ Xu + E → Xd ≤ F + E → E < e / 4 → Xu - Φu < e / 4 →
      -(e / 4) < Xd - Φd → Φu - Φ ≤ e / 4 → -(e / 4) ≤ Φd - Φ → |F - Φ| < e := by
    intro F Xu Xd E Φ Φu Φd g1 g2 g3 g4 g5 g6 g7
    rw [abs_lt]
    constructor <;> linarith only [g1, g2, g3, g4, g5, g6, g7]
  rw [Real.dist_eq]
  exact hfin hup hdn hcheb' h1j' h2j' hΦ1.2 hΦ2.1

end ChiGnpE2E
