module

public import ChiGnpE2E.V3CorrFirst
import Mathlib.Tactic

/-!
# Specifications of Overlaps (`V3CorrSpec`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Lemma 15.1 of Paper 13 v4. A *cell* is the intersection of a class of the first coloring with a class
of the second (ordinary), or of a class with a label of the other matching (mixed). The exponential of
the number of common pairs is expanded over *specifications*, which list the large ordinary cells
exactly and mark subsets of all other cells.

* `spec_pointwise`: the expansion for two given colorings.
* `card_tuples`: the number of tuples of disjoint sets with given sizes.
* `spec_sum`: sums over specifications as sums over their sizes.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Cells and specifications -/

/-- Ordinary cells, cells of the first coloring with labels of the second, and conversely. -/
abbrev Cell (l₁ l₂ : ℕ) (μ₁ μ₂ : Type) : Type := (Fin l₁ × Fin l₂) ⊕ ((Fin l₁ × μ₂) ⊕ (μ₁ × Fin l₂))

variable {n l₁ l₂ : ℕ} {μ₁ μ₂ : Type} [Fintype μ₁] [Fintype μ₂]

/-- Coefficient of a cell with a marked set of size `h`. -/
noncomputable def cw (s q' : ℝ) (x : Cell l₁ l₂ μ₁ μ₂) (h : ℕ) : ℝ :=
  if x.isLeft ∧ (85 / 100 : ℝ) * s ≤ (h : ℝ) then Real.exp (q' * (h.choose 2 : ℝ))
  else overlapCoeff (Real.exp q' - 1) h

omit [Fintype μ₁] [Fintype μ₂] in
theorem cw_nonneg {s q' : ℝ} (hq : 0 ≤ q') (x : Cell l₁ l₂ μ₁ μ₂) (h : ℕ) : 0 ≤ cw s q' x h := by
  unfold cw; split_ifs
  · exact (Real.exp_pos _).le
  · exact overlapCoeff_nonneg (by linarith [Real.one_le_exp hq]) h

/-- Total size of the large ordinary cells. -/
noncomputable def lmass (s : ℝ) (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) : ℕ :=
  ∑ x : Fin l₁ × Fin l₂, if (85 / 100 : ℝ) * s ≤ (h (Sum.inl x) : ℝ) then h (Sum.inl x) else 0

/-- Admissible specifications: disjoint sets in the prescribed regions, with bounded mass of large
cells and bounded row sums. -/
structure Adm (W : Finset (Fin n)) (B₁ : μ₂ → Finset (Fin n)) (B₂ : μ₁ → Finset (Fin n)) (s B : ℝ)
    (t₁ : Fin l₁ → ℕ) (T : Cell l₁ l₂ μ₁ μ₂ → Finset (Fin n)) : Prop where
  o : ∀ x, T (Sum.inl x) ⊆ W
  m₁ : ∀ x, T (Sum.inr (Sum.inl x)) ⊆ B₁ x.2
  m₂ : ∀ x, T (Sum.inr (Sum.inr x)) ⊆ B₂ x.1
  dis : ∀ x y, x ≠ y → Disjoint (T x) (T y)
  mass : (lmass s (fun x => (T x).card) : ℝ) ≤ B
  row : ∀ c, ∑ d, (T (Sum.inl (c, d))).card ≤ t₁ c

/-- **Pointwise expansion.** -/
theorem spec_pointwise {W : Finset (Fin n)} {B₁ : μ₂ → Finset (Fin n)} {B₂ : μ₁ → Finset (Fin n)} {s B : ℝ}
    {t₁ : Fin l₁ → ℕ} {q' : ℝ} (hq : 0 ≤ q') {S : Cell l₁ l₂ μ₁ μ₂ → Finset (Fin n)}
    (hS : Adm W B₁ B₂ s B t₁ S) :
    Real.exp (q' * ((∑ x, (S x).card.choose 2 : ℕ) : ℝ))
      ≤ ∑ T ∈ Finset.univ.filter (Adm W B₁ B₂ s B t₁),
          (∏ x, cw s q' x (T x).card) * (if ∀ x, T x ⊆ S x then 1 else 0) := by
  set z := Real.exp q' - 1 with hz
  set 𝓕 : Cell l₁ l₂ μ₁ μ₂ → Finset (Finset (Fin n)) := fun x =>
    if x.isLeft ∧ (85 / 100 : ℝ) * s ≤ ((S x).card : ℝ) then {S x} else (S x).powerset with h𝓕
  have h𝓕sub : ∀ x, ∀ T ∈ 𝓕 x, T ⊆ S x := by
    intro x T hT
    simp only [h𝓕] at hT
    split_ifs at hT
    · rw [Finset.mem_singleton.mp hT]
    · exact Finset.mem_powerset.mp hT
  have hfac : ∀ x, Real.exp (q' * ((S x).card.choose 2 : ℝ)) = ∑ T ∈ 𝓕 x, cw s q' x T.card := by
    intro x
    simp only [h𝓕]
    split_ifs with hx
    · rw [Finset.sum_singleton]; unfold cw; rw [ite_eq_left hx]
    · have h1 : Real.exp (q' * ((S x).card.choose 2 : ℝ)) = (1 + z) ^ ((S x).card.choose 2) := by
        rw [hz, add_sub_cancel, ← Real.exp_natCast_mul, mul_comm]
      rw [h1, one_add_pow_choose_two_eq_sum_powerset]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hT' : (T.card : ℝ) ≤ ((S x).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.mem_powerset.mp hT))
      unfold cw
      rw [ite_eq_right fun h => hx ⟨h.1, h.2.trans hT'⟩]
  have hexp : Real.exp (q' * ((∑ x, (S x).card.choose 2 : ℕ) : ℝ))
      = ∏ x, Real.exp (q' * ((S x).card.choose 2 : ℝ)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]; push_cast; rfl
  rw [hexp, Finset.prod_congr rfl fun x _ => hfac x, Finset.prod_univ_sum]
  have hw : ∀ T : Cell l₁ l₂ μ₁ μ₂ → Finset (Fin n), 0 ≤ ∏ x, cw s q' x (T x).card := fun T =>
    Finset.prod_nonneg fun x _ => cw_nonneg hq x _
  have hsub : ∀ T ∈ Fintype.piFinset 𝓕, (∀ x, T x ⊆ S x) := fun T hT x =>
    h𝓕sub x _ (Fintype.mem_piFinset.mp hT x)
  calc _ = ∑ T ∈ Fintype.piFinset 𝓕, (∏ x, cw s q' x (T x).card) * (if ∀ x, T x ⊆ S x then 1 else 0) :=
        Finset.sum_congr rfl fun T hT => by rw [ite_eq_left (hsub T hT), mul_one]
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ =>
          mul_nonneg (hw T) (by split_ifs <;> norm_num)
        have h1 := hsub T hT
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => (h1 _).trans (hS.o x),
          fun x => (h1 _).trans (hS.m₁ x), fun x => (h1 _).trans (hS.m₂ x),
          fun x y hxy => Finset.disjoint_of_subset_left (h1 x) (Finset.disjoint_of_subset_right (h1 y)
            (hS.dis x y hxy)), le_trans (Nat.cast_le.mpr ?_) hS.mass,
          fun c => (Finset.sum_le_sum fun d _ => Finset.card_le_card (h1 _)).trans (hS.row c)⟩
        refine Finset.sum_le_sum fun x _ => ?_
        have h2 : (T (Sum.inl x)).card ≤ (S (Sum.inl x)).card := Finset.card_le_card (h1 _)
        by_cases h3 : (85 / 100 : ℝ) * s ≤ ((T (Sum.inl x)).card : ℝ)
        · rw [ite_eq_left h3, ite_eq_left (h3.trans (Nat.cast_le.mpr h2))]; exact h2
        · rw [ite_eq_right h3]; exact Nat.zero_le _

/-! ### Part 2: Counting tuples of disjoint sets -/

/-- Tuples of disjoint subsets of `W` with sizes `h`. -/
theorem card_tuples {ι : Type*} [Fintype ι] (W : Finset (Fin n)) (h : ι → ℕ) :
    (Finset.univ.filter fun T : ι → Finset (Fin n) => (∀ x, T x ⊆ W) ∧ (∀ x y, x ≠ y → Disjoint (T x) (T y))
      ∧ ∀ x, (T x).card = h x).card * ∏ x, (h x).factorial ≤ W.card.descFactorial (∑ x, h x) := by
  have key : ∀ s : Finset ι, (Finset.univ.filter fun T : ι → Finset (Fin n) => (∀ x, T x ⊆ W) ∧
      (∀ x y, x ≠ y → Disjoint (T x) (T y)) ∧ (∀ x ∈ s, (T x).card = h x) ∧ ∀ x ∉ s, T x = ∅).card
        * ∏ x ∈ s, (h x).factorial ≤ W.card.descFactorial (∑ x ∈ s, h x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, mul_one, Finset.sum_empty, Nat.descFactorial_zero]
      refine Finset.card_le_one.mpr fun T hT T' hT' => funext fun x => ?_
      rw [(Finset.mem_filter.mp hT).2.2.2.2 x (Finset.notMem_empty x),
        (Finset.mem_filter.mp hT').2.2.2.2 x (Finset.notMem_empty x)]
    | insert a s ha ih =>
      set F' := Finset.univ.filter fun T : ι → Finset (Fin n) => (∀ x, T x ⊆ W) ∧
        (∀ x y, x ≠ y → Disjoint (T x) (T y)) ∧ (∀ x ∈ s, (T x).card = h x) ∧ ∀ x ∉ s, T x = ∅ with hF'
      set F := Finset.univ.filter fun T : ι → Finset (Fin n) => (∀ x, T x ⊆ W) ∧
        (∀ x y, x ≠ y → Disjoint (T x) (T y)) ∧ (∀ x ∈ insert a s, (T x).card = h x) ∧
          ∀ x ∉ insert a s, T x = ∅ with hF
      have hmaps : ∀ T ∈ F, Function.update T a ∅ ∈ F' := by
        intro T hT
        obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hT
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_, fun x y hxy => ?_, fun x hx => ?_, fun x hx => ?_⟩
        · by_cases hxa : x = a
          · subst hxa; simp
          · rw [Function.update_of_ne hxa]; exact h1 x
        · by_cases hxa : x = a
          · subst hxa; simp
          · by_cases hya : y = a
            · subst hya; simp
            · rw [Function.update_of_ne hxa, Function.update_of_ne hya]; exact h2 x y hxy
        · have hxa : x ≠ a := fun h => ha (h ▸ hx)
          rw [Function.update_of_ne hxa]; exact h3 x (Finset.mem_insert_of_mem hx)
        · by_cases hxa : x = a
          · subst hxa; simp
          · rw [Function.update_of_ne hxa]
            exact h4 x fun h => (Finset.mem_insert.mp h).elim hxa hx
      have hfib : ∀ T' ∈ F', (F.filter fun T => Function.update T a ∅ = T').card
          ≤ (W.card - ∑ x ∈ s, h x).choose (h a) := by
        intro T' hT'
        obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hT'
        have hU : (W \ s.biUnion T').card = W.card - ∑ x ∈ s, h x := by
          rw [Finset.card_sdiff_of_subset (Finset.biUnion_subset.mpr fun x _ => h1 x),
            Finset.card_biUnion fun x _ y _ hxy => h2 x y hxy, Finset.sum_congr rfl h3]
        rw [← hU, ← Finset.card_powersetCard]
        refine Finset.card_le_card_of_injOn (fun T => T a) ?_ ?_
        · intro T hT
          obtain ⟨hTF, hTT⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hT)
          obtain ⟨-, g1, g2, g3, g4⟩ := Finset.mem_filter.mp hTF
          refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨fun u hu => ?_, g3 a (Finset.mem_insert_self _ _)⟩)
          refine Finset.mem_sdiff.mpr ⟨g1 a hu, fun hu2 => ?_⟩
          obtain ⟨x, hx, hux⟩ := Finset.mem_biUnion.mp hu2
          have hxa : x ≠ a := fun h => ha (h ▸ hx)
          rw [← hTT, Function.update_of_ne hxa] at hux
          exact Finset.disjoint_left.mp (g2 a x hxa.symm) hu hux
        · intro T hT T₂ hT₂ heq
          have e1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).2
          have e2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hT₂)).2
          funext x
          by_cases hxa : x = a
          · subst hxa; exact heq
          · have := congrFun (e1.trans e2.symm) x
            rwa [Function.update_of_ne hxa, Function.update_of_ne hxa] at this
      have hc : F.card ≤ F'.card * (W.card - ∑ x ∈ s, h x).choose (h a) := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ hfib
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have h5 := Nat.descFactorial_mul_descFactorial (n := W.card) (k := ∑ x ∈ s, h x)
        (m := h a + ∑ x ∈ s, h x) (Nat.le_add_left _ _)
      rw [Nat.add_sub_cancel] at h5
      rw [← h5, Nat.descFactorial_eq_factorial_mul_choose (W.card - ∑ x ∈ s, h x)]
      calc F.card * ((h a).factorial * ∏ x ∈ s, (h x).factorial)
          ≤ (F'.card * (W.card - ∑ x ∈ s, h x).choose (h a)) * ((h a).factorial * ∏ x ∈ s, (h x).factorial) :=
            Nat.mul_le_mul_right _ hc
        _ = ((h a).factorial * (W.card - ∑ x ∈ s, h x).choose (h a)) * (F'.card * ∏ x ∈ s, (h x).factorial) := by
            ring
        _ ≤ _ := Nat.mul_le_mul_left _ ih
  have := key Finset.univ
  simpa using this

/-- Sizes of an ordinary, first mixed and second mixed part. -/
noncomputable def oS (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) : ℕ := ∑ x : Fin l₁ × Fin l₂, h (Sum.inl x)
/-- Total marked size in cells of the first coloring with labels of the second. -/
noncomputable def mS₁ (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) : ℕ := ∑ x : Fin l₁ × μ₂, h (Sum.inr (Sum.inl x))
/-- Total marked size in cells of labels of the first matching with the second coloring. -/
noncomputable def mS₂ (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) : ℕ := ∑ x : μ₁ × Fin l₂, h (Sum.inr (Sum.inr x))

theorem sum_cell (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) : ∑ x, h x = oS h + (mS₁ h + mS₂ h) := by
  unfold oS mS₁ mS₂; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]

theorem prod_cell {R : Type*} [CommMonoid R] (g : Cell l₁ l₂ μ₁ μ₂ → R) : ∏ x, g x
    = (∏ x : Fin l₁ × Fin l₂, g (Sum.inl x)) * ((∏ x : Fin l₁ × μ₂, g (Sum.inr (Sum.inl x)))
      * ∏ x : μ₁ × Fin l₂, g (Sum.inr (Sum.inr x))) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]

/-- Size profiles of admissible specifications; `J₁`, `J₂` bound the mixed masses. -/
structure Prof (w J₁ J₂ n : ℕ) (s B : ℝ) (t₁ : Fin l₁ → ℕ) (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) : Prop where
  le : ∀ x, h x ≤ n
  o : oS h ≤ w
  m₁ : mS₁ h ≤ J₁
  m₂ : mS₂ h ≤ J₂
  mass : (lmass s h : ℝ) ≤ B
  row : ∀ c, ∑ d, h (Sum.inl (c, d)) ≤ t₁ c

/-- All profiles. -/
noncomputable def profs (w J₁ J₂ n : ℕ) (s B : ℝ) (t₁ : Fin l₁ → ℕ) : Finset (Cell l₁ l₂ μ₁ μ₂ → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (n + 1)).filter (Prof w J₁ J₂ n s B t₁)

theorem sum_card_le {ι : Type*} [Fintype ι] {T : ι → Finset (Fin n)} {W : Finset (Fin n)} (h1 : ∀ x, T x ⊆ W)
    (h2 : ∀ x y, x ≠ y → Disjoint (T x) (T y)) : ∑ x, (T x).card ≤ W.card := by
  rw [← Finset.card_biUnion fun x _ y _ hxy => h2 x y hxy]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun x _ => h1 x)

/-- **Sums over specifications** as sums over size profiles. -/
theorem spec_sum {W : Finset (Fin n)} {B₁ : μ₂ → Finset (Fin n)} {B₂ : μ₁ → Finset (Fin n)} {s B : ℝ}
    {t₁ : Fin l₁ → ℕ} {J₁ J₂ : ℕ} (hJ₁ : (Finset.univ.biUnion B₁).card ≤ J₁)
    (hJ₂ : (Finset.univ.biUnion B₂).card ≤ J₂) {Φ : (Cell l₁ l₂ μ₁ μ₂ → ℕ) → ℝ} (hΦ : ∀ h, 0 ≤ Φ h) :
    ∑ T ∈ Finset.univ.filter (Adm W B₁ B₂ s B t₁), Φ (fun x => (T x).card)
      ≤ ∑ h ∈ profs W.card J₁ J₂ n s B t₁, Φ h *
          (((W.card.descFactorial (oS h) : ℝ) / ∏ x : Fin l₁ × Fin l₂, ((h (Sum.inl x)).factorial : ℝ))
            * ((∏ x : Fin l₁ × μ₂, ((B₁ x.2).card.choose (h (Sum.inr (Sum.inl x))) : ℝ))
              * ∏ x : μ₁ × Fin l₂, ((B₂ x.1).card.choose (h (Sum.inr (Sum.inr x))) : ℝ))) := by
  have hmaps : ∀ T ∈ Finset.univ.filter (Adm W B₁ B₂ s B t₁),
      (fun x => (T x).card) ∈ profs (μ₁ := μ₁) (μ₂ := μ₂) (l₂ := l₂) W.card J₁ J₂ n s B t₁ := by
    intro T hT
    have A := (Finset.mem_filter.mp hT).2
    have hn : ∀ x, (T x).card ≤ n := fun x => (Finset.card_le_univ _).trans (by simp)
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x => Finset.mem_range.mpr (Nat.lt_succ_of_le (hn x)),
      hn, ?_, ?_, ?_, A.mass, A.row⟩
    · exact sum_card_le (fun x => A.o x) fun x y hxy => A.dis _ _ fun h => hxy (Sum.inl_injective h)
    · refine (sum_card_le (W := Finset.univ.biUnion B₁) (fun x => (A.m₁ x).trans ?_) fun x y hxy =>
        A.dis _ _ fun h => hxy (Sum.inl_injective (Sum.inr_injective h))).trans hJ₁
      exact Finset.subset_biUnion_of_mem B₁ (Finset.mem_univ _)
    · refine (sum_card_le (W := Finset.univ.biUnion B₂) (fun x => (A.m₂ x).trans ?_) fun x y hxy =>
        A.dis _ _ fun h => hxy (Sum.inr_injective (Sum.inr_injective h))).trans hJ₂
      exact Finset.subset_biUnion_of_mem B₂ (Finset.mem_univ _)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2], Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hΦ h)
  -- the fibre injects into the product of its three parts
  set F := (Finset.univ.filter (Adm W B₁ B₂ s B t₁)).filter fun T => (fun x => (T x).card) = h with hF
  set FO := Finset.univ.filter fun T : Fin l₁ × Fin l₂ → Finset (Fin n) => (∀ x, T x ⊆ W) ∧
    (∀ x y, x ≠ y → Disjoint (T x) (T y)) ∧ ∀ x, (T x).card = h (Sum.inl x) with hFO
  set F1 := Fintype.piFinset fun x : Fin l₁ × μ₂ => (B₁ x.2).powersetCard (h (Sum.inr (Sum.inl x))) with hF1
  set F2 := Fintype.piFinset fun x : μ₁ × Fin l₂ => (B₂ x.1).powersetCard (h (Sum.inr (Sum.inr x))) with hF2
  have hcard : F.card ≤ (FO ×ˢ (F1 ×ˢ F2)).card := by
    refine Finset.card_le_card_of_injOn (fun T => (fun x => T (Sum.inl x),
      (fun x => T (Sum.inr (Sum.inl x)), fun x => T (Sum.inr (Sum.inr x))))) ?_ ?_
    · intro T hT
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hT)
      have A := (Finset.mem_filter.mp h1).2
      have hc : ∀ x, (T x).card = h x := fun x => congrFun h2 x
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.o,
        fun x y hxy => A.dis _ _ fun h => hxy (Sum.inl_injective h), fun x => hc _⟩,
        Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun x => Finset.mem_powersetCard.mpr ⟨A.m₁ x, hc _⟩,
          Fintype.mem_piFinset.mpr fun x => Finset.mem_powersetCard.mpr ⟨A.m₂ x, hc _⟩⟩⟩)
    · intro T _ T' _ heq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
      obtain ⟨h2, h3⟩ := Prod.ext_iff.mp h2
      funext x
      rcases x with x | x | x
      · exact congrFun h1 x
      · exact congrFun h2 x
      · exact congrFun h3 x
  rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset] at hcard
  simp only [Finset.card_powersetCard] at hcard
  have hO : FO.card * ∏ x : Fin l₁ × Fin l₂, (h (Sum.inl x)).factorial ≤ W.card.descFactorial (oS h) := by
    convert card_tuples W (fun x : Fin l₁ × Fin l₂ => h (Sum.inl x))
    rfl
  have hfac : (0 : ℝ) < ∏ x : Fin l₁ × Fin l₂, ((h (Sum.inl x)).factorial : ℝ) :=
    Finset.prod_pos fun x _ => by exact_mod_cast (h (Sum.inl x)).factorial_pos
  have hO' : (FO.card : ℝ) ≤ (W.card.descFactorial (oS h) : ℝ)
      / ∏ x : Fin l₁ × Fin l₂, ((h (Sum.inl x)).factorial : ℝ) := by
    rw [le_div_iff₀ hfac]; exact_mod_cast hO
  calc (F.card : ℝ) ≤ (FO.card : ℝ) * ((∏ x : Fin l₁ × μ₂, ((B₁ x.2).card.choose (h (Sum.inr (Sum.inl x))) : ℝ))
              * ∏ x : μ₁ × Fin l₂, ((B₂ x.1).card.choose (h (Sum.inr (Sum.inr x))) : ℝ)) := by exact_mod_cast hcard
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right hO' (mul_nonneg ?_ ?_) <;>
          exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

end ChiGnpE2E.Corr
