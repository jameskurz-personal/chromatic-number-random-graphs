module

public import ChiGnpE2E.V3TwoLayerSetup
public import ChiGnpE2E.V3TwoLayerSecondMoment
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-!
# Two-Layer Second Moment: Pairs That Are Not Nearly Equal (`V3TwoLayerPairs`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves Lemma 12.4 of Paper 13 v3 (`v3_twoLayer_nonNear_pairs_le`). The second coloring is averaged
over the permutations of its residual vertex set. Large ordinary cells are listed exactly, all other
cells are expanded by `one_add_pow_choose_two_eq_sum_powerset`, and the resulting sums over size
specifications factor into mixed cells, small ordinary cells and lists of large cells.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Averaging over permutations of the residual vertex set -/

/-- The number of permutations `π` of `V` with `T x ⊆ π (f (y x))` for all `x`. -/
lemma pairs_spec_count_le {n l : ℕ} {κ : Type} [Fintype κ] {V : Finset (Fin n)}
    {f : Fin l → Finset (Fin n)} (hfV : ∀ c, f c ⊆ V) (y : κ → Fin l) (T : κ → Finset (Fin n))
    (hT : ∀ x x', x ≠ x' → Disjoint (T x) (T x')) :
    ((((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π => ∀ u ∉ V, π u = u).filter
        fun π => ∀ x, T x ⊆ permActHist π f (y x)).card
      ≤ (∏ x, (f (y x)).card.descFactorial (T x).card) * (V.card - ∑ x, (T x).card).factorial) ∧
    ((((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π => ∀ u ∉ V, π u = u).filter
        fun π => ∀ x, T x ⊆ permActHist π f (y x)).Nonempty → ∑ x, (T x).card ≤ V.card) := by
  set S := ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π => ∀ u ∉ V, π u = u).filter
        fun π => ∀ x, T x ⊆ permActHist π f (y x) with hS
  set A : Finset (Fin n) := Finset.univ.biUnion T with hA
  have hAcard : A.card = ∑ x, (T x).card :=
    Finset.card_biUnion fun x _ x' _ h => hT x x' h
  have hfix : ∀ π ∈ S, ∀ u, π u ∈ V ↔ u ∈ V := by
    intro π hπ u
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
    constructor
    · intro hu
      by_contra hn
      rw [h u hn] at hu
      exact hn hu
    · intro hu
      by_contra hn
      have := π.injective (h _ hn)
      rw [this] at hn
      exact hn hu
  have hAV : S.Nonempty → A ⊆ V := by
    rintro ⟨π, hπ⟩ u hu
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp ((Finset.mem_filter.mp hπ).2 x hx)
    exact (hfix π hπ w).mpr (hfV _ hw)
  refine ⟨?_, fun h => hAcard ▸ Finset.card_le_card (hAV h)⟩
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  have hAV' := hAV hne
  -- the set of admissible restrictions
  set I : Finset (↥A ↪ ↥V) := Finset.univ.filter fun φ =>
    ∀ x, ∀ u, ∀ hu : u ∈ T x, (φ ⟨u, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hu⟩⟩).1 ∈ f (y x)
    with hI
  have hIcard : I.card ≤ ∏ x, (f (y x)).card.descFactorial (T x).card := by
    have h1 : ∏ x, (f (y x)).card.descFactorial (T x).card
        = Fintype.card (∀ x, ↥(T x) ↪ ↥(f (y x))) := by
      rw [Fintype.card_pi]
      exact Finset.prod_congr rfl fun x _ => by
        rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]
    rw [h1, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun φ x => ⟨fun u => ⟨(φ.1 ⟨u.1, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, u.2⟩⟩).1,
        (Finset.mem_filter.mp φ.2).2 x u.1 u.2⟩, fun u u' h => ?_⟩) ?_
    · have h' := congrArg Subtype.val h
      have h2 := φ.1.injective (Subtype.ext h')
      have h3 := congrArg Subtype.val h2
      exact Subtype.ext h3
    · intro φ φ' h
      refine Subtype.ext (DFunLike.ext _ _ fun u => Subtype.ext ?_)
      obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp u.2
      have h' := congrArg Subtype.val (DFunLike.congr_fun (congrFun h x) ⟨u.1, hx⟩)
      exact h'
  have hsymm : ∀ π ∈ S, ∀ u, π.symm u ∈ V ↔ u ∈ V := fun π hπ u => by
    have := hfix π hπ (π.symm u)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hmain : S.card ≤ (V.card - A.card).factorial * I.card := by
    refine Finset.card_le_mul_card_image_of_maps_to
      (f := fun π => if hπ : π ∈ S then
        (⟨fun u => ⟨π.symm u.1, (hsymm π hπ u.1).mpr (hAV' u.2)⟩, fun u u' h =>
          Subtype.ext (π.symm.injective (congrArg Subtype.val h))⟩ : ↥A ↪ ↥V)
        else ⟨fun u => ⟨u.1, hAV' u.2⟩, fun u u' h => by
          have h' := congrArg Subtype.val h; exact Subtype.ext h'⟩) ?_ _ ?_
    · intro π hπ
      rw [dite_eq_left hπ]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x u hu => ?_⟩
      obtain ⟨w, hw, hwu⟩ := Finset.mem_map.mp ((Finset.mem_filter.mp hπ).2 x hu)
      have h1 : π.symm u = w := by rw [← hwu]; exact π.symm_apply_apply w
      change π.symm u ∈ f (y x)
      rw [h1]; exact hw
    · intro φ _
      rw [← card_symV_restrict_eq hAV' φ]
      refine Finset.card_le_card_of_injOn (fun π => π.symm) ?_ ?_
      · intro π hπ
        obtain ⟨hπ, hφ⟩ := Finset.mem_filter.mp hπ
        rw [dite_eq_left hπ] at hφ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_, fun u => ?_⟩
        · have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2 u hu
          rw [Equiv.symm_apply_eq, h]
        · rw [← hφ]; rfl
      · intro π _ π' _ h
        exact Equiv.symm_bijective.injective h
  rw [hAcard, mul_comm] at hmain
  exact hmain.trans (Nat.mul_le_mul_right _ hIcard)

/-- Grouping a sum over tuples of subsets by the sizes of the subsets. -/
lemma pairs_sum_powerset_eq {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (P : κ → Finset (Fin n))
    (G : (κ → ℕ) → ℝ) :
    ∑ T ∈ Fintype.piFinset fun x => (P x).powerset, G (fun x => (T x).card)
      = ∑ h ∈ Fintype.piFinset fun x => Finset.range ((P x).card + 1),
          (∏ x, ((P x).card.choose (h x) : ℝ)) * G h := by
  have hmaps : ∀ T ∈ Fintype.piFinset fun x => (P x).powerset,
      (fun x => (T x).card) ∈ Fintype.piFinset fun x => Finset.range ((P x).card + 1) := by
    intro T hT
    rw [Fintype.mem_piFinset] at hT ⊢
    exact fun x => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp (hT x))))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun h _ => ?_
  have h1 : ∀ T ∈ (Fintype.piFinset fun x => (P x).powerset).filter
      (fun T => (fun x => (T x).card) = h), G (fun x => (T x).card) = G h := fun T hT => by
    rw [(Finset.mem_filter.mp hT).2]
  have h2 : (Fintype.piFinset fun x => (P x).powerset).filter
      (fun T => (fun x => (T x).card) = h) = Fintype.piFinset fun x => (P x).powersetCard (h x) := by
    ext T
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset,
      Finset.mem_powersetCard, funext_iff, forall_and]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, h2, Fintype.card_piFinset, nsmul_eq_mul]
  simp only [Finset.card_powersetCard, Nat.cast_prod]

/-- Permutation average of a function dominated by a sum over marked subsets of the cells. -/
lemma pairs_core_avg {n l : ℕ} {ι : Type} [Fintype ι] {V : Finset (Fin n)}
    {f : Fin l → Finset (Fin n)} (hfV : ∀ c, f c ⊆ V)
    (hfd : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂))
    {P : ι → Finset (Fin n)} (hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    {w : ι × Fin l → ℕ → ℝ} (hw : ∀ x h, 0 ≤ w x h) (M : (ι × Fin l → ℕ) → Prop)
    (Φ : (Fin l → Finset (Fin n)) → ℝ)
    (hΦ : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ u ∉ V, π u = u),
      Φ (permActHist π f) ≤ ∑ T ∈ (Fintype.piFinset fun x : ι × Fin l =>
          (P x.1 ∩ permActHist π f x.2).powerset).filter (fun T => M fun x => (T x).card),
        ∏ x, w x (T x).card) :
    ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ u ∉ V, π u = u),
        Φ (permActHist π f)
      ≤ (V.card.factorial : ℝ) * ∑ h ∈ (Fintype.piFinset fun x : ι × Fin l =>
          Finset.range ((P x.1).card + 1)).filter
            (fun h => M h ∧ (∀ i, ∑ c, h (i, c) ≤ (P i).card) ∧ ∑ x, h x ≤ V.card),
        (∏ x, (w x (h x) * ((P x.1).card.choose (h x) : ℝ)
          * ((f x.2).card.descFactorial (h x) : ℝ))) / (V.card.descFactorial (∑ x, h x) : ℝ) := by
  set Sy := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ u ∉ V, π u = u)
  set 𝒯 : Finset (ι × Fin l → Finset (Fin n)) :=
    (Fintype.piFinset fun x : ι × Fin l => (P x.1).powerset).filter
      (fun T => M (fun x => (T x).card) ∧ ∀ x x', x ≠ x' → Disjoint (T x) (T x'))
  have hgd : ∀ π : Equiv.Perm (Fin n), ∀ c₁ c₂, c₁ ≠ c₂ →
      Disjoint (permActHist π f c₁) (permActHist π f c₂) := fun π c₁ c₂ h =>
    (Finset.disjoint_map _).mpr (hfd c₁ c₂ h)
  have hW : ∀ T : ι × Fin l → Finset (Fin n), 0 ≤ ∏ x, w x (T x).card := fun T =>
    Finset.prod_nonneg fun x _ => hw x _
  -- Step 1: enlarge the index set
  have h1 : ∀ π ∈ Sy, Φ (permActHist π f)
      ≤ ∑ T ∈ 𝒯, if ∀ x, T x ⊆ permActHist π f x.2 then ∏ x, w x (T x).card else 0 := by
    intro π hπ
    refine (hΦ π hπ).trans ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ => hW T
    obtain ⟨hT1, hT2⟩ := Finset.mem_filter.mp hT
    rw [Fintype.mem_piFinset] at hT1
    have hT1' := fun x => Finset.subset_inter_iff.mp (Finset.mem_powerset.mp (hT1 x))
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hT2, ?_⟩, fun x => (hT1' x).2⟩
    · rw [Fintype.mem_piFinset]
      exact fun x => Finset.mem_powerset.mpr (hT1' x).1
    · intro x x' hne
      by_cases h : x.1 = x'.1
      · have h2 : x.2 ≠ x'.2 := fun h2 => hne (Prod.ext h h2)
        exact Finset.disjoint_of_subset_left (hT1' x).2
          (Finset.disjoint_of_subset_right (hT1' x').2 (hgd π _ _ h2))
      · exact Finset.disjoint_of_subset_left (hT1' x).1
          (Finset.disjoint_of_subset_right (hT1' x').1 (hPd _ _ h))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  -- Step 2: bound the number of permutations for each specification
  set G : (ι × Fin l → ℕ) → ℝ := fun h =>
    if M h ∧ (∀ i, ∑ c, h (i, c) ≤ (P i).card) ∧ ∑ x, h x ≤ V.card then
      (V.card.factorial : ℝ) * ((∏ x, (w x (h x) * ((f x.2).card.descFactorial (h x) : ℝ)))
        / (V.card.descFactorial (∑ x, h x) : ℝ)) else 0 with hG
  have hGnn : ∀ h, 0 ≤ G h := fun h => by
    simp only [hG]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Finset.prod_nonneg fun x _ =>
        mul_nonneg (hw _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    · exact le_rfl
  have h2 : ∀ T ∈ 𝒯, (∑ π ∈ Sy, if ∀ x, T x ⊆ permActHist π f x.2 then ∏ x, w x (T x).card else 0)
      ≤ G (fun x => (T x).card) := by
    intro T hT
    obtain ⟨hT1, hTM, hTd⟩ := Finset.mem_filter.mp hT
    rw [Fintype.mem_piFinset] at hT1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨hc, hJ⟩ := pairs_spec_count_le hfV (fun x : ι × Fin l => x.2) T hTd
    rcases (Sy.filter fun π => ∀ x, T x ⊆ permActHist π f x.2).eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul]; exact hGnn _
    · have hJ' := hJ hne
      have hrow : ∀ i, ∑ c, (T (i, c)).card ≤ (P i).card := fun i => by
        rw [← Finset.card_biUnion fun c _ c' _ h => hTd (i, c) (i, c') fun h' => h (Prod.ext_iff.mp h').2]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun c _ => Finset.mem_powerset.mp (hT1 (i, c)))
      simp only [hG]
      rw [ite_eq_left ⟨hTM, hrow, hJ'⟩]
      have hd : (0 : ℝ) < (V.card.descFactorial (∑ x, (T x).card) : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hJ')
      have hfac : ((V.card - ∑ x, (T x).card).factorial : ℝ)
          * (V.card.descFactorial (∑ x, (T x).card) : ℝ) = (V.card.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_mul_descFactorial hJ'
      have hc' : ((Sy.filter fun π => ∀ x, T x ⊆ permActHist π f x.2).card : ℝ)
          ≤ (∏ x : ι × Fin l, ((f x.2).card.descFactorial (T x).card : ℝ))
            * ((V.card - ∑ x, (T x).card).factorial : ℝ) := by exact_mod_cast hc
      refine (mul_le_mul_of_nonneg_right hc' (hW T)).trans (le_of_eq ?_)
      rw [← hfac, Finset.prod_mul_distrib]
      field_simp
  refine (Finset.sum_le_sum h2).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun T _ _ => hGnn _).trans ?_
  rw [pairs_sum_powerset_eq (fun x : ι × Fin l => P x.1) G, Finset.mul_sum, Finset.sum_filter]
  refine le_of_eq (Finset.sum_congr rfl fun h _ => ?_)
  simp only [hG]
  split_ifs
  · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
  · rw [mul_zero]

/-! ### Part 2: Marked expansion of the overlap weight -/

/-- Weight of a marked set of size `h` in the cell `x`: large ordinary cells are listed with their
exact weight, all other cells are expanded with `overlapCoeff`. -/
noncomputable def pairsCellW {l₁ l₂ : ℕ} {μ : Type} (s q' : ℝ) (x : (Fin l₁ ⊕ μ) × Fin l₂)
    (h : ℕ) : ℝ :=
  if x.1.isLeft ∧ (85 / 100 : ℝ) * s ≤ (h : ℝ) then Real.exp (q' * (h.choose 2 : ℝ))
  else overlapCoeff (Real.exp q' - 1) h

/-- Total size of the listed large ordinary cells. -/
noncomputable def pairsMass {l₁ l₂ : ℕ} {μ : Type} (s : ℝ) (h : (Fin l₁ ⊕ μ) × Fin l₂ → ℕ) : ℕ :=
  ∑ x : Fin l₁ × Fin l₂,
    if (85 / 100 : ℝ) * s ≤ (h (Sum.inl x.1, x.2) : ℝ) then h (Sum.inl x.1, x.2) else 0

lemma pairsCellW_nonneg {l₁ l₂ : ℕ} {μ : Type} {s q' : ℝ} (hq : 0 ≤ q')
    (x : (Fin l₁ ⊕ μ) × Fin l₂) (h : ℕ) : 0 ≤ pairsCellW s q' x h := by
  unfold pairsCellW
  split_ifs
  · exact (Real.exp_pos _).le
  · exact overlapCoeff_nonneg (by linarith only [Real.one_le_exp hq]) h

/-- Pointwise expansion of the overlap weight. -/
lemma pairs_pointwise {n l₁ l₂ : ℕ} {μ : Type} [Fintype μ] {s B q' : ℝ} (hq : 0 ≤ q')
    (A : Fin l₁ → Finset (Fin n)) (U : μ → Finset (Fin n)) (g : Fin l₂ → Finset (Fin n))
    (hB : ((∑ x : Fin l₁ × Fin l₂, if (85 / 100 : ℝ) * s ≤ ((A x.1 ∩ g x.2).card : ℝ)
      then (A x.1 ∩ g x.2).card else 0 : ℕ) : ℝ) ≤ B) :
    Real.exp (q' * (((∑ c₁, ∑ c₂, (A c₁ ∩ g c₂).card.choose 2)
        + ∑ i, ∑ c₂, (U i ∩ g c₂).card.choose 2 : ℕ) : ℝ))
      ≤ ∑ T ∈ (Fintype.piFinset fun x : (Fin l₁ ⊕ μ) × Fin l₂ =>
          (Sum.elim A U x.1 ∩ g x.2).powerset).filter
            (fun T => (pairsMass s (fun x => (T x).card) : ℝ) ≤ B),
        ∏ x, pairsCellW s q' x (T x).card := by
  set z := Real.exp q' - 1 with hz
  set cell : (Fin l₁ ⊕ μ) × Fin l₂ → Finset (Fin n) := fun x => Sum.elim A U x.1 ∩ g x.2 with hcell
  set 𝓕 : (Fin l₁ ⊕ μ) × Fin l₂ → Finset (Finset (Fin n)) := fun x =>
    if x.1.isLeft ∧ (85 / 100 : ℝ) * s ≤ ((cell x).card : ℝ) then {cell x} else (cell x).powerset
    with h𝓕
  have h𝓕sub : ∀ x, ∀ T ∈ 𝓕 x, T ⊆ cell x := by
    intro x T hT
    simp only [h𝓕] at hT
    split_ifs at hT
    · rw [Finset.mem_singleton.mp hT]
    · exact Finset.mem_powerset.mp hT
  have hfac : ∀ x, Real.exp (q' * ((cell x).card.choose 2 : ℝ))
      = ∑ T ∈ 𝓕 x, pairsCellW s q' x T.card := by
    intro x
    simp only [h𝓕]
    split_ifs with hx
    · rw [Finset.sum_singleton]
      unfold pairsCellW
      rw [ite_eq_left hx]
    · have h1 : Real.exp (q' * ((cell x).card.choose 2 : ℝ)) = (1 + z) ^ ((cell x).card.choose 2) := by
        rw [hz, add_sub_cancel, ← Real.exp_natCast_mul, mul_comm]
      rw [h1, one_add_pow_choose_two_eq_sum_powerset]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hT' : (T.card : ℝ) ≤ ((cell x).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.mem_powerset.mp hT))
      unfold pairsCellW
      rw [ite_eq_right fun h => hx ⟨h.1, h.2.trans hT'⟩]
  have hexp : Real.exp (q' * (((∑ c₁, ∑ c₂, (A c₁ ∩ g c₂).card.choose 2)
        + ∑ i, ∑ c₂, (U i ∩ g c₂).card.choose 2 : ℕ) : ℝ))
      = ∏ x, Real.exp (q' * ((cell x).card.choose 2 : ℝ)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_sum_type]
    push_cast
    rfl
  rw [hexp, Finset.prod_congr rfl fun x _ => hfac x, Finset.prod_univ_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ =>
    Finset.prod_nonneg fun x _ => pairsCellW_nonneg hq x _
  rw [Fintype.mem_piFinset] at hT
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x =>
    Finset.mem_powerset.mpr (h𝓕sub x _ (hT x)), le_trans (Nat.cast_le.mpr ?_) hB⟩
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : (T (Sum.inl x.1, x.2)).card ≤ (A x.1 ∩ g x.2).card :=
    Finset.card_le_card (h𝓕sub _ _ (hT (Sum.inl x.1, x.2)))
  by_cases h2 : (85 / 100 : ℝ) * s ≤ ((T (Sum.inl x.1, x.2)).card : ℝ)
  · rw [ite_eq_left h2, ite_eq_left (h2.trans (Nat.cast_le.mpr h1))]
    exact h1
  · rw [ite_eq_right h2]; exact Nat.zero_le _

/-! ### Part 3: Splitting a size specification -/

/-- Lists of large ordinary cells: nonzero entries are at least `0.85 s`, the row sums are bounded
by the class sizes, and the total size is at most `B`. -/
noncomputable def pairsLists {l₁ : ℕ} (l₂ : ℕ) (s B : ℝ) (t₁ : Fin l₁ → ℕ) :
    Finset (Fin l₁ × Fin l₂ → ℕ) :=
  (Fintype.piFinset fun x : Fin l₁ × Fin l₂ => Finset.range (t₁ x.1 + 1)).filter fun h =>
    (∀ x, h x ≠ 0 → (85 / 100 : ℝ) * s ≤ (h x : ℝ)) ∧ (∀ i, ∑ c, h (i, c) ≤ t₁ i) ∧
      ((∑ x, h x : ℕ) : ℝ) ≤ B

/-- Weight of a list of large ordinary cells. -/
noncomputable def pairsListW {l₁ l₂ : ℕ} (q' : ℝ) (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ)
    (h : Fin l₁ × Fin l₂ → ℕ) : ℝ :=
  ∏ x, (Real.exp (q' * ((h x).choose 2 : ℝ)) * ((t₁ x.1).choose (h x) : ℝ)
    * ((t₂ x.2).descFactorial (h x) : ℝ))

lemma pairsListW_nonneg {l₁ l₂ : ℕ} (q' : ℝ) (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ)
    (h : Fin l₁ × Fin l₂ → ℕ) : 0 ≤ pairsListW q' t₁ t₂ h :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- Weight of a specification of marked sets in mixed cells. -/
noncomputable def pairsMixW {l₂ : ℕ} {μ : Type} [Fintype μ] (z : ℝ) (u : μ → ℕ) (t₂ : Fin l₂ → ℕ)
    (h : μ × Fin l₂ → ℕ) : ℝ :=
  ∏ x, (overlapCoeff z (h x) * ((u x.1).choose (h x) : ℝ) * ((t₂ x.2).descFactorial (h x) : ℝ))

lemma pairsMixW_nonneg {l₂ : ℕ} {μ : Type} [Fintype μ] {z : ℝ} (hz : 0 ≤ z) (u : μ → ℕ)
    (t₂ : Fin l₂ → ℕ) (h : μ × Fin l₂ → ℕ) : 0 ≤ pairsMixW z u t₂ h :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (mul_nonneg (overlapCoeff_nonneg hz _)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- The marked small ordinary cells for `v'` remaining vertices (the sum bounded in
`nonNear_marked_ord_sum_le`). -/
noncomputable def pairsSmallSum {l₁ l₂ : ℕ} (a : ℕ) (s z : ℝ) (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ)
    (v' : ℕ) : ℝ :=
  ∑ h ∈ (Fintype.piFinset fun (_ : Fin l₁ × Fin l₂) =>
        insert 0 ((Finset.Icc 2 (a - 2)).filter (fun h : ℕ => (h : ℝ) < (85 / 100 : ℝ) * s))).filter
        (fun h => ∑ p : Fin l₁ × Fin l₂, h p ≤ v'),
    (∏ p : Fin l₁ × Fin l₂, (if h p = 0 then 1 else overlapCoeff z (h p)
        * ((t₁ p.1).descFactorial (h p) : ℝ) * ((t₂ p.2).descFactorial (h p) : ℝ)
          / ((h p).factorial : ℝ))) / (v'.descFactorial (∑ p, h p) : ℝ)

/-- The sum over size specifications splits into mixed cells, lists of large ordinary cells and
marked small ordinary cells. -/
lemma pairs_split_sum_le {l₁ l₂ v a J₀ : ℕ} {μ : Type} [Fintype μ] {s B q' : ℝ}
    (hq : 0 ≤ q') {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ} {u : μ → ℕ} (ht₁ : ∀ c, t₁ c ≤ a - 2)
    (hu : ∑ i, u i ≤ J₀)
    {sz : Fin l₁ ⊕ μ → ℕ} (hsz : sz = Sum.elim t₁ u) :
    ∑ h ∈ (Fintype.piFinset fun x : (Fin l₁ ⊕ μ) × Fin l₂ =>
          Finset.range (sz x.1 + 1)).filter
            (fun h => (pairsMass s h : ℝ) ≤ B ∧ (∀ i, ∑ c, h (i, c) ≤ sz i)
              ∧ ∑ x, h x ≤ v),
        (∏ x, (pairsCellW s q' x (h x) * ((sz x.1).choose (h x) : ℝ)
          * ((t₂ x.2).descFactorial (h x) : ℝ))) / (v.descFactorial (∑ x, h x) : ℝ)
      ≤ ∑ m ∈ (Fintype.piFinset fun x : μ × Fin l₂ => Finset.range (u x.1 + 1)).filter
            (fun m => ∑ x, m x ≤ J₀),
          ∑ g ∈ pairsLists l₂ s B t₁,
            pairsMixW (Real.exp q' - 1) u t₂ m / (v.descFactorial (∑ x, m x) : ℝ)
              * (pairsListW q' t₁ t₂ g / ((v - ∑ x, m x).descFactorial (∑ x, g x) : ℝ)
              * pairsSmallSum a s (Real.exp q' - 1) t₁ t₂ (v - ∑ x, m x - ∑ x, g x)) := by
  subst hsz
  set z := Real.exp q' - 1 with hz
  have hz0 : 0 ≤ z := by linarith only [hz, Real.one_le_exp hq]
  set S := (Fintype.piFinset fun x : (Fin l₁ ⊕ μ) × Fin l₂ =>
          Finset.range (Sum.elim t₁ u x.1 + 1)).filter
            (fun h => (pairsMass s h : ℝ) ≤ B ∧ (∀ i, ∑ c, h (i, c) ≤ Sum.elim t₁ u i)
              ∧ ∑ x, h x ≤ v) with hS
  set F : ((Fin l₁ ⊕ μ) × Fin l₂ → ℕ) → ℝ := fun h =>
    (∏ x, (pairsCellW s q' x (h x) * ((Sum.elim t₁ u x.1).choose (h x) : ℝ)
          * ((t₂ x.2).descFactorial (h x) : ℝ))) / (v.descFactorial (∑ x, h x) : ℝ) with hF
  set mx : ((Fin l₁ ⊕ μ) × Fin l₂ → ℕ) → (μ × Fin l₂ → ℕ) := fun h x => h (Sum.inr x.1, x.2) with hmx
  set gx : ((Fin l₁ ⊕ μ) × Fin l₂ → ℕ) → (Fin l₁ × Fin l₂ → ℕ) := fun h x =>
    if (85 / 100 : ℝ) * s ≤ (h (Sum.inl x.1, x.2) : ℝ) then h (Sum.inl x.1, x.2) else 0 with hgx
  set sx : ((Fin l₁ ⊕ μ) × Fin l₂ → ℕ) → (Fin l₁ × Fin l₂ → ℕ) := fun h x =>
    if (85 / 100 : ℝ) * s ≤ (h (Sum.inl x.1, x.2) : ℝ) then 0 else h (Sum.inl x.1, x.2) with hsx
  set cw : Fin l₁ × Fin l₂ → ℕ → ℝ := fun p h => if h = 0 then 1 else overlapCoeff z h
        * ((t₁ p.1).descFactorial h : ℝ) * ((t₂ p.2).descFactorial h : ℝ) / (h.factorial : ℝ) with hcw
  have hcw0 : ∀ p h, 0 ≤ cw p h := fun p h => by
    simp only [hcw]
    split_ifs
    · exact zero_le_one
    · exact div_nonneg (mul_nonneg (mul_nonneg (overlapCoeff_nonneg hz0 h) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  -- cellwise factorization
  have hcellL : ∀ h : (Fin l₁ ⊕ μ) × Fin l₂ → ℕ, ∀ x : Fin l₁ × Fin l₂,
      pairsCellW s q' ((Sum.inl x.1, x.2) : (Fin l₁ ⊕ μ) × Fin l₂) (h (Sum.inl x.1, x.2))
          * ((t₁ x.1).choose (h (Sum.inl x.1, x.2)) : ℝ)
          * ((t₂ x.2).descFactorial (h (Sum.inl x.1, x.2)) : ℝ)
        = (Real.exp (q' * ((gx h x).choose 2 : ℝ)) * ((t₁ x.1).choose (gx h x) : ℝ)
            * ((t₂ x.2).descFactorial (gx h x) : ℝ)) * cw x (sx h x) := by
    intro h x
    by_cases hx : (85 / 100 : ℝ) * s ≤ (h (Sum.inl x.1, x.2) : ℝ)
    · have h1 : gx h x = h (Sum.inl x.1, x.2) := ite_eq_left hx
      have h2 : sx h x = 0 := ite_eq_left hx
      have h3 : pairsCellW s q' ((Sum.inl x.1, x.2) : (Fin l₁ ⊕ μ) × Fin l₂) (h (Sum.inl x.1, x.2))
          = Real.exp (q' * ((h (Sum.inl x.1, x.2)).choose 2 : ℝ)) := ite_eq_left ⟨rfl, hx⟩
      have h4 : cw x 0 = 1 := ite_eq_left rfl
      rw [h1, h2, h3, h4, mul_one]
    · have h1 : gx h x = 0 := ite_eq_right hx
      have h2 : sx h x = h (Sum.inl x.1, x.2) := ite_eq_right hx
      have h3 : pairsCellW s q' ((Sum.inl x.1, x.2) : (Fin l₁ ⊕ μ) × Fin l₂) (h (Sum.inl x.1, x.2))
          = overlapCoeff z (h (Sum.inl x.1, x.2)) := ite_eq_right fun h' => hx h'.2
      rw [h1, h2, h3]
      by_cases h0 : h (Sum.inl x.1, x.2) = 0
      · simp [hcw, h0, overlapCoeff_zero]
      · have h4 : cw x (h (Sum.inl x.1, x.2)) = overlapCoeff z (h (Sum.inl x.1, x.2))
            * ((t₁ x.1).descFactorial (h (Sum.inl x.1, x.2)) : ℝ)
            * ((t₂ x.2).descFactorial (h (Sum.inl x.1, x.2)) : ℝ)
            / ((h (Sum.inl x.1, x.2)).factorial : ℝ) := ite_eq_right h0
        have hd : ((t₁ x.1).descFactorial (h (Sum.inl x.1, x.2)) : ℝ)
            = ((h (Sum.inl x.1, x.2)).factorial : ℝ) * ((t₁ x.1).choose (h (Sum.inl x.1, x.2)) : ℝ) := by
          exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose _ _
        have hf : ((h (Sum.inl x.1, x.2)).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [h4, hd]
        simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, Real.exp_zero, Nat.choose_zero_right,
          Nat.cast_one, Nat.descFactorial_zero, one_mul]
        field_simp
  have hprod : ∀ h : (Fin l₁ ⊕ μ) × Fin l₂ → ℕ,
      ∏ x, (pairsCellW s q' x (h x) * ((Sum.elim t₁ u x.1).choose (h x) : ℝ)
          * ((t₂ x.2).descFactorial (h x) : ℝ))
        = pairsListW q' t₁ t₂ (gx h) * (∏ x, cw x (sx h x)) * pairsMixW z u t₂ (mx h) := by
    intro h
    rw [Fintype.prod_prod_type, Fintype.prod_sum_type]
    unfold pairsListW pairsMixW
    rw [← Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type]
    congr 1
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun c _ => ?_
    exact hcellL h (i, c)
  have hsum : ∀ h : (Fin l₁ ⊕ μ) × Fin l₂ → ℕ,
      ∑ x, h x = ∑ x, mx h x + (∑ x, gx h x + ∑ x, sx h x) := by
    intro h
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib, add_comm,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [hgx, hsx]
    split_ifs <;> simp
  set 𝓜 := (Fintype.piFinset fun x : μ × Fin l₂ => Finset.range (u x.1 + 1)).filter
            (fun m => ∑ x, m x ≤ J₀) with h𝓜
  -- entries equal to one do not contribute
  have hne1 : ∀ h ∈ S, F h ≠ 0 → ∀ x, sx h x ≠ 1 := by
    intro h _ hne x hx
    refine hne ?_
    simp only [hF]
    rw [hprod h, Finset.prod_eq_zero (Finset.mem_univ x) (by
      rw [hx]; simp [hcw, overlapCoeff_one] : cw x (sx h x) = 0), mul_zero, zero_mul, zero_div]
  have hmaps : ∀ h ∈ S.filter (fun h => ∀ x, sx h x ≠ 1), (mx h, gx h) ∈ 𝓜 ×ˢ pairsLists l₂ s B t₁ := by
    intro h hh
    obtain ⟨hh1, hh2, hh3, -⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hh).1
    rw [Fintype.mem_piFinset] at hh1
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x =>
      hh1 (Sum.inr x.1, x.2), ?_⟩, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x => ?_,
        fun x hx => ?_, fun i => ?_, hh2⟩⟩
    · change ∑ x, mx h x ≤ J₀
      rw [Fintype.sum_prod_type]
      exact (Finset.sum_le_sum fun i _ => hh3 (Sum.inr i)).trans hu
    · change gx h x ∈ _
      simp only [hgx]
      split_ifs
      · exact hh1 (Sum.inl x.1, x.2)
      · exact Finset.mem_range.mpr (Nat.succ_pos _)
    · change (85 / 100 : ℝ) * s ≤ (gx h x : ℝ)
      change gx h x ≠ 0 at hx
      simp only [hgx] at hx ⊢
      split_ifs at hx ⊢ with h1
      · exact h1
      · exact absurd rfl hx
    · change ∑ c, gx h (i, c) ≤ t₁ i
      refine (Finset.sum_le_sum fun c _ => ?_).trans (hh3 (Sum.inl i))
      simp only [hgx]
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
  have hstart : ∑ h ∈ S, F h = ∑ h ∈ S.filter (fun h => ∀ x, sx h x ≠ 1), F h :=
    (Finset.sum_filter_of_ne hne1).symm
  refine (le_of_eq hstart).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_product']
  refine Finset.sum_le_sum fun mg hmg => ?_
  obtain ⟨m, g⟩ := mg
  dsimp only
  set v' := v - ∑ x, m x - ∑ x, g x with hv'
  set c₀ := pairsMixW z u t₂ m / (v.descFactorial (∑ x, m x) : ℝ)
      * (pairsListW q' t₁ t₂ g / ((v - ∑ x, m x).descFactorial (∑ x, g x) : ℝ)) with hc₀
  have hc₀0 : 0 ≤ c₀ := mul_nonneg (div_nonneg (pairsMixW_nonneg hz0 _ _ _) (Nat.cast_nonneg _))
    (div_nonneg (pairsListW_nonneg _ _ _ _) (Nat.cast_nonneg _))
  set Gs : (Fin l₁ × Fin l₂ → ℕ) → ℝ := fun h =>
    (∏ p, cw p (h p)) / (v'.descFactorial (∑ p, h p) : ℝ) with hGs
  set Fib := (S.filter (fun h => ∀ x, sx h x ≠ 1)).filter (fun h => (mx h, gx h) = (m, g)) with hFib
  have hterm : ∀ h ∈ Fib, F h = c₀ * Gs (sx h) := by
    intro h hh
    obtain ⟨-, hmgh⟩ := Finset.mem_filter.mp hh
    obtain ⟨hm, hg⟩ := Prod.ext_iff.mp hmgh
    dsimp only at hm hg
    simp only [hF, hGs, hc₀]
    rw [hprod h, hsum h, hm, hg]
    have hdf : v.descFactorial (∑ x, m x + (∑ x, g x + ∑ x, sx h x))
        = v'.descFactorial (∑ x, sx h x) * ((v - ∑ x, m x).descFactorial (∑ x, g x)
            * v.descFactorial (∑ x, m x)) := by
      have e1 := Nat.descFactorial_mul_descFactorial (n := v) (k := ∑ x, m x)
        (m := ∑ x, m x + (∑ x, g x + ∑ x, sx h x)) (Nat.le_add_right _ _)
      have e2 := Nat.descFactorial_mul_descFactorial (n := v - ∑ x, m x) (k := ∑ x, g x)
        (m := ∑ x, g x + ∑ x, sx h x) (Nat.le_add_right _ _)
      rw [Nat.add_sub_cancel_left] at e1 e2
      rw [← e1, ← e2, mul_assoc]
    rw [hdf]
    push_cast
    rw [mul_div_mul_comm, div_mul_eq_mul_div, mul_comm (pairsListW q' t₁ t₂ g)]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hgoal : c₀ * pairsSmallSum a s z t₁ t₂ v'
      = pairsMixW z u t₂ m / (v.descFactorial (∑ x, m x) : ℝ)
              * (pairsListW q' t₁ t₂ g / ((v - ∑ x, m x).descFactorial (∑ x, g x) : ℝ)
              * pairsSmallSum a s z t₁ t₂ v') := by
    rw [hc₀, mul_assoc]
  rw [← hgoal]
  refine mul_le_mul_of_nonneg_left ?_ hc₀0
  have hinj : Set.InjOn sx (Fib : Set ((Fin l₁ ⊕ μ) × Fin l₂ → ℕ)) := by
    intro h hh h' hh' heq
    obtain ⟨hm, hg⟩ := Prod.ext_iff.mp (Finset.mem_filter.mp hh).2
    obtain ⟨hm', hg'⟩ := Prod.ext_iff.mp (Finset.mem_filter.mp hh').2
    dsimp only at hm hg hm' hg'
    have hback : ∀ h : (Fin l₁ ⊕ μ) × Fin l₂ → ℕ, ∀ x : Fin l₁ × Fin l₂,
        h (Sum.inl x.1, x.2) = gx h x + sx h x := by
      intro h x
      simp only [hgx, hsx]
      split_ifs <;> simp
    funext x
    obtain ⟨i | i, c⟩ := x
    · rw [hback h (i, c), hback h' (i, c), hg, hg', heq]
    · exact congrFun (hm.trans hm'.symm) (i, c)
  rw [← Finset.sum_image (f := Gs) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ =>
    div_nonneg (Finset.prod_nonneg fun p _ => hcw0 _ _) (Nat.cast_nonneg _)
  intro r hr
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hh1, hmgh⟩ := Finset.mem_filter.mp hh
  obtain ⟨hm, hg⟩ := Prod.ext_iff.mp hmgh
  dsimp only at hm hg
  obtain ⟨hhS, hhne⟩ := Finset.mem_filter.mp hh1
  obtain ⟨hh1, -, -, hh4⟩ := Finset.mem_filter.mp hhS
  rw [Fintype.mem_piFinset] at hh1
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x => ?_, ?_⟩
  · by_cases h0 : sx h x = 0
    · exact Finset.mem_insert.mpr (Or.inl h0)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      have h1 := hhne x
      have h2 : ¬ (85 / 100 : ℝ) * s ≤ (h (Sum.inl x.1, x.2) : ℝ) := fun h' => h0 (ite_eq_left h')
      have h3 : sx h x = h (Sum.inl x.1, x.2) := ite_eq_right h2
      have h4 := Finset.mem_range.mp (hh1 (Sum.inl x.1, x.2))
      have h5 := ht₁ x.1
      simp only [Sum.elim_inl] at h4
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [h3]
      exact not_le.mp h2
  · rw [hsum h, hm, hg] at hh4
    omega

/-! ### Part 4: Numerics and class data -/

/-- Numerical consequences of the standing hypotheses. -/
structure V3PairNum (n k : ℕ) (q' L H s : ℝ) (a M : ℕ) : Prop where
  hL : (10 : ℝ) ^ 110 ≤ L
  hH : (10 : ℝ) ^ 100 ≤ H
  hHlog : 100 * Real.log L ≤ H
  hHL : H ≤ L / 2
  hn : L ^ 38 ≤ (n : ℝ)
  hlogn : L = Real.log (n : ℝ)
  hk : 1 ≤ k
  hs_def : s = (n : ℝ) / (k : ℝ)
  hs_lo : 19 / 10 * (H * L) ≤ s
  hs_hi : s ≤ 21 / 10 * (H * L)
  ha_lo : s + H ≤ (a : ℝ)
  ha_hi : (a : ℝ) ≤ s + 3 * H
  hq0 : 0 < q'
  hqH : q' * H ≤ 101 / 100
  hqs : |q' * s / 2 - Real.log (k : ℝ)| ≤ 1 / 10 ^ 90
  hexpH : Real.exp (-H) ≤ 1 / L ^ 100
  hM : (M : ℝ) ≤ (n : ℝ) * Real.exp (-H)
  hklo : L / 2 ≤ Real.log (k : ℝ)
  hkhi : Real.log (k : ℝ) ≤ L
  hlogL : Real.log L ≤ L / 10 ^ 54
  haL : (a : ℝ) ≤ L ^ 3
  hloga : Real.log (a : ℝ) ≤ 3 * Real.log L

lemma v3PairNum_of_reg {n k : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) :
    V3PairNum n k q' (v3L n) (v3H p) ((n : ℝ) / (k : ℝ)) (v3ACut n p) (v3TwoLayerMCap n p) := by
  have hL := hR.hL
  have hH1 : (10 : ℝ) ^ 100 ≤ v3H p := (le_max_left _ _).trans hR.hH_lo
  have hH2 : 100 * Real.log (v3L n) ≤ v3H p := (le_max_right _ _).trans hR.hH_lo
  have hH3 := hR.hH_hi
  have hp1 : p < 1 := lt_of_le_of_lt hR.hp1 (by norm_num)
  have hL4 : (10 : ℝ) ^ 4 ≤ v3L n := le_trans (by norm_num) hL
  have hL_pos : 0 < v3L n := lt_of_lt_of_le (by norm_num) hL
  have hH_pos : 0 < v3H p := lt_of_lt_of_le (by norm_num) hH1
  obtain ⟨-, hs_hi, hl_lo, hl_hi, -, -⟩ :=
    v3S0_and_v3D_bounds hL4 hR.hp0 hR.hp1 hH2 (by linarith only [hH3, hL_pos])
  obtain ⟨ha_lo, ha_hi⟩ :=
    (v3ACut_location_bounds hL4 hR.hp0 hR.hp1 hH2 (by linarith only [hH3, hL_pos]) hR.hL_n).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hR.hL_n
  have hn38 : v3L n ^ 38 ≤ (n : ℝ) := v3L_pow38_le_n hR.hL36
  have hn2 : 2 ≤ n := by
    by_contra h
    have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    have := Real.log_nonpos hn_pos.le hn1
    have h' : v3L n = Real.log (n : ℝ) := rfl
    linarith only [this, h', hL_pos]
  obtain ⟨hs0_pos, -, hs0_eq⟩ := v3S0_spec hn2 hR.hp0 hp1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hR.hk1
  have hband : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 1 / 2 := by
    refine hR.hk_band.trans ?_
    have : (v3L n) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_trans (by norm_num) hL4) (by norm_num)
    linarith only [this]
  have hqH_eq : v3q p * v3H p = 1 := by
    unfold v3H
    exact mul_one_div_cancel (v3q_pos hR.hp0 hp1).ne'
  have hq_pos := v3q_pos hR.hp0 hp1
  set L := v3L n
  set H := v3H p
  set s₀ := v3S0 n p
  set s := (n : ℝ) / (k : ℝ) with hs
  set q := v3q p
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  obtain ⟨hb1, hb2⟩ := abs_le.mp hband
  have hHL : H * L ≤ L / 2 * L := mul_le_mul_of_nonneg_right hH3 hL_pos.le
  have hP_L : (10 : ℝ) ^ 100 * L ≤ H * L := mul_le_mul_of_nonneg_right hH1 hL_pos.le
  have hs0_lo : 197 / 100 * (H * L) ≤ s₀ := by
    have hΛ : 197 / 200 * L ≤ Real.log ((n : ℝ) / s₀) := by linarith only [hl_lo, hH2, hH3]
    have h := mul_le_mul_of_nonneg_left hΛ hH_pos.le
    linarith only [h, hs0_eq]
  have hη : v3L n ^ 10 / (n : ℝ) ≤ 1 / L ^ 28 := by
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    calc L ^ 10 * L ^ 28 = L ^ 38 := by ring
      _ ≤ 1 * (n : ℝ) := by linarith only [hn38]
  obtain ⟨hq1, hq2⟩ := abs_le.mp (hq'.trans hη)
  have hL28 : (10 : ℝ) ^ 110 * L ^ 2 ≤ L ^ 28 := by
    calc (10 : ℝ) ^ 110 * L ^ 2 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = L ^ 3 := by ring
      _ ≤ L ^ 28 := pow_le_pow_right₀ (le_trans (by norm_num) hL4) (by norm_num)
  have hη2 : 1 / L ^ 28 * L ^ 2 ≤ 1 / 10 ^ 110 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hL28]
  have hη0 : 0 < 1 / L ^ 28 := by positivity
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL4]
  have hηH : 1 / L ^ 28 * H ≤ 1 / 10 ^ 110 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith only [hH3, hL2, hL_pos]) hη0.le) hη2
  have hq'0 : 0 < q' := by
    have h1 : 0 < q' * H := by
      have h2 := mul_le_mul_of_nonneg_right hq1 hH_pos.le
      have h3 : (1 : ℝ) / 10 ^ 110 ≤ 1 / 2 := by norm_num
      linarith only [h2, hηH, hqH_eq, h3]
    exact (pos_iff_pos_of_mul_pos h1).mpr hH_pos
  have hs_lo' : 19 / 10 * (H * L) ≤ s := by linarith only [hs0_lo, hb1, hP_L, hL]
  have hs_hi' : s ≤ 21 / 10 * (H * L) := by linarith only [hs_hi, hb2, hP_L, hL]
  have hL3 : (10 : ℝ) ^ 110 * L ^ 2 ≤ L ^ 3 := by
    calc (10 : ℝ) ^ 110 * L ^ 2 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = L ^ 3 := by ring
  have ha_hi' : (v3ACut n p : ℝ) ≤ s + 3 * H := by linarith only [ha_hi, hb1, hH1]
  have haL : (v3ACut n p : ℝ) ≤ L ^ 3 := by
    linarith only [ha_hi', hs_hi', hHL, hH3, hL2, hL3, pow_pos hL_pos 2]
  have ha_pos : (0 : ℝ) < (v3ACut n p : ℝ) := by linarith only [ha_lo, hs0_pos, hH1]
  have hlogs : -(1 / 10 ^ 98) ≤ Real.log (s₀ / s) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hs_pos hs0_pos)
    have he : Real.log (s / s₀) = -Real.log (s₀ / s) := by rw [← Real.log_inv, inv_div]
    rw [he] at h
    have h2 : s / s₀ - 1 ≤ 1 / 10 ^ 98 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hs0_pos]
      linarith only [hs0_lo, hP_L, hL, hb2]
    linarith only [h, h2]
  have hlogk : Real.log (k : ℝ) = Real.log ((n : ℝ) / s₀) + Real.log (s₀ / s) := by
    rw [← Real.log_mul (div_pos hn_pos hs0_pos).ne' (div_pos hs0_pos hs_pos).ne']
    congr 1
    rw [hs]; field_simp
  refine ⟨hL, hH1, hH2, hH3, hn38, rfl, hR.hk1, hs, ?_, ?_, ?_, ?_, hq'0, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, haL, ?_⟩
  · exact hs_lo'
  · exact hs_hi'
  · linarith only [ha_lo, hb2, hH1]
  · exact ha_hi'
  · have h2 := mul_le_mul_of_nonneg_right hq2 hH_pos.le
    have h3 : (1 : ℝ) / 10 ^ 110 ≤ 1 / 100 := by norm_num
    linarith only [h2, hηH, hqH_eq, h3]
  · have hs0_big : (10 : ℝ) ^ 100 ≤ s₀ := by linarith only [hs0_lo, hP_L, hL]
    have hs_big : (10 : ℝ) ^ 99 ≤ s := by linarith only [hs0_big, hb1]
    have hlog1 : Real.log (s₀ / s) ≤ 1 / 10 ^ 98 := by
      refine (Real.log_le_sub_one_of_pos (div_pos hs0_pos hs_pos)).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ hs_pos]
      linarith only [hs_big, hb1]
    have hqs0 : q * s₀ = 2 * Real.log ((n : ℝ) / s₀) := by
      calc q * s₀ = q * (2 * H * Real.log ((n : ℝ) / s₀)) := by rw [← hs0_eq]
        _ = q * H * (2 * Real.log ((n : ℝ) / s₀)) := by ring
        _ = _ := by rw [hqH_eq, one_mul]
    have hq_small : q ≤ 1 / 10 ^ 100 := by
      rw [le_div_iff₀ (by norm_num)]
      calc q * 10 ^ 100 ≤ q * H := mul_le_mul_of_nonneg_left hH1 hq_pos.le
        _ = 1 := hqH_eq
    have hqd : |q * (s - s₀)| ≤ 1 / 10 ^ 100 := by
      rw [abs_mul, abs_of_pos hq_pos]
      calc q * |s - s₀| ≤ q * 1 :=
            mul_le_mul_of_nonneg_left (hband.trans (by norm_num)) hq_pos.le
        _ ≤ 1 / 10 ^ 100 := by rw [mul_one]; exact hq_small
    have hqd2 : |(q' - q) * s| ≤ 2 / 10 ^ 110 := by
      rw [abs_mul, abs_of_pos hs_pos]
      have hs2 : s ≤ 2 * L ^ 2 := by nlinarith only [hs_hi, hHL, hb2, hL4]
      calc |q' - q| * s ≤ 1 / L ^ 28 * (2 * L ^ 2) :=
            mul_le_mul (abs_le.mpr ⟨hq1, hq2⟩) hs2 hs_pos.le hη0.le
        _ ≤ 2 / 10 ^ 110 := by linarith only [hη2]
    have e : q' * s / 2 - Real.log (k : ℝ)
        = ((q' - q) * s + q * (s - s₀)) / 2 - Real.log (s₀ / s) := by
      rw [hlogk]; linarith only [hqs0]
    rw [e]
    obtain ⟨h1, h2⟩ := abs_le.mp hqd
    obtain ⟨h3, h4⟩ := abs_le.mp hqd2
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : (1 : ℝ) / 10 ^ 100 / 2 + 2 / 10 ^ 110 / 2 + 1 / 10 ^ 98 ≤ 1 / 10 ^ 90 := by norm_num
      linarith only [h1, h3, hlog1, this]
    · have : (1 : ℝ) / 10 ^ 100 / 2 + 2 / 10 ^ 110 / 2 + 1 / 10 ^ 98 ≤ 1 / 10 ^ 90 := by norm_num
      linarith only [h2, h4, hlogs, this]
  · have h1 : Real.exp (-H) ≤ Real.exp (-(100 * Real.log L)) :=
      Real.exp_le_exp.mpr (neg_le_neg hH2)
    refine h1.trans (le_of_eq ?_)
    rw [Real.exp_neg, one_div, show (100 : ℝ) * Real.log L = ((100 : ℕ) : ℝ) * Real.log L by norm_num,
      Real.exp_natCast_mul, Real.exp_log hL_pos]
  · exact Nat.floor_le (mul_nonneg hn_pos.le (Real.exp_pos _).le)
  · linarith only [hlogk, hlogs, hl_lo, hH2, hH3, hL]
  · have hkn : (k : ℝ) ≤ (n : ℝ) := by
      have h1 : 1 ≤ s := by linarith only [hs_lo', hP_L, hL]
      rwa [hs, one_le_div hk_pos] at h1
    exact Real.log_le_log hk_pos hkn
  · have hsq := Real.sq_sqrt hL_pos.le
    have hsq_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have h1 : Real.log L ≤ 2 * Real.sqrt L := by
      have h2 := Real.log_le_sub_one_of_pos hsq_pos
      have h3 : Real.log L = 2 * Real.log (Real.sqrt L) := by
        rw [Real.log_sqrt hL_pos.le]; ring
      linarith only [h2, h3]
    have h4 : (10 : ℝ) ^ 55 ≤ Real.sqrt L := by
      refine Real.le_sqrt_of_sq_le ?_
      calc ((10 : ℝ) ^ 55) ^ 2 = 10 ^ 110 := by norm_num
        _ ≤ L := hL
    have h5 : (10 : ℝ) ^ 55 * Real.sqrt L ≤ L := by nlinarith only [h4, hsq, hsq_pos]
    rw [le_div_iff₀ (by norm_num)]
    linarith only [h1, h5, hsq_pos]
  · have h := Real.log_le_log ha_pos haL
    rw [Real.log_pow] at h
    exact_mod_cast h

/-- The residual vertex count is close to `n`. -/
lemma V3PairNum.w_lo {n k a M : ℕ} {q' L H s w : ℝ} (hN : V3PairNum n k q' L H s a M)
    (hw : (n : ℝ) - 2 * (a : ℝ) * (M : ℝ) ≤ w) : (n : ℝ) * (1 - 1 / L ^ 90) ≤ w := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hN.hL
  have hL2 : 2 ≤ L := le_trans (by norm_num) hN.hL
  refine le_trans ?_ hw
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hM : (M : ℝ) ≤ (n : ℝ) * (1 / L ^ 100) :=
    hN.hM.trans (mul_le_mul_of_nonneg_left hN.hexpH hn0)
  have h1 : 2 * (a : ℝ) * (M : ℝ) ≤ (L * L ^ 3) * ((n : ℝ) * (1 / L ^ 100)) :=
    mul_le_mul (mul_le_mul hL2 hN.haL (Nat.cast_nonneg a) hL_pos.le) hM (Nat.cast_nonneg M)
      (by positivity)
  have h2 : (L * L ^ 3) * ((n : ℝ) * (1 / L ^ 100)) = (n : ℝ) * (1 / L ^ 96) := by
    field_simp
  have h3 : 1 / L ^ 96 ≤ 1 / L ^ 90 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith only [hL2]) (by norm_num))
  have h4 := mul_le_mul_of_nonneg_left h3 hn0
  linarith only [h1, h2, h4]

lemma V3PairNum.w_pos {n k a M w : ℕ} {q' L H s : ℝ} (hN : V3PairNum n k q' L H s a M)
    (hw : (n : ℝ) - 2 * (a : ℝ) * (M : ℝ) ≤ (w : ℝ)) : 0 < w := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hN.hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hN.hL
  have h2 : (0 : ℝ) < (w : ℝ) := by
    refine lt_of_lt_of_le (mul_pos (lt_of_lt_of_le (by positivity) hN.hn) ?_) (hN.w_lo hw)
    have h2 : 1 / L ^ 90 ≤ 1 / 10 ^ 110 :=
      one_div_le_one_div_of_le (by norm_num) (hN.hL.trans (le_self_pow₀ hL1 (by norm_num)))
    have : (1 : ℝ) / 10 ^ 110 < 1 := by norm_num
    linarith only [h2, this]
  exact_mod_cast h2

/-- Data attached to the class sizes `t` of a coloring with rounded histogram `m`. -/
structure V3PairCls (n k : ℕ) (p : ℝ) {l : ℕ} (t : Fin l → ℕ) (m : ℕ → ℕ) : Prop where
  l_le : l ≤ k
  le : ∀ c, t c ≤ v3ACut n p - 2
  cnt : ∀ g : ℕ → ℝ, ∑ c, g (t c) = ∑ i ∈ Finset.range (v3ACut n p - 1), (m i : ℝ) * g i
  reg : isRegularHist n k p ((v3L n) ^ 3) (fun i => (m i : ℝ))
  F_le : (histPairCount (v3ACut n p) m : ℝ) ≤ (n : ℝ) * v3S0 n p
  tail : ∀ ε : ℝ, 0 < ε → 2 ≤ ε * v3H p → ε ≤ 1 →
    ∑ c ∈ Finset.univ.filter (fun c => (n : ℝ) / (k : ℝ) + ε * v3H p < (t c : ℝ)), (t c : ℝ)
      ≤ 12 * Real.sqrt (v3H p) * (n : ℝ) * Real.exp (-ε ^ 2 * v3H p / 16 + 12)

lemma v3PairCls_of_mem {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    {f : Fin (k - 𝒮.card) → Finset (Fin n)} (hf : f ∈ v3HC n k p 𝒮) :
    V3PairCls n k p (fun c => (f c).card) (v3Hist n k p 𝒮) := by
  have hs := v3Hist_spec hR h𝒮
  obtain ⟨-, -, -, hf4, hf5⟩ := (Finset.mem_filter.mp hf).2
  have ha3 : 3 ≤ v3ACut n p := by
    have h := (exists_twoLayerHist_all hR.hL36 hR.hp0 hR.hp1 hR.hH_lo24 hR.hH_hi hR.hL_n hR.hk1
        hR.hk_band).2.1
    omega
  have hsub : Finset.Icc (v3TwoLayerILo n k p) (v3ACut n p - 2) ⊆ Finset.range (v3ACut n p - 1) := by
    intro i hi
    have := (Finset.mem_Icc.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  have hcnt : ∀ g : ℕ → ℝ, ∑ c, g (f c).card
      = ∑ i ∈ Finset.range (v3ACut n p - 1), (v3Hist n k p 𝒮 i : ℝ) * g i := by
    intro g
    have h1 : ∑ c, g (f c).card = ∑ i ∈ Finset.Icc (v3TwoLayerILo n k p) (v3ACut n p - 2),
        (v3Hist n k p 𝒮 i : ℝ) * g i := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun c => (f c).card) fun c _ => hf4 c]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hf5 i hi, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
    rw [h1]
    refine Finset.sum_subset hsub fun i _ hi => ?_
    have h0 : v3Hist n k p 𝒮 i = 0 := by
      by_contra hne
      exact hi (Finset.mem_Icc.mpr (hs.supp i hne))
    rw [h0, Nat.cast_zero, zero_mul]
  refine ⟨Nat.sub_le _ _, fun c => (Finset.mem_Icc.mp (hf4 c)).2, hcnt, hs.reg,
    (v3HF_bounds hR h𝒮 h𝒮).1.2, fun ε hε hε2 hε1 => ?_⟩
  have h := twoLayerHist_upperTail_verts_le hR.hL36 hR.hp0 hR.hp1 hR.hH_lo24 hR.hH_hi hR.hL_n
    hR.hk1 hR.hk_band hε hε2 hε1 h𝒮 ⟨hs.supp, hs.sum_l, hs.sum_v, hs.floor⟩
  refine le_trans (le_of_eq ?_) h
  rw [Finset.sum_filter, hcnt fun i =>
    if (n : ℝ) / (k : ℝ) + ε * v3H p < (i : ℝ) then (i : ℝ) else 0, Finset.sum_filter]
  refine (Finset.sum_subset hsub fun i _ hi => ?_).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  · have h0 : v3Hist n k p 𝒮 i = 0 := by
      by_contra hne
      exact hi (Finset.mem_Icc.mpr (hs.supp i hne))
    rw [h0, Nat.cast_zero, zero_mul]
  · split_ifs
    · ring
    · ring

/-- The mixed cells contribute a factor `1 + o(1)`. -/
lemma pairs_mix_sum_le {n k l₂ w : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) {t₂ : Fin l₂ → ℕ} {m₂ : ℕ → ℕ}
    (ht₂ : V3PairCls n k p t₂ m₂) {μ : Type} [Fintype μ] {u : μ → ℕ}
    (hu : ∀ i, u i = v3ACut n p ∨ u i = v3ACut n p - 1)
    (hμ : Fintype.card μ ≤ v3TwoLayerMCap n p)
    (hw : (n : ℝ) - 2 * (v3ACut n p : ℝ) * (v3TwoLayerMCap n p : ℝ) ≤ (w : ℝ)) :
    ∑ m ∈ Fintype.piFinset fun x : μ × Fin l₂ => Finset.range (u x.1 + 1),
        pairsMixW (Real.exp q' - 1) u t₂ m / (w : ℝ) ^ (∑ x, m x)
      ≤ 1 + 1 / (v3L n) ^ 3 := by
  have hN := v3PairNum_of_reg hR hq'
  have hw90 := hN.w_lo hw
  have hov := (v3_twoLayer_overlap_sums hR.hL36 hR.hp0 hR.hp1 hR.hH_lo24 hR.hH_hi hR.hL_n hR.hk1
    hR.hk_band hq' (by have := hR.hL36; positivity)
    (pow_le_pow_right₀ (le_trans (by norm_num) hR.hL) (by norm_num)) ht₂.reg ht₂.reg).1
  set L := v3L n with hLdef
  set a := v3ACut n p with ha
  set z := Real.exp q' - 1 with hz
  have hL := hN.hL
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hN.hn
  have hz0 : 0 ≤ z := by linarith only [hz, Real.one_le_exp hN.hq0.le]
  have hw3 : (n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ (w : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hn_pos.le) hw90
    have h1 : L ^ (-(3 : ℝ)) = 1 / L ^ 3 := by
      rw [Real.rpow_neg hL_pos.le, one_div]; norm_cast
    have h2 : 1 / L ^ 90 ≤ 1 / L ^ 3 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
    linarith only [h1, h2]
  have hw_pos : (0 : ℝ) < (w : ℝ) := by
    refine lt_of_lt_of_le (mul_pos hn_pos ?_) hw90
    have h2 : 1 / L ^ 90 ≤ 1 / 10 ^ 110 :=
      one_div_le_one_div_of_le (by norm_num) (hL.trans (le_self_pow₀ hL1 (by norm_num)))
    have : (1 : ℝ) / 10 ^ 110 < 1 := by norm_num
    linarith only [h2, this]
  set Y : μ × Fin l₂ → ℕ → ℝ := fun x h =>
    overlapCoeff z h * ((u x.1).choose h : ℝ) * ((t₂ x.2).descFactorial h : ℝ) / (w : ℝ) ^ h with hY
  have hY0 : ∀ x h, 0 ≤ Y x h := fun x h => div_nonneg (mul_nonneg (mul_nonneg
    (overlapCoeff_nonneg hz0 h) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by positivity)
  have hterm : ∀ m : μ × Fin l₂ → ℕ, pairsMixW z u t₂ m / (w : ℝ) ^ (∑ x, m x) = ∏ x, Y x (m x) := by
    intro m
    simp only [hY]
    rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_div_distrib]
    rfl
  rw [Finset.sum_congr rfl fun m _ => hterm m,
    ← Finset.prod_univ_sum (t := fun x : μ × Fin l₂ => Finset.range (u x.1 + 1)) (f := Y)]
  have hrow : ∀ x : μ × Fin l₂, ∑ h ∈ Finset.range (u x.1 + 1), Y x h
      ≤ 1 + ∑ h ∈ Finset.Icc 2 (a - 2), Y x h := by
    intro x
    have h0 : Y x 0 = 1 := by simp [hY, overlapCoeff_zero]
    have h1 : ∑ h ∈ Finset.range (u x.1 + 1), Y x h
        = ∑ h ∈ (Finset.range (u x.1 + 1)).filter (fun h => h ∈ insert 0 (Finset.Icc 2 (a - 2))),
            Y x h := by
      refine (Finset.sum_filter_of_ne fun h _ hne => ?_).symm
      by_contra hnot
      refine hne ?_
      simp only [Finset.mem_insert, Finset.mem_Icc, not_or, not_and, not_le] at hnot
      rcases Nat.lt_or_ge h 2 with h2 | h2
      · have h3 : h = 1 := by omega
        simp [hY, h3, overlapCoeff_one]
      · have h3 := hnot.2 h2
        have h4 : t₂ x.2 < h := lt_of_le_of_lt (ht₂.le x.2) h3
        simp [hY, Nat.descFactorial_eq_zero_iff_lt.mpr h4]
    rw [h1, ← h0, ← Finset.sum_insert (f := Y x) (a := 0) (s := Finset.Icc 2 (a - 2)) (by simp)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => (Finset.mem_filter.mp hh).2)
      fun h _ _ => hY0 x h
  have hrowi : ∀ i : μ, ∑ c, ∑ h ∈ Finset.Icc 2 (a - 2), Y (i, c) h ≤ L ^ 20 / (n : ℝ) := by
    intro i
    refine le_trans (le_of_eq ?_) (hov (u i) (hu i) (w : ℝ) hw3)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hpsi : histPsi a (fun i => (m₂ i : ℝ)) h = ∑ c, ((t₂ c).choose h : ℝ) :=
      (ht₂.cnt fun i => (i.choose h : ℝ)).symm
    rw [hpsi, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hd : ((t₂ c).descFactorial h : ℝ) = (h.factorial : ℝ) * ((t₂ c).choose h : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose _ _
    simp only [hY]
    rw [hd]; ring
  have hexp : ∏ x : μ × Fin l₂, ∑ h ∈ Finset.range (u x.1 + 1), Y x h ≤ Real.exp (1 / L ^ 80) := by
    calc ∏ x : μ × Fin l₂, ∑ h ∈ Finset.range (u x.1 + 1), Y x h
        ≤ ∏ x : μ × Fin l₂, Real.exp (∑ h ∈ Finset.Icc 2 (a - 2), Y x h) := by
          refine Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun h _ => hY0 x h) fun x _ => ?_
          refine (hrow x).trans ?_
          rw [add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp (∑ i : μ, ∑ c, ∑ h ∈ Finset.Icc 2 (a - 2), Y (i, c) h) := by
          rw [← Real.exp_sum, Fintype.sum_prod_type]
      _ ≤ Real.exp (1 / L ^ 80) := by
          refine Real.exp_le_exp.mpr ((Finset.sum_le_sum fun i _ => hrowi i).trans ?_)
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have h1 : (Fintype.card μ : ℝ) ≤ (n : ℝ) * (1 / L ^ 100) :=
            (Nat.cast_le.mpr hμ).trans (hN.hM.trans (mul_le_mul_of_nonneg_left hN.hexpH hn_pos.le))
          refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
          field_simp
  refine hexp.trans ?_
  have h80 : 1 / L ^ 80 ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    exact le_trans (le_trans (by norm_num) hL) (le_self_pow₀ hL1 (by norm_num))
  have h80' : 0 ≤ 1 / L ^ 80 := by positivity
  refine (Real.exp_bound_div_one_sub_of_interval h80' (lt_of_le_of_lt h80 (by norm_num))).trans ?_
  have h3 : 2 * (1 / L ^ 80) ≤ 1 / L ^ 3 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc 2 * L ^ 3 ≤ L * L ^ 3 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) hL) (by positivity)
      _ = L ^ 4 := by ring
      _ ≤ L ^ 80 := pow_le_pow_right₀ hL1 (by norm_num)
  rw [div_le_iff₀ (by linarith only [h80])]
  nlinarith only [h3, h80, h80']

/-! ### Part 5: Lists of large ordinary cells -/

/-- Comparison of the falling factorial and the main exponent for short lists. -/
lemma pairs_small_factor_le {n w g : ℕ} {L E : ℝ} (hL : (10 : ℝ) ^ 110 ≤ L)
    (hn : L ^ 38 ≤ (n : ℝ)) (hw : (n : ℝ) * (1 - 1 / L ^ 90) ≤ (w : ℝ)) (hwn : w ≤ n)
    (hg : (g : ℝ) ≤ (n : ℝ) / (100 * L)) (hE0 : 0 ≤ E) (hE : E ≤ 16 * L ^ 3 * (n : ℝ) ^ 2) :
    1 / (w.descFactorial g : ℝ) * Real.exp (E / ((w : ℝ) - (g : ℝ)) ^ 2)
      ≤ Real.exp (E / (n : ℝ) ^ 2 + 1 / L ^ 80) * (Real.exp (1 / (30 * L)) / (n : ℝ)) ^ g := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
  set θ := 1 / L ^ 90 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθL : θ * L ^ 5 ≤ 1 / 10 ^ 110 := by
    have h1 : θ * L ^ 5 = 1 / L ^ 85 := by rw [hθ]; field_simp
    rw [h1]
    exact one_div_le_one_div_of_le (by norm_num) (hL.trans (le_self_pow₀ hL1 (by norm_num)))
  have hL5 : L ≤ L ^ 5 := le_self_pow₀ hL1 (by norm_num)
  have hL5' : 1 ≤ L ^ 5 := one_le_pow₀ hL1
  have hθ1 : θ ≤ 1 / 10 ^ 110 := by
    have := mul_le_mul_of_nonneg_left hL5' hθ0.le
    linarith only [this, hθL]
  have hw9 : 99 / 100 * (n : ℝ) ≤ (w : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hθ1 hn_pos.le
    linarith only [h1, hw, hn_pos]
  have hw_pos : (0 : ℝ) < (w : ℝ) := by linarith only [hw9, hn_pos]
  have hgL : (g : ℝ) * (100 * L) ≤ (n : ℝ) := (le_div_iff₀ (by positivity)).mp hg
  have hg1 : 100 * (g : ℝ) ≤ (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hL1 hg0
    linarith only [this, hgL]
  have h2g : 2 * g ≤ w := by
    have : 2 * (g : ℝ) ≤ (w : ℝ) := by linarith only [hg1, hw9, hg0]
    exact_mod_cast this
  have hdf := descFactorial_ge_pow_mul_exp_neg_sq h2g
  have hdf_pos : (0 : ℝ) < (w : ℝ) ^ g * Real.exp (-2 * (g : ℝ) ^ 2 / (w : ℝ)) := by positivity
  -- the three losses
  have hloss1 : 2 * (g : ℝ) ^ 2 / (w : ℝ) ≤ (g : ℝ) * (1 / (49 * L)) := by
    rw [div_le_iff₀ hw_pos]
    have e : (g : ℝ) * (1 / (49 * L)) * (w : ℝ) = (g : ℝ) * ((w : ℝ) / (49 * L)) := by ring
    rw [e, show 2 * (g : ℝ) ^ 2 = (g : ℝ) * (2 * (g : ℝ)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hg0
    rw [le_div_iff₀ (by positivity)]
    linarith only [hgL, hw9, hn_pos]
  have hloss2 : (1 / (n : ℝ)) ^ g * Real.exp (-(2 * θ * (g : ℝ))) ≤ (1 / (n : ℝ)) ^ g ∧
      (1 / (w : ℝ)) ^ g ≤ (1 / (n : ℝ)) ^ g * Real.exp (2 * θ * (g : ℝ)) := by
    refine ⟨mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity))), ?_⟩
    have h1 : 1 / (w : ℝ) ≤ 1 / (n : ℝ) * Real.exp (2 * θ) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hw_pos hn_pos, one_mul]
      have h2 : 1 + 2 * θ ≤ Real.exp (2 * θ) := by linarith only [Real.add_one_le_exp (2 * θ)]
      have h3 : (n : ℝ) ≤ (1 + 2 * θ) * ((n : ℝ) * (1 - θ)) := by
        have : 0 ≤ (n : ℝ) * θ * (1 - 2 * θ) := by
          refine mul_nonneg (mul_nonneg hn_pos.le hθ0.le) ?_
          have : (1 : ℝ) / 10 ^ 110 ≤ 1 / 2 := by norm_num
          linarith only [this, hθ1]
        linarith only [this]
      exact h3.trans (mul_le_mul h2 hw (by
        have : (1 : ℝ) / 10 ^ 110 ≤ 1 / 2 := by norm_num
        exact mul_nonneg hn_pos.le (by linarith only [this, hθ1])) (Real.exp_pos _).le)
    calc (1 / (w : ℝ)) ^ g ≤ (1 / (n : ℝ) * Real.exp (2 * θ)) ^ g :=
          pow_le_pow_left₀ (by positivity) h1 g
      _ = (1 / (n : ℝ)) ^ g * Real.exp (2 * θ * (g : ℝ)) := by
          rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
  set r := (n : ℝ) - ((w : ℝ) - (g : ℝ)) with hr
  have hr0 : 0 ≤ r := by
    have : (w : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hwn
    linarith only [this, hg0, hr]
  have hr1 : r ≤ (n : ℝ) * θ + (g : ℝ) := by linarith only [hw, hr]
  have hr2 : r ≤ (n : ℝ) / 10 := by linarith only [hr, hw9, hg1, hn_pos]
  have hloss3 : E / ((w : ℝ) - (g : ℝ)) ^ 2 ≤ E / (n : ℝ) ^ 2 + 48 * L ^ 3 * (r / (n : ℝ)) := by
    have hwg : (w : ℝ) - (g : ℝ) = (n : ℝ) - r := by rw [hr]; ring
    have hnr : 0 < (n : ℝ) - r := by linarith only [hr2, hn_pos]
    rw [hwg, div_le_iff₀ (by positivity)]
    have hx : 0 ≤ r / (n : ℝ) := by positivity
    have hx1 : r / (n : ℝ) ≤ 1 / 10 := by
      rw [div_le_iff₀ hn_pos]; linarith only [hr2]
    set x := r / (n : ℝ) with hxdef
    have hrx : r = (n : ℝ) * x := by rw [hxdef]; field_simp
    set e₀ := E / (n : ℝ) ^ 2 with he₀
    have hEe : E = e₀ * (n : ℝ) ^ 2 := by rw [he₀]; field_simp
    have he0 : 0 ≤ e₀ := by positivity
    have he1 : e₀ ≤ 16 * L ^ 3 := by
      rw [he₀, div_le_iff₀ (by positivity)]; exact hE
    rw [hEe, hrx]
    have hfac : (e₀ + 48 * L ^ 3 * x) * ((n : ℝ) - (n : ℝ) * x) ^ 2
        = ((e₀ + 48 * L ^ 3 * x) * (1 - x) ^ 2) * (n : ℝ) ^ 2 := by ring
    rw [hfac]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (3 * e₀ * x) ≤ 48 * L ^ 3 * x := by
      have := mul_le_mul_of_nonneg_right he1 hx
      linarith only [this]
    have h2 : (e₀ + 3 * e₀ * x) * (1 - x) ^ 2 ≤ (e₀ + 48 * L ^ 3 * x) * (1 - x) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [h1]) (sq_nonneg _)
    have h3 : e₀ ≤ (e₀ + 3 * e₀ * x) * (1 - x) ^ 2 := by
      have h4 : 0 ≤ e₀ * (x * (1 - 5 * x + 3 * x ^ 2)) := by
        refine mul_nonneg he0 (mul_nonneg hx ?_)
        nlinarith only [hx1, sq_nonneg x]
      linarith only [h4]
    exact h3.trans h2
  have hloss3' : 48 * L ^ 3 * (r / (n : ℝ)) ≤ 48 * L ^ 3 * θ + (g : ℝ) * (1 / (10 ^ 10 * L)) := by
    have h1 : r / (n : ℝ) ≤ θ + (g : ℝ) / (n : ℝ) := by
      rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']
      linarith only [hr1]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 48 * L ^ 3 by positivity)
    have h3 : 48 * L ^ 3 * ((g : ℝ) / (n : ℝ)) ≤ (g : ℝ) * (1 / (10 ^ 10 * L)) := by
      rw [show 48 * L ^ 3 * ((g : ℝ) / (n : ℝ)) = (g : ℝ) * (48 * L ^ 3 / (n : ℝ)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hg0
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have h5 : (10 : ℝ) ^ 110 * L ^ 4 ≤ L ^ 38 := by
        calc (10 : ℝ) ^ 110 * L ^ 4 ≤ L * L ^ 4 := mul_le_mul_of_nonneg_right hL (by positivity)
          _ = L ^ 5 := by ring
          _ ≤ L ^ 38 := pow_le_pow_right₀ hL1 (by norm_num)
      have h6 : 0 < L ^ 4 := by positivity
      linarith only [h5, h6, hn]
    linarith only [h2, h3]
  have hc80 : 48 * L ^ 3 * θ ≤ 1 / L ^ 80 := by
    have h1 : 1 / L ^ 80 = θ * L ^ 10 := by rw [hθ]; field_simp
    rw [h1, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hθ0.le
    calc 48 * L ^ 3 ≤ L * L ^ 3 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) hL) (by positivity)
      _ = L ^ 4 := by ring
      _ ≤ L ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
  have h2θ : 2 * θ ≤ 1 / (10 ^ 10 * L) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hL5 hθ0.le
    have h2 : (2 : ℝ) * 10 ^ 10 * (1 / 10 ^ 110) ≤ 1 := by norm_num
    linarith only [h1, h2, hθL]
  have hinv : 1 / (w.descFactorial g : ℝ)
      ≤ (1 / (w : ℝ)) ^ g * Real.exp (2 * (g : ℝ) ^ 2 / (w : ℝ)) := by
    refine (one_div_le_one_div_of_le hdf_pos hdf).trans (le_of_eq ?_)
    have e1 : -2 * (g : ℝ) ^ 2 / (w : ℝ) = -(2 * (g : ℝ) ^ 2 / (w : ℝ)) := by ring
    rw [one_div, mul_inv, e1, Real.exp_neg, inv_inv, one_div, inv_pow]
  calc 1 / (w.descFactorial g : ℝ) * Real.exp (E / ((w : ℝ) - (g : ℝ)) ^ 2)
      ≤ ((1 / (w : ℝ)) ^ g * Real.exp (2 * (g : ℝ) ^ 2 / (w : ℝ)))
          * Real.exp (E / (n : ℝ) ^ 2 + (48 * L ^ 3 * θ + (g : ℝ) * (1 / (10 ^ 10 * L)))) :=
        mul_le_mul hinv (Real.exp_le_exp.mpr (hloss3.trans (by linarith only [hloss3'])))
          (Real.exp_pos _).le (by positivity)
    _ ≤ (((1 / (n : ℝ)) ^ g * Real.exp (2 * θ * (g : ℝ))) * Real.exp ((g : ℝ) * (1 / (49 * L))))
          * Real.exp (E / (n : ℝ) ^ 2 + (1 / L ^ 80 + (g : ℝ) * (1 / (10 ^ 10 * L)))) := by
        refine mul_le_mul (mul_le_mul hloss2.2 (Real.exp_le_exp.mpr hloss1) (Real.exp_pos _).le
          (by positivity)) (Real.exp_le_exp.mpr (by linarith only [hc80])) (Real.exp_pos _).le
          (by positivity)
    _ = Real.exp (E / (n : ℝ) ^ 2 + 1 / L ^ 80) * ((1 / (n : ℝ)) ^ g
          * Real.exp (2 * θ * (g : ℝ) + (g : ℝ) * (1 / (49 * L)) + (g : ℝ) * (1 / (10 ^ 10 * L)))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.exp (E / (n : ℝ) ^ 2 + 1 / L ^ 80) * ((1 / (n : ℝ)) ^ g
          * Real.exp ((g : ℝ) * (1 / (30 * L)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (by positivity)) (Real.exp_pos _).le
        have h1 := mul_le_mul_of_nonneg_right h2θ hg0
        have h2 : 1 / (10 ^ 10 * L) + 1 / (49 * L) + 1 / (10 ^ 10 * L) ≤ 1 / (30 * L) := by
          have e1 : 1 / (10 ^ 10 * L) = 1 / 10 ^ 10 * (1 / L) := by field_simp
          have e2 : 1 / (49 * L) = 1 / 49 * (1 / L) := by field_simp
          have e3 : 1 / (30 * L) = 1 / 30 * (1 / L) := by field_simp
          have h0 : 0 < 1 / L := by positivity
          rw [e1, e2, e3]
          linarith only [h0]
        have h3 := mul_le_mul_of_nonneg_left h2 hg0
        linarith only [h1, h3]
    _ = Real.exp (E / (n : ℝ) ^ 2 + 1 / L ^ 80) * (Real.exp (1 / (30 * L)) / (n : ℝ)) ^ g := by
        rw [Real.exp_natCast_mul, ← mul_pow]
        congr 2
        ring

/-- The sum over all single large ordinary cells is tiny. -/
lemma pairs_small_cell_sum_le {n k l₁ l₂ : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ}
    {m₁ m₂ : ℕ → ℕ} (ht₁ : V3PairCls n k p t₁ m₁) (ht₂ : V3PairCls n k p t₂ m₂) :
    ∑ x : Fin l₁ × Fin l₂, ∑ h ∈ (Finset.range (v3ACut n p - 1)).filter
        (fun h : ℕ => (85 / 100 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ (h : ℝ)),
        Real.exp (q' * (h.choose 2 : ℝ)) * ((t₁ x.1).choose h : ℝ) * ((t₂ x.2).descFactorial h : ℝ)
          * (Real.exp (1 / (30 * v3L n)) / (n : ℝ)) ^ h
      ≤ 1 / (v3L n) ^ 10 := by
  have hN := v3PairNum_of_reg hR hq'
  have hov := (v3_twoLayer_overlap_sums hR.hL36 hR.hp0 hR.hp1 hR.hH_lo24 hR.hH_hi hR.hL_n hR.hk1
    hR.hk_band hq' (by have := hR.hL36; positivity)
    (pow_le_pow_right₀ (le_trans (by norm_num) hR.hL) (by norm_num)) ht₁.reg ht₂.reg).2.1
  have hloc := (v3ACut_location_bounds (le_trans (by norm_num) hR.hL) hR.hp0 hR.hp1
    ((le_max_right _ _).trans hR.hH_lo)
    (by linarith only [hR.hH_hi, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 110) hR.hL])
    hR.hL_n).2.2.2.1.2.2
  have hp1 : p < 1 := lt_of_le_of_lt hR.hp1 (by norm_num)
  have hqabs := (abs_le.mp hq').2
  have hT : v3TwoLayerT n p = (n : ℝ) * Real.exp (-2 * v3H p) / (v3L n * (v3H p) ^ (3 / 2 : ℝ)) := rfl
  set L := v3L n with hLdef
  set H := v3H p with hHdef
  set s := (n : ℝ) / (k : ℝ) with hs
  set a := v3ACut n p with ha
  set T := v3TwoLayerT n p with hTdef
  have hL := hN.hL
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  have hH_pos : 0 < H := lt_of_lt_of_le (by norm_num) hN.hH
  have hH1 : 1 ≤ H := le_trans (by norm_num) hN.hH
  have hP_L : (10 : ℝ) ^ 100 * L ≤ H * L := mul_le_mul_of_nonneg_right hN.hH hL_pos.le
  have hP_H : (10 : ℝ) ^ 110 * H ≤ H * L := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN.hL hH_pos.le
  have hs_pos : 0 < s := by linarith only [hN.hs_lo, hP_L, hL_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hN.hn
  set LH : Finset ℕ := (Finset.range (a - 1)).filter
        (fun h : ℕ => (85 / 100 : ℝ) * s ≤ (h : ℝ)) with hLH
  have hexp1 : 1 / Real.exp (-v3q p) = Real.exp (v3q p) := by rw [Real.exp_neg, one_div, inv_inv]
  have h1p : Real.exp (-v3q p) = 1 - p := by
    unfold v3q; rw [neg_neg, Real.exp_log (by linarith only [hp1])]
  -- the factor of one cell
  have hcell : ∀ h ∈ LH, Real.exp (q' * (h.choose 2 : ℝ)) * (h.factorial : ℝ)
      * (Real.exp (1 / (30 * L)) / (n : ℝ)) ^ h ≤ 2 * Real.exp (H / 10) / v3Mu n p h := by
    intro h hh
    obtain ⟨hh1, hh2⟩ := Finset.mem_filter.mp hh
    have hha : h ≤ a := by have := Finset.mem_range.mp hh1; omega
    have hhaR : (h : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hha
    have hhn : h ≤ n := by
      have h1 : (h : ℝ) ≤ (n : ℝ) := hhaR.trans (hN.haL.trans
        ((pow_le_pow_right₀ hL1 (by norm_num)).trans hN.hn))
      exact_mod_cast h1
    have hch : (0 : ℝ) < (n.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hhn)
    have hfac : (0 : ℝ) < (h.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos h)
    have hmu : v3Mu n p h = (n.choose h : ℝ) * Real.exp (-(v3q p * (h.choose 2 : ℝ))) := by
      unfold v3Mu
      rw [← h1p, ← Real.exp_natCast_mul]; ring_nf
    have hchle : (n.choose h : ℝ) * (h.factorial : ℝ) ≤ (n : ℝ) ^ h := by
      have := choose_le_pow_div_factorial n h
      rwa [le_div_iff₀ hfac] at this
    have hc2 : (h.choose 2 : ℝ) ≤ L ^ 6 := by
      have h1 : (h.choose 2 : ℝ) ≤ (h : ℝ) ^ 2 := by
        exact_mod_cast Nat.choose_le_pow h 2
      refine h1.trans ?_
      calc (h : ℝ) ^ 2 ≤ (L ^ 3) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg h) (hhaR.trans hN.haL) 2
        _ = L ^ 6 := by ring
    have he1 : Real.exp (q' * (h.choose 2 : ℝ)) ≤ 2 * Real.exp (v3q p * (h.choose 2 : ℝ)) := by
      have h1 : (q' - v3q p) * (h.choose 2 : ℝ) ≤ 1 / 2 := by
        have h2 : (q' - v3q p) * (h.choose 2 : ℝ) ≤ L ^ 10 / (n : ℝ) * L ^ 6 :=
          mul_le_mul hqabs hc2 (Nat.cast_nonneg _) (by positivity)
        refine h2.trans ?_
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hn_pos (by norm_num), one_mul]
        calc L ^ 10 * L ^ 6 * 2 = 2 * L ^ 16 := by ring
          _ ≤ L * L ^ 16 := mul_le_mul_of_nonneg_right (le_trans (by norm_num) hL) (by positivity)
          _ = L ^ 17 := by ring
          _ ≤ L ^ 38 := pow_le_pow_right₀ hL1 (by norm_num)
          _ ≤ (n : ℝ) := hN.hn
      have h2 : Real.exp ((q' - v3q p) * (h.choose 2 : ℝ)) ≤ 2 := by
        refine (Real.exp_le_exp.mpr h1).trans ?_
        have h3 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
        exact h3.trans (by norm_num)
      calc Real.exp (q' * (h.choose 2 : ℝ))
          = Real.exp ((q' - v3q p) * (h.choose 2 : ℝ)) * Real.exp (v3q p * (h.choose 2 : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have he2 : Real.exp (1 / (30 * L)) ^ h ≤ Real.exp (H / 10) := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith only [hhaR, hN.ha_hi, hN.hs_hi, hP_H, hH_pos]
    rw [hmu, div_pow, le_div_iff₀ (mul_pos hch (Real.exp_pos _))]
    have hee : Real.exp (v3q p * (h.choose 2 : ℝ)) * Real.exp (-(v3q p * (h.choose 2 : ℝ))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp (q' * (h.choose 2 : ℝ)) * (h.factorial : ℝ)
          * (Real.exp (1 / (30 * L)) ^ h / (n : ℝ) ^ h)
          * ((n.choose h : ℝ) * Real.exp (-(v3q p * (h.choose 2 : ℝ))))
        = Real.exp (q' * (h.choose 2 : ℝ)) * Real.exp (1 / (30 * L)) ^ h
            * Real.exp (-(v3q p * (h.choose 2 : ℝ)))
            * (((n.choose h : ℝ) * (h.factorial : ℝ)) / (n : ℝ) ^ h) := by ring
      _ ≤ (2 * Real.exp (v3q p * (h.choose 2 : ℝ))) * Real.exp (H / 10)
            * Real.exp (-(v3q p * (h.choose 2 : ℝ))) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul he1 he2 (by positivity)
            (by positivity)) (Real.exp_pos _).le) ?_ (by positivity) (by positivity)
          rw [div_le_one (by positivity)]; exact hchle
      _ = 2 * Real.exp (H / 10) * (Real.exp (v3q p * (h.choose 2 : ℝ))
            * Real.exp (-(v3q p * (h.choose 2 : ℝ)))) := by ring
      _ = 2 * Real.exp (H / 10) := by rw [hee, mul_one]
  have hpsi : ∀ {l : ℕ} {t : Fin l → ℕ} {m : ℕ → ℕ}, V3PairCls n k p t m → ∀ h,
      ∑ c, ((t c).choose h : ℝ) = histPsi a (fun i => (m i : ℝ)) h := fun ht h =>
    ht.cnt fun i => (i.choose h : ℝ)
  have hmain : ∑ x : Fin l₁ × Fin l₂, ∑ h ∈ LH,
        Real.exp (q' * (h.choose 2 : ℝ)) * ((t₁ x.1).choose h : ℝ) * ((t₂ x.2).descFactorial h : ℝ)
          * (Real.exp (1 / (30 * L)) / (n : ℝ)) ^ h
      ≤ 2 * Real.exp (H / 10) * ∑ h ∈ LH, histPsi a (fun i => (m₁ i : ℝ)) h
          * histPsi a (fun i => (m₂ i : ℝ)) h / v3Mu n p h := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    have e1 : ∑ x : Fin l₁ × Fin l₂, Real.exp (q' * (h.choose 2 : ℝ)) * ((t₁ x.1).choose h : ℝ)
          * ((t₂ x.2).descFactorial h : ℝ) * (Real.exp (1 / (30 * L)) / (n : ℝ)) ^ h
        = Real.exp (q' * (h.choose 2 : ℝ)) * (h.factorial : ℝ)
            * (Real.exp (1 / (30 * L)) / (n : ℝ)) ^ h
            * (histPsi a (fun i => (m₁ i : ℝ)) h * histPsi a (fun i => (m₂ i : ℝ)) h) := by
      rw [← hpsi ht₁ h, ← hpsi ht₂ h, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hd : ((t₂ c).descFactorial h : ℝ) = (h.factorial : ℝ) * ((t₂ c).choose h : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose _ _
      rw [hd]; ring
    rw [e1]
    have hnn : 0 ≤ histPsi a (fun i => (m₁ i : ℝ)) h * histPsi a (fun i => (m₂ i : ℝ)) h :=
      mul_nonneg (histPsi_nonneg a (fun i => Nat.cast_nonneg _) h)
        (histPsi_nonneg a (fun i => Nat.cast_nonneg _) h)
    refine (mul_le_mul_of_nonneg_right (hcell h hh) hnn).trans (le_of_eq ?_)
    ring
  refine hmain.trans ((mul_le_mul_of_nonneg_left hov (by positivity)).trans ?_)
  -- numerics
  have hL6pos : (0 : ℝ) < (n : ℝ) ^ 2 / L ^ 6 := by positivity
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hTle : T ≤ (n : ℝ) * Real.exp (-2 * H) := by
    rw [hT]
    refine div_le_self (by positivity) ?_
    have : 1 ≤ H ^ (3 / 2 : ℝ) := Real.one_le_rpow hH1 (by norm_num)
    exact one_le_mul_of_one_le_of_one_le hL1 this
  have hT2 : T ^ 2 / v3Mu n p (a - 2) ≤ L ^ 6 * Real.exp (-4 * H) := by
    have h1 : T ^ 2 ≤ (n : ℝ) ^ 2 * Real.exp (-4 * H) := by
      calc T ^ 2 ≤ ((n : ℝ) * Real.exp (-2 * H)) ^ 2 := pow_le_pow_left₀ hT0 hTle 2
        _ = (n : ℝ) ^ 2 * Real.exp (-4 * H) := by
            rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
    calc T ^ 2 / v3Mu n p (a - 2) ≤ ((n : ℝ) ^ 2 * Real.exp (-4 * H)) / ((n : ℝ) ^ 2 / L ^ 6) :=
          div_le_div₀ (by positivity) h1 hL6pos hloc
      _ = L ^ 6 * Real.exp (-4 * H) := by field_simp
  have hLexp : ∀ j : ℕ, L ^ j ≤ Real.exp ((j : ℝ) * (H / 100)) := by
    intro j
    rw [Real.exp_natCast_mul]
    refine pow_le_pow_left₀ hL_pos.le ?_ j
    rw [← Real.log_le_iff_le_exp hL_pos]
    linarith only [hN.hHlog]
  have h1013 : (10 : ℝ) ^ 13 ≤ Real.exp H := by
    have h1 := Real.add_one_le_exp H
    have h2 : (10 : ℝ) ^ 13 ≤ 10 ^ 100 := by norm_num
    linarith only [h1, h2, hN.hH]
  have hs4 : Real.exp (-s / 4) ≤ Real.exp (-2 * H) := by
    refine Real.exp_le_exp.mpr ?_
    linarith only [hN.hs_lo, hP_H, hH_pos]
  have h6 : L ^ 6 ≤ Real.exp (H / 10) := (hLexp 6).trans
    (Real.exp_le_exp.mpr (by push_cast; linarith only [hH_pos]))
  have hA : (10 : ℝ) ^ 13 * T ^ 2 / v3Mu n p (a - 2) ≤ Real.exp (-2 * H) := by
    calc (10 : ℝ) ^ 13 * T ^ 2 / v3Mu n p (a - 2) = (10 : ℝ) ^ 13 * (T ^ 2 / v3Mu n p (a - 2)) := by
          rw [mul_div_assoc]
      _ ≤ Real.exp H * (Real.exp (H / 10) * Real.exp (-4 * H)) :=
          mul_le_mul h1013 (hT2.trans (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le))
            (by have := lt_of_lt_of_le hL6pos hloc; positivity) (Real.exp_pos _).le
      _ = Real.exp (H + (H / 10 + -4 * H)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-2 * H) := Real.exp_le_exp.mpr (by linarith only [hH_pos])
  have h4e : 4 ≤ Real.exp (H / 10) := by
    have h1 := Real.add_one_le_exp (H / 10)
    have h2 : (40 : ℝ) ≤ 10 ^ 100 := by norm_num
    linarith only [h1, h2, hN.hH]
  calc 2 * Real.exp (H / 10) * ((10 : ℝ) ^ 13 * T ^ 2 / v3Mu n p (a - 2) + Real.exp (-s / 4))
      ≤ 2 * Real.exp (H / 10) * (Real.exp (-2 * H) + Real.exp (-2 * H)) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hs4) (by positivity)
    _ = 4 * (Real.exp (H / 10) * Real.exp (-2 * H)) := by ring
    _ ≤ Real.exp (H / 10) * (Real.exp (H / 10) * Real.exp (-2 * H)) :=
        mul_le_mul_of_nonneg_right h4e (by positivity)
    _ = Real.exp (H / 10 + (H / 10 + -2 * H)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-H) := Real.exp_le_exp.mpr (by linarith only [hH_pos])
    _ ≤ 1 / L ^ 100 := hN.hexpH
    _ ≤ 1 / L ^ 10 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hL1 (by norm_num))

/-- Lists of total size at most `n / (100 L)`, including the empty list. -/
lemma pairs_list_small_le {n k l₁ l₂ w : ℕ} {p q' E : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ}
    {m₁ m₂ : ℕ → ℕ} (ht₁ : V3PairCls n k p t₁ m₁) (ht₂ : V3PairCls n k p t₂ m₂)
    (hw : (n : ℝ) - 2 * (v3ACut n p : ℝ) * (v3TwoLayerMCap n p : ℝ) ≤ (w : ℝ)) (hwn : w ≤ n)
    (hE0 : 0 ≤ E) (hE : E ≤ 16 * (v3L n) ^ 3 * (n : ℝ) ^ 2) {B : ℝ} :
    ∑ g ∈ (pairsLists l₂ ((n : ℝ) / (k : ℝ)) B t₁).filter
          (fun g => ((∑ x, g x : ℕ) : ℝ) ≤ (n : ℝ) / (100 * v3L n)),
        pairsListW q' t₁ t₂ g / (w.descFactorial (∑ x, g x) : ℝ)
          * Real.exp (E / ((w : ℝ) - ((∑ x, g x : ℕ) : ℝ)) ^ 2)
      ≤ (1 + 1 / (v3L n) ^ 3) * Real.exp (E / (n : ℝ) ^ 2) := by
  have hN := v3PairNum_of_reg hR hq'
  have hL := hN.hL
  have hw90 := hN.w_lo hw
  set L := v3L n with hLdef
  set s := (n : ℝ) / (k : ℝ) with hs
  set a := v3ACut n p with ha
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  have hP_L : (10 : ℝ) ^ 100 * L ≤ v3H p * L := mul_le_mul_of_nonneg_right hN.hH hL_pos.le
  have hs_pos : 0 < s := by linarith only [hN.hs_lo, hP_L, hL_pos]
  have ha3 : 3 ≤ a := by
    have : (3 : ℝ) ≤ (a : ℝ) := by
      have h1 : (3 : ℝ) ≤ 10 ^ 100 := by norm_num
      linarith only [hN.ha_lo, hN.hH, hs_pos, h1]
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hN.hn
  set LH : Finset ℕ := (Finset.range (a - 1)).filter
        (fun h : ℕ => (85 / 100 : ℝ) * s ≤ (h : ℝ)) with hLH
  set Y : Fin l₁ × Fin l₂ → ℕ → ℝ := fun x h =>
    Real.exp (q' * (h.choose 2 : ℝ)) * ((t₁ x.1).choose h : ℝ) * ((t₂ x.2).descFactorial h : ℝ)
          * (Real.exp (1 / (30 * L)) / (n : ℝ)) ^ h with hY
  have hY0 : ∀ x h, 0 ≤ Y x h := fun x h => by positivity
  have hYz : ∀ x, Y x 0 = 1 := fun x => by simp [hY]
  have hS := pairs_small_cell_sum_le hR hq' ht₁ ht₂
  set K := Real.exp (E / (n : ℝ) ^ 2 + 1 / L ^ 80)
  have hterm : ∀ g ∈ (pairsLists l₂ s B t₁).filter
          (fun g => ((∑ x, g x : ℕ) : ℝ) ≤ (n : ℝ) / (100 * L)),
        pairsListW q' t₁ t₂ g / (w.descFactorial (∑ x, g x) : ℝ)
          * Real.exp (E / ((w : ℝ) - ((∑ x, g x : ℕ) : ℝ)) ^ 2) ≤ K * ∏ x, Y x (g x) := by
    intro g hg
    have h1 := pairs_small_factor_le hL hN.hn hw90 hwn (Finset.mem_filter.mp hg).2 hE0 hE
    have h2 := mul_le_mul_of_nonneg_left h1 (pairsListW_nonneg q' t₁ t₂ g)
    calc pairsListW q' t₁ t₂ g / (w.descFactorial (∑ x, g x) : ℝ)
          * Real.exp (E / ((w : ℝ) - ((∑ x, g x : ℕ) : ℝ)) ^ 2)
        = pairsListW q' t₁ t₂ g * (1 / (w.descFactorial (∑ x, g x) : ℝ)
          * Real.exp (E / ((w : ℝ) - ((∑ x, g x : ℕ) : ℝ)) ^ 2)) := by ring
      _ ≤ _ := h2
      _ = K * ∏ x, Y x (g x) := by
          rw [← Finset.prod_pow_eq_pow_sum]
          simp only [hY]
          rw [Finset.prod_mul_distrib]
          unfold pairsListW
          ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have h0LH : (0 : ℕ) ∉ LH := fun h => by
    have := (Finset.mem_filter.mp h).2
    rw [Nat.cast_zero] at this
    linarith only [this, hs_pos]
  have hsub : (pairsLists l₂ s B t₁).filter (fun g => ((∑ x, g x : ℕ) : ℝ) ≤ (n : ℝ) / (100 * L))
      ⊆ Fintype.piFinset fun _ : Fin l₁ × Fin l₂ => insert 0 LH := by
    intro g hg
    obtain ⟨hg1, hg2, -, -⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hg).1
    rw [Fintype.mem_piFinset] at hg1 ⊢
    intro x
    by_cases h0 : g x = 0
    · exact Finset.mem_insert.mpr (Or.inl h0)
    · have h1 := Finset.mem_range.mp (hg1 x)
      have h2 : t₁ x.1 ≤ a - 2 := ht₁.le x.1
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hg2 x h0⟩))
  have hsum : ∑ g ∈ (pairsLists l₂ s B t₁).filter
        (fun g => ((∑ x, g x : ℕ) : ℝ) ≤ (n : ℝ) / (100 * L)), ∏ x, Y x (g x)
      ≤ Real.exp (1 / L ^ 10) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ =>
      Finset.prod_nonneg fun x _ => hY0 x _).trans ?_
    rw [← Finset.prod_univ_sum (t := fun _ : Fin l₁ × Fin l₂ => insert 0 LH) (f := Y)]
    calc ∏ x, ∑ h ∈ insert 0 LH, Y x h ≤ ∏ x, Real.exp (∑ h ∈ LH, Y x h) := by
          refine Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun h _ => hY0 x h) fun x _ => ?_
          rw [Finset.sum_insert h0LH, hYz, add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp (∑ x, ∑ h ∈ LH, Y x h) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 / L ^ 10) := Real.exp_le_exp.mpr hS
  refine (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le).trans ?_
  rw [Real.exp_add, mul_assoc, ← Real.exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h10 : 1 / L ^ 80 + 1 / L ^ 10 ≤ 1 / (2 * L ^ 3) := by
    have h1 : 1 / L ^ 80 ≤ 1 / L ^ 10 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
    have h2 : 1 / L ^ 10 * 4 ≤ 1 / L ^ 3 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc 4 * L ^ 3 ≤ L * L ^ 3 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) hL) (by positivity)
        _ = L ^ 4 := by ring
        _ ≤ L ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
    have e : 1 / (2 * L ^ 3) = 1 / L ^ 3 / 2 := by field_simp
    rw [e]
    linarith only [h1, h2]
  have h3 : 1 / (2 * L ^ 3) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [one_le_pow₀ (n := 3) hL1])
  have h4 : 0 ≤ 1 / (2 * L ^ 3) := by positivity
  refine (Real.exp_le_exp.mpr h10).trans ?_
  have h5 := Real.exp_bound_div_one_sub_of_interval h4 (lt_of_le_of_lt h3 (by norm_num))
  refine h5.trans ?_
  have e : 1 / L ^ 3 = 2 * (1 / (2 * L ^ 3)) := by field_simp
  rw [e, div_le_iff₀ (by linarith only [h3])]
  nlinarith only [h3, h4]

/-- Sum over lists by rows: every row contains at most one large cell. -/
lemma pairs_list_rows_le {l₁ l₂ a : ℕ} {s B : ℝ} (has : (a : ℝ) < 17 / 10 * s)
    {t₁ : Fin l₁ → ℕ} (ht₁ : ∀ c, t₁ c ≤ a) {y : Fin l₁ × Fin l₂ → ℕ → ℝ}
    (hy : ∀ x h, 0 ≤ y x h) (hy0 : ∀ x, y x 0 = 1) :
    ∑ g ∈ pairsLists l₂ s B t₁, ∏ x, y x (g x)
      ≤ ∏ i, (1 + ∑ c, ∑ h ∈ (Finset.range (a + 1)).filter
          (fun h : ℕ => (85 / 100 : ℝ) * s ≤ (h : ℝ)), y (i, c) h) := by
  set LH : Finset ℕ := (Finset.range (a + 1)).filter
    (fun h : ℕ => (85 / 100 : ℝ) * s ≤ (h : ℝ)) with hLH
  set R : Finset (Fin l₂ → ℕ) := insert 0
    ((Finset.univ ×ˢ LH).image fun x : Fin l₂ × ℕ => Pi.single x.1 x.2) with hR
  have hprod_nn : ∀ i, ∀ r : Fin l₂ → ℕ, 0 ≤ ∏ c, y (i, c) (r c) := fun i r =>
    Finset.prod_nonneg fun c _ => hy _ _
  have hmem : ∀ g ∈ pairsLists l₂ s B t₁, ∀ i, (fun c => g (i, c)) ∈ R := by
    intro g hg i
    obtain ⟨hg1, hg2, hg3, -⟩ := Finset.mem_filter.mp hg
    rw [Fintype.mem_piFinset] at hg1
    by_cases h0 : ∀ c, g (i, c) = 0
    · exact Finset.mem_insert.mpr (Or.inl (funext h0))
    · obtain ⟨c, hc⟩ := not_forall.mp h0
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨(c, g (i, c)), ?_, ?_⟩))
      · refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, hg2 _ hc⟩⟩
        have := Finset.mem_range.mp (hg1 (i, c))
        have h2 := ht₁ i
        exact Finset.mem_range.mpr (by simp only at this ⊢; omega)
      · funext c'
        by_cases hcc : c' = c
        · subst hcc; simp
        · rw [Pi.single_eq_of_ne hcc]
          by_contra hne
          have h1 := hg2 (i, c) hc
          have h2 := hg2 (i, c') (fun h => hne h.symm)
          have h3 : g (i, c) + g (i, c') ≤ ∑ c, g (i, c) := by
            rw [← Finset.sum_pair (f := fun c => g (i, c)) (Ne.symm hcc)]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          have h4 : (g (i, c) : ℝ) + (g (i, c') : ℝ) ≤ (a : ℝ) := by
            exact_mod_cast h3.trans ((hg3 i).trans (ht₁ i))
          linarith only [h1, h2, h4, has]
  have h1 : ∑ g ∈ pairsLists l₂ s B t₁, ∏ x, y x (g x)
      ≤ ∑ r ∈ Fintype.piFinset fun _ : Fin l₁ => R, ∏ i, ∏ c, y (i, c) (r i c) := by
    have hinj : Set.InjOn (fun (g : Fin l₁ × Fin l₂ → ℕ) i c => g (i, c))
        (pairsLists l₂ s B t₁ : Set (Fin l₁ × Fin l₂ → ℕ)) := by
      intro g _ g' _ h
      funext x
      exact congrFun (congrFun h x.1) x.2
    have h2 : ∑ g ∈ pairsLists l₂ s B t₁, ∏ x, y x (g x)
        = ∑ r ∈ (pairsLists l₂ s B t₁).image (fun (g : Fin l₁ × Fin l₂ → ℕ) i c => g (i, c)),
            ∏ i, ∏ c, y (i, c) (r i c) := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun g _ => Fintype.prod_prod_type _
    rw [h2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ =>
      Finset.prod_nonneg fun i _ => hprod_nn i _
    intro r hr
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hr
    exact Fintype.mem_piFinset.mpr (hmem g hg)
  refine h1.trans ?_
  rw [← Finset.prod_univ_sum (t := fun _ : Fin l₁ => R) (f := fun i r => ∏ c, y (i, c) (r c))]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun r _ => hprod_nn i r) fun i _ => ?_
  have hzero : ∏ c, y (i, c) ((0 : Fin l₂ → ℕ) c) = 1 :=
    Finset.prod_eq_one fun c _ => hy0 _
  have hsingle : ∀ x : Fin l₂ × ℕ, ∏ c, y (i, c) ((Pi.single x.1 x.2 : Fin l₂ → ℕ) c)
      = y (i, x.1) x.2 := by
    intro x
    rw [Finset.prod_eq_single x.1]
    · rw [Pi.single_eq_same]
    · intro c _ hc
      rw [Pi.single_eq_of_ne hc, hy0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have himg : ∑ r ∈ (Finset.univ ×ˢ LH).image (fun x : Fin l₂ × ℕ => (Pi.single x.1 x.2 : Fin l₂ → ℕ)),
      ∏ c, y (i, c) (r c) ≤ ∑ c, ∑ h ∈ LH, y (i, c) h := by
    rw [← Finset.sum_product']
    refine (Finset.sum_image_le_of_nonneg fun r _ => hprod_nn i r).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun x _ => hsingle x
  rw [hR]
  by_cases h0 : (0 : Fin l₂ → ℕ) ∈ (Finset.univ ×ˢ LH).image
      (fun x : Fin l₂ × ℕ => (Pi.single x.1 x.2 : Fin l₂ → ℕ))
  · rw [Finset.insert_eq_of_mem h0]
    linarith only [himg]
  · rw [Finset.sum_insert h0, hzero]
    linarith only [himg]

/-- Bound for the binomial and entropy terms of a large cell. -/
lemma pairs_large_cell_log_le {a b h A₀ : ℕ} {l s' q : ℝ}
    (hl : 100 ≤ l) (hs'_pos : 0 < s') (hA₀_ge1 : 1 ≤ A₀)
    (ha_le : a ≤ A₀) (hb_le : b ≤ A₀) (hh_a : h ≤ a) (hh_b : h ≤ b)
    (hh_lo : (85 / 100 : ℝ) * s' ≤ (h : ℝ))
    (hA₀_s' : s' ≤ (A₀ : ℝ)) (hA₀_2s' : (A₀ : ℝ) ≤ 2 * s')
    (hA₀_log : Real.log (A₀ : ℝ) ≤ (1 / 100 : ℝ) * l)
    (hq_pos : 0 < q) (hq_s'_lo : 2 * l - 1 ≤ q * s') :
    Real.log (a.choose h : ℝ) + Real.log (b.choose h : ℝ)
      + (h : ℝ) * Real.log ((h : ℝ) / s') + (q / 2) * (h : ℝ) * ((h : ℝ) - s')
      ≤ 2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + (q * (A₀ : ℝ)) * max ((a : ℝ) - s') 0 := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have hlogA_nn : 0 ≤ Real.log (A₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hA₀_ge1)
  have hch_bound : ∀ x : ℕ, h ≤ x → x ≤ A₀ → Real.log (x.choose h : ℝ) ≤ ((x : ℝ) - (h : ℝ)) * Real.log (A₀ : ℝ) := by
    intro x hxh hxA
    have h1 : x.choose h = x.choose (x - h) := (Nat.choose_symm hxh).symm
    have h2 : x.choose (x - h) ≤ A₀ ^ (x - h) := by
      have hm1 : x.choose (x - h) ≤ x.choose (x - h) * (x - h).factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      have hm2 : x.choose (x - h) * (x - h).factorial = x.descFactorial (x - h) := by
        rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      exact ((hm1.trans_eq hm2).trans (Nat.descFactorial_le_pow x (x - h))).trans (Nat.pow_le_pow_left hxA _)
    have hpos : (0 : ℝ) < (x.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hxh)
    have hleR : (x.choose h : ℝ) ≤ (A₀ : ℝ) ^ (x - h) := by rw [h1]; exact_mod_cast h2
    have hlog := Real.log_le_log hpos hleR
    rw [Real.log_pow, Nat.cast_sub hxh] at hlog
    exact hlog
  have hch_a := hch_bound a hh_a ha_le
  have hch_b := hch_bound b hh_b hb_le
  have haA : (a : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast ha_le
  have hbA : (b : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hb_le
  by_cases hhs : (h : ℝ) ≤ s'
  · have hlog_np : (h : ℝ) * Real.log ((h : ℝ) / s') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh_pos.le (Real.log_nonpos (by positivity) ((div_le_one hs'_pos).mpr hhs))
    have ht_nn : 0 ≤ s' - (h : ℝ) := by linarith
    have hqh : (80 / 100 : ℝ) * l ≤ (q / 2) * (h : ℝ) := by
      have h1 : (q / 2) * ((85 / 100 : ℝ) * s') ≤ (q / 2) * (h : ℝ) :=
        mul_le_mul (by linarith) hh_lo (by positivity) (by linarith)
      nlinarith only [h1, hq_s'_lo, hl]
    have hquad : (q / 2) * (h : ℝ) * ((h : ℝ) - s') ≤ -(80 / 100 : ℝ) * l * (s' - (h : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hqh ht_nn
      linarith only [hmul]
    have hch_sum : ((a : ℝ) - (h : ℝ)) * Real.log (A₀ : ℝ) + ((b : ℝ) - (h : ℝ)) * Real.log (A₀ : ℝ)
        ≤ 2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + 2 * (s' - (h : ℝ)) * ((1 / 100 : ℝ) * l) := by
      have h1 : ((a : ℝ) - (h : ℝ)) + ((b : ℝ) - (h : ℝ)) ≤ 2 * ((A₀ : ℝ) - s') + 2 * (s' - (h : ℝ)) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hlogA_nn
      have h3 := mul_le_mul_of_nonneg_left hA₀_log (show 0 ≤ 2 * (s' - (h : ℝ)) by linarith)
      linarith only [h2, h3]
    have hmax_nn : 0 ≤ (q * (A₀ : ℝ)) * max ((a : ℝ) - s') 0 :=
      mul_nonneg (by positivity) (le_max_right _ _)
    nlinarith only [hch_a, hch_b, hch_sum, hlog_np, hquad, hmax_nn, ht_nn, hl]
  · have hhs_gt : s' < (h : ℝ) := not_le.mp hhs
    have hd_pos : 0 < (h : ℝ) - s' := by linarith
    have hch_sum : ((a : ℝ) - (h : ℝ)) * Real.log (A₀ : ℝ) + ((b : ℝ) - (h : ℝ)) * Real.log (A₀ : ℝ)
        ≤ 2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) := by
      have h1 : ((a : ℝ) - (h : ℝ)) + ((b : ℝ) - (h : ℝ)) ≤ 2 * ((A₀ : ℝ) - s') := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hlogA_nn
      linarith only [h2]
    have hlog_le : (h : ℝ) * Real.log ((h : ℝ) / s') ≤ 2 * ((h : ℝ) - s') := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hh_pos hs'_pos)
      have h2 := mul_le_mul_of_nonneg_left h1 hh_pos.le
      have h3 : (h : ℝ) * ((h : ℝ) / s' - 1) = ((h : ℝ) / s') * ((h : ℝ) - s') := by
        field_simp [hs'_pos.ne']
      have h4 : (h : ℝ) / s' ≤ 2 := by
        rw [div_le_iff₀ hs'_pos]
        have hhA : (h : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hh_a.trans ha_le
        linarith only [hhA, hA₀_2s']
      have h5 := mul_le_mul_of_nonneg_right h4 hd_pos.le
      linarith only [h2, h3, h5]
    have hqA_ge : 100 ≤ q * (A₀ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hA₀_s' hq_pos.le
      linarith only [h1, hq_s'_lo, hl]
    have hq_term : (q / 2) * (h : ℝ) * ((h : ℝ) - s') ≤ (3 / 4 : ℝ) * (q * (A₀ : ℝ)) * ((h : ℝ) - s') := by
      have hhA : (h : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hh_a.trans ha_le
      have h1 : (q / 2) * (h : ℝ) ≤ (3 / 4 : ℝ) * (q * (A₀ : ℝ)) := by
        have ha1 := mul_le_mul (by linarith : q / 2 ≤ (3 / 4 : ℝ) * q) hhA hh_pos.le (by positivity)
        linarith only [ha1]
      exact mul_le_mul_of_nonneg_right h1 hd_pos.le
    have hhaR : (h : ℝ) ≤ (a : ℝ) := by exact_mod_cast hh_a
    have hmax_ge : (h : ℝ) - s' ≤ max ((a : ℝ) - s') 0 :=
      (show (h : ℝ) - s' ≤ (a : ℝ) - s' by linarith).trans (le_max_left _ _)
    have hmax_mul := mul_le_mul_of_nonneg_left hmax_ge (show 0 ≤ q * (A₀ : ℝ) by positivity)
    nlinarith only [hch_a, hch_b, hch_sum, hlog_le, hq_term, hqA_ge, hmax_mul, hd_pos]

/-- Single-cell logarithmic bound. -/
lemma pairs_cell_log_le {n k t t' h a M : ℕ} {q' L H s w c : ℝ} (hN : V3PairNum n k q' L H s a M)
    (hw : (n : ℝ) * (1 - 1 / L ^ 90) ≤ w) (ht : t ≤ a) (ht' : t' ≤ a) (hht : h ≤ t) (hht' : h ≤ t')
    (hh : 85 / 100 * s ≤ (h : ℝ)) (hc0 : 0 ≤ c) :
    Real.exp (q' * (h.choose 2 : ℝ)) * (t.choose h : ℝ) * (t'.descFactorial h : ℝ)
        * (Real.exp 1 / w) ^ h * Real.exp (-c * (h : ℝ))
      ≤ Real.exp (7 * H * Real.log (a : ℝ) + q' * (a : ℝ) * max ((t : ℝ) - s) 0
          + s / 10 ^ 80 - c * (85 / 100 * s)) := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hN.hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hN.hL
  have hH_pos : 0 < H := lt_of_lt_of_le (by norm_num) hN.hH
  have hP_L : (10 : ℝ) ^ 100 * L ≤ H * L := mul_le_mul_of_nonneg_right hN.hH hL_pos.le
  have hP_H : (10 : ℝ) ^ 110 * H ≤ H * L := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN.hL hH_pos.le
  have hs_pos : 0 < s := by linarith only [hN.hs_lo, hP_L, hL_pos]
  have ha2s : (a : ℝ) ≤ 2 * s := by linarith only [hN.ha_hi, hN.hs_lo, hP_H, hH_pos]
  have ha_big : (10 : ℝ) ^ 100 ≤ (a : ℝ) := by linarith only [hN.ha_lo, hN.hH, hs_pos]
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by norm_num) ha_big
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith only [hh, hs_pos]
  have hha : (h : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (hht.trans ht)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hN.hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hN.hk
  have hL90 : 1 / L ^ 90 ≤ 1 / 10 ^ 110 := by
    refine one_div_le_one_div_of_le (by norm_num) (hN.hL.trans ?_)
    exact le_self_pow₀ hL1 (by norm_num)
  have hx0 : 0 < 1 / L ^ 90 := by positivity
  have hx1 : 0 < 1 - 1 / L ^ 90 := by
    have : (1 : ℝ) / 10 ^ 110 < 1 := by norm_num
    linarith only [hL90, this]
  have hw_pos : 0 < w := lt_of_lt_of_le (mul_pos hn_pos hx1) hw
  have hlogw : Real.log (n : ℝ) - 2 / 10 ^ 110 ≤ Real.log w := by
    have h1 := Real.log_le_log (mul_pos hn_pos hx1) hw
    rw [Real.log_mul hn_pos.ne' hx1.ne'] at h1
    have h2 := Real.one_sub_inv_le_log_of_pos hx1
    have h3 : (1 - 1 / L ^ 90)⁻¹ ≤ 1 + 2 / 10 ^ 110 := by
      rw [inv_le_iff_one_le_mul₀ hx1]
      have h4 := mul_le_mul_of_nonneg_left hL90 (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 110 by norm_num)
      have h5 : (1 + 2 / 10 ^ 110 : ℝ) * (1 / 10 ^ 110) ≤ 2 / 10 ^ 110 := by norm_num
      linarith only [h4, h5]
    linarith only [h1, h2, h3]
  have hlogk : Real.log (k : ℝ) = Real.log (n : ℝ) - Real.log s := by
    rw [hN.hs_def, Real.log_div hn_pos.ne' hk_pos.ne']; ring
  obtain ⟨hqs1, hqs2⟩ := abs_le.mp hN.hqs
  have hlogk100 : 100 ≤ Real.log (k : ℝ) := by linarith only [hN.hklo, hN.hL]
  have hloga : Real.log (a : ℝ) ≤ (1 / 100 : ℝ) * Real.log (k : ℝ) := by
    linarith only [hN.hloga, hN.hlogL, hN.hklo, hL_pos]
  have hcell := pairs_large_cell_log_le hlogk100 hs_pos
    (by exact_mod_cast (show (1 : ℝ) ≤ (a : ℝ) by linarith only [ha_big])) ht ht' hht hht' hh
    (by linarith only [hN.ha_lo, hH_pos]) ha2s hloga hN.hq0
    (by have : (1 : ℝ) / 10 ^ 90 ≤ 1 / 2 := by norm_num
        linarith only [hqs1, this])
  have hC : (0 : ℝ) < (t.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hht)
  have hC' : (0 : ℝ) < (t'.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hht')
  have hf : (0 : ℝ) < (h.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos h)
  have hd : (t'.descFactorial h : ℝ) = (h.factorial : ℝ) * (t'.choose h : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose t' h
  have hfl := log_factorial_le_nat_mul_log_sub h
  have hloga1 : 1 ≤ Real.log (a : ℝ) := by
    rw [Real.le_log_iff_exp_le ha_pos]
    linarith only [Real.exp_one_lt_d9, ha_big]
  have hlogh1 : Real.log ((h : ℝ) + 1) ≤ 2 * Real.log (a : ℝ) := by
    have h1 : Real.log ((a : ℝ) ^ 2) = 2 * Real.log (a : ℝ) := by rw [Real.log_pow]; norm_num
    rw [← h1]
    refine Real.log_le_log (by positivity) ?_
    nlinarith only [hha, ha_big]
  have hmaxH : 2 * ((a : ℝ) - s) * Real.log (a : ℝ) ≤ 6 * H * Real.log (a : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hN.ha_hi]) (by linarith only [hloga1])
  have h3H : 3 * Real.log (a : ℝ) ≤ H * Real.log (a : ℝ) :=
    mul_le_mul_of_nonneg_right (le_trans (by norm_num) hN.hH) (by linarith only [hloga1])
  have hch := mul_le_mul_of_nonneg_left hh hc0
  have hres : (h : ℝ) * (Real.log s + q' * s / 2 - Real.log w) ≤ s / 10 ^ 80 := by
    have h1 : Real.log s + q' * s / 2 - Real.log w ≤ 1 / 10 ^ 89 := by
      have : (1 : ℝ) / 10 ^ 90 + 2 / 10 ^ 110 ≤ 1 / 10 ^ 89 := by norm_num
      linarith only [hqs2, hlogk, hlogw, this]
    have h2 := mul_le_mul_of_nonneg_left h1 hh_pos.le
    have h3 : (h : ℝ) * (1 / 10 ^ 89) ≤ s / 10 ^ 80 := by linarith only [hha, ha2s, hs_pos]
    exact h2.trans h3
  have hqh : 0 ≤ q' * (h : ℝ) := mul_nonneg hN.hq0.le hh_pos.le
  have hepos : 0 < Real.exp 1 / w := div_pos (Real.exp_pos _) hw_pos
  have hlogdiv : Real.log ((h : ℝ) / s) = Real.log (h : ℝ) - Real.log s :=
    Real.log_div hh_pos.ne' hs_pos.ne'
  rw [hd, ← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_exp, Real.log_pow, Real.log_div (Real.exp_pos _).ne' hw_pos.ne',
    Real.log_exp, Nat.cast_choose_two]
  rw [hlogdiv] at hcell
  linarith only [hcell, hfl, hlogh1, hmaxH, h3H, hch, hres, hqh, hloga1]

/-- Lists of total size at least `g₀` when the falling factorial gains a factor `e^{c g}`. -/
lemma pairs_list_large_le {n k l₁ l₂ w : ℕ} {p q' c ε g₀ B : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ}
    {m₁ m₂ : ℕ → ℕ} (ht₁ : V3PairCls n k p t₁ m₁) (ht₂ : V3PairCls n k p t₂ m₂)
    (hw : (n : ℝ) - 2 * (v3ACut n p : ℝ) * (v3TwoLayerMCap n p : ℝ) ≤ (w : ℝ))
    (hc : 1 / 10 ^ 42 ≤ c) (hc1 : c ≤ 1) (hε : c / 2 ≤ ε) (hε' : ε ≤ 3 / 4 * c)
    (𝒢 : Finset (Fin l₁ × Fin l₂ → ℕ))
    (h𝒢 : 𝒢 ⊆ pairsLists l₂ ((n : ℝ) / (k : ℝ)) B t₁)
    (hg₀ : ∀ g ∈ 𝒢, g₀ ≤ ((∑ x, g x : ℕ) : ℝ))
    (hgain : ∀ g ∈ 𝒢, ((w : ℝ) / Real.exp 1) ^ (∑ x, g x) * Real.exp (c * ((∑ x, g x : ℕ) : ℝ))
      ≤ (w.descFactorial (∑ x, g x) : ℝ)) :
    ∑ g ∈ 𝒢, pairsListW q' t₁ t₂ g / (w.descFactorial (∑ x, g x) : ℝ)
      ≤ Real.exp (-(c / 20) * g₀ + 1
          + 48 * Real.sqrt (v3H p) * (n : ℝ) * Real.exp (-ε ^ 2 * v3H p / 16 + 12)) := by
  have hN := v3PairNum_of_reg hR hq'
  have hw90 := hN.w_lo hw
  have htail := ht₁.tail ε (by linarith only [hε, hc, show (0 : ℝ) < 1 / 10 ^ 42 by norm_num])
    (by
      have h1 : (1 : ℝ) / 10 ^ 42 / 2 ≤ ε := by linarith only [hε, hc]
      have h2 := mul_le_mul h1 hN.hH (by norm_num) (le_trans (by norm_num) h1)
      exact le_trans (by norm_num) h2)
    (by linarith only [hε', hc1])
  set L := v3L n with hLdef
  set H := v3H p with hHdef
  set s := (n : ℝ) / (k : ℝ) with hs
  set a := v3ACut n p with ha
  have hL := hN.hL
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  have hH_pos : 0 < H := lt_of_lt_of_le (by norm_num) hN.hH
  have hP_L : (10 : ℝ) ^ 100 * L ≤ H * L := mul_le_mul_of_nonneg_right hN.hH hL_pos.le
  have hP_H : (10 : ℝ) ^ 110 * H ≤ H * L := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN.hL hH_pos.le
  have hs_pos : 0 < s := by linarith only [hN.hs_lo, hP_L, hL_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hN.hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hN.hk
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hw_pos : (0 : ℝ) < (w : ℝ) := by
    refine lt_of_lt_of_le (mul_pos hn_pos ?_) hw90
    have h2 : 1 / L ^ 90 ≤ 1 / 10 ^ 110 :=
      one_div_le_one_div_of_le (by norm_num) (hL.trans (le_self_pow₀ hL1 (by norm_num)))
    have : (1 : ℝ) / 10 ^ 110 < 1 := by norm_num
    linarith only [h2, this]
  set c' := 19 / 20 * c with hc'
  set Y : Fin l₁ × Fin l₂ → ℕ → ℝ := fun x h =>
    Real.exp (q' * (h.choose 2 : ℝ)) * ((t₁ x.1).choose h : ℝ) * ((t₂ x.2).descFactorial h : ℝ)
          * (Real.exp 1 / (w : ℝ)) ^ h * Real.exp (-c' * (h : ℝ)) with hY
  have hY0 : ∀ x h, 0 ≤ Y x h := fun x h => by positivity
  have hYz : ∀ x, Y x 0 = 1 := fun x => by simp [hY]
  -- reduce to the product weights
  have hterm : ∀ g ∈ 𝒢, pairsListW q' t₁ t₂ g / (w.descFactorial (∑ x, g x) : ℝ)
      ≤ Real.exp (-(c / 20) * g₀) * ∏ x, Y x (g x) := by
    intro g hg
    have h1 := hgain g hg
    have hpos : 0 < ((w : ℝ) / Real.exp 1) ^ (∑ x, g x) * Real.exp (c * ((∑ x, g x : ℕ) : ℝ)) := by
      positivity
    have hWn := pairsListW_nonneg q' t₁ t₂ g
    have hprod : ∏ x, Y x (g x) = pairsListW q' t₁ t₂ g * (Real.exp 1 / (w : ℝ)) ^ (∑ x, g x)
        * Real.exp (-c' * ((∑ x, g x : ℕ) : ℝ)) := by
      simp only [hY]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← Real.exp_sum, ← Finset.mul_sum, Nat.cast_sum]
      rfl
    calc pairsListW q' t₁ t₂ g / (w.descFactorial (∑ x, g x) : ℝ)
        ≤ pairsListW q' t₁ t₂ g / (((w : ℝ) / Real.exp 1) ^ (∑ x, g x)
            * Real.exp (c * ((∑ x, g x : ℕ) : ℝ))) := div_le_div_of_nonneg_left hWn hpos h1
      _ = pairsListW q' t₁ t₂ g * (Real.exp 1 / (w : ℝ)) ^ (∑ x, g x)
            * Real.exp (-(c * ((∑ x, g x : ℕ) : ℝ))) := by
          rw [Real.exp_neg, div_eq_mul_inv, mul_inv, ← inv_pow, inv_div, mul_assoc]
      _ ≤ pairsListW q' t₁ t₂ g * (Real.exp 1 / (w : ℝ)) ^ (∑ x, g x)
            * (Real.exp (-(c / 20) * g₀) * Real.exp (-c' * ((∑ x, g x : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h2 := mul_le_mul_of_nonneg_left (hg₀ g hg) (show 0 ≤ c / 20 by positivity)
          rw [hc']
          linarith only [h2]
      _ = Real.exp (-(c / 20) * g₀) * ∏ x, Y x (g x) := by rw [hprod]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, show -(c / 20) * g₀ + 1
          + 48 * Real.sqrt H * (n : ℝ) * Real.exp (-ε ^ 2 * H / 16 + 12)
      = -(c / 20) * g₀ + (1 + 48 * Real.sqrt H * (n : ℝ) * Real.exp (-ε ^ 2 * H / 16 + 12)) by ring,
    Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hle_a : ∀ i, t₁ i ≤ a := fun i => (ht₁.le i).trans (Nat.sub_le _ _)
  have hle_a₂ : ∀ i, t₂ i ≤ a := fun i => (ht₂.le i).trans (Nat.sub_le _ _)
  have ha17 : (a : ℝ) < 17 / 10 * s := by
    linarith only [hN.ha_hi, hN.hs_lo, hP_H, hH_pos]
  refine (Finset.sum_le_sum_of_subset_of_nonneg h𝒢 fun g _ _ =>
    Finset.prod_nonneg fun x _ => hY0 x _).trans ?_
  refine (pairs_list_rows_le ha17 hle_a hY0 hYz).trans ?_
  set LH := (Finset.range (a + 1)).filter (fun h : ℕ => (85 / 100 : ℝ) * s ≤ (h : ℝ)) with hLH
  -- single cells
  have hlogsmall : 7 * H * Real.log (a : ℝ) ≤ 21 / 10 ^ 54 * (H * L) := by
    have h1 : Real.log (a : ℝ) ≤ 3 * (L / 10 ^ 54) := by linarith only [hN.hloga, hN.hlogL]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 7 * H by positivity)
    linarith only [h2]
  have hcell : ∀ (x : Fin l₁ × Fin l₂) (B : ℝ), (∀ h ∈ LH, h ≤ t₁ x.1 →
      7 * H * Real.log (a : ℝ) + q' * (a : ℝ) * max ((t₁ x.1 : ℝ) - s) 0
          + s / 10 ^ 80 - c' * (85 / 100 * s) ≤ B) → ∀ h ∈ LH, Y x h ≤ Real.exp B := by
    intro x B hB h hh
    obtain ⟨-, hh2⟩ := Finset.mem_filter.mp hh
    by_cases h1 : h ≤ t₁ x.1
    · by_cases h2 : h ≤ t₂ x.2
      · exact (pairs_cell_log_le hN hw90 (hle_a _) (hle_a₂ _) h1 h2 hh2 (by positivity)).trans
          (Real.exp_le_exp.mpr (hB h hh h1))
      · have h3 : (t₂ x.2).descFactorial h = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp h2)
        simp only [hY, h3, Nat.cast_zero, mul_zero, zero_mul]
        exact (Real.exp_pos _).le
    · have h3 : (t₁ x.1).choose h = 0 := Nat.choose_eq_zero_of_lt (not_le.mp h1)
      simp only [hY, h3, Nat.cast_zero, mul_zero, zero_mul]
      exact (Real.exp_pos _).le
  have hkexp : (k : ℝ) ≤ Real.exp L := by
    rw [← Real.log_le_iff_le_exp hk_pos]; exact hN.hkhi
  have hLHcard : (LH.card : ℝ) ≤ Real.exp L := by
    have h1 : LH.card ≤ a + 1 := (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    have h2 : (LH.card : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast h1
    have h3 : (a : ℝ) + 1 ≤ L ^ 38 := by
      have h4 : L ^ 3 * 10 ^ 110 ≤ L ^ 3 * L := mul_le_mul_of_nonneg_left hL (by positivity)
      have h5 : L ^ 3 * L ≤ L ^ 38 := by
        calc L ^ 3 * L = L ^ 4 := by ring
          _ ≤ L ^ 38 := pow_le_pow_right₀ hL1 (by norm_num)
      have h6 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
      linarith only [h4, h5, h6, hN.haL]
    have h4 : (n : ℝ) = Real.exp L := by rw [hN.hlogn, Real.exp_log hn_pos]
    linarith only [h2, h3, hN.hn, h4]
  have hcount : ∀ (i : Fin l₁) (B : ℝ), (∀ c, ∀ h ∈ LH, Y (i, c) h ≤ Real.exp B) →
      ∑ c, ∑ h ∈ LH, Y (i, c) h ≤ Real.exp (2 * L + B) := by
    intro i B hB
    calc ∑ c, ∑ h ∈ LH, Y (i, c) h ≤ ∑ _c : Fin l₂, ∑ _h ∈ LH, Real.exp B :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun h hh => hB c h hh
      _ = (l₂ : ℝ) * ((LH.card : ℝ) * Real.exp B) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            nsmul_eq_mul]
      _ ≤ Real.exp L * (Real.exp L * Real.exp B) :=
          mul_le_mul ((Nat.cast_le.mpr ht₂.l_le).trans hkexp)
            (mul_le_mul_of_nonneg_right hLHcard (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
      _ = Real.exp (2 * L + B) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hq'a : ∀ y : ℝ, 0 ≤ y → q' * (a : ℝ) * (y * H) ≤ 101 / 100 * (a : ℝ) * y := by
    intro y hy
    have h1 := mul_le_mul_of_nonneg_right hN.hqH (show 0 ≤ (a : ℝ) * y by positivity)
    linarith only [h1]
  -- rows
  have hrow : ∀ i : Fin l₁, 1 + ∑ c, ∑ h ∈ LH, Y (i, c) h
      ≤ Real.exp (1 / (k : ℝ) + if s + ε * H < (t₁ i : ℝ) then 4 * (t₁ i : ℝ) else 0) := by
    intro i
    split_ifs with hbig
    · -- a big class
      have hBi := hcount i (32 / 10 * s) fun j => hcell (i, j) _ fun h _ _ => by
        have hta : (t₁ i : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (hle_a i)
        have hmax : max ((t₁ i : ℝ) - s) 0 ≤ 3 * H :=
          max_le (by linarith only [hta, hN.ha_hi]) (by positivity)
        have h1 := mul_le_mul_of_nonneg_left hmax
          (show 0 ≤ q' * (a : ℝ) from mul_nonneg hN.hq0.le (Nat.cast_nonneg a))
        have h2 := hq'a 3 (by norm_num)
        have h3 : 0 ≤ c' * (85 / 100 * s) := by positivity
        linarith only [h1, h2, h3, hlogsmall, hN.ha_hi, hN.hs_lo, hP_H, hH_pos, hP_L, hL_pos]
      have ht_s : s ≤ (t₁ i : ℝ) := by
        have : 0 ≤ ε * H := mul_nonneg (by linarith only [hε, hc0]) hH_pos.le
        linarith only [hbig, this]
      have h1 : Real.exp (2 * L + 32 / 10 * s) ≤ Real.exp (4 * s - 1) :=
        Real.exp_le_exp.mpr (by linarith only [hN.hs_lo, hP_L, hL])
      have h2 : 1 ≤ Real.exp (4 * s - 1) :=
        Real.one_le_exp (by linarith only [hN.hs_lo, hP_L, hL])
      have h3 : 2 * Real.exp (4 * s - 1) ≤ Real.exp (4 * s) := by
        have h4 : Real.exp (4 * s) = Real.exp 1 * Real.exp (4 * s - 1) := by
          rw [← Real.exp_add]; ring_nf
        rw [h4]
        exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (1 : ℝ)])
          (Real.exp_pos _).le
      have h4 : Real.exp (4 * s) ≤ Real.exp (1 / (k : ℝ) + 4 * (t₁ i : ℝ)) :=
        Real.exp_le_exp.mpr (by
          have : 0 ≤ 1 / (k : ℝ) := by positivity
          linarith only [ht_s, this])
      linarith only [hBi, h1, h2, h3, h4]
    · -- an ordinary class
      have hBi := hcount i (-(10 * L)) fun j => hcell (i, j) _ fun h _ _ => by
        have hmax : max ((t₁ i : ℝ) - s) 0 ≤ ε * H :=
          max_le (by linarith only [not_lt.mp hbig])
            (mul_nonneg (by linarith only [hε, hc0]) hH_pos.le)
        have h1 := mul_le_mul_of_nonneg_left hmax
          (show 0 ≤ q' * (a : ℝ) from mul_nonneg hN.hq0.le (Nat.cast_nonneg a))
        have h2 := hq'a ε (by linarith only [hε, hc0])
        have h3 : 101 / 100 * (a : ℝ) * ε ≤ 101 / 100 * (s + 3 * H) * (3 / 4 * c) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN.ha_hi (by norm_num)) hε'
            (by linarith only [hε, hc0]) (by positivity)
        have h4 := mul_le_mul_of_nonneg_left hN.hs_lo hc0.le
        have h5 := mul_le_mul_of_nonneg_left hP_H hc0.le
        have h6 := mul_le_mul_of_nonneg_right hc (show 0 ≤ H * L by positivity)
        have h7 : 0 < c * H := by positivity
        have h8 : (0 : ℝ) < H * L := by positivity
        have h9 : (1 : ℝ) / 10 ^ 42 * (10 ^ 100 * L) ≤ 1 / 10 ^ 42 * (H * L) :=
          mul_le_mul_of_nonneg_left hP_L (by norm_num)
        have h10 : (21 : ℝ) / 10 ^ 54 * (H * L) + 21 / 10 / 10 ^ 80 * (H * L)
            ≤ 1 / 1000 * (1 / 10 ^ 42 * (H * L)) := by
          have : (21 : ℝ) / 10 ^ 54 + 21 / 10 / 10 ^ 80 ≤ 1 / 1000 * (1 / 10 ^ 42) := by norm_num
          have := mul_le_mul_of_nonneg_right this h8.le
          linarith only [this]
        have h11 : s / 10 ^ 80 ≤ 21 / 10 / 10 ^ 80 * (H * L) := by
          linarith only [hN.hs_hi]
        have h12 : 3 * (c * H) ≤ 1 / 1000 * (c * (H * L)) := by linarith only [h5, h7]
        rw [hc']
        linarith only [h1, h2, h3, h4, h6, h7, h9, h10, h11, h12, hlogsmall, hL_pos]
      have h1 : Real.exp (2 * L + -(10 * L)) ≤ 1 / (k : ℝ) := by
        have h2 : 1 / Real.exp L ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos hkexp
        refine le_trans ?_ h2
        rw [one_div, ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith only [hL_pos])
      rw [add_zero]
      linarith only [hBi, h1, Real.add_one_le_exp (1 / (k : ℝ))]
  calc ∏ i, (1 + ∑ c, ∑ h ∈ LH, Y (i, c) h)
      ≤ ∏ i, Real.exp (1 / (k : ℝ) + if s + ε * H < (t₁ i : ℝ) then 4 * (t₁ i : ℝ) else 0) :=
        Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one
          (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun h _ => hY0 _ _)) fun i _ => hrow i
    _ = Real.exp ((l₁ : ℝ) * (1 / (k : ℝ))
          + 4 * ∑ i ∈ Finset.univ.filter (fun i => s + ε * H < (t₁ i : ℝ)), (t₁ i : ℝ)) := by
        rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter, Finset.mul_sum]
    _ ≤ Real.exp (1 + 48 * Real.sqrt H * (n : ℝ) * Real.exp (-ε ^ 2 * H / 16 + 12)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (l₁ : ℝ) * (1 / (k : ℝ)) ≤ 1 := by
          rw [mul_one_div, div_le_one hk_pos]
          exact Nat.cast_le.mpr ht₁.l_le
        linarith only [h1, htail]

/-- Falling factorials gain a factor over `(v / e)^g`. -/
lemma pairs_descFactorial_gain {w g : ℕ} {c : ℝ} (hgw : g < w)
    (hc : (1 - (g : ℝ) / (w : ℝ)) * Real.log (1 - (g : ℝ) / (w : ℝ)) ≤ -((g : ℝ) / (w : ℝ)) * c) :
    ((w : ℝ) / Real.exp 1) ^ g * Real.exp (c * (g : ℝ)) ≤ (w.descFactorial g : ℝ) := by
  have hstep : ∀ j : ℕ, j ≤ w → (w : ℝ) * Real.log w - ((w - j : ℕ) : ℝ) * Real.log ((w - j : ℕ) : ℝ)
      - (j : ℝ) ≤ Real.log (w.descFactorial j : ℝ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      obtain ⟨r, hr⟩ : ∃ r, w - j = r + 1 := ⟨w - j - 1, by omega⟩
      have hr' : w - (j + 1) = r := by omega
      have hd : (0 : ℝ) < (w.descFactorial j : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
      rw [Nat.descFactorial_succ, hr, hr']
      rw [hr] at ih'
      push_cast at ih' ⊢
      have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      rw [Real.log_mul hr1.ne' hd.ne']
      have hkey : (r : ℝ) * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ)) ≤ 1 := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0; simp
        · have hrp : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr h0
          rw [← Real.log_div hr1.ne' hrp.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos hr1 hrp)
          have h2 : ((r : ℝ) + 1) / (r : ℝ) - 1 = 1 / (r : ℝ) := by field_simp; ring
          rw [h2] at h1
          calc (r : ℝ) * Real.log (((r : ℝ) + 1) / (r : ℝ)) ≤ (r : ℝ) * (1 / (r : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 hrp.le
            _ = 1 := by field_simp
      linarith only [ih', hkey]
  have hwp : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgr : (0 : ℝ) < (w : ℝ) - (g : ℝ) := by
    have : (g : ℝ) < (w : ℝ) := Nat.cast_lt.mpr hgw
    linarith only [this]
  have hd : (0 : ℝ) < (w.descFactorial g : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hgw.le)
  have h1 := hstep g hgw.le
  rw [Nat.cast_sub hgw.le] at h1
  have h2 : 1 - (g : ℝ) / (w : ℝ) = ((w : ℝ) - (g : ℝ)) / (w : ℝ) := by field_simp
  rw [h2, Real.log_div hgr.ne' hwp.ne'] at hc
  have h3 : ((w : ℝ) - (g : ℝ)) * (Real.log ((w : ℝ) - (g : ℝ)) - Real.log (w : ℝ)) ≤ -(g : ℝ) * c := by
    have h4 := mul_le_mul_of_nonneg_left hc hwp.le
    have e1 : (w : ℝ) * (((w : ℝ) - (g : ℝ)) / (w : ℝ) * (Real.log ((w : ℝ) - (g : ℝ)) - Real.log (w : ℝ)))
        = ((w : ℝ) - (g : ℝ)) * (Real.log ((w : ℝ) - (g : ℝ)) - Real.log (w : ℝ)) := by field_simp
    have e2 : (w : ℝ) * (-((g : ℝ) / (w : ℝ)) * c) = -(g : ℝ) * c := by field_simp
    rwa [e1, e2] at h4
  rw [← Real.log_le_log_iff (by positivity) hd, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_div hwp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  linarith only [h1, h3]

lemma pairs_delta_bounds : (37 : ℝ) / 10 ^ 45 ≤ Real.exp (-100) ∧ Real.exp (-100) ≤ 1 / 10 ^ 43 := by
  have h1 : Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_natCast_mul]; norm_num
  have hlo : (10 : ℝ) ^ 43 ≤ Real.exp 100 := by
    rw [h1]
    calc (10 : ℝ) ^ 43 ≤ 2.718 ^ 100 := by norm_num
      _ ≤ Real.exp 1 ^ 100 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 100
  have hhi : Real.exp 100 ≤ (10 : ℝ) ^ 45 / 37 := by
    rw [h1]
    calc Real.exp 1 ^ 100 ≤ 2.7182818286 ^ 100 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 100
      _ ≤ (10 : ℝ) ^ 45 / 37 := by norm_num
  rw [Real.exp_neg]
  constructor
  · rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _), inv_div]
    exact hhi
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hlo

/-- The classes of size at least `s + H / 2` are negligible compared to `n / (100 L)`. -/
lemma pairs_tail_num₁ {L H : ℝ} (hH : (10 : ℝ) ^ 100 ≤ H) (hL : 0 < L) (hLH : 100 * Real.log L ≤ H) :
    48 * Real.sqrt H * Real.exp (-(1 / 2 : ℝ) ^ 2 * H / 16 + 12) ≤ 1 / 10 ^ 4 * (1 / L) := by
  have hH1 : 1 ≤ H := le_trans (by norm_num) hH
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  have hsq : Real.sqrt H ≤ H := by
    rw [Real.sqrt_le_left hH_pos.le]; nlinarith only [hH1]
  have hLe : L ≤ Real.exp (H / 100) := by
    rw [← Real.log_le_iff_le_exp hL]; linarith only [hLH]
  have hHe : H ≤ 400 * Real.exp (H / 400) := by
    linarith only [Real.add_one_le_exp (H / 400)]
  have he12 : Real.exp 12 ≤ 10 ^ 6 := by
    have h1 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h1]
    calc Real.exp 1 ^ 12 ≤ 3 ^ 12 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 12
      _ ≤ 10 ^ 6 := by norm_num
  have hC : (48 * 400 * 10 ^ 6 * 10 ^ 4 : ℝ) ≤ Real.exp (H / 1000) := by
    have h1 : (48 * 400 * 10 ^ 6 * 10 ^ 4 : ℝ) ≤ 10 ^ 100 / 1000 := by norm_num
    linarith only [Real.add_one_le_exp (H / 1000), h1, hH]
  rw [mul_one_div, le_div_iff₀ hL]
  have hE : Real.exp (-(1 / 2 : ℝ) ^ 2 * H / 16 + 12) = Real.exp (-(H / 64)) * Real.exp 12 := by
    rw [← Real.exp_add]; ring_nf
  rw [hE]
  calc 48 * Real.sqrt H * (Real.exp (-(H / 64)) * Real.exp 12) * L
      ≤ 48 * (400 * Real.exp (H / 400)) * (Real.exp (-(H / 64)) * 10 ^ 6) * Real.exp (H / 100) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hsq.trans hHe) (by norm_num))
          (mul_le_mul_of_nonneg_left he12 (Real.exp_pos _).le) (by positivity) (by positivity))
          hLe hL.le (by positivity)
    _ = 1 / 10 ^ 4 * ((48 * 400 * 10 ^ 6 * 10 ^ 4) * (Real.exp (H / 400) * Real.exp (-(H / 64))
          * Real.exp (H / 100))) := by ring
    _ ≤ 1 / 10 ^ 4 * (Real.exp (H / 1000) * (Real.exp (H / 400) * Real.exp (-(H / 64))
          * Real.exp (H / 100))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by positivity)) (by norm_num)
    _ = 1 / 10 ^ 4 * Real.exp (H / 1000 + (H / 400 + -(H / 64) + H / 100)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
    _ ≤ 1 / 10 ^ 4 * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith only [hH_pos])) (by norm_num)
    _ = 1 / 10 ^ 4 := mul_one _

/-- The classes of size at least `s + (c / 2) H` are negligible compared to `c n`. -/
lemma pairs_tail_num₂ {H c : ℝ} (hH : (10 : ℝ) ^ 100 ≤ H) (hc : 1 / 10 ^ 42 ≤ c) :
    48 * Real.sqrt H * Real.exp (-(c / 2) ^ 2 * H / 16 + 12) ≤ c / 200 := by
  have hH1 : 1 ≤ H := le_trans (by norm_num) hH
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hsq : Real.sqrt H ≤ H := by
    rw [Real.sqrt_le_left hH_pos.le]; nlinarith only [hH1]
  have he12 : Real.exp 12 ≤ 10 ^ 6 := by
    have h1 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h1]
    calc Real.exp 1 ^ 12 ≤ 3 ^ 12 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 12
      _ ≤ 10 ^ 6 := by norm_num
  set y := H / (64 * 10 ^ 84) with hy
  have hyH : H = 64 * 10 ^ 84 * y := by rw [hy]; field_simp
  have hy_big : 2 * 1000 ≤ y := by
    rw [hy, le_div_iff₀ (by norm_num)]
    exact le_trans (by norm_num) hH
  have hc2 : (1 / 10 ^ 42 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
  have hEle : Real.exp (-(c / 2) ^ 2 * H / 16 + 12) ≤ Real.exp (-y) * Real.exp 12 := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_right hc2 hH_pos.le
    have h2 : (1 / 10 ^ 42 : ℝ) ^ 2 * H = 64 * y := by rw [hyH]; ring
    linarith only [h1, h2]
  have hye : y ≤ 2 * Real.exp (y / 2) := by linarith only [Real.add_one_le_exp (y / 2)]
  have hbig : (10 : ℝ) ^ 145 ≤ Real.exp (y / 2) := by
    have h1 : Real.exp 500 = (Real.exp 1 ^ 100) ^ 5 := by
      rw [← pow_mul, ← Real.exp_natCast_mul]; norm_num
    calc (10 : ℝ) ^ 145 ≤ (2 ^ 100) ^ 5 := by norm_num
      _ ≤ (Real.exp 1 ^ 100) ^ 5 :=
          pow_le_pow_left₀ (by norm_num) (pow_le_pow_left₀ (by norm_num)
            (by linarith only [Real.exp_one_gt_d9]) 100) 5
      _ = Real.exp 500 := h1.symm
      _ ≤ Real.exp (y / 2) := Real.exp_le_exp.mpr (by linarith only [hy_big])
  have hsplit : Real.exp (y / 2) * Real.exp (y / 2) * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have : y / 2 + y / 2 + -y = 0 := by ring
    rw [this, Real.exp_zero]
  have hinv : Real.exp (y / 2) * Real.exp (-y) ≤ 1 / 10 ^ 145 := by
    rw [le_div_iff₀ (by norm_num)]
    calc Real.exp (y / 2) * Real.exp (-y) * 10 ^ 145
        ≤ Real.exp (y / 2) * Real.exp (-y) * Real.exp (y / 2) :=
          mul_le_mul_of_nonneg_left hbig (by positivity)
      _ = 1 := by rw [← hsplit]; ring
  calc 48 * Real.sqrt H * Real.exp (-(c / 2) ^ 2 * H / 16 + 12)
      ≤ 48 * (64 * 10 ^ 84 * (2 * Real.exp (y / 2))) * (Real.exp (-y) * 10 ^ 6) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (hEle.trans (mul_le_mul_of_nonneg_left he12 (Real.exp_pos _).le)) (Real.exp_pos _).le
          (by positivity)
        refine hsq.trans ?_
        rw [hyH]
        exact mul_le_mul_of_nonneg_left hye (by norm_num)
    _ = (48 * 64 * 10 ^ 84 * 2 * 10 ^ 6) * (Real.exp (y / 2) * Real.exp (-y)) := by ring
    _ ≤ (48 * 64 * 10 ^ 84 * 2 * 10 ^ 6) * (1 / 10 ^ 145) :=
        mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ ≤ 1 / 10 ^ 42 / 200 := by norm_num
    _ ≤ c / 200 := by linarith only [hc]

/-- Lists of total size between `n / (100 L)` and `(1 - δ) n`. -/
lemma pairs_list_big_le {n k l₁ l₂ w : ℕ} {p q' E : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ}
    {m₁ m₂ : ℕ → ℕ} (ht₁ : V3PairCls n k p t₁ m₁) (ht₂ : V3PairCls n k p t₂ m₂)
    (hw : (n : ℝ) - 2 * (v3ACut n p : ℝ) * (v3TwoLayerMCap n p : ℝ) ≤ (w : ℝ)) (hwn : w ≤ n)
    (hE : E ≤ 16 * (v3L n) ^ 3 * (n : ℝ) ^ 2) :
    ∑ g ∈ (pairsLists l₂ ((n : ℝ) / (k : ℝ)) ((1 - Real.exp (-100)) * (n : ℝ)) t₁).filter
          (fun g => ¬ ((∑ x, g x : ℕ) : ℝ) ≤ (n : ℝ) / (100 * v3L n)),
        pairsListW q' t₁ t₂ g / (w.descFactorial (∑ x, g x) : ℝ)
          * Real.exp (E / ((w : ℝ) - ((∑ x, g x : ℕ) : ℝ)) ^ 2)
      ≤ 1 / (v3L n) ^ 3 := by
  have hN := v3PairNum_of_reg hR hq'
  have hw90 := hN.w_lo hw
  obtain ⟨hδ1, hδ2⟩ := pairs_delta_bounds
  have ht1 := pairs_tail_num₁ hN.hH (lt_of_lt_of_le (by norm_num) hN.hL) hN.hHlog
  set δ := Real.exp (-100) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hLL := hN.hL
  have hL_pos : 0 < v3L n := lt_of_lt_of_le (by norm_num) hLL
  have hL1 : 1 ≤ v3L n := le_trans (by norm_num) hLL
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hN.hn
  have h90 : 1 / v3L n ^ 90 ≤ 1 / 10 ^ 110 :=
    one_div_le_one_div_of_le (by norm_num) (hLL.trans (le_self_pow₀ hL1 (by norm_num)))
  have hw99 : (1 - 1 / 10 ^ 110) * (n : ℝ) ≤ (w : ℝ) := by
    have := mul_le_mul_of_nonneg_left h90 hn_pos.le
    linarith only [this, hw90]
  have hw_pos : (0 : ℝ) < (w : ℝ) := by linarith only [hw99, hn_pos]
  have hwnR : (w : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hwn
  set 𝒢 := (pairsLists l₂ ((n : ℝ) / (k : ℝ)) ((1 - δ) * (n : ℝ)) t₁).filter
          (fun g => ¬ ((∑ x, g x : ℕ) : ℝ) ≤ (n : ℝ) / (100 * v3L n)) with h𝒢
  have hmass : ∀ g ∈ 𝒢, ((∑ x, g x : ℕ) : ℝ) ≤ (1 - δ) * (n : ℝ) := fun g hg =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.2.2
  have hδn : 37 / 10 ^ 45 * (n : ℝ) ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_right hδ1 hn_pos.le
  have hδn2 : δ * (n : ℝ) ≤ 1 / 10 ^ 43 * (n : ℝ) := mul_le_mul_of_nonneg_right hδ2 hn_pos.le
  have hgap : ∀ g ∈ 𝒢, 1 / 10 ^ 44 * (n : ℝ) ≤ (w : ℝ) - ((∑ x, g x : ℕ) : ℝ) := fun g hg => by
    linarith only [hmass g hg, hw99, hδn, hn_pos]
  have hlt : ∀ g ∈ 𝒢, ∑ x, g x < w := fun g hg => by
    have h1 := hgap g hg
    have h2 : ((∑ x, g x : ℕ) : ℝ) < (w : ℝ) := by linarith only [h1, hn_pos]
    exact_mod_cast h2
  -- the main exponent
  have hmain : ∀ g ∈ 𝒢, Real.exp (E / ((w : ℝ) - ((∑ x, g x : ℕ) : ℝ)) ^ 2)
      ≤ Real.exp (v3L n ^ 4) := by
    intro g hg
    refine Real.exp_le_exp.mpr ?_
    have h1 := hgap g hg
    have h2 : 0 < 1 / 10 ^ 44 * (n : ℝ) := by positivity
    have h3 : (1 / 10 ^ 44 * (n : ℝ)) ^ 2 ≤ ((w : ℝ) - ((∑ x, g x : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ h2.le h1 2
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h3)]
    refine hE.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity)))
    have h4 : (16 * 10 ^ 88) * (v3L n ^ 3 * (n : ℝ) ^ 2) ≤ v3L n * (v3L n ^ 3 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_trans (by norm_num) hLL) (by positivity)
    have e : v3L n ^ 4 * (1 / 10 ^ 44 * (n : ℝ)) ^ 2
        = 1 / 10 ^ 88 * (v3L n * (v3L n ^ 3 * (n : ℝ) ^ 2)) := by ring
    rw [e]
    linarith only [h4]
  set W : (Fin l₁ × Fin l₂ → ℕ) → ℝ := fun g =>
    pairsListW q' t₁ t₂ g / (w.descFactorial (∑ x, g x) : ℝ) with hW
  have hW0 : ∀ g, 0 ≤ W g := fun g => div_nonneg (pairsListW_nonneg _ _ _ _) (Nat.cast_nonneg _)
  -- lists of size at most `w / 4`
  have hX : (n : ℝ) / v3L n ^ 2 * v3L n = (n : ℝ) * (1 / v3L n) := by field_simp
  have hG1 : ∑ g ∈ 𝒢.filter (fun g => 4 * ∑ x, g x ≤ w), W g
      ≤ Real.exp (-((n : ℝ) / v3L n ^ 2) + 1) := by
    refine (pairs_list_large_le (c := 3 / 4) (ε := 1 / 2) (g₀ := (n : ℝ) / (100 * v3L n)) hR hq'
      ht₁ ht₂ hw (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) ?_ ?_).trans ?_
    · intro g hg
      exact (not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2).le
    · intro g hg
      obtain ⟨hg1, hg2⟩ := Finset.mem_filter.mp hg
      refine pairs_descFactorial_gain (hlt g hg1) ?_
      set x := ((∑ x, g x : ℕ) : ℝ) / (w : ℝ) with hx
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 / 4 := by
        rw [hx, div_le_iff₀ hw_pos]
        have : 4 * ((∑ x, g x : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hg2
        linarith only [this]
      have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith only [hx1])
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - x by linarith only [hx1])
      nlinarith only [h2, hx0, hx1]
    · refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left ht1 hn_pos.le
      have h2 : (n : ℝ) / (100 * v3L n) = 1 / 100 * ((n : ℝ) * (1 / v3L n)) := by field_simp
      have h3 : 0 ≤ (n : ℝ) * (1 / v3L n) := by positivity
      have h4 : (n : ℝ) / v3L n ^ 2 * 10 ^ 110 ≤ (n : ℝ) / v3L n ^ 2 * v3L n :=
        mul_le_mul_of_nonneg_left hLL (by positivity)
      have h5 : 0 ≤ (n : ℝ) / v3L n ^ 2 := by positivity
      rw [h2]
      linarith only [h1, h3, h4, h5, hX]
  -- longer lists
  set c := δ / 2 * Real.log (1 / (δ / 2)) with hc
  have hlogδ : Real.log (1 / (δ / 2)) = 100 + Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_div hδ0.ne' two_ne_zero, hδ, Real.log_exp]; ring
  have hc_lo : 1 / 10 ^ 42 ≤ c := by
    have h1 : 100 ≤ Real.log (1 / (δ / 2)) := by
      rw [hlogδ]; linarith only [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
    have h2 : 37 / 10 ^ 45 / 2 * 100 ≤ c :=
      mul_le_mul (by linarith only [hδ1]) h1 (by norm_num) (by positivity)
    exact le_trans (by norm_num) h2
  have hc_hi : c ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (δ / 2) by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ / 2 by positivity)
    have h3 : δ / 2 * (1 / (δ / 2) - 1) = 1 - δ / 2 := by field_simp
    rw [hc]
    linarith only [h2, h3, hδ0]
  have ht2 := pairs_tail_num₂ hN.hH hc_lo
  have hG2 : ∑ g ∈ 𝒢.filter (fun g => ¬ 4 * ∑ x, g x ≤ w), W g
      ≤ Real.exp (-((n : ℝ) / v3L n ^ 2) + 1) := by
    refine (pairs_list_large_le (c := c) (ε := c / 2) (g₀ := (n : ℝ) / 5) hR hq'
      ht₁ ht₂ hw hc_lo hc_hi le_rfl (by linarith only [hc_lo, show (0 : ℝ) < 1 / 10 ^ 42 by norm_num])
      _ ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) ?_ ?_).trans ?_
    · intro g hg
      have h1 := not_le.mp (Finset.mem_filter.mp hg).2
      have h2 : (w : ℝ) < 4 * ((∑ x, g x : ℕ) : ℝ) := by exact_mod_cast h1
      linarith only [h2, hw99, hn_pos]
    · intro g hg
      obtain ⟨hg1, -⟩ := Finset.mem_filter.mp hg
      refine pairs_descFactorial_gain (hlt g hg1) ?_
      refine one_sub_mul_log_one_sub_le (by positivity) (by positivity)
        (by linarith only [hδ2, show (1 : ℝ) / 10 ^ 43 < 1 by norm_num]) ?_
      rw [div_le_iff₀ hw_pos]
      have h1 : 0 ≤ δ / 2 * ((n : ℝ) - (w : ℝ)) :=
        mul_nonneg (by positivity) (by linarith only [hwnR])
      linarith only [hmass g hg1, hw99, hδn, h1, hn_pos]
    · refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left ht2 hn_pos.le
      have h2 := mul_le_mul_of_nonneg_left hc_lo hn_pos.le
      have h4 : (n : ℝ) / v3L n ^ 2 ≤ 1 / 200 * ((n : ℝ) * (1 / 10 ^ 42)) := by
        rw [div_le_iff₀ (by positivity)]
        have h5 : (200 * 10 ^ 42 : ℝ) ≤ v3L n ^ 2 := by
          refine le_trans ?_ (le_self_pow₀ hL1 (by norm_num))
          exact le_trans (by norm_num) hLL
        have h6 := mul_le_mul_of_nonneg_left h5
          (show 0 ≤ 1 / 200 * ((n : ℝ) * (1 / 10 ^ 42)) by positivity)
        have h7 : 1 / 200 * ((n : ℝ) * (1 / 10 ^ 42)) * (200 * 10 ^ 42) = (n : ℝ) := by
          field_simp
        linarith only [h6, h7]
      linarith only [h1, h2, h4]
  -- conclusion
  have hsum : ∑ g ∈ 𝒢, W g ≤ 2 * Real.exp (-((n : ℝ) / v3L n ^ 2) + 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not 𝒢 (fun g => 4 * ∑ x, g x ≤ w)]
    linarith only [hG1, hG2]
  calc ∑ g ∈ 𝒢, W g * Real.exp (E / ((w : ℝ) - ((∑ x, g x : ℕ) : ℝ)) ^ 2)
      ≤ ∑ g ∈ 𝒢, W g * Real.exp (v3L n ^ 4) :=
        Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hmain g hg) (hW0 g)
    _ = (∑ g ∈ 𝒢, W g) * Real.exp (v3L n ^ 4) := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * Real.exp (-((n : ℝ) / v3L n ^ 2) + 1) * Real.exp (v3L n ^ 4) :=
        mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
    _ ≤ Real.exp 1 * Real.exp (-((n : ℝ) / v3L n ^ 2) + 1) * Real.exp (v3L n ^ 4) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
          (Real.exp_pos _).le
        linarith only [Real.add_one_le_exp (1 : ℝ)]
    _ = Real.exp (1 + (-((n : ℝ) / v3L n ^ 2) + 1) + v3L n ^ 4) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-v3H p) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : v3L n ^ 36 ≤ (n : ℝ) / v3L n ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          calc v3L n ^ 36 * v3L n ^ 2 = v3L n ^ 38 := by ring
            _ ≤ (n : ℝ) := hN.hn
        have h2 : 10 ^ 110 * v3L n ^ 4 ≤ v3L n ^ 36 := by
          calc 10 ^ 110 * v3L n ^ 4 ≤ v3L n * v3L n ^ 4 :=
                mul_le_mul_of_nonneg_right hLL (by positivity)
            _ = v3L n ^ 5 := by ring
            _ ≤ v3L n ^ 36 := pow_le_pow_right₀ hL1 (by norm_num)
        have h3 : v3L n ≤ v3L n ^ 4 := le_self_pow₀ hL1 (by norm_num)
        linarith only [h1, h2, h3, hN.hHL, hL1]
    _ ≤ 1 / v3L n ^ 100 := hN.hexpH
    _ ≤ 1 / v3L n ^ 3 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hL1 (by norm_num))

/-! ### Part 6: Assembly -/

/-- A bound on every permutation average bounds the sum over all colorings. -/
lemma pairs_sum_le_of_avg {n l : ℕ} (V : Finset (Fin n)) (supp : Finset ℕ) (m : ℕ → ℕ)
    (Φ : (Fin l → Finset (Fin n)) → ℝ) {C : ℝ}
    (h : ∀ f ∈ histColorings V l supp m,
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ u ∉ V, π u = u),
        Φ (permActHist π f) ≤ (V.card.factorial : ℝ) * C) :
    ∑ f ∈ histColorings V l supp m, Φ f ≤ C * ((histColorings V l supp m).card : ℝ) := by
  have h1 := avg_histColorings_eq_avg_sym V supp m Φ
  dsimp only at h1
  rw [card_symV_eq_factorial] at h1
  have h2 := Finset.sum_le_sum h
  rw [← h1, Finset.sum_const, nsmul_eq_mul] at h2
  have hpos : (0 : ℝ) < (V.card.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine le_of_mul_le_mul_left ?_ hpos
  linarith only [h2]

lemma pairs_pow_le_descFactorial {v w J : ℕ} (h : w + J ≤ v) :
    (w : ℝ) ^ J ≤ (v.descFactorial J : ℝ) := by
  have h1 : w ^ J ≤ v.descFactorial J :=
    (Nat.pow_le_pow_left (by omega) J).trans (Nat.pow_sub_le_descFactorial v J)
  exact_mod_cast h1

/-- The labels of a matching cover at most `a 𝔪` vertices. -/
lemma pairs_label_card_le {n a M : ℕ} {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n a M) : ∑ U ∈ 𝒮, U.card ≤ a * M := by
  obtain ⟨h1, -, h2⟩ := Finset.mem_filter.mp h𝒮
  have h3 : ∀ U ∈ 𝒮, U.card ≤ a := by
    intro U hU
    rcases Finset.mem_union.mp (Finset.mem_powerset.mp h1 hU) with h | h
    · exact (Finset.mem_powersetCard.mp h).2.le
    · exact (Finset.mem_powersetCard.mp h).2.le.trans (Nat.sub_le _ _)
  refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left a h2

/-- Size of the residual vertex set. -/
lemma pairs_residual_card {n a M : ℕ} {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n a M) :
    n - a * M ≤ (Finset.univ \ matchingVerts 𝒮).card ∧
      (Finset.univ \ matchingVerts 𝒮).card ≤ n := by
  have h1 : (matchingVerts 𝒮).card ≤ a * M :=
    Finset.card_biUnion_le.trans (pairs_label_card_le h𝒮)
  have h2 : (Finset.univ \ matchingVerts 𝒮).card = n - (matchingVerts 𝒮).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- Specifications of marked sets in mixed cells only. -/
lemma pairs_label_spec_sum_le {l₂ v w J₀ : ℕ} {μ : Type} [Fintype μ] {z : ℝ} (hz : 0 ≤ z)
    {u : μ → ℕ} {t₂ : Fin l₂ → ℕ} (hu : ∑ i, u i ≤ J₀) (hw : 0 < w) (hwv : w + J₀ ≤ v)
    (M : (μ × Fin l₂ → ℕ) → Prop) :
    ∑ h ∈ (Fintype.piFinset fun x : μ × Fin l₂ => Finset.range (u x.1 + 1)).filter
          (fun h => M h ∧ (∀ i, ∑ c, h (i, c) ≤ u i) ∧ ∑ x, h x ≤ v),
        (∏ x, (overlapCoeff z (h x) * ((u x.1).choose (h x) : ℝ)
          * ((t₂ x.2).descFactorial (h x) : ℝ))) / (v.descFactorial (∑ x, h x) : ℝ)
      ≤ ∑ m ∈ Fintype.piFinset fun x : μ × Fin l₂ => Finset.range (u x.1 + 1),
          pairsMixW z u t₂ m / (w : ℝ) ^ (∑ x, m x) := by
  refine le_trans (Finset.sum_le_sum fun m hm => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun m _ _ => div_nonneg (pairsMixW_nonneg hz u t₂ m)
      (pow_nonneg (Nat.cast_nonneg w) _))
  obtain ⟨-, -, hm2, -⟩ := Finset.mem_filter.mp hm
  have hJ : ∑ x, m x ≤ J₀ := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun i _ => hm2 i).trans hu
  exact div_le_div_of_nonneg_left (pairsMixW_nonneg hz u t₂ m)
    (pow_pos (Nat.cast_pos.mpr hw) _) (pairs_pow_le_descFactorial (by omega))

/-- Permutation average of the overlap weight with a family of disjoint labels. -/
lemma pairs_label_core {n l w J₀ : ℕ} {μ : Type} [Fintype μ] {q' : ℝ} (hq : 0 ≤ q')
    {V : Finset (Fin n)} {f : Fin l → Finset (Fin n)} (hfV : ∀ c, f c ⊆ V)
    (hfd : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂))
    {U : μ → Finset (Fin n)} (hUd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hu : ∑ i, (U i).card ≤ J₀) (hw : 0 < w) (hwv : w + J₀ ≤ V.card) :
    ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ u ∉ V, π u = u),
        Real.exp (q' * ((∑ i, ∑ c, (U i ∩ permActHist π f c).card.choose 2 : ℕ) : ℝ))
      ≤ (V.card.factorial : ℝ) *
        ∑ m ∈ Fintype.piFinset fun x : μ × Fin l => Finset.range ((U x.1).card + 1),
          pairsMixW (Real.exp q' - 1) (fun i => (U i).card) (fun c => (f c).card) m
            / (w : ℝ) ^ (∑ x, m x) := by
  have hz : 0 ≤ Real.exp q' - 1 := by linarith only [Real.one_le_exp hq]
  have hcore := pairs_core_avg hfV hfd hUd
    (w := fun _ h => overlapCoeff (Real.exp q' - 1) h) (fun _ h => overlapCoeff_nonneg hz h)
    (fun _ => True)
    (fun g => Real.exp (q' * ((∑ i, ∑ c, (U i ∩ g c).card.choose 2 : ℕ) : ℝ)))
    (fun π _ => by
      have e2 : ∀ x : μ × Fin l,
          Real.exp (q' * (((U x.1 ∩ permActHist π f x.2).card.choose 2 : ℕ) : ℝ))
          = ∑ T ∈ (U x.1 ∩ permActHist π f x.2).powerset, overlapCoeff (Real.exp q' - 1) T.card := by
        intro x
        rw [← one_add_pow_choose_two_eq_sum_powerset, add_sub_cancel, ← Real.exp_natCast_mul,
          mul_comm]
      rw [← Fintype.sum_prod_type' (f := fun i c => (U i ∩ permActHist π f c).card.choose 2),
        Nat.cast_sum, Finset.mul_sum, Real.exp_sum, Finset.prod_congr rfl fun x _ => e2 x,
        Finset.prod_univ_sum]
      refine le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)
      ext T
      simp only [Finset.mem_filter, and_true])
  refine hcore.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact pairs_label_spec_sum_le (u := fun i => (U i).card) (t₂ := fun c => (f c).card) hz hu hw hwv
    (fun _ => True)

/-- Permutation average of the overlap weight on pairs whose large ordinary cells cover at most `B`
vertices, bounded by a product of a mixed sum and a sum over lists of large cells. -/
lemma pairs_fixed_core {n l₁ l₂ a w J₀ : ℕ} {μ : Type} [Fintype μ] {q' s B lo K E : ℝ}
    (hq : 0 ≤ q') {V : Finset (Fin n)} {f : Fin l₂ → Finset (Fin n)} (hfV : ∀ c, f c ⊆ V)
    (hfd : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂))
    {A : Fin l₁ → Finset (Fin n)} (hAd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hAa : ∀ i, (A i).card ≤ a - 2)
    {U : μ → Finset (Fin n)} (hUd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hAU : ∀ i j, Disjoint (A i) (U j))
    (hu : ∑ i, (U i).card ≤ J₀) (hw : 0 < w) (hwv : w + J₀ ≤ V.card)
    (hlo0 : 0 < lo) (hlo : lo + B ≤ (w : ℝ)) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hsmall : ∀ v' : ℕ, lo ≤ (v' : ℝ) → v' ≤ V.card →
      pairsSmallSum a s (Real.exp q' - 1) (fun i => (A i).card) (fun c => (f c).card) v'
        ≤ K * Real.exp (E / (v' : ℝ) ^ 2))
    (Φ : (Fin l₂ → Finset (Fin n)) → ℝ)
    (hΦ : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ u ∉ V, π u = u),
      Φ (permActHist π f) ≤ 0 ∨
      (((∑ x : Fin l₁ × Fin l₂, if (85 / 100 : ℝ) * s ≤ ((A x.1 ∩ permActHist π f x.2).card : ℝ)
        then (A x.1 ∩ permActHist π f x.2).card else 0 : ℕ) : ℝ) ≤ B ∧
      Φ (permActHist π f) ≤ Real.exp (q' * (((∑ c₁, ∑ c₂, (A c₁ ∩ permActHist π f c₂).card.choose 2)
        + ∑ i, ∑ c₂, (U i ∩ permActHist π f c₂).card.choose 2 : ℕ) : ℝ)))) :
    ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ u ∉ V, π u = u),
        Φ (permActHist π f)
      ≤ (V.card.factorial : ℝ) *
        ((∑ m ∈ Fintype.piFinset fun x : μ × Fin l₂ => Finset.range ((U x.1).card + 1),
          pairsMixW (Real.exp q' - 1) (fun i => (U i).card) (fun c => (f c).card) m
            / (w : ℝ) ^ (∑ x, m x))
        * (K * ∑ g ∈ pairsLists l₂ s B (fun i => (A i).card),
            pairsListW q' (fun i => (A i).card) (fun c => (f c).card) g
              / (w.descFactorial (∑ x, g x) : ℝ)
              * Real.exp (E / ((w : ℝ) - ((∑ x, g x : ℕ) : ℝ)) ^ 2))) := by
  have hz : 0 ≤ Real.exp q' - 1 := by linarith only [Real.one_le_exp hq]
  have hPd : ∀ i j : Fin l₁ ⊕ μ, i ≠ j → Disjoint (Sum.elim A U i) (Sum.elim A U j) := by
    intro i j hij
    rcases i with i | i <;> rcases j with j | j
    · exact hAd i j fun h => hij (by rw [h])
    · exact hAU i j
    · exact (hAU j i).symm
    · exact hUd i j fun h => hij (by rw [h])
  have hcore := pairs_core_avg (P := Sum.elim A U) hfV hfd hPd
    (w := fun x h => pairsCellW s q' x h) (fun x h => pairsCellW_nonneg hq x h)
    (fun h => (pairsMass s h : ℝ) ≤ B) Φ
    (fun π hπ => by
      rcases hΦ π hπ with h0 | ⟨h1, h2⟩
      · exact h0.trans (Finset.sum_nonneg fun T _ =>
          Finset.prod_nonneg fun x _ => pairsCellW_nonneg hq x _)
      · have h3 := pairs_pointwise (s := s) (B := B) hq A U (permActHist π f) h1
        refine h2.trans (h3.trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)))
        ext T
        simp only [Finset.mem_filter, Fintype.mem_piFinset])
  refine hcore.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hsplit := pairs_split_sum_le (v := V.card) (B := B) (s := s) hq
    (t₁ := fun i => (A i).card) (t₂ := fun c => (f c).card) (u := fun i => (U i).card) hAa hu
    (sz := fun i => (Sum.elim A U i).card) (by funext i; rcases i with i | i <;> rfl)
  refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) (hsplit.trans ?_)
  · ext h
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
  rw [Finset.sum_mul]
  have hrhs0 : ∀ m : μ × Fin l₂ → ℕ, 0 ≤ pairsMixW (Real.exp q' - 1) (fun i => (U i).card)
      (fun c => (f c).card) m / (w : ℝ) ^ (∑ x, m x)
        * (K * ∑ g ∈ pairsLists l₂ s B (fun i => (A i).card),
            pairsListW q' (fun i => (A i).card) (fun c => (f c).card) g
              / (w.descFactorial (∑ x, g x) : ℝ)
              * Real.exp (E / ((w : ℝ) - ((∑ x, g x : ℕ) : ℝ)) ^ 2)) := fun m =>
    mul_nonneg (div_nonneg (pairsMixW_nonneg hz _ _ m) (pow_nonneg (Nat.cast_nonneg w) _))
      (mul_nonneg hK (Finset.sum_nonneg fun g _ => mul_nonneg
        (div_nonneg (pairsListW_nonneg _ _ _ g) (Nat.cast_nonneg _)) (Real.exp_pos _).le))
  refine le_trans (Finset.sum_le_sum fun m hm => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => hrhs0 m)
  have hm' : ∑ x, m x ≤ J₀ := (Finset.mem_filter.mp hm).2
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg => ?_
  have hgB : ((∑ x, g x : ℕ) : ℝ) ≤ B := (Finset.mem_filter.mp hg).2.2.2
  have hgw : ∑ x, g x < w := by
    have : ((∑ x, g x : ℕ) : ℝ) < (w : ℝ) := by linarith only [hgB, hlo, hlo0]
    exact_mod_cast this
  have hv' : (w : ℝ) - ((∑ x, g x : ℕ) : ℝ) ≤ ((V.card - ∑ x, m x - ∑ x, g x : ℕ) : ℝ) := by
    have h1 : w ≤ (V.card - ∑ x, m x - ∑ x, g x) + ∑ x, g x := by omega
    have h2 : (w : ℝ) ≤ ((V.card - ∑ x, m x - ∑ x, g x : ℕ) : ℝ) + ((∑ x, g x : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith only [h2]
  have hwg0 : 0 < (w : ℝ) - ((∑ x, g x : ℕ) : ℝ) := by linarith only [hgB, hlo, hlo0]
  have hs1 := hsmall (V.card - ∑ x, m x - ∑ x, g x) (by linarith only [hv', hgB, hlo]) (by omega)
  have hs2 : K * Real.exp (E / ((V.card - ∑ x, m x - ∑ x, g x : ℕ) : ℝ) ^ 2)
      ≤ K * Real.exp (E / ((w : ℝ) - ((∑ x, g x : ℕ) : ℝ)) ^ 2) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK
    exact div_le_div_of_nonneg_left hE (by positivity) (pow_le_pow_left₀ hwg0.le hv' 2)
  have hd1 : (w : ℝ) ^ (∑ x, m x) ≤ (V.card.descFactorial (∑ x, m x) : ℝ) :=
    pairs_pow_le_descFactorial (by omega)
  have hd2 : (w.descFactorial (∑ x, g x) : ℝ)
      ≤ ((V.card - ∑ x, m x).descFactorial (∑ x, g x) : ℝ) :=
    Nat.cast_le.mpr (Nat.descFactorial_le _ (by omega))
  have hd3 : (0 : ℝ) < (w.descFactorial (∑ x, g x) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hgw.le)
  have hW1 := pairsMixW_nonneg hz (fun i => (U i).card) (fun c => (f c).card) m
  have hW2 := pairsListW_nonneg q' (fun i => (A i).card) (fun c => (f c).card) g
  have hwpow : (0 : ℝ) < (w : ℝ) ^ (∑ x, m x) := pow_pos (Nat.cast_pos.mpr hw) _
  have hs3 := hs1.trans hs2
  have hfin : pairsListW q' (fun i => (A i).card) (fun c => (f c).card) g
        / ((V.card - ∑ x, m x).descFactorial (∑ x, g x) : ℝ)
        * pairsSmallSum a s (Real.exp q' - 1) (fun i => (A i).card) (fun c => (f c).card)
          (V.card - ∑ x, m x - ∑ x, g x)
      ≤ K * (pairsListW q' (fun i => (A i).card) (fun c => (f c).card) g
        / (w.descFactorial (∑ x, g x) : ℝ)
        * Real.exp (E / ((w : ℝ) - ((∑ x, g x : ℕ) : ℝ)) ^ 2)) := by
    refine (mul_le_mul_of_nonneg_left hs3 (div_nonneg hW2 (Nat.cast_nonneg _))).trans ?_
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hW2 hd3 hd2)
      (mul_nonneg hK (Real.exp_pos _).le)).trans (le_of_eq ?_)
    ring
  refine (mul_le_mul_of_nonneg_left hfin (div_nonneg hW1 (Nat.cast_nonneg _))).trans ?_
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hW1 hwpow hd1) ?_
  exact mul_nonneg hK (mul_nonneg (div_nonneg hW2 hd3.le) (Real.exp_pos _).le)

/-- The classes of a coloring are pairwise distinct. -/
lemma v3HC_injective {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) {𝒮 : Finset (Finset (Fin n))}
    {f : Fin (k - 𝒮.card) → Finset (Fin n)} (hf : f ∈ v3HC n k p 𝒮) : Function.Injective f := by
  obtain ⟨-, hfd, -, hf4, -⟩ := (Finset.mem_filter.mp hf).2
  have hlo := (exists_twoLayerHist_all hR.hL36 hR.hp0 hR.hp1 hR.hH_lo24 hR.hH_hi hR.hL_n hR.hk1
        hR.hk_band).2.2.1
  have hn : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by
    have := hR.hL36
    positivity) hR.hL_n
  have hs : 0 < (n : ℝ) / (k : ℝ) := div_pos hn (Nat.cast_pos.mpr hR.hk1)
  have hpos : 0 < v3TwoLayerILo n k p := by
    have h1 : (0 : ℝ) < (v3TwoLayerILo n k p : ℝ) := lt_of_lt_of_le (by positivity) hlo
    exact_mod_cast h1
  intro c c' h
  by_contra hne
  have h1 := hfd c c' hne
  rw [h, disjoint_self, Finset.bot_eq_empty] at h1
  have h2 := (Finset.mem_Icc.mp (hf4 c')).1
  rw [h1, Finset.card_empty] at h2
  omega

/-- The large ordinary cells are part of the large cells of the full partitions. -/
lemma pairs_mass_le_largeCellMass {n l₁ l₂ : ℕ} (s : ℝ) (𝒮₁ 𝒮₂ : Finset (Finset (Fin n)))
    {f₁ : Fin l₁ → Finset (Fin n)} (h₁ : Function.Injective f₁)
    {f₂ : Fin l₂ → Finset (Fin n)} (h₂ : Function.Injective f₂) :
    ∑ x : Fin l₁ × Fin l₂, (if (85 / 100 : ℝ) * s ≤ ((f₁ x.1 ∩ f₂ x.2).card : ℝ)
        then (f₁ x.1 ∩ f₂ x.2).card else 0) ≤ largeCellMass s 𝒮₁ f₁ 𝒮₂ f₂ := by
  unfold largeCellMass
  dsimp only
  calc ∑ x : Fin l₁ × Fin l₂, (if (85 / 100 : ℝ) * s ≤ ((f₁ x.1 ∩ f₂ x.2).card : ℝ)
        then (f₁ x.1 ∩ f₂ x.2).card else 0)
      = ∑ U ∈ Finset.univ.image f₁, ∑ W ∈ Finset.univ.image f₂,
          if (85 / 100 : ℝ) * s ≤ ((U ∩ W).card : ℝ) then (U ∩ W).card else 0 := by
        rw [Finset.sum_image fun x _ y _ h => h₁ h, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_image fun x _ y _ h => h₂ h]
    _ ≤ ∑ U ∈ Finset.univ.image f₁, ∑ W ∈ 𝒮₂ ∪ Finset.univ.image f₂,
          (if (85 / 100 : ℝ) * s ≤ ((U ∩ W).card : ℝ) then (U ∩ W).card else 0) :=
        Finset.sum_le_sum fun U _ => Finset.sum_le_sum_of_subset Finset.subset_union_right
    _ ≤ _ := Finset.sum_le_sum_of_subset Finset.subset_union_right

/-- Size of the main exponent `2 z F₁ F₂`. -/
lemma pairs_exponent_bounds {n k F₁ F₂ : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) (h₁ : (F₁ : ℝ) ≤ (n : ℝ) * v3S0 n p)
    (h₂ : (F₂ : ℝ) ≤ (n : ℝ) * v3S0 n p) :
    0 ≤ 2 * (Real.exp q' - 1) * (F₁ : ℝ) * (F₂ : ℝ) ∧
      2 * (Real.exp q' - 1) * (F₁ : ℝ) * (F₂ : ℝ) ≤ 16 * (v3L n) ^ 3 * (n : ℝ) ^ 2 := by
  have hN := v3PairNum_of_reg hR hq'
  have hL_pos : 0 < v3L n := lt_of_lt_of_le (by norm_num) hN.hL
  have hH_pos : 0 < v3H p := lt_of_lt_of_le (by norm_num) hN.hH
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hN.hn
  have hz0 : 0 ≤ Real.exp q' - 1 := by linarith only [Real.one_le_exp hN.hq0.le]
  refine ⟨by positivity, ?_⟩
  have hq1 : q' ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hN.hH hN.hq0.le
    linarith only [h1, hN.hqH, hN.hq0]
  have hz2 : Real.exp q' - 1 ≤ 2 * q' := by
    have h1 := Real.exp_bound_div_one_sub_of_interval hN.hq0.le (by linarith only [hq1])
    have h2 : 1 / (1 - q') ≤ 1 + 2 * q' := by
      rw [div_le_iff₀ (by linarith only [hq1])]
      nlinarith only [hq1, hN.hq0]
    linarith only [h1, h2]
  have hP_L : (10 : ℝ) ^ 100 * v3L n ≤ v3H p * v3L n := mul_le_mul_of_nonneg_right hN.hH hL_pos.le
  have hs0 : v3S0 n p ≤ 22 / 10 * (v3H p * v3L n) := by
    have h1 : (v3L n) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_trans (by norm_num) hN.hL) (by norm_num)
    have h2 := (abs_le.mp hR.hk_band).1
    linarith only [h1, h2, hN.hs_hi, hP_L, hN.hL]
  have hF : ∀ F : ℕ, (F : ℝ) ≤ (n : ℝ) * v3S0 n p →
      (F : ℝ) ≤ (n : ℝ) * (22 / 10 * (v3H p * v3L n)) := fun F h =>
    h.trans (mul_le_mul_of_nonneg_left hs0 hn_pos.le)
  have hFF : (F₁ : ℝ) * (F₂ : ℝ) ≤ ((n : ℝ) * (22 / 10 * (v3H p * v3L n))) ^ 2 := by
    rw [sq]
    exact mul_le_mul (hF _ h₁) (hF _ h₂) (Nat.cast_nonneg _) (by positivity)
  calc 2 * (Real.exp q' - 1) * (F₁ : ℝ) * (F₂ : ℝ)
      = 2 * (Real.exp q' - 1) * ((F₁ : ℝ) * (F₂ : ℝ)) := by ring
    _ ≤ 2 * (2 * q') * ((n : ℝ) * (22 / 10 * (v3H p * v3L n))) ^ 2 :=
        mul_le_mul (by linarith only [hz2]) hFF (by positivity)
          (by have := hN.hq0; positivity)
    _ = (q' * v3H p) * (v3H p * (1936 / 100 * (v3L n ^ 2 * (n : ℝ) ^ 2))) := by ring
    _ ≤ (101 / 100) * (v3L n / 2 * (1936 / 100 * (v3L n ^ 2 * (n : ℝ) ^ 2))) :=
        mul_le_mul hN.hqH (mul_le_mul_of_nonneg_right hN.hHL (by positivity)) (by positivity)
          (by norm_num)
    _ ≤ 16 * (v3L n) ^ 3 * (n : ℝ) ^ 2 := by
        have : 0 ≤ v3L n ^ 3 * (n : ℝ) ^ 2 := by positivity
        linarith only [this]

/-- The average over the second coloring for a fixed first coloring. -/
lemma pairs_fixed_left_le {n k : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ))
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n))}
    (h₁ : 𝒮₁ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    (h₂ : 𝒮₂ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    {f₁ : Fin (k - 𝒮₁.card) → Finset (Fin n)} (hf₁ : f₁ ∈ v3HC n k p 𝒮₁) :
    ∑ f₂ ∈ v3HC n k p 𝒮₂,
        (if isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂ then 0
          else Real.exp (q' * (((∑ c₁, ∑ c₂, (f₁ c₁ ∩ f₂ c₂).card.choose 2)
            + ∑ U₁ ∈ 𝒮₁, ∑ c₂, (U₁ ∩ f₂ c₂).card.choose 2 : ℕ) : ℝ)))
      ≤ (1 + 1 / (2 * v3L n))
          * Real.exp (2 * (Real.exp q' - 1) * (v3HF n k p 𝒮₁ : ℝ) * (v3HF n k p 𝒮₂ : ℝ)
              / (n : ℝ) ^ 2) * ((v3HC n k p 𝒮₂).card : ℝ) := by
  have hN := v3PairNum_of_reg hR hq'
  have hL := hN.hL
  have hL_pos : 0 < v3L n := lt_of_lt_of_le (by norm_num) hL
  have hL1 : 1 ≤ v3L n := le_trans (by norm_num) hL
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hN.hn
  have hS₁ := (Finset.mem_filter.mp h₁).2
  have hS₁' := Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1
  have hucard : ∀ i : ↥𝒮₁, i.1.card = v3ACut n p ∨ i.1.card = v3ACut n p - 1 := by
    intro i
    rcases Finset.mem_union.mp (hS₁' i.2) with h | h
    · exact Or.inl (Finset.mem_powersetCard.mp h).2
    · exact Or.inr (Finset.mem_powersetCard.mp h).2
  have hUd : ∀ i j : ↥𝒮₁, i ≠ j → Disjoint i.1 j.1 := fun i j h =>
    hS₁.1 i.2 j.2 fun h' => h (Subtype.ext h')
  have hcls₁ := v3PairCls_of_mem hR h₁ hf₁
  obtain ⟨hf₁1, hf₁2, -, -, -⟩ := (Finset.mem_filter.mp hf₁).2
  have hAU : ∀ (c : Fin (k - 𝒮₁.card)) (j : ↥𝒮₁), Disjoint (f₁ c) j.1 := by
    intro c j
    refine Finset.disjoint_left.mpr fun x hx hxj => ?_
    exact (Finset.mem_sdiff.mp (hf₁1 c hx)).2 (Finset.mem_biUnion.mpr ⟨j.1, j.2, hxj⟩)
  obtain ⟨w, hw⟩ : ∃ w, w = n - 2 * (v3ACut n p * v3TwoLayerMCap n p) := ⟨_, rfl⟩
  have hwR : (n : ℝ) - 2 * (v3ACut n p : ℝ) * (v3TwoLayerMCap n p : ℝ) ≤ (w : ℝ) := by
    have h1 : n ≤ w + 2 * (v3ACut n p * v3TwoLayerMCap n p) := by omega
    have h2 : (n : ℝ) ≤ (w : ℝ) + 2 * ((v3ACut n p : ℝ) * (v3TwoLayerMCap n p : ℝ)) := by
      exact_mod_cast h1
    linarith only [h2]
  have hwn : w ≤ n := by omega
  have hw_pos := hN.w_pos hwR
  have hVcard := pairs_residual_card h₂
  obtain ⟨hδ1, -⟩ := pairs_delta_bounds
  obtain ⟨hE0, hE1⟩ := pairs_exponent_bounds hR hq' (v3HF_bounds hR h₁ h₁).1.2
    (v3HF_bounds hR h₂ h₂).1.2
  have hlo : Real.exp (-100) / 2 * (n : ℝ) + (1 - Real.exp (-100)) * (n : ℝ) ≤ (w : ℝ) := by
    have h1 := hN.w_lo hwR
    have h2 : 1 / v3L n ^ 90 ≤ 1 / 10 ^ 110 :=
      one_div_le_one_div_of_le (by norm_num) (hL.trans (le_self_pow₀ hL1 (by norm_num)))
    have h3 := mul_le_mul_of_nonneg_left h2 hn_pos.le
    have h4 := mul_le_mul_of_nonneg_right hδ1 hn_pos.le
    linarith only [h1, h3, h4, hn_pos]
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * (Real.exp q' - 1) * (v3HF n k p 𝒮₁ : ℝ) * (v3HF n k p 𝒮₂ : ℝ) :=
    ⟨_, rfl⟩
  rw [← hE] at hE0 hE1 ⊢
  refine pairs_sum_le_of_avg _ _ _ _ fun f hf => ?_
  have hcls₂ := v3PairCls_of_mem hR h₂ hf
  obtain ⟨hf1, hf2, -, -, -⟩ := (Finset.mem_filter.mp hf).2
  have hcntN : ∀ {l : ℕ} {t : Fin l → ℕ} {m : ℕ → ℕ}, V3PairCls n k p t m → ∀ h : ℕ,
      ∑ c, (t c).choose h = ∑ i ∈ Finset.range (v3ACut n p - 1), m i * i.choose h := by
    intro l t m ht h
    have h1 := ht.cnt fun i => (i.choose h : ℝ)
    exact_mod_cast h1
  have hsmall : ∀ v' : ℕ, Real.exp (-100) / 2 * (n : ℝ) ≤ (v' : ℝ) →
      v' ≤ (Finset.univ \ matchingVerts 𝒮₂).card →
      pairsSmallSum (v3ACut n p) ((n : ℝ) / (k : ℝ)) (Real.exp q' - 1) (fun c => (f₁ c).card)
        (fun c => (f c).card) v' ≤ (1 + 1 / v3L n ^ 4) * Real.exp (E / (v' : ℝ) ^ 2) := by
    intro v' hv1 hv2
    rw [hE]
    exact nonNear_marked_ord_sum_le hR.hL hR.hp0 hR.hp1 hR.hH_lo hR.hH_hi hR.hL_n hR.hk1 hR.hk_band
      hq' (hcntN hcls₁) (hcntN hcls₂) hcls₁.reg hcls₂.reg hv1 (hv2.trans hVcard.2) hcls₁.F_le
      hcls₂.F_le
  have hmix := pairs_mix_sum_le (μ := ↥𝒮₁) hR hq' hcls₂ (u := fun i => i.1.card) hucard
    (by rw [Fintype.card_coe]; exact hS₁.2) hwR
  have hls := pairs_list_small_le (B := (1 - Real.exp (-100)) * (n : ℝ)) hR hq' hcls₁ hcls₂ hwR hwn
    hE0 hE1
  have hlb := pairs_list_big_le hR hq' hcls₁ hcls₂ hwR hwn hE1
  have hcore := pairs_fixed_core (w := w) (J₀ := v3ACut n p * v3TwoLayerMCap n p)
    (lo := Real.exp (-100) / 2 * (n : ℝ)) (s := (n : ℝ) / (k : ℝ))
    (B := (1 - Real.exp (-100)) * (n : ℝ)) (K := 1 + 1 / v3L n ^ 4) (E := E)
    (U := fun i : ↥𝒮₁ => i.1) hN.hq0.le hf1 hf2 hf₁2 hcls₁.le hUd hAU
    (by rw [Finset.sum_coe_sort 𝒮₁ (fun U => U.card)]; exact pairs_label_card_le h₁)
    hw_pos (by have := hVcard.1; omega) (mul_pos (half_pos (Real.exp_pos _)) hn_pos) hlo
    (by positivity) hE0 hsmall
    (fun f₂ => if isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂ then 0
          else Real.exp (q' * (((∑ c₁, ∑ c₂, (f₁ c₁ ∩ f₂ c₂).card.choose 2)
            + ∑ U₁ ∈ 𝒮₁, ∑ c₂, (U₁ ∩ f₂ c₂).card.choose 2 : ℕ) : ℝ)))
    (fun π hπ => by
      by_cases hnear : isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ (permActHist π f)
      · left
        rw [ite_eq_left hnear]
      · right
        rw [ite_eq_right hnear]
        have hinj : Function.Injective (permActHist π f) := by
          intro c c' h
          exact v3HC_injective hR hf (Finset.map_injective _ h)
        refine ⟨le_trans (Nat.cast_le.mpr (pairs_mass_le_largeCellMass _ 𝒮₁ 𝒮₂
          (v3HC_injective hR hf₁) hinj)) (not_lt.mp hnear), le_of_eq ?_⟩
        rw [← Finset.sum_coe_sort 𝒮₁])
  refine hcore.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [← Finset.sum_filter_add_sum_filter_not (pairsLists _ _ _ _)
    (fun g => ((∑ x, g x : ℕ) : ℝ) ≤ (n : ℝ) / (100 * v3L n))]
  have hsum := add_le_add hls hlb
  have hX : 1 ≤ Real.exp (E / (n : ℝ) ^ 2) := Real.one_le_exp (by positivity)
  set X := Real.exp (E / (n : ℝ) ^ 2)
  set y := 1 / v3L n ^ 3 with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 / (100 * v3L n) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc 100 * v3L n ≤ v3L n * v3L n :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) hL) hL_pos.le
      _ = v3L n ^ 2 := by ring
      _ ≤ v3L n ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hy2 : 1 / v3L n ^ 4 ≤ y :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
  have hy3 : y ≤ 1 / 100 :=
    hy1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hL1]))
  have e : 1 / (2 * v3L n) = 50 * (1 / (100 * v3L n)) := by field_simp; norm_num
  have hsum' : (1 + y) * X + y ≤ (1 + 2 * y) * X := by
    have := mul_le_mul_of_nonneg_left hX hy0.le
    linarith only [this]
  refine (mul_le_mul hmix (mul_le_mul (by linarith only [hy2] : 1 + 1 / v3L n ^ 4 ≤ 1 + y)
    (hsum.trans hsum') ?_ (by positivity)) ?_ (by positivity)).trans ?_
  · exact add_nonneg (Finset.sum_nonneg fun g _ => mul_nonneg (div_nonneg
      (pairsListW_nonneg _ _ _ g) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
      (Finset.sum_nonneg fun g _ => mul_nonneg (div_nonneg
      (pairsListW_nonneg _ _ _ g) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
  · refine mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun g _ => mul_nonneg
      (div_nonneg (pairsListW_nonneg _ _ _ g) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
      (Finset.sum_nonneg fun g _ => mul_nonneg (div_nonneg
      (pairsListW_nonneg _ _ _ g) (Nat.cast_nonneg _)) (Real.exp_pos _).le))
  · rw [e]
    have h1 : (1 + y) * ((1 + y) * ((1 + 2 * y) * X)) = ((1 + y) * (1 + y) * (1 + 2 * y)) * X := by
      ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : (1 + y) * (1 + y) * (1 + 2 * y) ≤ 1 + 5 * y := by
      have a1 := mul_le_mul_of_nonneg_left hy3 hy0.le
      have a2 := mul_le_mul_of_nonneg_left hy3 (mul_nonneg hy0.le hy0.le)
      linarith only [a1, a2, hy0]
    linarith only [h2, hy1, hy0]

/-- The average of the overlap weight between a coloring and a fixed matching of labels. -/
lemma pairs_label_avg_le {n k : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ))
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n))}
    (h₁ : 𝒮₁ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    (h₂ : 𝒮₂ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p)) :
    ∑ f₁ ∈ v3HC n k p 𝒮₁,
        Real.exp (q' * ((∑ c₁, ∑ U₂ ∈ 𝒮₂, (f₁ c₁ ∩ U₂).card.choose 2 : ℕ) : ℝ))
      ≤ (1 + 1 / (4 * v3L n)) * ((v3HC n k p 𝒮₁).card : ℝ) := by
  have hN := v3PairNum_of_reg hR hq'
  have hL := hN.hL
  have hL_pos : 0 < v3L n := lt_of_lt_of_le (by norm_num) hL
  have hL1 : 1 ≤ v3L n := le_trans (by norm_num) hL
  have hS₂ := (Finset.mem_filter.mp h₂).2
  have hS₂' := Finset.mem_powerset.mp (Finset.mem_filter.mp h₂).1
  have hucard : ∀ i : ↥𝒮₂, i.1.card = v3ACut n p ∨ i.1.card = v3ACut n p - 1 := by
    intro i
    rcases Finset.mem_union.mp (hS₂' i.2) with h | h
    · exact Or.inl (Finset.mem_powersetCard.mp h).2
    · exact Or.inr (Finset.mem_powersetCard.mp h).2
  have hrew : ∀ g : Fin (k - 𝒮₁.card) → Finset (Fin n),
      ∑ c₁, ∑ U₂ ∈ 𝒮₂, (g c₁ ∩ U₂).card.choose 2
        = ∑ i : ↥𝒮₂, ∑ c, (i.1 ∩ g c).card.choose 2 := by
    intro g
    rw [Finset.sum_comm, ← Finset.sum_coe_sort 𝒮₂]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by rw [Finset.inter_comm]
  refine pairs_sum_le_of_avg _ _ _ _ fun f hf => ?_
  have hcls := v3PairCls_of_mem hR h₁ hf
  obtain ⟨hf1, hf2, -, -, -⟩ := (Finset.mem_filter.mp hf).2
  have hPd : ∀ i j : ↥𝒮₂, i ≠ j → Disjoint i.1 j.1 := fun i j h =>
    hS₂.1 i.2 j.2 fun h' => h (Subtype.ext h')
  obtain ⟨w, hw⟩ : ∃ w, w = n - 2 * (v3ACut n p * v3TwoLayerMCap n p) := ⟨_, rfl⟩
  have hwR : (n : ℝ) - 2 * (v3ACut n p : ℝ) * (v3TwoLayerMCap n p : ℝ) ≤ (w : ℝ) := by
    have h1 : n ≤ w + 2 * (v3ACut n p * v3TwoLayerMCap n p) := by omega
    have h2 : (n : ℝ) ≤ (w : ℝ) + 2 * ((v3ACut n p : ℝ) * (v3TwoLayerMCap n p : ℝ)) := by
      exact_mod_cast h1
    linarith only [h2]
  have hw_pos := hN.w_pos hwR
  have hVcard := (pairs_residual_card h₁).1
  have hmix := pairs_mix_sum_le (μ := ↥𝒮₂) hR hq' hcls (u := fun i => i.1.card) hucard
    (by rw [Fintype.card_coe]; exact hS₂.2) hwR
  have hcore := pairs_label_core (w := w) (J₀ := v3ACut n p * v3TwoLayerMCap n p) hN.hq0.le hf1 hf2
    hPd (by rw [Finset.sum_coe_sort 𝒮₂ (fun U => U.card)]; exact pairs_label_card_le h₂)
    hw_pos (by omega)
  have h3 : 1 / v3L n ^ 3 ≤ 1 / (4 * v3L n) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc 4 * v3L n ≤ v3L n * v3L n :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) hL) hL_pos.le
      _ = v3L n ^ 2 := by ring
      _ ≤ v3L n ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun π _ => by rw [hrew])) (hcore.trans
    (mul_le_mul_of_nonneg_left (hmix.trans (by linarith only [h3])) (Nat.cast_nonneg _)))

/-- **Lemma 12.4 (pairs that are not nearly equal).** -/
theorem v3_twoLayer_nonNear_pairs_le {n k : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ))
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n))}
    (h₁ : 𝒮₁ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    (h₂ : 𝒮₂ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p)) :
    ∑ f₁ ∈ v3HC n k p 𝒮₁, ∑ f₂ ∈ v3HC n k p 𝒮₂,
        (if isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂ then 0
          else Real.exp (q' * ((commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card : ℝ)))
      ≤ (1 + 1 / v3L n)
          * Real.exp (2 * (Real.exp q' - 1) * (v3HF n k p 𝒮₁ : ℝ) * (v3HF n k p 𝒮₂ : ℝ)
              / (n : ℝ) ^ 2)
          * ((v3HC n k p 𝒮₁).card : ℝ) * ((v3HC n k p 𝒮₂).card : ℝ) := by
  have hL : (10 : ℝ) ^ 110 ≤ v3L n := hR.hL
  have hL_pos : 0 < v3L n := lt_of_lt_of_le (by norm_num) hL
  have hd : ∀ {𝒮 : Finset (Finset (Fin n))},
      𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p) →
      (𝒮 : Set (Finset (Fin n))).PairwiseDisjoint id := fun h => (Finset.mem_filter.mp h).2.1
  set C := (1 + 1 / (2 * v3L n))
          * Real.exp (2 * (Real.exp q' - 1) * (v3HF n k p 𝒮₁ : ℝ) * (v3HF n k p 𝒮₂ : ℝ)
              / (n : ℝ) ^ 2) * ((v3HC n k p 𝒮₂).card : ℝ) with hC
  have hC0 : 0 ≤ C := by positivity
  have hrow : ∀ f₁ ∈ v3HC n k p 𝒮₁, ∑ f₂ ∈ v3HC n k p 𝒮₂,
        (if isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂ then 0
          else Real.exp (q' * ((commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card : ℝ)))
      ≤ Real.exp (q' * ((∑ c₁, ∑ U₂ ∈ 𝒮₂, (f₁ c₁ ∩ U₂).card.choose 2 : ℕ) : ℝ)) * C := by
    intro f₁ hf₁
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (pairs_fixed_left_le hR hq' h₁ h₂ hf₁)
      (Real.exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₂ hf₂ => ?_
    split_ifs
    · rw [mul_zero]
    · rw [← Real.exp_add]
      have hf₁' := (Finset.mem_filter.mp hf₁).2
      have hf₂' := (Finset.mem_filter.mp hf₂).2
      rw [commonNonLabelPairs_card_eq (hd h₁) (hd h₂) hf₁'.1 hf₁'.2.1 hf₂'.1 hf₂'.2.1]
      congr 1
      push_cast
      ring
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (pairs_label_avg_le hR hq' h₁ h₂) hC0).trans ?_
  have hnum : (1 + 1 / (4 * v3L n)) * (1 + 1 / (2 * v3L n)) ≤ 1 + 1 / v3L n := by
    have hx : 1 / v3L n ≤ 1 := by
      rw [div_le_one hL_pos]; linarith only [hL]
    have hx0 : 0 < 1 / v3L n := by positivity
    have e1 : 1 / (4 * v3L n) = (1 / v3L n) / 4 := by field_simp
    have e2 : 1 / (2 * v3L n) = (1 / v3L n) / 2 := by field_simp
    rw [e1, e2]
    nlinarith only [hx, hx0]
  rw [hC]
  have hrest : 0 ≤ Real.exp (2 * (Real.exp q' - 1) * (v3HF n k p 𝒮₁ : ℝ) * (v3HF n k p 𝒮₂ : ℝ)
              / (n : ℝ) ^ 2) * ((v3HC n k p 𝒮₁).card : ℝ) * ((v3HC n k p 𝒮₂).card : ℝ) := by
    positivity
  have h := mul_le_mul_of_nonneg_right hnum hrest
  linarith only [h]

end ChiGnpE2E
