module

public import ChiGnpE2E.V3CorrSaddle
public import ChiGnpE2E.V3CorrProd
import Mathlib.Tactic

/-!
# Transfer to Independent Labels (`V3CorrTransfer`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Lemma 16.1 of Paper 13 v4: `seamTransfer : SeamTransfer`. Coordinates are replaced one at a time
(`xfer_step`); the pairs of labels that share an edge are summed with the overlap bound (163).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: The overlap sum (163) -/

/-- Pairs `W, U` with `|W| = t ≤ t' = |U|` that share an edge, `W` fixed. No containment term is needed
when the second set is the larger one. -/
theorem overlap_le {n t t' : ℕ} {p : ℝ} (h : FlNum n t' p) (ht : t ≤ t') {W : Finset (Fin n)}
    (hW : W.card = t) :
    ∑ U ∈ ((Finset.univ : Finset (Fin n)).powersetCard t').filter
        (fun U => U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U)),
        (1 - p) ^ (indepEdges W ∪ indepEdges U).card
      ≤ (1 - p) ^ (t.choose 2)
        * (v3Mu n p t' * ((t' : ℝ) ^ 9 / (n : ℝ) ^ 2) + (t' : ℝ) ^ 7 / (n : ℝ)) := by
  have hxp : 0 < 1 - p := by linarith only [h.hp1]
  have hμ : 0 ≤ v3Mu n p t' := v3Mu_nonneg n t' (by linarith only [h.hp1])
  have ha := h.ha'
  have hn := h.hn0
  set B : ℝ := v3Mu n p t' * ((t' : ℝ) ^ 8 / (n : ℝ) ^ 2) + (t' : ℝ) ^ 6 / (n : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hfib : ∀ r ∈ Finset.Icc 2 t',
      ∑ U ∈ ((Finset.univ : Finset (Fin n)).powersetCard t').filter (fun U => U ≠ W ∧ (W ∩ U).card = r),
        (1 - p) ^ (indepEdges W ∪ indepEdges U).card ≤ (1 - p) ^ (t.choose 2) * B := by
    intro r hr
    have hr2 := (Finset.mem_Icc.mp hr).1
    set 𝒟 := ((Finset.univ : Finset (Fin n)).powersetCard t').filter (fun U => U ≠ W ∧ (W ∩ U).card = r)
    rcases Finset.eq_empty_or_nonempty 𝒟 with he | ⟨U₀, hU₀⟩
    · rw [he, Finset.sum_empty]; positivity
    have h0 := Finset.mem_filter.mp hU₀
    have hU₀c := (Finset.mem_powersetCard.mp h0.1).2
    have hrt : r ≤ t := by rw [← h0.2.2, ← hW]; exact Finset.card_le_card Finset.inter_subset_left
    have hrt' : r < t' := by
      rcases lt_or_eq_of_le (hrt.trans ht) with h1 | h1
      · exact h1
      · exfalso
        have h2 : W ∩ U₀ = U₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [h0.2.2, hU₀c, h1])
        have h3 : W ∩ U₀ = W := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [h0.2.2, hW]; omega)
        exact h0.2.1 (h2.symm.trans h3)
    have hBr : r.choose 2 ≤ t'.choose 2 := Nat.choose_le_choose 2 hrt'.le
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
    have hgoal : (t.choose r : ℝ) * ((n - t).choose (t' - r) : ℝ)
        * (1 - p) ^ (t'.choose 2 - r.choose 2) ≤ B := by
      have hnn1 : 0 ≤ v3Mu n p t' * ((t' : ℝ) ^ 8 / (n : ℝ) ^ 2) := by positivity
      have hnn2 : 0 ≤ (t' : ℝ) ^ 6 / (n : ℝ) := by positivity
      rcases le_total (2 * r) t' with hlow | hhigh
      · have := fl_term_low h ht le_rfl hrt hrt'.le (fl_low_factor h hr2 hlow)
        linarith only [this, hnn2]
      · have := fl_term_high h ht (Nat.sub_le _ _) le_rfl hrt hrt' hhigh
        linarith only [this, hnn1]
    calc (𝒟.card : ℝ) * ((1 - p) ^ (t.choose 2) * (1 - p) ^ (t'.choose 2 - r.choose 2))
        ≤ (t.choose r : ℝ) * ((n - t).choose (t' - r) : ℝ)
            * ((1 - p) ^ (t.choose 2) * (1 - p) ^ (t'.choose 2 - r.choose 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (1 - p) ^ (t.choose 2) * ((t.choose r : ℝ) * ((n - t).choose (t' - r) : ℝ)
            * (1 - p) ^ (t'.choose 2 - r.choose 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgoal (by positivity)
  have hmaps : ∀ U ∈ ((Finset.univ : Finset (Fin n)).powersetCard t').filter
      (fun U => U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U)), (W ∩ U).card ∈ Finset.Icc 2 t' := by
    intro U hU
    obtain ⟨h1, -, h2⟩ := Finset.mem_filter.mp hU
    rw [not_disjoint_indepEdges_iff] at h2
    exact Finset.mem_Icc.mpr ⟨h2, (Finset.card_le_card Finset.inter_subset_right).trans
      (Finset.mem_powersetCard.mp h1).2.le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsum : ∑ r ∈ Finset.Icc 2 t', ∑ U ∈ (((Finset.univ : Finset (Fin n)).powersetCard t').filter
      (fun U => U ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges U))).filter (fun U => (W ∩ U).card = r),
        (1 - p) ^ (indepEdges W ∪ indepEdges U).card
      ≤ ∑ _r ∈ Finset.Icc 2 t', (1 - p) ^ (t.choose 2) * B := by
    refine Finset.sum_le_sum fun r hr => le_trans ?_ (hfib r hr)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro U hU
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hU
    obtain ⟨h3, h4, -⟩ := Finset.mem_filter.mp h1
    exact Finset.mem_filter.mpr ⟨h3, h4, h2⟩
  refine hsum.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.Icc 2 t').card : ℝ) ≤ t' := by
    rw [Nat.card_Icc]; exact_mod_cast (show t' + 1 - 2 ≤ t' by omega)
  calc _ ≤ (t' : ℝ) * ((1 - p) ^ (t.choose 2) * B) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [hB]; ring

/-! ### Part 2: Replacing one coordinate -/

/-- Forcing a set of pairs to be absent. -/
theorem gnp_force {n : ℕ} {p : ℝ} (W : Finset (Fin n)) (g : SimpleGraph (Fin n) → ℝ)
    (hg : ∀ G, g (graphOfFinset (G.edgeFinset \ indepEdges W)) = g G) :
    gnpExp n p (fun G => if isIndepSet G W then g G else 0)
      = (1 - p) ^ (W.card.choose 2) * gnpExp n p g := by
  have h := gnpExp_indicator_disjoint_eq n p (indepEdges W) (indepEdges_subset_edgePairs W) g
  simp only [hg] at h
  rw [card_indepEdges] at h
  rw [← h]
  congr 1; funext G
  by_cases hc : isIndepSet G W
  · rw [ite_eq_left hc, ite_eq_left ((isIndepSet_iff_disjoint_edgeFinset G W).mp hc)]
  · rw [ite_eq_right hc, ite_eq_right fun h' => hc ((isIndepSet_iff_disjoint_edgeFinset G W).mpr h')]

theorem indep_erased {n : ℕ} {G : SimpleGraph (Fin n)} {W V : Finset (Fin n)}
    (h : Disjoint (indepEdges W) (indepEdges V)) :
    isIndepSet (graphOfFinset (G.edgeFinset \ indepEdges W)) V ↔ isIndepSet G V := by
  rw [isIndepSet_iff_disjoint_edgeFinset, isIndepSet_iff_disjoint_edgeFinset,
    edgeFinset_graphOfFinset (Finset.sdiff_subset.trans (edgeFinset_subset_edgePairs G)),
    Finset.disjoint_left, Finset.disjoint_left]
  refine forall₂_congr fun e he => ?_
  rw [Finset.mem_sdiff, not_and_not_right]
  exact ⟨fun h1 h2 => (Finset.disjoint_left.mp h) (h1 h2) he, fun h1 h2 => absurd h2 h1⟩

/-- Probability that a set is independent. -/
theorem gnp_indep {n : ℕ} (p : ℝ) (W : Finset (Fin n)) :
    gnpExp n p (fun G => if isIndepSet G W then (1 : ℝ) else 0) = (1 - p) ^ (W.card.choose 2) := by
  rw [gnp_force W (fun _ => 1) (fun _ => rfl), gnpExp_const, mul_one]

theorem gnp_indep_two {n : ℕ} (p : ℝ) (W V : Finset (Fin n)) :
    gnpExp n p (fun G => (if isIndepSet G W then (1 : ℝ) else 0) * (if isIndepSet G V then 1 else 0))
      = (1 - p) ^ (indepEdges W ∪ indepEdges V).card := by
  have h := gnpExp_indicator_disjoint_eq n p (indepEdges W ∪ indepEdges V)
    (Finset.union_subset (indepEdges_subset_edgePairs W) (indepEdges_subset_edgePairs V))
    (fun _ => (1 : ℝ))
  rw [gnpExp_const, mul_one] at h
  rw [← h]
  congr 1; funext G
  have e : Disjoint (indepEdges W ∪ indepEdges V) G.edgeFinset ↔ isIndepSet G W ∧ isIndepSet G V := by
    rw [Finset.disjoint_union_left, isIndepSet_iff_disjoint_edgeFinset, isIndepSet_iff_disjoint_edgeFinset]
  by_cases h1 : isIndepSet G W <;> by_cases h2 : isIndepSet G V <;> simp [e, h1, h2]

/-- Marginal probability of a label. -/
noncomputable def lr (p : ℝ) {n : ℕ} (W : Finset (Fin n)) : ℝ := (1 - p) ^ (W.card.choose 2)

/-- The labels in `D` are independent, the others are read off the graph. -/
noncomputable def mixE (n : ℕ) (p : ℝ) (Λ D : Finset (Finset (Fin n)))
    (f : Finset (Finset (Fin n)) → ℝ) : ℝ :=
  gnpExp n p (fun G => prodExp D (lr p) (fun Y => f (Y ∪ (Λ \ D).filter (isIndepSet G))))

/-- Second difference of `f` in the directions `W` and `V`. -/
noncomputable def diff2 {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (W V : α) (S : Finset α) : ℝ :=
  f (insert W (insert V S)) - f (insert V S) - f (insert W S) + f S

theorem telescoping {α : Type*} [DecidableEq α] {Λ : Finset α} {f : Finset α → ℝ} {W : α} {c : α → ℝ} {N : Finset α}
    (hN : N ⊆ Λ) (hf : ∀ S ⊆ Λ, ∀ V ∈ N, |diff2 f W V S| ≤ c V) :
    ∀ T ⊆ N, ∀ S ⊆ Λ, |(f (insert W (S ∪ T)) - f (S ∪ T)) - (f (insert W S) - f S)| ≤ ∑ V ∈ T, c V := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ S _; simp
  | insert V T hV ih =>
    intro hT S hS
    have hT' := (Finset.insert_subset_iff.mp hT)
    have h1 := ih hT'.2 S hS
    have h2 := hf (S ∪ T) (Finset.union_subset hS (hT'.2.trans hN)) V hT'.1
    rw [Finset.sum_insert hV, Finset.union_insert]
    unfold diff2 at h2
    have e : (f (insert W (insert V (S ∪ T))) - f (insert V (S ∪ T))) - (f (insert W S) - f S)
        = (f (insert W (insert V (S ∪ T))) - f (insert V (S ∪ T)) - f (insert W (S ∪ T)) + f (S ∪ T))
          + ((f (insert W (S ∪ T)) - f (S ∪ T)) - (f (insert W S) - f S)) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add h2 h1)

theorem lr_mem {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (W : Finset (Fin n)) :
    0 < lr p W ∧ lr p W ≤ 1 := by
  unfold lr
  exact ⟨pow_pos (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩

/-- Labels that share an edge with `W`. -/
noncomputable def nbr {n : ℕ} (Λ : Finset (Finset (Fin n))) (W : Finset (Fin n)) :
    Finset (Finset (Fin n)) := Λ.filter fun V => V ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges V)

/-- **Replacing the coordinate of one label.** -/
theorem xfer_step {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Λ D : Finset (Finset (Fin n))}
    (hD : D ⊆ Λ) {W : Finset (Fin n)} (hW : W ∈ Λ) (hWD : W ∉ D) {f : Finset (Finset (Fin n)) → ℝ}
    {c : Finset (Fin n) → ℝ} (hc : ∀ V, 0 ≤ c V)
    (hf : ∀ S ⊆ Λ, ∀ V ∈ nbr Λ W, |diff2 f W V S| ≤ c V) :
    |mixE n p Λ (insert W D) f - mixE n p Λ D f|
      ≤ ∑ V ∈ nbr Λ W, c V * (2 * (1 - p) ^ (indepEdges W ∪ indepEdges V).card) := by
  have hr01 : Prob01 D (lr p) := fun V _ => ⟨(lr_mem hp0 hp1 V).1.le, (lr_mem hp0 hp1 V).2⟩
  obtain ⟨hr0, hr1⟩ := lr_mem hp0 hp1 W
  set R := Λ \ insert W D with hR
  have hΛD : Λ \ D = insert W R := by
    ext V; simp only [hR, Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : V = W
      · exact Or.inl h
      · exact Or.inr ⟨h1, h, h2⟩
    · rintro (rfl | ⟨h1, -, h3⟩)
      · exact ⟨hW, hWD⟩
      · exact ⟨h1, h3⟩
  have hWR : W ∉ R := by simp [hR]
  have hRΛ : R ⊆ Λ := Finset.sdiff_subset
  let A : SimpleGraph (Fin n) → Finset (Finset (Fin n)) := fun G => R.filter (isIndepSet G)
  let B : SimpleGraph (Fin n) → Finset (Finset (Fin n)) := fun G =>
    (A G).filter fun V => Disjoint (indepEdges W) (indepEdges V)
  let N : SimpleGraph (Fin n) → Finset (Finset (Fin n)) := fun G =>
    (A G).filter fun V => ¬ Disjoint (indepEdges W) (indepEdges V)
  let Δ : Finset (Finset (Fin n)) → ℝ := fun Z => f (insert W Z) - f Z
  let h : SimpleGraph (Fin n) → ℝ := fun G => prodExp D (lr p) (fun Y => Δ (Y ∪ A G))
  let h0 : SimpleGraph (Fin n) → ℝ := fun G => prodExp D (lr p) (fun Y => Δ (Y ∪ B G))
  let ind : SimpleGraph (Fin n) → ℝ := fun G => if isIndepSet G W then 1 else 0
  have e1 : mixE n p Λ (insert W D) f - mixE n p Λ D f
      = gnpExp n p (fun G => (lr p W - ind G) * h G) := by
    unfold mixE gnpExp
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [← mul_sub]
    congr 1
    beta_reduce
    rw [pe_insert hWD, hΛD]
    have e2 : prodExp D (lr p) (fun Y => f (insert W Y ∪ R.filter (isIndepSet G)))
        = prodExp D (lr p) (fun Y => f (insert W (Y ∪ A G))) :=
      pe_congr fun Y _ => by rw [Finset.insert_union]
    have e3 : h G = prodExp D (lr p) (fun Y => f (insert W (Y ∪ A G)))
        - prodExp D (lr p) (fun Y => f (Y ∪ A G)) := by
      rw [← pe_sub]
    rw [e2, e3]
    by_cases hG : isIndepSet G W
    · have e4 : (insert W R).filter (isIndepSet G) = insert W (A G) := by
        rw [Finset.filter_insert, ite_eq_left hG]
      have e5 : prodExp D (lr p) (fun Y => f (Y ∪ insert W (A G)))
          = prodExp D (lr p) (fun Y => f (insert W (Y ∪ A G))) :=
        pe_congr fun Y _ => by rw [Finset.union_insert]
      rw [e4, e5]
      simp only [ind, hG, ite_true, A]; ring
    · have e4 : (insert W R).filter (isIndepSet G) = A G := by
        rw [Finset.filter_insert, ite_eq_right hG]
      rw [e4]
      simp only [ind, hG, ite_false, A]; ring
  have e2 : gnpExp n p (fun G => (lr p W - ind G) * h0 G) = 0 := by
    have hinv : ∀ G, h0 (graphOfFinset (G.edgeFinset \ indepEdges W)) = h0 G := by
      intro G
      have : B (graphOfFinset (G.edgeFinset \ indepEdges W)) = B G := by
        ext V
        simp only [B, A, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, (indep_erased h3).mp h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, (indep_erased h3).mpr h2⟩, h3⟩
      simp only [h0, this]
    have h1 := gnp_force (p := p) W h0 hinv
    have h2 : (fun G => (lr p W - ind G) * h0 G)
        = fun G => lr p W * h0 G + (-1) * (if isIndepSet G W then h0 G else 0) := by
      funext G; simp only [ind]; split_ifs <;> ring
    rw [h2, gnpExp_add, gnpExp_mul_const, gnpExp_mul_const, h1]
    unfold lr; ring
  have hNsub : ∀ G, N G ⊆ nbr Λ W := by
    intro G V hV
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hV
    have h3 := (Finset.mem_filter.mp h1).1
    exact Finset.mem_filter.mpr ⟨hRΛ h3, fun h => hWR (h ▸ h3), h2⟩
  have hAB : ∀ G, A G = B G ∪ N G := fun G => (Finset.filter_union_filter_not_eq _ _).symm
  have hhh : ∀ G, |h G - h0 G| ≤ ∑ V ∈ N G, c V := by
    intro G
    have h1 : h G - h0 G = prodExp D (lr p) (fun Y => Δ (Y ∪ A G) - Δ (Y ∪ B G)) := (pe_sub _ _ _ _).symm
    rw [h1]
    refine (pe_abs_le hr01 _).trans ?_
    rw [← pe_const D (lr p) (∑ V ∈ N G, c V)]
    refine pe_mono hr01 fun Y hY => ?_
    have hS : Y ∪ B G ⊆ Λ := Finset.union_subset (hY.trans hD)
      (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hRΛ)
    have h2 := telescoping (Finset.filter_subset _ _) hf (N G) (hNsub G) (Y ∪ B G) hS
    have h3 : Y ∪ B G ∪ N G = Y ∪ A G := by rw [Finset.union_assoc, ← hAB]
    rw [h3] at h2
    exact h2
  have e3 : mixE n p Λ (insert W D) f - mixE n p Λ D f
      = gnpExp n p (fun G => (lr p W - ind G) * (h G - h0 G)) := by
    have h1 : (fun G => (lr p W - ind G) * (h G - h0 G))
        = fun G => (lr p W - ind G) * h G + (-1) * ((lr p W - ind G) * h0 G) := by funext G; ring
    rw [e1, h1, gnpExp_add, gnpExp_mul_const, e2]; ring
  have hbd : ∀ G, |(lr p W - ind G) * (h G - h0 G)|
      ≤ ∑ V ∈ nbr Λ W, c V * (lr p W * (if isIndepSet G V then 1 else 0)
          + ind G * (if isIndepSet G V then 1 else 0)) := by
    intro G
    have hi0 : 0 ≤ ind G := by simp only [ind]; split_ifs <;> norm_num
    rw [abs_mul]
    have h1 : |lr p W - ind G| ≤ lr p W + ind G := by
      rw [abs_le]; constructor <;> linarith
    have h2 : ∑ V ∈ N G, c V ≤ ∑ V ∈ nbr Λ W, c V * (if isIndepSet G V then 1 else 0) := by
      have h3 : ∑ V ∈ N G, c V = ∑ V ∈ N G, c V * (if isIndepSet G V then 1 else 0) := by
        refine Finset.sum_congr rfl fun V hV => ?_
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hV).1).2
        simp [this]
      rw [h3]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hNsub G) fun V _ _ =>
        mul_nonneg (hc V) (by split_ifs <;> norm_num)
    calc _ ≤ (lr p W + ind G) * ∑ V ∈ nbr Λ W, c V * (if isIndepSet G V then 1 else 0) :=
          mul_le_mul h1 ((hhh G).trans h2) (abs_nonneg _) (by linarith)
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun V _ => by ring
  have hE : |gnpExp n p (fun G => (lr p W - ind G) * (h G - h0 G))|
      ≤ gnpExp n p (fun G => ∑ V ∈ nbr Λ W, c V * (lr p W * (if isIndepSet G V then 1 else 0)
          + ind G * (if isIndepSet G V then 1 else 0))) := by
    rw [abs_le]
    constructor
    · have := gnpExp_mono hp0.le hp1.le (f := fun G => (-1) * ∑ V ∈ nbr Λ W,
          c V * (lr p W * (if isIndepSet G V then 1 else 0) + ind G * (if isIndepSet G V then 1 else 0)))
          (g := fun G => (lr p W - ind G) * (h G - h0 G)) fun G => by
        have := (abs_le.mp (hbd G)).1; linarith
      rw [gnpExp_mul_const] at this; linarith
    · exact gnpExp_mono hp0.le hp1.le fun G => (abs_le.mp (hbd G)).2
  rw [e3]
  refine hE.trans (le_of_eq_of_le ?_ (Finset.sum_le_sum (f := fun V => c V * (lr p W * lr p V
    + (1 - p) ^ (indepEdges W ∪ indepEdges V).card)) fun V _ => ?_))
  · rw [gnpExp_eq_powersetExp, fl_exp_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [fl_exp_const_mul, fl_exp_add, fl_exp_const_mul]
    congr 2
    · congr 1
      rw [← gnpExp_eq_powersetExp (n := n) p (fun G => if isIndepSet G V then (1 : ℝ) else 0)]
      exact gnp_indep p V
    · rw [← gnpExp_eq_powersetExp (n := n) p
        (fun G => ind G * (if isIndepSet G V then (1 : ℝ) else 0))]
      exact gnp_indep_two p W V
  · refine mul_le_mul_of_nonneg_left ?_ (hc V)
    have h1 : lr p W * lr p V ≤ (1 - p) ^ (indepEdges W ∪ indepEdges V).card := by
      unfold lr
      rw [← pow_add]
      refine pow_le_pow_of_le_one (by linarith) (by linarith) ?_
      rw [← card_indepEdges, ← card_indepEdges]
      exact Finset.card_union_le _ _
    linarith

/-- **Replacing all coordinates.** -/
theorem xfer_all {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (Λ : Finset (Finset (Fin n)))
    {f : Finset (Finset (Fin n)) → ℝ} {c : Finset (Fin n) → Finset (Fin n) → ℝ} (hc : ∀ W V, 0 ≤ c W V)
    (hf : ∀ S ⊆ Λ, ∀ W ∈ Λ, ∀ V ∈ nbr Λ W, |diff2 f W V S| ≤ c W V) :
    |gnpExp n p (fun G => f (Λ.filter (isIndepSet G))) - prodExp Λ (lr p) f|
      ≤ ∑ W ∈ Λ, ∑ V ∈ nbr Λ W, c W V * (2 * (1 - p) ^ (indepEdges W ∪ indepEdges V).card) := by
  have key : ∀ D ⊆ Λ, |mixE n p Λ D f - mixE n p Λ ∅ f|
      ≤ ∑ W ∈ D, ∑ V ∈ nbr Λ W, c W V * (2 * (1 - p) ^ (indepEdges W ∪ indepEdges V).card) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp
    | insert W D hW ih =>
      intro hD
      obtain ⟨h1, h2⟩ := Finset.insert_subset_iff.mp hD
      have a := xfer_step hp0 hp1 h2 h1 hW (hc W) fun S hS V hV => hf S hS W h1 V hV
      rw [Finset.sum_insert hW]
      have e : mixE n p Λ (insert W D) f - mixE n p Λ ∅ f
          = (mixE n p Λ (insert W D) f - mixE n p Λ D f) + (mixE n p Λ D f - mixE n p Λ ∅ f) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add a (ih h2))
  have h := key Λ (Finset.Subset.refl _)
  have e1 : mixE n p Λ Λ f = prodExp Λ (lr p) f := by
    unfold mixE
    simp only [Finset.sdiff_self, Finset.filter_empty, Finset.union_empty]
    exact gnpExp_const _ _
  have e2 : mixE n p Λ ∅ f = gnpExp n p (fun G => f (Λ.filter (isIndepSet G))) := by
    unfold mixE
    simp only [pe_empty, Finset.empty_union, Finset.sdiff_empty]
  rw [e1, e2, abs_sub_comm] at h
  exact h

/-! ### Part 3: The mixed difference of the logarithm -/

theorem log_mixed {Z a b : ℝ} (hZ : 0 < Z) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log (Z + a + b) - Real.log (Z + b) ≤ Real.log (Z + a) - Real.log Z ∧
    0 ≤ Real.log (Z + a + b) - Real.log (Z + b) ∧
    (Real.log (Z + a) - Real.log Z) - (Real.log (Z + a + b) - Real.log (Z + b))
      ≤ (Real.log (Z + a) - Real.log Z) * (Real.log (Z + b) - Real.log Z) := by
  have h1 : 0 < Z + a := by linarith
  have h2 : 0 < Z + b := by linarith
  have h3 : 0 < Z + a + b := by linarith
  have hβ : 0 ≤ Real.log (Z + b) - Real.log Z := sub_nonneg.mpr (Real.log_le_log hZ (by linarith))
  refine ⟨?_, sub_nonneg.mpr (Real.log_le_log h2 (by linarith)), ?_⟩
  · rw [← Real.log_div h3.ne' h2.ne', ← Real.log_div h1.ne' hZ.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ h2 hZ]; nlinarith [mul_nonneg ha hb]
  · set y := Real.log (Z + b) - Real.log Z with hy
    set l := a / (Z + a) with hl
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := by rw [hl, div_le_one h1]; linarith
    -- Jensen for `exp` between `0` and `-y`
    have hJ := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-y)) (show 0 ≤ 1 - l by linarith) hl0
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hJ
    have hey : Real.exp (-y) = Z / (Z + b) := by
      rw [hy, neg_sub, Real.exp_sub, Real.exp_log hZ, Real.exp_log h2]
    have e1 : 1 - l + l * Real.exp (-y) = Z * (Z + a + b) / ((Z + a) * (Z + b)) := by
      rw [hey, hl]; field_simp; ring
    rw [e1] at hJ
    have h4 := Real.log_le_log (Real.exp_pos _) hJ
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_mul hZ.ne' h3.ne',
      Real.log_mul h1.ne' h2.ne'] at h4
    have h5 : l ≤ Real.log (Z + a) - Real.log Z := by
      rw [← Real.log_div h1.ne' hZ.ne']
      have h6 := Real.one_sub_inv_le_log_of_pos (div_pos h1 hZ)
      refine le_trans (le_of_eq ?_) h6
      rw [hl, inv_div]; field_simp; ring
    have h7 := mul_le_mul_of_nonneg_right h5 hβ
    linarith

theorem test_mixed {g : ℝ → ℝ} {c₁ c₂ : ℝ} (hg : ContDiff ℝ 2 g) (h1 : ∀ x, |deriv g x| ≤ c₁)
    (h2 : ∀ x, |deriv (deriv g) x| ≤ c₂) {x α α' β P P' : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (haP : α ≤ P) (hbP : β ≤ P') (hd : 0 ≤ α - α') (hd2 : α - α' ≤ α * β) :
    |g (x + β + α') - g (x + β) - g (x + α) + g x| ≤ (c₁ + c₂) * (P * P') := by
  have hdg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdg' : Differentiable ℝ (deriv g) := by
    have : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv (n := 1)).mp hg |>.2.2
    exact this.differentiable (by norm_num)
  have hc1 : 0 ≤ c₁ := (abs_nonneg _).trans (h1 0)
  have hc2 : 0 ≤ c₂ := (abs_nonneg _).trans (h2 0)
  have lip : ∀ u v, |g u - g v| ≤ c₁ * |u - v| := fun u v => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Set.univ) (x := v) (y := u)
      (C := c₁) (fun z _ => hdg z) (fun z _ => by rw [Real.norm_eq_abs]; exact h1 z) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    simpa [Real.norm_eq_abs] using this
  have lip' : ∀ u v, |deriv g u - deriv g v| ≤ c₂ * |u - v| := fun u v => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv g) (s := Set.univ) (x := v) (y := u)
      (C := c₂) (fun z _ => hdg' z) (fun z _ => by rw [Real.norm_eq_abs]; exact h2 z) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    simpa [Real.norm_eq_abs] using this
  have hP : α * β ≤ P * P' := mul_le_mul haP hbP hb (ha.trans haP)
  have a1 : |g (x + β + α') - g (x + β + α)| ≤ c₁ * (α * β) := by
    refine (lip _ _).trans (mul_le_mul_of_nonneg_left ?_ hc1)
    have : x + β + α' - (x + β + α) = -(α - α') := by ring
    rw [this, abs_neg, abs_of_nonneg hd]; exact hd2
  have a2 : |(g (x + β + α) - g (x + β)) - (g (x + α) - g x)| ≤ c₂ * (α * β) := by
    let G : ℝ → ℝ := fun t => g (x + t + α) - g (x + t)
    have hG : ∀ t, HasDerivAt G (deriv g (x + t + α) - deriv g (x + t)) t := by
      intro t
      have e1 : HasDerivAt (fun t => x + t + α) 1 t := by
        simpa using ((hasDerivAt_id t).const_add x).add_const α
      have e2 : HasDerivAt (fun t => x + t) 1 t := by simpa using (hasDerivAt_id t).const_add x
      have e3 := (hdg (x + t + α)).hasDerivAt.comp t e1
      have e4 := (hdg (x + t)).hasDerivAt.comp t e2
      rw [mul_one] at e3 e4
      exact e3.sub e4
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := G) (s := Set.univ) (x := 0) (y := β)
      (C := c₂ * α) (fun z _ => (hG z).differentiableAt) (fun z _ => by
        rw [(hG z).deriv, Real.norm_eq_abs]
        refine (lip' _ _).trans (le_of_eq ?_)
        have : x + z + α - (x + z) = α := by ring
        rw [this, abs_of_nonneg ha]) convex_univ (Set.mem_univ _) (Set.mem_univ _)
    simp only [G, Real.norm_eq_abs, sub_zero, add_zero, abs_of_nonneg hb] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have e : g (x + β + α') - g (x + β) - g (x + α) + g x
      = (g (x + β + α') - g (x + β + α)) + ((g (x + β + α) - g (x + β)) - (g (x + α) - g x)) := by ring
  rw [e]
  calc _ ≤ c₁ * (α * β) + c₂ * (α * β) := (abs_add_le _ _).trans (add_le_add a1 a2)
    _ = (c₁ + c₂) * (α * β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (by linarith)

/-- The contribution of a new label to a matching sum. -/
noncomputable def inc {n : ℕ} (m : ℕ) (w : Finset (Finset (Fin n)) → ℝ) (F : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) : ℝ :=
  ∑ M ∈ (matchingsIn m F).filter (fun M => (∀ U ∈ M, Disjoint U W) ∧ M.card + 1 ≤ m), w (insert W M)

theorem inc_nonneg {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} (hw : ∀ M, 0 ≤ w M)
    (F : Finset (Finset (Fin n))) (W : Finset (Fin n)) : 0 ≤ inc m w F W :=
  Finset.sum_nonneg fun _ _ => hw _

/-- A label that meets `W` does not change the contribution of `W`. -/
theorem inc_insert {n m : ℕ} (w : Finset (Finset (Fin n)) → ℝ) (F : Finset (Finset (Fin n)))
    {W V : Finset (Fin n)} (h : ¬ Disjoint V W) : inc m w (insert V F) W = inc m w F W := by
  unfold inc
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext M
  simp only [Finset.mem_filter, mem_matchingsIn_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    refine ⟨⟨fun U hU => ?_, h2, h3⟩, h4, h5⟩
    rcases Finset.mem_insert.mp (h1 hU) with rfl | h6
    · exact absurd (h4 _ hU) h
    · exact h6
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    exact ⟨⟨h1.trans (Finset.subset_insert _ _), h2, h3⟩, h4, h5⟩

theorem inc_le {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} {Λ F : Finset (Finset (Fin n))}
    {P : Finset (Fin n) → ℝ} (H : Priced m w Λ P) (hF : F ⊆ Λ) {W : Finset (Fin n)} (hW : W ∈ Λ) :
    inc m w F W ≤ (Real.exp (P W) - 1) * flZ m w F := by
  have h0 : 0 ≤ Real.exp (P W) - 1 := by linarith [Real.one_le_exp (H.nonneg W hW)]
  unfold inc flZ
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun M hM => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M _ _ =>
      mul_nonneg h0 (H.pos M).le)
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hM
  exact H.ins M (matchingsIn_mono_fl hF h1) W hW h2 h3

theorem log_inc_le {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} {Λ F : Finset (Finset (Fin n))}
    {P : Finset (Fin n) → ℝ} (H : Priced m w Λ P) (hF : F ⊆ Λ) {W : Finset (Fin n)} (hW : W ∈ Λ) :
    0 ≤ Real.log (flZ m w (insert W F)) - Real.log (flZ m w F) ∧
      Real.log (flZ m w (insert W F)) - Real.log (flZ m w F) ≤ P W := by
  have hZ := flZ_pos (m := m) H.pos F
  by_cases h : W ∈ F
  · rw [Finset.insert_eq_of_mem h, sub_self]; exact ⟨le_rfl, H.nonneg W hW⟩
  have e : flZ m w (insert W F) = flZ m w F + inc m w F W := flZ_insert w h
  have h0 := inc_nonneg (m := m) (fun M => (H.pos M).le) F W
  have h1 := inc_le H hF hW
  rw [e]
  refine ⟨sub_nonneg.mpr (Real.log_le_log hZ (by linarith)), ?_⟩
  rw [← Real.log_div (by linarith) hZ.ne', Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hZ]
  linarith

/-- The mixed difference of a test function of `log Z` for two labels that intersect. -/
theorem diff2_log {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} {Λ T : Finset (Finset (Fin n))}
    {P : Finset (Fin n) → ℝ} (H : Priced m w Λ P) (hT : T ⊆ Λ) {W V : Finset (Fin n)} (hW : W ∈ Λ)
    (hV : V ∈ Λ) (hne : V ≠ W) (hdis : ¬ Disjoint V W) {g : ℝ → ℝ} {c₁ c₂ : ℝ} (hg : ContDiff ℝ 2 g)
    (h1 : ∀ x, |deriv g x| ≤ c₁) (h2 : ∀ x, |deriv (deriv g) x| ≤ c₂) :
    |diff2 (fun X => g (Real.log (flZ m w X))) W V T| ≤ (c₁ + c₂) * (P W * P V) := by
  have hc1 : 0 ≤ c₁ := (abs_nonneg _).trans (h1 0)
  have hc2 : 0 ≤ c₂ := (abs_nonneg _).trans (h2 0)
  have hr : 0 ≤ (c₁ + c₂) * (P W * P V) :=
    mul_nonneg (by linarith) (mul_nonneg (H.nonneg W hW) (H.nonneg V hV))
  unfold diff2
  beta_reduce
  by_cases hWT : W ∈ T
  · rw [Finset.insert_eq_of_mem hWT, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hWT)]
    simpa using hr
  by_cases hVT : V ∈ T
  · rw [Finset.insert_eq_of_mem hVT]; simpa using hr
  have hZ := flZ_pos (m := m) H.pos T
  have hWT' : W ∉ insert V T := by simp [hne.symm, hWT]
  have ha := inc_nonneg (m := m) (fun M => (H.pos M).le) T W
  have hb := inc_nonneg (m := m) (fun M => (H.pos M).le) T V
  have e1 : flZ m w (insert W T) = flZ m w T + inc m w T W := flZ_insert w hWT
  have e2 : flZ m w (insert V T) = flZ m w T + inc m w T V := flZ_insert w hVT
  have e3 : flZ m w (insert W (insert V T)) = flZ m w T + inc m w T W + inc m w T V := by
    have : flZ m w (insert W (insert V T)) = flZ m w (insert V T) + inc m w (insert V T) W :=
      flZ_insert w hWT'
    rw [this, e2, inc_insert w T hdis]; ring
  have p1 := log_inc_le H hT hW
  have p2 := log_inc_le H hT hV
  obtain ⟨m1, m2, m3⟩ := log_mixed hZ ha hb
  rw [e1] at p1
  rw [e2] at p2
  have key := test_mixed hg h1 h2 (x := Real.log (flZ m w T))
    (α := Real.log (flZ m w T + inc m w T W) - Real.log (flZ m w T))
    (α' := Real.log (flZ m w T + inc m w T W + inc m w T V) - Real.log (flZ m w T + inc m w T V))
    (β := Real.log (flZ m w T + inc m w T V) - Real.log (flZ m w T)) (P := P W) (P' := P V)
    p1.1 p2.1 p1.2 p2.2 (by linarith) m3
  rw [e1, e2, e3]
  simp only [add_sub_cancel] at key
  exact key

/-! ### Part 4: The sum over pairs of labels -/

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem p_le_half (S : SZ n k p) : p ≤ 1 / 2 := by
  have h1 := v3q_ge_p S.hp1
  rw [S.q_eq] at h1
  have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6) S.hH
  linarith

theorem a_le_cube (S : SZ n k p) : (v3ACut n p : ℝ) ≤ v3L n ^ 3 := by
  have h1 := S.aCut_loc.2.1
  have h2 := S.s0_bounds.2
  have h3 := S.HL
  have h4 := S.hL
  have h5 := S.hH
  have hL := S.L_pos
  have h6 : 2 * v3H p * v3L n ≤ v3L n * v3L n := by nlinarith
  have h7 : 2 * (v3L n * v3L n) ≤ v3L n * (v3L n * v3L n) := by gcongr; linarith
  have h8 : v3L n * (v3L n * v3L n) = v3L n ^ 3 := by ring
  nlinarith

theorem flNum (S : SZ n k p) {t : ℕ}
    (ht : t ∈ ({v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} : Finset ℕ)) : FlNum n t p := by
  have ha := S.a_nat
  have hloc := S.aCut_loc
  have hH := S.hH
  have hH0 := S.H_pos
  have hs := S.s0_pos
  have hsb := S.s0_big
  have hn := S.n_pos
  have hsH := S.s0_bigH
  have hu' : t ≤ v3ACut n p ∧ v3ACut n p ≤ t + 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega
  have h1 : (v3ACut n p : ℝ) ≤ t + 2 := by exact_mod_cast hu'.2
  have h2 : (t : ℝ) ≤ v3ACut n p := by exact_mod_cast hu'.1
  have ht10 : 10 ≤ t := by
    have : (10 : ℝ) ≤ t := by linarith [hloc.1]
    exact_mod_cast this
  have hts : v3S0 n p ≤ t := by linarith [hloc.1]
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  have hpow : ∀ i : ℕ, (1 - p) ^ i = Real.exp (-(i / v3H p)) := fun i => by
    have : 1 - p = Real.exp (-(1 / v3H p)) := by
      rw [← S.q_eq]; unfold v3q; rw [neg_neg, Real.exp_log h1p]
    rw [this, ← Real.exp_natCast_mul]; congr 1; ring
  have hsn : (v3S0 n p / n) ^ 2 = Real.exp (-(v3S0 n p / v3H p)) := by
    have h3 : v3S0 n p / n = Real.exp (-(v3S0 n p / (2 * v3H p))) := by
      rw [← S.log_ns0, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [h3, ← Real.exp_natCast_mul]; congr 1; push_cast; field_simp
  refine ⟨ht10, S.hp0, S.p_le_half, ?_, ?_, ?_⟩
  · calc (t : ℝ) ^ 20 ≤ (v3L n ^ 3) ^ 20 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (h2.trans S.a_le_cube) _
      _ = v3L n ^ 60 := by rw [← pow_mul]
      _ ≤ n := S.Lpow_n (by norm_num)
  · calc (1 - p) ^ (t - 2) ≤ (v3S0 n p / n) ^ 2 := by
          rw [hpow, hsn]
          refine Real.exp_le_exp.mpr ?_
          rw [neg_le_neg_iff, div_le_div_iff_of_pos_right hH0, Nat.cast_sub (by omega)]
          push_cast; linarith [hloc.1]
      _ ≤ _ := by gcongr
  · rw [hpow, ← S.exp_L, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have h3 : (t : ℝ) / v3H p ≤ 2 * v3L n := by
      rw [div_le_iff₀ hH0]
      have h4 := S.s0_spec.2.2
      rw [Real.log_div hn.ne' hs.ne'] at h4
      have h5 : 4 ≤ Real.log (v3S0 n p) := by
        rw [Real.le_log_iff_exp_le hs]
        have : Real.exp 4 ≤ 100 := by
          have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [e]
          calc Real.exp 1 ^ 4 ≤ (2.72 : ℝ) ^ 4 :=
                pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
            _ ≤ _ := by norm_num
        linarith
      change v3S0 n p = 2 * v3H p * (v3L n - Real.log (v3S0 n p)) at h4
      nlinarith [hloc.2.1]
    push_cast; linarith

/-- One pair of sizes `t ≤ t'`. -/
theorem pair_block (S : SZ n k p) {t t' : ℕ}
    (ht : t ∈ ({v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} : Finset ℕ))
    (ht' : t' ∈ ({v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} : Finset ℕ)) (htt : t ≤ t') :
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
      ∑ V ∈ ((Finset.univ : Finset (Fin n)).powersetCard t').filter
        (fun V => V ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges V)),
        price n k p t * price n k p t' * (1 - p) ^ (indepEdges W ∪ indepEdges V).card
      ≤ Real.exp (v3L n / 250 + v3L n / 10 ^ 10) := by
  obtain ⟨p1, p2, p3⟩ := S.price_bounds' ht
  obtain ⟨p1', p2', p3'⟩ := S.price_bounds' ht'
  have hF := S.flNum ht'
  have hn := S.n_pos
  have hL := S.hL
  have hL0 := S.L_pos
  have hta : (t' : ℝ) ≤ v3L n ^ 3 := by
    refine le_trans ?_ S.a_le_cube
    have : t' ≤ v3ACut n p := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht'; omega
    exact_mod_cast this
  have h1 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
      ∑ V ∈ ((Finset.univ : Finset (Fin n)).powersetCard t').filter
        (fun V => V ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges V)),
        price n k p t * price n k p t' * (1 - p) ^ (indepEdges W ∪ indepEdges V).card
      ≤ price n k p t * price n k p t' * ((1 - p) ^ (t.choose 2)
        * (v3Mu n p t' * ((t' : ℝ) ^ 9 / (n : ℝ) ^ 2) + (t' : ℝ) ^ 7 / (n : ℝ))) := by
    intro W hW
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (overlap_le hF htt (Finset.mem_powersetCard.mp hW).2)
      (mul_nonneg p1 p1')
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : (n.choose t : ℝ) * (price n k p t * price n k p t' * ((1 - p) ^ (t.choose 2)
        * (v3Mu n p t' * ((t' : ℝ) ^ 9 / (n : ℝ) ^ 2) + (t' : ℝ) ^ 7 / (n : ℝ))))
      = (v3Mu n p t * price n k p t) * ((v3Mu n p t' * price n k p t') * ((t' : ℝ) ^ 9 / (n : ℝ) ^ 2)
        + price n k p t' * ((t' : ℝ) ^ 7 / (n : ℝ))) := by
    unfold v3Mu; ring
  rw [e]
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith
  have b9 : (t' : ℝ) ^ 9 ≤ v3L n ^ 27 := by
    calc _ ≤ (v3L n ^ 3) ^ 9 := pow_le_pow_left₀ (Nat.cast_nonneg _) hta _
      _ = _ := by rw [← pow_mul]
  have b7 : (t' : ℝ) ^ 7 ≤ v3L n ^ 21 := by
    calc _ ≤ (v3L n ^ 3) ^ 7 := pow_le_pow_left₀ (Nat.cast_nonneg _) hta _
      _ = _ := by rw [← pow_mul]
  set E := Real.exp (v3L n / 500) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  calc _ ≤ (n * E) * ((n * E) * (v3L n ^ 27 / (n : ℝ) ^ 2) + 3 * v3L n * (v3L n ^ 21 / (n : ℝ))) := by
        have := v3Mu_nonneg n t S.hp1.le
        have := v3Mu_nonneg n t' S.hp1.le
        gcongr
    _ = E * E * v3L n ^ 27 + 3 * E * v3L n ^ 22 := by field_simp
    _ ≤ E * E * v3L n ^ 27 + 3 * (E * E) * v3L n ^ 27 := by
        have h2 : v3L n ^ 22 ≤ v3L n ^ 27 := pow_le_pow_right₀ hL1 (by norm_num)
        have h3 : E ≤ E * E := le_mul_of_one_le_right (by positivity) hE1
        gcongr
    _ = E * E * (4 * v3L n ^ 27) := by ring
    _ ≤ E * E * v3L n ^ 28 := by
        have : v3L n ^ 28 = v3L n * v3L n ^ 27 := by ring
        rw [this]; gcongr; linarith
    _ ≤ E * E * Real.exp (v3L n / 10 ^ 20) := by gcongr; exact S.Lpow (by norm_num)
    _ = Real.exp (v3L n / 250 + v3L n / 10 ^ 20) := by
        rw [hE, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have : v3L n / 10 ^ 20 ≤ v3L n / 10 ^ 10 := by
          apply div_le_div_of_nonneg_left hL0.le (by norm_num) (by norm_num)
        linarith

theorem sum_labels (S : SZ n k p) (g : Finset (Fin n) → ℝ) :
    ∑ W ∈ labels n (v3ACut n p), g W
      = ∑ t ∈ ({v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} : Finset ℕ),
          ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard t, g W := by
  have hmaps : ∀ W ∈ labels n (v3ACut n p), W.card
      ∈ ({v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} : Finset ℕ) := fun W hW => by
    rcases mem_labels.mp hW with h | h | h <;> simp [h]
  have := S.hk
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr ?_ fun _ _ => rfl
  ext W
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨mem_labels.mpr ?_, h⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [h]; exact ht

/-- The total price of the pairs of labels that share an edge. -/
theorem pair_total (S : SZ n k p) :
    ∑ W ∈ labels n (v3ACut n p), ∑ V ∈ nbr (labels n (v3ACut n p)) W,
        price n k p W.card * price n k p V.card * (1 - p) ^ (indepEdges W ∪ indepEdges V).card
      ≤ 18 * Real.exp (v3L n / 250 + v3L n / 10 ^ 10) := by
  set Λ := labels n (v3ACut n p) with hΛ
  set U : Finset ℕ := {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} with hU
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  let G : Finset (Fin n) → Finset (Fin n) → ℝ := fun W V =>
    price n k p W.card * price n k p V.card * (1 - p) ^ (indepEdges W ∪ indepEdges V).card
  let nb : Finset (Fin n) → Finset (Fin n) → Prop := fun W V =>
    V ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges V)
  have hP : ∀ W ∈ Λ, 0 ≤ price n k p W.card := fun W hW =>
    (S.price_bounds (by rcases mem_labels.mp hW with h | h | h <;> simp [h])).1
  have hG0 : ∀ W ∈ Λ, ∀ V ∈ Λ, 0 ≤ G W V := fun W hW V hV =>
    mul_nonneg (mul_nonneg (hP W hW) (hP V hV)) (by positivity)
  have hGs : ∀ W V, G W V = G V W := fun W V => by
    simp only [G]; rw [Finset.union_comm]; ring
  have hnbs : ∀ W V, nb W V ↔ nb V W := fun W V => by
    simp only [nb]; rw [disjoint_comm]; exact and_congr_left fun _ => ne_comm
  set S1 := ∑ W ∈ Λ, ∑ V ∈ Λ, if nb W V ∧ W.card ≤ V.card then G W V else 0 with hS1
  have hhalf : ∑ W ∈ Λ, ∑ V ∈ nbr Λ W, G W V ≤ S1 + S1 := by
    have h2 : S1 = ∑ W ∈ Λ, ∑ V ∈ Λ, if nb W V ∧ V.card ≤ W.card then G W V else 0 := by
      rw [hS1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun V _ => ?_
      rw [hGs V W]
      by_cases h : nb W V
      · simp [h, (hnbs W V).mp h]
      · have h' : ¬ nb V W := fun h2 => h ((hnbs W V).mpr h2)
        simp [h, h']
    nth_rewrite 2 [h2]
    rw [hS1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun W hW => ?_
    rw [← Finset.sum_add_distrib]
    unfold nbr
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun V hV => ?_
    have h3 := hG0 W hW V hV
    by_cases h : nb W V
    · have h' : V ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges V) := h
      rw [ite_eq_left h']
      rcases le_total W.card V.card with h4 | h4
      · rw [ite_eq_left ⟨h, h4⟩]; split_ifs <;> linarith
      · rw [ite_eq_left (show nb W V ∧ V.card ≤ W.card from ⟨h, h4⟩)]; split_ifs <;> linarith
    · have h' : ¬ (V ≠ W ∧ ¬ Disjoint (indepEdges W) (indepEdges V)) := h
      rw [ite_eq_right h', ite_eq_right fun h5 => h h5.1, ite_eq_right fun h5 => h h5.1]; simp
  have hE := Real.exp_pos (v3L n / 250 + v3L n / 10 ^ 10)
  have hS1le : S1 ≤ 9 * Real.exp (v3L n / 250 + v3L n / 10 ^ 10) := by
    have h2 : S1 = ∑ t ∈ U, ∑ t' ∈ U, ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard t',
          if nb W V ∧ W.card ≤ V.card then G W V else 0 := by
      rw [hS1, S.sum_labels]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine Eq.trans ?_ Finset.sum_comm
      refine Finset.sum_congr rfl fun W _ => ?_
      exact S.sum_labels fun V => if nb W V ∧ W.card ≤ V.card then G W V else 0
    have h3 : ∀ t ∈ U, ∀ t' ∈ U, ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard t',
          (if nb W V ∧ W.card ≤ V.card then G W V else 0)
        ≤ Real.exp (v3L n / 250 + v3L n / 10 ^ 10) := by
      intro t ht t' ht'
      by_cases htt : t ≤ t'
      · refine le_trans (le_of_eq ?_) (S.pair_block ht ht' htt)
        refine Finset.sum_congr rfl fun W hW => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun V hV => ?_
        have c1 := (Finset.mem_powersetCard.mp hW).2
        have c2 := (Finset.mem_powersetCard.mp hV).2
        simp only [G, nb, c1, c2, htt, and_true]
      · refine le_trans (le_of_eq ?_) hE.le
        refine Finset.sum_eq_zero fun W hW => Finset.sum_eq_zero fun V hV => ?_
        have c1 := (Finset.mem_powersetCard.mp hW).2
        have c2 := (Finset.mem_powersetCard.mp hV).2
        exact ite_eq_right fun h => htt (by rw [← c1, ← c2]; exact h.2)
    rw [h2]
    have hc : (U.card : ℝ) ≤ 3 := by exact_mod_cast Finset.card_le_three
    calc _ ≤ ∑ _t ∈ U, ∑ _t' ∈ U, Real.exp (v3L n / 250 + v3L n / 10 ^ 10) :=
          Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' => h3 t ht t' ht'
      _ = (U.card : ℝ) * ((U.card : ℝ) * Real.exp (v3L n / 250 + v3L n / 10 ^ 10)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (3 * Real.exp (v3L n / 250 + v3L n / 10 ^ 10)) := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := hhalf
    _ ≤ _ := by linarith

end SZ

/-! ### Part 5: The seam -/

theorem pe_uniform {α : Type*} [DecidableEq α] {D : Finset α} {r : α → ℝ} {c : ℝ} (h : ∀ W ∈ D, r W = c)
    (f : Finset α → ℝ) : prodExp D r f = powersetExp D c f := by
  induction D using Finset.induction_on generalizing f with
  | empty => rw [pe_empty]; simp [powersetExp, bernoulliWeight]
  | insert W D hW ih =>
    have h1 := ih fun V hV => h V (Finset.mem_insert_of_mem hV)
    rw [pe_insert hW, powersetExp_insert hW, h1, h1, h W (Finset.mem_insert_self _ _)]

/-- The nested product measure of `V3CorrDefs` is the product measure over all labels. -/
theorem listExp_eq {n : ℕ} {p : ℝ} (ha : 10 ≤ v3ACut n p) (f : Finset (Finset (Fin n)) → ℝ) :
    listExp n p f = prodExp (labels n (v3ACut n p)) (lr p) f := by
  have hd : ∀ {i j : ℕ}, i ≠ j → Disjoint ((Finset.univ : Finset (Fin n)).powersetCard i)
      ((Finset.univ : Finset (Fin n)).powersetCard j) := fun h => by
    rw [Finset.disjoint_left]
    intro W h1 h2
    exact h ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hu : ∀ i, ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
      lr p W = (1 - p) ^ (i.choose 2) := fun i W hW => by
    unfold lr; rw [(Finset.mem_powersetCard.mp hW).2]
  unfold listExp labels
  simp only
  rw [pe_union (Finset.disjoint_union_left.mpr ⟨hd (by omega), hd (by omega)⟩),
    pe_union (hd (by omega)), pe_uniform (hu _)]
  congr 1; funext X
  rw [pe_uniform (hu _)]
  congr 1; funext Y
  rw [pe_uniform (hu _)]

/-- Lemma 16.1 for one triple `(n, k, p)`. -/
theorem SZ.transfer {n k : ℕ} {p : ℝ} (S : SZ n k p) {g : ℝ → ℝ} {c₁ c₂ : ℝ} (hg : ContDiff ℝ 2 g)
    (h1 : ∀ x, |deriv g x| ≤ c₁) (h2 : ∀ x, |deriv (deriv g) x| ≤ c₂) :
    |gnpExp n p (fun G => g (Phi n k p G))
        - listExp n p (fun X => g (Real.log (flZ (m0 n p) (wt n k p) X)))|
      ≤ (c₁ + c₂) * (n : ℝ) ^ (5 / 1000 : ℝ) := by
  have hc : 0 ≤ c₁ + c₂ := add_nonneg ((abs_nonneg _).trans (h1 0)) ((abs_nonneg _).trans (h2 0))
  have hΛ := priced_wt S.saddleFacts S.m0_le_mStar'
  set Λ := labels n (v3ACut n p) with hΛdef
  rw [listExp_eq S.a_nat]
  have hP : ∀ W ∈ Λ, 0 ≤ price n k p W.card := hΛ.nonneg
  let c : Finset (Fin n) → Finset (Fin n) → ℝ := fun W V =>
    (c₁ + c₂) * (max (price n k p W.card) 0 * max (price n k p V.card) 0)
  have key := xfer_all S.hp0 S.hp1 Λ (f := fun X => g (Real.log (flZ (m0 n p) (wt n k p) X))) (c := c)
    (fun W V => mul_nonneg hc (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
    (fun T hT W hW V hV => by
      obtain ⟨hV1, hV2, hV3⟩ := Finset.mem_filter.mp hV
      have hdis : ¬ Disjoint V W := by
        intro h
        apply hV3
        by_contra h4
        rw [not_disjoint_indepEdges_iff, Finset.disjoint_iff_inter_eq_empty.mp h.symm] at h4
        simp at h4
      have := diff2_log hΛ hT hW hV1 hV2 hdis hg h1 h2
      simp only [c, max_eq_left (hP W hW), max_eq_left (hP V hV1)]
      exact this)
  refine key.trans ?_
  have e : ∑ W ∈ Λ, ∑ V ∈ nbr Λ W, c W V * (2 * (1 - p) ^ (indepEdges W ∪ indepEdges V).card)
      = 2 * (c₁ + c₂) * ∑ W ∈ Λ, ∑ V ∈ nbr Λ W,
        price n k p W.card * price n k p V.card * (1 - p) ^ (indepEdges W ∪ indepEdges V).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun W hW => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    simp only [c, max_eq_left (hP W hW), max_eq_left (hP V (Finset.mem_filter.mp hV).1)]
    ring
  rw [e]
  have hL := S.hL
  have hfin : 36 * Real.exp (v3L n / 250 + v3L n / 10 ^ 10) ≤ (n : ℝ) ^ (5 / 1000 : ℝ) := by
    have e1 : (n : ℝ) ^ (5 / 1000 : ℝ) = Real.exp (v3L n * (5 / 1000)) := by
      rw [Real.rpow_def_of_pos S.n_pos]; rfl
    have e2 : Real.exp (v3L n * (5 / 1000)) = Real.exp (v3L n / 250 + v3L n / 10 ^ 10)
        * Real.exp (v3L n / 1000 - v3L n / 10 ^ 10) := by rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := Real.add_one_le_exp (v3L n / 1000 - v3L n / 10 ^ 10)
    linarith
  calc _ ≤ 2 * (c₁ + c₂) * (18 * Real.exp (v3L n / 250 + v3L n / 10 ^ 10)) :=
        mul_le_mul_of_nonneg_left S.pair_total (by linarith)
    _ = (c₁ + c₂) * (36 * Real.exp (v3L n / 250 + v3L n / 10 ^ 10)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfin hc

/-- **Seam of module 6, Lemma 16.1**, proved with the exponent `0.005` as stated in `V3CorrDefs`. -/
theorem seamTransfer : SeamTransfer := fun C K₀ hC hK => by
  obtain ⟨L₀, h⟩ := reg_sz C K₀ hC hK
  exact ⟨L₀, fun n k p R g c₁ c₂ hg h1 h2 => (h n k p R).transfer hg h1 h2⟩

end ChiGnpE2E.Corr
