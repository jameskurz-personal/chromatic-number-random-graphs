module

public import ChiGnpE2E.V3TwoLayerHist
import Mathlib.Tactic
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Two-Layer Planting Bound and Second-Moment Tools (`V3TwoLayerSecondMoment`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Tools for **Section 12.3** of Paper 13 v3
(*Sharp Concentration and Gaussian Fluctuations of the Chromatic Number of Random Graphs*):
1. Coloring-partition bridge: `coloringEdges`, `fullColoring`, the exact edge-deletion identity
   `gnpExp_disjoint_mul`, and `Sym`-invariance double counting (`avg_histColorings_eq_avg_sym`).
2. The conditional fraction bound `planting_cond_fraction_le`, the matching-independent planting
   envelope `plantingEnv`, and its first-moment bound `v3_twoLayer_planting_bound`, valid for any
   `p₁` with `|v3q p₁ - v3q p| ≤ L^{10} / n` (this serves both Theorem 1.7(a) and the `A' = 52`
   frozen-parameter window).
3. Common non-label pairs of two colorings: `commonNonLabelPairs`, the identity
   `forcedEdges_union_sdiff_card`, the cell decomposition `commonNonLabelPairs_card_eq`, and the
   definitions `largeCellMass` and `isNearPair`.
4. Elementary estimates (falling factorials, `one_sub_mul_log_one_sub_le`,
   `one_add_pow_choose_two_eq_sum_powerset`), the upper-tail vertex mass bound
   `twoLayerHist_upperTail_verts_le`, and the bound `nonNear_marked_ord_sum_le` on the marked sum
   over small ordinary cells.

The pair estimates and the existence bound built on these tools (Lemma 12.4, the near-equal pairs
and Proposition 12.1) are not proved here; they belong to `V3TwoLayerPairs`, `V3TwoLayerNearSum`
and `V3TwoLayerExistence`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Coloring-Partition Bridge, Edge-Deletion Identity & `Sym`-Invariance -/

private lemma mk_mem_indepEdges {n : ℕ} {S : Finset (Fin n)} {u v : Fin n} :
    s(u, v) ∈ indepEdges S ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S := by
  simp [mem_indepEdges_iff]

private lemma graphOfFinset_adj {n : ℕ} {E : Finset (Sym2 (Fin n))} {u v : Fin n} :
    (graphOfFinset E).Adj u v ↔ s(u, v) ∈ E ∧ u ≠ v := by
  simp [graphOfFinset]

/-- Restricting the edge set to pairs inside `C` does not change the graph induced on `C`. -/
private lemma induce_inter_indepEdges {n : ℕ} (E : Finset (Sym2 (Fin n))) (C : Finset (Fin n)) :
    (graphOfFinset (E ∩ indepEdges C)).induce (C : Set (Fin n))
      = (graphOfFinset E).induce (C : Set (Fin n)) := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  change (graphOfFinset (E ∩ indepEdges C)).Adj u v ↔ (graphOfFinset E).Adj u v
  rw [graphOfFinset_adj, graphOfFinset_adj, Finset.mem_inter, mk_mem_indepEdges]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2, hu, hv⟩, h.2⟩⟩

private lemma sum_bernoulliWeight_mul_const {α : Type*} [DecidableEq α] (S : Finset α) (p c : ℝ) :
    ∑ T ∈ S.powerset, bernoulliWeight S p T * c = c := by
  rw [← Finset.sum_mul, sum_bernoulliWeight, one_mul]

/-- Set of monochromatic pairs (edges) of an ordered coloring `f : Fin l → Finset (Fin n)`. -/
noncomputable def coloringEdges {n l : ℕ} (f : Fin l → Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.biUnion fun c => indepEdges (f c)

lemma coloringEdges_subset_edgePairs {n l : ℕ} (f : Fin l → Finset (Fin n)) :
    coloringEdges f ⊆ edgePairs n := by
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨c, _, hec⟩
  exact (Finset.mem_filter.mp hec).1

lemma coloringEdges_disjoint_matchingEdges {n l : ℕ} {𝒮 : Finset (Finset (Fin n))}
    {f : Fin l → Finset (Fin n)} (hsub : ∀ c, f c ⊆ Finset.univ \ matchingVerts 𝒮) :
    Disjoint (coloringEdges f) (matchingEdges 𝒮) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases Finset.mem_biUnion.mp he1 with ⟨c, _, hec⟩
  rcases Finset.mem_biUnion.mp he2 with ⟨U, hU, heU⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hu1 : u ∈ f c := (mk_mem_indepEdges.mp hec).2.1
    have hu2 : u ∈ U := (mk_mem_indepEdges.mp heU).2.1
    have hnot : u ∉ matchingVerts 𝒮 := (Finset.mem_sdiff.mp (hsub c hu1)).2
    exact hnot (Finset.mem_biUnion.mpr ⟨U, hU, hu2⟩)

lemma coloringEdges_card_eq {n l : ℕ} {V : Finset (Fin n)} {supp : Finset ℕ} {m : ℕ → ℕ}
    {f : Fin l → Finset (Fin n)} (hf : f ∈ histColorings V l supp m) :
    (coloringEdges f).card = ∑ t ∈ supp, m t * t.choose 2 := by
  rcases (Finset.mem_filter.mp hf).2 with ⟨_, hdisj, _, hmem, hcnt⟩
  unfold coloringEdges
  rw [Finset.card_biUnion]
  · have h1 : ∀ c : Fin l, (indepEdges (f c)).card = (f c).card.choose 2 := fun c =>
      card_indepEdges (f c)
    simp_rw [h1]
    have hfib : ∑ c : Fin l, (f c).card.choose 2
        = ∑ t ∈ supp, ∑ c ∈ Finset.univ.filter (fun c => (f c).card = t), (f c).card.choose 2 := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext c; simp [hmem c]
      · intro t₁ _ t₂ _ hne
        refine Finset.disjoint_left.mpr fun c h1 h2 => ?_
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun t ht => ?_
    calc ∑ c ∈ Finset.univ.filter (fun c => (f c).card = t), (f c).card.choose 2
        = ∑ _c ∈ Finset.univ.filter (fun c => (f c).card = t), t.choose 2 :=
          Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
      _ = m t * t.choose 2 := by rw [Finset.sum_const, hcnt t ht, smul_eq_mul]
  · intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hu1 : u ∈ f c₁ := (mk_mem_indepEdges.mp he1).2.1
      have hu2 : u ∈ f c₂ := (mk_mem_indepEdges.mp he2).2.1
      exact Finset.disjoint_left.mp (hdisj c₁ c₂ hne) hu1 hu2

/-- Exact edge-deletion identity in `G(n, p)`: forcing a fixed edge subset `E ⊆ edgePairs n` to be
absent multiplies by `(1 - p)^|E|` and evaluates `h` on `G \ E`. -/
theorem gnpExp_disjoint_mul (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (h : SimpleGraph (Fin n) → ℝ) :
    gnpExp n p (fun G => (if Disjoint E G.edgeFinset then 1 else 0) * h G)
      = (1 - p) ^ E.card * gnpExp n p (fun G => h (graphOfFinset (G.edgeFinset \ E))) := by
  -- The identity is polynomial in `p`, so the range hypotheses are not needed.
  have _hrange : 0 ≤ p ∧ p ≤ 1 := ⟨hp0, hp1⟩
  rw [gnpExp_eq_powersetExp, gnpExp_eq_powersetExp, powersetExp_split _ E hE,
    powersetExp_split _ E hE]
  have hLHS : ∀ U ∈ E.powerset, bernoulliWeight E p U *
      powersetExp (edgePairs n \ E) p (fun V =>
        (if Disjoint E (graphOfFinset (U ∪ V)).edgeFinset then (1 : ℝ) else 0)
          * h (graphOfFinset (U ∪ V)))
      = if U = ∅ then (1 - p) ^ E.card *
          powersetExp (edgePairs n \ E) p (fun V => h (graphOfFinset V)) else 0 := by
    intro U hU
    have hUE := Finset.mem_powerset.mp hU
    split_ifs with hU0
    · subst hU0
      have hw : bernoulliWeight E p ∅ = (1 - p) ^ E.card := by simp [bernoulliWeight]
      rw [hw]
      congr 1
      refine Finset.sum_congr rfl fun V hV => ?_
      have hVs := Finset.mem_powerset.mp hV
      have hd : Disjoint E V := Disjoint.mono_right hVs Finset.disjoint_sdiff
      beta_reduce
      rw [Finset.empty_union, edgeFinset_graphOfFinset (hVs.trans Finset.sdiff_subset),
        ite_eq_left hd, one_mul]
    · have hz : powersetExp (edgePairs n \ E) p (fun V =>
          (if Disjoint E (graphOfFinset (U ∪ V)).edgeFinset then (1 : ℝ) else 0)
            * h (graphOfFinset (U ∪ V))) = 0 := by
        refine Finset.sum_eq_zero fun V hV => ?_
        have hVs := Finset.mem_powerset.mp hV
        have hnd : ¬ Disjoint E (U ∪ V) := by
          rcases Finset.ne_empty_iff_nonempty.mp hU0 with ⟨e, he⟩
          exact Finset.not_disjoint_iff.mpr ⟨e, hUE he, Finset.mem_union_left _ he⟩
        beta_reduce
        rw [edgeFinset_graphOfFinset
          (Finset.union_subset (hUE.trans hE) (hVs.trans Finset.sdiff_subset)), ite_eq_right hnd,
          zero_mul, mul_zero]
      rw [hz, mul_zero]
  have hRHS : ∀ U ∈ E.powerset, bernoulliWeight E p U *
      powersetExp (edgePairs n \ E) p (fun V =>
        h (graphOfFinset ((graphOfFinset (U ∪ V)).edgeFinset \ E)))
      = bernoulliWeight E p U *
          powersetExp (edgePairs n \ E) p (fun V => h (graphOfFinset V)) := by
    intro U hU
    have hUE := Finset.mem_powerset.mp hU
    congr 1
    refine Finset.sum_congr rfl fun V hV => ?_
    have hVs := Finset.mem_powerset.mp hV
    have hV' : (U ∪ V) \ E = V := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hnxE⟩
        · exact (hnxE (hUE hx1)).elim
        · exact hx2
      · intro hx2
        exact ⟨Or.inr hx2, (Finset.mem_sdiff.mp (hVs hx2)).2⟩
    beta_reduce
    rw [edgeFinset_graphOfFinset
      (Finset.union_subset (hUE.trans hE) (hVs.trans Finset.sdiff_subset)), hV']
  rw [Finset.sum_congr rfl hLHS, Finset.sum_congr rfl hRHS, sum_bernoulliWeight_mul_const,
    Finset.sum_ite_eq' E.powerset ∅, ite_eq_left (Finset.empty_mem_powerset E)]

/-- Clean full `k`-coloring `Fin n → Fin k` from a matching `𝒮` (`𝒮.card ≤ k`) and an ordered
ordinary coloring `f : Fin (k - 𝒮.card) → Finset (Fin n)` covering `univ \ matchingVerts 𝒮`. -/
noncomputable def fullColoring {n k : ℕ} (hk : 1 ≤ k) (𝒮 : Finset (Finset (Fin n))) (h𝒮k : 𝒮.card ≤ k)
    (f : Fin (k - 𝒮.card) → Finset (Fin n)) : Fin n → Fin k :=
  let eS : ↥𝒮 ≃ Fin 𝒮.card := Fintype.equivFinOfCardEq (Fintype.card_coe 𝒮)
  fun v =>
    if hv : ∃ U ∈ 𝒮, v ∈ U then
      let U := Classical.choose hv
      let hU : U ∈ 𝒮 := (Classical.choose_spec hv).1
      ⟨(eS ⟨U, hU⟩).1, Nat.lt_of_lt_of_le (eS ⟨U, hU⟩).2 h𝒮k⟩
    else if hf : ∃ c : Fin (k - 𝒮.card), v ∈ f c then
      let c := Classical.choose hf
      ⟨𝒮.card + c.1, by omega⟩
    else ⟨0, hk⟩

lemma fullColoring_classes_and_edges {n k : ℕ} (hk : 1 ≤ k)
    {𝒮 : Finset (Finset (Fin n))} (h𝒮k : 𝒮.card ≤ k)
    (h𝒮_disj : (𝒮 : Set (Finset (Fin n))).PairwiseDisjoint id)
    {supp : Finset ℕ} {m : ℕ → ℕ}
    {f : Fin (k - 𝒮.card) → Finset (Fin n)}
    (hf : f ∈ histColorings (Finset.univ \ matchingVerts 𝒮) (k - 𝒮.card) supp m) :
    let σ := fullColoring hk 𝒮 h𝒮k f
    let eS : ↥𝒮 ≃ Fin 𝒮.card := Fintype.equivFinOfCardEq (Fintype.card_coe 𝒮)
    (∀ U (hU : U ∈ 𝒮), colorClassFinset σ ⟨(eS ⟨U, hU⟩).1, Nat.lt_of_lt_of_le (eS ⟨U, hU⟩).2 h𝒮k⟩ = U) ∧
    (∀ c : Fin (k - 𝒮.card), colorClassFinset σ ⟨𝒮.card + c.1, by omega⟩ = f c) ∧
    (Finset.univ.image (colorClassFinset σ) = 𝒮 ∪ Finset.univ.image f) ∧
    (monoEdges σ = matchingEdges 𝒮 ∪ coloringEdges f) := by
  intro σ eS
  rcases (Finset.mem_filter.mp hf).2 with ⟨hf_sub, hf_disj, hf_union, _, _⟩
  have hval_S : ∀ U (hU : U ∈ 𝒮), ∀ v ∈ U,
      σ v = ⟨(eS ⟨U, hU⟩).1, Nat.lt_of_lt_of_le (eS ⟨U, hU⟩).2 h𝒮k⟩ := by
    intro U hU v hv
    dsimp only [σ, fullColoring]
    have hex : ∃ U' ∈ 𝒮, v ∈ U' := ⟨U, hU, hv⟩
    rw [dite_eq_left hex]
    have hch := Classical.choose_spec hex
    have hEq : Classical.choose hex = U := by
      by_contra hne
      exact Finset.disjoint_left.mp (h𝒮_disj hch.1 hU hne) hch.2 hv
    ext; simp [hEq, eS]
  have hval_f : ∀ c : Fin (k - 𝒮.card), ∀ v ∈ f c,
      σ v = ⟨𝒮.card + c.1, by omega⟩ := by
    intro c v hv
    dsimp only [σ, fullColoring]
    have hnotS : ¬ ∃ U ∈ 𝒮, v ∈ U := by
      rintro ⟨U, hU, hvU⟩
      exact (Finset.mem_sdiff.mp (hf_sub c hv)).2 (Finset.mem_biUnion.mpr ⟨U, hU, hvU⟩)
    have hex : ∃ c' : Fin (k - 𝒮.card), v ∈ f c' := ⟨c, hv⟩
    rw [dite_eq_right hnotS, dite_eq_left hex]
    have hch := Classical.choose_spec hex
    have hEq : Classical.choose hex = c := by
      by_contra hne
      exact Finset.disjoint_left.mp (hf_disj _ _ hne) hch hv
    ext; simp [hEq]
  have hclass_S : ∀ U (hU : U ∈ 𝒮),
      colorClassFinset σ ⟨(eS ⟨U, hU⟩).1, Nat.lt_of_lt_of_le (eS ⟨U, hU⟩).2 h𝒮k⟩ = U := by
    intro U hU
    ext v; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hσv
      by_cases hvS : v ∈ matchingVerts 𝒮
      · rcases Finset.mem_biUnion.mp hvS with ⟨U', hU', hvU'⟩
        rw [hval_S U' hU' v hvU'] at hσv
        have hfin : eS ⟨U', hU'⟩ = eS ⟨U, hU⟩ := Fin.ext (Fin.mk.inj hσv)
        have hEq : U' = U := congrArg Subtype.val (eS.injective hfin)
        exact hEq ▸ hvU'
      · have hvV : v ∈ Finset.univ.biUnion f := hf_union.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩
        rcases Finset.mem_biUnion.mp hvV with ⟨c, _, hvc⟩
        rw [hval_f c v hvc] at hσv
        have hlt := (eS ⟨U, hU⟩).2
        have heq := Fin.mk.inj hσv
        omega
    · intro hv; exact hval_S U hU v hv
  have hclass_f : ∀ c : Fin (k - 𝒮.card),
      colorClassFinset σ ⟨𝒮.card + c.1, by omega⟩ = f c := by
    intro c
    ext v; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hσv
      by_cases hvS : v ∈ matchingVerts 𝒮
      · rcases Finset.mem_biUnion.mp hvS with ⟨U', hU', hvU'⟩
        rw [hval_S U' hU' v hvU'] at hσv
        have hlt := (eS ⟨U', hU'⟩).2
        have heq := Fin.mk.inj hσv
        omega
      · have hvV : v ∈ Finset.univ.biUnion f := hf_union.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩
        rcases Finset.mem_biUnion.mp hvV with ⟨c', _, hvc'⟩
        rw [hval_f c' v hvc'] at hσv
        have heq : c' = c := Fin.ext (by have := Fin.mk.inj hσv; omega)
        exact heq ▸ hvc'
    · intro hv; exact hval_f c v hv
  have himg : Finset.univ.image (colorClassFinset σ) = 𝒮 ∪ Finset.univ.image f := by
    ext W; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j.1 < 𝒮.card
      · left
        let U := eS.symm ⟨j.1, hj⟩
        have hj_eq : j = ⟨(eS U).1, Nat.lt_of_lt_of_le (eS U).2 h𝒮k⟩ := by ext; simp [U]
        rw [hj_eq, hclass_S U.1 U.2]; exact U.2
      · right
        let c : Fin (k - 𝒮.card) := ⟨j.1 - 𝒮.card, by omega⟩
        have hj_eq : j = ⟨𝒮.card + c.1, by omega⟩ := by ext; dsimp only [c]; omega
        rw [hj_eq, hclass_f c]; exact ⟨c, rfl⟩
    · rintro (hW | ⟨c, rfl⟩)
      · exact ⟨⟨(eS ⟨W, hW⟩).1, Nat.lt_of_lt_of_le (eS ⟨W, hW⟩).2 h𝒮k⟩, hclass_S W hW⟩
      · exact ⟨⟨𝒮.card + c.1, by omega⟩, hclass_f c⟩
  have hedges : monoEdges σ = matchingEdges 𝒮 ∪ coloringEdges f := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [monoEdges, matchingEdges, coloringEdges, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and, mk_mem_indepEdges]
      constructor
      · rintro ⟨j, hne, huj, hvj⟩
        have hj : j ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ j
        have hW : colorClassFinset σ j ∈ 𝒮 ∪ Finset.univ.image f :=
          himg ▸ Finset.mem_image_of_mem _ hj
        rcases Finset.mem_union.mp hW with hS | hF
        · exact Or.inl ⟨_, hS, hne, huj, hvj⟩
        · rcases Finset.mem_image.mp hF with ⟨c, _, hc⟩
          exact Or.inr ⟨c, hne, hc ▸ huj, hc ▸ hvj⟩
      · rintro (⟨U, hU, hne, huU, hvU⟩ | ⟨c, hne, huc, hvc⟩)
        · exact ⟨_, hne, (hclass_S U hU).symm ▸ huU, (hclass_S U hU).symm ▸ hvU⟩
        · exact ⟨_, hne, (hclass_f c).symm ▸ huc, (hclass_f c).symm ▸ hvc⟩
  exact ⟨hclass_S, hclass_f, himg, hedges⟩

lemma chromaticNumber_le_of_matching_and_histColoring {n k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (Fin n)} {𝒮 : Finset (Finset (Fin n))} (h𝒮k : 𝒮.card ≤ k)
    (h𝒮_disj : (𝒮 : Set (Finset (Fin n))).PairwiseDisjoint id)
    {supp : Finset ℕ} {m : ℕ → ℕ}
    {f : Fin (k - 𝒮.card) → Finset (Fin n)}
    (hf : f ∈ histColorings (Finset.univ \ matchingVerts 𝒮) (k - 𝒮.card) supp m)
    (hS_ind : Disjoint (matchingEdges 𝒮) G.edgeFinset)
    (hf_ind : Disjoint (coloringEdges f) G.edgeFinset) :
    G.chromaticNumber ≤ (k : ℕ∞) := by
  let σ := fullColoring hk 𝒮 h𝒮k f
  have hbridges := fullColoring_classes_and_edges hk h𝒮k h𝒮_disj hf
  have hmono_disj : Disjoint (monoEdges σ) G.edgeFinset := by
    rw [hbridges.2.2.2]
    exact Finset.disjoint_union_left.mpr ⟨hS_ind, hf_ind⟩
  have hprop : isProperMap G σ := (isProperMap_iff_disjoint_monoEdges G σ).mpr hmono_disj
  have hcol : G.Coloring (Fin k) := SimpleGraph.Coloring.mk σ fun {u v} hadj => hprop u v hadj
  simpa using hcol.colorable.chromaticNumber_le

/-- Action of `Equiv.Perm (Fin n)` fixing `Vᶜ` on `histColorings V l supp m` by `π · f = fun c => (f c).map π`.
Used for exact `Sym(V)`-invariance double counting in both the planting bound and Lemma 12.4! -/
def permActHist {n l : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin l → Finset (Fin n)) : Fin l → Finset (Fin n) :=
  fun c => (f c).map π.toEmbedding

lemma permActHist_mem {n l : ℕ} {V : Finset (Fin n)} {supp : Finset ℕ} {m : ℕ → ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : ∀ x ∈ V, π x ∈ V)
    {f : Fin l → Finset (Fin n)} (hf : f ∈ histColorings V l supp m) :
    permActHist π f ∈ histColorings V l supp m := by
  rcases (Finset.mem_filter.mp hf).2 with ⟨hsub, hdisj, hunion, hmem, hcnt⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro c x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact hπ y (hsub c hy)
  · intro c₁ c₂ hne
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_map.mp h1 with ⟨y₁, hy1, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨y₂, hy2, heq⟩
    have hy : y₁ = y₂ := π.injective heq.symm
    exact Finset.disjoint_left.mp (hdisj c₁ c₂ hne) hy1 (hy ▸ hy2)
  · have hV_eq : V.map π.toEmbedding = V := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map])
      intro x hx; rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩; exact hπ y hy
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, permActHist, Finset.mem_map,
      Equiv.coe_toEmbedding]
    rw [← hV_eq, Finset.mem_map]
    simp only [Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨c, y, hy, rfl⟩; exact ⟨y, hsub c hy, rfl⟩
    · rintro ⟨y, hyV, rfl⟩
      have hy' : y ∈ Finset.univ.biUnion f := hunion.symm ▸ hyV
      rcases Finset.mem_biUnion.mp hy' with ⟨c, _, hyc⟩
      exact ⟨c, y, hyc, rfl⟩
  · intro c; simp [permActHist, hmem c]
  · intro t ht; simp [permActHist, hcnt t ht]

/-- **Exact `Sym(V)`-Invariance Double-Counting Identity:**
For any function `Φ : (Fin l → Finset (Fin n)) → ℝ` and any `V : Finset (Fin n)`,
averaging `Φ` over `f ∈ histColorings V l supp m` equals averaging `Φ (permActHist π f)` over
`f ∈ histColorings V l supp m` and `π ∈ Sym(V)` (permutations of `Fin n` fixing `Vᶜ`)! -/
theorem avg_histColorings_eq_avg_sym {n l : ℕ} (V : Finset (Fin n)) (supp : Finset ℕ) (m : ℕ → ℕ)
    (Φ : (Fin l → Finset (Fin n)) → ℝ) :
    let SymV : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π => ∀ x ∉ V, π x = x
    (SymV.card : ℝ) * ∑ f ∈ histColorings V l supp m, Φ f
      = ∑ f ∈ histColorings V l supp m, ∑ π ∈ SymV, Φ (permActHist π f) := by
  intro SymV
  have hπV : ∀ π ∈ SymV, ∀ x ∈ V, π x ∈ V := by
    intro π hπ x hx
    have hfix := (Finset.mem_filter.mp hπ).2
    by_contra hnot
    have := hfix (π x) hnot
    exact hnot (by rw [π.injective this]; exact hx)
  have hπinv : ∀ π ∈ SymV, π⁻¹ ∈ SymV := by
    intro π hπ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
    have hfix := (Finset.mem_filter.mp hπ).2 x hx
    exact (Equiv.symm_apply_eq π).mpr hfix.symm
  rw [Finset.sum_comm]
  have hconst : ∀ π ∈ SymV,
      ∑ f ∈ histColorings V l supp m, Φ (permActHist π f) = ∑ f ∈ histColorings V l supp m, Φ f := by
    intro π hπ
    refine Finset.sum_bij (fun f _ => permActHist π f) ?_ ?_ ?_ ?_
    · intro f hf; exact permActHist_mem (hπV π hπ) hf
    · intro f₁ _ f₂ _ heq
      funext c
      exact Finset.map_injective _ (congrFun heq c)
    · intro g hg
      refine ⟨permActHist π⁻¹ g, permActHist_mem (hπV π⁻¹ (hπinv π hπ)) hg, ?_⟩
      ext c x; simp [permActHist]
    · intro _ _; rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

lemma card_symV_eq_factorial {n : ℕ} (V : Finset (Fin n)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π => ∀ x ∉ V, π x = x).card
      = V.card.factorial := by
  rw [← Fintype.card_coe V, ← Fintype.card_perm]
  refine Finset.card_bij (fun π hπ => Equiv.ofBijective
      (fun x : ↥V => ⟨π x.1, by
        by_contra hnot
        have hfix := (Finset.mem_filter.mp hπ).2 (π x.1) hnot
        exact hnot (by rw [π.injective hfix]; exact x.2)⟩)
      (Finite.injective_iff_bijective.mp fun x y h => Subtype.ext (π.injective (Subtype.mk.inj h))))
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro π₁ h₁ π₂ h₂ heq
    refine Equiv.ext fun x => ?_
    by_cases hx : x ∈ V
    · have h := congrArg (fun σ : Equiv.Perm ↥V => (σ ⟨x, hx⟩).1) heq
      simpa using h
    · rw [(Finset.mem_filter.mp h₁).2 x hx, (Finset.mem_filter.mp h₂).2 x hx]
  · intro σ _
    let f : Fin n → Fin n := fun x => if hx : x ∈ V then (σ ⟨x, hx⟩).1 else x
    have hf_inj : Function.Injective f := by
      intro x y hxy
      dsimp only [f] at hxy
      by_cases hx : x ∈ V <;> by_cases hy : y ∈ V
      · simp only [hx, hy, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (σ.injective (Subtype.ext hxy))
      · simp only [hx, hy, ↓reduceDIte] at hxy; exact (hy (hxy ▸ (σ ⟨x, hx⟩).2)).elim
      · simp only [hx, hy, ↓reduceDIte] at hxy; exact (hx (hxy.symm ▸ (σ ⟨y, hy⟩).2)).elim
      · simp only [hx, hy, ↓reduceDIte] at hxy; exact hxy
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by simp [f, hx]⟩, ?_⟩
    refine Equiv.ext fun ⟨x, hx⟩ => ?_
    simp [f]

/-- Exact number of permutations `π ∈ Sym(V)` mapping a given `J`-element subset `A ⊆ V` into a target
injection `φ : A ↪ V`: equals `(V.card - A.card)!`. -/
lemma card_symV_restrict_eq {n : ℕ} {V A : Finset (Fin n)} (hAV : A ⊆ V) (φ : ↥A ↪ ↥V) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
        (∀ x ∉ V, π x = x) ∧ (∀ x : ↥A, π x.1 = (φ x).1)).card
      = (V.card - A.card).factorial := by
  let B : Finset (Fin n) := Finset.univ.image fun x : ↥A => (φ x).1
  have hBV : B ⊆ V := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩; exact (φ x).2
  have hBcard : B.card = A.card := by
    dsimp only [B]; rw [Finset.card_image_of_injective _ fun x y h => φ.injective (Subtype.ext h),
      Finset.card_univ, Fintype.card_coe]
  have hcard1 : Fintype.card ↥(V \ A) = V.card - A.card := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hAV]
  have hcard2 : Fintype.card ↥(V \ B) = V.card - A.card := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hBV, hBcard]
  have heq_card : Fintype.card (↥(V \ A) ≃ ↥(V \ B)) = (V.card - A.card).factorial := by
    let e1 : ↥(V \ A) ≃ Fin (V.card - A.card) := Fintype.equivFinOfCardEq hcard1
    let e2 : ↥(V \ B) ≃ Fin (V.card - A.card) := Fintype.equivFinOfCardEq hcard2
    rw [Fintype.card_congr (Equiv.equivCongr e1 e2), Fintype.card_perm, Fintype.card_fin]
  rw [← heq_card]
  refine Finset.card_bij (fun π hπ => Equiv.ofBijective
      (fun x : ↥(V \ A) => ⟨π x.1, Finset.mem_sdiff.mpr ⟨by
        by_contra hnot
        have hfix := (Finset.mem_filter.mp hπ).2.1 (π x.1) hnot
        exact hnot (by rw [π.injective hfix]; exact (Finset.mem_sdiff.mp x.2).1),
        fun hxB => by
          rcases Finset.mem_image.mp hxB with ⟨a, _, ha⟩
          have hπa := (Finset.mem_filter.mp hπ).2.2 a
          have heq : x.1 = a.1 := π.injective (ha.symm.trans hπa.symm)
          exact (Finset.mem_sdiff.mp x.2).2 (heq ▸ a.2)⟩⟩)
      (by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [hcard1, hcard2]⟩
        exact fun x y h => Subtype.ext (π.injective (Subtype.mk.inj h))))
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro π₁ h₁ π₂ h₂ heq
    refine Equiv.ext fun x => ?_
    by_cases hxA : x ∈ A
    · rw [(Finset.mem_filter.mp h₁).2.2 ⟨x, hxA⟩, (Finset.mem_filter.mp h₂).2.2 ⟨x, hxA⟩]
    · by_cases hxV : x ∈ V
      · have h := congrArg (fun σ : ↥(V \ A) ≃ ↥(V \ B) => (σ ⟨x, Finset.mem_sdiff.mpr ⟨hxV, hxA⟩⟩).1) heq
        simpa using h
      · rw [(Finset.mem_filter.mp h₁).2.1 x hxV, (Finset.mem_filter.mp h₂).2.1 x hxV]
  · intro σ _
    let g : Fin n → Fin n := fun x =>
      if hxA : x ∈ A then (φ ⟨x, hxA⟩).1
      else if hxV : x ∈ V then (σ ⟨x, Finset.mem_sdiff.mpr ⟨hxV, hxA⟩⟩).1
      else x
    have hg_inj : Function.Injective g := by
      intro x y hxy
      dsimp only [g] at hxy
      by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
      · simp only [hxA, hyA, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (φ.injective (Subtype.ext hxy))
      · by_cases hyV : y ∈ V
        · simp only [hxA, hyA, hyV, ↓reduceDIte] at hxy
          have hmemB : (σ ⟨y, Finset.mem_sdiff.mpr ⟨hyV, hyA⟩⟩).1 ∈ B :=
            hxy ▸ Finset.mem_image.mpr ⟨⟨x, hxA⟩, Finset.mem_univ _, rfl⟩
          exact ((Finset.mem_sdiff.mp (σ ⟨y, Finset.mem_sdiff.mpr ⟨hyV, hyA⟩⟩).2).2 hmemB).elim
        · simp only [hxA, hyA, hyV, ↓reduceDIte] at hxy
          exact (hyV (hxy ▸ (φ ⟨x, hxA⟩).2)).elim
      · by_cases hxV : x ∈ V
        · simp only [hxA, hyA, hxV, ↓reduceDIte] at hxy
          have hmemB : (σ ⟨x, Finset.mem_sdiff.mpr ⟨hxV, hxA⟩⟩).1 ∈ B :=
            hxy.symm ▸ Finset.mem_image.mpr ⟨⟨y, hyA⟩, Finset.mem_univ _, rfl⟩
          exact ((Finset.mem_sdiff.mp (σ ⟨x, Finset.mem_sdiff.mpr ⟨hxV, hxA⟩⟩).2).2 hmemB).elim
        · simp only [hxA, hyA, hxV, ↓reduceDIte] at hxy
          exact (hxV (hxy.symm ▸ (φ ⟨y, hyA⟩).2)).elim
      · by_cases hxV : x ∈ V <;> by_cases hyV : y ∈ V
        · simp only [hxA, hyA, hxV, hyV, ↓reduceDIte] at hxy
          exact congrArg Subtype.val (σ.injective (Subtype.ext hxy))
        · simp only [hxA, hyA, hxV, hyV, ↓reduceDIte] at hxy
          exact (hyV (hxy ▸ (Finset.mem_sdiff.mp (σ _).2).1)).elim
        · simp only [hxA, hyA, hxV, hyV, ↓reduceDIte] at hxy
          exact (hxV (hxy.symm ▸ (Finset.mem_sdiff.mp (σ _).2).1)).elim
        · simp only [hxA, hyA, hxV, hyV, ↓reduceDIte] at hxy; exact hxy
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hxV => by
        have hxA : x ∉ A := fun h => hxV (hAV h)
        simp [g, hxA, hxV], fun x => by simp [g, x.2]⟩, ?_⟩
    ext ⟨x, hx⟩
    have hxV := (Finset.mem_sdiff.mp hx).1
    have hxA := (Finset.mem_sdiff.mp hx).2
    simp [g, hxA, hxV]

/-! ### Part 2: Nontrivial Induced Components & First-Moment Planting Bound -/

/-- Set of nontrivial connected components (card `≥ 2`) of the induced subgraph `G[W]`. -/
noncomputable def nontrivialComps {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  let GW : SimpleGraph ↥W := G.induce (W : Set (Fin n))
  let comps : Finset (Finset (Fin n)) :=
    W.image fun u => W.filter fun v =>
      ∃ hu : u ∈ W, ∃ hv : v ∈ W, GW.Reachable ⟨u, hu⟩ ⟨v, hv⟩
  comps.filter fun C => 2 ≤ C.card

lemma nontrivialComps_spec {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    (∀ C ∈ nontrivialComps G W, C ⊆ W ∧ 2 ≤ C.card) ∧
    ((nontrivialComps G W : Set (Finset (Fin n))).PairwiseDisjoint id) ∧
    (∀ C ∈ nontrivialComps G W, (G.induce (C : Set (Fin n))).Connected) ∧
    (∀ u ∈ W, ∀ v ∈ W, G.Adj u v → ∃ C ∈ nontrivialComps G W, u ∈ C ∧ v ∈ C) ∧
    ((indepEdges W ∩ G.edgeFinset).Nonempty ↔ (nontrivialComps G W).Nonempty) := by
  let GW : SimpleGraph ↥W := G.induce (W : Set (Fin n))
  let compOf : Fin n → Finset (Fin n) := fun u =>
    W.filter fun v => ∃ hu : u ∈ W, ∃ hv : v ∈ W, GW.Reachable ⟨u, hu⟩ ⟨v, hv⟩
  have hcomp_sub : ∀ u, compOf u ⊆ W := fun u => Finset.filter_subset _ _
  have hcomp_self : ∀ u ∈ W, u ∈ compOf u := fun u hu =>
    Finset.mem_filter.mpr ⟨hu, hu, hu, SimpleGraph.Reachable.refl _⟩
  have hcomp_eq : ∀ u ∈ W, ∀ v ∈ compOf u, compOf v = compOf u := by
    intro u hu v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨_, hvW, hreach⟩
    ext w; simp only [compOf, Finset.mem_filter]
    constructor
    · rintro ⟨hwW, _, _, hr⟩; exact ⟨hwW, hu, hwW, hreach.trans hr⟩
    · rintro ⟨hwW, _, _, hr⟩; exact ⟨hwW, hvW, hwW, hreach.symm.trans hr⟩
  have h1 : ∀ C ∈ nontrivialComps G W, C ⊆ W ∧ 2 ≤ C.card := by
    intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCimg, hC2⟩
    rcases Finset.mem_image.mp hCimg with ⟨u, _, rfl⟩
    exact ⟨hcomp_sub u, hC2⟩
  have h2 : (nontrivialComps G W : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro C₁ h₁ C₂ h₂ hne
    rcases Finset.mem_image.mp (Finset.mem_filter.mp h₁).1 with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp h₂).1 with ⟨u₂, hu₂, rfl⟩
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    have heq1 := hcomp_eq u₁ hu₁ w hw1
    have heq2 := hcomp_eq u₂ hu₂ w hw2
    exact hne (heq1.symm.trans heq2)
  have h3 : ∀ C ∈ nontrivialComps G W, (G.induce (C : Set (Fin n))).Connected := by
    intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCimg, hC2⟩
    rcases Finset.mem_image.mp hCimg with ⟨u, huW, rfl⟩
    have hne : Nonempty ↥(compOf u) := ⟨⟨u, hcomp_self u huW⟩⟩
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
    rcases (Finset.mem_filter.mp hx).2 with ⟨_, hxW, hux⟩
    rcases (Finset.mem_filter.mp hy).2 with ⟨_, hyW, huy⟩
    have hxy : GW.Reachable ⟨x, hxW⟩ ⟨y, hyW⟩ := hux.symm.trans huy
    rcases hxy with ⟨p⟩
    -- Every vertex along the walk `p` in `GW` is reachable from `u`, hence lies in `compOf u`!
    have hwalk : ∀ {a b : ↥W} (_ : GW.Walk a b) (ha : a.1 ∈ compOf u) (hb : b.1 ∈ compOf u),
        (G.induce (compOf u : Set (Fin n))).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro _ _; exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ b hadj q' ih =>
        intro ha₁ hb
        have ha₂ : a₂.1 ∈ compOf u := by
          rcases (Finset.mem_filter.mp ha₁).2 with ⟨_, _, hua₁⟩
          exact Finset.mem_filter.mpr ⟨a₂.2, huW, a₂.2, hua₁.trans hadj.reachable⟩
        have hstep : (G.induce (compOf u : Set (Fin n))).Adj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ := hadj
        exact hstep.reachable.trans (ih ha₂ hb)
    exact hwalk p hx hy
  have h4 : ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → ∃ C ∈ nontrivialComps G W, u ∈ C ∧ v ∈ C := by
    intro u hu v hv hadj
    have huC : u ∈ compOf u := hcomp_self u hu
    have hvC : v ∈ compOf u := Finset.mem_filter.mpr ⟨hv, hu, hv, (show GW.Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj).reachable⟩
    have h2card : 2 ≤ (compOf u).card := by
      have hsub : ({u, v} : Finset (Fin n)) ⊆ compOf u := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'; exact huC; rw [Finset.mem_singleton.mp hx']; exact hvC
      calc 2 = ({u, v} : Finset (Fin n)).card := (Finset.card_pair hadj.ne).symm
        _ ≤ (compOf u).card := Finset.card_le_card hsub
    exact ⟨compOf u, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u, hu, rfl⟩, h2card⟩, huC, hvC⟩
  have h5 : (indepEdges W ∩ G.edgeFinset).Nonempty ↔ (nontrivialComps G W).Nonempty := by
    constructor
    · rintro ⟨e, he⟩
      rcases Finset.mem_inter.mp he with ⟨heW, heG⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases mk_mem_indepEdges.mp heW with ⟨_, hu, hv⟩
        rcases h4 u hu v hv (SimpleGraph.mem_edgeFinset.mp heG) with ⟨C, hC, _, _⟩
        exact ⟨C, hC⟩
    · rintro ⟨C, hC⟩
      have hCsub := (h1 C hC).1
      have hC2 := (h1 C hC).2
      rcases Finset.one_lt_card.mp (by omega : 1 < C.card) with ⟨u, hu, v, hv, huv⟩
      have hconn := h3 C hC
      rcases hconn ⟨u, hu⟩ ⟨v, hv⟩ with ⟨p⟩
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ w _ hadj _ =>
        have hwC : w.1 ∈ C := w.2
        have hadjG : G.Adj u w.1 := hadj
        refine ⟨s(u, w.1), Finset.mem_inter.mpr ⟨mk_mem_indepEdges.mpr
          ⟨hadjG.ne, hCsub hu, hCsub hwC⟩, SimpleGraph.mem_edgeFinset.mpr hadjG⟩⟩
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma mem_twoLayerLabels_iff {n a : ℕ} {W : Finset (Fin n)} :
    W ∈ twoLayerLabels n a ↔ W.card = a ∨ W.card = a - 1 := by
  simp [twoLayerLabels, Finset.mem_powersetCard]

/-- A connected set whose edges are monochromatic for a disjoint family (after applying `g`) lies in
a single class of the family. -/
private lemma connected_mem_class {n l : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    (hconn : (G.induce (C : Set (Fin n))).Connected) {f : Fin l → Finset (Fin n)}
    (hf_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂)) (g : Fin n → Fin n)
    (hedge : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → ∃ c, g x ∈ f c ∧ g y ∈ f c)
    {u₀ : Fin n} (hu₀ : u₀ ∈ C) {c₀ : Fin l} (hc₀ : g u₀ ∈ f c₀) :
    ∀ x ∈ C, g x ∈ f c₀ := by
  intro x hx
  have hwalk : ∀ {y z : ↥(C : Set (Fin n))} (_ : (G.induce (C : Set (Fin n))).Walk y z),
      g y.1 ∈ f c₀ → g z.1 ∈ f c₀ := by
    intro y z q
    induction q with
    | nil => exact id
    | @cons y₁ y₂ z hadj _ ih =>
      intro hy₁
      apply ih
      rcases hedge y₁.1 y₁.2 y₂.1 y₂.2 hadj with ⟨c, h1, h2⟩
      have hc_eq : c = c₀ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hf_disj c c₀ hne) h1 hy₁
      exact hc_eq ▸ h2
  rcases hconn.preconnected ⟨u₀, hu₀⟩ ⟨x, hx⟩ with ⟨p⟩
  exact hwalk p hc₀

/-- Counting embeddings of a disjoint union `⋃ 𝒞` that send every `C ∈ 𝒞` into a single class. -/
private lemma card_goodEmb_le {n l : ℕ} (𝒞 : Finset (Finset (Fin n))) (V : Finset (Fin n))
    (f : Fin l → Finset (Fin n)) :
    ((Finset.univ : Finset (↥(𝒞.biUnion id) ↪ ↥V)).filter fun φ =>
        ∀ C ∈ 𝒞, ∃ c : Fin l, ∀ x : ↥(𝒞.biUnion id), x.1 ∈ C → (φ x).1 ∈ f c).card
      ≤ ∏ C ∈ 𝒞, ∑ c : Fin l, (f c).card.descFactorial C.card := by
  set Good := (Finset.univ : Finset (↥(𝒞.biUnion id) ↪ ↥V)).filter fun φ =>
        ∀ C ∈ 𝒞, ∃ c : Fin l, ∀ x : ↥(𝒞.biUnion id), x.1 ∈ C → (φ x).1 ∈ f c with hGood
  have hG : ∀ φ : ↥Good, ∀ C : ↥𝒞, ∃ c : Fin l,
      ∀ x : ↥(𝒞.biUnion id), x.1 ∈ C.1 → (φ.1 x).1 ∈ f c :=
    fun φ C => (Finset.mem_filter.mp φ.2).2 C.1 C.2
  choose ch hch using hG
  have hmem : ∀ C : ↥𝒞, ∀ x : ↥C.1, x.1 ∈ 𝒞.biUnion id := fun C x =>
    Finset.mem_biUnion.mpr ⟨C.1, C.2, x.2⟩
  let toTarget : ↥Good → ∀ C : ↥𝒞, Σ c : Fin l, (↥C.1 ↪ ↥(f c)) := fun φ C =>
    ⟨ch φ C, ⟨fun x => ⟨(φ.1 ⟨x.1, hmem C x⟩).1, hch φ C ⟨x.1, hmem C x⟩ x.2⟩,
      fun x y h => Subtype.ext (Subtype.mk.inj
        (φ.1.injective (Subtype.ext (Subtype.mk.inj h))))⟩⟩
  have hinj : Function.Injective toTarget := by
    intro φ₁ φ₂ heq
    refine Subtype.ext (DFunLike.ext _ _ fun x => Subtype.ext ?_)
    rcases Finset.mem_biUnion.mp x.2 with ⟨C, hC, hxC⟩
    exact congrArg (fun s : Σ c : Fin l, (↥C ↪ ↥(f c)) => (s.2 ⟨x.1, hxC⟩).1)
      (congrFun heq ⟨C, hC⟩)
  have h := Fintype.card_le_of_injective toTarget hinj
  rw [Fintype.card_coe, Fintype.card_pi] at h
  refine h.trans (le_of_eq ?_)
  rw [← Finset.prod_coe_sort 𝒞 (fun C => ∑ c : Fin l, (f c).card.descFactorial C.card)]
  refine Finset.prod_congr rfl fun C _ => ?_
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]

/-- **Uniform Conditional Fraction Bound for Label Creation (`Section 12.3` Planting Step):**
For any `𝒮 ∈ allTwoLayerMatchings`, any histogram `m` dominated by `mbar` (`∀ i, (m i : ℝ) ≤ mbar i`),
any `W : Finset (Fin n)`, and any graph `G`:
the fraction of `f ∈ histColorings V_𝒮 l_𝒮 supp m` such that `E(G[W]) ⊆ coloringEdges f` is at most
`(∏ C ∈ nontrivialComps G W, (C.card! * histPsi a mbar C.card)) / (n - a * m_cap).descFactorial J`,
where `J = ∑ C ∈ nontrivialComps G W, C.card`! -/
theorem planting_cond_fraction_le {n a m_cap l : ℕ}
    {𝒮 : Finset (Finset (Fin n))} (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n a m_cap)
    {supp : Finset ℕ} (hsupp : ∀ t ∈ supp, t ≤ a - 2)
    {m : ℕ → ℕ} {mbar : ℕ → ℝ} (hm_le : ∀ i, (m i : ℝ) ≤ mbar i) (hmbar_nn : ∀ i, 0 ≤ mbar i)
    (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (hW_le : W.card ≤ n - a * m_cap)
    (hHC_pos : 0 < (histColorings (Finset.univ \ matchingVerts 𝒮) l supp m).card) :
    let V_S := Finset.univ \ matchingVerts 𝒮
    let 𝒞 := nontrivialComps G W
    let J := ∑ C ∈ 𝒞, C.card
    (((histColorings V_S l supp m).filter fun f => indepEdges W ∩ G.edgeFinset ⊆ coloringEdges f).card : ℝ)
        / ((histColorings V_S l supp m).card : ℝ)
      ≤ (∏ C ∈ 𝒞, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
          / (((n - a * m_cap).descFactorial J : ℕ) : ℝ) := by
  intro V_S 𝒞 J
  have hspec := nontrivialComps_spec G W
  set A : Finset (Fin n) := 𝒞.biUnion id
  have hA_card : A.card = J := Finset.card_biUnion fun C₁ h₁ C₂ h₂ hne => hspec.2.1 h₁ h₂ hne
  -- Case 1: If `¬ (A ⊆ V_S)` or `∃ C ∈ 𝒞, a - 2 < C.card`, NO `f ∈ histColorings` can contain `E(G[W])`!
  by_cases hfeas : A ⊆ V_S ∧ ∀ C ∈ 𝒞, C.card ≤ a - 2
  · -- Case 2: `A ⊆ V_S` and every `C ∈ 𝒞` has `C.card ≤ a - 2`!
    -- Apply `avg_histColorings_eq_avg_sym` to `Φ f := if indepEdges W ∩ G.edgeFinset ⊆ coloringEdges f then 1 else 0`!
    have hV_ge : n - a * m_cap ≤ V_S.card := by
      have h𝒮m := Finset.mem_filter.mp h𝒮
      have hmv : (matchingVerts 𝒮).card ≤ a * m_cap := by
        unfold matchingVerts
        calc (𝒮.biUnion id).card ≤ ∑ U ∈ 𝒮, U.card := Finset.card_biUnion_le
          _ ≤ ∑ _U ∈ 𝒮, a := Finset.sum_le_sum fun U hU => by
              rcases mem_twoLayerLabels_iff.mp (Finset.mem_powerset.mp h𝒮m.1 hU) with h | h <;> omega
          _ = a * 𝒮.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ a * m_cap := Nat.mul_le_mul_left a h𝒮m.2.2
      dsimp only [V_S]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hJ_le_V : J ≤ V_S.card := by rw [← hA_card]; exact Finset.card_le_card hfeas.1
    set SymV : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π => ∀ x ∉ V_S, π x = x
    have hSymV_card : SymV.card = V_S.card.factorial := card_symV_eq_factorial V_S
    have hSymV_pos : (0 : ℝ) < (SymV.card : ℝ) := by rw [hSymV_card]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
    -- For ANY fixed `f ∈ histColorings V_S l supp m`, bound `#{π ∈ SymV | E(G[W]) ⊆ coloringEdges (permActHist π f)}`!
    have hfixed_f : ∀ f ∈ histColorings V_S l supp m,
        ((SymV.filter fun π => indepEdges W ∩ G.edgeFinset ⊆ coloringEdges (permActHist π f)).card : ℝ)
          ≤ ((V_S.card - J).factorial : ℝ) * ∏ C ∈ 𝒞, ((C.card.factorial : ℝ) * histPsi a mbar C.card) := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨hf_sub, hf_disj, hf_union, hf_mem, hf_cnt⟩
      -- If `E(G[W]) ⊆ coloringEdges (permActHist π f)`, then for EVERY `C ∈ 𝒞`, `∃ c, π⁻¹(C) ⊆ f c`!
      have hcomp_in_class : ∀ π ∈ SymV, indepEdges W ∩ G.edgeFinset ⊆ coloringEdges (permActHist π f) →
          ∀ C ∈ 𝒞, ∃ c : Fin l, ∀ x ∈ C, π⁻¹ x ∈ f c := by
        intro π _ hsub C hC
        have hCsub := (hspec.1 C hC).1
        have hC2 := (hspec.1 C hC).2
        have hconn := hspec.2.2.1 C hC
        rcases Finset.card_pos.mp (by omega : 0 < C.card) with ⟨u₀, hu₀⟩
        have hu₀V : u₀ ∈ V_S := hfeas.1 (Finset.mem_biUnion.mpr ⟨C, hC, hu₀⟩)
        have hπu₀ : π⁻¹ u₀ ∈ V_S := by
          by_contra hnot
          have hfix := (Finset.mem_filter.mp ‹π ∈ SymV›).2 (π⁻¹ u₀) hnot
          rw [show π (π⁻¹ u₀) = u₀ from π.apply_symm_apply u₀] at hfix
          exact hnot (hfix ▸ hu₀V)
        rcases Finset.mem_biUnion.mp (hf_union.symm ▸ hπu₀) with ⟨c₀, _, hc₀⟩
        refine ⟨c₀, fun x hx => ?_⟩
        refine connected_mem_class hconn hf_disj (fun y => π⁻¹ y) (fun y₁ hy₁ y₂ hy₂ hadjG => ?_)
          hu₀ hc₀ x hx
        have he_in : s(y₁, y₂) ∈ indepEdges W ∩ G.edgeFinset :=
          Finset.mem_inter.mpr ⟨mk_mem_indepEdges.mpr ⟨hadjG.ne, hCsub hy₁, hCsub hy₂⟩,
            SimpleGraph.mem_edgeFinset.mpr hadjG⟩
        rcases Finset.mem_biUnion.mp (hsub he_in) with ⟨c, _, hec⟩
        rcases mk_mem_indepEdges.mp hec with ⟨_, h1, h2⟩
        rcases Finset.mem_map.mp h1 with ⟨a₁, ha₁, hπa₁⟩
        rcases Finset.mem_map.mp h2 with ⟨a₂, ha₂, hπa₂⟩
        have hinv1 : π⁻¹ y₁ = a₁ := by rw [← hπa₁]; simp
        have hinv2 : π⁻¹ y₂ = a₂ := by rw [← hπa₂]; simp
        exact ⟨c, by rw [hinv1]; exact ha₁, by rw [hinv2]; exact ha₂⟩
      -- Fiber `π ∈ SymV` over the restriction `φ := (fun x : ↥A => ⟨π⁻¹ x.1, ...⟩) : ↥A ↪ ↥V_S`!
      -- Each `φ` has AT MOST `(V_S.card - J)!` preimages `π ∈ SymV` (via `π ↦ π⁻¹` and `card_symV_restrict_eq`)!
      let GoodEmb : Finset (↥A ↪ ↥V_S) := Finset.univ.filter fun φ =>
        ∀ C ∈ 𝒞, ∃ c : Fin l, ∀ x : ↥A, x.1 ∈ C → (φ x).1 ∈ f c
      have hcard_le_emb : ((SymV.filter fun π => indepEdges W ∩ G.edgeFinset ⊆ coloringEdges (permActHist π f)).card : ℝ)
          ≤ ((V_S.card - J).factorial : ℝ) * (GoodEmb.card : ℝ) := by
        have hnat : (SymV.filter fun π => indepEdges W ∩ G.edgeFinset ⊆ coloringEdges (permActHist π f)).card
            ≤ ∑ φ ∈ GoodEmb, (SymV.filter fun π => ∀ x : ↥A, π⁻¹ x.1 = (φ x).1).card := by
          calc _ ≤ (GoodEmb.biUnion fun φ => SymV.filter fun π => ∀ x : ↥A, π⁻¹ x.1 = (φ x).1).card := by
                refine Finset.card_le_card fun π hπ => ?_
                rcases Finset.mem_filter.mp hπ with ⟨hπS, hsub⟩
                have hπV : ∀ x : ↥A, π⁻¹ x.1 ∈ V_S := fun x => by
                  by_contra hnot
                  have hfix := (Finset.mem_filter.mp hπS).2 (π⁻¹ x.1) hnot
                  rw [show π (π⁻¹ x.1) = x.1 from π.apply_symm_apply x.1] at hfix
                  exact hnot (hfix ▸ hfeas.1 x.2)
                let φ : ↥A ↪ ↥V_S := ⟨fun x => ⟨π⁻¹ x.1, hπV x⟩, fun x y h => Subtype.ext (π⁻¹.injective (Subtype.mk.inj h))⟩
                refine Finset.mem_biUnion.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C hC => ?_⟩,
                  Finset.mem_filter.mpr ⟨hπS, fun _ => rfl⟩⟩
                rcases hcomp_in_class π hπS hsub C hC with ⟨c, hc⟩
                exact ⟨c, fun x hx => hc x.1 hx⟩
            _ ≤ ∑ φ ∈ GoodEmb, (SymV.filter fun π => ∀ x : ↥A, π⁻¹ x.1 = (φ x).1).card := Finset.card_biUnion_le
        have hfib_eq : ∀ φ ∈ GoodEmb, (SymV.filter fun π => ∀ x : ↥A, π⁻¹ x.1 = (φ x).1).card = (V_S.card - J).factorial := by
          intro φ _
          rw [← hA_card, ← card_symV_restrict_eq hfeas.1 φ]
          refine Finset.card_bij (fun π _ => π⁻¹) ?_ ?_ ?_
          · intro π hπ
            rcases Finset.mem_filter.mp hπ with ⟨hπS, hφ⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_, hφ⟩
            exact (Equiv.symm_apply_eq π).mpr ((Finset.mem_filter.mp hπS).2 x hx).symm
          · intro π₁ _ π₂ _ h; exact inv_injective h
          · intro σ hσ
            rcases (Finset.mem_filter.mp hσ).2 with ⟨hfix, hφ⟩
            refine ⟨σ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩, fun x => by simp [hφ x]⟩, by simp⟩
            exact (Equiv.symm_apply_eq σ).mpr (hfix x hx).symm
        rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul, mul_comm] at hnat
        exact_mod_cast hnat
      -- Bound `GoodEmb.card ≤ ∏ C ∈ 𝒞, (C.card! * histPsi a mbar C.card)`!
      have hEmb_le : (GoodEmb.card : ℝ) ≤ ∏ C ∈ 𝒞, ((C.card.factorial : ℝ) * histPsi a mbar C.card) := by
        have hcard := card_goodEmb_le 𝒞 V_S f
        refine le_trans (Nat.cast_le.mpr hcard) ?_
        rw [Nat.cast_prod]
        refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun C hC => ?_
        rw [Nat.cast_sum]
        have hfib : ∑ c : Fin l, ((f c).card.descFactorial C.card : ℝ)
            = ∑ t ∈ supp, ∑ c ∈ Finset.univ.filter (fun c => (f c).card = t), ((f c).card.descFactorial C.card : ℝ) := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext c; simp [hf_mem c]
          · intro t₁ _ t₂ _ hne
            refine Finset.disjoint_left.mpr fun c h1 h2 => ?_
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hfib]
        have hsum_t : ∑ t ∈ supp, ∑ c ∈ Finset.univ.filter (fun c => (f c).card = t), ((f c).card.descFactorial C.card : ℝ)
            = (C.card.factorial : ℝ) * ∑ t ∈ supp, (m t : ℝ) * (t.choose C.card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          calc ∑ c ∈ Finset.univ.filter (fun c => (f c).card = t), ((f c).card.descFactorial C.card : ℝ)
              = ∑ _c ∈ Finset.univ.filter (fun c => (f c).card = t), (t.descFactorial C.card : ℝ) :=
                Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
            _ = (m t : ℝ) * (t.descFactorial C.card : ℝ) := by
                rw [Finset.sum_const, hf_cnt t ht, nsmul_eq_mul]
            _ = (C.card.factorial : ℝ) * ((m t : ℝ) * (t.choose C.card : ℝ)) := by
                have hch : (t.descFactorial C.card : ℝ) = (C.card.factorial : ℝ) * (t.choose C.card : ℝ) := by
                  exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose t C.card
                rw [hch]; ring
        rw [hsum_t]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        unfold histPsi
        have hsub : supp ⊆ Finset.range (a - 1) := fun t ht =>
          Finset.mem_range.mpr (by have := hsupp t ht; have hC2 := (hspec.1 C hC).2; have hCa := hfeas.2 C hC; omega)
        calc ∑ t ∈ supp, (m t : ℝ) * (t.choose C.card : ℝ)
            ≤ ∑ t ∈ supp, mbar t * (t.choose C.card : ℝ) :=
              Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hm_le t) (Nat.cast_nonneg _)
          _ ≤ ∑ t ∈ Finset.range (a - 1), mbar t * (t.choose C.card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => mul_nonneg (hmbar_nn t) (Nat.cast_nonneg _)
      calc _ ≤ ((V_S.card - J).factorial : ℝ) * (GoodEmb.card : ℝ) := hcard_le_emb
        _ ≤ ((V_S.card - J).factorial : ℝ) * ∏ C ∈ 𝒞, ((C.card.factorial : ℝ) * histPsi a mbar C.card) :=
            mul_le_mul_of_nonneg_left hEmb_le (Nat.cast_nonneg _)
    -- Average `hfixed_f` over `f ∈ histColorings` via `avg_histColorings_eq_avg_sym`!
    have havg := avg_histColorings_eq_avg_sym (l := l) V_S supp m
      (fun f => if indepEdges W ∩ G.edgeFinset ⊆ coloringEdges f then (1 : ℝ) else 0)
    simp only [Finset.sum_boole] at havg
    have hsum_le : (SymV.card : ℝ) * (((histColorings V_S l supp m).filter fun f =>
          indepEdges W ∩ G.edgeFinset ⊆ coloringEdges f).card : ℝ)
        ≤ ((histColorings V_S l supp m).card : ℝ)
            * (((V_S.card - J).factorial : ℝ) * ∏ C ∈ 𝒞, ((C.card.factorial : ℝ) * histPsi a mbar C.card)) := by
      rw [havg]
      calc ∑ f ∈ histColorings V_S l supp m,
              ((SymV.filter fun π => indepEdges W ∩ G.edgeFinset ⊆ coloringEdges (permActHist π f)).card : ℝ)
          ≤ ∑ _f ∈ histColorings V_S l supp m,
              (((V_S.card - J).factorial : ℝ) * ∏ C ∈ 𝒞, ((C.card.factorial : ℝ) * histPsi a mbar C.card)) :=
            Finset.sum_le_sum hfixed_f
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    -- Divide by `SymV.card * |histColorings|` and use `V_S.card! / (V_S.card - J)! = (V_S.card)_J ≥ (n - a * m_cap)_J`!
    have hdesc_eq : ((V_S.card.descFactorial J : ℕ) : ℝ) * ((V_S.card - J).factorial : ℝ) = (V_S.card.factorial : ℝ) := by
      rw [mul_comm]; exact_mod_cast Nat.factorial_mul_descFactorial hJ_le_V
    have hdesc_mono : ((n - a * m_cap).descFactorial J : ℝ) ≤ (V_S.card.descFactorial J : ℝ) := by
      exact_mod_cast Nat.descFactorial_le J hV_ge
    have hJ_le_W : J ≤ W.card := by
      rw [← hA_card]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun C hC => (hspec.1 C hC).1)
    have hdesc_pos : (0 : ℝ) < ((n - a * m_cap).descFactorial J : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hJ_le_W.trans hW_le))
    have hVdesc_pos : (0 : ℝ) < (V_S.card.descFactorial J : ℝ) := lt_of_lt_of_le hdesc_pos hdesc_mono
    have hHC_R : (0 : ℝ) < ((histColorings V_S l supp m).card : ℝ) := Nat.cast_pos.mpr hHC_pos
    have hstep : (((histColorings V_S l supp m).filter fun f =>
            indepEdges W ∩ G.edgeFinset ⊆ coloringEdges f).card : ℝ) / ((histColorings V_S l supp m).card : ℝ)
        ≤ (∏ C ∈ 𝒞, ((C.card.factorial : ℝ) * histPsi a mbar C.card)) / (V_S.card.descFactorial J : ℝ) := by
      rw [div_le_div_iff₀ hHC_R hVdesc_pos]
      have hmul := mul_le_mul_of_nonneg_right hsum_le (show 0 ≤ (V_S.card.descFactorial J : ℝ) by positivity)
      rw [hSymV_card, ← hdesc_eq] at hmul
      have hfac_pos : (0 : ℝ) < ((V_S.card - J).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hcancel : (((histColorings V_S l supp m).filter fun f =>
            indepEdges W ∩ G.edgeFinset ⊆ coloringEdges f).card : ℝ) * (V_S.card.descFactorial J : ℝ)
            * ((V_S.card.descFactorial J : ℝ) * ((V_S.card - J).factorial : ℝ))
          ≤ (∏ C ∈ 𝒞, ((C.card.factorial : ℝ) * histPsi a mbar C.card)) * ((histColorings V_S l supp m).card : ℝ)
            * ((V_S.card.descFactorial J : ℝ) * ((V_S.card - J).factorial : ℝ)) := by
        linarith only [hmul]
      exact le_of_mul_le_mul_right hcancel (mul_pos hVdesc_pos hfac_pos)
    exact hstep.trans (div_le_div_of_nonneg_left
      (Finset.prod_nonneg fun C _ => mul_nonneg (Nat.cast_nonneg _) (histPsi_nonneg a hmbar_nn C.card))
      hdesc_pos hdesc_mono)
  · -- Case 1: impossible (`filter = ∅`), so LHS = 0 ≤ RHS!
    have hemp : (histColorings V_S l supp m).filter (fun f => indepEdges W ∩ G.edgeFinset ⊆ coloringEdges f) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro f hf hsub
      rcases (Finset.mem_filter.mp hf).2 with ⟨hf_sub, hf_disj, _, hf_mem, _⟩
      apply hfeas
      constructor
      · intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
        have hCsub := (hspec.1 C hC).1
        have hC2 := (hspec.1 C hC).2
        rcases Finset.one_lt_card.mp (by omega : 1 < C.card) with ⟨u, hu, v, hv, huv⟩
        have hconn := hspec.2.2.1 C hC
        have hpick : ∃ y ∈ C, G.Adj x y := by
          by_cases hxu : x = u
          · rcases hconn ⟨x, hxC⟩ ⟨v, hv⟩ with ⟨p⟩
            cases p with
            | nil => exact (huv hxu.symm).elim
            | @cons _ w _ hadj _ => exact ⟨w.1, w.2, hadj⟩
          · rcases hconn ⟨x, hxC⟩ ⟨u, hu⟩ with ⟨p⟩
            cases p with
            | nil => exact (hxu rfl).elim
            | @cons _ w _ hadj _ => exact ⟨w.1, w.2, hadj⟩
        rcases hpick with ⟨y, hyC, hadj⟩
        have he_in : s(x, y) ∈ indepEdges W ∩ G.edgeFinset :=
          Finset.mem_inter.mpr ⟨mk_mem_indepEdges.mpr
            ⟨hadj.ne, hCsub hxC, hCsub hyC⟩, SimpleGraph.mem_edgeFinset.mpr hadj⟩
        rcases Finset.mem_biUnion.mp (hsub he_in) with ⟨c, _, hec⟩
        exact hf_sub c (mk_mem_indepEdges.mp hec).2.1
      · intro C hC
        have hCsub := (hspec.1 C hC).1
        have hC2 := (hspec.1 C hC).2
        rcases Finset.card_pos.mp (by omega : 0 < C.card) with ⟨u₀, hu₀⟩
        rcases Finset.one_lt_card.mp (by omega : 1 < C.card) with ⟨u, hu, v, hv, huv⟩
        have hconn := hspec.2.2.1 C hC
        have hex_adj : ∃ w ∈ C, G.Adj u₀ w := by
          by_cases h : u₀ = u
          · rcases hconn ⟨u₀, hu₀⟩ ⟨v, hv⟩ with ⟨p⟩
            cases p with | nil => exact (huv h.symm).elim | @cons _ w _ hadj _ => exact ⟨w.1, w.2, hadj⟩
          · rcases hconn ⟨u₀, hu₀⟩ ⟨u, hu⟩ with ⟨p⟩
            cases p with | nil => exact (h rfl).elim | @cons _ w _ hadj _ => exact ⟨w.1, w.2, hadj⟩
        rcases hex_adj with ⟨w₀, hw₀, hadj0⟩
        have he0 : s(u₀, w₀) ∈ indepEdges W ∩ G.edgeFinset :=
          Finset.mem_inter.mpr ⟨mk_mem_indepEdges.mpr
            ⟨hadj0.ne, hCsub hu₀, hCsub hw₀⟩, SimpleGraph.mem_edgeFinset.mpr hadj0⟩
        rcases Finset.mem_biUnion.mp (hsub he0) with ⟨c₀, _, hec₀⟩
        have hu₀c : u₀ ∈ f c₀ := (mk_mem_indepEdges.mp hec₀).2.1
        have hC_in : C ⊆ f c₀ := by
          refine connected_mem_class hconn hf_disj id (fun y₁ hy₁ y₂ hy₂ hadjG => ?_) hu₀ hu₀c
          have he : s(y₁, y₂) ∈ indepEdges W ∩ G.edgeFinset :=
            Finset.mem_inter.mpr ⟨mk_mem_indepEdges.mpr ⟨hadjG.ne, hCsub hy₁, hCsub hy₂⟩,
              SimpleGraph.mem_edgeFinset.mpr hadjG⟩
          rcases Finset.mem_biUnion.mp (hsub he) with ⟨c, _, hec⟩
          exact ⟨c, (mk_mem_indepEdges.mp hec).2⟩
        exact (Finset.card_le_card hC_in).trans (hsupp _ (hf_mem c₀))
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    exact div_nonneg (Finset.prod_nonneg fun C _ => mul_nonneg (Nat.cast_nonneg _) (histPsi_nonneg a hmbar_nn C.card))
      (Nat.cast_nonneg _)

/-- Matching-independent planting cost envelope `𝒞(G)` of Section 12.3. -/
noncomputable def plantingEnv (n k a m_cap : ℕ) (q : ℝ) (mbar : ℕ → ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ W ∈ twoLayerLabels n a,
    if (indepEdges W ∩ G.edgeFinset).Nonempty then
      Real.log (1 + v3RhoHat n k a m_cap W.card q)
        * (∏ C ∈ nontrivialComps G W, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
        / (((n - a * m_cap).descFactorial (∑ C ∈ nontrivialComps G W, C.card) : ℕ) : ℝ)
    else 0

lemma plantingEnv_nonneg (n k a m_cap : ℕ) (q : ℝ) {mbar : ℕ → ℝ} (hmbar_nn : ∀ i, 0 ≤ mbar i)
    (G : SimpleGraph (Fin n)) :
    0 ≤ plantingEnv n k a m_cap q mbar G := by
  unfold plantingEnv
  refine Finset.sum_nonneg fun W _ => ?_
  split_ifs
  · refine div_nonneg (mul_nonneg ?_ (Finset.prod_nonneg fun C _ => mul_nonneg (Nat.cast_nonneg _) (histPsi_nonneg a hmbar_nn C.card)))
      (Nat.cast_nonneg _)
    exact Real.log_nonneg (by linarith only [v3RhoHat_nonneg n k a m_cap W.card q])
  · exact le_rfl

/-- Elementary falling-factorial lower bound: for `J ≤ a` and `a ≤ v`, `(v)_J ≥ (v - a)^J`. -/
lemma descFactorial_ge_pow_sub (v a J : ℕ) (hJa : J ≤ a) :
    ((v - a : ℕ) : ℝ) ^ J ≤ (v.descFactorial J : ℝ) := by
  have hnat : (v - a) ^ J ≤ v.descFactorial J := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [pow_succ, Nat.descFactorial_succ, mul_comm (v - J)]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  exact_mod_cast hnat

/-- Exact restriction of `gnpExp n p` to a function depending only on `G.edgeFinset ∩ E`. -/
lemma gnpExp_of_inter_eq (n : ℕ) (p : ℝ) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n)
    (g : Finset (Sym2 (Fin n)) → ℝ) :
    gnpExp n p (fun G => g (G.edgeFinset ∩ E))
      = powersetExp E p g := by
  rw [gnpExp_eq_powersetExp]
  have h1 : powersetExp (edgePairs n) p (fun T => g ((graphOfFinset T).edgeFinset ∩ E))
      = powersetExp (edgePairs n) p (fun T => g (T ∩ E)) := by
    refine Finset.sum_congr rfl fun T hT => ?_
    beta_reduce
    rw [edgeFinset_graphOfFinset (Finset.mem_powerset.mp hT)]
  rw [h1, powersetExp_split _ E hE]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hUE := Finset.mem_powerset.mp hU
  congr 1
  refine Eq.trans (Finset.sum_congr rfl fun V hV => ?_)
    (sum_bernoulliWeight_mul_const (edgePairs n \ E) p (g U))
  have hVs := Finset.mem_powerset.mp hV
  have hinner : (U ∪ V) ∩ E = U := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx1 | hx2, hxE⟩
      · exact hx1
      · exact ((Finset.mem_sdiff.mp (hVs hx2)).2 hxE).elim
    · intro hx1
      exact ⟨Or.inl hx1, hUE hx1⟩
  beta_reduce
  rw [hinner]

/-- Connected graphs supported on a fixed vertex set `C`, weighted by edges. -/
private lemma sum_connected_on_le {n : ℕ} {z : ℝ} (hz : 0 ≤ z) {C : Finset (Fin n)}
    (hC2 : 2 ≤ C.card) :
    ∑ H ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun H =>
        H.edgeFinset ⊆ indepEdges C ∧ (H.induce (C : Set (Fin n))).Connected), z ^ H.edgeFinset.card
      ≤ overlapCoeff z C.card := by
  let eC : ↥(C : Set (Fin n)) ≃ Fin C.card := Fintype.equivFinOfCardEq (Fintype.card_coe C)
  let e : Fin C.card ↪ Fin n := eC.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hsub : (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun H =>
        H.edgeFinset ⊆ indepEdges C ∧ (H.induce (C : Set (Fin n))).Connected)
      ⊆ (Finset.univ.filter fun G : SimpleGraph (Fin C.card) => G.Connected).image
          (SimpleGraph.map e) := by
    intro H hH
    rcases (Finset.mem_filter.mp hH).2 with ⟨hE, hconn⟩
    refine Finset.mem_image.mpr ⟨H.comap e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (SimpleGraph.Iso.comap eC.symm (H.induce (C : Set (Fin n)))).connected_iff.mpr hconn
    · refine le_antisymm (SimpleGraph.map_comap_le _ _) fun u v hadj => ?_
      rcases mk_mem_indepEdges.mp (hE (SimpleGraph.mem_edgeFinset.mpr hadj)) with ⟨_, hu, hv⟩
      have h1 : e (eC ⟨u, hu⟩) = u := by simp [e]
      have h2 : e (eC ⟨v, hv⟩) = v := by simp [e]
      rw [SimpleGraph.map_adj]
      exact ⟨eC ⟨u, hu⟩, eC ⟨v, hv⟩, by rw [SimpleGraph.comap_adj, h1, h2]; exact hadj, h1, h2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hz _).trans ?_
  rw [Finset.sum_image fun G₁ _ G₂ _ h => SimpleGraph.map_injective e h]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun G _ => ?_)) (sum_connected_le_overlapCoeff hz hC2)
  congr 1
  convert SimpleGraph.card_edgeFinset_map e G

/-- An edge set inside `W` is the union of its restrictions to its nontrivial components. -/
private lemma eq_biUnion_inter_indepEdges {n : ℕ} {W : Finset (Fin n)} {T : Finset (Sym2 (Fin n))}
    (hT : T ⊆ indepEdges W) :
    T = (nontrivialComps (graphOfFinset T) W).biUnion fun C => T ∩ indepEdges C := by
  have hE : (graphOfFinset T).edgeFinset = T :=
    edgeFinset_graphOfFinset (hT.trans (indepEdges_subset_edgePairs W))
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · intro heT
    induction e using Sym2.ind with
    | _ u v =>
      rcases mk_mem_indepEdges.mp (hT heT) with ⟨hne, huW, hvW⟩
      have hadj : (graphOfFinset T).Adj u v := SimpleGraph.mem_edgeFinset.mp (hE.symm ▸ heT)
      rcases (nontrivialComps_spec (graphOfFinset T) W).2.2.2.1 u huW v hvW hadj with
        ⟨C, hC, huC, hvC⟩
      exact ⟨C, hC, heT, mk_mem_indepEdges.mpr ⟨hne, huC, hvC⟩⟩
  · rintro ⟨_, _, heT, _⟩
    exact heT

/-- Edge sets inside `W` whose nontrivial components are exactly `𝒞` are dominated by products of
connected graphs on the members of `𝒞`. -/
private lemma sum_fiber_comps_le {n : ℕ} {z : ℝ} (hz : 0 ≤ z) {W : Finset (Fin n)}
    {𝒞 : Finset (Finset (Fin n))} (h𝒞_disj : (𝒞 : Set (Finset (Fin n))).PairwiseDisjoint id)
    (h𝒞2 : ∀ C ∈ 𝒞, 2 ≤ C.card) {Fib : Finset (Finset (Sym2 (Fin n)))}
    (hFib : ∀ T ∈ Fib, T ⊆ indepEdges W ∧ nontrivialComps (graphOfFinset T) W = 𝒞) :
    ∑ T ∈ Fib, z ^ T.card ≤ ∏ C ∈ 𝒞, overlapCoeff z C.card := by
  let Conn : Finset (Fin n) → Finset (SimpleGraph (Fin n)) := fun C =>
    Finset.univ.filter fun H =>
      H.edgeFinset ⊆ indepEdges C ∧ (H.induce (C : Set (Fin n))).Connected
  let ι : Finset (Sym2 (Fin n)) → (∀ C ∈ 𝒞, SimpleGraph (Fin n)) := fun T C _ =>
    graphOfFinset (T ∩ indepEdges C)
  have hEC : ∀ (T : Finset (Sym2 (Fin n))) (C : Finset (Fin n)),
      (graphOfFinset (T ∩ indepEdges C)).edgeFinset = T ∩ indepEdges C := fun T C =>
    edgeFinset_graphOfFinset (Finset.inter_subset_right.trans (indepEdges_subset_edgePairs C))
  have hpart : ∀ T ∈ Fib, T = 𝒞.biUnion fun C => T ∩ indepEdges C := fun T hT => by
    have h := eq_biUnion_inter_indepEdges (hFib T hT).1
    rwa [(hFib T hT).2] at h
  have hmaps : Fib.image ι ⊆ 𝒞.pi Conn := by
    intro F hF
    rcases Finset.mem_image.mp hF with ⟨T, hT, rfl⟩
    refine Finset.mem_pi.mpr fun C hC => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hEC]
      exact Finset.inter_subset_right
    · have hconn := (nontrivialComps_spec (graphOfFinset T) W).2.2.1 C ((hFib T hT).2.symm ▸ hC)
      change ((graphOfFinset (T ∩ indepEdges C)).induce (C : Set (Fin n))).Connected
      rw [induce_inter_indepEdges]
      exact hconn
  have hinj : Set.InjOn ι (Fib : Set (Finset (Sym2 (Fin n)))) := by
    intro T₁ h₁ T₂ h₂ heq
    rw [hpart T₁ h₁, hpart T₂ h₂]
    refine Finset.biUnion_congr rfl fun C hC => ?_
    have hCeq : graphOfFinset (T₁ ∩ indepEdges C) = graphOfFinset (T₂ ∩ indepEdges C) :=
      congrFun (congrFun heq C) hC
    rw [← hEC T₁ C, ← hEC T₂ C, hCeq]
  have hcard : ∀ T ∈ Fib, z ^ T.card = ∏ C ∈ 𝒞.attach, z ^ (ι T C.1 C.2).edgeFinset.card := by
    intro T hT
    have h1 : T.card = ∑ C ∈ 𝒞, (T ∩ indepEdges C).card := by
      conv_lhs => rw [hpart T hT]
      refine Finset.card_biUnion fun C₁ h₁ C₂ h₂ hne => ?_
      refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
      induction e using Sym2.ind with
      | _ u v =>
        exact Finset.disjoint_left.mp (h𝒞_disj h₁ h₂ hne)
          (mk_mem_indepEdges.mp (Finset.mem_inter.mp he1).2).2.1
          (mk_mem_indepEdges.mp (Finset.mem_inter.mp he2).2).2.1
    rw [h1, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_attach]
    refine Finset.prod_congr rfl fun C _ => ?_
    dsimp only [ι]
    rw [hEC]
  calc ∑ T ∈ Fib, z ^ T.card
      = ∑ T ∈ Fib, ∏ C ∈ 𝒞.attach, z ^ (ι T C.1 C.2).edgeFinset.card := Finset.sum_congr rfl hcard
    _ = ∑ F ∈ Fib.image ι, ∏ C ∈ 𝒞.attach, z ^ (F C.1 C.2).edgeFinset.card :=
        (Finset.sum_image (f := fun F : (∀ C ∈ 𝒞, SimpleGraph (Fin n)) =>
          ∏ C ∈ 𝒞.attach, z ^ (F C.1 C.2).edgeFinset.card) hinj).symm
    _ ≤ ∑ F ∈ 𝒞.pi Conn, ∏ C ∈ 𝒞.attach, z ^ (F C.1 C.2).edgeFinset.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => pow_nonneg hz _
    _ = ∏ C ∈ 𝒞, ∑ H ∈ Conn C, z ^ H.edgeFinset.card :=
        (Finset.prod_sum 𝒞 Conn fun _ H => z ^ H.edgeFinset.card).symm
    _ ≤ ∏ C ∈ 𝒞, overlapCoeff z C.card :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hz _)
          fun C hC => sum_connected_on_le hz (h𝒞2 C hC)

set_option maxHeartbeats 1200000 in
/-- **First-Moment Planting Bound (`eq:v3-tl-planting`):**
For any tilted edge probability `p₁ ∈ (0, 1)` with `|v3q p₁ - v3q p| ≤ L^{10} / n`
and any `C_reg`-regular dominating histogram `mbar` (`0 ≤ C_reg ≤ L^4`):
`gnpExp n p₁ (plantingEnv n k a m_cap q mbar) ≤ 32 * exp 12 * L^{20} * v3TwoLayerT n p / n`!
Works uniformly for BOTH `p₁` of Proposition 12.1 AND `p₁` of the frozen-parameter `A' = 52` window! -/
theorem v3_twoLayer_planting_bound {n k : ℕ} {p p₁ C_reg : ℝ} {mbar : ℕ → ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hq₁_diff : |v3q p₁ - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ))
    (hC_nn : 0 ≤ C_reg) (hC_le : C_reg ≤ (v3L n) ^ 4)
    (hreg : isRegularHist n k p C_reg mbar) :
    gnpExp n p₁ (plantingEnv n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) mbar)
      ≤ 32 * Real.exp 12 * (v3L n) ^ 20 * v3TwoLayerT n p / (n : ℝ) := by
  set L := v3L n
  set H := v3H p
  set q := v3q p
  set q₁ := v3q p₁
  set z₁ := Real.exp q₁ - 1
  set a := v3ACut n p
  set m_cap := v3TwoLayerMCap n p
  have hL6 : (10 : ℝ) ^ 6 ≤ L := by linarith only [hL]
  have hL_pos : 0 < L := by positivity
  have hH_ge24 : (10 : ℝ) ^ 24 ≤ H := (le_max_left _ _).trans hH_lo
  have hH_geL : 100 * Real.log L ≤ H := (le_max_right _ _).trans hH_lo
  have hH_pos : 0 < H := v3H_pos hp0 (by linarith only [hp1])
  have hq₁_pos : 0 < q₁ := v3q_pos hp₁0 hp₁1
  have hz₁_nn : 0 ≤ z₁ := by dsimp only [z₁]; linarith only [Real.one_le_exp hq₁_pos.le]
  have hz₁_eq : z₁ = p₁ / (1 - p₁) := by
    dsimp only [z₁, q₁, v3q]
    rw [Real.exp_neg, Real.exp_log (by linarith only [hp₁1])]
    field_simp [(by linarith only [hp₁1] : 1 - p₁ ≠ 0)]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hL_n
  have hn_ge_L38 : L ^ 38 ≤ (n : ℝ) := v3L_pow38_le_n hL
  have hloc := v3ACut_location_bounds (by linarith only [hL6]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos]) hL_n
  have hs_bds := v3S0_and_v3D_bounds (by linarith only [hL6]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos])
  have hs0_lo : (0 : ℝ) ≤ v3S0 n p := by
    refine le_trans ?_ hs_bds.1
    have h1 : 0 ≤ v3L n - 3 * Real.log (v3L n) := by linarith only [hH_geL, hH_hi, hL_pos]
    exact mul_nonneg (by linarith only [hH_pos]) h1
  have ha_ge10 : 10 ≤ a := by
    have h1 : (10 : ℝ) ≤ (a : ℝ) := by linarith only [hloc.1.1, hs0_lo, hH_ge24]
    exact_mod_cast h1
  have ha_le4L2 : (a : ℝ) ≤ 4 * L ^ 2 := by
    have h1 : v3S0 n p ≤ 2 * H * L := hs_bds.2.1
    have h2 : (a : ℝ) ≤ v3S0 n p + 2 * H + 4 := hloc.1.2
    nlinarith only [h1, h2, hH_hi, hL_pos, hL6]
  have hexpH_le : Real.exp (-H) ≤ L ^ (-100 : ℝ) := by
    rw [Real.rpow_neg hL_pos.le, Real.rpow_def_of_pos hL_pos, ← Real.exp_neg, Real.exp_le_exp]
    linarith only [hH_geL]
  -- Lower bound `v_min := n - a * (m_cap + 1) ≥ n * (1 - L^{-3})`!
  set v_min_nat : ℕ := n - a * (m_cap + 1)
  have hv_min_ge : (n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ (v_min_nat : ℝ) := by
    have hm_le : (m_cap : ℝ) ≤ (n : ℝ) * Real.exp (-H) := Nat.floor_le (by positivity)
    have hprod_le : (a : ℝ) * ((m_cap : ℝ) + 1) ≤ (n : ℝ) * L ^ (-(3 : ℝ)) := by
      have h1 : (a : ℝ) * (m_cap : ℝ) ≤ (n : ℝ) * (4 * L ^ 2 * L ^ (-100 : ℝ)) := by
        calc (a : ℝ) * (m_cap : ℝ) ≤ (4 * L ^ 2) * ((n : ℝ) * Real.exp (-H)) :=
              mul_le_mul ha_le4L2 hm_le (Nat.cast_nonneg _) (by positivity)
          _ ≤ (4 * L ^ 2) * ((n : ℝ) * L ^ (-100 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpH_le hn_pos.le) (by positivity)
          _ = (n : ℝ) * (4 * L ^ 2 * L ^ (-100 : ℝ)) := by ring
      have h2 : 4 * L ^ 2 * L ^ (-100 : ℝ) ≤ L ^ (-(3 : ℝ)) / 2 := by
        rw [← Real.rpow_natCast L 2, mul_assoc, ← Real.rpow_add hL_pos]
        have h98 : 8 * L ^ (-98 : ℝ) ≤ L ^ (-(3 : ℝ)) := by
          rw [show (-98 : ℝ) = -((98 : ℕ) : ℝ) by norm_num, show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hL_pos.le, Real.rpow_neg hL_pos.le, Real.rpow_natCast, Real.rpow_natCast,
            mul_inv_le_iff₀ (pow_pos hL_pos 98)]
          have hpow : L ^ 98 = L ^ 3 * L ^ 95 := by ring
          have h8 : (8 : ℝ) ≤ L ^ 95 := by
            calc (8 : ℝ) ≤ 2 ^ 95 := by norm_num
              _ ≤ L ^ 95 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL6]) 95
          rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_pos hL_pos 3).ne', one_mul]; exact h8
        linarith only [h98]
      have h3 : (a : ℝ) ≤ (n : ℝ) * L ^ (-(3 : ℝ)) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have hpow : L ^ 38 * L ^ (-(3 : ℝ)) = L ^ (35 : ℝ) := by
          rw [← Real.rpow_natCast L 38, ← Real.rpow_add hL_pos]; norm_num
        have h35 : 8 * L ^ 2 ≤ L ^ (35 : ℝ) := by
          rw [show (35 : ℝ) = ((35 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h8 : (8 : ℝ) ≤ L ^ 33 := by
            calc (8 : ℝ) ≤ 2 ^ 33 := by norm_num
              _ ≤ L ^ 33 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL6]) 33
          have : L ^ 35 = L ^ 33 * L ^ 2 := by ring
          rw [this]; nlinarith only [h8, sq_pos_of_pos hL_pos]
        have h4 : L ^ (35 : ℝ) ≤ (n : ℝ) * L ^ (-(3 : ℝ)) := by
          rw [← hpow]; exact mul_le_mul_of_nonneg_right hn_ge_L38 (Real.rpow_nonneg hL_pos.le _)
        linarith only [ha_le4L2, h35, h4]
      nlinarith only [h1, h2, h3, hn_pos]
    have hnat_le : a * (m_cap + 1) ≤ n := by
      have hL3 : L ^ (-(3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL6]) (by norm_num)
      have : ((a * (m_cap + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; nlinarith only [hprod_le, hL3, hn_pos]
      exact_mod_cast this
    dsimp only [v_min_nat]
    rw [Nat.cast_sub hnat_le, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith only [hprod_le]
  have hv_min_pos : (0 : ℝ) < (v_min_nat : ℝ) := by
    have hL3 : L ^ (-(3 : ℝ)) ≤ 1 / 2 := by
      rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, Real.rpow_natCast,
        inv_le_comm₀ (pow_pos hL_pos 3) (by norm_num)]
      have : (2 : ℝ) ≤ L ^ 3 := by nlinarith only [hL6, sq_nonneg L, show L ^ 3 = L * L ^ 2 by ring]
      linarith only [this]
    nlinarith only [hv_min_ge, hL3, hn_pos]
  have hov := (v3_twoLayer_overlap_sums hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hq₁_diff hC_nn hC_le hreg hreg).1
  -- Pull the outer sum over `W ∈ twoLayerLabels n a` outside `gnpExp n p₁`!
  have hsum_out : gnpExp n p₁ (plantingEnv n k a m_cap q mbar)
      = ∑ W ∈ twoLayerLabels n a,
          Real.log (1 + v3RhoHat n k a m_cap W.card q)
            * gnpExp n p₁ (fun G =>
                if (indepEdges W ∩ G.edgeFinset).Nonempty then
                  (∏ C ∈ nontrivialComps G W, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
                    / (((n - a * m_cap).descFactorial (∑ C ∈ nontrivialComps G W, C.card) : ℕ) : ℝ)
                else 0) := by
    unfold plantingEnv gnpExp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    refine Finset.sum_congr rfl fun G _ => ?_
    split_ifs <;> ring
  rw [hsum_out]
  -- Bound the expectation for each fixed `W ∈ twoLayerLabels n a` (`|W| = u ∈ {a, a - 1}`)!
  have hfixed_W : ∀ W ∈ twoLayerLabels n a,
      gnpExp n p₁ (fun G =>
        if (indepEdges W ∩ G.edgeFinset).Nonempty then
          (∏ C ∈ nontrivialComps G W, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
            / (((n - a * m_cap).descFactorial (∑ C ∈ nontrivialComps G W, C.card) : ℕ) : ℝ)
        else 0)
      ≤ 4 * (1 - p) ^ (W.card.choose 2) * (L ^ 20 / (n : ℝ)) := by
    intro W hW
    have hWu : W.card = a ∨ W.card = a - 1 := mem_twoLayerLabels_iff.mp hW
    have hEW_sub : indepEdges W ⊆ edgePairs n := fun e he => (Finset.mem_filter.mp he).1
    -- Notice `nontrivialComps G W` depends ONLY on `G.edgeFinset ∩ indepEdges W`!
    have hdep : ∀ G : SimpleGraph (Fin n),
        nontrivialComps G W = nontrivialComps (graphOfFinset (G.edgeFinset ∩ indepEdges W)) W := by
      intro G
      have hind_eq : G.induce (W : Set (Fin n)) = (graphOfFinset (G.edgeFinset ∩ indepEdges W)).induce (W : Set (Fin n)) := by
        rw [induce_inter_indepEdges, graphOfFinset_edgeFinset]
      unfold nontrivialComps
      simp only [hind_eq]
    have hrew_fn : (fun G : SimpleGraph (Fin n) =>
        if (indepEdges W ∩ G.edgeFinset).Nonempty then
          (∏ C ∈ nontrivialComps G W, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
            / (((n - a * m_cap).descFactorial (∑ C ∈ nontrivialComps G W, C.card) : ℕ) : ℝ)
        else 0)
        = fun G =>
          (fun T => if T.Nonempty then
            (∏ C ∈ nontrivialComps (graphOfFinset T) W, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
              / (((n - a * m_cap).descFactorial (∑ C ∈ nontrivialComps (graphOfFinset T) W, C.card) : ℕ) : ℝ)
          else 0) (G.edgeFinset ∩ indepEdges W) := by
      ext G
      rw [Finset.inter_comm (indepEdges W) G.edgeFinset, hdep G]
    have hgnp := gnpExp_of_inter_eq n p₁ hEW_sub (fun T => if T.Nonempty then
            (∏ C ∈ nontrivialComps (graphOfFinset T) W, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
              / (((n - a * m_cap).descFactorial (∑ C ∈ nontrivialComps (graphOfFinset T) W, C.card) : ℕ) : ℝ)
          else 0)
    rw [hrew_fn]
    refine hgnp.trans_le ?_
    -- Factor out `(1 - p₁)^(|indepEdges W|) = (1 - p₁)^(W.card.choose 2)`!
    have h1mp₁_pos : 0 < 1 - p₁ := by linarith only [hp₁1]
    have hfact : powersetExp (indepEdges W) p₁ (fun T =>
          if T.Nonempty then
            (∏ C ∈ nontrivialComps (graphOfFinset T) W, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
              / (((n - a * m_cap).descFactorial (∑ C ∈ nontrivialComps (graphOfFinset T) W, C.card) : ℕ) : ℝ)
          else 0)
        = (1 - p₁) ^ (W.card.choose 2) *
            ∑ T ∈ (indepEdges W).powerset.filter Finset.Nonempty,
              z₁ ^ T.card *
                ((∏ C ∈ nontrivialComps (graphOfFinset T) W, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
                  / (((n - a * m_cap).descFactorial (∑ C ∈ nontrivialComps (graphOfFinset T) W, C.card) : ℕ) : ℝ)) := by
      unfold powersetExp
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTsub := Finset.mem_powerset.mp hT
      have hwt : bernoulliWeight (indepEdges W) p₁ T = (1 - p₁) ^ (W.card.choose 2) * z₁ ^ T.card := by
        have hle : T.card ≤ W.card.choose 2 := (Finset.card_le_card hTsub).trans_eq (card_indepEdges W)
        unfold bernoulliWeight
        rw [card_indepEdges, hz₁_eq, div_pow]
        conv_rhs => rw [← Nat.add_sub_cancel' hle, pow_add]
        field_simp [(pow_pos h1mp₁_pos T.card).ne']
      beta_reduce
      rw [hwt]
      split_ifs
      · ring
      · simp
    rw [hfact]
    -- Group `T` by its nonempty family of nontrivial components `𝒞 = nontrivialComps (graphOfFinset T) W`,
    -- dropping terms where any `C ∈ 𝒞` has `a - 2 < C.card` (since `histPsi a mbar C.card = 0`!).
    let SubW : Finset (Finset (Fin n)) := W.powerset.filter fun C => 2 ≤ C.card ∧ C.card ≤ a - 2
    let FamW : Finset (Finset (Finset (Fin n))) := SubW.powerset.erase ∅
    let termOf : Finset (Fin n) → ℝ := fun C =>
      (C.card.factorial : ℝ) * histPsi a mbar C.card * overlapCoeff z₁ C.card / (v_min_nat : ℝ) ^ C.card
    have hterm_nn : ∀ C, 0 ≤ termOf C := fun C =>
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (histPsi_nonneg a hreg.1 C.card)) (overlapCoeff_nonneg hz₁_nn C.card))
        (pow_nonneg (Nat.cast_nonneg _) _)
    have hsum_T_le : ∑ T ∈ (indepEdges W).powerset.filter Finset.Nonempty,
          z₁ ^ T.card *
            ((∏ C ∈ nontrivialComps (graphOfFinset T) W, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
              / (((n - a * m_cap).descFactorial (∑ C ∈ nontrivialComps (graphOfFinset T) W, C.card) : ℕ) : ℝ))
        ≤ ∑ 𝒞 ∈ FamW, ∏ C ∈ 𝒞, termOf C := by
      -- Restrict sum to `T` with `nontrivialComps (graphOfFinset T) W ∈ FamW` (other `T` have product = 0!):
      let GoodT := ((indepEdges W).powerset.filter Finset.Nonempty).filter fun T =>
        nontrivialComps (graphOfFinset T) W ∈ FamW
      have hzero_out : ∀ T ∈ (indepEdges W).powerset.filter Finset.Nonempty, T ∉ GoodT →
          z₁ ^ T.card * ((∏ C ∈ nontrivialComps (graphOfFinset T) W, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
            / (((n - a * m_cap).descFactorial (∑ C ∈ nontrivialComps (graphOfFinset T) W, C.card) : ℕ) : ℝ)) = 0 := by
        intro T hT hnot
        have hTsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hTne := (Finset.mem_filter.mp hT).2
        have hG'_edges : (graphOfFinset T).edgeFinset = T := edgeFinset_graphOfFinset (hTsub.trans hEW_sub)
        have hspec := nontrivialComps_spec (graphOfFinset T) W
        have h𝒞_ne : (nontrivialComps (graphOfFinset T) W).Nonempty :=
          hspec.2.2.2.2.mp (by rw [hG'_edges, Finset.inter_eq_right.mpr hTsub]; exact hTne)
        have hnotFam : nontrivialComps (graphOfFinset T) W ∉ FamW := fun h =>
          hnot (Finset.mem_filter.mpr ⟨hT, h⟩)
        have hnotSub : ¬ (nontrivialComps (graphOfFinset T) W ⊆ SubW) := fun hsub =>
          hnotFam (Finset.mem_erase.mpr ⟨h𝒞_ne.ne_empty, Finset.mem_powerset.mpr hsub⟩)
        rw [Finset.not_subset] at hnotSub
        rcases hnotSub with ⟨C, hC, hCnot⟩
        have hC1 := hspec.1 C hC
        have hC_gt : a - 2 < C.card := by
          by_contra hle; push Not at hle
          exact hCnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC1.1, hC1.2, hle⟩)
        have hpsi0 : histPsi a mbar C.card = 0 := histPsi_zero_of_gt (by omega) hC_gt mbar
        have hprod0 : ∏ C' ∈ nontrivialComps (graphOfFinset T) W, ((C'.card.factorial : ℝ) * histPsi a mbar C'.card) = 0 :=
          Finset.prod_eq_zero hC (by rw [hpsi0, mul_zero])
        rw [hprod0, zero_div, mul_zero]
      have hrestrict : ∑ T ∈ (indepEdges W).powerset.filter Finset.Nonempty,
            z₁ ^ T.card * ((∏ C ∈ nontrivialComps (graphOfFinset T) W, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
              / (((n - a * m_cap).descFactorial (∑ C ∈ nontrivialComps (graphOfFinset T) W, C.card) : ℕ) : ℝ))
          = ∑ 𝒞 ∈ FamW, ∑ T ∈ GoodT.filter (fun T => nontrivialComps (graphOfFinset T) W = 𝒞),
              z₁ ^ T.card * ((∏ C ∈ 𝒞, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
                / (((n - a * m_cap).descFactorial (∑ C ∈ 𝒞, C.card) : ℕ) : ℝ)) := by
        rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_out]
        refine (Finset.sum_fiberwise_of_maps_to (s := GoodT) (t := FamW)
          (g := fun T => nontrivialComps (graphOfFinset T) W)
          (fun T hT => (Finset.mem_filter.mp hT).2) _).symm.trans ?_
        refine Finset.sum_congr rfl fun 𝒞 _ => Finset.sum_congr rfl fun T hT => ?_
        rw [(Finset.mem_filter.mp hT).2]
      rw [hrestrict]
      refine Finset.sum_le_sum fun 𝒞 h𝒞 => ?_
      rw [← Finset.sum_mul]
      -- If `GoodT.filter (nontrivialComps = 𝒞)` is empty, LHS = 0 ≤ RHS; otherwise `𝒞` is pairwise disjoint!
      by_cases hEmp : (GoodT.filter fun T => nontrivialComps (graphOfFinset T) W = 𝒞) = ∅
      · rw [hEmp, Finset.sum_empty, zero_mul]
        exact Finset.prod_nonneg fun C _ => hterm_nn C
      · rcases Finset.ne_empty_iff_nonempty.mp hEmp with ⟨T₀, hT₀⟩
        have h𝒞_disj : (𝒞 : Set (Finset (Fin n))).PairwiseDisjoint id := by
          rw [← (Finset.mem_filter.mp hT₀).2]
          exact (nontrivialComps_spec (graphOfFinset T₀) W).2.1
        have hJ_le_a : ∑ C ∈ 𝒞, C.card ≤ a := by
          have hsub : 𝒞.biUnion id ⊆ W := Finset.biUnion_subset.mpr fun C hC =>
            Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp h𝒞).2 hC)).1
          have h1 : ∑ C ∈ 𝒞, C.card = (𝒞.biUnion id).card :=
            (Finset.card_biUnion fun C₁ h₁ C₂ h₂ hne => h𝒞_disj h₁ h₂ hne).symm
          rw [h1]; exact (Finset.card_le_card hsub).trans (by rcases hWu with h | h <;> omega)
        -- Step A: `∑_{T : comps(T) = 𝒞} z₁ ^ T.card ≤ ∏ C ∈ 𝒞, overlapCoeff z₁ C.card`!
        have hconn_prod : ∑ T ∈ GoodT.filter (fun T => nontrivialComps (graphOfFinset T) W = 𝒞), z₁ ^ T.card
            ≤ ∏ C ∈ 𝒞, overlapCoeff z₁ C.card := by
          refine sum_fiber_comps_le (W := W) hz₁_nn h𝒞_disj (fun C hC =>
            (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp h𝒞).2 hC)).2.1) fun T hT => ?_
          have hT' := Finset.mem_filter.mp hT
          exact ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT'.1).1).1, hT'.2⟩
        -- Step B: Combine `hconn_prod` with `(n - a * m_cap)_J ≥ v_min_nat ^ J = ∏ C ∈ 𝒞, v_min_nat ^ C.card`!
        have hdesc_ge : (v_min_nat : ℝ) ^ (∑ C ∈ 𝒞, C.card) ≤ ((n - a * m_cap).descFactorial (∑ C ∈ 𝒞, C.card) : ℝ) := by
          have h1 := descFactorial_ge_pow_sub (n - a * m_cap) a (∑ C ∈ 𝒞, C.card) hJ_le_a
          have hsub_eq : n - a * m_cap - a = v_min_nat := by dsimp only [v_min_nat]; rw [Nat.mul_add, Nat.mul_one, Nat.sub_sub]
          rwa [hsub_eq] at h1
        have hdesc_pos : (0 : ℝ) < ((n - a * m_cap).descFactorial (∑ C ∈ 𝒞, C.card) : ℝ) :=
          lt_of_lt_of_le (pow_pos hv_min_pos _) hdesc_ge
        calc (∑ T ∈ GoodT.filter (fun T => nontrivialComps (graphOfFinset T) W = 𝒞), z₁ ^ T.card)
              * ((∏ C ∈ 𝒞, ((C.card.factorial : ℝ) * histPsi a mbar C.card))
                / (((n - a * m_cap).descFactorial (∑ C ∈ 𝒞, C.card) : ℕ) : ℝ))
            ≤ (∏ C ∈ 𝒞, overlapCoeff z₁ C.card)
                * ((∏ C ∈ 𝒞, ((C.card.factorial : ℝ) * histPsi a mbar C.card)) / (v_min_nat : ℝ) ^ (∑ C ∈ 𝒞, C.card)) :=
              mul_le_mul hconn_prod
                (div_le_div_of_nonneg_left (Finset.prod_nonneg fun C _ => mul_nonneg (Nat.cast_nonneg _) (histPsi_nonneg a hreg.1 C.card))
                  (pow_pos hv_min_pos _) hdesc_ge)
                (div_nonneg (Finset.prod_nonneg fun C _ => mul_nonneg (Nat.cast_nonneg _) (histPsi_nonneg a hreg.1 C.card)) hdesc_pos.le)
                (Finset.prod_nonneg fun C _ => overlapCoeff_nonneg hz₁_nn C.card)
          _ = ∏ C ∈ 𝒞, termOf C := by
              rw [← Finset.prod_pow_eq_pow_sum, ← mul_div_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
              refine Finset.prod_congr rfl fun C _ => by dsimp only [termOf]; ring
    -- Step C: `∑_{𝒞 ∈ SubW.powerset.erase ∅} ∏ C ∈ 𝒞, termOf C = ∏ C ∈ SubW, (1 + termOf C) - 1 ≤ exp(∑ C ∈ SubW, termOf C) - 1`!
    have hprod_id : ∑ 𝒞 ∈ FamW, ∏ C ∈ 𝒞, termOf C = (∏ C ∈ SubW, (1 + termOf C)) - 1 := by
      have h1 := Finset.prod_one_add (s := SubW) (f := termOf)
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset SubW), Finset.prod_empty] at h1
      dsimp only [FamW]; linarith only [h1]
    have hsum_SubW : ∑ C ∈ SubW, termOf C ≤ L ^ 20 / (n : ℝ) := by
      -- Group `C ∈ SubW` by `h = C.card ∈ Icc 2 (a - 2)`!
      have hfib : ∑ C ∈ SubW, termOf C
          = ∑ h ∈ Finset.Icc 2 (a - 2),
              (W.card.choose h : ℝ) * (h.factorial : ℝ) * histPsi a mbar h * overlapCoeff z₁ h / (v_min_nat : ℝ) ^ h := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 2 (a - 2))
          (fun C hC => Finset.mem_Icc.mpr (Finset.mem_filter.mp hC).2)]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hfilt_eq : SubW.filter (fun C => C.card = h) = W.powersetCard h := by
          ext C; simp only [SubW, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
          have hh' := Finset.mem_Icc.mp hh
          constructor
          · rintro ⟨⟨hsub, _, _⟩, rfl⟩; exact ⟨hsub, rfl⟩
          · rintro ⟨hsub, rfl⟩; exact ⟨⟨hsub, hh'.1, hh'.2⟩, rfl⟩
        rw [hfilt_eq]
        have hconst : ∀ C ∈ W.powersetCard h,
            termOf C = (h.factorial : ℝ) * histPsi a mbar h * overlapCoeff z₁ h / (v_min_nat : ℝ) ^ h := fun C hC => by
          dsimp only [termOf]; rw [(Finset.mem_powersetCard.mp hC).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
      rw [hfib]
      exact hov W.card hWu (v_min_nat : ℝ) hv_min_ge
    have hsum_nn : 0 ≤ ∑ C ∈ SubW, termOf C := Finset.sum_nonneg fun C _ => hterm_nn C
    have hexp_sub1 : (∏ C ∈ SubW, (1 + termOf C)) - 1 ≤ 2 * (L ^ 20 / (n : ℝ)) := by
      have hprod_le : ∏ C ∈ SubW, (1 + termOf C) ≤ Real.exp (∑ C ∈ SubW, termOf C) := by
        rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun C _ => by linarith only [hterm_nn C]) fun C _ => by
          linarith only [Real.add_one_le_exp (termOf C)]
      have hle_half : L ^ 20 / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hn_pos]
        have h2 : (2 : ℝ) * L ^ 20 ≤ L ^ 38 := by
          have : L ^ 38 = L ^ 18 * L ^ 20 := by ring
          have h18 : (2 : ℝ) ≤ L ^ 18 := by
            calc (2 : ℝ) ≤ 2 ^ 18 := by norm_num
              _ ≤ L ^ 18 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL6]) 18
          rw [this]; nlinarith only [h18, pow_pos hL_pos 20]
        linarith only [h2, hn_ge_L38]
      have hquad := exp_le_one_add_add_sq hsum_nn (hsum_SubW.trans (by linarith only [hle_half]))
      nlinarith only [hprod_le, hquad, hsum_SubW, hle_half, hsum_nn]
    -- Step D: `(1 - p₁)^(B_u) ≤ 2 * (1 - p)^(B_u)`!
    have h1mp_ratio : (1 - p₁) ^ (W.card.choose 2) ≤ 2 * (1 - p) ^ (W.card.choose 2) := by
      have h1mp_pos : 0 < 1 - p := by linarith only [hp1]
      have hrew1 : (1 - p₁) ^ (W.card.choose 2) = Real.exp (-q₁ * (W.card.choose 2 : ℝ)) := by
        dsimp only [q₁, v3q]; rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1mp₁_pos]
      have hrew0 : (1 - p) ^ (W.card.choose 2) = Real.exp (-q * (W.card.choose 2 : ℝ)) := by
        dsimp only [q, v3q]; rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1mp_pos]
      have hsplit_exp : Real.exp (-q₁ * (W.card.choose 2 : ℝ))
          = Real.exp (-q₁ * (W.card.choose 2 : ℝ) + q * (W.card.choose 2 : ℝ))
              * Real.exp (-q * (W.card.choose 2 : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hrew1, hrew0, hsplit_exp]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hch_le : (W.card.choose 2 : ℝ) ≤ 16 * L ^ 4 := by
        rw [choose_two_cast]
        have hW4 : (W.card : ℝ) ≤ 4 * L ^ 2 := by
          have : W.card ≤ a := by rcases hWu with h | h <;> omega
          exact (by exact_mod_cast this : (W.card : ℝ) ≤ (a : ℝ)).trans ha_le4L2
        nlinarith only [hW4, Nat.cast_nonneg (α := ℝ) W.card]
      have hdiff_le : -q₁ * (W.card.choose 2 : ℝ) + q * (W.card.choose 2 : ℝ) ≤ 1 / 2 := by
        have h1 : (q - q₁) * (W.card.choose 2 : ℝ) ≤ (L ^ 10 / (n : ℝ)) * (16 * L ^ 4) :=
          mul_le_mul (by linarith only [(abs_le.mp hq₁_diff).1]) hch_le (Nat.cast_nonneg _) (by positivity)
        have h2 : (L ^ 10 / (n : ℝ)) * (16 * L ^ 4) ≤ 1 / 2 := by
          rw [mul_comm, ← mul_div_assoc, div_le_iff₀ hn_pos]
          have hpow : L ^ 38 = L ^ 24 * L ^ 14 := by ring
          have h32 : (32 : ℝ) ≤ L ^ 24 := by
            calc (32 : ℝ) ≤ 2 ^ 24 := by norm_num
              _ ≤ L ^ 24 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL6]) 24
          have h14 : 16 * L ^ 4 * L ^ 10 = 16 * L ^ 14 := by ring
          nlinarith only [hn_ge_L38, hpow, h32, h14, pow_pos hL_pos 14]
        linarith only [h1, h2]
      calc Real.exp (-q₁ * (W.card.choose 2 : ℝ) + q * (W.card.choose 2 : ℝ))
          ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hdiff_le
        _ ≤ 1 + 1 / 2 + (1 / 2) ^ 2 := exp_le_one_add_add_sq (by norm_num) (by norm_num)
        _ ≤ 2 := by norm_num
    have hRHS_nn : 0 ≤ 2 * (L ^ 20 / (n : ℝ)) := by positivity
    calc (1 - p₁) ^ (W.card.choose 2) * _
        ≤ (1 - p₁) ^ (W.card.choose 2) * (2 * (L ^ 20 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (hsum_T_le.trans (hprod_id.symm ▸ hexp_sub1)) (pow_nonneg h1mp₁_pos.le _)
      _ ≤ (2 * (1 - p) ^ (W.card.choose 2)) * (2 * (L ^ 20 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right h1mp_ratio hRHS_nn
      _ = 4 * (1 - p) ^ (W.card.choose 2) * (L ^ 20 / (n : ℝ)) := by ring
  -- Sum `hfixed_W` over `W ∈ twoLayerLabels n a` (splitting `W.card = a` and `W.card = a - 1`) and apply `v3RhoHat_le_of_insertion`!
  have hrho_a := (v3RhoHat_le_of_insertion hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band (Or.inl rfl)).2
  have hrho_b := (v3RhoHat_le_of_insertion hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band (Or.inr rfl)).2
  have hsplit_labels : twoLayerLabels n a
      = (Finset.univ : Finset (Fin n)).powersetCard a ∪ (Finset.univ : Finset (Fin n)).powersetCard (a - 1) := by
    rfl
  have hdisj_ab : Disjoint ((Finset.univ : Finset (Fin n)).powersetCard a)
      ((Finset.univ : Finset (Fin n)).powersetCard (a - 1)) := by
    rw [Finset.disjoint_left]; intro W h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    omega
  calc ∑ W ∈ twoLayerLabels n a, Real.log (1 + v3RhoHat n k a m_cap W.card q) * _
      ≤ ∑ W ∈ twoLayerLabels n a,
          Real.log (1 + v3RhoHat n k a m_cap W.card q) * (4 * (1 - p) ^ (W.card.choose 2) * (L ^ 20 / (n : ℝ))) :=
        Finset.sum_le_sum fun W hW =>
          mul_le_mul_of_nonneg_left (hfixed_W W hW)
            (Real.log_nonneg (by linarith only [v3RhoHat_nonneg n k a m_cap W.card q]))
    _ = (∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            Real.log (1 + v3RhoHat n k a m_cap W.card q) * (4 * (1 - p) ^ (W.card.choose 2) * (L ^ 20 / (n : ℝ))))
          + (∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard (a - 1),
              Real.log (1 + v3RhoHat n k a m_cap W.card q) * (4 * (1 - p) ^ (W.card.choose 2) * (L ^ 20 / (n : ℝ)))) := by
        rw [hsplit_labels, Finset.sum_union hdisj_ab]
    _ = 4 * (L ^ 20 / (n : ℝ)) *
          (Real.log (1 + v3RhoHat n k a m_cap a q) * v3Mu n p a
            + Real.log (1 + v3RhoHat n k a m_cap (a - 1) q) * v3Mu n p (a - 1)) := by
        have hsum_u : ∀ u : ℕ, ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
              Real.log (1 + v3RhoHat n k a m_cap W.card q) * (4 * (1 - p) ^ (W.card.choose 2) * (L ^ 20 / (n : ℝ)))
            = 4 * (L ^ 20 / (n : ℝ)) * (Real.log (1 + v3RhoHat n k a m_cap u q) * v3Mu n p u) := by
          intro u
          have hcongr : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
              Real.log (1 + v3RhoHat n k a m_cap W.card q) * (4 * (1 - p) ^ (W.card.choose 2) * (L ^ 20 / (n : ℝ)))
                = Real.log (1 + v3RhoHat n k a m_cap u q) * (4 * (1 - p) ^ (u.choose 2) * (L ^ 20 / (n : ℝ))) :=
            fun W hW => by rw [(Finset.mem_powersetCard.mp hW).2]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          unfold v3Mu
          have h1mp : (1 - p) ^ (u.choose 2) = Real.exp (-v3q p * (u.choose 2 : ℝ)) := by
            unfold v3q; rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log (by linarith only [hp1])]
          rw [h1mp]; ring
        rw [hsum_u a, hsum_u (a - 1)]; ring
    _ ≤ 4 * (L ^ 20 / (n : ℝ)) * (4 * Real.exp 12 * v3TwoLayerT n p + 4 * Real.exp 12 * v3TwoLayerT n p) :=
        mul_le_mul_of_nonneg_left (add_le_add hrho_a hrho_b) (by positivity)
    _ = 32 * Real.exp 12 * L ^ 20 * v3TwoLayerT n p / (n : ℝ) := by ring

/-! ### Part 3: Common Non-Label Pairs and Tools for the Non-Near Second Moment -/

/-- Set of pairs of vertices lying in a common class of `Q₁ = (𝒮₁, f₁)` and a common class of
`Q₂ = (𝒮₂, f₂)`, excluding pairs that lie in a label of both `𝒮₁` and `𝒮₂`. -/
noncomputable def commonNonLabelPairs {n l₁ l₂ : ℕ}
    (𝒮₁ : Finset (Finset (Fin n))) (f₁ : Fin l₁ → Finset (Fin n))
    (𝒮₂ : Finset (Finset (Fin n))) (f₂ : Fin l₂ → Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  ((matchingEdges 𝒮₁ ∪ coloringEdges f₁) ∩ (matchingEdges 𝒮₂ ∪ coloringEdges f₂))
    \ (matchingEdges 𝒮₁ ∩ matchingEdges 𝒮₂)

/-- Exact inclusion–exclusion identity for the forced edge set `(E(Π₁) ∪ E(Π₂)) \ (E(𝒮₁) ∪ E(𝒮₂))`:
its cardinality is `F_{𝒮₁} + F_{𝒮₂} - C'`, where `C' = (commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card`. -/
lemma forcedEdges_union_sdiff_card {n l₁ l₂ : ℕ}
    {𝒮₁ : Finset (Finset (Fin n))} {f₁ : Fin l₁ → Finset (Fin n)}
    {𝒮₂ : Finset (Finset (Fin n))} {f₂ : Fin l₂ → Finset (Fin n)}
    (hd1 : Disjoint (coloringEdges f₁) (matchingEdges 𝒮₁))
    (hd2 : Disjoint (coloringEdges f₂) (matchingEdges 𝒮₂)) :
    ((coloringEdges f₁ ∪ coloringEdges f₂) \ (matchingEdges 𝒮₁ ∪ matchingEdges 𝒮₂)).card
        + (commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card
      = (coloringEdges f₁).card + (coloringEdges f₂).card := by
  set A₁ := matchingEdges 𝒮₁
  set B₁ := coloringEdges f₁
  set A₂ := matchingEdges 𝒮₂
  set B₂ := coloringEdges f₂
  -- `commonNonLabelPairs = (B₁ ∩ B₂) ∪ (B₁ ∩ A₂) ∪ (A₁ ∩ B₂)` (pairwise disjoint)!
  have hC_eq : commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂ = (B₁ ∩ B₂) ∪ (B₁ ∩ A₂) ∪ (A₁ ∩ B₂) := by
    ext e
    simp only [commonNonLabelPairs, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    have hn1 : ¬ (e ∈ B₁ ∧ e ∈ A₁) := fun h => Finset.disjoint_left.mp hd1 h.1 h.2
    have hn2 : ¬ (e ∈ B₂ ∧ e ∈ A₂) := fun h => Finset.disjoint_left.mp hd2 h.1 h.2
    tauto
  have hd_12 : Disjoint (B₁ ∩ B₂) (B₁ ∩ A₂) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact Finset.disjoint_left.mp hd2 (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd_3 : Disjoint ((B₁ ∩ B₂) ∪ (B₁ ∩ A₂)) (A₁ ∩ B₂) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_union.mp h1 with ha | hb
    · exact Finset.disjoint_left.mp hd1 (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp h2).1
    · exact Finset.disjoint_left.mp hd1 (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp h2).1
  have hC_card : (commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card
      = (B₁ ∩ B₂).card + (B₁ ∩ A₂).card + (A₁ ∩ B₂).card := by
    rw [hC_eq, Finset.card_union_of_disjoint hd_3, Finset.card_union_of_disjoint hd_12]
  -- Partition `B₁ = (B₁ \ (A₁ ∪ A₂)) ⊔ (B₁ ∩ A₂)` and `B₂ = (B₂ \ (A₁ ∪ A₂)) ⊔ (A₁ ∩ B₂)`!
  have hB1 : (B₁ \ (A₁ ∪ A₂)).card + (B₁ ∩ A₂).card = B₁.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      have hn1 : ¬ (e ∈ B₁ ∧ e ∈ A₁) := fun h => Finset.disjoint_left.mp hd1 h.1 h.2
      tauto
    · rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _ (Finset.mem_inter.mp h2).2)
  have hB2 : (B₂ \ (A₁ ∪ A₂)).card + (A₁ ∩ B₂).card = B₂.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      have hn2 : ¬ (e ∈ B₂ ∧ e ∈ A₂) := fun h => Finset.disjoint_left.mp hd2 h.1 h.2
      tauto
    · rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h2).1)
  have hinter : (B₁ \ (A₁ ∪ A₂)) ∩ (B₂ \ (A₁ ∪ A₂)) = B₁ ∩ B₂ := by
    ext e; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    have hn1 : ¬ (e ∈ B₁ ∧ e ∈ A₁) := fun h => Finset.disjoint_left.mp hd1 h.1 h.2
    have hn2 : ¬ (e ∈ B₂ ∧ e ∈ A₂) := fun h => Finset.disjoint_left.mp hd2 h.1 h.2
    tauto
  have hunion_sdiff : (B₁ ∪ B₂) \ (A₁ ∪ A₂) = (B₁ \ (A₁ ∪ A₂)) ∪ (B₂ \ (A₁ ∪ A₂)) := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hcu := Finset.card_union_add_card_inter (B₁ \ (A₁ ∪ A₂)) (B₂ \ (A₁ ∪ A₂))
  rw [← hunion_sdiff, hinter] at hcu
  omega

/-- Number of pairs lying in a common cell of two families of pairwise disjoint sets. -/
private lemma card_biUnion_indepEdges_inter {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (F : α → Finset (Fin n)) (G : β → Finset (Fin n))
    (hF : ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → Disjoint (F i₁) (F i₂))
    (hG : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (G j₁) (G j₂)) :
    ((I.biUnion fun i => indepEdges (F i)) ∩ (J.biUnion fun j => indepEdges (G j))).card
      = ∑ i ∈ I, ∑ j ∈ J, (F i ∩ G j).card.choose 2 := by
  have heq : (I.biUnion fun i => indepEdges (F i)) ∩ (J.biUnion fun j => indepEdges (G j))
      = (I ×ˢ J).biUnion fun p => indepEdges (F p.1 ∩ G p.2) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_product, mk_mem_indepEdges]
      constructor
      · rintro ⟨⟨i, hi, heP, hui, hvi⟩, ⟨j, hj, _, huj, hvj⟩⟩
        exact ⟨(i, j), ⟨hi, hj⟩, heP, ⟨hui, huj⟩, ⟨hvi, hvj⟩⟩
      · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, heP, hu, hv⟩
        exact ⟨⟨i, hi, heP, hu.1, hv.1⟩, ⟨j, hj, heP, hu.2, hv.2⟩⟩
  rw [heq, Finset.card_biUnion]
  · simp_rw [card_indepEdges]; rw [Finset.sum_product]
  · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hne
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hu1 := Finset.mem_inter.mp (mk_mem_indepEdges.mp he1).2.1
      have hu2 := Finset.mem_inter.mp (mk_mem_indepEdges.mp he2).2.1
      by_cases hi : i₁ = i₂
      · have hj : j₁ ≠ j₂ := fun h => hne (Prod.ext hi h)
        exact Finset.disjoint_left.mp (hG j₁ (Finset.mem_product.mp h₁).2 j₂ (Finset.mem_product.mp h₂).2 hj) hu1.2 hu2.2
      · exact Finset.disjoint_left.mp (hF i₁ (Finset.mem_product.mp h₁).1 i₂ (Finset.mem_product.mp h₂).1 hi) hu1.1 hu2.1

/-- Exact cell-wise decomposition of `(commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card` into ordinary cells
`f₁ c₁ ∩ f₂ c₂` and mixed cells `f₁ c₁ ∩ U₂`, `U₁ ∩ f₂ c₂`. -/
lemma commonNonLabelPairs_card_eq {n l₁ l₂ : ℕ}
    {𝒮₁ : Finset (Finset (Fin n))} (hS1 : (𝒮₁ : Set (Finset (Fin n))).PairwiseDisjoint id)
    {𝒮₂ : Finset (Finset (Fin n))} (hS2 : (𝒮₂ : Set (Finset (Fin n))).PairwiseDisjoint id)
    {f₁ : Fin l₁ → Finset (Fin n)} (hf1_sub : ∀ c, f₁ c ⊆ Finset.univ \ matchingVerts 𝒮₁)
    (hf1_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f₁ c₁) (f₁ c₂))
    {f₂ : Fin l₂ → Finset (Fin n)} (hf2_sub : ∀ c, f₂ c ⊆ Finset.univ \ matchingVerts 𝒮₂)
    (hf2_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f₂ c₁) (f₂ c₂)) :
    (commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card
      = (∑ c₁ : Fin l₁, ∑ c₂ : Fin l₂, (f₁ c₁ ∩ f₂ c₂).card.choose 2)
        + (∑ c₁ : Fin l₁, ∑ U₂ ∈ 𝒮₂, (f₁ c₁ ∩ U₂).card.choose 2)
        + (∑ U₁ ∈ 𝒮₁, ∑ c₂ : Fin l₂, (U₁ ∩ f₂ c₂).card.choose 2) := by
  have hd1 := coloringEdges_disjoint_matchingEdges hf1_sub
  have hd2 := coloringEdges_disjoint_matchingEdges hf2_sub
  set A₁ := matchingEdges 𝒮₁
  set B₁ := coloringEdges f₁
  set A₂ := matchingEdges 𝒮₂
  set B₂ := coloringEdges f₂
  have hC_eq : commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂ = (B₁ ∩ B₂) ∪ (B₁ ∩ A₂) ∪ (A₁ ∩ B₂) := by
    ext e; simp only [commonNonLabelPairs, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    have hn1 : ¬ (e ∈ B₁ ∧ e ∈ A₁) := fun h => Finset.disjoint_left.mp hd1 h.1 h.2
    have hn2 : ¬ (e ∈ B₂ ∧ e ∈ A₂) := fun h => Finset.disjoint_left.mp hd2 h.1 h.2
    tauto
  have hd_12 : Disjoint (B₁ ∩ B₂) (B₁ ∩ A₂) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact Finset.disjoint_left.mp hd2 (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd_3 : Disjoint ((B₁ ∩ B₂) ∪ (B₁ ∩ A₂)) (A₁ ∩ B₂) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_union.mp h1 with ha | hb
    · exact Finset.disjoint_left.mp hd1 (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp h2).1
    · exact Finset.disjoint_left.mp hd1 (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp h2).1
  rw [hC_eq, Finset.card_union_of_disjoint hd_3, Finset.card_union_of_disjoint hd_12]
  have h1 := card_biUnion_indepEdges_inter (Finset.univ : Finset (Fin l₁)) (Finset.univ : Finset (Fin l₂)) f₁ f₂ (fun i₁ _ i₂ _ h => hf1_disj i₁ i₂ h) (fun j₁ _ j₂ _ h => hf2_disj j₁ j₂ h)
  have h2 := card_biUnion_indepEdges_inter (Finset.univ : Finset (Fin l₁)) 𝒮₂ f₁ id (fun i₁ _ i₂ _ h => hf1_disj i₁ i₂ h) (fun j₁ h₁ j₂ h₂ h => hS2 h₁ h₂ h)
  have h3 := card_biUnion_indepEdges_inter 𝒮₁ (Finset.univ : Finset (Fin l₂)) (id : Finset (Fin n) → Finset (Fin n)) f₂ (fun i₁ h₁ i₂ h₂ h => hS1 h₁ h₂ h) (fun j₁ _ j₂ _ h => hf2_disj j₁ j₂ h)
  dsimp only [A₁, B₁, A₂, B₂, matchingEdges, coloringEdges] at *
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3

/-- Total vertex mass covered by large cells (intersection size `≥ 0.85 * s`) across all classes of
`Q₁ = 𝒮₁ ∪ image f₁` and `Q₂ = 𝒮₂ ∪ image f₂`. -/
noncomputable def largeCellMass {n l₁ l₂ : ℕ} (s : ℝ)
    (𝒮₁ : Finset (Finset (Fin n))) (f₁ : Fin l₁ → Finset (Fin n))
    (𝒮₂ : Finset (Finset (Fin n))) (f₂ : Fin l₂ → Finset (Fin n)) : ℕ :=
  let Q₁ := 𝒮₁ ∪ Finset.univ.image f₁
  let Q₂ := 𝒮₂ ∪ Finset.univ.image f₂
  ∑ U ∈ Q₁, ∑ V ∈ Q₂, if (85 / 100 : ℝ) * s ≤ ((U ∩ V).card : ℝ) then (U ∩ V).card else 0

/-- Near-equality predicate on partition pairs `(Q₁, Q₂)`: large cells (`≥ 0.85 * s`) cover more than
`(1 - δ) * n` vertices (with `δ = exp(-100)`). -/
def isNearPair {n l₁ l₂ : ℕ} (s δ : ℝ)
    (𝒮₁ : Finset (Finset (Fin n))) (f₁ : Fin l₁ → Finset (Fin n))
    (𝒮₂ : Finset (Finset (Fin n))) (f₂ : Fin l₂ → Finset (Fin n)) : Prop :=
  (1 - δ) * (n : ℝ) < (largeCellMass s 𝒮₁ f₁ 𝒮₂ f₂ : ℝ)

/-- Elementary falling-factorial lower bound: `(v)_J ≥ (v / e)^J` for ALL `J ≤ v`! -/
lemma descFactorial_ge_div_exp_pow (v J : ℕ) (hJv : J ≤ v) :
    ((v : ℝ) / Real.exp 1) ^ J ≤ (v.descFactorial J : ℝ) := by
  by_cases hJ0 : J = 0
  · subst hJ0; simp
  · have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdesc_pos : (0 : ℝ) < (v.descFactorial J : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hJv)
    rw [← Real.exp_log (pow_pos (div_pos hv_pos (Real.exp_pos 1)) J), ← Real.exp_log hdesc_pos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow, Real.log_div hv_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    -- Compare `log (v)_J = ∑_{t < J} log (v - t)` with the telescoping sum of `F m = m log m - m`,
    -- and use `(v - J) log (v - J) ≤ (v - J) log v`.
    have hsum_log : Real.log (v.descFactorial J : ℝ) = ∑ t ∈ Finset.range J, Real.log ((v - t : ℕ) : ℝ) := by
      clear hdesc_pos hJ0
      induction J with
      | zero => simp
      | succ J ih =>
        rw [Nat.descFactorial_succ, Finset.sum_range_succ, Nat.cast_mul, Real.log_mul, ih (by omega), add_comm]
        · exact Nat.cast_ne_zero.mpr (by omega)
        · exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
    rw [hsum_log]
    -- Elementary telescoping bound: `∀ m ≥ 1, (m * log m - m) - ((m - 1) * log (m - 1) - (m - 1)) ≤ log m`!
    -- Indeed `(m - 1) * (log m - log (m - 1)) = (m - 1) * log(1 + 1 / (m - 1)) ≤ (m - 1) * (1 / (m - 1)) = 1`!
    let F : ℕ → ℝ := fun m => if m = 0 then 0 else (m : ℝ) * Real.log (m : ℝ) - (m : ℝ)
    have hstep : ∀ m : ℕ, 1 ≤ m → F m - F (m - 1) ≤ Real.log (m : ℝ) := by
      intro m hm
      by_cases hm1 : m = 1
      · subst hm1; simp [F]
      · have hm2 : 2 ≤ m := by omega
        have hm0 : m ≠ 0 := by omega
        have hm10 : m - 1 ≠ 0 := by omega
        dsimp only [F]; simp only [hm0, hm10, ↓reduceIte]
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hm, Nat.cast_one]; ring
        have hlog_step : ((m - 1 : ℕ) : ℝ) * (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) ≤ 1 := by
          rw [← Real.log_div hm_pos.ne' hm1_pos.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
          have hmul := mul_le_mul_of_nonneg_left h1 hm1_pos.le
          have hrew : ((m - 1 : ℕ) : ℝ) * ((m : ℝ) / ((m - 1 : ℕ) : ℝ) - 1) = 1 := by
            field_simp [hm1_pos.ne']; linarith only [hcast]
          linarith only [hmul, hrew]
        linear_combination hlog_step + (Real.log (m : ℝ) - 1) * hcast
    have htele : F v - F (v - J) ≤ ∑ t ∈ Finset.range J, Real.log ((v - t : ℕ) : ℝ) := by
      clear hsum_log hdesc_pos hJ0
      induction J with
      | zero => simp
      | succ J ih =>
        rw [Finset.sum_range_succ]
        have h1 := ih (by omega)
        have h2 := hstep (v - J) (by omega)
        have hsub : v - J - 1 = v - (J + 1) := by omega
        rw [hsub] at h2
        linarith only [h1, h2]
    have hFv : F v = (v : ℝ) * Real.log (v : ℝ) - (v : ℝ) := by
      have hv0 : v ≠ 0 := by omega
      exact ite_eq_right hv0
    have hFvJ : F (v - J) ≤ ((v - J : ℕ) : ℝ) * Real.log (v : ℝ) - ((v - J : ℕ) : ℝ) := by
      by_cases hvJ0 : v - J = 0
      · rw [hvJ0]; simp [F]
      · dsimp only [F]; simp only [hvJ0, ↓reduceIte]
        have hlog_le : Real.log ((v - J : ℕ) : ℝ) ≤ Real.log (v : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le v J)
        have hm := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg (α := ℝ) (v - J))
        linarith only [hm]
    have hcast : ((v - J : ℕ) : ℝ) = (v : ℝ) - (J : ℝ) := Nat.cast_sub hJv
    rw [hcast] at hFvJ
    linarith only [htele, hFv, hFvJ]

/-- Elementary falling-factorial ratio for small `J`: if `2 * J ≤ v`, then
`(v.descFactorial J : ℝ) ≥ (v : ℝ) ^ J * Real.exp (-2 * (J : ℝ) ^ 2 / (v : ℝ))`. -/
lemma descFactorial_ge_pow_mul_exp_neg_sq {v J : ℕ} (h2J : 2 * J ≤ v) :
    (v : ℝ) ^ J * Real.exp (-2 * (J : ℝ) ^ 2 / (v : ℝ)) ≤ (v.descFactorial J : ℝ) := by
  by_cases hJ0 : J = 0
  · subst hJ0; simp
  · have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdesc_eq : (v.descFactorial J : ℝ) = ∏ t ∈ Finset.range J, ((v : ℝ) - (t : ℝ)) := by
      clear hJ0 hv_pos
      induction J with
      | zero => simp
      | succ J ih =>
        rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega),
          Nat.cast_sub (by omega), mul_comm]
    rw [hdesc_eq]
    have hterm : ∀ t ∈ Finset.range J, (v : ℝ) * Real.exp (-2 * (t : ℝ) / (v : ℝ)) ≤ (v : ℝ) - (t : ℝ) := by
      intro t ht
      have htJ : t < J := Finset.mem_range.mp ht
      have htv : (t : ℝ) / (v : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hv_pos]; have : (2 * t : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by omega : 2 * t ≤ v)
        linarith only [this]
      have h1 := le_log_one_sub_quad (show 0 ≤ (t : ℝ) / (v : ℝ) by positivity) htv
      have h2 : -2 * ((t : ℝ) / (v : ℝ)) ≤ Real.log (1 - (t : ℝ) / (v : ℝ)) := by
        have hsq : ((t : ℝ) / (v : ℝ)) ^ 2 ≤ (t : ℝ) / (v : ℝ) := by
          nlinarith only [htv, show 0 ≤ (t : ℝ) / (v : ℝ) by positivity]
        linarith only [h1, hsq]
      have hexp := Real.exp_le_exp.mpr h2
      rw [Real.exp_log (by linarith only [htv])] at hexp
      have hm := mul_le_mul_of_nonneg_left hexp hv_pos.le
      have hrew1 : (v : ℝ) * (1 - (t : ℝ) / (v : ℝ)) = (v : ℝ) - (t : ℝ) := by field_simp [hv_pos.ne']
      have hrew2 : -2 * ((t : ℝ) / (v : ℝ)) = -2 * (t : ℝ) / (v : ℝ) := by ring
      rwa [hrew1, hrew2] at hm
    have hprod := Finset.prod_le_prod₀ (fun t _ => by positivity) hterm
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum] at hprod
    have hsum_le : -2 * (J : ℝ) ^ 2 / (v : ℝ) ≤ ∑ t ∈ Finset.range J, (-2 * (t : ℝ) / (v : ℝ)) := by
      have hle_t : ∀ t ∈ Finset.range J, -2 * (J : ℝ) / (v : ℝ) ≤ -2 * (t : ℝ) / (v : ℝ) := fun t ht => by
        have : (t : ℝ) ≤ (J : ℝ) := by exact_mod_cast (Finset.mem_range.mp ht).le
        exact div_le_div_of_nonneg_right (by linarith only [this]) hv_pos.le
      calc -2 * (J : ℝ) ^ 2 / (v : ℝ) = ∑ _t ∈ Finset.range J, (-2 * (J : ℝ) / (v : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ ∑ t ∈ Finset.range J, (-2 * (t : ℝ) / (v : ℝ)) := Finset.sum_le_sum hle_t
    calc (v : ℝ) ^ J * Real.exp (-2 * (J : ℝ) ^ 2 / (v : ℝ))
        ≤ (v : ℝ) ^ J * Real.exp (∑ t ∈ Finset.range J, (-2 * (t : ℝ) / (v : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) (pow_nonneg hv_pos.le _)
      _ ≤ ∏ t ∈ Finset.range J, ((v : ℝ) - (t : ℝ)) := hprod

/-- Elementary convexity bound on `(1 - x) * log(1 - x) / x`: for `0 < x ≤ 1 - δ` with `0 < δ < 1`,
`(1 - x) * log(1 - x) ≤ -x * (δ * log(1 / δ))`. -/
lemma one_sub_mul_log_one_sub_le {x δ : ℝ} (hx0 : 0 ≤ x) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : x ≤ 1 - δ) :
    (1 - x) * Real.log (1 - x) ≤ -x * (δ * Real.log (1 / δ)) := by
  by_cases hx_zero : x = 0
  · subst hx_zero; simp
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
    -- With `lam = x / (1 - δ) ∈ [0, 1]`, `1 - x = (1 - lam) * 1 + lam * δ`; use convexity of `t log t`.
    have h1mδ : 0 < 1 - δ := by linarith only [hδ1]
    set lam := x / (1 - δ) with hlam
    have hlam0 : 0 ≤ lam := div_nonneg hx0 h1mδ.le
    have hlam1 : lam ≤ 1 := (div_le_one h1mδ).mpr hx
    have hcomb := Real.convexOn_mul_log.2 (show (1 : ℝ) ∈ Set.Ici 0 from zero_le_one)
      (show δ ∈ Set.Ici 0 from hδ0.le) (show 0 ≤ 1 - lam by linarith only [hlam1]) hlam0
      (sub_add_cancel 1 lam)
    have hmul : lam * (1 - δ) = x := div_mul_cancel₀ x h1mδ.ne'
    have hx_eq : (1 - lam) * 1 + lam * δ = 1 - x := by linear_combination -hmul
    simp only [smul_eq_mul, hx_eq, Real.log_one, mul_zero, zero_add] at hcomb
    have hlog_neg : Real.log δ = -Real.log (1 / δ) := by
      rw [one_div, Real.log_inv, neg_neg]
    have hlog_pos : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
    have hge_x : x ≤ lam := by dsimp only [lam]; exact le_div_self hx0 h1mδ (by linarith only [hδ0])
    calc (1 - x) * Real.log (1 - x) ≤ lam * (δ * Real.log δ) := hcomb
      _ = -(lam * (δ * Real.log (1 / δ))) := by rw [hlog_neg]; ring
      _ ≤ -(x * (δ * Real.log (1 / δ))) := by
          have := mul_le_mul_of_nonneg_right hge_x (mul_nonneg hδ0.le hlog_pos)
          linarith only [this]
      _ = -x * (δ * Real.log (1 / δ)) := by ring

/-- Exact identity `(1 + z)^(|S|.choose 2) = ∑ T ∈ S.powerset, overlapCoeff z T.card` for any finset `S`. -/
lemma one_add_pow_choose_two_eq_sum_powerset {α : Type*} [DecidableEq α] (z : ℝ) (S : Finset α) :
    (1 + z) ^ (S.card.choose 2) = ∑ T ∈ S.powerset, overlapCoeff z T.card := by
  rw [one_add_pow_choose_two_eq_sum_overlapCoeff z S.card]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (S.card + 1))
    (fun T hT => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT))))]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hfilt : S.powerset.filter (fun T => T.card = h) = S.powersetCard h := by
    ext T; simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hconst : ∀ T ∈ S.powersetCard h, overlapCoeff z T.card = overlapCoeff z h :=
    fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- Tail vertex mass bound for ordinary classes of size `> s + c * H` (`c > 0`):
uniformly over `𝒮` and rounded histogram `m`, the total number of vertices in ordinary classes of size
`> s + c * H` is at most `6 * √H * n * exp(-c^2 * H / 16 + 12)` (ZERO dependence on `L`!). -/
lemma twoLayerHist_upperTail_verts_le {n k : ℕ} {p c : ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hc0 : 0 < c) (hcH : 2 ≤ c * v3H p) (hc1 : c ≤ 1)
    {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    {m : ℕ → ℕ}
    (hm : let a := v3ACut n p; let q := v3q p; let i_lo := v3TwoLayerILo n k p; let c₀ := Nat.floor ((n : ℝ) / (k : ℝ))
      let v_S := n - (matchingVerts 𝒮).card; let l_S := k - 𝒮.card; let π_S := v3PiExtrap (a - 2) q ((v_S : ℝ) / (l_S : ℝ))
      (∀ i, m i ≠ 0 → i_lo ≤ i ∧ i ≤ a - 2) ∧ (∑ i ∈ Finset.Icc i_lo (a - 2), m i = l_S) ∧
      (∑ i ∈ Finset.Icc i_lo (a - 2), i * m i = v_S) ∧
      (∀ i ∈ Finset.Icc i_lo (a - 2), i ≠ c₀ → i ≠ c₀ + 1 → m i = Nat.floor ((l_S : ℝ) * π_S i))) :
    let H := v3H p
    let a := v3ACut n p
    let i_lo := v3TwoLayerILo n k p
    let s := (n : ℝ) / (k : ℝ)
    ∑ i ∈ (Finset.Icc i_lo (a - 2)).filter (fun i : ℕ => s + c * H < (i : ℝ)), (i : ℝ) * (m i : ℝ)
      ≤ 12 * Real.sqrt H * (n : ℝ) * Real.exp (-c ^ 2 * H / 16 + 12) := by
  intro H a i_lo s
  set L := v3L n
  set q := v3q p
  set c₀ := Nat.floor s
  set m_cap := v3TwoLayerMCap n p
  set v_S := n - (matchingVerts 𝒮).card
  set l_S := k - 𝒮.card
  set s_S := (v_S : ℝ) / (l_S : ℝ)
  set π_S := v3PiExtrap (a - 2) q s_S
  have _hc : c ≤ 1 := hc1
  have hL6 : (10 : ℝ) ^ 6 ≤ L := by linarith only [hL]
  have hL_pos : 0 < L := by positivity
  have hH_ge24 : (10 : ℝ) ^ 24 ≤ H := (le_max_left _ _).trans hH_lo
  have hH_geL : 100 * Real.log L ≤ H := (le_max_right _ _).trans hH_lo
  have hH_lo8 : max (10 ^ 8 : ℝ) (100 * Real.log L) ≤ H := max_le (by linarith only [hH_ge24]) hH_geL
  have hH_pos : 0 < H := v3H_pos hp0 (by linarith only [hp1])
  have hq_pos : 0 < q := v3q_pos hp0 (by linarith only [hp1])
  have hq_eq : q = 1 / H := by dsimp only [H, q, v3H]; rw [one_div_one_div]
  have hq24 : q ≤ 1 / (10 : ℝ) ^ 24 := by rw [hq_eq]; exact one_div_le_one_div_of_le (by positivity) hH_ge24
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hL_n
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hloc := v3ACut_location_bounds (by linarith only [hL6]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos]) hL_n
  have hs_bds := v3S0_and_v3D_bounds (by linarith only [hL6]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos])
  have hlogL_le : Real.log L ≤ L / 200 := by linarith only [hH_geL, hH_hi]
  have hs0_lo : (19 / 10 : ℝ) * H * L ≤ v3S0 n p := by nlinarith only [hs_bds.1, hlogL_le, hH_pos, hL_pos]
  have hL13_le1 : L ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL6]) (by norm_num)
  have hs_close : |s - v3S0 n p| ≤ 1 / 2 := hk_band.trans (by linarith only [hL13_le1])
  have hs_lo : (18 / 10 : ℝ) * H * L ≤ s := by nlinarith only [(abs_le.mp hs_close).1, hs0_lo, hH_ge24, hL]
  have hH_sq : H ^ 2 + 1 ≤ s := by nlinarith only [hs_lo, hH_ge24, hH_hi]
  have hs_big : 200 * H + 1 ≤ s := by nlinarith only [hH_sq, hH_ge24]
  have ha_ge10 : 10 ≤ a := by
    have h1 : (10 : ℝ) ≤ (a : ℝ) := by
      nlinarith only [hloc.1.1, hs0_lo, hH_ge24, mul_pos hH_pos hL_pos]
    exact_mod_cast h1
  have ha_c : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have h𝒮m := Finset.mem_filter.mp h𝒮
  have hr : 𝒮.card ≤ m_cap := h𝒮m.2.2
  have hy : (matchingVerts 𝒮).card ≤ a * 𝒮.card := by
    unfold matchingVerts
    calc (𝒮.biUnion id).card ≤ ∑ U ∈ 𝒮, U.card := Finset.card_biUnion_le
      _ ≤ ∑ _U ∈ 𝒮, a := Finset.sum_le_sum fun U hU => by
          rcases mem_twoLayerLabels_iff.mp (Finset.mem_powerset.mp h𝒮m.1 hU) with h | h <;> omega
      _ = a * 𝒮.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hins := v3_twoLayer_insertion_identity hL6 hp0 hp1 hH_lo8 hH_hi hL_n hk1 hk_band hr hy (Or.inl rfl)
  have hexpH_le : Real.exp (-H) ≤ L ^ (-100 : ℝ) := by
    rw [Real.rpow_neg hL_pos.le, Real.rpow_def_of_pos hL_pos, ← Real.exp_neg, Real.exp_le_exp]
    linarith only [hH_geL]
  have hs_S_diff : |s_S - s| ≤ 1 / (10 : ℝ) ^ 60 := by
    have hL5 : L ^ 5 * Real.exp (-H) ≤ 1 / (10 : ℝ) ^ 60 := by
      have h1 : L ^ 5 * L ^ (-100 : ℝ) = L ^ (-95 : ℝ) := by rw [← Real.rpow_natCast L 5, ← Real.rpow_add hL_pos]; norm_num
      have h2 : L ^ (-95 : ℝ) ≤ 1 / (10 : ℝ) ^ 60 := by
        rw [show (-95 : ℝ) = -((95 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, Real.rpow_natCast,
          one_div, inv_le_inv₀ (pow_pos hL_pos 95) (by positivity)]
        calc (10 : ℝ) ^ 60 ≤ ((10 : ℝ) ^ 6) ^ 95 := by norm_num
          _ ≤ L ^ 95 := pow_le_pow_left₀ (by positivity) hL6 95
      nlinarith only [hexpH_le, h1, h2, show (0 : ℝ) ≤ L ^ 5 by positivity]
    exact hins.2.1.trans hL5
  have hgauss_S := tiltedPMF_gaussian_upper_and_center_lower (s := s_S) (by omega : 1 ≤ a - 2) hq_pos hq24
    (by rw [hq_eq, one_div_one_div]; linarith only [(abs_le.mp hs_S_diff).1, hs_big])
    (by
      rw [hq_eq, one_div_one_div]
      have h1 : H ^ (3 / 2 : ℝ) ≤ H ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hH_ge24]) (by norm_num)
      rw [Real.rpow_two] at h1
      linarith only [h1, (abs_le.mp hs_S_diff).1, hH_sq])
    (by rw [hq_eq, one_div_one_div]; linarith only [ha_c, hloc.1.1, (abs_le.mp hs_close).2, (abs_le.mp hs_S_diff).2, hH_ge24])
    (by rw [hq_eq, one_div_one_div]; linarith only [ha_c, hloc.1.2, (abs_le.mp hs_close).1, (abs_le.mp hs_S_diff).1, hH_ge24])
  have hs_S_pos : 0 < s_S := by linarith only [(abs_le.mp hs_S_diff).1, hs_big, hH_pos]
  have hs_S_lt : s_S < ((a - 2 : ℕ) : ℝ) := by
    linarith only [ha_c, hloc.1.1, (abs_le.mp hs_close).2, (abs_le.mp hs_S_diff).2, hH_ge24]
  have hpi_eq : ∀ i ≤ a - 2, π_S i = tiltedPMF (a - 2) (v3SaddleNu (a - 2) q s_S) q i :=
    fun i hi => (ite_eq_left hi).symm
  have hpi_nn : ∀ i ≤ a - 2, 0 ≤ π_S i := fun i hi => by
    rw [hpi_eq i hi]
    exact tiltedPMF_nonneg (a - 2) (v3SaddleNu_spec (by omega) q hs_S_pos hs_S_lt).1 q i
  set S_hi := (Finset.Icc i_lo (a - 2)).filter (fun i : ℕ => s + c * H < (i : ℝ))
  have hcard_hi : (S_hi.card : ℝ) ≤ 3 * H := by
    have hsub : S_hi ⊆ Finset.Icc (Nat.floor s) a := by
      intro i hi
      have hfm := Finset.mem_filter.mp hi
      refine Finset.mem_Icc.mpr ⟨?_, by have := (Finset.mem_Icc.mp hfm.1).2; omega⟩
      have h1 : (Nat.floor s : ℝ) ≤ (i : ℝ) := (Nat.floor_le (by linarith only [hs_big, hH_pos])).trans
        (by nlinarith only [hfm.2, hc0, hH_pos])
      exact_mod_cast h1
    have hfa : Nat.floor s ≤ a := by
      have : (Nat.floor s : ℝ) ≤ (a : ℝ) := (Nat.floor_le (by linarith only [hs_big, hH_pos])).trans
        (by linarith only [hloc.1.1, (abs_le.mp hs_close).2, hH_ge24])
      exact_mod_cast this
    have hc_le : S_hi.card ≤ a - Nat.floor s + 1 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hfl_gt : s - 1 < (Nat.floor s : ℝ) := by linarith only [Nat.lt_floor_add_one s]
    calc (S_hi.card : ℝ) ≤ ((a - Nat.floor s + 1 : ℕ) : ℝ) := by exact_mod_cast hc_le
      _ = (a : ℝ) - (Nat.floor s : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_sub hfa, Nat.cast_one]
      _ ≤ 2 * H + 7 := by linarith only [hloc.1.2, (abs_le.mp hs_close).1, hfl_gt]
      _ ≤ 3 * H := by linarith only [hH_ge24]
  have hpt : ∀ i ∈ S_hi, (i : ℝ) * (m i : ℝ) ≤ 4 * (n : ℝ) / Real.sqrt H * Real.exp (-c ^ 2 * H / 16 + 12) := by
    intro i hi
    have hfm := Finset.mem_filter.mp hi
    have hi_le : i ≤ a - 2 := (Finset.mem_Icc.mp hfm.1).2
    have hne_c0 : i ≠ c₀ ∧ i ≠ c₀ + 1 := by
      have hc0_le : (c₀ : ℝ) ≤ s := Nat.floor_le (by linarith only [hs_big, hH_pos])
      constructor <;> (intro heq; subst heq; push_cast at hfm; linarith only [hc0_le, hfm.2, hcH])
    have hi_le_2s : (i : ℝ) ≤ 2 * s := by
      have hi_a : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : i ≤ a)
      linarith only [hi_a, hloc.1.2, (abs_le.mp hs_close).1, hs_big, hH_ge24]
    have hdiff_ge : c * H / 2 ≤ (i : ℝ) - s_S := by
      linarith only [hfm.2, (abs_le.mp hs_S_diff).2, hcH]
    have hi_half : s_S / 2 ≤ (i : ℝ) := by linarith only [hdiff_ge, hs_S_pos, hcH]
    have hup := hgauss_S.2.1 i hi_le hi_half
    rw [← hpi_eq i hi_le] at hup
    have hqH : 1 / q = H := by rw [hq_eq, one_div_one_div]
    rw [hqH] at hup
    have hsq_ge : c ^ 2 * H ^ 2 / 4 ≤ ((i : ℝ) - s_S) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hdiff_ge 2
      linarith only [this, show (c * H / 2) ^ 2 = c ^ 2 * H ^ 2 / 4 by ring]
    have hexp_le : -q * ((i : ℝ) - s_S) ^ 2 / 4 + 12 ≤ -c ^ 2 * H / 16 + 12 := by
      have hdiv := div_le_div_of_nonneg_right hsq_ge (show 0 ≤ 4 * H by positivity)
      have hrew1 : c ^ 2 * H ^ 2 / 4 / (4 * H) = c ^ 2 * H / 16 := by field_simp [hH_pos.ne']; ring
      have hrew2 : -q * ((i : ℝ) - s_S) ^ 2 / 4 = -(((i : ℝ) - s_S) ^ 2 / (4 * H)) := by
        rw [hq_eq]; ring
      linarith only [hdiv, hrew1, hrew2]
    have hm_le : (m i : ℝ) ≤ (k : ℝ) * ((1 / Real.sqrt H) * Real.exp (-c ^ 2 * H / 16 + 12)) := by
      rw [hm.2.2.2 i hfm.1 hne_c0.1 hne_c0.2]
      have hfl : (Nat.floor ((l_S : ℝ) * π_S i) : ℝ) ≤ (l_S : ℝ) * π_S i :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hpi_nn i hi_le))
      have hpi_le : π_S i ≤ (1 / Real.sqrt H) * Real.exp (-c ^ 2 * H / 16 + 12) :=
        hup.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))
      calc (Nat.floor ((l_S : ℝ) * π_S i) : ℝ) ≤ (l_S : ℝ) * π_S i := hfl
        _ ≤ (k : ℝ) * ((1 / Real.sqrt H) * Real.exp (-c ^ 2 * H / 16 + 12)) :=
            mul_le_mul (by exact_mod_cast Nat.sub_le k 𝒮.card) hpi_le (hpi_nn i hi_le) hk_pos.le
    calc (i : ℝ) * (m i : ℝ) ≤ (2 * s) * ((k : ℝ) * ((1 / Real.sqrt H) * Real.exp (-c ^ 2 * H / 16 + 12))) :=
          mul_le_mul hi_le_2s hm_le (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (n : ℝ) / Real.sqrt H * Real.exp (-c ^ 2 * H / 16 + 12) := by
          dsimp only [s]; field_simp [hk_pos.ne', (Real.sqrt_pos.mpr hH_pos).ne']
      _ ≤ 4 * (n : ℝ) / Real.sqrt H * Real.exp (-c ^ 2 * H / 16 + 12) := by
          have hnn : 0 ≤ (n : ℝ) / Real.sqrt H * Real.exp (-c ^ 2 * H / 16 + 12) := by positivity
          linarith only [hnn, show 2 * (n : ℝ) / Real.sqrt H * Real.exp (-c ^ 2 * H / 16 + 12) = 2 * ((n : ℝ) / Real.sqrt H * Real.exp (-c ^ 2 * H / 16 + 12)) by ring,
            show 4 * (n : ℝ) / Real.sqrt H * Real.exp (-c ^ 2 * H / 16 + 12) = 4 * ((n : ℝ) / Real.sqrt H * Real.exp (-c ^ 2 * H / 16 + 12)) by ring]
  calc ∑ i ∈ S_hi, (i : ℝ) * (m i : ℝ)
      ≤ ∑ _i ∈ S_hi, (4 * (n : ℝ) / Real.sqrt H * Real.exp (-c ^ 2 * H / 16 + 12)) := Finset.sum_le_sum hpt
    _ = (S_hi.card : ℝ) * (4 * (n : ℝ) / Real.sqrt H * Real.exp (-c ^ 2 * H / 16 + 12)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * H) * (4 * (n : ℝ) / Real.sqrt H * Real.exp (-c ^ 2 * H / 16 + 12)) :=
        mul_le_mul_of_nonneg_right hcard_hi (by positivity)
    _ = 12 * Real.sqrt H * (n : ℝ) * Real.exp (-c ^ 2 * H / 16 + 12) := by
        have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH_pos.le
        field_simp [(Real.sqrt_pos.mpr hH_pos).ne']
        nlinarith only [hsq]

private lemma pow_ten_div_le {L H N : ℝ} (hL : (10 : ℝ) ^ 6 ≤ L) (hH : 0 < H) (hHL : H ≤ L)
    (hN : L ^ 38 ≤ N) : L ^ 10 / N ≤ 1 / H / 2 := by
  have hL0 : 0 < L := by linarith only [hL]
  have hN0 : 0 < N := lt_of_lt_of_le (pow_pos hL0 38) hN
  rw [div_div, div_le_div_iff₀ hN0 (by positivity)]
  have h27 : (2 : ℝ) ≤ L ^ 27 :=
    le_trans (by linarith only [hL]) (le_self_pow₀ (by linarith only [hL]) (by norm_num))
  calc L ^ 10 * (H * 2) ≤ L ^ 10 * (L * 2) := by gcongr
    _ = L ^ 11 * 2 := by ring
    _ ≤ L ^ 11 * L ^ 27 := by gcongr
    _ = L ^ 38 := by ring
    _ ≤ 1 * N := by rw [one_mul]; exact hN

/-- Exponential bound for the product-form sum over cell specifications: for `B > 0` and a finite
set `S` of positive cell sizes, the sum of `∏ cellW / B^{∑ h}` factorizes and is at most
`exp (2 z F₁ F₂ / B^2 + ∑_{h ∈ S, h ≠ 2} h! Ψ₁(h) Ψ₂(h) w_h(z) / B^h)`. -/
private lemma sum_cellSpecs_le_exp {l₁ l₂ a : ℕ} {z B : ℝ} (hz_nn : 0 ≤ z) (hB : 0 < B)
    {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ} {m₁ m₂ : ℕ → ℕ}
    (hm₁_cnt : ∀ h : ℕ, ∑ c₁ : Fin l₁, (t₁ c₁).choose h = ∑ i ∈ Finset.range (a - 1), m₁ i * i.choose h)
    (hm₂_cnt : ∀ h : ℕ, ∑ c₂ : Fin l₂, (t₂ c₂).choose h = ∑ i ∈ Finset.range (a - 1), m₂ i * i.choose h)
    {SmallH : Finset ℕ} (h0_not : 0 ∉ SmallH) {cellW : Fin l₁ × Fin l₂ → ℕ → ℝ}
    (hcellW : cellW = fun p h => if h = 0 then 1 else
      overlapCoeff z h * ((t₁ p.1).descFactorial h : ℝ) * ((t₂ p.2).descFactorial h : ℝ) / (h.factorial : ℝ)) :
    ∑ h ∈ (Fintype.piFinset fun (_ : Fin l₁ × Fin l₂) => insert 0 SmallH),
        (∏ p : Fin l₁ × Fin l₂, cellW p (h p)) / B ^ (∑ p : Fin l₁ × Fin l₂, h p)
      ≤ Real.exp (2 * z * (histPairCount a m₁ : ℝ) * (histPairCount a m₂ : ℝ) / B ^ 2
          + ∑ h ∈ SmallH.erase 2, (h.factorial : ℝ) * histPsi a (fun i => (m₁ i : ℝ)) h
              * histPsi a (fun i => (m₂ i : ℝ)) h * overlapCoeff z h / B ^ h) := by
  have hcellW_nn : ∀ p h, 0 ≤ cellW p h := fun p h => by
    rw [hcellW]
    beta_reduce
    split_ifs
    · exact zero_le_one
    · exact div_nonneg (mul_nonneg (mul_nonneg (overlapCoeff_nonneg hz_nn h) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
  have hrew : ∀ h : Fin l₁ × Fin l₂ → ℕ,
      (∏ p : Fin l₁ × Fin l₂, cellW p (h p)) / B ^ (∑ p : Fin l₁ × Fin l₂, h p)
        = ∏ p : Fin l₁ × Fin l₂, (cellW p (h p) / B ^ (h p)) := fun h => by
    rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_div_distrib]
  simp_rw [hrew]
  -- `∑_{h ∈ pi (insert 0 SmallH)} ∏ p, g p (h p) = ∏ p, ∑ r ∈ insert 0 SmallH, g p r`!
  have hpi_eq : ∑ h ∈ (Fintype.piFinset fun (_ : Fin l₁ × Fin l₂) => insert 0 SmallH),
        ∏ p : Fin l₁ × Fin l₂, (cellW p (h p) / B ^ (h p))
      = ∏ p : Fin l₁ × Fin l₂, ∑ r ∈ insert 0 SmallH, (cellW p r / B ^ r) := by
    exact (Finset.prod_univ_sum (t := fun (_ : Fin l₁ × Fin l₂) => insert 0 SmallH)
      (f := fun p r => cellW p r / B ^ r)).symm
  rw [hpi_eq]
  have hfactor_le : ∀ p : Fin l₁ × Fin l₂,
      ∑ r ∈ insert 0 SmallH, (cellW p r / B ^ r)
        ≤ Real.exp (∑ r ∈ SmallH, (cellW p r / B ^ r)) := by
    intro p
    rw [Finset.sum_insert h0_not]
    have h0_val : cellW p 0 / B ^ 0 = 1 := by simp [hcellW]
    rw [h0_val]
    linarith only [Real.add_one_le_exp (∑ r ∈ SmallH, cellW p r / B ^ r)]
  have hprod_le : ∏ p : Fin l₁ × Fin l₂, ∑ r ∈ insert 0 SmallH, (cellW p r / B ^ r)
      ≤ Real.exp (∑ p : Fin l₁ × Fin l₂, ∑ r ∈ SmallH, (cellW p r / B ^ r)) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun r _ => div_nonneg (hcellW_nn p r) (pow_nonneg hB.le _))
      fun p _ => hfactor_le p
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  rw [Finset.sum_comm]
  -- Compute `∑ p : Fin l₁ × Fin l₂, cellW p r / B ^ r = r! * Ψ₁ r * Ψ₂ r * overlapCoeff z r / B ^ r`!
  have hsum_r : ∀ r ∈ SmallH, ∑ p : Fin l₁ × Fin l₂, (cellW p r / B ^ r)
      = (r.factorial : ℝ) * histPsi a (fun i => (m₁ i : ℝ)) r
          * histPsi a (fun i => (m₂ i : ℝ)) r * overlapCoeff z r / B ^ r := by
    intro r hr
    have hr0 : r ≠ 0 := fun h => h0_not (h ▸ hr)
    have hpt : ∀ p : Fin l₁ × Fin l₂, cellW p r / B ^ r
        = (r.factorial : ℝ) * overlapCoeff z r / B ^ r
            * (((t₁ p.1).choose r : ℝ) * ((t₂ p.2).choose r : ℝ)) := by
      intro p
      simp only [hcellW, hr0, ↓reduceIte]
      have hd1 : ((t₁ p.1).descFactorial r : ℝ) = (r.factorial : ℝ) * ((t₁ p.1).choose r : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (t₁ p.1) r
      have hd2 : ((t₂ p.2).descFactorial r : ℝ) = (r.factorial : ℝ) * ((t₂ p.2).choose r : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (t₂ p.2) r
      rw [hd1, hd2]
      have hf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      field_simp [hf, (pow_pos hB r).ne']
    simp_rw [hpt, ← Finset.mul_sum]
    have hprod_sum : ∑ p : Fin l₁ × Fin l₂, ((t₁ p.1).choose r : ℝ) * ((t₂ p.2).choose r : ℝ)
        = (∑ c₁ : Fin l₁, ((t₁ c₁).choose r : ℝ)) * (∑ c₂ : Fin l₂, ((t₂ c₂).choose r : ℝ)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
    have hpsi1 : ∑ c₁ : Fin l₁, ((t₁ c₁).choose r : ℝ) = histPsi a (fun i => (m₁ i : ℝ)) r := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (hm₁_cnt r)
      push_cast at h
      exact h
    have hpsi2 : ∑ c₂ : Fin l₂, ((t₂ c₂).choose r : ℝ) = histPsi a (fun i => (m₂ i : ℝ)) r := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (hm₂_cnt r)
      push_cast at h
      exact h
    rw [hprod_sum, hpsi1, hpsi2]; ring
  rw [Finset.sum_congr rfl hsum_r]
  -- Split `r = 2` (gives `2 * z * F₁ * F₂ / B^2`!) and `r ∈ SmallH.erase 2`:
  by_cases h2 : 2 ∈ SmallH
  · rw [← Finset.add_sum_erase _ _ h2]
    have h2_eq : ((2 : ℕ).factorial : ℝ) * histPsi a (fun i => (m₁ i : ℝ)) 2
          * histPsi a (fun i => (m₂ i : ℝ)) 2 * overlapCoeff z 2 / B ^ 2
        = 2 * z * (histPairCount a m₁ : ℝ) * (histPairCount a m₂ : ℝ) / B ^ 2 := by
      rw [overlapCoeff_two]
      have hF1_eq : histPsi a (fun i => (m₁ i : ℝ)) 2 = (histPairCount a m₁ : ℝ) := by
        unfold histPsi histPairCount; push_cast; rfl
      have hF2_eq : histPsi a (fun i => (m₂ i : ℝ)) 2 = (histPairCount a m₂ : ℝ) := by
        unfold histPsi histPairCount; push_cast; rfl
      rw [hF1_eq, hF2_eq]; norm_num [Nat.factorial]; ring
    rw [h2_eq]
  · have herase : SmallH.erase 2 = SmallH := Finset.erase_eq_of_notMem h2
    rw [herase]
    have hnn : 0 ≤ 2 * z * (histPairCount a m₁ : ℝ) * (histPairCount a m₂ : ℝ) / B ^ 2 := by positivity
    linarith only [hnn]

set_option maxHeartbeats 1000000 in
/-- Helper: bound on the marked small ordinary cells sum (`h ∈ [2, 0.85 s)`) for fixed remaining
vertex count `v' ≥ (δ / 2) * n` (where `δ = exp(-100)`):
splits `J' ≤ ⌊n^{1/3}⌋₊` and `J' > ⌊n^{1/3}⌋₊` via `v3_twoLayer_overlap_sums.3`! -/
lemma nonNear_marked_ord_sum_le {n k l₁ l₂ : ℕ} {p q' : ℝ}
    (hL : (10 : ℝ) ^ 110 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 100 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hq'_diff : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ))
    {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ}
    {m₁ m₂ : ℕ → ℕ}
    (hm₁_cnt : ∀ h : ℕ, ∑ c₁ : Fin l₁, (t₁ c₁).choose h = ∑ i ∈ Finset.range (v3ACut n p - 1), m₁ i * i.choose h)
    (hm₂_cnt : ∀ h : ℕ, ∑ c₂ : Fin l₂, (t₂ c₂).choose h = ∑ i ∈ Finset.range (v3ACut n p - 1), m₂ i * i.choose h)
    (hreg₁ : isRegularHist n k p ((v3L n) ^ 3) (fun i => (m₁ i : ℝ)))
    (hreg₂ : isRegularHist n k p ((v3L n) ^ 3) (fun i => (m₂ i : ℝ)))
    {v' : ℕ} (hv'_ge : Real.exp (-100) / 2 * (n : ℝ) ≤ (v' : ℝ)) (hv'_le : v' ≤ n)
    (hF₁_le : (histPairCount (v3ACut n p) m₁ : ℝ) ≤ (n : ℝ) * v3S0 n p)
    (hF₂_le : (histPairCount (v3ACut n p) m₂ : ℝ) ≤ (n : ℝ) * v3S0 n p) :
    let L := v3L n
    let a := v3ACut n p
    let s := (n : ℝ) / (k : ℝ)
    let z := Real.exp q' - 1
    let SmallH : Finset ℕ := (Finset.Icc 2 (a - 2)).filter (fun h : ℕ => (h : ℝ) < (85 / 100 : ℝ) * s)
    let SmallSpecs : Finset (Fin l₁ × Fin l₂ → ℕ) :=
      (Fintype.piFinset fun (_ : Fin l₁ × Fin l₂) => insert 0 SmallH).filter
        (fun h => ∑ p : Fin l₁ × Fin l₂, h p ≤ v')
    let cellW : Fin l₁ × Fin l₂ → ℕ → ℝ := fun p h =>
      if h = 0 then 1 else overlapCoeff z h * ((t₁ p.1).descFactorial h : ℝ) * ((t₂ p.2).descFactorial h : ℝ) / (h.factorial : ℝ)
    let F₁ := histPairCount a m₁
    let F₂ := histPairCount a m₂
    ∑ h ∈ SmallSpecs, (∏ p : Fin l₁ × Fin l₂, cellW p (h p)) / (v'.descFactorial (∑ p, h p) : ℝ)
      ≤ (1 + 1 / L ^ 4) * Real.exp (2 * z * (F₁ : ℝ) * (F₂ : ℝ) / (v' : ℝ) ^ 2) := by
  intro L a s z SmallH SmallSpecs cellW F₁ F₂
  have _hv' : v' ≤ n := hv'_le
  have hL36 : (10 : ℝ) ^ 36 ≤ L := by linarith only [hL]
  have hL6 : (10 : ℝ) ^ 6 ≤ L := by linarith only [hL]
  have hL_pos : 0 < L := by positivity
  have hH_ge100 : (10 : ℝ) ^ 100 ≤ v3H p := (le_max_left _ _).trans hH_lo
  have hH_ge24 : (10 : ℝ) ^ 24 ≤ v3H p := by linarith only [hH_ge100]
  have hH_geL : 100 * Real.log L ≤ v3H p := (le_max_right _ _).trans hH_lo
  have hH_lo24 : max (10 ^ 24 : ℝ) (100 * Real.log L) ≤ v3H p := max_le hH_ge24 hH_geL
  have hH_pos : 0 < v3H p := v3H_pos hp0 (by linarith only [hp1])
  have hq_pos : 0 < v3q p := v3q_pos hp0 (by linarith only [hp1])
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hL_n
  have hn_ge_L38 : L ^ 38 ≤ (n : ℝ) := v3L_pow38_le_n hL36
  have hq'_pos : 0 < q' := by
    have hq_eq : v3q p = 1 / v3H p := by unfold v3H; rw [one_div_one_div]
    have h1 := (abs_le.mp hq'_diff).1
    have hsmall : L ^ 10 / (n : ℝ) ≤ v3q p / 2 := by
      rw [hq_eq]
      exact pow_ten_div_le hL6 hH_pos (by linarith only [hH_hi, hL_pos]) hn_ge_L38
    linarith only [h1, hsmall, hq_pos]
  have hz_nn : 0 ≤ z := by dsimp only [z]; linarith only [Real.one_le_exp hq'_pos.le]
  have hz_le : z ≤ 2 / v3H p := by
    have hq_eq : v3q p = 1 / v3H p := by unfold v3H; rw [one_div_one_div]
    have hsmall : L ^ 10 / (n : ℝ) ≤ 1 / v3H p / 2 :=
      pow_ten_div_le hL6 hH_pos (by linarith only [hH_hi, hL_pos]) hn_ge_L38
    have h1 : q' - 1 / v3H p ≤ L ^ 10 / (n : ℝ) := hq_eq ▸ (abs_le.mp hq'_diff).2
    have hu_le : 1 / v3H p ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hH_ge24])
    have hu_pos : 0 < 1 / v3H p := one_div_pos.mpr hH_pos
    have hq'_le : q' ≤ 3 / 2 * (1 / v3H p) := by linarith only [h1, hsmall]
    have hq'_le1 : q' ≤ 1 / 4 := by linarith only [hq'_le, hu_le]
    have he := exp_le_one_add_add_sq hq'_pos.le (by linarith only [hq'_le1])
    have hsq : q' ^ 2 ≤ q' / 4 := by nlinarith only [hq'_le1, hq'_pos]
    have h2 : 2 / v3H p = 2 * (1 / v3H p) := by ring
    rw [h2]
    dsimp only [z]
    linarith only [he, hsq, hq'_le, hu_pos]
  have hcellW_nn : ∀ p h, 0 ≤ cellW p h := fun p h => by
    dsimp only [cellW]; split_ifs
    · exact zero_le_one
    · exact div_nonneg (mul_nonneg (mul_nonneg (overlapCoeff_nonneg hz_nn h) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
  have hv'_pos : (0 : ℝ) < (v' : ℝ) := lt_of_lt_of_le (by positivity) hv'_ge
  -- Helper identity: for any base `B > 0`, summing `∏ p, cellW p (h p) / B^(∑ h p)` over all `h ∈ pi (insert 0 SmallH)`
  -- is `≤ exp (∑_{h ∈ SmallH} h! * Ψ₁ h * Ψ₂ h * overlapCoeff z h / B^h)`!
  have hgen_prod : ∀ B : ℝ, 0 < B →
      ∑ h ∈ (Fintype.piFinset fun (_ : Fin l₁ × Fin l₂) => insert 0 SmallH),
          (∏ p : Fin l₁ × Fin l₂, cellW p (h p)) / B ^ (∑ p : Fin l₁ × Fin l₂, h p)
        ≤ Real.exp (2 * z * (F₁ : ℝ) * (F₂ : ℝ) / B ^ 2
            + ∑ h ∈ SmallH.erase 2, (h.factorial : ℝ) * histPsi a (fun i => (m₁ i : ℝ)) h
                * histPsi a (fun i => (m₂ i : ℝ)) h * overlapCoeff z h / B ^ h) := by
    intro B hB
    have h0_not : (0 : ℕ) ∉ SmallH := fun h0 => by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h0).1).1; omega
    exact sum_cellSpecs_le_exp hz_nn hB hm₁_cnt hm₂_cnt h0_not rfl
  -- Split `SmallSpecs` into `J' ≤ n^{1/3}` (`SmallSpecs1`) and `J' > n^{1/3}` (`SmallSpecs2`)!
  set Jcut : ℕ := Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ))
  set SmallSpecs1 := SmallSpecs.filter fun h => ∑ p, h p ≤ Jcut
  set SmallSpecs2 := SmallSpecs.filter fun h => ¬ (∑ p, h p ≤ Jcut)
  have hsplit : ∑ h ∈ SmallSpecs, (∏ p, cellW p (h p)) / (v'.descFactorial (∑ p, h p) : ℝ)
      = (∑ h ∈ SmallSpecs1, (∏ p, cellW p (h p)) / (v'.descFactorial (∑ p, h p) : ℝ))
        + (∑ h ∈ SmallSpecs2, (∏ p, cellW p (h p)) / (v'.descFactorial (∑ p, h p) : ℝ)) := by
    rw [← Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _), Finset.filter_union_filter_not_eq]
  have hov3 := (v3_twoLayer_overlap_sums hL36 hp0 hp1 hH_lo24 hH_hi hL_n hk1 hk_band hq'_diff
    (by positivity) (by nlinarith only [hL6, show (0 : ℝ) < L ^ 3 by positivity]) hreg₁ hreg₂).2.2
  have hC1_le_L : 2 * Real.exp 102 ≤ L := by
    have h1 : Real.exp 102 = (Real.exp 1) ^ 102 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h1]
    calc 2 * (Real.exp 1) ^ 102 ≤ 2 * (3 : ℝ) ^ 102 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 102) (by norm_num)
      _ ≤ (10 : ℝ) ^ 110 := by norm_num
      _ ≤ L := hL
  -- Bound Part 1 (`J' ≤ n^{1/3}`):
  have hPart1 : ∑ h ∈ SmallSpecs1, (∏ p, cellW p (h p)) / (v'.descFactorial (∑ p, h p) : ℝ)
      ≤ (1 + 1 / (2 * L ^ 4)) * Real.exp (2 * z * (F₁ : ℝ) * (F₂ : ℝ) / (v' : ℝ) ^ 2) := by
    -- For `J' ≤ Jcut`, `(v')_{J'} ≥ (v')^{J'} * exp(-2 Jcut^2 / v')` and `2 Jcut^2 / v' ≤ 1 / (8 L^4)`!
    have hJcut_le : (Jcut : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have h2J_le_v' : 2 * Jcut ≤ v' := by
      have h1 : 2 * (Jcut : ℝ) ≤ (v' : ℝ) := by
        have hn13_le : (n : ℝ) ^ (1 / 3 : ℝ) * L ^ 25 ≤ (n : ℝ) := by
          have hn23 : L ^ 25 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
            have h1' : (L ^ 38) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hn_ge_L38 (by norm_num)
            have h2' : L ^ 25 ≤ (L ^ 38) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_natCast L 38, ← Real.rpow_mul hL_pos.le, ← Real.rpow_natCast L 25]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL6]) (by norm_num)
            exact h2'.trans h1'
          have hmul : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith only [hn23, hmul, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
        have h2e : 2 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.exp (-100) / 2 * (n : ℝ) := by
          have hL25 : 4 * Real.exp 100 ≤ L ^ 25 := by
            have h1' : Real.exp 100 ≤ Real.exp 102 := Real.exp_le_exp.mpr (by norm_num)
            have hL24 : (2 : ℝ) ≤ L ^ 24 := by
              calc (2 : ℝ) ≤ 2 ^ 24 := by norm_num
                _ ≤ L ^ 24 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL6]) 24
            have hpow : L ^ 25 = L ^ 24 * L := by ring
            nlinarith only [h1', hC1_le_L, hL24, hpow, hL_pos]
          rw [Real.exp_neg, show (Real.exp 100)⁻¹ / 2 * (n : ℝ) = (n : ℝ) / (2 * Real.exp 100) by ring,
            le_div_iff₀ (by positivity)]
          nlinarith only [hn13_le, hL25, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
        linarith only [hJcut_le, h2e, hv'_ge]
      exact_mod_cast h1
    have hdesc_fac : ∀ h ∈ SmallSpecs1,
        (∏ p, cellW p (h p)) / (v'.descFactorial (∑ p, h p) : ℝ)
          ≤ Real.exp (2 * (Jcut : ℝ) ^ 2 / (v' : ℝ)) * ((∏ p, cellW p (h p)) / (v' : ℝ) ^ (∑ p, h p)) := by
      intro h hh
      have hJ_le : ∑ p, h p ≤ Jcut := (Finset.mem_filter.mp hh).2
      have hdesc := descFactorial_ge_pow_mul_exp_neg_sq (v := v') (J := ∑ p, h p) (by omega)
      have hJ_sq : ((∑ p, h p : ℕ) : ℝ) ^ 2 ≤ (Jcut : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hJ_le) 2
      have hexp_mono : Real.exp (-2 * (Jcut : ℝ) ^ 2 / (v' : ℝ)) ≤ Real.exp (-2 * ((∑ p, h p : ℕ) : ℝ) ^ 2 / (v' : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith only [hJ_sq]) hv'_pos.le)
      have hden_ge : (v' : ℝ) ^ (∑ p, h p) * Real.exp (-2 * (Jcut : ℝ) ^ 2 / (v' : ℝ)) ≤ (v'.descFactorial (∑ p, h p) : ℝ) :=
        (mul_le_mul_of_nonneg_left hexp_mono (pow_nonneg hv'_pos.le _)).trans hdesc
      have hdiv := div_le_div_of_nonneg_left
        (Finset.prod_nonneg (s := Finset.univ) fun p _ => hcellW_nn p (h p)) (by positivity) hden_ge
      have hrew : (∏ p, cellW p (h p)) / ((v' : ℝ) ^ (∑ p, h p) * Real.exp (-2 * (Jcut : ℝ) ^ 2 / (v' : ℝ)))
          = Real.exp (2 * (Jcut : ℝ) ^ 2 / (v' : ℝ)) * ((∏ p, cellW p (h p)) / (v' : ℝ) ^ (∑ p, h p)) := by
        rw [show -2 * (Jcut : ℝ) ^ 2 / (v' : ℝ) = -(2 * (Jcut : ℝ) ^ 2 / (v' : ℝ)) by ring, Real.exp_neg]
        field_simp [(pow_pos hv'_pos _).ne', (Real.exp_pos _).ne']
      linarith only [hdiv, hrew]
    have htail_3 : ∑ h ∈ SmallH.erase 2, (h.factorial : ℝ) * histPsi a (fun i => (m₁ i : ℝ)) h
          * histPsi a (fun i => (m₂ i : ℝ)) h * overlapCoeff z h / (v' : ℝ) ^ h ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hC1 : 1 ≤ 2 * Real.exp 100 := by
        have : (1 : ℝ) ≤ Real.exp 100 := Real.one_le_exp (by norm_num); linarith only [this]
      have hC1_L : 2 * Real.exp 100 ≤ L := by
        have : Real.exp 100 ≤ Real.exp 102 := Real.exp_le_exp.mpr (by norm_num)
        linarith only [this, hC1_le_L]
      have hv'_div : (n : ℝ) / (2 * Real.exp 100) ≤ (v' : ℝ) := by
        have hrew : Real.exp (-100) / 2 * (n : ℝ) = (n : ℝ) / (2 * Real.exp 100) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos 100).ne']
        linarith only [hv'_ge, hrew]
      have h3 := hov3 (2 * Real.exp 100) (v' : ℝ) hC1 hC1_L hv'_div
      have hsub : SmallH.erase 2 ⊆ (Finset.Icc 3 (a - 2)).filter (fun h : ℕ => (h : ℝ) < (85 / 100 : ℝ) * s) := by
        intro h hh
        rcases Finset.mem_erase.mp hh with ⟨hne2, hhS⟩
        rcases Finset.mem_filter.mp hhS with ⟨hIcc, hlt⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hIcc).1; omega, (Finset.mem_Icc.mp hIcc).2⟩, hlt⟩
      have hpt3 : ∀ h ∈ SmallH.erase 2,
          (h.factorial : ℝ) * histPsi a (fun i => (m₁ i : ℝ)) h * histPsi a (fun i => (m₂ i : ℝ)) h * overlapCoeff z h / (v' : ℝ) ^ h
            ≤ (h.factorial : ℝ) * histPsi a (fun i => (m₁ i : ℝ)) h * histPsi a (fun i => (m₂ i : ℝ)) h * overlapCoeff z h
                * (2 * Real.exp 100) ^ h / (v' : ℝ) ^ h := by
        intro h _
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hv'_pos.le _)
        have h1pow : (1 : ℝ) ≤ (2 * Real.exp 100) ^ h := one_le_pow₀ hC1
        have hnn : 0 ≤ (h.factorial : ℝ) * histPsi a (fun i => (m₁ i : ℝ)) h * histPsi a (fun i => (m₂ i : ℝ)) h * overlapCoeff z h :=
          mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (histPsi_nonneg a (fun _ => Nat.cast_nonneg _) _))
            (histPsi_nonneg a (fun _ => Nat.cast_nonneg _) _)) (overlapCoeff_nonneg hz_nn _)
        nlinarith only [h1pow, hnn]
      exact (Finset.sum_le_sum hpt3).trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (histPsi_nonneg a (fun _ => Nat.cast_nonneg _) _)) (histPsi_nonneg a (fun _ => Nat.cast_nonneg _) _))
          (overlapCoeff_nonneg hz_nn _)) (by positivity)) (pow_nonneg hv'_pos.le _)).trans h3)
    have hsum_sub : SmallSpecs1 ⊆ Fintype.piFinset fun (_ : Fin l₁ × Fin l₂) => insert 0 SmallH :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hexp_err : Real.exp (2 * (Jcut : ℝ) ^ 2 / (v' : ℝ) + (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 + 1 / (2 * L ^ 4) := by
      have harg1 : 2 * (Jcut : ℝ) ^ 2 / (v' : ℝ) ≤ 1 / (8 * L ^ 4) := by
        have hJ2 : (Jcut : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg _) hJcut_le 2
          rwa [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
            show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num] at this
        have hn13_ge : 32 * Real.exp 100 * L ^ 4 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
          have h1 : (L ^ 38) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hn_ge_L38 (by norm_num)
          have h2 : L ^ 12 ≤ (L ^ 38) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast L 38, ← Real.rpow_mul hL_pos.le, ← Real.rpow_natCast L 12]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL6]) (by norm_num)
          have h3 : 32 * Real.exp 100 * L ^ 4 ≤ L ^ 12 := by
            have he : Real.exp 100 ≤ Real.exp 102 := Real.exp_le_exp.mpr (by norm_num)
            have hL7 : (16 : ℝ) ≤ L ^ 7 := by
              calc (16 : ℝ) ≤ 2 ^ 7 := by norm_num
                _ ≤ L ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL6]) 7
            have hpow : L ^ 12 = L ^ 7 * L * L ^ 4 := by ring
            have h1' : 32 * Real.exp 100 ≤ L ^ 7 * L := by nlinarith only [he, hC1_le_L, hL7, hL_pos]
            rw [hpow]
            exact mul_le_mul_of_nonneg_right h1' (pow_nonneg hL_pos.le 4)
          exact h3.trans (h2.trans h1)
        have hmul : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [div_le_div_iff₀ hv'_pos (by positivity)]
        have hv'_div : (n : ℝ) / (2 * Real.exp 100) ≤ (v' : ℝ) := by
          have hrew : Real.exp (-100) / 2 * (n : ℝ) = (n : ℝ) / (2 * Real.exp 100) := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos 100).ne']
          linarith only [hv'_ge, hrew]
        have hstep : 16 * L ^ 4 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) / (2 * Real.exp 100) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith only [hn13_ge, hmul, Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)]
        nlinarith only [hJ2, hstep, hv'_div, pow_pos hL_pos 4]
      have harg2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / (8 * L ^ 4) := by
        rw [Real.rpow_neg hn_pos.le, ← one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h1 : L ^ 19 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          have ha : (L ^ 38) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hn_ge_L38 (by norm_num)
          have hb : (L ^ 38) ^ (1 / 2 : ℝ) = L ^ 19 := by
            rw [← Real.rpow_natCast L 38, ← Real.rpow_mul hL_pos.le, show ((38 : ℕ) : ℝ) * (1 / 2) = ((19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          linarith only [ha, hb]
        have h2 : 8 * L ^ 4 ≤ L ^ 19 := by
          have h15 : (8 : ℝ) ≤ L ^ 15 := by
            calc (8 : ℝ) ≤ 2 ^ 15 := by norm_num
              _ ≤ L ^ 15 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL6]) 15
          have : L ^ 19 = L ^ 15 * L ^ 4 := by ring
          rw [this]; nlinarith only [h15, pow_pos hL_pos 4]
        exact h2.trans h1
      have harg_tot : 2 * (Jcut : ℝ) ^ 2 / (v' : ℝ) + (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / (4 * L ^ 4) := by
        linarith only [harg1, harg2, show 1 / (8 * L ^ 4) + 1 / (8 * L ^ 4) = 1 / (4 * L ^ 4) by ring]
      have hle1 : 1 / (4 * L ^ 4) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hL6, show (1 : ℝ) ≤ L ^ 4 by
          calc (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL6])]
      have hq := exp_le_one_add_add_sq (by positivity : 0 ≤ 2 * (Jcut : ℝ) ^ 2 / (v' : ℝ) + (n : ℝ) ^ (-(1 / 2 : ℝ)))
        (harg_tot.trans (by linarith only [hle1]))
      have hsq : (2 * (Jcut : ℝ) ^ 2 / (v' : ℝ) + (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ 1 / (4 * L ^ 4) := by
        nlinarith only [harg_tot, hle1, show 0 ≤ 2 * (Jcut : ℝ) ^ 2 / (v' : ℝ) + (n : ℝ) ^ (-(1 / 2 : ℝ)) by positivity]
      linarith only [hq, harg_tot, hsq, show 1 / (4 * L ^ 4) + 1 / (4 * L ^ 4) = 1 / (2 * L ^ 4) by ring]
    calc ∑ h ∈ SmallSpecs1, (∏ p, cellW p (h p)) / (v'.descFactorial (∑ p, h p) : ℝ)
        ≤ ∑ h ∈ SmallSpecs1, Real.exp (2 * (Jcut : ℝ) ^ 2 / (v' : ℝ)) * ((∏ p, cellW p (h p)) / (v' : ℝ) ^ (∑ p, h p)) :=
          Finset.sum_le_sum hdesc_fac
      _ = Real.exp (2 * (Jcut : ℝ) ^ 2 / (v' : ℝ)) * ∑ h ∈ SmallSpecs1, (∏ p, cellW p (h p)) / (v' : ℝ) ^ (∑ p, h p) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (2 * (Jcut : ℝ) ^ 2 / (v' : ℝ)) *
            ∑ h ∈ (Fintype.piFinset fun (_ : Fin l₁ × Fin l₂) => insert 0 SmallH),
              (∏ p, cellW p (h p)) / (v' : ℝ) ^ (∑ p, h p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsum_sub fun _ _ _ =>
            div_nonneg (Finset.prod_nonneg fun p _ => hcellW_nn p _) (pow_nonneg hv'_pos.le _)) (Real.exp_pos _).le
      _ ≤ Real.exp (2 * (Jcut : ℝ) ^ 2 / (v' : ℝ)) *
            Real.exp (2 * z * (F₁ : ℝ) * (F₂ : ℝ) / (v' : ℝ) ^ 2 + (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left ((hgen_prod (v' : ℝ) hv'_pos).trans
            (Real.exp_le_exp.mpr (by linarith only [htail_3]))) (Real.exp_pos _).le
      _ = Real.exp (2 * (Jcut : ℝ) ^ 2 / (v' : ℝ) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.exp (2 * z * (F₁ : ℝ) * (F₂ : ℝ) / (v' : ℝ) ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ (1 + 1 / (2 * L ^ 4)) * Real.exp (2 * z * (F₁ : ℝ) * (F₂ : ℝ) / (v' : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_err (Real.exp_pos _).le
  -- Bound Part 2 (`J' > n^{1/3}`): use `(v')_{J'} ≥ (v' / e)^{J'}` and multiply by `exp(J' - n^{1/3}) ≥ 1`!
  have hPart2 : ∑ h ∈ SmallSpecs2, (∏ p, cellW p (h p)) / (v'.descFactorial (∑ p, h p) : ℝ)
      ≤ 1 / (2 * L ^ 4) * Real.exp (2 * z * (F₁ : ℝ) * (F₂ : ℝ) / (v' : ℝ) ^ 2) := by
    have hB_pos : 0 < (v' : ℝ) / Real.exp 2 := by positivity
    have hpt2 : ∀ h ∈ SmallSpecs2,
        (∏ p, cellW p (h p)) / (v'.descFactorial (∑ p, h p) : ℝ)
          ≤ Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ)) * ((∏ p, cellW p (h p)) / ((v' : ℝ) / Real.exp 2) ^ (∑ p, h p)) := by
      intro h hh
      have hJ_le_v' : ∑ p, h p ≤ v' := (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2
      have hJ_gt : (n : ℝ) ^ (1 / 3 : ℝ) < ((∑ p, h p : ℕ) : ℝ) := by
        have hgt : Jcut < ∑ p, h p := Nat.lt_of_not_ge (Finset.mem_filter.mp hh).2
        have h1 : (n : ℝ) ^ (1 / 3 : ℝ) < (Jcut : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (Jcut : ℝ) + 1 ≤ ((∑ p, h p : ℕ) : ℝ) := by exact_mod_cast hgt
        linarith only [h1, h2]
      have hdesc := descFactorial_ge_div_exp_pow v' (∑ p, h p) hJ_le_v'
      have hdiv := div_le_div_of_nonneg_left (Finset.prod_nonneg (s := Finset.univ) fun p _ => hcellW_nn p (h p)) (by positivity) hdesc
      have hge1 : 1 ≤ Real.exp (((∑ p, h p : ℕ) : ℝ) - (n : ℝ) ^ (1 / 3 : ℝ)) :=
        Real.one_le_exp (by linarith only [hJ_gt])
      have hrew : ((v' : ℝ) / Real.exp 2) ^ (∑ p, h p)
          = ((v' : ℝ) / Real.exp 1) ^ (∑ p, h p) * (Real.exp (((∑ p, h p : ℕ) : ℝ)))⁻¹ := by
        rw [div_pow, div_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
          show ((∑ p, h p : ℕ) : ℝ) * 2 = ((∑ p, h p : ℕ) : ℝ) + ((∑ p, h p : ℕ) : ℝ) by ring,
          Real.exp_add, mul_one]
        field_simp [(Real.exp_pos _).ne']
      calc (∏ p, cellW p (h p)) / (v'.descFactorial (∑ p, h p) : ℝ)
          ≤ (∏ p, cellW p (h p)) / ((v' : ℝ) / Real.exp 1) ^ (∑ p, h p) := hdiv
        _ ≤ Real.exp (((∑ p, h p : ℕ) : ℝ) - (n : ℝ) ^ (1 / 3 : ℝ))
              * ((∏ p, cellW p (h p)) / ((v' : ℝ) / Real.exp 1) ^ (∑ p, h p)) := by
            have hnn : 0 ≤ (∏ p, cellW p (h p)) / ((v' : ℝ) / Real.exp 1) ^ (∑ p, h p) :=
              div_nonneg (Finset.prod_nonneg fun p _ => hcellW_nn p (h p)) (by positivity)
            nlinarith only [hge1, hnn]
        _ = Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ)) * ((∏ p, cellW p (h p)) / ((v' : ℝ) / Real.exp 2) ^ (∑ p, h p)) := by
            rw [hrew, show ((∑ p, h p : ℕ) : ℝ) - (n : ℝ) ^ (1 / 3 : ℝ) = ((∑ p, h p : ℕ) : ℝ) + -(n : ℝ) ^ (1 / 3 : ℝ) by ring,
              Real.exp_add]
            field_simp [(Real.exp_pos _).ne', (pow_pos (div_pos hv'_pos (Real.exp_pos 1)) _).ne']
    have htail_3' : ∑ h ∈ SmallH.erase 2, (h.factorial : ℝ) * histPsi a (fun i => (m₁ i : ℝ)) h
          * histPsi a (fun i => (m₂ i : ℝ)) h * overlapCoeff z h / ((v' : ℝ) / Real.exp 2) ^ h
        ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hC1 : 1 ≤ 2 * Real.exp 102 := by
        have : (1 : ℝ) ≤ Real.exp 102 := Real.one_le_exp (by norm_num); linarith only [this]
      have hv'_div : (n : ℝ) / (2 * Real.exp 102) ≤ (v' : ℝ) / Real.exp 2 := by
        have hrew : Real.exp (-100) / 2 * (n : ℝ) / Real.exp 2 = (n : ℝ) / (2 * Real.exp 102) := by
          rw [Real.exp_neg, show (102 : ℝ) = 100 + 2 by norm_num, Real.exp_add]
          field_simp [(Real.exp_pos 100).ne', (Real.exp_pos 2).ne']
        have hdiv := div_le_div_of_nonneg_right hv'_ge (Real.exp_pos 2).le
        linarith only [hdiv, hrew]
      have h3 := hov3 (2 * Real.exp 102) ((v' : ℝ) / Real.exp 2) hC1 hC1_le_L hv'_div
      have hsub : SmallH.erase 2 ⊆ (Finset.Icc 3 (a - 2)).filter (fun h : ℕ => (h : ℝ) < (85 / 100 : ℝ) * s) := by
        intro h hh
        rcases Finset.mem_erase.mp hh with ⟨hne2, hhS⟩
        rcases Finset.mem_filter.mp hhS with ⟨hIcc, hlt⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hIcc).1; omega, (Finset.mem_Icc.mp hIcc).2⟩, hlt⟩
      have hpt3 : ∀ h ∈ SmallH.erase 2,
          (h.factorial : ℝ) * histPsi a (fun i => (m₁ i : ℝ)) h * histPsi a (fun i => (m₂ i : ℝ)) h * overlapCoeff z h / ((v' : ℝ) / Real.exp 2) ^ h
            ≤ (h.factorial : ℝ) * histPsi a (fun i => (m₁ i : ℝ)) h * histPsi a (fun i => (m₂ i : ℝ)) h * overlapCoeff z h
                * (2 * Real.exp 102) ^ h / ((v' : ℝ) / Real.exp 2) ^ h := by
        intro h _
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hB_pos.le _)
        have h1pow : (1 : ℝ) ≤ (2 * Real.exp 102) ^ h := one_le_pow₀ hC1
        have hnn : 0 ≤ (h.factorial : ℝ) * histPsi a (fun i => (m₁ i : ℝ)) h * histPsi a (fun i => (m₂ i : ℝ)) h * overlapCoeff z h :=
          mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (histPsi_nonneg a (fun _ => Nat.cast_nonneg _) _))
            (histPsi_nonneg a (fun _ => Nat.cast_nonneg _) _)) (overlapCoeff_nonneg hz_nn _)
        nlinarith only [h1pow, hnn]
      exact (Finset.sum_le_sum hpt3).trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (histPsi_nonneg a (fun _ => Nat.cast_nonneg _) _)) (histPsi_nonneg a (fun _ => Nat.cast_nonneg _) _))
          (overlapCoeff_nonneg hz_nn _)) (by positivity)) (pow_nonneg hB_pos.le _)).trans h3)
    -- Bound the quadratic term `2 * z * F₁ * F₂ / (v' / e^2)^2 ≤ L^5` (tiny compared to `n^{1/3} ≥ L^{12}`).
    have hquad_le : 2 * z * (F₁ : ℝ) * (F₂ : ℝ) / ((v' : ℝ) / Real.exp 2) ^ 2 + (n : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ L ^ 5 := by
      have hs0_le : v3S0 n p ≤ 2 * v3H p * L :=
        (v3S0_and_v3D_bounds (by linarith only [hL6]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos])).2.1
      have hF_sq : (F₁ : ℝ) * (F₂ : ℝ) ≤ (n : ℝ) ^ 2 * (4 * (v3H p) ^ 2 * L ^ 2) := by
        have h1 : (F₁ : ℝ) ≤ (n : ℝ) * (2 * v3H p * L) := hF₁_le.trans (mul_le_mul_of_nonneg_left hs0_le hn_pos.le)
        have h2 : (F₂ : ℝ) ≤ (n : ℝ) * (2 * v3H p * L) := hF₂_le.trans (mul_le_mul_of_nonneg_left hs0_le hn_pos.le)
        have hm := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        linarith only [hm, show (n : ℝ) * (2 * v3H p * L) * ((n : ℝ) * (2 * v3H p * L)) = (n : ℝ) ^ 2 * (4 * (v3H p) ^ 2 * L ^ 2) by ring]
      have hden_ge : (n : ℝ) ^ 2 / (4 * Real.exp 204) ≤ ((v' : ℝ) / Real.exp 2) ^ 2 := by
        have hv'_div : (n : ℝ) / (2 * Real.exp 102) ≤ (v' : ℝ) / Real.exp 2 := by
          have hrew : Real.exp (-100) / 2 * (n : ℝ) / Real.exp 2 = (n : ℝ) / (2 * Real.exp 102) := by
            rw [Real.exp_neg, show (102 : ℝ) = 100 + 2 by norm_num, Real.exp_add]
            field_simp [(Real.exp_pos 100).ne', (Real.exp_pos 2).ne']
          have hdiv := div_le_div_of_nonneg_right hv'_ge (Real.exp_pos 2).le
          linarith only [hdiv, hrew]
        have hsq := pow_le_pow_left₀ (by positivity) hv'_div 2
        have hrew : ((n : ℝ) / (2 * Real.exp 102)) ^ 2 = (n : ℝ) ^ 2 / (4 * Real.exp 204) := by
          rw [div_pow, mul_pow, ← Real.exp_natCast_mul]; norm_num
        linarith only [hsq, hrew]
      have hq_bd : 2 * z * (F₁ : ℝ) * (F₂ : ℝ) / ((v' : ℝ) / Real.exp 2) ^ 2
          ≤ 64 * Real.exp 204 * v3H p * L ^ 2 := by
        calc 2 * z * (F₁ : ℝ) * (F₂ : ℝ) / ((v' : ℝ) / Real.exp 2) ^ 2
            = 2 * z * ((F₁ : ℝ) * (F₂ : ℝ)) / ((v' : ℝ) / Real.exp 2) ^ 2 := by ring
          _ ≤ 2 * (2 / v3H p) * ((n : ℝ) ^ 2 * (4 * (v3H p) ^ 2 * L ^ 2)) / ((n : ℝ) ^ 2 / (4 * Real.exp 204)) := by
              refine div_le_div₀ (by positivity) ?_ (by positivity) hden_ge
              exact mul_le_mul (mul_le_mul_of_nonneg_left hz_le (by norm_num)) hF_sq (by positivity) (by positivity)
          _ = 64 * Real.exp 204 * v3H p * L ^ 2 := by
              field_simp [hH_pos.ne', hn_pos.ne', (Real.exp_pos 204).ne']; ring
      have h64_le : 64 * Real.exp 204 * v3H p * L ^ 2 ≤ L ^ 5 / 2 := by
        have h204 : 4 * Real.exp 204 = (2 * Real.exp 102) ^ 2 := by
          rw [mul_pow, ← Real.exp_natCast_mul]; norm_num
        -- `2 * exp 102 ≤ 10^108 ≤ L / 100`, since `L ≥ 10^110`.
        have hC1_tiny : 2 * Real.exp 102 ≤ L / 100 := by
          have h1' : Real.exp 102 = (Real.exp 1) ^ 102 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [h1']
          calc 2 * (Real.exp 1) ^ 102 ≤ 2 * (3 : ℝ) ^ 102 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 102) (by norm_num)
            _ ≤ (10 : ℝ) ^ 110 / 100 := by norm_num
            _ ≤ L / 100 := div_le_div_of_nonneg_right hL (by norm_num)
        have h1' : 4 * Real.exp 204 ≤ L ^ 2 / 10000 := by
          rw [h204]
          have := pow_le_pow_left₀ (by positivity) hC1_tiny 2
          linarith only [this, show (L / 100) ^ 2 = L ^ 2 / 10000 by ring]
        have h2' : 16 * (4 * Real.exp 204) * v3H p * L ^ 2 ≤ 16 * (L ^ 2 / 10000) * (L / 2) * L ^ 2 := by
          have ha : 16 * (4 * Real.exp 204) ≤ 16 * (L ^ 2 / 10000) := by linarith only [h1']
          have hb := mul_le_mul ha hH_hi hH_pos.le (by positivity)
          exact mul_le_mul_of_nonneg_right hb (sq_nonneg L)
        linarith only [h2', show 16 * (L ^ 2 / 10000) * (L / 2) * L ^ 2 = (8 / 10000 : ℝ) * L ^ 5 by ring,
          show 16 * (4 * Real.exp 204) * v3H p * L ^ 2 = 64 * Real.exp 204 * v3H p * L ^ 2 by ring,
          pow_pos hL_pos 5]
      have hL38_ge1 : (1 : ℝ) ≤ L ^ 38 := one_le_pow₀ (by linarith only [hL6])
      have hn_neg12 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn_ge_L38, hL38_ge1]) (by norm_num)
      have hL5_ge2 : (2 : ℝ) ≤ L ^ 5 := by
        calc (2 : ℝ) ≤ 2 ^ 5 := by norm_num
          _ ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL6]) 5
      linarith only [hq_bd, h64_le, hn_neg12, hL5_ge2]
    have hsum_sub2 : SmallSpecs2 ⊆ Fintype.piFinset fun (_ : Fin l₁ × Fin l₂) => insert 0 SmallH :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hexp_crush : Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ) + L ^ 5) ≤ 1 / (2 * L ^ 4) := by
      have hn13_ge : 2 * L ^ 5 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        have h1 : (L ^ 38) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hn_ge_L38 (by norm_num)
        have h2 : L ^ 12 ≤ (L ^ 38) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast L 38, ← Real.rpow_mul hL_pos.le, ← Real.rpow_natCast L 12]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL6]) (by norm_num)
        have h3 : 2 * L ^ 5 ≤ L ^ 12 := by
          have h7 : (2 : ℝ) ≤ L ^ 7 := by
            calc (2 : ℝ) ≤ 2 ^ 7 := by norm_num
              _ ≤ L ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL6]) 7
          have : L ^ 12 = L ^ 7 * L ^ 5 := by ring
          rw [this]; nlinarith only [h7, pow_pos hL_pos 5]
        exact h3.trans (h2.trans h1)
      have harg : -(n : ℝ) ^ (1 / 3 : ℝ) + L ^ 5 ≤ -L ^ 5 := by linarith only [hn13_ge]
      calc Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ) + L ^ 5) ≤ Real.exp (-L ^ 5) := Real.exp_le_exp.mpr harg
        _ ≤ 1 / (1 + L ^ 5) := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) (by linarith only [Real.add_one_le_exp (L ^ 5)])
        _ ≤ 1 / (2 * L ^ 4) := by
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            have : L ^ 5 = L * L ^ 4 := by ring
            nlinarith only [hL6, this, pow_pos hL_pos 4]
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * z * (F₁ : ℝ) * (F₂ : ℝ) / (v' : ℝ) ^ 2) :=
      Real.one_le_exp (by positivity)
    calc ∑ h ∈ SmallSpecs2, (∏ p, cellW p (h p)) / (v'.descFactorial (∑ p, h p) : ℝ)
        ≤ ∑ h ∈ SmallSpecs2, Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ)) *
            ((∏ p, cellW p (h p)) / ((v' : ℝ) / Real.exp 2) ^ (∑ p, h p)) := Finset.sum_le_sum hpt2
      _ = Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ)) *
            ∑ h ∈ SmallSpecs2, (∏ p, cellW p (h p)) / ((v' : ℝ) / Real.exp 2) ^ (∑ p, h p) := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ)) *
            ∑ h ∈ (Fintype.piFinset fun (_ : Fin l₁ × Fin l₂) => insert 0 SmallH),
              (∏ p, cellW p (h p)) / ((v' : ℝ) / Real.exp 2) ^ (∑ p, h p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsum_sub2 fun _ _ _ =>
            div_nonneg (Finset.prod_nonneg fun p _ => hcellW_nn p _) (pow_nonneg hB_pos.le _)) (Real.exp_pos _).le
      _ ≤ Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (L ^ 5) :=
          mul_le_mul_of_nonneg_left ((hgen_prod ((v' : ℝ) / Real.exp 2) hB_pos).trans
            (Real.exp_le_exp.mpr (by linarith only [htail_3', hquad_le]))) (Real.exp_pos _).le
      _ = Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ) + L ^ 5) := (Real.exp_add _ _).symm
      _ ≤ 1 / (2 * L ^ 4) := hexp_crush
      _ ≤ 1 / (2 * L ^ 4) * Real.exp (2 * z * (F₁ : ℝ) * (F₂ : ℝ) / (v' : ℝ) ^ 2) := by
          nlinarith only [hexp_ge1, show 0 ≤ 1 / (2 * L ^ 4) by positivity]
  rw [hsplit]
  have hrew : (1 + 1 / (2 * L ^ 4)) + 1 / (2 * L ^ 4) = 1 + 1 / L ^ 4 := by field_simp [hL_pos.ne']; ring
  refine (add_le_add hPart1 hPart2).trans (le_of_eq ?_)
  rw [← add_mul, hrew]

end ChiGnpE2E
