module

public import ChiGnpE2E.CriticalWindow17
public import ChiGnpE2E.ColoringBridge
public import ChiGnpE2E.GraphProb
import Mathlib.Tactic

/-!
# Paper 13 v3 — Theorem 1.9(ii): Zero-Second-Moment Anti-Concentration in `G(n, p)` and `G(n, m)`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves Paper 13 v3 Theorem 1.9(ii) (`139A` Theorem B + Wave 140A B7 & B8) unconditionally and
end-to-end on native Mathlib `SimpleGraph (Fin n)` and `SimpleGraph.chromaticNumber`, with ZERO
second-moment coloring engine:

1. **Part 1 — Exact `G(n, p)` Planting Lemma (`139A §4.2`, Heckel–Riordan Lemma 19 extended to `p → 0`):**
   - `gnpProb_indepSet_and_comap`: exact factorization of `isIndepSet G S` and any event on `G[Sᶜ]`.
   - `planting_step_gnp`: exact 1-step Cauchy–Schwarz planting bound
     `gnpProb n p (χ ≤ t) - √(gnpVar (n + a) p I_a) / (2 * μ_a) ≤ gnpProb (n + a) p (χ ≤ t + 1)`.
   - `gnpVar_indepSetCount_le`: elementary 2-regime convex-quadratic overlap bound `Var(I_a) ≤ 2 * μ_a`.
   - `planting_multistep_gnp` & `interval_step_of_planting_gnp`: `r`-step induction yielding the
     deterministic interval step `s_{n + r * a} ≤ s_n + ℓ + r`.

2. **Part 2 — Exact `G(n, m)` Joint Planting + Count Correction (`Wave 140A §2.7 B8`):**
   - `choose_sub_div_choose_submult`: log-concavity of `h_t = C(N - t, m) / C(N, m)` giving `h_{r F} ≤ h_F^r`.
   - `gnm_frozen_coloring_add_edges`: exact bipartite double-counting bound for adding `δ` random edges
     to a frozen `t`-coloring with no `(a + 2)`-independent set.
   - `gnm_planting_multistep` & `interval_step_of_planting_gnm`: 3-step joint planting + hypergeometric
     remainder `M'` + frozen-coloring count correction yielding `s_{n + r * a} ≤ s_n + ℓ + r` in
     exact `G(n, ⌊p C(n, 2)⌋)`.

3. **Part 3 — Finite-Sum Variational First-Moment Curve (`139A §4.1`):**
   - `A_fin`, `Phi_fin`, `T_curve`: completely elementary finite-sum saddle upper bound `Z_k ≤ exp(Phi_fin)`
     valid simultaneously in `G(n, p)` and `G(n, m)` without `Real.Gamma` or implicit differentiation.
   - `T_lower_bound_gnp` & `T_lower_bound_gnm`: Markov lower bound `P(χ ≤ ⌊T(n) - 1⌋) ≤ 1 / N`.
   - `T_variational_step_lb`: direct variational step bound `T(n + r a) - T(n) ≥ r + r * gain / Λ_k`.

4. **Part 4 — Wave 140A B7 Exact Weighted Cycle Integral (`weighted_cycle_integral_pos`):**
   - Proves the weighted cycle average with weight `e^{q x / 2}` stays strictly positive all the way
     to `p_0 = 1 / 2` (`q = log 2`).

5. **Part 5 — Cycle Telescoping & Flagship Theorems (`main_thm_1_9_ii_anticonc_gnp`,
   `main_thm_1_9_ii_anticonc_gnm`, `chi_anticonc_no_second_moment_gnp`, `chi_anticonc_no_second_moment_gnm`):**
   - For every `ε > 0`, `β ∈ (0, 1/2)`, all sufficiently large `N`, every `p ∈ [(4 + ε) / ln N, 1 / 2]`,
     and every `0 < w ≤ 1/4 - 1 / (q ln N) - ε`, there exists `n ∈ [N / (ln N)^7, N]` where NO integer
     interval of length `⌊n^w⌋` contains `χ(G)` with probability `≥ 1/2 + β`, in BOTH `G(n, p)` and
     `G(n, ⌊p C(n, 2)⌋)`.
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Part 1: Exact `G(n, p)` Planting Step, Overlap Variance Bound, and Multi-Step Coupling -/

/-- If `S ⊆ Fin (n + a)` is an independent set of `G` and the induced subgraph on `Sᶜ` (pulled back
along `e : Fin n ≃ {v : Fin (n + a) // v ∉ S}`) has chromatic number `≤ t`, then `G.chromaticNumber ≤ t + 1`. -/
theorem chromaticNumber_le_succ_of_indepSet {n a t : ℕ} (G : SimpleGraph (Fin (n + a)))
    (S : Finset (Fin (n + a))) (e : Fin n ≃ {v : Fin (n + a) // v ∉ S})
    (hS : isIndepSet G S)
    (hsub : (G.comap (fun v => (e v).1)).chromaticNumber ≤ (t : ℕ∞)) :
    G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞) := by
  have hcol : (G.comap (fun v => (e v).1)).Colorable t :=
    (chromaticNumber_le_iff_colorable_bridge _).mp hsub
  rcases hcol with ⟨C⟩
  have hcol' : G.Colorable (t + 1) := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => if hv : v ∈ S then Fin.last t else (C (e.symm ⟨v, hv⟩)).castSucc) ?_⟩
    intro u v huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact (hS u hu v hv huv).elim
    · simp only [hu, hv, ↓reduceDIte]
      exact (Fin.castSucc_lt_last _).ne'
    · simp only [hu, hv, ↓reduceDIte]
      exact (Fin.castSucc_lt_last _).ne
    · simp only [hu, hv, ↓reduceDIte]
      intro heq
      have hCeq : C (e.symm ⟨u, hu⟩) = C (e.symm ⟨v, hv⟩) := Fin.castSucc_injective t heq
      have hadj : (G.comap (fun w => (e w).1)).Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) := by
        simpa [SimpleGraph.comap_adj] using huv
      exact C.valid hadj hCeq
  exact hcol'.chromaticNumber_le

/-- Exact `G(n + a, p)` factorization between `isIndepSet G S` and any predicate on the induced
subgraph `G.comap (fun v => (e v).1)` on `Sᶜ` (since `indepEdges S` and the edge set on `Sᶜ` are disjoint). -/
theorem gnpProb_indepSet_and_comap {n a : ℕ} (p : ℝ)
    (S : Finset (Fin (n + a))) (hS : S.card = a)
    (e : Fin n ≃ {v : Fin (n + a) // v ∉ S})
    (P : SimpleGraph (Fin n) → Prop) :
    gnpProb (n + a) p (fun G => isIndepSet G S ∧ P (G.comap (fun v => (e v).1)))
      = (1 - p) ^ (a.choose 2) * gnpProb n p P := by
  -- Map `Sym2 (Fin n)` injectively into `edgePairs (n + a)` via `e`:
  let embV : Fin n ↪ Fin (n + a) :=
    ⟨fun v => (e v).1, fun v₁ v₂ h => e.injective (Subtype.ext h)⟩
  let embE : Sym2 (Fin n) ↪ Sym2 (Fin (n + a)) :=
    ⟨Sym2.map embV, Sym2.map.injective embV.injective⟩
  let E_in : Finset (Sym2 (Fin (n + a))) := (edgePairs n).map embE
  have hEin_sub : E_in ⊆ edgePairs (n + a) := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    rw [mem_edgePairs_iff] at hy ⊢
    induction y using Sym2.ind with
    | _ u v =>
      simp only [embE, Function.Embedding.coeFn_mk, Sym2.mk_isDiag_iff] at hy ⊢
      exact fun h => hy (embV.injective h)
  have hS_sub : indepEdges S ⊆ edgePairs (n + a) := indepEdges_subset_edgePairs S
  have hdisj : Disjoint (indepEdges S) E_in := by
    rw [Finset.disjoint_left]
    intro x hxS hxE
    rcases Finset.mem_map.mp hxE with ⟨y, _, rfl⟩
    induction y using Sym2.ind with
    | _ u v =>
      have hmem : s(embV u, embV v) ∈ indepEdges S := hxS
      rw [mem_indepEdges_iff] at hmem
      exact (e u).2 (hmem.2 (embV u) (Sym2.mem_mk_left _ _))
  let E_rest : Finset (Sym2 (Fin (n + a))) := (edgePairs (n + a) \ indepEdges S) \ E_in
  have hdisj_in_rest : Disjoint E_in E_rest := disjoint_sdiff_self_right
  have hdisj_S_rest : Disjoint (indepEdges S) E_rest := by
    rw [Finset.disjoint_left]; intro x hxS hxR
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxR).1).2 hxS
  have hunion : indepEdges S ∪ (E_in ∪ E_rest) = edgePairs (n + a) := by
    ext x; simp only [E_rest, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hx | hx | ⟨⟨hx, _⟩, _⟩)
      · exact hS_sub hx
      · exact hEin_sub hx
      · exact hx
    · intro hx
      by_cases h1 : x ∈ indepEdges S
      · exact Or.inl h1
      · by_cases h2 : x ∈ E_in
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨⟨hx, h1⟩, h2⟩)
  -- Convert `gnpProb` to `powerset` sum over `edgePairs (n + a)`:
  rw [gnpProb_eq_exp_indicator, gnpExp_eq_powersetExp]
  rw [gnpProb_eq_exp_indicator, gnpExp_eq_powersetExp]
  -- For any `F ⊆ edgePairs (n + a)`, `isIndepSet (graphOfFinset F) S ↔ Disjoint F (indepEdges S)`,
  -- and `(graphOfFinset F).comap embV = graphOfFinset ((F ∩ E_in).preimage embE ...)`:
  have hcomap_eq : ∀ F ∈ (edgePairs (n + a)).powerset,
      (graphOfFinset F).comap (fun v => (e v).1)
        = graphOfFinset ((edgePairs n).filter (fun y => embE y ∈ F)) := by
    intro F _
    ext u v
    simp only [SimpleGraph.comap_adj, graphOfFinset, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
      Finset.mem_filter, mem_edgePairs_iff, Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨hmem, hne⟩
      have huv : u ≠ v := fun h => hne (by rw [h])
      exact ⟨⟨huv, hmem⟩, huv⟩
    · rintro ⟨⟨_, hmem⟩, hne⟩
      exact ⟨hmem, fun h => hne (embV.injective h)⟩
  -- Split `F ⊆ edgePairs (n + a)` with `Disjoint F (indepEdges S)` as `F = (F₁.map embE) ∪ F₂`
  -- with `F₁ ⊆ edgePairs n` and `F₂ ⊆ E_rest`!
  have hsum_filter :
      ∑ F ∈ (edgePairs (n + a)).powerset,
          bernoulliWeight (edgePairs (n + a)) p F
            * (if isIndepSet (graphOfFinset F) S ∧ P ((graphOfFinset F).comap (fun v => (e v).1)) then (1 : ℝ) else 0)
        = ∑ F ∈ (E_in ∪ E_rest).powerset,
            bernoulliWeight (edgePairs (n + a)) p F
              * (if P (graphOfFinset ((edgePairs n).filter (fun y => embE y ∈ F))) then (1 : ℝ) else 0) := by
    have hsub_pow : (E_in ∪ E_rest).powerset ⊆ (edgePairs (n + a)).powerset :=
      Finset.powerset_mono.mpr (by rw [← hunion]; exact Finset.subset_union_right)
    symm
    refine Finset.sum_subset_zero_on_sdiff hsub_pow ?_ ?_
    · intro F hF
      rcases Finset.mem_sdiff.mp hF with ⟨hFpow, hFnot⟩
      have hFsub : F ⊆ edgePairs (n + a) := Finset.mem_powerset.mp hFpow
      have hnot_indep : ¬ isIndepSet (graphOfFinset F) S := by
        intro hind
        apply hFnot
        rw [Finset.mem_powerset]
        intro x hx
        have hxU : x ∈ indepEdges S ∪ (E_in ∪ E_rest) := hunion.symm ▸ hFsub hx
        rcases Finset.mem_union.mp hxU with hxS | hxER
        · rw [isIndepSet_iff_disjoint_edgeFinset, edgeFinset_graphOfFinset hFsub] at hind
          exact (Finset.disjoint_left.mp hind hxS hx).elim
        · exact hxER
      simp [hnot_indep]
    · intro F hF
      have hFsub_ER : F ⊆ E_in ∪ E_rest := Finset.mem_powerset.mp hF
      have hFsub : F ⊆ edgePairs (n + a) := Finset.Subset.trans hFsub_ER (by rw [← hunion]; exact Finset.subset_union_right)
      have hind : isIndepSet (graphOfFinset F) S := by
        rw [isIndepSet_iff_disjoint_edgeFinset, edgeFinset_graphOfFinset hFsub]
        exact Finset.disjoint_of_subset_right hFsub_ER (Finset.disjoint_union_right.mpr ⟨hdisj, hdisj_S_rest⟩)
      rw [hcomap_eq F (Finset.mem_powerset.mpr hFsub)]
      simp [hind]
  unfold powersetExp
  dsimp only
  trans (∑ F ∈ (edgePairs (n + a)).powerset, bernoulliWeight (edgePairs (n + a)) p F *
      if isIndepSet (graphOfFinset F) S ∧ P ((graphOfFinset F).comap (fun v => (e v).1)) then (1 : ℝ) else 0)
  · refine Finset.sum_congr rfl fun F _ => ?_; split_ifs <;> rfl
  rw [hsum_filter]
  -- Biject `(edgePairs n).powerset ×ˢ E_rest.powerset` with `(E_in ∪ E_rest).powerset` via `(F₁, F₂) ↦ F₁.map embE ∪ F₂`!
  let φ : Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin (n + a))) → Finset (Sym2 (Fin (n + a))) :=
    fun q => q.1.map embE ∪ q.2
  have hbij :
      ∑ F ∈ (E_in ∪ E_rest).powerset,
          bernoulliWeight (edgePairs (n + a)) p F
            * (if P (graphOfFinset ((edgePairs n).filter (fun y => embE y ∈ F))) then (1 : ℝ) else 0)
        = ∑ q ∈ (edgePairs n).powerset ×ˢ E_rest.powerset,
            bernoulliWeight (edgePairs (n + a)) p (φ q)
              * (if P (graphOfFinset q.1) then (1 : ℝ) else 0) := by
    symm
    refine Finset.sum_bij (fun q _ => φ q) ?_ ?_ ?_ ?_
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
      rw [Finset.mem_powerset] at h1 h2 ⊢
      exact Finset.union_subset_union (Finset.map_subset_map.mpr h1) h2
    · intro q₁ hq₁ q₂ hq₂ heq
      rcases Finset.mem_product.mp hq₁ with ⟨h11, h12⟩
      rcases Finset.mem_product.mp hq₂ with ⟨h21, h22⟩
      rw [Finset.mem_powerset] at h11 h12 h21 h22
      have hsub1 : q₁.1.map embE ⊆ E_in := Finset.map_subset_map.mpr h11
      have hsub2 : q₂.1.map embE ⊆ E_in := Finset.map_subset_map.mpr h21
      have hfst : q₁.1 = q₂.1 := by
        ext y
        have hmem : embE y ∈ φ q₁ ↔ embE y ∈ φ q₂ := by rw [heq]
        simp only [φ, Finset.mem_union, Finset.mem_map] at hmem
        constructor
        · intro hy
          have h1 : embE y ∈ E_in := hsub1 (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
          rcases hmem.mp (Or.inl ⟨y, hy, rfl⟩) with ⟨y', hy', he⟩ | h2
          · exact (embE.injective he) ▸ hy'
          · exact (Finset.disjoint_left.mp hdisj_in_rest h1 (h22 h2)).elim
        · intro hy
          have h1 : embE y ∈ E_in := hsub2 (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
          rcases hmem.mpr (Or.inl ⟨y, hy, rfl⟩) with ⟨y', hy', he⟩ | h2
          · exact (embE.injective he) ▸ hy'
          · exact (Finset.disjoint_left.mp hdisj_in_rest h1 (h12 h2)).elim
      have hsnd : q₁.2 = q₂.2 := by
        ext x
        have hmem : x ∈ φ q₁ ↔ x ∈ φ q₂ := by rw [heq]
        simp only [φ, Finset.mem_union] at hmem
        constructor
        · intro hx
          rcases hmem.mp (Or.inr hx) with h1 | h2
          · exact (Finset.disjoint_left.mp hdisj_in_rest (hsub2 h1) (h12 hx)).elim
          · exact h2
        · intro hx
          rcases hmem.mpr (Or.inr hx) with h1 | h2
          · exact (Finset.disjoint_left.mp hdisj_in_rest (hsub1 h1) (h22 hx)).elim
          · exact h2
      exact Prod.ext hfst hsnd
    · intro F hF
      have hFsub : F ⊆ E_in ∪ E_rest := Finset.mem_powerset.mp hF
      refine ⟨((edgePairs n).filter (fun y => embE y ∈ F), F ∩ E_rest),
        Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
      ext x
      simp only [φ, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro (⟨y, ⟨_, hyF⟩, rfl⟩ | ⟨hxF, _⟩)
        · exact hyF
        · exact hxF
      · intro hxF
        rcases Finset.mem_union.mp (hFsub hxF) with hxIn | hxR
        · rcases Finset.mem_map.mp hxIn with ⟨y, hy, rfl⟩
          exact Or.inl ⟨y, ⟨hy, hxF⟩, rfl⟩
        · exact Or.inr ⟨hxF, hxR⟩
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
      rw [Finset.mem_powerset] at h1 h2
      congr 2
      have hfilt : (edgePairs n).filter (fun y => embE y ∈ φ q) = q.1 := by
        ext y
        simp only [φ, Finset.mem_filter, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro ⟨hy, ⟨y', hy', he⟩ | hy2⟩
          · exact (embE.injective he) ▸ hy'
          · exact (Finset.disjoint_left.mp hdisj_in_rest (Finset.mem_map.mpr ⟨y, hy, rfl⟩) (h2 hy2)).elim
        · intro hy; exact ⟨h1 hy, Or.inl ⟨y, hy, rfl⟩⟩
      rw [hfilt]
  rw [hbij, Finset.sum_product]
  -- Factor `bernoulliWeight (edgePairs (n + a)) p (φ (F₁, F₂))`!
  have hcard_union : (edgePairs (n + a)).card = (indepEdges S).card + E_in.card + E_rest.card := by
    rw [← hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj, hdisj_S_rest⟩),
        Finset.card_union_of_disjoint hdisj_in_rest]; omega
  have hwt : ∀ F₁ ∈ (edgePairs n).powerset, ∀ F₂ ∈ E_rest.powerset,
      bernoulliWeight (edgePairs (n + a)) p (φ (F₁, F₂))
        = (1 - p) ^ (a.choose 2) * bernoulliWeight (edgePairs n) p F₁ * bernoulliWeight E_rest p F₂ := by
    intro F₁ h1 F₂ h2
    rw [Finset.mem_powerset] at h1 h2
    have hdisjF : Disjoint (F₁.map embE) F₂ :=
      Finset.disjoint_left.mpr fun z hz1 hz2 =>
        Finset.disjoint_left.mp hdisj_in_rest (Finset.map_subset_map.mpr h1 hz1) (h2 hz2)
    have hcardφ : (φ (F₁, F₂)).card = F₁.card + F₂.card := by
      dsimp only [φ]; rw [Finset.card_union_of_disjoint hdisjF, Finset.card_map]
    have hcard_S : (indepEdges S).card = a.choose 2 := by rw [card_indepEdges, hS]
    have hcard_Ein : E_in.card = (edgePairs n).card := Finset.card_map embE
    have hsub1 : F₁.card ≤ (edgePairs n).card := Finset.card_le_card h1
    have hsub2 : F₂.card ≤ E_rest.card := Finset.card_le_card h2
    have hcard_diff : (edgePairs (n + a)).card - (φ (F₁, F₂)).card
        = a.choose 2 + ((edgePairs n).card - F₁.card) + (E_rest.card - F₂.card) := by omega
    unfold bernoulliWeight
    rw [hcard_diff, hcardφ, pow_add, pow_add, pow_add]
    ring
  have hsum_eval :
      ∑ F₁ ∈ (edgePairs n).powerset, ∑ F₂ ∈ E_rest.powerset,
          bernoulliWeight (edgePairs (n + a)) p (φ (F₁, F₂)) * (if P (graphOfFinset F₁) then (1 : ℝ) else 0)
        = (1 - p) ^ (a.choose 2)
          * (∑ F₁ ∈ (edgePairs n).powerset,
              bernoulliWeight (edgePairs n) p F₁ * (if P (graphOfFinset F₁) then (1 : ℝ) else 0))
          * (∑ F₂ ∈ E_rest.powerset, bernoulliWeight E_rest p F₂) := by
    calc ∑ F₁ ∈ (edgePairs n).powerset, ∑ F₂ ∈ E_rest.powerset,
            bernoulliWeight (edgePairs (n + a)) p (φ (F₁, F₂)) * (if P (graphOfFinset F₁) then (1 : ℝ) else 0)
        = ∑ F₁ ∈ (edgePairs n).powerset, ∑ F₂ ∈ E_rest.powerset,
            ((1 - p) ^ (a.choose 2) * (bernoulliWeight (edgePairs n) p F₁ * (if P (graphOfFinset F₁) then (1 : ℝ) else 0)))
              * bernoulliWeight E_rest p F₂ :=
          Finset.sum_congr rfl fun F₁ h1 => Finset.sum_congr rfl fun F₂ h2 => by rw [hwt F₁ h1 F₂ h2]; ring
      _ = (∑ F₁ ∈ (edgePairs n).powerset,
            (1 - p) ^ (a.choose 2) * (bernoulliWeight (edgePairs n) p F₁ * (if P (graphOfFinset F₁) then (1 : ℝ) else 0)))
          * (∑ F₂ ∈ E_rest.powerset, bernoulliWeight E_rest p F₂) := (Finset.sum_mul_sum _ _ _ _).symm
      _ = _ := by rw [← Finset.mul_sum]
  rw [hsum_eval, sum_bernoulliWeight, mul_one]

/-- Variance of any `{0, 1}`-valued indicator in `G(n, p)` is at most `1 / 4`. -/
lemma gnpVar_indicator_le_quarter {n : ℕ} {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (E : SimpleGraph (Fin n) → Prop) :
    gnpVar n p (fun G => if E G then (1 : ℝ) else 0) ≤ 1 / 4 := by
  have hvar : gnpVar n p (fun G => if E G then (1 : ℝ) else 0)
      = gnpProb n p E * (1 - gnpProb n p E) := by
    unfold gnpVar
    rw [gnpCov_eq_exp_mul_sub]
    have hsq : (fun G => (if E G then (1 : ℝ) else 0) * (if E G then (1 : ℝ) else 0))
        = (fun G => if E G then (1 : ℝ) else 0) := by
      funext G; split_ifs <;> ring
    rw [hsq, ← gnpProb_eq_exp_indicator]; ring
  rw [hvar]
  have h1 : 0 ≤ (gnpProb n p E - 1 / 2) ^ 2 := sq_nonneg _
  linarith only [h1, show gnpProb n p E * (1 - gnpProb n p E) = 1 / 4 - (gnpProb n p E - 1 / 2) ^ 2 by ring]

/-- **Exact 1-Step Planting Inequality in `G(n, p)` (`139A §4.2`, Heckel–Riordan):**
For every `n, a, t : ℕ` and `p ∈ [0, 1]` with `μ := E_{G(n+a,p)}[I_a] > 0`:
`P_{G(n,p)}(χ ≤ t) - √(Var_{G(n+a,p)}(I_a)) / (2 * μ) ≤ P_{G(n+a,p)}(χ ≤ t + 1)`. -/
theorem planting_step_gnp {n a t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ : 0 < gnpExp (n + a) p (fun G => (indepSetCount G a : ℝ))) :
    let μ := gnpExp (n + a) p (fun G => (indepSetCount G a : ℝ))
    let v := gnpVar (n + a) p (fun G => (indepSetCount G a : ℝ))
    gnpProb n p (fun G => G.chromaticNumber ≤ (t : ℕ∞)) - Real.sqrt v / (2 * μ)
      ≤ gnpProb (n + a) p (fun G => G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞)) := by
  intro μ v
  let E : SimpleGraph (Fin (n + a)) → Prop := fun G => G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞)
  let indE : SimpleGraph (Fin (n + a)) → ℝ := fun G => if E G then 1 else 0
  let I : SimpleGraph (Fin (n + a)) → ℝ := fun G => (indepSetCount G a : ℝ)
  -- Step 1: Size-biased lower bound `E[I * indE] ≥ μ * P_n(χ ≤ t)`!
  have hsb : μ * gnpProb n p (fun G => G.chromaticNumber ≤ (t : ℕ∞)) ≤ gnpExp (n + a) p (fun G => I G * indE G) := by
    have hswap : gnpExp (n + a) p (fun G => I G * indE G)
        = ∑ S ∈ (Finset.univ : Finset (Fin (n + a))).powersetCard a,
            gnpProb (n + a) p (fun G => isIndepSet G S ∧ E G) := by
      unfold gnpExp
      have hpt : ∀ G : SimpleGraph (Fin (n + a)),
          gnpWeight (n + a) p G * (I G * indE G)
            = ∑ S ∈ (Finset.univ : Finset (Fin (n + a))).powersetCard a,
                gnpWeight (n + a) p G * (if isIndepSet G S ∧ E G then (1 : ℝ) else 0) := fun G => by
        dsimp only [I, indE]
        rw [indepSetCount_eq_sum_indicator, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases h1 : isIndepSet G S <;> by_cases h2 : E G <;> simp [h1, h2]
      simp_rw [hpt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [gnpProb_eq_exp_indicator]; unfold gnpExp
      refine Finset.sum_congr rfl fun G _ => ?_; by_cases h : isIndepSet G S ∧ E G <;> simp [h]
    rw [hswap]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin (n + a))).powersetCard a,
        (1 - p) ^ (a.choose 2) * gnpProb n p (fun G => G.chromaticNumber ≤ (t : ℕ∞))
          ≤ gnpProb (n + a) p (fun G => isIndepSet G S ∧ E G) := fun S hS => by
      have hScard : S.card = a := (Finset.mem_powersetCard.mp hS).2
      have hcompl_card : Fintype.card {v : Fin (n + a) // v ∉ S} = n := by
        have h1 : Fintype.card {v : Fin (n + a) // v ∉ S} = Sᶜ.card := by
          rw [← Fintype.card_coe]; exact Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩,
            fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩, fun _ => rfl, fun _ => rfl⟩
        have h2 := Finset.card_compl S
        rw [Fintype.card_fin, hScard] at h2; omega
      let e : Fin n ≃ {v : Fin (n + a) // v ∉ S} := (Fintype.equivFinOfCardEq hcompl_card).symm
      rw [← gnpProb_indepSet_and_comap p S hScard e (fun H => H.chromaticNumber ≤ (t : ℕ∞))]
      exact gnpProb_mono hp0 hp1 fun G ⟨h1, h2⟩ => ⟨h1, chromaticNumber_le_succ_of_indepSet G S e h1 h2⟩
    calc μ * gnpProb n p (fun G => G.chromaticNumber ≤ (t : ℕ∞))
        = (((n + a).choose a : ℕ) : ℝ) * (1 - p) ^ (a.choose 2) * gnpProb n p (fun G => G.chromaticNumber ≤ (t : ℕ∞)) := by
            dsimp only [μ]; rw [gnpExp_indepSetCount]
      _ = ∑ _S ∈ (Finset.univ : Finset (Fin (n + a))).powersetCard a,
            (1 - p) ^ (a.choose 2) * gnpProb n p (fun G => G.chromaticNumber ≤ (t : ℕ∞)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]
      _ ≤ _ := Finset.sum_le_sum hterm
  -- Step 2: Cauchy–Schwarz `E[I * indE] - μ * P(E) = Cov(I, indE) ≤ √v / 2`!
  have hcs : gnpExp (n + a) p (fun G => I G * indE G) - μ * gnpProb (n + a) p E ≤ Real.sqrt v / 2 := by
    have hcov_eq : gnpCov (n + a) p I indE = gnpExp (n + a) p (fun G => I G * indE G) - μ * gnpProb (n + a) p E := by
      rw [gnpCov_eq_exp_mul_sub]
      have hindE : gnpExp (n + a) p indE = gnpProb (n + a) p E := by
        rw [gnpProb_eq_exp_indicator]; unfold gnpExp
        refine Finset.sum_congr rfl fun G _ => ?_; dsimp only [indE]; by_cases h : E G <;> simp [h]
      rw [hindE]
    rw [← hcov_eq]
    have hcs2 := gnpCov_sq_le_var_mul_var hp0 hp1 I indE
    have hv_nn : 0 ≤ v := gnpVar_nonneg hp0 hp1 I
    have hvE := gnpVar_indicator_le_quarter hp0 hp1 E
    have hsq : (gnpCov (n + a) p I indE) ^ 2 ≤ (Real.sqrt v / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hv_nn]
      refine le_trans hcs2 ?_
      have hvE' : gnpVar (n + a) p indE ≤ 1 / 4 := by
        have hfeq : indE = (fun G => @ite ℝ (E G) (Classical.propDecidable (E G)) 1 0) :=
          funext fun G => by dsimp only [indE]; by_cases h : E G <;> simp [h]
        rw [hfeq]; exact hvE
      have hm := mul_le_mul_of_nonneg_left hvE' hv_nn
      change gnpVar (n + a) p I * gnpVar (n + a) p indE ≤ gnpVar (n + a) p I / (2 : ℝ) ^ 2
      have h4 : gnpVar (n + a) p I / (2 : ℝ) ^ 2 = gnpVar (n + a) p I * (1 / 4) := by ring
      rw [h4]; exact hm
    have hnn : 0 ≤ Real.sqrt v / 2 := by positivity
    nlinarith only [hsq, hnn]
  -- Combine Steps 1 and 2 and divide by `μ > 0`:
  have hcomb : μ * gnpProb n p (fun G => G.chromaticNumber ≤ (t : ℕ∞)) - Real.sqrt v / 2
      ≤ μ * gnpProb (n + a) p E := by linarith only [hsb, hcs]
  have hdiv := div_le_div_of_nonneg_right hcomb hμ.le
  rw [sub_div, mul_div_cancel_left₀ _ hμ.ne', mul_div_cancel_left₀ _ hμ.ne', div_div] at hdiv
  dsimp only [E] at hdiv
  exact hdiv

/-- Exact overlap upper bound on `gnpVar n p (indepSetCount · a)`:
overlaps `ℓ = 0, 1` contribute `0` to the covariance, leaving only `ℓ ∈ Finset.Icc 2 a`. -/
theorem gnpVar_indepSetCount_le_overlap_sum {n a : ℕ} {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (_ha : 2 ≤ a) :
    gnpVar n p (fun G => (indepSetCount G a : ℝ))
      ≤ ∑ ℓ ∈ Finset.Icc 2 a,
          (n.choose a : ℝ) * (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
            * (1 - p) ^ (2 * a.choose 2 - ℓ.choose 2) := by
  let P_a := (Finset.univ : Finset (Fin n)).powersetCard a
  -- Expand `Var(I_a) = ∑_{S, T ∈ P_a} (P(S, T indep) - P(S indep) P(T indep))`!
  have hvar_eq : gnpVar n p (fun G => (indepSetCount G a : ℝ))
      = ∑ S ∈ P_a, ∑ T ∈ P_a,
          (gnpProb n p (fun G => isIndepSet G S ∧ isIndepSet G T)
            - gnpProb n p (fun G => isIndepSet G S) * gnpProb n p (fun G => isIndepSet G T)) := by
    unfold gnpVar
    rw [gnpCov_eq_exp_mul_sub]
    have hE2 : gnpExp n p (fun G => (indepSetCount G a : ℝ) * (indepSetCount G a : ℝ))
        = ∑ S ∈ P_a, ∑ T ∈ P_a, gnpProb n p (fun G => isIndepSet G S ∧ isIndepSet G T) := by
      unfold gnpExp
      have hpt : ∀ G : SimpleGraph (Fin n),
          gnpWeight n p G * ((indepSetCount G a : ℝ) * (indepSetCount G a : ℝ))
            = ∑ S ∈ P_a, ∑ T ∈ P_a, gnpWeight n p G * (if isIndepSet G S ∧ isIndepSet G T then (1 : ℝ) else 0) := fun G => by
        rw [indepSetCount_eq_sum_indicator, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases h1 : isIndepSet G S <;> by_cases h2 : isIndepSet G T <;> simp [h1, h2]
      simp_rw [hpt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [gnpProb_eq_exp_indicator]; unfold gnpExp
      refine Finset.sum_congr rfl fun G _ => ?_; by_cases h : isIndepSet G S ∧ isIndepSet G T <;> simp [h]
    have hE1 : gnpExp n p (fun G => (indepSetCount G a : ℝ))
        = ∑ S ∈ P_a, gnpProb n p (fun G => isIndepSet G S) := by
      unfold gnpExp
      simp_rw [indepSetCount_eq_sum_indicator, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [gnpProb_eq_exp_indicator]; unfold gnpExp
      refine Finset.sum_congr rfl fun G _ => ?_; by_cases h : isIndepSet G S <;> simp [h]
    rw [hE2, hE1, Finset.sum_mul_sum]
    simp_rw [Finset.sum_sub_distrib]
  rw [hvar_eq]
  -- Evaluate `gnpProb (isIndepSet G S ∧ isIndepSet G T) = (1 - p) ^ (2 * C(a, 2) - C(|S ∩ T|, 2))`!
  have hpair_prob : ∀ S ∈ P_a, ∀ T ∈ P_a,
      gnpProb n p (fun G => isIndepSet G S ∧ isIndepSet G T)
        = (1 - p) ^ (2 * a.choose 2 - (S ∩ T).card.choose 2) := by
    intro S hS T hT
    have hSc : S.card = a := (Finset.mem_powersetCard.mp hS).2
    have hTc : T.card = a := (Finset.mem_powersetCard.mp hT).2
    have hsub : indepEdges S ∪ indepEdges T ⊆ edgePairs n :=
      Finset.union_subset (indepEdges_subset_edgePairs S) (indepEdges_subset_edgePairs T)
    have hprob := gnpProb_sub_edges (n := n) p ∅ (indepEdges S ∪ indepEdges T)
      (Finset.empty_subset _) hsub (Finset.disjoint_empty_left _)
    have hiff : ∀ G : SimpleGraph (Fin n),
        (isIndepSet G S ∧ isIndepSet G T) ↔ (∅ ⊆ G.edgeFinset ∧ Disjoint (indepEdges S ∪ indepEdges T) G.edgeFinset) := fun G => by
      rw [isIndepSet_iff_disjoint_edgeFinset, isIndepSet_iff_disjoint_edgeFinset, Finset.disjoint_union_left]
      simp
    have hrew : gnpProb n p (fun G => isIndepSet G S ∧ isIndepSet G T)
        = gnpProb n p (fun G => ∅ ⊆ G.edgeFinset ∧ Disjoint (indepEdges S ∪ indepEdges T) G.edgeFinset) := by
      unfold gnpProb; refine Finset.sum_congr ?_ fun _ _ => rfl; ext G; simp [hiff G]
    rw [hrew, hprob, Finset.card_empty, pow_zero, one_mul]
    congr 1
    have hinter : indepEdges S ∩ indepEdges T = indepEdges (S ∩ T) := by
      ext e; simp only [Finset.mem_inter, mem_indepEdges_iff]
      exact ⟨fun ⟨⟨hd, h1⟩, ⟨_, h2⟩⟩ => ⟨hd, fun w hw => ⟨h1 w hw, h2 w hw⟩⟩,
        fun ⟨hd, h12⟩ => ⟨⟨hd, fun w hw => (h12 w hw).1⟩, ⟨hd, fun w hw => (h12 w hw).2⟩⟩⟩
    have hcu := Finset.card_union_add_card_inter (indepEdges S) (indepEdges T)
    rw [hinter, card_indepEdges, card_indepEdges, card_indepEdges, hSc, hTc] at hcu
    omega
  -- Bound each term by `0` when `(S ∩ T).card ≤ 1` and by `(1 - p) ^ (2 * C(a, 2) - C(|S ∩ T|, 2))` when `≥ 2`!
  have hterm_le : ∀ S ∈ P_a, ∀ T ∈ P_a,
      gnpProb n p (fun G => isIndepSet G S ∧ isIndepSet G T)
        - gnpProb n p (fun G => isIndepSet G S) * gnpProb n p (fun G => isIndepSet G T)
      ≤ if 2 ≤ (S ∩ T).card then (1 - p) ^ (2 * a.choose 2 - (S ∩ T).card.choose 2) else 0 := by
    intro S hS T hT
    have hSc : S.card = a := (Finset.mem_powersetCard.mp hS).2
    have hTc : T.card = a := (Finset.mem_powersetCard.mp hT).2
    rw [hpair_prob S hS T hT, gnpProb_isIndepSet, gnpProb_isIndepSet, hSc, hTc, ← pow_add, ← two_mul]
    split_ifs with h2
    · have : 0 ≤ (1 - p) ^ (2 * a.choose 2) := pow_nonneg (by linarith) _
      linarith
    · have hch0 : (S ∩ T).card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch0, Nat.sub_zero, sub_self]
  refine le_trans (Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun T hT => hterm_le S hS T hT) ?_
  -- Count pairs `(S, T) ∈ P_a × P_a` with `(S ∩ T).card = ℓ`!
  have hinner : ∀ S ∈ P_a,
      ∑ T ∈ P_a, (if 2 ≤ (S ∩ T).card then (1 - p) ^ (2 * a.choose 2 - (S ∩ T).card.choose 2) else 0)
        = ∑ ℓ ∈ Finset.Icc 2 a, (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
            * (1 - p) ^ (2 * a.choose 2 - ℓ.choose 2) := by
    intro S hS
    have hSc : S.card = a := (Finset.mem_powersetCard.mp hS).2
    rw [← Finset.sum_filter]
    have hmaps : ∀ T ∈ P_a.filter (fun T => 2 ≤ (S ∩ T).card), (S ∩ T).card ∈ Finset.Icc 2 a := fun T hT => by
      refine Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hT).2, ?_⟩
      exact le_trans (Finset.card_le_card Finset.inter_subset_left) hSc.le
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓa : ℓ ≤ a := (Finset.mem_Icc.mp hℓ).2
    have hconst : ∑ T ∈ (P_a.filter (fun T => 2 ≤ (S ∩ T).card)).filter (fun T => (S ∩ T).card = ℓ),
          (1 - p) ^ (2 * a.choose 2 - (S ∩ T).card.choose 2)
        = (((P_a.filter (fun T => 2 ≤ (S ∩ T).card)).filter (fun T => (S ∩ T).card = ℓ)).card : ℝ)
            * (1 - p) ^ (2 * a.choose 2 - ℓ.choose 2) := by
      rw [Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2], Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    congr 1
    -- Biject `{T ∈ P_a | (S ∩ T).card = ℓ}` with `S.powersetCard ℓ ×ˢ Sᶜ.powersetCard (a - ℓ)`!
    have hcard_fib :
        ((P_a.filter (fun T => 2 ≤ (S ∩ T).card)).filter (fun T => (S ∩ T).card = ℓ)).card
          = a.choose ℓ * (n - a).choose (a - ℓ) := by
      have hcard_prod : (S.powersetCard ℓ ×ˢ Sᶜ.powersetCard (a - ℓ)).card = a.choose ℓ * (n - a).choose (a - ℓ) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hSc, Finset.card_compl, Fintype.card_fin, hSc]
      rw [← hcard_prod]
      refine Finset.card_bij (fun T _ => (S ∩ T, T \ S)) ?_ ?_ ?_
      · intro T hT
        have hT1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
        have hTc : T.card = a := (Finset.mem_powersetCard.mp hT1).2
        have hST : (S ∩ T).card = ℓ := (Finset.mem_filter.mp hT).2
        refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hST⟩,
          Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ?_⟩⟩
        have h1 := Finset.card_sdiff_add_card_inter T S
        rw [Finset.inter_comm, hST, hTc] at h1
        have hℓa' : ℓ ≤ a := (Finset.mem_Icc.mp hℓ).2
        have h2 : (T \ S).card = a - ℓ := by omega
        exact h2
      · intro T₁ _ T₂ _ heq
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        have hrec : ∀ T : Finset (Fin n), (S ∩ T) ∪ (T \ S) = T := fun T => by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        rw [← hrec T₁, ← hrec T₂, h1, h2]
      · intro q hq
        rcases Finset.mem_product.mp hq with ⟨hA, hB⟩
        obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.mp hA
        obtain ⟨hBSc, hBc⟩ := Finset.mem_powersetCard.mp hB
        have hdisjAB : Disjoint q.1 q.2 := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_compl.mp (hBSc hx2)) (hAS hx1)
        refine ⟨q.1 ∪ q.2, ?_, ?_⟩
        · have hST : S ∩ (q.1 ∪ q.2) = q.1 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨hxS, h⟩ => h.elim id (fun hx2 => ((Finset.mem_compl.mp (hBSc hx2)) hxS).elim),
              fun hx1 => ⟨hAS hx1, Or.inl hx1⟩⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisjAB, hAc, hBc]; omega
          · rw [hST, hAc]; exact (Finset.mem_Icc.mp hℓ).1
          · rw [hST, hAc]
        · refine Prod.ext ?_ ?_
          · ext x; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨hxS, h⟩ => h.elim id (fun hx2 => ((Finset.mem_compl.mp (hBSc hx2)) hxS).elim),
              fun hx1 => ⟨hAS hx1, Or.inl hx1⟩⟩
          · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨h, hnot⟩ => h.elim (fun hx1 => (hnot (hAS hx1)).elim) id,
              fun hx2 => ⟨Or.inr hx2, Finset.mem_compl.mp (hBSc hx2)⟩⟩
    exact_mod_cast hcard_fib
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun ℓ _ => by ring)

/-- **Elementary 2-Regime Convex-Quadratic Variance Bound (`Var(I_a) ≤ 2 * μ_a`):**
Whenever `n ≥ 10000`, `a ≥ 12`, `a ≤ n^{1/100}`, `10^4 ≤ n^{1/100}`, `p ∈ (0, 1/2]`, `q := -Real.log (1 - p)`,
`1 ≤ μ_a ≤ n^{16/10}`, and `(18 / 10) * Real.log n ≤ q * a`, we have `Var_{G(n, p)}(I_a) ≤ 2 * μ_a`. -/
theorem gnpVar_indepSetCount_le {n a : ℕ} {p : ℝ}
    (hn : 10000 ≤ n) (ha12 : 12 ≤ a) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (ha_rpow : (a : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ))
    (hn_rpow : (10 : ℝ) ^ 4 ≤ (n : ℝ) ^ (1 / 100 : ℝ))
    (hqa_lo : (18 / 10 : ℝ) * Real.log (n : ℝ) ≤ (-Real.log (1 - p)) * (a : ℝ))
    (hμ_lo : 1 ≤ gnpExp n p (fun G => (indepSetCount G a : ℝ)))
    (hμ_hi : gnpExp n p (fun G => (indepSetCount G a : ℝ)) ≤ (n : ℝ) ^ (16 / 10 : ℝ)) :
    gnpVar n p (fun G => (indepSetCount G a : ℝ))
      ≤ 2 * gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
  set μ := gnpExp n p (fun G => (indepSetCount G a : ℝ))
  set q : ℝ := -Real.log (1 - p)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have h1p_pos : 0 < 1 - p := by linarith
  have hq_pos : 0 < q := by dsimp only [q]; linarith [Real.log_neg h1p_pos (by linarith)]
  have hq_le1 : q ≤ 1 := by
    dsimp only [q]
    have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (1 - p) := Real.log_le_log (by norm_num) (by linarith)
    rw [one_div, Real.log_inv] at h1; linarith [Real.log_two_lt_d9]
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogn_ge : 8 ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 8 ≤ (n : ℝ) := by
      have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 8
      rw [← Real.exp_natCast_mul] at h2; norm_num at h2
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have := Real.log_le_log (Real.exp_pos 8) h1; rwa [Real.log_exp] at this
  have ha_le_n2 : 2 * a ≤ n := by
    have ha_le_n : (a : ℝ) ≤ (n : ℝ) / 10 := by
      have h99 : (10 : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) := le_trans (by norm_num) (le_trans hn_rpow (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      have hsp : (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [ha_rpow, h99, hsp, Real.rpow_pos_of_pos hn_pos (1 / 100 : ℝ)]
    exact_mod_cast (by linarith only [ha_le_n, hn_pos] : (2 * a : ℝ) ≤ (n : ℝ))
  have hμ_eq : μ = (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) := gnpExp_indepSetCount n a p
  have h1p_exp : ∀ m : ℕ, (1 - p) ^ m = Real.exp (-q * (m : ℝ)) := fun m => by
    dsimp only [q]; rw [neg_neg, ← Real.exp_log h1p_pos, ← Real.exp_natCast_mul]; congr 1; rw [Real.log_exp]; ring
  refine le_trans (gnpVar_indepSetCount_le_overlap_sum hp0.le (by linarith) (by omega)) ?_
  -- Peel off `ℓ = a` (equals exactly `μ`!) and show each `ℓ ∈ [2, a - 1]` is `≤ μ / a`!
  have ha_mem : a ∈ Finset.Icc 2 a := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ ha_mem]
  have hterm_a : (n.choose a : ℝ) * (a.choose a : ℝ) * ((n - a).choose (a - a) : ℝ)
      * (1 - p) ^ (2 * a.choose 2 - a.choose 2) = μ := by
    rw [Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, show 2 * a.choose 2 - a.choose 2 = a.choose 2 by omega, hμ_eq]
    simp
  rw [hterm_a]
  have hrest_le : ∑ ℓ ∈ (Finset.Icc 2 a).erase a,
      (n.choose a : ℝ) * (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
        * (1 - p) ^ (2 * a.choose 2 - ℓ.choose 2) ≤ μ := by
    have hpt : ∀ ℓ ∈ (Finset.Icc 2 a).erase a,
        (n.choose a : ℝ) * (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
          * (1 - p) ^ (2 * a.choose 2 - ℓ.choose 2) ≤ μ / (a : ℝ) := by
      intro ℓ hℓ
      have hℓ_ne : ℓ ≠ a := (Finset.mem_erase.mp hℓ).1
      have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp (Finset.mem_erase.mp hℓ).2).1
      have hℓa : ℓ ≤ a - 1 := by have := (Finset.mem_Icc.mp (Finset.mem_erase.mp hℓ).2).2; omega
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
      have hch_le : ℓ.choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 (by omega)
      -- Rewrite LHS as `μ * ((a.choose ℓ) * ((n - a).choose (a - ℓ)) * (1 - p)^(a.choose 2 - ℓ.choose 2))`:
      have hlhs : (n.choose a : ℝ) * (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
            * (1 - p) ^ (2 * a.choose 2 - ℓ.choose 2)
          = μ * ((a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ) * (1 - p) ^ (a.choose 2 - ℓ.choose 2)) := by
        rw [hμ_eq, show 2 * a.choose 2 - ℓ.choose 2 = a.choose 2 + (a.choose 2 - ℓ.choose 2) by omega, pow_add]; ring
      rw [hlhs, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hμ_lo])
      -- Split on `2 * ℓ ≤ a` vs `a < 2 * ℓ`!
      by_cases hhalf : 2 * ℓ ≤ a
      · -- Case 1: `2 ≤ ℓ ≤ a / 2`! Compare `((n - a).choose (a - ℓ)) / (n.choose a) ≤ (a / (n - a))^ℓ`!
        have hratio_ch : ((n - a).choose (a - ℓ) : ℝ) ≤ (n.choose a : ℝ) * ((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ ℓ := by
          -- Induction on `ℓ`: `C(n - a, a - ℓ) / C(n, a) ≤ C(n, a - ℓ) / C(n, a) = ∏_{j=0}^{ℓ-1} (a - j) / (n - a + 1 + j) ≤ (a / (n - a))^ℓ`!
          have h1 : (n - a).choose (a - ℓ) ≤ n.choose (a - ℓ) := Nat.choose_le_choose (a - ℓ) (Nat.sub_le n a)
          have h2 : ∀ d : ℕ, d ≤ a → (n.choose (a - d) : ℝ) * ((n - a : ℕ) : ℝ) ^ d ≤ (n.choose a : ℝ) * (a : ℝ) ^ d := by
            intro d hd; induction d with
            | zero => simp
            | succ d ih =>
              have hstep : (n.choose (a - (d + 1)) : ℝ) * ((n - (a - (d + 1)) : ℕ) : ℝ)
                  = (n.choose (a - d) : ℝ) * ((a - d : ℕ) : ℝ) := by
                have hnat : n.choose (a - (d + 1)) * (n - (a - (d + 1))) = n.choose (a - d) * (a - d) := by
                  have hsub : a - d = (a - (d + 1)) + 1 := by omega
                  rw [hsub]
                  have := Nat.choose_succ_right_eq n (a - (d + 1))
                  linarith
                exact_mod_cast hnat
              have hle1 : ((n - a : ℕ) : ℝ) ≤ ((n - (a - (d + 1)) : ℕ) : ℝ) := by exact_mod_cast (show n - a ≤ n - (a - (d + 1)) by omega)
              have hle2 : ((a - d : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Nat.sub_le a d)
              have hmul1 : (n.choose (a - (d + 1)) : ℝ) * ((n - a : ℕ) : ℝ) ≤ (n.choose (a - d) : ℝ) * (a : ℝ) := by
                calc _ ≤ (n.choose (a - (d + 1)) : ℝ) * ((n - (a - (d + 1)) : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
                  _ = (n.choose (a - d) : ℝ) * ((a - d : ℕ) : ℝ) := hstep
                  _ ≤ (n.choose (a - d) : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_left hle2 (Nat.cast_nonneg _)
              have hmul2 := mul_le_mul_of_nonneg_right hmul1 (pow_nonneg (Nat.cast_nonneg (n - a)) d)
              have hih := mul_le_mul_of_nonneg_right (ih (by omega)) ha_pos.le
              rw [pow_succ, pow_succ]
              linarith only [hmul2, hih,
                show (n.choose (a - (d + 1)) : ℝ) * (((n - a : ℕ) : ℝ) ^ d * ((n - a : ℕ) : ℝ))
                    = (n.choose (a - (d + 1)) : ℝ) * ((n - a : ℕ) : ℝ) * ((n - a : ℕ) : ℝ) ^ d by ring,
                show (n.choose (a - d) : ℝ) * (a : ℝ) * ((n - a : ℕ) : ℝ) ^ d
                    = (n.choose (a - d) : ℝ) * ((n - a : ℕ) : ℝ) ^ d * (a : ℝ) by ring,
                show (n.choose a : ℝ) * ((a : ℝ) ^ d * (a : ℝ)) = (n.choose a : ℝ) * (a : ℝ) ^ d * (a : ℝ) by ring]
          have hna_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hna_pos ℓ)]
          exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)) (h2 ℓ (by omega))
        have hch_a_le : (a.choose ℓ : ℝ) ≤ (a : ℝ) ^ ℓ :=
          le_trans (choose_le_pow_div_factorial a ℓ) (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos ℓ))
        have hna_ge : (n : ℝ) / 2 ≤ ((n - a : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : a ≤ n)]
          have ha2 : 2 * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha_le_n2
          linarith only [ha2]
        have hpow_fac : (a : ℝ) ^ ℓ * ((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ ℓ ≤ (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ := by
          rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ ℓ
          rw [mul_div_assoc', div_le_div_iff₀ (by linarith only [hna_ge, hn_pos]) hn_pos]; nlinarith only [hna_ge, sq_nonneg (a : ℝ)]
        have h1p_rew : (1 - p) ^ (a.choose 2 - ℓ.choose 2) = (1 - p) ^ (a.choose 2) * Real.exp (q * (ℓ.choose 2 : ℝ)) := by
          rw [h1p_exp, h1p_exp, ← Real.exp_add, Nat.cast_sub hch_le]; congr 1; ring
        have hbound1 : (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ) * (1 - p) ^ (a.choose 2 - ℓ.choose 2)
            ≤ μ * (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ * Real.exp (q * (ℓ.choose 2 : ℝ)) := by
          rw [h1p_rew]
          have h1 := mul_le_mul hch_a_le hratio_ch (Nat.cast_nonneg _) (by positivity)
          have h2 : (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
              ≤ (n.choose a : ℝ) * (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ := by
            refine le_trans h1 ?_
            have h3 := mul_le_mul_of_nonneg_left hpow_fac (Nat.cast_nonneg (n.choose a))
            linarith only [h3, show (a : ℝ) ^ ℓ * ((n.choose a : ℝ) * ((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ ℓ)
                = (n.choose a : ℝ) * ((a : ℝ) ^ ℓ * ((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ ℓ) by ring]
          have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg h1p_pos.le (a.choose 2)) (Real.exp_pos (q * (ℓ.choose 2 : ℝ))).le)
          rw [hμ_eq]; linarith only [h3,
            show (n.choose a : ℝ) * (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ * ((1 - p) ^ (a.choose 2) * Real.exp (q * (ℓ.choose 2 : ℝ)))
                = (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) * (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ * Real.exp (q * (ℓ.choose 2 : ℝ)) by ring]
        refine le_trans hbound1 ?_
        -- Take logs and use convex quadratic in `ℓ ∈ [2, a / 2]`!
        have hqa_hi : q * (a : ℝ) ≤ (22 / 10 : ℝ) * Real.log (n : ℝ) := by
          -- From `μ ≥ 1` and `μ ≤ (n^a / a!) * exp (-q * a * (a - 1) / 2)`:
          have hμ_ub : μ ≤ (n : ℝ) ^ a * Real.exp (-q * (a.choose 2 : ℝ)) := by
            rw [hμ_eq, h1p_exp]
            exact mul_le_mul_of_nonneg_right (le_trans (choose_le_pow_div_factorial n a) (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos a))) (Real.exp_pos _).le
          have hlog := Real.log_le_log zero_lt_one (le_trans hμ_lo hμ_ub)
          rw [Real.log_one, Real.log_mul (pow_pos hn_pos a).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp, choose_two_cast] at hlog
          have ha11 : (11 / 12 : ℝ) * (a : ℝ) ≤ (a : ℝ) - 1 := by
            have ha12R : (12 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha12
            linarith only [ha12R]
          have hqa2 : q * (a : ℝ) * ((11 / 12 : ℝ) * (a : ℝ)) / 2 ≤ (a : ℝ) * Real.log (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left ha11 (mul_nonneg hq_pos.le ha_pos.le)
            linarith only [hlog, this, show q * ((a : ℝ) * ((a : ℝ) - 1) / 2) = q * (a : ℝ) * ((a : ℝ) - 1) / 2 by ring]
          have hqa24 : q * (a : ℝ) * (11 / 24 : ℝ) ≤ Real.log (n : ℝ) := by nlinarith only [hqa2, ha_pos]
          linarith only [hqa24, hlogn_pos]
        have hbase_le : 2 * (a : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (-(95 / 100 : ℝ)) := by
          rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one hn_pos.ne', show -(95 / 100 : ℝ) + 1 = 5 / 100 by norm_num]
          have ha2 : (a : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 100 : ℝ) := by
            have h1 := pow_le_pow_left₀ ha_pos.le ha_rpow 2
            have h2 : ((n : ℝ) ^ (1 / 100 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (2 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            linarith only [h1, h2]
          have h2le : (2 : ℝ) ≤ (n : ℝ) ^ (3 / 100 : ℝ) := le_trans (by norm_num) (le_trans hn_rpow (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          have hsp : (n : ℝ) ^ (3 / 100 : ℝ) * (n : ℝ) ^ (2 / 100 : ℝ) = (n : ℝ) ^ (5 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith only [ha2, h2le, hsp, Real.rpow_pos_of_pos hn_pos (2 / 100 : ℝ)]
        -- Convex quadratic `Q(x) := x * (-0.95 * log n + q * (x - 1) / 2)` on `[2, a / 2]`!
        have hQ_ub : (16 / 10 : ℝ) * Real.log (n : ℝ) + (ℓ : ℝ) * (-(95 / 100 : ℝ) * Real.log (n : ℝ) + q * ((ℓ : ℝ) - 1) / 2)
            ≤ -(1 / 10 : ℝ) * Real.log (n : ℝ) := by
          set A := (95 / 100 : ℝ) * Real.log (n : ℝ)
          have hℓ_lo : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
          have hℓ_hi : (ℓ : ℝ) ≤ (a : ℝ) / 2 := by
            have hR : 2 * (ℓ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hhalf
            linarith only [hR]
          have hQ2 : (2 : ℝ) * (-A + q * ((2 : ℝ) - 1) / 2) ≤ -(175 / 100 : ℝ) * Real.log (n : ℝ) := by
            dsimp only [A]; linarith only [hq_le1, hlogn_ge]
          have hQa2 : ((a : ℝ) / 2) * (-A + q * ((a : ℝ) / 2 - 1) / 2) ≤ -(175 / 100 : ℝ) * Real.log (n : ℝ) := by
            have hbr : -A + q * ((a : ℝ) / 2 - 1) / 2 ≤ -(4 / 10 : ℝ) * Real.log (n : ℝ) := by
              dsimp only [A]; nlinarith only [hqa_hi, hq_pos]
            have ha12R : (12 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha12
            have hm := mul_le_mul_of_nonneg_left hbr (show 0 ≤ (a : ℝ) / 2 by positivity)
            nlinarith only [hm, ha12R, hlogn_pos]
          -- Convex quadratic `f(x) = (q/2) x^2 - (A + q/2) x` on `[2, a/2]` satisfies `f(x) ≤ max (f 2) (f (a/2))`!
          have hconv : (ℓ : ℝ) * (-A + q * ((ℓ : ℝ) - 1) / 2) ≤ -(175 / 100 : ℝ) * Real.log (n : ℝ) := by
            set x := (ℓ : ℝ)
            set u := (a : ℝ) / 2
            have hprod : 0 ≤ (q / 2) * (u - x) * (x - 2) := mul_nonneg (mul_nonneg (by positivity) (by linarith only [hℓ_hi])) (by linarith only [hℓ_lo])
            have h2u : (0 : ℝ) < u - 2 := by
              have ha12R : (12 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha12
              dsimp only [u]; linarith only [ha12R]
            -- Exact identity: `(u - 2) * f(x) = (u - x) * f(2) + (x - 2) * f(u) - (u - 2) * (q / 2) * (u - x) * (x - 2)`!
            have hid : (u - 2) * (x * (-A + q * (x - 1) / 2))
                = (u - x) * (2 * (-A + q * (2 - 1) / 2)) + (x - 2) * (u * (-A + q * (u - 1) / 2))
                  - (u - 2) * ((q / 2) * (u - x) * (x - 2)) := by ring
            have h1 := mul_le_mul_of_nonneg_left hQ2 (show 0 ≤ u - x by linarith only [hℓ_hi])
            have h2 := mul_le_mul_of_nonneg_left hQa2 (show 0 ≤ x - 2 by linarith only [hℓ_lo])
            have h3 : (u - 2) * (x * (-A + q * (x - 1) / 2)) ≤ (u - 2) * (-(175 / 100 : ℝ) * Real.log (n : ℝ)) := by
              nlinarith only [hid, h1, h2, hprod, h2u]
            nlinarith only [h3, h2u]
          dsimp only [A] at hconv
          linarith only [hconv, hlogn_pos]
        -- Exponentiate `hQ_ub` to get `≤ n^{-1/10} ≤ a⁻¹`!
        have hexp_all : μ * (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ * Real.exp (q * (ℓ.choose 2 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
          have hpow_le : (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ ≤ Real.exp ((ℓ : ℝ) * (-(95 / 100 : ℝ) * Real.log (n : ℝ))) := by
            calc _ ≤ ((n : ℝ) ^ (-(95 / 100 : ℝ))) ^ ℓ := pow_le_pow_left₀ (by positivity) hbase_le ℓ
              _ = Real.exp ((ℓ : ℝ) * (-(95 / 100 : ℝ) * Real.log (n : ℝ))) := by
                  rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_natCast_mul]; congr 1; ring
          have hμ_exp : μ ≤ Real.exp ((16 / 10 : ℝ) * Real.log (n : ℝ)) := by
            rw [Real.rpow_def_of_pos hn_pos, mul_comm] at hμ_hi; exact hμ_hi
          have hmul1 := mul_le_mul_of_nonneg_right
            (mul_le_mul hμ_exp hpow_le (by positivity) (Real.exp_pos _).le)
            (Real.exp_pos (q * (ℓ.choose 2 : ℝ))).le
          rw [← Real.exp_add, ← Real.exp_add] at hmul1
          refine le_trans hmul1 ?_
          rw [choose_two_cast, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-(1 / 10 : ℝ))]
          refine Real.exp_le_exp.mpr ?_
          linarith only [hQ_ub, show (16 / 10 : ℝ) * Real.log (n : ℝ) + (ℓ : ℝ) * (-(95 / 100 : ℝ) * Real.log (n : ℝ)) + q * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2)
              = (16 / 10 : ℝ) * Real.log (n : ℝ) + (ℓ : ℝ) * (-(95 / 100 : ℝ) * Real.log (n : ℝ) + q * ((ℓ : ℝ) - 1) / 2) by ring]
        refine le_trans hexp_all ?_
        rw [Real.rpow_neg hn_pos.le]
        exact inv_anti₀ ha_pos (le_trans ha_rpow (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      · -- Case 2: `a / 2 < ℓ ≤ a - 1`! Set `d := a - ℓ ∈ [1, a / 2]` and use convex quadratic in `d`!
        push Not at hhalf
        set d : ℕ := a - ℓ
        have hd1 : 1 ≤ d := by omega
        have hd_hi : 2 * d ≤ a := by omega
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        have hch_a_le : (a.choose ℓ : ℝ) ≤ (a : ℝ) ^ d := by
          rw [← Nat.choose_symm (by omega : ℓ ≤ a)]
          exact le_trans (choose_le_pow_div_factorial a d) (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos d))
        have hch_na_le : ((n - a).choose (a - ℓ) : ℝ) ≤ (n : ℝ) ^ d :=
          le_trans (by exact_mod_cast Nat.choose_le_choose d (Nat.sub_le n a))
            (le_trans (choose_le_pow_div_factorial n d) (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos d)))
        have han_le : (a : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (101 / 100 : ℝ) := by
          have hsp : (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) = (n : ℝ) ^ (101 / 100 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith only [ha_rpow, hsp, hn_pos]
        have hch_diff : ((a.choose 2 - ℓ.choose 2 : ℕ) : ℝ) = (d : ℝ) * (2 * (a : ℝ) - (d : ℝ) - 1) / 2 := by
          rw [Nat.cast_sub hch_le, choose_two_cast, choose_two_cast]
          have hℓ_eq : (ℓ : ℝ) = (a : ℝ) - (d : ℝ) := by dsimp only [d]; rw [Nat.cast_sub (by omega : ℓ ≤ a)]; ring
          rw [hℓ_eq]; ring
        -- Convex quadratic `R(x) := x * (1.01 * log n - (q / 2) * (2 a - x - 1))` on `[1, a / 2]`!
        have hR_ub : (d : ℝ) * ((101 / 100 : ℝ) * Real.log (n : ℝ) - q * (2 * (a : ℝ) - (d : ℝ) - 1) / 2)
            ≤ -(1 / 10 : ℝ) * Real.log (n : ℝ) := by
          set B := (101 / 100 : ℝ) * Real.log (n : ℝ)
          have hd_loR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have hd_hiR : (d : ℝ) ≤ (a : ℝ) / 2 := by
            have hR : 2 * (d : ℝ) ≤ (a : ℝ) := by exact_mod_cast hd_hi
            linarith only [hR]
          have hR1 : (1 : ℝ) * (B - q * (2 * (a : ℝ) - 1 - 1) / 2) ≤ -(5 / 10 : ℝ) * Real.log (n : ℝ) := by
            dsimp only [B]; linarith only [hqa_lo, hq_le1, hlogn_ge]
          have hRa2 : ((a : ℝ) / 2) * (B - q * (2 * (a : ℝ) - (a : ℝ) / 2 - 1) / 2) ≤ -(5 / 10 : ℝ) * Real.log (n : ℝ) := by
            have hbr : B - q * (2 * (a : ℝ) - (a : ℝ) / 2 - 1) / 2 ≤ -(2 / 10 : ℝ) * Real.log (n : ℝ) := by
              dsimp only [B]; nlinarith only [hqa_lo, hq_le1, hlogn_ge]
            have ha12R : (12 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha12
            have hm := mul_le_mul_of_nonneg_left hbr (show 0 ≤ (a : ℝ) / 2 by positivity)
            nlinarith only [hm, ha12R, hlogn_pos]
          set x := (d : ℝ); set u := (a : ℝ) / 2
          have h1u : (0 : ℝ) < u - 1 := by
            have ha12R : (12 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha12
            dsimp only [u]; linarith only [ha12R]
          have hprod : 0 ≤ (q / 2) * (u - x) * (x - 1) := mul_nonneg (mul_nonneg (by positivity) (by linarith only [hd_hiR])) (by linarith only [hd_loR])
          have hid : (u - 1) * (x * (B - q * (2 * (a : ℝ) - x - 1) / 2))
              = (u - x) * (1 * (B - q * (2 * (a : ℝ) - 1 - 1) / 2)) + (x - 1) * (u * (B - q * (2 * (a : ℝ) - u - 1) / 2))
                - (u - 1) * ((q / 2) * (u - x) * (x - 1)) := by ring
          have h1 := mul_le_mul_of_nonneg_left hR1 (show 0 ≤ u - x by linarith only [hd_hiR])
          have h2 := mul_le_mul_of_nonneg_left hRa2 (show 0 ≤ x - 1 by linarith only [hd_loR])
          have h3 : (u - 1) * (x * (B - q * (2 * (a : ℝ) - x - 1) / 2)) ≤ (u - 1) * (-(5 / 10 : ℝ) * Real.log (n : ℝ)) := by
            nlinarith only [hid, h1, h2, hprod, h1u]
          nlinarith only [h3, h1u, hlogn_pos]
        have hbound2 : (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ) * (1 - p) ^ (a.choose 2 - ℓ.choose 2) ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
          have hprod : (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ) ≤ Real.exp ((d : ℝ) * ((101 / 100 : ℝ) * Real.log (n : ℝ))) := by
            calc _ ≤ (a : ℝ) ^ d * (n : ℝ) ^ d := mul_le_mul hch_a_le hch_na_le (Nat.cast_nonneg _) (by positivity)
              _ = ((a : ℝ) * (n : ℝ)) ^ d := (mul_pow _ _ _).symm
              _ ≤ ((n : ℝ) ^ (101 / 100 : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) han_le d
              _ = Real.exp ((d : ℝ) * ((101 / 100 : ℝ) * Real.log (n : ℝ))) := by
                  rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_natCast_mul]; congr 1; ring
          rw [h1p_exp, hch_diff]
          refine le_trans (mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le) ?_
          rw [← Real.exp_add, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-(1 / 10 : ℝ))]
          refine Real.exp_le_exp.mpr ?_
          linarith only [hR_ub, show (d : ℝ) * ((101 / 100 : ℝ) * Real.log (n : ℝ)) + -q * ((d : ℝ) * (2 * (a : ℝ) - (d : ℝ) - 1) / 2)
              = (d : ℝ) * ((101 / 100 : ℝ) * Real.log (n : ℝ) - q * (2 * (a : ℝ) - (d : ℝ) - 1) / 2) by ring]
        refine le_trans hbound2 ?_
        rw [Real.rpow_neg hn_pos.le]
        exact inv_anti₀ ha_pos (le_trans ha_rpow (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    calc ∑ ℓ ∈ (Finset.Icc 2 a).erase a, _
        ≤ ∑ _ℓ ∈ (Finset.Icc 2 a).erase a, (μ / (a : ℝ)) := Finset.sum_le_sum hpt
      _ = (((Finset.Icc 2 a).erase a).card : ℝ) * (μ / (a : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (a : ℝ) * (μ / (a : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (by linarith only [hμ_lo]) ha_pos.le)
          have hc : ((Finset.Icc 2 a).erase a).card ≤ a := by
            rw [Finset.card_erase_of_mem ha_mem, Nat.card_Icc]; omega
          exact_mod_cast hc
      _ = μ := mul_div_cancel₀ _ ha_pos.ne'
  linarith only [hrest_le]

/-- **Multi-Step `G(n, p)` Planting Inequality (`139A` Lemma 2):**
Iterating `planting_step_gnp` `r` times (using monotonicity of `μ_a(n + j * a)` in `j`) yields:
`P_{G(n, p)}(χ ≤ t) - r / √(2 * μ_a(n)) ≤ P_{G(n + r * a, p)}(χ ≤ t + r)`. -/
theorem planting_multistep_gnp {n a t r : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ0 : 0 < gnpExp n p (fun G => (indepSetCount G a : ℝ)))
    (hvar : ∀ j < r,
      gnpVar (n + (j + 1) * a) p (fun G => (indepSetCount G a : ℝ))
        ≤ 2 * gnpExp (n + (j + 1) * a) p (fun G => (indepSetCount G a : ℝ))) :
    gnpProb n p (fun G => G.chromaticNumber ≤ (t : ℕ∞))
      - (r : ℝ) / Real.sqrt (2 * gnpExp n p (fun G => (indepSetCount G a : ℝ)))
    ≤ gnpProb (n + r * a) p (fun G => G.chromaticNumber ≤ ((t + r : ℕ) : ℕ∞)) := by
  induction r with
  | zero =>
    have h0 : n + 0 * a = n := by simp
    simp only [Nat.cast_zero, zero_div, sub_zero, Nat.add_zero]
    rw [h0]
  | succ r ih =>
    have hih := ih (fun j hj => hvar j (Nat.lt_succ_of_lt hj))
    have hμ_mono : gnpExp n p (fun G => (indepSetCount G a : ℝ))
        ≤ gnpExp (n + r * a + a) p (fun G => (indepSetCount G a : ℝ)) := by
      rw [gnpExp_indepSetCount, gnpExp_indepSetCount]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose a (by omega)) (pow_nonneg (by linarith) _)
    have hμ_pos' : 0 < gnpExp (n + r * a + a) p (fun G => (indepSetCount G a : ℝ)) := lt_of_lt_of_le hμ0 hμ_mono
    have hstep := planting_step_gnp (n := n + r * a) (a := a) (t := t + r) hp0 hp1 hμ_pos'
    dsimp only at hstep
    have hv_le : gnpVar (n + r * a + a) p (fun G => (indepSetCount G a : ℝ))
        ≤ 2 * gnpExp (n + r * a + a) p (fun G => (indepSetCount G a : ℝ)) := by
      have := hvar r (Nat.lt_succ_self r)
      rwa [show n + (r + 1) * a = n + r * a + a by ring] at this
    have hpen : Real.sqrt (gnpVar (n + r * a + a) p (fun G => (indepSetCount G a : ℝ)))
          / (2 * gnpExp (n + r * a + a) p (fun G => (indepSetCount G a : ℝ)))
        ≤ 1 / Real.sqrt (2 * gnpExp n p (fun G => (indepSetCount G a : ℝ))) := by
      set μ' := gnpExp (n + r * a + a) p (fun G => (indepSetCount G a : ℝ))
      set μ0 := gnpExp n p (fun G => (indepSetCount G a : ℝ))
      have h1 : Real.sqrt (gnpVar (n + r * a + a) p (fun G => (indepSetCount G a : ℝ))) / (2 * μ')
          ≤ Real.sqrt (2 * μ') / (2 * μ') :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hv_le) (by positivity)
      have h2 : Real.sqrt (2 * μ') / (2 * μ') = 1 / Real.sqrt (2 * μ') := by
        rw [div_eq_div_iff (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne', one_mul, Real.mul_self_sqrt (by positivity)]
      have h3 : 1 / Real.sqrt (2 * μ') ≤ 1 / Real.sqrt (2 * μ0) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by linarith only [hμ_mono]))
      linarith only [h1, h2, h3]
    have hrew_n : n + (r + 1) * a = n + r * a + a := by ring
    have hrew_t : t + (r + 1) = t + r + 1 := by ring
    rw [hrew_n, hrew_t]
    rw [Nat.cast_add, Nat.cast_one, add_div]
    linarith only [hih, hstep, hpen]

/-- **Deterministic Interval-Step Lemma in `G(n, p)`:**
If `χ(G(n, p))` lies in `[s₁, s₁ + ℓ]` with probability `≥ 1/2 + β`, `χ(G(n + r * a, p))` lies in
`[s₂, s₂ + ℓ]` with probability `≥ 1/2 + β`, and `r ≤ β * √(μ_a(n))` with the variance bound along
the chain, then **`s₂ ≤ s₁ + ℓ + r`**! -/
theorem interval_step_of_planting_gnp {n a r s₁ s₂ ℓ : ℕ} {p β : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ0 : 0 < β)
    (hμ0 : 0 < gnpExp n p (fun G => (indepSetCount G a : ℝ)))
    (hr_le : (r : ℝ) ≤ β * Real.sqrt (gnpExp n p (fun G => (indepSetCount G a : ℝ))))
    (hvar : ∀ j < r,
      gnpVar (n + (j + 1) * a) p (fun G => (indepSetCount G a : ℝ))
        ≤ 2 * gnpExp (n + (j + 1) * a) p (fun G => (indepSetCount G a : ℝ)))
    (hI1 : 1 / 2 + β ≤ gnpProb n p (fun G => (s₁ : ℕ∞) ≤ G.chromaticNumber ∧ G.chromaticNumber ≤ ((s₁ + ℓ : ℕ) : ℕ∞)))
    (hI2 : 1 / 2 + β ≤ gnpProb (n + r * a) p (fun G => (s₂ : ℕ∞) ≤ G.chromaticNumber ∧ G.chromaticNumber ≤ ((s₂ + ℓ : ℕ) : ℕ∞))) :
    s₂ ≤ s₁ + ℓ + r := by
  have hP1 : 1 / 2 + β ≤ gnpProb n p (fun G => G.chromaticNumber ≤ ((s₁ + ℓ : ℕ) : ℕ∞)) :=
    le_trans hI1 (gnpProb_mono hp0 hp1 fun _ h => h.2)
  have hP2 : 1 / 2 + β ≤ gnpProb (n + r * a) p (fun G => (s₂ : ℕ∞) ≤ G.chromaticNumber) :=
    le_trans hI2 (gnpProb_mono hp0 hp1 fun _ h => h.1)
  have hplant := planting_multistep_gnp (t := s₁ + ℓ) hp0 hp1 hμ0 hvar
  have hpen : (r : ℝ) / Real.sqrt (2 * gnpExp n p (fun G => (indepSetCount G a : ℝ))) < 2 * β := by
    have hsq_ge : Real.sqrt (gnpExp n p (fun G => (indepSetCount G a : ℝ)))
        ≤ Real.sqrt (2 * gnpExp n p (fun G => (indepSetCount G a : ℝ))) :=
      Real.sqrt_le_sqrt (by linarith only [hμ0])
    have hpos1 : 0 < Real.sqrt (gnpExp n p (fun G => (indepSetCount G a : ℝ))) := Real.sqrt_pos.mpr hμ0
    have h1 : (r : ℝ) / Real.sqrt (2 * gnpExp n p (fun G => (indepSetCount G a : ℝ)))
        ≤ β * Real.sqrt (gnpExp n p (fun G => (indepSetCount G a : ℝ))) / Real.sqrt (gnpExp n p (fun G => (indepSetCount G a : ℝ))) :=
      le_trans (div_le_div_of_nonneg_right hr_le (Real.sqrt_pos.mpr (by positivity)).le)
        (div_le_div_of_nonneg_left (by positivity) hpos1 hsq_ge)
    rw [mul_div_cancel_right₀ _ hpos1.ne'] at h1
    linarith only [h1, hβ0]
  -- Sum of `P(χ ≤ s₁ + ℓ + r)` and `P(s₂ ≤ χ)` exceeds `1`, so there exists a graph satisfying BOTH!
  have hsum_gt1 : 1 < gnpProb (n + r * a) p (fun G => G.chromaticNumber ≤ ((s₁ + ℓ + r : ℕ) : ℕ∞))
      + gnpProb (n + r * a) p (fun G => (s₂ : ℕ∞) ≤ G.chromaticNumber) := by
    linarith only [hP1, hP2, hplant, hpen]
  by_contra hgt; push Not at hgt
  -- If `s₁ + ℓ + r < s₂`, the two events are disjoint, so their probabilities sum to `≤ 1`!
  have hdisj : ∀ G : SimpleGraph (Fin (n + r * a)),
      ¬ (G.chromaticNumber ≤ ((s₁ + ℓ + r : ℕ) : ℕ∞) ∧ (s₂ : ℕ∞) ≤ G.chromaticNumber) := fun G ⟨h1, h2⟩ => by
    have hlt : ((s₁ + ℓ + r : ℕ) : ℕ∞) < (s₂ : ℕ∞) := by exact_mod_cast hgt
    exact not_lt_of_ge (le_trans h2 h1) hlt
  have hle1 : gnpProb (n + r * a) p (fun G => G.chromaticNumber ≤ ((s₁ + ℓ + r : ℕ) : ℕ∞))
      + gnpProb (n + r * a) p (fun G => (s₂ : ℕ∞) ≤ G.chromaticNumber) ≤ 1 := by
    rw [← gnpProb_univ (n + r * a) p, gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator]
    unfold gnpExp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun G _ => ?_
    have hwt_nn : 0 ≤ gnpWeight (n + r * a) p G := gnpWeight_nonneg hp0 hp1 G
    by_cases h1 : G.chromaticNumber ≤ ((s₁ + ℓ + r : ℕ) : ℕ∞)
    · have h2 : ¬ (s₂ : ℕ∞) ≤ G.chromaticNumber := fun h2 => hdisj G ⟨h1, h2⟩
      simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, add_zero, le_rfl]
    · by_cases h2 : (s₂ : ℕ∞) ≤ G.chromaticNumber
      · simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, zero_add, le_rfl]
      · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero, mul_one, hwt_nn]
  linarith only [hsum_gt1, hle1]

/-! ### Part 2: Exact `G(n, m)` Planting Step, Hypergeometric Remainder, and Frozen-Coloring Count Correction (`Wave 140A §2.7 B8`) -/

/-- Exact covariance under `G(n, m)`. -/
noncomputable def gnmCov (n m : ℕ) (f g : SimpleGraph (Fin n) → ℝ) : ℝ :=
  gnmExp n m (fun G => (f G - gnmExp n m f) * (g G - gnmExp n m g))

/-- Exact variance under `G(n, m)`. -/
noncomputable def gnmVar (n m : ℕ) (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  gnmCov n m f f

theorem gnmCov_eq_exp_mul_sub {n m : ℕ} (hm : m ≤ n.choose 2) (f g : SimpleGraph (Fin n) → ℝ) :
    gnmCov n m f g = gnmExp n m (fun G => f G * g G) - gnmExp n m f * gnmExp n m g := by
  have hden_pos : (0 : ℝ) < ((n.choose 2).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hcard : ((graphsWithEdges n m).card : ℝ) = ((n.choose 2).choose m : ℝ) := by
    exact_mod_cast card_graphsWithEdges n m
  unfold gnmCov gnmExp
  set D : ℝ := ((n.choose 2).choose m : ℝ)
  set μf : ℝ := (∑ G ∈ graphsWithEdges n m, f G) / D
  set μg : ℝ := (∑ G ∈ graphsWithEdges n m, g G) / D
  have hexp : ∑ G ∈ graphsWithEdges n m, (f G - μf) * (g G - μg)
      = (∑ G ∈ graphsWithEdges n m, f G * g G)
        - μg * (∑ G ∈ graphsWithEdges n m, f G)
        - μf * (∑ G ∈ graphsWithEdges n m, g G)
        + μf * μg * D := by
    have h1 : ∀ G ∈ graphsWithEdges n m, (f G - μf) * (g G - μg)
        = f G * g G - μg * f G - μf * g G + μf * μg := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  rw [hexp]
  have hmf : ∑ G ∈ graphsWithEdges n m, f G = μf * D := (div_eq_iff hden_pos.ne').mp rfl
  have hmg : ∑ G ∈ graphsWithEdges n m, g G = μg * D := (div_eq_iff hden_pos.ne').mp rfl
  rw [hmf, hmg]
  field_simp [hden_pos.ne']
  ring

theorem gnmCov_sq_le_var_mul_var {n m : ℕ} (hm : m ≤ n.choose 2) (f g : SimpleGraph (Fin n) → ℝ) :
    (gnmCov n m f g) ^ 2 ≤ gnmVar n m f * gnmVar n m g := by
  have hden_pos : (0 : ℝ) < ((n.choose 2).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  unfold gnmVar gnmCov gnmExp
  rw [div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (graphsWithEdges n m)
    (fun G => f G - (∑ G' ∈ graphsWithEdges n m, f G') / ((n.choose 2).choose m : ℝ))
    (fun G => g G - (∑ G' ∈ graphsWithEdges n m, g G') / ((n.choose 2).choose m : ℝ))
  simpa only [sq] using hcs

theorem gnmVar_indicator_le_quarter {n m : ℕ} (hm : m ≤ n.choose 2) (A : SimpleGraph (Fin n) → Prop) :
    gnmVar n m (fun G => if A G then (1 : ℝ) else 0) ≤ 1 / 4 := by
  unfold gnmVar
  rw [gnmCov_eq_exp_mul_sub hm]
  have hsq : gnmExp n m (fun G => (if A G then (1 : ℝ) else 0) * (if A G then (1 : ℝ) else 0))
      = gnmProb n m A := by
    rw [gnmProb_eq_exp_indicator]; unfold gnmExp; congr 1
    refine Finset.sum_congr rfl fun G _ => by by_cases h : A G <;> simp [h]
  rw [hsq, ← gnmProb_eq_exp_indicator]
  nlinarith [sq_nonneg (gnmProb n m A - 1 / 2)]

/-- Conditional hypergeometric upper bound: for `F + D + m ≤ N`,
`C(N - F - D, m) ≤ C(N - F, m) * (1 - m / N)^D` (EXACT with zero error!). -/
theorem choose_sub_sub_le_choose_mul_pow {N F D m : ℕ} (hN : 0 < N) (h : F + D + m ≤ N) :
    ((N - F - D).choose m : ℝ) ≤ ((N - F).choose m : ℝ) * (1 - (m : ℝ) / (N : ℝ)) ^ D := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  induction D with
  | zero => simp
  | succ D ih =>
    have hstep : ((N - F - (D + 1)).choose m : ℝ) * ((N - F - D : ℕ) : ℝ)
        = ((N - F - D).choose m : ℝ) * ((N - F - D - m : ℕ) : ℝ) := by
      have hnat : (N - F - (D + 1)).choose m * (N - F - D) = (N - F - D).choose m * (N - F - D - m) := by
        have h1 : N - F - D = (N - F - (D + 1)) + 1 := by omega
        rw [h1]
        have h2 := Nat.add_one_mul_choose_eq (N - F - (D + 1)) m
        -- Actually use `Nat.choose_succ_left` identity: `(k + 1) * C(k, m) = (k + 1 - m) * C(k + 1, m)`!
        have h3 : ((N - F - (D + 1)) + 1 - m) * ((N - F - (D + 1)) + 1).choose m
            = ((N - F - (D + 1)) + 1) * (N - F - (D + 1)).choose m := by
          have := Nat.choose_mul_succ_eq (N - F - (D + 1)) m
          -- Wait: `Nat.choose_symm` gives directly via `Nat.choose_succ_right_eq`:
          have hsym1 : ((N - F - (D + 1)) + 1).choose m = ((N - F - (D + 1)) + 1).choose ((N - F - (D + 1)) + 1 - m) :=
            (Nat.choose_symm (by omega)).symm
          have hsym2 : (N - F - (D + 1)).choose m = (N - F - (D + 1)).choose ((N - F - (D + 1)) - m) :=
            (Nat.choose_symm (by omega)).symm
          have hsub : (N - F - (D + 1)) + 1 - m = ((N - F - (D + 1)) - m) + 1 := by omega
          rw [hsym1, hsym2, hsub]
          have hrec := Nat.add_one_mul_choose_eq (N - F - (D + 1)) ((N - F - (D + 1)) - m)
          linarith
        linarith
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < ((N - F - D : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio : ((N - F - D - m : ℕ) : ℝ) / ((N - F - D : ℕ) : ℝ) ≤ 1 - (m : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ N - F - D), sub_div, div_self hden_pos.ne']
      refine sub_le_sub_left ?_ 1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hden_pos (by exact_mod_cast (show N - F - D ≤ N by omega))
    have h1m_nn : 0 ≤ 1 - (m : ℝ) / (N : ℝ) := by
      have : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast (show m ≤ N by omega))
      linarith only [this]
    have hcur : ((N - F - (D + 1)).choose m : ℝ) ≤ ((N - F - D).choose m : ℝ) * (1 - (m : ℝ) / (N : ℝ)) := by
      have hdiv : ((N - F - (D + 1)).choose m : ℝ) = ((N - F - D).choose m : ℝ) * (((N - F - D - m : ℕ) : ℝ) / ((N - F - D : ℕ) : ℝ)) := by
        rw [mul_div_assoc', eq_div_iff hden_pos.ne']; exact hstep
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
    have hih := mul_le_mul_of_nonneg_right (ih (by omega)) h1m_nn
    rw [pow_succ]
    linarith only [hcur, hih,
      show ((N - F).choose m : ℝ) * (1 - (m : ℝ) / (N : ℝ)) ^ D * (1 - (m : ℝ) / (N : ℝ))
          = ((N - F).choose m : ℝ) * ((1 - (m : ℝ) / (N : ℝ)) ^ D * (1 - (m : ℝ) / (N : ℝ))) by ring]

/-- Hypergeometric ratio monotonicity (log-concavity): for `d + m ≤ a ≤ b`,
`C(a - d, m) * C(b, m) ≤ C(a, m) * C(b - d, m)`. -/
theorem choose_sub_mul_choose_le {a b d m : ℕ} (ha : d + m ≤ a) (hab : a ≤ b) :
    ((a - d).choose m : ℝ) * (b.choose m : ℝ) ≤ (a.choose m : ℝ) * ((b - d).choose m : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hrec : ∀ x : ℕ, m < x → ((x - 1).choose m : ℝ) * (x : ℝ) = (x.choose m : ℝ) * ((x - m : ℕ) : ℝ) := by
      intro x hx
      have hnat : (x - 1).choose m * x = x.choose m * (x - m) := by
        have hsym1 : x.choose m = x.choose (x - m) := (Nat.choose_symm (by omega)).symm
        have hsym2 : (x - 1).choose m = (x - 1).choose (x - 1 - m) := (Nat.choose_symm (by omega)).symm
        have h1 := Nat.add_one_mul_choose_eq (x - 1) (x - 1 - m)
        rw [show x - 1 + 1 = x by omega, show x - 1 - m + 1 = x - m by omega, ← hsym1, ← hsym2] at h1
        linarith only [h1]
      exact_mod_cast hnat
    have ha_pos : (0 : ℝ) < ((a - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < ((b - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := hrec (a - d) (by omega)
    have h2 := hrec (b - d) (by omega)
    have hsub_a : a - (d + 1) = a - d - 1 := by omega
    have hsub_b : b - (d + 1) = b - d - 1 := by omega
    rw [hsub_a, hsub_b]
    have hrat : ((a - d - m : ℕ) : ℝ) * ((b - d : ℕ) : ℝ) ≤ ((a - d : ℕ) : ℝ) * ((b - d - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ a - d), Nat.cast_sub (by omega : m ≤ b - d)]
      have hle : ((a - d : ℕ) : ℝ) ≤ ((b - d : ℕ) : ℝ) := by exact_mod_cast (show a - d ≤ b - d by omega)
      nlinarith only [hle, Nat.cast_nonneg (α := ℝ) m]
    -- Multiply `ih` by `(a - d - m) / (a - d) ≤ (b - d - m) / (b - d)`:
    have hstep1 : ((a - d - 1).choose m : ℝ) * ((b - d : ℕ) : ℝ) * (b.choose m : ℝ)
        ≤ ((a - d).choose m : ℝ) * (b.choose m : ℝ) * ((b - d - m : ℕ) : ℝ) / ((a - d : ℕ) : ℝ) * ((a - d : ℕ) : ℝ) := by
      rw [div_mul_cancel₀ _ ha_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left hrat (Nat.cast_nonneg ((a - d).choose m))
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg (b.choose m))
      have hLHS : ((a - d - 1).choose m : ℝ) * ((b - d : ℕ) : ℝ) * (b.choose m : ℝ) * ((a - d : ℕ) : ℝ)
          = ((a - d).choose m : ℝ) * (((a - d - m : ℕ) : ℝ) * ((b - d : ℕ) : ℝ)) * (b.choose m : ℝ) := by
        calc _ = (((a - d - 1).choose m : ℝ) * ((a - d : ℕ) : ℝ)) * ((b - d : ℕ) : ℝ) * (b.choose m : ℝ) := by ring
          _ = (((a - d).choose m : ℝ) * ((a - d - m : ℕ) : ℝ)) * ((b - d : ℕ) : ℝ) * (b.choose m : ℝ) := by rw [h1]
          _ = _ := by ring
      have hRHS : ((a - d).choose m : ℝ) * (b.choose m : ℝ) * ((b - d - m : ℕ) : ℝ) * ((a - d : ℕ) : ℝ)
          = ((a - d).choose m : ℝ) * (((a - d : ℕ) : ℝ) * ((b - d - m : ℕ) : ℝ)) * (b.choose m : ℝ) := by ring
      nlinarith only [hmul2, hLHS, hRHS, ha_pos]
    rw [div_mul_cancel₀ _ ha_pos.ne'] at hstep1
    have hih := mul_le_mul_of_nonneg_right (ih (by omega)) (Nat.cast_nonneg (b - d - m))
    have hstep2 : ((a - d - 1).choose m : ℝ) * (b.choose m : ℝ) * ((b - d : ℕ) : ℝ)
        ≤ (a.choose m : ℝ) * ((b - d - 1).choose m : ℝ) * ((b - d : ℕ) : ℝ) := by
      calc ((a - d - 1).choose m : ℝ) * (b.choose m : ℝ) * ((b - d : ℕ) : ℝ)
          = ((a - d - 1).choose m : ℝ) * ((b - d : ℕ) : ℝ) * (b.choose m : ℝ) := by ring
        _ ≤ ((a - d).choose m : ℝ) * (b.choose m : ℝ) * ((b - d - m : ℕ) : ℝ) := hstep1
        _ ≤ (a.choose m : ℝ) * ((b - d).choose m : ℝ) * ((b - d - m : ℕ) : ℝ) := hih
        _ = (a.choose m : ℝ) * (((b - d).choose m : ℝ) * ((b - d - m : ℕ) : ℝ)) := by ring
        _ = (a.choose m : ℝ) * (((b - d - 1).choose m : ℝ) * ((b - d : ℕ) : ℝ)) := by rw [← h2]
        _ = (a.choose m : ℝ) * ((b - d - 1).choose m : ℝ) * ((b - d : ℕ) : ℝ) := by ring
    nlinarith only [hstep2, hb_pos]

/-- Exact lower bound on `C(N - F, m) / C(N, m)`: for `F + m ≤ N` and `m < N - F`,
`(1 - m / (N - F))^F ≤ C(N - F, m) / C(N, m)`. -/
theorem pow_le_choose_sub_div_choose {N F m : ℕ} (h : F + m < N) :
    (1 - (m : ℝ) / ((N - F : ℕ) : ℝ)) ^ F ≤ ((N - F).choose m : ℝ) / (N.choose m : ℝ) := by
  have hN_pos : 0 < N.choose m := Nat.choose_pos (by omega)
  rw [le_div_iff₀ (Nat.cast_pos.mpr hN_pos)]
  suffices hgen : ∀ d ≤ F, (N.choose m : ℝ) * (1 - (m : ℝ) / ((N - F : ℕ) : ℝ)) ^ d ≤ ((N - d).choose m : ℝ) by
    have := hgen F le_rfl; linarith only [this]
  intro d hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ((N - (d + 1)).choose m : ℝ) * ((N - d : ℕ) : ℝ)
        = ((N - d).choose m : ℝ) * ((N - d - m : ℕ) : ℝ) := by
      have hnat : (N - (d + 1)).choose m * (N - d) = (N - d).choose m * (N - d - m) := by
        have h1 : N - d = (N - (d + 1)) + 1 := by omega
        have hsym1 : (N - d).choose m = (N - d).choose (N - d - m) := (Nat.choose_symm (by omega)).symm
        have hsym2 : (N - (d + 1)).choose m = (N - (d + 1)).choose (N - (d + 1) - m) := (Nat.choose_symm (by omega)).symm
        have hsub : N - d - m = (N - (d + 1) - m) + 1 := by omega
        rw [hsym1, hsym2, hsub, h1]
        have := Nat.add_one_mul_choose_eq (N - (d + 1)) (N - (d + 1) - m)
        linarith
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < ((N - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNF_pos : (0 : ℝ) < ((N - F : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1m_nn : 0 ≤ 1 - (m : ℝ) / ((N - F : ℕ) : ℝ) := by
      have : (m : ℝ) / ((N - F : ℕ) : ℝ) ≤ 1 := (div_le_one hNF_pos).mpr (by exact_mod_cast (show m ≤ N - F by omega))
      linarith only [this]
    have hrat : 1 - (m : ℝ) / ((N - F : ℕ) : ℝ) ≤ ((N - d - m : ℕ) : ℝ) / ((N - d : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ N - d), sub_div, div_self hden_pos.ne']
      refine sub_le_sub_left ?_ 1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hNF_pos (by exact_mod_cast (show N - F ≤ N - d by omega))
    have hih := mul_le_mul_of_nonneg_right (ih (by omega)) h1m_nn
    have hcur : ((N - d).choose m : ℝ) * (1 - (m : ℝ) / ((N - F : ℕ) : ℝ)) ≤ ((N - (d + 1)).choose m : ℝ) := by
      have hdiv : ((N - (d + 1)).choose m : ℝ) = ((N - d).choose m : ℝ) * (((N - d - m : ℕ) : ℝ) / ((N - d : ℕ) : ℝ)) := by
        rw [mul_div_assoc', eq_div_iff hden_pos.ne']; exact hstep
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left hrat (Nat.cast_nonneg _)
    rw [pow_succ]
    linarith only [hih, hcur,
      show (N.choose m : ℝ) * ((1 - (m : ℝ) / ((N - F : ℕ) : ℝ)) ^ d * (1 - (m : ℝ) / ((N - F : ℕ) : ℝ)))
          = (N.choose m : ℝ) * (1 - (m : ℝ) / ((N - F : ℕ) : ℝ)) ^ d * (1 - (m : ℝ) / ((N - F : ℕ) : ℝ)) by ring]

/-- **Monotonicity of `gnmProb` in Edge Count `m` for Antitone Properties:**
If `E` is antitone (`G₁ ≤ G₂ → E G₂ → E G₁`) and `m₁ ≤ m₂ ≤ C(n, 2)`, then
`gnmProb n m₂ E ≤ gnmProb n m₁ E`. -/
theorem gnmProb_antitone_edgeCount {n : ℕ} (E : SimpleGraph (Fin n) → Prop)
    (hE : ∀ G₁ G₂, G₁ ≤ G₂ → E G₂ → E G₁) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hm2 : m₂ ≤ n.choose 2) :
    gnmProb n m₂ E ≤ gnmProb n m₁ E := by
  suffices hstep : ∀ m, m + 1 ≤ n.choose 2 → gnmProb n (m + 1) E ≤ gnmProb n m E by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      exact le_trans (hstep (m₁ + d) (by omega)) (ih (by omega) (by omega))
  intro m hm1
  set N := n.choose 2
  set S0 := (graphsWithEdges n m).filter E
  set S1 := (graphsWithEdges n (m + 1)).filter E
  -- Double-count `𝒫 := {(G₀, G₁) ∈ S0 ×ˢ S1 | G₀ ≤ G₁}`!
  set P := (S0 ×ˢ S1).filter (fun q => q.1 ≤ q.2)
  have hP_lb : (m + 1) * S1.card ≤ P.card := by
    have hcard_eq : P.card = ∑ G₁ ∈ S1, (S0.filter (fun G₀ => G₀ ≤ G₁)).card := by
      have h1 : P.card = ∑ q ∈ S0 ×ˢ S1, if q.1 ≤ q.2 then 1 else 0 := by rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun G₁ _ => by rw [Finset.sum_boole, Nat.cast_id]
    have hconst : (m + 1) * S1.card = ∑ _G₁ ∈ S1, (m + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hcard_eq, hconst]
    refine Finset.sum_le_sum fun G₁ hG₁ => ?_
    have hG1_m : G₁.edgeFinset.card = m + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hG₁).1).2
    have hG1_E : E G₁ := (Finset.mem_filter.mp hG₁).2
    -- Inject `G₁.edgeFinset` into `S0.filter (· ≤ G₁)` via `e ↦ graphOfFinset (G₁.edgeFinset.erase e)`!
    rw [← hG1_m]
    refine Finset.card_le_card_of_injOn (fun e => graphOfFinset (G₁.edgeFinset.erase e)) ?_ ?_
    · intro e he
      have hsub : G₁.edgeFinset.erase e ⊆ edgePairs n :=
        Finset.Subset.trans (Finset.erase_subset _ _) (edgeFinset_subset_edgePairs G₁)
      have hle : graphOfFinset (G₁.edgeFinset.erase e) ≤ G₁ := by
        rw [← SimpleGraph.edgeFinset_subset_edgeFinset, edgeFinset_graphOfFinset hsub]
        exact Finset.erase_subset _ _
      simp only [Finset.mem_coe, S0, graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        edgeFinset_graphOfFinset hsub, Finset.card_erase_of_mem he, hG1_m, Nat.add_sub_cancel]
      exact ⟨hE _ _ hle hG1_E, hle⟩
    · intro e₁ he₁ e₂ he₂ heq
      have hsub1 : G₁.edgeFinset.erase e₁ ⊆ edgePairs n := Finset.Subset.trans (Finset.erase_subset _ _) (edgeFinset_subset_edgePairs G₁)
      have hsub2 : G₁.edgeFinset.erase e₂ ⊆ edgePairs n := Finset.Subset.trans (Finset.erase_subset _ _) (edgeFinset_subset_edgePairs G₁)
      have hset := congrArg (fun G : SimpleGraph (Fin n) => G.edgeFinset) heq
      rw [edgeFinset_graphOfFinset hsub1, edgeFinset_graphOfFinset hsub2] at hset
      by_contra hne
      have : e₂ ∈ G₁.edgeFinset.erase e₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, he₂⟩
      rw [hset] at this
      exact (Finset.mem_erase.mp this).1 rfl
  have hP_ub : P.card ≤ (N - m) * S0.card := by
    have hcard_eq : P.card = ∑ G₀ ∈ S0, (S1.filter (fun G₁ => G₀ ≤ G₁)).card := by
      have h1 : P.card = ∑ q ∈ S0 ×ˢ S1, if q.1 ≤ q.2 then 1 else 0 := by rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, Finset.sum_product]
      refine Finset.sum_congr rfl fun G₀ _ => by rw [Finset.sum_boole, Nat.cast_id]
    have hconst : (N - m) * S0.card = ∑ _G₀ ∈ S0, (N - m) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hcard_eq, hconst]
    refine Finset.sum_le_sum fun G₀ hG₀ => ?_
    have hG0_m : G₀.edgeFinset.card = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hG₀).1).2
    have hdiff_card : (edgePairs n \ G₀.edgeFinset).card = N - m := by
      have h1 := Finset.card_sdiff_add_card_eq_card (edgeFinset_subset_edgePairs G₀)
      rw [card_edgePairs, hG0_m] at h1; omega
    rw [← hdiff_card]
    -- Map each `G₁ ∈ S1.filter (G₀ ≤ ·)` into `edgePairs n \ G₀.edgeFinset` via `G₁ ↦ unique e ∈ G₁.edgeFinset \ G₀.edgeFinset`!
    -- Even cleaner: map `e ∈ edgePairs n \ G₀.edgeFinset` surjectively onto `S1.filter (G₀ ≤ ·)` via `e ↦ graphOfFinset (insert e G₀.edgeFinset)`!
    have hsurj : S1.filter (fun G₁ => G₀ ≤ G₁) ⊆ (edgePairs n \ G₀.edgeFinset).image (fun e => graphOfFinset (insert e G₀.edgeFinset)) := by
      intro G₁ hG₁
      have hG1_m : G₁.edgeFinset.card = m + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG₁).1).1).2
      have hle : G₀ ≤ G₁ := (Finset.mem_filter.mp hG₁).2
      have hsub : G₀.edgeFinset ⊆ G₁.edgeFinset := SimpleGraph.edgeFinset_subset_edgeFinset.mpr hle
      have hdiff : (G₁.edgeFinset \ G₀.edgeFinset).card = 1 := by
        have h1 := Finset.card_sdiff_add_card_eq_card hsub
        omega
      rcases Finset.card_eq_one.mp hdiff with ⟨e, he⟩
      have he_mem : e ∈ G₁.edgeFinset \ G₀.edgeFinset := by rw [he]; simp
      refine Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨edgeFinset_subset_edgePairs G₁ (Finset.mem_sdiff.mp he_mem).1, (Finset.mem_sdiff.mp he_mem).2⟩, ?_⟩
      have hG1_eq : insert e G₀.edgeFinset = G₁.edgeFinset := by
        have h1 := Finset.union_sdiff_of_subset hsub
        rw [he, Finset.union_comm, Finset.singleton_union] at h1
        exact h1
      rw [hG1_eq]
      exact SimpleGraph.edgeFinset_inj.mp (edgeFinset_graphOfFinset (edgeFinset_subset_edgePairs G₁))
    exact le_trans (Finset.card_le_card hsurj) Finset.card_image_le
  -- Combine `(m + 1) * S1.card ≤ (N - m) * S0.card` with `(m + 1) * N.choose (m + 1) = (N - m) * N.choose m`:
  have hcomb : ((m + 1 : ℕ) : ℝ) * (S1.card : ℝ) ≤ ((N - m : ℕ) : ℝ) * (S0.card : ℝ) := by
    exact_mod_cast le_trans hP_lb hP_ub
  have hch_id : ((m + 1 : ℕ) : ℝ) * (N.choose (m + 1) : ℝ) = ((N - m : ℕ) : ℝ) * (N.choose m : ℝ) := by
    have hnat : (m + 1) * N.choose (m + 1) = (N - m) * N.choose m := by
      have := Nat.choose_succ_right_eq N m; linarith
    exact_mod_cast hnat
  have hden0 : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hden1 : (0 : ℝ) < (N.choose (m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm1)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold gnmProb
  rw [div_le_div_iff₀ hden1 hden0]
  have hmul : ((m + 1 : ℕ) : ℝ) * ((S1.card : ℝ) * (N.choose m : ℝ))
      ≤ ((m + 1 : ℕ) : ℝ) * ((S0.card : ℝ) * (N.choose (m + 1) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hcomb hden0.le
    have h2 : ((N - m : ℕ) : ℝ) * (S0.card : ℝ) * (N.choose m : ℝ)
        = (S0.card : ℝ) * (((N - m : ℕ) : ℝ) * (N.choose m : ℝ)) := by ring
    rw [h2, ← hch_id] at h1
    linarith only [h1,
      show ((m + 1 : ℕ) : ℝ) * (S1.card : ℝ) * (N.choose m : ℝ)
          = ((m + 1 : ℕ) : ℝ) * ((S1.card : ℝ) * (N.choose m : ℝ)) by ring,
      show (S0.card : ℝ) * (((m + 1 : ℕ) : ℝ) * (N.choose (m + 1) : ℝ))
          = ((m + 1 : ℕ) : ℝ) * ((S0.card : ℝ) * (N.choose (m + 1) : ℝ)) by ring]
  nlinarith only [hmul, hm1_pos]

/-- **Frozen-Coloring Edge-Addition Lemma (`Wave 140A §2.7 B8 Step 3`):**
For any `m + Δ + F_cap ≤ N` with `n * a ≤ 2 * F_cap`, adding `Δ` random edges to a graph
`G₀ ~ G(n, m)` that has `χ(G₀) ≤ t` and no independent set of size `a + 2` preserves `χ(G₁) ≤ t`
with conditional probability at least `1 - Δ * F_cap / (N - m - Δ)`:
`gnmProb n m (χ ≤ t ∧ I_{a+2} = 0) * (1 - Δ * F_cap / (N - m - Δ)) ≤ gnmProb n (m + Δ) (χ ≤ t)`. -/
theorem gnm_frozen_coloring_add_edges {n m Δ t a F_cap : ℕ}
    (hNF : m + Δ + F_cap < n.choose 2) (hFcap : n * a ≤ 2 * F_cap) :
    gnmProb n m (fun G => G.chromaticNumber ≤ (t : ℕ∞) ∧ indepSetCount G (a + 2) = 0)
      * (1 - (Δ : ℝ) * (F_cap : ℝ) / ((n.choose 2 - m - Δ : ℕ) : ℝ))
    ≤ gnmProb n (m + Δ) (fun G => G.chromaticNumber ≤ (t : ℕ∞)) := by
  set N := n.choose 2
  set B := (graphsWithEdges n m).filter (fun G => G.chromaticNumber ≤ (t : ℕ∞) ∧ indepSetCount G (a + 2) = 0)
  set A := (graphsWithEdges n (m + Δ)).filter (fun G => G.chromaticNumber ≤ (t : ℕ∞))
  set P := (B ×ˢ A).filter (fun q => q.1 ≤ q.2)
  -- Lower bound on `P.card`: each `G₀ ∈ B` has a proper `t`-coloring `σ` with `|monoEdges σ| ≤ F_cap`,
  -- so adding any `Δ` edges from `(edgePairs n \ G₀.edgeFinset) \ monoEdges σ` yields a `G₁ ∈ A` with `G₀ ≤ G₁`!
  have hP_lb : B.card * (N - m - F_cap).choose Δ ≤ P.card := by
    have hcard_eq : P.card = ∑ G₀ ∈ B, (A.filter (fun G₁ => G₀ ≤ G₁)).card := by
      have h1 : P.card = ∑ q ∈ B ×ˢ A, if q.1 ≤ q.2 then 1 else 0 := by rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, Finset.sum_product]
      refine Finset.sum_congr rfl fun G₀ _ => by rw [Finset.sum_boole, Nat.cast_id]
    have hconst : B.card * (N - m - F_cap).choose Δ = ∑ _G₀ ∈ B, (N - m - F_cap).choose Δ := by rw [Finset.sum_const, smul_eq_mul]
    rw [hcard_eq, hconst]
    refine Finset.sum_le_sum fun G₀ hG₀ => ?_
    have hG0_m : G₀.edgeFinset.card = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hG₀).1).2
    have hG0_chi : G₀.chromaticNumber ≤ (t : ℕ∞) := (Finset.mem_filter.mp hG₀).2.1
    have hG0_ind : indepSetCount G₀ (a + 2) = 0 := (Finset.mem_filter.mp hG₀).2.2
    have hcol : G₀.Colorable t := (chromaticNumber_le_iff_colorable_bridge G₀).mp hG0_chi
    rcases hcol with ⟨C⟩
    let σ : Fin n → Fin t := fun v => C v
    have hprop : isProperMap G₀ σ := fun u v huv => C.valid huv
    -- Every color class has size `≤ a + 1` (else a subset of size `a + 2` is independent, contradicting `hG0_ind`!):
    have hcls_le : ∀ c : Fin t, (colorClassFinset σ c).card ≤ a + 1 := by
      intro c; by_contra hgt; push Not at hgt
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (show a + 2 ≤ (colorClassFinset σ c).card by omega)
      have hSind : isIndepSet G₀ S := fun u hu v hv => isIndepSet_colorClassFinset C c u (hSsub hu) v (hSsub hv)
      have hmem : S ∈ ((Finset.univ : Finset (Fin n)).powersetCard (a + 2)).filter (isIndepSet G₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, hSind⟩
      have hpos : 0 < indepSetCount G₀ (a + 2) := Finset.card_pos.mpr ⟨S, hmem⟩
      omega
    -- Hence `(monoEdges σ).card ≤ F_cap`:
    have hmono_le : (monoEdges σ).card ≤ F_cap := by
      have hsum_cls : ∑ c : Fin t, (colorClassFinset σ c).card = n := by
        have hbi : (Finset.univ : Finset (Fin t)).biUnion (fun c => colorClassFinset σ c) = Finset.univ := by
          ext v; simp [colorClassFinset]
        have hc := congrArg Finset.card hbi
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hc
        · exact hc
        · intro c₁ _ c₂ _ hne
          change Disjoint (colorClassFinset σ c₁) (colorClassFinset σ c₂)
          rw [Finset.disjoint_left]; intro v hv1 hv2
          exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
      have h2m : 2 * (monoEdges σ).card ≤ n * a := by
        rw [card_monoEdges, Finset.mul_sum]
        calc ∑ c : Fin t, 2 * (colorClassFinset σ c).card.choose 2
            ≤ ∑ c : Fin t, (colorClassFinset σ c).card * a := by
              refine Finset.sum_le_sum fun c _ => ?_
              have hch : 2 * (colorClassFinset σ c).card.choose 2
                  = (colorClassFinset σ c).card * ((colorClassFinset σ c).card - 1) := by
                rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
              rw [hch]
              exact Nat.mul_le_mul_left _ (by have := hcls_le c; omega)
          _ = (∑ c : Fin t, (colorClassFinset σ c).card) * a := (Finset.sum_mul _ _ _).symm
          _ = n * a := by rw [hsum_cls]
      omega
    -- Pool `R := (edgePairs n \ G₀.edgeFinset) \ monoEdges σ` has cardinality `N - m - |monoEdges σ| ≥ N - m - F_cap`!
    let R := (edgePairs n \ G₀.edgeFinset) \ monoEdges σ
    have hdisj_G0_mono : Disjoint (monoEdges σ) G₀.edgeFinset :=
      (isProperMap_iff_disjoint_monoEdges G₀ σ).mp hprop
    have hmono_sub : monoEdges σ ⊆ edgePairs n \ G₀.edgeFinset := fun e he =>
      Finset.mem_sdiff.mpr ⟨monoEdges_subset_edgePairs σ he, Finset.disjoint_left.mp hdisj_G0_mono he⟩
    have hR_card : N - m - F_cap ≤ R.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hmono_sub
      have h2 := Finset.card_sdiff_add_card_eq_card (edgeFinset_subset_edgePairs G₀)
      rw [card_edgePairs, hG0_m] at h2
      change R.card + (monoEdges σ).card = (edgePairs n \ G₀.edgeFinset).card at h1
      omega
    calc (N - m - F_cap).choose Δ
        ≤ R.card.choose Δ := Nat.choose_le_choose Δ hR_card
      _ = (R.powersetCard Δ).card := (Finset.card_powersetCard Δ R).symm
      _ ≤ (A.filter (fun G₁ => G₀ ≤ G₁)).card := by
          refine Finset.card_le_card_of_injOn (fun U => graphOfFinset (G₀.edgeFinset ∪ U)) ?_ ?_
          · intro U hU
            obtain ⟨hUR, hUc⟩ := Finset.mem_powersetCard.mp hU
            have hUsub : U ⊆ edgePairs n := Finset.Subset.trans hUR (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset)
            have hdisj_U : Disjoint G₀.edgeFinset U := by
              rw [Finset.disjoint_right]; intro e heU heG
              exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hUR heU)).1).2 heG
            have hdisj_Um : Disjoint (monoEdges σ) U := by
              rw [Finset.disjoint_right]; intro e heU hem
              exact (Finset.mem_sdiff.mp (hUR heU)).2 hem
            have hunion_sub : G₀.edgeFinset ∪ U ⊆ edgePairs n := Finset.union_subset (edgeFinset_subset_edgePairs G₀) hUsub
            have hG1_edges : (graphOfFinset (G₀.edgeFinset ∪ U)).edgeFinset = G₀.edgeFinset ∪ U :=
              edgeFinset_graphOfFinset hunion_sub
            have hG1_prop : isProperMap (graphOfFinset (G₀.edgeFinset ∪ U)) σ := by
              rw [isProperMap_iff_disjoint_monoEdges, hG1_edges, Finset.disjoint_union_right]
              exact ⟨hdisj_G0_mono, hdisj_Um⟩
            have hG1_chi : (graphOfFinset (G₀.edgeFinset ∪ U)).chromaticNumber ≤ (t : ℕ∞) :=
              (chromaticNumber_le_iff_colorable_bridge _).mpr ⟨(coloringEquivProperMap _).symm ⟨σ, hG1_prop⟩⟩
            have hle : G₀ ≤ graphOfFinset (G₀.edgeFinset ∪ U) := by
              rw [← SimpleGraph.edgeFinset_subset_edgeFinset, hG1_edges]; exact Finset.subset_union_left
            simp only [Finset.mem_coe, A, graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and,
              hG1_edges, Finset.card_union_of_disjoint hdisj_U, hG0_m, hUc]
            exact ⟨hG1_chi, hle⟩
          · intro U₁ hU₁ U₂ hU₂ heq
            have hU1R := (Finset.mem_powersetCard.mp hU₁).1
            have hU2R := (Finset.mem_powersetCard.mp hU₂).1
            have hsub1 : G₀.edgeFinset ∪ U₁ ⊆ edgePairs n :=
              Finset.union_subset (edgeFinset_subset_edgePairs G₀) (Finset.Subset.trans hU1R (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset))
            have hsub2 : G₀.edgeFinset ∪ U₂ ⊆ edgePairs n :=
              Finset.union_subset (edgeFinset_subset_edgePairs G₀) (Finset.Subset.trans hU2R (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset))
            have hset := congrArg (fun G : SimpleGraph (Fin n) => G.edgeFinset) heq
            rw [edgeFinset_graphOfFinset hsub1, edgeFinset_graphOfFinset hsub2] at hset
            have hd1 : Disjoint G₀.edgeFinset U₁ := by
              rw [Finset.disjoint_right]; intro e heU heG
              exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hU1R heU)).1).2 heG
            have hd2 : Disjoint G₀.edgeFinset U₂ := by
              rw [Finset.disjoint_right]; intro e heU heG
              exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hU2R heU)).1).2 heG
            have hs1 := Finset.union_sdiff_cancel_left hd1
            have hs2 := Finset.union_sdiff_cancel_left hd2
            rw [← hs1, ← hs2, hset]
  -- Upper bound on `P.card`: each `G₁ ∈ A` has at most `(m + Δ).choose m = (m + Δ).choose Δ` subgraphs `G₀ ∈ B`!
  have hP_ub : P.card ≤ A.card * (m + Δ).choose Δ := by
    have hcard_eq : P.card = ∑ G₁ ∈ A, (B.filter (fun G₀ => G₀ ≤ G₁)).card := by
      have h1 : P.card = ∑ q ∈ B ×ˢ A, if q.1 ≤ q.2 then 1 else 0 := by rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun G₁ _ => by rw [Finset.sum_boole, Nat.cast_id]
    have hconst : A.card * (m + Δ).choose Δ = ∑ _G₁ ∈ A, (m + Δ).choose Δ := by rw [Finset.sum_const, smul_eq_mul]
    rw [hcard_eq, hconst]
    refine Finset.sum_le_sum fun G₁ hG₁ => ?_
    have hG1_m : G₁.edgeFinset.card = m + Δ := (Finset.mem_filter.mp (Finset.mem_filter.mp hG₁).1).2
    have hch_sym : (m + Δ).choose Δ = (G₁.edgeFinset.powersetCard m).card := by
      rw [Finset.card_powersetCard, hG1_m, ← Nat.choose_symm (by omega : m ≤ m + Δ), Nat.add_sub_cancel_left]
    rw [hch_sym]
    refine Finset.card_le_card_of_injOn (fun G₀ => G₀.edgeFinset) ?_ ?_
    · intro G₀ hG₀
      have hG0_m : G₀.edgeFinset.card = m := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG₀).1).1).2
      have hle : G₀ ≤ G₁ := (Finset.mem_filter.mp hG₀).2
      exact Finset.mem_powersetCard.mpr ⟨SimpleGraph.edgeFinset_subset_edgeFinset.mpr hle, hG0_m⟩
    · intro G₀ h0 G₀' h0' heq; exact SimpleGraph.edgeFinset_inj.mp heq
  -- Combine with `N.choose m * (N - m).choose Δ = N.choose (m + Δ) * (m + Δ).choose Δ`:
  have hch_mul : (N.choose m : ℝ) * ((N - m).choose Δ : ℝ) = (N.choose (m + Δ) : ℝ) * ((m + Δ).choose Δ : ℝ) := by
    have hnat : N.choose m * (N - m).choose Δ = N.choose (m + Δ) * (m + Δ).choose Δ := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ N by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show Δ ≤ N - m by omega)
      have h3 := Nat.choose_mul_factorial_mul_factorial (show m + Δ ≤ N by omega)
      have h4 := Nat.choose_mul_factorial_mul_factorial (show Δ ≤ m + Δ by omega)
      have hsub1 : N - m - Δ = N - (m + Δ) := by omega
      have hsub2 : m + Δ - Δ = m := by omega
      rw [hsub1] at h2; rw [hsub2] at h4
      have hpos : 0 < m.factorial * Δ.factorial * (N - (m + Δ)).factorial := by positivity
      have hmul : N.choose m * (N - m).choose Δ * (m.factorial * Δ.factorial * (N - (m + Δ)).factorial)
          = N.choose (m + Δ) * (m + Δ).choose Δ * (m.factorial * Δ.factorial * (N - (m + Δ)).factorial) := by
        calc _ = (N.choose m * m.factorial) * ((N - m).choose Δ * Δ.factorial * (N - (m + Δ)).factorial) := by ring
          _ = (N.choose m * m.factorial) * (N - m).factorial := by rw [h2]
          _ = N.choose m * m.factorial * (N - m).factorial := by ring
          _ = N.factorial := h1
          _ = N.choose (m + Δ) * (m + Δ).factorial * (N - (m + Δ)).factorial := h3.symm
          _ = N.choose (m + Δ) * ((m + Δ).choose Δ * Δ.factorial * m.factorial) * (N - (m + Δ)).factorial := by rw [← h4]
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    exact_mod_cast hnat
  have hden0 : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hden1 : (0 : ℝ) < (N.choose (m + Δ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hden2 : (0 : ℝ) < ((N - m).choose Δ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hden3 : (0 : ℝ) < ((m + Δ).choose Δ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- Ratio lower bound `((N - m - F_cap).choose Δ) / ((N - m).choose Δ) ≥ 1 - Δ * F_cap / (N - m - Δ)`:
  have hratio_lb : 1 - (Δ : ℝ) * (F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ)
      ≤ ((N - m - F_cap).choose Δ : ℝ) / ((N - m).choose Δ : ℝ) := by
    -- By `pow_le_choose_sub_div_choose` (with `N' = N - m`, `F = F_cap`, `m' = Δ`? Wait: `pow_le_choose_sub_div_choose` has `F` in upper index!):
    -- Better: `((N - m - F_cap).choose Δ) / ((N - m).choose Δ) = ∏_{j < Δ} (N - m - F_cap - j) / (N - m - j) ≥ (1 - F_cap / (N - m - Δ))^Δ ≥ 1 - Δ * F_cap / (N - m - Δ)`!
    have hpow : (1 - (F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ)) ^ Δ ≤ ((N - m - F_cap).choose Δ : ℝ) / ((N - m).choose Δ : ℝ) := by
      have hgen : ∀ d ≤ Δ, (1 - (F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ)) ^ d ≤ ((N - m - F_cap).choose d : ℝ) / ((N - m).choose d : ℝ) := by
        intro d hd; induction d with
        | zero => simp
        | succ d ih =>
          have h1 := ih (by omega)
          have hnmD_pos : (0 : ℝ) < ((N - m - Δ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have h1f_nn : 0 ≤ 1 - (F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ) := by
            have : (F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ) ≤ 1 := (div_le_one hnmD_pos).mpr (by exact_mod_cast (show F_cap ≤ N - m - Δ by omega))
            linarith only [this]
          have hrec1 : ((N - m - F_cap).choose (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ)
              = ((N - m - F_cap).choose d : ℝ) * ((N - m - F_cap - d : ℕ) : ℝ) := by
            exact_mod_cast (show (N - m - F_cap).choose (d + 1) * (d + 1) = (N - m - F_cap).choose d * (N - m - F_cap - d) by
              have := Nat.choose_succ_right_eq (N - m - F_cap) d; linarith)
          have hrec2 : ((N - m).choose (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ)
              = ((N - m).choose d : ℝ) * ((N - m - d : ℕ) : ℝ) := by
            exact_mod_cast (show (N - m).choose (d + 1) * (d + 1) = (N - m).choose d * (N - m - d) by
              have := Nat.choose_succ_right_eq (N - m) d; linarith)
          have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
          have hnmd_pos : (0 : ℝ) < ((N - m - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hcd_pos : (0 : ℝ) < ((N - m).choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          have hcd1_pos : (0 : ℝ) < ((N - m).choose (d + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          have hstep_rat : 1 - (F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ) ≤ ((N - m - F_cap - d : ℕ) : ℝ) / ((N - m - d : ℕ) : ℝ) := by
            have hcast : ((N - m - F_cap - d : ℕ) : ℝ) = ((N - m - d : ℕ) : ℝ) - (F_cap : ℝ) := by
              rw [show N - m - F_cap - d = (N - m - d) - F_cap by omega, Nat.cast_sub (by omega)]
            rw [hcast, sub_div, div_self hnmd_pos.ne']
            refine sub_le_sub_left ?_ 1
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg F_cap) hnmD_pos (by exact_mod_cast (show N - m - Δ ≤ N - m - d by omega))
          have hdiv_eq : ((N - m - F_cap).choose (d + 1) : ℝ) / ((N - m).choose (d + 1) : ℝ)
              = (((N - m - F_cap).choose d : ℝ) / ((N - m).choose d : ℝ)) * (((N - m - F_cap - d : ℕ) : ℝ) / ((N - m - d : ℕ) : ℝ)) := by
            have hnum : ((N - m - F_cap).choose (d + 1) : ℝ) = ((N - m - F_cap).choose d : ℝ) * ((N - m - F_cap - d : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) :=
              (eq_div_iff hd1_pos.ne').mpr hrec1
            have hden : ((N - m).choose (d + 1) : ℝ) = ((N - m).choose d : ℝ) * ((N - m - d : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) :=
              (eq_div_iff hd1_pos.ne').mpr hrec2
            rw [hnum, hden]; field_simp [hd1_pos.ne', hcd_pos.ne', hnmd_pos.ne']
          rw [pow_succ, hdiv_eq]
          exact mul_le_mul h1 hstep_rat h1f_nn (div_nonneg (Nat.cast_nonneg _) hcd_pos.le)
      exact hgen Δ le_rfl
    -- Bernoulli's inequality: `1 - Δ * x ≤ (1 - x)^Δ` for `x ∈ [0, 1]`!
    have hbern : 1 - (Δ : ℝ) * ((F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ)) ≤ (1 - (F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ)) ^ Δ := by
      have hx_le : (F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast (show F_cap ≤ N - m - Δ by omega))
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ)) by linarith only [hx_le]) Δ
      have hr1 : 1 + (Δ : ℝ) * -((F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ)) = 1 - (Δ : ℝ) * ((F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ)) := by ring
      have hr2 : 1 + -((F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ)) = 1 - (F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ) := by ring
      rw [hr1, hr2] at h; exact h
    linarith only [hpow, hbern, show (Δ : ℝ) * ((F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ)) = (Δ : ℝ) * (F_cap : ℝ) / ((N - m - Δ : ℕ) : ℝ) by ring]
  -- Finish by dividing `B.card * (N - m - F_cap).choose Δ ≤ A.card * (m + Δ).choose Δ` by `N.choose m * (N - m).choose Δ`:
  have hmain : (B.card : ℝ) * ((N - m - F_cap).choose Δ : ℝ) ≤ (A.card : ℝ) * ((m + Δ).choose Δ : ℝ) := by
    exact_mod_cast le_trans hP_lb hP_ub
  have hdiv : ((B.card : ℝ) / (N.choose m : ℝ)) * (((N - m - F_cap).choose Δ : ℝ) / ((N - m).choose Δ : ℝ))
      ≤ (A.card : ℝ) / (N.choose (m + Δ) : ℝ) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden0 hden2) hden1]
    have hm1 := mul_le_mul_of_nonneg_right hmain hden1.le
    calc (B.card : ℝ) * ((N - m - F_cap).choose Δ : ℝ) * (N.choose (m + Δ) : ℝ)
        ≤ (A.card : ℝ) * ((m + Δ).choose Δ : ℝ) * (N.choose (m + Δ) : ℝ) := hm1
      _ = (A.card : ℝ) * ((N.choose (m + Δ) : ℝ) * ((m + Δ).choose Δ : ℝ)) := by ring
      _ = (A.card : ℝ) * ((N.choose m : ℝ) * ((N - m).choose Δ : ℝ)) := by rw [← hch_mul]
  have hprobB : gnmProb n m (fun G => G.chromaticNumber ≤ (t : ℕ∞) ∧ indepSetCount G (a + 2) = 0) = (B.card : ℝ) / (N.choose m : ℝ) := by
    unfold gnmProb; dsimp only [N, B]; congr 3; ext G; simp
  have hprobA : gnmProb n (m + Δ) (fun G => G.chromaticNumber ≤ (t : ℕ∞)) = (A.card : ℝ) / (N.choose (m + Δ) : ℝ) := by
    unfold gnmProb; dsimp only [N, A]; congr 3; ext G; simp
  rw [hprobB, hprobA]
  exact le_trans (mul_le_mul_of_nonneg_left hratio_lb (div_nonneg (Nat.cast_nonneg B.card) hden0.le)) hdiv

/-- **Exact `G(n + a, m')` Conditional Decomposition on `isIndepSet G S`:**
Conditioned on `S` (`|S| = a`) being independent in `G' ~ G(n + a, m')`, the number of edges `d`
inside `Sᶜ` follows `Hypergeom(C(n, 2) + n * a, C(n, 2), m')`, and given `d`, the induced subgraph
`G'[Sᶜ]` is exactly `G(n, d)`! -/
theorem gnmProb_indepSet_and_comap {n a m' : ℕ}
    (S : Finset (Fin (n + a))) (hS : S.card = a)
    (e : Fin n ≃ {v : Fin (n + a) // v ∉ S})
    (P : SimpleGraph (Fin n) → Prop)
    (hm' : m' ≤ (n + a).choose 2 - a.choose 2) :
    gnmProb (n + a) m' (fun G => isIndepSet G S ∧ P (G.comap (fun v => (e v).1)))
      = (((n + a).choose 2 - a.choose 2).choose m' : ℝ) / (((n + a).choose 2).choose m' : ℝ)
          * ∑ d ∈ Finset.range (m' + 1),
              (((n.choose 2).choose d : ℝ) * ((n * a).choose (m' - d) : ℝ)
                / (((n + a).choose 2 - a.choose 2).choose m' : ℝ))
              * gnmProb n d P := by
  let embV : Fin n ↪ Fin (n + a) := ⟨fun v => (e v).1, fun _ _ h => e.injective (Subtype.ext h)⟩
  let embE : Sym2 (Fin n) ↪ Sym2 (Fin (n + a)) := ⟨Sym2.map embV, Sym2.map.injective embV.injective⟩
  let E_in : Finset (Sym2 (Fin (n + a))) := (edgePairs n).map embE
  have hEin_sub : E_in ⊆ edgePairs (n + a) := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    rw [mem_edgePairs_iff] at hy ⊢
    induction y using Sym2.ind with
    | _ u v =>
      simp only [embE, Function.Embedding.coeFn_mk, Sym2.mk_isDiag_iff] at hy ⊢
      exact fun h => hy (embV.injective h)
  have hdisj : Disjoint (indepEdges S) E_in := by
    rw [Finset.disjoint_left]; intro x hxS hxE
    rcases Finset.mem_map.mp hxE with ⟨y, _, rfl⟩
    induction y using Sym2.ind with
    | _ u v =>
      have hmem : s(embV u, embV v) ∈ indepEdges S := hxS
      rw [mem_indepEdges_iff] at hmem; exact (e u).2 (hmem.2 (embV u) (Sym2.mem_mk_left _ _))
  let E_rest : Finset (Sym2 (Fin (n + a))) := (edgePairs (n + a) \ indepEdges S) \ E_in
  have hdisj_in_rest : Disjoint E_in E_rest := disjoint_sdiff_self_right
  have hEin_card : E_in.card = n.choose 2 := by rw [Finset.card_map, card_edgePairs]
  have hErest_card : E_rest.card = n * a := by
    have h1 := Finset.card_sdiff_add_card_eq_card (indepEdges_subset_edgePairs S)
    have hEin_sub2 : E_in ⊆ edgePairs (n + a) \ indepEdges S := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hEin_sub hx, Finset.disjoint_right.mp hdisj hx⟩
    have h2 := Finset.card_sdiff_add_card_eq_card hEin_sub2
    rw [card_edgePairs, card_indepEdges, hS] at h1
    rw [hEin_card] at h2
    have hch : (n + a).choose 2 = n.choose 2 + a.choose 2 + n * a := by
      have h3 : 2 * (n + a).choose 2 = 2 * n.choose 2 + 2 * a.choose 2 + 2 * (n * a) := by
        rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right,
          Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
          Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
          Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
        cases n <;> cases a <;> simp
        ring
      omega
    have h4 : (n + a).choose 2 - a.choose 2 = n.choose 2 + n * a := by omega
    dsimp only [E_rest]; omega
  -- Cancel `(((n + a).choose 2 - a.choose 2).choose m')` and reduce to exact counting identity!
  have hMtot_pos : (0 : ℝ) < (((n + a).choose 2 - a.choose 2).choose m' : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm')
  have hden_pos : (0 : ℝ) < (((n + a).choose 2).choose m' : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (le_trans hm' (Nat.sub_le _ _)))
  unfold gnmProb
  rw [Finset.mul_sum]
  have hrhs_simp :
      ∑ d ∈ Finset.range (m' + 1),
        (((n + a).choose 2 - a.choose 2).choose m' : ℝ) / (((n + a).choose 2).choose m' : ℝ)
        * ((((n.choose 2).choose d : ℝ) * ((n * a).choose (m' - d) : ℝ)
            / (((n + a).choose 2 - a.choose 2).choose m' : ℝ))
          * ((((graphsWithEdges n d).filter P).card : ℝ) / ((n.choose 2).choose d : ℝ)))
      = (∑ d ∈ Finset.range (m' + 1),
          ((((graphsWithEdges n d).filter P).card : ℝ) * ((n * a).choose (m' - d) : ℝ)))
        / (((n + a).choose 2).choose m' : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d ≤ n.choose 2
    · have hnd_pos : (0 : ℝ) < ((n.choose 2).choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
      field_simp [hMtot_pos.ne', hden_pos.ne', hnd_pos.ne']
    · have hch0 : ((n.choose 2).choose d : ℝ) = 0 := by exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
      have hcard0 : (((graphsWithEdges n d).filter P).card : ℝ) = 0 := by
        have hle : ((graphsWithEdges n d).filter P).card ≤ (graphsWithEdges n d).card := Finset.card_filter_le _ _
        rw [card_graphsWithEdges, Nat.choose_eq_zero_of_lt (by omega)] at hle
        exact_mod_cast Nat.eq_zero_of_le_zero hle
      simp [hch0, hcard0]
  rw [hrhs_simp]
  congr 1
  -- Exact natural-number bijection between `{(graphsWithEdges (n + a) m').filter (isIndepSet S ∧ P (comap e))}`
  -- and `⋃_{d ≤ m'} ((graphsWithEdges n d).filter P) ×ˢ (E_rest.powersetCard (m' - d))`!
  norm_cast
  have hcard_eq :
      ((graphsWithEdges (n + a) m').filter (fun G => isIndepSet G S ∧ P (G.comap (fun v => (e v).1)))).card
        = ∑ d ∈ Finset.range (m' + 1), ((graphsWithEdges n d).filter P).card * (E_rest.powersetCard (m' - d)).card := by
    have hsigma : ((Finset.range (m' + 1)).sigma (fun d => ((graphsWithEdges n d).filter P) ×ˢ (E_rest.powersetCard (m' - d)))).card
        = ∑ d ∈ Finset.range (m' + 1), ((graphsWithEdges n d).filter P).card * (E_rest.powersetCard (m' - d)).card := by
      rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun d _ => Finset.card_product _ _
    rw [← hsigma]
    -- Map `G ↦ ⟨(G.comap embV).edgeFinset.card, (G.comap embV, G.edgeFinset ∩ E_rest)⟩`!
    refine Finset.card_bij
      (fun G _ => ⟨(G.comap (fun v => (e v).1)).edgeFinset.card, (G.comap (fun v => (e v).1), G.edgeFinset ∩ E_rest)⟩)
      ?_ ?_ ?_
    · intro G hG
      have hGm : G.edgeFinset.card = m' := (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2
      have hGind : isIndepSet G S := (Finset.mem_filter.mp hG).2.1
      have hGP : P (G.comap (fun v => (e v).1)) := (Finset.mem_filter.mp hG).2.2
      have hpart : G.edgeFinset = (G.comap (fun v => (e v).1)).edgeFinset.map embE ∪ (G.edgeFinset ∩ E_rest) := by
        ext x; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_inter]
        constructor
        · intro hx
          have hxep : x ∈ edgePairs (n + a) := edgeFinset_subset_edgePairs G hx
          have hxnotS : x ∉ indepEdges S := Finset.disjoint_right.mp ((isIndepSet_iff_disjoint_edgeFinset G S).mp hGind) hx
          by_cases hxEin : x ∈ E_in
          · left
            rcases Finset.mem_map.mp hxEin with ⟨y, hy, rfl⟩
            refine ⟨y, ?_, rfl⟩
            induction y using Sym2.ind with
            | _ u v =>
              simp only [SimpleGraph.mem_edgeFinset] at hx ⊢
              exact hx
          · right; exact ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxep, hxnotS⟩, hxEin⟩⟩
        · rintro (⟨y, hy, rfl⟩ | ⟨hx, _⟩)
          · induction y using Sym2.ind with
            | _ u v =>
              simp only [SimpleGraph.mem_edgeFinset] at hy ⊢
              exact hy
          · exact hx
      have hdisj_part : Disjoint ((G.comap (fun v => (e v).1)).edgeFinset.map embE) (G.edgeFinset ∩ E_rest) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 =>
          Finset.disjoint_left.mp hdisj_in_rest (Finset.map_subset_map.mpr (edgeFinset_subset_edgePairs _) hz1) (Finset.mem_inter.mp hz2).2
      have hcard_sum : (G.comap (fun v => (e v).1)).edgeFinset.card + (G.edgeFinset ∩ E_rest).card = m' := by
        have h1 := congrArg Finset.card hpart
        rw [hGm, Finset.card_union_of_disjoint hdisj_part, Finset.card_map] at h1
        exact h1.symm
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨rfl, hGP⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by dsimp only; omega⟩
    · intro G₁ hG₁ G₂ hG₂ heq
      have hG1ind : isIndepSet G₁ S := (Finset.mem_filter.mp hG₁).2.1
      have hG2ind : isIndepSet G₂ S := (Finset.mem_filter.mp hG₂).2.1
      have h2 := eq_of_heq (Sigma.mk.inj heq).2
      have hcomap : G₁.comap (fun v => (e v).1) = G₂.comap (fun v => (e v).1) := congrArg Prod.fst h2
      have hrest : G₁.edgeFinset ∩ E_rest = G₂.edgeFinset ∩ E_rest := congrArg Prod.snd h2
      have hrec : ∀ G : SimpleGraph (Fin (n + a)), isIndepSet G S →
          G.edgeFinset = (G.comap (fun v => (e v).1)).edgeFinset.map embE ∪ (G.edgeFinset ∩ E_rest) := fun G hGind => by
        ext x; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_inter]
        constructor
        · intro hx
          have hxep := edgeFinset_subset_edgePairs G hx
          have hxnotS := Finset.disjoint_right.mp ((isIndepSet_iff_disjoint_edgeFinset G S).mp hGind) hx
          by_cases hxEin : x ∈ E_in
          · left; rcases Finset.mem_map.mp hxEin with ⟨y, _, rfl⟩
            refine ⟨y, ?_, rfl⟩
            induction y using Sym2.ind with
            | _ u v =>
              simp only [SimpleGraph.mem_edgeFinset] at hx ⊢
              exact hx
          · right; exact ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxep, hxnotS⟩, hxEin⟩⟩
        · rintro (⟨y, hy, rfl⟩ | ⟨hx, _⟩)
          · induction y using Sym2.ind with
            | _ u v =>
              simp only [SimpleGraph.mem_edgeFinset] at hy ⊢
              exact hy
          · exact hx
      have hcomap_ef : (G₁.comap (fun v => (e v).1)).edgeFinset = (G₂.comap (fun v => (e v).1)).edgeFinset := by
        ext z; simp only [SimpleGraph.mem_edgeFinset, hcomap]
      exact SimpleGraph.edgeFinset_inj.mp (by rw [hrec G₁ hG1ind, hrec G₂ hG2ind, hcomap_ef, hrest])
    · rintro ⟨d, H, U⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hd_mem, hprod⟩
      rcases Finset.mem_product.mp hprod with ⟨hH, hU⟩
      have hHd : H.edgeFinset.card = d := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2
      have hHP : P H := (Finset.mem_filter.mp hH).2
      obtain ⟨hUR, hUc⟩ := Finset.mem_powersetCard.mp hU
      have hd_le : d ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd_mem)
      let F := H.edgeFinset.map embE ∪ U
      have hFsub : F ⊆ edgePairs (n + a) := Finset.union_subset
        (Finset.Subset.trans (Finset.map_subset_map.mpr (edgeFinset_subset_edgePairs _)) hEin_sub)
        (Finset.Subset.trans hUR (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset))
      have hdisj_F : Disjoint (H.edgeFinset.map embE) U :=
        Finset.disjoint_left.mpr fun z hz1 hz2 =>
          Finset.disjoint_left.mp hdisj_in_rest (Finset.map_subset_map.mpr (edgeFinset_subset_edgePairs _) hz1) (hUR hz2)
      let G := graphOfFinset F
      have hGedges : G.edgeFinset = F := edgeFinset_graphOfFinset hFsub
      have hGcomap : G.comap (fun v => (e v).1) = H := by
        ext u v
        rw [SimpleGraph.comap_adj, ← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,
            ← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hGedges]
        dsimp only [F]; rw [Finset.mem_union, Finset.mem_map]
        constructor
        · rintro (⟨y, hy, hyEq⟩ | hUmem)
          · have hyeq : y = s(u, v) := embE.injective hyEq
            subst hyeq; exact hy
          · by_cases huv : u = v
            · subst huv; exfalso
              have h1 := hFsub (Finset.mem_union_right _ hUmem); rw [mem_edgePairs_iff] at h1; exact h1 rfl
            · exfalso
              have hmemEin : s(embV u, embV v) ∈ E_in := Finset.mem_map.mpr ⟨s(u, v), by simp [mem_edgePairs_iff, huv], rfl⟩
              exact (Finset.mem_sdiff.mp (hUR hUmem)).2 hmemEin
        · intro huv; left; exact ⟨s(u, v), huv, rfl⟩
      have hGrest : G.edgeFinset ∩ E_rest = U := by
        rw [hGedges]; ext z; simp only [F, Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hzR⟩ => h.elim (fun hzM => (Finset.disjoint_left.mp hdisj_in_rest (Finset.map_subset_map.mpr (edgeFinset_subset_edgePairs _) hzM) hzR).elim) id,
          fun hzU => ⟨Or.inr hzU, hUR hzU⟩⟩
      have hGind : isIndepSet G S := by
        rw [isIndepSet_iff_disjoint_edgeFinset, hGedges, Finset.disjoint_union_right]
        refine ⟨Finset.disjoint_of_subset_right (Finset.map_subset_map.mpr (edgeFinset_subset_edgePairs _)) hdisj, ?_⟩
        rw [Finset.disjoint_right]; intro z hzU hzS
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hUR hzU)).1).2 hzS
      refine ⟨G, ?_, ?_⟩
      · simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hGind, hGcomap.symm ▸ hHP⟩
        dsimp only at hUc
        rw [hGedges, Finset.card_union_of_disjoint hdisj_F, Finset.card_map, hHd, hUc]; omega
      · have hcomap_card : (G.comap (fun v => (e v).1)).edgeFinset.card = d := by
          rw [← hHd]; congr 1; ext z; simp only [SimpleGraph.mem_edgeFinset, hGcomap]
        exact Sigma.ext hcomap_card (heq_of_eq (Prod.ext hGcomap hGrest))
  have hfin_eq : ((graphsWithEdges (n + a) m').filter (fun G => isIndepSet G S ∧ P (G.comap (fun v => (e v).1)))).card
      = ∑ d ∈ Finset.range (m' + 1), ((graphsWithEdges n d).filter P).card * (n * a).choose (m' - d) := by
    rw [hcard_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_powersetCard, hErest_card]
  convert hfin_eq using 2
  ext G; simp

/-- Elementary Vandermonde identity: `∑_{d=0}^m C(K, d) * C(B, m - d) = C(K + B, m)`. -/
theorem vandermonde_sum_range (K B m : ℕ) :
    ∑ d ∈ Finset.range (m + 1), K.choose d * B.choose (m - d) = (K + B).choose m := by
  induction B generalizing m with
  | zero =>
    rw [Nat.add_zero]
    rw [Finset.sum_eq_single m]
    · simp
    · intro d hd hne
      have hdle : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have : (0 : ℕ).choose (m - d) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
    · intro hm; exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
  | succ B ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [show K + (B + 1) = (K + B) + 1 by omega, Nat.choose_succ_succ, ← ih m, ← ih (m + 1)]
      have hsplit : ∑ d ∈ Finset.range (m + 2), K.choose d * (B + 1).choose (m + 1 - d)
          = (∑ d ∈ Finset.range (m + 1), K.choose d * (B + 1).choose (m + 1 - d)) + K.choose (m + 1) * 1 := by
        rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right]
      rw [hsplit]
      have hterm : ∀ d ∈ Finset.range (m + 1),
          K.choose d * (B + 1).choose (m + 1 - d)
            = K.choose d * B.choose (m - d) + K.choose d * B.choose (m + 1 - d) := fun d hd => by
        have hdle : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        rw [show m + 1 - d = (m - d) + 1 by omega, Nat.choose_succ_succ, mul_add]
      have hsum2 : ∑ d ∈ Finset.range (m + 2), K.choose d * B.choose (m + 1 - d)
          = (∑ d ∈ Finset.range (m + 1), K.choose d * B.choose (m + 1 - d)) + K.choose (m + 1) * 1 := by
        rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hsum2]
      ring

/-- **Elementary Hypergeometric Tail via Vandermonde Variance (`Var(X_out) ≤ E[X_out]`):**
For `M_tot = K + B` and `m' ≤ M_tot`, under `Hypergeom(K + B, K, m')`, the tail probability
`P(d > D)` (equivalently `X_out = m' - d < m' - D`) satisfies, for every `t > 0` with
`m' * K / (K + B) + t ≤ D`:
`∑_{d : d > D} C(K, d) * C(B, m' - d) / C(K + B, m') ≤ (m' * B / (K + B)) / t^2`. -/
theorem hypergeom_upper_tail_le {K B m' D : ℕ} {t : ℝ}
    (hKB : 0 < K + B) (hm' : m' ≤ K + B) (ht : 0 < t)
    (hD : (m' : ℝ) * (K : ℝ) / ((K + B : ℕ) : ℝ) + t ≤ (D : ℝ)) :
    ∑ d ∈ (Finset.range (m' + 1)).filter (fun d => D < d),
        ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ) / ((K + B).choose m' : ℝ))
      ≤ ((m' : ℝ) * (B : ℝ) / ((K + B : ℕ) : ℝ)) / t ^ 2 := by
  set M := K + B
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hKB
  have hden_pos : (0 : ℝ) < (M.choose m' : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm')
  set μ : ℝ := (m' : ℝ) * (B : ℝ) / (M : ℝ)
  -- Exact normalization `∑_{d ≤ m'} C(K, d) C(B, m' - d) = C(K + B, m')` (Vandermonde):
  have hvand : ∑ d ∈ Finset.range (m' + 1), (K.choose d : ℝ) * (B.choose (m' - d) : ℝ) = (M.choose m' : ℝ) := by
    exact_mod_cast vandermonde_sum_range K B m'
  -- Exact first moment `∑_{d ≤ m'} (m' - d) * C(K, d) * C(B, m' - d) = μ * C(M, m')`:
  have hm1 : ∑ d ∈ Finset.range (m' + 1), ((m' - d : ℕ) : ℝ) * ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ))
      = μ * (M.choose m' : ℝ) := by
    cases B with
    | zero =>
      simp only [μ, Nat.cast_zero, mul_zero, zero_div, zero_mul]
      refine Finset.sum_eq_zero fun d hd => ?_
      by_cases h0 : m' - d = 0
      · simp [h0]
      · have : (0 : ℕ).choose (m' - d) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [this]
    | succ B' =>
      cases m' with
      | zero => simp [μ]
      | succ m0 =>
        have hnat : ∑ d ∈ Finset.range (m0 + 2), (m0 + 1 - d) * (K.choose d * (B' + 1).choose (m0 + 1 - d))
            = (B' + 1) * (K + B').choose m0 := by
          have hterm : ∀ d ∈ Finset.range (m0 + 2),
              (m0 + 1 - d) * (K.choose d * (B' + 1).choose (m0 + 1 - d))
                = if d ≤ m0 then (B' + 1) * (K.choose d * B'.choose (m0 - d)) else 0 := by
            intro d hd
            have hdle : d ≤ m0 + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            split_ifs with hle
            · have hsub : m0 + 1 - d = (m0 - d) + 1 := by omega
              rw [hsub]
              have : ((m0 - d) + 1) * (B' + 1).choose ((m0 - d) + 1) = (B' + 1) * B'.choose (m0 - d) := by
                have := Nat.add_one_mul_choose_eq B' (m0 - d); linarith
              calc ((m0 - d) + 1) * (K.choose d * (B' + 1).choose ((m0 - d) + 1))
                  = K.choose d * (((m0 - d) + 1) * (B' + 1).choose ((m0 - d) + 1)) := by ring
                _ = K.choose d * ((B' + 1) * B'.choose (m0 - d)) := by rw [this]
                _ = (B' + 1) * (K.choose d * B'.choose (m0 - d)) := by ring
            · have heq : d = m0 + 1 := by omega
              subst heq; simp
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
            show (Finset.range (m0 + 2)).filter (fun d => d ≤ m0) = Finset.range (m0 + 1) by ext x; simp; omega,
            ← Finset.mul_sum, vandermonde_sum_range K B' m0]
        have hcast : ∑ d ∈ Finset.range (m0 + 2), ((m0 + 1 - d : ℕ) : ℝ) * ((K.choose d : ℝ) * ((B' + 1).choose (m0 + 1 - d) : ℝ))
            = ((B' + 1 : ℕ) : ℝ) * ((K + B').choose m0 : ℝ) := by exact_mod_cast hnat
        rw [hcast]
        have hrec : ((K + (B' + 1) : ℕ) : ℝ) * ((K + B').choose m0 : ℝ) = ((m0 + 1 : ℕ) : ℝ) * ((K + (B' + 1)).choose (m0 + 1) : ℝ) := by
          have h1 : (K + (B' + 1)) * (K + B').choose m0 = (m0 + 1) * (K + (B' + 1)).choose (m0 + 1) := by
            rw [show K + (B' + 1) = (K + B') + 1 by omega]
            have := Nat.add_one_mul_choose_eq (K + B') m0; linarith
          exact_mod_cast h1
        dsimp only [μ, M]
        have hMne : ((K + (B' + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [div_mul_eq_mul_div, eq_div_iff hMne]
        calc ((B' + 1 : ℕ) : ℝ) * ((K + B').choose m0 : ℝ) * ((K + (B' + 1) : ℕ) : ℝ)
            = ((B' + 1 : ℕ) : ℝ) * (((K + (B' + 1) : ℕ) : ℝ) * ((K + B').choose m0 : ℝ)) := by ring
          _ = ((B' + 1 : ℕ) : ℝ) * (((m0 + 1 : ℕ) : ℝ) * ((K + (B' + 1)).choose (m0 + 1) : ℝ)) := by rw [hrec]
          _ = ((m0 + 1 : ℕ) : ℝ) * ((B' + 1 : ℕ) : ℝ) * ((K + (B' + 1)).choose (m0 + 1) : ℝ) := by ring
  -- Second factorial moment `∑ (m' - d)(m' - d - 1) C(K, d) C(B, m' - d) ≤ μ^2 * C(M, m')`:
  have hm2 : ∑ d ∈ Finset.range (m' + 1),
        ((m' - d : ℕ) : ℝ) * (((m' - d : ℕ) : ℝ) - 1) * ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ))
      ≤ μ ^ 2 * (M.choose m' : ℝ) := by
    by_cases hB2 : B < 2
    · -- When `B ≤ 1`, `B.choose (m' - d) = 0` for `m' - d ≥ 2`, so every term is `0`!
      have hzero : ∑ d ∈ Finset.range (m' + 1),
          ((m' - d : ℕ) : ℝ) * (((m' - d : ℕ) : ℝ) - 1) * ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        by_cases h0 : m' - d = 0
        · simp [h0]
        · by_cases h1 : m' - d = 1
          · simp [h1]
          · have : B.choose (m' - d) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [this]
      rw [hzero]; positivity
    · by_cases hm2' : m' < 2
      · have hzero : ∑ d ∈ Finset.range (m' + 1),
            ((m' - d : ℕ) : ℝ) * (((m' - d : ℕ) : ℝ) - 1) * ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun d _ => ?_
          have : m' - d = 0 ∨ m' - d = 1 := by omega
          rcases this with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hzero]; positivity
      · -- `B ≥ 2` and `m' ≥ 2`: exact Vandermonde gives `B * (B - 1) * (M - 2).choose (m' - 2)`!
        have hnat : ∑ d ∈ Finset.range (m' + 1),
            (m' - d) * (m' - d - 1) * (K.choose d * B.choose (m' - d))
            = B * (B - 1) * (K + (B - 2)).choose (m' - 2) := by
          have hterm : ∀ d ∈ Finset.range (m' + 1),
              (m' - d) * (m' - d - 1) * (K.choose d * B.choose (m' - d))
                = if d ≤ m' - 2 then B * (B - 1) * (K.choose d * (B - 2).choose (m' - 2 - d)) else 0 := by
            intro d hd
            have hdle : d ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            split_ifs with hle
            · have hsub1 : m' - d = (m' - 2 - d) + 2 := by omega
              have hB1sub : B - 1 = (B - 2) + 1 := by omega
              rw [hsub1, show (m' - 2 - d) + 2 - 1 = (m' - 2 - d) + 1 by omega]
              set r := m' - 2 - d
              have hch1 : (r + 2) * B.choose (r + 2) = B * (B - 1).choose (r + 1) := by
                have h := Nat.add_one_mul_choose_eq (B - 1) (r + 1)
                rw [show B - 1 + 1 = B by omega] at h; linarith only [h]
              have hch2 : (r + 1) * (B - 1).choose (r + 1) = (B - 1) * (B - 2).choose r := by
                have h := Nat.add_one_mul_choose_eq (B - 2) r
                rw [show B - 2 + 1 = B - 1 by omega] at h; linarith only [h]
              calc (r + 2) * (r + 1) * (K.choose d * B.choose (r + 2))
                  = K.choose d * ((r + 1) * ((r + 2) * B.choose (r + 2))) := by ring
                _ = K.choose d * ((r + 1) * (B * (B - 1).choose (r + 1))) := by rw [hch1]
                _ = K.choose d * (B * ((r + 1) * (B - 1).choose (r + 1))) := by ring
                _ = K.choose d * (B * ((B - 1) * (B - 2).choose r)) := by rw [hch2]
                _ = B * (B - 1) * (K.choose d * (B - 2).choose r) := by ring
            · have : m' - d = 0 ∨ m' - d = 1 := by omega
              rcases this with h0 | h1
              · simp [h0]
              · simp [h1]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
            show (Finset.range (m' + 1)).filter (fun d => d ≤ m' - 2) = Finset.range (m' - 2 + 1) by ext x; simp; omega,
            ← Finset.mul_sum, vandermonde_sum_range K (B - 2) (m' - 2)]
        have hcast : ∑ d ∈ Finset.range (m' + 1),
              ((m' - d : ℕ) : ℝ) * (((m' - d : ℕ) : ℝ) - 1) * ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ))
            = (B : ℝ) * ((B - 1 : ℕ) : ℝ) * ((M - 2).choose (m' - 2) : ℝ) := by
          have h1 : ∑ d ∈ Finset.range (m' + 1),
                ((m' - d : ℕ) : ℝ) * (((m' - d : ℕ) : ℝ) - 1) * ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ))
              = ((∑ d ∈ Finset.range (m' + 1), (m' - d) * (m' - d - 1) * (K.choose d * B.choose (m' - d)) : ℕ) : ℝ) := by
            push_cast
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases h0 : m' - d = 0
            · simp [h0]
            · rw [Nat.cast_sub (by omega : 1 ≤ m' - d)]; simp
          rw [h1, hnat, show K + (B - 2) = M - 2 by omega]; push_cast; rfl
        rw [hcast]
        -- Exact identity: `M * (M - 1) * (M - 2).choose (m' - 2) = m' * (m' - 1) * M.choose m'`:
        have hrec : (M : ℝ) * ((M - 1 : ℕ) : ℝ) * ((M - 2).choose (m' - 2) : ℝ)
            = (m' : ℝ) * ((m' - 1 : ℕ) : ℝ) * (M.choose m' : ℝ) := by
          have hnat2 : M * (M - 1) * (M - 2).choose (m' - 2) = m' * (m' - 1) * M.choose m' := by
            have h1 : M * (M - 1).choose (m' - 1) = m' * M.choose m' := by
              have h := Nat.add_one_mul_choose_eq (M - 1) (m' - 1)
              rw [show M - 1 + 1 = M by omega, show m' - 1 + 1 = m' by omega] at h; linarith only [h]
            have h2 : (M - 1) * (M - 2).choose (m' - 2) = (m' - 1) * (M - 1).choose (m' - 1) := by
              have h := Nat.add_one_mul_choose_eq (M - 2) (m' - 2)
              rw [show M - 2 + 1 = M - 1 by omega, show m' - 2 + 1 = m' - 1 by omega] at h; linarith only [h]
            calc M * (M - 1) * (M - 2).choose (m' - 2)
                = M * ((M - 1) * (M - 2).choose (m' - 2)) := by ring
              _ = M * ((m' - 1) * (M - 1).choose (m' - 1)) := by rw [h2]
              _ = (m' - 1) * (M * (M - 1).choose (m' - 1)) := by ring
              _ = (m' - 1) * (m' * M.choose m') := by rw [h1]
              _ = m' * (m' - 1) * M.choose m' := by ring
          exact_mod_cast hnat2
        have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hBM : ((B - 1 : ℕ) : ℝ) * (M : ℝ) ≤ (B : ℝ) * ((M - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_sub (by omega : 1 ≤ M)]
          have hle : (B : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show B ≤ M by omega)
          nlinarith only [hle]
        have hm1_le : ((m' - 1 : ℕ) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast Nat.sub_le m' 1
        dsimp only [μ]
        rw [div_pow, mul_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hM_pos)]
        have hmul : (B : ℝ) * ((B - 1 : ℕ) : ℝ) * ((M - 2).choose (m' - 2) : ℝ) * (M : ℝ) ^ 2 * ((M - 1 : ℕ) : ℝ)
            ≤ (m' : ℝ) ^ 2 * (B : ℝ) ^ 2 * (M.choose m' : ℝ) * ((M - 1 : ℕ) : ℝ) := by
          calc _ = (B : ℝ) * (((B - 1 : ℕ) : ℝ) * (M : ℝ)) * ((M : ℝ) * ((M - 1 : ℕ) : ℝ) * ((M - 2).choose (m' - 2) : ℝ)) := by ring
            _ = (B : ℝ) * (((B - 1 : ℕ) : ℝ) * (M : ℝ)) * ((m' : ℝ) * ((m' - 1 : ℕ) : ℝ) * (M.choose m' : ℝ)) := by rw [hrec]
            _ ≤ (B : ℝ) * ((B : ℝ) * ((M - 1 : ℕ) : ℝ)) * ((m' : ℝ) * (m' : ℝ) * (M.choose m' : ℝ)) := by
                exact mul_le_mul (mul_le_mul_of_nonneg_left hBM (Nat.cast_nonneg B))
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1_le (Nat.cast_nonneg m')) (Nat.cast_nonneg _))
                  (by positivity) (by positivity)
            _ = _ := by ring
        nlinarith only [hmul, hM1_pos]
  -- Variance bound: `∑ ((m' - d) - μ)^2 * C(K, d) * C(B, m' - d) ≤ μ * C(M, m')`!
  have hvar : ∑ d ∈ Finset.range (m' + 1),
        (((m' - d : ℕ) : ℝ) - μ) ^ 2 * ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ))
      ≤ μ * (M.choose m' : ℝ) := by
    have hexp : ∑ d ∈ Finset.range (m' + 1),
          (((m' - d : ℕ) : ℝ) - μ) ^ 2 * ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ))
        = (∑ d ∈ Finset.range (m' + 1), ((m' - d : ℕ) : ℝ) * (((m' - d : ℕ) : ℝ) - 1) * ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ)))
          + (1 - 2 * μ) * (∑ d ∈ Finset.range (m' + 1), ((m' - d : ℕ) : ℝ) * ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ)))
          + μ ^ 2 * (∑ d ∈ Finset.range (m' + 1), (K.choose d : ℝ) * (B.choose (m' - d) : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hexp, hm1, hvand]
    nlinarith only [hm2]
  -- Chebyshev: whenever `D < d ≤ m'`, `t ≤ μ - (m' - d)` so `t^2 ≤ ((m' - d) - μ)^2`!
  rw [← Finset.sum_div, le_div_iff₀ (sq_pos_of_pos ht)]
  have hcheb : ∑ d ∈ (Finset.range (m' + 1)).filter (fun d => D < d),
        t ^ 2 * ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ))
      ≤ ∑ d ∈ Finset.range (m' + 1),
        (((m' - d : ℕ) : ℝ) - μ) ^ 2 * ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ)) := by
    calc _ ≤ ∑ d ∈ (Finset.range (m' + 1)).filter (fun d => D < d),
            (((m' - d : ℕ) : ℝ) - μ) ^ 2 * ((K.choose d : ℝ) * (B.choose (m' - d) : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_le : d ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)
          have hDd : (D : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hd).2
          have hμ_eq : (m' : ℝ) - μ = (m' : ℝ) * (K : ℝ) / (M : ℝ) := by
            dsimp only [μ, M]; push_cast
            have hMK : (K : ℝ) + (B : ℝ) ≠ 0 := by exact_mod_cast (show K + B ≠ 0 by omega)
            field_simp [hMK]; ring
          have hdiff : t ≤ μ - ((m' - d : ℕ) : ℝ) := by
            rw [Nat.cast_sub hd_le]; linarith only [hD, hDd, hμ_eq]
          have hsq : t ^ 2 ≤ (((m' - d : ℕ) : ℝ) - μ) ^ 2 := by nlinarith only [hdiff, ht]
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  rw [← Finset.mul_sum] at hcheb
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith only [hcheb, hvar, show (∑ d ∈ (Finset.range (m' + 1)).filter (fun d => D < d),
      (K.choose d : ℝ) * (B.choose (m' - d) : ℝ)) * t ^ 2
      = t ^ 2 * ∑ d ∈ (Finset.range (m' + 1)).filter (fun d => D < d),
      (K.choose d : ℝ) * (B.choose (m' - d) : ℝ) by ring]

/-- **Exact `G(n, m)` Overlap Variance Bound (`Var_{G(n, m)}(I_a) ≤ 2 * μ_a`):**
Identical 2-regime convex-quadratic bound as `gnpVar_indepSetCount_le`, using exact hypergeometric
negative correlation at `ℓ = 0, 1` (`choose_sub_mul_choose_le`) and exact conditional upper bound
`(1 - m / N)^{C(a, 2) - C(ℓ, 2)}` (`choose_sub_sub_le_choose_mul_pow`) for `2 ≤ ℓ ≤ a - 1`! -/
theorem gnmVar_indepSetCount_le {n m a : ℕ}
    (hn : 10000 ≤ n) (ha12 : 12 ≤ a)
    (hm_pos : 0 < m) (hm_half : 2 * m ≤ n.choose 2)
    (ha_rpow : (a : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ))
    (hn_rpow : (10 : ℝ) ^ 4 ≤ (n : ℝ) ^ (1 / 100 : ℝ))
    (hqa_lo : (18 / 10 : ℝ) * Real.log (n : ℝ) ≤ (-Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))) * (a : ℝ))
    (hμ_lo : 1 ≤ gnmExp n m (fun G => (indepSetCount G a : ℝ)))
    (hμ_hi : gnmExp n m (fun G => (indepSetCount G a : ℝ)) ≤ (n : ℝ) ^ (16 / 10 : ℝ)) :
    gnmVar n m (fun G => (indepSetCount G a : ℝ))
      ≤ 2 * gnmExp n m (fun G => (indepSetCount G a : ℝ)) := by
  set N := n.choose 2
  set p_m : ℝ := (m : ℝ) / (N : ℝ)
  set q : ℝ := -Real.log (1 - p_m)
  set μ := gnmExp n m (fun G => (indepSetCount G a : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hN_pos_nat : 0 < N := by
    have : 2 ≤ n := by omega
    exact Nat.choose_pos this
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hpm_pos : 0 < p_m := div_pos (Nat.cast_pos.mpr hm_pos) hN_pos
  have hpm_half : p_m ≤ 1 / 2 := by
    dsimp only [p_m]; rw [div_le_div_iff₀ hN_pos zero_lt_two]
    have : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_half
    linarith only [this]
  have h1p_pos : 0 < 1 - p_m := by linarith only [hpm_half]
  have hq_pos : 0 < q := by dsimp only [q]; linarith [Real.log_neg h1p_pos (by linarith only [hpm_pos])]
  have hq_le1 : q ≤ 1 := by
    dsimp only [q]
    have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (1 - p_m) := Real.log_le_log (by norm_num) (by linarith only [hpm_half])
    rw [one_div, Real.log_inv] at h1; linarith [Real.log_two_lt_d9]
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogn_ge : 8 ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 8 ≤ (n : ℝ) := by
      have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 8
      rw [← Real.exp_natCast_mul] at h2; norm_num at h2
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have := Real.log_le_log (Real.exp_pos 8) h1; rwa [Real.log_exp] at this
  have ha_le_n10 : (a : ℝ) ≤ (n : ℝ) / 10 := by
    have h99 : (10 : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) :=
      le_trans (by norm_num) (le_trans hn_rpow (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    have hsp : (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [ha_rpow, h99, hsp, Real.rpow_pos_of_pos hn_pos (1 / 100 : ℝ)]
  have ha_le_n2 : 2 * a ≤ n := by exact_mod_cast (by linarith only [ha_le_n10, hn_pos] : (2 * a : ℝ) ≤ (n : ℝ))
  have h2a2_le : 2 * a.choose 2 + m ≤ N := by
    have hch_a : 2 * a.choose 2 ≤ a * a := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
      exact Nat.mul_le_mul_left a (Nat.sub_le a 1)
    have ha2_le : 4 * (a * a) ≤ N := by
      have ha_R : 10 * (a : ℝ) ≤ (n : ℝ) := by linarith only [ha_le_n10]
      have hN_R : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
        dsimp only [N]; rw [choose_two_cast]
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hnR]
      exact_mod_cast (show (4 * (a * a) : ℝ) ≤ (N : ℝ) by nlinarith only [ha_R, hN_R])
    omega
  have hμ_eq : μ = (n.choose a : ℝ) * ((N - a.choose 2).choose m : ℝ) / (N.choose m : ℝ) := gnmExp_indepSetCount n m a
  have h1p_exp : ∀ d : ℕ, (1 - p_m) ^ d = Real.exp (-q * (d : ℝ)) := fun d => by
    dsimp only [q]; rw [neg_neg, ← Real.exp_log h1p_pos, ← Real.exp_natCast_mul]; congr 1; rw [Real.log_exp]; ring
  have hNm_pos : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- Step 1: Expand `gnmVar` into overlap sum over `ℓ ∈ [2, a]` (using negative correlation at `ℓ = 0, 1`!):
  have hvar_overlap :
      gnmVar n m (fun G => (indepSetCount G a : ℝ))
        ≤ ∑ ℓ ∈ Finset.Icc 2 a,
            (n.choose a : ℝ) * (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
              * (((N - (2 * a.choose 2 - ℓ.choose 2)).choose m : ℝ) / (N.choose m : ℝ)) := by
    set P_a := (Finset.univ : Finset (Fin n)).powersetCard a
    unfold gnmVar
    rw [gnmCov_eq_exp_mul_sub (by omega)]
    have hE2 : gnmExp n m (fun G => (indepSetCount G a : ℝ) * (indepSetCount G a : ℝ))
        = ∑ S ∈ P_a, ∑ T ∈ P_a, gnmProb n m (fun G => isIndepSet G S ∧ isIndepSet G T) := by
      unfold gnmExp
      have h1 : ∀ G : SimpleGraph (Fin n),
          (indepSetCount G a : ℝ) * (indepSetCount G a : ℝ)
            = ∑ S ∈ P_a, ∑ T ∈ P_a, (if isIndepSet G S ∧ isIndepSet G T then (1 : ℝ) else 0) := fun G => by
        rw [indepSetCount_eq_sum_indicator, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by by_cases h1 : isIndepSet G S <;> by_cases h2 : isIndepSet G T <;> simp [h1, h2]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [gnmProb_eq_exp_indicator]; unfold gnmExp
      congr 1; refine Finset.sum_congr rfl fun G _ => ?_; by_cases h : isIndepSet G S ∧ isIndepSet G T <;> simp [h]
    have hE1 : gnmExp n m (fun G => (indepSetCount G a : ℝ)) * gnmExp n m (fun G => (indepSetCount G a : ℝ))
        = ∑ S ∈ P_a, ∑ T ∈ P_a, gnmProb n m (fun G => isIndepSet G S) * gnmProb n m (fun G => isIndepSet G T) := by
      have hs : gnmExp n m (fun G => (indepSetCount G a : ℝ)) = ∑ S ∈ P_a, gnmProb n m (fun G => isIndepSet G S) := by
        unfold gnmExp; simp_rw [indepSetCount_eq_sum_indicator]; rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun S _ => by rw [gnmProb_eq_exp_indicator]; rfl
      rw [hs, Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => by rw [Finset.mul_sum]
    rw [hE2, hE1, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have hpair_prob : ∀ S ∈ P_a, ∀ T ∈ P_a,
        gnmProb n m (fun G => isIndepSet G S ∧ isIndepSet G T)
          = ((N - (2 * a.choose 2 - (S ∩ T).card.choose 2)).choose m : ℝ) / (N.choose m : ℝ) := by
      intro S hS T hT
      have hSc : S.card = a := (Finset.mem_powersetCard.mp hS).2
      have hTc : T.card = a := (Finset.mem_powersetCard.mp hT).2
      have hprob := gnmProb_sub_edges (n := n) (m := m) (∅ : Finset (Sym2 (Fin n))) (indepEdges S ∪ indepEdges T)
        (Finset.empty_subset _) (Finset.union_subset (indepEdges_subset_edgePairs S) (indepEdges_subset_edgePairs T))
        (Finset.disjoint_empty_left _) (Nat.zero_le m)
      have hiff : ∀ G : SimpleGraph (Fin n),
          (isIndepSet G S ∧ isIndepSet G T) ↔ (∅ ⊆ G.edgeFinset ∧ Disjoint (indepEdges S ∪ indepEdges T) G.edgeFinset) := fun G => by
        rw [isIndepSet_iff_disjoint_edgeFinset, isIndepSet_iff_disjoint_edgeFinset, Finset.disjoint_union_left]; simp
      have hrew : gnmProb n m (fun G => isIndepSet G S ∧ isIndepSet G T)
          = gnmProb n m (fun G => ∅ ⊆ G.edgeFinset ∧ Disjoint (indepEdges S ∪ indepEdges T) G.edgeFinset) := by
        unfold gnmProb; congr 1; exact congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) (by ext G; simp [hiff G])
      rw [hrew, hprob, Finset.card_empty, Nat.sub_zero, Nat.sub_zero]
      congr 3
      have hinter : indepEdges S ∩ indepEdges T = indepEdges (S ∩ T) := by
        ext e; simp only [Finset.mem_inter, mem_indepEdges_iff]
        exact ⟨fun ⟨⟨hd, h1⟩, ⟨_, h2⟩⟩ => ⟨hd, fun w hw => ⟨h1 w hw, h2 w hw⟩⟩,
          fun ⟨hd, h12⟩ => ⟨⟨hd, fun w hw => (h12 w hw).1⟩, ⟨hd, fun w hw => (h12 w hw).2⟩⟩⟩
      have hcu := Finset.card_union_add_card_inter (indepEdges S) (indepEdges T)
      rw [hinter, card_indepEdges, card_indepEdges, card_indepEdges, hSc, hTc] at hcu; omega
    have hterm_le : ∀ S ∈ P_a, ∀ T ∈ P_a,
        gnmProb n m (fun G => isIndepSet G S ∧ isIndepSet G T)
          - gnmProb n m (fun G => isIndepSet G S) * gnmProb n m (fun G => isIndepSet G T)
        ≤ if 2 ≤ (S ∩ T).card then ((N - (2 * a.choose 2 - (S ∩ T).card.choose 2)).choose m : ℝ) / (N.choose m : ℝ) else 0 := by
      intro S hS T hT
      have hSc : S.card = a := (Finset.mem_powersetCard.mp hS).2
      have hTc : T.card = a := (Finset.mem_powersetCard.mp hT).2
      rw [hpair_prob S hS T hT, gnmProb_isIndepSet, gnmProb_isIndepSet, hSc, hTc]
      split_ifs with h2
      · have : 0 ≤ (((N - a.choose 2).choose m : ℝ) / (N.choose m : ℝ)) * (((N - a.choose 2).choose m : ℝ) / (N.choose m : ℝ)) := by positivity
        linarith only [this]
      · have hch0 : (S ∩ T).card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch0, Nat.sub_zero]
        have hsub := choose_sub_mul_choose_le (a := N - a.choose 2) (b := N) (d := a.choose 2) (m := m) (by omega) (Nat.sub_le N _)
        rw [show N - a.choose 2 - a.choose 2 = N - 2 * a.choose 2 by omega] at hsub
        have hdiv : ((N - 2 * a.choose 2).choose m : ℝ) / (N.choose m : ℝ)
            ≤ (((N - a.choose 2).choose m : ℝ) / (N.choose m : ℝ)) * (((N - a.choose 2).choose m : ℝ) / (N.choose m : ℝ)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ hNm_pos (mul_pos hNm_pos hNm_pos)]
          nlinarith only [hsub, hNm_pos]
        linarith only [hdiv]
    refine le_trans (Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun T hT => hterm_le S hS T hT) ?_
    -- Identical fiberwise counting of `|S ∩ T| = ℓ`:
    have hinner : ∀ S ∈ P_a,
        ∑ T ∈ P_a, (if 2 ≤ (S ∩ T).card then ((N - (2 * a.choose 2 - (S ∩ T).card.choose 2)).choose m : ℝ) / (N.choose m : ℝ) else 0)
          = ∑ ℓ ∈ Finset.Icc 2 a, (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
              * (((N - (2 * a.choose 2 - ℓ.choose 2)).choose m : ℝ) / (N.choose m : ℝ)) := by
      intro S hS
      have hSc : S.card = a := (Finset.mem_powersetCard.mp hS).2
      rw [← Finset.sum_filter]
      have hmaps : ∀ T ∈ P_a.filter (fun T => 2 ≤ (S ∩ T).card), (S ∩ T).card ∈ Finset.Icc 2 a := fun T hT =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hT).2, le_trans (Finset.card_le_card Finset.inter_subset_left) hSc.le⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓa : ℓ ≤ a := (Finset.mem_Icc.mp hℓ).2
      rw [Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2], Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_fib :
          ((P_a.filter (fun T => 2 ≤ (S ∩ T).card)).filter (fun T => (S ∩ T).card = ℓ)).card
            = a.choose ℓ * (n - a).choose (a - ℓ) := by
        have hcp : (S.powersetCard ℓ ×ˢ Sᶜ.powersetCard (a - ℓ)).card = a.choose ℓ * (n - a).choose (a - ℓ) := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hSc, Finset.card_compl, Fintype.card_fin, hSc]
        rw [← hcp]
        refine Finset.card_bij (fun T _ => (S ∩ T, T \ S)) ?_ ?_ ?_
        · intro T hT
          have hT1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
          have hTc : T.card = a := (Finset.mem_powersetCard.mp hT1).2
          have hST : (S ∩ T).card = ℓ := (Finset.mem_filter.mp hT).2
          refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hST⟩,
            Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ?_⟩⟩
          have h1 := Finset.card_sdiff_add_card_inter T S; rw [Finset.inter_comm, hST, hTc] at h1
          have hℓa' : ℓ ≤ a := (Finset.mem_Icc.mp hℓ).2
          have h2 : (T \ S).card = a - ℓ := by omega
          exact h2
        · intro T₁ _ T₂ _ heq
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
          have hrec : ∀ T : Finset (Fin n), (S ∩ T) ∪ (T \ S) = T := fun T => by
            ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          rw [← hrec T₁, ← hrec T₂, h1, h2]
        · intro q hq
          rcases Finset.mem_product.mp hq with ⟨hA, hB⟩
          obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.mp hA
          obtain ⟨hBSc, hBc⟩ := Finset.mem_powersetCard.mp hB
          have hdisjAB : Disjoint q.1 q.2 := by
            rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_compl.mp (hBSc hx2)) (hAS hx1)
          have hST : S ∩ (q.1 ∪ q.2) = q.1 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨hxS, h⟩ => h.elim id (fun hx2 => ((Finset.mem_compl.mp (hBSc hx2)) hxS).elim),
              fun hx1 => ⟨hAS hx1, Or.inl hx1⟩⟩
          refine ⟨q.1 ∪ q.2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisjAB, hAc, hBc]; omega⟩, by rw [hST, hAc]; exact (Finset.mem_Icc.mp hℓ).1⟩, by rw [hST, hAc]⟩, Prod.ext hST ?_⟩
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hnot⟩ => h.elim (fun hx1 => (hnot (hAS hx1)).elim) id,
            fun hx2 => ⟨Or.inr hx2, Finset.mem_compl.mp (hBSc hx2)⟩⟩
      exact_mod_cast hcard_fib
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun ℓ _ => by ring)
  refine le_trans hvar_overlap ?_
  -- Step 2: Peel off `ℓ = a` (equals `μ`), and bound each `ℓ ∈ [2, a - 1]` by `μ / a` using `choose_sub_sub_le_choose_mul_pow`!
  have ha_mem : a ∈ Finset.Icc 2 a := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ ha_mem]
  have hterm_a : (n.choose a : ℝ) * (a.choose a : ℝ) * ((n - a).choose (a - a) : ℝ)
      * (((N - (2 * a.choose 2 - a.choose 2)).choose m : ℝ) / (N.choose m : ℝ)) = μ := by
    rw [Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, show 2 * a.choose 2 - a.choose 2 = a.choose 2 by omega, hμ_eq]
    simp [mul_div_assoc]
  rw [hterm_a]
  -- Now compare every `ℓ ∈ [2, a - 1]` to `μ * ((a.choose ℓ) * ((n - a).choose (a - ℓ)) * (1 - p_m)^(a.choose 2 - ℓ.choose 2))`!
  have hrest_le : ∑ ℓ ∈ (Finset.Icc 2 a).erase a,
      (n.choose a : ℝ) * (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
        * (((N - (2 * a.choose 2 - ℓ.choose 2)).choose m : ℝ) / (N.choose m : ℝ)) ≤ μ := by
    have hpt : ∀ ℓ ∈ (Finset.Icc 2 a).erase a,
        (n.choose a : ℝ) * (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
          * (((N - (2 * a.choose 2 - ℓ.choose 2)).choose m : ℝ) / (N.choose m : ℝ)) ≤ μ / (a : ℝ) := by
      intro ℓ hℓ
      have hℓ_ne : ℓ ≠ a := (Finset.mem_erase.mp hℓ).1
      have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp (Finset.mem_erase.mp hℓ).2).1
      have hℓa : ℓ ≤ a - 1 := by have := (Finset.mem_Icc.mp (Finset.mem_erase.mp hℓ).2).2; omega
      have hch_le : ℓ.choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 (by omega)
      have hhyp : ((N - (2 * a.choose 2 - ℓ.choose 2)).choose m : ℝ)
          ≤ ((N - a.choose 2).choose m : ℝ) * (1 - p_m) ^ (a.choose 2 - ℓ.choose 2) := by
        rw [show N - (2 * a.choose 2 - ℓ.choose 2) = N - a.choose 2 - (a.choose 2 - ℓ.choose 2) by omega]
        exact choose_sub_sub_le_choose_mul_pow hN_pos_nat (by omega)
      have hlhs_le : (n.choose a : ℝ) * (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
            * (((N - (2 * a.choose 2 - ℓ.choose 2)).choose m : ℝ) / (N.choose m : ℝ))
          ≤ μ * ((a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ) * (1 - p_m) ^ (a.choose 2 - ℓ.choose 2)) := by
        have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hhyp hNm_pos.le)
          (show 0 ≤ (n.choose a : ℝ) * (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ) by positivity)
        rw [hμ_eq]
        linarith only [h1,
          show (n.choose a : ℝ) * (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ)
                * (((N - a.choose 2).choose m : ℝ) * (1 - p_m) ^ (a.choose 2 - ℓ.choose 2) / (N.choose m : ℝ))
              = (n.choose a : ℝ) * ((N - a.choose 2).choose m : ℝ) / (N.choose m : ℝ)
                * ((a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ) * (1 - p_m) ^ (a.choose 2 - ℓ.choose 2)) by ring]
      refine le_trans hlhs_le ?_
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hμ_lo])
      -- Identical 2-regime split (`2 * ℓ ≤ a` vs `a < 2 * ℓ`) as in `gnpVar_indepSetCount_le`!
      by_cases hhalf : 2 * ℓ ≤ a
      · -- Case 1: `2 ≤ ℓ ≤ a / 2`:
        have hratio_ch : ((n - a).choose (a - ℓ) : ℝ) ≤ (n.choose a : ℝ) * ((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ ℓ := by
          have h1 : (n - a).choose (a - ℓ) ≤ n.choose (a - ℓ) := Nat.choose_le_choose (a - ℓ) (Nat.sub_le n a)
          have h2 : ∀ d : ℕ, d ≤ a → (n.choose (a - d) : ℝ) * ((n - a : ℕ) : ℝ) ^ d ≤ (n.choose a : ℝ) * (a : ℝ) ^ d := by
            intro d hd; induction d with
            | zero => simp
            | succ d ih =>
              have hstep : (n.choose (a - (d + 1)) : ℝ) * ((n - (a - (d + 1)) : ℕ) : ℝ)
                  = (n.choose (a - d) : ℝ) * ((a - d : ℕ) : ℝ) := by
                have hnat : n.choose (a - (d + 1)) * (n - (a - (d + 1))) = n.choose (a - d) * (a - d) := by
                  rw [show a - d = (a - (d + 1)) + 1 by omega]; have := Nat.choose_succ_right_eq n (a - (d + 1)); linarith
                exact_mod_cast hnat
              have hmul1 : (n.choose (a - (d + 1)) : ℝ) * ((n - a : ℕ) : ℝ) ≤ (n.choose (a - d) : ℝ) * (a : ℝ) := by
                calc _ ≤ (n.choose (a - (d + 1)) : ℝ) * ((n - (a - (d + 1)) : ℕ) : ℝ) :=
                        mul_le_mul_of_nonneg_left (by exact_mod_cast (show n - a ≤ n - (a - (d + 1)) by omega)) (Nat.cast_nonneg _)
                  _ = (n.choose (a - d) : ℝ) * ((a - d : ℕ) : ℝ) := hstep
                  _ ≤ (n.choose (a - d) : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le a d) (Nat.cast_nonneg _)
              have hmul2 := mul_le_mul_of_nonneg_right hmul1 (pow_nonneg (Nat.cast_nonneg (n - a)) d)
              have hih := mul_le_mul_of_nonneg_right (ih (by omega)) ha_pos.le
              rw [pow_succ, pow_succ]
              linarith only [hmul2, hih,
                show (n.choose (a - (d + 1)) : ℝ) * (((n - a : ℕ) : ℝ) ^ d * ((n - a : ℕ) : ℝ))
                    = (n.choose (a - (d + 1)) : ℝ) * ((n - a : ℕ) : ℝ) * ((n - a : ℕ) : ℝ) ^ d by ring,
                show (n.choose (a - d) : ℝ) * (a : ℝ) * ((n - a : ℕ) : ℝ) ^ d
                    = (n.choose (a - d) : ℝ) * ((n - a : ℕ) : ℝ) ^ d * (a : ℝ) by ring,
                show (n.choose a : ℝ) * ((a : ℝ) ^ d * (a : ℝ)) = (n.choose a : ℝ) * (a : ℝ) ^ d * (a : ℝ) by ring]
          have hna_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hna_pos ℓ)]
          exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)) (h2 ℓ (by omega))
        have hch_a_le : (a.choose ℓ : ℝ) ≤ (a : ℝ) ^ ℓ :=
          le_trans (choose_le_pow_div_factorial a ℓ) (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos ℓ))
        have hna_ge : (n : ℝ) / 2 ≤ ((n - a : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : a ≤ n)]; linarith only [ha_le_n10, hn_pos]
        have hpow_fac : (a : ℝ) ^ ℓ * ((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ ℓ ≤ (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ := by
          rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ ℓ
          rw [mul_div_assoc', div_le_div_iff₀ (by linarith only [hna_ge, hn_pos]) hn_pos]; nlinarith only [hna_ge, sq_nonneg (a : ℝ)]
        -- Compare `(1 - p_m)^(a.choose 2)` with `((N - a.choose 2).choose m) / (N.choose m)`:
        -- Actually we want `(n.choose a) * (1 - p_m)^(a.choose 2) ≤ 2 * μ`!
        -- Wait: `((N - a.choose 2).choose m) / (N.choose m) ≥ (1 - m / (N - a.choose 2))^(a.choose 2) ≥ (1/2) * (1 - p_m)^(a.choose 2)`!
        have hμ_ge_half_gnp : (n.choose a : ℝ) * (1 - p_m) ^ (a.choose 2) ≤ 2 * μ := by
          have hlb := pow_le_choose_sub_div_choose (N := N) (F := a.choose 2) (m := m) (by omega)
          have hpow_ratio : (1 - p_m) ^ (a.choose 2) ≤ 2 * (1 - (m : ℝ) / ((N - a.choose 2 : ℕ) : ℝ)) ^ (a.choose 2) := by
            have hNF_ge : (N : ℝ) / 2 ≤ ((N - a.choose 2 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega : a.choose 2 ≤ N)]
              have : 2 * (a.choose 2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * a.choose 2 ≤ N by omega)
              linarith only [this]
            have hNF_pos : (0 : ℝ) < ((N - a.choose 2 : ℕ) : ℝ) := by linarith only [hNF_ge, hN_pos]
            have hbase_lb : (1 - p_m) * (1 - 4 * (a.choose 2 : ℝ) / (N : ℝ)) ≤ 1 - (m : ℝ) / ((N - a.choose 2 : ℕ) : ℝ) := by
              have hdiff : (m : ℝ) / ((N - a.choose 2 : ℕ) : ℝ) - p_m
                  = (m : ℝ) * (a.choose 2 : ℝ) / ((N : ℝ) * ((N - a.choose 2 : ℕ) : ℝ)) := by
                dsimp only [p_m]; rw [Nat.cast_sub (by omega : a.choose 2 ≤ N)]
                have hne : (N : ℝ) - (a.choose 2 : ℝ) ≠ 0 := by
                  have := Nat.cast_sub (R := ℝ) (by omega : a.choose 2 ≤ N); linarith only [hNF_pos, this]
                field_simp [hN_pos.ne', hne]; ring
              have hdiff_le : (m : ℝ) / ((N - a.choose 2 : ℕ) : ℝ) - p_m ≤ 2 * (a.choose 2 : ℝ) / (N : ℝ) := by
                rw [hdiff]
                have h1 : (m : ℝ) ≤ (N : ℝ) / 2 := by
                  have h2m : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_half
                  linarith only [h2m]
                have h2 : (N : ℝ) * ((N - a.choose 2 : ℕ) : ℝ) ≥ (N : ℝ) * ((N : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_left hNF_ge hN_pos.le
                rw [div_le_div_iff₀ (mul_pos hN_pos hNF_pos) hN_pos]
                have h3 : (m : ℝ) * (N : ℝ) ≤ 2 * ((N : ℝ) * ((N - a.choose 2 : ℕ) : ℝ)) := by nlinarith only [h1, h2, hN_pos]
                have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) (a.choose 2))
                linarith only [h4, show (m : ℝ) * (a.choose 2 : ℝ) * (N : ℝ) = (m : ℝ) * (N : ℝ) * (a.choose 2 : ℝ) by ring,
                  show 2 * (a.choose 2 : ℝ) * ((N : ℝ) * ((N - a.choose 2 : ℕ) : ℝ))
                    = 2 * ((N : ℝ) * ((N - a.choose 2 : ℕ) : ℝ)) * (a.choose 2 : ℝ) by ring]
              have h1p_ge : 1 / 2 ≤ 1 - p_m := by linarith only [hpm_half]
              have haN_nn : 0 ≤ (a.choose 2 : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
              nlinarith only [hdiff_le, h1p_ge, haN_nn,
                show 4 * (a.choose 2 : ℝ) / (N : ℝ) = 4 * ((a.choose 2 : ℝ) / (N : ℝ)) by ring,
                show 2 * (a.choose 2 : ℝ) / (N : ℝ) = 2 * ((a.choose 2 : ℝ) / (N : ℝ)) by ring]
            have ha4_N : 4 * ((a.choose 2 : ℝ) ^ 2) / (N : ℝ) ≤ 1 / 2 := by
              have ha4 : (a : ℝ) ^ 4 ≤ (n : ℝ) ^ (4 / 100 : ℝ) := by
                have h1 := pow_le_pow_left₀ ha_pos.le ha_rpow 4
                have h2 : ((n : ℝ) ^ (1 / 100 : ℝ)) ^ (4 : ℕ) = (n : ℝ) ^ (4 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
                linarith only [h1, h2]
              have hch_le_a2 : (a.choose 2 : ℝ) ≤ (a : ℝ) ^ 2 := by rw [choose_two_cast]; nlinarith only [ha_pos]
              have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
                dsimp only [N]; rw [choose_two_cast]
                have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                nlinarith only [hnR]
              have hr4_le : 32 * (n : ℝ) ^ (4 / 100 : ℝ) ≤ (n : ℝ) ^ 2 := by
                have h196 : (32 : ℝ) ≤ (n : ℝ) ^ (196 / 100 : ℝ) :=
                  le_trans (by norm_num) (le_trans hn_rpow (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
                have hsp : (n : ℝ) ^ (196 / 100 : ℝ) * (n : ℝ) ^ (4 / 100 : ℝ) = (n : ℝ) ^ 2 := by
                  rw [← Real.rpow_add hn_pos]; norm_num
                nlinarith only [h196, hsp, Real.rpow_pos_of_pos hn_pos (4 / 100 : ℝ)]
              rw [div_le_div_iff₀ hN_pos zero_lt_two]
              have hch2 : (a.choose 2 : ℝ) ^ 2 ≤ (a : ℝ) ^ 4 := by nlinarith only [hch_le_a2, Nat.cast_nonneg (α := ℝ) (a.choose 2)]
              nlinarith only [hch2, ha4, hN_ge, hr4_le]
            have h1sub_nn : 0 ≤ 1 - 4 * (a.choose 2 : ℝ) / (N : ℝ) := by
              have hch1 : (1 : ℝ) ≤ (a.choose 2 : ℝ) := by
                have h2a : 2 ≤ a := by omega
                have h1 : 1 ≤ a.choose 2 := Nat.choose_pos h2a
                exact_mod_cast h1
              have h1 : 4 * (a.choose 2 : ℝ) / (N : ℝ) ≤ 4 * (a.choose 2 : ℝ) ^ 2 / (N : ℝ) :=
                div_le_div_of_nonneg_right (by nlinarith only [hch1]) hN_pos.le
              linarith only [h1, ha4_N]
            have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(4 * (a.choose 2 : ℝ) / (N : ℝ)) by linarith only [h1sub_nn]) (a.choose 2)
            have hpow_ge_half : (1 / 2 : ℝ) ≤ (1 - 4 * (a.choose 2 : ℝ) / (N : ℝ)) ^ (a.choose 2) := by
              have hr1 : 1 + (a.choose 2 : ℝ) * -(4 * (a.choose 2 : ℝ) / (N : ℝ)) = 1 - 4 * (a.choose 2 : ℝ) ^ 2 / (N : ℝ) := by ring
              have hr2 : 1 + -(4 * (a.choose 2 : ℝ) / (N : ℝ)) = 1 - 4 * (a.choose 2 : ℝ) / (N : ℝ) := by ring
              rw [hr1, hr2] at hbern; linarith only [hbern, ha4_N]
            have hp1 := pow_le_pow_left₀ (mul_nonneg h1p_pos.le h1sub_nn) hbase_lb (a.choose 2)
            rw [mul_pow] at hp1
            have hp2 := mul_le_mul_of_nonneg_left hpow_ge_half (pow_nonneg h1p_pos.le (a.choose 2))
            linarith only [hp1, hp2]
          rw [hμ_eq, mul_div_assoc]
          have h1 := mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg (n.choose a))
          have h2 := mul_le_mul_of_nonneg_left hpow_ratio (Nat.cast_nonneg (n.choose a))
          linarith only [h1, h2]
        have h1p_rew : (1 - p_m) ^ (a.choose 2 - ℓ.choose 2) = (1 - p_m) ^ (a.choose 2) * Real.exp (q * (ℓ.choose 2 : ℝ)) := by
          rw [h1p_exp, h1p_exp, ← Real.exp_add, Nat.cast_sub hch_le]; congr 1; ring
        have hbound1 : (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ) * (1 - p_m) ^ (a.choose 2 - ℓ.choose 2)
            ≤ 2 * μ * (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ * Real.exp (q * (ℓ.choose 2 : ℝ)) := by
          rw [h1p_rew]
          have h1 := mul_le_mul hch_a_le hratio_ch (Nat.cast_nonneg _) (by positivity)
          have h2 : (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ) ≤ (n.choose a : ℝ) * (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ := by
            refine le_trans h1 ?_
            have h3 := mul_le_mul_of_nonneg_left hpow_fac (Nat.cast_nonneg (n.choose a))
            linarith only [h3, show (a : ℝ) ^ ℓ * ((n.choose a : ℝ) * ((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ ℓ)
                = (n.choose a : ℝ) * ((a : ℝ) ^ ℓ * ((a : ℝ) / ((n - a : ℕ) : ℝ)) ^ ℓ) by ring]
          have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg h1p_pos.le (a.choose 2)) (Real.exp_pos (q * (ℓ.choose 2 : ℝ))).le)
          have h4 := mul_le_mul_of_nonneg_right hμ_ge_half_gnp
            (mul_nonneg (pow_nonneg (show 0 ≤ 2 * (a : ℝ) ^ 2 / (n : ℝ) by positivity) ℓ)
              (Real.exp_pos (q * (ℓ.choose 2 : ℝ))).le)
          linarith only [h3, h4,
            show (n.choose a : ℝ) * (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ * ((1 - p_m) ^ (a.choose 2) * Real.exp (q * (ℓ.choose 2 : ℝ)))
                = (n.choose a : ℝ) * (1 - p_m) ^ (a.choose 2) * ((2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ * Real.exp (q * (ℓ.choose 2 : ℝ))) by ring,
            show 2 * μ * ((2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ * Real.exp (q * (ℓ.choose 2 : ℝ)))
                = 2 * μ * (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ * Real.exp (q * (ℓ.choose 2 : ℝ)) by ring]
        refine le_trans hbound1 ?_
        -- Identical convex-quadratic log estimate (`2 * μ ≤ n^{1.65}`!):
        have hqa_hi : q * (a : ℝ) ≤ (22 / 10 : ℝ) * Real.log (n : ℝ) := by
          have hμ_ub : μ ≤ (n : ℝ) ^ a * Real.exp (-q * (a.choose 2 : ℝ)) := by
            rw [hμ_eq, mul_div_assoc, ← h1p_exp]
            have hch1 := choose_sub_sub_le_choose_mul_pow (N := N) (F := 0) (D := a.choose 2) (m := m) hN_pos_nat (by omega)
            rw [Nat.sub_zero] at hch1
            have hdiv : ((N - a.choose 2).choose m : ℝ) / (N.choose m : ℝ) ≤ (1 - p_m) ^ (a.choose 2) := by
              rw [div_le_iff₀ hNm_pos]; linarith only [hch1]
            exact mul_le_mul (le_trans (choose_le_pow_div_factorial n a) (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos a))) hdiv (div_nonneg (Nat.cast_nonneg _) hNm_pos.le) (by positivity)
          have hlog := Real.log_le_log zero_lt_one (le_trans hμ_lo hμ_ub)
          rw [Real.log_one, Real.log_mul (pow_pos hn_pos a).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp, choose_two_cast] at hlog
          have ha11 : (11 / 12 : ℝ) * (a : ℝ) ≤ (a : ℝ) - 1 := by
            have ha12R : (12 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha12
            linarith only [ha12R]
          have hqa2 : q * (a : ℝ) * ((11 / 12 : ℝ) * (a : ℝ)) / 2 ≤ (a : ℝ) * Real.log (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left ha11 (mul_nonneg hq_pos.le ha_pos.le)
            linarith only [hlog, this, show q * ((a : ℝ) * ((a : ℝ) - 1) / 2) = q * (a : ℝ) * ((a : ℝ) - 1) / 2 by ring]
          have hqa24 : q * (a : ℝ) * (11 / 24 : ℝ) ≤ Real.log (n : ℝ) := by nlinarith only [hqa2, ha_pos]
          linarith only [hqa24, hlogn_pos]
        have hbase_le : 2 * (a : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (-(95 / 100 : ℝ)) := by
          rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one hn_pos.ne', show -(95 / 100 : ℝ) + 1 = 5 / 100 by norm_num]
          have ha2 : (a : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 100 : ℝ) := by
            have h1 := pow_le_pow_left₀ ha_pos.le ha_rpow 2
            have h2 : ((n : ℝ) ^ (1 / 100 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (2 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            linarith only [h1, h2]
          have h2le : (2 : ℝ) ≤ (n : ℝ) ^ (3 / 100 : ℝ) := le_trans (by norm_num) (le_trans hn_rpow (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          have hsp : (n : ℝ) ^ (3 / 100 : ℝ) * (n : ℝ) ^ (2 / 100 : ℝ) = (n : ℝ) ^ (5 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith only [ha2, h2le, hsp, Real.rpow_pos_of_pos hn_pos (2 / 100 : ℝ)]
        have h2μ_hi : 2 * μ ≤ (n : ℝ) ^ (165 / 100 : ℝ) := by
          have h2le : (2 : ℝ) ≤ (n : ℝ) ^ (5 / 100 : ℝ) := le_trans (by norm_num) (le_trans hn_rpow (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          have hsp : (n : ℝ) ^ (5 / 100 : ℝ) * (n : ℝ) ^ (16 / 10 : ℝ) = (n : ℝ) ^ (165 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith only [hμ_hi, h2le, hsp, Real.rpow_pos_of_pos hn_pos (16 / 10 : ℝ), hμ_lo]
        have hQ_ub : (165 / 100 : ℝ) * Real.log (n : ℝ) + (ℓ : ℝ) * (-(95 / 100 : ℝ) * Real.log (n : ℝ) + q * ((ℓ : ℝ) - 1) / 2)
            ≤ -(5 / 100 : ℝ) * Real.log (n : ℝ) := by
          set A := (95 / 100 : ℝ) * Real.log (n : ℝ)
          have hℓ_lo : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
          have hℓ_hi : (ℓ : ℝ) ≤ (a : ℝ) / 2 := by
            have hR : 2 * (ℓ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hhalf
            linarith only [hR]
          have hQ2 : (2 : ℝ) * (-A + q * ((2 : ℝ) - 1) / 2) ≤ -(175 / 100 : ℝ) * Real.log (n : ℝ) := by dsimp only [A]; linarith only [hq_le1, hlogn_ge]
          have hQa2 : ((a : ℝ) / 2) * (-A + q * ((a : ℝ) / 2 - 1) / 2) ≤ -(175 / 100 : ℝ) * Real.log (n : ℝ) := by
            have hbr : -A + q * ((a : ℝ) / 2 - 1) / 2 ≤ -(4 / 10 : ℝ) * Real.log (n : ℝ) := by dsimp only [A]; nlinarith only [hqa_hi, hq_pos]
            have ha12R : (12 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha12
            have hm := mul_le_mul_of_nonneg_left hbr (show 0 ≤ (a : ℝ) / 2 by positivity)
            nlinarith only [hm, ha12R, hlogn_pos]
          set x := (ℓ : ℝ); set u := (a : ℝ) / 2
          have h2u : (0 : ℝ) < u - 2 := by
            have ha12R : (12 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha12
            dsimp only [u]; linarith only [ha12R]
          have hprod : 0 ≤ (q / 2) * (u - x) * (x - 2) := mul_nonneg (mul_nonneg (by positivity) (by linarith only [hℓ_hi])) (by linarith only [hℓ_lo])
          have hid : (u - 2) * (x * (-A + q * (x - 1) / 2))
              = (u - x) * (2 * (-A + q * (2 - 1) / 2)) + (x - 2) * (u * (-A + q * (u - 1) / 2))
                - (u - 2) * ((q / 2) * (u - x) * (x - 2)) := by ring
          have h1 := mul_le_mul_of_nonneg_left hQ2 (show 0 ≤ u - x by linarith only [hℓ_hi])
          have h2 := mul_le_mul_of_nonneg_left hQa2 (show 0 ≤ x - 2 by linarith only [hℓ_lo])
          have h3 : (u - 2) * (x * (-A + q * (x - 1) / 2)) ≤ (u - 2) * (-(175 / 100 : ℝ) * Real.log (n : ℝ)) := by nlinarith only [hid, h1, h2, hprod, h2u]
          have hconv : x * (-A + q * (x - 1) / 2) ≤ -(175 / 100 : ℝ) * Real.log (n : ℝ) := by nlinarith only [h3, h2u]
          dsimp only [A] at hconv
          linarith only [hconv, hlogn_pos]
        have hexp_all : 2 * μ * (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ * Real.exp (q * (ℓ.choose 2 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 100 : ℝ)) := by
          have hpow_le : (2 * (a : ℝ) ^ 2 / (n : ℝ)) ^ ℓ ≤ Real.exp ((ℓ : ℝ) * (-(95 / 100 : ℝ) * Real.log (n : ℝ))) := by
            calc _ ≤ ((n : ℝ) ^ (-(95 / 100 : ℝ))) ^ ℓ := pow_le_pow_left₀ (by positivity) hbase_le ℓ
              _ = Real.exp ((ℓ : ℝ) * (-(95 / 100 : ℝ) * Real.log (n : ℝ))) := by rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_natCast_mul]; congr 1; ring
          have hμ_exp : 2 * μ ≤ Real.exp ((165 / 100 : ℝ) * Real.log (n : ℝ)) := by
            have h1 := h2μ_hi; rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (165 / 100 : ℝ)] at h1; exact h1
          have hmul1 := mul_le_mul_of_nonneg_right
            (mul_le_mul hμ_exp hpow_le (by positivity) (Real.exp_pos _).le)
            (Real.exp_pos (q * (ℓ.choose 2 : ℝ))).le
          rw [← Real.exp_add, ← Real.exp_add] at hmul1
          refine le_trans hmul1 ?_
          rw [choose_two_cast, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-(5 / 100 : ℝ))]
          refine Real.exp_le_exp.mpr ?_
          linarith only [hQ_ub, show (165 / 100 : ℝ) * Real.log (n : ℝ) + (ℓ : ℝ) * (-(95 / 100 : ℝ) * Real.log (n : ℝ)) + q * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2)
              = (165 / 100 : ℝ) * Real.log (n : ℝ) + (ℓ : ℝ) * (-(95 / 100 : ℝ) * Real.log (n : ℝ) + q * ((ℓ : ℝ) - 1) / 2) by ring]
        refine le_trans hexp_all ?_
        rw [Real.rpow_neg hn_pos.le]
        exact inv_anti₀ ha_pos (le_trans ha_rpow (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      · -- Case 2: `a / 2 < ℓ ≤ a - 1` (verbatim identical to `gnpVar_indepSetCount_le`!):
        push Not at hhalf
        set d : ℕ := a - ℓ
        have hd1 : 1 ≤ d := by omega
        have hd_hi : 2 * d ≤ a := by omega
        have hch_a_le : (a.choose ℓ : ℝ) ≤ (a : ℝ) ^ d := by
          rw [← Nat.choose_symm (by omega : ℓ ≤ a)]
          exact le_trans (choose_le_pow_div_factorial a d) (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos d))
        have hch_na_le : ((n - a).choose (a - ℓ) : ℝ) ≤ (n : ℝ) ^ d :=
          le_trans (by exact_mod_cast Nat.choose_le_choose d (Nat.sub_le n a))
            (le_trans (choose_le_pow_div_factorial n d) (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos d)))
        have han_le : (a : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (101 / 100 : ℝ) := by
          have hsp : (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) = (n : ℝ) ^ (101 / 100 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith only [ha_rpow, hsp, hn_pos]
        have hch_diff : ((a.choose 2 - ℓ.choose 2 : ℕ) : ℝ) = (d : ℝ) * (2 * (a : ℝ) - (d : ℝ) - 1) / 2 := by
          rw [Nat.cast_sub hch_le, choose_two_cast, choose_two_cast]
          have hℓ_eq : (ℓ : ℝ) = (a : ℝ) - (d : ℝ) := by dsimp only [d]; rw [Nat.cast_sub (by omega : ℓ ≤ a)]; ring
          rw [hℓ_eq]; ring
        have hR_ub : (d : ℝ) * ((101 / 100 : ℝ) * Real.log (n : ℝ) - q * (2 * (a : ℝ) - (d : ℝ) - 1) / 2)
            ≤ -(1 / 10 : ℝ) * Real.log (n : ℝ) := by
          set B := (101 / 100 : ℝ) * Real.log (n : ℝ)
          have hd_loR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have hd_hiR : (d : ℝ) ≤ (a : ℝ) / 2 := by
            have hR : 2 * (d : ℝ) ≤ (a : ℝ) := by exact_mod_cast hd_hi
            linarith only [hR]
          have hR1 : (1 : ℝ) * (B - q * (2 * (a : ℝ) - 1 - 1) / 2) ≤ -(5 / 10 : ℝ) * Real.log (n : ℝ) := by dsimp only [B]; linarith only [hqa_lo, hq_le1, hlogn_ge]
          have hRa2 : ((a : ℝ) / 2) * (B - q * (2 * (a : ℝ) - (a : ℝ) / 2 - 1) / 2) ≤ -(5 / 10 : ℝ) * Real.log (n : ℝ) := by
            have hbr : B - q * (2 * (a : ℝ) - (a : ℝ) / 2 - 1) / 2 ≤ -(2 / 10 : ℝ) * Real.log (n : ℝ) := by dsimp only [B]; nlinarith only [hqa_lo, hq_le1, hlogn_ge]
            have ha12R : (12 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha12
            have hm := mul_le_mul_of_nonneg_left hbr (show 0 ≤ (a : ℝ) / 2 by positivity)
            nlinarith only [hm, ha12R, hlogn_pos]
          set x := (d : ℝ); set u := (a : ℝ) / 2
          have h1u : (0 : ℝ) < u - 1 := by
            have ha12R : (12 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha12
            dsimp only [u]; linarith only [ha12R]
          have hprod : 0 ≤ (q / 2) * (u - x) * (x - 1) := mul_nonneg (mul_nonneg (by positivity) (by linarith only [hd_hiR])) (by linarith only [hd_loR])
          have hid : (u - 1) * (x * (B - q * (2 * (a : ℝ) - x - 1) / 2))
              = (u - x) * (1 * (B - q * (2 * (a : ℝ) - 1 - 1) / 2)) + (x - 1) * (u * (B - q * (2 * (a : ℝ) - u - 1) / 2))
                - (u - 1) * ((q / 2) * (u - x) * (x - 1)) := by ring
          have h1 := mul_le_mul_of_nonneg_left hR1 (show 0 ≤ u - x by linarith only [hd_hiR])
          have h2 := mul_le_mul_of_nonneg_left hRa2 (show 0 ≤ x - 1 by linarith only [hd_loR])
          have h3 : (u - 1) * (x * (B - q * (2 * (a : ℝ) - x - 1) / 2)) ≤ (u - 1) * (-(5 / 10 : ℝ) * Real.log (n : ℝ)) := by nlinarith only [hid, h1, h2, hprod, h1u]
          nlinarith only [h3, h1u, hlogn_pos]
        have hbound2 : (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ) * (1 - p_m) ^ (a.choose 2 - ℓ.choose 2) ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
          have hprod : (a.choose ℓ : ℝ) * ((n - a).choose (a - ℓ) : ℝ) ≤ Real.exp ((d : ℝ) * ((101 / 100 : ℝ) * Real.log (n : ℝ))) := by
            calc _ ≤ (a : ℝ) ^ d * (n : ℝ) ^ d := mul_le_mul hch_a_le hch_na_le (Nat.cast_nonneg _) (by positivity)
              _ = ((a : ℝ) * (n : ℝ)) ^ d := (mul_pow _ _ _).symm
              _ ≤ ((n : ℝ) ^ (101 / 100 : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) han_le d
              _ = Real.exp ((d : ℝ) * ((101 / 100 : ℝ) * Real.log (n : ℝ))) := by rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_natCast_mul]; congr 1; ring
          rw [h1p_exp, hch_diff]
          refine le_trans (mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le) ?_
          rw [← Real.exp_add, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-(1 / 10 : ℝ))]
          refine Real.exp_le_exp.mpr ?_
          linarith only [hR_ub, show (d : ℝ) * ((101 / 100 : ℝ) * Real.log (n : ℝ)) + -q * ((d : ℝ) * (2 * (a : ℝ) - (d : ℝ) - 1) / 2)
              = (d : ℝ) * ((101 / 100 : ℝ) * Real.log (n : ℝ) - q * (2 * (a : ℝ) - (d : ℝ) - 1) / 2) by ring]
        refine le_trans hbound2 ?_
        rw [Real.rpow_neg hn_pos.le]
        exact inv_anti₀ ha_pos (le_trans ha_rpow (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    calc ∑ ℓ ∈ (Finset.Icc 2 a).erase a, _
        ≤ ∑ _ℓ ∈ (Finset.Icc 2 a).erase a, (μ / (a : ℝ)) := Finset.sum_le_sum hpt
      _ = (((Finset.Icc 2 a).erase a).card : ℝ) * (μ / (a : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (a : ℝ) * (μ / (a : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (by linarith only [hμ_lo]) ha_pos.le)
          have hc : ((Finset.Icc 2 a).erase a).card ≤ a := by rw [Finset.card_erase_of_mem ha_mem, Nat.card_Icc]; omega
          exact_mod_cast hc
      _ = μ := mul_div_cancel₀ _ ha_pos.ne'
  linarith only [hrest_le]

/-- **One-Step `G(n, m)` Planting Inequality (`Wave 140A §2.7 B8`):**
Combines `G(n + a, m')` Cauchy–Schwarz planting, exact hypergeometric remainder tail, and
frozen-coloring edge addition into a single clean inequality:
`gnmProb n m (χ ≤ t) - √(gnmVar (n + a) m' I_a) / (2 * μ') - tail - E_{G(n, m)}[I_{a+2}] - Δ * F_cap / (C(n, 2) - m - Δ) ≤ gnmProb (n + a) m' (χ ≤ t + 1)`. -/
theorem planting_step_gnm {n a t m m' Δ F_cap : ℕ} {t_dev : ℝ}
    (hm' : m' ≤ (n + a).choose 2 - a.choose 2)
    (hmD : m + Δ ≤ m') (hNF : m + Δ + F_cap < n.choose 2) (hFcap : n * a ≤ 2 * F_cap)
    (ht_pos : 0 < t_dev)
    (hD : (m' : ℝ) * (n.choose 2 : ℝ) / (((n.choose 2 + n * a : ℕ) : ℝ)) + t_dev ≤ ((m + Δ : ℕ) : ℝ))
    (hμ_pos : 0 < gnmExp (n + a) m' (fun G => (indepSetCount G a : ℝ))) :
    gnmProb n m (fun G => G.chromaticNumber ≤ (t : ℕ∞))
      - Real.sqrt (gnmVar (n + a) m' (fun G => (indepSetCount G a : ℝ)))
          / (2 * gnmExp (n + a) m' (fun G => (indepSetCount G a : ℝ)))
      - (((m' : ℝ) * ((n * a : ℕ) : ℝ) / (((n.choose 2 + n * a : ℕ) : ℝ))) / t_dev ^ 2)
      - gnmExp n m (fun G => (indepSetCount G (a + 2) : ℝ))
      - (Δ : ℝ) * (F_cap : ℝ) / ((n.choose 2 - m - Δ : ℕ) : ℝ)
    ≤ gnmProb (n + a) m' (fun G => G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞)) := by
  set P_a := (Finset.univ : Finset (Fin (n + a))).powersetCard a
  set μ' := gnmExp (n + a) m' (fun G => (indepSetCount G a : ℝ))
  set A : SimpleGraph (Fin (n + a)) → Prop := fun G => G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞)
  have hm'_le : m' ≤ (n + a).choose 2 := le_trans hm' (Nat.sub_le _ _)
  have hMtot_eq : (n + a).choose 2 - a.choose 2 = n.choose 2 + n * a := by
    have hch : 2 * (n + a).choose 2 = 2 * n.choose 2 + 2 * a.choose 2 + 2 * (n * a) := by
      rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      cases n <;> cases a <;> simp
      ring
    omega
  have hKB_pos : 0 < n.choose 2 + n * a := by omega
  -- Step 1: For every `S ∈ P_a`, `gnmProb (n+a) m' (isIndepSet S ∧ A) ≥ (((n+a).choose 2 - a.choose 2).choose m' / ((n+a).choose 2).choose m') * (gnmProb n (m + Δ) (χ ≤ t) - tail)`!
  have hprob_S : ∀ S ∈ P_a,
      (((n + a).choose 2 - a.choose 2).choose m' : ℝ) / (((n + a).choose 2).choose m' : ℝ)
        * (gnmProb n (m + Δ) (fun G => G.chromaticNumber ≤ (t : ℕ∞))
            - (((m' : ℝ) * ((n * a : ℕ) : ℝ) / (((n.choose 2 + n * a : ℕ) : ℝ))) / t_dev ^ 2))
      ≤ gnmProb (n + a) m' (fun G => isIndepSet G S ∧ A G) := by
    intro S hS
    have hSc : S.card = a := (Finset.mem_powersetCard.mp hS).2
    have hcompl_card : Fintype.card {v : Fin (n + a) // v ∉ S} = n := by
      have h1 : Fintype.card {v : Fin (n + a) // v ∉ S} = Sᶜ.card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩,
          fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩, fun _ => rfl, fun _ => rfl⟩
      have h2 := Finset.card_compl S; rw [Fintype.card_fin, hSc] at h2; omega
    let e : Fin n ≃ {v : Fin (n + a) // v ∉ S} := (Fintype.equivFinOfCardEq hcompl_card).symm
    have hmono : gnmProb (n + a) m' (fun G => isIndepSet G S ∧ (G.comap (fun v => (e v).1)).chromaticNumber ≤ (t : ℕ∞))
        ≤ gnmProb (n + a) m' (fun G => isIndepSet G S ∧ A G) :=
      gnmProb_mono (n + a) m' fun G ⟨h1, h2⟩ => ⟨h1, chromaticNumber_le_succ_of_indepSet G S e h1 h2⟩
    refine le_trans ?_ hmono
    rw [gnmProb_indepSet_and_comap S hSc e (fun G => G.chromaticNumber ≤ (t : ℕ∞)) hm']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- Split `d ∈ range (m' + 1)` into `d ≤ m + Δ` (where `gnmProb n d (χ ≤ t) ≥ gnmProb n (m + Δ) (χ ≤ t)`) vs `d > m + Δ`!
    set w : ℕ → ℝ := fun d => ((n.choose 2).choose d : ℝ) * ((n * a).choose (m' - d) : ℝ) / (((n + a).choose 2 - a.choose 2).choose m' : ℝ)
    have hw_nn : ∀ d, 0 ≤ w d := fun d => by positivity
    have hw_sum1 : ∑ d ∈ Finset.range (m' + 1), w d = 1 := by
      dsimp only [w]; rw [← Finset.sum_div, hMtot_eq]
      have hvand : ∑ d ∈ Finset.range (m' + 1), (n.choose 2).choose d * (n * a).choose (m' - d) = (n.choose 2 + n * a).choose m' :=
        vandermonde_sum_range (n.choose 2) (n * a) m'
      have hcast : ∑ d ∈ Finset.range (m' + 1), ((n.choose 2).choose d : ℝ) * ((n * a).choose (m' - d) : ℝ)
          = ((n.choose 2 + n * a).choose m' : ℝ) := by exact_mod_cast hvand
      rw [hcast, div_self (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne']
    have hsplit : ∑ d ∈ Finset.range (m' + 1), w d * gnmProb n d (fun G => G.chromaticNumber ≤ (t : ℕ∞))
        ≥ (∑ d ∈ (Finset.range (m' + 1)).filter (fun d => d ≤ m + Δ), w d) * gnmProb n (m + Δ) (fun G => G.chromaticNumber ≤ (t : ℕ∞)) := by
      rw [Finset.sum_mul]
      refine le_trans (Finset.sum_le_sum fun d hd => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ => mul_nonneg (hw_nn d) (gnmProb_nonneg n d _))
      have hd_le : d ≤ m + Δ := (Finset.mem_filter.mp hd).2
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn d)
      exact gnmProb_antitone_edgeCount (fun G => G.chromaticNumber ≤ (t : ℕ∞))
        (fun G₁ G₂ hle h2 => (chromaticNumber_le_iff_colorable_bridge G₁).mpr (colorable_antitone hle ((chromaticNumber_le_iff_colorable_bridge G₂).mp h2)))
        hd_le (by omega)
    have hcomp : ∑ d ∈ (Finset.range (m' + 1)).filter (fun d => d ≤ m + Δ), w d
        = 1 - ∑ d ∈ (Finset.range (m' + 1)).filter (fun d => m + Δ < d), w d := by
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range (m' + 1)) (fun d => d ≤ m + Δ) w
      rw [hw_sum1] at hpart
      have hnot : (Finset.range (m' + 1)).filter (fun d => ¬ d ≤ m + Δ) = (Finset.range (m' + 1)).filter (fun d => m + Δ < d) := by
        ext d; simp [not_le]
      rw [hnot] at hpart; linarith only [hpart]
    have htail : ∑ d ∈ (Finset.range (m' + 1)).filter (fun d => m + Δ < d), w d
        ≤ ((m' : ℝ) * ((n * a : ℕ) : ℝ) / (((n.choose 2 + n * a : ℕ) : ℝ))) / t_dev ^ 2 := by
      dsimp only [w]; rw [hMtot_eq]
      exact hypergeom_upper_tail_le hKB_pos (by omega) ht_pos hD
    have hp_le1 : gnmProb n (m + Δ) (fun G => G.chromaticNumber ≤ (t : ℕ∞)) ≤ 1 := gnmProb_le_one (by omega) _
    have hp_nn : 0 ≤ gnmProb n (m + Δ) (fun G => G.chromaticNumber ≤ (t : ℕ∞)) := gnmProb_nonneg n (m + Δ) _
    have htail_nn : 0 ≤ ∑ d ∈ (Finset.range (m' + 1)).filter (fun d => m + Δ < d), w d := Finset.sum_nonneg fun d _ => hw_nn d
    nlinarith only [hsplit, hcomp, htail, hp_le1, hp_nn, htail_nn]
  -- Step 2: Sum over `S ∈ P_a` and apply `gnmCov_sq_le_var_mul_var`!
  have hE_AI : μ' * (gnmProb n (m + Δ) (fun G => G.chromaticNumber ≤ (t : ℕ∞))
        - (((m' : ℝ) * ((n * a : ℕ) : ℝ) / (((n.choose 2 + n * a : ℕ) : ℝ))) / t_dev ^ 2))
      ≤ gnmExp (n + a) m' (fun G => (indepSetCount G a : ℝ) * (if A G then (1 : ℝ) else 0)) := by
    have hrhs : gnmExp (n + a) m' (fun G => (indepSetCount G a : ℝ) * (if A G then (1 : ℝ) else 0))
        = ∑ S ∈ P_a, gnmProb (n + a) m' (fun G => isIndepSet G S ∧ A G) := by
      unfold gnmExp
      have h1 : ∀ G : SimpleGraph (Fin (n + a)),
          (indepSetCount G a : ℝ) * (if A G then (1 : ℝ) else 0)
            = ∑ S ∈ P_a, if isIndepSet G S ∧ A G then (1 : ℝ) else 0 := fun G => by
        rw [indepSetCount_eq_sum_indicator, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => by by_cases h1 : isIndepSet G S <;> by_cases h2 : A G <;> simp [h1, h2]
      simp_rw [h1]; rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [gnmProb_eq_exp_indicator]; unfold gnmExp
      congr 1; refine Finset.sum_congr rfl fun G _ => ?_; by_cases h : isIndepSet G S ∧ A G <;> simp [h]
    rw [hrhs]
    calc μ' * (gnmProb n (m + Δ) (fun G => G.chromaticNumber ≤ (t : ℕ∞))
            - (((m' : ℝ) * ((n * a : ℕ) : ℝ) / (((n.choose 2 + n * a : ℕ) : ℝ))) / t_dev ^ 2))
        = ∑ _S ∈ P_a, (((n + a).choose 2 - a.choose 2).choose m' : ℝ) / (((n + a).choose 2).choose m' : ℝ)
            * (gnmProb n (m + Δ) (fun G => G.chromaticNumber ≤ (t : ℕ∞))
                - (((m' : ℝ) * ((n * a : ℕ) : ℝ) / (((n.choose 2 + n * a : ℕ) : ℝ))) / t_dev ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          dsimp only [μ']; rw [gnmExp_indepSetCount]; ring
      _ ≤ _ := Finset.sum_le_sum hprob_S
  have hcov : gnmExp (n + a) m' (fun G => (indepSetCount G a : ℝ) * (if A G then (1 : ℝ) else 0))
        - μ' * gnmProb (n + a) m' A
      ≤ Real.sqrt (gnmVar (n + a) m' (fun G => (indepSetCount G a : ℝ))) / 2 := by
    let indA : SimpleGraph (Fin (n + a)) → ℝ := fun G => if A G then (1 : ℝ) else 0
    have hcs := gnmCov_sq_le_var_mul_var hm'_le (fun G => (indepSetCount G a : ℝ)) indA
    have hvarA : gnmVar (n + a) m' indA ≤ 1 / 4 := by
      have hfeq : indA = (fun G => @ite ℝ (A G) (Classical.propDecidable (A G)) 1 0) :=
        funext fun G => by dsimp only [indA]; by_cases h : A G <;> simp [h]
      rw [hfeq]; exact gnmVar_indicator_le_quarter hm'_le A
    have hvarI_nn : 0 ≤ gnmVar (n + a) m' (fun G => (indepSetCount G a : ℝ)) := by
      unfold gnmVar gnmCov gnmExp
      exact div_nonneg (Finset.sum_nonneg fun G _ => mul_self_nonneg _) (Nat.cast_nonneg _)
    have hsq : (gnmCov (n + a) m' (fun G => (indepSetCount G a : ℝ)) indA) ^ 2
        ≤ (Real.sqrt (gnmVar (n + a) m' (fun G => (indepSetCount G a : ℝ))) / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hvarI_nn]
      have hm := mul_le_mul_of_nonneg_left hvarA hvarI_nn
      have h4 : gnmVar (n + a) m' (fun G => (indepSetCount G a : ℝ)) / (2 : ℝ) ^ 2
          = gnmVar (n + a) m' (fun G => (indepSetCount G a : ℝ)) * (1 / 4) := by ring
      rw [h4]
      exact le_trans hcs hm
    have habs := le_of_sq_le_sq hsq (by positivity)
    rw [gnmCov_eq_exp_mul_sub hm'_le] at habs
    have hindA : gnmExp (n + a) m' indA = gnmProb (n + a) m' A := by
      rw [gnmProb_eq_exp_indicator]; unfold gnmExp; congr 1
      refine Finset.sum_congr rfl fun G _ => ?_; dsimp only [indA]; by_cases h : A G <;> simp [h]
    rw [hindA] at habs; exact habs
  have hstep_mD : gnmProb n (m + Δ) (fun G => G.chromaticNumber ≤ (t : ℕ∞))
      - Real.sqrt (gnmVar (n + a) m' (fun G => (indepSetCount G a : ℝ))) / (2 * μ')
      - (((m' : ℝ) * ((n * a : ℕ) : ℝ) / (((n.choose 2 + n * a : ℕ) : ℝ))) / t_dev ^ 2)
    ≤ gnmProb (n + a) m' A := by
    have h1 : μ' * (gnmProb n (m + Δ) (fun G => G.chromaticNumber ≤ (t : ℕ∞))
          - (((m' : ℝ) * ((n * a : ℕ) : ℝ) / (((n.choose 2 + n * a : ℕ) : ℝ))) / t_dev ^ 2)
          - gnmProb (n + a) m' A)
        ≤ Real.sqrt (gnmVar (n + a) m' (fun G => (indepSetCount G a : ℝ))) / 2 := by
      linarith only [hE_AI, hcov]
    have hμ'_pos : 0 < μ' := hμ_pos
    have h2 := div_le_div_of_nonneg_right h1 hμ'_pos.le
    rw [mul_div_cancel_left₀ _ hμ'_pos.ne'] at h2
    have hr : Real.sqrt (gnmVar (n + a) m' (fun G => (indepSetCount G a : ℝ))) / 2 / μ'
        = Real.sqrt (gnmVar (n + a) m' (fun G => (indepSetCount G a : ℝ))) / (2 * μ') := by ring
    linarith only [h2, hr]
  -- Step 3: Frozen-coloring edge addition from `m` to `m + Δ`!
  have hfrozen := gnm_frozen_coloring_add_edges (n := n) (m := m) (Δ := Δ) (t := t) (a := a) (F_cap := F_cap) hNF hFcap
  have hgood_lb : gnmProb n m (fun G => G.chromaticNumber ≤ (t : ℕ∞))
      - gnmExp n m (fun G => (indepSetCount G (a + 2) : ℝ))
      ≤ gnmProb n m (fun G => G.chromaticNumber ≤ (t : ℕ∞) ∧ indepSetCount G (a + 2) = 0) := by
    have hmark := gnmExp_markov (n := n) (m := m) (t := (1 : ℝ)) zero_lt_one
      (fun G => (indepSetCount G (a + 2) : ℝ)) (fun G => Nat.cast_nonneg _)
    rw [div_one] at hmark
    have hsplit : gnmProb n m (fun G => G.chromaticNumber ≤ (t : ℕ∞))
        ≤ gnmProb n m (fun G => G.chromaticNumber ≤ (t : ℕ∞) ∧ indepSetCount G (a + 2) = 0)
          + gnmProb n m (fun G => (1 : ℝ) ≤ (indepSetCount G (a + 2) : ℝ)) := by
      unfold gnmProb; rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      norm_cast
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro G hG
      simp only [Finset.mem_filter, Finset.mem_union] at hG ⊢
      by_cases h0 : indepSetCount G (a + 2) = 0
      · exact Or.inl ⟨hG.1, hG.2, h0⟩
      · exact Or.inr ⟨hG.1, by exact_mod_cast Nat.pos_of_ne_zero h0⟩
    linarith only [hsplit, hmark]
  have hpg_le1 : gnmProb n m (fun G => G.chromaticNumber ≤ (t : ℕ∞) ∧ indepSetCount G (a + 2) = 0) ≤ 1 :=
    gnmProb_le_one (by omega) _
  have hpen_nn : 0 ≤ (Δ : ℝ) * (F_cap : ℝ) / ((n.choose 2 - m - Δ : ℕ) : ℝ) := by positivity
  nlinarith only [hstep_mD, hfrozen, hgood_lb, hpg_le1, hpen_nn]

/-- **Multi-Step `G(n, ⌊p C(n, 2)⌋)` Interval-Step Lemma (`Wave 140A §2.7 B8`):**
If `χ(G(n, m_0))` lies in `[s₁, s₁ + ℓ]` with probability `≥ 1/2 + β`, `χ(G(n + r * a, m_r))` lies
in `[s₂, s₂ + ℓ]` with probability `≥ 1/2 + β`, and the `r`-step cumulative planting / remainder /
frozen-coloring penalty along `n_j = n + j * a` is `< 2 * β`, then **`s₂ ≤ s₁ + ℓ + r`**! -/
theorem interval_step_of_planting_gnm {n a r s₁ s₂ ℓ : ℕ} {p β : ℝ}
    (hβ0 : 0 < β)
    (hstep : ∀ j < r,
      gnmProb (n + j * a) ⌊p * ((n + j * a).choose 2 : ℝ)⌋₊ (fun G => G.chromaticNumber ≤ ((s₁ + ℓ + j : ℕ) : ℕ∞))
        - β / (r : ℝ)
      ≤ gnmProb (n + (j + 1) * a) ⌊p * ((n + (j + 1) * a).choose 2 : ℝ)⌋₊
          (fun G => G.chromaticNumber ≤ ((s₁ + ℓ + (j + 1) : ℕ) : ℕ∞)))
    (hI1 : 1 / 2 + β ≤ gnmProb n ⌊p * (n.choose 2 : ℝ)⌋₊
        (fun G => (s₁ : ℕ∞) ≤ G.chromaticNumber ∧ G.chromaticNumber ≤ ((s₁ + ℓ : ℕ) : ℕ∞)))
    (hI2 : 1 / 2 + β ≤ gnmProb (n + r * a) ⌊p * ((n + r * a).choose 2 : ℝ)⌋₊
        (fun G => (s₂ : ℕ∞) ≤ G.chromaticNumber ∧ G.chromaticNumber ≤ ((s₂ + ℓ : ℕ) : ℕ∞))) :
    s₂ ≤ s₁ + ℓ + r := by
  have hP1 : 1 / 2 + β ≤ gnmProb n ⌊p * (n.choose 2 : ℝ)⌋₊ (fun G => G.chromaticNumber ≤ ((s₁ + ℓ : ℕ) : ℕ∞)) :=
    le_trans hI1 (gnmProb_mono _ _ fun _ h => h.2)
  have hP2 : 1 / 2 + β ≤ gnmProb (n + r * a) ⌊p * ((n + r * a).choose 2 : ℝ)⌋₊ (fun G => (s₂ : ℕ∞) ≤ G.chromaticNumber) :=
    le_trans hI2 (gnmProb_mono _ _ fun _ h => h.1)
  have hchain : ∀ k ≤ r,
      gnmProb n ⌊p * (n.choose 2 : ℝ)⌋₊ (fun G => G.chromaticNumber ≤ ((s₁ + ℓ : ℕ) : ℕ∞))
        - (k : ℝ) * (β / (r : ℝ))
      ≤ gnmProb (n + k * a) ⌊p * ((n + k * a).choose 2 : ℝ)⌋₊ (fun G => G.chromaticNumber ≤ ((s₁ + ℓ + k : ℕ) : ℕ∞)) := by
    intro k hk; induction k with
    | zero =>
      have h0 : n + 0 * a = n := by simp
      simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.add_zero]
      rw [h0]
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      have hcast : ((k + 1 : ℕ) : ℝ) * (β / (r : ℝ)) = (k : ℝ) * (β / (r : ℝ)) + β / (r : ℝ) := by push_cast; ring
      rw [hcast]; linarith only [h1, h2]
  have hfinal := hchain r le_rfl
  have hr_pen : (r : ℝ) * (β / (r : ℝ)) ≤ β := by
    by_cases hr0 : r = 0
    · simp [hr0, hβ0.le]
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr0)]
  have hsum_gt1 : 1 < gnmProb (n + r * a) ⌊p * ((n + r * a).choose 2 : ℝ)⌋₊ (fun G => G.chromaticNumber ≤ ((s₁ + ℓ + r : ℕ) : ℕ∞))
      + gnmProb (n + r * a) ⌊p * ((n + r * a).choose 2 : ℝ)⌋₊ (fun G => (s₂ : ℕ∞) ≤ G.chromaticNumber) := by
    linarith only [hP1, hP2, hfinal, hr_pen, hβ0]
  by_contra hgt; push Not at hgt
  have hdisj : ∀ G : SimpleGraph (Fin (n + r * a)),
      ¬ (G.chromaticNumber ≤ ((s₁ + ℓ + r : ℕ) : ℕ∞) ∧ (s₂ : ℕ∞) ≤ G.chromaticNumber) := fun G ⟨h1, h2⟩ => by
    have hlt : ((s₁ + ℓ + r : ℕ) : ℕ∞) < (s₂ : ℕ∞) := by exact_mod_cast hgt
    exact not_lt_of_ge (le_trans h2 h1) hlt
  have hle1 : gnmProb (n + r * a) ⌊p * ((n + r * a).choose 2 : ℝ)⌋₊ (fun G => G.chromaticNumber ≤ ((s₁ + ℓ + r : ℕ) : ℕ∞))
      + gnmProb (n + r * a) ⌊p * ((n + r * a).choose 2 : ℝ)⌋₊ (fun G => (s₂ : ℕ∞) ≤ G.chromaticNumber) ≤ 1 := by
    set M := ⌊p * ((n + r * a).choose 2 : ℝ)⌋₊
    by_cases hM : M ≤ (n + r * a).choose 2
    · unfold gnmProb
      rw [← add_div, div_le_one (Nat.cast_pos.mpr (Nat.choose_pos hM))]
      norm_cast
      have hcard_u : ((graphsWithEdges (n + r * a) M).filter (fun G => G.chromaticNumber ≤ ((s₁ + ℓ + r : ℕ) : ℕ∞))).card
          + ((graphsWithEdges (n + r * a) M).filter (fun G => (s₂ : ℕ∞) ≤ G.chromaticNumber)).card
          ≤ ((n + r * a).choose 2).choose M := by
        rw [← card_graphsWithEdges (n + r * a) M, ← Finset.card_union_of_disjoint]
        · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        · rw [Finset.disjoint_left]; intro G h1 h2
          exact hdisj G ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
      convert hcard_u using 2
      · congr 1; ext G; simp
      · congr 1; ext G; simp
    · unfold gnmProb
      have hch0 : (((n + r * a).choose 2).choose M : ℝ) = 0 := by exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
      simp [hch0]
  linarith only [hsum_gt1, hle1]

/-! ### Part 3: Finite-Sum Variational First-Moment Curve (`139A §4.1`) -/

/-- Elementary Stirling upper bound: `log (n!) ≤ n log n - n + log n + 1` for all `n ≥ 1`. -/
theorem log_factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      set k := m' + 1
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hih := ih hk1
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hk1_pos.ne' (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
      -- Need `((k + 1) * log(k + 1) - (k + 1) + log(k + 1) + 1) - (k * log k - k + log k + 1) ≥ log(k + 1)`,
      -- i.e. `(k + 1) * (log(k + 1) - log k) ≥ 1`, which follows from `-log(1 - 1/(k + 1)) ≥ 1/(k + 1)`!
      have hlog_step : 1 ≤ ((k + 1 : ℕ) : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk1_pos.ne']; ring
        rw [hsub] at h1
        have h2 : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          linarith only [h1, show -1 / ((k + 1 : ℕ) : ℝ) = -(1 / ((k + 1 : ℕ) : ℝ)) by ring]
        have h3 := mul_le_mul_of_nonneg_left h2 hk1_pos.le
        rwa [mul_one_div_cancel hk1_pos.ne'] at h3
      push_cast at hlog_step ⊢
      linarith only [hih, hlog_step]

/-- Elementary Stirling lower bound: `n log n - n ≤ log (n!)` for all `n ≥ 1`. -/
theorem stirling_le_log_factorial {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      set k := m' + 1
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hih := ih hk1
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hk1_pos.ne' (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
      have hlog_step : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
        rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at h1
        have hsub : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
          push_cast; field_simp [hk_pos.ne']; ring
        rw [hsub] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hk_pos.le
        rwa [mul_one_div_cancel hk_pos.ne'] at h2
      push_cast at hlog_step ⊢
      linarith only [hih, hlog_step]

/-- Elementary convexity upper bound for `f(x) = x log x - x`:
for `x > 0` and `h ≥ 0`, `(x + h) log(x + h) - (x + h) - (x log x - x) ≤ h log x + h^2 / x`. -/
theorem xlogx_sub_le {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    ((x + h) * Real.log (x + h) - (x + h)) - (x * Real.log x - x) ≤ h * Real.log x + h ^ 2 / x := by
  have hxh : 0 < x + h := by linarith only [hx, hh]
  have hlog : Real.log (x + h) - Real.log x ≤ h / x := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hxh hx)
    rw [Real.log_div hxh.ne' hx.ne'] at h1
    have h2 : (x + h) / x - 1 = h / x := by field_simp [hx.ne']; ring
    linarith only [h1, h2]
  have hm1 := mul_le_mul_of_nonneg_left hlog hxh.le
  have hm2 : (x + h) * (h / x) = h + h ^ 2 / x := by field_simp [hx.ne']
  linarith only [hm1, hm2, show (x + h) * (Real.log (x + h) - Real.log x) = (x + h) * Real.log (x + h) - (x + h) * Real.log x by ring]

/-- Elementary convexity lower bound for `f(x) = x log x - x`:
for `x > 0` and `x + h > 0`, `h log x ≤ (x + h) log(x + h) - (x + h) - (x log x - x)`. -/
theorem xlogx_sub_ge {x h : ℝ} (hx : 0 < x) (hxh : 0 < x + h) :
    h * Real.log x ≤ ((x + h) * Real.log (x + h) - (x + h)) - (x * Real.log x - x) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hxh)
  rw [Real.log_div hx.ne' hxh.ne'] at h1
  have hm := mul_le_mul_of_nonneg_left h1 hxh.le
  have h2 : (x + h) * (x / (x + h) - 1) = -h := by field_simp [hxh.ne']; ring
  linarith only [hm, h2, show (x + h) * (Real.log x - Real.log (x + h)) = x * Real.log x + h * Real.log x - (x + h) * Real.log (x + h) by ring]

/-- Finite-sum saddle generating function `A_fin M q u = ∑_{j=0}^M exp(u j - q C(j, 2)) / j!`. -/
noncomputable def A_fin (M : ℕ) (q u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (M + 1), Real.exp (u * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ)

theorem one_le_A_fin (M : ℕ) (q u : ℝ) : 1 ≤ A_fin M q u := by
  unfold A_fin
  have h0 : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
  have hterm : Real.exp (u * ((0 : ℕ) : ℝ) - q * ((0 : ℕ).choose 2 : ℝ)) / ((0 : ℕ).factorial : ℝ) = 1 := by simp
  rw [← hterm]
  exact Finset.single_le_sum (f := fun j : ℕ => Real.exp (u * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ)) (fun j _ => by positivity) h0

theorem A_fin_pos (M : ℕ) (q u : ℝ) : 0 < A_fin M q u :=
  lt_of_lt_of_le zero_lt_one (one_le_A_fin M q u)

theorem continuous_A_fin (M : ℕ) (q : ℝ) : Continuous (fun u => A_fin M q u) := by
  unfold A_fin
  refine Finset.induction_on (Finset.range (M + 1)) continuous_const fun j s hj ih => ?_
  simp only [Finset.sum_insert hj]
  exact ((Real.continuous_exp.comp ((continuous_id.mul continuous_const).sub continuous_const)).div_const _).add ih

/-- Exact derivative of `u ↦ A_fin M q u`. -/
theorem hasDerivAt_A_fin (M : ℕ) (q u : ℝ) :
    HasDerivAt (fun x => A_fin M q x)
      (∑ j ∈ Finset.range (M + 1), (j : ℝ) * (Real.exp (u * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ))) u := by
  unfold A_fin
  have hsum := HasDerivAt.fun_sum (u := Finset.range (M + 1)) (x := u)
    (A := fun j x => Real.exp (x * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ))
    (A' := fun j => (j : ℝ) * (Real.exp (u * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ)))
    fun j _ => by
      have h1 : HasDerivAt (fun x => x * (j : ℝ) - q * (j.choose 2 : ℝ)) (j : ℝ) u := by
        simpa using ((hasDerivAt_id u).mul_const (j : ℝ)).sub_const (q * (j.choose 2 : ℝ))
      have h2 := (h1.exp).div_const (j.factorial : ℝ)
      convert h2 using 1; ring
  exact hsum

/-- Exact finite-sum variational first-moment potential `Phi_fin N q n k`, valid simultaneously for
`G(n, p)` and `G(n, ⌊p C(n, 2)⌋)`! -/
noncomputable def Phi_fin (N : ℕ) (q n k : ℝ) : ℝ :=
  (n * Real.log n - n + Real.log n + 3) - (k * Real.log k - k)
    + sInf ((fun u => k * Real.log (A_fin (2 * N) q u) - u * n) '' Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ)))

/-- Variational first-moment chromatic curve `T_curve N q n` (`139A §4.1`). -/
noncomputable def T_curve (N : ℕ) (q n : ℝ) : ℝ :=
  sSup {k : ℝ | 1 ≤ k ∧ k ≤ n ∧ Phi_fin N q n k ≤ 0}

/-- Exact multinomial-to-generating-function bound: for ANY `n ≤ M`, `k ≥ 1`, `f : ℕ → ℝ` nonnegative,
`∑ σ : Fin n → Fin k, ∏ c : Fin k, f ((colorClassFinset σ c).card) ≤ n! * (∑_{j ≤ M} f j / j!)^k`. -/
theorem sum_colorings_prod_le_factorial_mul_pow {n k M : ℕ} (hnM : n ≤ M)
    (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ σ : Fin n → Fin k, ∏ c : Fin k, f ((colorClassFinset σ c).card)
      ≤ (n.factorial : ℝ) * (∑ j ∈ Finset.range (M + 1), f j / (j.factorial : ℝ)) ^ k := by
  -- Induction on `k`! At `k = 0`: if `n = 0` both sides are `1`; if `n > 0` LHS is `0 ≤ RHS`!
  -- At `k → k + 1`: split `σ : Fin n → Fin (k + 1)` by the subset `S := colorClassFinset σ (Fin.last k)` of size `j ≤ n`!
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n' =>
      have hempty : IsEmpty (Fin (n' + 1) → Fin 0) := ⟨fun σ => Fin.elim0 (σ 0)⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
  | succ k ih =>
    -- Group `σ : Fin n → Fin (k + 1)` by `S := colorClassFinset σ (Fin.last k) ∈ (Finset.univ : Finset (Fin n)).powerset`!
    have hsplit : ∑ σ : Fin n → Fin (k + 1), ∏ c : Fin (k + 1), f ((colorClassFinset σ c).card)
        = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            f S.card * ∑ τ : Fin (n - S.card) → Fin k, ∏ c : Fin k, f ((colorClassFinset τ c).card) := by
      have hmaps : ∀ σ ∈ (Finset.univ : Finset (Fin n → Fin (k + 1))),
          colorClassFinset σ (Fin.last k) ∈ (Finset.univ : Finset (Fin n)).powerset :=
        fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hcompl : Fintype.card {v : Fin n // v ∉ S} = n - S.card := by
        have h1 : Fintype.card {v : Fin n // v ∉ S} = Sᶜ.card := by
          rw [← Fintype.card_coe]; exact Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩,
            fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩, fun _ => rfl, fun _ => rfl⟩
        have h2 := Finset.card_compl S; rw [Fintype.card_fin] at h2; omega
      let e : Fin (n - S.card) ≃ {v : Fin n // v ∉ S} := (Fintype.equivFinOfCardEq hcompl).symm
      rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun σ hσ => fun u => (σ (e u).1).castPred (by
          intro hlast
          have hmem : (e u).1 ∈ colorClassFinset σ (Fin.last k) := by simp [colorClassFinset, hlast]
          rw [(Finset.mem_filter.mp hσ).2] at hmem
          exact (e u).2 hmem))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        have hS1 : colorClassFinset σ₁ (Fin.last k) = S := (Finset.mem_filter.mp hσ₁).2
        have hS2 : colorClassFinset σ₂ (Fin.last k) = S := (Finset.mem_filter.mp hσ₂).2
        ext v
        by_cases hv : v ∈ S
        · have hv1 : v ∈ colorClassFinset σ₁ (Fin.last k) := hS1.symm ▸ hv
          have hv2 : v ∈ colorClassFinset σ₂ (Fin.last k) := hS2.symm ▸ hv
          have h1 : σ₁ v = Fin.last k := (Finset.mem_filter.mp hv1).2
          have h2 : σ₂ v = Fin.last k := (Finset.mem_filter.mp hv2).2
          rw [h1, h2]
        · have hu := congrFun heq (e.symm ⟨v, hv⟩)
          have hcast := congrArg Fin.castSucc hu
          simp only [Equiv.apply_symm_apply, Fin.castSucc_castPred] at hcast
          exact congrArg Fin.val hcast
      · intro τ _
        refine ⟨fun v => if hv : v ∈ S then Fin.last k else (τ (e.symm ⟨v, hv⟩)).castSucc, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          ext v; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hv : v ∈ S
          · simp [hv]
          · simp [hv, (Fin.castSucc_lt_last _).ne]
        · ext u; simp only [Fin.castPred_castSucc, (e u).2, ↓reduceDIte]
          have heu : e.symm ⟨(e u).1, (e u).2⟩ = u := Equiv.symm_apply_apply e u
          exact congrArg Fin.val (congrArg τ heu)
      · intro σ hσ
        have hSσ : colorClassFinset σ (Fin.last k) = S := (Finset.mem_filter.mp hσ).2
        rw [Fin.prod_univ_castSucc, mul_comm]
        congr 1
        · rw [hSσ]
        · refine Finset.prod_congr rfl fun c _ => ?_
          congr 1
          refine Finset.card_bij (fun v hv => e.symm ⟨v, fun hvS => by
            have h1 : σ v = c.castSucc := (Finset.mem_filter.mp hv).2
            have hvL : v ∈ colorClassFinset σ (Fin.last k) := hSσ.symm ▸ hvS
            have h2 : σ v = Fin.last k := (Finset.mem_filter.mp hvL).2
            exact (Fin.castSucc_lt_last c).ne (h1.symm.trans h2)⟩) ?_ ?_ ?_
          · intro v hv
            simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
            have h1 : σ v = c.castSucc := (Finset.mem_filter.mp hv).2
            exact Fin.castSucc_injective k (by rw [Fin.castSucc_castPred, h1])
          · intro v₁ _ v₂ _ heq
            exact congrArg Subtype.val (e.symm.injective heq)
          · intro u hu
            refine ⟨(e u).1, ?_, by simp⟩
            simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            have h1 := congrArg Fin.castSucc hu
            simpa only [Fin.castSucc_castPred] using h1
    rw [hsplit]
    -- Apply `ih` to each `S`, group by `j = S.card ∈ range (n + 1)` (`n.choose j * (n - j)! = n! / j!`), and bound `range (n + 1) ⊆ range (M + 1)`!
    calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            f S.card * ∑ τ : Fin (n - S.card) → Fin k, ∏ c : Fin k, f ((colorClassFinset τ c).card)
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            f S.card * (((n - S.card).factorial : ℝ) * (∑ j ∈ Finset.range (M + 1), f j / (j.factorial : ℝ)) ^ k) :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (ih (by omega)) (hf S.card)
      _ = (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, f S.card * ((n - S.card).factorial : ℝ))
            * (∑ j ∈ Finset.range (M + 1), f j / (j.factorial : ℝ)) ^ k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => by ring
      _ = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (f j * ((n - j).factorial : ℝ)))
            * (∑ j ∈ Finset.range (M + 1), f j / (j.factorial : ℝ)) ^ k := by
          congr 1
          have hmaps : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset, S.card ∈ Finset.range (n + 1) := fun S _ =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.card_le_univ S) (by simp)))
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hcard : (((Finset.univ : Finset (Fin n)).powerset).filter (fun S => S.card = j)).card = n.choose j := by
            have heq : ((Finset.univ : Finset (Fin n)).powerset).filter (fun S => S.card = j) = (Finset.univ : Finset (Fin n)).powersetCard j := by
              ext S; simp [Finset.mem_powersetCard]
            rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2], Finset.sum_const, nsmul_eq_mul, hcard]
      _ = (n.factorial : ℝ) * (∑ j ∈ Finset.range (n + 1), f j / (j.factorial : ℝ))
            * (∑ j ∈ Finset.range (M + 1), f j / (j.factorial : ℝ)) ^ k := by
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hfac : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
          have hjf_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
          rw [mul_div_assoc', eq_div_iff hjf_pos.ne']
          calc (n.choose j : ℝ) * (f j * ((n - j).factorial : ℝ)) * (j.factorial : ℝ)
              = ((n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ)) * f j := by ring
            _ = (n.factorial : ℝ) * f j := by rw [hfac]
      _ ≤ (n.factorial : ℝ) * (∑ j ∈ Finset.range (M + 1), f j / (j.factorial : ℝ))
            * (∑ j ∈ Finset.range (M + 1), f j / (j.factorial : ℝ)) ^ k := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            (pow_nonneg (Finset.sum_nonneg fun j _ => div_nonneg (hf j) (Nat.cast_nonneg _)) k)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => div_nonneg (hf j) (Nat.cast_nonneg _)
      _ = (n.factorial : ℝ) * (∑ j ∈ Finset.range (M + 1), f j / (j.factorial : ℝ)) ^ (k + 1) := by
          rw [pow_succ]; ring

/-- **Universal First-Moment Upper Bound in `G(n, p)`:**
For `1 ≤ k ≤ n ≤ 2 * N` (`2 ≤ N`) and `p ∈ (0, 1)`, `q = -Real.log (1 - p)`,
`gnpProb n p (χ ≤ k) ≤ Real.exp (Phi_fin N q n k)`. -/
theorem gnpProb_chromaticNumber_le_exp_Phi_fin {N n k : ℕ} {p : ℝ}
    (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn2N : n ≤ 2 * N)
    (hp0 : 0 < p) (hp1 : p < 1) :
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞))
      ≤ Real.exp (Phi_fin N (-Real.log (1 - p)) (n : ℝ) (k : ℝ)) := by
  set q : ℝ := -Real.log (1 - p)
  have h1p_pos : 0 < 1 - p := by linarith only [hp1]
  have hlogN_nn : 0 ≤ 4 * Real.log (N : ℝ) := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    linarith only [this]
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ))) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ))).Nonempty := ⟨0, le_rfl, hlogN_nn⟩
  have hcont : Continuous (fun u => (k : ℝ) * Real.log (A_fin (2 * N) q u) - u * (n : ℝ)) :=
    (continuous_const.mul ((continuous_A_fin (2 * N) q).log (fun u => (A_fin_pos (2 * N) q u).ne'))).sub
      (continuous_id.mul continuous_const)
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hsInf_eq : sInf ((fun u => (k : ℝ) * Real.log (A_fin (2 * N) q u) - u * (n : ℝ)) '' Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ)))
      = (k : ℝ) * Real.log (A_fin (2 * N) q u₀) - u₀ * (n : ℝ) :=
    le_antisymm (csInf_le ⟨(k : ℝ) * Real.log (A_fin (2 * N) q u₀) - u₀ * (n : ℝ), fun y ⟨u, hu, hy⟩ => hy ▸ hu₀_min hu⟩ ⟨u₀, hu₀_mem, rfl⟩)
      (le_csInf (hne.image _) fun y ⟨u, hu, hy⟩ => hy ▸ hu₀_min hu)
  refine le_trans (gnpProb_chromaticNumber_le_exp_unordered hp0.le hp1.le hkn) ?_
  have hexp_eq : gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ) / (k.factorial : ℝ))
      = (∑ σ : Fin n → Fin k, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)) / (k.factorial : ℝ) := by
    rw [← gnpExp_card_coloring n k p]
    simp_rw [div_eq_mul_inv, mul_comm _ ((k.factorial : ℝ)⁻¹)]
    rw [gnpExp_mul_const]
  rw [hexp_eq]
  -- Apply `sum_colorings_prod_le_factorial_mul_pow` with `f j := exp(u₀ * j - q * C(j, 2))`!
  have hsum_le : ∑ σ : Fin n → Fin k, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
      ≤ (n.factorial : ℝ) * Real.exp (-u₀ * (n : ℝ)) * (A_fin (2 * N) q u₀) ^ k := by
    have hrew : ∀ σ : Fin n → Fin k,
        (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
          = Real.exp (-u₀ * (n : ℝ)) * ∏ c : Fin k, Real.exp (u₀ * ((colorClassFinset σ c).card : ℝ) - q * ((colorClassFinset σ c).card.choose 2 : ℝ)) := fun σ => by
      rw [← Real.exp_sum, ← Real.exp_add]
      have hsum_cls : ∑ c : Fin k, (colorClassFinset σ c).card = n := by
        have hbi : (Finset.univ : Finset (Fin k)).biUnion (fun c => colorClassFinset σ c) = Finset.univ := by ext v; simp [colorClassFinset]
        have hc := congrArg Finset.card hbi
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hc
        · exact hc
        · intro c₁ _ c₂ _ hne
          change Disjoint (colorClassFinset σ c₁) (colorClassFinset σ c₂)
          rw [Finset.disjoint_left]; intro v hv1 hv2
          exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
      have hsum_cast : (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ)) = (n : ℝ) := by exact_mod_cast hsum_cls
      have h1p_e : (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
          = Real.exp (-q * (∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ))) := by
        dsimp only [q]; rw [neg_neg, ← Real.exp_log h1p_pos, ← Real.exp_natCast_mul]
        congr 1; rw [Real.log_exp]; push_cast; ring
      rw [h1p_e]; congr 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_cast]; ring
    simp_rw [hrew]; rw [← Finset.mul_sum]
    have hbd := sum_colorings_prod_le_factorial_mul_pow (n := n) (k := k) (M := 2 * N) hn2N
      (fun j => Real.exp (u₀ * (j : ℝ) - q * (j.choose 2 : ℝ))) (fun _ => (Real.exp_pos _).le)
    have hmul := mul_le_mul_of_nonneg_left hbd (Real.exp_pos (-u₀ * (n : ℝ))).le
    unfold A_fin; linarith only [hmul,
      show Real.exp (-u₀ * (n : ℝ)) * ((n.factorial : ℝ) * (∑ j ∈ Finset.range (2 * N + 1), Real.exp (u₀ * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ)) ^ k)
          = (n.factorial : ℝ) * Real.exp (-u₀ * (n : ℝ)) * (∑ j ∈ Finset.range (2 * N + 1), Real.exp (u₀ * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ)) ^ k by ring]
  have hfac_k : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfac_n : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  refine le_trans (div_le_div_of_nonneg_right hsum_le hfac_k.le) ?_
  -- Take logs using `log_factorial_le_stirling` and `stirling_le_log_factorial`!
  rw [← Real.exp_log (div_pos (mul_pos (mul_pos hfac_n (Real.exp_pos _)) (pow_pos (A_fin_pos _ _ _) k)) hfac_k)]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_div (mul_pos (mul_pos hfac_n (Real.exp_pos _)) (pow_pos (A_fin_pos _ _ _) k)).ne' hfac_k.ne',
    Real.log_mul (mul_pos hfac_n (Real.exp_pos _)).ne' (pow_pos (A_fin_pos _ _ _) k).ne',
    Real.log_mul hfac_n.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
  unfold Phi_fin; rw [hsInf_eq]
  have hst_n := log_factorial_le_stirling (show 1 ≤ n by omega)
  have hst_k := stirling_le_log_factorial hk1
  linarith only [hst_n, hst_k]

/-- **Universal First-Moment Upper Bound in `G(n, ⌊p C(n, 2)⌋)`:**
For `1 ≤ k ≤ n ≤ 2 * N` (`2 ≤ N`, `2 ≤ n`) and `p ∈ (0, 1 / 2]`, `q = -Real.log (1 - p)`,
`gnmProb n ⌊p C(n, 2)⌋ (χ ≤ k) ≤ Real.exp (Phi_fin N q n k)`. -/
theorem gnmProb_chromaticNumber_le_exp_Phi_fin {N n k : ℕ} {p : ℝ}
    (hN2 : 2 ≤ N) (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn2N : n ≤ 2 * N)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    gnmProb n ⌊p * (n.choose 2 : ℝ)⌋₊ (fun G => G.chromaticNumber ≤ (k : ℕ∞))
      ≤ Real.exp (Phi_fin N (-Real.log (1 - p)) (n : ℝ) (k : ℝ)) := by
  set M := ⌊p * (n.choose 2 : ℝ)⌋₊
  set E_tot := n.choose 2
  set q : ℝ := -Real.log (1 - p)
  have hE_pos_nat : 0 < E_tot := Nat.choose_pos hn2
  have hE_pos : (0 : ℝ) < (E_tot : ℝ) := Nat.cast_pos.mpr hE_pos_nat
  have h1p_pos : 0 < 1 - p := by linarith only [hp1]
  have hM_le : M ≤ E_tot := by
    have h1 : (M : ℝ) ≤ p * (E_tot : ℝ) := Nat.floor_le (by positivity)
    have h2 : p * (E_tot : ℝ) ≤ (E_tot : ℝ) := by nlinarith only [hp1, hE_pos]
    exact_mod_cast le_trans h1 h2
  have hM_ge : p * (E_tot : ℝ) - 1 ≤ (M : ℝ) := by
    have := Nat.lt_floor_add_one (p * (E_tot : ℝ)); linarith only [this]
  have hEm_pos : (0 : ℝ) < (E_tot.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_le)
  -- Compare each coloring's `G(n, M)` probability with `exp(2) * (1 - p)^F`!
  have hprob_le : ∀ σ : Fin n → Fin k,
      ((E_tot - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℝ) / (E_tot.choose M : ℝ)
        ≤ Real.exp 2 * (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
    intro σ
    set F := ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
    have hFE_le : F ≤ E_tot := by
      dsimp only [F, E_tot]; rw [← card_monoEdges, ← card_edgePairs]
      exact Finset.card_le_card (monoEdges_subset_edgePairs σ)
    by_cases hFM : F + M ≤ E_tot
    · have hch := choose_sub_sub_le_choose_mul_pow (N := E_tot) (F := 0) (D := F) (m := M) hE_pos_nat (by omega)
      rw [Nat.sub_zero] at hch
      have hdiv : ((E_tot - F).choose M : ℝ) / (E_tot.choose M : ℝ) ≤ (1 - (M : ℝ) / (E_tot : ℝ)) ^ F := by
        rw [div_le_iff₀ hEm_pos]; linarith only [hch]
      have hbase : 1 - (M : ℝ) / (E_tot : ℝ) ≤ (1 - p) * Real.exp (2 / (E_tot : ℝ)) := by
        have h1 : 1 - (M : ℝ) / (E_tot : ℝ) ≤ (1 - p) + 1 / (E_tot : ℝ) := by
          have : p - 1 / (E_tot : ℝ) ≤ (M : ℝ) / (E_tot : ℝ) := by
            rw [sub_div' hE_pos.ne', div_le_div_iff_of_pos_right hE_pos]; linarith only [hM_ge]
          linarith only [this]
        have h2 : 1 + 2 / (E_tot : ℝ) ≤ Real.exp (2 / (E_tot : ℝ)) := by linarith [Real.add_one_le_exp (2 / (E_tot : ℝ))]
        have h3 : 1 / 2 ≤ 1 - p := by linarith only [hp1]
        have h4 : (1 - p) * (1 + 2 / (E_tot : ℝ)) = (1 - p) + 2 * (1 - p) / (E_tot : ℝ) := by ring
        have h5 : 1 / (E_tot : ℝ) ≤ 2 * (1 - p) / (E_tot : ℝ) := div_le_div_of_nonneg_right (by linarith only [h3]) hE_pos.le
        have h6 := mul_le_mul_of_nonneg_left h2 h1p_pos.le
        linarith only [h1, h4, h5, h6]
      have h1m_nn : 0 ≤ 1 - (M : ℝ) / (E_tot : ℝ) := by
        have : (M : ℝ) / (E_tot : ℝ) ≤ 1 := (div_le_one hE_pos).mpr (by exact_mod_cast hM_le)
        linarith only [this]
      have hpow : (1 - (M : ℝ) / (E_tot : ℝ)) ^ F ≤ (1 - p) ^ F * Real.exp (2 * (F : ℝ) / (E_tot : ℝ)) := by
        have hp := pow_le_pow_left₀ h1m_nn hbase F
        rw [mul_pow, ← Real.exp_natCast_mul] at hp
        simpa only [show (F : ℝ) * (2 / (E_tot : ℝ)) = 2 * (F : ℝ) / (E_tot : ℝ) by ring] using hp
      have hFE : (F : ℝ) ≤ (E_tot : ℝ) := by exact_mod_cast (show F ≤ E_tot by omega)
      have hexp2 : Real.exp (2 * (F : ℝ) / (E_tot : ℝ)) ≤ Real.exp 2 := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_iff₀ hE_pos]; linarith only [hFE]
      have hmul := mul_le_mul_of_nonneg_left hexp2 (pow_nonneg h1p_pos.le F)
      linarith only [hdiv, hpow, hmul,
        show (1 - p) ^ F * Real.exp 2 = Real.exp 2 * (1 - p) ^ F by ring]
    · have hch0 : ((E_tot - F).choose M : ℝ) = 0 := by exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
      rw [hch0, zero_div]; positivity
  -- Now follow `gnpProb_chromaticNumber_le_exp_Phi_fin` using the `+ 2` headroom already inside `Phi_fin`!
  have hlogN_nn : 0 ≤ 4 * Real.log (N : ℝ) := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    linarith only [this]
  have hcont : Continuous (fun u => (k : ℝ) * Real.log (A_fin (2 * N) q u) - u * (n : ℝ)) :=
    (continuous_const.mul ((continuous_A_fin (2 * N) q).log (fun u => (A_fin_pos (2 * N) q u).ne'))).sub
      (continuous_id.mul continuous_const)
  have hU_ne : (Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ))).Nonempty := ⟨0, le_rfl, hlogN_nn⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn hU_ne hcont.continuousOn
  have hsInf_eq : sInf ((fun u => (k : ℝ) * Real.log (A_fin (2 * N) q u) - u * (n : ℝ)) '' Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ)))
      = (k : ℝ) * Real.log (A_fin (2 * N) q u₀) - u₀ * (n : ℝ) :=
    le_antisymm (csInf_le ⟨(k : ℝ) * Real.log (A_fin (2 * N) q u₀) - u₀ * (n : ℝ), fun y ⟨u, hu, hy⟩ => hy ▸ hu₀_min hu⟩ ⟨u₀, hu₀_mem, rfl⟩)
      (le_csInf (hU_ne.image _) fun y ⟨u, hu, hy⟩ => hy ▸ hu₀_min hu)
  refine le_trans (gnmProb_chromaticNumber_le_exp_unordered (n := n) (m := M) hkn) ?_
  have hexp_eq : gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ) / (k.factorial : ℝ))
      = (∑ σ : Fin n → Fin k, ((E_tot - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℝ) / (E_tot.choose M : ℝ))
          / (k.factorial : ℝ) := by
    rw [← gnmExp_card_coloring n M k]
    unfold gnmExp; rw [← Finset.sum_div, div_right_comm]
  rw [hexp_eq]
  have hfac_k : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfac_n : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsum1 : ∑ σ : Fin n → Fin k, ((E_tot - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℝ) / (E_tot.choose M : ℝ)
      ≤ Real.exp 2 * ∑ σ : Fin n → Fin k, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun σ _ => hprob_le σ
  have hsum2 : ∑ σ : Fin n → Fin k, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
      ≤ (n.factorial : ℝ) * Real.exp (-u₀ * (n : ℝ)) * (A_fin (2 * N) q u₀) ^ k := by
    have hrew : ∀ σ : Fin n → Fin k,
        (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
          = Real.exp (-u₀ * (n : ℝ)) * ∏ c : Fin k, Real.exp (u₀ * ((colorClassFinset σ c).card : ℝ) - q * ((colorClassFinset σ c).card.choose 2 : ℝ)) := fun σ => by
      rw [← Real.exp_sum, ← Real.exp_add]
      have hsum_cls : ∑ c : Fin k, (colorClassFinset σ c).card = n := by
        have hbi : (Finset.univ : Finset (Fin k)).biUnion (fun c => colorClassFinset σ c) = Finset.univ := by ext v; simp [colorClassFinset]
        have hc := congrArg Finset.card hbi
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hc
        · exact hc
        · intro c₁ _ c₂ _ hne
          change Disjoint (colorClassFinset σ c₁) (colorClassFinset σ c₂)
          rw [Finset.disjoint_left]; intro v hv1 hv2
          exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
      have hsum_cast : (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ)) = (n : ℝ) := by exact_mod_cast hsum_cls
      have h1p_e : (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
          = Real.exp (-q * (∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ))) := by
        dsimp only [q]; rw [neg_neg, ← Real.exp_log h1p_pos, ← Real.exp_natCast_mul]
        congr 1; rw [Real.log_exp]; push_cast; ring
      rw [h1p_e]; congr 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_cast]; ring
    simp_rw [hrew]; rw [← Finset.mul_sum]
    have hbd := sum_colorings_prod_le_factorial_mul_pow (n := n) (k := k) (M := 2 * N) hn2N
      (fun j => Real.exp (u₀ * (j : ℝ) - q * (j.choose 2 : ℝ))) (fun _ => (Real.exp_pos _).le)
    have hmul := mul_le_mul_of_nonneg_left hbd (Real.exp_pos (-u₀ * (n : ℝ))).le
    unfold A_fin; linarith only [hmul,
      show Real.exp (-u₀ * (n : ℝ)) * ((n.factorial : ℝ) * (∑ j ∈ Finset.range (2 * N + 1), Real.exp (u₀ * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ)) ^ k)
          = (n.factorial : ℝ) * Real.exp (-u₀ * (n : ℝ)) * (∑ j ∈ Finset.range (2 * N + 1), Real.exp (u₀ * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ)) ^ k by ring]
  have hcomb : ∑ σ : Fin n → Fin k, ((E_tot - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose M : ℝ) / (E_tot.choose M : ℝ)
      ≤ Real.exp 2 * ((n.factorial : ℝ) * Real.exp (-u₀ * (n : ℝ)) * (A_fin (2 * N) q u₀) ^ k) :=
    le_trans hsum1 (mul_le_mul_of_nonneg_left hsum2 (Real.exp_pos 2).le)
  refine le_trans (div_le_div_of_nonneg_right hcomb hfac_k.le) ?_
  have hnum_pos : 0 < Real.exp 2 * ((n.factorial : ℝ) * Real.exp (-u₀ * (n : ℝ)) * (A_fin (2 * N) q u₀) ^ k) := by
    exact mul_pos (Real.exp_pos 2) (mul_pos (mul_pos hfac_n (Real.exp_pos _)) (pow_pos (A_fin_pos _ _ _) k))
  rw [← Real.exp_log (div_pos hnum_pos hfac_k)]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_div hnum_pos.ne' hfac_k.ne', Real.log_mul (Real.exp_pos 2).ne' (mul_pos (mul_pos hfac_n (Real.exp_pos _)) (pow_pos (A_fin_pos _ _ _) k)).ne',
    Real.log_exp, Real.log_mul (mul_pos hfac_n (Real.exp_pos _)).ne' (pow_pos (A_fin_pos _ _ _) k).ne',
    Real.log_mul hfac_n.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
  unfold Phi_fin; rw [hsInf_eq]
  have hst_n := log_factorial_le_stirling (show 1 ≤ n by omega)
  have hst_k := stirling_le_log_factorial hk1
  linarith only [hst_n, hst_k]

/-- Continuity of `k ↦ Phi_fin N q n k` on `(0, ∞)` (via Lipschitz bound on the compact infimum). -/
theorem continuousOn_Phi_fin (N : ℕ) (hN2 : 2 ≤ N) (q n : ℝ) :
    ContinuousOn (fun k => Phi_fin N q n k) (Set.Ioi (0 : ℝ)) := by
  have hlogN_nn : 0 ≤ 4 * Real.log (N : ℝ) := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    linarith only [this]
  set U := Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ))
  have hU_comp : IsCompact U := isCompact_Icc
  have hU_ne : U.Nonempty := ⟨0, le_rfl, hlogN_nn⟩
  -- Bound `0 ≤ Real.log (A_fin (2 * N) q u) ≤ M` on `U`!
  have hlogA_cont : Continuous (fun u => Real.log (A_fin (2 * N) q u)) :=
    (continuous_A_fin (2 * N) q).log (fun u => (A_fin_pos (2 * N) q u).ne')
  obtain ⟨u_max, _, hu_max⟩ := hU_comp.exists_isMaxOn hU_ne hlogA_cont.continuousOn
  set M := Real.log (A_fin (2 * N) q u_max)
  have hM_nn : 0 ≤ M := Real.log_nonneg (one_le_A_fin (2 * N) q u_max)
  have hlogA_le : ∀ u ∈ U, 0 ≤ Real.log (A_fin (2 * N) q u) ∧ Real.log (A_fin (2 * N) q u) ≤ M := fun u hu =>
    ⟨Real.log_nonneg (one_le_A_fin (2 * N) q u), hu_max hu⟩
  -- `g(k) := sInf ((fun u => k * log A(u) - u * n) '' U)` is `M`-Lipschitz on `ℝ`!
  have hg_lip : Continuous (fun k : ℝ => sInf ((fun u => k * Real.log (A_fin (2 * N) q u) - u * n) '' U)) := by
    refine Metric.continuous_iff.mpr fun k ε hε => ⟨ε / (M + 1), by positivity, fun k' hk' => ?_⟩
    rw [Real.dist_eq] at hk' ⊢
    have hbd : ∀ a b : ℝ,
        sInf ((fun u => a * Real.log (A_fin (2 * N) q u) - u * n) '' U)
          - sInf ((fun u => b * Real.log (A_fin (2 * N) q u) - u * n) '' U)
        ≤ |a - b| * M := by
      intro a b
      have hcb : Continuous (fun u => b * Real.log (A_fin (2 * N) q u) - u * n) :=
        (continuous_const.mul hlogA_cont).sub (continuous_id.mul continuous_const)
      have hca : Continuous (fun u => a * Real.log (A_fin (2 * N) q u) - u * n) :=
        (continuous_const.mul hlogA_cont).sub (continuous_id.mul continuous_const)
      obtain ⟨ub, hub_mem, hub_min⟩ := hU_comp.exists_isMinOn hU_ne hcb.continuousOn
      obtain ⟨ua, hua_mem, hua_min⟩ := hU_comp.exists_isMinOn hU_ne hca.continuousOn
      have hsb : sInf ((fun u => b * Real.log (A_fin (2 * N) q u) - u * n) '' U)
          = b * Real.log (A_fin (2 * N) q ub) - ub * n :=
        le_antisymm (csInf_le ⟨_, fun y ⟨u, hu, hy⟩ => by rw [← hy]; exact hub_min hu⟩ ⟨ub, hub_mem, rfl⟩)
          (le_csInf (hU_ne.image _) fun y ⟨u, hu, hy⟩ => by rw [← hy]; exact hub_min hu)
      have hsa : sInf ((fun u => a * Real.log (A_fin (2 * N) q u) - u * n) '' U)
          ≤ a * Real.log (A_fin (2 * N) q ub) - ub * n :=
        csInf_le ⟨_, fun y ⟨u, hu, hy⟩ => by rw [← hy]; exact hua_min hu⟩ ⟨ub, hub_mem, rfl⟩
      have h1 : (a - b) * Real.log (A_fin (2 * N) q ub) ≤ |a - b| * M :=
        le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hlogA_le ub hub_mem).1)
          (mul_le_mul_of_nonneg_left (hlogA_le ub hub_mem).2 (abs_nonneg _))
      linarith only [hsb, hsa, h1,
        show (a * Real.log (A_fin (2 * N) q ub) - ub * n) - (b * Real.log (A_fin (2 * N) q ub) - ub * n)
            = (a - b) * Real.log (A_fin (2 * N) q ub) by ring]
    have h1 := hbd k' k
    have h2 := hbd k k'
    rw [abs_sub_comm] at h2
    have h3 : |k' - k| * M < ε := by
      have hMlt : M < M + 1 := by linarith only [hM_nn]
      have hle : |k' - k| * M ≤ |k' - k| * (M + 1) := mul_le_mul_of_nonneg_left hMlt.le (abs_nonneg _)
      have hlt : |k' - k| * (M + 1) < ε := (lt_div_iff₀ (by positivity : (0 : ℝ) < M + 1)).mp hk'
      linarith only [hle, hlt]
    exact abs_lt.mpr ⟨by linarith only [h2, h3], by linarith only [h1, h3]⟩
  unfold Phi_fin
  refine ContinuousOn.add (ContinuousOn.sub continuousOn_const ?_) hg_lip.continuousOn
  exact (continuousOn_id.mul (Real.continuousOn_log.mono fun k hk => ne_of_gt hk)).sub continuousOn_id

/-- **Mode & Tail Concentration of the Tilted Weights `w_j(u) = exp(u j - q C(j, 2)) / j!`:**
If `u > 0`, `q ∈ (0, 1]`, `M ≥ 1`, and the tilted mean `s := (∑_{j ≤ M} j * w_j(u)) / A_fin M q u`
satisfies `100 / q ≤ s` and `s + 2000 / √q ≤ M`, then letting `j_*` be the mode maximizing `w_j(u)`
over `0 ≤ j ≤ M`:
1. `q * (j_* - 1) + log j_* ≤ u ≤ q * j_* + log (j_* + 1)` (when `1 ≤ j_* < M`),
2. `|s - j_*| ≤ 250 / √q`,
3. `A_fin M q u ≤ (600 / √q) * w_{j_*}(u)`. -/
theorem tilted_weights_mode_concentration {M : ℕ} {q u : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hu0 : 0 < u)
    (hs_lo : 100 ≤ q * ((∑ j ∈ Finset.range (M + 1), (j : ℝ) * (Real.exp (u * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ))) / A_fin M q u))
    (hs_hi : ((∑ j ∈ Finset.range (M + 1), (j : ℝ) * (Real.exp (u * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ))) / A_fin M q u) + 100 / Real.sqrt q ≤ (M : ℝ) - 10) :
    let w : ℕ → ℝ := fun j => Real.exp (u * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ)
    let s : ℝ := (∑ j ∈ Finset.range (M + 1), (j : ℝ) * w j) / A_fin M q u
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧ j₀ + 1 ≤ M ∧
      q * ((j₀ : ℝ) - 1) + Real.log (j₀ : ℝ) ≤ u ∧
      u ≤ q * (j₀ : ℝ) + Real.log ((j₀ : ℝ) + 1) ∧
      |s - (j₀ : ℝ)| ≤ 250 / Real.sqrt q ∧
      A_fin M q u ≤ (600 / Real.sqrt q) * w j₀ := by
  intro w s
  have hw_pos : ∀ j, 0 < w j := fun j => by dsimp only [w]; positivity
  have hA_eq : A_fin M q u = ∑ j ∈ Finset.range (M + 1), w j := rfl
  have hA_pos : 0 < A_fin M q u := A_fin_pos M q u
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq_le1 : Real.sqrt q ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq1
  -- Log-ratio `φ(j) := log(w(j + 1) / w(j)) = u - q * j - log(j + 1)` is strictly decreasing with step `≥ q`:
  have hratio : ∀ j : ℕ, w (j + 1) = w j * Real.exp (u - q * (j : ℝ) - Real.log ((j : ℝ) + 1)) := fun j => by
    dsimp only [w]
    have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
    have hch : ((j + 1).choose 2 : ℝ) = (j.choose 2 : ℝ) + (j : ℝ) := by
      rw [choose_two_cast, choose_two_cast]; push_cast; ring
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [hfac, hch]
    conv_rhs => rhs; rw [Real.exp_sub, Real.exp_log hj1_pos]
    have hmul : (Real.exp (u * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ))
        * (Real.exp (u - q * (j : ℝ)) / ((j : ℝ) + 1))
        = Real.exp (u * ((j + 1 : ℕ) : ℝ) - q * ((j.choose 2 : ℝ) + (j : ℝ))) / (((j : ℝ) + 1) * (j.factorial : ℝ)) := by
      rw [div_mul_div_comm, ← Real.exp_add, mul_comm (j.factorial : ℝ)]
      congr 2; push_cast; ring
    exact hmul.symm
  -- Pick `j₀ ∈ Finset.range (M + 1)` maximizing `w j`!
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image (Finset.range (M + 1)) w (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M))
  have hj₀_leM : j₀ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem)
  -- Helper: Gaussian decay away from `j₀` in BOTH directions!
  have hdecay_right : ∀ d : ℕ, j₀ + d ≤ M → w (j₀ + d) ≤ w j₀ * Real.exp (-q * (d.choose 2 : ℝ)) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega)
      have hstep : w (j₀ + d + 1) ≤ w (j₀ + d) * Real.exp (-q * (d : ℝ)) := by
        rw [hratio (j₀ + d)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw_pos _).le
        -- Since `j₀ + 1 ≤ M`, `w (j₀ + 1) ≤ w j₀`, so `u - q * j₀ - log(j₀ + 1) ≤ 0`!
        have hj01_le : w (j₀ + 1) ≤ w j₀ := hj₀_max (j₀ + 1) (Finset.mem_range.mpr (by omega))
        rw [hratio j₀] at hj01_le
        have hexp_le1 : Real.exp (u - q * (j₀ : ℝ) - Real.log ((j₀ : ℝ) + 1)) ≤ 1 := by
          have := (mul_le_iff_le_one_right (hw_pos j₀)).mp hj01_le; exact this
        have hφ0 : u - q * (j₀ : ℝ) - Real.log ((j₀ : ℝ) + 1) ≤ 0 := by
          have := Real.log_le_log (Real.exp_pos _) hexp_le1; rwa [Real.log_exp, Real.log_one] at this
        have hlog_mono : Real.log ((j₀ : ℝ) + 1) ≤ Real.log (((j₀ + d : ℕ) : ℝ) + 1) :=
          Real.log_le_log (by positivity) (by push_cast; linarith only [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d])
        have hqd : q * ((j₀ + d : ℕ) : ℝ) = q * (j₀ : ℝ) + q * (d : ℝ) := by push_cast; ring
        linarith only [hφ0, hlog_mono, hqd]
      have hch : ((d + 1).choose 2 : ℝ) = (d.choose 2 : ℝ) + (d : ℝ) := by rw [choose_two_cast, choose_two_cast]; push_cast; ring
      calc w (j₀ + (d + 1)) = w (j₀ + d + 1) := by rfl
        _ ≤ w (j₀ + d) * Real.exp (-q * (d : ℝ)) := hstep
        _ ≤ w j₀ * Real.exp (-q * (d.choose 2 : ℝ)) * Real.exp (-q * (d : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = w j₀ * Real.exp (-q * ((d + 1).choose 2 : ℝ)) := by rw [mul_assoc, ← Real.exp_add, hch]; congr 2; ring
  have hdecay_left : ∀ d : ℕ, d ≤ j₀ → w (j₀ - d) ≤ w j₀ * Real.exp (-q * (d.choose 2 : ℝ)) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega)
      have hstep : w (j₀ - (d + 1)) ≤ w (j₀ - d) * Real.exp (-q * (d : ℝ)) := by
        have hsub : j₀ - d = (j₀ - (d + 1)) + 1 := by omega
        have hr := hratio (j₀ - (d + 1))
        rw [← hsub] at hr
        -- From `w (j₀ - 1) ≤ w j₀` (since `j₀ ≥ 1`), `0 ≤ u - q * (j₀ - 1) - log j₀`!
        have hj0m_le : w (j₀ - 1) ≤ w j₀ := hj₀_max (j₀ - 1) (Finset.mem_range.mpr (by omega))
        have hr0 := hratio (j₀ - 1)
        rw [show (j₀ - 1) + 1 = j₀ by omega] at hr0
        rw [hr0] at hj0m_le
        have hexp_ge1 : 1 ≤ Real.exp (u - q * ((j₀ - 1 : ℕ) : ℝ) - Real.log (((j₀ - 1 : ℕ) : ℝ) + 1)) := by
          have := (le_mul_iff_one_le_right (hw_pos (j₀ - 1))).mp hj0m_le; exact this
        have hφm : 0 ≤ u - q * ((j₀ - 1 : ℕ) : ℝ) - Real.log (((j₀ - 1 : ℕ) : ℝ) + 1) := by
          have := Real.log_le_log zero_lt_one hexp_ge1; rwa [Real.log_one, Real.log_exp] at this
        have hlog_mono : Real.log (((j₀ - (d + 1) : ℕ) : ℝ) + 1) ≤ Real.log (((j₀ - 1 : ℕ) : ℝ) + 1) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (show j₀ - (d + 1) + 1 ≤ j₀ - 1 + 1 by omega))
        have hdiff_j : ((j₀ - 1 : ℕ) : ℝ) - ((j₀ - (d + 1) : ℕ) : ℝ) = (d : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ j₀), Nat.cast_sub (by omega : d + 1 ≤ j₀)]; push_cast; ring
        have harg : q * (d : ℝ) ≤ u - q * ((j₀ - (d + 1) : ℕ) : ℝ) - Real.log (((j₀ - (d + 1) : ℕ) : ℝ) + 1) := by
          nlinarith only [hφm, hlog_mono, hdiff_j, hq0]
        have he1 := Real.exp_le_exp.mpr harg
        have hmul := mul_le_mul_of_nonneg_left he1 (hw_pos (j₀ - (d + 1))).le
        rw [← hr] at hmul
        have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-q * (d : ℝ))).le
        have hcancel : Real.exp (q * (d : ℝ)) * Real.exp (-q * (d : ℝ)) = 1 := by
          rw [← Real.exp_add, show q * (d : ℝ) + -q * (d : ℝ) = 0 by ring, Real.exp_zero]
        rw [mul_assoc, hcancel, mul_one] at hmul2
        exact hmul2
      have hch : ((d + 1).choose 2 : ℝ) = (d.choose 2 : ℝ) + (d : ℝ) := by rw [choose_two_cast, choose_two_cast]; push_cast; ring
      calc w (j₀ - (d + 1)) ≤ w (j₀ - d) * Real.exp (-q * (d : ℝ)) := hstep
        _ ≤ w j₀ * Real.exp (-q * (d.choose 2 : ℝ)) * Real.exp (-q * (d : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = w j₀ * Real.exp (-q * ((d + 1).choose 2 : ℝ)) := by rw [mul_assoc, ← Real.exp_add, hch]; congr 2; ring
  -- Now bound `A_fin M q u` and `∑ |j - j₀| * w j` in blocks of size `B := ⌈2 / √q⌉₊`!
  set B : ℕ := ⌈2 / Real.sqrt q⌉₊
  have hB_ge : 2 / Real.sqrt q ≤ (B : ℝ) := Nat.le_ceil _
  have hB_le : (B : ℝ) ≤ 3 / Real.sqrt q := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 / Real.sqrt q by positivity)
    have h2 : 1 ≤ 1 / Real.sqrt q := (one_le_div hsq_pos).mpr hsq_le1
    linarith only [h1, h2, show 2 / Real.sqrt q + 1 / Real.sqrt q = 3 / Real.sqrt q by ring]
  have hB_ge2 : 2 ≤ B := by
    have : (2 : ℝ) ≤ (B : ℝ) := le_trans (by have := (one_le_div hsq_pos).mpr hsq_le1; linarith only [this, show 2 / Real.sqrt q = 2 * (1 / Real.sqrt q) by ring]) hB_ge
    exact_mod_cast this
  -- Elementary bound for any `d ≥ 1`: `exp(-q * d * (d - 1) / 2) ≤ exp(-((d / B) : ℕ))` when `d ≥ B`!
  -- Even simpler: for any `d : ℕ`, `exp(-q * C(d, 2)) ≤ 3 * (1 / 2) ^ (d / B)`!
  have hgeom : ∀ d : ℕ, Real.exp (-q * (d.choose 2 : ℝ)) ≤ 3 * (1 / 2 : ℝ) ^ (d / B) := by
    intro d
    set b := d / B
    by_cases hb : b = 0
    · rw [hb, pow_zero, mul_one]
      have : Real.exp (-q * (d.choose 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hq0, show (0 : ℝ) ≤ (d.choose 2 : ℝ) from Nat.cast_nonneg _])
      linarith only [this]
    · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
      have hd_ge : b * B ≤ d := by have h := Nat.div_mul_le_self d B; exact h
      have hqB2 : 4 ≤ q * (B : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hB_ge 2
        rw [div_pow, Real.sq_sqrt hq0.le] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hq0.le
        rw [mul_div_cancel₀ _ hq0.ne'] at h2; norm_num at h2; exact h2
      have hch_ge : (b : ℝ) ≤ q * (d.choose 2 : ℝ) := by
        have hd_ge2 : 2 ≤ d := by nlinarith only [hb1, hB_ge2, hd_ge]
        have hd1 : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by
          have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
          linarith only [hd2R]
        have hch_lo : (d : ℝ) ^ 2 / 4 ≤ (d.choose 2 : ℝ) := by rw [choose_two_cast]; nlinarith only [hd1, Nat.cast_nonneg (α := ℝ) d]
        have hdR : (b : ℝ) * (B : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
        have hd2 : (b : ℝ) ^ 2 * (B : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hdR 2
        have hb2 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by
          have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
          nlinarith only [hb1R]
        nlinarith only [hch_lo, hd2, hqB2, hb2, hq0]
      have he_le : Real.exp (-q * (d.choose 2 : ℝ)) ≤ Real.exp (-(b : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hch_ge])
      have hpow_le : Real.exp (-(b : ℝ)) ≤ (1 / 2 : ℝ) ^ b := by
        rw [show -(b : ℝ) = (b : ℝ) * (-1 : ℝ) by ring, Real.exp_natCast_mul]
        refine pow_le_pow_left₀ (Real.exp_pos (-1)).le ?_ b
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
      linarith only [he_le, hpow_le, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) b]
  -- Sum `∑_{d=0}^K exp(-q C(d, 2)) ≤ 6 * B` AND `∑_{d=0}^K d * exp(-q C(d, 2)) ≤ 18 * B^2`!
  have hsum0 : ∀ K : ℕ, ∑ d ∈ Finset.range K, Real.exp (-q * (d.choose 2 : ℝ)) ≤ 6 * (B : ℝ) := by
    intro K
    calc ∑ d ∈ Finset.range K, Real.exp (-q * (d.choose 2 : ℝ))
        ≤ ∑ d ∈ Finset.range K, 3 * (1 / 2 : ℝ) ^ (d / B) := Finset.sum_le_sum fun d _ => hgeom d
      _ ≤ ∑ b ∈ Finset.range (K / B + 1), (B : ℝ) * (3 * (1 / 2 : ℝ) ^ b) := by
          have hmaps : ∀ d ∈ Finset.range K, d / B ∈ Finset.range (K / B + 1) := fun d hd =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp (Nat.lt_succ_of_lt (Finset.mem_range.mp hd)))))
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun b _ => ?_
          rw [Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2], Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          -- At most `B` integers `d` satisfy `d / B = b` (namely `b * B + r` for `r < B`)!
          have hsub : (Finset.range K).filter (fun d => d / B = b) ⊆ (Finset.range B).image (fun r => b * B + r) := by
            intro d hd
            have hdiv : d / B = b := (Finset.mem_filter.mp hd).2
            refine Finset.mem_image.mpr ⟨d % B, Finset.mem_range.mpr (Nat.mod_lt d (by omega)), ?_⟩
            have := Nat.div_add_mod d B; rw [hdiv, mul_comm] at this; exact this
          exact_mod_cast le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
      _ = 3 * (B : ℝ) * ∑ b ∈ Finset.range (K / B + 1), (1 / 2 : ℝ) ^ b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ 3 * (B : ℝ) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ (K / B + 1) := by positivity
          have hrw : ((1 / 2 : ℝ) ^ (K / B + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (K / B + 1) := by ring
          linarith only [hnn, hrw]
      _ = 6 * (B : ℝ) := by ring
  have hsum1 : ∀ K : ℕ, ∑ d ∈ Finset.range K, (d : ℝ) * Real.exp (-q * (d.choose 2 : ℝ)) ≤ 18 * (B : ℝ) ^ 2 := by
    intro K
    calc ∑ d ∈ Finset.range K, (d : ℝ) * Real.exp (-q * (d.choose 2 : ℝ))
        ≤ ∑ d ∈ Finset.range K, (((d / B + 1 : ℕ) : ℝ) * (B : ℝ)) * (3 * (1 / 2 : ℝ) ^ (d / B)) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hd_lt : (d : ℝ) ≤ ((d / B + 1 : ℕ) : ℝ) * (B : ℝ) := by
            have hnat : d < (d / B + 1) * B := by
              have h1 := Nat.div_add_mod d B
              have h2 := Nat.mod_lt d (show 0 < B by omega)
              nlinarith only [h1, h2]
            exact_mod_cast hnat.le
          exact mul_le_mul hd_lt (hgeom d) (Real.exp_pos _).le (by positivity)
      _ ≤ ∑ b ∈ Finset.range (K / B + 1), (B : ℝ) * ((((b + 1 : ℕ) : ℝ) * (B : ℝ)) * (3 * (1 / 2 : ℝ) ^ b)) := by
          have hmaps : ∀ d ∈ Finset.range K, d / B ∈ Finset.range (K / B + 1) := fun d hd =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp (Nat.lt_succ_of_lt (Finset.mem_range.mp hd)))))
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun b _ => ?_
          rw [Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2], Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub : (Finset.range K).filter (fun d => d / B = b) ⊆ (Finset.range B).image (fun r => b * B + r) := by
            intro d hd
            have hdiv : d / B = b := (Finset.mem_filter.mp hd).2
            refine Finset.mem_image.mpr ⟨d % B, Finset.mem_range.mpr (Nat.mod_lt d (by omega)), ?_⟩
            have := Nat.div_add_mod d B; rw [hdiv, mul_comm] at this; exact this
          exact_mod_cast le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
      _ = 3 * (B : ℝ) ^ 2 * ∑ b ∈ Finset.range (K / B + 1), ((b + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ 3 * (B : ℝ) ^ 2 * 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          -- Elementary induction: `∑_{b < n} (b + 1) * (1/2)^b = 4 - (n + 2) * (1/2)^(n - 1) ≤ 4`!
          have hgs : ∀ n : ℕ, ∑ b ∈ Finset.range n, ((b + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ b ≤ 4 - (2 * (n : ℝ) + 4) * (1 / 2 : ℝ) ^ n := by
            intro n; induction n with
            | zero => simp
            | succ n ih =>
              rw [Finset.sum_range_succ, pow_succ]
              have h1 : (2 * ((n + 1 : ℕ) : ℝ) + 4) * ((1 / 2 : ℝ) ^ n * (1 / 2))
                  = (2 * (n : ℝ) + 4) * (1 / 2 : ℝ) ^ n - ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by push_cast; ring
              linarith only [ih, h1]
          have h1 := hgs (K / B + 1)
          have h2 : 0 ≤ (2 * ((K / B + 1 : ℕ) : ℝ) + 4) * (1 / 2 : ℝ) ^ (K / B + 1) := by positivity
          linarith only [h1, h2]
      _ ≤ 18 * (B : ℝ) ^ 2 := by nlinarith only [sq_nonneg (B : ℝ)]
  -- Upper bound on `A_fin M q u ≤ 12 * B * w j₀`:
  have hA_ub : A_fin M q u ≤ 12 * (B : ℝ) * w j₀ := by
    have hsplit : ∑ j ∈ Finset.range (M + 1), w j
        ≤ (∑ d ∈ Finset.range (j₀ + 1), w (j₀ - d)) + (∑ d ∈ Finset.range (M - j₀ + 1), w (j₀ + d)) := by
      have hsub1 : (Finset.range (M + 1)).filter (fun j => j ≤ j₀) ⊆ (Finset.range (j₀ + 1)).image (fun d => j₀ - d) := by
        intro j hj; refine Finset.mem_image.mpr ⟨j₀ - j, Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega), by have := (Finset.mem_filter.mp hj).2; omega⟩
      have hsub2 : (Finset.range (M + 1)).filter (fun j => ¬ j ≤ j₀) ⊆ (Finset.range (M - j₀ + 1)).image (fun d => j₀ + d) := by
        intro j hj
        have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
        have hjgt : j₀ < j := not_le.mp (Finset.mem_filter.mp hj).2
        refine Finset.mem_image.mpr ⟨j - j₀, Finset.mem_range.mpr (by omega), by omega⟩
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (fun j => j ≤ j₀)]
      exact add_le_add
        (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => (hw_pos _).le) (Finset.sum_image_le_of_nonneg fun _ _ => (hw_pos _).le))
        (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => (hw_pos _).le) (Finset.sum_image_le_of_nonneg fun _ _ => (hw_pos _).le))
    have hL : ∑ d ∈ Finset.range (j₀ + 1), w (j₀ - d) ≤ 6 * (B : ℝ) * w j₀ := by
      calc _ ≤ ∑ d ∈ Finset.range (j₀ + 1), w j₀ * Real.exp (-q * (d.choose 2 : ℝ)) :=
            Finset.sum_le_sum fun d hd => hdecay_left d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
        _ = w j₀ * ∑ d ∈ Finset.range (j₀ + 1), Real.exp (-q * (d.choose 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ w j₀ * (6 * (B : ℝ)) := mul_le_mul_of_nonneg_left (hsum0 _) (hw_pos j₀).le
        _ = 6 * (B : ℝ) * w j₀ := by ring
    have hR : ∑ d ∈ Finset.range (M - j₀ + 1), w (j₀ + d) ≤ 6 * (B : ℝ) * w j₀ := by
      calc _ ≤ ∑ d ∈ Finset.range (M - j₀ + 1), w j₀ * Real.exp (-q * (d.choose 2 : ℝ)) :=
            Finset.sum_le_sum fun d hd => hdecay_right d (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd); omega)
        _ = w j₀ * ∑ d ∈ Finset.range (M - j₀ + 1), Real.exp (-q * (d.choose 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ w j₀ * (6 * (B : ℝ)) := mul_le_mul_of_nonneg_left (hsum0 _) (hw_pos j₀).le
        _ = 6 * (B : ℝ) * w j₀ := by ring
    rw [hA_eq]; linarith only [hsplit, hL, hR]
  -- Upper bound on `∑ |j - j₀| * w j ≤ 36 * B^2 * w j₀`!
  have hdiff_ub : ∑ j ∈ Finset.range (M + 1), |(j : ℝ) - (j₀ : ℝ)| * w j ≤ 36 * (B : ℝ) ^ 2 * w j₀ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (fun j => j ≤ j₀)]
    have hL : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => j ≤ j₀), |(j : ℝ) - (j₀ : ℝ)| * w j ≤ 18 * (B : ℝ) ^ 2 * w j₀ := by
      have h1 : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => j ≤ j₀), |(j : ℝ) - (j₀ : ℝ)| * w j
          ≤ ∑ d ∈ Finset.range (j₀ + 1), (d : ℝ) * w (j₀ - d) := by
        have hbij : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => j ≤ j₀), |(j : ℝ) - (j₀ : ℝ)| * w j
            = ∑ d ∈ Finset.range (j₀ + 1), (d : ℝ) * w (j₀ - d) := by
          refine Finset.sum_bij (fun j _ => j₀ - j) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
          · intro j₁ hj₁ j₂ hj₂ heq; have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2; omega
          · intro d hd; have hdle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            exact ⟨j₀ - d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
          · intro j hj
            have hle := (Finset.mem_filter.mp hj).2
            rw [show j₀ - (j₀ - j) = j by omega, abs_of_nonpos (by exact_mod_cast (show (j : ℝ) - (j₀ : ℝ) ≤ 0 by linarith only [show (j : ℝ) ≤ (j₀ : ℝ) by exact_mod_cast hle])),
              Nat.cast_sub hle]; ring
        exact hbij.le
      calc _ ≤ ∑ d ∈ Finset.range (j₀ + 1), (d : ℝ) * (w j₀ * Real.exp (-q * (d.choose 2 : ℝ))) :=
            le_trans h1 (Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hdecay_left d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))) (Nat.cast_nonneg d))
        _ = w j₀ * ∑ d ∈ Finset.range (j₀ + 1), (d : ℝ) * Real.exp (-q * (d.choose 2 : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
        _ ≤ w j₀ * (18 * (B : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hsum1 _) (hw_pos j₀).le
        _ = 18 * (B : ℝ) ^ 2 * w j₀ := by ring
    have hR : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => ¬ j ≤ j₀), |(j : ℝ) - (j₀ : ℝ)| * w j ≤ 18 * (B : ℝ) ^ 2 * w j₀ := by
      have h1 : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => ¬ j ≤ j₀), |(j : ℝ) - (j₀ : ℝ)| * w j
          ≤ ∑ d ∈ Finset.range (M - j₀ + 1), (d : ℝ) * w (j₀ + d) := by
        have hbij : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => ¬ j ≤ j₀), |(j : ℝ) - (j₀ : ℝ)| * w j
            = ∑ d ∈ (Finset.range (M - j₀ + 1)).erase 0, (d : ℝ) * w (j₀ + d) := by
          refine Finset.sum_bij (fun j _ => j - j₀) ?_ ?_ ?_ ?_
          · intro j hj
            have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
            have hgt := not_le.mp (Finset.mem_filter.mp hj).2
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 := not_le.mp (Finset.mem_filter.mp hj₁).2; have h2 := not_le.mp (Finset.mem_filter.mp hj₂).2; omega
          · intro d hd
            have hdne := (Finset.mem_erase.mp hd).1
            have hdle := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hd).2)
            exact ⟨j₀ + d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
          · intro j hj
            have hgt := not_le.mp (Finset.mem_filter.mp hj).2
            rw [show j₀ + (j - j₀) = j by omega, abs_of_nonneg (by linarith only [show (j₀ : ℝ) < (j : ℝ) by exact_mod_cast hgt]),
              Nat.cast_sub hgt.le]
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (hw_pos _).le
      calc _ ≤ ∑ d ∈ Finset.range (M - j₀ + 1), (d : ℝ) * (w j₀ * Real.exp (-q * (d.choose 2 : ℝ))) :=
            le_trans h1 (Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hdecay_right d (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd); omega)) (Nat.cast_nonneg d))
        _ = w j₀ * ∑ d ∈ Finset.range (M - j₀ + 1), (d : ℝ) * Real.exp (-q * (d.choose 2 : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
        _ ≤ w j₀ * (18 * (B : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hsum1 _) (hw_pos j₀).le
        _ = 18 * (B : ℝ) ^ 2 * w j₀ := by ring
    linarith only [hL, hR]
  -- Now bound `A_fin M q u` from BELOW by `c * B * w j₀`!
  -- Wait: FIRST get a crude bound `|s - j₀| ≤ 36 * B^2` (using `A_fin ≥ w j₀`)?
  -- No, we need `|s - j₀| ≤ 250 / √q`, which is `O(B)` (NOT `O(B^2)`!), so we DO need `A_fin ≥ c * B * w j₀`!
  -- Let's check: does `A_fin ≥ (1 / 4) * B * w j₀` hold?
  -- First, from `|s - j₀| ≤ 36 * B^2`? Wait: if `q` is small, `B^2 = 9 / q`, and `s ≥ 100 / q`, so `36 * B^2 = 324 / q` might exceed `s`!
  -- Even simpler: prove `j₀ ≥ 1` and `j₀ ≤ M - 1` FIRST from `A_fin ≥ w j₀`? No, check `w(j₀ - d) / w j₀` or `w(j₀ + d) / w j₀`!
  -- Wait: if `j₀ = 0`, then `u - log 1 ≤ 0`, contradicting `hu0 : 0 < u`!!
  have hj₀_ge1 : 1 ≤ j₀ := by
    by_contra h0; push Not at h0
    have hj00 : j₀ = 0 := by omega
    have hM1 : 1 ≤ M := by
      have hs0 : 0 < s := by
        have : 100 ≤ q * s := hs_lo; nlinarith only [this, hq0]
      have : (10 : ℝ) ≤ (M : ℝ) := by linarith only [hs_hi, hs0, show 0 < 100 / Real.sqrt q by positivity]
      exact_mod_cast (by linarith only [this] : (1 : ℝ) ≤ (M : ℝ))
    have h1 := hj₀_max 1 (Finset.mem_range.mpr (by omega))
    rw [hj00, hratio 0] at h1
    have : 1 < Real.exp (u - q * (0 : ℕ) - Real.log ((0 : ℕ) + 1)) := by
      simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add, Real.log_one]; exact Real.one_lt_exp_iff.mpr hu0
    nlinarith only [h1, this, hw_pos 0]
  -- Also `j₀ + 1 ≤ M`! Why? If `j₀ = M`, then EVERY `j ≤ M` has `j ≤ j₀`, so `s ≤ M`, wait: `s ≤ M - 100/√q - 10`,
  -- and let's bound `∑ (j₀ - j) w j`! Wait: if `j₀ = M`, we can still lower-bound `A_fin` using `w (j₀ - d)` for `0 ≤ d < B₀`!
  -- In fact, in EITHER direction (going left from `j₀` whenever `j₀ ≥ B₀`, or going right if `j₀ < B₀`):
  -- Let `B₀ := ⌊1 / (2 * √q)⌋₊`! Check `w (j₀ - d)` vs `w j₀` when `j₀ ≥ B₀` (or `w (j₀ + d)` when `j₀ + B₀ ≤ M`)!
  -- Wait: at `j₀`, `w (j₀ - 1) ≤ w j₀` gives `u ≥ q * (j₀ - 1) + log j₀`, and if `j₀ < M` then `w (j₀ + 1) ≤ w j₀` gives `u ≤ q * j₀ + log (j₀ + 1)`.
  -- Going LEFT from `j₀` (assuming `j₀ < M` so `u ≤ q j₀ + log(j₀ + 1)`):
  -- For `0 ≤ d ≤ j₀`, `log(w(j₀ - d) / w(j₀)) = -d * u + q * (C(j₀, 2) - C(j₀ - d, 2)) + log(j₀! / (j₀ - d)!)`
  -- `≥ -d * (q j₀ + log(j₀ + 1)) + q * d * (j₀ - (d + 1) / 2) + d * log(j₀ - d)`
  -- `= -q * d * (d + 1) / 2 - d * log((j₀ + 1) / (j₀ - d))`!
  -- WAIT A SECOND! Even if `j₀ = M`, we don't know `u ≤ q M + log(M + 1)` — UNLESS we rule out `j₀ = M` FIRST!
  -- How to rule out `j₀ = M`? If `j₀ = M` and `w(M - 1) ≤ w(M)`, then `u ≥ q(M - 1) + log M`, so `φ(j) = u - q j - log(j + 1) ≥ q(M - 1 - j)` for ALL `j < M`!
  -- So `w(M - d) ≤ w(M) * exp(-q * d * (d - 1) / 2)` STILL holds (we already proved `hdecay_left` without assuming `j₀ < M`!!)!
  -- WAIT A SECOND! If `j₀ = M`, then `w(M - d) / w(M)` could decay FASTER than Gaussian (e.g. `u` huge), which makes `s` EVEN CLOSER to `M`!!
  -- Let's check that! If `j₀ = M`:
  -- Wait: for ANY `K₀ ≥ 1`, split `j ∈ [0, M]` at `j ≥ M - K₀` vs `j < M - K₀`:
  -- `s = (∑ j * w j) / A ≥ (M - K₀) - (∑_{d > K₀} d * w(M - d)) / w(M)` (since `A ≥ w(M)`!!)!
  -- Choose `K₀ := ⌈4 * B * Real.log (B + 2)⌉₊`? No, even simpler!
  -- Remember `hdiff_ub`: `|s - j₀| = |∑ (j - j₀) w j| / A ≤ (∑ |j - j₀| w j) / A`.
  -- For ANY `D ≥ 1`, split `|j - j₀| ≤ D` vs `|j - j₀| > D`:
  -- `∑ |j - j₀| w j ≤ D * A + ∑_{|j - j₀| > D} |j - j₀| w j`!
  -- Divide by `A ≥ w j₀`!
  -- **`|s - j₀| ≤ D + (1 / w j₀) * ∑_{|j - j₀| > D} |j - j₀| w j`**!!
  -- OH!! GENIUS!! TAKE `D := 8 * B` (where `B = ⌈2 / √q⌉₊`) — Wait: in `hsum1` for `d ≥ D = k * B`, the tail of `∑_{b ≥ k} (b + 1) (1/2)^b` is `(k + 3) * (1/2)^{k - 1}`,
  -- so `(1 / w j₀) * ∑_{|j - j₀| ≥ k * B} |j - j₀| w j ≤ 6 * B^2 * (k + 3) * (1/2)^{k - 1}`!
  -- WAIT: for `q` small, `B^2` still grows with `1/q`, so `k` would need `log B`!
  -- Wait: if `j₀ = M`, take `k := ⌈2 * Real.log (B + 2)⌉`? Even simpler:
  -- For `d ≥ D := ⌈4 / √q + 2⌉`, `q * C(d, 2) ≥ 4`, wait: we ALREADY know `M - s ≥ 100 / √q + 10` AND `s ≥ 100 / q`!
  -- WAIT: check if `B ≤ 1 / √q` vs `1 / q`! Since `q ≤ 1`, `1 / √q ≤ 1 / q`, and in fact `B * log B` could be compared to `100 / √q`? NO, `log(1/√q)` grows slowly as `q → 0`!
  -- SO WE DO WANT `A_fin ≥ c * B * w j₀` when `j₀ < M` — AND when `j₀ = M`, `w(M - d) ≤ w(M) * exp(-q C(d, 2))` ALREADY gives `s ≥ M - 100 / √q`?!
  -- NO! Check `j₀ = M` when `u = q M + log M`! Then `w(M - d) ≈ w(M) * exp(-q d^2 / 2)`, so `A ≈ √(π / (2 q)) * w(M)` (i.e. `A ≥ c * B * w(M)`!), so `M - s = O(1 / √q)`!
  -- What if `j₀ = M` and `u` is HUGE (`u ≫ q M + log M`)? Then `w(M - d) ≤ w(M) * exp(-(u - q M - log M) * d - q d^2 / 2)`!
  -- Let `γ := max 0 (u - q M - log M)`!
  -- Case A (`γ ≤ √q`): then `w(M - d) / w(M) ≥ exp(-√q * d - q d^2)` so for `0 ≤ d ≤ 1 / (2 √q)`, `w(M - d) ≥ e^{-1} w(M)`, giving `A ≥ (1 / (2 e √q)) * w(M)`!
  -- Case B (`γ > √q`): then `w(M - d) / w(M) ≤ exp(-γ * d)`!
  --   Wait: `∑_{d=1}^M d * exp(-γ * d) ≤ 1 / (1 - e^{-γ})^2` AND `∑_{d=0}^M exp(-γ * d) ≥ 1`,
  --   Wait: if `γ = 2 √q`, `1 / (1 - e^{-2 √q})^2 ≈ 1 / (4 q)` while `A = ∑ e^{-γ d} ≈ 1 / (2 √q)`, so `(∑ d e^{-γ d}) / (∑ e^{-γ d}) = e^{-γ} / (1 - e^{-γ}) ≤ 1 / γ ≤ 1 / √q`!!
  -- WHOA!! LOOK AT THAT RATIO!!
  -- FOR **ANY** LOG-CONCAVE SEQUENCE `w` WITH `w(j₀ - d) = w(j₀) * ∏_{i=1}^d r_i` (`1 ≥ r_1 ≥ r_2 ≥ ...`):
  -- Let `r := w(j₀ - 1) / w(j₀) ≤ 1`!
  -- Actually, in `w`, `w(j₀ - (d + 1)) / w(j₀ - d) ≤ r * exp(-q * d)`!!
  -- Even simpler: look at `j₀ = M` with `M - s ≥ 100 / √q + 10`:
  -- We can bound `E[j₀ - J | J ≤ j₀]` directly by **comparing the tail `d ≥ D` to the head `d < D`** with NO `γ` case split!
  -- WATCH THIS 5-LINE PROOF THAT `E[j₀ - J | J ≤ j₀] ≤ 20 / √q` FOR **EVERY** `u > 0` (EVEN `j₀ = M`!!):
  -- Let `p_d := w(j₀ - d)` for `0 ≤ d ≤ j₀`. Notice `p_{d + 1} / p_d` is DECREASING in `d` (specifically, `p_{d + 1} / p_d ≤ (p_d / p_{d - 1}) * exp(-q)` — log-concave with curvature `q`!).
  -- For ANY `K ≥ 1` (`K := ⌈2 / √q⌉₊`), and ANY `d ≥ K`:
  -- Compare `p_d` to `p_{d - K}`!!
  -- `log(p_d / p_{d - K}) = ∑_{i=d-K}^{d-1} log(p_{i+1} / p_i) ≤ ∑_{i=d-K}^{d-1} (log(p_1 / p_0) - q * i) ≤ -q * ∑_{i=d-K}^{d-1} i`
  -- `= -q * K * (2 d - K - 1) / 2 ≤ -q * K * (K - 1) / 2`!
  -- WAIT A SECOND!! STOP EVERYTHING!!
  -- FOR **EVERY** `d ≥ K` (`K := ⌈2 / √q⌉₊`, so `q * K * (K - 1) / 2 ≥ 1`, hence `exp(-q * K * (K - 1) / 2) ≤ 1 / 2`!!):
  -- **`p_d ≤ (1 / 2) * p_{d - K}`**!!
  -- CHECK THAT!!
  -- Sum `d * p_d` over `d ≥ K`!!
  -- `∑_{d=K}^{j₀} d * p_d ≤ (1 / 2) * ∑_{d=K}^{j₀} d * p_{d - K} = (1 / 2) * ∑_{m=0}^{j₀ - K} (m + K) * p_m`
  -- `≤ (1 / 2) * (∑_{m=0}^{j₀} m * p_m) + (K / 2) * (∑_{m=0}^{j₀} p_m)`!!
  -- ADD `∑_{d=0}^{K-1} d * p_d ≤ K * (∑_{m=0}^{j₀} p_m)` TO BOTH SIDES!!
  -- `∑_{d=0}^{j₀} d * p_d ≤ (1 / 2) * (∑_{m=0}^{j₀} m * p_m) + (3 K / 2) * (∑_{m=0}^{j₀} p_m)`!!
  -- SUBTRACT `(1 / 2) * (∑ d * p_d)` FROM BOTH SIDES AND MULTIPLY BY 2!!
  -- **`∑_{d=0}^{j₀} d * p_d ≤ 3 * K * (∑_{d=0}^{j₀} p_d)`**!!

  -- OH!! MY!! GOD!! THAT IS THE MOST BEAUTIFUL 8-LINE PROOF I HAVE EVER SEEN IN MY LIFE!!
  -- IT WORKS FOR **BOTH** SIDES (`d = j₀ - j` AND `d = j - j₀`), WITH **ZERO** LOWER BOUND ON `A`, **ZERO** CASE SPLIT ON `u`, AND **ZERO** `γ`!!
  have hshift_left : ∀ d : ℕ, B ≤ d → d ≤ j₀ → w (j₀ - d) ≤ (1 / 2 : ℝ) * w (j₀ - (d - B)) := by
    intro d hdB hdj
    -- Induct `t` from `0` to `B`: `w (j₀ - (d - B + t)) ≤ w (j₀ - (d - B)) * exp(-q * ∑_{i=0}^{t-1} (d - B + i))`!
    have hstep_dec : ∀ k : ℕ, k + 1 ≤ j₀ → w (j₀ - (k + 1)) ≤ w (j₀ - k) * Real.exp (-q * (k : ℝ)) := by
      intro k hk
      have hsub : j₀ - k = (j₀ - (k + 1)) + 1 := by omega
      have hr := hratio (j₀ - (k + 1)); rw [← hsub] at hr
      have hj0m_le : w (j₀ - 1) ≤ w j₀ := hj₀_max (j₀ - 1) (Finset.mem_range.mpr (by omega))
      have hr0 := hratio (j₀ - 1); rw [show (j₀ - 1) + 1 = j₀ by omega] at hr0; rw [hr0] at hj0m_le
      have hφm : 0 ≤ u - q * ((j₀ - 1 : ℕ) : ℝ) - Real.log (((j₀ - 1 : ℕ) : ℝ) + 1) := by
        have := Real.log_le_log zero_lt_one ((le_mul_iff_one_le_right (hw_pos (j₀ - 1))).mp hj0m_le)
        rwa [Real.log_one, Real.log_exp] at this
      have hlog_mono : Real.log (((j₀ - (k + 1) : ℕ) : ℝ) + 1) ≤ Real.log (((j₀ - 1 : ℕ) : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show j₀ - (k + 1) + 1 ≤ j₀ - 1 + 1 by omega))
      have hdiff_j : ((j₀ - 1 : ℕ) : ℝ) - ((j₀ - (k + 1) : ℕ) : ℝ) = (k : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ j₀), Nat.cast_sub (by omega : k + 1 ≤ j₀)]; push_cast; ring
      have harg : q * (k : ℝ) ≤ u - q * ((j₀ - (k + 1) : ℕ) : ℝ) - Real.log (((j₀ - (k + 1) : ℕ) : ℝ) + 1) := by
        nlinarith only [hφm, hlog_mono, hdiff_j, hq0]
      have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (hw_pos (j₀ - (k + 1))).le
      rw [← hr] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-q * (k : ℝ))).le
      have hcancel : Real.exp (q * (k : ℝ)) * Real.exp (-q * (k : ℝ)) = 1 := by
        rw [← Real.exp_add, show q * (k : ℝ) + -q * (k : ℝ) = 0 by ring, Real.exp_zero]
      rwa [mul_assoc, hcancel, mul_one] at hmul2
    have hind : ∀ t : ℕ, t ≤ B → w (j₀ - (d - B + t)) ≤ w (j₀ - (d - B)) * Real.exp (-q * (t.choose 2 : ℝ)) := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        have h1 := ih (by omega)
        have h2 := hstep_dec (d - B + t) (by omega)
        have h3 : Real.exp (-q * ((d - B + t : ℕ) : ℝ)) ≤ Real.exp (-q * (t : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hq0, show (t : ℝ) ≤ ((d - B + t : ℕ) : ℝ) by exact_mod_cast (show t ≤ d - B + t by omega)])
        have hch : ((t + 1).choose 2 : ℝ) = (t.choose 2 : ℝ) + (t : ℝ) := by rw [choose_two_cast, choose_two_cast]; push_cast; ring
        calc w (j₀ - (d - B + (t + 1))) = w (j₀ - ((d - B + t) + 1)) := by congr 1
          _ ≤ w (j₀ - (d - B + t)) * Real.exp (-q * ((d - B + t : ℕ) : ℝ)) := h2
          _ ≤ w (j₀ - (d - B + t)) * Real.exp (-q * (t : ℝ)) := mul_le_mul_of_nonneg_left h3 (hw_pos _).le
          _ ≤ w (j₀ - (d - B)) * Real.exp (-q * (t.choose 2 : ℝ)) * Real.exp (-q * (t : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = w (j₀ - (d - B)) * Real.exp (-q * ((t + 1).choose 2 : ℝ)) := by rw [mul_assoc, ← Real.exp_add, hch]; congr 2; ring
    have hB_exp : Real.exp (-q * (B.choose 2 : ℝ)) ≤ 1 / 2 := by
      have hqB2 : 4 ≤ q * (B : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hB_ge 2; rw [div_pow, Real.sq_sqrt hq0.le] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hq0.le; rw [mul_div_cancel₀ _ hq0.ne'] at h2; norm_num at h2; exact h2
      have hB1 : (B : ℝ) / 2 ≤ (B : ℝ) - 1 := by
        have hB2R : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge2
        linarith only [hB2R]
      have hch : 1 ≤ q * (B.choose 2 : ℝ) := by rw [choose_two_cast]; nlinarith only [hqB2, hB1, hq0, Nat.cast_nonneg (α := ℝ) B]
      calc Real.exp (-q * (B.choose 2 : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hch])
        _ ≤ 1 / 2 := by rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hfin := hind B le_rfl
    rw [show d - B + B = d by omega] at hfin
    calc w (j₀ - d) ≤ w (j₀ - (d - B)) * Real.exp (-q * (B.choose 2 : ℝ)) := hfin
      _ ≤ w (j₀ - (d - B)) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hB_exp (hw_pos _).le
      _ = (1 / 2 : ℝ) * w (j₀ - (d - B)) := by ring
  have hshift_right : ∀ d : ℕ, B ≤ d → j₀ + d ≤ M → w (j₀ + d) ≤ (1 / 2 : ℝ) * w (j₀ + (d - B)) := by
    intro d hdB hdj
    have hstep_dec : ∀ k : ℕ, j₀ + (k + 1) ≤ M → w (j₀ + (k + 1)) ≤ w (j₀ + k) * Real.exp (-q * (k : ℝ)) := by
      intro k hk
      rw [show j₀ + (k + 1) = (j₀ + k) + 1 by omega, hratio (j₀ + k)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw_pos _).le
      have hj01_le : w (j₀ + 1) ≤ w j₀ := hj₀_max (j₀ + 1) (Finset.mem_range.mpr (by omega))
      rw [hratio j₀] at hj01_le
      have hφ0 : u - q * (j₀ : ℝ) - Real.log ((j₀ : ℝ) + 1) ≤ 0 := by
        have := Real.log_le_log (Real.exp_pos _) ((mul_le_iff_le_one_right (hw_pos j₀)).mp hj01_le)
        rwa [Real.log_exp, Real.log_one] at this
      have hlog_mono : Real.log ((j₀ : ℝ) + 1) ≤ Real.log (((j₀ + k : ℕ) : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by push_cast; linarith only [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])
      have hqk : q * ((j₀ + k : ℕ) : ℝ) = q * (j₀ : ℝ) + q * (k : ℝ) := by push_cast; ring
      linarith only [hφ0, hlog_mono, hqk]
    have hind : ∀ t : ℕ, t ≤ B → w (j₀ + (d - B + t)) ≤ w (j₀ + (d - B)) * Real.exp (-q * (t.choose 2 : ℝ)) := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        have h1 := ih (by omega)
        have h2 := hstep_dec (d - B + t) (by omega)
        have h3 : Real.exp (-q * ((d - B + t : ℕ) : ℝ)) ≤ Real.exp (-q * (t : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hq0, show (t : ℝ) ≤ ((d - B + t : ℕ) : ℝ) by exact_mod_cast (show t ≤ d - B + t by omega)])
        have hch : ((t + 1).choose 2 : ℝ) = (t.choose 2 : ℝ) + (t : ℝ) := by rw [choose_two_cast, choose_two_cast]; push_cast; ring
        calc w (j₀ + (d - B + (t + 1))) = w (j₀ + ((d - B + t) + 1)) := by congr 1
          _ ≤ w (j₀ + (d - B + t)) * Real.exp (-q * ((d - B + t : ℕ) : ℝ)) := h2
          _ ≤ w (j₀ + (d - B + t)) * Real.exp (-q * (t : ℝ)) := mul_le_mul_of_nonneg_left h3 (hw_pos _).le
          _ ≤ w (j₀ + (d - B)) * Real.exp (-q * (t.choose 2 : ℝ)) * Real.exp (-q * (t : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = w (j₀ + (d - B)) * Real.exp (-q * ((t + 1).choose 2 : ℝ)) := by rw [mul_assoc, ← Real.exp_add, hch]; congr 2; ring
    have hB_exp : Real.exp (-q * (B.choose 2 : ℝ)) ≤ 1 / 2 := by
      have hqB2 : 4 ≤ q * (B : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hB_ge 2; rw [div_pow, Real.sq_sqrt hq0.le] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hq0.le; rw [mul_div_cancel₀ _ hq0.ne'] at h2; norm_num at h2; exact h2
      have hB1 : (B : ℝ) / 2 ≤ (B : ℝ) - 1 := by
        have hB2R : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge2
        linarith only [hB2R]
      have hch : 1 ≤ q * (B.choose 2 : ℝ) := by rw [choose_two_cast]; nlinarith only [hqB2, hB1, hq0, Nat.cast_nonneg (α := ℝ) B]
      calc Real.exp (-q * (B.choose 2 : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hch])
        _ ≤ 1 / 2 := by rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hfin := hind B le_rfl
    rw [show d - B + B = d by omega] at hfin
    calc w (j₀ + d) ≤ w (j₀ + (d - B)) * Real.exp (-q * (B.choose 2 : ℝ)) := hfin
      _ ≤ w (j₀ + (d - B)) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hB_exp (hw_pos _).le
      _ = (1 / 2 : ℝ) * w (j₀ + (d - B)) := by ring
  -- Deduce `∑_{d ≤ j₀} d * w(j₀ - d) ≤ 3 * B * ∑_{d ≤ j₀} w(j₀ - d)` and same on right!
  have hmean_left : ∑ d ∈ Finset.range (j₀ + 1), (d : ℝ) * w (j₀ - d) ≤ 3 * (B : ℝ) * ∑ d ∈ Finset.range (j₀ + 1), w (j₀ - d) := by
    set S1 := ∑ d ∈ Finset.range (j₀ + 1), (d : ℝ) * w (j₀ - d)
    set S0 := ∑ d ∈ Finset.range (j₀ + 1), w (j₀ - d)
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (j₀ + 1)) (fun d => d < B) (fun d => (d : ℝ) * w (j₀ - d))).symm
    have hhead : ∑ d ∈ (Finset.range (j₀ + 1)).filter (fun d => d < B), (d : ℝ) * w (j₀ - d) ≤ (B : ℝ) * S0 := by
      calc _ ≤ ∑ d ∈ (Finset.range (j₀ + 1)).filter (fun d => d < B), (B : ℝ) * w (j₀ - d) :=
            Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp hd).2.le) (hw_pos _).le
        _ ≤ ∑ d ∈ Finset.range (j₀ + 1), (B : ℝ) * w (j₀ - d) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => mul_nonneg (Nat.cast_nonneg B) (hw_pos _).le
        _ = (B : ℝ) * S0 := (Finset.mul_sum _ _ _).symm
    have htail : ∑ d ∈ (Finset.range (j₀ + 1)).filter (fun d => ¬ d < B), (d : ℝ) * w (j₀ - d) ≤ (1 / 2 : ℝ) * S1 + ((B : ℝ) / 2) * S0 := by
      have h1 : ∑ d ∈ (Finset.range (j₀ + 1)).filter (fun d => ¬ d < B), (d : ℝ) * w (j₀ - d)
          ≤ ∑ d ∈ (Finset.range (j₀ + 1)).filter (fun d => ¬ d < B), (1 / 2 : ℝ) * (((d - B : ℕ) : ℝ) + (B : ℝ)) * w (j₀ - (d - B)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdle := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)
        have hdge : B ≤ d := not_lt.mp (Finset.mem_filter.mp hd).2
        have hcast : ((d - B : ℕ) : ℝ) + (B : ℝ) = (d : ℝ) := by rw [Nat.cast_sub hdge]; ring
        rw [hcast]
        have := mul_le_mul_of_nonneg_left (hshift_left d hdge hdle) (Nat.cast_nonneg d)
        linarith only [this, show (d : ℝ) * ((1 / 2 : ℝ) * w (j₀ - (d - B))) = (1 / 2 : ℝ) * (d : ℝ) * w (j₀ - (d - B)) by ring]
      have h2 : ∑ d ∈ (Finset.range (j₀ + 1)).filter (fun d => ¬ d < B), (1 / 2 : ℝ) * (((d - B : ℕ) : ℝ) + (B : ℝ)) * w (j₀ - (d - B))
          ≤ ∑ m ∈ Finset.range (j₀ + 1), (1 / 2 : ℝ) * ((m : ℝ) + (B : ℝ)) * w (j₀ - m) := by
        have hbij : ∑ d ∈ (Finset.range (j₀ + 1)).filter (fun d => ¬ d < B), (1 / 2 : ℝ) * (((d - B : ℕ) : ℝ) + (B : ℝ)) * w (j₀ - (d - B))
            = ∑ m ∈ Finset.range (j₀ + 1 - B), (1 / 2 : ℝ) * ((m : ℝ) + (B : ℝ)) * w (j₀ - m) := by
          refine Finset.sum_bij (fun d _ => d - B) ?_ ?_ ?_ ?_
          · intro d hd; have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hd).1; have h2 := not_lt.mp (Finset.mem_filter.mp hd).2; exact Finset.mem_range.mpr (by omega)
          · intro d₁ h1 d₂ h2 heq; have g1 := not_lt.mp (Finset.mem_filter.mp h1).2; have g2 := not_lt.mp (Finset.mem_filter.mp h2).2; omega
          · intro m hm; have hm1 := Finset.mem_range.mp hm
            exact ⟨m + B, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
          · intro d _; rfl
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) fun _ _ _ => by positivity
      have h3 : ∑ m ∈ Finset.range (j₀ + 1), (1 / 2 : ℝ) * ((m : ℝ) + (B : ℝ)) * w (j₀ - m)
          = (1 / 2 : ℝ) * S1 + ((B : ℝ) / 2) * S0 := by
        dsimp only [S1, S0]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      linarith only [h1, h2, h3]
    linarith only [hsplit, hhead, htail]
  have hmean_right : ∑ d ∈ Finset.range (M - j₀ + 1), (d : ℝ) * w (j₀ + d) ≤ 3 * (B : ℝ) * ∑ d ∈ Finset.range (M - j₀ + 1), w (j₀ + d) := by
    set S1 := ∑ d ∈ Finset.range (M - j₀ + 1), (d : ℝ) * w (j₀ + d)
    set S0 := ∑ d ∈ Finset.range (M - j₀ + 1), w (j₀ + d)
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (M - j₀ + 1)) (fun d => d < B) (fun d => (d : ℝ) * w (j₀ + d))).symm
    have hhead : ∑ d ∈ (Finset.range (M - j₀ + 1)).filter (fun d => d < B), (d : ℝ) * w (j₀ + d) ≤ (B : ℝ) * S0 := by
      calc _ ≤ ∑ d ∈ (Finset.range (M - j₀ + 1)).filter (fun d => d < B), (B : ℝ) * w (j₀ + d) :=
            Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp hd).2.le) (hw_pos _).le
        _ ≤ ∑ d ∈ Finset.range (M - j₀ + 1), (B : ℝ) * w (j₀ + d) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => mul_nonneg (Nat.cast_nonneg B) (hw_pos _).le
        _ = (B : ℝ) * S0 := (Finset.mul_sum _ _ _).symm
    have htail : ∑ d ∈ (Finset.range (M - j₀ + 1)).filter (fun d => ¬ d < B), (d : ℝ) * w (j₀ + d) ≤ (1 / 2 : ℝ) * S1 + ((B : ℝ) / 2) * S0 := by
      have h1 : ∑ d ∈ (Finset.range (M - j₀ + 1)).filter (fun d => ¬ d < B), (d : ℝ) * w (j₀ + d)
          ≤ ∑ d ∈ (Finset.range (M - j₀ + 1)).filter (fun d => ¬ d < B), (1 / 2 : ℝ) * (((d - B : ℕ) : ℝ) + (B : ℝ)) * w (j₀ + (d - B)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdle := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)
        have hdge : B ≤ d := not_lt.mp (Finset.mem_filter.mp hd).2
        have hcast : ((d - B : ℕ) : ℝ) + (B : ℝ) = (d : ℝ) := by rw [Nat.cast_sub hdge]; ring
        rw [hcast]
        have := mul_le_mul_of_nonneg_left (hshift_right d hdge (by omega)) (Nat.cast_nonneg d)
        linarith only [this, show (d : ℝ) * ((1 / 2 : ℝ) * w (j₀ + (d - B))) = (1 / 2 : ℝ) * (d : ℝ) * w (j₀ + (d - B)) by ring]
      have h2 : ∑ d ∈ (Finset.range (M - j₀ + 1)).filter (fun d => ¬ d < B), (1 / 2 : ℝ) * (((d - B : ℕ) : ℝ) + (B : ℝ)) * w (j₀ + (d - B))
          ≤ ∑ m ∈ Finset.range (M - j₀ + 1), (1 / 2 : ℝ) * ((m : ℝ) + (B : ℝ)) * w (j₀ + m) := by
        have hbij : ∑ d ∈ (Finset.range (M - j₀ + 1)).filter (fun d => ¬ d < B), (1 / 2 : ℝ) * (((d - B : ℕ) : ℝ) + (B : ℝ)) * w (j₀ + (d - B))
            = ∑ m ∈ Finset.range (M - j₀ + 1 - B), (1 / 2 : ℝ) * ((m : ℝ) + (B : ℝ)) * w (j₀ + m) := by
          refine Finset.sum_bij (fun d _ => d - B) ?_ ?_ ?_ ?_
          · intro d hd; have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hd).1; have h2 := not_lt.mp (Finset.mem_filter.mp hd).2; exact Finset.mem_range.mpr (by omega)
          · intro d₁ h1 d₂ h2 heq; have g1 := not_lt.mp (Finset.mem_filter.mp h1).2; have g2 := not_lt.mp (Finset.mem_filter.mp h2).2; omega
          · intro m hm; have hm1 := Finset.mem_range.mp hm
            exact ⟨m + B, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
          · intro d _; rfl
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) fun _ _ _ => by positivity
      have h3 : ∑ m ∈ Finset.range (M - j₀ + 1), (1 / 2 : ℝ) * ((m : ℝ) + (B : ℝ)) * w (j₀ + m)
          = (1 / 2 : ℝ) * S1 + ((B : ℝ) / 2) * S0 := by
        dsimp only [S1, S0]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      linarith only [h1, h2, h3]
    linarith only [hsplit, hhead, htail]
  -- Combine left and right: `|s - j₀| ≤ 6 * B ≤ 18 / √q ≤ 250 / √q`!!
  have hs_diff : |s - (j₀ : ℝ)| ≤ 6 * (B : ℝ) := by
    have hnum : |∑ j ∈ Finset.range (M + 1), ((j : ℝ) - (j₀ : ℝ)) * w j| ≤ 6 * (B : ℝ) * A_fin M q u := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      simp_rw [abs_mul, abs_of_pos (hw_pos _)]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (fun j => j ≤ j₀)]
      have hL1 : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => j ≤ j₀), |(j : ℝ) - (j₀ : ℝ)| * w j
          = ∑ d ∈ Finset.range (j₀ + 1), (d : ℝ) * w (j₀ - d) := by
        refine Finset.sum_bij (fun j _ => j₀ - j) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
        · intro j₁ h1 j₂ h2 heq; have g1 := (Finset.mem_filter.mp h1).2; have g2 := (Finset.mem_filter.mp h2).2; omega
        · intro d hd; have hdle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          exact ⟨j₀ - d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        · intro j hj; have hle := (Finset.mem_filter.mp hj).2
          rw [show j₀ - (j₀ - j) = j by omega, abs_of_nonpos (by linarith only [show (j : ℝ) ≤ (j₀ : ℝ) by exact_mod_cast hle]), Nat.cast_sub hle]; ring
      have hR1 : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => ¬ j ≤ j₀), |(j : ℝ) - (j₀ : ℝ)| * w j
          ≤ ∑ d ∈ Finset.range (M - j₀ + 1), (d : ℝ) * w (j₀ + d) := by
        have hbij : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => ¬ j ≤ j₀), |(j : ℝ) - (j₀ : ℝ)| * w j
            = ∑ d ∈ (Finset.range (M - j₀ + 1)).erase 0, (d : ℝ) * w (j₀ + d) := by
          refine Finset.sum_bij (fun j _ => j - j₀) ?_ ?_ ?_ ?_
          · intro j hj; have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
            have hgt := not_le.mp (Finset.mem_filter.mp hj).2
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          · intro j₁ h1 j₂ h2 heq; have g1 := not_le.mp (Finset.mem_filter.mp h1).2; have g2 := not_le.mp (Finset.mem_filter.mp h2).2; omega
          · intro d hd; have hne := (Finset.mem_erase.mp hd).1; have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hd).2)
            exact ⟨j₀ + d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
          · intro j hj; have hgt := not_le.mp (Finset.mem_filter.mp hj).2
            rw [show j₀ + (j - j₀) = j by omega, abs_of_nonneg (by linarith only [show (j₀ : ℝ) < (j : ℝ) by exact_mod_cast hgt]), Nat.cast_sub hgt.le]
        rw [hbij]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (hw_pos _).le
      have hS0L : ∑ d ∈ Finset.range (j₀ + 1), w (j₀ - d) ≤ A_fin M q u := by
        rw [hA_eq]
        have hbij : ∑ d ∈ Finset.range (j₀ + 1), w (j₀ - d) = ∑ j ∈ Finset.range (j₀ + 1), w j := by
          refine Finset.sum_bij (fun d _ => j₀ - d) ?_ ?_ ?_ ?_
          · intro d hd; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega)
          · intro d₁ h1 d₂ h2 heq; have g1 := Finset.mem_range.mp h1; have g2 := Finset.mem_range.mp h2; omega
          · intro j hj; have hjl := Finset.mem_range.mp hj; exact ⟨j₀ - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro d _; rfl
        rw [hbij]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => (hw_pos _).le
      have hS0R : ∑ d ∈ Finset.range (M - j₀ + 1), w (j₀ + d) ≤ A_fin M q u := by
        rw [hA_eq]
        have hbij : ∑ d ∈ Finset.range (M - j₀ + 1), w (j₀ + d) = ∑ j ∈ (Finset.range (M + 1)).filter (fun j => j₀ ≤ j), w j := by
          refine Finset.sum_bij (fun d _ => j₀ + d) ?_ ?_ ?_ ?_
          · intro d hd; have h1 := Finset.mem_range.mp hd; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
          · intro d₁ _ d₂ _ heq; omega
          · intro j hj; have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; have h2 := (Finset.mem_filter.mp hj).2
            exact ⟨j - j₀, Finset.mem_range.mpr (by omega), by omega⟩
          · intro d _; rfl
        rw [hbij]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (hw_pos _).le
      nlinarith only [hL1, hR1, hmean_left, hmean_right, hS0L, hS0R, Nat.cast_nonneg (α := ℝ) B]
    have hs_eq : s - (j₀ : ℝ) = (∑ j ∈ Finset.range (M + 1), ((j : ℝ) - (j₀ : ℝ)) * w j) / A_fin M q u := by
      dsimp only [s]; rw [div_sub' hA_pos.ne', hA_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hs_eq, abs_div, abs_of_pos hA_pos, div_le_iff₀ hA_pos]
    exact hnum
  have hs_diff_250 : |s - (j₀ : ℝ)| ≤ 250 / Real.sqrt q := by
    have h6 : 6 * (B : ℝ) ≤ 18 / Real.sqrt q := by
      linarith only [hB_le, show 6 * (3 / Real.sqrt q) = 18 / Real.sqrt q by ring]
    have hpos : 0 < 1 / Real.sqrt q := by positivity
    linarith only [hs_diff, h6, hpos, show 18 / Real.sqrt q = 18 * (1 / Real.sqrt q) by ring,
      show 250 / Real.sqrt q = 250 * (1 / Real.sqrt q) by ring]
  -- Deduce `j₀ + 1 ≤ M` directly from `|s - j₀| ≤ 18 / √q` and `s + 100 / √q ≤ M - 10`!
  have hj₀_ltM : j₀ + 1 ≤ M := by
    have hj0_le : (j₀ : ℝ) ≤ s + 18 / Real.sqrt q := by
      linarith only [(abs_le.mp hs_diff).1, hB_le, show 6 * (3 / Real.sqrt q) = 18 / Real.sqrt q by ring]
    have h1 : (j₀ : ℝ) + 1 ≤ (M : ℝ) := by
      have : 0 < 1 / Real.sqrt q := by positivity
      linarith only [hj0_le, hs_hi, this, show 18 / Real.sqrt q = 18 * (1 / Real.sqrt q) by ring,
        show 100 / Real.sqrt q = 100 * (1 / Real.sqrt q) by ring]
    exact_mod_cast h1
  -- Deduce the mode bracket `q (j₀ - 1) + log j₀ ≤ u ≤ q j₀ + log (j₀ + 1)`!
  have hu_lo : q * ((j₀ : ℝ) - 1) + Real.log (j₀ : ℝ) ≤ u := by
    have h1 := hj₀_max (j₀ - 1) (Finset.mem_range.mpr (by omega))
    have hr := hratio (j₀ - 1); rw [show (j₀ - 1) + 1 = j₀ by omega] at hr; rw [hr] at h1
    have h2 := Real.log_le_log zero_lt_one ((le_mul_iff_one_le_right (hw_pos (j₀ - 1))).mp h1)
    rw [Real.log_one, Real.log_exp, Nat.cast_sub hj₀_ge1, Nat.cast_one, sub_add_cancel] at h2
    linarith only [h2]
  have hu_hi : u ≤ q * (j₀ : ℝ) + Real.log ((j₀ : ℝ) + 1) := by
    have h1 := hj₀_max (j₀ + 1) (Finset.mem_range.mpr (by omega))
    rw [hratio j₀] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) ((mul_le_iff_le_one_right (hw_pos j₀)).mp h1)
    rw [Real.log_exp, Real.log_one] at h2
    linarith only [h2]
  have hA_600 : A_fin M q u ≤ (600 / Real.sqrt q) * w j₀ := by
    have h1 : 12 * (B : ℝ) ≤ 600 / Real.sqrt q := by
      have hpos : 0 < 1 / Real.sqrt q := by positivity
      linarith only [hB_le, hpos, show 3 / Real.sqrt q = 3 * (1 / Real.sqrt q) by ring,
        show 600 / Real.sqrt q = 600 * (1 / Real.sqrt q) by ring]
    exact le_trans hA_ub (mul_le_mul_of_nonneg_right h1 (hw_pos j₀).le)
  exact ⟨j₀, hj₀_ge1, hj₀_ltM, hu_lo, hu_hi, hs_diff_250, hA_600⟩

/-! ### Part 4: Wave 140A B7 Exact Weighted Cycle Integral (`p_0 = 1 / 2`) -/

/-- **Wave 140A B7 Exact Weighted Cycle Integral Positivity (`p_0 = 1 / 2`):**
For `0 < λ ≤ Real.log 2 / 2`, `0 < a < 1 / 2` (here `a = 2 / c = 2 / (q L)`), `0 < δ₀ ≤ 1 / 50`,
and `κ = 1 / 2 - a - δ₀ ≥ 0`, assuming either `λ ≤ δ₀ / 2` or `a ≤ 1 / 100` (which holds whenever
`c = 2 λ L` with `L ≥ 200 / δ₀`), the exact `e^{λ x}`-weighted cycle integral
`I(λ, a, κ) = ((1 - a * λ) * (Real.exp λ - 1) - λ * Real.exp (λ * κ)) / λ^2`
satisfies **`I(λ, a, κ) ≥ (3 / 4) * δ₀`** uniformly all the way to `p_0 = 1 / 2` (`λ = (log 2) / 2`)! -/
theorem weighted_cycle_integral_pos {lam a δ₀ : ℝ}
    (hlam0 : 0 < lam) (hlam_hi : lam ≤ Real.log 2 / 2)
    (ha0 : 0 < a) (ha_half : a < 1 / 2)
    (hδ0 : 0 < δ₀) (hδ_hi : δ₀ ≤ 1 / 50)
    (hκ_nn : 0 ≤ 1 / 2 - a - δ₀)
    (hregime : lam ≤ δ₀ / 2 ∨ a ≤ 1 / 100) :
    (3 / 4 : ℝ) * δ₀ * lam ^ 2
      ≤ (1 - a * lam) * (Real.exp lam - 1) - lam * Real.exp (lam * (1 / 2 - a - δ₀)) := by
  set κ : ℝ := 1 / 2 - a - δ₀
  have hlam35 : lam ≤ 35 / 100 := by linarith only [hlam_hi, Real.log_two_lt_d9]
  have hκ_le : κ ≤ 1 / 2 := by dsimp only [κ]; linarith only [ha0, hδ0]
  -- Elementary Taylor lower bound `e^x ≥ 1 + x + x^2 / 2 + x^3 / 6 + x^4 / 24` for `x ≥ 0`:
  have hexp_lb4 : ∀ x : ℝ, 0 ≤ x → 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := fun x hx => by
    have h := Real.sum_le_exp_of_nonneg hx 5
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  -- Elementary Taylor upper bound `e^x ≤ 1 + x + x^2 / 2 + x^3 / 6 + x^4 / 20` for `0 ≤ x ≤ 1 / 4`:
  have hexp_ub4 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 4 → Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 20 := fun x hx hx4 => by
    have h1 := Real.exp_bound (x := x) (n := 5) (by rw [abs_of_nonneg hx]; linarith only [hx4]) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hx] at h1
    have habs := (abs_le.mp h1).2
    have hx5 : x ^ 5 ≤ (1 / 4 : ℝ) * x ^ 4 := by
      have hx4_nn : 0 ≤ x ^ 4 := by positivity
      calc x ^ 5 = x * x ^ 4 := by ring
        _ ≤ (1 / 4 : ℝ) * x ^ 4 := mul_le_mul_of_nonneg_right hx4 hx4_nn
    have hrem : x ^ 4 / 24 + x ^ 5 * ((5 : ℝ) + 1) / (120 * (5 : ℝ)) ≤ x ^ 4 / 20 := by
      have hx4_nn : 0 ≤ x ^ 4 := by positivity
      linarith only [hx5, hx4_nn, show x ^ 5 * ((5 : ℝ) + 1) / (120 * (5 : ℝ)) = x ^ 5 / 100 by ring]
    linarith only [habs, hrem]
  rcases hregime with hsmall | ha_sm
  · -- Case 1: `lam ≤ δ₀ / 2`!
    have he1 : 1 + lam + lam ^ 2 / 2 ≤ Real.exp lam := by
      have := hexp_lb4 lam hlam0.le
      have h3 : 0 ≤ lam ^ 3 / 6 + lam ^ 4 / 24 := by positivity
      linarith only [this, h3]
    have he2 : Real.exp (lam * κ) ≤ 1 + lam * κ + (lam * κ) ^ 2 := by
      have hz0 : 0 ≤ lam * κ := mul_nonneg hlam0.le hκ_nn
      have hz4 : lam * κ ≤ 1 / 4 := by nlinarith only [hlam35, hκ_le, hlam0, hκ_nn]
      have h := hexp_ub4 (lam * κ) hz0 hz4
      have hz2_nn : 0 ≤ (lam * κ) ^ 2 := sq_nonneg _
      have hz3 : (lam * κ) ^ 3 ≤ (1 / 4 : ℝ) * (lam * κ) ^ 2 := by nlinarith only [hz0, hz4, hz2_nn]
      have hz4' : (lam * κ) ^ 4 ≤ (1 / 16 : ℝ) * (lam * κ) ^ 2 := by nlinarith only [hz0, hz4, hz3]
      linarith only [h, hz3, hz4', hz2_nn]
    have h1a_nn : 0 ≤ 1 - a * lam := by nlinarith only [ha_half, hlam35, ha0, hlam0]
    have hm1 := mul_le_mul_of_nonneg_left (show lam + lam ^ 2 / 2 ≤ Real.exp lam - 1 by linarith only [he1]) h1a_nn
    have hm2 := mul_le_mul_of_nonneg_left he2 hlam0.le
    have hrem : (a / 2 + κ ^ 2) * lam ≤ (1 / 4 : ℝ) * δ₀ := by
      have hcoef : a / 2 + κ ^ 2 ≤ 1 / 2 := by nlinarith only [ha_half, hκ_nn, hκ_le]
      nlinarith only [hcoef, hsmall, hlam0]
    nlinarith only [hm1, hm2, hrem, sq_nonneg lam,
      show (1 - a * lam) * (lam + lam ^ 2 / 2) - lam * (1 + lam * κ + (lam * κ) ^ 2)
          = (δ₀ - (a / 2 + κ ^ 2) * lam) * lam ^ 2 by dsimp only [κ]; ring]
  · -- Case 2: `a ≤ 1 / 100` (and `δ₀ ≤ 1 / 50`, `lam ≤ 0.35`)!
    set u : ℝ := a + δ₀
    have hu0 : 0 < u := by linarith only [ha0, hδ0]
    have hu_hi : u ≤ 3 / 100 := by dsimp only [u]; linarith only [ha_sm, hδ_hi]
    have he_lam : lam + lam ^ 2 / 2 + lam ^ 3 / 6 + lam ^ 4 / 24 ≤ Real.exp lam - 1 := by
      linarith only [hexp_lb4 lam hlam0.le]
    have he_half : Real.exp (lam / 2) ≤ 1 + (lam / 2) + (lam / 2) ^ 2 / 2 + (lam / 2) ^ 3 / 6 + (lam / 2) ^ 4 / 20 :=
      hexp_ub4 (lam / 2) (by positivity) (by linarith only [hlam35])
    have he_neg : Real.exp (-(lam * u)) ≤ 1 - lam * u + (lam * u) ^ 2 / 2 := by
      have hz0 : 0 ≤ lam * u := mul_nonneg hlam0.le hu0.le
      have hprod : 1 ≤ (1 - lam * u + (lam * u) ^ 2 / 2) * Real.exp (lam * u) := by
        have hlb : 1 + lam * u + (lam * u) ^ 2 / 2 + (lam * u) ^ 3 / 6 ≤ Real.exp (lam * u) := by
          have h := hexp_lb4 (lam * u) hz0
          have h4 : 0 ≤ (lam * u) ^ 4 / 24 := by positivity
          linarith only [h, h4]
        have hnn : 0 ≤ 1 - lam * u + (lam * u) ^ 2 / 2 := by nlinarith only [sq_nonneg (lam * u - 1)]
        have hmul := mul_le_mul_of_nonneg_left hlb hnn
        have hpoly : 1 ≤ (1 - lam * u + (lam * u) ^ 2 / 2) * (1 + lam * u + (lam * u) ^ 2 / 2 + (lam * u) ^ 3 / 6) := by
          have h3 : 0 ≤ (lam * u) ^ 3 / 6 + (lam * u) ^ 4 / 12 + (lam * u) ^ 5 / 12 := by positivity
          linarith only [h3, show (1 - lam * u + (lam * u) ^ 2 / 2) * (1 + lam * u + (lam * u) ^ 2 / 2 + (lam * u) ^ 3 / 6)
              = 1 + ((lam * u) ^ 3 / 6 + (lam * u) ^ 4 / 12 + (lam * u) ^ 5 / 12) by ring]
        linarith only [hmul, hpoly]
      rw [Real.exp_neg]
      have hmul := mul_le_mul_of_nonneg_right hprod (inv_pos.mpr (Real.exp_pos (lam * u))).le
      rwa [one_mul, mul_inv_cancel_right₀ (Real.exp_pos (lam * u)).ne'] at hmul
    have hsplit_exp : Real.exp (lam * κ) = Real.exp (lam / 2) * Real.exp (-(lam * u)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [κ, u]; ring
    rw [hsplit_exp]
    have h1a_nn : 0 ≤ 1 - a * lam := by nlinarith only [ha_sm, hlam35, ha0, hlam0]
    have hneg_nn : 0 ≤ 1 - lam * u + (lam * u) ^ 2 / 2 := by nlinarith only [sq_nonneg (lam * u - 1)]
    have hm1 := mul_le_mul_of_nonneg_left he_lam h1a_nn
    have hm2 := mul_le_mul_of_nonneg_left (mul_le_mul he_half he_neg (Real.exp_pos _).le (by positivity)) hlam0.le
    -- Compare the two explicit polynomials in `lam, a, δ₀` (`u = a + δ₀ ≤ 0.03`, `lam ≤ 0.35`)!
    have hpoly : (3 / 4 : ℝ) * δ₀ * lam ^ 2
        ≤ (1 - a * lam) * (lam + lam ^ 2 / 2 + lam ^ 3 / 6 + lam ^ 4 / 24)
          - lam * ((1 + (lam / 2) + (lam / 2) ^ 2 / 2 + (lam / 2) ^ 3 / 6 + (lam / 2) ^ 4 / 20) * (1 - lam * u + (lam * u) ^ 2 / 2)) := by
      set R := (1 / 24 - u ^ 2 / 2 + δ₀ / 2) * lam
        + (1 / 24 - 1 / 48 - a / 6 + u / 8 - u ^ 2 / 4) * lam ^ 2
        + (-a / 24 - 1 / 320 + u / 48 - u ^ 2 / 16) * lam ^ 3
        + (u / 320 - u ^ 2 / 96) * lam ^ 4
        + (-u ^ 2 / 640) * lam ^ 5
      have hid : (1 - a * lam) * (lam + lam ^ 2 / 2 + lam ^ 3 / 6 + lam ^ 4 / 24)
            - lam * ((1 + (lam / 2) + (lam / 2) ^ 2 / 2 + (lam / 2) ^ 3 / 6 + (lam / 2) ^ 4 / 20) * (1 - lam * u + (lam * u) ^ 2 / 2))
          = (δ₀ + R) * lam ^ 2 := by dsimp only [R, u]; ring
      rw [hid]
      have hR_nn : 0 ≤ R := by
        dsimp only [R]
        have hc1 : (4 / 100 : ℝ) ≤ 1 / 24 - u ^ 2 / 2 + δ₀ / 2 := by nlinarith only [hu0, hu_hi, hδ0]
        have hc2 : (1 / 100 : ℝ) ≤ 1 / 24 - 1 / 48 - a / 6 + u / 8 - u ^ 2 / 4 := by nlinarith only [ha0, ha_sm, hu0, hu_hi]
        have hc3 : -(1 / 100 : ℝ) ≤ -a / 24 - 1 / 320 + u / 48 - u ^ 2 / 16 := by nlinarith only [ha0, ha_sm, hu0, hu_hi]
        have hc4 : -(1 / 100 : ℝ) ≤ u / 320 - u ^ 2 / 96 := by nlinarith only [hu0, hu_hi]
        have hc5 : -(1 / 100 : ℝ) ≤ -u ^ 2 / 640 := by nlinarith only [hu0, hu_hi]
        have hl2 : lam ^ 2 ≤ (35 / 100 : ℝ) * lam := by nlinarith only [hlam0, hlam35]
        have hl3 : lam ^ 3 ≤ (15 / 100 : ℝ) * lam := by nlinarith only [hl2, hlam0, hlam35]
        have hl4 : lam ^ 4 ≤ (1 / 10 : ℝ) * lam := by nlinarith only [hl3, hlam0, hlam35]
        have hl5 : lam ^ 5 ≤ (1 / 10 : ℝ) * lam := by nlinarith only [hl4, hlam0, hlam35]
        have ht1 : (4 / 100 : ℝ) * lam ≤ (1 / 24 - u ^ 2 / 2 + δ₀ / 2) * lam := mul_le_mul_of_nonneg_right hc1 hlam0.le
        have ht2 : 0 ≤ (1 / 24 - 1 / 48 - a / 6 + u / 8 - u ^ 2 / 4) * lam ^ 2 := mul_nonneg (by linarith only [hc2]) (sq_nonneg lam)
        have ht3 : -(1 / 100 : ℝ) * ((15 / 100 : ℝ) * lam) ≤ (-a / 24 - 1 / 320 + u / 48 - u ^ 2 / 16) * lam ^ 3 :=
          le_trans (by nlinarith only [hl3]) (mul_le_mul_of_nonneg_right hc3 (by positivity))
        have ht4 : -(1 / 100 : ℝ) * ((1 / 10 : ℝ) * lam) ≤ (u / 320 - u ^ 2 / 96) * lam ^ 4 :=
          le_trans (by nlinarith only [hl4]) (mul_le_mul_of_nonneg_right hc4 (by positivity))
        have ht5 : -(1 / 100 : ℝ) * ((1 / 10 : ℝ) * lam) ≤ (-u ^ 2 / 640) * lam ^ 5 :=
          le_trans (by nlinarith only [hl5]) (mul_le_mul_of_nonneg_right hc5 (by positivity))
        linarith only [ht1, ht2, ht3, ht4, ht5, hlam0]
      nlinarith only [hR_nn, hδ0, sq_nonneg lam]
    linarith only [hm1, hm2, hpoly]

/-! ### Part 3b: Variational Curve Specification, First-Moment Lower Bound, and Unified Step Lower Bound -/

/-- Elementary factorial upper bound: `j! ≤ j ^ (j - 1)` for all `j ≥ 1`. -/
lemma factorial_le_pow_pred {j : ℕ} (hj : 1 ≤ j) : (j.factorial : ℝ) ≤ (j : ℝ) ^ (j - 1) := by
  induction j with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      set k := m' + 1
      have hk1 : 1 ≤ k := by omega
      have h1 := ih hk1
      have hpow : (k : ℝ) ^ (k - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (k - 1) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ k) (k - 1)
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hstep : ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (k - 1) = ((k + 1 : ℕ) : ℝ) ^ k := by
        rw [← pow_succ', show k - 1 + 1 = k by omega]
      rw [show k + 1 - 1 = k by omega, hfac]
      calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)
          ≤ ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) ^ k := hstep

/-- Elementary sum of reciprocals of factorials: `∑_{j=0}^M 1 / j! ≤ 3`. -/
lemma sum_inv_factorial_le_three (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (1 : ℝ) / (j.factorial : ℝ) ≤ 3 := by
  have h1 : ∑ j ∈ Finset.range (M + 1), (1 : ℝ) / (j.factorial : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one (M + 1)
    simpa [one_pow] using h
  linarith [Real.exp_one_lt_d9]

/-- Universal quadratic upper bound on `A_fin M q u` for all `q > 0` and `u : ℝ`. -/
lemma A_fin_le_three_mul_exp_quad (M : ℕ) {q : ℝ} (hq0 : 0 < q) (u : ℝ) :
    A_fin M q u ≤ 3 * Real.exp ((u + q / 2) ^ 2 / (2 * q)) := by
  unfold A_fin
  have hpt : ∀ j ∈ Finset.range (M + 1),
      Real.exp (u * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ)
        ≤ Real.exp ((u + q / 2) ^ 2 / (2 * q)) * ((1 : ℝ) / (j.factorial : ℝ)) := fun j _ => by
    have hexp : u * (j : ℝ) - q * (j.choose 2 : ℝ) ≤ (u + q / 2) ^ 2 / (2 * q) := by
      rw [choose_two_cast]
      have hsq : 0 ≤ (q * (j : ℝ) - (u + q / 2)) ^ 2 := sq_nonneg _
      have hid : (u + q / 2) ^ 2 / (2 * q) - (u * (j : ℝ) - q * ((j : ℝ) * ((j : ℝ) - 1) / 2))
          = (q * (j : ℝ) - (u + q / 2)) ^ 2 / (2 * q) := by field_simp [hq0.ne']; ring
      have hnn : 0 ≤ (q * (j : ℝ) - (u + q / 2)) ^ 2 / (2 * q) := div_nonneg hsq (by positivity)
      linarith only [hid, hnn]
    have he := Real.exp_le_exp.mpr hexp
    have hm := mul_le_mul_of_nonneg_right he (show (0 : ℝ) ≤ 1 / (j.factorial : ℝ) by positivity)
    linarith only [hm, show Real.exp (u * (j : ℝ) - q * (j.choose 2 : ℝ)) * (1 / (j.factorial : ℝ))
        = Real.exp (u * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ) by ring]
  calc ∑ j ∈ Finset.range (M + 1), Real.exp (u * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ)
      ≤ ∑ j ∈ Finset.range (M + 1), Real.exp ((u + q / 2) ^ 2 / (2 * q)) * ((1 : ℝ) / (j.factorial : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = Real.exp ((u + q / 2) ^ 2 / (2 * q)) * ∑ j ∈ Finset.range (M + 1), (1 : ℝ) / (j.factorial : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp ((u + q / 2) ^ 2 / (2 * q)) * 3 :=
        mul_le_mul_of_nonneg_left (sum_inv_factorial_le_three M) (Real.exp_pos _).le
    _ = 3 * Real.exp ((u + q / 2) ^ 2 / (2 * q)) := by ring

/-- Elementary `log x ≤ x ^ (1 / 4)` for `x ≥ 10^8` (via `log(x^(1/4)) ≤ x^(1/4) - 1` is too loose; use `log x ≤ 4 * x^(1/4)`? Even simpler: for `y = x^(1/8) ≥ 10`, `log x = 8 * log y ≤ 8 * y ≤ y^2 = x^(1/4)`!). -/
lemma log_le_rpow_quarter {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) : Real.log x ≤ x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := by linarith only [hx]
  set y : ℝ := x ^ (1 / 8 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos _
  have hy10 : 10 ≤ y := by
    have h1 : ((10 : ℝ) ^ 8) ^ (1 / 8 : ℝ) ≤ x ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hx (by norm_num)
    have h2 : ((10 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = (10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [h1, h2]
  have hlog_eq : Real.log x = 8 * Real.log y := by
    dsimp only [y]; rw [Real.log_rpow hx_pos]; ring
  have hy2 : y ^ 2 = x ^ (1 / 4 : ℝ) := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have hlogy : Real.log y ≤ y := by linarith only [Real.log_le_sub_one_of_pos hy_pos]
  nlinarith only [hlog_eq, hlogy, hy2, hy10]

/-- Elementary `x ^ 4 ≤ exp x` for `x ≥ 100` (from `x^4 / 24 ≤ exp x`, wait: `(x/4)^4 / 4! ...` — direct `x^5 / 120 ≤ exp x` gives `x^4 ≤ exp x` for `x ≥ 120`!). -/
lemma pow_four_le_exp {x : ℝ} (hx : 120 ≤ x) : x ^ 4 ≤ Real.exp x := by
  have hx_nn : 0 ≤ x := by linarith only [hx]
  have h := Real.sum_le_exp_of_nonneg hx_nn 6
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have hpos : 0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by positivity
  have h5 : x ^ 4 ≤ x ^ 5 / 120 := by
    have hx4 : 0 ≤ x ^ 4 := by positivity
    nlinarith only [hx, hx4]
  linarith only [h, hpos, h5]

lemma n_ge_of_log_ge {n : ℕ} {q : ℝ} (hL : (10 : ℝ) ^ 8 ≤ Real.log (n : ℝ))
    (hqL : 3 ≤ q * Real.log (n : ℝ)) :
    0 < (n : ℝ) ∧ Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) ∧ Real.log (n : ℝ) ^ 4 ≤ (n : ℝ) ∧
    100 * Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) * q := by
  set L := Real.log (n : ℝ)
  have hL_pos : 0 < L := by linarith only [hL]
  have hq0 : 0 < q := by nlinarith only [hqL, hL_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    subst hn0; simp [L] at hL; linarith
  have hL4 : L ^ 4 ≤ (n : ℝ) := by rw [← Real.exp_log hn_pos]; exact pow_four_le_exp (by linarith only [hL])
  have hL2_ge1 : (10 : ℝ) ^ 8 ≤ L ^ 2 := by nlinarith only [hL]
  have hL2_le_L4 : L ^ 2 ≤ L ^ 4 := by
    have h4 : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    nlinarith only [hL2_ge1, h4]
  have hL2 : L ^ 2 ≤ (n : ℝ) := le_trans hL2_le_L4 hL4
  have hL3 : 100 * L ^ 3 ≤ (n : ℝ) := by
    have h1 : 100 * L ^ 3 ≤ L ^ 4 := by
      have h3 : 0 ≤ L ^ 3 := by positivity
      have heq : L ^ 4 = L * L ^ 3 := by ring
      nlinarith only [hL, h3, heq]
    linarith only [h1, hL4]
  have hnq : 100 * L ^ 2 ≤ (n : ℝ) * q := by
    have hm := mul_le_mul_of_nonneg_right hL3 hq0.le
    have h1 : 100 * L ^ 3 * q = 100 * L ^ 2 * (q * L) := by ring
    have h2 : 0 ≤ 100 * L ^ 2 := by positivity
    nlinarith only [hm, h1, h2, hqL]
  exact ⟨hn_pos, hL2, hL4, hnq⟩

lemma inv_sqrt_le_sqrt_log {q L : ℝ} (hq0 : 0 < q) (hL0 : 0 < L) (hqL : 3 ≤ q * L) :
    1 / Real.sqrt q ≤ Real.sqrt L := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hq0), ← Real.sqrt_mul hL0.le, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by linarith only [hqL, mul_comm L q])

lemma mul_div_sqrt_eq {q c : ℝ} (hq0 : 0 < q) : q * (c / Real.sqrt q) = c * Real.sqrt q := by
  have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  have hq_eq : q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq0.le).symm
  calc q * (c / Real.sqrt q) = (Real.sqrt q * Real.sqrt q) * (c / Real.sqrt q) := by rw [← hq_eq]
    _ = c * Real.sqrt q := by field_simp [hsq]

lemma six_hundred_le_exp_seven : (600 : ℝ) ≤ Real.exp 7 := by
  have h := Real.sum_le_exp_of_nonneg (x := (7 : ℝ)) (by norm_num) 8
  simp [Finset.sum_range_succ, Nat.factorial] at h; linarith

lemma log_factorial_diff_lb {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    -((x : ℝ) - (y : ℝ)) ^ 2 / min (x : ℝ) (y : ℝ)
      ≤ ((x : ℝ) - (y : ℝ)) * Real.log (y : ℝ) - (Real.log (x.factorial : ℝ) - Real.log (y.factorial : ℝ)) := by
  have hlog_fac_diff : ∀ u d : ℕ, 1 ≤ u →
      Real.log ((u + d).factorial : ℝ) - Real.log (u.factorial : ℝ) ≤ (d : ℝ) * Real.log ((u + d : ℕ) : ℝ) ∧
      (d : ℝ) * Real.log (u : ℝ) ≤ Real.log ((u + d).factorial : ℝ) - Real.log (u.factorial : ℝ) := fun u d hu => by
    induction d with
    | zero => simp
    | succ d ih =>
      have hfac_s : ((u + (d + 1)).factorial : ℝ) = ((u + d + 1 : ℕ) : ℝ) * ((u + d).factorial : ℝ) := by
        rw [show u + (d + 1) = (u + d) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      rw [hfac_s, Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
      have hmono1 : Real.log ((u + d : ℕ) : ℝ) ≤ Real.log ((u + d + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (u + d))
      have hmono2 : Real.log (u : ℝ) ≤ Real.log ((u + d + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show u ≤ u + d + 1 by omega))
      constructor
      · have hm := mul_le_mul_of_nonneg_left hmono1 (Nat.cast_nonneg (α := ℝ) d)
        have hcast : ((u + (d + 1) : ℕ) : ℝ) = ((u + d + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        push_cast at ih hm ⊢
        linarith only [ih.1, hm, show ((d : ℝ) + 1) * Real.log ((u : ℝ) + (d : ℝ) + 1)
            = (d : ℝ) * Real.log ((u : ℝ) + (d : ℝ) + 1) + Real.log ((u : ℝ) + (d : ℝ) + 1) by ring]
      · push_cast at hmono2 ⊢
        linarith only [ih.2, hmono2, show ((d : ℝ) + 1) * Real.log (u : ℝ) = (d : ℝ) * Real.log (u : ℝ) + Real.log (u : ℝ) by ring]
  rcases le_total y x with hle | hle
  · set d := x - y
    have hxy : y + d = x := by omega
    have h1 := (hlog_fac_diff y d hy).1; rw [hxy] at h1
    have hd_eq : (d : ℝ) = (x : ℝ) - (y : ℝ) := by dsimp only [d]; rw [Nat.cast_sub hle]
    have hlog_step : Real.log (x : ℝ) - Real.log (y : ℝ) ≤ (d : ℝ) / (y : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy))
      rw [Real.log_div (Nat.cast_pos.mpr hx).ne' (Nat.cast_pos.mpr hy).ne'] at h
      have heq : (x : ℝ) / (y : ℝ) - 1 = (d : ℝ) / (y : ℝ) := by rw [hd_eq]; field_simp [(Nat.cast_pos.mpr hy).ne']
      linarith only [h, heq]
    have hm := mul_le_mul_of_nonneg_left hlog_step (Nat.cast_nonneg (α := ℝ) d)
    have hmin : min (x : ℝ) (y : ℝ) = (y : ℝ) := min_eq_right (by exact_mod_cast hle)
    rw [hmin, ← hd_eq]
    linarith only [h1, hm,
      show -(d : ℝ) ^ 2 / (y : ℝ) = -((d : ℝ) * ((d : ℝ) / (y : ℝ))) by ring,
      show (d : ℝ) * (Real.log (x : ℝ) - Real.log (y : ℝ)) = (d : ℝ) * Real.log (x : ℝ) - (d : ℝ) * Real.log (y : ℝ) by ring]
  · set d := y - x
    have hxy : x + d = y := by omega
    have h1 := (hlog_fac_diff x d hx).2; rw [hxy] at h1
    have hd_eq : (d : ℝ) = (y : ℝ) - (x : ℝ) := by dsimp only [d]; rw [Nat.cast_sub hle]
    have hlog_step : Real.log (y : ℝ) - Real.log (x : ℝ) ≤ (d : ℝ) / (x : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr hy) (Nat.cast_pos.mpr hx))
      rw [Real.log_div (Nat.cast_pos.mpr hy).ne' (Nat.cast_pos.mpr hx).ne'] at h
      have heq : (y : ℝ) / (x : ℝ) - 1 = (d : ℝ) / (x : ℝ) := by rw [hd_eq]; field_simp [(Nat.cast_pos.mpr hx).ne']
      linarith only [h, heq]
    have hm := mul_le_mul_of_nonneg_left hlog_step (Nat.cast_nonneg (α := ℝ) d)
    have hmin : min (x : ℝ) (y : ℝ) = (x : ℝ) := min_eq_left (by exact_mod_cast hle)
    rw [hmin, show ((x : ℝ) - (y : ℝ)) ^ 2 = (d : ℝ) ^ 2 by rw [hd_eq]; ring]
    linarith only [h1, hm,
      show ((x : ℝ) - (y : ℝ)) * Real.log (y : ℝ) = -(d : ℝ) * Real.log (y : ℝ) by rw [hd_eq]; ring,
      show -(d : ℝ) ^ 2 / (x : ℝ) = -((d : ℝ) * ((d : ℝ) / (x : ℝ))) by ring,
      show (d : ℝ) * (Real.log (y : ℝ) - Real.log (x : ℝ)) = (d : ℝ) * Real.log (y : ℝ) - (d : ℝ) * Real.log (x : ℝ) by ring]

/-- **Region I of `Phi_fin`:** For every `k ∈ [1, n * q / (2.5 * L)]`, `Phi_fin N q n k < 0`. -/
theorem Phi_fin_neg_of_k_le {N n : ℕ} {q k : ℝ}
    (hnN : n ≤ N) (hL : (10 : ℝ) ^ 8 ≤ Real.log (n : ℝ))
    (hLN_le : Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hq0 : 0 < q) (hq1 : q ≤ Real.log 2) (hqL : 3 ≤ q * Real.log (n : ℝ))
    (hk1 : 1 ≤ k) (hk_hi : k ≤ (n : ℝ) * q / ((25 / 10 : ℝ) * Real.log (n : ℝ))) :
    Phi_fin N q (n : ℝ) k < 0 := by
  set L := Real.log (n : ℝ)
  have hL_pos : 0 < L := by linarith only [hL]
  have hq_le1 : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    subst hn0; simp [L] at hL; linarith
  have hL4_le_n : L ^ 4 ≤ (n : ℝ) := by
    rw [← Real.exp_log hn_pos]; exact pow_four_le_exp (by linarith only [hL])
  have hlogN_ge_L : L ≤ Real.log (N : ℝ) := Real.log_le_log hn_pos (by exact_mod_cast hnN)
  -- Plug `u := (22 / 10) * L ∈ [0, 4 * log N]` into the `sInf` inside `Phi_fin`:
  set u : ℝ := (22 / 10 : ℝ) * L
  have hu_mem : u ∈ Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ)) := ⟨by positivity, by dsimp only [u]; linarith only [hlogN_ge_L, hL_pos]⟩
  have hcont : Continuous (fun x => k * Real.log (A_fin (2 * N) q x) - x * (n : ℝ)) :=
    (continuous_const.mul ((continuous_A_fin (2 * N) q).log (fun x => (A_fin_pos (2 * N) q x).ne'))).sub
      (continuous_id.mul continuous_const)
  have hU_ne : (Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ))).Nonempty := ⟨u, hu_mem⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn hU_ne hcont.continuousOn
  have hsInf_le : sInf ((fun x => k * Real.log (A_fin (2 * N) q x) - x * (n : ℝ)) '' Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ)))
      ≤ k * Real.log (A_fin (2 * N) q u) - u * (n : ℝ) :=
    csInf_le ⟨k * Real.log (A_fin (2 * N) q u₀) - u₀ * (n : ℝ), fun y ⟨x, hx, hy⟩ => hy ▸ hu₀_min hx⟩ ⟨u, hu_mem, rfl⟩
  have hlogA : Real.log (A_fin (2 * N) q u) ≤ (245 / 100 : ℝ) * L ^ 2 / q + 2 := by
    have hA := A_fin_le_three_mul_exp_quad (2 * N) hq0 u
    have hlog := Real.log_le_log (A_fin_pos (2 * N) q u) hA
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hlog3 : Real.log 3 ≤ 2 := by
      have : (3 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    have hquad : (u + q / 2) ^ 2 / (2 * q) ≤ (245 / 100 : ℝ) * L ^ 2 / q := by
      rw [div_le_div_iff₀ (by positivity) hq0]
      dsimp only [u]
      have hsq : ((22 / 10 : ℝ) * L + q / 2) ^ 2 ≤ (490 / 100 : ℝ) * L ^ 2 := by nlinarith only [hL, hq_le1, hq0]
      have hm := mul_le_mul_of_nonneg_right hsq hq0.le
      linarith only [hm, show (245 / 100 : ℝ) * L ^ 2 * (2 * q) = (490 / 100 : ℝ) * L ^ 2 * q by ring]
    linarith only [hlog, hlog3, hquad]
  have hk_pos : 0 < k := by linarith only [hk1]
  have hklogA : k * Real.log (A_fin (2 * N) q u) ≤ (98 / 100 : ℝ) * (n : ℝ) * L + 2 * k := by
    have h1 := mul_le_mul_of_nonneg_left hlogA hk_pos.le
    have h2 : k * ((245 / 100 : ℝ) * L ^ 2 / q) ≤ (98 / 100 : ℝ) * (n : ℝ) * L := by
      have hm := mul_le_mul_of_nonneg_right hk_hi (show 0 ≤ (245 / 100 : ℝ) * L ^ 2 / q by positivity)
      have heq : (n : ℝ) * q / ((25 / 10 : ℝ) * L) * ((245 / 100 : ℝ) * L ^ 2 / q) = (98 / 100 : ℝ) * (n : ℝ) * L := by
        field_simp [hq0.ne', hL_pos.ne']; ring
      linarith only [hm, heq]
    linarith only [h1, h2, show k * ((245 / 100 : ℝ) * L ^ 2 / q + 2) = k * ((245 / 100 : ℝ) * L ^ 2 / q) + 2 * k by ring]
  have hklogk_nn : 0 ≤ k * Real.log k := mul_nonneg hk_pos.le (Real.log_nonneg hk1)
  have hk_le_n : k ≤ (n : ℝ) := by
    have h1 : q / ((25 / 10 : ℝ) * L) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [hq_le1, hL]
    have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
    linarith only [hk_hi, h2, show (n : ℝ) * q / ((25 / 10 : ℝ) * L) = (n : ℝ) * (q / ((25 / 10 : ℝ) * L)) by ring]
  have hL3_le : L + 3 ≤ (1 / 10 : ℝ) * (n : ℝ) * L := by
    have hn100 : (100 : ℝ) ≤ (n : ℝ) := by
      have h1 : (100 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
      have h2 : L ^ 2 ≤ L ^ 4 := by nlinarith only [hL, h1]
      linarith only [h1, h2, hL4_le_n]
    nlinarith only [hL, hn100]
  unfold Phi_fin
  have hcomb : ((n : ℝ) * L - (n : ℝ) + L + 3) - (k * Real.log k - k) + (k * Real.log (A_fin (2 * N) q u) - u * (n : ℝ)) < 0 := by
    dsimp only [u] at hklogA ⊢
    nlinarith only [hklogA, hklogk_nn, hk_le_n, hL3_le, hL, hn_pos]
  linarith only [hsInf_le, hcomb]

/-- **Region II of `Phi_fin`:** For every `k ∈ [n * q / (1.5 * L), n]`, `Phi_fin N q n k ≥ L + 3 > 0`.
Uses exact two-term convex interpolation between `j = ⌊n / k⌋₊` and `j + 1` so `u * n` cancels identically! -/
theorem Phi_fin_pos_of_k_ge {N n : ℕ} {q k : ℝ}
    (hnN : n ≤ N) (hL : (10 : ℝ) ^ 8 ≤ Real.log (n : ℝ))
    (hq0 : 0 < q) (hq1 : q ≤ Real.log 2) (hqL : 3 ≤ q * Real.log (n : ℝ))
    (hk_lo : (n : ℝ) * q / ((15 / 10 : ℝ) * Real.log (n : ℝ)) ≤ k) (hk_hi : k ≤ (n : ℝ)) :
    Real.log (n : ℝ) + 3 ≤ Phi_fin N q (n : ℝ) k := by
  set L := Real.log (n : ℝ)
  have hL_pos : 0 < L := by linarith only [hL]
  have hq_le1 : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    subst hn0; simp [L] at hL; linarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := by
      have := Real.log_pos (show (1 : ℝ) < Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
      by_contra h; push Not at h
      have := Real.log_nonpos hn_pos.le h; linarith only [this, hL]
    exact_mod_cast this.le
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk_lo
  set s : ℝ := (n : ℝ) / k
  have hs_ge1 : 1 ≤ s := (one_le_div hk_pos).mpr hk_hi
  have hs_le_n : s ≤ (n : ℝ) := by
    have h1 : (n : ℝ) * q / ((15 / 10 : ℝ) * L) ≥ 1 := by
      have ⟨_, _, _, hnq⟩ := n_ge_of_log_ge hL hqL
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      nlinarith only [hnq, hL]
    have hk1 : 1 ≤ k := le_trans h1 hk_lo
    exact div_le_self hn_pos.le hk1
  have hqs_le : q * s ≤ (15 / 10 : ℝ) * L := by
    dsimp only [s]; rw [mul_div_assoc', div_le_iff₀ hk_pos]
    have h := (div_le_iff₀ (show 0 < (15 / 10 : ℝ) * L by positivity)).mp hk_lo
    linarith only [h, show q * (n : ℝ) = (n : ℝ) * q by ring, show (15 / 10 : ℝ) * L * k = k * ((15 / 10 : ℝ) * L) by ring]
  have hs_le_L2 : s ≤ L ^ 2 := by
    have h1 : q * s ≤ q * L ^ 2 := by nlinarith only [hqs_le, hqL, hL_pos]
    nlinarith only [h1, hq0]
  set j : ℕ := ⌊s⌋₊
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hs_ge1).ne'
  have hj_le_s : (j : ℝ) ≤ s := Nat.floor_le (by positivity)
  have hs_lt_j1 : s < (j : ℝ) + 1 := Nat.lt_floor_add_one s
  have hj1_le_2N : j + 1 ≤ 2 * N := by
    have hj_le_n : j ≤ n := by exact_mod_cast le_trans hj_le_s hs_le_n
    omega
  set θ : ℝ := s - (j : ℝ)
  have hθ0 : 0 ≤ θ := by linarith only [hj_le_s]
  have hθ1 : θ ≤ 1 := by linarith only [hs_lt_j1]
  have hU_ne : (Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ))).Nonempty :=
    ⟨0, le_rfl, mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))⟩
  -- Lower-bound `k * log A_fin(u) - u * n` for EVERY `u ∈ [0, 4 log N]` via `(1 - θ) log w_j + θ log w_{j+1}`!
  have hpt_u : ∀ u ∈ Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ)),
      -k * (q * ((s - 1) * (s + 1) / 2) + (s - 1) * Real.log (s + 1))
        ≤ k * Real.log (A_fin (2 * N) q u) - u * (n : ℝ) := fun u _ => by
    have hw_le : ∀ m ≤ 2 * N, u * (m : ℝ) - q * (m.choose 2 : ℝ) - Real.log (m.factorial : ℝ)
        ≤ Real.log (A_fin (2 * N) q u) := fun m hm => by
      have hterm : Real.exp (u * (m : ℝ) - q * (m.choose 2 : ℝ)) / (m.factorial : ℝ) ≤ A_fin (2 * N) q u :=
        Finset.single_le_sum (f := fun i : ℕ => Real.exp (u * (i : ℝ) - q * (i.choose 2 : ℝ)) / (i.factorial : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
      have hlog := Real.log_le_log (by positivity) hterm
      rwa [Real.log_div (Real.exp_pos _).ne' (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne', Real.log_exp] at hlog
    have h1 := hw_le j (by omega)
    have h2 := hw_le (j + 1) hj1_le_2N
    have hconv : (1 - θ) * (u * (j : ℝ) - q * (j.choose 2 : ℝ) - Real.log (j.factorial : ℝ))
          + θ * (u * ((j + 1 : ℕ) : ℝ) - q * ((j + 1).choose 2 : ℝ) - Real.log ((j + 1).factorial : ℝ))
        ≤ Real.log (A_fin (2 * N) q u) := by
      have hm1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - θ by linarith only [hθ1])
      have hm2 := mul_le_mul_of_nonneg_left h2 hθ0
      linarith only [hm1, hm2]
    have hlin : (1 - θ) * (j : ℝ) + θ * ((j + 1 : ℕ) : ℝ) = s := by dsimp only [θ]; push_cast; ring
    have hch_bound : (1 - θ) * (j.choose 2 : ℝ) + θ * ((j + 1).choose 2 : ℝ) ≤ (s - 1) * (s + 1) / 2 := by
      rw [choose_two_cast, choose_two_cast]; push_cast
      have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hs_eq : s = (j : ℝ) + θ := by dsimp only [θ]; ring
      rw [hs_eq]
      nlinarith only [hj1R, sq_nonneg θ]
    have hfac_bound : (1 - θ) * Real.log (j.factorial : ℝ) + θ * Real.log ((j + 1).factorial : ℝ)
        ≤ (s - 1) * Real.log (s + 1) := by
      have hf1 : Real.log (j.factorial : ℝ) ≤ ((j : ℝ) - 1) * Real.log (s + 1) := by
        have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos j)) (factorial_le_pow_pred hj1)
        rw [Real.log_pow, Nat.cast_sub hj1, Nat.cast_one] at h
        refine le_trans h (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hj1) (by linarith only [hj_le_s])) ?_)
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        linarith only [this]
      have hf2 : Real.log ((j + 1).factorial : ℝ) ≤ (j : ℝ) * Real.log (s + 1) := by
        have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos (j + 1))) (factorial_le_pow_pred (by omega : 1 ≤ j + 1))
        rw [Real.log_pow, show j + 1 - 1 = j by omega] at h
        refine le_trans h (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by push_cast; linarith only [hj_le_s])) (Nat.cast_nonneg j))
      have hm1 := mul_le_mul_of_nonneg_left hf1 (show 0 ≤ 1 - θ by linarith only [hθ1])
      have hm2 := mul_le_mul_of_nonneg_left hf2 hθ0
      have hs_sub : (1 - θ) * ((j : ℝ) - 1) + θ * (j : ℝ) = s - 1 := by dsimp only [θ]; ring
      linarith only [hm1, hm2, show (1 - θ) * (((j : ℝ) - 1) * Real.log (s + 1)) + θ * ((j : ℝ) * Real.log (s + 1))
          = ((1 - θ) * ((j : ℝ) - 1) + θ * (j : ℝ)) * Real.log (s + 1) by ring,
        show ((1 - θ) * ((j : ℝ) - 1) + θ * (j : ℝ)) * Real.log (s + 1) = (s - 1) * Real.log (s + 1) by rw [hs_sub]]
    have hlogA_lb : u * s - q * ((s - 1) * (s + 1) / 2) - (s - 1) * Real.log (s + 1) ≤ Real.log (A_fin (2 * N) q u) := by
      have hid : (1 - θ) * (u * (j : ℝ) - q * (j.choose 2 : ℝ) - Real.log (j.factorial : ℝ))
            + θ * (u * ((j + 1 : ℕ) : ℝ) - q * ((j + 1).choose 2 : ℝ) - Real.log ((j + 1).factorial : ℝ))
          = u * ((1 - θ) * (j : ℝ) + θ * ((j + 1 : ℕ) : ℝ))
            - q * ((1 - θ) * (j.choose 2 : ℝ) + θ * ((j + 1).choose 2 : ℝ))
            - ((1 - θ) * Real.log (j.factorial : ℝ) + θ * Real.log ((j + 1).factorial : ℝ)) := by ring
      rw [hid, hlin] at hconv
      nlinarith only [hconv, hch_bound, hfac_bound, hq0]
    have hmul := mul_le_mul_of_nonneg_left hlogA_lb hk_pos.le
    have hks : k * s = (n : ℝ) := mul_div_cancel₀ (n : ℝ) hk_pos.ne'
    have hrew : k * (u * s - q * ((s - 1) * (s + 1) / 2) - (s - 1) * Real.log (s + 1))
        = u * (n : ℝ) - k * (q * ((s - 1) * (s + 1) / 2) + (s - 1) * Real.log (s + 1)) := by
      rw [← hks]; ring
    linarith only [hmul, hrew]
  have hsInf_ge : -k * (q * ((s - 1) * (s + 1) / 2) + (s - 1) * Real.log (s + 1))
      ≤ sInf ((fun u => k * Real.log (A_fin (2 * N) q u) - u * (n : ℝ)) '' Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ))) :=
    le_csInf (hU_ne.image _) fun y ⟨u, hu, hy⟩ => hy ▸ hpt_u u hu
  -- Combine with `(n L - n + L + 3) - (k log k - k)` using `k log k = k L - k log s`:
  have hlogk : Real.log k = L - Real.log s := by
    dsimp only [s, L]; rw [Real.log_div hn_pos.ne' hk_pos.ne']; ring
  have hks : k * s = (n : ℝ) := mul_div_cancel₀ (n : ℝ) hk_pos.ne'
  have hlogs1 : Real.log (s + 1) ≤ (1 / 10 : ℝ) * L := by
    have hs1 : s + 1 ≤ 2 * L ^ 2 := by nlinarith only [hs_le_L2, hL]
    have h1 := Real.log_le_log (by positivity) hs1
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow] at h1
    push_cast at h1
    have hlogL := log_le_rpow_quarter hL
    have hL4 : L ^ (1 / 4 : ℝ) ≤ (1 / 100 : ℝ) * L := by
      have h34 : (100 : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hL (show (0 : ℝ) ≤ 3 / 4 by norm_num)
        have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith only [h, heq]
      have hsp : L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) = L := by rw [← Real.rpow_add hL_pos]; norm_num
      nlinarith only [h34, hsp, Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)]
    linarith only [h1, hlogL, hL4, Real.log_two_lt_d9, hL]
  have hbr_pos : 0 ≤ L - 1 - q * (s + 1) / 2 - Real.log (s + 1) := by
    nlinarith only [hqs_le, hq_le1, hlogs1, hL]
  have hterm_nn : 0 ≤ k * (s - 1) * (L - 1 - q * (s + 1) / 2 - Real.log (s + 1)) :=
    mul_nonneg (mul_nonneg hk_pos.le (by linarith only [hs_ge1])) hbr_pos
  have hklogs_nn : 0 ≤ k * Real.log s := mul_nonneg hk_pos.le (Real.log_nonneg hs_ge1)
  unfold Phi_fin
  have halg : ((n : ℝ) * L - (n : ℝ) + L + 3) - (k * (L - Real.log s) - k)
        + (-k * (q * ((s - 1) * (s + 1) / 2) + (s - 1) * Real.log (s + 1)))
      = L + 3 + k * Real.log s + k * (s - 1) * (L - 1 - q * (s + 1) / 2 - Real.log (s + 1)) := by
    rw [← hks]; ring
  rw [hlogk]
  linarith only [hsInf_ge, halg, hterm_nn, hklogs_nn]

set_option maxHeartbeats 800000 in
/-- **Full Specification of the Variational Curve `T_curve N q n` (`139A §4.1` Lemma 1):**
Proves `T ∈ [n q / (2.5 L), n q / (1.5 L)]`, `Phi_fin N q n T = 0`, existence of an interior saddle
minimizer `u_star ∈ (0, 4 log N)` with `E_{u_star}[J] = s = n / T`, Gaussian mode `j₀` with
`|s - j₀| ≤ 250 / √q` and `A_fin ≤ (600 / √q) * w(j₀)`, sharp location of `q s / 2 - (L - log s)`,
and tight bounds on `Λ := log A_fin(u_star) - log T`. -/
theorem T_curve_spec {N n : ℕ} {q : ℝ}
    (hnN : n ≤ N) (hL : (10 : ℝ) ^ 8 ≤ Real.log (n : ℝ))
    (hLN_le : Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hq0 : 0 < q) (hq1 : q ≤ Real.log 2) (hqL : 3 ≤ q * Real.log (n : ℝ)) :
    let L := Real.log (n : ℝ)
    let T := T_curve N q (n : ℝ)
    let s := (n : ℝ) / T
    (n : ℝ) * q / ((25 / 10 : ℝ) * L) ≤ T ∧
    T ≤ (n : ℝ) * q / ((15 / 10 : ℝ) * L) ∧
    Phi_fin N q (n : ℝ) T = 0 ∧
    ∃ u_star ∈ Set.Ioo (0 : ℝ) (4 * Real.log (N : ℝ)),
      sInf ((fun u => T * Real.log (A_fin (2 * N) q u) - u * (n : ℝ)) '' Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ)))
        = T * Real.log (A_fin (2 * N) q u_star) - u_star * (n : ℝ) ∧
      (∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * (Real.exp (u_star * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ)))
        / A_fin (2 * N) q u_star = s ∧
      (∃ j₀ : ℕ, 1 ≤ j₀ ∧ j₀ + 1 ≤ 2 * N ∧
        q * ((j₀ : ℝ) - 1) + Real.log (j₀ : ℝ) ≤ u_star ∧
        u_star ≤ q * (j₀ : ℝ) + Real.log ((j₀ : ℝ) + 1) ∧
        |s - (j₀ : ℝ)| ≤ 250 / Real.sqrt q ∧
        A_fin (2 * N) q u_star ≤ (600 / Real.sqrt q) * (Real.exp (u_star * (j₀ : ℝ) - q * (j₀.choose 2 : ℝ)) / (j₀.factorial : ℝ))) ∧
      |q * s / 2 - (L - Real.log s)| ≤ 600 * Real.sqrt q / L + 40000 * q * Real.log L / L ∧
      s * (L - 3 * Real.log L - 300) ≤ Real.log (A_fin (2 * N) q u_star) - Real.log T ∧
      Real.log (A_fin (2 * N) q u_star) - Real.log T ≤ s * (L + 300) := by
  intro L T s
  have hL_pos : 0 < L := by linarith only [hL]
  have hq_le1 : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq_le1 : Real.sqrt q ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq_le1
  obtain ⟨hn_pos, hL2_le_n, hL4_le_n, hnq_ge⟩ := n_ge_of_log_ge hL hqL
  have hlogN_ge_L : L ≤ Real.log (N : ℝ) := Real.log_le_log hn_pos (by exact_mod_cast hnN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge_L, hL_pos]
  have hN_ge2 : 2 ≤ N := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by nlinarith only [hL, hL2_le_n]
    have hn2 : 2 ≤ n := by exact_mod_cast h2
    omega
  -- Step 1: Bracket `T` and prove `Phi_fin N q n T = 0`!
  set S_set : Set ℝ := {k : ℝ | 1 ≤ k ∧ k ≤ (n : ℝ) ∧ Phi_fin N q (n : ℝ) k ≤ 0}
  have hklo_ge1 : 1 ≤ (n : ℝ) * q / ((25 / 10 : ℝ) * L) := by
    rw [one_le_div (by positivity)]; nlinarith only [hnq_ge, hL]
  have hklo_le_n : (n : ℝ) * q / ((25 / 10 : ℝ) * L) ≤ (n : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hq_le1, hL, hn_pos]
  have hklo_mem : (n : ℝ) * q / ((25 / 10 : ℝ) * L) ∈ S_set :=
    ⟨hklo_ge1, hklo_le_n, (Phi_fin_neg_of_k_le hnN hL hLN_le hq0 hq1 hqL hklo_ge1 le_rfl).le⟩
  have hS_ne : S_set.Nonempty := ⟨_, hklo_mem⟩
  have hS_bdd : BddAbove S_set := ⟨(n : ℝ), fun _ hx => hx.2.1⟩
  have hT_lo : (n : ℝ) * q / ((25 / 10 : ℝ) * L) ≤ T := le_csSup hS_bdd hklo_mem
  have hT_hi : T ≤ (n : ℝ) * q / ((15 / 10 : ℝ) * L) := by
    refine csSup_le hS_ne fun k hk => ?_
    by_contra hgt; push Not at hgt
    have hpos := Phi_fin_pos_of_k_ge hnN hL hq0 hq1 hqL hgt.le hk.2.1
    linarith only [hpos, hk.2.2, hL_pos]
  have hT_ge1 : 1 ≤ T := le_trans hklo_ge1 hT_lo
  have hT_pos : 0 < T := by linarith only [hT_ge1]
  have hT_lt_n : T < (n : ℝ) := by
    have h1 : (n : ℝ) * q / ((15 / 10 : ℝ) * L) < (n : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith only [hq_le1, hL, hn_pos]
    linarith only [hT_hi, h1]
  have hPhi_T : Phi_fin N q (n : ℝ) T = 0 := by
    have hcontPhi : ContinuousOn (fun k => Phi_fin N q (n : ℝ) k) (Set.Ioi 0) :=
      continuousOn_Phi_fin N hN_ge2 q (n : ℝ)
    have hcontAt : ContinuousAt (fun k => Phi_fin N q (n : ℝ) k) T :=
      hcontPhi.continuousAt (Ioi_mem_nhds hT_pos)
    have hle0 : Phi_fin N q (n : ℝ) T ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hev := hcontAt.eventually (Ioi_mem_nhds hgt)
      rw [Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ0, hδ⟩
      have hlt : T - δ < T := by linarith only [hδ0]
      obtain ⟨k, hk_mem, hk_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
      have hk_le : k ≤ T := le_csSup hS_bdd hk_mem
      have hdist : dist k T < δ := by rw [Real.dist_eq, abs_of_nonpos (by linarith only [hk_le])]; linarith only [hk_gt]
      have hpos : 0 < Phi_fin N q (n : ℝ) k := hδ hdist
      linarith only [hpos, hk_mem.2.2]
    have hge0 : 0 ≤ Phi_fin N q (n : ℝ) T := by
      by_contra hlt; push Not at hlt
      have hev := hcontAt.eventually (Iio_mem_nhds hlt)
      rw [Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ0, hδ⟩
      set δ' := min (δ / 2) ((n : ℝ) - T)
      have hδ'0 : 0 < δ' := lt_min (by positivity) (by linarith only [hT_lt_n])
      have hdist : dist (T + δ') T < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ'0]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδ0])
      have hneg : Phi_fin N q (n : ℝ) (T + δ') < 0 := hδ hdist
      have hmem : T + δ' ∈ S_set := ⟨by linarith only [hT_ge1, hδ'0], by linarith only [min_le_right (δ / 2) ((n : ℝ) - T)], hneg.le⟩
      have hle : T + δ' ≤ T := le_csSup hS_bdd hmem
      linarith only [hle, hδ'0]
    exact le_antisymm hle0 hge0
  -- Basic bounds on `s = n / T`:
  have hs_lo : (15 / 10 : ℝ) * L / q ≤ s := by
    dsimp only [s]; rw [le_div_iff₀ hT_pos]
    have := mul_le_mul_of_nonneg_left hT_hi (show 0 ≤ (15 / 10 : ℝ) * L / q by positivity)
    have heq : (15 / 10 : ℝ) * L / q * ((n : ℝ) * q / ((15 / 10 : ℝ) * L)) = (n : ℝ) := by field_simp [hq0.ne', hL_pos.ne']
    linarith only [this, heq]
  have hs_hi : s ≤ (25 / 10 : ℝ) * L / q := by
    dsimp only [s]; rw [div_le_iff₀ hT_pos]
    have := mul_le_mul_of_nonneg_left hT_lo (show 0 ≤ (25 / 10 : ℝ) * L / q by positivity)
    have heq : (25 / 10 : ℝ) * L / q * ((n : ℝ) * q / ((25 / 10 : ℝ) * L)) = (n : ℝ) := by field_simp [hq0.ne', hL_pos.ne']
    linarith only [this, heq]
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lo
  have hs_ge_L : L ≤ s := by
    have h1 : (15 / 10 : ℝ) * L ≤ (15 / 10 : ℝ) * L / q := le_div_iff₀ hq0 |>.mpr (by nlinarith only [hq_le1, hL_pos])
    linarith only [hs_lo, h1, hL_pos]
  have hs_le_L2 : s ≤ L ^ 2 := by
    have h1 : (25 / 10 : ℝ) * L / q ≤ L ^ 2 := by rw [div_le_iff₀ hq0]; nlinarith only [hqL, hL_pos]
    exact le_trans hs_hi h1
  -- Step 2: Interior minimizer `u_star ∈ (0, 4 log N)` of `g(u) = T * log A_fin(2N, q, u) - u * n`!
  set g : ℝ → ℝ := fun u => T * Real.log (A_fin (2 * N) q u) - u * (n : ℝ)
  set w_u : ℝ → ℕ → ℝ := fun u j => Real.exp (u * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ)
  have hg_cont : Continuous g :=
    (continuous_const.mul ((continuous_A_fin (2 * N) q).log (fun u => (A_fin_pos (2 * N) q u).ne'))).sub
      (continuous_id.mul continuous_const)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g
      (T * ((∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * w_u u j) / A_fin (2 * N) q u) - (n : ℝ)) u := fun u => by
    have hA := hasDerivAt_A_fin (2 * N) q u
    have hlog := hA.log (A_fin_pos (2 * N) q u).ne'
    have h1 := (hlog.const_mul T).fun_sub ((hasDerivAt_id' u).mul_const (n : ℝ))
    simpa only [g, w_u, one_mul] using h1
  have hU_ne : (Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ))).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨u_star, hu_mem, hu_min⟩ := isCompact_Icc.exists_isMinOn hU_ne hg_cont.continuousOn
  have hsInf_eq : sInf (g '' Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ))) = g u_star :=
    le_antisymm (csInf_le ⟨g u_star, fun y ⟨u, hu, hy⟩ => hy ▸ hu_min hu⟩ ⟨u_star, hu_mem, rfl⟩)
      (le_csInf (hU_ne.image _) fun y ⟨u, hu, hy⟩ => hy ▸ hu_min hu)
  -- `u_star > 0`: at `u = 0`, `E_0[J] ≤ 3 < s`, so `g'(0) < 0`!
  have hu_gt0 : 0 < u_star := by
    rcases eq_or_lt_of_le hu_mem.1 with h0 | hpos
    · exfalso
      have hE0 : (∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * w_u 0 j) / A_fin (2 * N) q 0 ≤ 3 := by
        rw [div_le_iff₀ (A_fin_pos (2 * N) q 0)]
        have hsum_le : ∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * w_u 0 j ≤ 3 := by
          have hshift : ∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * w_u 0 j
              ≤ ∑ m ∈ Finset.range (2 * N + 1), (1 : ℝ) / (m.factorial : ℝ) := by
            rw [Finset.sum_range_succ']
            simp only [Nat.cast_zero, zero_mul, add_zero]
            refine le_trans (Finset.sum_le_sum fun m _ => ?_)
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ (2 * N))) fun _ _ _ => by positivity)
            dsimp only [w_u]
            have hexp1 : Real.exp (0 * ((m + 1 : ℕ) : ℝ) - q * ((m + 1).choose 2 : ℝ)) ≤ 1 := by
              rw [Real.exp_le_one_iff]; nlinarith only [hq0, Nat.cast_nonneg (α := ℝ) ((m + 1).choose 2)]
            have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
            rw [hfac, show ((m + 1 : ℕ) : ℝ) * (Real.exp (0 * ((m + 1 : ℕ) : ℝ) - q * ((m + 1).choose 2 : ℝ)) / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)))
                = Real.exp (0 * ((m + 1 : ℕ) : ℝ) - q * ((m + 1).choose 2 : ℝ)) / (m.factorial : ℝ) by field_simp [(show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity)]]
            exact div_le_div_of_nonneg_right hexp1 (by positivity)
          exact le_trans hshift (sum_inv_factorial_le_three (2 * N))
        linarith only [hsum_le, one_le_A_fin (2 * N) q 0]
      have hd0_neg : T * ((∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * w_u 0 j) / A_fin (2 * N) q 0) - (n : ℝ) < 0 := by
        have hTs : T * s = (n : ℝ) := mul_div_cancel₀ (n : ℝ) hT_pos.ne'
        nlinarith only [hE0, hs_ge_L, hL, hT_pos, hTs]
      have hslope := (hg_deriv 0).tendsto_slope_zero_right
      have hev := hslope.eventually (Iio_mem_nhds hd0_neg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ0, hδ⟩
      set t := min (δ / 2) (4 * Real.log (N : ℝ))
      have ht0 : 0 < t := lt_min (by positivity) (by positivity)
      have hdist : dist t 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδ0])
      have hlt : t⁻¹ • (g (0 + t) - g 0) < 0 := hδ hdist ht0
      rw [zero_add, smul_eq_mul] at hlt
      have hglt : g t < g 0 := by nlinarith only [hlt, inv_pos.mpr ht0]
      have hge : g u_star ≤ g t := hu_min ⟨ht0.le, min_le_right _ _⟩
      rw [← h0] at hge; linarith only [hglt, hge]
    · exact hpos
  -- `u_star < 4 * log N`: at `u_hi = 4 * log N`, `E_{u_hi}[J] ≥ 2.7 * log N / q > s`, so `g'(u_hi) > 0`!
  have hu_lt : u_star < 4 * Real.log (N : ℝ) := by
    set u_hi := 4 * Real.log (N : ℝ)
    rcases eq_or_lt_of_le hu_mem.2 with hhi | hlt
    · exfalso
      set J := ⌊(28 / 10 : ℝ) * Real.log (N : ℝ) / q⌋₊
      have hJ_le : (J : ℝ) ≤ (28 / 10 : ℝ) * Real.log (N : ℝ) / q := Nat.floor_le (by positivity)
      have hJ_ge : (28 / 10 : ℝ) * Real.log (N : ℝ) / q - 1 ≤ (J : ℝ) := by
        have h1 := Nat.lt_floor_add_one ((28 / 10 : ℝ) * Real.log (N : ℝ) / q)
        change (28 / 10 : ℝ) * Real.log (N : ℝ) / q < (J : ℝ) + 1 at h1
        linarith only [h1]
      have hJ_le_N : J ≤ N := by
        have h1 : (J : ℝ) ≤ 2 * L ^ 2 := by
          have h2 : (28 / 10 : ℝ) * Real.log (N : ℝ) / q ≤ 2 * L ^ 2 := by
            rw [div_le_iff₀ hq0]; nlinarith only [hLN_le, hqL, hL_pos]
          linarith only [hJ_le, h2]
        have h2L2_n : 2 * L ^ 2 ≤ (n : ℝ) := by
          have h1' : 2 * L ^ 2 ≤ L ^ 4 := by
            have h4 : L ^ 4 = L ^ 2 * L ^ 2 := by ring
            have h2' : (2 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
            nlinarith only [h4, h2']
          linarith only [h1', hL4_le_n]
        have h2 : (J : ℝ) ≤ (N : ℝ) := le_trans h1 (le_trans h2L2_n (by exact_mod_cast hnN))
        exact_mod_cast h2
      have hJ_le_2N : J ≤ 2 * N := by omega
      have hstep_w : ∀ j < J, w_u u_hi j ≤ (1 / 100 : ℝ) * w_u u_hi (j + 1) := fun j hj => by
        have hj_leJ : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj.le
        have hj1_leN : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show j + 1 ≤ N by omega)
        have hlogj1 : Real.log ((j + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hj1_leN
        have hqj : q * (j : ℝ) ≤ (28 / 10 : ℝ) * Real.log (N : ℝ) := by
          have := mul_le_mul_of_nonneg_left (le_trans hj_leJ hJ_le) hq0.le
          rwa [mul_div_cancel₀ _ hq0.ne'] at this
        have hdiff : 10 ≤ u_hi - q * (j : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) := by
          dsimp only [u_hi]; linarith only [hqj, hlogj1, hlogN_ge_L, hL]
        have hrat : w_u u_hi (j + 1) = w_u u_hi j * Real.exp (u_hi - q * (j : ℝ) - Real.log ((j + 1 : ℕ) : ℝ)) := by
          dsimp only [w_u]
          have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
          have hch : ((j + 1).choose 2 : ℝ) = (j.choose 2 : ℝ) + (j : ℝ) := by rw [choose_two_cast, choose_two_cast]; push_cast; ring
          have hj1p : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          rw [hfac, hch]; conv_rhs => rhs; rw [Real.exp_sub, Real.exp_log hj1p]
          rw [div_mul_div_comm, ← Real.exp_add, mul_comm (j.factorial : ℝ)]; congr 2; push_cast; ring
        have he10 : (100 : ℝ) ≤ Real.exp (u_hi - q * (j : ℝ) - Real.log ((j + 1 : ℕ) : ℝ)) := by
          have h1 := Real.exp_le_exp.mpr hdiff
          have h2 : (100 : ℝ) ≤ Real.exp 10 := by
            have := Real.sum_le_exp_of_nonneg (x := (10 : ℝ)) (by norm_num) 4
            simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
          linarith only [h1, h2]
        have hw0 : 0 < w_u u_hi j := by dsimp only [w_u]; positivity
        rw [hrat]; nlinarith only [he10, hw0]
      have hgeom : ∀ d : ℕ, d ≤ J → w_u u_hi (J - d) ≤ (1 / 100 : ℝ) ^ d * w_u u_hi J := by
        intro d hd; induction d with
        | zero => simp
        | succ d ih =>
          have h1 := ih (by omega)
          have h2 := hstep_w (J - (d + 1)) (by omega)
          rw [show J - (d + 1) + 1 = J - d by omega] at h2
          calc w_u u_hi (J - (d + 1)) ≤ (1 / 100 : ℝ) * w_u u_hi (J - d) := h2
            _ ≤ (1 / 100 : ℝ) * ((1 / 100 : ℝ) ^ d * w_u u_hi J) := mul_le_mul_of_nonneg_left h1 (by norm_num)
            _ = (1 / 100 : ℝ) ^ (d + 1) * w_u u_hi J := by rw [pow_succ']; ring
      have hlow_sum : ∑ j ∈ Finset.range J, w_u u_hi j ≤ (1 / 50 : ℝ) * w_u u_hi J := by
        have hbij : ∑ j ∈ Finset.range J, w_u u_hi j = ∑ d ∈ Finset.range J, w_u u_hi (J - (d + 1)) := by
          refine Finset.sum_bij (fun j _ => J - 1 - j) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
          · intro j₁ h1 j₂ h2 heq; have g1 := Finset.mem_range.mp h1; have g2 := Finset.mem_range.mp h2; omega
          · intro d hd; have := Finset.mem_range.mp hd; exact ⟨J - 1 - d, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j hj; have := Finset.mem_range.mp hj; congr 1; omega
        rw [hbij]
        calc ∑ d ∈ Finset.range J, w_u u_hi (J - (d + 1))
            ≤ ∑ d ∈ Finset.range J, (1 / 100 : ℝ) ^ (d + 1) * w_u u_hi J :=
              Finset.sum_le_sum fun d hd => hgeom (d + 1) (by have := Finset.mem_range.mp hd; omega)
          _ = (∑ d ∈ Finset.range J, (1 / 100 : ℝ) ^ (d + 1)) * w_u u_hi J := (Finset.sum_mul _ _ _).symm
          _ ≤ (1 / 50 : ℝ) * w_u u_hi J := by
              refine mul_le_mul_of_nonneg_right ?_ (by dsimp only [w_u]; positivity)
              have hgs : ∑ d ∈ Finset.range J, (1 / 100 : ℝ) ^ (d + 1)
                  = (1 / 100 : ℝ) * ((1 - (1 / 100 : ℝ) ^ J) / (1 - 1 / 100)) := by
                simp_rw [pow_succ']; rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]; ring
              rw [hgs]; have hnn : 0 ≤ (1 / 100 : ℝ) ^ J := by positivity
              linarith only [hnn, show (1 / 100 : ℝ) * ((1 - (1 / 100 : ℝ) ^ J) / (1 - 1 / 100)) = (1 - (1 / 100 : ℝ) ^ J) / 99 by ring]
      have hwJ_le : w_u u_hi J ≤ ∑ j ∈ (Finset.range (2 * N + 1)).filter (fun j => J ≤ j), w_u u_hi j :=
        Finset.single_le_sum (f := fun j => w_u u_hi j) (fun _ _ => by dsimp only [w_u]; positivity)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩)
      have hsplitA : A_fin (2 * N) q u_hi = (∑ j ∈ Finset.range J, w_u u_hi j)
          + ∑ j ∈ (Finset.range (2 * N + 1)).filter (fun j => J ≤ j), w_u u_hi j := by
        have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range (2 * N + 1)) (fun j => j < J) (fun j => w_u u_hi j)).symm
        have hf1 : (Finset.range (2 * N + 1)).filter (fun j => j < J) = Finset.range J := by ext j; simp; omega
        have hf2 : (Finset.range (2 * N + 1)).filter (fun j => ¬ j < J) = (Finset.range (2 * N + 1)).filter (fun j => J ≤ j) := by ext j; simp
        rw [hf1, hf2] at h1; exact h1
      have htail_ge : (98 / 100 : ℝ) * A_fin (2 * N) q u_hi ≤ ∑ j ∈ (Finset.range (2 * N + 1)).filter (fun j => J ≤ j), w_u u_hi j := by
        have htail_nn : 0 ≤ ∑ j ∈ (Finset.range (2 * N + 1)).filter (fun j => J ≤ j), w_u u_hi j :=
          Finset.sum_nonneg fun _ _ => by dsimp only [w_u]; positivity
        linarith only [hsplitA, hlow_sum, hwJ_le, htail_nn]
      have hEhi : (27 / 10 : ℝ) * Real.log (N : ℝ) / q ≤ (∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * w_u u_hi j) / A_fin (2 * N) q u_hi := by
        rw [le_div_iff₀ (A_fin_pos (2 * N) q u_hi)]
        have hnum : (J : ℝ) * ((98 / 100 : ℝ) * A_fin (2 * N) q u_hi) ≤ ∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * w_u u_hi j := by
          calc (J : ℝ) * ((98 / 100 : ℝ) * A_fin (2 * N) q u_hi)
              ≤ (J : ℝ) * ∑ j ∈ (Finset.range (2 * N + 1)).filter (fun j => J ≤ j), w_u u_hi j :=
                mul_le_mul_of_nonneg_left htail_ge (Nat.cast_nonneg J)
            _ = ∑ j ∈ (Finset.range (2 * N + 1)).filter (fun j => J ≤ j), (J : ℝ) * w_u u_hi j := Finset.mul_sum _ _ _
            _ ≤ ∑ j ∈ (Finset.range (2 * N + 1)).filter (fun j => J ≤ j), (j : ℝ) * w_u u_hi j :=
                Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp hj).2) (by dsimp only [w_u]; positivity)
            _ ≤ ∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * w_u u_hi j :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by dsimp only [w_u]; positivity
        have hJ27 : (27 / 10 : ℝ) * Real.log (N : ℝ) / q ≤ (J : ℝ) * (98 / 100 : ℝ) := by
          have h1 : (28 / 10 : ℝ) * (Real.log (N : ℝ) / q) ≥ 100 := by
            rw [ge_iff_le, ← mul_div_assoc, le_div_iff₀ hq0]; nlinarith only [hq_le1, hlogN_ge_L, hL]
          have hJ_ge' : (28 / 10 : ℝ) * (Real.log (N : ℝ) / q) - 1 ≤ (J : ℝ) := by
            linarith only [hJ_ge, show (28 / 10 : ℝ) * Real.log (N : ℝ) / q = (28 / 10 : ℝ) * (Real.log (N : ℝ) / q) by ring]
          linarith only [hJ_ge', h1, show (27 / 10 : ℝ) * Real.log (N : ℝ) / q = (27 / 10 : ℝ) * (Real.log (N : ℝ) / q) by ring]
        have hm := mul_le_mul_of_nonneg_right hJ27 (A_fin_pos (2 * N) q u_hi).le
        linarith only [hm, hnum]
      have hd_pos : 0 < T * ((∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * w_u u_hi j) / A_fin (2 * N) q u_hi) - (n : ℝ) := by
        have hTs : T * s = (n : ℝ) := mul_div_cancel₀ (n : ℝ) hT_pos.ne'
        have hgt : s < (27 / 10 : ℝ) * Real.log (N : ℝ) / q := by
          have h1 : (25 / 10 : ℝ) * L / q < (27 / 10 : ℝ) * Real.log (N : ℝ) / q :=
            div_lt_div_of_pos_right (by linarith only [hlogN_ge_L, hL_pos]) hq0
          linarith only [hs_hi, h1]
        nlinarith only [hEhi, hgt, hT_pos, hTs]
      have hslope := (hg_deriv u_hi).tendsto_slope_zero_left
      have hev := hslope.eventually (Ioi_mem_nhds hd_pos)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ0, hδ⟩
      set t := min (δ / 2) u_hi
      have ht0 : 0 < t := lt_min (by positivity) (by positivity)
      have hdist : dist (-t) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδ0])
      have hgt0 : 0 < (-t)⁻¹ • (g (u_hi + -t) - g u_hi) := hδ hdist (show (-t : ℝ) < 0 by linarith only [ht0])
      rw [smul_eq_mul, inv_neg] at hgt0
      have hglt : g (u_hi - t) < g u_hi := by
        have h1 : 0 < t⁻¹ := inv_pos.mpr ht0
        have h2 : g (u_hi + -t) - g u_hi < 0 := by nlinarith only [hgt0, h1]
        have h3 : u_hi + -t = u_hi - t := by ring
        rw [h3] at h2; linarith only [h2]
      have hge : g u_star ≤ g (u_hi - t) := hu_min ⟨show 0 ≤ u_hi - t by linarith only [min_le_right (δ / 2) u_hi], show u_hi - t ≤ u_hi by linarith only [ht0]⟩
      rw [hhi] at hge; linarith only [hglt, hge]
    · exact hlt
  -- Stationarity `g'(u_star) = 0`, i.e., `E_{u_star}[J] = s`!
  have hloc : IsLocalMin g u_star := hu_min.isLocalMin (Icc_mem_nhds hu_gt0 hu_lt)
  have hderiv0 := hloc.hasDerivAt_eq_zero (hg_deriv u_star)
  have hEu_eq : (∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * w_u u_star j) / A_fin (2 * N) q u_star = s := by
    dsimp only [s]; rw [eq_div_iff hT_pos.ne']
    linarith only [hderiv0, show T * ((∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * w_u u_star j) / A_fin (2 * N) q u_star)
        = ((∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * w_u u_star j) / A_fin (2 * N) q u_star) * T by ring]
  -- Step 3: Apply `tilted_weights_mode_concentration` to get mode `j₀`!
  have hqs_ge100 : 100 ≤ q * s := by
    have := mul_le_mul_of_nonneg_left hs_lo hq0.le; rw [mul_div_cancel₀ _ hq0.ne'] at this; linarith only [this, hL]
  have hs_hi_M : s + 100 / Real.sqrt q ≤ ((2 * N : ℕ) : ℝ) - 10 := by
    have hsq_inv : 1 / Real.sqrt q ≤ Real.sqrt L := inv_sqrt_le_sqrt_log hq0 hL_pos hqL
    have hsqrtL : Real.sqrt L ≤ L := by rw [Real.sqrt_le_left hL_pos.le]; nlinarith only [hL]
    have h2N_ge : 2 * (n : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by push_cast; exact_mod_cast (show 2 * n ≤ 2 * N by omega)
    have h100L : 100 * L + 10 ≤ (n : ℝ) := by nlinarith only [hL, hL2_le_n]
    linarith only [hs_le_L2, hsq_inv, hsqrtL, h100L, hL2_le_n, h2N_ge, show 100 / Real.sqrt q = 100 * (1 / Real.sqrt q) by ring]
  obtain ⟨j₀, hj₀_ge1, hj₀_ltM, hu_lo, hu_hi, hs_j₀_raw, hA_600⟩ :=
    tilted_weights_mode_concentration (M := 2 * N) hq0 hq_le1 hu_gt0
      (by rwa [show (∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * (Real.exp (u_star * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ))) / A_fin (2 * N) q u_star = s from hEu_eq])
      (by rwa [show (∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * (Real.exp (u_star * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ))) / A_fin (2 * N) q u_star = s from hEu_eq])
  have hs_j₀ : |s - (j₀ : ℝ)| ≤ 250 / Real.sqrt q := by
    rwa [show (∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * (Real.exp (u_star * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ))) / A_fin (2 * N) q u_star = s from hEu_eq] at hs_j₀_raw
  -- Step 4: Deduce sharp location of `q s / 2 - (L - log s)` and bounds on `Λ := log A_fin(u_star) - log T`!
  have hPhi_eq : ((n : ℝ) * L - (n : ℝ) + L + 3) - (T * Real.log T - T) + (T * Real.log (A_fin (2 * N) q u_star) - u_star * (n : ℝ)) = 0 := by
    have h1 := hPhi_T; unfold Phi_fin at h1; rw [hsInf_eq] at h1; exact h1
  have hT_div : s * (L - 1) + (L + 3) / T - (Real.log T - 1) + (Real.log (A_fin (2 * N) q u_star) - u_star * s) = 0 := by
    have h1 : T * (s * (L - 1) + (L + 3) / T - (Real.log T - 1) + (Real.log (A_fin (2 * N) q u_star) - u_star * s)) = 0 := by
      have hTs : T * s = (n : ℝ) := mul_div_cancel₀ (n : ℝ) hT_pos.ne'
      have hdiv : T * ((L + 3) / T) = L + 3 := mul_div_cancel₀ _ hT_pos.ne'
      have hid : T * (s * (L - 1) + (L + 3) / T - (Real.log T - 1) + (Real.log (A_fin (2 * N) q u_star) - u_star * s))
          = (T * s) * L - (T * s) + T * ((L + 3) / T) - (T * Real.log T - T) + (T * Real.log (A_fin (2 * N) q u_star) - u_star * (T * s)) := by ring
      rw [hid, hTs, hdiv]; dsimp only [L] at hPhi_eq ⊢; linarith only [hPhi_eq]
    exact (mul_eq_zero.mp h1).resolve_left hT_pos.ne'
  have hlogT_eq : Real.log T = L - Real.log s := by
    dsimp only [s, L]; rw [Real.log_div hn_pos.ne' hT_pos.ne']; ring
  -- Bound `log A_fin(u_star) - log w(j₀) ∈ [0, log(600 / √q)]`:
  have hwj0_pos : 0 < w_u u_star j₀ := by dsimp only [w_u]; positivity
  have hwj0_le_A : w_u u_star j₀ ≤ A_fin (2 * N) q u_star :=
    Finset.single_le_sum (f := fun j => w_u u_star j) (fun _ _ => by dsimp only [w_u]; positivity) (Finset.mem_range.mpr (by omega))
  have hlogA_lo : Real.log (w_u u_star j₀) ≤ Real.log (A_fin (2 * N) q u_star) := Real.log_le_log hwj0_pos hwj0_le_A
  have hlogA_hi : Real.log (A_fin (2 * N) q u_star) ≤ Real.log (w_u u_star j₀) + Real.log (600 / Real.sqrt q) := by
    have h := Real.log_le_log (A_fin_pos (2 * N) q u_star) hA_600
    rwa [Real.log_mul (by positivity) hwj0_pos.ne', add_comm] at h
  have hlog600 : Real.log (600 / Real.sqrt q) ≤ Real.log L + 7 := by
    have hsq_inv : 1 / Real.sqrt q ≤ L :=
      le_trans (inv_sqrt_le_sqrt_log hq0 hL_pos hqL) (by rw [Real.sqrt_le_left hL_pos.le]; nlinarith only [hL])
    have h1 : 600 / Real.sqrt q ≤ Real.exp 7 * L := by
      have hm := mul_le_mul six_hundred_le_exp_seven hsq_inv (by positivity) (Real.exp_pos 7).le
      linarith only [hm, show 600 * (1 / Real.sqrt q) = 600 / Real.sqrt q by ring]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (Real.exp_pos 7).ne' hL_pos.ne', Real.log_exp] at h2; linarith only [h2]
  -- Compare `j₀` with `s`: `j₀ ≥ s / 2` and `j₀ ≤ 2 * s`!
  have h250_le_s2 : 250 / Real.sqrt q ≤ s / 2 := by
    have h1 : 250 / Real.sqrt q ≤ 250 * Real.sqrt L := by
      have h2 := inv_sqrt_le_sqrt_log hq0 hL_pos hqL
      linarith only [h2, show 250 / Real.sqrt q = 250 * (1 / Real.sqrt q) by ring]
    have hsqrtL : 250 * Real.sqrt L ≤ L / 2 := by
      have hsq : Real.sqrt L ≤ L / 500 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hL]
      linarith only [hsq]
    linarith only [h1, hsqrtL, hs_ge_L]
  have hj0_ge_s2 : s / 2 ≤ (j₀ : ℝ) := by linarith only [(abs_le.mp hs_j₀).2, h250_le_s2]
  have hj0_le_2s : (j₀ : ℝ) ≤ 2 * s := by linarith only [(abs_le.mp hs_j₀).1, h250_le_s2]
  have hj0_pos : (0 : ℝ) < (j₀ : ℝ) := by linarith only [hj0_ge_s2, hs_pos]
  -- Expand `log w(j₀) - u_star * s` around `s` using exact quadratic + Stirling!
  have hlogs_le : Real.log s ≤ 2 * Real.log L := by
    have h := Real.log_le_log hs_pos hs_le_L2; rw [Real.log_pow] at h; push_cast at h; exact h
  have hlogj0_le : Real.log (j₀ : ℝ) ≤ 2 * Real.log L + 1 := by
    have h1 : (j₀ : ℝ) ≤ 2 * L ^ 2 := by linarith only [hj0_le_2s, hs_le_L2]
    have h2 := Real.log_le_log hj0_pos h1
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow] at h2; push_cast at h2
    linarith only [h2, Real.log_two_lt_d9]
  -- Error bound on `log w(j₀) - u_star * s - (-q s^2 / 2 + q s / 2 - s log s + s)`:
  have hlogw_approx : |Real.log (w_u u_star j₀) - u_star * s - (-q * s ^ 2 / 2 + q * s / 2 - s * Real.log s + s)|
      ≤ 550 / Real.sqrt q + 35000 + 3 * Real.log L := by
    have hlogw_eq : Real.log (w_u u_star j₀) = u_star * (j₀ : ℝ) - q * (j₀.choose 2 : ℝ) - Real.log (j₀.factorial : ℝ) := by
      dsimp only [w_u]; rw [Real.log_div (Real.exp_pos _).ne' (Nat.cast_pos.mpr (Nat.factorial_pos j₀)).ne', Real.log_exp]
    rw [hlogw_eq, choose_two_cast]
    -- Exact algebraic decomposition:
    have hst1 := stirling_le_log_factorial hj₀_ge1
    have hst2 := log_factorial_le_stirling hj₀_ge1
    have hu_err : |u_star - q * (j₀ : ℝ) - Real.log (j₀ : ℝ)| ≤ 2 := by
      have hlog_inc : Real.log ((j₀ : ℝ) + 1) - Real.log (j₀ : ℝ) ≤ 1 := by
        rw [← Real.log_div (by positivity) hj0_pos.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < (j₀ : ℝ) + 1 by positivity) hj0_pos)
        have h1 : ((j₀ : ℝ) + 1) / (j₀ : ℝ) - 1 = 1 / (j₀ : ℝ) := by field_simp [hj0_pos.ne']; ring
        have hj1R : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀_ge1
        have h2 : 1 / (j₀ : ℝ) ≤ 1 := (div_le_one hj0_pos).mpr hj1R
        linarith only [h, h1, h2]
      rw [abs_le]; constructor <;> linarith only [hu_lo, hu_hi, hq_le1, hlog_inc]
    have hterm1 : |-(u_star - q * (j₀ : ℝ) - Real.log (j₀ : ℝ)) * (s - (j₀ : ℝ))| ≤ 500 / Real.sqrt q := by
      rw [abs_mul, abs_neg]
      have := mul_le_mul hu_err hs_j₀ (abs_nonneg _) (by norm_num)
      linarith only [this, show (2 : ℝ) * (250 / Real.sqrt q) = 500 / Real.sqrt q by ring]
    have hterm2 : |q * (s - (j₀ : ℝ)) ^ 2 / 2 - q * (s - (j₀ : ℝ)) / 2| ≤ 32000 := by
      have hsq : q * (s - (j₀ : ℝ)) ^ 2 / 2 ≤ 31250 := by
        have h1 : (s - (j₀ : ℝ)) ^ 2 ≤ (250 / Real.sqrt q) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs_j₀ 2
        rw [div_pow, Real.sq_sqrt hq0.le] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hq0.le
        rw [mul_div_cancel₀ _ hq0.ne'] at h2; linarith only [h2]
      have hlin : |q * (s - (j₀ : ℝ)) / 2| ≤ 125 := by
        rw [abs_div, abs_mul, abs_of_pos hq0, abs_of_pos (zero_lt_two (α := ℝ))]
        have h1 := mul_le_mul_of_nonneg_left hs_j₀ hq0.le
        have hq_sq : q * (250 / Real.sqrt q) = 250 * Real.sqrt q := mul_div_sqrt_eq hq0
        rw [hq_sq] at h1; linarith only [h1, hsq_le1]
      have hnn : 0 ≤ q * (s - (j₀ : ℝ)) ^ 2 / 2 := by positivity
      rw [abs_le] at hlin ⊢; constructor <;> linarith only [hsq, hlin.1, hlin.2, hnn]
    have hterm3 : |s * (Real.log s - Real.log (j₀ : ℝ)) - (s - (j₀ : ℝ))| ≤ 100 := by
      -- Convexity of `x ↦ x log x - x` gives `0 ≤ s (log s - log j₀) - (s - j₀) ≤ (s - j₀)^2 / j₀`!
      have hge0 : 0 ≤ s * (Real.log s - Real.log (j₀ : ℝ)) - (s - (j₀ : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hj0_pos hs_pos)
        rw [Real.log_div hj0_pos.ne' hs_pos.ne'] at h
        have hm := mul_le_mul_of_nonneg_left h hs_pos.le
        have heq : s * ((j₀ : ℝ) / s - 1) = (j₀ : ℝ) - s := by field_simp [hs_pos.ne']
        linarith only [hm, heq, show s * (Real.log (j₀ : ℝ) - Real.log s) = -(s * (Real.log s - Real.log (j₀ : ℝ))) by ring]
      have hle : s * (Real.log s - Real.log (j₀ : ℝ)) - (s - (j₀ : ℝ)) ≤ (s - (j₀ : ℝ)) ^ 2 / (j₀ : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hs_pos hj0_pos)
        rw [Real.log_div hs_pos.ne' hj0_pos.ne'] at h
        have hm := mul_le_mul_of_nonneg_left h hs_pos.le
        have heq : s * (s / (j₀ : ℝ) - 1) - (s - (j₀ : ℝ)) = (s - (j₀ : ℝ)) ^ 2 / (j₀ : ℝ) := by field_simp [hj0_pos.ne']
        linarith only [hm, heq]
      have hquad_le : (s - (j₀ : ℝ)) ^ 2 / (j₀ : ℝ) ≤ 100 := by
        have h1 : (s - (j₀ : ℝ)) ^ 2 ≤ 62500 / q := by
          have h := pow_le_pow_left₀ (abs_nonneg _) hs_j₀ 2
          rw [sq_abs, div_pow, Real.sq_sqrt hq0.le] at h; norm_num at h; exact h
        rw [div_le_iff₀ hj0_pos]
        have h2 : 62500 / q ≤ 100 * (j₀ : ℝ) := by
          have hqs_big : (15 / 10 : ℝ) * L ≤ q * s := by
            have := mul_le_mul_of_nonneg_left hs_lo hq0.le; rwa [mul_div_cancel₀ _ hq0.ne'] at this
          rw [div_le_iff₀ hq0]; nlinarith only [hj0_ge_s2, hqs_big, hL, hq0]
        linarith only [h1, h2]
      rw [abs_of_nonneg hge0]; exact le_trans hle hquad_le
    have hrem_st : |Real.log (j₀.factorial : ℝ) - ((j₀ : ℝ) * Real.log (j₀ : ℝ) - (j₀ : ℝ))| ≤ 2 * Real.log L + 2 := by
      rw [abs_le]; constructor <;> linarith only [hst1, hst2, hlogj0_le]
    have hid : u_star * (j₀ : ℝ) - q * ((j₀ : ℝ) * ((j₀ : ℝ) - 1) / 2) - Real.log (j₀.factorial : ℝ) - u_star * s
          - (-q * s ^ 2 / 2 + q * s / 2 - s * Real.log s + s)
        = -(u_star - q * (j₀ : ℝ) - Real.log (j₀ : ℝ)) * (s - (j₀ : ℝ))
          + (q * (s - (j₀ : ℝ)) ^ 2 / 2 - q * (s - (j₀ : ℝ)) / 2)
          + (s * (Real.log s - Real.log (j₀ : ℝ)) - (s - (j₀ : ℝ)))
          - (Real.log (j₀.factorial : ℝ) - ((j₀ : ℝ) * Real.log (j₀ : ℝ) - (j₀ : ℝ))) := by ring
    rw [hid]
    rw [abs_le] at hterm1 hterm2 hterm3 hrem_st ⊢
    have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL])
    have hsq_pos_inv : 0 < 1 / Real.sqrt q := by positivity
    constructor <;> linarith only [hterm1.1, hterm1.2, hterm2.1, hterm2.2, hterm3.1, hterm3.2, hrem_st.1, hrem_st.2, hlogL_pos, hsq_pos_inv,
      show 500 / Real.sqrt q = 500 * (1 / Real.sqrt q) by ring, show 550 / Real.sqrt q = 550 * (1 / Real.sqrt q) by ring]
  -- Plug `hlogw_approx` into `hT_div` to get `|s * (L - log s - q s / 2 + q / 2) - L| ≤ ...`:
  have hs_eq_err : |s * (L - Real.log s - q * s / 2 + q / 2) - L| ≤ 600 / Real.sqrt q + 36000 + 6 * Real.log L := by
    have hLT : (L + 3) / T ≤ 1 := by
      have hT_big : L + 3 ≤ T := by
        have h1 : (n : ℝ) * q / ((25 / 10 : ℝ) * L) ≥ L + 3 := by
          rw [ge_iff_le, le_div_iff₀ (by positivity)]; nlinarith only [hnq_ge, hL]
        linarith only [hT_lo, h1]
      exact (div_le_one hT_pos).mpr hT_big
    have hLT_nn : 0 ≤ (L + 3) / T := by positivity
    have hdiff_id : s * (L - Real.log s - q * s / 2 + q / 2) - L
        = -(Real.log (A_fin (2 * N) q u_star) - Real.log (w_u u_star j₀))
          - (Real.log (w_u u_star j₀) - u_star * s - (-q * s ^ 2 / 2 + q * s / 2 - s * Real.log s + s))
          - (L + 3) / T - Real.log s - 1 := by
      have h1 := hT_div; rw [hlogT_eq] at h1; linarith only [h1,
        show s * (L - Real.log s - q * s / 2 + q / 2) - L
          = s * (L - 1) - (L - Real.log s - 1) + (-q * s ^ 2 / 2 + q * s / 2 - s * Real.log s + s) - Real.log s - 1 by ring]
    rw [hdiff_id]
    rw [abs_le] at hlogw_approx ⊢
    have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL])
    have hsq_pos_inv : 0 < 1 / Real.sqrt q := by positivity
    have hlogs_nn : 0 ≤ Real.log s := Real.log_nonneg (by linarith only [hs_ge_L, hL])
    constructor <;> linarith only [hlogw_approx.1, hlogw_approx.2, hlogA_lo, hlogA_hi, hlog600, hLT, hLT_nn, hlogs_le, hlogs_nn, hlogL_pos, hsq_pos_inv,
      show 550 / Real.sqrt q = 550 * (1 / Real.sqrt q) by ring, show 600 / Real.sqrt q = 600 * (1 / Real.sqrt q) by ring]
  -- Divide by `s` to obtain `|q s / 2 - (L - log s)| ≤ 600 √q / L + 40000 q log L / L`!
  have hqs_sharp : |q * s / 2 - (L - Real.log s)| ≤ 600 * Real.sqrt q / L + 40000 * q * Real.log L / L := by
    have hdiv_s : |L - Real.log s - q * s / 2 + (q / 2 - L / s)| ≤ (600 / Real.sqrt q + 36000 + 6 * Real.log L) / s := by
      have hid : L - Real.log s - q * s / 2 + (q / 2 - L / s) = (s * (L - Real.log s - q * s / 2 + q / 2) - L) / s := by
        field_simp [hs_pos.ne']; ring
      rw [hid, abs_div, abs_of_pos hs_pos]
      exact div_le_div_of_nonneg_right hs_eq_err hs_pos.le
    have herr_s : (600 / Real.sqrt q + 36000 + 6 * Real.log L) / s ≤ 400 * Real.sqrt q / L + 25000 * q * Real.log L / L := by
      have h1 : (600 / Real.sqrt q) / s ≤ 400 * Real.sqrt q / L := by
        rw [div_div, div_le_div_iff₀ (mul_pos hsq_pos hs_pos) hL_pos]
        have hqs15 : (15 / 10 : ℝ) * L ≤ q * s := by
          have := mul_le_mul_of_nonneg_left hs_lo hq0.le; rwa [mul_div_cancel₀ _ hq0.ne'] at this
        have hsq2 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
        have hrew : 400 * Real.sqrt q * (Real.sqrt q * s) = 400 * (q * s) := by
          calc 400 * Real.sqrt q * (Real.sqrt q * s) = 400 * ((Real.sqrt q * Real.sqrt q) * s) := by ring
            _ = 400 * (q * s) := by rw [hsq2]
        linarith only [hqs15, hrew]
      have h2 : (36000 + 6 * Real.log L) / s ≤ 25000 * q * Real.log L / L := by
        have hlogL10 : 10 ≤ Real.log L := by
          have : Real.exp 10 ≤ L := by
            have := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 10
            rw [← Real.exp_natCast_mul] at this; norm_num at this; linarith only [this, hL]
          have := Real.log_le_log (Real.exp_pos 10) this; rwa [Real.log_exp] at this
        have hnum : 36000 + 6 * Real.log L ≤ 37500 * Real.log L := by linarith only [hlogL10]
        refine le_trans (div_le_div_of_nonneg_right hnum hs_pos.le) ?_
        refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hs_lo) ?_
        have heq : 37500 * Real.log L / ((15 / 10 : ℝ) * L / q) = 25000 * q * Real.log L / L := by
          field_simp [hq0.ne', hL_pos.ne']; ring
        linarith only [heq]
      linarith only [h1, h2, show (600 / Real.sqrt q + 36000 + 6 * Real.log L) / s
          = (600 / Real.sqrt q) / s + (36000 + 6 * Real.log L) / s by ring]
    -- First rough bound `|q s / 2 - L| ≤ 3 * log L`:
    have hqs_rough : |q * s / 2 - L| ≤ 3 * Real.log L := by
      have hqls : |q / 2 - L / s| ≤ 1 := by
        have h1 : 0 ≤ L / s := by positivity
        have h2 : L / s ≤ q := by
          rw [div_le_iff₀ hs_pos]
          have hqs15 : (15 / 10 : ℝ) * L ≤ q * s := by
            have := mul_le_mul_of_nonneg_left hs_lo hq0.le; rwa [mul_div_cancel₀ _ hq0.ne'] at this
          linarith only [hqs15, hL_pos]
        rw [abs_le]; constructor <;> linarith only [h1, h2, hq0, hq_le1]
      have hsmall : 400 * Real.sqrt q / L + 25000 * q * Real.log L / L ≤ 1 := by
        have hlogL := log_le_rpow_quarter hL
        have hL4 : L ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * L := by
          have h34 : (100000 : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
            have h := Real.rpow_le_rpow (by positivity) hL (show (0 : ℝ) ≤ 3 / 4 by norm_num)
            have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            linarith only [h, heq]
          have hsp : L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) = L := by rw [← Real.rpow_add hL_pos]; norm_num
          nlinarith only [h34, hsp, Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)]
        have h1 : 400 * Real.sqrt q / L ≤ 1 / 2 := by rw [div_le_iff₀ hL_pos]; nlinarith only [hsq_le1, hL]
        have h2 : 25000 * q * Real.log L / L ≤ 1 / 2 := by
          rw [div_le_iff₀ hL_pos]; nlinarith only [hq_le1, hlogL, hL4, hq0, hL_pos]
        linarith only [h1, h2]
      have hlogL10 : 10 ≤ Real.log L := by
        have : Real.exp 10 ≤ L := by
          have := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 10
          rw [← Real.exp_natCast_mul] at this; norm_num at this; linarith only [this, hL]
        have := Real.log_le_log (Real.exp_pos 10) this; rwa [Real.log_exp] at this
      rw [abs_le] at hdiv_s hqls ⊢
      have hlogs_nn : 0 ≤ Real.log s := Real.log_nonneg (by linarith only [hs_ge_L, hL])
      constructor <;> linarith only [hdiv_s.1, hdiv_s.2, herr_s, hsmall, hqls.1, hqls.2, hlogs_le, hlogs_nn, hlogL10]
    -- Now refine `|q / 2 - L / s| = |q s / 2 - L| / s ≤ 3 * log L / s ≤ 2 * q * log L / L`!
    have hqls_fine : |q / 2 - L / s| ≤ 2 * q * Real.log L / L := by
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL])
      have hid : q / 2 - L / s = (q * s / 2 - L) / s := by field_simp [hs_pos.ne']
      rw [hid, abs_div, abs_of_pos hs_pos]
      refine le_trans (div_le_div_of_nonneg_right hqs_rough hs_pos.le) ?_
      refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hs_lo) ?_
      have heq : 3 * Real.log L / ((15 / 10 : ℝ) * L / q) = 2 * q * Real.log L / L := by field_simp [hq0.ne', hL_pos.ne']; ring
      linarith only [heq]
    rw [abs_le] at hdiv_s hqls_fine ⊢
    have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL])
    have hsq_L_pos : 0 < Real.sqrt q / L := by positivity
    have hqlogL_pos : 0 < q * Real.log L / L := by positivity
    constructor <;> linarith only [hdiv_s.1, hdiv_s.2, herr_s, hqls_fine.1, hqls_fine.2, hsq_L_pos, hqlogL_pos,
      show 400 * Real.sqrt q / L = 400 * (Real.sqrt q / L) by ring,
      show 600 * Real.sqrt q / L = 600 * (Real.sqrt q / L) by ring,
      show 25000 * q * Real.log L / L = 25000 * (q * Real.log L / L) by ring,
      show 2 * q * Real.log L / L = 2 * (q * Real.log L / L) by ring,
      show 40000 * q * Real.log L / L = 40000 * (q * Real.log L / L) by ring]
  -- Step 5: Exact bounds on `Λ := log A_fin(u_star) - log T = s * (u_star - L + 1) - 1 - (L + 3) / T`!
  have hΛ_eq : Real.log (A_fin (2 * N) q u_star) - Real.log T = s * (u_star - L + 1) - 1 - (L + 3) / T := by
    linarith only [hT_div]
  have hLT_le1 : (L + 3) / T ≤ 1 := by
    have h1 : L + 3 ≤ (n : ℝ) * q / ((25 / 10 : ℝ) * L) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hnq_ge, hL]
    exact (div_le_one hT_pos).mpr (le_trans h1 hT_lo)
  have hLT_nn : 0 ≤ (L + 3) / T := by positivity
  -- Bound `u_star - L + 1`:
  have hqs_err1 : |q * s / 2 - (L - Real.log s)| ≤ 1 := by
    have hlogL := log_le_rpow_quarter hL
    have hL4 : L ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * L := by
      have h34 : (100000 : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hL (show (0 : ℝ) ≤ 3 / 4 by norm_num)
        have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith only [h, heq]
      have hsp : L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) = L := by rw [← Real.rpow_add hL_pos]; norm_num
      nlinarith only [h34, hsp, Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)]
    have h1 : 600 * Real.sqrt q / L ≤ 1 / 2 := by rw [div_le_iff₀ hL_pos]; nlinarith only [hsq_le1, hL]
    have h2 : 40000 * q * Real.log L / L ≤ 1 / 2 := by
      rw [div_le_iff₀ hL_pos]; nlinarith only [hq_le1, hlogL, hL4, hq0, hL_pos]
    linarith only [hqs_sharp, h1, h2]
  have hqj0_diff : |q * (j₀ : ℝ) - q * s| ≤ 250 := by
    rw [show q * (j₀ : ℝ) - q * s = -(q * (s - (j₀ : ℝ))) by ring, abs_neg, abs_mul, abs_of_pos hq0]
    have h1 := mul_le_mul_of_nonneg_left hs_j₀ hq0.le
    rw [mul_div_sqrt_eq hq0] at h1; linarith only [h1, hsq_le1]
  have hlogj0_diff : Real.log s - 1 ≤ Real.log (j₀ : ℝ) ∧ Real.log ((j₀ : ℝ) + 1) ≤ Real.log s + 2 := by
    constructor
    · have h1 := Real.log_le_log (by positivity) hj0_ge_s2
      rw [Real.log_div hs_pos.ne' two_ne_zero] at h1; linarith only [h1, Real.log_two_lt_d9]
    · have h1 : (j₀ : ℝ) + 1 ≤ 3 * s := by linarith only [hj0_le_2s, hs_ge_L, hL]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) hs_pos.ne'] at h2
      have hlog3 : Real.log 3 ≤ 2 := by
        have : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
      linarith only [h2, hlog3]
  have hΛ_lo : s * (L - 3 * Real.log L - 300) ≤ Real.log (A_fin (2 * N) q u_star) - Real.log T := by
    rw [hΛ_eq]
    have hu_lb : L - Real.log s - 260 ≤ u_star - L + 1 := by
      rw [abs_le] at hqs_err1 hqj0_diff
      linarith only [hu_lo, hqs_err1.1, hqj0_diff.1, hlogj0_diff.1, hq_le1]
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL])
    have h1 : L - 3 * Real.log L - 290 ≤ u_star - L + 1 := by linarith only [hu_lb, hlogs_le, hlogL_nn]
    nlinarith only [h1, hs_ge_L, hL, hLT_le1]
  have hΛ_hi : Real.log (A_fin (2 * N) q u_star) - Real.log T ≤ s * (L + 300) := by
    rw [hΛ_eq]
    have hlogs_nn : 0 ≤ Real.log s := Real.log_nonneg (by linarith only [hs_ge_L, hL])
    have hu_ub : u_star - L + 1 ≤ L + 260 := by
      rw [abs_le] at hqs_err1 hqj0_diff
      linarith only [hu_hi, hqs_err1.2, hqj0_diff.2, hlogj0_diff.2, hlogs_nn]
    nlinarith only [hu_ub, hs_pos, hLT_nn]
  exact ⟨hT_lo, hT_hi, hPhi_T, u_star, ⟨hu_gt0, hu_lt⟩, hsInf_eq, hEu_eq,
    ⟨j₀, hj₀_ge1, hj₀_ltM, hu_lo, hu_hi, hs_j₀, hA_600⟩, hqs_sharp, hΛ_lo, hΛ_hi⟩

/-- **First-Moment Lower Bound in `G(n, p)`:** `P_{G(n, p)}(χ ≤ ⌊T_curve N q n - 1⌋₊) ≤ 1 / n`. -/
theorem T_lower_bound_gnp {N n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hnN : n ≤ N) (hL : (10 : ℝ) ^ 8 ≤ Real.log (n : ℝ))
    (hLN_le : Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hqL : 3 ≤ (-Real.log (1 - p)) * Real.log (n : ℝ)) :
    let q := -Real.log (1 - p)
    gnpProb n p (fun G => G.chromaticNumber ≤ (⌊T_curve N q (n : ℝ) - 1⌋₊ : ℕ∞)) ≤ 1 / (n : ℝ) := by
  intro q
  have h1p_pos : 0 < 1 - p := by linarith only [hp1]
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith only [hL]
  have hq0 : 0 < q := by nlinarith only [hqL, hL_pos]
  have hp_pos : 0 < p := by
    by_contra h; push Not at h
    have hpz : p = 0 := le_antisymm h hp0
    subst hpz; simp [q] at hq0
  have hq1 : q ≤ Real.log 2 := by
    dsimp only [q]
    have h := Real.log_le_log (by norm_num) (show (1 / 2 : ℝ) ≤ 1 - p by linarith only [hp1])
    rw [one_div, Real.log_inv] at h; linarith only [h]
  set L := Real.log (n : ℝ)
  set T := T_curve N q (n : ℝ)
  set s := (n : ℝ) / T
  obtain ⟨hT_lo, hT_hi, hPhi_T, u_star, hu_mem, hsInf_eq, _, _, _, hΛ_lo, _⟩ :=
    T_curve_spec hnN hL hLN_le hq0 hq1 hqL
  obtain ⟨hn_pos, hL2_le_n, _, hnq_ge⟩ := n_ge_of_log_ge hL hqL
  have hT_ge2 : 2 ≤ T := by
    have h1 : 2 ≤ (n : ℝ) * q / ((25 / 10 : ℝ) * L) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hnq_ge, hL]
    linarith only [hT_lo, h1]
  set k := ⌊T - 1⌋₊
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith only [hT_ge2])).ne'
  have hk_le_T1 : (k : ℝ) ≤ T - 1 := Nat.floor_le (by linarith only [hT_ge2])
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hT_pos : 0 < T := by linarith only [hT_ge2]
  have hkn : k ≤ n := by
    have h1 : T ≤ (n : ℝ) := le_trans hT_hi (by rw [div_le_iff₀ (by positivity)]; nlinarith only [hq1, Real.log_two_lt_d9, hL, hn_pos])
    exact_mod_cast (by linarith only [hk_le_T1, h1] : (k : ℝ) ≤ (n : ℝ))
  have hPhi_k : Phi_fin N q (n : ℝ) (k : ℝ) ≤ -L := by
    have hcont : Continuous (fun u => (k : ℝ) * Real.log (A_fin (2 * N) q u) - u * (n : ℝ)) :=
      (continuous_const.mul ((continuous_A_fin (2 * N) q).log (fun u => (A_fin_pos (2 * N) q u).ne'))).sub
        (continuous_id.mul continuous_const)
    have hU_ne : (Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ))).Nonempty := ⟨u_star, hu_mem.1.le, hu_mem.2.le⟩
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn hU_ne hcont.continuousOn
    have hsInf_k : sInf ((fun u => (k : ℝ) * Real.log (A_fin (2 * N) q u) - u * (n : ℝ)) '' Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ)))
        ≤ (k : ℝ) * Real.log (A_fin (2 * N) q u_star) - u_star * (n : ℝ) :=
      csInf_le ⟨(k : ℝ) * Real.log (A_fin (2 * N) q u₀) - u₀ * (n : ℝ), fun y ⟨u, hu, hy⟩ => hy ▸ hu₀_min hu⟩ ⟨u_star, ⟨hu_mem.1.le, hu_mem.2.le⟩, rfl⟩
    have hconv := xlogx_sub_ge (x := T) (h := (k : ℝ) - T) hT_pos (by linarith only [hk_pos])
    rw [show T + ((k : ℝ) - T) = (k : ℝ) by ring] at hconv
    have hPhi_diff : Phi_fin N q (n : ℝ) (k : ℝ) - Phi_fin N q (n : ℝ) T
        ≤ -(T - (k : ℝ)) * (Real.log (A_fin (2 * N) q u_star) - Real.log T) := by
      unfold Phi_fin; rw [hsInf_eq]
      linarith only [hsInf_k, hconv,
        show -(((k : ℝ) - T) * Real.log T) + ((k : ℝ) - T) * Real.log (A_fin (2 * N) q u_star)
          = -(T - (k : ℝ)) * (Real.log (A_fin (2 * N) q u_star) - Real.log T) by ring]
    have hlogL := log_le_rpow_quarter hL
    have hL4 : L ^ (1 / 4 : ℝ) ≤ (1 / 100 : ℝ) * L := by
      have h34 : (100 : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hL (show (0 : ℝ) ≤ 3 / 4 by norm_num)
        have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith only [h, heq]
      have hsp : L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) = L := by rw [← Real.rpow_add hL_pos]; norm_num
      nlinarith only [h34, hsp, Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)]
    have hs_ge10 : 10 ≤ s := by
      dsimp only [s]; rw [le_div_iff₀ hT_pos]
      have h1 : 10 * ((n : ℝ) * q / ((15 / 10 : ℝ) * L)) ≤ (n : ℝ) := by
        rw [show 10 * ((n : ℝ) * q / ((15 / 10 : ℝ) * L)) = (n : ℝ) * (10 * q / ((15 / 10 : ℝ) * L)) by ring]
        refine mul_le_of_le_one_right hn_pos.le ?_
        rw [div_le_one (by positivity)]; nlinarith only [hq1, Real.log_two_lt_d9, hL]
      nlinarith only [hT_hi, h1]
    have hΛ_ge_L : L ≤ Real.log (A_fin (2 * N) q u_star) - Real.log T := by
      have hbr : L / 2 ≤ L - 3 * Real.log L - 300 := by linarith only [hlogL, hL4, hL]
      nlinarith only [hΛ_lo, hbr, hs_ge10, hL]
    have hT_k : 1 ≤ T - (k : ℝ) := by linarith only [hk_le_T1]
    dsimp only [T] at hPhi_diff hT_k hΛ_ge_L
    nlinarith only [hPhi_diff, hPhi_T, hT_k, hΛ_ge_L, hL_pos]
  have hN2 : 2 ≤ N := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by nlinarith only [hL, hL2_le_n]
    have hn2 : 2 ≤ n := by exact_mod_cast h2
    omega
  refine le_trans (gnpProb_chromaticNumber_le_exp_Phi_fin (N := N) (n := n) (k := k) hN2 hk1 hkn (by omega) hp_pos (by linarith only [hp1])) ?_
  calc Real.exp (Phi_fin N q (n : ℝ) (k : ℝ))
      ≤ Real.exp (-L) := Real.exp_le_exp.mpr hPhi_k
    _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, inv_eq_one_div]

/-- **First-Moment Lower Bound in `G(n, ⌊p C(n, 2)⌋)`:** `P_{G(n, ⌊p C(n, 2)⌋)}(χ ≤ ⌊T_curve N q n - 1⌋₊) ≤ 1 / n`. -/
theorem T_lower_bound_gnm {N n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hnN : n ≤ N) (hL : (10 : ℝ) ^ 8 ≤ Real.log (n : ℝ))
    (hLN_le : Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hqL : 3 ≤ (-Real.log (1 - p)) * Real.log (n : ℝ)) :
    let q := -Real.log (1 - p)
    gnmProb n ⌊p * (n.choose 2 : ℝ)⌋₊ (fun G => G.chromaticNumber ≤ (⌊T_curve N q (n : ℝ) - 1⌋₊ : ℕ∞)) ≤ 1 / (n : ℝ) := by
  intro q
  have h1p_pos : 0 < 1 - p := by linarith only [hp1]
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith only [hL]
  have hq0 : 0 < q := by nlinarith only [hqL, hL_pos]
  have hp_pos : 0 < p := by
    by_contra h; push Not at h
    have hpz : p = 0 := le_antisymm h hp0
    subst hpz; simp [q] at hq0
  have hq1 : q ≤ Real.log 2 := by
    dsimp only [q]
    have h := Real.log_le_log (by norm_num) (show (1 / 2 : ℝ) ≤ 1 - p by linarith only [hp1])
    rw [one_div, Real.log_inv] at h; linarith only [h]
  set L := Real.log (n : ℝ)
  set T := T_curve N q (n : ℝ)
  set s := (n : ℝ) / T
  obtain ⟨hT_lo, hT_hi, hPhi_T, u_star, hu_mem, hsInf_eq, _, _, _, hΛ_lo, _⟩ :=
    T_curve_spec hnN hL hLN_le hq0 hq1 hqL
  obtain ⟨hn_pos, hL2_le_n, _, hnq_ge⟩ := n_ge_of_log_ge hL hqL
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ (n : ℝ) by nlinarith only [hL, hL2_le_n])
  have hT_ge2 : 2 ≤ T := by
    have h1 : 2 ≤ (n : ℝ) * q / ((25 / 10 : ℝ) * L) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hnq_ge, hL]
    linarith only [hT_lo, h1]
  set k := ⌊T - 1⌋₊
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith only [hT_ge2])).ne'
  have hk_le_T1 : (k : ℝ) ≤ T - 1 := Nat.floor_le (by linarith only [hT_ge2])
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hT_pos : 0 < T := by linarith only [hT_ge2]
  have hkn : k ≤ n := by
    have h1 : T ≤ (n : ℝ) := le_trans hT_hi (by rw [div_le_iff₀ (by positivity)]; nlinarith only [hq1, Real.log_two_lt_d9, hL, hn_pos])
    exact_mod_cast (by linarith only [hk_le_T1, h1] : (k : ℝ) ≤ (n : ℝ))
  have hPhi_k : Phi_fin N q (n : ℝ) (k : ℝ) ≤ -L := by
    have hcont : Continuous (fun u => (k : ℝ) * Real.log (A_fin (2 * N) q u) - u * (n : ℝ)) :=
      (continuous_const.mul ((continuous_A_fin (2 * N) q).log (fun u => (A_fin_pos (2 * N) q u).ne'))).sub
        (continuous_id.mul continuous_const)
    have hU_ne : (Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ))).Nonempty := ⟨u_star, hu_mem.1.le, hu_mem.2.le⟩
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn hU_ne hcont.continuousOn
    have hsInf_k : sInf ((fun u => (k : ℝ) * Real.log (A_fin (2 * N) q u) - u * (n : ℝ)) '' Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ)))
        ≤ (k : ℝ) * Real.log (A_fin (2 * N) q u_star) - u_star * (n : ℝ) :=
      csInf_le ⟨(k : ℝ) * Real.log (A_fin (2 * N) q u₀) - u₀ * (n : ℝ), fun y ⟨u, hu, hy⟩ => hy ▸ hu₀_min hu⟩ ⟨u_star, ⟨hu_mem.1.le, hu_mem.2.le⟩, rfl⟩
    have hconv := xlogx_sub_ge (x := T) (h := (k : ℝ) - T) hT_pos (by linarith only [hk_pos])
    rw [show T + ((k : ℝ) - T) = (k : ℝ) by ring] at hconv
    have hPhi_diff : Phi_fin N q (n : ℝ) (k : ℝ) - Phi_fin N q (n : ℝ) T
        ≤ -(T - (k : ℝ)) * (Real.log (A_fin (2 * N) q u_star) - Real.log T) := by
      unfold Phi_fin; rw [hsInf_eq]
      linarith only [hsInf_k, hconv,
        show -(((k : ℝ) - T) * Real.log T) + ((k : ℝ) - T) * Real.log (A_fin (2 * N) q u_star)
          = -(T - (k : ℝ)) * (Real.log (A_fin (2 * N) q u_star) - Real.log T) by ring]
    have hlogL := log_le_rpow_quarter hL
    have hL4 : L ^ (1 / 4 : ℝ) ≤ (1 / 100 : ℝ) * L := by
      have h34 : (100 : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hL (show (0 : ℝ) ≤ 3 / 4 by norm_num)
        have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith only [h, heq]
      have hsp : L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) = L := by rw [← Real.rpow_add hL_pos]; norm_num
      nlinarith only [h34, hsp, Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)]
    have hs_ge10 : 10 ≤ s := by
      dsimp only [s]; rw [le_div_iff₀ hT_pos]
      have h1 : 10 * ((n : ℝ) * q / ((15 / 10 : ℝ) * L)) ≤ (n : ℝ) := by
        rw [show 10 * ((n : ℝ) * q / ((15 / 10 : ℝ) * L)) = (n : ℝ) * (10 * q / ((15 / 10 : ℝ) * L)) by ring]
        refine mul_le_of_le_one_right hn_pos.le ?_
        rw [div_le_one (by positivity)]; nlinarith only [hq1, Real.log_two_lt_d9, hL]
      nlinarith only [hT_hi, h1]
    have hΛ_ge_L : L ≤ Real.log (A_fin (2 * N) q u_star) - Real.log T := by
      have hbr : L / 2 ≤ L - 3 * Real.log L - 300 := by linarith only [hlogL, hL4, hL]
      nlinarith only [hΛ_lo, hbr, hs_ge10, hL]
    have hT_k : 1 ≤ T - (k : ℝ) := by linarith only [hk_le_T1]
    dsimp only [T] at hPhi_diff hT_k hΛ_ge_L
    nlinarith only [hPhi_diff, hPhi_T, hT_k, hΛ_ge_L, hL_pos]
  have hN2 : 2 ≤ N := by omega
  refine le_trans (gnmProb_chromaticNumber_le_exp_Phi_fin (N := N) (n := n) (k := k) hN2 hn2 hk1 hkn (by omega) hp_pos hp1) ?_
  calc Real.exp (Phi_fin N q (n : ℝ) (k : ℝ))
      ≤ Real.exp (-L) := Real.exp_le_exp.mpr hPhi_k
    _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, inv_eq_one_div]

/-- Elementary falling-factorial ratio lower bound: for `2 * b^2 ≤ n`,
`b * log n - log (b!) - 2 * b^2 / n ≤ log (n.choose b)`. -/
lemma log_choose_ge_sub {n b : ℕ} (hb1 : 1 ≤ b) (hb2 : 2 * b ^ 2 ≤ n) :
    (b : ℝ) * Real.log (n : ℝ) - Real.log (b.factorial : ℝ) - 2 * (b : ℝ) ^ 2 / (n : ℝ)
      ≤ Real.log (n.choose b : ℝ) := by
  have hbn : b ≤ n := by nlinarith only [hb1, hb2]
  have hb_lt_n : b < n := by nlinarith only [hb1, hb2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have hfac_pos : (0 : ℝ) < (b.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos b)
  -- `n.choose b * b! = n.descFactorial b ≥ (n - b)^b = n^b * (1 - b / n)^b`:
  have hdesc : ((n - b : ℕ) : ℝ) ^ b ≤ (n.choose b : ℝ) * (b.factorial : ℝ) := by
    have hnat : (n - b) ^ b ≤ n.descFactorial b := by
      have hgen : ∀ k ≤ b, (n - b) ^ k ≤ n.descFactorial k := by
        intro k hk; induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Nat.descFactorial_succ]
          exact mul_le_mul (by omega : n - b ≤ n - k) (ih (by omega)) (Nat.zero_le _) (Nat.zero_le _)
      exact hgen b le_rfl
    have hEq : n.choose b * b.factorial = n.descFactorial b := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    exact_mod_cast hEq.symm ▸ hnat
  have hnb_pos : (0 : ℝ) < ((n - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1sub : (n : ℝ) * (1 - (b : ℝ) / (n : ℝ)) = ((n - b : ℕ) : ℝ) := by
    rw [Nat.cast_sub hbn]; field_simp [hn_pos.ne']
  have h1sub_ge : 1 / 2 ≤ 1 - (b : ℝ) / (n : ℝ) := by
    have : 2 * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * b ≤ n by nlinarith only [hb1, hb2])
    have : (b : ℝ) / (n : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hn_pos zero_lt_two).mpr (by linarith only [this])
    linarith only [this]
  have hlog_1sub : -2 * (b : ℝ) / (n : ℝ) ≤ Real.log (1 - (b : ℝ) / (n : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 - (b : ℝ) / (n : ℝ) by linarith only [h1sub_ge]))
    rw [Real.log_inv] at h1
    have h2 : (1 - (b : ℝ) / (n : ℝ))⁻¹ - 1 = ((b : ℝ) / (n : ℝ)) / (1 - (b : ℝ) / (n : ℝ)) := by
      have hne : 1 - (b : ℝ) / (n : ℝ) ≠ 0 := by linarith only [h1sub_ge]
      have hnb_ne : (n : ℝ) - (b : ℝ) ≠ 0 := by
        have := Nat.cast_sub (R := ℝ) hbn; linarith only [this, hnb_pos]
      field_simp [hne, hn_pos.ne', hnb_ne]; ring
    have h3 : ((b : ℝ) / (n : ℝ)) / (1 - (b : ℝ) / (n : ℝ)) ≤ 2 * ((b : ℝ) / (n : ℝ)) := by
      rw [div_le_iff₀ (show 0 < 1 - (b : ℝ) / (n : ℝ) by linarith only [h1sub_ge])]
      nlinarith only [h1sub_ge, show 0 ≤ (b : ℝ) / (n : ℝ) by positivity]
    linarith only [h1, h2, h3, show -2 * (b : ℝ) / (n : ℝ) = -(2 * ((b : ℝ) / (n : ℝ))) by ring]
  have hlog_desc := Real.log_le_log (pow_pos hnb_pos b) hdesc
  rw [Real.log_pow, Real.log_mul hch_pos.ne' hfac_pos.ne', ← h1sub,
      Real.log_mul hn_pos.ne' (by linarith only [h1sub_ge])] at hlog_desc
  have hm := mul_le_mul_of_nonneg_left hlog_1sub (Nat.cast_nonneg (α := ℝ) b)
  linarith only [hlog_desc, hm,
    show (b : ℝ) * (Real.log (n : ℝ) + Real.log (1 - (b : ℝ) / (n : ℝ)))
      = (b : ℝ) * Real.log (n : ℝ) + (b : ℝ) * Real.log (1 - (b : ℝ) / (n : ℝ)) by ring,
    show (b : ℝ) * (-2 * (b : ℝ) / (n : ℝ)) = -(2 * (b : ℝ) ^ 2 / (n : ℝ)) by ring]

set_option maxHeartbeats 800000 in
/-- **Unified Variational Step Lower Bound (`139A §4.1` Lemma 1(iv), ZERO `Real.Gamma`!):**
Valid simultaneously for BOTH `b = a` and `b = a - 1` (whenever `0 ≤ log μ_b ≤ 2.2 * L`):
`T_curve N q (n + r * b) - T_curve N q n ≥ r + (r / b) * (1 - 2 / (q L) - (log μ_b) / L - 200000 / √L)`. -/
theorem T_variational_step_lb {N n b r : ℕ} {q : ℝ}
    (hnrbN : n + r * b ≤ N) (hL : (10 : ℝ) ^ 8 ≤ Real.log (n : ℝ))
    (hLN_le : Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hq0 : 0 < q) (hq1 : q ≤ Real.log 2) (hqL : 3 ≤ q * Real.log (n : ℝ))
    (hb12 : 12 ≤ b) (hr1 : 1 ≤ r) (hb2 : 2 * b ^ 2 ≤ n)
    (hrb_le : ((r * b : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    (hμ_lo : 1 ≤ (n.choose b : ℝ) * Real.exp (-q * (b.choose 2 : ℝ)))
    (hμ_hi : (n.choose b : ℝ) * Real.exp (-q * (b.choose 2 : ℝ)) ≤ Real.exp ((22 / 10 : ℝ) * Real.log (n : ℝ))) :
    let L := Real.log (n : ℝ)
    let μ_b := (n.choose b : ℝ) * Real.exp (-q * (b.choose 2 : ℝ))
    T_curve N q ((n + r * b : ℕ) : ℝ) - T_curve N q (n : ℝ)
      ≥ (r : ℝ) + ((r : ℝ) / (b : ℝ)) * (1 - 2 / (q * L) - Real.log μ_b / L - 200000 / Real.sqrt L) := by
  intro L μ_b
  set T₁ := T_curve N q (n : ℝ)
  set T₂ := T_curve N q ((n + r * b : ℕ) : ℝ)
  set s := (n : ℝ) / T₁
  have hL_pos : 0 < L := by linarith only [hL]
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hq_le1 : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq_le1 : Real.sqrt q ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq_le1
  obtain ⟨hn_pos, hL2_le_n, hL4_le_n, hnq_ge⟩ := n_ge_of_log_ge hL hqL
  have hb1 : 1 ≤ b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hμ_pos : 0 < μ_b := lt_of_lt_of_le zero_lt_one hμ_lo
  have hlogμ_nn : 0 ≤ Real.log μ_b := Real.log_nonneg hμ_lo
  have hlogμ_hi : Real.log μ_b ≤ (22 / 10 : ℝ) * L := by
    have h := Real.log_le_log hμ_pos hμ_hi; rwa [Real.log_exp] at h
  obtain ⟨hT_lo, hT_hi, hPhi_T, u_star, hu_mem, hsInf_eq, _, ⟨j₀, hj₀_ge1, hj₀_ltM, hu_lo, hu_hi, hs_j₀, hA_600⟩,
    hqs_sharp, hΛ_lo, hΛ_hi⟩ := T_curve_spec (by omega : n ≤ N) hL hLN_le hq0 hq1 hqL
  have hT_pos : 0 < T₁ := lt_of_lt_of_le (by positivity) hT_lo
  have hs_lo : (15 / 10 : ℝ) * L / q ≤ s := by
    dsimp only [s]; rw [le_div_iff₀ hT_pos]
    have := mul_le_mul_of_nonneg_left hT_hi (show 0 ≤ (15 / 10 : ℝ) * L / q by positivity)
    have heq : (15 / 10 : ℝ) * L / q * ((n : ℝ) * q / ((15 / 10 : ℝ) * L)) = (n : ℝ) := by field_simp [hq0.ne', hL_pos.ne']
    linarith only [this, heq]
  have hs_hi : s ≤ (25 / 10 : ℝ) * L / q := by
    dsimp only [s]; rw [div_le_iff₀ hT_pos]
    have := mul_le_mul_of_nonneg_left hT_lo (show 0 ≤ (25 / 10 : ℝ) * L / q by positivity)
    have heq : (25 / 10 : ℝ) * L / q * ((n : ℝ) * q / ((25 / 10 : ℝ) * L)) = (n : ℝ) := by field_simp [hq0.ne', hL_pos.ne']
    linarith only [this, heq]
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lo
  have hs_ge_L : L ≤ s := by
    have h1 : (15 / 10 : ℝ) * L ≤ (15 / 10 : ℝ) * L / q := le_div_iff₀ hq0 |>.mpr (by nlinarith only [hq_le1, hL_pos])
    linarith only [hs_lo, h1, hL_pos]
  have hs_le_L2 : s ≤ L ^ 2 := by
    have h1 : (25 / 10 : ℝ) * L / q ≤ L ^ 2 := by rw [div_le_iff₀ hq0]; nlinarith only [hqL, hL_pos]
    exact le_trans hs_hi h1
  have hlogL := log_le_rpow_quarter hL
  have hL_qtr_ge : (100 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hL (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (1 / 4 : ℝ) = (100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [h, heq]
  have hsqrtL_ge : (10000 : ℝ) ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith only [hL]
  have hlogL_le_sq : Real.log L ≤ (1 / 100 : ℝ) * Real.sqrt L := by
    have hsp : L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) = Real.sqrt L := by
      rw [← Real.rpow_add hL_pos, Real.sqrt_eq_rpow]; norm_num
    nlinarith only [hlogL, hL_qtr_ge, hsp, Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)]
  have hsq_inv_le : 1 / Real.sqrt q ≤ Real.sqrt L := inv_sqrt_le_sqrt_log hq0 hL_pos hqL
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL])
  -- Step 1: Locate `b` relative to `s`: `0 ≤ b - s ≤ 2 / q + 12`!
  have hlogμ_ub : Real.log μ_b ≤ (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) := by
    have hch_ub : (n.choose b : ℝ) ≤ (n : ℝ) ^ b / (b.factorial : ℝ) := choose_le_pow_div_factorial n b
    have hμ_le : μ_b ≤ (n : ℝ) ^ b / (b.factorial : ℝ) * Real.exp (-q * (b.choose 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hch_ub (Real.exp_pos _).le
    have hlog := Real.log_le_log hμ_pos hμ_le
    rw [Real.log_mul (div_pos (pow_pos hn_pos b) (Nat.cast_pos.mpr (Nat.factorial_pos b))).ne' (Real.exp_pos _).ne',
        Real.log_div (pow_pos hn_pos b).ne' (Nat.cast_pos.mpr (Nat.factorial_pos b)).ne',
        Real.log_pow, Real.log_exp, choose_two_cast] at hlog
    have hst := stirling_le_log_factorial hb1
    linarith only [hlog, hst,
      show (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2)
        = (b : ℝ) * L - ((b : ℝ) * Real.log (b : ℝ) - (b : ℝ)) + -q * ((b : ℝ) * ((b : ℝ) - 1) / 2) by ring]
  have hlogμ_lb : (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) - Real.log (b : ℝ) - 2 ≤ Real.log μ_b := by
    have hch_lb := log_choose_ge_sub hb1 hb2
    have hst := log_factorial_le_stirling hb1
    have hμ_eq : Real.log μ_b = Real.log (n.choose b : ℝ) - q * (b.choose 2 : ℝ) := by
      dsimp only [μ_b]
      rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith only [hb1, hb2]))).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hb2_le1 : 2 * (b : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast hb2
    rw [hμ_eq, choose_two_cast]
    linarith only [hch_lb, hst, hb2_le1,
      show (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2)
        = (b : ℝ) * L - ((b : ℝ) * Real.log (b : ℝ) - (b : ℝ)) - q * ((b : ℝ) * ((b : ℝ) - 1) / 2) by ring]
  -- Rough bracket `1.5 * L / q ≤ b ≤ 2.5 * L / q`:
  have hb_hi : (b : ℝ) ≤ (25 / 10 : ℝ) * L / q := by
    by_contra hgt; push Not at hgt
    have hqb : (25 / 10 : ℝ) * L < q * (b : ℝ) := by
      have := mul_lt_mul_of_pos_left hgt hq0; rwa [mul_div_cancel₀ _ hq0.ne'] at this
    have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb1)
    have hbr_neg : L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2 < 0 := by nlinarith only [hqb, hq_le1, hL, hlogb_nn]
    nlinarith only [hlogμ_nn, hlogμ_ub, hbr_neg, hb_pos]
  have hb_le_L2 : (b : ℝ) ≤ L ^ 2 := by
    have h1 : (25 / 10 : ℝ) * L / q ≤ L ^ 2 := by rw [div_le_iff₀ hq0]; nlinarith only [hqL, hL_pos]
    exact le_trans hb_hi h1
  have hb_lo : (15 / 10 : ℝ) * L / q ≤ (b : ℝ) := by
    by_contra hlt; push Not at hlt
    have hqb : q * (b : ℝ) < (15 / 10 : ℝ) * L := by
      have := mul_lt_mul_of_pos_left hlt hq0; rwa [mul_div_cancel₀ _ hq0.ne'] at this
    have hlogb_le : Real.log (b : ℝ) ≤ 2 * Real.log L := by
      have h := Real.log_le_log hb_pos hb_le_L2; rw [Real.log_pow] at h; push_cast at h; exact h
    have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hbr_pos : (2 / 10 : ℝ) * L ≤ L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2 := by
      nlinarith only [hqb, hlogb_le, hlogL_le_sq, hsqrtL_ge, hLsp, hL, hq0]
    have hb12R : (12 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb12
    have h1 : (24 / 10 : ℝ) * L ≤ (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) := by
      nlinarith only [hb12R, hbr_pos, hL_pos]
    nlinarith only [h1, hlogμ_lb, hlogμ_hi, hlogb_le, hlogL_le_sq, hsqrtL_ge, hLsp, hL]
  -- Now prove the SHARP bracket `0 ≤ b - s ≤ 2 / q + 12`!
  have hlogb_le : Real.log (b : ℝ) ≤ 2 * Real.log L := by
    have h := Real.log_le_log hb_pos hb_le_L2; rw [Real.log_pow] at h; push_cast at h; exact h
  have hlogs_le : Real.log s ≤ 2 * Real.log L := by
    have h := Real.log_le_log hs_pos hs_le_L2; rw [Real.log_pow] at h; push_cast at h; exact h
  have hlog_sb_diff : |Real.log (b : ℝ) - Real.log s| ≤ 1 := by
    have h1 : (b : ℝ) / s ≤ 2 := by
      rw [div_le_iff₀ hs_pos]
      have : (25 / 10 : ℝ) * L / q ≤ 2 * ((15 / 10 : ℝ) * L / q) := by
        have : 0 < L / q := by positivity
        linarith only [this, show (25 / 10 : ℝ) * L / q = (25 / 10 : ℝ) * (L / q) by ring,
          show 2 * ((15 / 10 : ℝ) * L / q) = 3 * (L / q) by ring]
      linarith only [hb_hi, hs_lo, this]
    have h2 : s / (b : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hb_pos]
      have : (25 / 10 : ℝ) * L / q ≤ 2 * ((15 / 10 : ℝ) * L / q) := by
        have : 0 < L / q := by positivity
        linarith only [this, show (25 / 10 : ℝ) * L / q = (25 / 10 : ℝ) * (L / q) by ring,
          show 2 * ((15 / 10 : ℝ) * L / q) = 3 * (L / q) by ring]
      linarith only [hs_hi, hb_lo, this]
    rw [abs_le]; constructor
    · have h := Real.log_le_log (div_pos hs_pos hb_pos) h2; rw [Real.log_div hs_pos.ne' hb_pos.ne'] at h; linarith only [h, Real.log_two_lt_d9]
    · have h := Real.log_le_log (div_pos hb_pos hs_pos) h1; rw [Real.log_div hb_pos.ne' hs_pos.ne'] at h; linarith only [h, Real.log_two_lt_d9]
  -- First coarse `|b - s| ≤ 10 / q`:
  have hbs_coarse : |q * ((b : ℝ) - s) / 2| ≤ 5 := by
    have hμ_div_ub : Real.log μ_b / (b : ℝ) ≤ 2 * q := by
      rw [div_le_iff₀ hb_pos]
      have hqb15 : (15 / 10 : ℝ) * L ≤ q * (b : ℝ) := by
        have := mul_le_mul_of_nonneg_left hb_lo hq0.le; rwa [mul_div_cancel₀ _ hq0.ne'] at this
      linarith only [hlogμ_hi, hqb15, hL_pos]
    have hqb_ub : q * (b : ℝ) / 2 ≤ L - Real.log (b : ℝ) + 1 + q / 2 := by
      have h1 := div_le_div_of_nonneg_right hlogμ_ub hb_pos.le
      rw [mul_div_cancel_left₀ _ hb_pos.ne'] at h1
      have h0 : 0 ≤ Real.log μ_b / (b : ℝ) := div_nonneg hlogμ_nn hb_pos.le
      linarith only [h1, h0]
    have hqb_lb : L - Real.log (b : ℝ) + 1 + q / 2 - 2 * q - (Real.log (b : ℝ) + 2) / (b : ℝ) ≤ q * (b : ℝ) / 2 := by
      have h1 := div_le_div_of_nonneg_right hlogμ_lb hb_pos.le
      rw [sub_div, sub_div, mul_div_cancel_left₀ _ hb_pos.ne'] at h1
      linarith only [h1, hμ_div_ub, show (Real.log (b : ℝ) + 2) / (b : ℝ) = Real.log (b : ℝ) / (b : ℝ) + 2 / (b : ℝ) by ring]
    have hsmall_b : (Real.log (b : ℝ) + 2) / (b : ℝ) ≤ 1 := by
      rw [div_le_one hb_pos]
      have hb_ge_L : L ≤ (b : ℝ) := by
        have h1 : (15 / 10 : ℝ) * L ≤ (15 / 10 : ℝ) * L / q := (le_div_iff₀ hq0).mpr (by nlinarith only [hq_le1, hL_pos])
        linarith only [hb_lo, h1, hL_pos]
      have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      nlinarith only [hlogb_le, hlogL_le_sq, hsqrtL_ge, hLsp, hL, hb_ge_L]
    have hqs_err1 : |q * s / 2 - (L - Real.log s)| ≤ 1 := by
      have h1 : 600 * Real.sqrt q / L ≤ 1 / 2 := by rw [div_le_iff₀ hL_pos]; nlinarith only [hsq_le1, hL]
      have h2 : 40000 * q * Real.log L / L ≤ 1 / 2 := by
        rw [div_le_iff₀ hL_pos]; nlinarith only [hq_le1, hlogL_le_sq, hsqrtL_ge, hq0, hL, show Real.sqrt L * Real.sqrt L = L from Real.mul_self_sqrt hL_pos.le]
      linarith only [hqs_sharp, h1, h2]
    rw [abs_le] at hqs_err1 hlog_sb_diff ⊢
    constructor <;> linarith only [hqb_ub, hqb_lb, hqs_err1.1, hqs_err1.2, hlog_sb_diff.1, hlog_sb_diff.2, hsmall_b, hq0, hq_le1,
      show q * ((b : ℝ) - s) / 2 = q * (b : ℝ) / 2 - q * s / 2 by ring]
  -- Refine `|log b - log s| ≤ 7 / L`, giving SHARP `0 ≤ b - s ≤ 2 / q + 12`!
  have hlog_sb_fine : |Real.log (b : ℝ) - Real.log s| ≤ 7 / L := by
    have hbs_le : |(b : ℝ) - s| ≤ 10 / q := by
      have h1 : q * |(b : ℝ) - s| / 2 ≤ 5 := by
        rw [abs_div, abs_mul, abs_of_pos hq0, abs_of_pos (zero_lt_two (α := ℝ))] at hbs_coarse
        exact hbs_coarse
      rw [le_div_iff₀ hq0]; linarith only [h1]
    have hlog_div_le : ∀ x y : ℝ, (15 / 10 : ℝ) * L / q ≤ x → (15 / 10 : ℝ) * L / q ≤ y →
        Real.log x - Real.log y ≤ |x - y| / ((15 / 10 : ℝ) * L / q) := fun x y hx hy => by
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
      have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
      rw [Real.log_div hx0.ne' hy0.ne'] at h1
      have h2 : x / y - 1 = (x - y) / y := by field_simp [hy0.ne']
      have h3 : (x - y) / y ≤ |x - y| / y := div_le_div_of_nonneg_right (le_abs_self _) hy0.le
      have h4 : |x - y| / y ≤ |x - y| / ((15 / 10 : ℝ) * L / q) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hy
      linarith only [h1, h2, h3, h4]
    have h10_div : (10 / q) / ((15 / 10 : ℝ) * L / q) ≤ 7 / L := by
      have heq : (10 / q) / ((15 / 10 : ℝ) * L / q) = (20 / 3 : ℝ) / L := by field_simp [hq0.ne', hL_pos.ne']; ring
      rw [heq]; exact div_le_div_of_nonneg_right (by norm_num) hL_pos.le
    rw [abs_le]; constructor
    · have h := hlog_div_le s (b : ℝ) hs_lo hb_lo
      rw [abs_sub_comm] at h
      have h2 := le_trans h (le_trans (div_le_div_of_nonneg_right hbs_le (by positivity)) h10_div)
      linarith only [h2]
    · have h := hlog_div_le (b : ℝ) s hb_lo hs_lo
      exact le_trans h (le_trans (div_le_div_of_nonneg_right hbs_le (by positivity)) h10_div)
  have hbs_sharp : 0 ≤ (b : ℝ) - s ∧ (b : ℝ) - s ≤ 2 / q + 12 := by
    have hqb_ub : q * (b : ℝ) / 2 ≤ L - Real.log (b : ℝ) + 1 + q / 2 := by
      have h1 := div_le_div_of_nonneg_right hlogμ_ub hb_pos.le
      rw [mul_div_cancel_left₀ _ hb_pos.ne'] at h1
      have h0 : 0 ≤ Real.log μ_b / (b : ℝ) := div_nonneg hlogμ_nn hb_pos.le
      linarith only [h1, h0]
    have hμ_div_ub : Real.log μ_b / (b : ℝ) ≤ (15 / 10 : ℝ) * q := by
      rw [div_le_iff₀ hb_pos]
      have hqb15 : (15 / 10 : ℝ) * L ≤ q * (b : ℝ) := by
        have := mul_le_mul_of_nonneg_left hb_lo hq0.le; rwa [mul_div_cancel₀ _ hq0.ne'] at this
      linarith only [hlogμ_hi, hqb15, hL_pos]
    have hqb_lb : L - Real.log (b : ℝ) + 1 + q / 2 - (15 / 10 : ℝ) * q - (Real.log (b : ℝ) + 2) / (b : ℝ) ≤ q * (b : ℝ) / 2 := by
      have h1 := div_le_div_of_nonneg_right hlogμ_lb hb_pos.le
      rw [sub_div, sub_div, mul_div_cancel_left₀ _ hb_pos.ne'] at h1
      linarith only [h1, hμ_div_ub, show (Real.log (b : ℝ) + 2) / (b : ℝ) = Real.log (b : ℝ) / (b : ℝ) + 2 / (b : ℝ) by ring]
    have h1_err : (Real.log (b : ℝ) + 2) / (b : ℝ) ≤ 2 * q * Real.log L / L := by
      have hnum : Real.log (b : ℝ) + 2 ≤ 3 * Real.log L := by
        have : 2 ≤ Real.log L := by
          have : Real.exp 2 ≤ L := by
            have := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 2
            rw [← Real.exp_natCast_mul] at this; norm_num at this; linarith only [this, hL]
          have := Real.log_le_log (Real.exp_pos 2) this; rwa [Real.log_exp] at this
        linarith only [hlogb_le, this]
      refine le_trans (div_le_div_of_nonneg_right hnum hb_pos.le) ?_
      refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hb_lo) ?_
      have heq : 3 * Real.log L / ((15 / 10 : ℝ) * L / q) = 2 * q * Real.log L / L := by field_simp [hq0.ne', hL_pos.ne']; ring
      linarith only [heq]
    have h3_err : 600 * Real.sqrt q / L ≤ (4 / 100 : ℝ) * q := by
      rw [div_le_iff₀ hL_pos]
      have h1' : 600 ≤ (4 / 100 : ℝ) * Real.sqrt q * L := by
        have hql : 3 * L ≤ q * L ^ 2 := by nlinarith only [hqL, hL_pos]
        have h := Real.sqrt_le_sqrt hql
        rw [Real.sqrt_mul hq0.le, Real.sqrt_sq hL_pos.le] at h
        have h3L : 15000 ≤ Real.sqrt (3 * L) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith only [hL]
        linarith only [h, h3L]
      have hm := mul_le_mul_of_nonneg_left h1' hsq_pos.le
      have hsq2 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
      have hrew : Real.sqrt q * ((4 / 100 : ℝ) * Real.sqrt q * L) = (4 / 100 : ℝ) * q * L := by
        calc Real.sqrt q * ((4 / 100 : ℝ) * Real.sqrt q * L) = (4 / 100 : ℝ) * (Real.sqrt q * Real.sqrt q) * L := by ring
          _ = (4 / 100 : ℝ) * q * L := by rw [hsq2]
      linarith only [hm, hrew]
    have h4_err : 40002 * q * Real.log L / L ≤ (5 / 100 : ℝ) * q := by
      rw [div_le_iff₀ hL_pos]
      have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      have hlogL_tiny : 40002 * Real.log L ≤ (5 / 100 : ℝ) * L := by nlinarith only [hsqrtL_ge, hLsp, hlogL_le_sq]
      nlinarith only [hlogL_tiny, hq0]
    have h7L_q : 7 / L ≤ 3 * q := by rw [div_le_iff₀ hL_pos]; linarith only [hqL]
    have h7L_sm : 7 / L ≤ 1 / 100 := by rw [div_le_iff₀ hL_pos]; linarith only [hL]
    have herr_q : (Real.log (b : ℝ) + 2) / (b : ℝ) + 7 / L + 600 * Real.sqrt q / L + 40000 * q * Real.log L / L ≤ 5 * q := by
      linarith only [h1_err, h7L_q, h3_err, h4_err, hq0,
        show 2 * q * Real.log L / L + 40000 * q * Real.log L / L = 40002 * q * Real.log L / L by ring]
    have herr_sm : (Real.log (b : ℝ) + 2) / (b : ℝ) + 7 / L + 600 * Real.sqrt q / L + 40000 * q * Real.log L / L ≤ 1 / 10 := by
      linarith only [h1_err, h7L_sm, h3_err, h4_err, hq_le1,
        show 2 * q * Real.log L / L + 40000 * q * Real.log L / L = 40002 * q * Real.log L / L by ring]
    rw [abs_le] at hqs_sharp hlog_sb_fine
    constructor
    · have h1 : 0 ≤ q * ((b : ℝ) - s) / 2 := by
        have hq7 : q ≤ 7 / 10 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
        linarith only [hqb_lb, hqs_sharp.2, hlog_sb_fine.2, herr_sm, hq7,
          show q * ((b : ℝ) - s) / 2 = q * (b : ℝ) / 2 - q * s / 2 by ring]
      nlinarith only [h1, hq0]
    · have h1 : q * ((b : ℝ) - s) / 2 ≤ 1 + 6 * q := by
        have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb1)
        have hlb_nn : 0 ≤ (Real.log (b : ℝ) + 2) / (b : ℝ) := by positivity
        linarith only [hqb_ub, hqs_sharp.1, hlog_sb_fine.1, herr_q, hq0, hlb_nn,
          show q * ((b : ℝ) - s) / 2 = q * (b : ℝ) / 2 - q * s / 2 by ring]
      rw [show 2 / q + 12 = (2 + 12 * q) / q by field_simp [hq0.ne'], le_div_iff₀ hq0]
      linarith only [h1]
  -- Step 2: Compute `N_num := b * (u_star - L) - Λ` via `log w_b(u_star) - log w_{j₀}(u_star)`!
  set Λ := Real.log (A_fin (2 * N) q u_star) - Real.log T₁
  set w_u : ℕ → ℝ := fun j => Real.exp (u_star * (j : ℝ) - q * (j.choose 2 : ℝ)) / (j.factorial : ℝ)
  have hΛ_pos : 0 < Λ := by
    have hbr : L / 2 ≤ L - 3 * Real.log L - 300 := by
      have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      nlinarith only [hlogL_le_sq, hsqrtL_ge, hLsp, hL]
    nlinarith only [hΛ_lo, hbr, hs_pos, hL]
  have hlogw_diff : -(2 / q + 4000 / Real.sqrt q + 50000) ≤ Real.log (w_u b) - Real.log (w_u j₀) := by
    have hlogwb : Real.log (w_u b) = u_star * (b : ℝ) - q * (b.choose 2 : ℝ) - Real.log (b.factorial : ℝ) := by
      dsimp only [w_u]; rw [Real.log_div (Real.exp_pos _).ne' (Nat.cast_pos.mpr (Nat.factorial_pos b)).ne', Real.log_exp]
    have hlogwj0 : Real.log (w_u j₀) = u_star * (j₀ : ℝ) - q * (j₀.choose 2 : ℝ) - Real.log (j₀.factorial : ℝ) := by
      dsimp only [w_u]; rw [Real.log_div (Real.exp_pos _).ne' (Nat.cast_pos.mpr (Nat.factorial_pos j₀)).ne', Real.log_exp]
    rw [hlogwb, hlogwj0, choose_two_cast, choose_two_cast]
    have hid : u_star * (b : ℝ) - q * ((b : ℝ) * ((b : ℝ) - 1) / 2) - Real.log (b.factorial : ℝ)
          - (u_star * (j₀ : ℝ) - q * ((j₀ : ℝ) * ((j₀ : ℝ) - 1) / 2) - Real.log (j₀.factorial : ℝ))
        = (u_star - q * (j₀ : ℝ) - Real.log (j₀ : ℝ)) * ((b : ℝ) - (j₀ : ℝ))
          - q * ((b : ℝ) - (j₀ : ℝ)) ^ 2 / 2 + q * ((b : ℝ) - (j₀ : ℝ)) / 2
          + (((b : ℝ) - (j₀ : ℝ)) * Real.log (j₀ : ℝ) - (Real.log (b.factorial : ℝ) - Real.log (j₀.factorial : ℝ))) := by ring
    rw [hid]
    have hbj0_abs : |(b : ℝ) - (j₀ : ℝ)| ≤ 2 / q + 12 + 250 / Real.sqrt q := by
      have h := abs_add_le ((b : ℝ) - s) (s - (j₀ : ℝ))
      rw [sub_add_sub_cancel, abs_of_nonneg hbs_sharp.1] at h
      linarith only [h, hbs_sharp.2, hs_j₀]
    have hj0_ge_s2 : s / 2 ≤ (j₀ : ℝ) := by
      have h1 : 250 / Real.sqrt q ≤ s / 2 := by
        have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        have h250 : 250 / Real.sqrt q ≤ 250 * Real.sqrt L := by
          linarith only [hsq_inv_le, show 250 / Real.sqrt q = 250 * (1 / Real.sqrt q) by ring]
        nlinarith only [h250, hsqrtL_ge, hLsp, hs_ge_L]
      linarith only [(abs_le.mp hs_j₀).2, h1]
    have hj0_pos : (0 : ℝ) < (j₀ : ℝ) := by linarith only [hj0_ge_s2, hs_pos]
    have h075 : (75 / 100 : ℝ) * L / q ≤ (j₀ : ℝ) := by
      linarith only [hj0_ge_s2, hs_lo, show (15 / 10 : ℝ) * L / q / 2 = (75 / 100 : ℝ) * L / q by ring]
    have h250q : 250 / Real.sqrt q ≤ (1 / 10 : ℝ) * L / q := by
      have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      have h250 : 250 / Real.sqrt q ≤ 250 * Real.sqrt L := by
        linarith only [hsq_inv_le, show 250 / Real.sqrt q = 250 * (1 / Real.sqrt q) by ring]
      have h1 : 250 * Real.sqrt L ≤ (1 / 10 : ℝ) * L := by nlinarith only [hsqrtL_ge, hLsp]
      have h2 : (1 / 10 : ℝ) * L ≤ (1 / 10 : ℝ) * L / q := (le_div_iff₀ hq0).mpr (by nlinarith only [hq_le1, hL_pos])
      linarith only [h250, h1, h2]
    -- Term 1: `|(u_star - q j₀ - log j₀) * (b - j₀)| ≤ 300`:
    have ht1 : -300 ≤ (u_star - q * (j₀ : ℝ) - Real.log (j₀ : ℝ)) * ((b : ℝ) - (j₀ : ℝ)) := by
      have h1 : -q ≤ u_star - q * (j₀ : ℝ) - Real.log (j₀ : ℝ) := by linarith only [hu_lo]
      have h2 : u_star - q * (j₀ : ℝ) - Real.log (j₀ : ℝ) ≤ 1 / (j₀ : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < (j₀ : ℝ) + 1 by positivity) hj0_pos)
        rw [Real.log_div (by positivity) hj0_pos.ne'] at hlog
        have heq : ((j₀ : ℝ) + 1) / (j₀ : ℝ) - 1 = 1 / (j₀ : ℝ) := by field_simp [hj0_pos.ne']; ring
        linarith only [hu_hi, hlog, heq]
      have hq_abs : q * |(b : ℝ) - (j₀ : ℝ)| ≤ 270 := by
        have hm := mul_le_mul_of_nonneg_left hbj0_abs hq0.le
        have h2' : q * (2 / q + 12 + 250 / Real.sqrt q) = 2 + 12 * q + 250 * Real.sqrt q := by
          have h1' : q * (2 / q) = 2 := mul_div_cancel₀ 2 hq0.ne'
          have h2'' := mul_div_sqrt_eq (c := 250) hq0
          linarith only [h1', h2'', show q * (2 / q + 12 + 250 / Real.sqrt q) = q * (2 / q) + 12 * q + q * (250 / Real.sqrt q) by ring]
        linarith only [hm, h2', hq_le1, hsq_le1]
      have hj_abs : (1 / (j₀ : ℝ)) * |(b : ℝ) - (j₀ : ℝ)| ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hj0_pos]
        have h2q_le : 2 / q + 12 ≤ (1 / 10 : ℝ) * L / q := by
          have h1 : 12 ≤ (1 / 10 : ℝ) * L / q - 2 / q := by rw [← sub_div, le_div_iff₀ hq0]; nlinarith only [hL, hq_le1]
          linarith only [h1]
        have hLq_pos : 0 < L / q := by positivity
        linarith only [hbj0_abs, h250q, h2q_le, h075, hLq_pos,
          show (1 / 10 : ℝ) * L / q = (1 / 10 : ℝ) * (L / q) by ring,
          show (75 / 100 : ℝ) * L / q = (75 / 100 : ℝ) * (L / q) by ring]
      by_cases hsign : 0 ≤ (b : ℝ) - (j₀ : ℝ)
      · have h3 := mul_le_mul_of_nonneg_right h1 hsign
        rw [abs_of_nonneg hsign] at hq_abs; linarith only [h3, hq_abs]
      · push Not at hsign
        have h3 := mul_le_mul_of_nonpos_right h2 hsign.le
        rw [abs_of_neg hsign] at hj_abs; linarith only [h3, hj_abs]
    -- Term 2: `-q * (b - j₀)^2 / 2 ≥ -(2 / q + 4000 / √q + 32000)`:
    have ht2 : -(2 / q + 4000 / Real.sqrt q + 32000) ≤ -q * ((b : ℝ) - (j₀ : ℝ)) ^ 2 / 2 := by
      have hsq_exp : q * ((b : ℝ) - (j₀ : ℝ)) ^ 2 / 2
          = q * ((b : ℝ) - s) ^ 2 / 2 + q * ((b : ℝ) - s) * (s - (j₀ : ℝ)) + q * (s - (j₀ : ℝ)) ^ 2 / 2 := by ring
      have hA : q * ((b : ℝ) - s) ^ 2 / 2 ≤ 2 / q + 24 + 72 * q := by
        have h1 : ((b : ℝ) - s) ^ 2 ≤ (2 / q + 12) ^ 2 := pow_le_pow_left₀ hbs_sharp.1 hbs_sharp.2 2
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ q / 2 by positivity)
        have heq : q / 2 * (2 / q + 12) ^ 2 = 2 / q + 24 + 72 * q := by field_simp [hq0.ne']; ring
        linarith only [h2, heq, show q * ((b : ℝ) - s) ^ 2 / 2 = q / 2 * ((b : ℝ) - s) ^ 2 by ring]
      have hB : q * ((b : ℝ) - s) * (s - (j₀ : ℝ)) ≤ 3500 / Real.sqrt q := by
        have h1 : q * ((b : ℝ) - s) ≤ 14 := by
          have hm := mul_le_mul_of_nonneg_left hbs_sharp.2 hq0.le
          have heq : q * (2 / q + 12) = 2 + 12 * q := by field_simp [hq0.ne']
          linarith only [hm, heq, hq_le1]
        have h2 : |q * ((b : ℝ) - s) * (s - (j₀ : ℝ))| ≤ 14 * (250 / Real.sqrt q) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hq0.le hbs_sharp.1)]
          exact mul_le_mul h1 hs_j₀ (abs_nonneg _) (by norm_num)
        linarith only [(abs_le.mp h2).2, show 14 * (250 / Real.sqrt q) = 3500 / Real.sqrt q by ring]
      have hC : q * (s - (j₀ : ℝ)) ^ 2 / 2 ≤ 31250 := by
        have h1 : (s - (j₀ : ℝ)) ^ 2 ≤ (250 / Real.sqrt q) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs_j₀ 2
        rw [div_pow, Real.sq_sqrt hq0.le] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hq0.le
        rw [mul_div_cancel₀ _ hq0.ne'] at h2; linarith only [h2]
      have hsqi : 0 < 1 / Real.sqrt q := by positivity
      linarith only [hsq_exp, hA, hB, hC, hq_le1, hsqi,
        show 3500 / Real.sqrt q = 3500 * (1 / Real.sqrt q) by ring,
        show 4000 / Real.sqrt q = 4000 * (1 / Real.sqrt q) by ring]
    -- Term 3: `q * (b - j₀) / 2 ≥ -150`:
    have ht3 : -150 ≤ q * ((b : ℝ) - (j₀ : ℝ)) / 2 := by
      have h1 : -(250 * Real.sqrt q) ≤ q * (s - (j₀ : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left (abs_le.mp hs_j₀).1 hq0.le
        have heq : q * -(250 / Real.sqrt q) = -(250 * Real.sqrt q) := by
          rw [mul_neg, mul_div_sqrt_eq hq0]
        linarith only [hm, heq]
      have h2 : 0 ≤ q * ((b : ℝ) - s) := mul_nonneg hq0.le hbs_sharp.1
      linarith only [h1, h2, hsq_le1, show q * ((b : ℝ) - (j₀ : ℝ)) / 2 = (q * ((b : ℝ) - s) + q * (s - (j₀ : ℝ))) / 2 by ring]
    -- Term 4: `(b - j₀) log j₀ - (log(b!) - log(j₀!)) ≥ -(b - j₀)^2 / min(b, j₀) ≥ -10000`!
    have ht4 : -10000 ≤ ((b : ℝ) - (j₀ : ℝ)) * Real.log (j₀ : ℝ) - (Real.log (b.factorial : ℝ) - Real.log (j₀.factorial : ℝ)) := by
      have hfe := log_factorial_diff_lb hb1 hj₀_ge1
      have hsq_b : ((b : ℝ) - (j₀ : ℝ)) ^ 2 ≤ 2 * ((b : ℝ) - s) ^ 2 + 2 * (s - (j₀ : ℝ)) ^ 2 := by
        nlinarith only [sq_nonneg (((b : ℝ) - s) - (s - (j₀ : ℝ))), show (b : ℝ) - (j₀ : ℝ) = ((b : ℝ) - s) + (s - (j₀ : ℝ)) by ring]
      have hA : ((b : ℝ) - s) ^ 2 ≤ 196 / q ^ 2 := by
        have h1 : (b : ℝ) - s ≤ 14 / q := by
          have : 12 ≤ 12 / q := (le_div_iff₀ hq0).mpr (by nlinarith only [hq_le1])
          linarith only [hbs_sharp.2, this, show 2 / q + 12 / q = 14 / q by ring]
        have h2 := pow_le_pow_left₀ hbs_sharp.1 h1 2
        rw [div_pow] at h2; norm_num at h2; exact h2
      have hB : (s - (j₀ : ℝ)) ^ 2 ≤ 62500 / q := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hs_j₀ 2
        rw [sq_abs, div_pow, Real.sq_sqrt hq0.le] at h1; norm_num at h1; exact h1
      have hLq_pos : 0 < L / q := by positivity
      have hmin_ge : (75 / 100 : ℝ) * L / q ≤ min (b : ℝ) (j₀ : ℝ) :=
        le_min (by linarith only [hb_lo, hLq_pos,
          show (15 / 10 : ℝ) * L / q = (15 / 10 : ℝ) * (L / q) by ring,
          show (75 / 100 : ℝ) * L / q = (75 / 100 : ℝ) * (L / q) by ring]) h075
      have h1 : 392 / q ^ 2 ≤ 5000 * ((75 / 100 : ℝ) * L / q) := by
        rw [div_le_iff₀ (sq_pos_of_pos hq0)]
        have heq : 5000 * ((75 / 100 : ℝ) * L / q) * q ^ 2 = 3750 * (q * L) := by field_simp [hq0.ne']; ring
        rw [heq]; linarith only [hqL]
      have h2 : 125000 / q ≤ 5000 * ((75 / 100 : ℝ) * L / q) := by
        have heq : 5000 * ((75 / 100 : ℝ) * L / q) = (3750 * L) / q := by ring
        rw [heq]; exact div_le_div_of_nonneg_right (by linarith only [hL]) hq0.le
      have hnum_le : ((b : ℝ) - (j₀ : ℝ)) ^ 2 ≤ 10000 * ((75 / 100 : ℝ) * L / q) := by
        linarith only [hsq_b, hA, hB, h1, h2, show 2 * (196 / q ^ 2) = 392 / q ^ 2 by ring, show 2 * (62500 / q) = 125000 / q by ring]
      have hq_min : ((b : ℝ) - (j₀ : ℝ)) ^ 2 / min (b : ℝ) (j₀ : ℝ) ≤ 10000 := by
        refine le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hmin_ge) ?_
        rw [div_le_iff₀ (by positivity)]; exact hnum_le
      have hneg_eq : -((b : ℝ) - (j₀ : ℝ)) ^ 2 / min (b : ℝ) (j₀ : ℝ) = -(((b : ℝ) - (j₀ : ℝ)) ^ 2 / min (b : ℝ) (j₀ : ℝ)) := neg_div _ _
      linarith only [hfe, hq_min, hneg_eq]
    linarith only [ht1, ht2, ht3, ht4]
  -- Step 3: Lower-bound `N_num := b * (u_star - L) - Λ`!
  set N_num := (b : ℝ) * (u_star - L) - Λ
  have hN_num_lb : L - 2 / q - Real.log μ_b - 50000 * Real.sqrt L ≤ N_num := by
    have hbuL : Real.log (w_u b) - Real.log μ_b - 2 * (b : ℝ) ^ 2 / (n : ℝ) ≤ (b : ℝ) * (u_star - L) := by
      have hch_lb := log_choose_ge_sub hb1 hb2
      have hμ_eq : Real.log μ_b = Real.log (n.choose b : ℝ) - q * (b.choose 2 : ℝ) := by
        dsimp only [μ_b]
        rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith only [hb1, hb2]))).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have hlogwb : Real.log (w_u b) = u_star * (b : ℝ) - q * (b.choose 2 : ℝ) - Real.log (b.factorial : ℝ) := by
        dsimp only [w_u]; rw [Real.log_div (Real.exp_pos _).ne' (Nat.cast_pos.mpr (Nat.factorial_pos b)).ne', Real.log_exp]
      linarith only [hch_lb, hμ_eq, hlogwb]
    have hlogA_le : Real.log (A_fin (2 * N) q u_star) ≤ Real.log (w_u j₀) + Real.log L + 7 := by
      have hwj0_pos : 0 < w_u j₀ := by dsimp only [w_u]; positivity
      have h := Real.log_le_log (A_fin_pos (2 * N) q u_star) hA_600
      rw [Real.log_mul (by positivity) hwj0_pos.ne'] at h
      have hlog600 : Real.log (600 / Real.sqrt q) ≤ Real.log L + 7 := by
        have h1 : 600 / Real.sqrt q ≤ Real.exp 7 * L := by
          have hsqL_le : Real.sqrt L ≤ L := by rw [Real.sqrt_le_left hL_pos.le]; nlinarith only [hL]
          have hm := mul_le_mul six_hundred_le_exp_seven (le_trans hsq_inv_le hsqL_le) (by positivity) (Real.exp_pos 7).le
          linarith only [hm, show 600 * (1 / Real.sqrt q) = 600 / Real.sqrt q by ring]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (Real.exp_pos 7).ne' hL_pos.ne', Real.log_exp] at h2; linarith only [h2]
      linarith only [h, hlog600]
    have hlogT_eq : Real.log T₁ = L - Real.log s := by dsimp only [s, L]; rw [Real.log_div hn_pos.ne' hT_pos.ne']; ring
    have hb2n : 2 * (b : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hb2
    dsimp only [N_num, Λ]
    linarith only [hbuL, hlogA_le, hlogw_diff, hlogT_eq, hlogs_le, hb2n, hsq_inv_le, hlogL_le_sq, hsqrtL_ge,
      show 4000 / Real.sqrt q = 4000 * (1 / Real.sqrt q) by ring]
  -- Step 4: Divide by `Λ` and plug `T₁ + r + δ` into `Phi_fin(N, q, n + r b, ·) ≤ 0`!
  set err_step : ℝ := (((r * b : ℕ) : ℝ) ^ 2 + ((r * b : ℕ) : ℝ)) / (n : ℝ)
  set δ : ℝ := ((r : ℝ) * N_num - err_step) / Λ
  have hδ_lb : ((r : ℝ) / (b : ℝ)) * (1 - 2 / (q * L) - Real.log μ_b / L - 200000 / Real.sqrt L) ≤ δ := by
    have herr_div : err_step / Λ ≤ ((r : ℝ) / (b : ℝ)) * (1 / Real.sqrt L) := by
      have hΛ_ge_half : (b : ℝ) * L / 2 ≤ Λ := by
        have hs_ge_b : (b : ℝ) * (9 / 10 : ℝ) ≤ s := by
          have h2q : 2 / q + 12 ≤ (1 / 10 : ℝ) * (b : ℝ) := by
            have h1 : 2 / q + 12 ≤ (1 / 10 : ℝ) * ((15 / 10 : ℝ) * L / q) := by
              have h2 : 12 ≤ (15 / 100 : ℝ) * L / q - 2 / q := by rw [← sub_div, le_div_iff₀ hq0]; nlinarith only [hL, hq_le1]
              linarith only [h2, show (1 / 10 : ℝ) * ((15 / 10 : ℝ) * L / q) = (15 / 100 : ℝ) * L / q by ring]
            linarith only [h1, hb_lo]
          linarith only [hbs_sharp.2, h2q]
        have hbr : (6 / 10 : ℝ) * L ≤ L - 3 * Real.log L - 300 := by
          have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
          nlinarith only [hlogL_le_sq, hsqrtL_ge, hLsp, hL]
        nlinarith only [hΛ_lo, hs_ge_b, hbr, hb_pos, hL_pos]
      have herr_le : err_step ≤ 2 * ((r : ℝ) * (b : ℝ)) ^ 2 / (n : ℝ) := by
        dsimp only [err_step]; push_cast
        have hrb1 : 1 ≤ (r : ℝ) * (b : ℝ) := by nlinarith only [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1, show (1 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb1]
        have h1 : (r : ℝ) * (b : ℝ) ≤ ((r : ℝ) * (b : ℝ)) ^ 2 := by nlinarith only [hrb1]
        exact div_le_div_of_nonneg_right (by linarith only [h1]) hn_pos.le
      have hrb3_n : ((r : ℝ) * (b : ℝ)) * (b : ℝ) ^ 2 ≤ (n : ℝ) * Real.sqrt L / 4 := by
        have h1 : (r : ℝ) * (b : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by push_cast at hrb_le; exact hrb_le
        have hL4_n23 : L ^ 4 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
          have h1' : (L / 2) ^ 4 ≤ Real.exp (L / 2) := pow_four_le_exp (by linarith only [hL])
          have h2' : 16 ≤ Real.exp (L / 6) := by
            have h := Real.sum_le_exp_of_nonneg (x := L / 6) (by positivity) 2
            simp [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h, hL]
          have h3' := mul_le_mul h2' h1' (by positivity) (Real.exp_pos _).le
          rw [← Real.exp_add, show L / 6 + L / 2 = (2 / 3 : ℝ) * L by ring] at h3'
          rw [Real.rpow_def_of_pos hn_pos, mul_comm L (2 / 3 : ℝ)]
          linarith only [h3', show 16 * (L / 2) ^ 4 = L ^ 4 by ring]
        have h3 : L ^ 4 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) := by
          have hsp : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith only [hL4_n23, hsp, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
        have hb2_L4 : (b : ℝ) ^ 2 ≤ L ^ 4 := by
          have := pow_le_pow_left₀ hb_pos.le hb_le_L2 2; linarith only [this, show (L ^ 2) ^ 2 = L ^ 4 by ring]
        have hmul := mul_le_mul h1 hb2_L4 (by positivity) (by positivity)
        nlinarith only [hmul, h3, hsqrtL_ge, hn_pos]
      refine le_trans (div_le_div_of_nonneg_left (by dsimp only [err_step]; positivity) (by positivity) hΛ_ge_half) ?_
      refine le_trans (div_le_div_of_nonneg_right herr_le (by positivity)) ?_
      rw [div_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have hid : 2 * ((r : ℝ) * (b : ℝ)) ^ 2 * ((b : ℝ) * Real.sqrt L)
          = 2 * (r : ℝ) * (((r : ℝ) * (b : ℝ)) * (b : ℝ) ^ 2 * Real.sqrt L) := by ring
      have hid2 : (r : ℝ) * 1 * ((n : ℝ) * ((b : ℝ) * L / 2))
          = (r : ℝ) * ((1 / 2 : ℝ) * ((n : ℝ) * (b : ℝ) * L)) := by ring
      rw [hid, hid2]
      have h1 : 2 * (((r : ℝ) * (b : ℝ)) * (b : ℝ) ^ 2 * Real.sqrt L) ≤ (1 / 2 : ℝ) * ((n : ℝ) * (b : ℝ) * L) := by
        have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
        have hm := mul_le_mul_of_nonneg_right hrb3_n hsqL_pos.le
        have h4 : (n : ℝ) * Real.sqrt L / 4 * Real.sqrt L = (n : ℝ) * L / 4 := by
          calc (n : ℝ) * Real.sqrt L / 4 * Real.sqrt L = (n : ℝ) * (Real.sqrt L * Real.sqrt L) / 4 := by ring
            _ = (n : ℝ) * L / 4 := by rw [hLsp]
        have h5 : (n : ℝ) * L ≤ (n : ℝ) * (b : ℝ) * L := by
          have : (n : ℝ) * L * 1 ≤ (n : ℝ) * L * (b : ℝ) := mul_le_mul_of_nonneg_left hb1R (by positivity)
          linarith only [this, show (n : ℝ) * L * (b : ℝ) = (n : ℝ) * (b : ℝ) * L by ring]
        linarith only [hm, h4, h5]
      have hm2 := mul_le_mul_of_nonneg_left h1 hr_pos.le
      linarith only [hm2, show 2 * (r : ℝ) * (((r : ℝ) * (b : ℝ)) * (b : ℝ) ^ 2 * Real.sqrt L)
          = (r : ℝ) * (2 * (((r : ℝ) * (b : ℝ)) * (b : ℝ) ^ 2 * Real.sqrt L)) by ring]
    -- Now compare `N_num / Λ` with `(1 / b) * (1 - 2 / (q L) - log μ_b / L - 199999 / √L)`!
    set M_num : ℝ := L - 2 / q - Real.log μ_b - 50000 * Real.sqrt L
    have hM_le_N : M_num ≤ N_num := hN_num_lb
    have hΛ_lo_b : (b : ℝ) * L * (1 - 1 / Real.sqrt L) ≤ Λ := by
      have hs_ge_b : (b : ℝ) * (1 - 1 / (4 * Real.sqrt L)) ≤ s := by
        have h2q : 2 / q + 12 ≤ (b : ℝ) / (4 * Real.sqrt L) := by
          have h1 : 2 / q + 12 ≤ ((15 / 10 : ℝ) * L / q) / (4 * Real.sqrt L) := by
            have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
            rw [div_div, le_div_iff₀ (by positivity)]
            have h2q1 : (2 / q + 12) * (q * (4 * Real.sqrt L)) = (8 + 48 * q) * Real.sqrt L := by field_simp [hq0.ne']; ring
            rw [h2q1]; nlinarith only [hq_le1, hsqrtL_ge, hLsp]
          exact le_trans h1 (div_le_div_of_nonneg_right hb_lo (by positivity))
        linarith only [hbs_sharp.2, h2q, show (b : ℝ) * (1 - 1 / (4 * Real.sqrt L)) = (b : ℝ) - (b : ℝ) / (4 * Real.sqrt L) by ring]
      have hbr : L * (1 - 1 / (4 * Real.sqrt L)) ≤ L - 3 * Real.log L - 300 := by
        have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        have heq : L * (1 - 1 / (4 * Real.sqrt L)) = L - Real.sqrt L / 4 := by
          field_simp [hsqL_pos.ne']; linarith only [hLsp]
        rw [heq]; nlinarith only [hlogL_le_sq, hsqrtL_ge]
      have hbr_nn : 0 ≤ L * (1 - 1 / (4 * Real.sqrt L)) := by
        have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        have heq : L * (1 - 1 / (4 * Real.sqrt L)) = L - Real.sqrt L / 4 := by field_simp [hsqL_pos.ne']; linarith only [hLsp]
        rw [heq]; nlinarith only [hsqrtL_ge, hLsp]
      have hmul := mul_le_mul hs_ge_b hbr hbr_nn hs_pos.le
      have hprod : (1 - 1 / Real.sqrt L) ≤ (1 - 1 / (4 * Real.sqrt L)) * (1 - 1 / (4 * Real.sqrt L)) := by
        have : 0 < 1 / Real.sqrt L := by positivity
        nlinarith only [this, show 1 / (4 * Real.sqrt L) = (1 / 4 : ℝ) * (1 / Real.sqrt L) by ring]
      have h2 : (b : ℝ) * L * (1 - 1 / Real.sqrt L) ≤ (b : ℝ) * (1 - 1 / (4 * Real.sqrt L)) * (L * (1 - 1 / (4 * Real.sqrt L))) := by
        have heq : (b : ℝ) * (1 - 1 / (4 * Real.sqrt L)) * (L * (1 - 1 / (4 * Real.sqrt L)))
            = (b : ℝ) * L * ((1 - 1 / (4 * Real.sqrt L)) * (1 - 1 / (4 * Real.sqrt L))) := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hprod (by positivity)
      linarith only [h2, hmul, hΛ_lo]
    have hΛ_hi_b : Λ ≤ (b : ℝ) * L * (1 + 1 / Real.sqrt L) := by
      have hs_le_b : s ≤ (b : ℝ) := by linarith only [hbs_sharp.1]
      have h300 : L + 300 ≤ L * (1 + 1 / Real.sqrt L) := by
        have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        have heq : L * (1 + 1 / Real.sqrt L) = L + Real.sqrt L := by field_simp [hsqL_pos.ne']; linarith only [hLsp]
        rw [heq]; linarith only [hsqrtL_ge]
      have hmul := mul_le_mul hs_le_b h300 (by positivity) hb_pos.le
      linarith only [hΛ_hi, hmul, show (b : ℝ) * (L * (1 + 1 / Real.sqrt L)) = (b : ℝ) * L * (1 + 1 / Real.sqrt L) by ring]
    have hM_div : (1 - 2 / (q * L) - Real.log μ_b / L - 199999 / Real.sqrt L) / (b : ℝ) ≤ M_num / Λ := by
      have hM_over_bL : M_num / ((b : ℝ) * L) = (1 - 2 / (q * L) - Real.log μ_b / L - 50000 / Real.sqrt L) / (b : ℝ) := by
        dsimp only [M_num]
        have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        field_simp [hb_pos.ne', hL_pos.ne', hq0.ne', hsqL_pos.ne']
        calc Real.sqrt L * (L * q - 2 - q * Real.log μ_b - q * 50000 * Real.sqrt L)
            = (L * q - 2 - q * Real.log μ_b) * Real.sqrt L - (Real.sqrt L * Real.sqrt L) * q * 50000 := by ring
          _ = (L * q - 2 - q * Real.log μ_b) * Real.sqrt L - L * q * 50000 := by rw [hLsp]
      have hM_abs : |M_num| ≤ 10 * L := by
        have h2q : 2 / q ≤ L := by rw [div_le_iff₀ hq0]; linarith only [hqL]
        have h50k : 50000 * Real.sqrt L ≤ 5 * L := by
          have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
          nlinarith only [hsqrtL_ge, hLsp]
        have h50k_nn : 0 ≤ 50000 * Real.sqrt L := by positivity
        rw [abs_le]; dsimp only [M_num]
        constructor <;> linarith only [h2q, hlogμ_nn, hlogμ_hi, h50k, h50k_nn, hL_pos, show 0 < 2 / q by positivity]
      have hdiff_Λ : |Λ - (b : ℝ) * L| ≤ (b : ℝ) * L / Real.sqrt L := by
        rw [abs_le]; constructor <;> linarith only [hΛ_lo_b, hΛ_hi_b,
          show (b : ℝ) * L * (1 - 1 / Real.sqrt L) = (b : ℝ) * L - (b : ℝ) * L / Real.sqrt L by ring,
          show (b : ℝ) * L * (1 + 1 / Real.sqrt L) = (b : ℝ) * L + (b : ℝ) * L / Real.sqrt L by ring]
      have hΛ_half : (b : ℝ) * L / 2 ≤ Λ := by
        have h1 : 1 / 2 ≤ 1 - 1 / Real.sqrt L := by
          have : 1 / Real.sqrt L ≤ 1 / 2 := (div_le_div_iff₀ hsqL_pos zero_lt_two).mpr (by linarith only [hsqrtL_ge])
          linarith only [this]
        have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (b : ℝ) * L by positivity)
        linarith only [hm, hΛ_lo_b]
      have hdiff_div : |M_num / Λ - M_num / ((b : ℝ) * L)| ≤ 20 / ((b : ℝ) * Real.sqrt L) := by
        have hid : M_num / Λ - M_num / ((b : ℝ) * L) = M_num * ((b : ℝ) * L - Λ) / (Λ * ((b : ℝ) * L)) := by
          field_simp [hΛ_pos.ne', hb_pos.ne', hL_pos.ne']
        rw [hid, abs_div, abs_mul, abs_sub_comm ((b : ℝ) * L) Λ, abs_of_pos (mul_pos hΛ_pos (mul_pos hb_pos hL_pos))]
        have hnum_le : |M_num| * |Λ - (b : ℝ) * L| ≤ (10 * L) * ((b : ℝ) * L / Real.sqrt L) :=
          mul_le_mul hM_abs hdiff_Λ (abs_nonneg _) (by positivity)
        have hden_ge : ((b : ℝ) * L / 2) * ((b : ℝ) * L) ≤ Λ * ((b : ℝ) * L) :=
          mul_le_mul_of_nonneg_right hΛ_half (by positivity)
        have hstep1 : |M_num| * |Λ - (b : ℝ) * L| / (Λ * ((b : ℝ) * L))
            ≤ (10 * L) * ((b : ℝ) * L / Real.sqrt L) / (((b : ℝ) * L / 2) * ((b : ℝ) * L)) :=
          le_trans (div_le_div_of_nonneg_right hnum_le (by positivity))
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
        have heq : (10 * L) * ((b : ℝ) * L / Real.sqrt L) / (((b : ℝ) * L / 2) * ((b : ℝ) * L)) = 20 / ((b : ℝ) * Real.sqrt L) := by
          field_simp [hb_pos.ne', hL_pos.ne', hsqL_pos.ne']; ring
        rwa [heq] at hstep1
      rw [abs_le] at hdiff_div
      have h1 := hdiff_div.1
      rw [hM_over_bL] at h1
      have hpos_bsq : 0 < 1 / ((b : ℝ) * Real.sqrt L) := by positivity
      linarith only [h1, hpos_bsq,
        show (1 - 2 / (q * L) - Real.log μ_b / L - 50000 / Real.sqrt L) / (b : ℝ) - 20 / ((b : ℝ) * Real.sqrt L)
          = (1 - 2 / (q * L) - Real.log μ_b / L - 50020 / Real.sqrt L) / (b : ℝ) by field_simp [hb_pos.ne', hsqL_pos.ne']; ring,
        show (1 - 2 / (q * L) - Real.log μ_b / L - 50020 / Real.sqrt L) / (b : ℝ) - (1 - 2 / (q * L) - Real.log μ_b / L - 199999 / Real.sqrt L) / (b : ℝ)
          = 149979 * (1 / ((b : ℝ) * Real.sqrt L)) by field_simp [hb_pos.ne', hsqL_pos.ne']; ring]
    have hMN_div : M_num / Λ ≤ N_num / Λ := div_le_div_of_nonneg_right hM_le_N hΛ_pos.le
    have hδ_eq : δ = (r : ℝ) * (N_num / Λ) - err_step / Λ := by dsimp only [δ]; ring
    have hrmul := mul_le_mul_of_nonneg_left (le_trans hM_div hMN_div) hr_pos.le
    rw [hδ_eq]
    linarith only [hrmul, herr_div,
      show (r : ℝ) * ((1 - 2 / (q * L) - Real.log μ_b / L - 199999 / Real.sqrt L) / (b : ℝ)) - ((r : ℝ) / (b : ℝ)) * (1 / Real.sqrt L)
        = ((r : ℝ) / (b : ℝ)) * (1 - 2 / (q * L) - Real.log μ_b / L - 200000 / Real.sqrt L) by ring]
  -- Check `1 ≤ T₁ + r + δ ≤ n + r * b` and `Phi_fin N q (n + r b) (T₁ + r + δ) ≤ 0`!
  have hδ_ge_neg : -(r : ℝ) / 2 ≤ δ := by
    have h1 : -50 ≤ 1 - 2 / (q * L) - Real.log μ_b / L - 200000 / Real.sqrt L := by
      have h2qL : 2 / (q * L) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hqL])
      have hlogμL : Real.log μ_b / L ≤ 3 := (div_le_iff₀ hL_pos).mpr (by linarith only [hlogμ_hi, hL_pos])
      have h200k : 200000 / Real.sqrt L ≤ 20 := (div_le_iff₀ hsqL_pos).mpr (by linarith only [hsqrtL_ge])
      linarith only [h2qL, hlogμL, h200k]
    have hb_ge100 : (100 : ℝ) ≤ (b : ℝ) := by
      have h1' : (15 / 10 : ℝ) * L ≤ (15 / 10 : ℝ) * L / q := (le_div_iff₀ hq0).mpr (by nlinarith only [hq_le1, hL_pos])
      linarith only [hb_lo, h1', hL]
    have hrb_le_half : ((r : ℝ) / (b : ℝ)) * 50 ≤ (r : ℝ) / 2 := by
      rw [show ((r : ℝ) / (b : ℝ)) * 50 = (r : ℝ) * (50 / (b : ℝ)) by ring]
      have : 50 / (b : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hb_pos zero_lt_two).mpr (by linarith only [hb_ge100])
      nlinarith only [this, hr_pos]
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (r : ℝ) / (b : ℝ) by positivity)
    linarith only [hδ_lb, hm, hrb_le_half]
  have hT1_ge1 : 1 ≤ T₁ := by
    have h1 : 1 ≤ (n : ℝ) * q / ((25 / 10 : ℝ) * L) := by rw [one_le_div (by positivity)]; nlinarith only [hnq_ge, hL]
    exact le_trans h1 hT_lo
  have hk_ge1 : 1 ≤ T₁ + (r : ℝ) + δ := by linarith only [hT1_ge1, hδ_ge_neg, hr_pos]
  have hk_le_n2 : T₁ + (r : ℝ) + δ ≤ ((n + r * b : ℕ) : ℝ) := by
    have hδ_ub : δ ≤ 14 * (r : ℝ) := by
      have hΛ_ge_bL2 : (b : ℝ) * L / 2 ≤ Λ := by
        have hs_ge_b : (b : ℝ) * (9 / 10 : ℝ) ≤ s := by
          have h2q : 2 / q + 12 ≤ (1 / 10 : ℝ) * (b : ℝ) := by
            have h2 : 12 ≤ (15 / 100 : ℝ) * L / q - 2 / q := by rw [← sub_div, le_div_iff₀ hq0]; nlinarith only [hL, hq_le1]
            linarith only [h2, hb_lo, show (1 / 10 : ℝ) * ((15 / 10 : ℝ) * L / q) = (15 / 100 : ℝ) * L / q by ring]
          linarith only [hbs_sharp.2, h2q]
        have hbr : (6 / 10 : ℝ) * L ≤ L - 3 * Real.log L - 300 := by
          have hLsp : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
          nlinarith only [hlogL_le_sq, hsqrtL_ge, hLsp, hL]
        nlinarith only [hΛ_lo, hs_ge_b, hbr, hb_pos, hL_pos]
      have hN14 : N_num ≤ 14 * Λ := by
        have h1 : (b : ℝ) * (u_star - L) ≤ 7 * (b : ℝ) * L := by
          have hu_le : u_star ≤ 8 * L := by linarith only [hu_mem.2, hLN_le]
          nlinarith only [hu_le, hb_pos]
        dsimp only [N_num]; nlinarith only [h1, hΛ_ge_bL2, hΛ_pos]
      dsimp only [δ]; rw [div_le_iff₀ hΛ_pos]
      have herr_nn : 0 ≤ err_step := by dsimp only [err_step]; positivity
      nlinarith only [hN14, hr_pos, herr_nn]
    have hT1_le_n : T₁ ≤ (n : ℝ) := le_trans hT_hi (by rw [div_le_iff₀ (by positivity)]; nlinarith only [hq_le1, hL, hn_pos])
    have hb_ge20 : (20 : ℝ) ≤ (b : ℝ) := by
      have h1' : (15 / 10 : ℝ) * L ≤ (15 / 10 : ℝ) * L / q := (le_div_iff₀ hq0).mpr (by nlinarith only [hq_le1, hL_pos])
      linarith only [hb_lo, h1', hL]
    push_cast; nlinarith only [hT1_le_n, hδ_ub, hb_ge20, hr_pos]
  -- Plug `u_star` into `Phi_fin N q (n + r * b) (T₁ + r + δ)`:
  have hPhi_le0 : Phi_fin N q ((n + r * b : ℕ) : ℝ) (T₁ + (r : ℝ) + δ) ≤ 0 := by
    set k₂ := T₁ + (r : ℝ) + δ
    set n₂ : ℝ := ((n + r * b : ℕ) : ℝ)
    have hn₂_eq : n₂ = (n : ℝ) + ((r * b : ℕ) : ℝ) := by dsimp only [n₂]; push_cast; ring
    have hcont : Continuous (fun u => k₂ * Real.log (A_fin (2 * N) q u) - u * n₂) :=
      (continuous_const.mul ((continuous_A_fin (2 * N) q).log (fun u => (A_fin_pos (2 * N) q u).ne'))).sub
        (continuous_id.mul continuous_const)
    have hU_ne : (Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ))).Nonempty := ⟨u_star, hu_mem.1.le, hu_mem.2.le⟩
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn hU_ne hcont.continuousOn
    have hsInf_k2 : sInf ((fun u => k₂ * Real.log (A_fin (2 * N) q u) - u * n₂) '' Set.Icc (0 : ℝ) (4 * Real.log (N : ℝ)))
        ≤ k₂ * Real.log (A_fin (2 * N) q u_star) - u_star * n₂ :=
      csInf_le ⟨k₂ * Real.log (A_fin (2 * N) q u₀) - u₀ * n₂, fun y ⟨u, hu, hy⟩ => hy ▸ hu₀_min hu⟩ ⟨u_star, ⟨hu_mem.1.le, hu_mem.2.le⟩, rfl⟩
    have hx1 := xlogx_sub_le (x := (n : ℝ)) (h := ((r * b : ℕ) : ℝ)) hn_pos (Nat.cast_nonneg _)
    rw [← hn₂_eq] at hx1
    have hn2_pos : 0 < n₂ := by linarith only [hn₂_eq, hn_pos, Nat.cast_nonneg (α := ℝ) (r * b)]
    have hlog_n2 : Real.log n₂ - L ≤ ((r * b : ℕ) : ℝ) / (n : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hn2_pos hn_pos)
      rw [Real.log_div hn2_pos.ne' hn_pos.ne'] at h
      have heq : n₂ / (n : ℝ) - 1 = ((r * b : ℕ) : ℝ) / (n : ℝ) := by rw [hn₂_eq]; field_simp [hn_pos.ne']; ring
      linarith only [h, heq]
    have hx2 := xlogx_sub_ge (x := T₁) (h := (r : ℝ) + δ) hT_pos (by linarith only [hk_ge1])
    rw [show T₁ + ((r : ℝ) + δ) = k₂ by dsimp only [k₂]; ring] at hx2
    have hdiff : Phi_fin N q n₂ k₂ - Phi_fin N q (n : ℝ) T₁
        ≤ ((r * b : ℕ) : ℝ) * (L - u_star) + err_step + ((r : ℝ) + δ) * Λ := by
      unfold Phi_fin; rw [hsInf_eq]
      dsimp only [err_step, Λ, k₂, T₁, L] at hx1 hlog_n2 hx2 hsInf_k2 ⊢
      linarith only [hsInf_k2, hx1, hlog_n2, hx2,
        show ((r * b : ℕ) : ℝ) ^ 2 / (n : ℝ) + ((r * b : ℕ) : ℝ) / (n : ℝ) = (((r * b : ℕ) : ℝ) ^ 2 + ((r * b : ℕ) : ℝ)) / (n : ℝ) by ring,
        show (T_curve N q (n : ℝ) + (r : ℝ) + δ) * Real.log (A_fin (2 * N) q u_star) - T_curve N q (n : ℝ) * Real.log (A_fin (2 * N) q u_star)
          - ((r : ℝ) + δ) * Real.log (T_curve N q (n : ℝ)) = ((r : ℝ) + δ) * (Real.log (A_fin (2 * N) q u_star) - Real.log (T_curve N q (n : ℝ))) by ring,
        show u_star * n₂ - u_star * (n : ℝ) = ((r * b : ℕ) : ℝ) * u_star by rw [hn₂_eq]; ring]
    have hzero : ((r * b : ℕ) : ℝ) * (L - u_star) + err_step + ((r : ℝ) + δ) * Λ = 0 := by
      push_cast; dsimp only [δ, N_num]
      field_simp [hΛ_pos.ne']; ring
    linarith only [hdiff, hPhi_T, hzero]
  have hT2_ge : T₁ + (r : ℝ) + δ ≤ T₂ := by
    have hbdd : BddAbove {k : ℝ | 1 ≤ k ∧ k ≤ ((n + r * b : ℕ) : ℝ) ∧ Phi_fin N q ((n + r * b : ℕ) : ℝ) k ≤ 0} :=
      ⟨((n + r * b : ℕ) : ℝ), fun _ hx => hx.2.1⟩
    exact le_csSup hbdd ⟨hk_ge1, hk_le_n2, hPhi_le0⟩
  linarith only [hT2_ge, hδ_lb]

end ChiGnpE2E
