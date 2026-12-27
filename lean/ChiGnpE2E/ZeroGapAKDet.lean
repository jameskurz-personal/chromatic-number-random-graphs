module

public import ChiGnpE2E.ZeroGapAKCore
import Mathlib.Tactic

/-!
# Zero-Gap Alon–Krivelevich Deterministic Coloring & Regime 1 (`ZeroGapAKDet`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Deterministic peeling, list-coloring extension, degeneracy ordering, sequential random selection,
Lovász Local Lemma color-class freeing, and Regime 1 (`0 ≤ p ≤ n^{-7/8}`) two-point concentration
for `ZeroGapAlonKrivelevich.lean`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Regime 1 (`0 ≤ p ≤ n^{-7/8}`) — Łuczak Peeling & `t = 1` Matching Case -/

/-- Helper: adding a vertex `w ∉ U` with `k` neighbors in `U` increases `inducedEdgeCount` by at least `k`. -/
private theorem inducedEdgeCount_insert_ge {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) {w : Fin n} (hw : w ∉ U) :
    inducedEdgeCount G U + (U.filter (G.Adj w)).card ≤ inducedEdgeCount G (insert w U) := by
  set EU := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U)
  set EU' := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ insert w U)
  set Enew := (U.filter (G.Adj w)).image (fun u => s(w, u))
  have hsub1 : EU ⊆ EU' := fun e he => by
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, fun v hv => Finset.mem_insert_of_mem (he.2 v hv)⟩
  have hsub2 : Enew ⊆ EU' := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_filter]
    refine ⟨SimpleGraph.mem_edgeFinset.mpr hu.2, fun v hv => ?_⟩
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_insert_self _ U
    · exact Finset.mem_insert_of_mem hu.1
  have hdisj : Disjoint EU Enew := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he2 with ⟨u, _, rfl⟩
    exact hw ((Finset.mem_filter.mp he1).2 w (Sym2.mem_mk_left w u))
  have hinj : Set.InjOn (fun u : Fin n => s(w, u)) (U.filter (G.Adj w) : Set (Fin n)) := by
    intro u₁ _ u₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hcard : Enew.card = (U.filter (G.Adj w)).card := Finset.card_image_of_injOn hinj
  calc
    inducedEdgeCount G U + (U.filter (G.Adj w)).card
      = EU.card + Enew.card := by rw [hcard]; rfl
    _ = (EU ∪ Enew).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ EU'.card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)

/-- Helper: adding two adjacent vertices `w₁, w₂ ∉ U` each having a neighbor in `U` increases
`inducedEdgeCount` by at least `3`. -/
private theorem inducedEdgeCount_insert_two_ge {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) {w₁ w₂ u₁ u₂ : Fin n}
    (hw₁ : w₁ ∉ U) (hw₂ : w₂ ∉ U) (hadj12 : G.Adj w₁ w₂)
    (hu₁ : u₁ ∈ U) (hadj1 : G.Adj w₁ u₁) (hu₂ : u₂ ∈ U) (hadj2 : G.Adj w₂ u₂) :
    inducedEdgeCount G U + 3 ≤ inducedEdgeCount G (insert w₁ (insert w₂ U)) := by
  set EU := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U)
  set EU' := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ insert w₁ (insert w₂ U))
  set Enew : Finset (Sym2 (Fin n)) := {s(w₁, w₂), s(w₁, u₁), s(w₂, u₂)}
  have hne12 : s(w₁, w₂) ≠ s(w₁, u₁) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hw₂ (h2 ▸ hu₁)
    · exact hw₁ (h1 ▸ hu₁)
  have hne13 : s(w₁, w₂) ≠ s(w₂, u₂) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact G.ne_of_adj hadj12 h1
    · exact hw₁ (h1 ▸ hu₂)
  have hne23 : s(w₁, u₁) ≠ s(w₂, u₂) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact G.ne_of_adj hadj12 h1
    · exact hw₁ (h1 ▸ hu₂)
  have hcard3 : Enew.card = 3 := by
    dsimp only [Enew]
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
  have hsub1 : EU ⊆ EU' := fun e he => by
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (he.2 v hv))⟩
  have hsub2 : Enew ⊆ EU' := by
    intro e he
    simp only [Enew, Finset.mem_insert, Finset.mem_singleton] at he
    rw [Finset.mem_filter]
    rcases he with rfl | rfl | rfl
    · refine ⟨SimpleGraph.mem_edgeFinset.mpr hadj12, fun v hv => ?_⟩
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · refine ⟨SimpleGraph.mem_edgeFinset.mpr hadj1, fun v hv => ?_⟩
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu₁)
    · refine ⟨SimpleGraph.mem_edgeFinset.mpr hadj2, fun v hv => ?_⟩
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu₂)
  have hdisj : Disjoint EU Enew := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Enew, Finset.mem_insert, Finset.mem_singleton] at he2
    rcases he2 with rfl | rfl | rfl
    · exact hw₁ ((Finset.mem_filter.mp he1).2 w₁ (Sym2.mem_mk_left _ _))
    · exact hw₁ ((Finset.mem_filter.mp he1).2 w₁ (Sym2.mem_mk_left _ _))
    · exact hw₂ ((Finset.mem_filter.mp he1).2 w₂ (Sym2.mem_mk_left _ _))
  calc
    inducedEdgeCount G U + 3 = EU.card + Enew.card := by rw [hcard3]; rfl
    _ = (EU ∪ Enew).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ EU'.card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)

/-- **Deterministic Łuczak (1991) Two-Rule Peeling & `(t + 1)`-Coloring Lemma:**
If `t ≥ 2`, `G \ U₀` is `t`-colorable, and every nonempty subset `S` of size `≤ 31 * |U₀|` satisfies
`20 * inducedEdgeCount G S < 29 * |S|`, then `G` is `(t + 1)`-colorable! -/
theorem luczak_colorable_succ {n t : ℕ} (ht : 2 ≤ t) (G : SimpleGraph (Fin n))
    (U₀ : Finset (Fin n))
    (hcol₀ : isColorableOn G (Finset.univ \ U₀) t)
    (hsparse : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ 31 * U₀.card →
      20 * inducedEdgeCount G S < 29 * S.card) :
    G.Colorable (t + 1) := by
  by_cases hU₀ : U₀ = ∅
  · subst hU₀
    rw [Finset.sdiff_empty, isColorableOn_univ_iff] at hcol₀
    exact hcol₀.mono (Nat.le_succ t)
  have hU₀_pos : 1 ≤ U₀.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hU₀)
  let Inv : Finset (Fin n) → Prop :=
    fun U => U₀ ⊆ U ∧ U.card ≤ 30 * U₀.card ∧ 30 * (U.card - U₀.card) ≤ 20 * inducedEdgeCount G U
  have hU₀_inv : Inv U₀ := ⟨Finset.Subset.rfl, by omega, by simp⟩
  set C := (Finset.univ : Finset (Finset (Fin n))).filter Inv
  have hC_ne : C.Nonempty := ⟨U₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU₀_inv⟩⟩
  obtain ⟨U, hUC, hUmax⟩ := Finset.exists_max_image C Finset.card hC_ne
  have hUinv : Inv U := (Finset.mem_filter.mp hUC).2
  have hU_sub : U₀ ⊆ U := hUinv.1
  have hU_card_lt : U.card < 30 * U₀.card := by
    by_contra hge
    have heq : U.card = 30 * U₀.card := by omega
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hsp := hsparse U hne (by omega)
    have h30 := hUinv.2.2
    omega
  -- Rule 1 fails: every `w ∉ U` has at most 1 neighbor in `U`.
  have hrule1 : ∀ w : Fin n, w ∉ U → (U.filter (G.Adj w)).card ≤ 1 := by
    intro w hw
    by_contra hgt; push Not at hgt
    set U' := insert w U
    have hU'_card : U'.card = U.card + 1 := Finset.card_insert_of_notMem hw
    have hedge : inducedEdgeCount G U + (U.filter (G.Adj w)).card ≤ inducedEdgeCount G U' :=
      inducedEdgeCount_insert_ge G U hw
    have hU'_inv : Inv U' := by
      refine ⟨hU_sub.trans (Finset.subset_insert w U), by omega, ?_⟩
      have hU0_le : U₀.card ≤ U.card := Finset.card_le_card hU_sub
      have h30 := hUinv.2.2
      omega
    have hmem : U' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'_inv⟩
    have hle := hUmax U' hmem
    omega
  -- Rule 2 fails: no two adjacent vertices outside `U` both have neighbors in `U`.
  have hrule2 : ∀ w₁ w₂ : Fin n, w₁ ∉ U → w₂ ∉ U → G.Adj w₁ w₂ →
      ∀ u₁ ∈ U, ∀ u₂ ∈ U, G.Adj w₁ u₁ → G.Adj w₂ u₂ → False := by
    intro w₁ w₂ hw₁ hw₂ hadj12 u₁ hu₁ u₂ hu₂ hadj1 hadj2
    set U' := insert w₁ (insert w₂ U)
    have hw12 : w₁ ≠ w₂ := G.ne_of_adj hadj12
    have hU'_card : U'.card = U.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hw12, hw₁]), Finset.card_insert_of_notMem hw₂]
    have hedge : inducedEdgeCount G U + 3 ≤ inducedEdgeCount G U' :=
      inducedEdgeCount_insert_two_ge G U hw₁ hw₂ hadj12 hu₁ hadj1 hu₂ hadj2
    have hU0_le : U₀.card ≤ U.card := Finset.card_le_card hU_sub
    have h30' : 30 * (U'.card - U₀.card) ≤ 20 * inducedEdgeCount G U' := by
      have h30 := hUinv.2.2; omega
    have hU'_le31 : U'.card ≤ 31 * U₀.card := by omega
    by_cases hU'_le30 : U'.card ≤ 30 * U₀.card
    · have hU'_inv : Inv U' :=
        ⟨hU_sub.trans ((Finset.subset_insert w₂ U).trans (Finset.subset_insert w₁ _)), hU'_le30, h30'⟩
      have hle := hUmax U' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'_inv⟩)
      omega
    · have hsp := hsparse U' (Finset.card_pos.mp (by omega)) hU'_le31
      omega
  -- `G[U]` is 2-degenerate, hence 3-colorable!
  have hdegU : isDegenerateOn G U 2 := by
    refine isDegenerateOn_of_edge_bound G U 2 fun S hSU hSne => ?_
    have hS_le : S.card ≤ 31 * U₀.card := le_trans (Finset.card_le_card hSU) (by omega)
    have hsp := hsparse S hSne hS_le
    omega
  obtain ⟨ψ, hψ_lt, hψ_prop⟩ := colorableOn_of_isDegenerateOn G U 2 hdegU
  have hcol_out : isColorableOn G (Finset.univ \ U) t :=
    isColorableOn_mono_subset (Finset.sdiff_subset_sdiff Finset.Subset.rfl hU_sub) hcol₀
  rcases hcol_out with ⟨c, hc_lt, hc_prop⟩
  -- Explicit `(t + 1)`-coloring of `G`!
  rw [← isColorableOn_univ_iff]
  let φ : Fin n → ℕ := fun v =>
    if v ∈ U then
      if ψ v = 0 then t else if ψ v = 1 then 0 else 1
    else
      if ∃ u ∈ U, G.Adj v u ∧ ψ u ≠ 0 then t else c v
  refine ⟨φ, ?_, ?_⟩
  · intro v _
    dsimp only [φ]
    by_cases hvU : v ∈ U
    · simp only [hvU, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hvU, ↓reduceIte]
      split_ifs
      · omega
      · exact Nat.lt_succ_of_lt (hc_lt v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩))
  · intro x _ y _ hadj
    dsimp only [φ]
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · simp only [hxU, hyU, ↓reduceIte]
      have hne := hψ_prop x hxU y hyU hadj
      have hxl := hψ_lt x hxU
      have hyl := hψ_lt y hyU
      split_ifs <;> omega
    · simp only [hxU, hyU, ↓reduceIte]
      by_cases hψx : ψ x = 0
      · simp only [hψx, ↓reduceIte]
        have hno : ¬ ∃ u ∈ U, G.Adj y u ∧ ψ u ≠ 0 := by
          rintro ⟨u, huU, hyu, hψu⟩
          have hux : u ≠ x := fun h => hψu (h ▸ hψx)
          have hcard2 : 2 ≤ (U.filter (G.Adj y)).card := by
            have hsub : ({x, u} : Finset (Fin n)) ⊆ U.filter (G.Adj y) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [Finset.mem_filter]
              rcases hz with rfl | rfl
              · exact ⟨hxU, hadj.symm⟩
              · exact ⟨huU, hyu⟩
            rw [← Finset.card_pair hux.symm]
            exact Finset.card_le_card hsub
          have hr1 := hrule1 y hyU
          omega
        simp only [hno, ↓reduceIte]
        have hcy := hc_lt y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyU⟩)
        omega
      · simp only [hψx, ↓reduceIte]
        have hex : ∃ u ∈ U, G.Adj y u ∧ ψ u ≠ 0 := ⟨x, hxU, hadj.symm, hψx⟩
        simp only [hex, ↓reduceIte]
        split_ifs <;> omega
    · simp only [hxU, hyU, ↓reduceIte]
      by_cases hψy : ψ y = 0
      · simp only [hψy, ↓reduceIte]
        have hno : ¬ ∃ u ∈ U, G.Adj x u ∧ ψ u ≠ 0 := by
          rintro ⟨u, huU, hxu, hψu⟩
          have huy : u ≠ y := fun h => hψu (h ▸ hψy)
          have hcard2 : 2 ≤ (U.filter (G.Adj x)).card := by
            have hsub : ({y, u} : Finset (Fin n)) ⊆ U.filter (G.Adj x) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [Finset.mem_filter]
              rcases hz with rfl | rfl
              · exact ⟨hyU, hadj⟩
              · exact ⟨huU, hxu⟩
            rw [← Finset.card_pair huy.symm]
            exact Finset.card_le_card hsub
          have hr1 := hrule1 x hxU
          omega
        simp only [hno, ↓reduceIte]
        have hcx := hc_lt x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩)
        omega
      · simp only [hψy, ↓reduceIte]
        have hex : ∃ u ∈ U, G.Adj x u ∧ ψ u ≠ 0 := ⟨y, hyU, hadj, hψy⟩
        simp only [hex, ↓reduceIte]
        split_ifs <;> omega
    · simp only [hxU, hyU, ↓reduceIte]
      by_cases hexX : ∃ u ∈ U, G.Adj x u ∧ ψ u ≠ 0 <;>
      by_cases hexY : ∃ u ∈ U, G.Adj y u ∧ ψ u ≠ 0
      · rcases hexX with ⟨u₁, hu₁, hadj1, _⟩
        rcases hexY with ⟨u₂, hu₂, hadj2, _⟩
        exact (hrule2 x y hxU hyU hadj u₁ hu₁ u₂ hu₂ hadj1 hadj2).elim
      · simp only [hexX, hexY, ↓reduceIte]
        have hcy := hc_lt y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyU⟩)
        omega
      · simp only [hexX, hexY, ↓reduceIte]
        have hcx := hc_lt x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩)
        omega
      · simp only [hexX, hexY, ↓reduceIte]
        exact hc_prop x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩)
          y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyU⟩) hadj

/-- Helper: exact probability `P(χ(G) ≤ 1) = (1 - p)^C(n, 2)`. -/
theorem gnpProb_chromatic_le_one {n : ℕ} (p : ℝ) :
    gnpProb n p (fun G => G.chromaticNumber ≤ ((1 : ℕ) : ℕ∞)) = (1 - p) ^ (n.choose 2) := by
  have h := gnpProb_isIndepSet p (Finset.univ : Finset (Fin n))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  unfold gnpProb
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext G
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, chromaticNumber_le_iff_colorable_bridge]
  constructor
  · rintro ⟨C⟩ u _ v _ hadj
    exact C.valid hadj (Subsingleton.elim (C u) (C v))
  · intro hind
    exact ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) (fun {u v} hadj =>
      (hind u (Finset.mem_univ u) v (Finset.mem_univ v) hadj).elim)⟩

/-- Helper: combining lower and upper chromatic bounds into two-point concentration `{t, t + 1}`. -/
theorem gnpProb_two_point_of_tails {n t : ℕ} (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - gnpProb n p (fun G => G.chromaticNumber ≤ ((t - 1 : ℕ) : ℕ∞))
      - gnpProb n p (fun G => ¬ G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞))
      ≤ gnpProb n p (fun G => G.chromaticNumber = (t : ℕ∞) ∨ G.chromaticNumber = ((t + 1 : ℕ) : ℕ∞)) := by
  have hunion := gnpProb_union_le hp0 hp1
    (fun G : SimpleGraph (Fin n) => G.chromaticNumber ≤ ((t - 1 : ℕ) : ℕ∞))
    (fun G : SimpleGraph (Fin n) => ¬ G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞))
  have hcompl := gnpProb_compl p
    (fun G : SimpleGraph (Fin n) => G.chromaticNumber = (t : ℕ∞) ∨ G.chromaticNumber = ((t + 1 : ℕ) : ℕ∞))
  have hmono : gnpProb n p (fun G => ¬ (G.chromaticNumber = (t : ℕ∞) ∨ G.chromaticNumber = ((t + 1 : ℕ) : ℕ∞)))
      ≤ gnpProb n p (fun G => G.chromaticNumber ≤ ((t - 1 : ℕ) : ℕ∞) ∨ ¬ G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞)) := by
    refine gnpProb_mono hp0 hp1 fun G hnot => ?_
    by_contra hboth; push Not at hboth; apply hnot
    cases h : G.chromaticNumber with
    | top => rw [h] at hboth; exact (not_le_of_gt (WithTop.coe_lt_top (t + 1)) hboth.2).elim
    | coe a =>
      rw [h] at hboth
      have h1 : t - 1 < a := by exact_mod_cast hboth.1
      have h2 : a ≤ t + 1 := by exact_mod_cast hboth.2
      have hcases : a = t ∨ a = t + 1 := by omega
      rcases hcases with rfl | rfl <;> simp
  linarith

/-- **Uniform Regime 1 Theorem (`0 ≤ p ≤ n^{-7/8}`):**
For all sufficiently large `n` and ALL `p ∈ [0, n^{-7/8}]`, letting
`t = akThreshold n p (1 / Real.log n)`,
`P(χ(G(n, p)) ∈ {t, t + 1}) ≥ 1 - 4 / Real.log n`. -/
theorem ak_regime1_uniform :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ p : ℝ, 0 ≤ p → p ≤ (n : ℝ) ^ (-(7 / 8 : ℝ)) →
      let t := akThreshold n p (1 / Real.log (n : ℝ))
      1 - 4 / Real.log (n : ℝ)
        ≤ gnpProb n p (fun G => G.chromaticNumber = (t : ℕ∞) ∨ G.chromaticNumber = ((t + 1 : ℕ) : ℕ∞)) := by
  -- Asymptotic thresholds depending ONLY on `n`
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop 10
  have h_loglog_n : ∀ᶠ n : ℕ in atTop,
      (32 * (Real.log (Real.log (n : ℝ))) ^ 2 * Real.log (n : ℝ)) / (n : ℝ) ≤ 1 := by
    have h1 : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 2 : ℝ) ≤ 1 :=
      (tendsto_log_pow_div_rpow_zero 3 (by norm_num : (0 : ℝ) < 1 / 2)).eventually (Iic_mem_nhds (by norm_num))
    have h2 : ∀ᶠ n : ℕ in atTop, (32 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 32
    filter_upwards [eventually_ge_atTop 10, hlog_big, h1, h2] with n hn hlog h1n h2n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_nonneg (by linarith)
    have hnum : 32 * (Real.log (Real.log (n : ℝ))) ^ 2 * Real.log (n : ℝ) ≤ 32 * (Real.log (n : ℝ)) ^ 3 := by
      have hsq : (Real.log (Real.log (n : ℝ))) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hll_nn hll_le 2
      nlinarith
    have hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp h1n
    have hhalf_sq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [div_le_one hn_pos]
    nlinarith
  have h_del_cap : ∀ᶠ n : ℕ in atTop,
      31 * (2 * Real.sqrt (2 * Real.log (Real.log (n : ℝ)) + 1) * Real.sqrt (n : ℝ))
        ≤ (n : ℝ) ^ (51 / 100 : ℝ) := by
    have h1 : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 1 / (n : ℝ) ^ (1 / 100 : ℝ) ≤ 1 / (1000 : ℝ) :=
      (tendsto_log_pow_div_rpow_zero 1 (by norm_num : (0 : ℝ) < 1 / 100)).eventually
        (Iic_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 10, hlog_big, h1] with n hn hlog h1n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have hsq1 : Real.sqrt (2 * Real.log (Real.log (n : ℝ)) + 1) ≤ Real.log (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) / 1000 := by
      have hdiv := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp h1n
      linarith [pow_one (Real.log (n : ℝ))]
    have hsqn : Real.sqrt (n : ℝ) = (n : ℝ) ^ (50 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; norm_num
    have hprod : (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (50 / 100 : ℝ) = (n : ℝ) ^ (51 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hsqn]
    have hnn : 0 ≤ (n : ℝ) ^ (50 / 100 : ℝ) := (Real.rpow_pos_of_pos hn_pos _).le
    have hmul1 : 31 * (2 * Real.sqrt (2 * Real.log (Real.log (n : ℝ)) + 1) * (n : ℝ) ^ (50 / 100 : ℝ))
        ≤ 62 * Real.log (n : ℝ) * (n : ℝ) ^ (50 / 100 : ℝ) := by nlinarith
    have hmul2 : 62 * Real.log (n : ℝ) * (n : ℝ) ^ (50 / 100 : ℝ)
        ≤ (62 / 1000 : ℝ) * ((n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (50 / 100 : ℝ)) := by nlinarith
    rw [hprod] at hmul2
    have h51_pos : 0 ≤ (n : ℝ) ^ (51 / 100 : ℝ) := (Real.rpow_pos_of_pos hn_pos _).le
    nlinarith
  have h_sparse_tail : ∀ᶠ n : ℕ in atTop,
      Real.exp 1 * (n : ℝ) ^ (-(39 / 1000 : ℝ)) ≤ 1 / 2 ∧
      2 * (Real.exp 1 * (n : ℝ) ^ (-(39 / 1000 : ℝ))) ^ 4 ≤ 1 / Real.log (n : ℝ) := by
    have h1 : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 1 / (n : ℝ) ^ (1 / 10 : ℝ) ≤ 1 / 1000 :=
      (tendsto_log_pow_div_rpow_zero 1 (by norm_num : (0 : ℝ) < 1 / 10)).eventually
        (Iic_mem_nhds (by norm_num))
    have h2 : ∀ᶠ n : ℕ in atTop, (20 : ℝ) ≤ (n : ℝ) ^ (39 / 1000 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 39 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 20
    filter_upwards [eventually_ge_atTop 10, hlog_big, h1, h2] with n hn hlog h1n h2n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hr1 : Real.exp 1 * (n : ℝ) ^ (-(39 / 1000 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      linarith
    refine ⟨hr1, ?_⟩
    have hpow4 : (Real.exp 1 * (n : ℝ) ^ (-(39 / 1000 : ℝ))) ^ 4
        ≤ 81 * (n : ℝ) ^ (-(156 / 1000 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
      have h156 : -(39 / 1000 : ℝ) * (4 : ℕ) = -(156 / 1000 : ℝ) := by norm_num
      rw [h156]
      have hhe : Real.exp 1 ^ 4 ≤ 81 := by
        calc
          Real.exp 1 ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 4
          _ = 81 := by norm_num
      exact mul_le_mul_of_nonneg_right hhe (Real.rpow_pos_of_pos hn_pos _).le
    have h156_le : (n : ℝ) ^ (-(156 / 1000 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) / 1000 := by
      have hdiv := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp h1n
      linarith [pow_one (Real.log (n : ℝ))]
    have hinv_le : 162 * (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (by linarith : 0 < Real.log (n : ℝ))]
      nlinarith
    have h162 : 2 * (Real.exp 1 * (n : ℝ) ^ (-(39 / 1000 : ℝ))) ^ 4 ≤ 162 * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
      nlinarith
    linarith
  have hall := (eventually_ge_atTop 100).and (hlog_big.and (h_loglog_n.and (h_del_cap.and h_sparse_tail)))
  rcases Filter.eventually_atTop.mp hall with ⟨N₁, hN₁⟩
  refine ⟨N₁, fun n hn p hp0 hp_hi => ?_⟩
  rcases hN₁ n hn with ⟨hn100, hlog10, hlln, hdelcap, hsp1, hsp2⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hp1 : p ≤ 1 := by
    refine le_trans hp_hi ?_
    rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
    exact Real.one_le_rpow hn_ge1 (by norm_num)
  set ε : ℝ := 1 / Real.log (n : ℝ)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (div_le_one hlog_pos).mpr (by linarith)
  set t := akThreshold n p ε
  have ht_pos : 1 ≤ t := akThreshold_pos (by omega) hε0 hε1
  have hlow_tail : gnpProb n p (fun G => G.chromaticNumber ≤ ((t - 1 : ℕ) : ℕ∞)) < ε :=
    akThreshold_lt_prob hε1 (by omega)
  have htwo := gnpProb_two_point_of_tails (n := n) ht_pos hp0 hp1
  suffices hup_tail : gnpProb n p (fun G => ¬ G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞)) ≤ 3 * ε by
    have : 4 / Real.log (n : ℝ) = 4 * ε := by dsimp only [ε]; ring
    change 1 - 4 / Real.log (n : ℝ) ≤ gnpProb n p (fun G => G.chromaticNumber = (t : ℕ∞) ∨ G.chromaticNumber = ((t + 1 : ℕ) : ℕ∞))
    linarith
  by_cases ht1 : t = 1
  · -- Case `t = 1`: `P(χ ≤ 1) = (1 - p)^C(n, 2) ≥ 1 / log n` implies `p ≤ 4 log log n / n^2`
    -- hence `P(∃ v, deg(v) ≥ 2) ≤ n C(n, 2) p^2 ≤ 1 / log n`, and `maxDeg ≤ 1 → χ ≤ 2`.
    have hprob1 := akThreshold_ge_prob (n := n) (p := p) hε1
    change ε ≤ gnpProb n p (fun G => G.chromaticNumber ≤ (t : ℕ∞)) at hprob1
    rw [ht1, gnpProb_chromatic_le_one] at hprob1
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      rw [choose_two_cast]
      have hn100R : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      nlinarith
    have hp_small : p ≤ 4 * Real.log (Real.log (n : ℝ)) / (n : ℝ) ^ 2 := by
      by_cases hpz : p = 0
      · rw [hpz]; have : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith); positivity
      · have hp_lt1 : p < 1 := by
          have h78 : (n : ℝ) ^ (-(7 / 8 : ℝ)) < 1 := by
            rw [Real.rpow_neg hn_pos.le, inv_lt_one_iff₀]
            right
            exact Real.one_lt_rpow (by exact_mod_cast (show 1 < n by omega)) (by norm_num)
          linarith
        have h1mp : 0 < 1 - p := by linarith
        have hlog_p := Real.log_le_log hε0 hprob1
        rw [Real.log_pow, show Real.log ε = -Real.log (Real.log (n : ℝ)) by
          dsimp only [ε]; rw [one_div, Real.log_inv]] at hlog_p
        have h1mp_le := log_one_sub_le (x := p) hp_lt1
        have hpN : p * (n.choose 2 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
          have : (n.choose 2 : ℝ) * Real.log (1 - p) ≤ (n.choose 2 : ℝ) * (-p) :=
            mul_le_mul_of_nonneg_left h1mp_le (Nat.cast_nonneg _)
          linarith
        rw [le_div_iff₀ (pow_pos hn_pos 2)]
        nlinarith
    have hdeg2 : gnpProb n p (fun G => ¬ G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞))
        ≤ gnpProb n p (fun G => ∃ v : Fin n, 2 ≤ (Finset.univ.filter (G.Adj v)).card) := by
      refine gnpProb_mono hp0 hp1 fun G hnot => ?_
      by_contra hall; push Not at hall
      apply hnot
      rw [ht1, chromaticNumber_le_iff_colorable_bridge]
      exact colorable_two_of_maxDeg_le_one G (fun v => Nat.lt_succ_iff.mp (hall v))
    have hdeg_ub := gnpProb_exists_deg_ge_le (n := n) (D := 2) hp0 hp1
    have hch2_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      rw [choose_two_cast]; nlinarith
    have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
    have hcalc : (n : ℝ) * (n.choose 2 : ℝ) * p ^ 2 ≤ ε := by
      have hp2 : p ^ 2 ≤ (4 * Real.log (Real.log (n : ℝ)) / (n : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ hp0 hp_small 2
      have h1 : (n : ℝ) * (n.choose 2 : ℝ) * p ^ 2
          ≤ (n : ℝ) * ((n : ℝ) ^ 2 / 2) * (4 * Real.log (Real.log (n : ℝ)) / (n : ℝ) ^ 2) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hch2_le hn_pos.le) hp2 (sq_nonneg p) (by positivity)
      have h2 : (n : ℝ) * ((n : ℝ) ^ 2 / 2) * (4 * Real.log (Real.log (n : ℝ)) / (n : ℝ) ^ 2) ^ 2
          = 8 * (Real.log (Real.log (n : ℝ))) ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      have h3 : 8 * (Real.log (Real.log (n : ℝ))) ^ 2 / (n : ℝ) ≤ ε := by
        dsimp only [ε]
        rw [div_le_div_iff₀ hn_pos hlog_pos, one_mul]
        have h4 := (div_le_one hn_pos).mp hlln
        nlinarith
      linarith
    linarith
  · -- Case `t ≥ 2`: Lemma 2.3 + small-subset `20 e(S) < 29 |S|` + `luczak_colorable_succ`!
    have ht2 : 2 ≤ t := by omega
    set lam : ℝ := Real.sqrt (2 * Real.log (Real.log (n : ℝ)) + 1)
    have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
    have hlam_sq : lam ^ 2 = 2 * Real.log (Real.log (n : ℝ)) + 1 :=
      Real.sq_sqrt (by linarith)
    have hexp_lt : Real.exp (-(lam ^ 2 / 2)) < ε := by
      rw [hlam_sq]
      have harg : -((2 * Real.log (Real.log (n : ℝ)) + 1) / 2)
          = -Real.log (Real.log (n : ℝ)) - 1 / 2 := by ring
      rw [harg, Real.exp_sub, Real.exp_neg, Real.exp_log hlog_pos]
      have he1 : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
      dsimp only [ε]
      rw [inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
      nlinarith [div_pos one_pos hlog_pos]
    have hdel_prob := gnpProb_minDelToColorable_lt (n := n) (t := t) (by omega) hp0 hp1 hlam_pos
      (akThreshold_ge_prob hε1) hexp_lt
    -- Bound probability of dense subset of size `≤ T := ⌊n^{0.51}⌋` with `20 e(S) ≥ 29 |S|`
    set T : ℕ := Nat.floor ((n : ℝ) ^ (51 / 100 : ℝ))
    let m : ℕ → ℕ := fun s => (29 * s + 19) / 20
    have hbad_dense : gnpProb n p (fun G => ∃ S : Finset (Fin n),
        1 ≤ S.card ∧ S.card ≤ T ∧ m S.card ≤ inducedEdgeCount G S) ≤ ε := by
      refine le_trans (gnpProb_exists_dense_subset_le hp0 hp1 T m) ?_
      have hterm_le : ∀ s ∈ Finset.Icc 1 T,
          (n.choose s : ℝ) * ((s.choose 2).choose (m s) : ℝ) * p ^ (m s)
            ≤ if s < 4 then 0 else (Real.exp 1 * (n : ℝ) ^ (-(39 / 1000 : ℝ))) ^ s := by
        intro s hs
        rw [Finset.mem_Icc] at hs
        by_cases hs4 : s < 4
        · simp only [hs4, ↓reduceIte]
          have hs1 : 1 ≤ s := hs.1
          have hgt : s.choose 2 < m s := by
            dsimp only [m]
            interval_cases s <;> decide
          rw [Nat.choose_eq_zero_of_lt hgt]; simp
        · simp only [hs4, ↓reduceIte]
          have hs1 : 1 ≤ s := hs.1
          have hm1 : 1 ≤ m s := by dsimp only [m]; omega
          have hd := dense_subset_term_le (n := n) (s := s) (m := m s) hs1 hm1 hp0
          have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
          have hm_ge : (29 / 20 : ℝ) * (s : ℝ) ≤ (m s : ℝ) := by
            have hnat : 29 * s ≤ 20 * m s := by dsimp only [m]; omega
            have hR : (29 : ℝ) * (s : ℝ) ≤ 20 * (m s : ℝ) := by exact_mod_cast hnat
            linarith
          have hs_le_n51 : (s : ℝ) ≤ (n : ℝ) ^ (51 / 100 : ℝ) :=
            le_trans (by exact_mod_cast hs.2) (Nat.floor_le (Real.rpow_pos_of_pos hn_pos _).le)
          have hsp_le : (s : ℝ) * p ≤ (n : ℝ) ^ (-(365 / 1000 : ℝ)) := by
            calc
              (s : ℝ) * p ≤ (n : ℝ) ^ (51 / 100 : ℝ) * (n : ℝ) ^ (-(7 / 8 : ℝ)) :=
                mul_le_mul hs_le_n51 hp_hi hp0 (Real.rpow_pos_of_pos hn_pos _).le
              _ = (n : ℝ) ^ (-(365 / 1000 : ℝ)) := by
                rw [← Real.rpow_add hn_pos]; norm_num
          have hsp_le1 : (s : ℝ) * p ≤ 1 := by
            refine le_trans hsp_le ?_
            rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
            exact Real.one_le_rpow hn_ge1 (by norm_num)
          have hbase_le : Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (m s : ℝ)) ≤ (s : ℝ) * p := by
            have he29 : Real.exp 1 ≤ 29 / 10 := by linarith [Real.exp_one_lt_d9]
            have hm_pos : (0 : ℝ) < (m s : ℝ) := by positivity
            rw [div_le_iff₀ (by positivity)]
            have h2m : (29 / 10 : ℝ) * (s : ℝ) ≤ 2 * (m s : ℝ) := by linarith
            calc
              Real.exp 1 * (s : ℝ) ^ 2 * p = (Real.exp 1 * (s : ℝ)) * ((s : ℝ) * p) := by ring
              _ ≤ ((29 / 10 : ℝ) * (s : ℝ)) * ((s : ℝ) * p) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he29 hs_pos.le) (by positivity)
              _ ≤ (2 * (m s : ℝ)) * ((s : ℝ) * p) :=
                mul_le_mul_of_nonneg_right h2m (by positivity)
              _ = (s : ℝ) * p * (2 * (m s : ℝ)) := by ring
          have hpow_m : (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (m s : ℝ))) ^ (m s)
              ≤ ((s : ℝ) * p) ^ ((29 / 20 : ℝ) * (s : ℝ)) := by
            calc
              (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (m s : ℝ))) ^ (m s)
                ≤ ((s : ℝ) * p) ^ (m s) := pow_le_pow_left₀ (by positivity) hbase_le (m s)
              _ = ((s : ℝ) * p) ^ ((m s : ℝ)) := (Real.rpow_natCast _ _).symm
              _ ≤ ((s : ℝ) * p) ^ ((29 / 20 : ℝ) * (s : ℝ)) := by
                  by_cases hsp0 : (s : ℝ) * p = 0
                  · rw [hsp0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
                  · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (by positivity) (Ne.symm hsp0))
                      hsp_le1 hm_ge
          have hcomb : (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * ((s : ℝ) * p) ^ ((29 / 20 : ℝ) * (s : ℝ))
              ≤ (Real.exp 1 * (n : ℝ) ^ (-(39 / 1000 : ℝ))) ^ s := by
            have hrewrite : ((s : ℝ) * p) ^ ((29 / 20 : ℝ) * (s : ℝ))
                = (((s : ℝ) * p) ^ (29 / 20 : ℝ)) ^ s := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            rw [hrewrite, ← mul_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ s
            have hsp29 : ((s : ℝ) * p) ^ (29 / 20 : ℝ)
                = (s : ℝ) ^ (29 / 20 : ℝ) * p ^ (29 / 20 : ℝ) :=
              Real.mul_rpow hs_pos.le hp0
            rw [hsp29]
            have hs_div : (Real.exp 1 * (n : ℝ) / (s : ℝ)) * ((s : ℝ) ^ (29 / 20 : ℝ) * p ^ (29 / 20 : ℝ))
                = Real.exp 1 * (n : ℝ) * (s : ℝ) ^ (9 / 20 : ℝ) * p ^ (29 / 20 : ℝ) := by
              have hs1 : (s : ℝ) ^ (29 / 20 : ℝ) / (s : ℝ) = (s : ℝ) ^ (9 / 20 : ℝ) := by
                conv_lhs => arg 2; rw [← Real.rpow_one (s : ℝ)]
                rw [← Real.rpow_sub hs_pos]; norm_num
              calc
                (Real.exp 1 * (n : ℝ) / (s : ℝ)) * ((s : ℝ) ^ (29 / 20 : ℝ) * p ^ (29 / 20 : ℝ))
                  = Real.exp 1 * (n : ℝ) * ((s : ℝ) ^ (29 / 20 : ℝ) / (s : ℝ)) * p ^ (29 / 20 : ℝ) := by ring
                _ = Real.exp 1 * (n : ℝ) * (s : ℝ) ^ (9 / 20 : ℝ) * p ^ (29 / 20 : ℝ) := by rw [hs1]
            rw [hs_div]
            have hs9 : (s : ℝ) ^ (9 / 20 : ℝ) ≤ ((n : ℝ) ^ (51 / 100 : ℝ)) ^ (9 / 20 : ℝ) :=
              Real.rpow_le_rpow hs_pos.le hs_le_n51 (by norm_num)
            have hp29 : p ^ (29 / 20 : ℝ) ≤ ((n : ℝ) ^ (-(7 / 8 : ℝ))) ^ (29 / 20 : ℝ) :=
              Real.rpow_le_rpow hp0 hp_hi (by norm_num)
            rw [← Real.rpow_mul hn_pos.le] at hs9 hp29
            have hmul_sp : (s : ℝ) ^ (9 / 20 : ℝ) * p ^ (29 / 20 : ℝ)
                ≤ (n : ℝ) ^ (51 / 100 * (9 / 20 : ℝ)) * (n : ℝ) ^ (-(7 / 8 : ℝ) * (29 / 20 : ℝ)) :=
              mul_le_mul hs9 hp29 (Real.rpow_nonneg hp0 _) (Real.rpow_pos_of_pos hn_pos _).le
            have hexp_comb : (n : ℝ) * ((n : ℝ) ^ (51 / 100 * (9 / 20 : ℝ)) * (n : ℝ) ^ (-(7 / 8 : ℝ) * (29 / 20 : ℝ)))
                ≤ (n : ℝ) ^ (-(39 / 1000 : ℝ)) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
            have he_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
            calc
              Real.exp 1 * (n : ℝ) * (s : ℝ) ^ (9 / 20 : ℝ) * p ^ (29 / 20 : ℝ)
                = Real.exp 1 * ((n : ℝ) * ((s : ℝ) ^ (9 / 20 : ℝ) * p ^ (29 / 20 : ℝ))) := by ring
              _ ≤ Real.exp 1 * ((n : ℝ) * ((n : ℝ) ^ (51 / 100 * (9 / 20 : ℝ)) * (n : ℝ) ^ (-(7 / 8 : ℝ) * (29 / 20 : ℝ)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul_sp hn_pos.le) he_nn
              _ ≤ Real.exp 1 * (n : ℝ) ^ (-(39 / 1000 : ℝ)) := mul_le_mul_of_nonneg_left hexp_comb he_nn
          exact le_trans hd (le_trans (mul_le_mul_of_nonneg_left hpow_m (by positivity)) hcomb)
      -- Geometric sum `∑_{s=4}^T r^s ≤ 2 * r^4` for `0 ≤ r ≤ 1/2`
      set r : ℝ := Real.exp 1 * (n : ℝ) ^ (-(39 / 1000 : ℝ))
      have hr0 : 0 ≤ r := by positivity
      have hgeom : ∑ s ∈ Finset.Icc 1 T, (if s < 4 then (0 : ℝ) else r ^ s) ≤ 2 * r ^ 4 := by
        have hstep : ∀ M : ℕ, ∑ s ∈ Finset.Icc 4 M, r ^ s ≤ 2 * r ^ 4 := by
          intro M
          have hsub : (1 - r) * ∑ s ∈ Finset.Icc 4 M, r ^ s ≤ r ^ 4 := by
            induction M with
            | zero => simp; positivity
            | succ M ihM =>
              by_cases hM3 : M + 1 < 4
              · have hem : Finset.Icc 4 (M + 1) = ∅ := by ext k; simp; omega
                rw [hem, Finset.sum_empty, mul_zero]; positivity
              · have hM4 : 4 ≤ M + 1 := by omega
                by_cases hM4eq : M + 1 = 4
                · rw [hM4eq, Finset.Icc_self, Finset.sum_singleton]
                  nlinarith [pow_nonneg hr0 4]
                · have h4M : 4 ≤ M := by omega
                  have hsplit : Finset.Icc 4 (M + 1) = insert (M + 1) (Finset.Icc 4 M) := by
                    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hsplit, Finset.sum_insert (by simp)]
                  -- Easier: direct `r^4 * ∑_{j < M-2} r^j` using `geom_sum_eq` or direct induction!
                  have hdirect : ∀ k : ℕ, (1 - r) * ∑ j ∈ Finset.range k, r ^ (4 + j) = r ^ 4 - r ^ (4 + k) := by
                    intro k; induction k with
                    | zero => simp
                    | succ k ihk =>
                      rw [Finset.sum_range_succ, mul_add, ihk]
                      have : 4 + (k + 1) = (4 + k) + 1 := by omega
                      rw [this, pow_succ]; ring
                  have hbij : ∑ s ∈ Finset.Icc 4 M, r ^ s = ∑ j ∈ Finset.range (M - 3), r ^ (4 + j) := by
                    refine Finset.sum_bij (fun s _ => s - 4) ?_ ?_ ?_ ?_
                    · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
                    · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Icc] at hs₁ hs₂; omega
                    · intro j hj; rw [Finset.mem_range] at hj
                      exact ⟨4 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                    · intro s hs; rw [Finset.mem_Icc] at hs; congr 1; omega
                  rw [hbij, mul_add, hdirect (M - 3)]
                  have hpow_eq : 4 + (M - 3) = M + 1 := by omega
                  rw [hpow_eq]
                  have h1 : (1 - r) * r ^ (M + 1) + (r ^ 4 - r ^ (M + 1)) = r ^ 4 - r * r ^ (M + 1) := by ring
                  have hnn : 0 ≤ r * r ^ (M + 1) := mul_nonneg hr0 (pow_nonneg hr0 _)
                  linarith
          have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 4 M, r ^ s :=
            Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _
          nlinarith
        calc
          ∑ s ∈ Finset.Icc 1 T, (if s < 4 then (0 : ℝ) else r ^ s)
            = ∑ s ∈ (Finset.Icc 1 T).filter (fun s => ¬ s < 4), r ^ s := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun s _ => by by_cases h : s < 4 <;> simp [h]
          _ = ∑ s ∈ Finset.Icc 4 T, r ^ s := by
              congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          _ ≤ 2 * r ^ 4 := hstep T
      exact le_trans (Finset.sum_le_sum hterm_le) (le_trans hgeom hsp2)
    -- Combine deletion bound and sparsity bound via deterministic `luczak_colorable_succ`!
    have hnot_sub : gnpProb n p (fun G => ¬ G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞))
        ≤ gnpProb n p (fun G => 2 * lam * Real.sqrt (n : ℝ) ≤ (minDelToColorable G t : ℝ) ∨
            ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ T ∧ m S.card ≤ inducedEdgeCount G S) := by
      refine gnpProb_mono hp0 hp1 fun G hnot => ?_
      by_contra hboth; push Not at hboth
      rcases hboth with ⟨hdel_lt, hno_dense⟩
      rcases minDelToColorable_spec G t with ⟨U₀, hU₀_card, hcol₀⟩
      apply hnot
      rw [chromaticNumber_le_iff_colorable_bridge]
      refine luczak_colorable_succ ht2 G U₀ hcol₀ fun S hSne hS_le => ?_
      have hS_le_T : S.card ≤ T := by
        have h31_le : (31 * U₀.card : ℝ) ≤ (n : ℝ) ^ (51 / 100 : ℝ) := by
          have hU0R : (U₀.card : ℝ) < 2 * lam * Real.sqrt (n : ℝ) := by rwa [hU₀_card]
          have h1 : (31 * U₀.card : ℝ) ≤ 31 * (2 * lam * Real.sqrt (n : ℝ)) := by linarith
          exact le_trans h1 hdelcap
        have hSR : (S.card : ℝ) ≤ (n : ℝ) ^ (51 / 100 : ℝ) :=
          le_trans (by exact_mod_cast hS_le) h31_le
        exact Nat.le_floor hSR
      have hlt_m : inducedEdgeCount G S < m S.card :=
        hno_dense S (Finset.card_pos.mpr hSne) hS_le_T
      dsimp only [m] at hlt_m
      omega
    have hu := gnpProb_union_le hp0 hp1
      (fun G => 2 * lam * Real.sqrt (n : ℝ) ≤ (minDelToColorable G t : ℝ))
      (fun G => ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ T ∧ m S.card ≤ inducedEdgeCount G S)
    linarith

/-! ### Part 2: Common Alon–Krivelevich Peeling & Free-Lists Extension (`n^{-7/8} ≤ p ≤ n^{-0.55}`) -/

/-- **Alon–Krivelevich `U`-Peeling Lemma:**
Starting from `U₀` with `G \ U₀` `t`-colorable, if every nonempty `S` of size `≤ 2 * |U₀|` has
`inducedEdgeCount G S < 20 * |S|`, then there exists `U ⊇ U₀` with `|U| ≤ 2 * |U₀|`,
`G \ U` `t`-colorable, `isDegenerateOn G U 39`, and every `w ∉ U` having `< 40` neighbors in `U`. -/
theorem ak_peel_U {n t : ℕ} (G : SimpleGraph (Fin n)) (U₀ : Finset (Fin n))
    (hcol₀ : isColorableOn G (Finset.univ \ U₀) t)
    (hsparse : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ 2 * U₀.card →
      inducedEdgeCount G S < 20 * S.card) :
    ∃ U : Finset (Fin n), U₀ ⊆ U ∧ U.card ≤ 2 * U₀.card ∧
      isColorableOn G (Finset.univ \ U) t ∧
      isDegenerateOn G U 39 ∧
      ∀ w : Fin n, w ∉ U → (U.filter (G.Adj w)).card < 40 := by
  by_cases hU₀ : U₀ = ∅
  · subst hU₀
    refine ⟨∅, Finset.Subset.rfl, by simp, hcol₀, ?_, fun _ _ => by simp⟩
    intro S hS hSne; exfalso; exact hSne.ne_empty (Finset.subset_empty.mp hS)
  have hU₀_pos : 1 ≤ U₀.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hU₀)
  let Inv : Finset (Fin n) → Prop :=
    fun U => U₀ ⊆ U ∧ U.card ≤ 2 * U₀.card ∧ 40 * (U.card - U₀.card) ≤ inducedEdgeCount G U
  set C := (Finset.univ : Finset (Finset (Fin n))).filter Inv
  have hC_ne : C.Nonempty := ⟨U₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, by omega, by simp⟩⟩
  obtain ⟨U, hUC, hUmax⟩ := Finset.exists_max_image C Finset.card hC_ne
  have hUinv : Inv U := (Finset.mem_filter.mp hUC).2
  have hU_lt : U.card < 2 * U₀.card := by
    by_contra hge
    have heq : U.card = 2 * U₀.card := by omega
    have hsp := hsparse U (Finset.card_pos.mp (by omega)) (by omega)
    have h40 := hUinv.2.2
    omega
  refine ⟨U, hUinv.1, by omega,
    isColorableOn_mono_subset (Finset.sdiff_subset_sdiff Finset.Subset.rfl hUinv.1) hcol₀, ?_, ?_⟩
  · refine isDegenerateOn_of_edge_bound G U 39 fun S hSU hSne => ?_
    have hsp := hsparse S hSne (le_trans (Finset.card_le_card hSU) (by omega))
    omega
  · intro w hw
    by_contra hge; push Not at hge
    set U' := insert w U
    have hU'_card : U'.card = U.card + 1 := Finset.card_insert_of_notMem hw
    have hedge : inducedEdgeCount G U + (U.filter (G.Adj w)).card ≤ inducedEdgeCount G U' :=
      inducedEdgeCount_insert_ge G U hw
    have hU0_le : U₀.card ≤ U.card := Finset.card_le_card hUinv.1
    have hU'_inv : Inv U' :=
      ⟨hUinv.1.trans (Finset.subset_insert w U), by omega, by have := hUinv.2.2; omega⟩
    have hle := hUmax U' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'_inv⟩)
    omega

/-- **Alon–Krivelevich Neighborhood-Freeing Reduction:**
Given `U`, a proper `t`-coloring `f` on `V \ U`, `isDegenerateOn G U 39`, and lists `I u ⊆ range t`
of size `≥ 40` for `u ∈ U` avoiding all adjacent pairs `(w₁, w₂)` in `N(u₁) × N(u₂)` outside `U`,
recoloring `W₀ = {w ∉ U | ∃ u ∈ U, u ~ w ∧ f w ∈ I u}` to color `t` and list-coloring `G[U]`
from `I` yields a proper `(t + 1)`-coloring of `G`. -/
theorem ak_colorable_succ_of_free_lists {n t : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (f : Fin n → ℕ)
    (hf_lt : ∀ w : Fin n, w ∉ U → f w < t)
    (hf_prop : isProperOn G (Finset.univ \ U) f)
    (hdegU : isDegenerateOn G U 39)
    (I : Fin n → Finset ℕ)
    (hI_card : ∀ u ∈ U, 40 ≤ (I u).card)
    (hI_lt : ∀ u ∈ U, ∀ c ∈ I u, c < t)
    (hI_free : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ w₁ : Fin n, ∀ w₂ : Fin n,
      w₁ ∉ U → w₂ ∉ U → G.Adj u₁ w₁ → G.Adj u₂ w₂ → G.Adj w₁ w₂ →
      ¬ (f w₁ ∈ I u₁ ∧ f w₂ ∈ I u₂)) :
    G.Colorable (t + 1) := by
  obtain ⟨ψ, hψ_mem, hψ_prop⟩ := listColorable_of_isDegenerateOn G 39 U hdegU I hI_card
  rw [← isColorableOn_univ_iff]
  let W₀ : Fin n → Prop := fun w => w ∉ U ∧ ∃ u ∈ U, G.Adj u w ∧ f w ∈ I u
  let φ : Fin n → ℕ := fun v =>
    if v ∈ U then ψ v else if W₀ v then t else f v
  refine ⟨φ, ?_, ?_⟩
  · intro v _
    dsimp only [φ]
    by_cases hvU : v ∈ U
    · simp only [hvU, ↓reduceIte]
      exact Nat.lt_succ_of_lt (hI_lt v hvU (ψ v) (hψ_mem v hvU))
    · simp only [hvU, ↓reduceIte]
      by_cases hw : W₀ v
      · simp only [hw, ↓reduceIte]; omega
      · simp only [hw, ↓reduceIte]; exact Nat.lt_succ_of_lt (hf_lt v hvU)
  · intro x _ y _ hadj
    dsimp only [φ]
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · simp only [hxU, hyU, ↓reduceIte]
      exact hψ_prop x hxU y hyU hadj
    · simp only [hxU, hyU, ↓reduceIte]
      by_cases hwy : W₀ y
      · simp only [hwy, ↓reduceIte]
        have := hI_lt x hxU (ψ x) (hψ_mem x hxU)
        omega
      · simp only [hwy, ↓reduceIte]
        intro heq
        apply hwy
        exact ⟨hyU, x, hxU, hadj, heq ▸ hψ_mem x hxU⟩
    · simp only [hxU, hyU, ↓reduceIte]
      by_cases hwx : W₀ x
      · simp only [hwx, ↓reduceIte]
        have := hI_lt y hyU (ψ y) (hψ_mem y hyU)
        omega
      · simp only [hwx, ↓reduceIte]
        intro heq
        apply hwx
        exact ⟨hxU, y, hyU, hadj.symm, heq.symm ▸ hψ_mem y hyU⟩
    · simp only [hxU, hyU, ↓reduceIte]
      by_cases hwx : W₀ x <;> by_cases hwy : W₀ y
      · rcases hwx with ⟨_, u₁, hu₁, hadj1, hf1⟩
        rcases hwy with ⟨_, u₂, hu₂, hadj2, hf2⟩
        exact (hI_free u₁ hu₁ u₂ hu₂ x y hxU hyU hadj1 hadj2 hadj ⟨hf1, hf2⟩).elim
      · simp only [hwx, hwy, ↓reduceIte]
        have := hf_lt y hyU; omega
      · simp only [hwx, hwy, ↓reduceIte]
        have := hf_lt x hxU; omega
      · simp only [hwx, hwy, ↓reduceIte]
        exact hf_prop x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩)
          y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyU⟩) hadj

/-! ### Part 3: Regime 2 (`n^{-7/8} ≤ p ≤ n^{-0.72}`) — Degeneracy Order & Sequential Selection -/

/-- **Degeneracy Ordering of `U`:**
Given `U` of size `k` where every `w ∉ U` has `< 40` neighbors in `U`, max degree is `≤ D_max`,
and every subset `S' ⊆ V` of size `≤ k * D_max` satisfies `inducedEdgeCount G S' ≤ Δ * |S'|`,
there exists an ordering `ord : Fin k ≃ U` such that for every `i : Fin k`, the number of
backward quadruples `(j, w₁, w₂)` with `j < i`, `w₁, w₂ ∉ U`, `ord i ~ w₁ ~ w₂ ~ ord j`
is at most `3200 * D_max * Δ`. -/
theorem ak_degeneracy_order {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (D_max Δ : ℕ)
    (hdeg_out : ∀ w : Fin n, w ∉ U → (U.filter (G.Adj w)).card < 40)
    (hmaxdeg : ∀ u ∈ U, (Finset.univ.filter (G.Adj u)).card ≤ D_max)
    (hmed_sparse : ∀ S' : Finset (Fin n), S'.card ≤ U.card * D_max →
      inducedEdgeCount G S' ≤ Δ * S'.card) :
    ∃ ord : Fin U.card ≃ U,
      ∀ i : Fin U.card,
        ∑ j ∈ Finset.univ.filter (fun j : Fin U.card => j < i),
          (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
            (fun w => G.Adj (ord i).1 w.1 ∧ G.Adj (ord j).1 w.2 ∧ G.Adj w.1 w.2)).card
          ≤ 3200 * D_max * Δ := by
  -- First prove the single-step existence of a low-backward-degree vertex in any nonempty `S ⊆ U`.
  have hstep : ∀ S ⊆ U, S.Nonempty → ∃ u ∈ S,
      ∑ v ∈ S, (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
        (fun w => G.Adj u w.1 ∧ G.Adj v w.2 ∧ G.Adj w.1 w.2)).card
      ≤ 3200 * D_max * Δ := by
    intro S hSU hSne
    set N_S : Finset (Fin n) := (Finset.univ \ U).filter (fun w => ∃ u ∈ S, G.Adj u w)
    have hNS_card : N_S.card ≤ S.card * D_max := by
      have hsub : N_S ⊆ S.biUnion (fun u => Finset.univ.filter (G.Adj u)) := by
        intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨u, huS, huw⟩
        exact Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩⟩
      calc
        N_S.card ≤ (S.biUnion (fun u => Finset.univ.filter (G.Adj u))).card := Finset.card_le_card hsub
        _ ≤ ∑ u ∈ S, (Finset.univ.filter (G.Adj u)).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ S, D_max := Finset.sum_le_sum fun u hu => hmaxdeg u (hSU hu)
        _ = S.card * D_max := by rw [Finset.sum_const, smul_eq_mul]
    have hNS_le_UD : N_S.card ≤ U.card * D_max :=
      le_trans hNS_card (Nat.mul_le_mul_right D_max (Finset.card_le_card hSU))
    -- Total sum of quadruples over `(u, v) ∈ S × S` equals sum over ordered edges `(w₁, w₂)` in `G[N_S]`
    -- of `|N(w₁) ∩ S| * |N(w₂) ∩ S| ≤ 40 * 40 = 1600`!
    set adjNS := (N_S ×ˢ N_S).filter (fun w => G.Adj w.1 w.2)
    have hadjNS_card : adjNS.card = 2 * inducedEdgeCount G N_S := by
      rw [← sum_induced_deg_eq_two_mul_edges G N_S]
      have hbij : adjNS.card = ∑ w₁ ∈ N_S, ((N_S.filter (G.Adj w₁)).image (fun w₂ => (w₁, w₂))).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ⟨w₁, w₂⟩
          simp only [adjNS, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨⟨h1, h2⟩, hadj⟩
            exact ⟨w₁, h1, w₂, ⟨h2, hadj⟩, rfl⟩
          · rintro ⟨a, ha, b, hb, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨⟨ha, hb.1⟩, hb.2⟩
        · intro a _ b _ hab
          change Disjoint ((N_S.filter (G.Adj a)).image (fun w₂ => (a, w₂)))
            ((N_S.filter (G.Adj b)).image (fun w₂ => (b, w₂)))
          rw [Finset.disjoint_left]
          intro q h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          exact hab (congrArg Prod.fst heq).symm
      rw [hbij]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have htotal_le : ∑ u ∈ S, ∑ v ∈ S,
        (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
          (fun w => G.Adj u w.1 ∧ G.Adj v w.2 ∧ G.Adj w.1 w.2)).card
        ≤ 3200 * D_max * Δ * S.card := by
      have hrew : ∑ u ∈ S, ∑ v ∈ S,
          (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
            (fun w => G.Adj u w.1 ∧ G.Adj v w.2 ∧ G.Adj w.1 w.2)).card
          = ∑ w ∈ adjNS, (S.filter (G.Adj w.1)).card * (S.filter (G.Adj w.2)).card := by
        have h1 : ∀ u ∈ S, ∀ v ∈ S,
            (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
              (fun w => G.Adj u w.1 ∧ G.Adj v w.2 ∧ G.Adj w.1 w.2)).card
              = ∑ w ∈ adjNS, if G.Adj u w.1 ∧ G.Adj v w.2 then 1 else 0 := by
          intro u hu v hv
          rw [Finset.sum_boole]
          norm_cast
          congr 1; ext ⟨w₁, w₂⟩
          simp only [adjNS, N_S, Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro ⟨⟨hw₁, hw₂⟩, h1, h2, h12⟩
            exact ⟨⟨⟨⟨hw₁, u, hu, h1⟩, ⟨hw₂, v, hv, h2⟩⟩, h12⟩, h1, h2⟩
          · rintro ⟨⟨⟨⟨hw₁, _⟩, ⟨hw₂, _⟩⟩, h12⟩, h1, h2⟩
            exact ⟨⟨hw₁, hw₂⟩, h1, h2, h12⟩
        calc
          ∑ u ∈ S, ∑ v ∈ S,
              (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
                (fun w => G.Adj u w.1 ∧ G.Adj v w.2 ∧ G.Adj w.1 w.2)).card
            = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ adjNS, if G.Adj u w.1 ∧ G.Adj v w.2 then 1 else 0 :=
              Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => h1 u hu v hv
          _ = ∑ u ∈ S, ∑ w ∈ adjNS, ∑ v ∈ S, if G.Adj u w.1 ∧ G.Adj v w.2 then 1 else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ w ∈ adjNS, ∑ u ∈ S, ∑ v ∈ S, if G.Adj u w.1 ∧ G.Adj v w.2 then 1 else 0 :=
              Finset.sum_comm
          _ = ∑ w ∈ adjNS, (S.filter (G.Adj w.1)).card * (S.filter (G.Adj w.2)).card := by
              refine Finset.sum_congr rfl fun w _ => ?_
              have hprod : ∀ u ∈ S, (∑ v ∈ S, if G.Adj u w.1 ∧ G.Adj v w.2 then (1 : ℕ) else 0)
                  = (if G.Adj w.1 u then 1 else 0) * (S.filter (G.Adj w.2)).card := by
                intro u _
                by_cases hu : G.Adj w.1 u
                · simp only [hu, hu.symm, true_and, ↓reduceIte, one_mul]
                  rw [Finset.sum_boole]; norm_cast
                  congr 1; ext v; simp [SimpleGraph.adj_comm]
                · have hu' : ¬ G.Adj u w.1 := fun h => hu h.symm
                  simp [hu, hu']
              rw [Finset.sum_congr rfl hprod, ← Finset.sum_mul, Finset.sum_boole]
              norm_cast
      rw [hrew]
      calc
        ∑ w ∈ adjNS, (S.filter (G.Adj w.1)).card * (S.filter (G.Adj w.2)).card
          ≤ ∑ _w ∈ adjNS, 1600 := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hw1 : w.1 ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1).1).2
            have hw2 : w.2 ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).2).1).2
            have hd1 : (S.filter (G.Adj w.1)).card ≤ 40 :=
              le_of_lt (lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hSU)) (hdeg_out w.1 hw1))
            have hd2 : (S.filter (G.Adj w.2)).card ≤ 40 :=
              le_of_lt (lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hSU)) (hdeg_out w.2 hw2))
            exact Nat.mul_le_mul hd1 hd2
        _ = adjNS.card * 1600 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * inducedEdgeCount G N_S * 1600 := by rw [hadjNS_card]
        _ ≤ 2 * (Δ * N_S.card) * 1600 := by
            have := hmed_sparse N_S hNS_le_UD; nlinarith
        _ ≤ 2 * (Δ * (S.card * D_max)) * 1600 := by nlinarith
        _ = 3200 * D_max * Δ * S.card := by ring
    by_contra hall; push Not at hall
    have hgt : (3200 * D_max * Δ + 1) * S.card
        ≤ ∑ u ∈ S, ∑ v ∈ S, (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
            (fun w => G.Adj u w.1 ∧ G.Adj v w.2 ∧ G.Adj w.1 w.2)).card := by
      calc
        (3200 * D_max * Δ + 1) * S.card = ∑ _u ∈ S, (3200 * D_max * Δ + 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun u hu => hall u hu
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    nlinarith
  -- Inductively build the ordering `Fin S.card ≃ S` by putting the low-degree vertex LAST!
  suffices hind : ∀ (m : ℕ) (S : Finset (Fin n)), S ⊆ U → S.card = m →
      ∃ ord : Fin m ≃ S,
        ∀ i : Fin m,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i),
            (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
              (fun w => G.Adj (ord i).1 w.1 ∧ G.Adj (ord j).1 w.2 ∧ G.Adj w.1 w.2)).card
            ≤ 3200 * D_max * Δ by
    exact hind U.card U Finset.Subset.rfl rfl
  intro m
  induction m with
  | zero =>
    intro S _ hSc
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hSc
    subst hS0
    refine ⟨{
      toFun := Fin.elim0
      invFun := fun x => (Finset.notMem_empty _ x.2).elim
      left_inv := fun i => Fin.elim0 i
      right_inv := fun x => (Finset.notMem_empty _ x.2).elim
    }, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro S hSU hSc
    obtain ⟨u, huS, hu_deg⟩ := hstep S hSU (Finset.card_pos.mp (by omega))
    set S' := S.erase u
    have hS'sub : S' ⊆ U := (Finset.erase_subset u S).trans hSU
    have hS'card : S'.card = m := by rw [Finset.card_erase_of_mem huS, hSc]; omega
    obtain ⟨ord', hord'⟩ := ih S' hS'sub hS'card
    let toF : Fin (m + 1) → S := fun i =>
      if h : i.1 < m then ⟨(ord' ⟨i.1, h⟩).1, Finset.mem_of_mem_erase (ord' ⟨i.1, h⟩).2⟩
      else ⟨u, huS⟩
    let invF : S → Fin (m + 1) := fun x =>
      if h : x.1 = u then Fin.last m
      else (ord'.symm ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩).castSucc
    have hleft : Function.LeftInverse invF toF := by
      intro i
      dsimp only [toF, invF]
      by_cases hi : i.1 < m
      · simp only [hi, ↓reduceDIte]
        have hne : (ord' ⟨i.1, hi⟩).1 ≠ u := (Finset.mem_erase.mp (ord' ⟨i.1, hi⟩).2).1
        simp only [hne, ↓reduceDIte]
        ext; simp
      · simp only [hi, ↓reduceDIte]
        ext; simp; omega
    have hright : Function.RightInverse invF toF := by
      intro x
      dsimp only [toF, invF]
      by_cases hx : x.1 = u
      · simp only [hx, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
        exact Subtype.ext hx.symm
      · simp only [hx, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt]
        ext; simp
    let ord : Fin (m + 1) ≃ S := ⟨toF, invF, hleft, hright⟩
    refine ⟨ord, fun i => ?_⟩
    by_cases hi : i.1 < m
    · have hoi : (ord i).1 = (ord' ⟨i.1, hi⟩).1 := by dsimp only [ord, toF]; simp [hi]
      rw [hoi]
      have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < i),
            (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
              (fun w => G.Adj (ord' ⟨i.1, hi⟩).1 w.1 ∧ G.Adj (ord j).1 w.2 ∧ G.Adj w.1 w.2)).card
          = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < ⟨i.1, hi⟩),
            (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
              (fun w => G.Adj (ord' ⟨i.1, hi⟩).1 w.1 ∧ G.Adj (ord' j).1 w.2 ∧ G.Adj w.1 w.2)).card := by
        refine Finset.sum_bij (fun j hj => ⟨j.1, lt_trans (Finset.mem_filter.mp hj).2 hi⟩) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
        · intro j hj
          refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by ext; rfl⟩
        · intro j hj
          have hj_lt : j.1 < m := lt_trans (Finset.mem_filter.mp hj).2 hi
          have hoj : (ord j).1 = (ord' ⟨j.1, hj_lt⟩).1 := by dsimp only [ord, toF]; simp [hj_lt]
          rw [hoj]
      rw [hsum_eq]
      exact hord' ⟨i.1, hi⟩
    · have hoi : (ord i).1 = u := by dsimp only [ord, toF]; simp [hi]
      rw [hoi]
      have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < i),
            (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
              (fun w => G.Adj u w.1 ∧ G.Adj (ord j).1 w.2 ∧ G.Adj w.1 w.2)).card
          ≤ ∑ v ∈ S,
            (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
              (fun w => G.Adj u w.1 ∧ G.Adj v w.2 ∧ G.Adj w.1 w.2)).card := by
        calc
          _ = ∑ v ∈ (Finset.univ.filter (fun j : Fin (m + 1) => j < i)).image (fun j => (ord j).1),
                (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
                  (fun w => G.Adj u w.1 ∧ G.Adj v w.2 ∧ G.Adj w.1 w.2)).card := by
              rw [Finset.sum_image]
              intro j₁ _ j₂ _ heq
              exact ord.injective (Subtype.ext heq)
          _ ≤ ∑ v ∈ S,
                (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
                  (fun w => G.Adj u w.1 ∧ G.Adj v w.2 ∧ G.Adj w.1 w.2)).card := by
              refine Finset.sum_le_sum_of_subset fun v hv => ?_
              rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
              exact (ord j).2
      exact le_trans hsum_le hu_deg

/-- Elementary symmetric sum bound: for nonnegative `a : Fin i → ℝ`,
`∑ S ∈ univ.powersetCard m, ∏ j ∈ S, a j ≤ (∑ j, a j)^m / m!`. -/
theorem sum_powersetCard_prod_le {i m : ℕ} (a : Fin i → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∑ S ∈ (Finset.univ : Finset (Fin i)).powersetCard m, ∏ j ∈ S, a j
      ≤ (∑ j : Fin i, a j) ^ m / (m.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [le_div_iff₀ hfac_pos]
  -- Expand `(∑ j, a j)^m = ∑ f : Fin m → Fin i, ∏ r, a (f r)` and restrict to injective `f`!
  have hexp : (∑ j : Fin i, a j) ^ m = ∑ f : Fin m → Fin i, ∏ r : Fin m, a (f r) := by
    rw [Fintype.sum_pow]
  rw [hexp]
  set Inj := (Finset.univ : Finset (Fin m → Fin i)).filter Function.Injective
  have hinj_le : ∑ f ∈ Inj, ∏ r : Fin m, a (f r) ≤ ∑ f : Fin m → Fin i, ∏ r : Fin m, a (f r) :=
    Finset.sum_le_univ_sum_of_nonneg fun f => Finset.prod_nonneg fun r _ => ha (f r)
  -- Partition `Inj` by image `S ∈ univ.powersetCard m`: each `S` has `m!` injective maps `Fin m → S`!
  have hpart : ∑ f ∈ Inj, ∏ r : Fin m, a (f r)
      = (∑ S ∈ (Finset.univ : Finset (Fin i)).powersetCard m, ∏ j ∈ S, a j) * (m.factorial : ℝ) := by
    rw [Finset.sum_mul]
    have hfib : Inj = ((Finset.univ : Finset (Fin i)).powersetCard m).biUnion
        (fun S => Inj.filter (fun f => Finset.univ.image f = S)) := by
      ext f
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
      constructor
      · intro hf
        refine ⟨Finset.univ.image f, ?_, hf, rfl⟩
        rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ, Fintype.card_fin]
      · rintro ⟨_, _, hf, _⟩; exact hf
    rw [hfib, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
      have hconst : ∀ f ∈ Inj.filter (fun f => Finset.univ.image f = S),
          ∏ r : Fin m, a (f r) = ∏ j ∈ S, a j := by
        intro f hf
        rw [Finset.mem_filter] at hf
        rw [← hf.2, Finset.prod_image (fun r₁ _ r₂ _ h => (Finset.mem_filter.mp hf.1).2 h)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      norm_cast
      -- Count injective `f : Fin m → Fin i` with `image f = S`: bijection with `Equiv.Perm (Fin m)` via `S.equivFin`!
      have heqS : Nonempty (Fin m ≃ S) := by
        have h1 : Fintype.card (Fin m) = Fintype.card S := by rw [Fintype.card_fin, Fintype.card_coe, hScard]
        exact ⟨Fintype.equivOfCardEq h1⟩
      rcases heqS with ⟨eS⟩
      conv_rhs => rw [← Fintype.card_fin m, ← Fintype.card_perm]
      refine Finset.card_bij (fun f hf =>
        Equiv.ofBijective (fun r => eS.symm ⟨f r, by
          have him := (Finset.mem_filter.mp hf).2
          rw [← him]; exact Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h => by
            have h1 := congrArg Subtype.val (eS.symm.injective h)
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 h1, rfl⟩)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ hf₁ f₂ hf₂ heq
        funext r
        have h1 := congrArg (fun σ : Equiv.Perm (Fin m) => (eS (σ r)).1) heq
        simpa using h1
      · intro σ _
        let f : Fin m → Fin i := fun r => (eS (σ r)).1
        have hfinj : Function.Injective f := fun r₁ r₂ h =>
          σ.injective (eS.injective (Subtype.ext h))
        have hfim : Finset.univ.image f = S := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
          constructor
          · rintro ⟨r, rfl⟩; exact (eS (σ r)).2
          · intro hx; exact ⟨σ.symm (eS.symm ⟨x, hx⟩), by simp⟩
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfinj⟩, hfim⟩, ?_⟩
        ext r; simp [f]
    · intro S₁ _ S₂ _ hne
      change Disjoint (Inj.filter (fun f => Finset.univ.image f = S₁))
        (Inj.filter (fun f => Finset.univ.image f = S₂))
      rw [Finset.disjoint_left]
      intro f h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  linarith

/-- Helper: fraction of `q`-subsets of `A` intersecting `H` is at most `q * |H| / |A|`. -/
private theorem card_powersetCard_inter_nonempty_le (A H : Finset ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (((A.powersetCard q).filter (fun S => (S ∩ H).Nonempty)).card : ℝ) * (A.card : ℝ)
      ≤ (q : ℝ) * (H.card : ℝ) * (A.card.choose q : ℝ) := by
  by_cases hAq : A.card < q
  · have h0 : A.powersetCard q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS; rw [Finset.mem_powersetCard] at hS
      have := Finset.card_le_card hS.1; omega
    rw [h0, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hqA : q ≤ A.card := by omega
  have h1 : ((A.powersetCard q).filter (fun S => (S ∩ H).Nonempty)).card
      ≤ ∑ c ∈ A ∩ H, ((A.powersetCard q).filter (fun S => c ∈ S)).card := by
    have hcov : (A.powersetCard q).filter (fun S => (S ∩ H).Nonempty)
        ⊆ (A ∩ H).biUnion (fun c => (A.powersetCard q).filter (fun S => c ∈ S)) := by
      intro S hS
      rw [Finset.mem_filter] at hS
      rcases hS.2 with ⟨c, hc⟩
      rw [Finset.mem_inter] at hc
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_inter.mpr ⟨(Finset.mem_powersetCard.mp hS.1).1 hc.1, hc.2⟩,
        Finset.mem_filter.mpr ⟨hS.1, hc.1⟩⟩
    exact le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hfib : ∀ c ∈ A ∩ H, ((A.powersetCard q).filter (fun S => c ∈ S)).card = (A.card - 1).choose (q - 1) := by
    intro c hc
    have hcA : c ∈ A := (Finset.mem_inter.mp hc).1
    have hbij : ((A.powersetCard q).filter (fun S => c ∈ S)).card = ((A.erase c).powersetCard (q - 1)).card := by
      refine Finset.card_bij (fun S _ => S.erase c) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase c hS.1.1, ?_⟩
        rw [Finset.card_erase_of_mem hS.2, hS.1.2]
      · intro S₁ hS₁ S₂ hS₂ heq
        have hc₁ : c ∈ S₁ := (Finset.mem_filter.mp hS₁).2
        have hc₂ : c ∈ S₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase hc₁, ← Finset.insert_erase hc₂, heq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have hcT : c ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert c T, ?_, Finset.erase_insert hcT⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hcA, hT.1.trans (Finset.erase_subset c A)⟩, ?_⟩,
          Finset.mem_insert_self c T⟩
        rw [Finset.card_insert_of_notMem hcT, hT.2]; omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hcA]
  have hcard_le : ((A.powersetCard q).filter (fun S => (S ∩ H).Nonempty)).card
      ≤ H.card * (A.card - 1).choose (q - 1) := by
    calc
      ((A.powersetCard q).filter (fun S => (S ∩ H).Nonempty)).card
        ≤ ∑ c ∈ A ∩ H, ((A.powersetCard q).filter (fun S => c ∈ S)).card := h1
      _ = (A ∩ H).card * (A.card - 1).choose (q - 1) := by
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
      _ ≤ H.card * (A.card - 1).choose (q - 1) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)
  have hch_id : (A.card - 1).choose (q - 1) * A.card = q * A.card.choose q := by
    have h := Nat.add_one_mul_choose_eq (A.card - 1) (q - 1)
    have hA1 : A.card - 1 + 1 = A.card := by omega
    have hq1 : q - 1 + 1 = q := by omega
    rw [hA1, hq1] at h
    linarith
  have hnat : ((A.powersetCard q).filter (fun S => (S ∩ H).Nonempty)).card * A.card
      ≤ q * H.card * A.card.choose q := by
    calc
      ((A.powersetCard q).filter (fun S => (S ∩ H).Nonempty)).card * A.card
        ≤ (H.card * (A.card - 1).choose (q - 1)) * A.card := Nat.mul_le_mul_right A.card hcard_le
      _ = H.card * ((A.card - 1).choose (q - 1) * A.card) := by ring
      _ = H.card * (q * A.card.choose q) := by rw [hch_id]
      _ = q * H.card * A.card.choose q := by ring
  exact_mod_cast hnat

/-- Non-dependent append of a `Finset ℕ` to a prefix `Fin r → Finset ℕ`. -/
def snocFS {r : ℕ} (J : Fin r → Finset ℕ) (S : Finset ℕ) : Fin (r + 1) → Finset ℕ :=
  fun i => if h : i.1 < r then J ⟨i.1, h⟩ else S

@[simp] theorem snocFS_castSucc {r : ℕ} (J : Fin r → Finset ℕ) (S : Finset ℕ) (j : Fin r) :
    snocFS J S j.castSucc = J j := by
  simp [snocFS, j.2]

@[simp] theorem snocFS_last {r : ℕ} (J : Fin r → Finset ℕ) (S : Finset ℕ) :
    snocFS J S (Fin.last r) = S := by
  simp [snocFS]

@[simp] theorem snocFS_of_lt {r : ℕ} (J : Fin r → Finset ℕ) (S : Finset ℕ) {i : ℕ} (hi : i < r) :
    snocFS J S ⟨i, Nat.lt_succ_of_lt hi⟩ = J ⟨i, hi⟩ := by
  simp [snocFS, hi]

private theorem ite_of_true {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn => (hn h).elim

private theorem ite_of_false {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp => (h hp).elim

private theorem snocFS_prefix_last {r : ℕ} (J : Fin r → Finset ℕ) (S : Finset ℕ) :
    (fun b : Fin (Fin.last r).1 => snocFS J S ⟨b.1, lt_trans b.2 (Fin.last r).2⟩) = J := by
  funext b; simp [snocFS]

private theorem snocFS_prefix_castSucc {r : ℕ} (J : Fin r → Finset ℕ) (S : Finset ℕ) (a : Fin r) :
    (fun b : Fin a.castSucc.1 => snocFS J S ⟨b.1, lt_trans b.2 a.castSucc.2⟩)
      = (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩) := by
  funext b; simp [snocFS, lt_trans b.2 a.2]

private theorem snocFS_prefix_lt {r : ℕ} (J : Fin r → Finset ℕ) (S : Finset ℕ)
    (a : Fin (r + 1)) (ha : a.1 < r) :
    (fun b : Fin a.1 => snocFS J S ⟨b.1, lt_trans b.2 a.2⟩)
      = (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 ha⟩) := by
  funext b; simp [snocFS, lt_trans b.2 ha]

/-- Recursive sequential random selection expectation over prefixes `J : Fin r → Finset ℕ`. -/
noncomputable def seqExp {k : ℕ} (t q : ℕ)
    (avail : ∀ r : ℕ, (Fin r → Finset ℕ) → Finset ℕ) :
    ∀ r : ℕ, ((Fin r → Finset ℕ) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | r + 1, F =>
    seqExp (k := k) t q avail r (fun J =>
      if t / 2 ≤ (avail r J).card then
        (∑ S ∈ (avail r J).powersetCard q, F (snocFS J S)) / (((avail r J).card.choose q : ℝ))
      else
        F (snocFS J ∅))

theorem seqExp_nonneg {k t q : ℕ} (avail : ∀ r : ℕ, (Fin r → Finset ℕ) → Finset ℕ) :
    ∀ r (F : (Fin r → Finset ℕ) → ℝ), (∀ J, 0 ≤ F J) → 0 ≤ seqExp (k := k) t q avail r F
  | 0, F, hF => hF Fin.elim0
  | r + 1, F, hF => by
    apply seqExp_nonneg avail r
    intro J
    split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun S _ => hF _) (Nat.cast_nonneg _)
    · exact hF _

theorem seqExp_mono {k t q : ℕ} (avail : ∀ r : ℕ, (Fin r → Finset ℕ) → Finset ℕ) :
    ∀ r (F G : (Fin r → Finset ℕ) → ℝ), (∀ J, F J ≤ G J) →
      seqExp (k := k) t q avail r F ≤ seqExp (k := k) t q avail r G
  | 0, F, G, h => h Fin.elim0
  | r + 1, F, G, h => by
    apply seqExp_mono avail r
    intro J
    split_ifs
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun S _ => h _) (Nat.cast_nonneg _)
    · exact h _

theorem seqExp_add {k t q : ℕ} (avail : ∀ r : ℕ, (Fin r → Finset ℕ) → Finset ℕ) :
    ∀ r (F G : (Fin r → Finset ℕ) → ℝ),
      seqExp (k := k) t q avail r (fun J => F J + G J)
        = seqExp (k := k) t q avail r F + seqExp (k := k) t q avail r G
  | 0, _, _ => rfl
  | r + 1, F, G => by
    dsimp only [seqExp]
    rw [← seqExp_add avail r]
    congr 1; funext J
    split_ifs
    · rw [Finset.sum_add_distrib, add_div]
    · rfl

theorem seqExp_const_mul {k t q : ℕ} (avail : ∀ r : ℕ, (Fin r → Finset ℕ) → Finset ℕ) (c : ℝ) :
    ∀ r (F : (Fin r → Finset ℕ) → ℝ),
      seqExp (k := k) t q avail r (fun J => c * F J) = c * seqExp (k := k) t q avail r F
  | 0, _ => rfl
  | r + 1, F => by
    dsimp only [seqExp]
    rw [← seqExp_const_mul avail c r]
    congr 1; funext J
    split_ifs
    · rw [← Finset.mul_sum, mul_div_assoc]
    · rfl

theorem seqExp_const_one {k t q : ℕ} (hq : q ≤ t / 2)
    (avail : ∀ r : ℕ, (Fin r → Finset ℕ) → Finset ℕ) :
    ∀ r, seqExp (k := k) t q avail r (fun _ => 1) = 1
  | 0 => rfl
  | r + 1 => by
    dsimp only [seqExp]
    have hpt : (fun J => if t / 2 ≤ (avail r J).card then
          (∑ _S ∈ (avail r J).powersetCard q, (1 : ℝ)) / (((avail r J).card.choose q : ℝ)) else 1)
        = fun _ => 1 := by
      funext J
      split_ifs with h
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
        have hpos : (0 : ℝ) < ((avail r J).card.choose q : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (le_trans hq h))
        exact div_self hpos.ne'
      · rfl
    rw [hpt]
    exact seqExp_const_one hq avail r

theorem seqExp_pos_exists {k t q : ℕ} (avail : ∀ r : ℕ, (Fin r → Finset ℕ) → Finset ℕ) :
    ∀ r (F : (Fin r → Finset ℕ) → ℝ), 0 < seqExp (k := k) t q avail r F → ∃ J, 0 < F J
  | 0, F, h => ⟨Fin.elim0, h⟩
  | r + 1, F, h => by
    obtain ⟨J, hJ⟩ := seqExp_pos_exists avail r _ h
    split_ifs at hJ with hav
    · have hsum_pos : 0 < ∑ S ∈ (avail r J).powersetCard q, F (snocFS J S) := by
        by_contra hle; push Not at hle
        have := div_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg ((avail r J).card.choose q))
        linarith
      by_contra hall; push Not at hall
      have hle0 : ∑ S ∈ (avail r J).powersetCard q, F (snocFS J S) ≤ 0 :=
        Finset.sum_nonpos fun S _ => hall (snocFS J S)
      linarith
    · exact ⟨snocFS J ∅, hJ⟩

/-- **Alon–Krivelevich Sequential Random Color Selection (`Regime 2`):**
Given `crossColors i j ⊆ range t × range t` (`j < i`) with `|crossColors i j| ≤ L` and
`∑_{j < i} |crossColors i j| ≤ E_max`, if `2 ≤ t`, `1 ≤ q ≤ t / 2`, `1 ≤ L`, and with
`m = t / (2 * L) + 1`, `k * ((3 * q * E_max / t)^m / m!) < 1`, then there exists
`J : Fin k → Finset ℕ` with `|J i| = q`, `J i ⊆ range t`, and NO cross-conflicts
`(c₁, c₂) ∈ crossColors i j` with `c₁ ∈ J i, c₂ ∈ J j` (`j < i`). -/
theorem ak_sequential_select {k t q L E_max : ℕ}
    (ht2 : 2 ≤ t) (hq1 : 1 ≤ q) (hqt : q ≤ t / 2)
    (crossColors : Fin k → Fin k → Finset (ℕ × ℕ))
    (hcross_L : ∀ i j : Fin k, j < i → (crossColors i j).card ≤ L)
    (hcross_sum : ∀ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), (crossColors i j).card ≤ E_max)
    (hprob_lt : let m := t / (2 * L) + 1
      (k : ℝ) * (((3 * (q : ℝ) * (E_max : ℝ)) / (t : ℝ)) ^ m / (m.factorial : ℝ)) < 1) :
    ∃ J : Fin k → Finset ℕ,
      (∀ i : Fin k, (J i).card = q ∧ J i ⊆ Finset.range t) ∧
      ∀ i j : Fin k, j < i → ∀ c₁ ∈ J i, ∀ c₂ ∈ J j, (c₁, c₂) ∉ crossColors i j := by
  let avail : ∀ r : ℕ, (Fin r → Finset ℕ) → Finset ℕ := fun r J =>
    if hr : r < k then
      (Finset.range t).filter (fun c => ∀ j : Fin r, ∀ c₂ ∈ J j,
        (c, c₂) ∉ crossColors ⟨r, hr⟩ ⟨j.1, lt_trans j.2 hr⟩)
    else Finset.range t
  -- Predicate that `J : Fin r → Finset ℕ` succeeded at EVERY step `< r` (with `|avail| ≥ t / 2`, `|J j| = q`, `J j ⊆ avail`)
  let okPrefix : ∀ r : ℕ, (Fin r → Finset ℕ) → Prop := fun r J =>
    ∀ a : Fin r,
      let J_a : Fin a.1 → Finset ℕ := fun b => J ⟨b.1, lt_trans b.2 a.2⟩
      t / 2 ≤ (avail a.1 J_a).card ∧ J a ∈ (avail a.1 J_a).powersetCard q
  -- Key property: `seqExp r` is supported ONLY on `J` where whenever `okPrefix r` fails, some step `a < r`
  -- had `|avail a J_a| < t / 2`!
  -- Define `stepOk r J := t / 2 ≤ (avail r J).card` and `allAvail r J := ∀ a : Fin r, t / 2 ≤ (avail a.1 (prefix J a)).card`.
  -- Notice: under `seqExp`, at every step where `t / 2 ≤ |avail|`, `S` is ALWAYS chosen from `(avail).powersetCard q`!
  have hsupport : ∀ r : ℕ,
      seqExp (k := k) t q avail r (fun J =>
        if (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
            ∧ ¬ okPrefix r J then 1 else 0) = 0 := by
    intro r
    induction r with
    | zero =>
      dsimp only [seqExp, okPrefix]
      simp
    | succ r ihr =>
      dsimp only [seqExp]
      have hle : seqExp (k := k) t q avail r (fun J =>
          if t / 2 ≤ (avail r J).card then
            (∑ S ∈ (avail r J).powersetCard q,
              if (∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J S ⟨b.1, lt_trans b.2 a.2⟩)).card)
                  ∧ ¬ okPrefix (r + 1) (snocFS J S) then (1 : ℝ) else 0) / (((avail r J).card.choose q : ℝ))
          else
            if (∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J ∅ ⟨b.1, lt_trans b.2 a.2⟩)).card)
                ∧ ¬ okPrefix (r + 1) (snocFS J ∅) then 1 else 0)
        ≤ seqExp (k := k) t q avail r (fun J =>
            if (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
                ∧ ¬ okPrefix r J then 1 else 0) := by
        refine seqExp_mono avail r _ _ fun J => ?_
        by_cases hr : t / 2 ≤ (avail r J).card
        · simp only [hr, ↓reduceIte]
          by_cases hbad : (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card) ∧ ¬ okPrefix r J
          · rw [ite_of_true hbad]
            have hpos : (0 : ℝ) < ((avail r J).card.choose q : ℝ) :=
              Nat.cast_pos.mpr (Nat.choose_pos (le_trans hqt hr))
            rw [div_le_one hpos]
            calc
              _ ≤ ∑ _S ∈ (avail r J).powersetCard q, (1 : ℝ) :=
                Finset.sum_le_sum fun S _ => by split_ifs <;> norm_num
              _ = ((avail r J).card.choose q : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
          · rw [ite_of_false hbad]
            have hzero : ∑ S ∈ (avail r J).powersetCard q,
                (if (∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J S ⟨b.1, lt_trans b.2 a.2⟩)).card)
                    ∧ ¬ okPrefix (r + 1) (snocFS J S) then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun S hS => ?_
              have hnot : ¬ ((∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J S ⟨b.1, lt_trans b.2 a.2⟩)).card)
                  ∧ ¬ okPrefix (r + 1) (snocFS J S)) := by
                rintro ⟨hall, hnok⟩
                have hall_r : ∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card := by
                  intro a
                  have := hall a.castSucc
                  rwa [snocFS_prefix_castSucc] at this
                have hok_r : okPrefix r J := by
                  by_contra hnr; exact hbad ⟨hall_r, hnr⟩
                apply hnok
                intro a
                by_cases ha : a.1 < r
                · have h1 := hok_r ⟨a.1, ha⟩
                  rw [snocFS_prefix_lt J S a ha]
                  have ha_eq : snocFS J S a = J ⟨a.1, ha⟩ := by simp [snocFS, ha]
                  rw [ha_eq]; exact h1
                · have har : a = Fin.last r := Fin.ext (by have := a.2; simp [Fin.last]; omega)
                  subst har
                  rw [snocFS_prefix_last, snocFS_last]
                  exact ⟨hr, hS⟩
              rw [ite_of_false hnot]
            rw [hzero, zero_div]
        · simp only [hr, ↓reduceIte]
          have hnot : ¬ ((∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J ∅ ⟨b.1, lt_trans b.2 a.2⟩)).card)
              ∧ ¬ okPrefix (r + 1) (snocFS J ∅)) := by
            rintro ⟨hall, _⟩
            have hlast := hall (Fin.last r)
            rw [snocFS_prefix_last] at hlast
            exact hr hlast
          rw [ite_of_false hnot]
          split_ifs <;> norm_num
      have hge0 : 0 ≤ seqExp (k := k) t q avail (r + 1) (fun J =>
          if (∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
              ∧ ¬ okPrefix (r + 1) J then 1 else 0) :=
        seqExp_nonneg avail (r + 1) _ fun _ => by split_ifs <;> norm_num
      dsimp only [seqExp] at hge0
      linarith
  -- Step-by-step subset hitting bound: for any `i < k`, any `S ⊆ range i`, and any `H : Fin i → Finset ℕ`:
  have hhit_prod : ∀ (r : ℕ) (S : Finset (Fin r)) (H : Fin r → Finset ℕ),
      seqExp (k := k) t q avail r (fun J =>
        if (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
            ∧ ∀ j ∈ S, (J j ∩ H j).Nonempty then 1 else 0)
        ≤ ∏ j ∈ S, (3 * (q : ℝ) * ((H j).card : ℝ) / (t : ℝ)) := by
    intro r
    induction r with
    | zero =>
      intro S H
      have hS0 : S = ∅ := by ext x; exact Fin.elim0 x
      subst hS0; simp [seqExp]
    | succ r ihr =>
      intro S H
      set S' : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => j.castSucc ∈ S)
      set H' : Fin r → Finset ℕ := fun j => H j.castSucc
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have h3t : (t : ℝ) ≤ 3 * ((t / 2 : ℕ) : ℝ) := by exact_mod_cast (show t ≤ 3 * (t / 2) by omega)
      by_cases hlast : Fin.last r ∈ S
      · -- Factor out the `Fin.last r` hitting probability `≤ 3 * q * |H (Fin.last r)| / t`!
        have hstep_le : seqExp (k := k) t q avail (r + 1) (fun J =>
            if (∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
                ∧ ∀ j ∈ S, (J j ∩ H j).Nonempty then 1 else 0)
          ≤ (3 * (q : ℝ) * ((H (Fin.last r)).card : ℝ) / (t : ℝ))
              * seqExp (k := k) t q avail r (fun J =>
                if (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
                    ∧ ∀ j ∈ S', (J j ∩ H' j).Nonempty then 1 else 0) := by
          rw [← seqExp_const_mul avail]
          dsimp only [seqExp]
          refine seqExp_mono avail r _ _ fun J => ?_
          by_cases hr : t / 2 ≤ (avail r J).card
          · simp only [hr, ↓reduceIte]
            by_cases hpre : (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
                ∧ ∀ j ∈ S', (J j ∩ H' j).Nonempty
            · rw [ite_of_true hpre, mul_one]
              have hch_pos : (0 : ℝ) < ((avail r J).card.choose q : ℝ) :=
                Nat.cast_pos.mpr (Nat.choose_pos (le_trans hqt hr))
              have hA_ge : (t : ℝ) ≤ 3 * ((avail r J).card : ℝ) :=
                le_trans h3t (mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by norm_num))
              have hA_pos : (0 : ℝ) < ((avail r J).card : ℝ) := by linarith
              have hnum_le : ∑ S₀ ∈ (avail r J).powersetCard q,
                  (if (∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J S₀ ⟨b.1, lt_trans b.2 a.2⟩)).card)
                      ∧ ∀ j ∈ S, (snocFS J S₀ j ∩ H j).Nonempty then (1 : ℝ) else 0)
                ≤ (((avail r J).powersetCard q).filter (fun S₀ => (S₀ ∩ H (Fin.last r)).Nonempty)).card := by
                rw [← Finset.sum_boole]
                refine Finset.sum_le_sum fun S₀ _ => ?_
                by_cases h1 : (S₀ ∩ H (Fin.last r)).Nonempty
                · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
                · have hnot : ¬ ((∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J S₀ ⟨b.1, lt_trans b.2 a.2⟩)).card)
                      ∧ ∀ j ∈ S, (snocFS J S₀ j ∩ H j).Nonempty) := by
                    rintro ⟨_, hallS⟩
                    have := hallS (Fin.last r) hlast
                    rw [snocFS_last] at this
                    exact h1 this
                  rw [ite_of_false h1, ite_of_false hnot]
              have hcard_bnd := card_powersetCard_inter_nonempty_le (avail r J) (H (Fin.last r)) hq1
              rw [div_le_iff₀ hch_pos]
              have hdiv_le : ((((avail r J).powersetCard q).filter (fun S₀ => (S₀ ∩ H (Fin.last r)).Nonempty)).card : ℝ)
                  ≤ (3 * (q : ℝ) * ((H (Fin.last r)).card : ℝ) / (t : ℝ)) * ((avail r J).card.choose q : ℝ) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ ht_pos]
                have hnn : 0 ≤ ((((avail r J).powersetCard q).filter (fun S₀ => (S₀ ∩ H (Fin.last r)).Nonempty)).card : ℝ) :=
                  Nat.cast_nonneg _
                calc
                  ((((avail r J).powersetCard q).filter (fun S₀ => (S₀ ∩ H (Fin.last r)).Nonempty)).card : ℝ) * (t : ℝ)
                    ≤ ((((avail r J).powersetCard q).filter (fun S₀ => (S₀ ∩ H (Fin.last r)).Nonempty)).card : ℝ) * (3 * ((avail r J).card : ℝ)) :=
                      mul_le_mul_of_nonneg_left hA_ge hnn
                  _ = 3 * (((((avail r J).powersetCard q).filter (fun S₀ => (S₀ ∩ H (Fin.last r)).Nonempty)).card : ℝ) * ((avail r J).card : ℝ)) := by ring
                  _ ≤ 3 * ((q : ℝ) * ((H (Fin.last r)).card : ℝ) * ((avail r J).card.choose q : ℝ)) :=
                      mul_le_mul_of_nonneg_left hcard_bnd (by norm_num)
                  _ = 3 * (q : ℝ) * ((H (Fin.last r)).card : ℝ) * ((avail r J).card.choose q : ℝ) := by ring
              linarith
            · rw [ite_of_false hpre, mul_zero]
              have hz : ∑ S₀ ∈ (avail r J).powersetCard q,
                  (if (∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J S₀ ⟨b.1, lt_trans b.2 a.2⟩)).card)
                      ∧ ∀ j ∈ S, (snocFS J S₀ j ∩ H j).Nonempty then (1 : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun S₀ _ => ?_
                have hnot : ¬ ((∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J S₀ ⟨b.1, lt_trans b.2 a.2⟩)).card)
                    ∧ ∀ j ∈ S, (snocFS J S₀ j ∩ H j).Nonempty) := by
                  rintro ⟨hall, hhit⟩
                  apply hpre; constructor
                  · intro a; have := hall a.castSucc; rwa [snocFS_prefix_castSucc] at this
                  · intro j hj
                    have hjS : j.castSucc ∈ S := (Finset.mem_filter.mp hj).2
                    have := hhit j.castSucc hjS
                    simpa [snocFS_castSucc, H'] using this
                rw [ite_of_false hnot]
              rw [hz, zero_div]
          · simp only [hr, ↓reduceIte]
            have hnot : ¬ ((∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J ∅ ⟨b.1, lt_trans b.2 a.2⟩)).card)
                ∧ ∀ j ∈ S, (snocFS J ∅ j ∩ H j).Nonempty) := by
              rintro ⟨hall, _⟩
              have hlast' := hall (Fin.last r)
              rw [snocFS_prefix_last] at hlast'; exact hr hlast'
            rw [ite_of_false hnot]
            split_ifs <;> positivity
        have hprod_eq : ∏ j ∈ S, (3 * (q : ℝ) * ((H j).card : ℝ) / (t : ℝ))
            = (3 * (q : ℝ) * ((H (Fin.last r)).card : ℝ) / (t : ℝ))
              * ∏ j ∈ S', (3 * (q : ℝ) * ((H' j).card : ℝ) / (t : ℝ)) := by
          rw [← Finset.mul_prod_erase S _ hlast]
          congr 1
          refine Finset.prod_bij (fun j hj => ⟨j.1, by
            have hne : j ≠ Fin.last r := (Finset.mem_erase.mp hj).1
            have := j.2; have : j.1 ≠ r := fun h => hne (Fin.ext h); omega⟩) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_erase] at hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert hj.2 using 1
            ext; rfl
          · intro j₁ _ j₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq)
          · intro j hj
            refine ⟨j.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, (Finset.mem_filter.mp hj).2⟩, by ext; rfl⟩
          · intro j hj; dsimp only [H']; congr 3
        rw [hprod_eq]
        exact le_trans hstep_le (mul_le_mul_of_nonneg_left (ihr S' H') (by positivity))
      · -- `Fin.last r ∉ S`: drop the last step cleanly (average over `S₀` is `≤ 1`)!
        have hstep_le : seqExp (k := k) t q avail (r + 1) (fun J =>
            if (∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
                ∧ ∀ j ∈ S, (J j ∩ H j).Nonempty then 1 else 0)
          ≤ seqExp (k := k) t q avail r (fun J =>
              if (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
                  ∧ ∀ j ∈ S', (J j ∩ H' j).Nonempty then 1 else 0) := by
          dsimp only [seqExp]
          refine seqExp_mono avail r _ _ fun J => ?_
          by_cases hr : t / 2 ≤ (avail r J).card
          · simp only [hr, ↓reduceIte]
            by_cases hpre : (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
                ∧ ∀ j ∈ S', (J j ∩ H' j).Nonempty
            · rw [ite_of_true hpre]
              have hch_pos : (0 : ℝ) < ((avail r J).card.choose q : ℝ) :=
                Nat.cast_pos.mpr (Nat.choose_pos (le_trans hqt hr))
              rw [div_le_one hch_pos]
              calc
                _ ≤ ∑ _S₀ ∈ (avail r J).powersetCard q, (1 : ℝ) :=
                  Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
                _ = ((avail r J).card.choose q : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
            · rw [ite_of_false hpre]
              have hz : ∑ S₀ ∈ (avail r J).powersetCard q,
                  (if (∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J S₀ ⟨b.1, lt_trans b.2 a.2⟩)).card)
                      ∧ ∀ j ∈ S, (snocFS J S₀ j ∩ H j).Nonempty then (1 : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun S₀ _ => ?_
                have hnot : ¬ ((∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J S₀ ⟨b.1, lt_trans b.2 a.2⟩)).card)
                    ∧ ∀ j ∈ S, (snocFS J S₀ j ∩ H j).Nonempty) := by
                  rintro ⟨hall, hhit⟩
                  apply hpre; constructor
                  · intro a; have := hall a.castSucc; rwa [snocFS_prefix_castSucc] at this
                  · intro j hj
                    have hjS : j.castSucc ∈ S := (Finset.mem_filter.mp hj).2
                    simpa [snocFS_castSucc, H'] using hhit j.castSucc hjS
                rw [ite_of_false hnot]
              rw [hz, zero_div]
          · simp only [hr, ↓reduceIte]
            have hnot : ¬ ((∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J ∅ ⟨b.1, lt_trans b.2 a.2⟩)).card)
                ∧ ∀ j ∈ S, (snocFS J ∅ j ∩ H j).Nonempty) := by
              rintro ⟨hall, _⟩
              have hlast' := hall (Fin.last r)
              rw [snocFS_prefix_last] at hlast'; exact hr hlast'
            rw [ite_of_false hnot]; split_ifs <;> norm_num
        have hprod_eq : ∏ j ∈ S, (3 * (q : ℝ) * ((H j).card : ℝ) / (t : ℝ))
            = ∏ j ∈ S', (3 * (q : ℝ) * ((H' j).card : ℝ) / (t : ℝ)) := by
          refine Finset.prod_bij (fun j hj => ⟨j.1, by
            have hne : j ≠ Fin.last r := fun h => hlast (h ▸ hj)
            have := j.2; have : j.1 ≠ r := fun h => hne (Fin.ext h); omega⟩) ?_ ?_ ?_ ?_
          · intro j hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert hj using 1
            ext; rfl
          · intro j₁ _ j₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq)
          · intro j hj
            exact ⟨j.castSucc, (Finset.mem_filter.mp hj).2, by ext; rfl⟩
          · intro j _; dsimp only [H']; congr 3
        rw [hprod_eq]
        exact le_trans hstep_le (ihr S' H')
  -- Bound the probability that step `i` is the FIRST failure (`allAvail i J ∧ (avail i J).card < t / 2`)
  set m : ℕ := t / (2 * L) + 1
  have hfirst_fail : ∀ i : Fin k,
      seqExp (k := k) t q avail i.1 (fun J =>
        if (∀ a : Fin i.1, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
            ∧ (avail i.1 J).card < t / 2 then 1 else 0)
        ≤ ((3 * (q : ℝ) * (E_max : ℝ)) / (t : ℝ)) ^ m / (m.factorial : ℝ) := by
    intro i
    let H : Fin i.1 → Finset ℕ := fun j => (crossColors i ⟨j.1, lt_trans j.2 i.2⟩).image Prod.snd
    -- If `(avail i.1 J).card < t / 2`, then at least `m` indices `j : Fin i.1` have `(J j ∩ H j).Nonempty`!
    have hmany : ∀ J : Fin i.1 → Finset ℕ, (avail i.1 J).card < t / 2 →
        ∃ S ∈ (Finset.univ : Finset (Fin i.1)).powersetCard m, ∀ j ∈ S, (J j ∩ H j).Nonempty := by
      intro J hlt
      set hitIdx := (Finset.univ : Finset (Fin i.1)).filter (fun j => (J j ∩ H j).Nonempty)
      have hblocked : Finset.range t \ avail i.1 J
          ⊆ hitIdx.biUnion (fun j => (crossColors i ⟨j.1, lt_trans j.2 i.2⟩).image Prod.fst) := by
        intro c hc
        rw [Finset.mem_sdiff] at hc
        dsimp only [avail] at hc
        simp only [i.2, ↓reduceDIte, Finset.mem_filter, hc.1, true_and] at hc
        push Not at hc
        rcases hc with ⟨j, c₂, hc₂, hmem⟩
        refine Finset.mem_biUnion.mpr ⟨j, ?_, Finset.mem_image.mpr ⟨(c, c₂), hmem, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, c₂,
          Finset.mem_inter.mpr ⟨hc₂, Finset.mem_image.mpr ⟨(c, c₂), hmem, rfl⟩⟩⟩
      have hcard_blk : t - (avail i.1 J).card ≤ hitIdx.card * L := by
        have hsub_av : avail i.1 J ⊆ Finset.range t := by
          dsimp only [avail]; simp only [i.2, ↓reduceDIte]; exact Finset.filter_subset _ _
        have hsd := Finset.card_sdiff_of_subset hsub_av
        rw [Finset.card_range] at hsd
        rw [← hsd]
        calc
          (Finset.range t \ avail i.1 J).card
            ≤ (hitIdx.biUnion (fun j => (crossColors i ⟨j.1, lt_trans j.2 i.2⟩).image Prod.fst)).card :=
              Finset.card_le_card hblocked
          _ ≤ ∑ j ∈ hitIdx, ((crossColors i ⟨j.1, lt_trans j.2 i.2⟩).image Prod.fst).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ hitIdx, L := Finset.sum_le_sum fun j _ =>
              le_trans Finset.card_image_le (hcross_L i ⟨j.1, lt_trans j.2 i.2⟩ j.2)
          _ = hitIdx.card * L := by rw [Finset.sum_const, smul_eq_mul]
      have hm_le : m ≤ hitIdx.card := by
        by_contra hltm; push Not at hltm
        have h1 : hitIdx.card ≤ t / (2 * L) := by dsimp only [m] at hltm; omega
        have h2 : hitIdx.card * L ≤ t / 2 := by
          have hmul : 2 * (hitIdx.card * L) ≤ (2 * L) * (t / (2 * L)) := by nlinarith
          have hdiv : (2 * L) * (t / (2 * L)) ≤ t := Nat.mul_div_le t (2 * L)
          omega
        omega
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hm_le
      exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩,
        fun j hj => (Finset.mem_filter.mp (hSsub hj)).2⟩
    have hsum_ind : seqExp (k := k) t q avail i.1 (fun J =>
        if (∀ a : Fin i.1, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
            ∧ (avail i.1 J).card < t / 2 then 1 else 0)
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin i.1)).powersetCard m,
          seqExp (k := k) t q avail i.1 (fun J =>
            if (∀ a : Fin i.1, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
                ∧ ∀ j ∈ S, (J j ∩ H j).Nonempty then 1 else 0) := by
      have hlin : ∀ (F : Finset (Fin i.1) → (Fin i.1 → Finset ℕ) → ℝ) (T : Finset (Finset (Fin i.1))),
          seqExp (k := k) t q avail i.1 (fun J => ∑ S ∈ T, F S J)
            = ∑ S ∈ T, seqExp (k := k) t q avail i.1 (F S) := by
        intro F T
        induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have h0 := seqExp_const_mul (k := k) (t := t) (q := q) avail 0 i.1 (fun _ => 1)
          simpa using h0
        | @insert S T hST ihT =>
          simp_rw [Finset.sum_insert hST]
          rw [seqExp_add, ihT]
      rw [← hlin]
      refine seqExp_mono avail i.1 _ _ fun J => ?_
      by_cases hcond : (∀ a : Fin i.1, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
          ∧ (avail i.1 J).card < t / 2
      · rw [ite_of_true hcond]
        obtain ⟨S₀, hS₀, hhit₀⟩ := hmany J hcond.2
        have hsingle : (1 : ℝ) ≤ (if (∀ a : Fin i.1, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
            ∧ ∀ j ∈ S₀, (J j ∩ H j).Nonempty then 1 else 0) := by
          rw [ite_of_true ⟨hcond.1, hhit₀⟩]
        exact le_trans hsingle (Finset.single_le_sum (f := fun S =>
          if (∀ a : Fin i.1, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
              ∧ ∀ j ∈ S, (J j ∩ H j).Nonempty then (1 : ℝ) else 0)
          (fun S _ => by split_ifs <;> norm_num) hS₀)
      · rw [ite_of_false hcond]
        exact Finset.sum_nonneg fun S _ => by split_ifs <;> norm_num
    have hH_sum : ∑ j : Fin i.1, (H j).card ≤ E_max := by
      have h1 : ∑ j : Fin i.1, (H j).card
          ≤ ∑ j : Fin i.1, (crossColors i ⟨j.1, lt_trans j.2 i.2⟩).card :=
        Finset.sum_le_sum fun j _ => Finset.card_image_le
      have h2 : ∑ j : Fin i.1, (crossColors i ⟨j.1, lt_trans j.2 i.2⟩).card
          = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), (crossColors i j).card := by
        refine Finset.sum_bij (fun j _ => ⟨j.1, lt_trans j.2 i.2⟩) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
        · intro j₁ _ j₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)
        · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro _ _; rfl
      exact le_trans h1 (h2 ▸ hcross_sum i)
    calc
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin i.1)).powersetCard m,
            ∏ j ∈ S, (3 * (q : ℝ) * ((H j).card : ℝ) / (t : ℝ)) :=
          le_trans hsum_ind (Finset.sum_le_sum fun S _ => hhit_prod i.1 S H)
      _ ≤ (∑ j : Fin i.1, (3 * (q : ℝ) * ((H j).card : ℝ) / (t : ℝ))) ^ m / (m.factorial : ℝ) :=
          sum_powersetCard_prod_le _ (fun _ => by positivity)
      _ ≤ ((3 * (q : ℝ) * (E_max : ℝ)) / (t : ℝ)) ^ m / (m.factorial : ℝ) := by
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ?_ m)
            (Nat.cast_nonneg _)
          have hfac : ∑ j : Fin i.1, (3 * (q : ℝ) * ((H j).card : ℝ) / (t : ℝ))
              = (3 * (q : ℝ) / (t : ℝ)) * (∑ j : Fin i.1, ((H j).card : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hfac, show (3 * (q : ℝ) * (E_max : ℝ)) / (t : ℝ) = (3 * (q : ℝ) / (t : ℝ)) * (E_max : ℝ) by ring]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast hH_sum
  -- Prove by induction on `r ≤ k` that `seqExp r (fun J => if ¬ allAvail r J then 1 else 0) ≤ r * bound`!
  set B : ℝ := ((3 * (q : ℝ) * (E_max : ℝ)) / (t : ℝ)) ^ m / (m.factorial : ℝ)
  have hfail_le : ∀ r : ℕ, r ≤ k →
      seqExp (k := k) t q avail r (fun J =>
        if ¬ (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
        then 1 else 0) ≤ (r : ℝ) * B := by
    intro r
    induction r with
    | zero =>
      intro _; simp [seqExp]
    | succ r ihr =>
      intro hrk
      have hprev := ihr (by omega)
      have hff := hfirst_fail ⟨r, hrk⟩
      have hstep : seqExp (k := k) t q avail (r + 1) (fun J =>
          if ¬ (∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
          then 1 else 0)
        ≤ seqExp (k := k) t q avail r (fun J =>
            (if ¬ (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
              then (1 : ℝ) else 0)
            + (if (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
                  ∧ (avail r J).card < t / 2 then 1 else 0)) := by
        dsimp only [seqExp]
        refine seqExp_mono avail r _ _ fun J => ?_
        by_cases hpre : ∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card
        · by_cases hr : t / 2 ≤ (avail r J).card
          · rw [ite_of_true hr, ite_of_false (not_not.mpr hpre), ite_of_false (fun h => not_lt.mpr hr h.2), add_zero]
            have hz : ∑ S₀ ∈ (avail r J).powersetCard q,
                (if ¬ (∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J S₀ ⟨b.1, lt_trans b.2 a.2⟩)).card)
                then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun S₀ _ => ?_
              have hall : ∀ a : Fin (r + 1), t / 2 ≤ (avail a.1 (fun b : Fin a.1 => snocFS J S₀ ⟨b.1, lt_trans b.2 a.2⟩)).card := by
                intro a
                by_cases ha : a.1 < r
                · rw [snocFS_prefix_lt J S₀ a ha]; exact hpre ⟨a.1, ha⟩
                · have har : a = Fin.last r := Fin.ext (by have := a.2; simp [Fin.last]; omega)
                  subst har
                  rw [snocFS_prefix_last]; exact hr
              rw [ite_of_false (not_not.mpr hall)]
            rw [hz, zero_div]
          · rw [ite_of_false hr]
            have hR1 : (if ¬ (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card) then (1 : ℝ) else 0) = 0 :=
              ite_of_false (not_not.mpr hpre)
            have hR2 : (if (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card) ∧ (avail r J).card < t / 2 then (1 : ℝ) else 0) = 1 :=
              ite_of_true ⟨hpre, lt_of_not_ge hr⟩
            rw [hR1, hR2, zero_add]
            split_ifs <;> norm_num
        · have hR1 : (if ¬ (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card) then (1 : ℝ) else 0) = 1 :=
            ite_of_true hpre
          have hR2 : (if (∀ a : Fin r, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card) ∧ (avail r J).card < t / 2 then (1 : ℝ) else 0) = 0 :=
            ite_of_false (fun h => hpre h.1)
          rw [hR1, hR2, add_zero]
          by_cases hr : t / 2 ≤ (avail r J).card
          · rw [ite_of_true hr]
            have hch_pos : (0 : ℝ) < ((avail r J).card.choose q : ℝ) :=
              Nat.cast_pos.mpr (Nat.choose_pos (le_trans hqt hr))
            rw [div_le_one hch_pos]
            calc
              _ ≤ ∑ _S₀ ∈ (avail r J).powersetCard q, (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
              _ = ((avail r J).card.choose q : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
          · rw [ite_of_false hr]
            split_ifs <;> norm_num
      rw [seqExp_add] at hstep
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  -- Therefore `seqExp k (fun J => if okPrefix k J then 1 else 0) > 0`!
  have hok_pos : 0 < seqExp (k := k) t q avail k (fun J => if okPrefix k J then 1 else 0) := by
    have h1 := seqExp_const_one (k := k) hqt avail k
    have hsplit : seqExp (k := k) t q avail k (fun _ => 1)
        ≤ seqExp (k := k) t q avail k (fun J =>
            (if okPrefix k J then (1 : ℝ) else 0)
            + ((if ¬ (∀ a : Fin k, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
                  then 1 else 0)
               + (if (∀ a : Fin k, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card)
                     ∧ ¬ okPrefix k J then 1 else 0))) := by
      refine seqExp_mono avail k _ _ fun J => ?_
      by_cases h1 : okPrefix k J <;>
      by_cases h2 : ∀ a : Fin k, t / 2 ≤ (avail a.1 (fun b : Fin a.1 => J ⟨b.1, lt_trans b.2 a.2⟩)).card <;>
      simp [h1, h2]
    rw [seqExp_add, seqExp_add, hsupport k, add_zero] at hsplit
    have hfk := hfail_le k le_rfl
    linarith
  obtain ⟨J, hJpos⟩ := seqExp_pos_exists avail k _ hok_pos
  have hJok : okPrefix k J := by
    by_contra hnot; simp [hnot] at hJpos
  refine ⟨J, ?_, ?_⟩
  · intro i
    have hi := (hJok i).2
    rw [Finset.mem_powersetCard] at hi
    refine ⟨hi.2, hi.1.trans ?_⟩
    dsimp only [avail]; simp only [i.2, ↓reduceDIte]; exact Finset.filter_subset _ _
  · intro i j hij c₁ hc₁ c₂ hc₂
    have hi := (Finset.mem_powersetCard.mp (hJok i).2).1 hc₁
    dsimp only [avail] at hi
    simp only [i.2, ↓reduceDIte, Finset.mem_filter] at hi
    exact hi.2 ⟨j.1, hij⟩ c₂ hc₂

/-- **Regime 2 Deterministic Coloring Lemma:**
Combines `ak_peel_U`, `ak_degeneracy_order`, `ak_sequential_select`, internal-edge color deletion,
and `ak_colorable_succ_of_free_lists` to deduce `G.Colorable (t + 1)`! -/
theorem ak_regime2_deterministic {n t D_max Δ L : ℕ}
    (ht2 : 2 ≤ t) (hL1 : 1 ≤ L) (hqt : L + 40 ≤ t / 2)
    (G : SimpleGraph (Fin n)) (U₀ : Finset (Fin n))
    (hcol₀ : isColorableOn G (Finset.univ \ U₀) t)
    (hsmall : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ 2 * U₀.card → inducedEdgeCount G S < 20 * S.card)
    (hmaxdeg : ∀ v : Fin n, (Finset.univ.filter (G.Adj v)).card ≤ D_max)
    (hmed : ∀ S' : Finset (Fin n), S'.card ≤ 2 * U₀.card * D_max → inducedEdgeCount G S' ≤ Δ * S'.card)
    (hP3 : ∀ u v : Fin n, (P3 G u v).card ≤ L)
    (hprob_lt : let q := L + 40; let E_max := 3200 * D_max * Δ; let m := t / (2 * L) + 1
      ((2 * U₀.card : ℕ) : ℝ) * (((3 * (q : ℝ) * (E_max : ℝ)) / (t : ℝ)) ^ m / (m.factorial : ℝ)) < 1) :
    G.Colorable (t + 1) := by
  obtain ⟨U, _, hU_card, hcolU, hdegU, hdeg_out⟩ := ak_peel_U G U₀ hcol₀ hsmall
  rcases hcolU with ⟨f, hf_lt, hf_prop⟩
  set k := U.card
  obtain ⟨ord, hord⟩ := ak_degeneracy_order G U D_max Δ hdeg_out
    (fun u _ => hmaxdeg u)
    (fun S' hS' => hmed S' (le_trans hS' (Nat.mul_le_mul_right D_max hU_card)))
  let crossColors : Fin k → Fin k → Finset (ℕ × ℕ) := fun i j =>
    (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
      (fun w => G.Adj (ord i).1 w.1 ∧ G.Adj (ord j).1 w.2 ∧ G.Adj w.1 w.2)).image
      (fun w => (f w.1, f w.2))
  have hcross_L : ∀ i j : Fin k, j < i → (crossColors i j).card ≤ L := by
    intro i j _
    refine le_trans Finset.card_image_le (le_trans (Finset.card_le_card ?_) (hP3 (ord i).1 (ord j).1))
    intro w hw
    rw [Finset.mem_filter, Finset.mem_product] at hw
    have hw1 : w.1 ∉ U := (Finset.mem_sdiff.mp hw.1.1).2
    have hw2 : w.2 ∉ U := (Finset.mem_sdiff.mp hw.1.2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun h => hw1 (h ▸ (ord j).2),
      fun h => hw2 (h ▸ (ord i).2), hw.2.1, hw.2.2.2, hw.2.2.1.symm⟩
  have hcross_sum : ∀ i : Fin k,
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), (crossColors i j).card ≤ 3200 * D_max * Δ :=
    fun i => le_trans (Finset.sum_le_sum fun j _ => Finset.card_image_le) (hord i)
  have hprob_k : let m := t / (2 * L) + 1
      (k : ℝ) * (((3 * ((L + 40 : ℕ) : ℝ) * ((3200 * D_max * Δ : ℕ) : ℝ)) / (t : ℝ)) ^ m / (m.factorial : ℝ)) < 1 := by
    have hkR : (k : ℝ) ≤ ((2 * U₀.card : ℕ) : ℝ) := by exact_mod_cast hU_card
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hkR (by positivity)) hprob_lt
  obtain ⟨J, hJ_spec, hJ_free⟩ := ak_sequential_select ht2 (by omega : 1 ≤ L + 40) hqt
    crossColors hcross_L hcross_sum hprob_k
  -- Delete internal-edge colors from each `J i` (at most `|P3 u u| ≤ L` colors deleted, leaving `≥ 40`!)
  let intColors : Fin k → Finset ℕ := fun i =>
    (((Finset.univ \ U) ×ˢ (Finset.univ \ U)).filter
      (fun w => G.Adj (ord i).1 w.1 ∧ G.Adj (ord i).1 w.2 ∧ G.Adj w.1 w.2)).image (fun w => f w.1)
  have hint_le : ∀ i : Fin k, (intColors i).card ≤ L := by
    intro i
    refine le_trans Finset.card_image_le (le_trans (Finset.card_le_card ?_) (hP3 (ord i).1 (ord i).1))
    intro w hw
    rw [Finset.mem_filter, Finset.mem_product] at hw
    have hw1 : w.1 ∉ U := (Finset.mem_sdiff.mp hw.1.1).2
    have hw2 : w.2 ∉ U := (Finset.mem_sdiff.mp hw.1.2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun h => hw1 (h ▸ (ord i).2),
      fun h => hw2 (h ▸ (ord i).2), hw.2.1, hw.2.2.2, hw.2.2.1.symm⟩
  let I : Fin n → Finset ℕ := fun u =>
    if hu : u ∈ U then J (ord.symm ⟨u, hu⟩) \ intColors (ord.symm ⟨u, hu⟩) else ∅
  refine ak_colorable_succ_of_free_lists G U f
    (fun w hw => hf_lt w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩)) hf_prop hdegU I ?_ ?_ ?_
  · intro u hu
    dsimp only [I]; simp only [hu, ↓reduceDIte]
    set i := ord.symm ⟨u, hu⟩
    have h1 := Finset.card_sdiff_add_card_inter (J i) (intColors i)
    have h2 : (J i ∩ intColors i).card ≤ (intColors i).card := Finset.card_le_card Finset.inter_subset_right
    have h3 := (hJ_spec i).1
    have h4 := hint_le i
    omega
  · intro u hu c hc
    dsimp only [I] at hc; simp only [hu, ↓reduceDIte, Finset.mem_sdiff] at hc
    exact Finset.mem_range.mp ((hJ_spec (ord.symm ⟨u, hu⟩)).2 hc.1)
  · intro u₁ hu₁ u₂ hu₂ w₁ w₂ hw₁ hw₂ hadj1 hadj2 hadj12 ⟨hc₁, hc₂⟩
    dsimp only [I] at hc₁ hc₂
    simp only [hu₁, hu₂, ↓reduceDIte, Finset.mem_sdiff] at hc₁ hc₂
    set i₁ := ord.symm ⟨u₁, hu₁⟩
    set i₂ := ord.symm ⟨u₂, hu₂⟩
    have ho₁ : (ord i₁).1 = u₁ := by simp [i₁]
    have ho₂ : (ord i₂).1 = u₂ := by simp [i₂]
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · refine hJ_free i₂ i₁ hlt (f w₂) hc₂.1 (f w₁) hc₁.1 ?_
      refine Finset.mem_image.mpr ⟨(w₂, w₁), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw₂⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw₁⟩⟩,
          ho₂.symm ▸ hadj2, ho₁.symm ▸ hadj1, hadj12.symm⟩, rfl⟩
    · apply hc₁.2
      have hu12 : u₁ = u₂ := by rw [← ho₁, ← ho₂, heq]
      refine Finset.mem_image.mpr ⟨(w₁, w₂), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw₁⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw₂⟩⟩,
          ho₁.symm ▸ hadj1, ho₁.symm ▸ (hu12.symm ▸ hadj2), hadj12⟩, rfl⟩
    · refine hJ_free i₁ i₂ hgt (f w₁) hc₁.1 (f w₂) hc₂.1 ?_
      refine Finset.mem_image.mpr ⟨(w₁, w₂), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw₁⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw₂⟩⟩,
          ho₁.symm ▸ hadj1, ho₂.symm ▸ hadj2, hadj12⟩, rfl⟩

/-! ### Part 4: Regime 3 (`n^{-0.72} ≤ p ≤ n^{-0.55}`) — Symmetric Lovász Local Lemma -/

/-- Exact single-coordinate membership probability in `Ω = (range t).powersetCard 40`. -/
private theorem prodProb_mem_one_le {k t : ℕ} (ht : 40 ≤ t) (i : Fin k) (c : ℕ) :
    prodProb ((Finset.range t).powersetCard 40) (fun ω : Fin k → Finset ℕ => c ∈ ω i)
      ≤ 40 / (t : ℝ) := by
  set Ω := (Finset.range t).powersetCard 40
  have hΩcard : Ω.card = t.choose 40 := by rw [Finset.card_powersetCard, Finset.card_range]
  have hΩpos : 0 < Ω.card := by rw [hΩcard]; exact Nat.choose_pos ht
  have hΩne : Ω.Nonempty := Finset.card_pos.mp hΩpos
  -- Count `ω ∈ piFinset Ω` with `c ∈ ω i` by separating coordinate `i`:
  have hcount : ((Fintype.piFinset (fun _ : Fin k => Ω)).filter (fun ω => c ∈ ω i)).card
      = (Ω.filter (fun S => c ∈ S)).card * Ω.card ^ (k - 1) := by
    set R := Fintype.piFinset (fun _ : (Finset.univ.erase i : Finset (Fin k)) => Ω)
    have hRcard : R.card = Ω.card ^ (k - 1) := by
      dsimp only [R]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [← hRcard, ← Finset.card_product]
    refine Finset.card_bij
      (fun ω _ => (ω i, fun j : (Finset.univ.erase i : Finset (Fin k)) => ω j.1)) ?_ ?_ ?_
    · intro ω hω
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hω
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hω.1 i, hω.2⟩,
        Fintype.mem_piFinset.mpr fun j => hω.1 j.1⟩
    · intro ω₁ _ ω₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      funext j
      by_cases hji : j = i
      · subst hji; exact h1
      · exact congrFun h2 ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
    · rintro ⟨S, g⟩ hSg
      rw [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset] at hSg
      let ω : Fin k → Finset ℕ := fun j =>
        if h : j = i then S else g ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩
      refine ⟨ω, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩, ?_⟩
      · dsimp only [ω]; split_ifs; exact hSg.1.1; exact hSg.2 _
      · dsimp only [ω]; simp [hSg.1.2]
      · apply Prod.ext
        · simp [ω]
        · funext j
          have hne : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
          simp [ω, hne]
  have hfib : ((Ω.filter (fun S => c ∈ S)).card : ℝ) * (t : ℝ) ≤ 40 * (t.choose 40 : ℝ) := by
    have h1 := card_powersetCard_inter_nonempty_le (Finset.range t) {c} (by omega : 1 ≤ 40)
    rw [Finset.card_range, Finset.card_singleton, Nat.cast_one] at h1
    norm_num at h1
    have hceq : (Ω.filter (fun S => c ∈ S)).card
        = (((Finset.range t).powersetCard 40).filter (fun S => (S ∩ {c}).Nonempty)).card := by
      congr 1; ext S
      simp only [Ω, Finset.mem_filter]
      constructor
      · exact fun ⟨h1, h2⟩ => ⟨h1, c, Finset.mem_inter.mpr ⟨h2, Finset.mem_singleton_self c⟩⟩
      · rintro ⟨h1, x, hx⟩
        rw [Finset.mem_inter, Finset.mem_singleton] at hx
        exact ⟨h1, hx.2 ▸ hx.1⟩
    rw [hceq]; exact h1
  have hEq : prodProb Ω (fun ω : Fin k → Finset ℕ => c ∈ ω i)
      = (((Fintype.piFinset (fun _ : Fin k => Ω)).filter (fun ω => c ∈ ω i)).card : ℝ) / ((Ω.card : ℝ) ^ k) := by
    unfold prodProb; congr 1; exact congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card (by ext ω; simp))
  rw [hEq, hcount, Nat.cast_mul, Nat.cast_pow]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ i))
  have hpow : (Ω.card : ℝ) ^ k = (Ω.card : ℝ) * (Ω.card : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have hΩposR : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr hΩpos
  have hpow_pos : (0 : ℝ) < (Ω.card : ℝ) ^ (k - 1) := pow_pos hΩposR _
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  rw [hpow, mul_div_mul_right _ _ hpow_pos.ne', div_le_div_iff₀ hΩposR ht_pos]
  rw [hΩcard]; exact hfib

/-- Exact same-coordinate pair membership probability in `Ω = (range t).powersetCard 40` for `c₁ ≠ c₂`. -/
private theorem prodProb_mem_pair_same_le {k t : ℕ} (ht : 40 ≤ t) (i : Fin k)
    {c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) :
    prodProb ((Finset.range t).powersetCard 40) (fun ω : Fin k → Finset ℕ => c₁ ∈ ω i ∧ c₂ ∈ ω i)
      ≤ (40 / (t : ℝ)) ^ 2 := by
  set Ω := (Finset.range t).powersetCard 40
  have hΩcard : Ω.card = t.choose 40 := by rw [Finset.card_powersetCard, Finset.card_range]
  have hΩpos : 0 < Ω.card := by rw [hΩcard]; exact Nat.choose_pos ht
  have hcount : ((Fintype.piFinset (fun _ : Fin k => Ω)).filter (fun ω => c₁ ∈ ω i ∧ c₂ ∈ ω i)).card
      = (Ω.filter (fun S => c₁ ∈ S ∧ c₂ ∈ S)).card * Ω.card ^ (k - 1) := by
    set R := Fintype.piFinset (fun _ : (Finset.univ.erase i : Finset (Fin k)) => Ω)
    have hRcard : R.card = Ω.card ^ (k - 1) := by
      dsimp only [R]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [← hRcard, ← Finset.card_product]
    refine Finset.card_bij
      (fun ω _ => (ω i, fun j : (Finset.univ.erase i : Finset (Fin k)) => ω j.1)) ?_ ?_ ?_
    · intro ω hω
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hω
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hω.1 i, hω.2⟩,
        Fintype.mem_piFinset.mpr fun j => hω.1 j.1⟩
    · intro ω₁ _ ω₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      funext j
      by_cases hji : j = i
      · subst hji; exact h1
      · exact congrFun h2 ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
    · rintro ⟨S, g⟩ hSg
      rw [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset] at hSg
      let ω : Fin k → Finset ℕ := fun j =>
        if h : j = i then S else g ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩
      refine ⟨ω, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩, ?_⟩
      · dsimp only [ω]; split_ifs; exact hSg.1.1; exact hSg.2 _
      · dsimp only [ω]; simp [hSg.1.2]
      · apply Prod.ext
        · simp [ω]
        · funext j
          have hne' : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
          simp [ω, hne']
  -- `(Ω.filter (c₁ ∈ S ∧ c₂ ∈ S)).card ≤ (t - 2).choose 38`
  have hfib_nat : (Ω.filter (fun S => c₁ ∈ S ∧ c₂ ∈ S)).card ≤ (t - 2).choose 38 := by
    by_cases hmem : c₁ ∈ Finset.range t ∧ c₂ ∈ Finset.range t
    · have hbij : (Ω.filter (fun S => c₁ ∈ S ∧ c₂ ∈ S)).card
          = (((Finset.range t).erase c₁ |>.erase c₂).powersetCard 38).card := by
        refine Finset.card_bij (fun S _ => (S.erase c₁).erase c₂) ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.erase_subset_erase c₂ (Finset.erase_subset_erase c₁ hS.1.1), ?_⟩
          have hc2_er : c₂ ∈ S.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, hS.2.2⟩
          rw [Finset.card_erase_of_mem hc2_er, Finset.card_erase_of_mem hS.2.1, hS.1.2]
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1 := (Finset.mem_filter.mp hS₁).2
          have h2 := (Finset.mem_filter.mp hS₂).2
          have hc2_1 : c₂ ∈ S₁.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, h1.2⟩
          have hc2_2 : c₂ ∈ S₂.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, h2.2⟩
          have her : S₁.erase c₁ = S₂.erase c₁ := by
            rw [← Finset.insert_erase hc2_1, ← Finset.insert_erase hc2_2, heq]
          rw [← Finset.insert_erase h1.1, ← Finset.insert_erase h2.1, her]
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          have hc₂T : c₂ ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
          have hc₁T : c₁ ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT.1 h))).1 rfl
          refine ⟨insert c₁ (insert c₂ T), ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hmem.1, Finset.insert_subset_iff.mpr ⟨hmem.2,
              hT.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩⟩, ?_⟩,
              Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
            rw [Finset.card_insert_of_notMem (by simp [hne, hc₁T]), Finset.card_insert_of_notMem hc₂T, hT.2]
          · rw [Finset.erase_insert (by simp [hne, hc₁T]), Finset.erase_insert hc₂T]
      rw [hbij, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hmem.2⟩),
        Finset.card_erase_of_mem hmem.1, Finset.card_range, show t - 1 - 1 = t - 2 by omega]
    · have hem : Ω.filter (fun S => c₁ ∈ S ∧ c₂ ∈ S) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        exact hmem ⟨hS.1.1 hS.2.1, hS.1.1 hS.2.2⟩
      rw [hem, Finset.card_empty]; exact Nat.zero_le _
  -- `(t - 2).choose 38 * t^2 ≤ 40^2 * t.choose 40` (since `t * (t - 1) * C(t-2, 38) = 40 * 39 * C(t, 40)` and `39 * t ≤ 40 * (t - 1)` for `t ≥ 40`!)
  have hch_id : t * (t - 1) * (t - 2).choose 38 = 40 * 39 * t.choose 40 := by
    have h1 := Nat.add_one_mul_choose_eq (t - 1) 39
    have h2 := Nat.add_one_mul_choose_eq (t - 2) 38
    have ht1 : t - 1 + 1 = t := by omega
    have ht2 : t - 2 + 1 = t - 1 := by omega
    rw [ht1] at h1; rw [ht2] at h2
    calc
      t * (t - 1) * (t - 2).choose 38 = t * ((t - 1) * (t - 2).choose 38) := by ring
      _ = t * (39 * (t - 1).choose 39) := by rw [h2]; ring
      _ = 39 * (t * (t - 1).choose 39) := by ring
      _ = 39 * (40 * t.choose 40) := by rw [h1]; ring
      _ = 40 * 39 * t.choose 40 := by ring
  have hnat_ineq : (t - 2).choose 38 * t ^ 2 ≤ 40 ^ 2 * t.choose 40 := by
    have h1 : (t - 1) * ((t - 2).choose 38 * t ^ 2) = t * (40 * 39 * t.choose 40) := by
      calc (t - 1) * ((t - 2).choose 38 * t ^ 2) = t * (t * (t - 1) * (t - 2).choose 38) := by ring
        _ = t * (40 * 39 * t.choose 40) := by rw [hch_id]
    have h2 : t * (40 * 39 * t.choose 40) ≤ (t - 1) * (40 ^ 2 * t.choose 40) := by
      have h39 : 39 * t ≤ 40 * (t - 1) := by omega
      nlinarith
    exact Nat.le_of_mul_le_mul_left (by omega : (t - 1) * ((t - 2).choose 38 * t ^ 2) ≤ (t - 1) * (40 ^ 2 * t.choose 40))
      (by omega)
  have hEq : prodProb Ω (fun ω : Fin k → Finset ℕ => c₁ ∈ ω i ∧ c₂ ∈ ω i)
      = (((Fintype.piFinset (fun _ : Fin k => Ω)).filter (fun ω => c₁ ∈ ω i ∧ c₂ ∈ ω i)).card : ℝ) / ((Ω.card : ℝ) ^ k) := by
    unfold prodProb; congr 1; exact congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card (by ext ω; simp))
  rw [hEq, hcount, Nat.cast_mul, Nat.cast_pow]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ i))
  have hpow : (Ω.card : ℝ) ^ k = (Ω.card : ℝ) * (Ω.card : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have hΩposR : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr hΩpos
  have hpow_pos : (0 : ℝ) < (Ω.card : ℝ) ^ (k - 1) := pow_pos hΩposR _
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  rw [hpow, mul_div_mul_right _ _ hpow_pos.ne', div_pow, div_le_div_iff₀ hΩposR (pow_pos ht_pos 2), hΩcard]
  have hnat' : (Ω.filter (fun S => c₁ ∈ S ∧ c₂ ∈ S)).card * t ^ 2 ≤ 40 ^ 2 * t.choose 40 :=
    le_trans (Nat.mul_le_mul_right (t ^ 2) hfib_nat) hnat_ineq
  exact_mod_cast hnat'

/-- **Regime 3 Deterministic Coloring Lemma (via Symmetric Lovász Local Lemma):**
Given `U₀` with `G \ U₀` `t`-colorable (`40 ≤ t`), small-set sparsity `e(S) < 20 |S|` for
`|S| ≤ 2 |U₀|`, `|P3 G u v| ≤ L₃`, and `4 * (40 / t)^2 * (4 * (2 * |U₀|) * L₃) ≤ 1`,
`G` is `(t + 1)`-colorable! -/
theorem ak_regime3_deterministic {n t L₃ : ℕ} (ht40 : 40 ≤ t)
    (G : SimpleGraph (Fin n)) (U₀ : Finset (Fin n))
    (hcol₀ : isColorableOn G (Finset.univ \ U₀) t)
    (hsmall : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ 2 * U₀.card → inducedEdgeCount G S < 20 * S.card)
    (hP3 : ∀ u v : Fin n, (P3 G u v).card ≤ L₃)
    (hlll : 4 * (40 / (t : ℝ)) ^ 2 * ((4 * (2 * U₀.card) * L₃ + 1 : ℕ) : ℝ) ≤ 1) :
    G.Colorable (t + 1) := by
  obtain ⟨U, _, hU_card, hcolU, hdegU, _⟩ := ak_peel_U G U₀ hcol₀ hsmall
  by_cases hUe : U = ∅
  · subst hUe
    rw [Finset.sdiff_empty, isColorableOn_univ_iff] at hcolU
    exact hcolU.mono (Nat.le_succ t)
  rcases hcolU with ⟨f, hf_lt, hf_prop⟩
  set k := U.card
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hUe)
  have heqU : Nonempty (Fin k ≃ U) := ⟨Fintype.equivOfCardEq (by simp [k])⟩
  rcases heqU with ⟨ord⟩
  set Ω : Finset (Finset ℕ) := (Finset.range t).powersetCard 40
  have hΩne : Ω.Nonempty := Finset.card_pos.mp (by rw [Finset.card_powersetCard, Finset.card_range]; exact Nat.choose_pos ht40)
  -- Index bad events by quadruples `(i₁, i₂, w₁, w₂)` with `w₁, w₂ ∉ U`, `ord i₁ ~ w₁ ~ w₂ ~ ord i₂`
  let Quad := (Fin k × Fin k) × (Fin n × Fin n)
  set I_bad : Finset Quad :=
    ((Finset.univ : Finset (Fin k × Fin k)) ×ˢ ((Finset.univ \ U) ×ˢ (Finset.univ \ U))).filter
      (fun q => G.Adj (ord q.1.1).1 q.2.1 ∧ G.Adj (ord q.1.2).1 q.2.2 ∧ G.Adj q.2.1 q.2.2)
  let supp : Quad → Finset (Fin k) := fun q => {q.1.1, q.1.2}
  let A : Quad → (Fin k → Finset ℕ) → Prop := fun q ω => f q.2.1 ∈ ω q.1.1 ∧ f q.2.2 ∈ ω q.1.2
  have hdep : ∀ q ∈ I_bad, ∀ ω ω', (∀ i ∈ supp q, ω i = ω' i) → (A q ω ↔ A q ω') := by
    intro q _ ω ω' h
    have h1 := h q.1.1 (Finset.mem_insert_self _ _)
    have h2 := h q.1.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp [A, h1, h2]
  have hprob : ∀ q ∈ I_bad, prodProb Ω (A q) ≤ (40 / (t : ℝ)) ^ 2 := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hq
    by_cases hij : q.1.1 = q.1.2
    · have hfne : f q.2.1 ≠ f q.2.2 := hf_prop q.2.1 hq.1.2.1 q.2.2 hq.1.2.2 hq.2.2.2
      dsimp only [A]
      rw [hij]
      exact prodProb_mem_pair_same_le ht40 q.1.2 hfne
    · have hindep := prodProb_indep_disjoint_coords (k := k) hΩne
        (S₁ := {q.1.1}) (S₂ := {q.1.2}) (Finset.disjoint_singleton.mpr hij)
        (E₁ := fun ω => f q.2.1 ∈ ω q.1.1) (E₂ := fun ω => f q.2.2 ∈ ω q.1.2)
        (fun ω ω' h => by rw [h q.1.1 (Finset.mem_singleton_self _)])
        (fun ω ω' h => by rw [h q.1.2 (Finset.mem_singleton_self _)])
      rw [show A q = (fun ω => f q.2.1 ∈ ω q.1.1 ∧ f q.2.2 ∈ ω q.1.2) from rfl, hindep, sq]
      exact mul_le_mul (prodProb_mem_one_le ht40 q.1.1 (f q.2.1))
        (prodProb_mem_one_le ht40 q.1.2 (f q.2.2)) (prodProb_nonneg Ω _) (by positivity)
  set D : ℕ := 4 * (2 * U₀.card) * L₃ + 1
  have hdeg : ∀ q ∈ I_bad, (I_bad.filter (fun q' => q' ≠ q ∧ ¬ Disjoint (supp q) (supp q'))).card ≤ D := by
    intro q _
    -- Every `q'` with `¬ Disjoint {q.1.1, q.1.2} {q'.1.1, q'.1.2}` has `q'.1.1 ∈ {q.1.1, q.1.2}` OR `q'.1.2 ∈ {q.1.1, q.1.2}`!
    have hfix : ∀ (i₀ : Fin k), (I_bad.filter (fun q' => q'.1.1 = i₀)).card ≤ k * L₃ ∧
        (I_bad.filter (fun q' => q'.1.2 = i₀)).card ≤ k * L₃ := by
      intro i₀
      constructor
      · have hpart : I_bad.filter (fun q' => q'.1.1 = i₀)
            ⊆ (Finset.univ : Finset (Fin k)).biUnion (fun j => I_bad.filter (fun q' => q'.1.1 = i₀ ∧ q'.1.2 = j)) := by
          intro q' hq'; rw [Finset.mem_filter] at hq'
          exact Finset.mem_biUnion.mpr ⟨q'.1.2, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hq'.1, hq'.2, rfl⟩⟩
        calc
          (I_bad.filter (fun q' => q'.1.1 = i₀)).card
            ≤ ∑ j : Fin k, (I_bad.filter (fun q' => q'.1.1 = i₀ ∧ q'.1.2 = j)).card :=
              le_trans (Finset.card_le_card hpart) Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin k, L₃ := by
              refine Finset.sum_le_sum fun j _ => le_trans ?_ (hP3 (ord i₀).1 (ord j).1)
              refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
              · intro q' hq'
                have hq'' := Finset.mem_coe.mp hq'
                rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hq''
                have hw1 : q'.2.1 ∉ U := (Finset.mem_sdiff.mp hq''.1.1.2.1).2
                have hw2 : q'.2.2 ∉ U := (Finset.mem_sdiff.mp hq''.1.1.2.2).2
                refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun h => hw1 (h ▸ (ord j).2), fun h => hw2 (h ▸ (ord i₀).2),
                  hq''.2.1 ▸ hq''.1.2.1, hq''.1.2.2.2, (hq''.2.2 ▸ hq''.1.2.2.1).symm⟩)
              · intro a ha b hb hsnd
                have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
                exact Prod.ext (Prod.ext (ha'.1.trans hb'.1.symm) (ha'.2.trans hb'.2.symm)) hsnd
          _ = k * L₃ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      · have hpart : I_bad.filter (fun q' => q'.1.2 = i₀)
            ⊆ (Finset.univ : Finset (Fin k)).biUnion (fun j => I_bad.filter (fun q' => q'.1.1 = j ∧ q'.1.2 = i₀)) := by
          intro q' hq'; rw [Finset.mem_filter] at hq'
          exact Finset.mem_biUnion.mpr ⟨q'.1.1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hq'.1, rfl, hq'.2⟩⟩
        calc
          (I_bad.filter (fun q' => q'.1.2 = i₀)).card
            ≤ ∑ j : Fin k, (I_bad.filter (fun q' => q'.1.1 = j ∧ q'.1.2 = i₀)).card :=
              le_trans (Finset.card_le_card hpart) Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin k, L₃ := by
              refine Finset.sum_le_sum fun j _ => le_trans ?_ (hP3 (ord j).1 (ord i₀).1)
              refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
              · intro q' hq'
                have hq'' := Finset.mem_coe.mp hq'
                rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hq''
                have hw1 : q'.2.1 ∉ U := (Finset.mem_sdiff.mp hq''.1.1.2.1).2
                have hw2 : q'.2.2 ∉ U := (Finset.mem_sdiff.mp hq''.1.1.2.2).2
                refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun h => hw1 (h ▸ (ord i₀).2), fun h => hw2 (h ▸ (ord j).2),
                  hq''.2.1 ▸ hq''.1.2.1, hq''.1.2.2.2, (hq''.2.2 ▸ hq''.1.2.2.1).symm⟩)
              · intro a ha b hb hsnd
                have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
                exact Prod.ext (Prod.ext (ha'.1.trans hb'.1.symm) (ha'.2.trans hb'.2.symm)) hsnd
          _ = k * L₃ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcov : I_bad.filter (fun q' => q' ≠ q ∧ ¬ Disjoint (supp q) (supp q'))
        ⊆ (I_bad.filter (fun q' => q'.1.1 = q.1.1) ∪ I_bad.filter (fun q' => q'.1.2 = q.1.1))
          ∪ (I_bad.filter (fun q' => q'.1.1 = q.1.2) ∪ I_bad.filter (fun q' => q'.1.2 = q.1.2)) := by
      intro q' hq'
      rw [Finset.mem_filter] at hq'
      rcases Finset.not_disjoint_iff.mp hq'.2.2 with ⟨x, hx1, hx2⟩
      simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact Or.inl (Or.inl ⟨hq'.1, h.symm⟩)
      · exact Or.inl (Or.inr ⟨hq'.1, h.symm⟩)
      · exact Or.inr (Or.inl ⟨hq'.1, h.symm⟩)
      · exact Or.inr (Or.inr ⟨hq'.1, h.symm⟩)
    have hf1 := hfix q.1.1
    have hf2 := hfix q.1.2
    have h4k : (I_bad.filter (fun q' => q' ≠ q ∧ ¬ Disjoint (supp q) (supp q'))).card ≤ 4 * k * L₃ := by
      calc
        _ ≤ ((I_bad.filter (fun q' => q'.1.1 = q.1.1) ∪ I_bad.filter (fun q' => q'.1.2 = q.1.1))
              ∪ (I_bad.filter (fun q' => q'.1.1 = q.1.2) ∪ I_bad.filter (fun q' => q'.1.2 = q.1.2))).card :=
            Finset.card_le_card hcov
        _ ≤ (I_bad.filter (fun q' => q'.1.1 = q.1.1)).card + (I_bad.filter (fun q' => q'.1.2 = q.1.1)).card
            + ((I_bad.filter (fun q' => q'.1.1 = q.1.2)).card + (I_bad.filter (fun q' => q'.1.2 = q.1.2)).card) := by
            have h1 := Finset.card_union_le
              (I_bad.filter (fun q' => q'.1.1 = q.1.1) ∪ I_bad.filter (fun q' => q'.1.2 = q.1.1))
              (I_bad.filter (fun q' => q'.1.1 = q.1.2) ∪ I_bad.filter (fun q' => q'.1.2 = q.1.2))
            have h2 := Finset.card_union_le (I_bad.filter (fun q' => q'.1.1 = q.1.1)) (I_bad.filter (fun q' => q'.1.2 = q.1.1))
            have h3 := Finset.card_union_le (I_bad.filter (fun q' => q'.1.1 = q.1.2)) (I_bad.filter (fun q' => q'.1.2 = q.1.2))
            omega
        _ ≤ k * L₃ + k * L₃ + (k * L₃ + k * L₃) := by omega
        _ = 4 * k * L₃ := by ring
    have hk_le : k ≤ 2 * U₀.card := hU_card
    dsimp only [D]
    have : 4 * k * L₃ ≤ 4 * (2 * U₀.card) * L₃ := by nlinarith
    omega
  obtain ⟨ω, hω_mem, hω_avoid⟩ := symmetric_lll_product hΩne I_bad supp A hdep
    (by positivity) (by dsimp only [D]; omega) hprob hdeg hlll
  let I : Fin n → Finset ℕ := fun u =>
    if hu : u ∈ U then ω (ord.symm ⟨u, hu⟩) else ∅
  refine ak_colorable_succ_of_free_lists G U f
    (fun w hw => hf_lt w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩)) hf_prop hdegU I ?_ ?_ ?_
  · intro u hu
    dsimp only [I]; simp only [hu, ↓reduceDIte]
    have hmem := hω_mem (ord.symm ⟨u, hu⟩)
    rw [Finset.mem_powersetCard] at hmem; omega
  · intro u hu c hc
    dsimp only [I] at hc; simp only [hu, ↓reduceDIte] at hc
    have hmem := hω_mem (ord.symm ⟨u, hu⟩)
    rw [Finset.mem_powersetCard] at hmem
    exact Finset.mem_range.mp (hmem.1 hc)
  · intro u₁ hu₁ u₂ hu₂ w₁ w₂ hw₁ hw₂ hadj1 hadj2 hadj12 hboth
    dsimp only [I] at hboth
    simp only [hu₁, hu₂, ↓reduceDIte] at hboth
    set i₁ := ord.symm ⟨u₁, hu₁⟩
    set i₂ := ord.symm ⟨u₂, hu₂⟩
    have hq_mem : ((i₁, i₂), (w₁, w₂)) ∈ I_bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw₁⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw₂⟩⟩⟩, ?_, ?_, hadj12⟩
      · simpa [i₁] using hadj1
      · simpa [i₂] using hadj2
    exact hω_avoid ((i₁, i₂), (w₁, w₂)) hq_mem hboth

end ChiGnpE2E
