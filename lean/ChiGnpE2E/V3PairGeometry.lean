module

public import ChiGnpE2E.V3HitExpansion
import Mathlib.Tactic

/-!
# Pairs of colourings with different removed vertices

Edge masks of partial colourings live on the ambient vertex set. We relate
them to `monoEdges` on the common core, and split a colouring into its core
part and the part on the remaining vertices.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

variable {n l : ℕ}

/-- Pairs inside a class of a partial colouring. -/
noncomputable def v3PMono (g : Fin n → Option (Fin l)) : Finset (Sym2 (Fin n)) :=
  univ.biUnion (fun i => indepEdges (v3Cls g i))

theorem mem_v3PMono {g : Fin n → Option (Fin l)} {x y : Fin n} :
    s(x, y) ∈ v3PMono g ↔ x ≠ y ∧ ∃ i, g x = some i ∧ g y = some i := by
  simp only [v3PMono, mem_biUnion, mem_univ, true_and, mem_indepEdges_iff, Sym2.mk_isDiag_iff,
    Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_v3Cls]
  constructor
  · rintro ⟨i, h1, h2⟩; exact ⟨h1, i, h2⟩
  · rintro ⟨h1, i, h2⟩; exact ⟨i, h1, h2⟩

theorem v3PMono_subset (g : Fin n → Option (Fin l)) : v3PMono g ⊆ edgePairs n :=
  biUnion_subset.mpr fun _ _ => indepEdges_subset_edgePairs _

theorem v3PMono_card {X : Finset (Fin n)} {c : Fin l → ℕ} {g : Fin n → Option (Fin l)}
    (h : g ∈ v3PC X c) : (v3PMono g).card = ∑ i, (c i).choose 2 := by
  unfold v3PMono
  rw [card_biUnion]
  · exact sum_congr rfl fun i _ => by rw [card_indepEdges, (mem_v3PC.mp h).2 i]
  · intro i _ j _ hij
    change Disjoint (indepEdges (v3Cls g i)) (indepEdges (v3Cls g j))
    rw [Finset.disjoint_left]
    intro e
    induction e with
    | _ x y =>
      intro h1 h2
      have h3 := (mem_indepEdges_iff.mp h1).2 x (Sym2.mem_mk_left _ _)
      have h4 := (mem_indepEdges_iff.mp h2).2 x (Sym2.mem_mk_left _ _)
      exact Finset.disjoint_left.mp (v3Cls_disjoint g hij) h3 h4

theorem v3_sym2_map_injective {v : ℕ} (e : Fin v ↪ Fin n) : Function.Injective (Sym2.map e) :=
  Sym2.map.injective e.injective

/-- Transport of the edge mask to `Fin X.card`. -/
theorem v3PMono_pull {X : Finset (Fin n)} {g : Fin n → Option (Fin l)}
    (hg : ∀ x, g x = none ↔ x ∉ X) (i₀ : Fin l) :
    v3PMono g = (monoEdges (v3Pull X i₀ g)).image (Sym2.map (v3Emb X)) := by
  ext e
  induction e with
  | _ x y =>
    rw [mem_v3PMono]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨hxy, i, hx, hy⟩
      have hX : ∀ z, g z = some i → z ∈ X := fun z hz => by
        by_contra hn; rw [(hg z).mpr hn] at hz; cases hz
      obtain ⟨w, rfl⟩ := v3Emb_surj (hX x hx)
      obtain ⟨w', rfl⟩ := v3Emb_surj (hX y hy)
      refine ⟨s(w, w'), ?_, by simp⟩
      simp only [monoEdges, mem_biUnion, mem_univ, true_and]
      refine ⟨i, mem_indepEdges_iff.mpr ⟨fun h => hxy (congrArg _ (Sym2.mk_isDiag_iff.mp h)), ?_⟩⟩
      intro z hz
      have h2 : ∀ w, g (v3Emb X w) = some i → w ∈ colorClassFinset (v3Pull X i₀ g) i := fun w hw => by
        simp only [colorClassFinset, mem_filter, mem_univ, true_and]
        exact Option.some_injective _ ((v3Pull_some hg i₀ w).symm.trans hw)
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact h2 _ hx
      · exact h2 _ hy
    · rintro ⟨e, he, hexy⟩
      induction e with
      | _ w w' =>
        simp only [monoEdges, mem_biUnion, mem_univ, true_and] at he
        obtain ⟨i, hi⟩ := he
        obtain ⟨h1, h2⟩ := mem_indepEdges_iff.mp hi
        have h3 : ∀ z ∈ s(w, w'), g (v3Emb X z) = some i := fun z hz => by
          have := h2 z hz
          simp only [colorClassFinset, mem_filter, mem_univ, true_and] at this
          rw [← this]; exact v3Pull_some hg i₀ z
        have h4 : s(x, y) ∈ v3PMono g := by
          rw [← hexy, Sym2.map_mk]
          exact mem_v3PMono.mpr ⟨fun h => h1 (Sym2.mk_isDiag_iff.mpr ((v3Emb X).injective h)), i,
            h3 w (Sym2.mem_mk_left _ _), h3 w' (Sym2.mem_mk_right _ _)⟩
        exact mem_v3PMono.mp h4

/-- Restriction of the common mask to the core. -/
theorem v3PMono_inter {X₁ X₂ Y : Finset (Fin n)} {g₁ g₂ : Fin n → Option (Fin l)}
    (h₁ : ∀ x, g₁ x = none ↔ x ∉ X₁) (h₂ : ∀ x, g₂ x = none ↔ x ∉ X₂) (hY : Y = X₁ ∩ X₂) :
    v3PMono g₁ ∩ v3PMono g₂ = v3PMono (v3Off (X₁ \ Y) g₁) ∩ v3PMono (v3Off (X₂ \ Y) g₂) := by
  have key : ∀ {X : Finset (Fin n)} {g : Fin n → Option (Fin l)} {x : Fin n} {i : Fin l},
      v3Off (X \ Y) g x = some i ↔ g x = some i ∧ x ∉ X \ Y := by
    intro X g x i
    unfold v3Off
    split_ifs with h <;> simp [h]
  ext e
  induction e with
  | _ x y =>
    simp only [mem_inter, mem_v3PMono, key]
    constructor
    · rintro ⟨⟨hxy, i, hx, hy⟩, _, j, hx', hy'⟩
      have hX₁ : ∀ z, g₁ z = some i → z ∈ X₁ := fun z hz => by
        by_contra hn; rw [(h₁ z).mpr hn] at hz; cases hz
      have hX₂ : ∀ z, g₂ z = some j → z ∈ X₂ := fun z hz => by
        by_contra hn; rw [(h₂ z).mpr hn] at hz; cases hz
      have hxY : x ∈ Y := hY ▸ mem_inter.mpr ⟨hX₁ x hx, hX₂ x hx'⟩
      have hyY : y ∈ Y := hY ▸ mem_inter.mpr ⟨hX₁ y hy, hX₂ y hy'⟩
      exact ⟨⟨hxy, i, ⟨hx, fun h => (Finset.mem_sdiff.mp h).2 hxY⟩, hy, fun h => (Finset.mem_sdiff.mp h).2 hyY⟩,
        hxy, j, ⟨hx', fun h => (Finset.mem_sdiff.mp h).2 hxY⟩, hy', fun h => (Finset.mem_sdiff.mp h).2 hyY⟩
    · rintro ⟨⟨hxy, i, hx, hy⟩, _, j, hx', hy'⟩
      exact ⟨⟨hxy, i, hx.1, hy.1⟩, hxy, j, hx'.1, hy'.1⟩

theorem v3Off_core {X Y : Finset (Fin n)} (hY : Y ⊆ X) {g : Fin n → Option (Fin l)}
    (hg : ∀ x, g x = none ↔ x ∉ X) (x : Fin n) : v3Off (X \ Y) g x = none ↔ x ∉ Y := by
  rw [v3Off_none hg, _root_.sdiff_sdiff_eq_self hY]

/-- The number of common pairs is the overlap count on the core. -/
theorem v3PMono_inter_card {X₁ X₂ Y : Finset (Fin n)} {g₁ g₂ : Fin n → Option (Fin l)}
    (h₁ : ∀ x, g₁ x = none ↔ x ∉ X₁) (h₂ : ∀ x, g₂ x = none ↔ x ∉ X₂) (hY : Y = X₁ ∩ X₂) (i₀ : Fin l) :
    (v3PMono g₁ ∩ v3PMono g₂).card =
      overlapBadEdges (v3Pull Y i₀ (v3Off (X₁ \ Y) g₁)) (v3Pull Y i₀ (v3Off (X₂ \ Y) g₂)) := by
  rw [v3PMono_inter h₁ h₂ hY,
    v3PMono_pull (v3Off_core (hY ▸ inter_subset_left) h₁) i₀,
    v3PMono_pull (v3Off_core (hY ▸ inter_subset_right) h₂) i₀,
    ← image_inter _ _ (v3_sym2_map_injective _), card_image_of_injective _ (v3_sym2_map_injective _),
    card_monoEdges_inter_eq_overlapBadEdges]

/-- New pairs created by the second colouring: those in the core, and those between the core and
the vertices it does not share. -/
theorem v3PMono_new {X₁ X₂ Y : Finset (Fin n)} {g₁ g₂ : Fin n → Option (Fin l)}
    (h₁ : ∀ x, g₁ x = none ↔ x ∉ X₁) (h₂ : ∀ x, g₂ x = none ↔ x ∉ X₂) (hY : Y = X₁ ∩ X₂) (i₀ : Fin l) :
    (monoEdges (v3Pull Y i₀ (v3Off (X₂ \ Y) g₂)) \ monoEdges (v3Pull Y i₀ (v3Off (X₁ \ Y) g₁))).card +
      ∑ w : Fin (X₂ \ Y).card,
        (colorClassFinset (v3Pull Y i₀ (v3Off (X₂ \ Y) g₂)) (v3Pull (X₂ \ Y) i₀ (v3Off Y g₂) w)).card ≤
      (v3PMono g₂ \ v3PMono g₁).card := by
  have hYX₁ : Y ⊆ X₁ := hY ▸ inter_subset_left
  have hYX₂ : Y ⊆ X₂ := hY ▸ inter_subset_right
  have hYm : ∀ z, z ∈ X₁ → z ∈ X₂ → z ∈ Y := fun z hz hz' => hY ▸ mem_inter.mpr ⟨hz, hz'⟩
  have c₁ := v3Off_core hYX₁ h₁
  have c₂ := v3Off_core hYX₂ h₂
  have hT : ∀ x, v3Off Y g₂ x = none ↔ x ∉ X₂ \ Y := v3Off_none h₂
  let σ := v3Pull Y i₀ (v3Off (X₁ \ Y) g₁)
  let τ := v3Pull Y i₀ (v3Off (X₂ \ Y) g₂)
  let α := v3Pull (X₂ \ Y) i₀ (v3Off Y g₂)
  let E₁ := (monoEdges τ \ monoEdges σ).image (Sym2.map (v3Emb Y))
  let E₂ := (univ.sigma fun w : Fin (X₂ \ Y).card => colorClassFinset τ (α w)).image
    (fun z => s(v3Emb (X₂ \ Y) z.1, v3Emb Y z.2))
  have hoff : ∀ {T : Finset (Fin n)} {g : Fin n → Option (Fin l)} {x : Fin n} {i : Fin l},
      v3Off T g x = some i → g x = some i := by
    intro T g x i h
    unfold v3Off at h
    split_ifs at h
    exact h
  have e₁ : E₁ ⊆ v3PMono g₂ \ v3PMono g₁ := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hf1, hf2⟩ := Finset.mem_sdiff.mp hf
    have h3 : Sym2.map (v3Emb Y) f ∈ v3PMono (v3Off (X₂ \ Y) g₂) := by
      rw [v3PMono_pull c₂ i₀]; exact mem_image_of_mem _ hf1
    have h4 : Sym2.map (v3Emb Y) f ∉ v3PMono (v3Off (X₁ \ Y) g₁) := by
      rw [v3PMono_pull c₁ i₀]
      intro h; obtain ⟨f', hf', h'⟩ := Finset.mem_image.mp h
      exact hf2 (v3_sym2_map_injective _ h' ▸ hf')
    have h5 : Sym2.map (v3Emb Y) f ∈ v3PMono g₂ := by
      induction f with
      | _ x y =>
        rw [Sym2.map_mk] at h3 ⊢
        obtain ⟨hxy, i, hx, hy⟩ := mem_v3PMono.mp h3
        exact mem_v3PMono.mpr ⟨hxy, i, hoff hx, hoff hy⟩
    refine Finset.mem_sdiff.mpr ⟨h5, fun h6 => h4 ?_⟩
    have h7 := mem_inter.mpr ⟨h6, h5⟩
    rw [v3PMono_inter h₁ h₂ hY] at h7
    exact (mem_inter.mp h7).1
  have e₂ : E₂ ⊆ v3PMono g₂ \ v3PMono g₁ := by
    intro e he
    obtain ⟨⟨w, y⟩, hz, rfl⟩ := Finset.mem_image.mp he
    have hy : τ y = α w := by simpa [colorClassFinset] using hz
    have hx1 := v3Pull_some hT i₀ w
    have hy1 := v3Pull_some c₂ i₀ y
    have hwm := Finset.mem_sdiff.mp (v3Emb_mem (X₂ \ Y) w)
    have hym := v3Emb_mem Y y
    refine Finset.mem_sdiff.mpr ⟨mem_v3PMono.mpr ⟨fun h => hwm.2 (h ▸ hym), α w, hoff hx1, ?_⟩, ?_⟩
    · rw [← hy]; exact hoff hy1
    · intro h
      obtain ⟨_, i, hi, _⟩ := mem_v3PMono.mp h
      have : v3Emb (X₂ \ Y) w ∉ X₁ := fun h1 =>
        hwm.2 (hYm _ h1 hwm.1)
      rw [(h₁ _).mpr this] at hi
      cases hi
  have hdis : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨w, y⟩, _, rfl⟩ := Finset.mem_image.mp h2
    have h3 : v3Emb (X₂ \ Y) w ∈ Sym2.map (v3Emb Y) f := by rw [hf]; exact Sym2.mem_mk_left _ _
    obtain ⟨z, _, hz⟩ := Sym2.mem_map.mp h3
    exact (Finset.mem_sdiff.mp (v3Emb_mem (X₂ \ Y) w)).2 (hz ▸ v3Emb_mem Y z)
  have k₁ : E₁.card = (monoEdges τ \ monoEdges σ).card :=
    card_image_of_injective _ (v3_sym2_map_injective _)
  have k₂ : E₂.card = ∑ w : Fin (X₂ \ Y).card, (colorClassFinset τ (α w)).card := by
    rw [card_image_of_injOn, card_sigma]
    rintro ⟨w, y⟩ _ ⟨w', y'⟩ _ h
    simp only at h
    have hne : v3Emb (X₂ \ Y) w ≠ v3Emb Y y' := fun h =>
      (Finset.mem_sdiff.mp (v3Emb_mem (X₂ \ Y) w)).2 (h ▸ v3Emb_mem Y y')
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · rw [(v3Emb _).injective h1, (v3Emb _).injective h2]
    · exact absurd h1 hne
  change (monoEdges τ \ monoEdges σ).card + ∑ w : Fin (X₂ \ Y).card, (colorClassFinset τ (α w)).card ≤ _
  rw [← k₁, ← k₂, ← card_union_of_disjoint hdis]
  exact card_le_card (union_subset e₁ e₂)

/-- Glue a core colouring to values off the core. -/
noncomputable def v3Glue (Y : Finset (Fin n)) (α τ : Fin n → Option (Fin l)) : Fin n → Option (Fin l) :=
  fun x => if x ∈ Y then τ x else α x

/-- Splitting a sum over colourings of `X` by the values off the core. Restrictions depending
on those values only can be kept in the predicate `P`. -/
theorem v3PC_core_sum_le {X Y : Finset (Fin n)} (hY : Y ⊆ X) (c : Fin l → ℕ)
    (P : (Fin n → Option (Fin l)) → Prop) (Φ : (Fin n → Option (Fin l)) → ℝ) {B : ℝ}
    (hΦ : ∀ g ∈ v3PC X c, P (v3Off Y g) → ∑ τ ∈ v3PC Y (fun i => (v3Cls g i ∩ Y).card), Φ τ ≤
      (v3PC Y (fun i => (v3Cls g i ∩ Y).card)).card * B) (hB : 0 ≤ B) :
    ∑ g ∈ (v3PC X c).filter (fun g => P (v3Off Y g)), Φ (v3Off (X \ Y) g) ≤ (v3PC X c).card * B := by
  let N := (v3PC X c).filter (fun g => P (v3Off Y g))
  have hfib : ∀ g₀ ∈ v3PC X c, ∀ Ψ : (Fin n → Option (Fin l)) → ℝ,
      ∑ g ∈ (v3PC X c).filter (fun g => v3Off Y g = v3Off Y g₀), Ψ (v3Off (X \ Y) g) =
        ∑ τ ∈ v3PC Y (fun i => (v3Cls g₀ i ∩ Y).card), Ψ τ := by
    intro g₀ hg₀ Ψ
    obtain ⟨h1, h2⟩ := mem_v3PC.mp hg₀
    have hsplit : ∀ g : Fin n → Option (Fin l), ∀ i, (v3Cls g i).card =
        (v3Cls (v3Off Y g) i).card + (v3Cls g i ∩ Y).card := fun g i => by
      rw [v3Off_cls]; exact (card_sdiff_add_card_inter _ _).symm
    refine sum_bij' (fun g _ => v3Off (X \ Y) g) (fun τ _ => v3Glue Y g₀ τ) ?_ ?_ ?_ ?_ ?_
    · intro g hg
      obtain ⟨hg1, hg2⟩ := mem_filter.mp hg
      obtain ⟨h3, h4⟩ := mem_v3PC.mp hg1
      refine mem_v3PC.mpr ⟨v3Off_core hY h3, fun i => ?_⟩
      have h5 : v3Cls (v3Off (X \ Y) g) i = v3Cls g i ∩ Y := by
        rw [v3Off_cls]
        ext x
        simp only [Finset.mem_sdiff, mem_inter]
        constructor
        · rintro ⟨hx, hx'⟩
          exact ⟨hx, by_contra fun hn => hx' ⟨v3Cls_subset hg1 i hx, hn⟩⟩
        · rintro ⟨hx, hx'⟩
          exact ⟨hx, fun h => h.2 hx'⟩
      rw [h5]
      have h6 := hsplit g i
      have h7 := hsplit g₀ i
      rw [hg2, h4 i] at h6
      rw [h2 i] at h7
      omega
    · intro τ hτ
      obtain ⟨h3, h4⟩ := mem_v3PC.mp hτ
      have hoff : v3Off Y (v3Glue Y g₀ τ) = v3Off Y g₀ := by
        funext x; unfold v3Off v3Glue; split_ifs <;> rfl
      refine mem_filter.mpr ⟨mem_v3PC.mpr ⟨fun x => ?_, fun i => ?_⟩, hoff⟩
      · unfold v3Glue
        split_ifs with hx
        · rw [h3 x]; simp [hx, hY hx]
        · exact h1 x
      · rw [hsplit, hoff, ← h2 i, hsplit g₀ i, ← h4 i]
        congr 2
        ext x
        simp only [mem_inter, mem_v3Cls, v3Glue]
        constructor
        · rintro ⟨hx, hx'⟩; rwa [ite_eq_left hx'] at hx
        · intro hx
          have hxY : x ∈ Y := by
            by_contra hn; rw [(h3 x).mpr hn] at hx; cases hx
          exact ⟨by rwa [ite_eq_left hxY], hxY⟩
    · intro g hg
      obtain ⟨hg1, hg2⟩ := mem_filter.mp hg
      funext x
      have h5 := congrFun hg2 x
      unfold v3Off at h5
      unfold v3Glue v3Off
      split_ifs with hx hx'
      · exact absurd hx (Finset.mem_sdiff.mp hx').2
      · rfl
      · simpa [hx] using h5.symm
    · intro τ hτ
      obtain ⟨h3, h4⟩ := mem_v3PC.mp hτ
      funext x
      unfold v3Off v3Glue
      split_ifs with hx hx'
      · exact ((h3 x).mpr (Finset.mem_sdiff.mp hx).2).symm
      · rfl
      · rw [(h3 x).mpr hx']
        exact (h1 x).mpr fun hX => hx (Finset.mem_sdiff.mpr ⟨hX, hx'⟩)
    · intro _ _; rfl
  have hmaps : ∀ g ∈ v3PC X c, v3Off Y g ∈ (v3PC X c).image (v3Off Y) := fun g hg => mem_image_of_mem _ hg
  have hcard : ((v3PC X c).card : ℝ) = ∑ α ∈ (v3PC X c).image (v3Off Y),
      (((v3PC X c).filter (fun g => v3Off Y g = α)).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise hmaps
  rw [hcard, sum_mul, ← sum_fiberwise_of_maps_to (s := N) (t := (v3PC X c).image (v3Off Y)) (g := v3Off Y)
    (fun g hg => hmaps g (mem_filter.mp hg).1)]
  refine sum_le_sum fun α hα => ?_
  obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hα
  have hc := hfib g₀ hg₀ (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hc
  rw [hc]
  by_cases hP : P (v3Off Y g₀)
  · have heq : N.filter (fun g => v3Off Y g = v3Off Y g₀) =
        (v3PC X c).filter (fun g => v3Off Y g = v3Off Y g₀) := by
      ext g
      simp only [N, mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hP⟩, h2⟩
    rw [heq, hfib g₀ hg₀]
    exact hΦ g₀ hg₀ hP
  · have heq : N.filter (fun g => v3Off Y g = v3Off Y g₀) = ∅ := by
      refine filter_eq_empty_iff.mpr fun g hg h => hP ?_
      rw [← h]; exact (mem_filter.mp hg).2
    rw [heq, sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) hB

end ChiGnpE2E
