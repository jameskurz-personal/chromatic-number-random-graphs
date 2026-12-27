module

public import ChiGnpE2E.V3CorrLargeSum
public import ChiGnpE2E.V3CorrFarNum
import Mathlib.Tactic

/-!
# Two Colorings over a Passing Graph (`V3CorrFar`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The cells of two colorings (`Sc`), the fact that far pairs give admissible specifications (`adm_Sc`), and
the two-row form of Lemma 14.1 with the tilts `θ₁, θ₂` and events on few names (`two_events`).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {n l₁ l₂ : ℕ}

/-! ### Part 1: Cells of two colorings -/

/-- Number of vertices in intersections of size at least `t`. -/
noncomputable def bm (t : ℝ) (𝒜 ℬ : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ 𝒜, ∑ B ∈ ℬ, if t ≤ ((A ∩ B).card : ℝ) then (A ∩ B).card else 0

/-- The labels of a matching, as a type. -/
@[ext] structure Lb (M : Finset (Finset (Fin n))) where
  /-- the label -/
  val : Finset (Fin n)
  /-- it belongs to the matching -/
  mem : val ∈ M

/-- `Lb M` is the subtype of `M`. -/
def Lb.eqv (M : Finset (Finset (Fin n))) : Lb M ≃ ↥M where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (M : Finset (Finset (Fin n))) : Fintype (Lb M) := Fintype.ofEquiv _ (Lb.eqv M).symm

theorem card_Lb (M : Finset (Finset (Fin n))) : Fintype.card (Lb M) = M.card := by
  rw [Fintype.card_congr (Lb.eqv M), Fintype.card_coe]

theorem sum_Lb {R : Type*} [AddCommMonoid R] (M : Finset (Finset (Fin n))) (g : Finset (Fin n) → R) :
    ∑ U : Lb M, g U.val = ∑ U ∈ M, g U := by
  rw [← Finset.sum_coe_sort M g]
  exact Fintype.sum_equiv (Lb.eqv M) _ _ fun _ => rfl

/-- The cells. -/
noncomputable def Sc (M₁ M₂ : Finset (Finset (Fin n))) (C₁ : Fin l₁ → Finset (Fin n))
    (C₂ : Fin l₂ → Finset (Fin n)) : Cell l₁ l₂ (Lb M₁) (Lb M₂) → Finset (Fin n)
  | Sum.inl x => C₁ x.1 ∩ C₂ x.2
  | Sum.inr (Sum.inl x) => C₁ x.1 ∩ x.2.val
  | Sum.inr (Sum.inr x) => x.1.val ∩ C₂ x.2

/-- Parts of the labels of the other matching. -/
noncomputable def Lp (V : Finset (Fin n)) (M : Finset (Finset (Fin n))) (U : Lb M) : Finset (Fin n) := V ∩ U.val

theorem lab_disj {M : Finset (Finset (Fin n))} {U : Finset (Fin n)} (hU : U ∈ M) : Disjoint U (Vm M) :=
  Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_biUnion.mpr ⟨U, hU, h1⟩)

/-- Far pairs give admissible specifications. -/
theorem adm_Sc {M₁ M₂ : Finset (Finset (Fin n))} (h₁ : (M₁ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (h₂ : (M₂ : Set (Finset (Fin n))).PairwiseDisjoint id) {C₁ : Fin l₁ → Finset (Fin n)}
    {C₂ : Fin l₂ → Finset (Fin n)} (B₁ : Blk (Vm M₁) C₁) (B₂ : Blk (Vm M₂) C₂) {s B : ℝ} (hs : 0 < s)
    (hfar : (bm (85 / 100 * s) (SZ.famOf M₁ C₁) (SZ.famOf M₂ C₂) : ℝ) ≤ B) :
    Adm (Vm M₁ ∩ Vm M₂) (Lp (Vm M₁) M₂) (Lp (Vm M₂) M₁) s B (fun c => (C₁ c).card) (Sc M₁ M₂ C₁ C₂) where
  o x := Finset.inter_subset_inter (B₁.sub _) (B₂.sub _)
  m₁ x := Finset.inter_subset_inter (B₁.sub _) subset_rfl
  m₂ x := by
    change x.1.val ∩ C₂ x.2 ⊆ Vm M₂ ∩ x.1.val
    rw [Finset.inter_comm]; exact Finset.inter_subset_inter (B₂.sub _) subset_rfl
  dis x y hxy := by
    have d1 : ∀ (U : Lb M₂) (d : Fin l₂), Disjoint U.val (C₂ d) := fun U d =>
      Finset.disjoint_of_subset_right (B₂.sub d) (lab_disj U.mem)
    have d2 : ∀ (U : Lb M₁) (c : Fin l₁), Disjoint U.val (C₁ c) := fun U c =>
      Finset.disjoint_of_subset_right (B₁.sub c) (lab_disj U.mem)
    have key : ∀ {A A' B B' : Finset (Fin n)}, (Disjoint A A' ∨ Disjoint A B' ∨ Disjoint B A' ∨ Disjoint B B') →
        Disjoint (A ∩ B) (A' ∩ B') := fun {A A' B B'} h => Finset.disjoint_left.mpr fun v hv hv' => by
      obtain ⟨a1, a2⟩ := Finset.mem_inter.mp hv
      obtain ⟨a3, a4⟩ := Finset.mem_inter.mp hv'
      rcases h with h | h | h | h
      · exact Finset.disjoint_left.mp h a1 a3
      · exact Finset.disjoint_left.mp h a1 a4
      · exact Finset.disjoint_left.mp h a2 a3
      · exact Finset.disjoint_left.mp h a2 a4
    rcases x with ⟨c, d⟩ | ⟨c, U⟩ | ⟨U, d⟩ <;> rcases y with ⟨c', d'⟩ | ⟨c', U'⟩ | ⟨U', d'⟩ <;>
      simp only [Sc] <;> apply key
    · by_cases hc : c = c'
      · have hd : d ≠ d' := fun h => hxy (by rw [hc, h])
        exact Or.inr (Or.inr (Or.inr (B₂.dis _ _ hd)))
      · exact Or.inl (B₁.dis _ _ hc)
    · exact Or.inr (Or.inr (Or.inr (d1 U' d).symm))
    · exact Or.inl (d2 U' c).symm
    · exact Or.inr (Or.inr (Or.inr (d1 U d')))
    · by_cases hc : c = c'
      · have hU : U.val ≠ U'.val := fun h => hxy (by rw [hc, Lb.ext h])
        exact Or.inr (Or.inr (Or.inr (h₂ U.mem U'.mem hU)))
      · exact Or.inl (B₁.dis _ _ hc)
    · exact Or.inl (d2 U' c).symm
    · exact Or.inl (d2 U c')
    · exact Or.inl (d2 U c')
    · by_cases hc : d = d'
      · have hU : U.val ≠ U'.val := fun h => hxy (by rw [hc, Lb.ext h])
        exact Or.inl (h₁ U.mem U'.mem hU)
      · exact Or.inr (Or.inr (Or.inr (B₂.dis _ _ hc)))
  mass := by
    refine le_trans (Nat.cast_le.mpr ?_) hfar
    set P := Finset.univ.filter fun x : Fin l₁ × Fin l₂ => (85 / 100 : ℝ) * s ≤ ((C₁ x.1 ∩ C₂ x.2).card : ℝ) with hP
    have hne : ∀ x ∈ P, (C₁ x.1 ∩ C₂ x.2).Nonempty := fun x hx => by
      have h1 := (Finset.mem_filter.mp hx).2
      refine Finset.card_pos.mp ?_
      have : (0 : ℝ) < ((C₁ x.1 ∩ C₂ x.2).card : ℝ) := by linarith
      exact_mod_cast this
    have hinj : Set.InjOn (fun x : Fin l₁ × Fin l₂ => (C₁ x.1, C₂ x.2)) (P : Set (Fin l₁ × Fin l₂)) := by
      rintro ⟨c, d⟩ hx ⟨c', d'⟩ _ h
      obtain ⟨e1, e2⟩ := Prod.ext_iff.mp h
      simp only at e1 e2
      obtain ⟨v, hv⟩ := hne _ (Finset.mem_coe.mp hx)
      obtain ⟨v1, v2⟩ := Finset.mem_inter.mp hv
      have g1 : c = c' := by
        by_contra hc; exact Finset.disjoint_left.mp (B₁.dis c c' hc) v1 (e1 ▸ v1)
      have g2 : d = d' := by
        by_contra hc; exact Finset.disjoint_left.mp (B₂.dis d d' hc) v2 (e2 ▸ v2)
      rw [g1, g2]
    have e : lmass (μ₁ := Lb M₁) (μ₂ := Lb M₂) s (fun x => (Sc M₁ M₂ C₁ C₂ x).card)
        = ∑ x ∈ P, (C₁ x.1 ∩ C₂ x.2).card := by
      unfold lmass; rw [hP, Finset.sum_filter]; rfl
    rw [e]
    unfold bm
    rw [← Finset.sum_product']
    set F : Finset (Fin n) × Finset (Fin n) → ℕ := fun y =>
      if (85 / 100 : ℝ) * s ≤ ((y.1 ∩ y.2).card : ℝ) then (y.1 ∩ y.2).card else 0 with hF
    calc ∑ x ∈ P, (C₁ x.1 ∩ C₂ x.2).card = ∑ x ∈ P, F (C₁ x.1, C₂ x.2) :=
          Finset.sum_congr rfl fun x hx => (ite_eq_left (Finset.mem_filter.mp hx).2).symm
      _ = ∑ y ∈ P.image fun x => (C₁ x.1, C₂ x.2), F y := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset fun y hy => by
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_product.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  row c := by
    change ∑ d, (C₁ c ∩ C₂ d).card ≤ (C₁ c).card
    exact sum_card_le (fun d => Finset.inter_subset_left) fun d d' h =>
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (B₂.dis d d' h))

/-! ### Part 2: Common pairs -/

theorem card_inter_cE {l : ℕ} {g : Fin l → Finset (Fin n)} (hg : ∀ c d, c ≠ d → Disjoint (g c) (g d))
    (W : Finset (Fin n)) : (indepEdges W ∩ coloringEdges g).card = ∑ d, (W ∩ g d).card.choose 2 := by
  have h1 : indepEdges W ∩ coloringEdges g = Finset.univ.biUnion fun d => indepEdges (W ∩ g d) := by
    rw [coloringEdges, Finset.inter_biUnion]
    exact Finset.biUnion_congr rfl fun d _ => iE_inter _ _
  rw [h1, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun d _ => card_indepEdges _
  · intro c _ d _ hne
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    induction e using Sym2.ind with
    | _ u v =>
      exact Finset.disjoint_left.mp (hg c d hne) (Finset.mem_inter.mp (mem_iE.mp he1).2.1).2
        (Finset.mem_inter.mp (mem_iE.mp he2).2.1).2

theorem card_cE_inter {l : ℕ} {g : Fin l → Finset (Fin n)} (hg : ∀ c d, c ≠ d → Disjoint (g c) (g d))
    (X : Finset (Sym2 (Fin n))) : (coloringEdges g ∩ X).card = ∑ c, (indepEdges (g c) ∩ X).card := by
  rw [coloringEdges, Finset.biUnion_inter, Finset.card_biUnion]
  intro c _ d _ hne
  refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
  have h1 := (Finset.mem_inter.mp he1).1
  have h2 := (Finset.mem_inter.mp he2).1
  induction e using Sym2.ind with
  | _ u v => exact Finset.disjoint_left.mp (hg c d hne) (mem_iE.mp h1).2.1 (mem_iE.mp h2).2.1

/-- `Ξ`: the number of doubly forced pairs, as in (168). -/
noncomputable def Xi (M₁ M₂ : Finset (Finset (Fin n))) (U₁ U₂ : Finset (Sym2 (Fin n))) : ℕ :=
  (U₁ ∩ U₂).card + ((U₁ ∩ matchingEdges M₂).card + (U₂ ∩ matchingEdges M₁).card)

theorem xi_eq {M₁ M₂ : Finset (Finset (Fin n))} (h₁ : (M₁ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (h₂ : (M₂ : Set (Finset (Fin n))).PairwiseDisjoint id) {V₁ V₂ : Finset (Fin n)} {C₁ : Fin l₁ → Finset (Fin n)}
    {C₂ : Fin l₂ → Finset (Fin n)} (B₁ : Blk V₁ C₁) (B₂ : Blk V₂ C₂) :
    ∑ x, (Sc M₁ M₂ C₁ C₂ x).card.choose 2 = Xi M₁ M₂ (coloringEdges C₁) (coloringEdges C₂) := by
  unfold Xi
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  · rw [card_cE_inter B₁.dis, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => (card_inter_cE B₂.dis (C₁ c)).symm
  · congr 1
    · rw [card_cE_inter B₁.dis, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [card_inter_mE h₂]
      exact sum_Lb M₂ fun U => (C₁ c ∩ U).card.choose 2
    · rw [card_cE_inter B₂.dis, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [card_inter_mE h₁]
      rw [← sum_Lb M₁ fun U => (C₂ d ∩ U).card.choose 2]
      exact Finset.sum_congr rfl fun U _ => by simp only [Sc]; rw [Finset.inter_comm]

/-! ### Part 3: Two rows with tilts and events -/

namespace SZ

variable {n k : ℕ} {p : ℝ} {M₁ M₂ : Finset (Finset (Fin n))} {f₁ : Fin (k - M₁.card) → Finset (Fin n)}
  {f₂ : Fin (k - M₂.card) → Finset (Fin n)}

/-- The artificial reciprocal with the tilts of the cross incidences. -/
noncomputable def JJ (n k : ℕ) (p : ℝ) (E : Finset (Sym2 (Fin n))) (B : ℝ) (T : Finset (Sym2 (Fin n)))
    (θ₁ θ₂ : ℝ) (U₁ U₂ : Finset (Sym2 (Fin n))) : ℝ :=
  Ka n k p E B 2 (U₁ ∪ U₂) * θ₁ ^ (U₁ ∩ T).card * θ₂ ^ (U₂ ∩ T).card

/-- Average of `JJ` over independent bits. -/
noncomputable def Jb (n k : ℕ) (p : ℝ) (E : Finset (Sym2 (Fin n))) (B : ℝ) (T : Finset (Sym2 (Fin n)))
    (θ₁ θ₂ : ℝ) (r₁ r₂ : Sym2 (Fin n) → ℝ) : ℝ :=
  prodExp (edgePairs n) r₁ (fun b₁ => prodExp (edgePairs n) r₂ (fun b₂ => JJ n k p E B T θ₁ θ₂ b₁ b₂))

theorem ka_tilt (S : SZ n k p) (E : Finset (Sym2 (Fin n))) {B : ℝ} (hB : 0 < B) (U T : Finset (Sym2 (Fin n)))
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    MixedHyp (fun X => Ka n k p E B 2 (X ∪ U) * θ ^ (X ∩ T).card) (twt (hw n k p E) T θ) 10 := by
  have h := mixed_mul ((S.Ka_mixed E hB one_le_two le_rfl).union_right U) T h0 h1
  norm_num at h
  convert h

theorem rate_prob (S : SZ n k p) {M : Finset (Finset (Fin n))} {f : Fin (k - M.card) → Finset (Fin n)}
    (H : ColF n k p M f) : Prob01 (edgePairs n) (rate (Vm M) (mg (Vm M) f)) := fun e _ =>
  ⟨(S.rate_le H e).1, (S.rate_le H e).2.trans (by linarith [S.rr_facts.2.1])⟩

/-- **Two rows.** Two events, each depending on at most `n^{0.1}` names of its row, are nearly independent of
the tilted reciprocal. -/
theorem two_events (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (hP : Pass n k p E)
    (H₁ : ColF n k p M₁ f₁) (H₂ : ColF n k p M₂ f₂) {B : ℝ} (hB : 0 < B) (T : Finset (Sym2 (Fin n))) {θ₁ θ₂ : ℝ}
    (h10 : 0 < θ₁) (h11 : θ₁ ≤ 1) (h12 : 1 - θ₁ ≤ rr n) (h20 : 0 < θ₂) (h21 : θ₂ ≤ 1) (h22 : 1 - θ₂ ≤ rr n)
    {X₁ X₂ : Finset (Fin n)} (hX₁ : (X₁.card : ℝ) ≤ Real.exp (1 / 10 * v3L n))
    (hX₂ : (X₂.card : ℝ) ≤ Real.exp (1 / 10 * v3L n)) {g₁ : Equiv.Perm (Nm (Vm M₁)) → ℝ}
    {g₂ : Equiv.Perm (Nm (Vm M₂)) → ℝ} (hg₁ : ∀ π, 0 ≤ g₁ π) (hg₂ : ∀ π, 0 ≤ g₂ π)
    (hm₁ : ∀ π π' : Equiv.Perm (Nm (Vm M₁)), (∀ x, x.val ∈ X₁ → π x = π' x) → g₁ π = g₁ π')
    (hm₂ : ∀ π π' : Equiv.Perm (Nm (Vm M₂)), (∀ x, x.val ∈ X₂ → π x = π' x) → g₂ π = g₂ π') :
    pavg ∅ (fun π₁ => pavg ∅ (fun π₂ => g₁ π₁ * g₂ π₂
        * JJ n k p E B T θ₁ θ₂ (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂))))
      ≤ (1 + Real.exp (-(2 / 10) * v3L n)) ^ 2 * (pavg ∅ g₁ * pavg ∅ g₂)
        * Jb n k p E B T θ₁ θ₂ (rate (Vm M₁) (mg (Vm M₁) f₁)) (rate (Vm M₂) (mg (Vm M₂) f₂)) := by
  set δ := 1 + Real.exp (-(2 / 10) * v3L n) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set r₁ := rate (Vm M₁) (mg (Vm M₁) f₁)
  set r₂ := rate (Vm M₂) (mg (Vm M₂) f₂)
  have p1 := S.rate_prob H₁
  have p2 := S.rate_prob H₂
  have hG₂ : 0 ≤ pavg ∅ g₂ := pavg_nonneg fun π _ => hg₂ π
  have htw : ∀ {θ : ℝ}, θ ≤ 1 → 1 - θ ≤ rr n → ∀ e, twt (hw n k p E) T θ e ≤ hw n k p E e + rr n :=
    fun hθ hθ' e => (twt_le hθ (fun e => (S.hw_mem E e).1) e).trans (by linarith)
  -- the second row
  have s1 : ∀ π₁ : Equiv.Perm (Nm (Vm M₁)), pavg ∅ (fun π₂ => g₁ π₁ * g₂ π₂
        * JJ n k p E B T θ₁ θ₂ (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂)))
      ≤ δ * pavg ∅ g₂ * (g₁ π₁ * prodExp (edgePairs n) r₂
        (fun b₂ => JJ n k p E B T θ₁ θ₂ (coloringEdges (Cl f₁ π₁)) b₂)) := by
    intro π₁
    set U₁ := coloringEdges (Cl f₁ π₁)
    have R := (S.one_row hE hP H₂ (htw h21 h22) (S.ka_tilt E hB U₁ T h20 h21) (by norm_num)).hi X₂ g₂ hX₂ hg₂ hm₂
    have hc : 0 ≤ g₁ π₁ * θ₁ ^ (U₁ ∩ T).card := mul_nonneg (hg₁ _) (by positivity)
    have e1 : (fun π₂ : Equiv.Perm (Nm (Vm M₂)) => g₁ π₁ * g₂ π₂ * JJ n k p E B T θ₁ θ₂ U₁ (coloringEdges (Cl f₂ π₂)))
        = fun π₂ => (g₁ π₁ * θ₁ ^ (U₁ ∩ T).card) * (g₂ π₂ * (Ka n k p E B 2 (coloringEdges (Cl f₂ π₂) ∪ U₁)
          * θ₂ ^ (coloringEdges (Cl f₂ π₂) ∩ T).card)) := by
      funext π₂; unfold JJ; rw [Finset.union_comm U₁]; ring
    have e2 : prodExp (edgePairs n) r₂ (fun b₂ => JJ n k p E B T θ₁ θ₂ U₁ b₂)
        = θ₁ ^ (U₁ ∩ T).card * prodExp (edgePairs n) r₂ (fun b₂ => Ka n k p E B 2 (b₂ ∪ U₁) * θ₂ ^ (b₂ ∩ T).card) := by
      rw [← pe_mul]; exact pe_congr fun b₂ _ => by unfold JJ; rw [Finset.union_comm U₁]; ring
    rw [e1, pavg_const_mul, e2]
    refine (mul_le_mul_of_nonneg_left R hc).trans (le_of_eq ?_)
    ring
  refine (pavg_mono fun π₁ _ => s1 π₁).trans ?_
  rw [pavg_const_mul]
  -- the first row
  have e3 : (fun π₁ : Equiv.Perm (Nm (Vm M₁)) => g₁ π₁ * prodExp (edgePairs n) r₂
        (fun b₂ => JJ n k p E B T θ₁ θ₂ (coloringEdges (Cl f₁ π₁)) b₂))
      = fun π₁ => prodExp (edgePairs n) r₂ (fun b₂ => θ₂ ^ (b₂ ∩ T).card * (g₁ π₁
        * (Ka n k p E B 2 (coloringEdges (Cl f₁ π₁) ∪ b₂) * θ₁ ^ (coloringEdges (Cl f₁ π₁) ∩ T).card))) := by
    funext π₁; rw [← pe_mul]; exact pe_congr fun b₂ _ => by unfold JJ; ring
  rw [e3, pavg_pe]
  have s2 : prodExp (edgePairs n) r₂ (fun b₂ => pavg ∅ (fun π₁ : Equiv.Perm (Nm (Vm M₁)) =>
        θ₂ ^ (b₂ ∩ T).card * (g₁ π₁ * (Ka n k p E B 2 (coloringEdges (Cl f₁ π₁) ∪ b₂)
          * θ₁ ^ (coloringEdges (Cl f₁ π₁) ∩ T).card))))
      ≤ prodExp (edgePairs n) r₂ (fun b₂ => (δ * pavg ∅ g₁) * prodExp (edgePairs n) r₁
          (fun b₁ => JJ n k p E B T θ₁ θ₂ b₁ b₂)) := by
    refine pe_mono p2 fun b₂ _ => ?_
    rw [pavg_const_mul]
    have R := (S.one_row hE hP H₁ (htw h11 h12) (S.ka_tilt E hB b₂ T h10 h11) (by norm_num)).hi X₁ g₁ hX₁ hg₁ hm₁
    refine (mul_le_mul_of_nonneg_left R (by positivity : (0 : ℝ) ≤ θ₂ ^ (b₂ ∩ T).card)).trans (le_of_eq ?_)
    have e4 : prodExp (edgePairs n) r₁ (fun b₁ => JJ n k p E B T θ₁ θ₂ b₁ b₂)
        = θ₂ ^ (b₂ ∩ T).card * prodExp (edgePairs n) r₁ (fun b₁ => Ka n k p E B 2 (b₁ ∪ b₂) * θ₁ ^ (b₁ ∩ T).card) := by
      rw [← pe_mul]; exact pe_congr fun b₁ _ => by unfold JJ; ring
    rw [e4]; ring
  rw [pe_mul, pe_comm] at s2
  refine (mul_le_mul_of_nonneg_left s2 (mul_nonneg hδ0 hG₂)).trans (le_of_eq ?_)
  unfold Jb; ring

end SZ

end ChiGnpE2E.Corr
