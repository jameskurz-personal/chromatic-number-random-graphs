module

public import ChiGnpE2E.V3PairNear
public import ChiGnpE2E.V3PairFar
import Mathlib.Tactic

/-!
# The second moment over all pairs of removed families

The sum over pairs `(S₁, g₁), (S₂, g₂)`, where `S₁, S₂` are `r`-subsets of a
disjoint family `F` and `g₁, g₂` colour the remaining vertices.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

variable {n l : ℕ}

/-- The vertices left after removing the sets in `S`. -/
def v3Rest (S : Finset (Finset (Fin n))) : Finset (Fin n) := univ \ S.biUnion id

theorem mem_v3Rest {S : Finset (Finset (Fin n))} {x : Fin n} : x ∈ v3Rest S ↔ ∀ L ∈ S, x ∉ L := by
  simp [v3Rest]

theorem v3_family_union_card {F S : Finset (Finset (Fin n))} {a : ℕ} (hS : S ⊆ F)
    (hF : ∀ L ∈ F, L.card = a) (hd : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id) :
    (S.biUnion id).card = S.card * a := by
  rw [card_biUnion (fun L hL L' hL' h => hd (hS hL) (hS hL') h)]
  exact sum_const_nat fun L hL => hF L (hS hL)

theorem v3Rest_card {F S : Finset (Finset (Fin n))} {a : ℕ} (hS : S ⊆ F)
    (hF : ∀ L ∈ F, L.card = a) (hd : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id) :
    (v3Rest S).card = n - a * S.card := by
  unfold v3Rest
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, v3_family_union_card hS hF hd, mul_comm]

/-- Vertices of the second core not in the first. -/
theorem v3Rest_diff_card {F S₁ S₂ : Finset (Finset (Fin n))} {a : ℕ} (h₁ : S₁ ⊆ F) (h₂ : S₂ ⊆ F)
    (hF : ∀ L ∈ F, L.card = a) (hd : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id) :
    (v3Rest S₂ \ (v3Rest S₁ ∩ v3Rest S₂)).card = (S₁ \ S₂).card * a := by
  rw [← v3_family_union_card (Finset.sdiff_subset.trans h₁) hF hd]
  congr 1
  ext x
  simp only [Finset.mem_sdiff, mem_inter, mem_v3Rest, mem_biUnion, id]
  constructor
  · rintro ⟨h2, h⟩
    have h3 : ¬ ∀ L ∈ S₁, x ∉ L := fun h1 => h ⟨h1, h2⟩
    push Not at h3
    obtain ⟨L, hL, hx⟩ := h3
    exact ⟨L, ⟨hL, fun hL' => h2 L hL' hx⟩, hx⟩
  · rintro ⟨L, ⟨hL, hL'⟩, hx⟩
    refine ⟨fun L₂ hL₂ hx₂ => ?_, fun h => h.1 L hL hx⟩
    have hne : L ≠ L₂ := fun h => hL' (h ▸ hL₂)
    exact Finset.disjoint_left.mp (hd (h₁ hL) (h₂ hL₂) hne) hx hx₂

/-- Conditional probability that `d` new pairs are absent. -/
theorem v3_choose_step_pow {U M x : ℕ} (hx : x ≤ U) (hU : 0 < U) : ∀ d : ℕ, M + d ≤ x →
    ((x - d).choose M : ℝ) / (x.choose M : ℝ) ≤ (1 - (M : ℝ) / U) ^ d := by
  intro d
  induction d with
  | zero =>
    intro h
    simp [div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos (show M ≤ x by omega)).ne' : (x.choose M : ℝ) ≠ 0)]
  | succ d ih =>
    intro hd
    obtain ⟨y, hy⟩ : ∃ y, x - d = y + 1 := ⟨x - d - 1, by omega⟩
    have hih := ih (by omega)
    rw [hy] at hih
    rw [show x - (d + 1) = y by omega, pow_succ]
    have e := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq y M)
    push_cast [Nat.cast_sub (show M ≤ y + 1 by omega)] at e
    have hy0 : (0 : ℝ) < y + 1 := by positivity
    have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
    have g1 : (y.choose M : ℝ) = (y + 1).choose M * (((y : ℝ) + 1 - M) / (y + 1)) := by
      rw [← mul_div_assoc, eq_div_iff hy0.ne']; exact e
    have hyU : (y : ℝ) + 1 ≤ U := by exact_mod_cast (show y + 1 ≤ U by omega)
    have hMy : (M : ℝ) ≤ y := by exact_mod_cast (show M ≤ y by omega)
    have h1 : ((y : ℝ) + 1 - M) / (y + 1) ≤ 1 - (M : ℝ) / U := by
      rw [sub_div, div_self hy0.ne']
      exact sub_le_sub_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hy0 hyU) _
    rw [g1, mul_div_right_comm]
    exact mul_le_mul hih h1 (div_nonneg (by linarith) hy0.le)
      (pow_nonneg (sub_nonneg.mpr ((div_le_one hU0).mpr (by linarith))) _)

/-- The pair ratio in terms of new pairs. -/
theorem v3PairRatio_le_new {U M G C : ℕ} (hC : C ≤ G) (hU : M + (G + G) ≤ U) (hU0 : 0 < U) :
    v3PairRatio U M G G C ≤ (1 - (M : ℝ) / U) ^ (G - C) * ((U.choose M : ℝ) / ((U - G).choose M : ℝ)) := by
  unfold v3PairRatio
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h := v3_choose_step_pow (U := U) (M := M) (x := U - G) (Nat.sub_le _ _) hU0 (G - C) (by omega)
  rwa [show U - G - (G - C) = U - (G + G - C) by omega] at h

/-- Families that differ from `S₁` are heavily penalized. -/
theorem v3_family_penalty {α : Type*} [DecidableEq α] (F S₁ : Finset α) (r : ℕ) (hS₁ : S₁ ∈ F.powersetCard r)
    {z w : ℝ} (hw : 0 ≤ w) (hz0 : 0 ≤ z) (hz : z ≤ w ^ 2) :
    ∑ S₂ ∈ F.powersetCard r, z ^ (S₁ \ S₂).card ≤ (1 + w) ^ F.card := by
  obtain ⟨h1, h1c⟩ := mem_powersetCard.mp hS₁
  have hstep : ∀ S₂ ∈ F.powersetCard r, z ^ (S₁ \ S₂).card ≤ w ^ (symmDiff S₁ S₂).card := by
    intro S₂ hS₂
    have h2c := (mem_powersetCard.mp hS₂).2
    have e1 := card_sdiff_add_card_inter S₁ S₂
    have e2 := card_sdiff_add_card_inter S₂ S₁
    rw [inter_comm] at e2
    have e3 : (symmDiff S₁ S₂).card = 2 * (S₁ \ S₂).card := by
      rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]; omega
    rw [e3, pow_mul]
    exact pow_le_pow_left₀ hz0 hz _
  refine (sum_le_sum hstep).trans ?_
  rw [← sum_image (s := F.powersetCard r) (g := fun S₂ => symmDiff S₁ S₂) (f := fun D => w ^ D.card)
    (fun _ _ _ _ h => symmDiff_right_injective S₁ h)]
  refine (sum_le_sum_of_subset_of_nonneg (t := F.powerset) ?_ (fun _ _ _ => pow_nonneg hw _)).trans_eq ?_
  · intro D hD
    obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hD
    refine mem_powerset.mpr fun x hx => ?_
    rcases Finset.mem_symmDiff.mp hx with h | h
    · exact h1 h.1
    · exact (mem_powersetCard.mp hS₂).1 h.1
  · have h := Finset.sum_pow_mul_eq_add_pow w 1 F
    simp only [one_pow, mul_one] at h
    rw [h, add_comm]

/-- The complete pair sum. `B` bounds the far pairs on every core and `E` the near pairs. -/
theorem v3_pair_sum {F : Finset (Finset (Fin n))} {a r : ℕ} {b : Fin l → ℕ}
    (hF : ∀ L ∈ F, L.card = a) (hd : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id) (i₀ : Fin l)
    (A : Finset (Finset (Fin n)) → Finset (Fin n → Option (Fin l)))
    (hA : ∀ S ∈ F.powersetCard r, A S ⊆ v3PC (v3Rest S) b)
    (hA2 : ∀ S ∈ F.powersetCard r, ∀ g ∈ A S, ∀ i, (v3Cls g i ∩ F.biUnion id).card ≤ 2)
    {U M m₂ G N : ℕ} {B E w q : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) (hw : 0 ≤ w) (hl : 3 ≤ l)
    (hzw : (3 / (l : ℝ)) ^ a ≤ w ^ 2)
    (hN : ∀ S ∈ F.powersetCard r, (v3PC (v3Rest S) b).card = N)
    (hG : ∑ i, (b i).choose 2 = G) (hU : M + (G + G) ≤ U) (hU0 : 0 < U)
    (hq : ∀ d : ℕ, (1 - (M : ℝ) / U) ^ d = Real.exp (-q * d))
    (hfar : ∀ S₁ ∈ F.powersetCard r, ∀ S₂ ∈ F.powersetCard r, ∀ g₁ ∈ A S₁,
      let Y := v3Rest S₁ ∩ v3Rest S₂
      let σ := v3Pull Y i₀ (v3Off (v3Rest S₁ \ Y) g₁)
      ∀ c : Fin l → ℕ, (∀ i, c i ≤ b i) → (∀ i, b i ≤ c i + 2) → ∀ τ₀ ∈ mapsWithProfile (n := Y.card) c,
      (∑ τ ∈ mapsWithProfile (n := Y.card) c,
        if (v3LargeMass m₂ σ τ : ℝ) ≤ (1 - Real.exp (-100)) * (Y.card : ℝ)
        then v3PairRatio U M (monoEdges σ).card (monoEdges τ₀).card (overlapBadEdges σ τ)
        else 0) / ((mapsWithProfile (n := Y.card) c).card : ℝ) ≤ B)
    (hnear : ∀ S₁ ∈ F.powersetCard r, ∀ S₂ ∈ F.powersetCard r, ∀ g₁ ∈ A S₁,
      let Y := v3Rest S₁ ∩ v3Rest S₂
      let σ := v3Pull Y i₀ (v3Off (v3Rest S₁ \ Y) g₁)
      ∀ A' ⊆ A S₂, (∀ g₂ ∈ A', (1 - Real.exp (-100)) * (Y.card : ℝ) <
        (v3LargeMass m₂ σ (v3Pull Y i₀ (v3Off (v3Rest S₂ \ Y) g₂)) : ℝ)) →
      ∑ g₂ ∈ A', Real.exp (-q * ((v3PMono g₂ \ v3PMono g₁).card : ℝ)) ≤
        E * (3 / (l : ℝ)) ^ (v3Rest S₂ \ Y).card) :
    ∑ S₁ ∈ F.powersetCard r, ∑ g₁ ∈ A S₁, ∑ S₂ ∈ F.powersetCard r, ∑ g₂ ∈ A S₂,
        v3PairRatio U M G G (v3PMono g₁ ∩ v3PMono g₂).card ≤
      (∑ S₁ ∈ F.powersetCard r, ((A S₁).card : ℝ)) *
        ((F.powersetCard r).card * (N * B) +
          E * (1 + w) ^ F.card * ((U.choose M : ℝ) / ((U - G).choose M : ℝ))) := by
  have hl0 : 0 < (l : ℝ) := by positivity
  rw [sum_mul]
  refine sum_le_sum fun S₁ hS₁ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun g₁ hg₁ => ?_
  obtain ⟨hs1, _⟩ := mem_powersetCard.mp hS₁
  have hg₁' := hA S₁ hS₁ hg₁
  have h₁ := (mem_v3PC.mp hg₁').1
  have hG₁ : (v3PMono g₁).card = G := (v3PMono_card hg₁').trans hG
  set PP := (U.choose M : ℝ) / ((U - G).choose M : ℝ)
  have hPP : 0 ≤ PP := by unfold PP; positivity
  have hone : ∀ S₂ ∈ F.powersetCard r, ∑ g₂ ∈ A S₂, v3PairRatio U M G G (v3PMono g₁ ∩ v3PMono g₂).card ≤
      N * B + E * ((3 / (l : ℝ)) ^ a) ^ (S₁ \ S₂).card * PP := by
    intro S₂ hS₂
    obtain ⟨hs2, _⟩ := mem_powersetCard.mp hS₂
    let Y := v3Rest S₁ ∩ v3Rest S₂
    let near : (Fin n → Option (Fin l)) → Prop := fun g₂ => (1 - Real.exp (-100)) * (Y.card : ℝ) <
      (v3LargeMass m₂ (v3Pull Y i₀ (v3Off (v3Rest S₁ \ Y) g₁)) (v3Pull Y i₀ (v3Off (v3Rest S₂ \ Y) g₂)) : ℝ)
    rw [← sum_filter_add_sum_filter_not (A S₂) near, add_comm]
    apply add_le_add
    · have hfp := v3_far_pairs (X₂ := v3Rest S₂) (Y := Y) (b := b) h₁ rfl i₀ (U := U) (M := M) (m₂ := m₂) (d := 2) hB hG₁ hG hU
        (hfar S₁ hS₁ S₂ hS₂ g₁ hg₁)
      rw [hN S₂ hS₂] at hfp
      refine le_trans ?_ hfp
      refine le_trans (sum_le_sum fun g₂ hg₂ => ?_) (sum_le_sum_of_subset_of_nonneg
        (s := (A S₂).filter (fun g₂ => ¬ near g₂)) (f := fun g₂ =>
          (if (v3LargeMass m₂ (v3Pull Y i₀ (v3Off (v3Rest S₁ \ Y) g₁)) (v3Pull Y i₀ (v3Off (v3Rest S₂ \ Y) g₂)) : ℝ) ≤
            (1 - Real.exp (-100)) * (Y.card : ℝ)
          then v3PairRatio U M G G (v3PMono g₁ ∩ v3PMono g₂).card else 0)) ?_ ?_)
      · rw [ite_eq_left (not_lt.mp (mem_filter.mp hg₂).2)]
      · intro g₂ hg₂
        have hgA := (mem_filter.mp hg₂).1
        refine mem_filter.mpr ⟨hA S₂ hS₂ hgA, fun i => (card_le_card ?_).trans (hA2 S₂ hS₂ g₂ hgA i)⟩
        rw [v3Off_cls]
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
        refine mem_inter.mpr ⟨hx1, ?_⟩
        have hxX := v3Cls_subset (hA S₂ hS₂ hgA) i hx1
        have hx3 : x ∉ v3Rest S₁ := fun h => hx2 (mem_inter.mpr ⟨h, hxX⟩)
        rw [mem_v3Rest] at hx3
        push Not at hx3
        obtain ⟨L, hL, hxL⟩ := hx3
        exact mem_biUnion.mpr ⟨L, hs1 hL, hxL⟩
      · intro g₂ _ _
        split_ifs
        · exact v3PairRatio_nonneg _ _ _ _ _
        · exact le_rfl
    · have hnp := hnear S₁ hS₁ S₂ hS₂ g₁ hg₁ ((A S₂).filter near) (filter_subset _ _)
        (fun g₂ hg₂ => (mem_filter.mp hg₂).2)
      rw [v3Rest_diff_card hs1 hs2 hF hd, mul_comm (S₁ \ S₂).card a, pow_mul] at hnp
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hnp hPP)
      rw [sum_mul]
      refine sum_le_sum fun g₂ hg₂ => ?_
      have hG₂ : (v3PMono g₂).card = G := (v3PMono_card (hA S₂ hS₂ (mem_filter.mp hg₂).1)).trans hG
      have hCG : (v3PMono g₁ ∩ v3PMono g₂).card ≤ G := hG₁ ▸ card_le_card inter_subset_left
      refine (v3PairRatio_le_new hCG hU hU0).trans_eq ?_
      rw [hq]
      congr 4
      have := card_sdiff_add_card_inter (v3PMono g₂) (v3PMono g₁)
      rw [inter_comm, hG₂] at this
      omega
  refine (sum_le_sum hone).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (v3_family_penalty F S₁ r hS₁ hw (by positivity) hzw) hE) hPP

end ChiGnpE2E
