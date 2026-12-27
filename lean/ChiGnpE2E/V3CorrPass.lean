module

public import ChiGnpE2E.V3CorrOverlap
import Mathlib.Tactic

/-!
# Passing Graphs (`V3CorrPass`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The monotone tests (159) of Paper 13 v4, in the form used in Lean: `Pass E` holds if
`𝒞(E) ≤ e^{1.01 L}` and `𝒟_v(E) ≤ e^{0.6 L}` for all `v`. A graph with independent pairs of density at
least `p`, except that the pairs inside the sets of a fixed disjoint family are absent, fails with
probability at most `e^{-0.004 L}` (`fail_prob`). This covers the base graphs and also every planted
graph, so no conditioning on a strong base graph is needed.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- Upper bound `ρ = L⁵ / n` for all deletion rates. -/
noncomputable def rr (n : ℕ) : ℝ := v3L n ^ 5 / n

/-- `𝒞(E)`: total price, with a factor `ρ` for every edge beyond the second. -/
noncomputable def CC (n k : ℕ) (p : ℝ) (E : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ W ∈ labels n (v3ACut n p), price n k p W.card * rr n ^ ((E ∩ indepEdges W).card - 2)

/-- `𝒟_v(E)`: total price of the labels at `v` with at most one edge. -/
noncomputable def DD (n k : ℕ) (p : ℝ) (E : Finset (Sym2 (Fin n))) (v : Fin n) : ℝ :=
  ∑ W ∈ (labels n (v3ACut n p)).filter (fun W => v ∈ W ∧ (E ∩ indepEdges W).card ≤ 1), price n k p W.card

/-- The graph with edge set `E` passes. -/
def Pass (n k : ℕ) (p : ℝ) (E : Finset (Sym2 (Fin n))) : Prop :=
  CC n k p E ≤ Real.exp (101 / 100 * v3L n) ∧ ∀ v, DD n k p E v ≤ Real.exp (6 / 10 * v3L n)

/-- A disjoint family of sets of size at most `a`. -/
structure Fam (n : ℕ) (p : ℝ) (𝒜 : Finset (Finset (Fin n))) : Prop where
  dis : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id
  size : ∀ A ∈ 𝒜, A.card ≤ v3ACut n p
  card : 𝒜.card ≤ n

/-- Densities that vanish inside the sets of `𝒜` and are at least `p` elsewhere. -/
def PlD {n : ℕ} (p : ℝ) (𝒜 : Finset (Finset (Fin n))) (r : Sym2 (Fin n) → ℝ) : Prop :=
  ∀ e ∈ edgePairs n, (e ∈ matchingEdges 𝒜 → r e = 0) ∧ (e ∉ matchingEdges 𝒜 → p ≤ r e ∧ r e ≤ 1 / 2)

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem rr_facts (S : SZ n k p) : 0 < rr n ∧ rr n ≤ 1 ∧ rr n ≤ Real.exp (-(999 / 1000) * v3L n) := by
  have hn := S.n_pos
  have hL := S.L_pos
  have h1 : rr n ≤ Real.exp (-(999 / 1000) * v3L n) := by
    unfold rr
    rw [div_eq_mul_inv, ← S.expn]
    calc _ ≤ Real.exp (v3L n / 10 ^ 20) * Real.exp (-v3L n) := by gcongr; exact S.Lpow (by norm_num)
      _ = Real.exp (v3L n / 10 ^ 20 + -v3L n) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  exact ⟨by unfold rr; positivity, h1.trans (Real.exp_le_one_iff.mpr (by linarith)), h1⟩

/-! ### Part 1: Prices against overlaps -/

theorem lab_of_mem {W : Finset (Fin n)} (h : W ∈ labels n (v3ACut n p)) : IsLab n p W.card := by
  rcases mem_labels.mp h with h | h | h <;> simp [IsLab, h]

theorem pr_nonneg (S : SZ n k p) {W : Finset (Fin n)} (h : W ∈ labels n (v3ACut n p)) :
    0 ≤ price n k p W.card := (S.price_bounds' (lab_of_mem h)).1

/-- Sums over labels, one size at a time. -/
theorem sum_lab_le (S : SZ n k p) (Q : Finset (Fin n) → Prop) [DecidablePred Q]
    (g : Finset (Fin n) → ℝ) {c : ℝ}
    (h : ∀ u, IsLab n p u → price n k p u * ∑ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard u).filter Q, g W
      ≤ c) :
    ∑ W ∈ (labels n (v3ACut n p)).filter Q, price n k p W.card * g W ≤ 3 * c := by
  rw [Finset.sum_filter, S.sum_labels]
  have h1 : ∀ u ∈ ({v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} : Finset ℕ),
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
        (if Q W then price n k p W.card * g W else 0) ≤ c := fun u hu => by
    refine le_trans (le_of_eq ?_) (h u hu)
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W hW => ?_
    rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).2]
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  obtain ⟨h2, h3, h4⟩ := S.sizes_ne
  rw [Finset.card_insert_of_notMem (by simp [h2, h3]), Finset.card_pair h4]
  norm_num

theorem split_all (Q : Finset (Fin n) → Prop) (u : ℕ) (𝒜 : Finset (Finset (Fin n)))
    {W : Finset (Fin n)} (_ : Q W) (hW : W.card = u) :
    (∀ A ∈ 𝒜, 4 * (W ∩ A).card ≤ 3 * u) ∨ (∃ A ∈ 𝒜, 3 * u < 4 * (W ∩ A).card ∧ (W ∩ A).card + 1 ≤ u) ∨
      ∃ A ∈ 𝒜, W ⊆ A := by
  by_cases h : ∀ A ∈ 𝒜, 4 * (W ∩ A).card ≤ 3 * u
  · exact Or.inl h
  · push Not at h
    obtain ⟨A, hA, h⟩ := h
    by_cases h2 : W ⊆ A
    · exact Or.inr (Or.inr ⟨A, hA, h2⟩)
    · refine Or.inr (Or.inl ⟨A, hA, h, ?_⟩)
      have : (W ∩ A).card < W.card := Finset.card_lt_card
        ⟨Finset.inter_subset_left, fun h3 => h2 fun x hx => (Finset.mem_inter.mp (h3 hx)).2⟩
      omega

theorem price_small (S : SZ n k p) {u : ℕ} (hu : IsLab n p u) :
    price n k p u * (18 * u * v3Mu n p u) ≤ Real.exp (1002 / 1000 * v3L n + 1 / 10 ^ 10 * v3L n) := by
  obtain ⟨h1, -, h3⟩ := S.price_bounds' hu
  have h4 : (18 * u : ℝ) ≤ Real.exp (1 / 10 ^ 10 * v3L n) := by
    have h5 : (u : ℝ) ≤ v3ACut n p := by exact_mod_cast (S.lab_loc hu).2.2.1
    have h6 : (18 : ℝ) ≤ v3ACut n p ^ 2 := by
      have : (10 : ℝ) ≤ v3ACut n p := by exact_mod_cast S.a_nat
      nlinarith
    calc (18 * u : ℝ) ≤ (v3ACut n p : ℝ) ^ 2 * v3ACut n p := by gcongr
      _ = (v3ACut n p : ℝ) ^ 3 := by ring
      _ ≤ _ := (S.apow (by norm_num)).trans (Real.exp_le_exp.mpr (by linarith [S.L_pos]))
  have hmu : 0 ≤ v3Mu n p u := by
    unfold v3Mu; have : 0 ≤ 1 - p := by linarith [S.hp1]
    positivity
  calc _ = (18 * u) * (v3Mu n p u * price n k p u) := by ring
    _ ≤ Real.exp (1 / 10 ^ 10 * v3L n) * (n * Real.exp (v3L n / 500)) := by gcongr
    _ = _ := by
        rw [show (n : ℝ) * Real.exp (v3L n / 500) = Real.exp (v3L n + v3L n / 500) by
          rw [Real.exp_add, S.exp_L], ← Real.exp_add]
        congr 1; ring

theorem L3_le (S : SZ n k p) : 3 * v3L n ≤ Real.exp (1 / 10 ^ 10 * v3L n) := by
  have h1 := S.Lpow (i := 2) (by norm_num)
  have h2 := S.hL
  refine le_trans (by nlinarith) (h1.trans (Real.exp_le_exp.mpr (by linarith)))

/-- `2 L`-type constants are absorbed: `c ≤ e^{x L}`. -/
theorem const_le (S : SZ n k p) {c x : ℝ} (hx : 1 / 10 ^ 10 ≤ x) (hc : c ≤ 10 ^ 40) :
    c ≤ Real.exp (x * v3L n) := by
  have h2 := S.hL
  have h3 : 1 / 10 ^ 10 * v3L n ≤ x * v3L n := by have := S.L_pos; gcongr
  linarith [Real.add_one_le_exp (x * v3L n)]

variable {𝒜 : Finset (Finset (Fin n))}

theorem ov_all (S : SZ n k p) (F : Fam n p 𝒜) :
    ∑ W ∈ labels n (v3ACut n p), price n k p W.card * avp p 𝒜 W ≤ Real.exp (1003 / 1000 * v3L n) := by
  have hL := S.L_pos
  have h0 := S.sum_lab_le (fun _ => True) (avp p 𝒜) (c := 3 * Real.exp (10021 / 10000 * v3L n)) ?_
  · rw [Finset.filter_true] at h0
    refine h0.trans ?_
    calc 3 * (3 * Real.exp (10021 / 10000 * v3L n)) = 9 * Real.exp (10021 / 10000 * v3L n) := by ring
      _ ≤ Real.exp (1 / 10 ^ 5 * v3L n) * Real.exp (10021 / 10000 * v3L n) := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = Real.exp (1 / 10 ^ 5 * v3L n + 10021 / 10000 * v3L n) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · intro u hu
    rw [Finset.filter_true]
    obtain ⟨p1, p2, p3⟩ := S.price_bounds' hu
    have hn0 : ∀ W, 0 ≤ avp p 𝒜 W := avp_nonneg S.hp1 𝒜
    set X := (Finset.univ : Finset (Fin n)).powersetCard u with hX
    have hsub : X ⊆ X.filter (fun W => (∀ A ∈ 𝒜, 4 * (W ∩ A).card ≤ 3 * u) ∧
          0 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2)
        ∪ (X.filter (fun W => ∃ A ∈ 𝒜, 3 * u < 4 * (W ∩ A).card ∧ (W ∩ A).card + 1 ≤ u)
          ∪ X.filter fun W => ∃ A ∈ 𝒜, W ⊆ A) := by
      intro W hW
      rcases split_all (fun _ => True) u 𝒜 trivial (Finset.mem_powersetCard.mp hW).2 with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hW, h, Nat.zero_le _⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hW, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hW, h⟩))
    have hun : ∀ (s t : Finset (Finset (Fin n))), ∑ W ∈ s ∪ t, avp p 𝒜 W
        ≤ ∑ W ∈ s, avp p 𝒜 W + ∑ W ∈ t, avp p 𝒜 W := fun s t => by
      have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := avp p 𝒜)
      linarith [Finset.sum_nonneg fun W (_ : W ∈ s ∩ t) => hn0 W]
    have b1 := S.small_sum hu F.dis F.size F.card (j := 0) (by norm_num)
    have b2 := S.large_sum hu F.dis F.size F.card (j := 1) le_rfl
    rw [ite_eq_left rfl] at b2
    have b3 : ∑ W ∈ X.filter (fun W => ∃ A ∈ 𝒜, W ⊆ A), avp p 𝒜 W
        ≤ Real.exp (v3L n + 1 / 10 ^ 10 * v3L n) := by
      have c1 : X.filter (fun W => ∃ A ∈ 𝒜, W ⊆ A) ⊆ 𝒜.biUnion fun A => A.powersetCard u := by
        intro W hW
        obtain ⟨h1, A, hA, h2⟩ := Finset.mem_filter.mp hW
        exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_powersetCard.mpr
          ⟨h2, (Finset.mem_powersetCard.mp h1).2⟩⟩
      have c2 : ∀ A ∈ 𝒜, (A.powersetCard u).card ≤ v3ACut n p ^ 2 := fun A hA => by
        rw [Finset.card_powersetCard]
        have h1 := F.size A hA
        have h2 := (S.lab_loc hu).2.2.2.1
        have ha := S.a_nat
        rcases Nat.lt_or_ge A.card u with h | h
        · rw [Nat.choose_eq_zero_of_lt h]; positivity
        · rw [← Nat.choose_symm h]
          calc A.card.choose (A.card - u) ≤ A.card ^ (A.card - u) := Nat.choose_le_pow _ _
            _ ≤ v3ACut n p ^ (A.card - u) := Nat.pow_le_pow_left h1 _
            _ ≤ v3ACut n p ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
      have c3 : (X.filter (fun W => ∃ A ∈ 𝒜, W ⊆ A)).card ≤ n * v3ACut n p ^ 2 :=
        (Finset.card_le_card c1).trans (Finset.card_biUnion_le.trans
          ((Finset.sum_le_card_nsmul _ _ _ c2).trans (by rw [smul_eq_mul]; gcongr; exact F.card)))
      calc _ ≤ ∑ _W ∈ X.filter (fun W => ∃ A ∈ 𝒜, W ⊆ A), (1 : ℝ) := Finset.sum_le_sum fun W _ =>
            pow_le_one₀ (by linarith [S.hp1]) (by linarith [S.hp0])
        _ = ((X.filter (fun W => ∃ A ∈ 𝒜, W ⊆ A)).card : ℝ) := by simp
        _ ≤ (n : ℝ) * v3ACut n p ^ 2 := by exact_mod_cast c3
        _ ≤ Real.exp (v3L n) * Real.exp (v3L n / 10 ^ 20) := by
            rw [S.exp_L]; gcongr; exact S.apow (by norm_num)
        _ = Real.exp (v3L n + v3L n / 10 ^ 20) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have b4 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun W _ _ => hn0 W).trans
      ((hun _ _).trans (add_le_add le_rfl (hun _ _)))
    have e1 := mul_le_mul_of_nonneg_left (b4.trans (add_le_add b1 (add_le_add b2 b3))) p1
    refine e1.trans ?_
    have hL3 := S.L3_le
    have d1 : price n k p u * (Real.exp (-(8 / 10 * v3L n * (0 : ℕ))) * (18 * u * v3Mu n p u))
        ≤ Real.exp (10021 / 10000 * v3L n) := by
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, one_mul]
      exact (S.price_small hu).trans (Real.exp_le_exp.mpr (by linarith))
    have d2 : price n k p u * Real.exp (2 / 1000 * v3L n) ≤ Real.exp (10021 / 10000 * v3L n) := by
      calc _ ≤ Real.exp (1 / 10 ^ 10 * v3L n) * Real.exp (2 / 1000 * v3L n) := by
            gcongr; exact p2.trans hL3
        _ = Real.exp (1 / 10 ^ 10 * v3L n + 2 / 1000 * v3L n) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have d3 : price n k p u * Real.exp (v3L n + 1 / 10 ^ 10 * v3L n) ≤ Real.exp (10021 / 10000 * v3L n) := by
      calc _ ≤ Real.exp (1 / 10 ^ 10 * v3L n) * Real.exp (v3L n + 1 / 10 ^ 10 * v3L n) := by
            gcongr; exact p2.trans hL3
        _ = Real.exp (1 / 10 ^ 10 * v3L n + (v3L n + 1 / 10 ^ 10 * v3L n)) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    rw [mul_add, mul_add]
    linarith

theorem ov_one (S : SZ n k p) (F : Fam n p 𝒜) :
    ∑ W ∈ (labels n (v3ACut n p)).filter (fun W => (∀ A ∈ 𝒜, ¬ W ⊆ A) ∧
        1 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2), price n k p W.card * avp p 𝒜 W
      ≤ Real.exp (3 / 10 * v3L n) := by
  have hL := S.L_pos
  refine (S.sum_lab_le _ (avp p 𝒜) (c := 2 * Real.exp (203 / 1000 * v3L n)) ?_).trans ?_
  · intro u hu
    obtain ⟨p1, p2, p3⟩ := S.price_bounds' hu
    have hn0 : ∀ W, 0 ≤ avp p 𝒜 W := avp_nonneg S.hp1 𝒜
    set X := (Finset.univ : Finset (Fin n)).powersetCard u with hX
    have hsub : X.filter (fun W => (∀ A ∈ 𝒜, ¬ W ⊆ A) ∧ 1 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2)
        ⊆ X.filter (fun W => (∀ A ∈ 𝒜, 4 * (W ∩ A).card ≤ 3 * u) ∧
          1 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2)
        ∪ X.filter (fun W => ∃ A ∈ 𝒜, 3 * u < 4 * (W ∩ A).card ∧ (W ∩ A).card + 1 ≤ u) := by
      intro W hW
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hW
      rcases split_all (fun _ => True) u 𝒜 trivial (Finset.mem_powersetCard.mp h1).2 with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h, h3⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, h⟩)
      · obtain ⟨A, hA, h⟩ := h; exact absurd h (h2 A hA)
    have b1 := S.small_sum hu F.dis F.size F.card (j := 1) (by norm_num)
    have b2 := S.large_sum hu F.dis F.size F.card (j := 1) le_rfl
    rw [ite_eq_left rfl] at b2
    have b4 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun W _ _ => hn0 W)
    have b5 := Finset.sum_union_inter
      (s₁ := X.filter (fun W => (∀ A ∈ 𝒜, 4 * (W ∩ A).card ≤ 3 * u) ∧
          1 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2))
      (s₂ := X.filter (fun W => ∃ A ∈ 𝒜, 3 * u < 4 * (W ∩ A).card ∧ (W ∩ A).card + 1 ≤ u)) (f := avp p 𝒜)
    have b6 : ∑ W ∈ X.filter (fun W => (∀ A ∈ 𝒜, ¬ W ⊆ A) ∧ 1 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2), avp p 𝒜 W
        ≤ Real.exp (-(8 / 10 * v3L n * (1 : ℕ))) * (18 * u * v3Mu n p u) + Real.exp (2 / 1000 * v3L n) := by
      refine b4.trans ?_
      have := Finset.sum_nonneg fun W (_ : W ∈ X.filter (fun W => (∀ A ∈ 𝒜, 4 * (W ∩ A).card ≤ 3 * u) ∧
          1 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2)
        ∩ X.filter (fun W => ∃ A ∈ 𝒜, 3 * u < 4 * (W ∩ A).card ∧ (W ∩ A).card + 1 ≤ u)) => hn0 W
      linarith
    refine (mul_le_mul_of_nonneg_left b6 p1).trans ?_
    have hL3 := S.L3_le
    have d1 : price n k p u * (Real.exp (-(8 / 10 * v3L n * (1 : ℕ))) * (18 * u * v3Mu n p u))
        ≤ Real.exp (203 / 1000 * v3L n) := by
      calc _ = Real.exp (-(8 / 10 * v3L n * (1 : ℕ))) * (price n k p u * (18 * u * v3Mu n p u)) := by ring
        _ ≤ Real.exp (-(8 / 10 * v3L n * (1 : ℕ))) * Real.exp (1002 / 1000 * v3L n + 1 / 10 ^ 10 * v3L n) := by
            gcongr; exact S.price_small hu
        _ = Real.exp (-(8 / 10 * v3L n * (1 : ℕ)) + (1002 / 1000 * v3L n + 1 / 10 ^ 10 * v3L n)) :=
            (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)
    have d2 : price n k p u * Real.exp (2 / 1000 * v3L n) ≤ Real.exp (203 / 1000 * v3L n) := by
      calc _ ≤ Real.exp (1 / 10 ^ 10 * v3L n) * Real.exp (2 / 1000 * v3L n) := by
            gcongr; exact p2.trans hL3
        _ = Real.exp (1 / 10 ^ 10 * v3L n + 2 / 1000 * v3L n) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    rw [mul_add]; linarith
  · calc 3 * (2 * Real.exp (203 / 1000 * v3L n)) = 6 * Real.exp (203 / 1000 * v3L n) := by ring
      _ ≤ Real.exp (1 / 100 * v3L n) * Real.exp (203 / 1000 * v3L n) := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = Real.exp (1 / 100 * v3L n + 203 / 1000 * v3L n) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The smallest labels are cheap. -/
theorem price_low (S : SZ n k p) :
    price n k p (v3ACut n p - 2) ≤ Real.exp (-(8 / 10) * v3L n) := by
  have hu : IsLab n p (v3ACut n p - 2) := by simp [IsLab]
  obtain ⟨p1, -, p3⟩ := S.price_bounds' hu
  obtain ⟨h1, h2, h3, h4, h8⟩ := S.lab_loc hu
  have hloc := S.aCut_loc
  have e : ((v3ACut n p - 2 : ℕ) : ℝ) = v3ACut n p - 2 := by
    rw [Nat.cast_sub (by have := S.a_nat; omega)]; simp
  have hH := S.hH
  have hHL := S.HL
  have hL := S.L_pos
  have hμ0 : 0 < v3Mu n p (v3ACut n p - 2) := S.mu_pos (by have := S.aCut_loc.2.2.2; omega)
  have hμ : Real.exp (19 / 10 * v3L n) ≤ v3Mu n p (v3ACut n p - 2) := by
    have h5 := S.logMu (j := v3ACut n p - 2) (by rw [abs_le]; constructor <;> linarith)
    have h6 := (S.q_u hu).1
    have h7 : ((v3ACut n p - 2 : ℕ) : ℝ) / (2 * v3H p) = v3q p * (v3ACut n p - 2 : ℕ) / 2 := by
      rw [S.q_eq]; have := S.H_pos; field_simp
    rw [h7] at h5
    have h8 : 2 - 1 / 10 ^ 4 ≤ v3S0 n p + 2 * v3H p + 1 - ((v3ACut n p - 2 : ℕ) : ℝ) := by
      rw [e]; linarith
    have h9 : (1 - 1 / 10 ^ 9) * v3L n * (2 - 1 / 10 ^ 4)
        ≤ v3q p * (v3ACut n p - 2 : ℕ) / 2 * (v3S0 n p + 2 * v3H p + 1 - ((v3ACut n p - 2 : ℕ) : ℝ)) := by
      refine mul_le_mul (by linarith) h8 (by norm_num) ?_
      have := S.q_pos; positivity
    rw [← Real.le_log_iff_exp_le hμ0]
    have := (abs_le.mp h5).1
    linarith [S.logL]
  have h10 : Real.exp (19 / 10 * v3L n) * price n k p (v3ACut n p - 2) ≤ n * Real.exp (v3L n / 500) :=
    (mul_le_mul_of_nonneg_right hμ p1).trans p3
  have h11 : (n : ℝ) * Real.exp (v3L n / 500) = Real.exp (v3L n + v3L n / 500) := by
    rw [Real.exp_add, S.exp_L]
  rw [h11, ← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub] at h10
  exact h10.trans (Real.exp_le_exp.mpr (by linarith))

theorem ov_two (S : SZ n k p) (F : Fam n p 𝒜) {ℛ : Finset (Finset (Fin n))} (hℛ : ℛ ⊆ 𝒜)
    (hsz : ∀ A ∈ ℛ, A.card ≤ cap n p) :
    ∑ W ∈ (labels n (v3ACut n p)).filter (fun W => 2 ≤ ∑ A ∈ ℛ, (W ∩ A).card.choose 2),
        price n k p W.card * avp p 𝒜 W ≤ Real.exp (-(35 / 100) * v3L n) := by
  have hL := S.L_pos
  refine (S.sum_lab_le _ (avp p 𝒜) (c := 2 * Real.exp (-(39 / 100) * v3L n)) ?_).trans ?_
  · intro u hu
    obtain ⟨p1, p2, p3⟩ := S.price_bounds' hu
    obtain ⟨-, -, q3, q4, q8⟩ := S.lab_loc hu
    have ha := S.a_nat
    have hn0 : ∀ W, 0 ≤ avp p 𝒜 W := avp_nonneg S.hp1 𝒜
    set j : ℕ := if u = v3ACut n p - 2 then 1 else 2 with hj
    have hj1 : 1 ≤ j := by rw [hj]; split_ifs <;> norm_num
    have hu' : u = v3ACut n p ∨ u = v3ACut n p - 1 ∨ u = v3ACut n p - 2 := by
      simpa [IsLab] using hu
    set X := (Finset.univ : Finset (Fin n)).powersetCard u with hX
    have hmono : ∀ W : Finset (Fin n), ∑ A ∈ ℛ, (W ∩ A).card.choose 2 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2 :=
      fun W => Finset.sum_le_sum_of_subset hℛ
    have hsub : X.filter (fun W => 2 ≤ ∑ A ∈ ℛ, (W ∩ A).card.choose 2)
        ⊆ X.filter (fun W => (∀ A ∈ 𝒜, 4 * (W ∩ A).card ≤ 3 * u) ∧
          2 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2)
        ∪ X.filter (fun W => ∃ A ∈ 𝒜, 3 * u < 4 * (W ∩ A).card ∧ (W ∩ A).card + j ≤ u) := by
      intro W hW
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hW
      have hWc := (Finset.mem_powersetCard.mp h1).2
      by_cases h : ∀ A ∈ 𝒜, 4 * (W ∩ A).card ≤ 3 * u
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h, h2.trans (hmono W)⟩)
      · push Not at h
        obtain ⟨A, hA, h⟩ := h
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, A, hA, h, ?_⟩)
        by_cases hAR : A ∈ ℛ
        · have h3 : (W ∩ A).card ≤ cap n p := (Finset.card_le_card Finset.inter_subset_right).trans (hsz A hAR)
          unfold cap at h3
          rw [hj]; split_ifs <;> omega
        · have h3 : (indepEdges (W \ A) ∩ matchingEdges ℛ).card = ∑ B ∈ ℛ, (W ∩ B).card.choose 2 := by
            rw [card_inter_mE (F.dis.subset (by exact_mod_cast hℛ))]
            refine Finset.sum_congr rfl fun B hB => ?_
            congr 2
            ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
            refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h4 => ?_⟩, h.2⟩⟩
            exact Finset.disjoint_left.mp (F.dis hA (hℛ hB) fun h5 => hAR (h5 ▸ hB)) h4 h.2
          have h4 := Finset.card_le_card (Finset.inter_subset_left (s₁ := indepEdges (W \ A))
            (s₂ := matchingEdges ℛ))
          rw [h3, card_indepEdges] at h4
          have h5 : 3 ≤ (W \ A).card := by
            by_contra h6
            have : (W \ A).card.choose 2 ≤ Nat.choose 2 2 := Nat.choose_le_choose 2 (by omega)
            simp at this; omega
          have h6 := Finset.card_sdiff_add_card_inter W A
          have : j ≤ 2 := by rw [hj]; split_ifs <;> norm_num
          omega
    have b1 := S.small_sum hu F.dis F.size F.card (j := 2) le_rfl
    have b2 := S.large_sum hu F.dis F.size F.card (j := j) hj1
    have b4 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun W _ _ => hn0 W)
    have b5 := Finset.sum_union_inter
      (s₁ := X.filter (fun W => (∀ A ∈ 𝒜, 4 * (W ∩ A).card ≤ 3 * u) ∧
          2 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2))
      (s₂ := X.filter (fun W => ∃ A ∈ 𝒜, 3 * u < 4 * (W ∩ A).card ∧ (W ∩ A).card + j ≤ u)) (f := avp p 𝒜)
    have b6 : ∑ W ∈ X.filter (fun W => 2 ≤ ∑ A ∈ ℛ, (W ∩ A).card.choose 2), avp p 𝒜 W
        ≤ Real.exp (-(8 / 10 * v3L n * (2 : ℕ))) * (18 * u * v3Mu n p u)
          + Real.exp ((if j = 1 then 2 / 1000 else -(4 / 10)) * v3L n) := by
      refine b4.trans ?_
      have := Finset.sum_nonneg fun W (_ : W ∈ X.filter (fun W => (∀ A ∈ 𝒜, 4 * (W ∩ A).card ≤ 3 * u) ∧
          2 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2)
        ∩ X.filter (fun W => ∃ A ∈ 𝒜, 3 * u < 4 * (W ∩ A).card ∧ (W ∩ A).card + j ≤ u)) => hn0 W
      linarith
    refine (mul_le_mul_of_nonneg_left b6 p1).trans ?_
    have hL3 := S.L3_le
    have d1 : price n k p u * (Real.exp (-(8 / 10 * v3L n * (2 : ℕ))) * (18 * u * v3Mu n p u))
        ≤ Real.exp (-(39 / 100) * v3L n) := by
      calc _ = Real.exp (-(8 / 10 * v3L n * (2 : ℕ))) * (price n k p u * (18 * u * v3Mu n p u)) := by ring
        _ ≤ Real.exp (-(8 / 10 * v3L n * (2 : ℕ))) * Real.exp (1002 / 1000 * v3L n + 1 / 10 ^ 10 * v3L n) := by
            gcongr; exact S.price_small hu
        _ = Real.exp (-(8 / 10 * v3L n * (2 : ℕ)) + (1002 / 1000 * v3L n + 1 / 10 ^ 10 * v3L n)) :=
            (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)
    have d2 : price n k p u * Real.exp ((if j = 1 then 2 / 1000 else -(4 / 10)) * v3L n)
        ≤ Real.exp (-(39 / 100) * v3L n) := by
      by_cases hjj : u = v3ACut n p - 2
      · have : j = 1 := by rw [hj, ite_eq_left hjj]
        rw [ite_eq_left this, hjj]
        calc _ ≤ Real.exp (-(8 / 10) * v3L n) * Real.exp (2 / 1000 * v3L n) := by
              gcongr; exact S.price_low
          _ = Real.exp (-(8 / 10) * v3L n + 2 / 1000 * v3L n) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
      · have : j ≠ 1 := by rw [hj, ite_eq_right hjj]; norm_num
        rw [ite_eq_right this]
        calc _ ≤ Real.exp (1 / 10 ^ 10 * v3L n) * Real.exp (-(4 / 10) * v3L n) := by
              gcongr; exact p2.trans hL3
          _ = Real.exp (1 / 10 ^ 10 * v3L n + -(4 / 10) * v3L n) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    rw [mul_add]; linarith
  · calc 3 * (2 * Real.exp (-(39 / 100) * v3L n)) = 6 * Real.exp (-(39 / 100) * v3L n) := by ring
      _ ≤ Real.exp (1 / 100 * v3L n) * Real.exp (-(39 / 100) * v3L n) := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = Real.exp (1 / 100 * v3L n + -(39 / 100) * v3L n) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end SZ

end ChiGnpE2E.Corr
