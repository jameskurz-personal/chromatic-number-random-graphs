module

public import ChiGnpE2E.V3CorrBase
import Mathlib.Tactic

/-!
# Overlaps of One Label with a Fixed Partition (`V3CorrOverlap`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The bounds that replace the envelopes (161)-(163) of Paper 13 v4. Fix disjoint sets `𝒜` of size at
most `a` whose inner pairs are absent. A label `W` is then available with probability
`(1 - p)^{|E(W) ∖ E(𝒜)|}`. The sum over all `W` of one size is bounded by a generating function, after
the sets with an intersection larger than `3/4` of the label have been split off.

* `ov_all`: all labels.
* `ov_one`: labels that are not contained in a set of `𝒜` and share at least one pair with `𝒜`.
* `ov_two`: labels sharing two pairs with the residual classes (sets of size at most `a - 3`).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Pairs inside disjoint sets -/

theorem mem_iE {n : ℕ} {S : Finset (Fin n)} {u v : Fin n} :
    s(u, v) ∈ indepEdges S ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S := by
  simp [indepEdges, mem_edgePairs_iff]

theorem mem_mE {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {u v : Fin n} :
    s(u, v) ∈ matchingEdges 𝒜 ↔ ∃ A ∈ 𝒜, u ≠ v ∧ u ∈ A ∧ v ∈ A := by
  simp [matchingEdges, mem_iE]

theorem iE_inter {n : ℕ} (S T : Finset (Fin n)) :
    indepEdges S ∩ indepEdges T = indepEdges (S ∩ T) := by
  ext e; induction e using Sym2.ind with
  | _ u v => simp only [Finset.mem_inter, mem_iE]; tauto

theorem iE_sub {n : ℕ} (S : Finset (Fin n)) : indepEdges S ⊆ edgePairs n := Finset.filter_subset _ _

theorem mE_sub {n : ℕ} (𝒜 : Finset (Finset (Fin n))) : matchingEdges 𝒜 ⊆ edgePairs n :=
  Finset.biUnion_subset.mpr fun _ _ => iE_sub _

theorem card_inter_mE {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) (W : Finset (Fin n)) :
    (indepEdges W ∩ matchingEdges 𝒜).card = ∑ A ∈ 𝒜, (W ∩ A).card.choose 2 := by
  have h1 : indepEdges W ∩ matchingEdges 𝒜 = 𝒜.biUnion fun A => indepEdges (W ∩ A) := by
    rw [matchingEdges, Finset.inter_biUnion]
    exact Finset.biUnion_congr rfl fun A _ => iE_inter _ _
  rw [h1, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun A _ => card_indepEdges _
  · intro A hA B hB hne
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have h1 := (Finset.mem_inter.mp (mem_iE.mp he1).2.1).2
      have h2 := (Finset.mem_inter.mp (mem_iE.mp he2).2.1).2
      exact Finset.disjoint_left.mp (hd hA hB hne) h1 h2

/-- Availability probability of `W` when the pairs inside the sets of `𝒜` are absent. -/
noncomputable def avp {n : ℕ} (p : ℝ) (𝒜 : Finset (Finset (Fin n))) (W : Finset (Fin n)) : ℝ :=
  (1 - p) ^ (indepEdges W \ matchingEdges 𝒜).card

theorem avp_nonneg {n : ℕ} {p : ℝ} (hp : p < 1) (𝒜 : Finset (Finset (Fin n))) (W : Finset (Fin n)) :
    0 ≤ avp p 𝒜 W := pow_nonneg (by linarith) _

theorem avp_eq {n : ℕ} {p : ℝ} (hp : p < 1) {𝒜 : Finset (Finset (Fin n))}
    (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) (W : Finset (Fin n)) :
    avp p 𝒜 W = (1 - p) ^ (W.card.choose 2)
      * ∏ A ∈ 𝒜, Real.exp (v3q p * ((W ∩ A).card.choose 2 : ℕ)) := by
  have h0 : 0 < 1 - p := by linarith
  have h1 : Real.exp (v3q p) = (1 - p)⁻¹ := by
    unfold v3q; rw [Real.exp_neg, Real.exp_log h0]
  have h2 := Finset.card_sdiff_add_card_inter (indepEdges W) (matchingEdges 𝒜)
  rw [card_inter_mE hd, card_indepEdges] at h2
  have h3 : ∏ A ∈ 𝒜, Real.exp (v3q p * ((W ∩ A).card.choose 2 : ℕ))
      = ((1 - p)⁻¹) ^ (∑ A ∈ 𝒜, (W ∩ A).card.choose 2) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun A _ => ?_
    rw [mul_comm, Real.exp_natCast_mul, h1]
  rw [h3, ← h2, pow_add, inv_pow, avp]
  field_simp

/-! ### Part 2: Generating function -/

theorem sum_powerset_split {n : ℕ} {D A : Finset (Fin n)} (hA : A ⊆ D) (F : Finset (Fin n) → ℝ) :
    ∑ W ∈ D.powerset, F W = ∑ X ∈ A.powerset, ∑ Y ∈ (D \ A).powerset, F (X ∪ Y) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun P => P.1 ∪ P.2) (fun W => (W ∩ A, W \ A)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X, Y⟩ h
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
    exact Finset.mem_powerset.mpr (Finset.union_subset ((Finset.mem_powerset.mp h1).trans hA)
      ((Finset.mem_powerset.mp h2).trans Finset.sdiff_subset))
  · intro W hW
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hW) le_rfl)⟩
  · rintro ⟨X, Y⟩ h
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
    have h1 := Finset.mem_powerset.mp h1
    have h2 := Finset.mem_powerset.mp h2
    refine Prod.ext ?_ ?_ <;> ext x <;> simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    · constructor
      · rintro ⟨h | h, h3⟩
        · exact h
        · exact absurd h3 (Finset.mem_sdiff.mp (h2 h)).2
      · exact fun h => ⟨Or.inl h, h1 h⟩
    · constructor
      · rintro ⟨h | h, h3⟩
        · exact absurd (h1 h) h3
        · exact h
      · exact fun h => ⟨Or.inr h, (Finset.mem_sdiff.mp (h2 h)).2⟩
  · intro W _
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  · exact fun _ _ => rfl

theorem gf_eq {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) (g : Finset (Fin n) → ℕ → ℝ) (x : ℝ)
    (D : Finset (Fin n)) (hD : ∀ A ∈ 𝒜, A ⊆ D) :
    ∑ W ∈ D.powerset, x ^ W.card * ∏ A ∈ 𝒜, g A (W ∩ A).card
      = (∏ A ∈ 𝒜, ∑ h ∈ Finset.range (A.card + 1), (A.card.choose h : ℝ) * (g A h * x ^ h))
        * (1 + x) ^ (D \ 𝒜.biUnion id).card := by
  induction 𝒜 using Finset.induction_on generalizing D with
  | empty =>
    simp only [Finset.prod_empty, mul_one, one_mul, Finset.biUnion_empty, Finset.sdiff_empty]
    have h := Finset.prod_add (fun _ : Fin n => x) (fun _ => (1 : ℝ)) D
    simp only [Finset.prod_const, one_pow, mul_one] at h
    rw [add_comm, h]
  | insert B 𝒜 hB ih =>
    have hd' : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hd.subset (by simp)
    have hdB : ∀ A ∈ 𝒜, Disjoint B A := fun A hA =>
      hd (by simp) (by simp [hA]) fun h => hB (h ▸ hA)
    have hBD := hD B (Finset.mem_insert_self _ _)
    have hD' : ∀ A ∈ 𝒜, A ⊆ D \ B := fun A hA v hv => Finset.mem_sdiff.mpr
      ⟨hD A (Finset.mem_insert_of_mem hA) hv, fun h => Finset.disjoint_left.mp (hdB A hA) h hv⟩
    rw [sum_powerset_split hBD, Finset.prod_insert hB]
    have key : ∀ X ∈ B.powerset, ∀ Y ∈ (D \ B).powerset,
        x ^ (X ∪ Y).card * ∏ A ∈ insert B 𝒜, g A ((X ∪ Y) ∩ A).card
          = (g B X.card * x ^ X.card) * (x ^ Y.card * ∏ A ∈ 𝒜, g A (Y ∩ A).card) := by
      intro X hX Y hY
      have hX := Finset.mem_powerset.mp hX
      have hY := Finset.mem_powerset.mp hY
      have hXY : Disjoint X Y := Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp (hY h2)).2 (hX h1)
      have e1 : (X ∪ Y) ∩ B = X := by
        ext v; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun h => h.1.resolve_right fun h2 => (Finset.mem_sdiff.mp (hY h2)).2 h.2,
          fun h => ⟨Or.inl h, hX h⟩⟩
      have e2 : ∀ A ∈ 𝒜, (X ∪ Y) ∩ A = Y ∩ A := fun A hA => by
        ext v; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun h => ⟨h.1.resolve_left fun h2 => Finset.disjoint_left.mp (hdB A hA) (hX h2) h.2, h.2⟩,
          fun h => ⟨Or.inr h.1, h.2⟩⟩
      rw [Finset.prod_insert hB, e1, Finset.card_union_of_disjoint hXY, pow_add,
        Finset.prod_congr rfl fun A hA => by rw [e2 A hA]]
      ring
    rw [Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl (key X hX)]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ih hd' _ hD',
      Finset.sum_powerset_apply_card (fun h => g B h * x ^ h)]
    have e3 : (D \ B) \ 𝒜.biUnion id = D \ (insert B 𝒜).biUnion id := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, id]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, ?_⟩
        rintro ⟨A, rfl | hA, h4⟩
        exacts [h2 h4, h3 ⟨A, hA, h4⟩]
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun h => h2 ⟨B, Or.inl rfl, h⟩⟩, fun ⟨A, hA, h4⟩ => h2 ⟨A, Or.inr hA, h4⟩⟩
    rw [e3]
    simp only [nsmul_eq_mul]
    ring

theorem gf_le {n u : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) {g : Finset (Fin n) → ℕ → ℝ}
    (hg : ∀ A h, 0 ≤ g A h) {x : ℝ} (hx : 0 < x) :
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, ∏ A ∈ 𝒜, g A (W ∩ A).card
      ≤ (x ^ u)⁻¹ * ((∏ A ∈ 𝒜, ∑ h ∈ Finset.range (A.card + 1), (A.card.choose h : ℝ) * (g A h * x ^ h))
        * (1 + x) ^ ((Finset.univ : Finset (Fin n)) \ 𝒜.biUnion id).card) := by
  rw [← gf_eq hd g x Finset.univ fun _ _ => Finset.subset_univ _, le_inv_mul_iff₀ (by positivity),
    Finset.mul_sum]
  have h1 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
      x ^ u * ∏ A ∈ 𝒜, g A (W ∩ A).card = x ^ W.card * ∏ A ∈ 𝒜, g A (W ∩ A).card := fun W hW => by
    rw [(Finset.mem_powersetCard.mp hW).2]
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun W hW => ?_) fun W _ _ => ?_
  · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hW).1
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun A _ => hg _ _)


theorem sum_biUnion_le {ι β : Type*} [DecidableEq β] {s : Finset ι} {t : ι → Finset β}
    {f : β → ℝ} (hf : ∀ b ∈ s.biUnion t, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ i ∈ s, ∑ b ∈ t i, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert] at hf ⊢
    rw [Finset.sum_insert hi]
    have h1 := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ b ∈ t i ∩ s.biUnion t, f b := Finset.sum_nonneg fun b hb =>
      hf b (Finset.mem_union_left _ (Finset.mem_inter.mp hb).1)
    have h3 := ih fun b hb => hf b (Finset.mem_union_right _ hb)
    linarith

/-! ### Part 3: Numerical facts for the label sizes -/

/-- The three label sizes. -/
abbrev IsLab (n : ℕ) (p : ℝ) (u : ℕ) : Prop :=
  u ∈ ({v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} : Finset ℕ)

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem q_pos (S : SZ n k p) : 0 < v3q p := v3q_pos S.hp0 S.hp1

theorem q_le (S : SZ n k p) : v3q p ≤ 1 / 6 := by
  rw [S.q_eq]; exact one_div_le_one_div_of_le (by norm_num) S.hH

theorem logs0 (S : SZ n k p) : 0 ≤ Real.log (v3S0 n p) ∧ Real.log (v3S0 n p) ≤ 2 * (v3L n / 10 ^ 29) := by
  refine ⟨Real.log_nonneg (by linarith [S.s0_big]), ?_⟩
  have h1 := Real.log_le_log S.s0_pos S.s0_le_sq
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith [S.logL]

theorem q_s0 (S : SZ n k p) : v3q p * v3S0 n p = 2 * (v3L n - Real.log (v3S0 n p)) := by
  have h1 := S.log_ns0
  rw [Real.log_div S.n_pos.ne' S.s0_pos.ne'] at h1
  have h2 := S.H_pos
  rw [S.q_eq]
  have h3 : v3L n - Real.log (v3S0 n p) = v3S0 n p / (2 * v3H p) := h1
  rw [h3]; field_simp

theorem lab_loc (S : SZ n k p) {u : ℕ} (hu : IsLab n p u) :
    v3S0 n p + 2 * v3H p - 2 - 1 / 10 ^ 4 ≤ (u : ℝ) ∧
    (u : ℝ) ≤ v3S0 n p + 2 * v3H p + 1 + 1 / 10 ^ 4 ∧ u ≤ v3ACut n p ∧ v3ACut n p ≤ u + 2 ∧ 8 ≤ u := by
  have ha := S.a_nat
  have hloc := S.aCut_loc
  simp only [IsLab, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨by linarith, by linarith, le_rfl, by omega, by omega⟩
  · have e : ((v3ACut n p - 1 : ℕ) : ℝ) = v3ACut n p - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [e]; exact ⟨by linarith, by linarith, by omega, by omega, by omega⟩
  · have e : ((v3ACut n p - 2 : ℕ) : ℝ) = v3ACut n p - 2 := by rw [Nat.cast_sub (by omega)]; simp
    rw [e]; exact ⟨by linarith, by linarith, by omega, by omega, by omega⟩

theorem q_u (S : SZ n k p) {u : ℕ} (hu : IsLab n p u) :
    (2 - 1 / 10 ^ 9) * v3L n ≤ v3q p * u ∧ v3q p * u ≤ 2 * v3L n + 3 := by
  obtain ⟨h1, h2, -, -, -⟩ := S.lab_loc hu
  have hq := S.q_pos
  have hs := S.q_s0
  obtain ⟨l0, l1⟩ := S.logs0
  have hH := S.hH
  have hL := S.L_pos
  have hqH : v3q p * v3H p = 1 := by rw [S.q_eq]; have := S.H_pos; field_simp
  constructor
  · have : v3q p * v3S0 n p ≤ v3q p * u := mul_le_mul_of_nonneg_left (by linarith) hq.le
    rw [hs] at this
    have : v3L n / 10 ^ 29 ≤ v3L n / 10 ^ 10 := by
      apply div_le_div_of_nonneg_left hL.le (by norm_num) (by norm_num)
    linarith
  · have h3 : v3q p * u ≤ v3q p * (v3S0 n p + 2 * v3H p + 1 + 1 / 10 ^ 4) :=
      mul_le_mul_of_nonneg_left h2 hq.le
    have h4 := S.q_le
    nlinarith

theorem apow (S : SZ n k p) {i : ℕ} (hi : i ≤ 10 ^ 5) :
    (v3ACut n p : ℝ) ^ i ≤ Real.exp (v3L n / 10 ^ 20) := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) S.a_le_cube i).trans ?_
  rw [← pow_mul]; exact S.Lpow (by omega)

theorem expn (S : SZ n k p) : Real.exp (-v3L n) = (n : ℝ)⁻¹ := by rw [Real.exp_neg, S.exp_L]

theorem choose2 (h : ℕ) : ((h.choose 2 : ℕ) : ℝ) = h * (h - 1) / 2 := Nat.cast_choose_two ℝ h

/-- The mark `θ = e^{0.8 L}`. -/
theorem term_small (S : SZ n k p) {u h : ℕ} (hu : IsLab n p u) (h2 : 2 ≤ h) (h3 : 4 * h ≤ 3 * u) :
    (h : ℝ) * (v3L n / 10 ^ 10 - v3L n) + v3q p * (h.choose 2 : ℕ)
      + 8 / 10 * v3L n * (min (h.choose 2) 2 : ℕ) ≤ -(115 / 100 * v3L n) := by
  have hq := S.q_pos
  have hq6 := S.q_le
  have hL := S.hL
  have hL0 := S.L_pos
  rcases Nat.lt_or_ge h 3 with h4 | h4
  · obtain rfl : h = 2 := by omega
    norm_num
    linarith
  · have e1 : (min (h.choose 2) 2 : ℕ) ≤ 2 := min_le_right _ _
    have e2 : ((min (h.choose 2) 2 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast e1
    have e3 : 8 / 10 * v3L n * (min (h.choose 2) 2 : ℕ) ≤ 8 / 10 * v3L n * 2 := by gcongr
    rw [choose2]
    have h5 : (3 : ℝ) ≤ h := by exact_mod_cast h4
    rcases Nat.lt_or_ge h 17 with h6 | h6
    · have h7 : (h : ℝ) ≤ 16 := by exact_mod_cast (by omega : h ≤ 16)
      have e4 : v3q p * (h * (h - 1) / 2) ≤ h * (5 / 4) := by
        have : v3q p * (h - 1) ≤ 1 / 6 * 15 := by gcongr <;> linarith
        nlinarith
      nlinarith
    · have h7 : (17 : ℝ) ≤ h := by exact_mod_cast h6
      have h8 : (h : ℝ) ≤ 3 / 4 * u := by
        have : (4 : ℝ) * h ≤ 3 * u := by exact_mod_cast h3
        linarith
      have e4 : v3q p * (h * (h - 1) / 2) ≤ h * (3 / 4 * v3L n + 9 / 8) := by
        have h9 := (S.q_u hu).2
        have : v3q p * (h - 1) ≤ v3q p * (3 / 4 * u) := by gcongr; linarith
        nlinarith
      nlinarith

/-! ### Part 4: Labels without a large intersection -/

theorem mu_ge_pow (S : SZ n k p) {u : ℕ} (hu : IsLab n p u) :
    ((u : ℝ) / n) ^ u ≠ 0 ∧ (((u : ℝ) / n) ^ u)⁻¹ * Real.exp u ≤ 6 * u * (n.choose u : ℝ) := by
  obtain ⟨-, h2, h3, h4, h8⟩ := S.lab_loc hu
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hn := S.n_pos
  refine ⟨by positivity, ?_⟩
  -- `u! ≤ (u/e)^u u e`
  have f1 : (u.factorial : ℝ) ≤ (u : ℝ) ^ u * Real.exp (-u) * (u * Real.exp 1) := by
    have := log_factorial_le (m := u) (by omega)
    have h5 : (0 : ℝ) < u.factorial := by exact_mod_cast u.factorial_pos
    rw [← Real.log_le_log_iff h5 (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp, Real.log_exp]
    linarith
  -- `(n)_u ≥ n^u / 2`
  have hs := S.s0_sq_le
  have hun : (u : ℝ) ^ 2 ≤ n / 2 := by
    have h6 : (u : ℝ) ≤ 2 * v3S0 n p := by linarith [S.s0_bigH, S.s0_big]
    have : (u : ℝ) ^ 2 ≤ (2 * v3S0 n p) ^ 2 := by gcongr
    nlinarith [S.s0_pos]
  have hule : u ≤ n := by
    have : (u : ℝ) ≤ n := by nlinarith [show (1 : ℝ) ≤ u by exact_mod_cast (by omega : 1 ≤ u)]
    exact_mod_cast this
  have f2 : (n : ℝ) ^ u / 2 ≤ (n.descFactorial u : ℝ) := by
    have g1 := descFactorial_ge_pow_sub n u u le_rfl
    refine le_trans ?_ g1
    have g2 : ((n - u : ℕ) : ℝ) = n * (1 + -(u / n)) := by
      rw [Nat.cast_sub hule]; field_simp; ring
    rw [g2, mul_pow]
    have g3 : u / (n : ℝ) ≤ 1 := by rw [div_le_one hn]; exact_mod_cast hule
    have g4 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(u / n) by linarith) u
    have g5 : (u : ℝ) * (u / n) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hn]; nlinarith
    have : (n : ℝ) ^ u * (1 / 2) ≤ n ^ u * (1 + -(u / n)) ^ u := by
      gcongr; linarith
    linarith
  have f3 : (n.choose u : ℝ) * u.factorial = n.descFactorial u := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [div_pow, inv_div]
  have hU : (0 : ℝ) < (u : ℝ) ^ u := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hU]
  have hC : (0 : ℝ) ≤ n.choose u := Nat.cast_nonneg _
  have f4 : (n : ℝ) ^ u ≤ 2 * ((n.choose u : ℝ) * ((u : ℝ) ^ u * Real.exp (-u) * (u * 3))) := by
    calc (n : ℝ) ^ u ≤ 2 * ((n.choose u : ℝ) * u.factorial) := by rw [f3]; linarith
      _ ≤ 2 * ((n.choose u : ℝ) * ((u : ℝ) ^ u * Real.exp (-u) * (u * Real.exp 1))) := by gcongr
      _ ≤ _ := by gcongr
  calc (n : ℝ) ^ u * Real.exp u
      ≤ 2 * ((n.choose u : ℝ) * ((u : ℝ) ^ u * Real.exp (-u) * (u * 3))) * Real.exp u := by gcongr
    _ = 6 * u * (n.choose u : ℝ) * u ^ u * (Real.exp (-u) * Real.exp u) := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Labels all of whose intersections with `𝒜` are at most `3/4` of the label, with at least `j`
common pairs. -/
theorem small_sum (S : SZ n k p) {u : ℕ} (hu : IsLab n p u) {𝒜 : Finset (Finset (Fin n))}
    (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) (hsz : ∀ A ∈ 𝒜, A.card ≤ v3ACut n p)
    (hcard : 𝒜.card ≤ n) {j : ℕ} (hj : j ≤ 2) :
    ∑ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard u).filter
        (fun W => (∀ A ∈ 𝒜, 4 * (W ∩ A).card ≤ 3 * u) ∧ j ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2), avp p 𝒜 W
      ≤ Real.exp (-(8 / 10 * v3L n * j)) * (18 * u * v3Mu n p u) := by
  obtain ⟨-, -, h3, h4, h8⟩ := S.lab_loc hu
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hn := S.n_pos
  have hL := S.L_pos
  set θ := Real.exp (8 / 10 * v3L n) with hθ
  have hθ1 : 1 ≤ θ := Real.one_le_exp (by positivity)
  set g : Finset (Fin n) → ℕ → ℝ := fun _ h =>
    if 4 * h ≤ 3 * u then Real.exp (v3q p * (h.choose 2 : ℕ)) * θ ^ (min (h.choose 2) 2) else 0 with hg
  have hg0 : ∀ A h, 0 ≤ g A h := fun A h => by simp only [hg]; split_ifs <;> positivity
  set x : ℝ := (u : ℝ) / n with hx
  have hx0 : 0 < x := by positivity
  have hp1 : 0 < 1 - p := by linarith [S.hp1]
  -- pointwise
  have step1 : ∀ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard u).filter
        (fun W => (∀ A ∈ 𝒜, 4 * (W ∩ A).card ≤ 3 * u) ∧ j ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2),
      avp p 𝒜 W ≤ (θ ^ j)⁻¹ * (1 - p) ^ (u.choose 2) * ∏ A ∈ 𝒜, g A (W ∩ A).card := by
    intro W hW
    obtain ⟨hW1, hW2, hW3⟩ := Finset.mem_filter.mp hW
    rw [avp_eq S.hp1 hd, (Finset.mem_powersetCard.mp hW1).2]
    have e1 : ∏ A ∈ 𝒜, g A (W ∩ A).card
        = (∏ A ∈ 𝒜, Real.exp (v3q p * ((W ∩ A).card.choose 2 : ℕ)))
          * θ ^ (∑ A ∈ 𝒜, min ((W ∩ A).card.choose 2) 2) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun A hA => by simp only [hg]; rw [ite_eq_left (hW2 A hA)]
    have e2 : j ≤ ∑ A ∈ 𝒜, min ((W ∩ A).card.choose 2) 2 := by
      by_cases h : ∀ A ∈ 𝒜, (W ∩ A).card.choose 2 ≤ 2
      · rwa [Finset.sum_congr rfl fun A hA => min_eq_left (h A hA)]
      · push Not at h
        obtain ⟨A, hA, h⟩ := h
        calc j ≤ 2 := hj
          _ = min ((W ∩ A).card.choose 2) 2 := (min_eq_right h.le).symm
          _ ≤ _ := Finset.single_le_sum (f := fun A => min ((W ∩ A).card.choose 2) 2)
            (fun _ _ => Nat.zero_le _) hA
    have e3 : θ ^ j ≤ θ ^ (∑ A ∈ 𝒜, min ((W ∩ A).card.choose 2) 2) := pow_le_pow_right₀ hθ1 e2
    rw [e1]
    set P := ∏ A ∈ 𝒜, Real.exp (v3q p * ((W ∩ A).card.choose 2 : ℕ))
    have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have hθj : 0 < θ ^ j := by positivity
    calc (1 - p) ^ (u.choose 2) * P = (θ ^ j)⁻¹ * (1 - p) ^ (u.choose 2) * (P * θ ^ j) := by
          field_simp
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum step1).trans ?_
  rw [← Finset.mul_sum]
  have step2 : ∑ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard u).filter
        (fun W => (∀ A ∈ 𝒜, 4 * (W ∩ A).card ≤ 3 * u) ∧ j ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2),
      ∏ A ∈ 𝒜, g A (W ∩ A).card
      ≤ ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, ∏ A ∈ 𝒜, g A (W ∩ A).card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      Finset.prod_nonneg fun A _ => hg0 A _
  -- one factor
  have hfac : ∀ A ∈ 𝒜, ∑ h ∈ Finset.range (A.card + 1), (A.card.choose h : ℝ) * (g A h * x ^ h)
      ≤ Real.exp (x * A.card + 1 / n) := by
    intro A hA
    have hAa := hsz A hA
    have hterm : ∀ h ∈ Finset.range (A.card + 1), (A.card.choose h : ℝ) * (g A h * x ^ h)
        ≤ (if h = 0 then 1 else 0) + (if h = 1 then x * A.card else 0)
          + Real.exp (-(115 / 100 * v3L n)) := by
      intro h _
      have hE := Real.exp_pos (-(115 / 100 * v3L n))
      rcases Nat.lt_or_ge h 2 with h5 | h5
      · interval_cases h
        · simp only [hg]; simp; positivity
        · have : 4 * 1 ≤ 3 * u := by omega
          simp only [hg]; rw [ite_eq_left this]; simp; nlinarith
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_add, zero_add]
        simp only [hg]
        split_ifs with h6
        · have c1 : (A.card.choose h : ℝ) ≤ (v3ACut n p : ℝ) ^ h := by
            have := Nat.choose_le_pow_div (α := ℝ) h A.card
            refine this.trans ((div_le_self (by positivity) ?_).trans ?_)
            · exact_mod_cast h.factorial_pos
            · gcongr
          have c2 : x ^ h ≤ ((v3ACut n p : ℝ) / n) ^ h := by rw [hx]; gcongr
          have c3 : (v3ACut n p : ℝ) ^ h * ((v3ACut n p : ℝ) / n) ^ h
              ≤ Real.exp (h * (v3L n / 10 ^ 10 - v3L n)) := by
            rw [← mul_pow, Real.exp_natCast_mul]
            refine pow_le_pow_left₀ (by positivity) ?_ h
            have c4 := S.apow (i := 2) (by norm_num)
            rw [sub_eq_add_neg, Real.exp_add, S.expn]
            calc (v3ACut n p : ℝ) * ((v3ACut n p : ℝ) / n) = (v3ACut n p : ℝ) ^ 2 * (n : ℝ)⁻¹ := by
                  rw [pow_two]; ring
              _ ≤ Real.exp (v3L n / 10 ^ 10) * (n : ℝ)⁻¹ := by
                  refine mul_le_mul_of_nonneg_right (c4.trans (Real.exp_le_exp.mpr ?_)) (by positivity)
                  exact div_le_div_of_nonneg_left hL.le (by norm_num) (by norm_num)
          have c5 : θ ^ (min (h.choose 2) 2) = Real.exp (8 / 10 * v3L n * (min (h.choose 2) 2 : ℕ)) := by
            rw [hθ, ← Real.exp_natCast_mul]; congr 1; ring
          calc _ ≤ (v3ACut n p : ℝ) ^ h * (Real.exp (v3q p * (h.choose 2 : ℕ)) * θ ^ (min (h.choose 2) 2)
                  * ((v3ACut n p : ℝ) / n) ^ h) := by gcongr
            _ = ((v3ACut n p : ℝ) ^ h * ((v3ACut n p : ℝ) / n) ^ h)
                  * Real.exp (v3q p * (h.choose 2 : ℕ)) * θ ^ (min (h.choose 2) 2) := by ring
            _ ≤ Real.exp (h * (v3L n / 10 ^ 10 - v3L n)) * Real.exp (v3q p * (h.choose 2 : ℕ))
                  * θ ^ (min (h.choose 2) 2) := by gcongr
            _ = Real.exp ((h : ℝ) * (v3L n / 10 ^ 10 - v3L n) + v3q p * (h.choose 2 : ℕ)
                  + 8 / 10 * v3L n * (min (h.choose 2) 2 : ℕ)) := by
                rw [c5, ← Real.exp_add, ← Real.exp_add]
            _ ≤ _ := Real.exp_le_exp.mpr (S.term_small hu h5 h6)
        · simp only [zero_mul, mul_zero]; exact hE.le
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have d1 : ∑ h ∈ Finset.range (A.card + 1), (if h = 0 then (1 : ℝ) else 0) = 1 := by simp
    have d2 : ∑ h ∈ Finset.range (A.card + 1), (if h = 1 then x * A.card else 0) ≤ x * A.card := by
      rw [Finset.sum_ite_eq']; split_ifs
      · exact le_rfl
      · positivity
    have d3 : ((A.card + 1 : ℕ) : ℝ) * Real.exp (-(115 / 100 * v3L n)) ≤ 1 / n := by
      have e1 : ((A.card + 1 : ℕ) : ℝ) ≤ (v3ACut n p : ℝ) ^ 2 := by
        have : A.card + 1 ≤ v3ACut n p ^ 2 := by have := S.a_nat; nlinarith
        exact_mod_cast this
      have e2 := e1.trans (S.apow (i := 2) (by norm_num))
      rw [one_div, ← S.expn]
      calc _ ≤ Real.exp (v3L n / 10 ^ 20) * Real.exp (-(115 / 100 * v3L n)) := by gcongr
        _ = Real.exp (v3L n / 10 ^ 20 + -(115 / 100 * v3L n)) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    rw [d1]
    calc _ ≤ (x * A.card + 1 / n) + 1 := by linarith
      _ ≤ _ := Real.add_one_le_exp _
  have step3 : (∏ A ∈ 𝒜, ∑ h ∈ Finset.range (A.card + 1), (A.card.choose h : ℝ) * (g A h * x ^ h))
        * (1 + x) ^ ((Finset.univ : Finset (Fin n)) \ 𝒜.biUnion id).card ≤ Real.exp (u + 1) := by
    have e1 := Finset.prod_le_prod₀ (fun A _ => Finset.sum_nonneg fun h _ =>
      mul_nonneg (Nat.cast_nonneg (A.card.choose h)) (mul_nonneg (hg0 A h) (pow_nonneg hx0.le h))) hfac
    rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at e1
    have e2 : (1 + x) ^ ((Finset.univ : Finset (Fin n)) \ 𝒜.biUnion id).card
        ≤ Real.exp (x * ((Finset.univ : Finset (Fin n)) \ 𝒜.biUnion id).card) := by
      rw [mul_comm x, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) _
    refine (mul_le_mul e1 e2 (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have e3 : ∑ A ∈ 𝒜, (A.card : ℝ) = ((𝒜.biUnion id).card : ℝ) := by
      rw [Finset.card_biUnion fun A hA B hB hne => hd hA hB hne]; push_cast; rfl
    have e4 : ((𝒜.biUnion id).card : ℝ)
        + ((Finset.univ : Finset (Fin n)) \ 𝒜.biUnion id).card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (𝒜.biUnion id))
      rw [Finset.card_univ, Fintype.card_fin] at this
      rw [add_comm]; exact_mod_cast this
    have e5 : (𝒜.card : ℝ) * (1 / n) ≤ 1 := by
      rw [mul_one_div, div_le_one hn]; exact_mod_cast hcard
    have e6 : x * n = u := by rw [hx]; field_simp
    rw [e3]
    calc _ = x * (((𝒜.biUnion id).card : ℝ)
        + ((Finset.univ : Finset (Fin n)) \ 𝒜.biUnion id).card) + (𝒜.card : ℝ) * (1 / n) := by ring
      _ ≤ _ := by rw [e4, e6]; linarith
  obtain ⟨m1, m2⟩ := S.mu_ge_pow hu
  have hfin : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, ∏ A ∈ 𝒜, g A (W ∩ A).card
      ≤ 18 * u * (n.choose u : ℝ) := by
    refine (gf_le hd hg0 hx0).trans ?_
    calc _ ≤ (x ^ u)⁻¹ * Real.exp (u + 1) := by gcongr
      _ = (x ^ u)⁻¹ * Real.exp u * Real.exp 1 := by rw [Real.exp_add]; ring
      _ ≤ 6 * u * (n.choose u : ℝ) * 3 := by
          gcongr; linarith [Real.exp_one_lt_d9]
      _ = _ := by ring
  have hθ' : (θ ^ j)⁻¹ = Real.exp (-(8 / 10 * v3L n * j)) := by
    rw [hθ, ← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; ring
  calc _ ≤ (θ ^ j)⁻¹ * (1 - p) ^ (u.choose 2) * (18 * u * (n.choose u : ℝ)) :=
        mul_le_mul_of_nonneg_left (step2.trans hfin) (by positivity)
    _ = _ := by rw [hθ']; unfold v3Mu; ring

/-! ### Part 5: Labels with one large intersection -/

/-- `h` vertices in `A` and `i = u - h ≥ 1` outside, `h > 3u/4`. -/
theorem term_large (S : SZ n k p) {u i : ℕ} (hu : IsLab n p u) (hi : 1 ≤ i) (hiu : 4 * i < u) :
    (i : ℝ) * v3L n - v3q p * ((u : ℝ) - i) * i ≤ -(if i = 1 then 999 / 1000 else 145 / 100) * v3L n := by
  have hq6 := S.q_le
  have hq := S.q_pos
  have hL := S.hL
  have h1 := (S.q_u hu).1
  have hiu' : (4 : ℝ) * i ≤ u := by exact_mod_cast hiu.le
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · interval_cases i
    · norm_num; linarith
    · norm_num; linarith
  · rw [ite_eq_right (by omega)]
    have h4 : (3 : ℝ) ≤ i := by exact_mod_cast h3
    have h5 : 149 / 100 * v3L n ≤ v3q p * ((u : ℝ) - i) := by
      have : v3q p * (3 / 4 * u) ≤ v3q p * ((u : ℝ) - i) := by gcongr; linarith
      linarith
    nlinarith

theorem large_one (S : SZ n k p) {u : ℕ} (hu : IsLab n p u) {𝒜 : Finset (Finset (Fin n))}
    (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) {A : Finset (Fin n)} (hA𝒜 : A ∈ 𝒜)
    (hA : A.card ≤ v3ACut n p) {j : ℕ} (hj : 1 ≤ j) :
    ∑ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard u).filter
        (fun W => 3 * u < 4 * (W ∩ A).card ∧ (W ∩ A).card + j ≤ u), avp p 𝒜 W
      ≤ Real.exp (-(if j = 1 then 998 / 1000 else 14 / 10) * v3L n) := by
  obtain ⟨-, -, h3, h4, h8⟩ := S.lab_loc hu
  have hn := S.n_pos
  have hL := S.L_pos
  have hp1 : 0 < 1 - p := by linarith [S.hp1]
  have hp2 : 1 - p ≤ 1 := by linarith [S.hp0]
  have ha0 : (0 : ℝ) < v3ACut n p := by have := S.a_nat; positivity
  set F := ((Finset.univ : Finset (Fin n)).powersetCard u).filter
        (fun W => 3 * u < 4 * (W ∩ A).card ∧ (W ∩ A).card + j ≤ u) with hF
  have hmaps : ∀ W ∈ F, u - (W ∩ A).card ∈ (Finset.Icc 1 u).filter fun i => j ≤ i ∧ 4 * i < u := by
    intro W hW
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hW
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ i ∈ (Finset.Icc 1 u).filter (fun i => j ≤ i ∧ 4 * i < u),
      ∑ W ∈ F.filter (fun W => u - (W ∩ A).card = i), avp p 𝒜 W
        ≤ Real.exp (3 * (v3L n / 10 ^ 20) + i * (v3L n / 10 ^ 20))
          * Real.exp ((i : ℝ) * v3L n - v3q p * ((u : ℝ) - i) * i) := by
    intro i hi
    obtain ⟨hi1, hi2, hi3⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi1, hi4⟩ := Finset.mem_Icc.mp hi1
    -- each term
    have t1 : ∀ W ∈ F.filter (fun W => u - (W ∩ A).card = i), avp p 𝒜 W ≤ (1 - p) ^ ((u - i) * i) := by
      intro W hW
      obtain ⟨hW1, hW2⟩ := Finset.mem_filter.mp hW
      obtain ⟨hW3, hW4, hW5⟩ := Finset.mem_filter.mp hW1
      have hWc := (Finset.mem_powersetCard.mp hW3).2
      refine pow_le_pow_of_le_one hp1.le hp2 ?_
      have e1 : (W ∩ A).card = u - i := by omega
      have e2 : (W \ A).card = i := by
        have := Finset.card_sdiff_add_card_inter W A; omega
      rw [← e1, ← e2, ← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun P => s(P.1, P.2)) ?_ ?_
      · rintro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hxy)
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨mem_iE.mpr ⟨fun h => hy2 (h ▸ hx2), hx1, hy1⟩, ?_⟩)
        intro h
        obtain ⟨B, hB, -, hxB, hyB⟩ := mem_mE.mp h
        by_cases hBA : B = A
        · exact hy2 (hBA ▸ hyB)
        · exact Finset.disjoint_left.mp (hd hB hA𝒜 hBA) hxB hx2
      · rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' h
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hxy)
        obtain ⟨hx', hy'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hxy')
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact Prod.ext h1 h2
        · exact absurd (h1 ▸ (Finset.mem_inter.mp hx).2) (Finset.mem_sdiff.mp hy').2
    -- number of terms
    have t2 : (F.filter (fun W => u - (W ∩ A).card = i)).card ≤ A.card.choose (u - i) * n.choose i := by
      have e0 : n.choose i = ((Finset.univ : Finset (Fin n)).powersetCard i).card := by simp
      rw [e0, ← Finset.card_powersetCard, ← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun W => (W ∩ A, W \ A)) ?_ ?_
      · intro W hW
        obtain ⟨hW1, hW2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hW)
        obtain ⟨hW3, hW4, hW5⟩ := Finset.mem_filter.mp hW1
        have hWc := (Finset.mem_powersetCard.mp hW3).2
        have := Finset.card_sdiff_add_card_inter W A
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.inter_subset_right, by dsimp only; omega⟩,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by dsimp only; omega⟩⟩)
      · intro W _ W' _ h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        rw [← Finset.sdiff_union_inter W A, ← Finset.sdiff_union_inter W' A]
        simp only at h1 h2; rw [h1, h2]
    have t3 : (A.card.choose (u - i) : ℝ) ≤ Real.exp (2 * (v3L n / 10 ^ 20) + i * (v3L n / 10 ^ 20)) := by
      rcases Nat.lt_or_ge A.card (u - i) with h | h
      · rw [Nat.choose_eq_zero_of_lt h]; simp; positivity
      · rw [← Nat.choose_symm h]
        have h5 : A.card - (u - i) ≤ 2 + i := by omega
        have h6 : (1 : ℝ) ≤ v3ACut n p := by exact_mod_cast (by have := S.a_nat; omega : 1 ≤ v3ACut n p)
        calc (A.card.choose (A.card - (u - i)) : ℝ) ≤ (A.card : ℝ) ^ (A.card - (u - i)) := by
              exact_mod_cast Nat.choose_le_pow _ _
          _ ≤ (v3ACut n p : ℝ) ^ (A.card - (u - i)) := by gcongr
          _ ≤ (v3ACut n p : ℝ) ^ (2 + i) := pow_le_pow_right₀ h6 h5
          _ ≤ (Real.exp (v3L n / 10 ^ 20)) ^ (2 + i) := by
              gcongr; simpa using S.apow (i := 1) (by norm_num)
          _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have t4 : (n.choose i : ℝ) ≤ Real.exp (i * v3L n) := by
      rw [Real.exp_natCast_mul, S.exp_L]; exact_mod_cast Nat.choose_le_pow _ _
    have t5 : (1 - p) ^ ((u - i) * i) = Real.exp (-(v3q p * ((u : ℝ) - i) * i)) := by
      have : Real.exp (-v3q p) = 1 - p := by unfold v3q; rw [neg_neg, Real.exp_log hp1]
      rw [← this, ← Real.exp_natCast_mul]; congr 1
      rw [Nat.cast_mul, Nat.cast_sub hi4]; ring
    calc _ ≤ ∑ _W ∈ F.filter (fun W => u - (W ∩ A).card = i), (1 - p) ^ ((u - i) * i) :=
          Finset.sum_le_sum t1
      _ = ((F.filter (fun W => u - (W ∩ A).card = i)).card : ℝ) * (1 - p) ^ ((u - i) * i) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A.card.choose (u - i) : ℝ) * n.choose i) * (1 - p) ^ ((u - i) * i) := by
          gcongr; exact_mod_cast t2
      _ ≤ (Real.exp (2 * (v3L n / 10 ^ 20) + i * (v3L n / 10 ^ 20)) * Real.exp (i * v3L n))
            * Real.exp (-(v3q p * ((u : ℝ) - i) * i)) := by rw [t5]; gcongr
      _ = Real.exp (2 * (v3L n / 10 ^ 20) + i * (v3L n / 10 ^ 20) + (i * v3L n
            - v3q p * ((u : ℝ) - i) * i)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have : 0 ≤ v3L n / 10 ^ 20 := by positivity
          linarith
  -- bound every size
  have hu3 : (u : ℝ) ≤ v3L n ^ 3 := (by exact_mod_cast h3 : (u : ℝ) ≤ v3ACut n p).trans S.a_le_cube
  have hbig : ∀ i ∈ (Finset.Icc 1 u).filter (fun i => j ≤ i ∧ 4 * i < u),
      ∑ W ∈ F.filter (fun W => u - (W ∩ A).card = i), avp p 𝒜 W
        ≤ Real.exp (-(if j = 1 then 999 / 1000 else 145 / 100) * v3L n + 1 / 10 ^ 10 * v3L n) := by
    intro i hi
    refine (hfib i hi).trans ?_
    obtain ⟨hi1, hi2, hi3⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi1, hi4⟩ := Finset.mem_Icc.mp hi1
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    -- the factor `e^{i L / 10^20}` is absorbed for each `i`
    have h5 := S.term_large hu hi1 hi3
    rcases Nat.lt_or_ge i 100 with h7 | h7
    · have h8 : (i : ℝ) ≤ 100 := by exact_mod_cast h7.le
      have h9 : (i : ℝ) * (v3L n / 10 ^ 20) ≤ 100 * (v3L n / 10 ^ 20) := by gcongr
      have h10 : -(if i = 1 then 999 / 1000 else 145 / 100) * v3L n
          ≤ -(if j = 1 then 999 / 1000 else 145 / 100 : ℝ) * v3L n := by
        have : (if j = 1 then 999 / 1000 else 145 / 100 : ℝ) ≤ if i = 1 then 999 / 1000 else 145 / 100 := by
          split_ifs <;> first | (exfalso; omega) | norm_num
        nlinarith
      linarith
    · have h8 : (100 : ℝ) ≤ i := by exact_mod_cast h7
      have h11 : 149 / 100 * v3L n ≤ v3q p * ((u : ℝ) - i) := by
        have hiu' : (4 : ℝ) * i ≤ u := by exact_mod_cast hi3.le
        have : v3q p * (3 / 4 * u) ≤ v3q p * ((u : ℝ) - i) := by
          have := S.q_pos; gcongr; linarith
        linarith [(S.q_u hu).1]
      have h12 : (if j = 1 then 999 / 1000 else 145 / 100 : ℝ) ≤ 145 / 100 := by split_ifs <;> norm_num
      nlinarith
  refine (Finset.sum_le_sum hbig).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcardI : (((Finset.Icc 1 u).filter (fun i => j ≤ i ∧ 4 * i < u)).card : ℝ) ≤ Real.exp (v3L n / 10 ^ 20) := by
    have h5 : ((Finset.Icc 1 u).filter (fun i => j ≤ i ∧ 4 * i < u)).card ≤ u :=
      (Finset.card_filter_le _ _).trans (by simp)
    have h6 : (u : ℝ) ≤ v3ACut n p := by exact_mod_cast h3
    have h7 := S.apow (i := 1) (by norm_num)
    rw [pow_one] at h7
    exact (by exact_mod_cast h5 : _ ≤ (u : ℝ)).trans (h6.trans h7)
  calc _ ≤ Real.exp (v3L n / 10 ^ 20)
        * Real.exp (-(if j = 1 then 999 / 1000 else 145 / 100) * v3L n + 1 / 10 ^ 10 * v3L n) := by gcongr
    _ = Real.exp (v3L n / 10 ^ 20 + (-(if j = 1 then 999 / 1000 else 145 / 100) * v3L n
        + 1 / 10 ^ 10 * v3L n)) := (Real.exp_add _ _).symm
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        split_ifs <;> linarith

/-- The sum over all sets of `𝒜`. -/
theorem large_sum (S : SZ n k p) {u : ℕ} (hu : IsLab n p u) {𝒜 : Finset (Finset (Fin n))}
    (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) (hsz : ∀ A ∈ 𝒜, A.card ≤ v3ACut n p)
    (hcard : 𝒜.card ≤ n) {j : ℕ} (hj : 1 ≤ j) :
    ∑ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard u).filter
        (fun W => ∃ A ∈ 𝒜, 3 * u < 4 * (W ∩ A).card ∧ (W ∩ A).card + j ≤ u), avp p 𝒜 W
      ≤ Real.exp ((if j = 1 then 2 / 1000 else -(4 / 10)) * v3L n) := by
  have h1 : ((Finset.univ : Finset (Fin n)).powersetCard u).filter
        (fun W => ∃ A ∈ 𝒜, 3 * u < 4 * (W ∩ A).card ∧ (W ∩ A).card + j ≤ u)
      = 𝒜.biUnion fun A => ((Finset.univ : Finset (Fin n)).powersetCard u).filter
        (fun W => 3 * u < 4 * (W ∩ A).card ∧ (W ∩ A).card + j ≤ u) := by
    ext W; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto
  rw [h1]
  refine (ChiGnpE2E.Corr.sum_biUnion_le fun W _ => avp_nonneg S.hp1 _ _).trans ?_
  refine (Finset.sum_le_sum fun A hA => S.large_one hu hd hA (hsz A hA) hj).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ (n : ℝ) * Real.exp (-(if j = 1 then 998 / 1000 else 14 / 10) * v3L n) := by
        gcongr
    _ = Real.exp (v3L n + -(if j = 1 then 998 / 1000 else 14 / 10) * v3L n) := by
        rw [Real.exp_add, S.exp_L]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        split_ifs <;> linarith

end SZ

end ChiGnpE2E.Corr
