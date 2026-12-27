module

public import ChiGnpE2E.V3CorrPlant
import Mathlib.Tactic

/-!
# First Moment at Every Floor (`V3CorrGood`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Lemma 14.5 of Paper 13 v4, uniformly in the floor `B > 0` and for both exponents `i ∈ {1, 2}`:

`(1 - ε) E[R (R + B)^{-i}] ≤ E[Y_i(B)] ≤ (1 + ε) E[R (R + B)^{-i}]`, `ε = e^{-0.002 L}`.

The exponent `2` gives `E[Y(B) U]` directly, since `Y₁ U = Y₁ - B Y₂` for `U = R / (R + B)`. The
difference quotient in `B` of the paper is therefore not needed (`YY_mul_U`). It would also follow,
because the bounds hold at every floor.

Failure of the planted graph is compared with the reciprocal by Harris' inequality under the planted
law itself. This replaces the strong base graphs and the reverse sampling of Section 14.4.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {n k : ℕ} {p : ℝ}

/-- Indicator that `E` passes. -/
noncomputable def pI (n k : ℕ) (p : ℝ) (E : Finset (Sym2 (Fin n))) : ℝ := if Pass n k p E then 1 else 0

theorem hit_local {V : Finset (Fin n)} {l : ℕ} {f : Fin l → Finset (Fin n)} {W : Finset (Fin n)}
    {π π' : Equiv.Perm (Nm V)} (h : ∀ x : Nm V, x.val ∈ W → π x = π' x) :
    indepEdges W ∩ coloringEdges (Cl f π) = indepEdges W ∩ coloringEdges (Cl f π') := by
  have key : ∀ c, ∀ u ∈ W, (u ∈ Cl f π c ↔ u ∈ Cl f π' c) := fun c u hu => by
    rw [mem_Cl, mem_Cl]
    exact exists_congr fun hx => by rw [h ⟨u, hx⟩ hu]
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_inter]
    refine and_congr_right fun he => ?_
    obtain ⟨-, hu, hv⟩ := mem_iE.mp he
    rw [mem_cE, mem_cE]
    exact exists_congr fun c => by rw [key c u hu, key c v hv]

namespace SZ

/-- Price of the labels all of whose edges are hit, with at least two hit pairs. It is decreasing in the
edge set, unlike the price of the labels that are created. -/
noncomputable def XD (n k : ℕ) (p : ℝ) (U E : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ W ∈ labels n (v3ACut n p), price n k p W.card *
    (if E ∩ indepEdges W ⊆ U ∧ 2 ≤ (indepEdges W ∩ U).card then 1 else 0)

theorem XX_le_XD (S : SZ n k p) (E U : Finset (Sym2 (Fin n))) : XX n k p E U ≤ XD n k p U E := by
  unfold XX XD
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun W hW => ?_
  have hP := S.pr_nonneg hW
  split_ifs with h1 h2 h2
  · linarith
  · exfalso; refine h2 ⟨h1.2, h1.1.trans (Finset.card_le_card fun x hx => ?_)⟩
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, h1.2 hx⟩
  · linarith
  · simp

theorem XD_anti (S : SZ n k p) (U : Finset (Sym2 (Fin n))) : Antitone (XD n k p U) := fun E E' h => by
  refine Finset.sum_le_sum fun W hW => mul_le_mul_of_nonneg_left ?_ (S.pr_nonneg hW)
  by_cases h1 : E' ∩ indepEdges W ⊆ U ∧ 2 ≤ (indepEdges W ∩ U).card
  · rw [ite_eq_left h1, ite_eq_left ⟨(Finset.inter_subset_inter_right h).trans h1.1, h1.2⟩]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

theorem XD_nonneg (S : SZ n k p) (U E : Finset (Sym2 (Fin n))) : 0 ≤ XD n k p U E :=
  Finset.sum_nonneg fun W hW => mul_nonneg (S.pr_nonneg hW) (by split_ifs <;> norm_num)

variable {M : Finset (Finset (Fin n))} {f : Fin (k - M.card) → Finset (Fin n)}

theorem cE_image {l : ℕ} (f : Fin l → Finset (Fin n)) :
    coloringEdges f = matchingEdges (Finset.univ.image f) := by
  unfold coloringEdges matchingEdges; rw [Finset.image_biUnion]

/-- The expected price of the labels created by at least two hits of one coloring. -/
theorem XD_mean (S : SZ n k p) (hM : M ∈ Mt n p) (H : ColF n k p M f) {r : Sym2 (Fin n) → ℝ}
    (hr : PlD p M r) : prodExp (edgePairs n) r (XD n k p (coloringEdges f)) ≤ Real.exp (-(35 / 100) * v3L n) := by
  have F := S.fam_all hM H.blk H.hi
  have hr01 := S.pld_prob hr
  have hsub : Finset.univ.image f ⊆ famOf M f := Finset.subset_union_right
  have hsz : ∀ A ∈ Finset.univ.image f, A.card ≤ cap n p := fun A hA => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hA; exact H.hi c
  refine le_trans ?_ (S.ov_two F hsub hsz)
  unfold XD
  rw [pe_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun W hW => ?_
  have hP := S.pr_nonneg hW
  have hcard : (indepEdges W ∩ coloringEdges f).card = ∑ A ∈ Finset.univ.image f, (W ∩ A).card.choose 2 := by
    rw [cE_image, card_inter_mE (F.dis.subset (by exact_mod_cast hsub))]
  rw [pe_mul]
  split_ifs with h1
  · refine mul_le_mul_of_nonneg_left ?_ hP
    have h2 : 2 ≤ (indepEdges W ∩ coloringEdges f).card := by rw [hcard]; exact h1
    set Q := indepEdges W \ matchingEdges (famOf M f) with hQ
    have hQs : Q ⊆ edgePairs n := Finset.sdiff_subset.trans (iE_sub W)
    have h3 := pe_avoid hQs r
    calc _ ≤ prodExp (edgePairs n) r (fun Y => if Disjoint Q Y then (1 : ℝ) else 0) := by
          refine pe_mono hr01 fun E _ => ?_
          by_cases h4 : E ∩ indepEdges W ⊆ coloringEdges f ∧ 2 ≤ (indepEdges W ∩ coloringEdges f).card
          · rw [ite_eq_left h4, ite_eq_left]
            refine Finset.disjoint_left.mpr fun x hx hxE => ?_
            obtain ⟨h5, h6⟩ := Finset.mem_sdiff.mp hx
            rw [mE_famOf, Finset.mem_union, not_or] at h6
            exact h6.2 (h4.1 (Finset.mem_inter.mpr ⟨hxE, h5⟩))
          · rw [ite_eq_right h4]; split_ifs <;> norm_num
      _ = ∏ e ∈ Q, (1 - r e) := h3
      _ ≤ ∏ _e ∈ Q, (1 - p) := Finset.prod_le_prod₀ (fun e he => by linarith [(hr01 e (hQs he)).2])
          fun e he => by
            have h5 := (Finset.mem_sdiff.mp he).2
            rw [mE_famOf, Finset.mem_union, not_or] at h5
            linarith [((hr e (hQs he)).2 h5.1).1]
      _ = avp p (famOf M f) W := by rw [Finset.prod_const]; rfl
  · have h2 : ¬ 2 ≤ (indepEdges W ∩ coloringEdges f).card := by rw [hcard]; exact h1
    rw [pe_congr (g := fun _ => (0 : ℝ)) fun E _ => ite_eq_right fun h => h2 h.2, pe_const, mul_zero]

/-! ### Part 1: Replacement for the reciprocal -/

/-- `Q(E)`: average of the artificial reciprocal under independent bits. -/
noncomputable def Qa (n k : ℕ) (p B : ℝ) (i : ℕ) (V : Finset (Fin n)) (φ : ℝ) (E : Finset (Sym2 (Fin n))) : ℝ :=
  prodExp (edgePairs n) (rate V φ) (Ka n k p E B i)

/-- `Qt(E)`: average of the true reciprocal under independent bits. -/
noncomputable def Qt (n k : ℕ) (p B : ℝ) (i : ℕ) (V : Finset (Fin n)) (φ : ℝ) (E : Finset (Sym2 (Fin n))) : ℝ :=
  prodExp (edgePairs n) (rate V φ) (fun b => Kt n k p B i (E \ b))

theorem Qt_mono (S : SZ n k p) {B : ℝ} (hB : 0 < B) (i : ℕ) (H : ColF n k p M f) :
    Monotone (Qt n k p B i (Vm M) (mg (Vm M) f)) := fun E E' h =>
  pe_mono (fun e _ => ⟨(S.rate_le H e).1, (S.rate_le H e).2.trans (by linarith [S.rr_facts.2.1])⟩)
    fun _ _ => S.Kt_mono hB i (Finset.sdiff_subset_sdiff h le_rfl)

theorem Qt_pos (S : SZ n k p) {B : ℝ} (hB : 0 < B) (i : ℕ) (H : ColF n k p M f) (E : Finset (Sym2 (Fin n))) :
    0 < Qt n k p B i (Vm M) (mg (Vm M) f) E :=
  pe_pos (fun e _ => ⟨(S.rate_le H e).1, (S.rate_le H e).2.trans (by linarith [S.rr_facts.2.1])⟩)
    fun _ => S.Kt_pos hB i _

theorem Qa_le (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (hP : Pass n k p E) {B : ℝ}
    (hB : 0 < B) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) (H : ColF n k p M f) :
    Qa n k p B i (Vm M) (mg (Vm M) f) E
      ≤ (1 + Real.exp (-(1 / 2) * v3L n)) * Qt n k p B i (Vm M) (mg (Vm M) f) E :=
  S.bits_true hE hP (fun e => (S.rate_le H e).1) (fun e => (S.rate_le H e).2.trans
    (by linarith [S.rr_facts.1])) hB hi1 hi2

/-- Upper bound for one coloring over a passing graph. -/
theorem row_up (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (hP : Pass n k p E) {B : ℝ}
    (hB : 0 < B) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) (H : ColF n k p M f) :
    pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => Kt n k p B i (E \ coloringEdges (Cl f π)))
      ≤ (1 + Real.exp (-(1 / 10) * v3L n)) * Qt n k p B i (Vm M) (mg (Vm M) f) E := by
  have hL := S.L_pos
  have R := S.one_row hE hP H (h := hw n k p E) (fun e => by linarith [S.rr_facts.1])
    (S.Ka_mixed E hB hi1 hi2) (by norm_num)
  have h1 := R.hi ∅ (fun _ => 1) (by simp; positivity) (fun _ => zero_le_one) fun _ _ _ => rfl
  rw [pavg_const compat_empty, mul_one] at h1
  have h2 := S.Qa_le hE hP hB hi1 hi2 H
  have hQt := (S.Qt_pos hB i H E).le
  set x := Real.exp (-(2 / 10) * v3L n) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : Real.exp (-(1 / 2) * v3L n) ≤ x := Real.exp_le_exp.mpr (by linarith)
  have h4 : 3 * x ≤ Real.exp (-(1 / 10) * v3L n) := by
    calc 3 * x ≤ Real.exp (1 / 10 * v3L n) * x := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = _ := by rw [hx, ← Real.exp_add]; congr 1; ring
  calc _ ≤ pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => 1 * Ka n k p E B i (coloringEdges (Cl f π))) :=
        pavg_mono fun π _ => by rw [one_mul]; exact S.Ka_ge hE hB i _
    _ ≤ (1 + x) * Qa n k p B i (Vm M) (mg (Vm M) f) E := h1
    _ ≤ (1 + x) * ((1 + Real.exp (-(1 / 2) * v3L n)) * Qt n k p B i (Vm M) (mg (Vm M) f) E) := by gcongr
    _ = ((1 + x) * (1 + Real.exp (-(1 / 2) * v3L n))) * Qt n k p B i (Vm M) (mg (Vm M) f) E := by ring
    _ ≤ _ := by gcongr; nlinarith

/-- Lower bound for one coloring over a passing graph. -/
theorem row_low (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (hP : Pass n k p E) {B : ℝ}
    (hB : 0 < B) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) (H : ColF n k p M f) :
    (1 - Real.exp (-(3 / 10) * v3L n)
        - 8 * pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => XD n k p (coloringEdges (Cl f π)) E))
        * Qt n k p B i (Vm M) (mg (Vm M) f) E
      ≤ pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => Kt n k p B i (E \ coloringEdges (Cl f π))) := by
  have hL := S.L_pos
  have hK := S.Ka_mixed E hB hi1 hi2
  have R := S.one_row hE hP H (h := hw n k p E) (fun e => by linarith [S.rr_facts.1]) hK (by norm_num)
  have hi : (i : ℝ) ≤ 2 := by exact_mod_cast hi2
  have h1 := R.lo
  set Q := prodExp (edgePairs n) (rate (Vm M) (mg (Vm M) f)) (Ka n k p E B i) with hQ
  have h01 : Prob01 (edgePairs n) (rate (Vm M) (mg (Vm M) f)) := fun e _ =>
    ⟨(S.rate_le H e).1, (S.rate_le H e).2.trans (by linarith [S.rr_facts.2.1])⟩
  have hQt := (S.Qt_pos hB i H E).le
  have hQQ : Qt n k p B i (Vm M) (mg (Vm M) f) E ≤ Q := pe_mono h01 fun D _ => S.Ka_ge hE hB i D
  have hQ2 : Q ≤ 2 * Qt n k p B i (Vm M) (mg (Vm M) f) E :=
    (S.Qa_le hE hP hB hi1 hi2 H).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.exp_le_one_iff.mpr (show -(1 / 2) * v3L n ≤ 0 by linarith)]) hQt)
  set X := pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => XD n k p (coloringEdges (Cl f π)) E) with hX
  have hX0 : 0 ≤ X := pavg_nonneg fun π _ => S.XD_nonneg _ _
  -- the multiply created labels
  have h2 : pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => XD n k p (coloringEdges (Cl f π)) E
      * Ka n k p E B i (coloringEdges (Cl f π))) ≤ 2 * Q * X := by
    have e1 : (fun π : Equiv.Perm (Nm (Vm M)) => XD n k p (coloringEdges (Cl f π)) E
        * Ka n k p E B i (coloringEdges (Cl f π)))
        = fun π => ∑ W ∈ labels n (v3ACut n p), price n k p W.card *
          ((if E ∩ indepEdges W ⊆ coloringEdges (Cl f π) ∧ 2 ≤ (indepEdges W ∩ coloringEdges (Cl f π)).card
            then 1 else 0) * Ka n k p E B i (coloringEdges (Cl f π))) := by
      funext π; unfold XD; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun W _ => by ring
    rw [e1, pavg_sum, hX]
    unfold XD
    rw [pavg_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun W hW => ?_
    rw [pavg_const_mul, pavg_const_mul]
    have hWc : (W.card : ℝ) ≤ Real.exp (1 / 10 * v3L n) := by
      have a1 : (W.card : ℝ) ≤ v3ACut n p := by exact_mod_cast card_le_of_mem_labels hW
      have a2 := S.apow (i := 1) (by norm_num)
      rw [pow_one] at a2
      exact a1.trans (a2.trans (Real.exp_le_exp.mpr (by linarith)))
    have h3 := R.hi W (fun π => if E ∩ indepEdges W ⊆ coloringEdges (Cl f π) ∧
        2 ≤ (indepEdges W ∩ coloringEdges (Cl f π)).card then 1 else 0) hWc
      (fun π => by split_ifs <;> norm_num) fun π π' h => by
        have h4 := hit_local (f := f) (W := W) h
        have h5 : ∀ U : Finset (Sym2 (Fin n)), E ∩ indepEdges W ⊆ U ↔ E ∩ indepEdges W ⊆ indepEdges W ∩ U :=
          fun U => ⟨fun a => Finset.subset_inter Finset.inter_subset_right a,
            fun a => a.trans Finset.inter_subset_right⟩
        have h6 : (E ∩ indepEdges W ⊆ coloringEdges (Cl f π) ∧ 2 ≤ (indepEdges W ∩ coloringEdges (Cl f π)).card)
            ↔ E ∩ indepEdges W ⊆ coloringEdges (Cl f π') ∧ 2 ≤ (indepEdges W ∩ coloringEdges (Cl f π')).card := by
          rw [h5 (coloringEdges (Cl f π)), h5 (coloringEdges (Cl f π')), h4]
        by_cases h7 : E ∩ indepEdges W ⊆ coloringEdges (Cl f π) ∧ 2 ≤ (indepEdges W ∩ coloringEdges (Cl f π)).card
        · rw [ite_eq_left h7, ite_eq_left (h6.mp h7)]
        · rw [ite_eq_right h7, ite_eq_right fun h => h7 (h6.mpr h)]
    set A := pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => if E ∩ indepEdges W ⊆ coloringEdges (Cl f π) ∧
        2 ≤ (indepEdges W ∩ coloringEdges (Cl f π)).card then (1 : ℝ) else 0) with hA
    have hA0 : 0 ≤ A := pavg_nonneg fun π _ => by split_ifs <;> norm_num
    have hQ0 : 0 ≤ Q := hQt.trans hQQ
    have h6 : Real.exp (-(2 / 10) * v3L n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hPW := S.pr_nonneg hW
    calc _ ≤ price n k p W.card * ((1 + Real.exp (-(2 / 10) * v3L n)) * Q * A) := by gcongr
      _ ≤ price n k p W.card * (2 * Q * A) := by gcongr; linarith
      _ = _ := by ring
  have h7 : pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => Ka n k p E B i (coloringEdges (Cl f π)))
      - 2 * pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => XD n k p (coloringEdges (Cl f π)) E
        * Ka n k p E B i (coloringEdges (Cl f π)))
      ≤ pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => Kt n k p B i (E \ coloringEdges (Cl f π))) := by
    rw [← pavg_const_mul, ← pavg_sub]
    refine pavg_mono fun π _ => le_trans ?_ (S.Ka_le hE hB i (coloringEdges (Cl f π)))
    have a1 := S.XX_le_XD E (coloringEdges (Cl f π))
    have a2 := (hK.pos (coloringEdges (Cl f π))).le
    have a3 := S.XD_nonneg (coloringEdges (Cl f π)) E
    have a4 : (i : ℝ) * XX n k p E (coloringEdges (Cl f π)) ≤ 2 * XD n k p (coloringEdges (Cl f π)) E := by
      have : 0 ≤ XX n k p E (coloringEdges (Cl f π)) :=
        Finset.sum_nonneg fun W hW => S.pr_nonneg (Finset.mem_filter.mp hW).1
      nlinarith
    have a5 := mul_le_mul_of_nonneg_left a4 a2
    linarith
  set y := Real.exp (-(3 / 10) * v3L n) with hy
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have a6 : (1 - y) * Qt n k p B i (Vm M) (mg (Vm M) f) E ≤ (1 - y) * Q :=
    mul_le_mul_of_nonneg_left hQQ (by linarith)
  have a7 : 4 * Q * X ≤ 8 * X * Qt n k p B i (Vm M) (mg (Vm M) f) E := by nlinarith
  linarith

end SZ

end ChiGnpE2E.Corr
