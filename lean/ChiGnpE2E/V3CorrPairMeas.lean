module

public import ChiGnpE2E.V3CorrFarBound
import Mathlib.Tactic

/-!
# The Planted Law of a Pair (`V3CorrPairMeas`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Lemma 14.6 of Paper 13 v4. The product of two planted likelihoods is again a product likelihood. Its
normaliser is at most `(1 - p)^{|B₀|} EX` (`pair_le`), where `B₀` is the set of pairs inside labels of
either matching. After the pairs inside classes have been replaced by bits, the density outside `B₀` is at
most `p`, so no error term arises there (`pair_bits`).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- Thinning by an independent set of deletions with arbitrary rates. -/
theorem pe_thin2 {α : Type*} [DecidableEq α] (D : Finset α) (r τ : α → ℝ) (F : Finset α → ℝ) :
    prodExp D r (fun Y => prodExp D τ (fun R => F (Y \ R))) = prodExp D (fun e => r e * (1 - τ e)) F := by
  induction D using Finset.induction_on generalizing F with
  | empty => simp [pe_empty]
  | insert W D hW ih =>
    rw [pe_insert hW, pe_insert hW (fun e => r e * (1 - τ e)), ← ih, ← ih]
    have h1 : prodExp D r (fun Y => prodExp (insert W D) τ (fun R => F (Y \ R)))
        = prodExp D r (fun Y => prodExp D τ (fun R => F (Y \ R))) := pe_congr fun Y hY => by
      rw [pe_insert hW]
      have : (fun R => F (Y \ insert W R)) = fun R => F (Y \ R) := by
        funext R; congr 1; ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun hx => hW (hx ▸ hY h.1), h.2⟩⟩
      rw [this]; ring
    have h2 : prodExp D r (fun Y => prodExp (insert W D) τ (fun R => F (insert W Y \ R)))
        = (1 - τ W) * prodExp D r (fun Y => prodExp D τ (fun R => F (insert W (Y \ R))))
          + τ W * prodExp D r (fun Y => prodExp D τ (fun R => F (Y \ R))) := by
      rw [← pe_mul, ← pe_mul, ← pe_add]
      refine pe_congr fun Y hY => ?_
      rw [pe_insert hW]
      have hWY : W ∉ Y := fun h => hW (hY h)
      congr 2
      · refine pe_congr fun R hR => ?_
        rw [Finset.insert_sdiff_of_notMem _ fun h => hW (hR h)]
      · refine pe_congr fun R _ => ?_
        congr 1; ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨h | h, h3, h4⟩
          · exact absurd h h3
          · exact ⟨h, h4⟩
        · exact fun h => ⟨Or.inr h.1, fun hx => hWY (hx ▸ h.1), h.2⟩
    rw [h1, h2]; ring

theorem prod_exp_ind {α : Type*} [DecidableEq α] {D X : Finset α} (hX : X ⊆ D) (c : ℝ) :
    ∏ e ∈ D, Real.exp (if e ∈ X then c else 0) = Real.exp (c * X.card) := by
  rw [← Real.exp_sum, ← Finset.sum_filter]
  have : D.filter (fun e => e ∈ X) = X := by
    ext e; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
  rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]

variable {n l₁ l₂ : ℕ} {p : ℝ}

/-- `g(e)`: `g = φ / (1 - φ)` on the pairs of `V`, and `0` elsewhere. -/
noncomputable def ge (V : Finset (Fin n)) (φ : ℝ) (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ indepEdges V then gq φ else 0

theorem aP_eq {M : Finset (Finset (Fin n))} {f : Fin l₁ → Finset (Fin n)} (h : mg (Vm M) f < 1)
    (e : Sym2 (Fin n)) : aP M f e = if e ∈ matchingEdges M then 0 else if e ∈ coloringEdges f then 0
      else 1 + ge (Vm M) (mg (Vm M) f) e := by
  have h2 : 1 - mg (Vm M) f ≠ 0 := by linarith
  unfold aP ge gq
  split_ifs <;> first | rfl | (field_simp; ring)

theorem bP_eq (hp : p < 1) {M : Finset (Finset (Fin n))} {f : Fin l₁ → Finset (Fin n)} (h : mg (Vm M) f < 1)
    (e : Sym2 (Fin n)) : bP p M f e = if e ∈ matchingEdges M then 1 else if e ∈ coloringEdges f then 1 / (1 - p)
      else 1 - zq p * ge (Vm M) (mg (Vm M) f) e := by
  have h2 : 1 - mg (Vm M) f ≠ 0 := by linarith
  have h3 : 1 - p ≠ 0 := by linarith
  unfold bP ge gq zq
  split_ifs <;> first | rfl | (field_simp; ring)

/-- Density of the pair law before the deletion of the classes. -/
noncomputable def rb (p : ℝ) (M₁ M₂ : Finset (Finset (Fin n))) (φ₁ φ₂ : ℝ) (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ matchingEdges M₁ ∪ matchingEdges M₂ then 0
    else p * (1 + ge (Vm M₁) φ₁ e) * (1 + ge (Vm M₂) φ₂ e)
      / (1 + zq p * ge (Vm M₁) φ₁ e * ge (Vm M₂) φ₂ e)

/-- Normaliser of the pair law at one pair. -/
noncomputable def Nn (p : ℝ) (M₁ M₂ : Finset (Finset (Fin n))) (f₁ : Fin l₁ → Finset (Fin n))
    (f₂ : Fin l₂ → Finset (Fin n)) (e : Sym2 (Fin n)) : ℝ :=
  p * (aP M₁ f₁ e * aP M₂ f₂ e) + (1 - p) * (bP p M₁ f₁ e * bP p M₂ f₂ e)

/-- Elementary data for one pair. -/
structure PairOK (n : ℕ) (p : ℝ) (M : Finset (Finset (Fin n))) {l : ℕ} (f : Fin l → Finset (Fin n)) : Prop where
  blk : Blk (Vm M) f
  g0 : 0 ≤ mg (Vm M) f
  g1 : mg (Vm M) f ≤ 1 / 4

section Pair

variable {M₁ M₂ : Finset (Finset (Fin n))} {f₁ : Fin l₁ → Finset (Fin n)} {f₂ : Fin l₂ → Finset (Fin n)}

theorem ge_mem {M : Finset (Finset (Fin n))} {l : ℕ} {f : Fin l → Finset (Fin n)} (H : PairOK n p M f)
    (e : Sym2 (Fin n)) : 0 ≤ ge (Vm M) (mg (Vm M) f) e ∧ ge (Vm M) (mg (Vm M) f) e ≤ 1 / 3 := by
  obtain ⟨a1, -, a3⟩ := gq_facts H.g0 H.g1
  unfold ge; split_ifs
  · exact ⟨H.g0.trans a1, by linarith [H.g1]⟩
  · norm_num

set_option linter.unusedSimpArgs false in
/-- Bounds for the normaliser at one pair: positivity, and the factor of `EX`. -/
theorem Nn_facts (hp0 : 0 < p) (hp1 : p ≤ 1 / 6) (H₁ : PairOK n p M₁ f₁) (H₂ : PairOK n p M₂ f₂)
    (e : Sym2 (Fin n)) : 0 < Nn p M₁ M₂ f₁ f₂ e ∧
      Nn p M₁ M₂ f₁ f₂ e ≤ (if e ∈ matchingEdges M₁ ∪ matchingEdges M₂ then 1 - p else 1)
        * (Real.exp (if e ∈ coloringEdges f₁ ∩ coloringEdges f₂ then qpr p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) else 0)
          * Real.exp (if e ∈ coloringEdges f₁ ∩ matchingEdges M₂ then qpr p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) else 0)
          * Real.exp (if e ∈ coloringEdges f₂ ∩ matchingEdges M₁ then qpr p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) else 0)
          * Real.exp (if e ∈ SZ.TT2 M₁ M₂ then zq p * gq (mg (Vm M₁) f₁) * gq (mg (Vm M₂) f₂) else 0)
          * Real.exp (if e ∈ coloringEdges f₁ ∩ SZ.TT2 M₁ M₂ then -(zq p * gq (mg (Vm M₂) f₂)) else 0)
          * Real.exp (if e ∈ coloringEdges f₂ ∩ SZ.TT2 M₁ M₂ then -(zq p * gq (mg (Vm M₁) f₁)) else 0)
          * Real.exp (if e ∈ indepEdges (Vm M₁) ∩ matchingEdges M₂ then -(zq p * gq (mg (Vm M₁) f₁)) else 0)
          * Real.exp (if e ∈ indepEdges (Vm M₂) ∩ matchingEdges M₁ then -(zq p * gq (mg (Vm M₂) f₂)) else 0)) := by
  have h1p : 0 < 1 - p := by linarith
  obtain ⟨a1, -, a3⟩ := gq_facts H₁.g0 H₁.g1
  obtain ⟨b1, -, b3⟩ := gq_facts H₂.g0 H₂.g1
  have hz0 : 0 < zq p := div_pos hp0 h1p
  have hz1 : zq p ≤ 1 / 5 := by unfold zq; rw [div_le_iff₀ h1p]; linarith
  have hq : Real.exp (v3q p) = (1 - p)⁻¹ := by unfold v3q; rw [Real.exp_neg, Real.exp_log h1p]
  set g₁ := gq (mg (Vm M₁) f₁) with hg₁
  set g₂ := gq (mg (Vm M₂) f₂) with hg₂
  have g10 : 0 ≤ g₁ := H₁.g0.trans a1
  have g20 : 0 ≤ g₂ := H₂.g0.trans b1
  have g11 : g₁ ≤ 1 / 3 := by linarith [H₁.g1]
  have g21 : g₂ ≤ 1 / 3 := by linarith [H₂.g1]
  have zg1 : zq p * g₁ ≤ 1 / 15 := by nlinarith
  have zg2 : zq p * g₂ ≤ 1 / 15 := by nlinarith
  have zg10 : 0 ≤ zq p * g₁ := mul_nonneg hz0.le g10
  have zg20 : 0 ≤ zq p * g₂ := mul_nonneg hz0.le g20
  have hT : e ∈ SZ.TT2 M₁ M₂ ↔ e ∈ indepEdges (Vm M₁) ∧ e ∈ indepEdges (Vm M₂) := by
    change e ∈ indepEdges (Vm M₁ ∩ Vm M₂) ↔ _
    rw [← iE_inter, Finset.mem_inter]
  have hU1 : e ∈ coloringEdges f₁ → e ∈ indepEdges (Vm M₁) := fun h => cE_sub H₁.blk h
  have hU2 : e ∈ coloringEdges f₂ → e ∈ indepEdges (Vm M₂) := fun h => cE_sub H₂.blk h
  have hV1 : e ∈ indepEdges (Vm M₁) → e ∉ matchingEdges M₁ := iV_not_mE
  have hV2 : e ∈ indepEdges (Vm M₂) → e ∉ matchingEdges M₂ := iV_not_mE
  have ex1 : ∀ x : ℝ, 1 + x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have ex2 : 1 - zq p * g₂ ≤ Real.exp (-(zq p * g₂)) := by linarith [ex1 (-(zq p * g₂))]
  have ex3 : 1 - zq p * g₁ ≤ Real.exp (-(zq p * g₁)) := by linarith [ex1 (-(zq p * g₁))]
  have ex4 : 1 + zq p * g₁ * g₂ ≤ Real.exp (zq p * g₁ * g₂) := ex1 _
  have zgg : 0 ≤ zq p * g₁ * g₂ := mul_nonneg zg10 g20
  have hid : ∀ x y : ℝ, p * ((1 + x) * (1 + y)) + (1 - p) * ((1 - zq p * x) * (1 - zq p * y)) = 1 + zq p * x * y := by
    intro x y; unfold zq; field_simp; ring
  unfold Nn
  rw [aP_eq (by linarith [H₁.g1]) e, aP_eq (by linarith [H₂.g1]) e, bP_eq (by linarith) (by linarith [H₁.g1]) e,
    bP_eq (by linarith) (by linarith [H₂.g1]) e]
  unfold ge
  rw [← hg₁, ← hg₂]
  simp only [Finset.mem_union, Finset.mem_inter, hT]
  by_cases m1 : e ∈ matchingEdges M₁
  · have v1 : e ∉ indepEdges (Vm M₁) := fun h => hV1 h m1
    have u1 : e ∉ coloringEdges f₁ := fun h => v1 (hU1 h)
    by_cases m2 : e ∈ matchingEdges M₂
    · have v2 : e ∉ indepEdges (Vm M₂) := fun h => hV2 h m2
      have u2 : e ∉ coloringEdges f₂ := fun h => v2 (hU2 h)
      simp [m1, m2, v1, v2, u1, u2]; linarith
    · by_cases u2 : e ∈ coloringEdges f₂
      · have v2 := hU2 u2
        simp only [m1, m2, v1, v2, u1, u2, ite_true, ite_false, true_or, and_true, and_false, true_and, false_and,
          mul_zero, zero_mul, zero_add, Real.exp_zero, mul_one, one_mul, and_self]
        rw [mul_one_div_cancel h1p.ne']
        refine ⟨one_pos, ?_⟩
        have e1 : Real.exp (qpr p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂)) * Real.exp (-(zq p * g₂))
            = (1 - p)⁻¹ * Real.exp (zq p * g₁) := by
          rw [← hq, ← Real.exp_add, ← Real.exp_add]; congr 1; unfold qpr; ring
        rw [e1, ← mul_assoc, mul_inv_cancel₀ h1p.ne', one_mul]
        exact Real.one_le_exp zg10
      · by_cases v2 : e ∈ indepEdges (Vm M₂)
        · simp only [m1, m2, v1, v2, u1, u2, ite_true, ite_false, true_or, and_true, and_false, true_and, false_and,
            mul_zero, zero_mul, zero_add, Real.exp_zero, mul_one, one_mul, and_self]
          exact ⟨mul_pos h1p (by linarith), mul_le_mul_of_nonneg_left ex2 h1p.le⟩
        · simp [m1, m2, v1, v2, u1, u2]; linarith
  · by_cases m2 : e ∈ matchingEdges M₂
    · have v2 : e ∉ indepEdges (Vm M₂) := fun h => hV2 h m2
      have u2 : e ∉ coloringEdges f₂ := fun h => v2 (hU2 h)
      by_cases u1 : e ∈ coloringEdges f₁
      · have v1 := hU1 u1
        simp only [m1, m2, v1, v2, u1, u2, ite_true, ite_false, or_true, and_true, and_false, true_and, false_and,
          mul_zero, zero_mul, zero_add, Real.exp_zero, mul_one, one_mul, and_self]
        rw [mul_one_div_cancel h1p.ne']
        refine ⟨one_pos, ?_⟩
        have e1 : Real.exp (qpr p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂)) * Real.exp (-(zq p * g₁))
            = (1 - p)⁻¹ * Real.exp (zq p * g₂) := by
          rw [← hq, ← Real.exp_add, ← Real.exp_add]; congr 1; unfold qpr; ring
        rw [e1, ← mul_assoc, mul_inv_cancel₀ h1p.ne', one_mul]
        exact Real.one_le_exp zg20
      · by_cases v1 : e ∈ indepEdges (Vm M₁)
        · simp only [m1, m2, v1, v2, u1, u2, ite_true, ite_false, or_true, and_true, and_false, true_and, false_and,
            mul_zero, zero_mul, zero_add, Real.exp_zero, mul_one, one_mul, and_self]
          exact ⟨mul_pos h1p (by linarith), mul_le_mul_of_nonneg_left ex3 h1p.le⟩
        · simp [m1, m2, v1, v2, u1, u2]; linarith
    · by_cases u1 : e ∈ coloringEdges f₁
      · have v1 := hU1 u1
        by_cases u2 : e ∈ coloringEdges f₂
        · have v2 := hU2 u2
          simp only [m1, m2, v1, v2, u1, u2, ite_true, ite_false, or_self, and_false,
            mul_zero, zero_mul, zero_add, Real.exp_zero, mul_one, one_mul, and_self]
          have e2 : (1 - p) * (1 / (1 - p) * (1 / (1 - p))) = (1 - p)⁻¹ := by field_simp
          rw [e2]
          refine ⟨inv_pos.mpr h1p, ?_⟩
          have e1 : Real.exp (qpr p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂)) * Real.exp (zq p * g₁ * g₂)
              * Real.exp (-(zq p * g₂)) * Real.exp (-(zq p * g₁)) = (1 - p)⁻¹ * Real.exp (zq p * g₁ * g₂) := by
            rw [← hq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; unfold qpr; ring
          rw [e1]
          exact le_mul_of_one_le_right (inv_pos.mpr h1p).le (Real.one_le_exp zgg)
        · by_cases v2 : e ∈ indepEdges (Vm M₂)
          · simp only [m1, m2, v1, v2, u1, u2, ite_true, ite_false, or_self, and_true, and_false,
              mul_zero, zero_mul, zero_add, Real.exp_zero, mul_one, one_mul, and_self]
            have e2 : (1 - p) * (1 / (1 - p) * (1 - zq p * g₂)) = 1 - zq p * g₂ := by field_simp
            rw [e2]
            refine ⟨by linarith, ex2.trans ?_⟩
            exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp zgg)
          · simp only [m1, m2, v1, v2, u1, u2, ite_true, ite_false, or_self, and_true, and_false,
              mul_zero, zero_mul, zero_add, Real.exp_zero, mul_one, sub_zero]
            rw [mul_one_div_cancel h1p.ne']; norm_num
      · by_cases u2 : e ∈ coloringEdges f₂
        · have v2 := hU2 u2
          by_cases v1 : e ∈ indepEdges (Vm M₁)
          · simp only [m1, m2, v1, v2, u1, u2, ite_true, ite_false, or_self, and_true, and_false,
              mul_zero, zero_add, Real.exp_zero, mul_one, one_mul, and_self]
            have e2 : (1 - p) * ((1 - zq p * g₁) * (1 / (1 - p))) = 1 - zq p * g₁ := by field_simp
            rw [e2]
            refine ⟨by linarith, ex3.trans ?_⟩
            exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp zgg)
          · simp only [m1, m2, v1, v2, u1, u2, ite_true, ite_false, or_self, and_true, and_false,
              mul_zero, zero_add, Real.exp_zero, mul_one, one_mul, sub_zero]
            rw [mul_one_div_cancel h1p.ne']; norm_num
        · simp only [m1, m2, u1, u2, ite_false, or_self, and_false, false_and, Real.exp_zero, mul_one, one_mul]
          rw [hid]
          by_cases v1 : e ∈ indepEdges (Vm M₁) <;> by_cases v2 : e ∈ indepEdges (Vm M₂) <;>
            simp only [v1, v2, ite_true, ite_false, and_true, and_false, mul_zero, zero_mul, add_zero, Real.exp_zero]
          · exact ⟨by linarith, ex4⟩
          · norm_num
          · norm_num
          · norm_num

end Pair

end ChiGnpE2E.Corr
