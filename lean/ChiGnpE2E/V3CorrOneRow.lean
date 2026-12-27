module

public import ChiGnpE2E.V3CorrTilt
public import ChiGnpE2E.V3CorrHist
import Mathlib.Tactic

/-!
# One Row over a Passing Graph (`V3CorrOneRow`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Lemma 14.1 of Paper 13 v4 specialised to the row of a coloring with the rounded histogram, over a
passing graph: the hits can be replaced by independent bits, also in the presence of an event that
depends on at most `n^{0.1}` names (`OneRow.hi`, `OneRow.lo`).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- Rates of independent bits on the pairs inside `V`. -/
noncomputable def rate {n : ℕ} (V : Finset (Fin n)) (φ : ℝ) (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ indepEdges V then φ else 0

theorem pse_prod {α : Type*} [DecidableEq α] {D T : Finset α} (hT : T ⊆ D) (φ : ℝ) (K : Finset α → ℝ) :
    powersetExp T φ K = prodExp D (fun e => if e ∈ T then φ else 0) K := by
  have h1 : D = T ∪ D \ T := (Finset.union_sdiff_of_subset hT).symm
  rw [h1, pe_union Finset.disjoint_sdiff]
  have h2 : ∀ X, prodExp (D \ T) (fun e => if e ∈ T then φ else 0) (fun Y => K (X ∪ Y)) = K X := fun X => by
    rw [pe_congr_r (r' := fun _ => (0 : ℝ)) fun e he => ite_eq_right (Finset.mem_sdiff.mp he).2, pe_zero,
      Finset.union_empty]
  simp_rw [h2]
  exact (pe_uniform (fun e he => ite_eq_left he) K).symm

/-- Consequences of Lemma 14.1 for one row. `φ` is the marginal hit probability. -/
structure OneRow (n k : ℕ) (p : ℝ) (M : Finset (Finset (Fin n))) (f : Fin (k - M.card) → Finset (Fin n))
    (φ : ℝ) (K : Finset (Sym2 (Fin n)) → ℝ) : Prop where
  lo : (1 - Real.exp (-(3 / 10) * v3L n)) * prodExp (edgePairs n) (rate (Vm M) φ) K
    ≤ pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => K (coloringEdges (Cl f π)))
  hi : ∀ (X : Finset (Fin n)) (g : Equiv.Perm (Nm (Vm M)) → ℝ), (X.card : ℝ) ≤ Real.exp (1 / 10 * v3L n) →
    (∀ π, 0 ≤ g π) → (∀ π π' : Equiv.Perm (Nm (Vm M)), (∀ x, x.val ∈ X → π x = π' x) → g π = g π') →
    pavg ∅ (fun π => g π * K (coloringEdges (Cl f π)))
      ≤ (1 + Real.exp (-(2 / 10) * v3L n)) * prodExp (edgePairs n) (rate (Vm M) φ) K * pavg ∅ g

/-- The marginal hit probability of a coloring. -/
noncomputable def mg {n l : ℕ} (V : Finset (Fin n)) (f : Fin l → Finset (Fin n)) : ℝ :=
  2 * ((coloringEdges f).card : ℝ) / ((V.card : ℝ) * ((V.card : ℝ) - 1))

theorem card_star {n : ℕ} (V : Finset (Fin n)) (v : Fin n) :
    ((indepEdges V).filter (fun e => v ∈ e)).card ≤ n := by
  have h : (indepEdges V).filter (fun e => v ∈ e) ⊆ (Finset.univ : Finset (Fin n)).image fun u => s(v, u) := by
    intro e he
    obtain ⟨-, h2⟩ := Finset.mem_filter.mp he
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp h2
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem tenth_le (S : SZ n k p) : Real.exp (-(1 / 10) * v3L n) ≤ 1 / 100 := by
  have h := S.const_le (c := 100) (x := 1 / 10) (by norm_num) (by norm_num)
  have e : Real.exp (-(1 / 10) * v3L n) = (Real.exp (1 / 10 * v3L n))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [e]
  exact (inv_anti₀ (by norm_num) h).trans (by norm_num)

theorem vm_facts (S : SZ n k p) {M : Finset (Finset (Fin n))} {f : Fin (k - M.card) → Finset (Fin n)}
    (H : ColF n k p M f) : (Vm M).Nonempty ∧ (n : ℝ) / 2 ≤ (Vm M).card ∧ (10 : ℝ) ^ 50 ≤ (Vm M).card := by
  have h1 := H.vlo
  have h2 := S.n_ge
  refine ⟨Finset.card_pos.mp ?_, by linarith, by linarith⟩
  have : (0 : ℝ) < (Vm M).card := by linarith
  exact_mod_cast this

theorem mg_eq (H : ColF n k p M f) (hV : (Vm M).Nonempty) : (prow (Vm M) hV f).marg = mg (Vm M) f :=
  marg_eq' H.blk hV

/-- The marginal is at most `ρ / 4`. -/
theorem mg_le (S : SZ n k p) {M : Finset (Finset (Fin n))} {f : Fin (k - M.card) → Finset (Fin n)}
    (H : ColF n k p M f) : 0 ≤ mg (Vm M) f ∧ mg (Vm M) f ≤ 2 * v3ACut n p / n ∧
      mg (Vm M) f ≤ rr n / 4 := by
  obtain ⟨hV, h1, h2⟩ := S.vm_facts H
  have hn := S.n_pos
  have ha0 : (0 : ℝ) ≤ v3ACut n p := Nat.cast_nonneg _
  have hcap : ∀ c, (f c).card ≤ v3ACut n p := fun c => by have := H.hi c; unfold cap at this; omega
  have hok := prow_ok H.blk hV hcap (Δ := 0) (h := fun _ => 0) (by simp)
  have hc : (Fintype.card (Nm (Vm M)) : ℝ) = (Vm M).card := by rw [card_Nm]
  have h3 := marg_le hok (by rw [hc]; linarith)
  have h4 := marg_nonneg (by rw [hc]; linarith) (prow (Vm M) hV f)
  rw [mg_eq H hV, hc] at h3
  rw [mg_eq H hV] at h4
  have h5 : mg (Vm M) f ≤ 2 * v3ACut n p / n := by
    refine h3.trans ?_
    have h6 := H.vlo
    have h7 := S.n_ge
    rw [div_le_div_iff₀ (by linarith) hn]
    nlinarith
  refine ⟨h4, h5, h5.trans ?_⟩
  unfold rr
  have h8 := S.a_le_cube
  have h9 := S.hL
  rw [div_div, div_le_div_iff₀ hn (by positivity)]
  have h10 : 8 * v3L n ^ 3 ≤ v3L n ^ 5 := by
    have : (8 : ℝ) ≤ v3L n ^ 2 := by nlinarith
    calc 8 * v3L n ^ 3 ≤ v3L n ^ 2 * v3L n ^ 3 := by gcongr
      _ = _ := by ring
  nlinarith

theorem rate_le (S : SZ n k p) {M : Finset (Finset (Fin n))} {f : Fin (k - M.card) → Finset (Fin n)}
    (H : ColF n k p M f) (e : Sym2 (Fin n)) :
    0 ≤ rate (Vm M) (mg (Vm M) f) e ∧ rate (Vm M) (mg (Vm M) f) e ≤ rr n / 4 := by
  obtain ⟨h1, -, h3⟩ := S.mg_le H
  unfold rate; split_ifs
  · exact ⟨h1, h3⟩
  · exact ⟨le_rfl, h1.trans h3⟩

theorem row_small (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (hP : Pass n k p E)
    {M : Finset (Finset (Fin n))} {f : Fin (k - M.card) → Finset (Fin n)} (H : ColF n k p M f)
    {h : Sym2 (Fin n) → ℝ} (hh : ∀ e, h e ≤ hw n k p E e + rr n) (hV : (Vm M).Nonempty) :
    (prow (Vm M) hV f).Small (v3ACut n p) (3 * Real.exp (6 / 10 * v3L n)) h ∧
      ∑ e ∈ indepEdges (Vm M), h e ≤ 3 * Real.exp (101 / 100 * v3L n) := by
  have hL := S.L_pos
  have hn := S.n_pos
  obtain ⟨-, v1, v2⟩ := S.vm_facts H
  obtain ⟨ρ0, -, -⟩ := S.rr_facts
  have hcap : ∀ c, (f c).card ≤ v3ACut n p := fun c => by have := H.hi c; unfold cap at this; omega
  have hc : (Fintype.card (Nm (Vm M)) : ℝ) = (Vm M).card := by rw [card_Nm]
  have hnr : (n : ℝ) * rr n = v3L n ^ 5 := by unfold rr; field_simp
  have hL5 : v3L n ^ 5 ≤ Real.exp (6 / 10 * v3L n) := (S.Lpow (by norm_num)).trans
    (Real.exp_le_exp.mpr (by linarith))
  have ha := S.apow (i := 1) (by norm_num)
  rw [pow_one] at ha
  have h48 : 48 * ((v3ACut n p : ℝ) * Real.exp (6 / 10 * v3L n)) ≤ n / 100 := by
    calc _ ≤ Real.exp (1 / 100 * v3L n) * (Real.exp (v3L n / 10 ^ 20) * Real.exp (6 / 10 * v3L n)) := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = Real.exp (1 / 100 * v3L n + (v3L n / 10 ^ 20 + 6 / 10 * v3L n)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (v3L n + -(1 / 10) * v3L n) := Real.exp_le_exp.mpr (by linarith)
      _ = n * Real.exp (-(1 / 10) * v3L n) := by rw [Real.exp_add, S.exp_L]
      _ ≤ n * (1 / 100) := by
          gcongr
          exact S.tenth_le
      _ = _ := by ring
  have h6e : 1 ≤ Real.exp (6 / 10 * v3L n) := Real.one_le_exp (by positivity)
  have hnbig := S.n_ge
  constructor
  · refine ⟨prow_ok H.blk hV hcap fun v _ => ?_, by have := S.a_nat; omega, ?_, ?_⟩
    · calc _ ≤ ∑ e ∈ (indepEdges (Vm M)).filter (fun e => v ∈ e), (hw n k p E e + rr n) :=
            Finset.sum_le_sum fun e _ => hh e
        _ ≤ 2 * Real.exp (6 / 10 * v3L n) + n * rr n := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            refine add_le_add ((S.deg_hw hE v _ fun e he => (Finset.mem_filter.mp he).2).trans
              (mul_le_mul_of_nonneg_left (hP.2 v) (by norm_num))) ?_
            have : ((((indepEdges (Vm M)).filter (fun e => v ∈ e)).card : ℕ) : ℝ) ≤ n := by
              exact_mod_cast card_star _ v
            gcongr
        _ ≤ _ := by rw [hnr]; linarith
    · rw [hc]
      have : (v3ACut n p : ℝ) ≤ (v3ACut n p : ℝ) * Real.exp (6 / 10 * v3L n) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) h6e
      linarith
    · rw [hc]; linarith
  · have h1 : ((indepEdges (Vm M)).card : ℝ) ≤ n * n := by
      have : (indepEdges (Vm M)).card ≤ n * n := by
        rw [card_indepEdges, Nat.choose_two_right]
        exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul H.vhi (by have := H.vhi; omega))
      exact_mod_cast this
    have h2 : (n : ℝ) * v3L n ^ 5 ≤ Real.exp (101 / 100 * v3L n) := by
      calc (n : ℝ) * v3L n ^ 5 ≤ Real.exp (v3L n) * Real.exp (v3L n / 10 ^ 20) := by
            rw [S.exp_L]; gcongr; exact S.Lpow (by norm_num)
        _ = Real.exp (v3L n + v3L n / 10 ^ 20) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    calc _ ≤ ∑ e ∈ indepEdges (Vm M), (hw n k p E e + rr n) := Finset.sum_le_sum fun e _ => hh e
      _ ≤ 2 * Real.exp (101 / 100 * v3L n) + (n * n) * rr n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          refine add_le_add ((S.sum_hw hE _).trans (mul_le_mul_of_nonneg_left hP.1 (by norm_num))) ?_
          gcongr
      _ = 2 * Real.exp (101 / 100 * v3L n) + n * v3L n ^ 5 := by rw [← hnr]; ring
      _ ≤ _ := by linarith

/-- **Lemma 14.1 for one coloring over a passing graph.** -/
theorem one_row (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (hP : Pass n k p E)
    {M : Finset (Finset (Fin n))} {f : Fin (k - M.card) → Finset (Fin n)} (H : ColF n k p M f)
    {h : Sym2 (Fin n) → ℝ} (hh : ∀ e, h e ≤ hw n k p E e + rr n) {K : Finset (Sym2 (Fin n)) → ℝ} {C : ℝ}
    (HK : MixedHyp K h C) (hC : C ≤ 10) : OneRow n k p M f (mg (Vm M) f) K := by
  have hL := S.L_pos
  have hn := S.n_pos
  obtain ⟨hV, v1, v2⟩ := S.vm_facts H
  obtain ⟨hsm, hsum⟩ := S.row_small hE hP H hh hV
  have hc : (Fintype.card (Nm (Vm M)) : ℝ) = (Vm M).card := by rw [card_Nm]
  have hhits : ∀ π : Equiv.Perm (Nm (Vm M)), (prow (Vm M) hV f).hits (prow (Vm M) hV f).act π
      = coloringEdges (Cl f π) := hits_eq H.blk hV
  have hact : (prow (Vm M) hV f).act = indepEdges (Vm M) := rfl
  have ha2 := S.apow (i := 2) (by norm_num)
  have ha1 := S.apow (i := 1) (by norm_num)
  rw [pow_one] at ha1
  have hC0 := HK.hC
  -- the row error
  have herr := rowErr_le (R := prow (Vm M) hV f) hsm HK (n := n)
    (by have := S.n_ge; exact_mod_cast (by linarith : (100 : ℝ) ≤ n)) (by rw [hc]; exact v1)
  have herr0 := rowErr_nonneg hsm HK (prow (Vm M) hV f).act
  set η := rowErr (prow (Vm M) hV f) (v3ACut n p) (3 * Real.exp (6 / 10 * v3L n)) C h (prow (Vm M) hV f).act
    with hη
  have hη1 : η ≤ Real.exp (-(35 / 100) * v3L n) := by
    refine herr.trans ?_
    rw [hact]
    have hs0 : 0 ≤ ∑ e ∈ indepEdges (Vm M), h e := Finset.sum_nonneg fun e _ => HK.h0 e
    have en : ((n : ℝ) ^ 2)⁻¹ = Real.exp (-(2 * v3L n)) := by
      rw [show (n : ℝ) ^ 2 = Real.exp (2 * v3L n) by rw [two_mul, Real.exp_add, S.exp_L, pow_two],
        Real.exp_neg]
    calc _ ≤ 220 * 10 * ((v3ACut n p : ℝ) ^ 2 / (n : ℝ) ^ 2 * (3 * Real.exp (6 / 10 * v3L n)
            * (3 * Real.exp (101 / 100 * v3L n)))) := by gcongr
      _ = 19800 * ((v3ACut n p : ℝ) ^ 2 * (((n : ℝ) ^ 2)⁻¹ * (Real.exp (6 / 10 * v3L n)
            * Real.exp (101 / 100 * v3L n)))) := by rw [div_eq_mul_inv]; ring
      _ ≤ Real.exp (1 / 100 * v3L n) * (Real.exp (v3L n / 10 ^ 20) * (Real.exp (-(2 * v3L n))
            * (Real.exp (6 / 10 * v3L n) * Real.exp (101 / 100 * v3L n)))) := by
          rw [en]; gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = Real.exp (1 / 100 * v3L n + (v3L n / 10 ^ 20 + (-(2 * v3L n)
            + (6 / 10 * v3L n + 101 / 100 * v3L n)))) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨r1, r2⟩ := row_replace hsm HK
  rw [← hη, hact, mg_eq H hV] at r1 r2
  have hpse : powersetExp (indepEdges (Vm M)) (mg (Vm M) f) K
      = prodExp (edgePairs n) (rate (Vm M) (mg (Vm M) f)) K := pse_prod (iE_sub _) _ _
  rw [hpse] at r1 r2
  have hrow : pavg ∅ (fun π => K ((prow (Vm M) hV f).hits (indepEdges (Vm M)) π))
      = pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => K (coloringEdges (Cl f π))) :=
    pavg_congr fun π _ => by rw [← hhits π, hact]
  rw [hrow] at r1 r2
  have h01 : Prob01 (edgePairs n) (rate (Vm M) (mg (Vm M) f)) := fun e _ => by
    have h1 := S.rate_le H e
    exact ⟨h1.1, by linarith [S.rr_facts.2.1]⟩
  set Q := prodExp (edgePairs n) (rate (Vm M) (mg (Vm M) f)) K with hQ
  have hQ0 : 0 ≤ Q := pe_nonneg h01 fun D _ => (HK.pos D).le
  refine ⟨?_, fun X g hX hg hmeas => ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hQ0) r1
    have : Real.exp (-(35 / 100) * v3L n) ≤ Real.exp (-(3 / 10) * v3L n) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  · set r := Real.exp (1 / 10 * v3L n) with hr
    set X' : Finset (Nm (Vm M)) := Finset.univ.filter fun x => x.val ∈ X with hX'
    have hXc : (X'.card : ℝ) ≤ r := by
      refine le_trans ?_ hX
      have : X'.card ≤ X.card := Finset.card_le_card_of_injOn (fun x => x.val)
        (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2) fun _ _ _ _ h => Nm.ext h
      exact_mod_cast this
    have hr1 : r ≤ n / 100 := by
      calc r ≤ Real.exp (v3L n + -(1 / 10) * v3L n) := Real.exp_le_exp.mpr (by linarith)
        _ = n * Real.exp (-(1 / 10) * v3L n) := by rw [Real.exp_add, S.exp_L]
        _ ≤ n * (1 / 100) := by
            gcongr
            exact S.tenth_le
        _ = _ := by ring
    have hprod : r * ((v3ACut n p : ℝ) * (3 * Real.exp (6 / 10 * v3L n))) ≤ Real.exp (71 / 100 * v3L n) := by
      calc _ = 3 * (v3ACut n p * (r * Real.exp (6 / 10 * v3L n))) := by ring
        _ ≤ Real.exp (1 / 1000 * v3L n) * (Real.exp (v3L n / 10 ^ 20) * (Real.exp (1 / 10 * v3L n)
              * Real.exp (6 / 10 * v3L n))) := by
            gcongr; exact S.const_le (by norm_num) (by norm_num)
        _ = Real.exp (1 / 1000 * v3L n + (v3L n / 10 ^ 20 + (1 / 10 * v3L n + 6 / 10 * v3L n))) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have h71 : 100 * Real.exp (71 / 100 * v3L n) ≤ Real.exp (-(25 / 100) * v3L n) * n := by
      calc _ ≤ Real.exp (1 / 100 * v3L n) * Real.exp (71 / 100 * v3L n) := by
            gcongr; exact S.const_le (by norm_num) (by norm_num)
        _ = Real.exp (1 / 100 * v3L n + 71 / 100 * v3L n) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-(25 / 100) * v3L n + v3L n) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_add, S.exp_L]
    have h25 : Real.exp (-(25 / 100) * v3L n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hden : (n : ℝ) / 4 ≤ (Fintype.card (Nm (Vm M)) : ℝ) - r := by rw [hc]; linarith
    have hev := event_pin hsm HK (X := X') (r := r) hXc (by linarith) (by
      refine le_trans ?_ hden
      have : Real.exp (-(25 / 100) * v3L n) * n ≤ 1 * n := by gcongr
      linarith) (g := g) hg fun π π' h => hmeas π π' fun x hx => h x
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    have hrow' : pavg ∅ (fun π => g π * K ((prow (Vm M) hV f).hits (prow (Vm M) hV f).act π))
        = pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => g π * K (coloringEdges (Cl f π))) :=
      pavg_congr fun π _ => by rw [← hhits π]
    rw [hrow', hact, hrow] at hev
    refine hev.trans ?_
    have hG : 0 ≤ pavg ∅ g := pavg_nonneg fun π _ => hg π
    refine mul_le_mul_of_nonneg_right ?_ hG
    set x := Real.exp (-(25 / 100) * v3L n) with hx
    have hx0 : 0 < x := Real.exp_pos _
    have b1 : 1 + 4 * (r * ((v3ACut n p : ℝ) * (3 * Real.exp (6 / 10 * v3L n))))
        / ((Fintype.card (Nm (Vm M)) : ℝ) - r) ≤ 1 + x := by
      have : 4 * (r * ((v3ACut n p : ℝ) * (3 * Real.exp (6 / 10 * v3L n))))
        / ((Fintype.card (Nm (Vm M)) : ℝ) - r) ≤ x := by
        rw [div_le_iff₀ (by linarith)]
        have : x * (n / 4) ≤ x * ((Fintype.card (Nm (Vm M)) : ℝ) - r) := by gcongr
        have h0 := mul_nonneg hx0.le hn.le
        linarith
      linarith
    have b2 : Real.exp η ≤ 1 + 2 * x := by
      have h1 : η ≤ x := hη1.trans (Real.exp_le_exp.mpr (by linarith))
      have h2 := Real.abs_exp_sub_one_sub_id_le (x := η) (by rw [abs_of_nonneg herr0]; linarith)
      have h3 := (abs_le.mp h2).2
      nlinarith
    have b3 : 7 * x ≤ Real.exp (-(2 / 10) * v3L n) := by
      calc 7 * x ≤ Real.exp (1 / 100 * v3L n) * x := by
            gcongr; exact S.const_le (by norm_num) (by norm_num)
        _ = Real.exp (1 / 100 * v3L n + -(25 / 100) * v3L n) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have hKavg : 0 ≤ pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => K (coloringEdges (Cl f π))) :=
      pavg_nonneg fun π _ => (HK.pos _).le
    calc _ ≤ (1 + x) * ((1 + 2 * x) * Q) := by
          refine mul_le_mul b1 (r2.trans (mul_le_mul_of_nonneg_right b2 hQ0)) hKavg (by linarith)
      _ = ((1 + x) * (1 + 2 * x)) * Q := by ring
      _ ≤ _ := by gcongr; nlinarith

end SZ

end ChiGnpE2E.Corr
