module

public import ChiGnpE2E.V3CorrFarMain
import Mathlib.Tactic

/-!
# The Bound for Far Pairs (`V3CorrFarPair`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

`far_pair`: (174) of Paper 13 v4 over a passing graph, with a purely multiplicative error `1 + n^{-0.05}`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

namespace SZ

variable {n k : ℕ} {p : ℝ} {M₁ M₂ : Finset (Finset (Fin n))} {f₁ : Fin (k - M₁.card) → Finset (Fin n)}
  {f₂ : Fin (k - M₂.card) → Finset (Fin n)}

/-- Rates of the union of the two sets of bits. -/
noncomputable def ur (r₁ r₂ : Sym2 (Fin n) → ℝ) (e : Sym2 (Fin n)) : ℝ := 1 - (1 - r₁ e) * (1 - r₂ e)

theorem ur_le (S : SZ n k p) (H₁ : ColF n k p M₁ f₁) (H₂ : ColF n k p M₂ f₂) (e : Sym2 (Fin n)) :
    0 ≤ ur (rate (Vm M₁) (mg (Vm M₁) f₁)) (rate (Vm M₂) (mg (Vm M₂) f₂)) e ∧
      ur (rate (Vm M₁) (mg (Vm M₁) f₁)) (rate (Vm M₂) (mg (Vm M₂) f₂)) e ≤ rr n := by
  obtain ⟨a1, a2⟩ := S.rate_le H₁ e
  obtain ⟨b1, b2⟩ := S.rate_le H₂ e
  obtain ⟨ρ0, ρ1, -⟩ := S.rr_facts
  unfold ur
  constructor
  · nlinarith
  · nlinarith [mul_nonneg a1 b1]

/-- The tilts can be removed from the average over bits. -/
theorem Jb_le (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (hP : Pass n k p E)
    (H₁ : ColF n k p M₁ f₁) (H₂ : ColF n k p M₂ f₂) {B : ℝ} (hB : 0 < B) {θ₁ θ₂ : ℝ}
    (h10 : 0 < θ₁) (h11 : θ₁ ≤ 1) (h12 : 1 - θ₁ ≤ rr n) (h20 : 0 < θ₂) (h21 : θ₂ ≤ 1) (h22 : 1 - θ₂ ≤ rr n) :
    Jb n k p E B (TT2 M₁ M₂) θ₁ θ₂ (rate (Vm M₁) (mg (Vm M₁) f₁)) (rate (Vm M₂) (mg (Vm M₂) f₂))
      ≤ Real.exp (-(mg (Vm M₁) f₁ * (1 - θ₁)) * (TT2 M₁ M₂).card - (mg (Vm M₂) f₂ * (1 - θ₂)) * (TT2 M₁ M₂).card)
        * (Real.exp (Real.exp (-(8 / 10) * v3L n))
          * prodExp (edgePairs n) (ur (rate (Vm M₁) (mg (Vm M₁) f₁)) (rate (Vm M₂) (mg (Vm M₂) f₂)))
              (Ka n k p E B 2)) := by
  have hL := S.L_pos
  obtain ⟨ρ0, ρ1, ρ2⟩ := S.rr_facts
  set r₁ := rate (Vm M₁) (mg (Vm M₁) f₁) with hr₁
  set r₂ := rate (Vm M₂) (mg (Vm M₂) f₂) with hr₂
  set φ₁ := mg (Vm M₁) f₁
  set φ₂ := mg (Vm M₂) f₂
  set T := TT2 M₁ M₂ with hT
  have p1 := S.rate_prob H₁
  have p2 := S.rate_prob H₂
  have K := S.Ka_mixed E hB one_le_two le_rfl
  have hTD : T ⊆ edgePairs n := iE_sub _
  have hT1 : ∀ e ∈ T, r₁ e = φ₁ := fun e he => by
    refine ite_eq_left ?_
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨h1, h2, h3⟩ := mem_iE.mp he
      exact mem_iE.mpr ⟨h1, (Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h3).1⟩
  have hT2 : ∀ e ∈ T, r₂ e = φ₂ := fun e he => by
    refine ite_eq_left ?_
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨h1, h2, h3⟩ := mem_iE.mp he
      exact mem_iE.mpr ⟨h1, (Finset.mem_inter.mp h2).2, (Finset.mem_inter.mp h3).2⟩
  set h := hw n k p E with hh
  set c := Real.exp (4 * (rr n / 4) * rr n * ∑ e ∈ edgePairs n, h e) with hc
  have hquarter : rr n / 4 ≤ 1 / 4 := by linarith
  have hKu : ∀ U : Finset (Sym2 (Fin n)), MixedHyp (fun X => Ka n k p E B 2 (X ∪ U)) h 8 := fun U => by
    convert K.union_right U
  have t2 : ∀ b₁ : Finset (Sym2 (Fin n)), prodExp (edgePairs n) r₂ (fun b₂ => Ka n k p E B 2 (b₂ ∪ b₁) * θ₂ ^ (b₂ ∩ T).card)
      ≤ Real.exp (-(φ₂ * (1 - θ₂)) * T.card) * (c * prodExp (edgePairs n) r₂ (fun b₂ => Ka n k p E B 2 (b₂ ∪ b₁))) :=
    fun b₁ => tilt_mixed hTD (fun e => (S.rate_le H₂ e).1) hT2 (fun e => (S.rate_le H₂ e).2) hquarter h20 h21 h22
      (hKu b₁)
  have t1 : ∀ b₂ : Finset (Sym2 (Fin n)), prodExp (edgePairs n) r₁ (fun b₁ => Ka n k p E B 2 (b₁ ∪ b₂) * θ₁ ^ (b₁ ∩ T).card)
      ≤ Real.exp (-(φ₁ * (1 - θ₁)) * T.card) * (c * prodExp (edgePairs n) r₁ (fun b₁ => Ka n k p E B 2 (b₁ ∪ b₂))) :=
    fun b₂ => tilt_mixed hTD (fun e => (S.rate_le H₁ e).1) hT1 (fun e => (S.rate_le H₁ e).2) hquarter h10 h11 h12
      (hKu b₂)
  set x₁ := Real.exp (-(φ₁ * (1 - θ₁)) * T.card)
  set x₂ := Real.exp (-(φ₂ * (1 - θ₂)) * T.card)
  have hx1 : 0 < x₁ := Real.exp_pos _
  have hx2 : 0 < x₂ := Real.exp_pos _
  have hc0 : 0 < c := Real.exp_pos _
  have s1 : Jb n k p E B T θ₁ θ₂ r₁ r₂ ≤ (x₂ * c) * prodExp (edgePairs n) r₂ (fun b₂ =>
      prodExp (edgePairs n) r₁ (fun b₁ => Ka n k p E B 2 (b₁ ∪ b₂) * θ₁ ^ (b₁ ∩ T).card)) := by
    have e0 := pe_comm (edgePairs n) (edgePairs n) r₁ r₂
      (fun b₁ b₂ => Ka n k p E B 2 (b₁ ∪ b₂) * θ₁ ^ (b₁ ∩ T).card)
    rw [← e0, ← pe_mul]
    refine pe_mono p1 fun b₁ _ => ?_
    have e1 : prodExp (edgePairs n) r₂ (fun b₂ => JJ n k p E B T θ₁ θ₂ b₁ b₂)
        = θ₁ ^ (b₁ ∩ T).card * prodExp (edgePairs n) r₂ (fun b₂ => Ka n k p E B 2 (b₂ ∪ b₁) * θ₂ ^ (b₂ ∩ T).card) := by
      rw [← pe_mul]; exact pe_congr fun b₂ _ => by unfold JJ; rw [Finset.union_comm b₁]; ring
    have e2 : prodExp (edgePairs n) r₂ (fun b₂ => Ka n k p E B 2 (b₁ ∪ b₂) * θ₁ ^ (b₁ ∩ T).card)
        = θ₁ ^ (b₁ ∩ T).card * prodExp (edgePairs n) r₂ (fun b₂ => Ka n k p E B 2 (b₂ ∪ b₁)) := by
      rw [← pe_mul]; exact pe_congr fun b₂ _ => by rw [Finset.union_comm b₁]; ring
    rw [e1, e2]
    refine (mul_le_mul_of_nonneg_left (t2 b₁) (by positivity : (0 : ℝ) ≤ θ₁ ^ (b₁ ∩ T).card)).trans (le_of_eq (by ring))
  have s2 : prodExp (edgePairs n) r₂ (fun b₂ =>
      prodExp (edgePairs n) r₁ (fun b₁ => Ka n k p E B 2 (b₁ ∪ b₂) * θ₁ ^ (b₁ ∩ T).card))
      ≤ (x₁ * c) * prodExp (edgePairs n) (ur r₁ r₂) (Ka n k p E B 2) := by
    have e3 : prodExp (edgePairs n) (ur r₁ r₂) (Ka n k p E B 2)
        = prodExp (edgePairs n) r₂ (fun b₂ => prodExp (edgePairs n) r₁ (fun b₁ => Ka n k p E B 2 (b₁ ∪ b₂))) := by
      have e0 := pe_comm (edgePairs n) (edgePairs n) r₁ r₂ (fun b₁ b₂ => Ka n k p E B 2 (b₁ ∪ b₂))
      exact ((pe_union2 _ _ _ _).symm.trans e0)
    rw [e3, ← pe_mul]
    refine pe_mono p2 fun b₂ _ => (t1 b₂).trans (le_of_eq (by ring))
  refine s1.trans ((mul_le_mul_of_nonneg_left s2 (by positivity)).trans ?_)
  have hKb : 0 ≤ prodExp (edgePairs n) (ur r₁ r₂) (Ka n k p E B 2) :=
    pe_nonneg (fun e _ => ⟨(S.ur_le H₁ H₂ e).1, (S.ur_le H₁ H₂ e).2.trans ρ1⟩) fun D _ => (K.pos D).le
  have hcc : c * c ≤ Real.exp (Real.exp (-(8 / 10) * v3L n)) := by
    rw [hc, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h5 := S.sum_hw hE (edgePairs n)
    have h6 : ∑ e ∈ edgePairs n, h e ≤ 2 * Real.exp (101 / 100 * v3L n) :=
      h5.trans (mul_le_mul_of_nonneg_left hP.1 (by norm_num))
    have h7 : 0 ≤ ∑ e ∈ edgePairs n, h e := Finset.sum_nonneg fun e _ => K.h0 e
    calc _ = 2 * (rr n * (rr n * ∑ e ∈ edgePairs n, h e)) := by ring
      _ ≤ 2 * (Real.exp (-(999 / 1000) * v3L n) * (Real.exp (-(999 / 1000) * v3L n)
            * (2 * Real.exp (101 / 100 * v3L n)))) := by gcongr
      _ = 4 * (Real.exp (-(999 / 1000) * v3L n) * (Real.exp (-(999 / 1000) * v3L n) * Real.exp (101 / 100 * v3L n))) := by
          ring
      _ ≤ Real.exp (1 / 100 * v3L n) * (Real.exp (-(999 / 1000) * v3L n)
            * (Real.exp (-(999 / 1000) * v3L n) * Real.exp (101 / 100 * v3L n))) := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = Real.exp (1 / 100 * v3L n + (-(999 / 1000) * v3L n + (-(999 / 1000) * v3L n + 101 / 100 * v3L n))) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hxx : x₂ * x₁ = Real.exp (-(φ₁ * (1 - θ₁)) * T.card - (φ₂ * (1 - θ₂)) * T.card) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ = (x₂ * x₁) * ((c * c) * prodExp (edgePairs n) (ur r₁ r₂) (Ka n k p E B 2)) := by ring
    _ ≤ _ := by rw [hxx]; gcongr

/-- **The intensities cancel the tilts.** -/
theorem expo_le (S : SZ n k p) (hM₁ : M₁ ∈ Mt n p) (hM₂ : M₂ ∈ Mt n p) (H₁ : ColF n k p M₁ f₁)
    (H₂ : ColF n k p M₂ f₂) {φ₁ φ₂ : ℝ} (hφ₁ : φ₁ = mg (Vm M₁) f₁) (hφ₂ : φ₂ = mg (Vm M₂) f₂) :
    c0 p φ₁ φ₂ M₁ M₂ + (-(φ₁ * (1 - Real.exp (-(zq p * gq φ₂)))) * (TT2 M₁ M₂).card
        - (φ₂ * (1 - Real.exp (-(zq p * gq φ₁)))) * (TT2 M₁ M₂).card)
      + IC (qpr p φ₁ φ₂) (Vm M₁ ∩ Vm M₂).card (Vm M₁).card (Vm M₂).card
              (fun c => (f₁ c).card) (fun c => (f₂ c).card) (fun U => (Lp (Vm M₁) M₂ U).card)
              (fun U => (Lp (Vm M₂) M₁ U).card) ≤ Real.exp (-(8 / 10) * v3L n) := by
  have D := S.pd_pair hM₁ hM₂ H₁ H₂
  have hn := S.n_pos
  have dM₁ := (mem_matchingsIn_iff.mp hM₁).2.1
  have dM₂ := (mem_matchingsIn_iff.mp hM₂).2.1
  have a1 := S.mg_le H₁
  have a2 := S.mg_le H₂
  rw [← hφ₁] at a1
  rw [← hφ₂] at a2
  have hw1 := (S.inv_w D.wlo).1
  have hw : (1 : ℝ) ≤ ((Vm M₁ ∩ Vm M₂).card : ℝ) := by have := S.n_ge; linarith
  set w : ℝ := ((Vm M₁ ∩ Vm M₂).card : ℝ) with hwdef
  have hv1 : w ≤ ((Vm M₁).card : ℝ) := Nat.cast_le.mpr D.w₁
  have hv2 : w ≤ ((Vm M₂).card : ℝ) := Nat.cast_le.mpr D.w₂
  have hN : ((TT2 M₁ M₂).card : ℝ) = w * (w - 1) / 2 := by
    rw [card_indepEdges, choose2]
  have hsum1 : ∑ c, ((f₁ c).card.choose 2 : ℝ) = (coloringEdges f₁).card := by
    rw [card_cE H₁.blk]; push_cast; rfl
  have hsum2 : ∑ c, ((f₂ c).card.choose 2 : ℝ) = (coloringEdges f₂).card := by
    rw [card_cE H₂.blk]; push_cast; rfl
  have hb1 : ∑ U : Lb M₂, ((Lp (Vm M₁) M₂ U).card.choose 2 : ℝ) = beta M₁ M₂ := by
    unfold beta; rw [card_inter_mE dM₂]; push_cast
    exact sum_Lb M₂ fun U => ((Vm M₁ ∩ U).card.choose 2 : ℝ)
  have hb2 : ∑ U : Lb M₁, ((Lp (Vm M₂) M₁ U).card.choose 2 : ℝ) = beta M₂ M₁ := by
    unfold beta; rw [card_inter_mE dM₁]; push_cast
    exact sum_Lb M₁ fun U => ((Vm M₂ ∩ U).card.choose 2 : ℝ)
  have hbeta : ∀ {M M' : Finset (Finset (Fin n))}, M' ∈ Mt n p → (beta M M' : ℝ) ≤ n * (v3ACut n p : ℝ) ^ 2 := by
    intro M M' hM'
    have h1 : beta M M' ≤ M'.card * v3ACut n p ^ 2 := by
      unfold beta
      rw [card_inter_mE (mem_matchingsIn_iff.mp hM').2.1, ← smul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun U hU => ?_
      have h2 : (Vm M ∩ U).card ≤ v3ACut n p := (Finset.card_le_card Finset.inter_subset_right).trans
        (card_le_of_mem_labels ((mem_matchingsIn_iff.mp hM').1 hU))
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h2 2)
    have h3 := (S.fam_M hM').card
    calc (beta M M' : ℝ) ≤ M'.card * (v3ACut n p : ℝ) ^ 2 := by exact_mod_cast h1
      _ ≤ _ := by gcongr
  -- marginals
  have hF : ∀ {M : Finset (Finset (Fin n))} {f : Fin (k - M.card) → Finset (Fin n)} {φ : ℝ}, φ = mg (Vm M) f →
      (1 : ℝ) < (Vm M).card → 2 * ((coloringEdges f).card : ℝ) ≤ φ * (Vm M).card ^ 2 := by
    intro M f φ hφ hv
    have h1 : φ * ((Vm M).card * ((Vm M).card - 1)) = 2 * ((coloringEdges f).card : ℝ) := by
      rw [hφ]; unfold mg; rw [div_mul_cancel₀]
      have : (0 : ℝ) < (Vm M).card * ((Vm M).card - 1) := mul_pos (by linarith) (by linarith)
      exact this.ne'
    have h0 : 0 ≤ φ := by
      rw [hφ]; unfold mg
      exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    rw [← h1]
    refine mul_le_mul_of_nonneg_left ?_ h0
    nlinarith
  have hbig : (1 : ℝ) < w := by have := S.n_ge; linarith
  have F1 := hF hφ₁ (hbig.trans_le hv1)
  have F2 := hF hφ₂ (hbig.trans_le hv2)
  set v₁ : ℝ := ((Vm M₁).card : ℝ)
  set v₂ : ℝ := ((Vm M₂).card : ℝ)
  have hv10 : 0 < v₁ := by linarith
  have hv20 : 0 < v₂ := by linarith
  set e₁ : ℝ := ((coloringEdges f₁).card : ℝ)
  set e₂ : ℝ := ((coloringEdges f₂).card : ℝ)
  have he1 : 0 ≤ e₁ := Nat.cast_nonneg _
  have he2 : 0 ≤ e₂ := Nat.cast_nonneg _
  have hβ1 : (0 : ℝ) ≤ beta M₁ M₂ := Nat.cast_nonneg _
  have hβ2 : (0 : ℝ) ≤ beta M₂ M₁ := Nat.cast_nonneg _
  have I0 : 2 * e₁ * e₂ * (w / (v₁ * v₂)) ^ 2 ≤ φ₁ * φ₂ * (w ^ 2 / 2) := by
    have h1 : (2 * e₁) * (2 * e₂) ≤ (φ₁ * v₁ ^ 2) * (φ₂ * v₂ ^ 2) :=
      mul_le_mul F1 F2 (by positivity) (mul_nonneg a1.1 (by positivity))
    have h2 : 2 * e₁ * e₂ * (w / (v₁ * v₂)) ^ 2 = (2 * e₁) * (2 * e₂) * (w ^ 2 / 2 / (v₁ ^ 2 * v₂ ^ 2)) := by
      field_simp
    have h3 : φ₁ * φ₂ * (w ^ 2 / 2) = (φ₁ * v₁ ^ 2) * (φ₂ * v₂ ^ 2) * (w ^ 2 / 2 / (v₁ ^ 2 * v₂ ^ 2)) := by
      field_simp
    rw [h2, h3]; gcongr
  have I1 : 2 * e₁ * beta M₁ M₂ * (v₁⁻¹) ^ 2 ≤ φ₁ * beta M₁ M₂ := by
    have h2 : φ₁ * (beta M₁ M₂ : ℝ) = (φ₁ * v₁ ^ 2) * beta M₁ M₂ * (v₁⁻¹) ^ 2 := by field_simp
    rw [h2]; gcongr
  have I2 : 2 * e₂ * beta M₂ M₁ * (v₂⁻¹) ^ 2 ≤ φ₂ * beta M₂ M₁ := by
    have h2 : φ₂ * (beta M₂ M₁ : ℝ) = (φ₂ * v₂ ^ 2) * beta M₂ M₁ * (v₂⁻¹) ^ 2 := by field_simp
    rw [h2]; gcongr
  have key := S.cancel a1.1 a1.2.2 a2.1 a2.2.2 hN hw (Nat.cast_le.mpr (D.w₁.trans D.v₁)) hβ1 (hbeta hM₂) hβ2 (hbeta hM₁) I0 I1 I2
  refine le_trans (le_of_eq ?_) key
  unfold IC c0
  rw [hsum1, hsum2, hb1, hb2]
  ring

end SZ

end ChiGnpE2E.Corr
