module

public import ChiGnpE2E.V3CorrNearTotal
import Mathlib.Tactic

/-!
# The Second Moment and Existence (`V3CorrCells`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

* `near_total`: near pairs contribute at most `e^{-L}` for every floor `B ≥ exp(L^{10})`.
* `second_moment`: `E[Y²] ≤ E[U²] + e^{-0.04 L}`, (175) of Paper 13 v4.
* `l2_close`: `E[(Y - U)²] ≤ e^{-0.001 L}`.
* `exist_event`: the event `Φ_k ≥ L^{12} - 1`, `χ(G) > k` has probability at most `4 e^{-0.001 L}`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem avM_sum {M : Finset (Finset (Fin n))} {ι : Type*} (s : Finset ι)
    (Φ : ι → (Fin (k - M.card) → Finset (Fin n)) → ℝ) :
    ∑ i ∈ s, avM n k p M (Φ i) = avM n k p M (fun f => ∑ i ∈ s, Φ i f) := by
  unfold avM avgHC; rw [← Finset.sum_div, Finset.sum_comm]

/-- The near partners of one coloring. -/
theorem near_partners (S : SZ n k p) {M₁ : Finset (Finset (Fin n))} (hM₁ : M₁ ∈ Mt n p)
    {f₁ : Fin (k - M₁.card) → Finset (Fin n)} (hf₁ : f₁ ∈ HCM n k p M₁) :
    ∑ M₂ ∈ Mt n p, wt n k p M₂ * avM n k p M₂ (fun f₂ => if nr k M₁ M₂ f₁ f₂ then
        ((1 - p) ^ (coloringEdges f₂).card)⁻¹ * (1 - p) ^ ((matchingEdges M₂ ∪ coloringEdges f₂)
          \ (matchingEdges M₁ ∪ coloringEdges f₁)).card else 0)
      ≤ Real.exp (v3L n ^ 4) * Real.exp (30 * ((n : ℝ) / k)) := by
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  have H₁ := S.hcm_facts hM₁ hf₁
  set P₁ := ptn n k M₁ f₁ with hP₁
  have hp₁ : P₁.parts = famOf M₁ f₁ := S.ptn_parts hM₁ H₁
  set F : Finpartition (Finset.univ : Finset (Fin n)) → ℝ := fun P =>
    Real.exp (-v3q p * ((partE P \ partE P₁).card : ℝ)) with hF
  set 𝒬 := Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
        NearClass k (v3ACut n p) (v3q p) (1 - 1 / 10 ^ 6) P ∧ Near k P₁ P) with h𝒬
  have hq : ∀ m : ℕ, Real.exp (-v3q p * m) = (1 - p) ^ m := fun m => by
    have : Real.exp (-v3q p) = 1 - p := by unfold v3q; rw [neg_neg, Real.exp_log h1p]
    rw [mul_comm, Real.exp_natCast_mul, this]
  have h1 := S.near_fix 𝒬 (F := F) fun P => (Real.exp_pos _).le
  have h2 := S.near_sum P₁ (S.ptn_near hM₁ hf₁)
  refine le_trans (Finset.sum_le_sum fun M₂ hM₂ => ?_) (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
  refine mul_le_mul_of_nonneg_left (avgHC_mono fun f₂ hf₂ => ?_) (wt_pos n k p M₂).le
  have H₂ := S.hcm_facts hM₂ hf₂
  have hp₂ := S.ptn_parts hM₂ H₂
  have hinv : 0 ≤ ((1 - p) ^ (coloringEdges f₂).card)⁻¹ := (inv_pos.mpr (pow_pos h1p _)).le
  split_ifs with hnr hmem hmem
  · refine le_of_eq ?_
    congr 1
    simp only [hF, partE]
    rw [hq, hp₁, hp₂, mE_famOf, mE_famOf]
  · refine absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.ptn_near hM₂ hf₂, ?_⟩) hmem
    unfold Near bigMass
    rw [hp₁, hp₂]; exact hnr
  · exact mul_nonneg hinv (Real.exp_pos _).le
  · rw [mul_zero]

/-- **Near pairs.** -/
theorem near_total (S : SZ n k p) {B : ℝ} (hB : Real.exp (v3L n ^ 10) ≤ B) : NearS n k p B ≤ Real.exp (-v3L n) := by
  have hL := S.hL
  have hL0 := S.L_pos
  have hn := S.n_pos
  have hB0 : 0 < B := (Real.exp_pos _).trans_le hB
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  have hp6 := S.p_le_sixth
  have hp0 := S.hp0
  obtain ⟨y0, y1⟩ := S.a_div
  have hppd : pp n p = p + v3ACut n p / n := rfl
  have hpp1 : 1 / 2 ≤ 1 - pp n p := by rw [hppd]; linarith
  have hpp0 : 0 ≤ pp n p := by rw [hppd]; linarith
  set c := Real.exp (v3L n ^ 4) * Real.exp (30 * ((n : ℝ) / k)) with hc
  set X : Finset (Finset (Fin n)) → ℝ := fun M => prodExp (edgePairs n) (rM (pp n p) M) (Kt n k p B 1) with hX
  have hX0 : ∀ M, 0 ≤ X M := fun M => pe_nonneg (fun e _ => by
    unfold rM; split_ifs
    · norm_num
    · exact ⟨hpp0, by linarith⟩) fun E _ => (S.Kt_pos hB0 1 E).le
  set b := B⁻¹ * Real.exp (5 * v3L n ^ 6) with hb
  have hb0 : 0 < b := by positivity
  -- one coloring
  have s1 : ∀ M₁ ∈ Mt n p, ∑ M₂ ∈ Mt n p, wt n k p M₁ * wt n k p M₂ * avM n k p M₁ (fun f₁ =>
        avM n k p M₂ (fun f₂ => if nr k M₁ M₂ f₁ f₂ then
          EE n p (fun E => wgt p M₁ f₁ E * wgt p M₂ f₂ E * (pI n k p E * Kt n k p B 2 E)) else 0))
      ≤ wt n k p M₁ * ((b * ((1 - p) ^ (matchingEdges M₁).card * X M₁)) * c) := by
    intro M₁ hM₁
    have e1 : ∑ M₂ ∈ Mt n p, wt n k p M₁ * wt n k p M₂ * avM n k p M₁ (fun f₁ =>
        avM n k p M₂ (fun f₂ => if nr k M₁ M₂ f₁ f₂ then
          EE n p (fun E => wgt p M₁ f₁ E * wgt p M₂ f₂ E * (pI n k p E * Kt n k p B 2 E)) else 0))
        = wt n k p M₁ * avM n k p M₁ (fun f₁ => ∑ M₂ ∈ Mt n p, wt n k p M₂ * avM n k p M₂ (fun f₂ =>
          if nr k M₁ M₂ f₁ f₂ then
          EE n p (fun E => wgt p M₁ f₁ E * wgt p M₂ f₂ E * (pI n k p E * Kt n k p B 2 E)) else 0)) := by
      rw [← avM_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M₂ _ => ?_
      unfold avM; rw [avgHC_mul]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (wt_pos n k p M₁).le
    refine (avgHC_mono fun f₁ hf₁ => ?_).trans (le_of_eq (avgHC_const (S.hcm_count hM₁).1 _))
    have H₁ := S.hcm_facts hM₁ hf₁
    set d := b * ((1 - p) ^ (matchingEdges M₁).card * X M₁) with hd
    have hd0 : 0 ≤ d := mul_nonneg hb0.le (mul_nonneg (pow_pos h1p _).le (hX0 M₁))
    set W : Finset (Finset (Fin n)) → ℝ := fun M₂ => avM n k p M₂ (fun f₂ => if nr k M₁ M₂ f₁ f₂ then
        ((1 - p) ^ (coloringEdges f₂).card)⁻¹ * (1 - p) ^ ((matchingEdges M₂ ∪ coloringEdges f₂)
          \ (matchingEdges M₁ ∪ coloringEdges f₁)).card else 0) with hW
    have t1 : ∀ M₂ ∈ Mt n p, wt n k p M₂ * avM n k p M₂ (fun f₂ => if nr k M₁ M₂ f₁ f₂ then
          EE n p (fun E => wgt p M₁ f₁ E * wgt p M₂ f₂ E * (pI n k p E * Kt n k p B 2 E)) else 0)
        ≤ d * (wt n k p M₂ * W M₂) := fun M₂ hM₂ => by
      have t2 : avM n k p M₂ (fun f₂ => if nr k M₁ M₂ f₁ f₂ then
          EE n p (fun E => wgt p M₁ f₁ E * wgt p M₂ f₂ E * (pI n k p E * Kt n k p B 2 E)) else 0) ≤ d * W M₂ := by
        simp only [hW]; unfold avM
        rw [← avgHC_mul]
        refine avgHC_mono fun f₂ hf₂ => ?_
        split_ifs
        · exact S.near_term H₁ (S.hcm_facts hM₂ hf₂) hB0
        · rw [mul_zero]
      calc _ ≤ wt n k p M₂ * (d * W M₂) := mul_le_mul_of_nonneg_left t2 (wt_pos n k p M₂).le
        _ = _ := by ring
    refine (Finset.sum_le_sum t1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (S.near_partners hM₁ hf₁) hd0
  -- change of the density of the labels
  have s2 : ∀ M ∈ Mt n p, (1 - p) ^ (matchingEdges M).card ≤ Real.exp (2 * v3L n ^ 6) * (1 - pp n p) ^ (matchingEdges M).card := by
    intro M hM
    have hcard : ((matchingEdges M).card : ℝ) ≤ n * v3ACut n p := by
      obtain ⟨a1, a2, -⟩ := mem_matchingsIn_iff.mp hM
      rw [card_matchingEdges a2]; push_cast
      have h1 : ∀ W ∈ M, (W.card.choose 2 : ℝ) ≤ v3ACut n p * W.card := fun W hW => by
        rw [choose2]
        have h2 : (W.card : ℝ) ≤ v3ACut n p := by exact_mod_cast card_le_of_mem_labels (a1 hW)
        have h0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
        nlinarith
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum, mul_comm]
      have h3 : ∑ W ∈ M, (W.card : ℝ) ≤ n := by
        have h4 := card_verts a2
        have h5 : (matchingVerts M).card ≤ n := (Finset.card_le_univ _).trans (by simp)
        rw [h4] at h5; exact_mod_cast h5
      gcongr
    have hstep : 1 - p ≤ Real.exp (2 * ((v3ACut n p : ℝ) / n)) * (1 - pp n p) := by
      have h1 : 1 + 2 * ((v3ACut n p : ℝ) / n) ≤ Real.exp (2 * ((v3ACut n p : ℝ) / n)) := by
        linarith [Real.add_one_le_exp (2 * ((v3ACut n p : ℝ) / n))]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by linarith))
      have h2 : (1 : ℝ) - p = (1 - pp n p) + v3ACut n p / n := by rw [hppd]; ring
      have h3 : (v3ACut n p : ℝ) / n * 1 ≤ v3ACut n p / n * (2 * (1 - pp n p)) :=
        mul_le_mul_of_nonneg_left (by linarith) y0.le
      linarith
    calc (1 - p) ^ (matchingEdges M).card
        ≤ (Real.exp (2 * ((v3ACut n p : ℝ) / n)) * (1 - pp n p)) ^ (matchingEdges M).card :=
          pow_le_pow_left₀ h1p.le hstep _
      _ = Real.exp ((matchingEdges M).card * (2 * ((v3ACut n p : ℝ) / n))) * (1 - pp n p) ^ (matchingEdges M).card := by
          rw [mul_pow, Real.exp_natCast_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg (by linarith) _)
          calc _ ≤ (n * v3ACut n p) * (2 * ((v3ACut n p : ℝ) / n)) := by gcongr
            _ = 2 * (v3ACut n p : ℝ) ^ 2 := by field_simp
            _ ≤ _ := by linarith [S.a_sq]
  have s3 : ∑ M ∈ Mt n p, wt n k p M * ((1 - pp n p) ^ (matchingEdges M).card * X M) ≤ 1 := by
    rw [sum_rM' (by linarith)]
    have h01 : Prob01 (edgePairs n) (fun _ => pp n p) := fun _ _ => ⟨hpp0, by linarith⟩
    refine (pe_mono h01 fun E _ => ?_).trans (le_of_eq (pe_const _ _ 1))
    rw [Rs_Kt_one]; exact (S.UU_mem hB0 E).2
  unfold NearS
  refine (Finset.sum_le_sum s1).trans ?_
  have hbc : 0 ≤ b * c * Real.exp (2 * v3L n ^ 6) := by positivity
  calc _ ≤ ∑ M ∈ Mt n p, (b * c * Real.exp (2 * v3L n ^ 6))
        * (wt n k p M * ((1 - pp n p) ^ (matchingEdges M).card * X M)) := Finset.sum_le_sum fun M hM => by
          have h1 := mul_le_mul_of_nonneg_right (s2 M hM) (hX0 M)
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hb0.le (by positivity : 0 ≤ c))
            (wt_pos n k p M).le)
          calc _ = b * c * wt n k p M * ((1 - p) ^ (matchingEdges M).card * X M) := by ring
            _ ≤ _ := h2
            _ = _ := by ring
    _ = (b * c * Real.exp (2 * v3L n ^ 6)) * ∑ M ∈ Mt n p, wt n k p M * ((1 - pp n p) ^ (matchingEdges M).card * X M) := by
        rw [Finset.mul_sum]
    _ ≤ (b * c * Real.exp (2 * v3L n ^ 6)) * 1 := mul_le_mul_of_nonneg_left s3 hbc
    _ ≤ Real.exp (-v3L n ^ 10 + 5 * v3L n ^ 6 + (v3L n ^ 4 + 30 * ((n : ℝ) / k)) + 2 * v3L n ^ 6) := by
        have h1 : B⁻¹ ≤ Real.exp (-v3L n ^ 10) := by
          rw [neg_eq_neg_one_mul, ← neg_eq_neg_one_mul, Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hB
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, mul_one, hb, hc]
        gcongr
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have h1 := S.s_bounds.2
        have h2 := S.s0_le_sq
        have e1 : v3L n ^ 10 = v3L n ^ 4 * v3L n ^ 6 := by ring
        have e2 : (1 : ℝ) ≤ v3L n ^ 4 := one_le_pow₀ (by linarith)
        have e3 : v3L n ^ 4 ≤ v3L n ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have e4 : v3L n ^ 2 ≤ v3L n ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have e5 : v3L n ≤ v3L n ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
        have e6 : (100 : ℝ) ≤ v3L n ^ 4 := by
          have : v3L n ≤ v3L n ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
          linarith
        have e7 : 100 * v3L n ^ 6 ≤ v3L n ^ 4 * v3L n ^ 6 := mul_le_mul_of_nonneg_right e6 (by positivity)
        have e8 : (1 : ℝ) ≤ v3L n ^ 6 := one_le_pow₀ (by linarith)
        rw [← e1] at e7
        linarith

/-- **The second moment**, (175). -/
theorem second_moment (S : SZ n k p) {B : ℝ} (hB : Real.exp (v3L n ^ 10) ≤ B) :
    EE n p (fun E => YY n k p B 1 E ^ 2) ≤ EE n p (fun E => UU n k p B E ^ 2) + Real.exp (-(4 / 100) * v3L n) := by
  have hL := S.L_pos
  have hB0 : 0 < B := (Real.exp_pos _).trans_le hB
  have h1 := S.far_total (B := B) hB0
  have h2 := S.near_total hB
  have u1 : EE n p (fun E => UU n k p B E ^ 2) ≤ 1 := (pe_mono S.ee_prob fun E _ => by
    obtain ⟨a, b⟩ := S.UU_mem hB0 E; exact pow_le_one₀ a b).trans (le_of_eq (pe_const _ _ 1))
  have h3 : 2 * Real.exp (-(5 / 100) * v3L n) ≤ Real.exp (-(4 / 100) * v3L n) := by
    calc _ ≤ Real.exp (1 / 100 * v3L n) * Real.exp (-(5 / 100) * v3L n) := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-v3L n) ≤ Real.exp (-(5 / 100) * v3L n) := Real.exp_le_exp.mpr (by linarith)
  have h5 := mul_le_mul_of_nonneg_left u1 (Real.exp_pos (-(5 / 100) * v3L n)).le
  rw [second_split]
  linarith

/-- **`Y` is close to `U` in `L²`**, for every floor `B ≥ exp(L^{10})`. -/
theorem l2_close (S : SZ n k p) {B : ℝ} (hB : Real.exp (v3L n ^ 10) ≤ B) :
    EE n p (fun E => (YY n k p B 1 E - UU n k p B E) ^ 2) ≤ Real.exp (-(1 / 1000) * v3L n) := by
  have hL := S.L_pos
  have hB0 : 0 < B := (Real.exp_pos _).trans_le hB
  have h1 := S.second_moment hB
  have h2 := S.YY_mul_U hB0
  have e : EE n p (fun E => (YY n k p B 1 E - UU n k p B E) ^ 2) = EE n p (fun E => YY n k p B 1 E ^ 2)
      - 2 * EE n p (fun E => YY n k p B 1 E * UU n k p B E) + EE n p (fun E => UU n k p B E ^ 2) := by
    unfold EE; rw [← pe_mul, ← pe_sub, ← pe_add]; exact pe_congr fun E _ => by ring
  rw [e]
  have h3 : Real.exp (-(4 / 100) * v3L n) ≤ Real.exp (-(2 / 1000) * v3L n) := Real.exp_le_exp.mpr (by linarith)
  have h4 : 5 * Real.exp (-(2 / 1000) * v3L n) ≤ Real.exp (-(1 / 1000) * v3L n) := by
    calc _ ≤ Real.exp (1 / 1000 * v3L n) * Real.exp (-(2 / 1000) * v3L n) := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  linarith

/-- A positive count gives a coloring with `k` colors. -/
theorem chi_of_pos (S : SZ n k p) {B : ℝ} {G : SimpleGraph (Fin n)} (h : YY n k p B 1 G.edgeFinset ≠ 0) :
    G.chromaticNumber ≤ (k : ℕ∞) := by
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  unfold YY at h
  split_ifs at h with hP
  · have h2 : YZ n k p G.edgeFinset ≠ 0 := left_ne_zero_of_mul h
    unfold YZ at h2
    obtain ⟨M, hM, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have h4 := right_ne_zero_of_mul h3
    unfold avM avgHC at h4
    obtain ⟨f, hf, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp h4).1
    have H := S.hcm_facts hM hf
    have hE : G.edgeFinset ⊆ edgePairs n := edgeFinset_subset_edgePairs G
    unfold wgt at h5
    rw [lik_split hE] at h5
    have h6 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h5)
    have hM' : Disjoint (matchingEdges M) G.edgeFinset := Finset.disjoint_left.mpr fun e he heG =>
      h6 e heG (by unfold aP; rw [ite_eq_left he])
    have hf' : Disjoint (coloringEdges f) G.edgeFinset := Finset.disjoint_left.mpr fun e he heG =>
      h6 e heG (by unfold aP; rw [ite_eq_left he, ite_self])
    exact chromaticNumber_le_of_matching_and_histColoring S.hk H.lek (mem_matchingsIn_iff.mp hM).2.1 hf hM' hf'
  · exact absurd rfl h

/-- **The exceptional event of the lower bound.** -/
theorem exist_event (S : SZ n k p) :
    gnpProb n p (fun G => v3L n ^ 12 - 1 ≤ Phi n k p G ∧ ¬ G.chromaticNumber ≤ (k : ℕ∞))
      ≤ 4 * Real.exp (-(1 / 1000) * v3L n) := by
  have hL := S.hL
  set B := Real.exp (v3L n ^ 10) with hB
  have hB0 : 0 < B := Real.exp_pos _
  have h1 := S.l2_close (B := B) le_rfl
  rw [gnpProb_eq_exp_indicator, gnp_pe]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
  unfold EE
  rw [← pe_mul]
  refine pe_mono S.ee_prob fun E hE => ?_
  have hsq := sq_nonneg (YY n k p B 1 E - UU n k p B E)
  split_ifs with h
  · obtain ⟨h2, h3⟩ := h
    have hY : YY n k p B 1 E = 0 := by
      by_contra h4
      refine h3 (S.chi_of_pos (B := B) ?_)
      rw [edgeFinset_graphOfFinset hE]; exact h4
    have hR := S.Rs_pos E
    have h5 : B ≤ Rs n k p E := by
      have h6 : v3L n ^ 10 ≤ Real.log (Rs n k p E) := by
        refine le_trans ?_ h2
        have e1 : v3L n ^ 12 = v3L n ^ 2 * v3L n ^ 10 := by ring
        have e2 : (2 : ℝ) ≤ v3L n ^ 2 := by nlinarith
        have e3 : (1 : ℝ) ≤ v3L n ^ 10 := one_le_pow₀ (by linarith)
        rw [e1]; nlinarith
      rw [hB]; exact (Real.le_log_iff_exp_le hR).mp h6
    have h7 : 1 / 2 ≤ UU n k p B E := by
      unfold UU; rw [le_div_iff₀ (by linarith)]; linarith
    rw [hY]; nlinarith
  · linarith

end SZ

end ChiGnpE2E.Corr
