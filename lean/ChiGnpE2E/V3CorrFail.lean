module

public import ChiGnpE2E.V3CorrPass
import Mathlib.Tactic

/-!
# The Failure Probability (`V3CorrFail`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Lemma 14.3 of Paper 13 v4 for every graph with independent pairs of density at least `p` whose absent
pairs are those inside a fixed disjoint family (`fail_prob`), and the bounds (153) on the weights
`h_e` of a passing graph (`sum_hw`, `deg_hw`).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- The weights `h_e` of the graph with edge set `E`. -/
noncomputable def hw (n k : ℕ) (p : ℝ) (E : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) : ℝ :=
  hwt (labels n (v3ACut n p)) (graphOfFinset E) (fun W => price n k p W.card) e

theorem edgesIn_gof {n : ℕ} {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (W : Finset (Fin n)) :
    edgesIn (graphOfFinset E) W = E ∩ indepEdges W := by
  unfold edgesIn; rw [edgeFinset_graphOfFinset hE, Finset.inter_comm]

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem CC_nonneg (S : SZ n k p) (E : Finset (Sym2 (Fin n))) : 0 ≤ CC n k p E :=
  Finset.sum_nonneg fun _ hW => mul_nonneg (S.pr_nonneg hW) (pow_nonneg S.rr_facts.1.le _)

theorem CC_anti (S : SZ n k p) : Antitone (CC n k p) := fun E E' h => by
  refine Finset.sum_le_sum fun W hW => mul_le_mul_of_nonneg_left ?_ (S.pr_nonneg hW)
  refine pow_le_pow_of_le_one S.rr_facts.1.le S.rr_facts.2.1 ?_
  have := Finset.card_le_card (Finset.inter_subset_inter_right (u := indepEdges W) h)
  omega

theorem DD_anti (S : SZ n k p) (v : Fin n) : Antitone fun E => DD n k p E v := fun E E' h => by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun W hW => ?_) fun W hW _ =>
    S.pr_nonneg (Finset.mem_filter.mp hW).1
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hW
  exact Finset.mem_filter.mpr ⟨h1, h2, (Finset.card_le_card
    (Finset.inter_subset_inter_right (u := indepEdges W) h)).trans h3⟩

/-- Passing is an increasing property of the edge set. -/
theorem pass_mono (S : SZ n k p) {E E' : Finset (Sym2 (Fin n))} (h : E ⊆ E') (hE : Pass n k p E) :
    Pass n k p E' :=
  ⟨(S.CC_anti h).trans hE.1, fun v => (S.DD_anti v h).trans (hE.2 v)⟩

/-! ### Part 1: Weights of a passing graph -/

theorem hw_mem (S : SZ n k p) (E : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    0 ≤ hw n k p E e ∧ hw n k p E e ≤ 1 ∧
      hw n k p E e ≤ 2 * defectPrice (labels n (v3ACut n p)) (graphOfFinset E) (fun W => price n k p W.card) e := by
  refine ⟨le_min zero_le_one (mul_nonneg (by norm_num) (Finset.sum_nonneg fun W hW =>
    S.pr_nonneg (Finset.mem_filter.mp hW).1)), min_le_left _ _, min_le_right _ _⟩

theorem sum_hw (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n)
    (T : Finset (Sym2 (Fin n))) : ∑ e ∈ T, hw n k p E e ≤ 2 * CC n k p E := by
  refine (Finset.sum_le_sum fun e _ => (S.hw_mem E e).2.2).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold defectPrice CC
  simp_rw [Finset.sum_filter, edgesIn_gof hE]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun W hW => ?_
  have hP := S.pr_nonneg hW
  by_cases h : ∃ e ∈ T, E ∩ indepEdges W = {e}
  · obtain ⟨e, he, h⟩ := h
    rw [h, Finset.card_singleton]
    simp only [Nat.reduceSub, pow_zero, mul_one]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      rw [ite_eq_right]
      intro h2; exact hne (Finset.singleton_injective h2).symm
    · exact fun h2 => absurd he h2
  · rw [Finset.sum_eq_zero]
    · exact mul_nonneg hP (pow_nonneg S.rr_facts.1.le _)
    · intro e he; rw [ite_eq_right fun h2 => h ⟨e, he, h2⟩]

theorem deg_hw (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (v : Fin n)
    (T : Finset (Sym2 (Fin n))) (hT : ∀ e ∈ T, v ∈ e) : ∑ e ∈ T, hw n k p E e ≤ 2 * DD n k p E v := by
  refine (Finset.sum_le_sum fun e _ => (S.hw_mem E e).2.2).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold defectPrice DD
  simp_rw [Finset.sum_filter, edgesIn_gof hE]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun W hW => ?_
  have hP := S.pr_nonneg hW
  by_cases h : ∃ e ∈ T, E ∩ indepEdges W = {e}
  · obtain ⟨e, he, h⟩ := h
    have hv : v ∈ W := by
      have h2 : e ∈ indepEdges W := (Finset.mem_inter.mp (h ▸ Finset.mem_singleton_self e)).2
      exact (Finset.mem_filter.mp h2).2 v (hT e he)
    rw [ite_eq_left ⟨hv, by rw [h, Finset.card_singleton]⟩, Finset.sum_eq_single e]
    · simp [h]
    · intro e' _ hne
      rw [ite_eq_right]
      intro h2; exact hne (Finset.singleton_injective (h2.symm.trans h))
    · exact fun h2 => absurd he h2
  · rw [Finset.sum_eq_zero]
    · split_ifs; exacts [hP, le_rfl]
    · intro e he; rw [ite_eq_right fun h2 => h ⟨e, he, h2⟩]

/-! ### Part 2: First and second moments -/

variable {𝒜 : Finset (Finset (Fin n))} {r : Sym2 (Fin n) → ℝ}

theorem pld_prob (hr : PlD p 𝒜 r) (S : SZ n k p) : Prob01 (edgePairs n) r := fun e he => by
  by_cases h : e ∈ matchingEdges 𝒜
  · rw [(hr e he).1 h]; norm_num
  · have := (hr e he).2 h; constructor <;> linarith [S.hp0]

theorem few_le (S : SZ n k p) (hr : PlD p 𝒜 r) {R : Finset (Sym2 (Fin n))} (hR : R ⊆ edgePairs n)
    (hc : R.card ≤ v3ACut n p ^ 2) :
    prodExp (edgePairs n) r (fun Y => rr n ^ ((Y ∩ R).card - 2))
      ≤ Real.exp (v3L n / 10 ^ 20) * (1 - p) ^ (R \ matchingEdges 𝒜).card := by
  obtain ⟨ρ0, ρ1, ρ2⟩ := S.rr_facts
  set Q := R \ matchingEdges 𝒜 with hQ
  have hQR : Q ⊆ R := Finset.sdiff_subset
  have h1 : prodExp (edgePairs n) r (fun Y => rr n ^ ((Y ∩ R).card - 2))
      ≤ prodExp (edgePairs n) r (fun Y => rr n ^ ((Y ∩ Q).card - 2)) :=
    pe_mono (S.pld_prob hr) fun Y _ => pow_le_pow_of_le_one ρ0.le ρ1 (by
      have := Finset.card_le_card (Finset.inter_subset_inter_right (u := Y) hQR)
      rw [Finset.inter_comm Q, Finset.inter_comm R] at this; omega)
  refine h1.trans ?_
  have hQm : ∀ e ∈ Q, e ∈ edgePairs n ∧ e ∉ matchingEdges 𝒜 := fun e he =>
    ⟨hR (Finset.mem_sdiff.mp he).1, (Finset.mem_sdiff.mp he).2⟩
  refine (pe_few (hQR.trans hR) (S.pld_prob hr) (fun e he => ((hr e (hQm e he).1).2 (hQm e he).2).1)
    (fun e he => ((hr e (hQm e he).1).2 (hQm e he).2).2) ρ0.le S.hp1.le 2).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith [S.hp1]) _)
  have hQa : (Q.card : ℝ) ≤ (v3ACut n p : ℝ) ^ 2 := by
    exact_mod_cast (Finset.card_le_card hQR).trans hc
  have ha : (10 : ℝ) ≤ v3ACut n p := by exact_mod_cast S.a_nat
  have hL := S.L_pos
  have h2 : rr n * Q.card ≤ 1 := by
    calc rr n * Q.card ≤ Real.exp (-(999 / 1000) * v3L n) * Real.exp (v3L n / 10 ^ 20) :=
          mul_le_mul ρ2 (hQa.trans (S.apow (by norm_num))) (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(999 / 1000) * v3L n + v3L n / 10 ^ 20) := (Real.exp_add _ _).symm
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : Real.exp (rr n * Q.card) ≤ 3 :=
    (Real.exp_le_exp.mpr h2).trans (by linarith [Real.exp_one_lt_d9])
  have h4 : (1 + Q.card : ℝ) ≤ (v3ACut n p : ℝ) ^ 3 := by nlinarith
  calc (1 + Q.card : ℝ) ^ 2 * Real.exp (rr n * Q.card) ≤ ((v3ACut n p : ℝ) ^ 3) ^ 2 * 3 := by gcongr
    _ ≤ ((v3ACut n p : ℝ) ^ 3) ^ 2 * v3ACut n p := by gcongr; linarith
    _ = (v3ACut n p : ℝ) ^ 7 := by ring
    _ ≤ _ := S.apow (by norm_num)

theorem card_iE_le (_ : SZ n k p) {W : Finset (Fin n)} (hW : W ∈ labels n (v3ACut n p)) :
    2 * (indepEdges W).card ≤ v3ACut n p ^ 2 := by
  rw [card_indepEdges, Nat.choose_two_right]
  have h1 := card_le_of_mem_labels hW
  have h2 := Nat.div_mul_le_self (W.card * (W.card - 1)) 2
  have h3 : W.card * (W.card - 1) ≤ v3ACut n p * v3ACut n p := Nat.mul_le_mul h1 (by omega)
  rw [pow_two]; omega

/-- The expectation of `𝒞`. -/
theorem CC_mean (S : SZ n k p) (F : Fam n p 𝒜) (hr : PlD p 𝒜 r) :
    prodExp (edgePairs n) r (CC n k p) ≤ Real.exp (1004 / 1000 * v3L n) := by
  have hL := S.L_pos
  have h1 : prodExp (edgePairs n) r (CC n k p)
      ≤ Real.exp (v3L n / 10 ^ 20) * ∑ W ∈ labels n (v3ACut n p), price n k p W.card * avp p 𝒜 W := by
    unfold CC
    rw [pe_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun W hW => ?_
    rw [pe_mul]
    have := S.few_le hr (iE_sub W) (by have := S.card_iE_le hW; omega)
    calc _ ≤ price n k p W.card * (Real.exp (v3L n / 10 ^ 20) * avp p 𝒜 W) :=
          mul_le_mul_of_nonneg_left this (S.pr_nonneg hW)
      _ = _ := by ring
  refine h1.trans ?_
  calc _ ≤ Real.exp (v3L n / 10 ^ 20) * Real.exp (1003 / 1000 * v3L n) := by gcongr; exact S.ov_all F
    _ = Real.exp (v3L n / 10 ^ 20 + 1003 / 1000 * v3L n) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- Total price at one vertex. -/
theorem vert_sum (S : SZ n k p) (v : Fin n) :
    ∑ W ∈ (labels n (v3ACut n p)).filter (fun W => v ∈ W), price n k p W.card * lr p W
      ≤ Real.exp (3 / 1000 * v3L n) := by
  have hL := S.L_pos
  have hn := S.n_pos
  refine (S.sum_lab_le _ (lr p) (c := Real.exp (21 / 10000 * v3L n)) ?_).trans ?_
  · intro u hu
    obtain ⟨p1, -, -⟩ := S.price_bounds' hu
    obtain ⟨-, l2, l3, -, l8⟩ := S.lab_loc hu
    have hcnt : (((Finset.univ : Finset (Fin n)).powersetCard u).filter (fun W => v ∈ W)).card
        ≤ n.choose (u - 1) := by
      have : n.choose (u - 1) = ((Finset.univ : Finset (Fin n)).powersetCard (u - 1)).card := by simp
      rw [this]
      refine Finset.card_le_card_of_injOn (fun W => W.erase v) ?_ ?_
      · intro W hW
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hW)
        refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩)
        rw [Finset.card_erase_of_mem h2, (Finset.mem_powersetCard.mp h1).2]
      · intro W hW W' hW' h
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hW)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hW')).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2]
        exact congrArg _ h
    have hchoose : (n.choose (u - 1) : ℝ) * n ≤ 2 * u * n.choose u := by
      have h1 := Nat.choose_succ_right_eq n (u - 1)
      rw [Nat.sub_add_cancel (by omega)] at h1
      have h2 : 2 * u ≤ n := by
        have h5 : (u : ℝ) ≤ v3ACut n p := by exact_mod_cast l3
        have h6 := S.s0_sq_le
        have h7 := S.s0_big
        have h8 := S.s0_bigH
        have : (2 * u : ℝ) ≤ n := by nlinarith
        exact_mod_cast this
      have h3 : n ≤ 2 * (n - (u - 1)) := by omega
      have h4 : n.choose (u - 1) * n ≤ 2 * u * n.choose u := by
        calc n.choose (u - 1) * n ≤ n.choose (u - 1) * (2 * (n - (u - 1))) := by gcongr
          _ = 2 * (n.choose (u - 1) * (n - (u - 1))) := by ring
          _ = 2 * u * n.choose u := by rw [← h1]; ring
      exact_mod_cast h4
    have hp1 : 0 ≤ 1 - p := by linarith [S.hp1]
    have e1 : ∑ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard u).filter (fun W => v ∈ W), lr p W
        ≤ (n.choose (u - 1) : ℝ) * (1 - p) ^ (u.choose 2) := by
      rw [Finset.sum_congr rfl fun W hW => show lr p W = (1 - p) ^ (u.choose 2) by
        unfold lr; rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).2],
        Finset.sum_const, nsmul_eq_mul]
      gcongr
    have hmu : 0 ≤ v3Mu n p u := by unfold v3Mu; positivity
    calc _ ≤ price n k p u * ((n.choose (u - 1) : ℝ) * (1 - p) ^ (u.choose 2)) := by gcongr
      _ = price n k p u * (((n.choose (u - 1) : ℝ) * n) * (1 - p) ^ (u.choose 2)) * (n : ℝ)⁻¹ := by
          field_simp
      _ ≤ price n k p u * ((2 * u * n.choose u) * (1 - p) ^ (u.choose 2)) * (n : ℝ)⁻¹ := by gcongr
      _ = price n k p u * (2 * u * v3Mu n p u) * (n : ℝ)⁻¹ := by unfold v3Mu; ring
      _ ≤ price n k p u * (18 * u * v3Mu n p u) * (n : ℝ)⁻¹ := by gcongr; norm_num
      _ ≤ Real.exp (1002 / 1000 * v3L n + 1 / 10 ^ 10 * v3L n) * Real.exp (-v3L n) := by
          rw [S.expn]; gcongr; exact S.price_small hu
      _ = Real.exp (1002 / 1000 * v3L n + 1 / 10 ^ 10 * v3L n + -v3L n) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · calc _ ≤ Real.exp (1 / 10000 * v3L n) * Real.exp (21 / 10000 * v3L n) := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = Real.exp (1 / 10000 * v3L n + 21 / 10000 * v3L n) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- Labels at `v` with at most one edge and no pair in common with `𝒜`. -/
noncomputable def D0 (n k : ℕ) (p : ℝ) (𝒜 : Finset (Finset (Fin n))) (E : Finset (Sym2 (Fin n)))
    (v : Fin n) : ℝ :=
  ∑ W ∈ (labels n (v3ACut n p)).filter (fun W => v ∈ W ∧ Disjoint (indepEdges W) (matchingEdges 𝒜)),
    price n k p W.card * (if (E ∩ indepEdges W).card ≤ 1 then 1 else 0)

/-- The second moment behind `max_v 𝒟_v ≤ n^{0.6}`. -/
theorem D0_sq (S : SZ n k p) (hr : PlD p 𝒜 r) :
    prodExp (edgePairs n) r (fun E => ∑ v, D0 n k p 𝒜 E v ^ 2) ≤ Real.exp (101 / 100 * v3L n) := by
  have hL := S.L_pos
  have hr01 := S.pld_prob hr
  obtain ⟨ρ0, ρ1, -⟩ := S.rr_facts
  set Λ := labels n (v3ACut n p) with hΛ
  set P : Finset (Fin n) → ℝ := fun W => price n k p W.card with hP
  have hP0 : ∀ W ∈ Λ, 0 ≤ P W := fun W hW => S.pr_nonneg hW
  have hp1 : 0 ≤ 1 - p := by linarith [S.hp1]
  set ε := Real.exp (v3L n / 10 ^ 20) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  set J : Finset (Fin n) → Finset (Fin n) → ℝ := fun W V =>
    P W * P V * (1 - p) ^ (indepEdges W ∪ indepEdges V).card with hJ
  -- one pair
  have two : ∀ W ∈ Λ, ∀ V ∈ Λ, Disjoint (indepEdges W) (matchingEdges 𝒜) →
      Disjoint (indepEdges V) (matchingEdges 𝒜) →
      prodExp (edgePairs n) r (fun E => (P W * (if (E ∩ indepEdges W).card ≤ 1 then 1 else 0))
        * (P V * (if (E ∩ indepEdges V).card ≤ 1 then 1 else 0))) ≤ ε * J W V := by
    intro W hW V hV hdW hdV
    set R := indepEdges W ∪ indepEdges V with hR
    have hRc : R.card ≤ v3ACut n p ^ 2 := by
      have h1 := S.card_iE_le hW
      have h2 := S.card_iE_le hV
      have h3 := Finset.card_union_le (indepEdges W) (indepEdges V)
      rw [hR]; omega
    have hRd : R \ matchingEdges 𝒜 = R :=
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdW, hdV⟩)
    have h1 := S.few_le hr (R := R) (Finset.union_subset (iE_sub W) (iE_sub V)) hRc
    rw [hRd] at h1
    calc _ ≤ prodExp (edgePairs n) r (fun E => (P W * P V) * rr n ^ ((E ∩ R).card - 2)) := by
          refine pe_mono hr01 fun E _ => ?_
          have hPP := mul_nonneg (hP0 W hW) (hP0 V hV)
          split_ifs with h2 h3
          · have h4 : (E ∩ R).card ≤ 2 := by
              rw [hR, Finset.inter_union_distrib_left]
              exact (Finset.card_union_le _ _).trans (by omega)
            have : (E ∩ R).card - 2 = 0 := by omega
            rw [this]; simp
          all_goals
            simp only [mul_zero, zero_mul]
            exact mul_nonneg hPP (pow_nonneg ρ0.le _)
      _ = (P W * P V) * prodExp (edgePairs n) r (fun E => rr n ^ ((E ∩ R).card - 2)) := pe_mul _ _ _ _
      _ ≤ (P W * P V) * (ε * (1 - p) ^ R.card) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (hP0 W hW) (hP0 V hV))
      _ = _ := by simp only [hJ]; ring
  have hJ0 : ∀ W ∈ Λ, ∀ V ∈ Λ, 0 ≤ J W V := fun W hW V hV =>
    mul_nonneg (mul_nonneg (hP0 W hW) (hP0 V hV)) (pow_nonneg hp1 _)
  -- one vertex
  have vert : ∀ v : Fin n, prodExp (edgePairs n) r (fun E => D0 n k p 𝒜 E v ^ 2)
      ≤ ε * (3 * v3L n * Real.exp (3 / 1000 * v3L n) + Real.exp (3 / 1000 * v3L n) ^ 2
        + ∑ W ∈ Λ.filter (fun W => v ∈ W), ∑ V ∈ nbr Λ W, J W V) := by
    intro v
    set Λv := Λ.filter (fun W => v ∈ W ∧ Disjoint (indepEdges W) (matchingEdges 𝒜)) with hΛv
    have e1 : (fun E => D0 n k p 𝒜 E v ^ 2) = fun E => ∑ W ∈ Λv, ∑ V ∈ Λv,
        (P W * (if (E ∩ indepEdges W).card ≤ 1 then 1 else 0))
        * (P V * (if (E ∩ indepEdges V).card ≤ 1 then 1 else 0)) := by
      funext E; unfold D0; rw [pow_two, Finset.sum_mul_sum]
    rw [e1, pe_sum]
    simp_rw [pe_sum]
    have m1 : ∀ W ∈ Λv, W ∈ Λ ∧ v ∈ W ∧ Disjoint (indepEdges W) (matchingEdges 𝒜) :=
      fun W hW => Finset.mem_filter.mp hW
    have hle : ∀ W ∈ Λv, ∀ V ∈ Λv,
        prodExp (edgePairs n) r (fun E => (P W * (if (E ∩ indepEdges W).card ≤ 1 then 1 else 0))
          * (P V * (if (E ∩ indepEdges V).card ≤ 1 then 1 else 0)))
        ≤ ε * ((if V = W then 3 * v3L n * (P W * lr p W) else 0) + (P W * lr p W) * (P V * lr p V)
          + (if V ∈ nbr Λ W then J W V else 0)) := by
      intro W hW V hV
      obtain ⟨a1, a2, a3⟩ := m1 W hW
      obtain ⟨b1, b2, b3⟩ := m1 V hV
      refine (two W a1 V b1 a3 b3).trans (mul_le_mul_of_nonneg_left ?_ hε0.le)
      have l1 := S.price_bounds' (lab_of_mem a1)
      have lW : 0 ≤ P W * lr p W := mul_nonneg (hP0 W a1) (pow_nonneg hp1 _)
      have lV : 0 ≤ P V * lr p V := mul_nonneg (hP0 V b1) (pow_nonneg hp1 _)
      have hjj := hJ0 W a1 V b1
      have hnn : 0 ≤ (if V ∈ nbr Λ W then J W V else 0) := by split_ifs; exacts [hjj, le_rfl]
      by_cases h1 : V = W
      · subst h1
        rw [ite_eq_left rfl]
        have : J V V ≤ 3 * v3L n * (P V * lr p V) := by
          simp only [hJ, Finset.union_self, card_indepEdges]
          calc _ = P V * (P V * lr p V) := by unfold lr; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right l1.2.1 lV
        have := mul_nonneg lV lV
        linarith
      · rw [ite_eq_right h1, zero_add]
        by_cases h2 : V ∈ nbr Λ W
        · rw [ite_eq_left h2]; linarith [mul_nonneg lW lV]
        · rw [ite_eq_right h2, add_zero]
          have h3 : Disjoint (indepEdges W) (indepEdges V) := by
            by_contra h3
            exact h2 (Finset.mem_filter.mpr ⟨b1, h1, h3⟩)
          simp only [hJ]
          rw [Finset.card_union_of_disjoint h3, pow_add, card_indepEdges, card_indepEdges]
          unfold lr; exact le_of_eq (by ring)
    refine (Finset.sum_le_sum fun W hW => Finset.sum_le_sum fun V hV => hle W hW V hV).trans ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ hε0.le
    have hsub : Λv ⊆ Λ.filter (fun W => v ∈ W) := fun W hW => by
      obtain ⟨a1, a2, -⟩ := m1 W hW; exact Finset.mem_filter.mpr ⟨a1, a2⟩
    have x1 : ∑ W ∈ Λv, P W * lr p W ≤ Real.exp (3 / 1000 * v3L n) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun W hW _ =>
        mul_nonneg (hP0 W (Finset.mem_filter.mp hW).1) (pow_nonneg hp1 _)).trans (S.vert_sum v)
    have x0 : 0 ≤ ∑ W ∈ Λv, P W * lr p W := Finset.sum_nonneg fun W hW =>
      mul_nonneg (hP0 W (m1 W hW).1) (pow_nonneg hp1 _)
    have y1 : ∑ W ∈ Λv, ∑ V ∈ Λv, (if V = W then 3 * v3L n * (P W * lr p W) else 0)
        ≤ 3 * v3L n * Real.exp (3 / 1000 * v3L n) := by
      calc _ = ∑ W ∈ Λv, 3 * v3L n * (P W * lr p W) := Finset.sum_congr rfl fun W hW => by
            rw [Finset.sum_ite_eq' Λv W, ite_eq_left hW]
        _ = 3 * v3L n * ∑ W ∈ Λv, P W * lr p W := by rw [Finset.mul_sum]
        _ ≤ _ := by gcongr
    have y2 : ∑ W ∈ Λv, ∑ V ∈ Λv, (P W * lr p W) * (P V * lr p V) ≤ Real.exp (3 / 1000 * v3L n) ^ 2 := by
      rw [← Finset.sum_mul_sum, ← pow_two]; gcongr
    have y3 : ∑ W ∈ Λv, ∑ V ∈ Λv, (if V ∈ nbr Λ W then J W V else 0)
        ≤ ∑ W ∈ Λ.filter (fun W => v ∈ W), ∑ V ∈ nbr Λ W, J W V := by
      refine (Finset.sum_le_sum fun W hW => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun W hW _ => Finset.sum_nonneg fun V hV => hJ0 W (Finset.mem_filter.mp hW).1 V
          (Finset.mem_filter.mp hV).1)
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun V hV => (Finset.mem_filter.mp hV).2)
        fun V hV _ => hJ0 W (m1 W hW).1 V (Finset.mem_filter.mp hV).1
    linarith
  rw [pe_sum]
  refine (Finset.sum_le_sum fun v _ => vert v).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have z1 : ∑ v : Fin n, ∑ W ∈ Λ.filter (fun W => v ∈ W), ∑ V ∈ nbr Λ W, J W V
      ≤ v3ACut n p * (18 * Real.exp (v3L n / 250 + v3L n / 10 ^ 10)) := by
    simp_rw [Finset.sum_filter (fun W => _ ∈ W)]
    rw [Finset.sum_comm]
    calc _ = ∑ W ∈ Λ, (W.card : ℝ) * ∑ V ∈ nbr Λ W, J W V := Finset.sum_congr rfl fun W _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 2; simp
      _ ≤ ∑ W ∈ Λ, (v3ACut n p : ℝ) * ∑ V ∈ nbr Λ W, J W V := Finset.sum_le_sum fun W hW =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_of_mem_labels hW)
            (Finset.sum_nonneg fun V hV => hJ0 W hW V (Finset.mem_filter.mp hV).1)
      _ = v3ACut n p * ∑ W ∈ Λ, ∑ V ∈ nbr Λ W, J W V := by rw [Finset.mul_sum]
      _ ≤ _ := by gcongr; exact S.pair_total
  have z2 : 3 * v3L n * Real.exp (3 / 1000 * v3L n) + Real.exp (3 / 1000 * v3L n) ^ 2
      ≤ Real.exp (7 / 1000 * v3L n) := by
    rw [← Real.exp_natCast_mul]; push_cast
    calc _ ≤ Real.exp (1 / 10 ^ 10 * v3L n) * Real.exp (3 / 1000 * v3L n) + Real.exp (2 * (3 / 1000 * v3L n)) := by
          gcongr; exact S.L3_le
      _ ≤ Real.exp (6 / 1000 * v3L n) + Real.exp (6 / 1000 * v3L n) := by
          rw [← Real.exp_add]
          exact add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
      _ = 2 * Real.exp (6 / 1000 * v3L n) := by ring
      _ ≤ Real.exp (1 / 1000 * v3L n) * Real.exp (6 / 1000 * v3L n) := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have z3 : v3ACut n p * (18 * Real.exp (v3L n / 250 + v3L n / 10 ^ 10)) ≤ Real.exp (v3L n) := by
    have h1 := S.apow (i := 1) (by norm_num)
    rw [pow_one] at h1
    calc _ ≤ Real.exp (v3L n / 10 ^ 20) * (Real.exp (1 / 10 * v3L n)
          * Real.exp (v3L n / 250 + v3L n / 10 ^ 10)) := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = Real.exp (v3L n / 10 ^ 20 + (1 / 10 * v3L n + (v3L n / 250 + v3L n / 10 ^ 10))) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc _ ≤ ε * ((n : ℝ) * Real.exp (7 / 1000 * v3L n) + Real.exp (v3L n)) := by
        gcongr; exact z1.trans z3
    _ ≤ ε * (Real.exp (1007 / 1000 * v3L n) + Real.exp (1007 / 1000 * v3L n)) := by
        gcongr
        · nth_rewrite 1 [← S.exp_L]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        · linarith
    _ = 2 * (ε * Real.exp (1007 / 1000 * v3L n)) := by ring
    _ ≤ Real.exp (1 / 1000 * v3L n) * (ε * Real.exp (1007 / 1000 * v3L n)) := by
        gcongr; exact S.const_le (by norm_num) (by norm_num)
    _ = Real.exp (1 / 1000 * v3L n + (v3L n / 10 ^ 20 + 1007 / 1000 * v3L n)) := by
        rw [hε, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-! ### Part 3: Failure -/

/-- Labels that meet `𝒜` in a pair, are not contained in a set of `𝒜`, and have at most one edge. -/
noncomputable def TT (n k : ℕ) (p : ℝ) (𝒜 : Finset (Finset (Fin n))) (E : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ W ∈ (labels n (v3ACut n p)).filter (fun W => (∀ A ∈ 𝒜, ¬ W ⊆ A) ∧
    1 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2), price n k p W.card * rr n ^ ((E ∩ indepEdges W).card - 2)

theorem TT_mean (S : SZ n k p) (F : Fam n p 𝒜) (hr : PlD p 𝒜 r) :
    prodExp (edgePairs n) r (TT n k p 𝒜) ≤ Real.exp (31 / 100 * v3L n) := by
  have hL := S.L_pos
  have h1 : prodExp (edgePairs n) r (TT n k p 𝒜)
      ≤ Real.exp (v3L n / 10 ^ 20) * ∑ W ∈ (labels n (v3ACut n p)).filter (fun W => (∀ A ∈ 𝒜, ¬ W ⊆ A) ∧
        1 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2), price n k p W.card * avp p 𝒜 W := by
    unfold TT
    rw [pe_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun W hW => ?_
    have hW := (Finset.mem_filter.mp hW).1
    rw [pe_mul]
    have := S.few_le hr (iE_sub W) (by have := S.card_iE_le hW; omega)
    calc _ ≤ price n k p W.card * (Real.exp (v3L n / 10 ^ 20) * avp p 𝒜 W) :=
          mul_le_mul_of_nonneg_left this (S.pr_nonneg hW)
      _ = _ := by ring
  refine h1.trans ?_
  calc _ ≤ Real.exp (v3L n / 10 ^ 20) * Real.exp (3 / 10 * v3L n) := by gcongr; exact S.ov_one F
    _ = Real.exp (v3L n / 10 ^ 20 + 3 / 10 * v3L n) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem TT_nonneg (S : SZ n k p) (E : Finset (Sym2 (Fin n))) : 0 ≤ TT n k p 𝒜 E :=
  Finset.sum_nonneg fun _ hW => mul_nonneg (S.pr_nonneg (Finset.mem_filter.mp hW).1)
    (pow_nonneg S.rr_facts.1.le _)

theorem DD_split (S : SZ n k p) (F : Fam n p 𝒜) (E : Finset (Sym2 (Fin n))) (v : Fin n) :
    DD n k p E v ≤ Real.exp (1 / 100 * v3L n) + TT n k p 𝒜 E + D0 n k p 𝒜 E v := by
  have hL := S.L_pos
  set Λ := labels n (v3ACut n p) with hΛ
  set X := Λ.filter (fun W => v ∈ W ∧ (E ∩ indepEdges W).card ≤ 1) with hX
  have hX0 : ∀ W ∈ X, W ∈ Λ ∧ v ∈ W ∧ (E ∩ indepEdges W).card ≤ 1 := fun W hW => Finset.mem_filter.mp hW
  have h1 : DD n k p E v ≤ ∑ W ∈ X.filter (fun W => ∃ A ∈ 𝒜, W ⊆ A), price n k p W.card
      + (∑ W ∈ X.filter (fun W => (∀ A ∈ 𝒜, ¬ W ⊆ A) ∧ 1 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2), price n k p W.card
      + ∑ W ∈ X.filter (fun W => Disjoint (indepEdges W) (matchingEdges 𝒜)), price n k p W.card) := by
    change ∑ W ∈ X, price n k p W.card ≤ _
    have fs : ∀ (Q : Finset (Fin n) → Prop) [DecidablePred Q], ∑ W ∈ X.filter Q, price n k p W.card
        = ∑ W ∈ X, if Q W then price n k p W.card else 0 := fun Q _ => Finset.sum_filter _ _
    rw [fs, fs, fs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun W hW => ?_
    have hP := S.pr_nonneg (hX0 W hW).1
    by_cases c1 : ∃ A ∈ 𝒜, W ⊆ A
    · rw [ite_eq_left c1]
      have : 0 ≤ (if (∀ A ∈ 𝒜, ¬ W ⊆ A) ∧ 1 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2 then price n k p W.card else 0)
        := by split_ifs; exacts [hP, le_rfl]
      have : 0 ≤ (if Disjoint (indepEdges W) (matchingEdges 𝒜) then price n k p W.card else 0) := by
        split_ifs; exacts [hP, le_rfl]
      linarith
    · rw [ite_eq_right c1, zero_add]
      by_cases c2 : 1 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2
      · rw [ite_eq_left ⟨fun A hA h => c1 ⟨A, hA, h⟩, c2⟩]
        have : 0 ≤ (if Disjoint (indepEdges W) (matchingEdges 𝒜) then price n k p W.card else 0) := by
          split_ifs; exacts [hP, le_rfl]
        linarith
      · rw [ite_eq_right fun h => c2 h.2, zero_add, ite_eq_left]
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero, card_inter_mE F.dis]
        omega
  have h2 : ∑ W ∈ X.filter (fun W => ∃ A ∈ 𝒜, W ⊆ A), price n k p W.card ≤ Real.exp (1 / 100 * v3L n) := by
    have ha := S.a_nat
    by_cases hv : ∃ A ∈ 𝒜, v ∈ A
    · obtain ⟨A, hA, hvA⟩ := hv
      have c1 : X.filter (fun W => ∃ A ∈ 𝒜, W ⊆ A)
          ⊆ (Finset.Icc (v3ACut n p - 2) (v3ACut n p)).biUnion fun u => A.powersetCard u := by
        intro W hW
        obtain ⟨hW1, B, hB, hWB⟩ := Finset.mem_filter.mp hW
        obtain ⟨d1, d2, -⟩ := hX0 W hW1
        have hBA : B = A := by
          by_contra hne
          exact Finset.disjoint_left.mp (F.dis hB hA hne) (hWB d2) hvA
        subst hBA
        refine Finset.mem_biUnion.mpr ⟨W.card, Finset.mem_Icc.mpr ?_, Finset.mem_powersetCard.mpr ⟨hWB, rfl⟩⟩
        rcases mem_labels.mp d1 with h | h | h <;> omega
      have c2 : ∀ u ∈ Finset.Icc (v3ACut n p - 2) (v3ACut n p), (A.powersetCard u).card ≤ v3ACut n p ^ 2 := by
        intro u hu
        obtain ⟨u1, u2⟩ := Finset.mem_Icc.mp hu
        rw [Finset.card_powersetCard]
        have h1 := F.size A hA
        rcases Nat.lt_or_ge A.card u with h | h
        · rw [Nat.choose_eq_zero_of_lt h]; positivity
        · rw [← Nat.choose_symm h]
          calc A.card.choose (A.card - u) ≤ A.card ^ (A.card - u) := Nat.choose_le_pow _ _
            _ ≤ v3ACut n p ^ (A.card - u) := Nat.pow_le_pow_left h1 _
            _ ≤ v3ACut n p ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
      have c3 : (X.filter (fun W => ∃ A ∈ 𝒜, W ⊆ A)).card ≤ 3 * v3ACut n p ^ 2 := by
        refine (Finset.card_le_card c1).trans (Finset.card_biUnion_le.trans
          ((Finset.sum_le_card_nsmul _ _ _ c2).trans ?_))
        rw [smul_eq_mul, Nat.card_Icc]; gcongr; omega
      have c4 : (3 * v3ACut n p ^ 2 : ℝ) ≤ Real.exp (v3L n / 10 ^ 20) := by
        refine le_trans ?_ (S.apow (i := 3) (by norm_num))
        have : (10 : ℝ) ≤ v3ACut n p := by exact_mod_cast ha
        nlinarith [sq_nonneg (v3ACut n p : ℝ)]
      calc _ ≤ ∑ _W ∈ X.filter (fun W => ∃ A ∈ 𝒜, W ⊆ A), 3 * v3L n := Finset.sum_le_sum fun W hW =>
            (S.price_bounds' (lab_of_mem (hX0 W (Finset.mem_filter.mp hW).1).1)).2.1
        _ = ((X.filter (fun W => ∃ A ∈ 𝒜, W ⊆ A)).card : ℝ) * (3 * v3L n) := by simp
        _ ≤ (3 * v3ACut n p ^ 2) * Real.exp (1 / 10 ^ 10 * v3L n) := by
            gcongr
            · exact_mod_cast c3
            · exact S.L3_le
        _ ≤ Real.exp (v3L n / 10 ^ 20) * Real.exp (1 / 10 ^ 10 * v3L n) := by gcongr
        _ = Real.exp (v3L n / 10 ^ 20 + 1 / 10 ^ 10 * v3L n) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    · rw [Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
      · exact (Real.exp_pos _).le
      · rintro W hW ⟨A, hA, h⟩
        exact hv ⟨A, hA, h (hX0 W hW).2.1⟩
  have h3 : ∑ W ∈ X.filter (fun W => (∀ A ∈ 𝒜, ¬ W ⊆ A) ∧ 1 ≤ ∑ A ∈ 𝒜, (W ∩ A).card.choose 2),
      price n k p W.card ≤ TT n k p 𝒜 E := by
    unfold TT
    refine (Finset.sum_le_sum fun W hW => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun W hW => ?_) fun W hW _ => mul_nonneg (S.pr_nonneg (Finset.mem_filter.mp hW).1)
        (pow_nonneg S.rr_facts.1.le _))
    · have : (E ∩ indepEdges W).card - 2 = 0 := by
        have := (hX0 W (Finset.mem_filter.mp hW).1).2.2; omega
      rw [this, pow_zero, mul_one]
    · obtain ⟨d1, d2⟩ := Finset.mem_filter.mp hW
      exact Finset.mem_filter.mpr ⟨(hX0 W d1).1, d2⟩
  have h4 : ∑ W ∈ X.filter (fun W => Disjoint (indepEdges W) (matchingEdges 𝒜)), price n k p W.card
      = D0 n k p 𝒜 E v := by
    unfold D0
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext W; simp only [hX, Finset.mem_filter]; tauto
  rw [h4] at h1
  linarith

/-- **Lemma 14.3.** A graph with absent pairs inside `𝒜` and densities at least `p` elsewhere fails with
probability at most `e^{-0.004 L}`. -/
theorem fail_prob (S : SZ n k p) (F : Fam n p 𝒜) (hr : PlD p 𝒜 r) :
    prodExp (edgePairs n) r (fun E => if Pass n k p E then (0 : ℝ) else 1) ≤ Real.exp (-(4 / 1000) * v3L n) := by
  have hL := S.L_pos
  have hr01 := S.pld_prob hr
  have key : ∀ E ⊆ edgePairs n, (if Pass n k p E then (0 : ℝ) else 1)
      ≤ Real.exp (-(101 / 100) * v3L n) * CC n k p E + (Real.exp (-(5 / 10) * v3L n) * TT n k p 𝒜 E
        + Real.exp (-(11 / 10) * v3L n) * ∑ v, D0 n k p 𝒜 E v ^ 2) := by
    intro E _
    have c1 := mul_nonneg (Real.exp_pos (-(101 / 100) * v3L n)).le (S.CC_nonneg E)
    have c2 := mul_nonneg (Real.exp_pos (-(5 / 10) * v3L n)).le (S.TT_nonneg (𝒜 := 𝒜) E)
    have c3 : 0 ≤ ∑ v, D0 n k p 𝒜 E v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
    have c4 := mul_nonneg (Real.exp_pos (-(11 / 10) * v3L n)).le c3
    split_ifs with h
    · linarith
    · by_contra hlt
      push Not at hlt
      apply h
      have inv : ∀ x y : ℝ, Real.exp (-x * v3L n) * y < 1 → y ≤ Real.exp (x * v3L n) := fun x y h => by
        have h1 : Real.exp (x * v3L n) * (Real.exp (-x * v3L n) * y) = y := by
          rw [← mul_assoc, ← Real.exp_add]; simp
        have := mul_le_mul_of_nonneg_left h.le (Real.exp_pos (x * v3L n)).le
        linarith
      have t1 := inv (101 / 100) _ (by linarith : Real.exp (-(101 / 100) * v3L n) * CC n k p E < 1)
      have t2 := inv (5 / 10) _ (by linarith : Real.exp (-(5 / 10) * v3L n) * TT n k p 𝒜 E < 1)
      have t3 := inv (11 / 10) _ (by linarith :
        Real.exp (-(11 / 10) * v3L n) * ∑ v, D0 n k p 𝒜 E v ^ 2 < 1)
      refine ⟨t1, fun v => ?_⟩
      have t4 : D0 n k p 𝒜 E v ≤ Real.exp (55 / 100 * v3L n) := by
        have h1 : D0 n k p 𝒜 E v ^ 2 ≤ Real.exp (55 / 100 * v3L n) ^ 2 := by
          refine (Finset.single_le_sum (f := fun v => D0 n k p 𝒜 E v ^ 2) (fun v _ => sq_nonneg _)
            (Finset.mem_univ v)).trans (t3.trans (le_of_eq ?_))
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
        exact le_of_sq_le_sq h1 (Real.exp_pos _).le
      have t5 := S.DD_split F E v
      have t6 : Real.exp (1 / 100 * v3L n) ≤ Real.exp (55 / 100 * v3L n) := Real.exp_le_exp.mpr (by linarith)
      have t7 : Real.exp (5 / 10 * v3L n) ≤ Real.exp (55 / 100 * v3L n) := Real.exp_le_exp.mpr (by linarith)
      have t8 : 3 * Real.exp (55 / 100 * v3L n) ≤ Real.exp (6 / 10 * v3L n) := by
        calc _ ≤ Real.exp (5 / 100 * v3L n) * Real.exp (55 / 100 * v3L n) := by
              gcongr; exact S.const_le (by norm_num) (by norm_num)
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      linarith
  refine (pe_mono hr01 key).trans ?_
  rw [pe_add, pe_add, pe_mul, pe_mul, pe_mul]
  have u1 : Real.exp (-(101 / 100) * v3L n) * prodExp (edgePairs n) r (CC n k p)
      ≤ Real.exp (-(5 / 1000) * v3L n) := by
    calc _ ≤ Real.exp (-(101 / 100) * v3L n) * Real.exp (1004 / 1000 * v3L n) := by
          gcongr; exact S.CC_mean F hr
      _ = Real.exp (-(101 / 100) * v3L n + 1004 / 1000 * v3L n) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have u2 : Real.exp (-(5 / 10) * v3L n) * prodExp (edgePairs n) r (TT n k p 𝒜)
      ≤ Real.exp (-(5 / 1000) * v3L n) := by
    calc _ ≤ Real.exp (-(5 / 10) * v3L n) * Real.exp (31 / 100 * v3L n) := by
          gcongr; exact S.TT_mean F hr
      _ = Real.exp (-(5 / 10) * v3L n + 31 / 100 * v3L n) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have u3 : Real.exp (-(11 / 10) * v3L n) * prodExp (edgePairs n) r (fun E => ∑ v, D0 n k p 𝒜 E v ^ 2)
      ≤ Real.exp (-(5 / 1000) * v3L n) := by
    calc _ ≤ Real.exp (-(11 / 10) * v3L n) * Real.exp (101 / 100 * v3L n) := by
          gcongr; exact S.D0_sq hr
      _ = Real.exp (-(11 / 10) * v3L n + 101 / 100 * v3L n) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc _ ≤ 3 * Real.exp (-(5 / 1000) * v3L n) := by linarith
    _ ≤ Real.exp (1 / 1000 * v3L n) * Real.exp (-(5 / 1000) * v3L n) := by
        gcongr; exact S.const_le (by norm_num) (by norm_num)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end SZ

end ChiGnpE2E.Corr
