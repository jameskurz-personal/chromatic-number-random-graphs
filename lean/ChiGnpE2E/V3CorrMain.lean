module

public import ChiGnpE2E.V3CorrCells
public import ChiGnpE2E.V3CorrExcl
public import ChiGnpE2E.V3CorrPlus
import Mathlib.Tactic

/-!
# Theorem A: Comparison with the Matching Sum (`V3CorrMain`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Theorem 1.9 of Paper 13 v4 without hypotheses, in the event form: outside events of probability
`o(1)`, `𝔉_k ≥ L^{12}` implies `χ ≤ k`, and `χ ≤ k` implies `𝔉_k ≥ -L^{12}`. The matching sum `Fp` is the
paper's (nonempty classes, cutoff `m_*`). The probability sandwich (`StmtA`) and the seam
(`SeamExist`) of `V3CorrDefs` follow.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Statements -/

/-- **The strengthened seam** at the auxiliary cutoff: both exceptional events, and the bridge
between the potentials with and without classes of size `0`. -/
def SeamExistEvents : Prop :=
  ∀ C K₀ ε : ℝ, 0 < C → 0 < K₀ → 0 < ε → ∃ L₀ : ℝ, ∀ (n k : ℕ) (p : ℝ), Reg L₀ C K₀ n k p →
    gnpProb n p (fun G => (v3L n) ^ 12 - 1 ≤ Phi n k p G ∧ ¬ G.chromaticNumber ≤ (k : ℕ∞)) ≤ ε ∧
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ Phi n k p G < -(v3L n) ^ 12) ≤ ε ∧
    (∀ M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)),
      let v := n - (matchingVerts M).card
      let j := k - M.card
      let Zp := tiltedZp (cap n p) (plusNu (cap n p) (v3q p) ((v : ℝ) / j)) (v3q p)
      0 ≤ v3SInt (cap n p) (v3q p) v j - SPlus (cap n p) (v3q p) v j ∧
        v3SInt (cap n p) (v3q p) v j - SPlus (cap n p) (v3q p) v j ≤ j / Zp ∧ j / Zp ≤ ε)

/-- **Theorem 1.9 (Theorem A) in the event form**, for the paper's matching sum `Fp`, for every band
constant `K₀`. The last clause compares `Fp` with the sum `F` that allows empty classes. -/
def StmtAEvents : Prop :=
  ∀ c : ℝ, 0 < c → ∀ K₀ : ℝ, 0 < K₀ → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ,
    c / Real.log (Real.log n) ≤ p → p ≤ 1 - Real.exp (-1 / 6) → ∀ k : ℕ, 1 ≤ k →
    |(n : ℝ) / k - v3S0 n p| ≤ K₀ * Real.log (v3L n) / v3L n →
    gnpProb n p (fun G => (v3L n) ^ 12 ≤ Fp n k p G ∧ ¬ G.chromaticNumber ≤ (k : ℕ∞)) ≤ ε ∧
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ Fp n k p G < -(v3L n) ^ 12) ≤ ε ∧
    ∀ G : SimpleGraph (Fin n), 0 ≤ F n k p G - Fp n k p G ∧ F n k p G - Fp n k p G ≤ ε

/-- **The two inequalities of Theorem 1.9** for the paper's matching sum `Fp`. -/
def StmtAPlus : Prop :=
  ∀ c : ℝ, 0 < c → ∀ K₀ : ℝ, 0 < K₀ → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ,
    c / Real.log (Real.log n) ≤ p → p ≤ 1 - Real.exp (-1 / 6) → ∀ k : ℕ, 1 ≤ k →
    |(n : ℝ) / k - v3S0 n p| ≤ K₀ * Real.log (v3L n) / v3L n →
    gnpProb n p (fun G => (v3L n) ^ 12 ≤ Fp n k p G) - ε
        ≤ gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞)) ∧
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞))
        ≤ gnpProb n p (fun G => -(v3L n) ^ 12 ≤ Fp n k p G) + ε

/-! ### Part 2: Quantitative forms for fixed `(n, k, p)` -/

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem m0_big (S : SZ n k p) : Real.exp (-(m0 n p : ℝ) / 10) ≤ Real.exp (-v3L n) := by
  refine Real.exp_le_exp.mpr ?_
  have hT := S.T_ge.1
  have hL := S.hL
  have h1 : dem n k p (v3ACut n p) ≤ demand n k p (sz n p) := by
    rw [demand_eq]
    exact Finset.single_le_sum (f := dem n k p) (fun u hu =>
      le_trans (by have := S.T_pos; positivity) (S.dem_T hu).1) (by simp [sz])
  have h2 := (S.dem_T (u := v3ACut n p) (by simp [sz])).1
  have h3 : demand n k p (sz n p) ≤ 325 / 1000 * (m0 n p : ℝ) := S.demand_le.1
  have h4 := S.const_le (x := 9999 / 10000) (c := 10 ^ 5) (by norm_num) (by norm_num)
  have h5 : (9999 / 20000 * v3L n) ^ 2 ≤ Real.exp (9999 / 10000 * v3L n) := by
    have h6 := Real.add_one_le_exp (9999 / 20000 * v3L n)
    have h7 : Real.exp (9999 / 10000 * v3L n) = Real.exp (9999 / 20000 * v3L n) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [h7]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith

/-- The two cutoffs differ by at least `1` with probability at most `e^{-L}`. -/
theorem cut_event (S : SZ n k p) :
    gnpProb n p (fun G => 1 ≤ F n k p G - Phi n k p G) ≤ Real.exp (-v3L n) := by
  have hm := gnpExp_markov (n := n) S.hp0.le S.hp1.le (t := (1 : ℝ)) zero_lt_one
    (fun G => F n k p G - Phi n k p G) (fun G => by linarith [Phi_le_F (k := k) S.s0_pos S.H_pos G])
  rw [div_one] at hm
  exact hm.trans (S.saddleFacts.cutoff.trans S.m0_big)

/-- The lower exceptional event for the paper's matching sum. -/
theorem lower_event_plus (S : SZ n k p) :
    gnpProb n p (fun G => v3L n ^ 12 ≤ Fp n k p G ∧ ¬ G.chromaticNumber ≤ (k : ℕ∞))
      ≤ 5 * Real.exp (-(1 / 1000) * v3L n) := by
  have hL := S.L_pos
  have h1 := gnpProb_mono (n := n) S.hp0.le S.hp1.le
    (E₁ := fun G => v3L n ^ 12 ≤ Fp n k p G ∧ ¬ G.chromaticNumber ≤ (k : ℕ∞))
    (E₂ := fun G => (v3L n ^ 12 - 1 ≤ Phi n k p G ∧ ¬ G.chromaticNumber ≤ (k : ℕ∞)) ∨
      1 ≤ F n k p G - Phi n k p G) (fun G hG => by
        have hb := (S.F_bridge G).1
        by_cases h : v3L n ^ 12 - 1 ≤ Phi n k p G
        · exact Or.inl ⟨h, hG.2⟩
        · right; push Not at h; linarith [hG.1])
  have h2 := h1.trans (gnpProb_union_le S.hp0.le S.hp1.le _ _)
  have h3 := S.exist_event
  have h4 := S.cut_event
  have h5 : Real.exp (-v3L n) ≤ Real.exp (-(1 / 1000) * v3L n) := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem small_terms (S : SZ n k p) :
    Real.exp (1 - v3L n ^ 12) ≤ Real.exp (-v3L n) ∧ Real.exp (-v3L n) ≤ 1 / Real.log (v3L n) := by
  have hL := S.hL
  have hL1 : 1 ≤ v3L n := by linarith
  have hll := S.logL_ge
  constructor
  · refine Real.exp_le_exp.mpr ?_
    have h1 : v3L n ^ 2 ≤ v3L n ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
    nlinarith
  · rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by linarith) ?_
    linarith [Real.log_le_sub_one_of_pos S.L_pos, Real.add_one_le_exp (v3L n)]

/-- The upper exceptional event for the paper's matching sum. -/
theorem upper_event_plus (S : SZ n k p) :
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ Fp n k p G < -v3L n ^ 12)
      ≤ 3 / Real.log (v3L n) := by
  have hL := S.hL
  have hL1 : 1 ≤ v3L n := by linarith
  have h12 : 1 ≤ v3L n ^ 12 := one_le_pow₀ hL1
  obtain ⟨t1, t2⟩ := S.small_terms
  have h1 := gnpProb_mono (n := n) S.hp0.le S.hp1.le
    (E₁ := fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ Fp n k p G < -v3L n ^ 12)
    (E₂ := fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ F n k p G < 1 - v3L n ^ 12) (fun G hG => by
      have hb := (S.F_bridge G).2
      have : Real.exp (-v3L n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact ⟨hG.1, by linarith [hG.2]⟩)
  have h2 := h1.trans (S.upper_event (1 - v3L n ^ 12) (by linarith))
  have h3 := S.m0_big
  have h4 : 3 / Real.log (v3L n) = 3 * (1 / Real.log (v3L n)) := by ring
  linarith

/-- The upper exceptional event at the auxiliary cutoff. -/
theorem upper_event_aux (S : SZ n k p) :
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ Phi n k p G < -v3L n ^ 12)
      ≤ 4 / Real.log (v3L n) := by
  have hL := S.hL
  have hL1 : 1 ≤ v3L n := by linarith
  have h12 : 1 ≤ v3L n ^ 12 := one_le_pow₀ hL1
  obtain ⟨t1, t2⟩ := S.small_terms
  have h1 := gnpProb_mono (n := n) S.hp0.le S.hp1.le
    (E₁ := fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ Phi n k p G < -v3L n ^ 12)
    (E₂ := fun G => (G.chromaticNumber ≤ (k : ℕ∞) ∧ F n k p G < 1 - v3L n ^ 12) ∨
      1 ≤ F n k p G - Phi n k p G) (fun G hG => by
        by_cases h : F n k p G < 1 - v3L n ^ 12
        · exact Or.inl ⟨hG.1, h⟩
        · right; push Not at h; linarith [hG.2])
  have h2 := h1.trans (gnpProb_union_le S.hp0.le S.hp1.le _ _)
  have h3 := S.upper_event (1 - v3L n ^ 12) (by linarith)
  have h4 := S.m0_big
  have h5 := S.cut_event
  have h6 : 4 / Real.log (v3L n) = 4 * (1 / Real.log (v3L n)) := by ring
  linarith

end SZ

/-! ### Part 3: The theorems -/

/-- All error terms are below `ε` once `L` is large. -/
theorem errors_small {ε : ℝ} (hε : 0 < ε) : ∃ L₁ : ℝ, ∀ L ≥ L₁,
    5 * Real.exp (-(1 / 1000) * L) ≤ ε ∧ 4 / Real.log L ≤ ε ∧ 1 < Real.log L ∧ Real.exp (-L) ≤ ε := by
  have h1 : ∀ᶠ L : ℝ in atTop, 5 * Real.exp (-(1 / 1000) * L) ≤ ε := by
    have h : Tendsto (fun L : ℝ => 5 * Real.exp (-(1 / 1000) * L)) atTop (𝓝 (5 * 0)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))).const_mul 5
    rw [mul_zero] at h
    exact h.eventually (Iic_mem_nhds hε)
  have h2 : ∀ᶠ L : ℝ in atTop, 4 / Real.log L ≤ ε :=
    (Real.tendsto_log_atTop.const_div_atTop 4).eventually (Iic_mem_nhds hε)
  have h3 : ∀ᶠ L : ℝ in atTop, 1 < Real.log L := Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1)
  have h4 : ∀ᶠ L : ℝ in atTop, Real.exp (-L) ≤ ε :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually (Iic_mem_nhds hε)
  obtain ⟨L₁, h⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and h4)))
  exact ⟨L₁, h⟩

/-- **The strengthened seam holds without hypotheses.** -/
theorem seamExistEvents : SeamExistEvents := by
  intro C K₀ ε hC hK hε
  obtain ⟨L₀, h0⟩ := reg_sz C K₀ hC hK
  obtain ⟨L₁, h1⟩ := errors_small hε
  refine ⟨max L₀ L₁, fun n k p R => ?_⟩
  have S := h0 n k p { R with hL := (le_max_left _ _).trans R.hL }
  obtain ⟨e1, e2, -, e4⟩ := h1 (v3L n) ((le_max_right _ _).trans R.hL)
  refine ⟨S.exist_event.trans ?_, S.upper_event_aux.trans e2, fun M hM => ?_⟩
  · linarith [Real.exp_pos (-(1 / 1000) * v3L n)]
  · obtain ⟨b1, b2, b3⟩ := S.S_bridge hM
    exact ⟨b1, b2, b3.trans e4⟩

/-- From an exceptional event to an inequality of probabilities. -/
theorem prob_le_of_event {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {A B : SimpleGraph (Fin n) → Prop}
    {ε : ℝ} (h : gnpProb n p (fun G => A G ∧ ¬ B G) ≤ ε) : gnpProb n p A ≤ gnpProb n p B + ε := by
  have h1 := gnpProb_mono (n := n) hp0 hp1 (E₁ := A) (E₂ := fun G => B G ∨ (A G ∧ ¬ B G))
    fun G hG => (em (B G)).imp id fun h => ⟨hG, h⟩
  linarith [h1.trans (gnpProb_union_le hp0 hp1 _ _)]

/-- **The seam `SeamExist` of `V3CorrDefs` holds without hypotheses.** -/
theorem seamExist : SeamExist := by
  intro C K₀ ε hC hK hε
  obtain ⟨L₀, h⟩ := seamExistEvents C K₀ ε hC hK hε
  refine ⟨L₀, fun n k p R => ?_⟩
  linarith [prob_le_of_event R.hp0.le R.hp1.le (h n k p R).1]

/-- The hypotheses of Theorem 1.9 give `Reg` for large `n`. -/
theorem reg_of_range {c K₀ L₀ : ℝ} (hc : 0 < c) : ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ,
    c / Real.log (Real.log n) ≤ p → p ≤ 1 - Real.exp (-1 / 6) → ∀ k : ℕ, 1 ≤ k →
    |(n : ℝ) / k - v3S0 n p| ≤ K₀ * Real.log (v3L n) / v3L n → Reg L₀ (1 / c) K₀ n k p := by
  have h1 : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((h1.eventually (eventually_ge_atTop L₀)).and
    ((Real.tendsto_log_atTop.comp h1).eventually (eventually_gt_atTop 0)))
  refine ⟨N, fun n hn p hp1 hp2 k hk hb => ?_⟩
  obtain ⟨n1, n2⟩ := hN n hn
  have n2' : 0 < Real.log (Real.log n) := n2
  have hp0 : 0 < p := (div_pos hc n2').trans_le hp1
  have hplt : p < 1 := by linarith [Real.exp_pos (-1 / 6)]
  refine ⟨n1, hp0, hplt, six_le_v3H hp0 hp2, ?_, hk, hb⟩
  have hq : p ≤ v3q p := by
    unfold v3q
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - p by linarith)]
  unfold v3H
  change 1 / v3q p ≤ 1 / c * Real.log (Real.log n)
  rw [div_le_iff₀ n2'] at hp1
  rw [div_le_iff₀ (hp0.trans_le hq), one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

/-- **Theorem A (Theorem 1.9) in the event form, without hypotheses.** -/
theorem stmtAEvents : StmtAEvents := by
  intro c hc K₀ hK ε hε
  obtain ⟨L₀, h0⟩ := reg_sz (1 / c) K₀ (by positivity) hK
  obtain ⟨L₁, h1⟩ := errors_small hε
  obtain ⟨N, hN⟩ := reg_of_range (c := c) (K₀ := K₀) (L₀ := max L₀ L₁) hc
  refine ⟨N, fun n hn p hp1 hp2 k hk hb => ?_⟩
  have R := hN n hn p hp1 hp2 k hk hb
  have S := h0 n k p { R with hL := (le_max_left _ _).trans R.hL }
  obtain ⟨e1, e2, e3, e4⟩ := h1 (v3L n) ((le_max_right _ _).trans R.hL)
  refine ⟨S.lower_event_plus.trans e1, S.upper_event_plus.trans (le_trans ?_ e2), fun G => ?_⟩
  · gcongr; norm_num
  · have := S.F_bridge G
    constructor <;> linarith

/-- **Theorem A (Theorem 1.9), without hypotheses**, for the paper's matching sum. -/
theorem stmtAPlus : StmtAPlus := by
  intro c hc K₀ hK ε hε
  obtain ⟨N, hN⟩ := stmtAEvents c hc K₀ hK ε hε
  obtain ⟨N', hN'⟩ := reg_of_range (c := c) (K₀ := K₀) (L₀ := 0) hc
  refine ⟨max N N', fun n hn p hp1 hp2 k hk hb => ?_⟩
  have R := hN' n ((le_max_right _ _).trans hn) p hp1 hp2 k hk hb
  obtain ⟨h1, h2, -⟩ := hN n ((le_max_left _ _).trans hn) p hp1 hp2 k hk hb
  constructor
  · linarith [prob_le_of_event R.hp0.le R.hp1.le h1]
  · refine prob_le_of_event R.hp0.le R.hp1.le (le_trans ?_ h2)
    exact gnpProb_mono R.hp0.le R.hp1.le fun G h => ⟨h.1, not_le.mp h.2⟩

/-- **The statement `StmtA` of `V3CorrDefs` holds**, for every positive band constant. -/
theorem stmtA : StmtA := by
  intro c hc
  refine ⟨1, fun K₀ hK' ε hε => ?_⟩
  have hK : 0 < K₀ := by linarith
  obtain ⟨L₀, h0⟩ := reg_sz (1 / c) K₀ (by positivity) hK
  obtain ⟨L₁, h1⟩ := errors_small hε
  obtain ⟨N, hN⟩ := reg_of_range (c := c) (K₀ := K₀) (L₀ := max L₀ L₁) hc
  refine ⟨N, fun n hn p hp1 hp2 k hk hb => ?_⟩
  have R := hN n hn p hp1 hp2 k hk hb
  have S := h0 n k p { R with hL := (le_max_left _ _).trans R.hL }
  obtain ⟨e1, e2, e3, -⟩ := h1 (v3L n) ((le_max_right _ _).trans R.hL)
  have hL := S.L_pos
  constructor
  · have h2 := gnpProb_mono (n := n) S.hp0.le S.hp1.le
      (E₁ := fun G => v3L n ^ 12 ≤ F n k p G ∧ ¬ G.chromaticNumber ≤ (k : ℕ∞))
      (E₂ := fun G => (v3L n ^ 12 - 1 ≤ Phi n k p G ∧ ¬ G.chromaticNumber ≤ (k : ℕ∞)) ∨
        1 ≤ F n k p G - Phi n k p G) (fun G hG => by
          by_cases h : v3L n ^ 12 - 1 ≤ Phi n k p G
          · exact Or.inl ⟨h, hG.2⟩
          · right; push Not at h; linarith [hG.1])
    have h3 := h2.trans (gnpProb_union_le S.hp0.le S.hp1.le _ _)
    have h4 := S.exist_event
    have h5 := S.cut_event
    have h6 : Real.exp (-v3L n) ≤ Real.exp (-(1 / 1000) * v3L n) := Real.exp_le_exp.mpr (by linarith)
    linarith [prob_le_of_event S.hp0.le S.hp1.le (h3.trans (by linarith : _ ≤ ε))]
  · refine prob_le_of_event S.hp0.le S.hp1.le (le_trans ?_ (S.upper_event_plus.trans (le_trans ?_ e2)))
    · exact gnpProb_mono S.hp0.le S.hp1.le fun G h =>
        ⟨h.1, (S.F_bridge G).1.trans_lt (not_le.mp h.2)⟩
    · gcongr; norm_num

end ChiGnpE2E.Corr
