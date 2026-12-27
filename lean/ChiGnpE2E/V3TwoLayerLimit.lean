module

public import ChiGnpE2E.V3TwoLayerExistence
public import ChiGnpE2E.V3TwoLayerFluct
import Mathlib.Tactic

/-!
# Limit Laws at Identical Integers in `G(n, p)` and `G(n, m)` (`V3TwoLayerLimit`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Passes from the finite inequalities `v3_twoLayer_upper`, `v3_twoLayer_lower` and the normal limit
of `log ℜ_k` to limits of `P(χ ≤ k_j)` along sequences of parameters:
1. `v3_core_limit`: if `P_p(log ℜ_k ≥ J₀ + t h) → c` for `t = -2, 0, 1`, then `P_{p'}(χ ≤ k) → c`
   for every frozen density `p'`.
2. `v3_gaussian_limit`: `P_{p'}(χ ≤ k_j) → Φ(x)` if `(k_j - z_j) / σ_j → x` and `σ_j` is bounded
   away from `0`.
3. `v3_degenerate_limit`: `P_{p'}(χ ≤ k_j) → 1` or `0` if `σ_j → 0` and `k_j` is at least half a
   colour above or below `z_j`.
4. `v3_gnm_limit`: the same limits for `G(n, ⌊p N⌋)` at identical integers.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Model-independent preliminaries -/

/-- `P(lim)` in the two models: `v3Gnm n p` is `G(n, m)` with `m = ⌊p N⌋`. -/
noncomputable def v3EdgeCount (n : ℕ) (p : ℝ) : ℕ := Nat.floor (p * (n.choose 2 : ℝ))

/-- Lower and upper sandwich densities `p ∓ 2 (log L) √(p / N)`. -/
noncomputable def v3PLo (n : ℕ) (p : ℝ) : ℝ :=
  p - 2 * Real.log (v3L n) * Real.sqrt (p / (n.choose 2 : ℝ))

noncomputable def v3PHi (n : ℕ) (p : ℝ) : ℝ :=
  p + 2 * Real.log (v3L n) * Real.sqrt (p / (n.choose 2 : ℝ))

theorem v3Frozen_self {n : ℕ} {p : ℝ} (B : V3Base n p) : V3Frozen n p p :=
  ⟨by rw [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg zero_le_two B.sizes.logL_pos.le) (Real.sqrt_nonneg _)⟩

theorem v3Frozen_lo {n : ℕ} {p : ℝ} (B : V3Base n p) : V3Frozen n p (v3PLo n p) :=
  ⟨by have h : 0 ≤ 2 * Real.log (v3L n) * Real.sqrt (p / (n.choose 2 : ℝ)) :=
        mul_nonneg (mul_nonneg zero_le_two B.sizes.logL_pos.le) (Real.sqrt_nonneg _)
      unfold v3PLo
      rw [show p - 2 * Real.log (v3L n) * Real.sqrt (p / (n.choose 2 : ℝ)) - p
        = -(2 * Real.log (v3L n) * Real.sqrt (p / (n.choose 2 : ℝ))) by ring, abs_neg,
        abs_of_nonneg h]⟩

theorem v3Frozen_hi {n : ℕ} {p : ℝ} (B : V3Base n p) : V3Frozen n p (v3PHi n p) :=
  ⟨by have h : 0 ≤ 2 * Real.log (v3L n) * Real.sqrt (p / (n.choose 2 : ℝ)) :=
        mul_nonneg (mul_nonneg zero_le_two B.sizes.logL_pos.le) (Real.sqrt_nonneg _)
      unfold v3PHi
      rw [add_sub_cancel_left, abs_of_nonneg h]⟩

/-- Event probability in `G(n, p)` as a `powersetProb`. -/
theorem powersetProb_edgePairs_eq_gnpProb {n : ℕ} (r : ℝ) (E : SimpleGraph (Fin n) → Prop) :
    powersetProb (edgePairs n) r (fun T => E (graphOfFinset T)) = gnpProb n r E := by
  rw [gnpProb_eq_exp_indicator, gnpExp_eq_powersetExp]
  rfl

/-- **Finite sandwich:** `G(n, ⌊p N⌋)` lies between the two sandwich densities up to an error
`3 / log² L` for decreasing events. -/
theorem v3_gnm_sandwich {n k : ℕ} {p : ℝ} (R : V3Reg n k p) (E : SimpleGraph (Fin n) → Prop)
    (hE : ∀ G₁ G₂ : SimpleGraph (Fin n), G₁ ≤ G₂ → E G₂ → E G₁) :
    gnmProb n (v3EdgeCount n p) E ≤ gnpProb n (v3PLo n p) E + 3 / Real.log (v3L n) ∧
    gnpProb n (v3PHi n p) E - 3 / Real.log (v3L n) ≤ gnmProb n (v3EdgeCount n p) E := by
  have B := R.base
  have S := B.sizes
  obtain ⟨hlogL, hlog100⟩ := v3_logL_small B
  have Tl := v3_tilt_facts R (v3Frozen_lo B)
  have Th := v3_tilt_facts R (v3Frozen_hi B)
  have hn := S.n_pos
  have hN : 0 < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) Tl.N_lo
  have hpN : 0 < p * (n.choose 2 : ℝ) := mul_pos R.hp0 hN
  set d := Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ)) with hd
  have hroot : Real.sqrt (p / (n.choose 2 : ℝ)) * (n.choose 2 : ℝ)
      = Real.sqrt (p * (n.choose 2 : ℝ)) := by
    have h1 : p * (n.choose 2 : ℝ) = p / (n.choose 2 : ℝ) * (n.choose 2 : ℝ) ^ 2 := by field_simp
    rw [h1, Real.sqrt_mul (div_nonneg R.hp0.le hN.le), Real.sqrt_sq hN.le]
  have hlo : v3PLo n p * (n.choose 2 : ℝ) = p * (n.choose 2 : ℝ) - 2 * d := by
    unfold v3PLo; rw [hd, ← hroot]; ring
  have hhi : v3PHi n p * (n.choose 2 : ℝ) = p * (n.choose 2 : ℝ) + 2 * d := by
    unfold v3PHi; rw [hd, ← hroot]; ring
  have hsq1 : 1 ≤ Real.sqrt (p * (n.choose 2 : ℝ)) := by
    rw [Real.one_le_sqrt]
    have hL_pos := S.L_pos
    have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
    have hH_pos : 0 < v3H p := lt_of_lt_of_le (by norm_num) S.H_big
    have h1 : 1 / v3L n ≤ p := by
      have h2 := v3q_le_p_add_sq R.hp0.le R.hp1
      rw [S.q_eq] at h2
      have h3 : 1 / v3H p ≤ 2 * p := by nlinarith only [h2, R.hp0, R.hp1]
      have h4 : 2 / v3L n ≤ 1 / v3H p := by
        rw [div_le_div_iff₀ hL_pos hH_pos]; linarith only [S.H_le]
      have h5 : 2 / v3L n = 2 * (1 / v3L n) := by ring
      linarith only [h3, h4, h5]
    have h6 : (v3L n) ^ 2 ≤ (n : ℝ) :=
      (pow_le_pow_right₀ (by linarith only [hL100]) (by norm_num)).trans S.n_ge
    have h7 : v3L n ≤ (n.choose 2 : ℝ) := by
      refine le_trans ?_ Tl.N_lo
      have h8 : v3L n * 4 ≤ (v3L n) ^ 2 := by nlinarith only [hL100]
      have h9 : (n : ℝ) * 1 ≤ (n : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith only [h6, h8, hL100]) hn.le
      linarith only [h6, h8, h9]
    calc (1 : ℝ) = 1 / v3L n * v3L n := by field_simp
      _ ≤ p * (n.choose 2 : ℝ) := mul_le_mul h1 h7 hL_pos.le R.hp0.le
  have hd1 : 1 ≤ d := by
    rw [hd]; nlinarith only [hsq1, hlog100]
  have hd_pos : 0 < d := by linarith only [hd1]
  set m := v3EdgeCount n p with hm
  have hm1 : (m : ℝ) ≤ p * (n.choose 2 : ℝ) := Nat.floor_le hpN.le
  have hm2 : p * (n.choose 2 : ℝ) - 1 < (m : ℝ) := by
    have : p * (n.choose 2 : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [this]
  have hmN : m ≤ (edgePairs n).card := by
    rw [card_edgePairs]
    have h1 : (m : ℝ) ≤ (n.choose 2 : ℝ) :=
      hm1.trans (mul_le_of_le_one_left hN.le (by linarith only [R.hp1]))
    exact_mod_cast h1
  have hE' : ∀ T₁ ⊆ edgePairs n, ∀ T₂ ⊆ edgePairs n, T₁ ⊆ T₂ →
      E (graphOfFinset T₂) → E (graphOfFinset T₁) := by
    intro T₁ h1 T₂ h2 h12
    refine hE _ _ ?_
    rw [← SimpleGraph.edgeFinset_subset_edgeFinset, edgeFinset_graphOfFinset h1,
      edgeFinset_graphOfFinset h2]
    exact h12
  have hsw := fixedCardProb_sandwich_of_antitone (edgePairs n) hmN Tl.p'_pos.le
    (by linarith only [Tl.p'_le]) Th.p'_pos.le (by linarith only [Th.p'_le])
    (E := fun T => E (graphOfFinset T)) hE'
  rw [fixedCardProb_edgePairs_eq_gnmProb, powersetProb_edgePairs_eq_gnpProb,
    powersetProb_edgePairs_eq_gnpProb] at hsw
  -- Chebyshev tails
  have htail : ∀ r : ℝ, 0 < r → r ≤ 3 / 5 → r * (n.choose 2 : ℝ) ≤ 3 * (p * (n.choose 2 : ℝ)) →
      gnpProb n r (fun G => d ≤ |(G.edgeFinset.card : ℝ) - r * (n.choose 2 : ℝ)|)
        ≤ 3 / Real.log (v3L n) := by
    intro r hr0 hr1 hr
    refine (gnpProb_edgeCard_dev_chebyshev hr0.le (by linarith only [hr1]) hd_pos).trans ?_
    rw [div_le_div_iff₀ (by positivity) S.logL_pos, hd, mul_pow, Real.sq_sqrt hpN.le]
    have h1 : r * (1 - r) * (n.choose 2 : ℝ) ≤ 3 * (p * (n.choose 2 : ℝ)) := by
      refine le_trans ?_ hr
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr0.le (by linarith only [hr0])) hN.le
    have h2 := mul_le_mul_of_nonneg_right h1 S.logL_pos.le
    have h3 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log (v3L n) by linarith only [hlog100])
      (mul_pos hpN S.logL_pos).le
    linarith only [h2, h3]
  have hdN : 2 * d ≤ 2 * (p * (n.choose 2 : ℝ)) := by
    have h1 : 0 ≤ v3PLo n p * (n.choose 2 : ℝ) := mul_nonneg Tl.p'_pos.le hN.le
    rw [hlo] at h1
    linarith only [h1, hpN]
  have hconv : ∀ (r : ℝ) (A : ℕ → Prop), powersetProb (edgePairs n) r (fun T => A T.card)
      = gnpProb n r (fun G => A G.edgeFinset.card) := by
    intro r A
    rw [← powersetProb_edgePairs_eq_gnpProb]
    refine powersetProb_congr fun T hT => ?_
    rw [edgeFinset_graphOfFinset (Finset.mem_powerset.mp hT)]
  have ht1 : powersetProb (edgePairs n) (v3PLo n p) (fun T => m < T.card)
      ≤ 3 / Real.log (v3L n) := by
    rw [hconv (v3PLo n p) (fun c => m < c)]
    refine (gnpProb_mono Tl.p'_pos.le (by linarith only [Tl.p'_le]) fun G hG => ?_).trans
      (htail _ Tl.p'_pos Tl.p'_le (by rw [hlo]; linarith only [hd_pos, hpN]))
    refine le_trans ?_ (le_abs_self _)
    have h1 : (m : ℝ) < (G.edgeFinset.card : ℝ) := by exact_mod_cast hG
    rw [hlo]; linarith only [h1, hm2, hd1]
  have ht2 : powersetProb (edgePairs n) (v3PHi n p) (fun T => T.card < m)
      ≤ 3 / Real.log (v3L n) := by
    rw [hconv (v3PHi n p) (fun c => c < m)]
    refine (gnpProb_mono Th.p'_pos.le (by linarith only [Th.p'_le]) fun G hG => ?_).trans
      (htail _ Th.p'_pos Th.p'_le (by rw [hhi]; linarith only [hdN]))
    have h0 := neg_abs_le ((G.edgeFinset.card : ℝ) - v3PHi n p * (n.choose 2 : ℝ))
    refine le_trans ?_ (by linarith only [h0] :
      v3PHi n p * (n.choose 2 : ℝ) - (G.edgeFinset.card : ℝ)
        ≤ |(G.edgeFinset.card : ℝ) - v3PHi n p * (n.choose 2 : ℝ)|)
    have h1 : (G.edgeFinset.card : ℝ) < (m : ℝ) := by exact_mod_cast hG
    rw [hhi]; linarith only [h1, hm1, hd_pos]
  exact ⟨hsw.1.trans (by linarith only [ht1]), le_trans (by linarith only [ht2]) hsw.2⟩

/-! ### Part 2: From the normalizer to the chromatic number -/

/-- Parameters along a sequence: `n → ∞`, the standing hypotheses hold eventually, and
`H / log L → ∞`. -/
structure V3Seq (N : ℕ → ℕ) (P : ℕ → ℝ) : Prop where
  base : ∀ᶠ j in atTop, V3Base (N j) (P j)
  hN : Tendsto N atTop atTop
  hH : Tendsto (fun j => v3H (P j) / Real.log (v3L (N j))) atTop atTop

theorem V3Seq.L_top {N : ℕ → ℕ} {P : ℕ → ℝ} (Q : V3Seq N P) :
    Tendsto (fun j => v3L (N j)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp Q.hN)

theorem V3Seq.logL_top {N : ℕ → ℕ} {P : ℕ → ℝ} (Q : V3Seq N P) :
    Tendsto (fun j => Real.log (v3L (N j))) atTop atTop := Real.tendsto_log_atTop.comp Q.L_top

theorem V3Seq.H_top {N : ℕ → ℕ} {P : ℕ → ℝ} (Q : V3Seq N P) :
    Tendsto (fun j => v3H (P j)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Q.hH.atTop_mul_atTop₀ Q.logL_top)
  filter_upwards [Q.logL_top.eventually_gt_atTop 0] with j hj
  rw [div_mul_cancel₀ _ hj.ne']

/-- A window of integers around the centre that is certainly central. -/
def V3Near (N K : ℕ → ℕ) (P : ℕ → ℝ) : Prop :=
  ∀ᶠ j in atTop, |(K j : ℝ) - v3TLCenter (N j) (P j)| * (v3L (N j)) ^ 5
    ≤ (v3TwoLayerMCap (N j) (P j) : ℝ)

/-- Finite consequences of `V3Near` at one index. -/
theorem v3_near_facts {n k : ℕ} {p : ℝ} (B : V3Base n p)
    (h : |(k : ℝ) - v3TLCenter n p| * (v3L n) ^ 5 ≤ (v3TwoLayerMCap n p : ℝ)) :
    V3Reg n k p ∧
    |v3MeanLogR n k p - v3J0 n p - ((k : ℝ) - v3TLCenter n p) * v3D n p|
      ≤ 9 * (v3H p * v3L n) * |(k : ℝ) - v3TLCenter n p| ∧
    v3SInt (v3ACut n p - 2) (v3q p) n k ≤ (v3TwoLayerMCap n p : ℝ) := by
  have S := B.sizes
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  set y := |(k : ℝ) - v3TLCenter n p| with hy
  have hy0 : 0 ≤ y := abs_nonneg _
  have hm0 : (0 : ℝ) ≤ (v3TwoLayerMCap n p : ℝ) := Nat.cast_nonneg _
  have h7 : y ≤ (n : ℝ) / (v3L n) ^ 7 := by
    rw [le_div_iff₀ (by positivity)]
    calc y * (v3L n) ^ 7 = y * (v3L n) ^ 5 * (v3L n) ^ 2 := by ring
      _ ≤ (v3TwoLayerMCap n p : ℝ) * (v3L n) ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ ≤ (v3L n) ^ 100 * (v3TwoLayerMCap n p : ℝ) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hm0
      _ ≤ (n : ℝ) := S.m_hi
  obtain ⟨R, h1, h2⟩ := (v3TLCenter_spec B).2.2 k h7
  refine ⟨R, h1, h2.trans ?_⟩
  have hJ := (v3J0_bounds B).2
  have h3 : 3 * (v3H p * (v3L n) ^ 2) * y ≤ (v3TwoLayerMCap n p : ℝ) / 2 := by
    have h4 : 3 * (v3H p * (v3L n) ^ 2) ≤ (v3L n) ^ 5 / 2 := by
      have h5 := mul_le_mul_of_nonneg_right S.H_le (sq_nonneg (v3L n))
      have h6 : (v3L n) ^ 5 = (v3L n) ^ 2 * (v3L n) ^ 3 := by ring
      have h8 : (3 : ℝ) ≤ (v3L n) ^ 2 := by nlinarith only [hL100]
      have h9 := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ (v3L n) ^ 3)
      rw [h6]
      linarith only [h5, h9]
    calc 3 * (v3H p * (v3L n) ^ 2) * y ≤ (v3L n) ^ 5 / 2 * y := mul_le_mul_of_nonneg_right h4 hy0
      _ = y * (v3L n) ^ 5 / 2 := by ring
      _ ≤ _ := by linarith only [h]
  have h10 : (v3L n) ^ 4 ≤ (v3TwoLayerMCap n p : ℝ) / 2 := by
    have h11 : 2 * (v3L n) ^ 4 ≤ (v3L n) ^ 99 := by
      calc 2 * (v3L n) ^ 4 ≤ v3L n * (v3L n) ^ 4 :=
            mul_le_mul_of_nonneg_right (by linarith only [hL100]) (by positivity)
        _ = (v3L n) ^ 5 := by ring
        _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)
    linarith only [h11, S.m_lo]
  linarith only [hJ, h3, h10]

/-- `P_p(log ℜ_k ≥ J₀ + t h)`. -/
noncomputable def v3TailAt (n k : ℕ) (p t : ℝ) : ℝ :=
  gnpProb n p (fun G => v3J0 n p + t * v3Gap n p ≤ v3LogR n k p G)

/-- `P_p(log ℜ_k ≥ J₀ + h) ≤ 𝔮₁` and `𝔮₂ ≤ P_p(log ℜ_k ≥ J₀) + 1 / L`. -/
theorem v3_q_bounds {n k : ℕ} {p : ℝ} (B : V3Base n p) :
    v3TailAt n k p 1 ≤ gnpExp n p (fun G => v3U n k p G ^ 1) ∧
    gnpExp n p (fun G => v3U n k p G ^ 2) ≤ v3TailAt n k p 0 + 1 / v3L n := by
  have S := B.sizes
  have hp0 := B.hp0.le
  have hp1 : p ≤ 1 := by linarith only [B.hp1]
  obtain ⟨-, -, -, -, hg5, -⟩ := v3_gap_facts B
  constructor
  · unfold v3TailAt
    rw [gnpProb_eq_exp_indicator]
    refine gnpExp_mono hp0 hp1 fun G => ?_
    rw [pow_one]
    split_ifs with h
    · have hR := v3Rk_pos n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G
      have h1 : v3Floor n p ≤ v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G := by
        unfold v3Floor
        rw [← Real.le_log_iff_exp_le hR]
        rw [one_mul] at h; exact h
      have h2 : v3RP n k p G = v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G :=
        max_eq_left h1
      unfold v3U
      rw [h2, div_self hR.ne']
    · exact v3U_nonneg _ _ _ _
  · unfold v3TailAt
    rw [gnpProb_eq_exp_indicator]
    have h1 := gnpExp_mono (n := n) hp0 hp1 (f := fun G => v3U n k p G ^ 2)
      (g := fun G => (if v3J0 n p + 0 * v3Gap n p ≤ v3LogR n k p G then (1 : ℝ) else 0)
        + 1 / v3L n) (fun G => by
        have hU0 := v3U_nonneg n k p G
        have hU1 := v3U_le_one n k p G
        have hL := one_div_pos.mpr S.L_pos
        split_ifs with h
        · have := pow_le_one₀ (n := 2) hU0 hU1
          linarith only [this, hL]
        · rw [zero_mul, add_zero, not_le] at h
          have hR := v3Rk_pos n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G
          have h2 : v3U n k p G ≤ Real.exp (-v3Gap n p) := by
            unfold v3U
            rw [div_le_iff₀ (v3RP_pos _ _ _ _)]
            have h3 := ((Real.log_lt_iff_lt_exp hR).mp h).le
            calc _ ≤ Real.exp (v3J0 n p) := h3
              _ = Real.exp (-v3Gap n p) * v3Floor n p := by
                  unfold v3Floor; rw [← Real.exp_add]; congr 1; ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (v3Floor_le_RP _ _ _ _) (Real.exp_pos _).le
          have h4 : Real.exp (-v3Gap n p) ≤ 1 / v3L n :=
            v3_exp_neg_le B (by linarith only [hg5, S.L_pos])
          have h5 : v3U n k p G ^ 2 ≤ v3U n k p G := by
            rw [sq]; exact mul_le_of_le_one_left hU0 hU1
          linarith only [h2, h4, h5])
    rw [gnpExp_add, gnpExp_const] at h1
    exact h1

/-- **Core limit:** the limit of the tail of `log ℜ_k` at `J₀` is the limit of `P(χ ≤ k)` at
every frozen density. -/
theorem v3_core_limit {N K : ℕ → ℕ} {P P' : ℕ → ℝ} (Q : V3Seq N P) (hK : V3Near N K P)
    (hf : ∀ᶠ j in atTop, V3Frozen (N j) (P j) (P' j)) {c : ℝ}
    (hm2 : Tendsto (fun j => v3TailAt (N j) (K j) (P j) (-2)) atTop (𝓝 c))
    (h0 : Tendsto (fun j => v3TailAt (N j) (K j) (P j) 0) atTop (𝓝 c))
    (h1 : Tendsto (fun j => v3TailAt (N j) (K j) (P j) 1) atTop (𝓝 c)) :
    Tendsto (fun j => gnpProb (N j) (P' j) (fun G => G.chromaticNumber ≤ (K j : ℕ∞)))
      atTop (𝓝 c) := by
  have hε : Tendsto (fun j => 10 / Real.log (v3L (N j))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Q.logL_top
  have hLinv : Tendsto (fun j => 1 / v3L (N j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Q.L_top
  have hc0 : 0 ≤ c := by
    refine ge_of_tendsto h0 ?_
    filter_upwards [Q.base] with j B
    exact gnpProb_nonneg B.hp0.le (by linarith only [B.hp1]) _
  -- upper bound
  have hup : ∀ᶠ j in atTop, gnpProb (N j) (P' j) (fun G => G.chromaticNumber ≤ (K j : ℕ∞))
      ≤ v3TailAt (N j) (K j) (P j) (-2) + 10 / Real.log (v3L (N j)) := by
    filter_upwards [Q.base, hK, hf] with j B hk hfj
    obtain ⟨R, -, hS⟩ := v3_near_facts B hk
    refine (v3_twoLayer_upper R hfj hS).trans (le_of_eq ?_)
    unfold v3TailAt
    congr 2
    funext G
    rw [show v3J0 (N j) (P j) + -2 * v3Gap (N j) (P j)
      = v3J0 (N j) (P j) - 2 * v3Gap (N j) (P j) by ring]
  have hupT : Tendsto (fun j => v3TailAt (N j) (K j) (P j) (-2) + 10 / Real.log (v3L (N j)))
      atTop (𝓝 c) := by simpa using hm2.add hε
  rcases hc0.eq_or_lt with hc | hc
  · -- `c = 0`
    rw [← hc] at hupT ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupT ?_ hup
    filter_upwards [Q.base, hK, hf] with j B hk hfj
    obtain ⟨R, -, -⟩ := v3_near_facts B hk
    have T := v3_tilt_facts R hfj
    exact gnpProb_nonneg T.p'_pos.le (by linarith only [T.p'_le]) _
  · -- `c > 0`: Paley–Zygmund
    set a := fun j => v3TailAt (N j) (K j) (P j) 1 - 10 / Real.log (v3L (N j)) with ha
    set b := fun j => v3TailAt (N j) (K j) (P j) 0 + 1 / v3L (N j) + 10 / Real.log (v3L (N j))
      with hb
    have haT : Tendsto a atTop (𝓝 c) := by simpa [ha] using h1.sub hε
    have hbT : Tendsto b atTop (𝓝 c) := by simpa [hb] using (h0.add hLinv).add hε
    have hrat : Tendsto (fun j => a j ^ 2 / b j) atTop (𝓝 c) := by
      have h2 := (haT.pow 2).div hbT hc.ne'
      have h3 : c ^ 2 / c = c := by field_simp
      rwa [h3] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hrat hupT ?_ hup
    filter_upwards [Q.base, hK, hf, haT.eventually (Ioi_mem_nhds hc),
      hbT.eventually (Ioi_mem_nhds hc)]
      with j B hk hfj haj hbj
    obtain ⟨R, -, -⟩ := v3_near_facts B hk
    have T := v3_tilt_facts R hfj
    obtain ⟨hq1, hq2⟩ := v3_q_bounds (k := K j) B
    have haj' : v3TailAt (N j) (K j) (P j) 1 - 10 / Real.log (v3L (N j)) > 0 := haj
    have hlow := v3_twoLayer_lower R hfj (by linarith only [haj', hq1])
    set X := gnpProb (N j) (P' j) (fun G => G.chromaticNumber ≤ (K j : ℕ∞))
    have hX : 0 ≤ X := gnpProb_nonneg T.p'_pos.le (by linarith only [T.p'_le]) _
    rw [div_le_iff₀ hbj]
    calc a j ^ 2 ≤ (gnpExp (N j) (P j) (fun G => v3U (N j) (K j) (P j) G ^ 1)
          - 10 / Real.log (v3L (N j))) ^ 2 :=
          pow_le_pow_left₀ haj.le (by change _ - _ ≤ _; linarith only [hq1]) 2
      _ ≤ (gnpExp (N j) (P j) (fun G => v3U (N j) (K j) (P j) G ^ 2)
          + 10 / Real.log (v3L (N j))) * X := hlow
      _ ≤ b j * X := by
          refine mul_le_mul_of_nonneg_right ?_ hX
          change _ ≤ _ + _ + _
          linarith only [hq2]
      _ = X * b j := mul_comm _ _

/-- **Transfer to `G(n, m)` at identical integers.** -/
theorem v3_gnm_limit {N K : ℕ → ℕ} {P : ℕ → ℝ} (Q : V3Seq N P) (hK : V3Near N K P) {c : ℝ}
    (hlo : Tendsto (fun j => gnpProb (N j) (v3PLo (N j) (P j))
      (fun G => G.chromaticNumber ≤ (K j : ℕ∞))) atTop (𝓝 c))
    (hhi : Tendsto (fun j => gnpProb (N j) (v3PHi (N j) (P j))
      (fun G => G.chromaticNumber ≤ (K j : ℕ∞))) atTop (𝓝 c)) :
    Tendsto (fun j => gnmProb (N j) (v3EdgeCount (N j) (P j))
      (fun G => G.chromaticNumber ≤ (K j : ℕ∞))) atTop (𝓝 c) := by
  have hε : Tendsto (fun j => 3 / Real.log (v3L (N j))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Q.logL_top
  have h1 := hlo.add hε
  have h2 := hhi.sub hε
  rw [add_zero] at h1
  rw [sub_zero] at h2
  have hs : ∀ᶠ j in atTop,
      gnmProb (N j) (v3EdgeCount (N j) (P j)) (fun G => G.chromaticNumber ≤ (K j : ℕ∞))
        ≤ gnpProb (N j) (v3PLo (N j) (P j)) (fun G => G.chromaticNumber ≤ (K j : ℕ∞))
          + 3 / Real.log (v3L (N j)) ∧
      gnpProb (N j) (v3PHi (N j) (P j)) (fun G => G.chromaticNumber ≤ (K j : ℕ∞))
          - 3 / Real.log (v3L (N j))
        ≤ gnmProb (N j) (v3EdgeCount (N j) (P j)) (fun G => G.chromaticNumber ≤ (K j : ℕ∞)) := by
    filter_upwards [Q.base, hK] with j B hk
    exact v3_gnm_sandwich (v3_near_facts B hk).1 (fun G => G.chromaticNumber ≤ (K j : ℕ∞))
      (fun G₁ G₂ h12 h => (SimpleGraph.chromaticNumber_mono G₂ h12).trans h)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 (hs.mono fun j h => h.2)
    (hs.mono fun j h => h.1)

/-! ### Part 3: Gaussian and degenerate limits of the tail of `log ℜ_k` -/

/-- Convergence at a moving threshold for monotone functions with a continuous limit. -/
theorem v3_moving_threshold {F : ℕ → ℝ → ℝ} {g y : ℕ → ℝ} {y₀ : ℝ}
    (hF : ∀ u, Tendsto (fun j => F j u) atTop (𝓝 (stdNormalCDF u)))
    (hy : Tendsto y atTop (𝓝 y₀))
    (hlo : ∀ᶠ j in atTop, ∀ u, u < y j → F j u ≤ g j)
    (hhi : ∀ᶠ j in atTop, ∀ u, y j ≤ u → g j ≤ F j u) :
    Tendsto g atTop (𝓝 (stdNormalCDF y₀)) := by
  rw [Metric.tendsto_atTop']
  intro e he
  have h1 := (hF (y₀ - e / 4)).eventually (Metric.ball_mem_nhds _ (by linarith only [he] : 0 < e / 4))
  have h2 := (hF (y₀ + e / 4)).eventually (Metric.ball_mem_nhds _ (by linarith only [he] : 0 < e / 4))
  have h3 := hy.eventually (Metric.ball_mem_nhds _ (by linarith only [he] : 0 < e / 4))
  obtain ⟨j₀, hj⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and (hlo.and hhi))))
  refine ⟨j₀, fun j hjj => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hj j hjj.le
  rw [Real.dist_eq] at a1 a2 a3
  have b1 := abs_lt.mp a1
  have b2 := abs_lt.mp a2
  have b3 := abs_lt.mp a3
  have c1 := a4 (y₀ - e / 4) (by linarith only [b3.1])
  have c2 := a5 (y₀ + e / 4) (by linarith only [b3.2])
  have d1 := abs_le.mp (stdNormalCDF_sub_le_abs (y₀ - e / 4) y₀)
  have d2 := abs_le.mp (stdNormalCDF_sub_le_abs (y₀ + e / 4) y₀)
  have e1 : |y₀ - e / 4 - y₀| = e / 4 := by
    rw [show y₀ - e / 4 - y₀ = -(e / 4) by ring, abs_neg, abs_of_pos (by linarith only [he])]
  have e2 : |y₀ + e / 4 - y₀| = e / 4 := by
    rw [show y₀ + e / 4 - y₀ = e / 4 by ring, abs_of_pos (by linarith only [he])]
  rw [e1] at d1
  rw [e2] at d2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [b1.1, b2.2, c1, c2, d1.1, d2.2, he]

/-- `D > 0` and `A_n = σ D`. -/
theorem v3_sigma_facts {n : ℕ} {p : ℝ} (B : V3Base n p) :
    0 < v3D n p ∧ v3TwoLayerA n p = v3TwoLayerSigma n p * v3D n p ∧
    v3L n ^ 2 ≤ v3D n p ∧ 9 * (v3H p * v3L n) ≤ 5 / v3L n * v3D n p := by
  have S := B.sizes
  have hL_pos := S.L_pos
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hH_pos : 0 < v3H p := by linarith only [hH1]
  have hD : 0 < v3D n p := lt_of_lt_of_le (by positivity) S.D_lo
  refine ⟨hD, ?_, ?_, ?_⟩
  · unfold v3TwoLayerSigma; field_simp
  · refine le_trans ?_ S.D_lo
    nlinarith only [mul_le_mul_of_nonneg_right hH1 (sq_nonneg (v3L n)), sq_nonneg (v3L n)]
  · have h1 := mul_le_mul_of_nonneg_left S.D_lo (by positivity : 0 ≤ 5 / v3L n)
    refine le_trans ?_ h1
    have h2 : 5 / v3L n * (194 / 100 * (v3H p * v3L n ^ 2)) = 97 / 10 * (v3H p * v3L n) := by
      field_simp; norm_num
    rw [h2]
    have : 0 < v3H p * v3L n := by positivity
    linarith only [this]

/-- **Gaussian limit of the tail** when `σ` is bounded away from `0`. -/
theorem v3_tail_gaussian {N K : ℕ → ℕ} {P : ℕ → ℝ} (Q : V3Seq N P) (hK : V3Near N K P)
    {s₀ x : ℝ} (hs₀ : 0 < s₀) (hσ : ∀ᶠ j in atTop, s₀ ≤ v3TwoLayerSigma (N j) (P j))
    (hx : Tendsto (fun j => ((K j : ℝ) - v3TLCenter (N j) (P j)) / v3TwoLayerSigma (N j) (P j))
      atTop (𝓝 x)) (t : ℝ) :
    Tendsto (fun j => v3TailAt (N j) (K j) (P j) t) atTop (𝓝 (stdNormalCDF x)) := by
  -- pass to a tail of the sequence on which all hypotheses hold
  have hreg : ∀ᶠ j in atTop, V3Base (N j) (P j) ∧ V3Reg (N j) (K j) (P j) := by
    filter_upwards [Q.base, hK] with j B hk
    exact ⟨B, (v3_near_facts B hk).1⟩
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hreg
  have hshift := tendsto_add_atTop_nat j₀
  have hAL : Tendsto (fun j => v3TwoLayerA (N j) (P j) / v3L (N j)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Q.L_top.const_mul_atTop hs₀)
    filter_upwards [Q.base, hσ] with j B hs
    obtain ⟨hD, hA, hDL, -⟩ := v3_sigma_facts B
    have hL := B.sizes.L_pos
    rw [le_div_iff₀ hL, hA]
    calc s₀ * v3L (N j) * v3L (N j) = s₀ * v3L (N j) ^ 2 := by ring
      _ ≤ _ := mul_le_mul hs hDL (sq_nonneg _) (hs₀.le.trans hs)
  have hclt : ∀ u : ℝ, Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      v3LogR (N j) (K j) (P j) G - v3MeanLogR (N j) (K j) (P j) ≤ u * v3TwoLayerA (N j) (P j)))
      atTop (𝓝 (stdNormalCDF u)) := by
    intro u
    have h := v3_twoLayer_logR_clt (fun j => N (j + j₀)) (fun j => K (j + j₀))
      (fun j => P (j + j₀)) (fun j => (hj₀ (j + j₀) (Nat.le_add_left _ _)).2)
      (Q.hN.comp hshift) (Q.hH.comp hshift) (hAL.comp hshift) u
    exact (tendsto_add_atTop_iff_nat (f := fun j => gnpProb (N j) (P j) (fun G =>
      v3LogR (N j) (K j) (P j) G - v3MeanLogR (N j) (K j) (P j)
        ≤ u * v3TwoLayerA (N j) (P j))) j₀).mp h
  -- the moving threshold
  set y : ℕ → ℝ := fun j => (v3J0 (N j) (P j) + t * v3Gap (N j) (P j)
    - v3MeanLogR (N j) (K j) (P j)) / v3TwoLayerA (N j) (P j) with hy
  have hyT : Tendsto y atTop (𝓝 (-x)) := by
    have herr : Tendsto (fun j => 5 / v3L (N j)
        * |((K j : ℝ) - v3TLCenter (N j) (P j)) / v3TwoLayerSigma (N j) (P j)|
        + |t| / s₀ * (1 / Real.sqrt (v3H (P j)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j => 5 / v3L (N j)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Q.L_top
      have h2 : Tendsto (fun j => 1 / Real.sqrt (v3H (P j))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Q.H_top)
      have h3 := (h1.mul hx.abs).add (h2.const_mul (|t| / s₀))
      simpa using h3
    have hdiff : Tendsto (fun j => y j
        + ((K j : ℝ) - v3TLCenter (N j) (P j)) / v3TwoLayerSigma (N j) (P j)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ herr
      filter_upwards [Q.base, hK, hσ] with j B hk hs
      obtain ⟨-, hmean, -⟩ := v3_near_facts B hk
      obtain ⟨hD, hA, -, h9⟩ := v3_sigma_facts B
      have hσ_pos : 0 < v3TwoLayerSigma (N j) (P j) := lt_of_lt_of_le hs₀ hs
      have hH_pos : 0 < v3H (P j) := lt_of_lt_of_le (by norm_num) B.sizes.H_big
      have hsq : 0 < Real.sqrt (v3H (P j)) := Real.sqrt_pos.mpr hH_pos
      rw [hy]
      dsimp only
      rw [hA, Real.norm_eq_abs]
      set d := (K j : ℝ) - v3TLCenter (N j) (P j)
      set σ := v3TwoLayerSigma (N j) (P j)
      set D := v3D (N j) (P j) with hDdef
      have hgap : v3Gap (N j) (P j) = D / Real.sqrt (v3H (P j)) := rfl
      have heq : (v3J0 (N j) (P j) + t * v3Gap (N j) (P j) - v3MeanLogR (N j) (K j) (P j))
          / (σ * D) + d / σ
          = -(v3MeanLogR (N j) (K j) (P j) - v3J0 (N j) (P j) - d * D) / (σ * D)
            + t / (σ * Real.sqrt (v3H (P j))) := by
        rw [hgap]; field_simp; ring
      rw [heq]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_neg, abs_of_pos (mul_pos hσ_pos hD), div_le_iff₀ (mul_pos hσ_pos hD)]
        calc _ ≤ 9 * (v3H (P j) * v3L (N j)) * |d| := hmean
          _ ≤ 5 / v3L (N j) * D * |d| := mul_le_mul_of_nonneg_right h9 (abs_nonneg _)
          _ = 5 / v3L (N j) * |d / σ| * (σ * D) := by
              rw [abs_div, abs_of_pos hσ_pos]; field_simp
      · rw [abs_div, abs_of_pos (mul_pos hσ_pos hsq)]
        have h5 : |t| / (σ * Real.sqrt (v3H (P j))) = |t| / σ * (1 / Real.sqrt (v3H (P j))) := by
          field_simp
        rw [h5]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (abs_nonneg t) hs₀ hs) (one_div_pos.mpr hsq).le
    have h4 := hdiff.sub hx
    simpa using h4
  -- lower tails
  set g : ℕ → ℝ := fun j => gnpProb (N j) (P j) (fun G => v3LogR (N j) (K j) (P j) G
    < v3J0 (N j) (P j) + t * v3Gap (N j) (P j)) with hg
  have hAev : ∀ᶠ j in atTop, V3Base (N j) (P j) ∧ 0 < v3TwoLayerA (N j) (P j) := by
    filter_upwards [Q.base, hσ] with j B hs
    obtain ⟨hD, hA, -, -⟩ := v3_sigma_facts B
    exact ⟨B, by rw [hA]; exact mul_pos (lt_of_lt_of_le hs₀ hs) hD⟩
  have hgT : Tendsto g atTop (𝓝 (stdNormalCDF (-x))) := by
    refine v3_moving_threshold hclt hyT ?_ ?_
    · filter_upwards [hAev] with j ⟨B, hA⟩ u hu
      refine gnpProb_mono B.hp0.le (by linarith only [B.hp1]) fun G hG => ?_
      have h1 := (lt_div_iff₀ hA).mp hu
      linarith only [h1, hG]
    · filter_upwards [hAev] with j ⟨B, hA⟩ u hu
      refine gnpProb_mono B.hp0.le (by linarith only [B.hp1]) fun G hG => ?_
      have h1 := (div_le_iff₀ hA).mp hu
      linarith only [h1, hG]
  have hcompl : (fun j => v3TailAt (N j) (K j) (P j) t) = fun j => 1 - g j := by
    funext j
    rw [hg]
    dsimp only
    rw [← gnpProb_compl]
    unfold v3TailAt
    congr 1
    funext G
    rw [not_lt]
  rw [hcompl]
  have h6 := hgT.const_sub 1
  have h7 : 1 - stdNormalCDF (-x) = stdNormalCDF x := by linarith only [stdNormalCDF_symm x]
  rwa [h7] at h6

/-- **Gaussian limit at integers:** `P_{p'}(χ ≤ k_j) → Φ(x)` when `(k_j - z_j) / σ_j → x`. -/
theorem v3_gaussian_limit {N K : ℕ → ℕ} {P P' : ℕ → ℝ} (Q : V3Seq N P) (hK : V3Near N K P)
    (hf : ∀ᶠ j in atTop, V3Frozen (N j) (P j) (P' j))
    {s₀ x : ℝ} (hs₀ : 0 < s₀) (hσ : ∀ᶠ j in atTop, s₀ ≤ v3TwoLayerSigma (N j) (P j))
    (hx : Tendsto (fun j => ((K j : ℝ) - v3TLCenter (N j) (P j)) / v3TwoLayerSigma (N j) (P j))
      atTop (𝓝 x)) :
    Tendsto (fun j => gnpProb (N j) (P' j) (fun G => G.chromaticNumber ≤ (K j : ℕ∞)))
      atTop (𝓝 (stdNormalCDF x)) :=
  v3_core_limit Q hK hf (v3_tail_gaussian Q hK hs₀ hσ hx (-2)) (v3_tail_gaussian Q hK hs₀ hσ hx 0)
    (v3_tail_gaussian Q hK hs₀ hσ hx 1)

/-- Chebyshev for `log ℜ_k` at distance `D / 4` from its mean. -/
theorem v3_logR_far_le {n k : ℕ} {p : ℝ} (R : V3Reg n k p) :
    gnpProb n p (fun G => v3D n p / 4 ≤ |v3LogR n k p G - v3MeanLogR n k p|)
      ≤ 1600 * v3TwoLayerSigma n p ^ 2 + 16 / v3L n := by
  have B := R.base
  have S := B.sizes
  obtain ⟨hD, hA, hDL, -⟩ := v3_sigma_facts B
  have hL_pos := S.L_pos
  have hL1 : (1 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hp1 : p ≤ 1 := by linarith only [R.hp1]
  have hD4 : 0 < (v3D n p / 4) ^ 2 := by positivity
  have h1 := gnpExp_markov (n := n) R.hp0.le hp1 hD4
    (fun G => (v3LogR n k p G - v3MeanLogR n k p) ^ 2) (fun G => sq_nonneg _)
  refine (gnpProb_mono R.hp0.le hp1 fun G hG => ?_).trans (h1.trans ?_)
  · have := pow_le_pow_left₀ (by positivity) hG 2
    rwa [sq_abs] at this
  · rw [div_le_iff₀ hD4]
    refine (v3_twoLayer_logR_variance_le R).trans ?_
    rw [hA]
    have h2 : (1 : ℝ) ≤ v3D n p ^ 2 / v3L n := by
      rw [le_div_iff₀ hL_pos, one_mul]
      calc v3L n ≤ v3L n ^ 2 := le_self_pow₀ hL1 (by norm_num)
        _ ≤ v3D n p := hDL
        _ ≤ v3D n p ^ 2 := le_self_pow₀ ((one_le_pow₀ hL1).trans hDL) (by norm_num)
    have h3 : (1600 * v3TwoLayerSigma n p ^ 2 + 16 / v3L n) * (v3D n p / 4) ^ 2
        = 100 * (v3TwoLayerSigma n p * v3D n p) ^ 2 + v3D n p ^ 2 / v3L n := by
      field_simp; ring
    rw [h3]
    linarith only [h2]

/-- **Degenerate limit:** if `σ_j → 0`, then `P_{p'}(χ ≤ k_j) → 1` for `k_j` at least half a
colour above the centre, and `→ 0` for `k_j` at least half a colour below. -/
theorem v3_degenerate_limit {N K : ℕ → ℕ} {P P' : ℕ → ℝ} (Q : V3Seq N P) (hK : V3Near N K P)
    (hf : ∀ᶠ j in atTop, V3Frozen (N j) (P j) (P' j))
    (hσ : Tendsto (fun j => v3TwoLayerSigma (N j) (P j)) atTop (𝓝 0)) :
    ((∀ᶠ j in atTop, 1 / 2 ≤ (K j : ℝ) - v3TLCenter (N j) (P j) ∧
        (K j : ℝ) - v3TLCenter (N j) (P j) ≤ 2) →
      Tendsto (fun j => gnpProb (N j) (P' j) (fun G => G.chromaticNumber ≤ (K j : ℕ∞)))
        atTop (𝓝 1)) ∧
    ((∀ᶠ j in atTop, (K j : ℝ) - v3TLCenter (N j) (P j) ≤ -(1 / 2) ∧
        -2 ≤ (K j : ℝ) - v3TLCenter (N j) (P j)) →
      Tendsto (fun j => gnpProb (N j) (P' j) (fun G => G.chromaticNumber ≤ (K j : ℕ∞)))
        atTop (𝓝 0)) := by
  have hbd : Tendsto (fun j => 1600 * v3TwoLayerSigma (N j) (P j) ^ 2 + 16 / v3L (N j))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => 16 / v3L (N j)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Q.L_top
    simpa using ((hσ.pow 2).const_mul 1600).add h1
  have hgapD : ∀ {n : ℕ} {p : ℝ}, V3Base n p → 0 ≤ v3Gap n p ∧ v3Gap n p ≤ v3D n p / 100 ∧
      9 * (v3H p * v3L n) * 2 ≤ v3D n p / 100 := by
    intro n p B
    have S := B.sizes
    obtain ⟨hD, -, -, h9⟩ := v3_sigma_facts B
    have hL_pos := S.L_pos
    have hH_pos : 0 < v3H p := lt_of_lt_of_le (by norm_num) S.H_big
    have hsq : (100 : ℝ) ≤ Real.sqrt (v3H p) := by
      rw [Real.le_sqrt (by norm_num) hH_pos.le]; exact le_trans (by norm_num) S.H_big
    refine ⟨div_nonneg hD.le (Real.sqrt_nonneg _), ?_, ?_⟩
    · exact div_le_div_of_nonneg_left hD.le (by norm_num) hsq
    · have h1 : 5 / v3L n ≤ 1 / 200 := by
        rw [div_le_div_iff₀ hL_pos (by norm_num)]
        have : (1000 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
        linarith only [this]
      have h2 := mul_le_mul_of_nonneg_right h1 hD.le
      linarith only [h9, h2]
  constructor
  · intro hd
    have key : ∀ t : ℝ, |t| ≤ 2 →
        Tendsto (fun j => v3TailAt (N j) (K j) (P j) t) atTop (𝓝 1) := by
      intro t ht
      have h1 := hbd.const_sub 1
      rw [sub_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
      · filter_upwards [Q.base, hK, hd] with j B hk hdj
        obtain ⟨R, hmean, -⟩ := v3_near_facts B hk
        obtain ⟨hD, -, -, -⟩ := v3_sigma_facts B
        obtain ⟨hg0, hg1, h18⟩ := hgapD B
        have hfar := v3_logR_far_le R
        have hp1 : P j ≤ 1 := by linarith only [B.hp1]
        have hc := gnpProb_compl (n := N j) (P j) (fun G => v3D (N j) (P j) / 4
          ≤ |v3LogR (N j) (K j) (P j) G - v3MeanLogR (N j) (K j) (P j)|)
        refine le_trans (show 1 - (1600 * v3TwoLayerSigma (N j) (P j) ^ 2 + 16 / v3L (N j))
          ≤ gnpProb (N j) (P j) (fun G => ¬ v3D (N j) (P j) / 4
          ≤ |v3LogR (N j) (K j) (P j) G - v3MeanLogR (N j) (K j) (P j)|) by
            rw [hc]; linarith only [hfar]) ?_
        refine gnpProb_mono B.hp0.le hp1 fun G hG => ?_
        have h2 := abs_lt.mp (not_le.mp hG)
        have h3 := (abs_le.mp hmean).1
        rw [abs_of_nonneg (by linarith only [hdj.1])] at h3
        have h4 := mul_le_mul_of_nonneg_right hdj.1 hD.le
        have h5 : 9 * (v3H (P j) * v3L (N j)) * ((K j : ℝ) - v3TLCenter (N j) (P j))
            ≤ 9 * (v3H (P j) * v3L (N j)) * 2 := by
          refine mul_le_mul_of_nonneg_left hdj.2 ?_
          have := B.sizes.L_pos
          have : 0 < v3H (P j) := lt_of_lt_of_le (by norm_num) B.sizes.H_big
          positivity
        have h6 : t * v3Gap (N j) (P j) ≤ 2 * v3Gap (N j) (P j) :=
          mul_le_mul_of_nonneg_right ((le_abs_self t).trans ht) hg0
        linarith only [h2.1, h3, h4, h5, h6, h18, hg1, hD]
      · filter_upwards [Q.base] with j B
        exact gnpProb_le_one B.hp0.le (by linarith only [B.hp1]) _
    exact v3_core_limit Q hK hf (key _ (by norm_num)) (key _ (by norm_num)) (key _ (by norm_num))
  · intro hd
    have key : ∀ t : ℝ, |t| ≤ 2 →
        Tendsto (fun j => v3TailAt (N j) (K j) (P j) t) atTop (𝓝 0) := by
      intro t ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd ?_ ?_
      · filter_upwards [Q.base] with j B
        exact gnpProb_nonneg B.hp0.le (by linarith only [B.hp1]) _
      · filter_upwards [Q.base, hK, hd] with j B hk hdj
        obtain ⟨R, hmean, -⟩ := v3_near_facts B hk
        obtain ⟨hD, -, -, -⟩ := v3_sigma_facts B
        obtain ⟨hg0, hg1, h18⟩ := hgapD B
        refine le_trans ?_ (v3_logR_far_le R)
        refine gnpProb_mono B.hp0.le (by linarith only [B.hp1]) fun G hG => ?_
        refine le_trans ?_ (le_abs_self _)
        have h3 := (abs_le.mp hmean).2
        rw [abs_of_nonpos (by linarith only [hdj.1])] at h3
        have h4 := mul_le_mul_of_nonneg_right hdj.1 hD.le
        have h5 : 9 * (v3H (P j) * v3L (N j)) * -((K j : ℝ) - v3TLCenter (N j) (P j))
            ≤ 9 * (v3H (P j) * v3L (N j)) * 2 := by
          refine mul_le_mul_of_nonneg_left (by linarith only [hdj.2]) ?_
          have := B.sizes.L_pos
          have : 0 < v3H (P j) := lt_of_lt_of_le (by norm_num) B.sizes.H_big
          positivity
        have h6 : -(2 * v3Gap (N j) (P j)) ≤ t * v3Gap (N j) (P j) := by
          have := mul_le_mul_of_nonneg_right ((neg_abs_le t).trans' (neg_le_neg ht)) hg0
          linarith only [this]
        linarith only [hG, h3, h4, h5, h6, h18, hg1, hD]
    exact v3_core_limit Q hK hf (key _ (by norm_num)) (key _ (by norm_num)) (key _ (by norm_num))

/-! ### Part 4: Both models at once -/

/-- A probability law of the chromatic number of `G(n, p)` or of `G(n, ⌊p N⌋)`. -/
inductive V3Model
  | gnp
  | gnm

/-- `P(E)` in the chosen model at reference density `p`. -/
noncomputable def v3Prob (M : V3Model) (n : ℕ) (p : ℝ) (E : SimpleGraph (Fin n) → Prop) : ℝ :=
  match M with
  | V3Model.gnp => gnpProb n p E
  | V3Model.gnm => gnmProb n (v3EdgeCount n p) E

/-- A limit that holds at every frozen density holds in both models. -/
theorem v3_both_models {N K : ℕ → ℕ} {P : ℕ → ℝ} (Q : V3Seq N P) (hK : V3Near N K P) {c : ℝ}
    (h : ∀ P' : ℕ → ℝ, (∀ᶠ j in atTop, V3Frozen (N j) (P j) (P' j)) →
      Tendsto (fun j => gnpProb (N j) (P' j) (fun G => G.chromaticNumber ≤ (K j : ℕ∞)))
        atTop (𝓝 c)) (M : V3Model) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G => G.chromaticNumber ≤ (K j : ℕ∞)))
      atTop (𝓝 c) := by
  cases M with
  | gnp => exact h P (Q.base.mono fun j B => v3Frozen_self B)
  | gnm =>
    have hlo := h _ (Q.base.mono fun j B => v3Frozen_lo B)
    have hhi := h _ (Q.base.mono fun j B => v3Frozen_hi B)
    exact v3_gnm_limit Q hK hlo hhi

end ChiGnpE2E
