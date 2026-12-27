module

public import ChiGnpE2E.Theorem15Part2QuietPlanting
public import ChiGnpE2E.Theorem15ExtendedPart1
import Mathlib.Tactic

@[expose] public section

/-!
# Theorem 1.5 — Extended `k`-Window `[K + 1, c_n K]` (Full Entry Point)

Paper 13 v3 (*Sharp Concentration and Gaussian Fluctuations of the Chromatic Number of Random Graphs*):
extends all of Theorem 1.5 — uniform-`M` LLN, conditional LLN, unit-edge linearization, Log-Normal CLT,
unconditional LLN failure (via `public import ChiGnpE2E.Theorem15ExtendedPart1`), and quiet planting
for ordinary, joint, equitable, and edge-density-matched `G(n, p)` models — from
`[K + 1, K + K / (1000 log n)]` out to **`[K(n, M) + 1, c_n * K(n, M)]`** (and
`[K_eq(n, M) + 1, c_n * K_eq(n, M)]`) for any sequence
`1 ≤ c_n = o(min((p log n)^{-1/2}, log n))` when `n^{-2/3} (log n)^2 ≤ p(n) ≪ (log n)^{-1}`.

### Explicit Referee Verifications (Paper 13 v3 Section 7 / Astra M5)
1. **Original-margin verification on lifted Region II** (`extended_lifted_margin_bounds`,
   `extended_lifted_margin_bounds_small` in `ChiGnpE2E.Theorem15ExtendedRegionII`):
   under `q_p^* = 2 log k / s`, explicitly verifies `q_p^* * t_cap = O(c_n * √(q_p * log n)) = o(1)`
   and `(q_p^*)^2 * k^{-1} * ∑ (a_i - s)^2 = O(c_n^2 * q_p) = o(1)` directly on the original
   `t_cap, L2_cap` margins, with the lifted fixed-`H` Region II-B proof requiring zero `L^2` hypothesis.
2. **Extended linearization / prior-variation error** (`log_Z_all_unit_edge_linearization_extended`
   in `ChiGnpE2E.Theorem15ExtendedPart1` and `thm_1_5_2_gnp_naive_vs_matched_planting_extended` below):
   explicitly establishes the `O(c_n * ω₀ * √p / log k)` bound on the `M ↔ m` tilting error.

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

open scoped Classical BigOperators
open Filter Topology

namespace ChiGnpE2E

theorem thm_1_5_2_quiet_planting_all_and_joint_gnm_extended
    (p ω c : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_log : Tendsto (fun n : ℕ => p n * Real.log (n : ℝ)) atTop (nhds 0))
    (hc_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ c n)
    (hc_p : Tendsto (fun n : ℕ => c n * Real.sqrt (p n * Real.log (n : ℝ))) atTop (nhds 0))
    (hc_log : Tendsto (fun n : ℕ => c n / Real.log (n : ℝ)) atTop (nhds 0))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        ∀ M : ℕ, M ≤ n.choose 2 →
          |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
          (∀ k : ℕ, K_gnm n M (1 / ω n) + 1 ≤ k →
            (k : ℝ) ≤ c n * (K_gnm n M (1 / ω n) : ℝ) →
            let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
            let q_M : ℝ := -Real.log (1 - p_M)
            let t_cap : ℝ := Real.sqrt ((9 / 4 : ℝ) * Real.log (k : ℝ) / q_M)
            let L2_cap : ℝ := 2 * (k : ℝ) / q_M
            tvDist (plantedTameGnmWeight n M k t_cap L2_cap) (gnmUnifWeight n M) ≤ η ∧
            tvDist (plantedAllGnmWeight n M k) (gnmUnifWeight n M) ≤ η ∧
            ∀ hk1 : 1 ≤ k,
              tvDistJoint (jointPlantedAllWeight n M k) (jointNullAllWeight n M k hk1) ≤ η) ∧
          (∀ k' : ℕ, 2 ≤ k' → k' ≤ K_gnm n M (1 / ω n) - 1 →
            1 - η ≤ tvDist (plantedAllGnmWeight n M k') (gnmUnifWeight n M)) := by
  intro η hη
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) (1000 / η ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hp_sm_ev : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 1 / (2 * (10 : ℝ) ^ 6) :=
    hp_log.eventually (Iic_mem_nhds (by positivity))
  have hcp_ev : ∀ᶠ n : ℕ in atTop, c n * Real.sqrt (p n * Real.log (n : ℝ)) ≤ 1 / (2 * (10 : ℝ) ^ 6) :=
    hc_p.eventually (Iic_mem_nhds (by positivity))
  have hclog_ev : ∀ᶠ n : ℕ in atTop, c n / Real.log (n : ℝ) ≤ 1 / 1000 :=
    hc_log.eventually (Iic_mem_nhds (by norm_num))
  have hgap_ev : ∀ᶠ n : ℕ in atTop, 4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(1 / 32 : ℝ)) ≤ η / 4 := by
    have hpow : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(1 / 32 : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 96 : ℝ))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      simp only [Function.comp_def]
      rw [← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring
    have h4 : Tendsto (fun n : ℕ => 4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(1 / 32 : ℝ))) atTop (nhds 0) := by
      simpa using hpow.const_mul 4
    exact h4.eventually (Iic_mem_nhds (by positivity))
  have hω_big : ∀ᶠ n : ℕ in atTop, max 4 (2 / η) ≤ ω n := hω_top.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hlog2_ev, hgap_ev,
    hp_lo, hp_sm_ev, hc_lo, hcp_ev, hclog_ev, hω_big, hω_ub] with
    n hn hlog_all hn001 hlog2r hgap_n hplo hpsml hc1 hcp_sm hclog_sm hω_b hωhi
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_all
  have hlog_η : 1000 / η ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog_all
  have hω4 : 4 ≤ ω n := le_trans (le_max_left _ _) hω_b
  have hω_η : 2 / η ≤ ω n := le_trans (le_max_right _ _) hω_b
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc_hi : c n ≤ Real.log (n : ℝ) / 1000 := by
    have h := (div_le_iff₀ hlogn_pos).mp hclog_sm; linarith only [h]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR, show (n : ℝ) * ((n : ℝ) - 1) / 2 = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 by ring]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
  have hp_hi_base : p n ≤ 1 / (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (10 : ℝ) ^ 6)).mp hpsml,
      show p n * (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ)) = p n * Real.log (n : ℝ) * (2 * (10 : ℝ) ^ 6) by ring]
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
  intro M hM_le hM_win
  have hpM_bounds : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ) ∧
      (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) ∧
      c n * Real.sqrt (((M : ℝ) / (n.choose 2 : ℝ)) * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 ∧
      1 ≤ M ∧ M < n.choose 2 := by
    have hM_ab := abs_le.mp hM_win
    have hpN_ge : 16 * (Real.log (n : ℝ)) ^ 2 ≤ p n * (n.choose 2 : ℝ) := by
      have h1 := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      have h43 : (64 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
        le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
      rw [hrw] at h1; nlinarith only [h1, h43, sq_nonneg (Real.log (n : ℝ))]
    have hwin1 : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ (1 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) := by
      have ha : 4 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith only [hpN_ge]
      have hsq1 : Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
      have hb := mul_le_mul hωhi hsq1 (Real.sqrt_nonneg _) hlogn_pos.le
      have hc := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (p n * (n.choose 2 : ℝ)) by linarith only [ha])
        (Real.sqrt_nonneg (p n * (n.choose 2 : ℝ)))
      rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hc; linarith only [hb, hc]
    have hpM_le_2p : (M : ℝ) / (n.choose 2 : ℝ) ≤ (5 / 4 : ℝ) * p n :=
      (div_le_iff₀ hN_pos).mpr (by linarith only [hM_ab.2, hwin1])
    have hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ) := by
      have h1 : (3 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) ≤ (M : ℝ) := by linarith only [hM_ab.1, hwin1]
      have h2 : (3 / 4 : ℝ) * p n ≤ (M : ℝ) / (n.choose 2 : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith only [h1])
      nlinarith only [h2, hplo, hp_pos]
    have hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by
      have h1 : (5 / 4 : ℝ) * (1 / (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ))) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by
        rw [show (5 / 4 : ℝ) * (1 / (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ))) = (5 / 8 : ℝ) * (1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ))) by ring]
        have : (0 : ℝ) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by positivity
        linarith only [this]
      linarith only [hpM_le_2p, mul_le_mul_of_nonneg_left hp_hi_base (by norm_num : (0 : ℝ) ≤ 5 / 4), h1]
    have hcp_M : c n * Real.sqrt (((M : ℝ) / (n.choose 2 : ℝ)) * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
      have h1 : Real.sqrt (((M : ℝ) / (n.choose 2 : ℝ)) * Real.log (n : ℝ))
          ≤ Real.sqrt 2 * Real.sqrt (p n * Real.log (n : ℝ)) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by nlinarith only [hpM_le_2p, hp_pos, hlogn_pos])
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c n by linarith only [hc1])
      linarith only [h2, hcp_sm, mul_le_mul_of_nonneg_right hsq2 (show 0 ≤ c n * Real.sqrt (p n * Real.log (n : ℝ)) by positivity)]
    have hM1 : 1 ≤ M := by
      have h1 : (3 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) ≤ (M : ℝ) := by linarith only [hM_ab.1, hwin1]
      exact_mod_cast (show (1 : ℝ) ≤ (M : ℝ) by nlinarith only [h1, hpN_ge, hlogn12])
    have hM_lt : M < n.choose 2 := by
      have h1 : (M : ℝ) / (n.choose 2 : ℝ) < 1 := lt_of_le_of_lt hpM_hi (by rw [div_lt_one (by positivity)]; nlinarith only [hlogn12])
      exact_mod_cast (div_lt_one hN_pos).mp h1
    exact ⟨hpM_lo, hpM_hi, hcp_M, hM1, hM_lt⟩
  obtain ⟨hpM_lo, hpM_hi, hcp_M, hM1, hM_lt⟩ := hpM_bounds
  have hsqrt_log : (1 / 2 : ℝ) * Real.sqrt (3 / Real.log (n : ℝ)) ≤ η / 4 := by
    have h1 : 1000 ≤ η ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hη)).mp hlog_η]
    have hsq : 3 / Real.log (n : ℝ) ≤ (η / 2) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hlogn_pos (by norm_num)]; nlinarith only [h1, sq_nonneg η]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at hrt; linarith only [hrt]
  have h3log : 3 / Real.log (n : ℝ) ≤ η / 4 := by
    have h1 : 1000 ≤ η ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hη)).mp hlog_η]
    by_cases hη1 : η ≤ 1
    · rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; nlinarith only [h1, hη, hη1, hlogn_pos]
    · push Not at hη1
      have h2 : 3 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
      linarith only [h2, hη1]
  refine ⟨?_, ?_⟩
  · -- Part (1): Quiet planting + joint contiguity for near-threshold `k`!
    intro k hk_lo hk_hi p_M q_M t_cap L2_cap
    have hsm := extended_second_moment_single (k := k) hn hM1 hM_lt hlogn12 hn001 hlog2 hc1 hc_hi
      hpM_lo hpM_hi hcp_M hω4 hωhi hk_lo hk_hi
    dsimp only at hsm
    obtain ⟨_, _, _, hk_n13, _, hEt_pos, hgap_k, hrat⟩ := hsm
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hZT_eq : gnmExp n M (fun G => Z_tame G k t_cap L2_cap)
        = gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ)) / (k.factorial : ℝ) := by
      unfold Z_tame tameColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
    have hZT2_eq : gnmExp n M (fun G => (Z_tame G k t_cap L2_cap) ^ 2)
        = gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ) ^ 2) / (k.factorial : ℝ) ^ 2 := by
      unfold Z_tame tameColoringCount gnmExp; simp_rw [div_pow]; rw [← Finset.sum_div, div_right_comm]
    have hZall_eq : gnmExp n M (fun G => Z_all G k)
        = gnmExp n M (fun G => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k)) G : ℝ)) / (k.factorial : ℝ) := by
      unfold Z_all Y_all gnmExp
      have hpt : ∀ G : SimpleGraph (Fin n),
          (Fintype.card (G.Coloring (Fin k)) : ℝ) = (coloringSubsetCount Finset.univ G : ℝ) := fun G => by
        rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      simp_rw [hpt]; rw [← Finset.sum_div, div_right_comm]
    have hEYt_pos : 0 < gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ)) := by
      rw [hZT_eq] at hEt_pos; exact (div_pos_iff_of_pos_right hfac_pos).mp hEt_pos
    have hrat_Y : gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ) ^ 2)
        / (gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ))) ^ 2 ≤ 1 + 3 / Real.log (n : ℝ) := by
      rw [hZT2_eq, hZT_eq, div_pow, div_div_div_cancel_right₀ (pow_pos hfac_pos 2).ne'] at hrat
      exact hrat
    have htv_tame : tvDist (plantedTameGnmWeight n M k t_cap L2_cap) (gnmUnifWeight n M) ≤ η / 4 := by
      unfold plantedTameGnmWeight
      have h1 := tvDist_plantedGnm_le_half_sqrt hM_le (tameColorings n k t_cap L2_cap) hEYt_pos
      have h2 : Real.sqrt (gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ) ^ 2)
            / (gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ))) ^ 2 - 1)
          ≤ Real.sqrt (3 / Real.log (n : ℝ)) := Real.sqrt_le_sqrt (by linarith only [hrat_Y])
      linarith only [h1, mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2), hsqrt_log]
    have hgap_Y : (gnmExp n M (fun G => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k)) G : ℝ))
          - gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ)))
        / gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ))
        ≤ η / 4 := by
      rw [hZall_eq, hZT_eq, ← sub_div, div_div_div_cancel_right₀ hfac_pos.ne'] at hgap_k
      have hmono : (k : ℝ) ^ (-(1 / 32 : ℝ)) ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(1 / 32 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hk_n13 (by norm_num)
      linarith only [hgap_k, hgap_n, mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 4)]
    have htv_all_tame : tvDist (plantedAllGnmWeight n M k) (plantedTameGnmWeight n M k t_cap L2_cap) ≤ η / 4 := by
      unfold plantedAllGnmWeight plantedTameGnmWeight
      exact le_trans (tvDist_plantedGnm_subset_le hM_le (Finset.subset_univ _) hEYt_pos) hgap_Y
    have htv_all : tvDist (plantedAllGnmWeight n M k) (gnmUnifWeight n M) ≤ η / 2 := by
      have htri := tvDist_triangle (plantedAllGnmWeight n M k) (plantedTameGnmWeight n M k t_cap L2_cap) (gnmUnifWeight n M)
      linarith only [htri, htv_all_tame, htv_tame]
    refine ⟨by linarith only [htv_tame, hη], by linarith only [htv_all, hη], fun hk1 => ?_⟩
    -- Joint contiguity: bound `P(Y_all = 0) ≤ P(Y_tame = 0) ≤ E[Y_tame²]/E[Y_tame]² - 1 ≤ 3 / log n ≤ η / 4`!
    have hEall_pos : 0 < gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
      have h1 : gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ))
          ≤ gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
        unfold gnmExp
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => ?_) (Nat.cast_nonneg _)
        rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
      exact lt_of_lt_of_le hEYt_pos h1
    have hj := tvDistJoint_all_le hM_le hk1 hEall_pos
    have hprob0 : gnmProb n M (fun G => Fintype.card (G.Coloring (Fin k)) = 0) ≤ 3 / Real.log (n : ℝ) := by
      have hsub : gnmProb n M (fun G => Fintype.card (G.Coloring (Fin k)) = 0)
          ≤ gnmProb n M (fun G => (1 : ℝ) ≤ |(coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ)
              / gnmExp n M (fun H => (coloringSubsetCount (tameColorings n k t_cap L2_cap) H : ℝ)) - 1|) := by
        refine gnmProb_mono (n := n) (m := M) fun G h0 => ?_
        have hY0 : coloringSubsetCount (tameColorings n k t_cap L2_cap) G = 0 := by
          have hle : (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ) ≤ (Fintype.card (G.Coloring (Fin k)) : ℝ) := by
            rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
          rw [h0, Nat.cast_zero] at hle; exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
        rw [hY0, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_one]
      have hch := gnmProb_chebyshev_ratio_lln hM_le
        (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ)) hEYt_pos one_pos
      rw [one_pow, div_one, one_mul] at hch
      linarith only [hsub, hch, hrat_Y]
    linarith only [hj, htv_all, hprob0, h3log, hη]
  · -- Part (2): Sharp IT converse for EVERY `2 ≤ k' ≤ K(n, M) - 1`!
    intro k' hk'2 hk'_le
    have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
    have hK_spec := K_gnm_spec (n := n) (m := M) (η := 1 / ω n) (by omega) hM_le hη1
    have hK_lt : Z_all_gnm n M k' < 1 / ω n := hK_spec.2.2.2 k' (by omega) (by omega)
    have hkn' : k' ≤ n := by have := hK_spec.2.1; omega
    have hM_half : 2 * M ≤ n.choose 2 := by
      have h1 : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 2 :=
        le_trans hpM_hi (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hlogn12])
      have h2 : (2 * M : ℝ) ≤ (n.choose 2 : ℝ) := by
        have := (div_le_iff₀ hN_pos).mp h1; linarith only [this]
      exact_mod_cast h2
    have hF_half : 2 * equitableMonoPairs n k' ≤ n.choose 2 :=
      equitableMonoPairs_le_half_choose_two (by omega) hk'2
    have hZpos := (Z_eq_and_all_gnm_pos (n := n) (m := M) (k := k') (by omega) (by omega)).2
    have hEpos' : 0 < gnmExp n M (fun G => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k')) G : ℝ)) := by
      have hfac_pos : (0 : ℝ) < (k'.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k')
      have hEq : gnmExp n M (fun G => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k')) G : ℝ)) / (k'.factorial : ℝ)
          = Z_all_gnm n M k' := by
        rw [← gnmExp_Z_all_eq]
        unfold Z_all Y_all gnmExp
        have hpt : ∀ G : SimpleGraph (Fin n),
            (Fintype.card (G.Coloring (Fin k')) : ℝ) = (coloringSubsetCount Finset.univ G : ℝ) := fun G => by
          rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
        simp_rw [hpt]; rw [← Finset.sum_div, div_right_comm]
      rw [← hEq] at hZpos
      exact (div_pos_iff_of_pos_right hfac_pos).mp hZpos
    have hsumP := sum_plantedGnmWeight hM_le (Finset.univ : Finset (Fin n → Fin k')) hEpos'
    have hsumN := sum_gnmUnifWeight hM_le
    set E : SimpleGraph (Fin n) → Prop := fun G => G.Colorable k'
    have hP_E : ∑ G ∈ Finset.univ.filter E, plantedAllGnmWeight n M k' G = 1 := by
      rw [← hsumP]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun G _ hnot => ?_
      rw [Finset.mem_filter] at hnot
      have hnotC : ¬ G.Colorable k' := fun h => hnot ⟨Finset.mem_univ _, h⟩
      have hY0 : coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k')) G = 0 := by
        have hc0 : Fintype.card (G.Coloring (Fin k')) = 0 := by
          by_contra hne; exact hnotC ⟨(Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)).some⟩
        have h1 : (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k')) G : ℝ) = (Fintype.card (G.Coloring (Fin k')) : ℝ) := by
          rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
        rw [hc0, Nat.cast_zero] at h1; exact_mod_cast h1
      unfold plantedAllGnmWeight
      rw [plantedGnmWeight_eq_radon_nikodym hM_le Finset.univ hEpos' G, hY0]; simp
    have hN_E : ∑ G ∈ Finset.univ.filter E, gnmUnifWeight n M G = gnmProb n M E := by
      unfold gnmUnifWeight gnmProb
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter E).filter (fun G : SimpleGraph (Fin n) => G.edgeFinset.card = M)
          = (graphsWithEdges n M).filter E := by ext G; simp [graphsWithEdges, and_comm]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hN_le : gnmProb n M E ≤ Z_all_gnm n M k' := by
      have h1 := gnmProb_chromaticNumber_le_exp_unordered (n := n) (m := M) (k := k') hkn'
      have h2 : gnmProb n M E = gnmProb n M (fun G => G.chromaticNumber ≤ (k' : ℕ∞)) := by
        unfold gnmProb; congr 1
        refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
        ext G; simp [E, chromaticNumber_le_iff_colorable_bridge]
      rw [h2]; exact h1
    have h1ω : 1 / ω n ≤ η := by
      rw [div_le_iff₀ (by linarith only [hω4])]
      have := (div_le_iff₀ hη).mp hω_η; linarith only [this, hη]
    have hdiff := tvDist_ge_event_diff (plantedAllGnmWeight n M k') (gnmUnifWeight n M) hsumP hsumN E
    rw [hP_E, hN_E] at hdiff
    have hab := (abs_le.mp hdiff).2
    linarith only [hab, hN_le, hK_lt, h1ω]

/-- **THEOREM 1.5(2)b — UNIFORM-`M` QUIET PLANTING AND SHARP IT CONVERSE FOR `G*_eq`:**
Across `n^{-2/3} (log n)^2 ≤ p(n)` with `p(n) log n → 0`, uniformly over `M ∈ 𝓜`:
1. For every extended-window `k ∈ [K_eq(n, M) + 1, c_n * K_eq(n, M)]`:
   `TV(G*_eq(n, M, k), G(n, M)) → 0` uniformly in `(M, k)`.
2. **Sharp IT converse:** for every `2 ≤ k' ≤ K_eq(n, M) - 1`,
   `TV(G*_eq(n, M, k'), G(n, M)) ≥ 1 - 1 / ω(n)` (pinning the equitable IT threshold to `{K_eq - 1, K_eq + 1}`)! -/
theorem thm_1_5_2_quiet_planting_equitable_gnm_extended
    (p ω c : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_log : Tendsto (fun n : ℕ => p n * Real.log (n : ℝ)) atTop (nhds 0))
    (hc_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ c n)
    (hc_p : Tendsto (fun n : ℕ => c n * Real.sqrt (p n * Real.log (n : ℝ))) atTop (nhds 0))
    (hc_log : Tendsto (fun n : ℕ => c n / Real.log (n : ℝ)) atTop (nhds 0))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        ∀ M : ℕ, M ≤ n.choose 2 →
          |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
          (∀ k : ℕ, K_eq_gnm n M (1 / ω n) + 1 ≤ k →
            (k : ℝ) ≤ c n * (K_eq_gnm n M (1 / ω n) : ℝ) →
            tvDist (plantedEqGnmWeight n M k) (gnmUnifWeight n M) ≤ η) ∧
          (∀ k' : ℕ, 2 ≤ k' → k' ≤ K_eq_gnm n M (1 / ω n) - 1 →
            1 - η ≤ tvDist (plantedEqGnmWeight n M k') (gnmUnifWeight n M)) := by
  intro η hη
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) (1000 / η ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hp_sm_ev : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 1 / (2 * (10 : ℝ) ^ 6) :=
    hp_log.eventually (Iic_mem_nhds (by positivity))
  have hcp_ev : ∀ᶠ n : ℕ in atTop, c n * Real.sqrt (p n * Real.log (n : ℝ)) ≤ 1 / (2 * (10 : ℝ) ^ 6) :=
    hc_p.eventually (Iic_mem_nhds (by positivity))
  have hclog_ev : ∀ᶠ n : ℕ in atTop, c n / Real.log (n : ℝ) ≤ 1 / 1000 :=
    hc_log.eventually (Iic_mem_nhds (by norm_num))
  have hω_big : ∀ᶠ n : ℕ in atTop, max 4 (2 / η) ≤ ω n := hω_top.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hlog2_ev,
    hp_lo, hp_sm_ev, hc_lo, hcp_ev, hclog_ev, hω_big, hω_ub] with
    n hn hlog_all hn001 hlog2r hplo hpsml hc1 hcp_sm hclog_sm hω_b hωhi
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_all
  have hlog_η : 1000 / η ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog_all
  have hω4 : 4 ≤ ω n := le_trans (le_max_left _ _) hω_b
  have hω_η : 2 / η ≤ ω n := le_trans (le_max_right _ _) hω_b
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc_hi : c n ≤ Real.log (n : ℝ) / 1000 := by
    have h := (div_le_iff₀ hlogn_pos).mp hclog_sm; linarith only [h]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR, show (n : ℝ) * ((n : ℝ) - 1) / 2 = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 by ring]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
  have hp_hi_base : p n ≤ 1 / (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (10 : ℝ) ^ 6)).mp hpsml,
      show p n * (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ)) = p n * Real.log (n : ℝ) * (2 * (10 : ℝ) ^ 6) by ring]
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
  intro M hM_le hM_win
  have hpM_bounds : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ) ∧
      (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) ∧
      c n * Real.sqrt (((M : ℝ) / (n.choose 2 : ℝ)) * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 ∧
      1 ≤ M ∧ M < n.choose 2 := by
    have hM_ab := abs_le.mp hM_win
    have hpN_ge : 16 * (Real.log (n : ℝ)) ^ 2 ≤ p n * (n.choose 2 : ℝ) := by
      have h1 := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      have h43 : (64 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
        le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
      rw [hrw] at h1; nlinarith only [h1, h43, sq_nonneg (Real.log (n : ℝ))]
    have hwin1 : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ (1 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) := by
      have ha : 4 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith only [hpN_ge]
      have hsq1 : Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
      have hb := mul_le_mul hωhi hsq1 (Real.sqrt_nonneg _) hlogn_pos.le
      have hc := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (p n * (n.choose 2 : ℝ)) by linarith only [ha])
        (Real.sqrt_nonneg (p n * (n.choose 2 : ℝ)))
      rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hc; linarith only [hb, hc]
    have hpM_le_2p : (M : ℝ) / (n.choose 2 : ℝ) ≤ (5 / 4 : ℝ) * p n :=
      (div_le_iff₀ hN_pos).mpr (by linarith only [hM_ab.2, hwin1])
    have hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ) := by
      have h1 : (3 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) ≤ (M : ℝ) := by linarith only [hM_ab.1, hwin1]
      have h2 : (3 / 4 : ℝ) * p n ≤ (M : ℝ) / (n.choose 2 : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith only [h1])
      nlinarith only [h2, hplo, hp_pos]
    have hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by
      have h1 : (5 / 4 : ℝ) * (1 / (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ))) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by
        rw [show (5 / 4 : ℝ) * (1 / (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ))) = (5 / 8 : ℝ) * (1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ))) by ring]
        have : (0 : ℝ) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by positivity
        linarith only [this]
      linarith only [hpM_le_2p, mul_le_mul_of_nonneg_left hp_hi_base (by norm_num : (0 : ℝ) ≤ 5 / 4), h1]
    have hcp_M : c n * Real.sqrt (((M : ℝ) / (n.choose 2 : ℝ)) * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
      have h1 : Real.sqrt (((M : ℝ) / (n.choose 2 : ℝ)) * Real.log (n : ℝ))
          ≤ Real.sqrt 2 * Real.sqrt (p n * Real.log (n : ℝ)) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by nlinarith only [hpM_le_2p, hp_pos, hlogn_pos])
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c n by linarith only [hc1])
      linarith only [h2, hcp_sm, mul_le_mul_of_nonneg_right hsq2 (show 0 ≤ c n * Real.sqrt (p n * Real.log (n : ℝ)) by positivity)]
    have hM1 : 1 ≤ M := by
      have h1 : (3 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) ≤ (M : ℝ) := by linarith only [hM_ab.1, hwin1]
      exact_mod_cast (show (1 : ℝ) ≤ (M : ℝ) by nlinarith only [h1, hpN_ge, hlogn12])
    have hM_lt : M < n.choose 2 := by
      have h1 : (M : ℝ) / (n.choose 2 : ℝ) < 1 := lt_of_le_of_lt hpM_hi (by rw [div_lt_one (by positivity)]; nlinarith only [hlogn12])
      exact_mod_cast (div_lt_one hN_pos).mp h1
    exact ⟨hpM_lo, hpM_hi, hcp_M, hM1, hM_lt⟩
  obtain ⟨hpM_lo, hpM_hi, hcp_M, hM1, hM_lt⟩ := hpM_bounds
  have hsqrt_log : (1 / 2 : ℝ) * Real.sqrt (3 / Real.log (n : ℝ)) ≤ η := by
    have h1 : 1000 ≤ η ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hη)).mp hlog_η]
    have hsq : 3 / Real.log (n : ℝ) ≤ (2 * η) ^ 2 := by
      rw [div_le_iff₀ hlogn_pos]; nlinarith only [h1, sq_nonneg η]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at hrt; linarith only [hrt]
  refine ⟨?_, ?_⟩
  · -- Part (1): Quiet planting for `G*_eq(n, M, k)` via `near_threshold_eq_second_moment_single`!
    intro k hk_lo hk_hi
    have hsm := extended_eq_second_moment_single (k := k) hn hM1 hM_lt hlogn12 hn001 hlog2 hc1 hc_hi
      hpM_lo hpM_hi hcp_M hω4 hωhi hk_lo hk_hi
    obtain ⟨_, _, hEeq_pos, hrat⟩ := hsm
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hZeq_eq : gnmExp n M (fun G => Z_eq G k)
        = gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ)) / (k.factorial : ℝ) := by
      unfold Z_eq equitableColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
    have hZeq2_eq : gnmExp n M (fun G => (Z_eq G k) ^ 2)
        = gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ) ^ 2) / (k.factorial : ℝ) ^ 2 := by
      unfold Z_eq equitableColoringCount gnmExp; simp_rw [div_pow]; rw [← Finset.sum_div, div_right_comm]
    have hEY_pos : 0 < gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ)) := by
      rw [hZeq_eq] at hEeq_pos; exact (div_pos_iff_of_pos_right hfac_pos).mp hEeq_pos
    have hrat_Y : gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ) ^ 2)
        / (gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ))) ^ 2 ≤ 1 + 3 / Real.log (n : ℝ) := by
      rw [hZeq2_eq, hZeq_eq, div_pow, div_div_div_cancel_right₀ (pow_pos hfac_pos 2).ne'] at hrat
      exact hrat
    unfold plantedEqGnmWeight
    have h1 := tvDist_plantedGnm_le_half_sqrt hM_le (equitableColorings n k) hEY_pos
    have h2 : Real.sqrt (gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ) ^ 2)
          / (gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k) G : ℝ))) ^ 2 - 1)
        ≤ Real.sqrt (3 / Real.log (n : ℝ)) := Real.sqrt_le_sqrt (by linarith only [hrat_Y])
    linarith only [h1, mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2), hsqrt_log]
  · -- Part (2): Sharp equitable IT converse for EVERY `2 ≤ k' ≤ K_eq(n, M) - 1`!
    intro k' hk'2 hk'_le
    have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
    have hK_spec := K_eq_gnm_spec (n := n) (m := M) (η := 1 / ω n) (by omega) hM_le hη1
    have hK_lt : Z_eq_gnm n M k' < 1 / ω n := hK_spec.2.2.2 k' (by omega) (by omega)
    have hkn' : k' ≤ n := by have := hK_spec.2.1; omega
    have hM_half : 2 * M ≤ n.choose 2 := by
      have h1 : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 2 :=
        le_trans hpM_hi (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hlogn12])
      have h2 : (2 * M : ℝ) ≤ (n.choose 2 : ℝ) := by
        have := (div_le_iff₀ hN_pos).mp h1; linarith only [this]
      exact_mod_cast h2
    have hF_half : 2 * equitableMonoPairs n k' ≤ n.choose 2 :=
      equitableMonoPairs_le_half_choose_two (by omega) hk'2
    have hZpos := (Z_eq_and_all_gnm_pos (n := n) (m := M) (k := k') (by omega) (by omega)).1
    have hfac_pos : (0 : ℝ) < (k'.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k')
    have hEpos' : 0 < gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k') G : ℝ)) := by
      have hEq : gnmExp n M (fun G => (coloringSubsetCount (equitableColorings n k') G : ℝ)) / (k'.factorial : ℝ)
          = Z_eq_gnm n M k' := by
        rw [Z_eq_gnm_eq_div_factorial]; rfl
      rw [← hEq] at hZpos
      exact (div_pos_iff_of_pos_right hfac_pos).mp hZpos
    have hsumP := sum_plantedGnmWeight hM_le (equitableColorings n k') hEpos'
    have hsumN := sum_gnmUnifWeight hM_le
    set E : SimpleGraph (Fin n) → Prop := fun G => isEquitablyColorable G k'
    have hP_E : ∑ G ∈ Finset.univ.filter E, plantedEqGnmWeight n M k' G = 1 := by
      rw [← hsumP]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun G _ hnot => ?_
      rw [Finset.mem_filter] at hnot
      have hnotE : ¬ isEquitablyColorable G k' := fun h => hnot ⟨Finset.mem_univ _, h⟩
      have hY0 : coloringSubsetCount (equitableColorings n k') G = 0 := by
        by_contra hne
        exact hnotE ((isEquitablyColorable_iff_pos G).mpr (Nat.pos_of_ne_zero hne))
      unfold plantedEqGnmWeight
      rw [plantedGnmWeight_eq_radon_nikodym hM_le (equitableColorings n k') hEpos' G, hY0]; simp
    have hN_E : ∑ G ∈ Finset.univ.filter E, gnmUnifWeight n M G = gnmProb n M E := by
      unfold gnmUnifWeight gnmProb
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter E).filter (fun G : SimpleGraph (Fin n) => G.edgeFinset.card = M)
          = (graphsWithEdges n M).filter E := by ext G; simp [graphsWithEdges, and_comm]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hN_le : gnmProb n M E ≤ Z_eq_gnm n M k' := by
      rw [gnmProb_eq_exp_indicator, Z_eq_gnm_eq_div_factorial]
      unfold gnmExp
      rw [div_right_comm]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun G _ => ?_
      split_ifs with hG
      · have hpos : 0 < equitableColoringCount G k' := (isEquitablyColorable_iff_pos G).mp hG
        have hge : (k'.factorial : ℝ) ≤ (equitableColoringCount G k' : ℝ) := by
          exact_mod_cast factorial_le_equitableColoringCount_of_pos (by omega) hkn' hpos
        exact (one_le_div hfac_pos).mpr hge
      · positivity
    have h1ω : 1 / ω n ≤ η := by
      rw [div_le_iff₀ (by linarith only [hω4])]
      have := (div_le_iff₀ hη).mp hω_η; linarith only [this, hη]
    have hdiff := tvDist_ge_event_diff (plantedEqGnmWeight n M k') (gnmUnifWeight n M) hsumP hsumN E
    rw [hP_E, hN_E] at hdiff
    have hab := (abs_le.mp hdiff).2
    linarith only [hab, hN_le, hK_lt, h1ω]

set_option maxHeartbeats 1200000 in
theorem thm_1_5_2_gnp_naive_vs_matched_planting_extended
    (p ω c : ℕ → ℝ) (k k_eq : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_log : Tendsto (fun n : ℕ => p n * Real.log (n : ℝ)) atTop (nhds 0))
    (hc_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ c n)
    (hc_p : Tendsto (fun n : ℕ => c n * Real.sqrt (p n * Real.log (n : ℝ))) atTop (nhds 0))
    (hc_log : Tendsto (fun n : ℕ => c n / Real.log (n : ℝ)) atTop (nhds 0))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      (k n : ℝ) ≤ c n * (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ))
    (hkeq_lo : ∀ᶠ n : ℕ in atTop, K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k_eq n)
    (hkeq_hi : ∀ᶠ n : ℕ in atTop,
      (k_eq n : ℝ) ≤ c n * (K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ)) :
    (∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop,
        ∀ π : (Fin n → Fin (k n)) → ℝ,
          (∀ σ, 0 ≤ π σ) → (∑ σ, π σ = 1) →
          1 - η ≤ tvDist (plantedNaiveGnpWeight (p n) π) (gnpWeight n (p n))) ∧
    Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
      let t_m : ℝ := Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_m)
      let L2_m : ℝ := 2 * (k n : ℝ) / q_m
      tvDist (plantedMatchGnpWeight (p n) m (tameColorings n (k n) t_m L2_m)) (gnpWeight n (p n)))
      atTop (nhds 0) ∧
    Tendsto (fun n : ℕ =>
      tvDist (plantedEqMatchGnpWeight n (k_eq n) (p n)) (gnpWeight n (p n)))
      atTop (nhds 0) := by
  let ω₀ : ℕ → ℝ := fun n => min (ω n) (Real.log (Real.log (n : ℝ)))
  have hloglog_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_nat_atTop
  have hω₀_top : Tendsto ω₀ atTop atTop := Filter.tendsto_atTop.mpr fun b => by
    filter_upwards [hω_top.eventually_ge_atTop b, hloglog_top.eventually_ge_atTop b] with n h1 h2
    exact le_min h1 h2
  have hω₀_le_ω : ∀ n, ω₀ n ≤ ω n := fun n => min_le_left _ _
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hp_sm_ev : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 1 / (2 * (10 : ℝ) ^ 6) :=
    hp_log.eventually (Iic_mem_nhds (by positivity))
  have hcp_ev : ∀ᶠ n : ℕ in atTop, c n * Real.sqrt (p n * Real.log (n : ℝ)) ≤ 1 / (2 * (10 : ℝ) ^ 6) :=
    hc_p.eventually (Iic_mem_nhds (by positivity))
  have hclog_ev : ∀ᶠ n : ℕ in atTop, c n / Real.log (n : ℝ) ≤ 1 / 1000 :=
    hc_log.eventually (Iic_mem_nhds (by norm_num))
  have hstruct := log_Z_all_unit_edge_linearization_extended p ω ω₀ c k hp_lo hp_log hc_lo hc_p hc_log hω_top hω_ub hω₀_top hω₀_le_ω hk_lo hk_hi
  -- Helper: `ω₀ n ^ 2 / log n → 0` and `ω₀ n ^ 3 / (n^(2/3) * log n) → 0`:
  have hω₀2_div_log : Tendsto (fun n : ℕ => (ω₀ n) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
    have hhi : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_log_nat_atTop).congr fun n => by simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h2; positivity
    · filter_upwards [hω₀_top.eventually_ge_atTop 0, tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h1 h2
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h1 (min_le_right _ _) 2) (by linarith)
  have hω₀_div_log : Tendsto (fun n : ℕ => ω₀ n / Real.log (n : ℝ)) atTop (nhds 0) := by
    have hhi : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_nat_atTop).congr fun n => by simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hω₀_top.eventually_ge_atTop 0, tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h1 h2; positivity
    · filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h2
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · -- PART (1): Naive binomial planting fails for EVERY probability prior `π`!
    intro η hη
    have hσ_big : ∀ᶠ n : ℕ in atTop, 8 / η ≤ (sigma_edge n (p n) (k n)) ^ 2 := by
      have hlo : Tendsto (fun n : ℕ => ((1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 10)
            ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_log_nat_atTop))
      filter_upwards [hstruct, hlo.eventually_ge_atTop (8 / η)] with n hs h1
      exact le_trans h1 (pow_le_pow_left₀ (by positivity) hs.2.2.2.2.2.2.2.1 2)
    filter_upwards [hstruct, hp_lo, hp_sm_ev, hlog_big, hσ_big] with n hs hplo hpsml hlog12 hσ2
    set N := n.choose 2
    set F_bal := equitableMonoPairs n (k n)
    set σ_e := sigma_edge n (p n) (k n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog12]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hs.1; omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by have := hs.1; omega))
    have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
    have hp_le14 : p n ≤ 1 / 4 := by nlinarith only [hpsml, hlog12]
    have h1p_pos : 0 < 1 - p n := by linarith only [hp_le14]
    have hσe_pos : 0 < σ_e := lt_of_lt_of_le (by positivity) hs.2.2.2.2.2.2.2.1
    have hF_pos : (0 : ℝ) < (F_bal : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : (F_bal : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      have : σ_e = 0 := by dsimp only [σ_e, sigma_edge]; rw [h0, zero_mul]
      linarith only [hσe_pos, this]
    -- Exact identity `p (1 - p) N / ((1/2) p F_bal)² = 4 / σ_e²`:
    set thr : ℝ := (1 / 2 : ℝ) * p n * (F_bal : ℝ)
    have hthr_pos : 0 < thr := by positivity
    have hcheb_bd : p n * (1 - p n) * (N : ℝ) / thr ^ 2 ≤ 4 / σ_e ^ 2 := by
      have hσe_sq : σ_e ^ 2 = (F_bal : ℝ) ^ 2 * (p n / ((1 - p n) * (N : ℝ))) := by
        dsimp only [σ_e, sigma_edge]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have heq : p n * (1 - p n) * (N : ℝ) / thr ^ 2 = 4 / σ_e ^ 2 := by
        rw [hσe_sq]; dsimp only [thr]; field_simp [hp_pos.ne', h1p_pos.ne', hN_pos.ne', hF_pos.ne']; ring
      exact le_of_eq heq
    intro π hπ0 hπ1
    set E : SimpleGraph (Fin n) → Prop := fun G => (G.edgeFinset.card : ℝ) ≤ p n * (N : ℝ) - thr
    -- Check `∑ G, plantedNaiveGnpWeight (p n) π G = 1` and `∑ G, gnpWeight n (p n) G = 1`:
    have hsumP : ∑ G : SimpleGraph (Fin n), plantedNaiveGnpWeight (p n) π G = 1 := by
      unfold plantedNaiveGnpWeight
      rw [Finset.sum_comm]
      have h1 : ∀ σ : Fin n → Fin (k n), ∑ G : SimpleGraph (Fin n), π σ * plantedKernelGnp (p n) σ G = π σ := fun σ => by
        rw [← Finset.mul_sum, sum_plantedKernelGnp, mul_one]
      simp_rw [h1]; exact hπ1
    have hsumN : ∑ G : SimpleGraph (Fin n), gnpWeight n (p n) G = 1 := sum_gnpWeight n (p n)
    -- Null side: `∑_{G : E G} gnpWeight G ≤ 4 / σ_e²`:
    have hN_E_le : ∑ G ∈ Finset.univ.filter E, gnpWeight n (p n) G ≤ 4 / σ_e ^ 2 := by
      have hpart : ∑ G ∈ Finset.univ.filter E, gnpWeight n (p n) G
          ≤ ∑ M ∈ Finset.range (N + 1),
              (if thr ≤ |(M : ℝ) - p n * (N : ℝ)| then
                ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)
              else 0) := by
        have hbi : ∑ G ∈ Finset.univ.filter E, gnpWeight n (p n) G
            = ∑ M ∈ Finset.range (N + 1), ∑ G ∈ (graphsWithEdges n M).filter E, gnpWeight n (p n) G := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_range, graphsWithEdges]
            constructor
            · intro hE; exact ⟨G.edgeFinset.card, Nat.lt_succ_of_le (card_edgeFinset_le_choose_two G), rfl, hE⟩
            · rintro ⟨M, _, _, hE⟩; exact hE
          · intro M₁ _ M₂ _ hne
            change Disjoint ((graphsWithEdges n M₁).filter E) ((graphsWithEdges n M₂).filter E)
            rw [Finset.disjoint_left]; intro G h1 h2
            exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
              (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
        rw [hbi]
        refine Finset.sum_le_sum fun M hM => ?_
        have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
        by_cases hME : (M : ℝ) ≤ p n * (N : ℝ) - thr
        · have hdev : thr ≤ |(M : ℝ) - p n * (N : ℝ)| := by
            rw [abs_of_nonpos (by linarith only [hME, hthr_pos])]; linarith only [hME]
          simp only [hdev, ite_true]
          have hsub : ∑ G ∈ (graphsWithEdges n M).filter E, gnpWeight n (p n) G
              ≤ ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun G _ _ => gnpWeight_nonneg hp_pos.le (by linarith only [hp_le14]) G
          have heq : ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G
              = ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M) := by
            have := gnpProb_edgeCard_eq (n := n) (p := p n) M
            unfold gnpProb at this; dsimp only [N]
            convert this using 1; congr 1; ext G; simp [graphsWithEdges]
          linarith only [hsub, heq]
        · have hempty : (graphsWithEdges n M).filter E = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro G hG hE
            have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
            dsimp only [E] at hE; rw [hc] at hE; exact hME hE
          rw [hempty, Finset.sum_empty]; split_ifs <;> positivity
      exact le_trans hpart (le_trans (bin_chebyshev_ge hp_pos.le (by linarith only [hp_le14]) hthr_pos) hcheb_bd)
    -- Planted side: for every `σ`, `∑_{G : ¬E G} plantedKernelGnp (p n) σ G ≤ 4 / σ_e²`:
    have hP_E_ge : 1 - 4 / σ_e ^ 2 ≤ ∑ G ∈ Finset.univ.filter E, plantedNaiveGnpWeight (p n) π G := by
      have hcompl : ∑ G ∈ Finset.univ.filter (fun G => ¬ E G), plantedNaiveGnpWeight (p n) π G ≤ 4 / σ_e ^ 2 := by
        unfold plantedNaiveGnpWeight
        rw [Finset.sum_comm]
        have hper_sig : ∀ σ : Fin n → Fin (k n),
            ∑ G ∈ Finset.univ.filter (fun G => ¬ E G), plantedKernelGnp (p n) σ G ≤ 4 / σ_e ^ 2 := by
          intro σ
          set N' := N - (monoEdges σ).card
          have hF_ge : F_bal ≤ (monoEdges σ).card := equitableMonoPairs_le_card_monoEdges hs.2.1 σ
          have hF_le : (monoEdges σ).card ≤ N := by
            have := Finset.card_le_card (monoEdges_subset_edgePairs σ); rwa [card_edgePairs] at this
          have hN'_cast : (N' : ℝ) = (N : ℝ) - ((monoEdges σ).card : ℝ) := Nat.cast_sub hF_le
          have hpart : ∑ G ∈ Finset.univ.filter (fun G => ¬ E G), plantedKernelGnp (p n) σ G
              ≤ ∑ M ∈ Finset.range (N' + 1),
                  (if thr ≤ |(M : ℝ) - p n * (N' : ℝ)| then
                    ((N'.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N' - M)
                  else 0) := by
            have hbi : ∑ G ∈ Finset.univ.filter (fun G => ¬ E G), plantedKernelGnp (p n) σ G
                = ∑ M ∈ Finset.range (N + 1), ∑ G ∈ (graphsWithEdges n M).filter (fun G => ¬ E G), plantedKernelGnp (p n) σ G := by
              rw [← Finset.sum_biUnion]
              · refine Finset.sum_congr ?_ fun _ _ => rfl
                ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                  Finset.mem_range, graphsWithEdges]
                constructor
                · intro hE; exact ⟨G.edgeFinset.card, Nat.lt_succ_of_le (card_edgeFinset_le_choose_two G), rfl, hE⟩
                · rintro ⟨M, _, _, hE⟩; exact hE
              · intro M₁ _ M₂ _ hne
                change Disjoint ((graphsWithEdges n M₁).filter (fun G => ¬ E G)) ((graphsWithEdges n M₂).filter (fun G => ¬ E G))
                rw [Finset.disjoint_left]; intro G h1 h2
                exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
                  (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
            rw [hbi]
            have hsub_rng : Finset.range (N' + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
            rw [← Finset.sum_subset hsub_rng]
            · refine Finset.sum_le_sum fun M hM => ?_
              have hM_le : M ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)) (Nat.sub_le _ _)
              by_cases hMgt : p n * (N : ℝ) - thr < (M : ℝ)
              · have hdev : thr ≤ |(M : ℝ) - p n * (N' : ℝ)| := by
                  have hF_R : (F_bal : ℝ) ≤ ((monoEdges σ).card : ℝ) := by exact_mod_cast hF_ge
                  have h1 : thr ≤ (M : ℝ) - p n * (N' : ℝ) := by
                    rw [hN'_cast]; dsimp only [thr] at hMgt ⊢; nlinarith only [hMgt, hF_R, hp_pos]
                  rw [abs_of_nonneg (by linarith only [h1, hthr_pos])]; exact h1
                simp only [hdev, ite_true]
                have hsub : ∑ G ∈ (graphsWithEdges n M).filter (fun G => ¬ E G), plantedKernelGnp (p n) σ G
                    ≤ ∑ G ∈ graphsWithEdges n M, plantedKernelGnp (p n) σ G :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun G _ _ => by unfold plantedKernelGnp; split_ifs <;> positivity
                rw [sum_plantedKernelGnp_edgeCard hM_le (p n) σ] at hsub
                exact hsub
              · have hempty : (graphsWithEdges n M).filter (fun G => ¬ E G) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro G hG hnotE
                  have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
                  apply hnotE; dsimp only [E]; rw [hc]; exact not_lt.mp hMgt
                rw [hempty, Finset.sum_empty]; split_ifs <;> positivity
            · intro M hM hnot
              have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
              have hM_gt : N' < M := by rw [Finset.mem_range] at hnot; omega
              refine Finset.sum_eq_zero fun G hG => ?_
              have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2
              unfold plantedKernelGnp
              split_ifs with hprop
              · exfalso; have := edgeCard_le_choose_two_sub_monoEdges hprop; omega
              · rfl
          have hch := bin_chebyshev_ge (N' := N') hp_pos.le (by linarith only [hp_le14]) hthr_pos
          have hN'_le_N : (N' : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N (monoEdges σ).card
          have hle_bd : p n * (1 - p n) * (N' : ℝ) / thr ^ 2 ≤ p n * (1 - p n) * (N : ℝ) / thr ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN'_le_N (by positivity)) (sq_nonneg thr)
          exact le_trans hpart (le_trans hch (le_trans hle_bd hcheb_bd))
        have hle := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) =>
          mul_le_mul_of_nonneg_left (hper_sig σ) (hπ0 σ)
        rw [← Finset.sum_mul, hπ1, one_mul] at hle
        exact le_trans (le_of_eq (Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm)) hle
      have hsplit : ∑ G ∈ Finset.univ.filter E, plantedNaiveGnpWeight (p n) π G
          + ∑ G ∈ Finset.univ.filter (fun G => ¬ E G), plantedNaiveGnpWeight (p n) π G = 1 := by
        rw [← hsumP, Finset.sum_filter_add_sum_filter_not]
      linarith only [hsplit, hcompl]
    have hdiff := tvDist_ge_event_diff (plantedNaiveGnpWeight (p n) π) (gnpWeight n (p n)) hsumP hsumN E
    have hab := (abs_le.mp hdiff).2
    have h8σ : 8 / σ_e ^ 2 ≤ η := by
      rw [div_le_iff₀ (sq_pos_of_pos hσe_pos)]
      have := (div_le_iff₀ hη).mp hσ2; nlinarith only [this]
    linarith only [hab, hP_E_ge, hN_E_le, h8σ, show 4 / σ_e ^ 2 + 4 / σ_e ^ 2 = 8 / σ_e ^ 2 by ring]
  · -- PART (2): Edge-density-matched tame planting quietness `TV(G*_match, G(n, p)) → 0`!
    rw [Metric.tendsto_atTop]
    intro η hη
    set η₁ : ℝ := min (η / 16) (1 / 16)
    have hη₁_pos : 0 < η₁ := lt_min (by positivity) (by norm_num)
    have hqp_all := thm_1_5_2_quiet_planting_all_and_joint_gnm_extended p ω c hp_lo hp_log hc_lo hc_p hc_log hω_top hω_ub η₁ hη₁_pos
    have hω₀_big : ∀ᶠ n : ℕ in atTop, max 4 (1 / Real.sqrt η₁) ≤ ω₀ n := hω₀_top.eventually_ge_atTop _
    have herr_sm : ∀ᶠ n : ℕ in atTop,
        30000 * ω₀ n / Real.log (n : ℝ) + 30000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) ≤ η₁ := by
      have hsum : Tendsto (fun n : ℕ => 30000 * (ω₀ n / Real.log (n : ℝ)) + 30000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ))) atTop (nhds 0) := by
        simpa using (hω₀_div_log.const_mul 30000).add (hω₀2_div_log.const_mul 30000)
      filter_upwards [hsum.eventually (Iic_mem_nhds hη₁_pos)] with n hn
      linarith only [hn, show 30000 * (ω₀ n / Real.log (n : ℝ)) = 30000 * ω₀ n / Real.log (n : ℝ) by ring,
        show 30000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) = 30000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) by ring]
    have hgap_sm : ∀ᶠ n : ℕ in atTop, 40 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(1 / 32 : ℝ)) ≤ η₁ := by
      have hpow : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(1 / 32 : ℝ))) atTop (nhds 0) := by
        have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 96 : ℝ))) atTop (nhds 0) := tendsto_rpow_neg_atTop (by norm_num)
        refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        simp only [Function.comp_def]; rw [← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring
      have h40 : Tendsto (fun n : ℕ => 40 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(1 / 32 : ℝ))) atTop (nhds 0) := by
        simpa using hpow.const_mul 40
      exact h40.eventually (Iic_mem_nhds hη₁_pos)
    have hclt_sm : ∀ᶠ n : ℕ in atTop, 10000 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) ≤ η₁ := by
      have h1 : Tendsto (fun n : ℕ => 10000 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_log_pow_div_rpow_zero 3 (by norm_num : (0 : ℝ) < 1 / 3)).const_mul 10000
      filter_upwards [h1.eventually (Iic_mem_nhds hη₁_pos)] with n hn
      linarith only [hn, show 10000 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ)) = 10000 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) by ring]
    have hall : ∀ᶠ n : ℕ in atTop,
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
        let t_m : ℝ := Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_m)
        let L2_m : ℝ := 2 * (k n : ℝ) / q_m
        dist (tvDist (plantedMatchGnpWeight (p n) m (tameColorings n (k n) t_m L2_m)) (gnpWeight n (p n))) 0 < η := by
      filter_upwards [hstruct, hp_lo, hp_sm_ev, hc_lo, hcp_ev, hclog_ev, hlog_big, hn001_ev, hlog2_ev,
        hω_top.eventually_ge_atTop 4, hω_ub, hω₀_big, hk_lo, hk_hi, hqp_all, herr_sm, hgap_sm, hclt_sm] with
        n hs hplo hpsml hc1 hcp_sm hclog_sm hlogn12 hn001 hlog2r hω4 hωhi hω₀b hkl hkh hqp herr hgap hclt
      set N := n.choose 2
      set m := Nat.floor (p n * (N : ℝ))
      set q_m : ℝ := -Real.log (1 - (m : ℝ) / (N : ℝ))
      set t_m : ℝ := Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_m)
      set L2_m : ℝ := 2 * (k n : ℝ) / q_m
      set T_m := tameColorings n (k n) t_m L2_m
      set F_bal := equitableMonoPairs n (k n)
      set σ_bin := Real.sqrt (p n * (1 - p n) * (N : ℝ))
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hs.1; omega)
      have hc_pos : 0 < c n := by linarith only [hc1]
      have hc_hi : c n ≤ Real.log (n : ℝ) / 1000 := by
        have h := (div_le_iff₀ hlogn_pos).mp hclog_sm; linarith only [h]
      have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
        dsimp only [N]; rw [choose_two_cast]
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs.1
        nlinarith only [hnR, show (n : ℝ) * ((n : ℝ) - 1) / 2 = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 by ring]
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
      have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
      have hp_hi_base : p n ≤ 1 / (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (10 : ℝ) ^ 6)).mp hpsml,
          show p n * (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ)) = p n * Real.log (n : ℝ) * (2 * (10 : ℝ) ^ 6) by ring]
      have hp_le2 : p n ≤ 2 / Real.log (n : ℝ) :=
        le_trans hp_hi_base (by rw [div_le_div_iff₀ (by positivity) hlogn_pos]; nlinarith only [hlogn12])
      have hp_le14 : p n ≤ 1 / 4 := le_trans hp_le2 (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
      have h1p : (3 / 4 : ℝ) ≤ 1 - p n := by linarith only [hp_le14]
      have hω₀4 : 4 ≤ ω₀ n := le_trans (le_max_left _ _) hω₀b
      have hω₀_η : 1 / Real.sqrt η₁ ≤ ω₀ n := le_trans (le_max_right _ _) hω₀b
      have hω₀_le_log : ω₀ n ≤ Real.log (n : ℝ) := le_trans (hω₀_le_ω n) hωhi
      have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
      have hpN_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by
        have h1 := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
        have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
            = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 := by ring
        rw [hrw, hsp] at h1; exact h1
      have hσ_bin_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ) ≤ σ_bin := by
        dsimp only [σ_bin]; rw [Real.le_sqrt (by positivity) (by positivity)]
        have h1 := mul_le_mul hpN_ge h1p (by norm_num) (by positivity)
        have hsp : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
        have hrw1 : p n * (N : ℝ) * (1 - p n) = p n * (1 - p n) * (N : ℝ) := by ring
        have hrw2 : ((1 / 4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2
            = (1 / 16 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by rw [mul_pow, mul_pow, hsp]; ring
        rw [hrw1] at h1; rw [hrw2]
        nlinarith only [h1, show (0 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 by positivity]
      have hσ_bin_20 : 20 ≤ σ_bin := by
        have h23 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
        nlinarith only [hσ_bin_ge, h23, hlogn12]
      have hσ_bin_pos : 0 < σ_bin := by linarith only [hσ_bin_20]
      have hm1 : 1 ≤ m := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ p n * (N : ℝ) by
        have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
        norm_num; nlinarith only [hpN_ge, h43, hlogn12])
      have hm_le : m ≤ N := Nat.floor_le_of_le (by nlinarith only [hp_le14, hN_pos])
      have hm_lt : m < N := by
        have h1 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
        exact_mod_cast (show (m : ℝ) < (N : ℝ) by linarith only [h1, hN_pos])
      have hpm_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) / (N : ℝ) := by
        have h1 : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
        have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
        rw [le_div_iff₀ hN_pos]; nlinarith only [h1, hpN_ge, h43, hlogn12, hplo, hN_pos]
      have hpm_le_p : (m : ℝ) / (N : ℝ) ≤ p n := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
      have hpm_hi : (m : ℝ) / (N : ℝ) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) :=
        le_trans hpm_le_p (le_trans hp_hi_base (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hlogn12])))
      have hcp_m : c n * Real.sqrt (((m : ℝ) / (N : ℝ)) * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
        have h1 : Real.sqrt (((m : ℝ) / (N : ℝ)) * Real.log (n : ℝ)) ≤ Real.sqrt (p n * Real.log (n : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hpm_le_p hlogn_pos.le)
        have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
        linarith only [h2, hcp_sm]
      have hqm_ge : (1 / 2 : ℝ) * p n ≤ q_m := by
        have h1 : (m : ℝ) / (N : ℝ) ≤ q_m := by dsimp only [q_m]; linarith only [log_one_sub_le (show (m : ℝ) / (N : ℝ) < 1 from (div_lt_one hN_pos).mpr (by exact_mod_cast hm_lt))]
        have h2 : (1 / 2 : ℝ) * p n ≤ (m : ℝ) / (N : ℝ) := by
          have ha : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
          have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
          rw [le_div_iff₀ hN_pos]; nlinarith only [ha, hpN_ge, h43, hlogn12]
        exact le_trans h2 h1
      have hqm_pos : 0 < q_m := lt_of_lt_of_le (by positivity) hqm_ge
      have hm_win : |(m : ℝ) - p n * (N : ℝ)| ≤ ω n * σ_bin := by
        have h1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))], by linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]⟩
        nlinarith only [h1, hσ_bin_20, hω4]
      have hMlo_m : M_minus n (p n) (ω n) ≤ m := by
        unfold M_minus
        by_cases hneg : p n * (N : ℝ) - ω n * σ_bin ≤ 0
        · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
        · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [(abs_le.mp hm_win).1])
      have hMhi_m : m ≤ M_plus n (p n) (ω n) := by
        unfold M_plus
        exact le_min (by exact_mod_cast le_trans (show (m : ℝ) ≤ p n * (N : ℝ) + ω n * σ_bin by linarith only [(abs_le.mp hm_win).2]) (Nat.le_ceil _)) hm_le
      have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
      have hK1_m := K_gnm_monotone_m (by have := hs.1; omega) hMlo_m hm_le hη1
      have hK2_m := K_gnm_monotone_m (by have := hs.1; omega) hMhi_m (min_le_right _ _) hη1
      have hsm_m := extended_second_moment_single (k := k n) hs.1 hm1 hm_lt hlogn12 hn001 hlog2 hc1 hc_hi hpm_lo hpm_hi hcp_m hω4 hωhi
        (by omega) (le_trans hkh (mul_le_mul_of_nonneg_left (by exact_mod_cast hK1_m) hc_pos.le))
      dsimp only at hsm_m
      have hfac_pos : (0 : ℝ) < ((k n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hEm_Tm_pos : 0 < gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) := by
        have h1 := hsm_m.2.2.2.2.2.1
        have hZT : gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
            = gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ) := by
          unfold Z_tame tameColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
        rw [hZT] at h1; exact (div_pos_iff_of_pos_right hfac_pos).mp h1
      have hgap_m : (gnmExp n m (fun H => Z_all H (k n)) - gnmExp n m (fun H => Z_tame H (k n) t_m L2_m))
          / gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) ≤ 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ)) := hsm_m.2.2.2.2.2.2.1
      -- Bound `F(σ)` for every `σ ∈ T_m`: `F_bal ≤ F(σ) ≤ F_bal + k / q_m` and `F(σ) ≤ 2 n² / (k) ≤ N / 8`!
      have hF_Tm : ∀ σ ∈ T_m,
          F_bal ≤ (monoEdges σ).card ∧
          (((monoEdges σ).card - F_bal : ℕ) : ℝ) ≤ (k n : ℝ) / q_m ∧
          ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 8 ∧
          ((monoEdges σ).card : ℝ) / (N : ℝ) ≤ 8 / (k n : ℝ) ∧
          pPlant (p n) σ ≤ 1 / 3 := by
        intro σ hσ
        have hF_ge : F_bal ≤ (monoEdges σ).card := equitableMonoPairs_le_card_monoEdges hs.2.1 σ
        have hL2 := (Finset.mem_filter.mp hσ).2.2
        have hdiff_le : (((monoEdges σ).card - F_bal : ℕ) : ℝ) ≤ (k n : ℝ) / q_m := by
          have h1 := monoEdges_card_sub_equitable_le_half_L2 hs.2.1 σ
          dsimp only [L2_m] at hL2
          linarith only [h1, hL2, show (1 / 2 : ℝ) * (2 * (k n : ℝ) / q_m) = (k n : ℝ) / q_m by ring]
        have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hs.2.1
        have hFbal_le : (F_bal : ℝ) ≤ (n : ℝ) ^ 2 / (k n : ℝ) := by
          have h1 := equitableMonoPairs_le_ns_half (n := n) hs.2.1
          have h2 : (1 : ℝ) ≤ (n : ℝ) / (k n : ℝ) := (one_le_div hk_pos).mpr (by exact_mod_cast hs.2.2.1)
          nlinarith only [h1, h2, hn_pos, show (n : ℝ) * ((n : ℝ) / (k n : ℝ)) = (n : ℝ) ^ 2 / (k n : ℝ) by ring]
        have hk_qm_le : (k n : ℝ) / q_m ≤ (n : ℝ) ^ 2 / (k n : ℝ) := by
          have h2 : (1 / 4 : ℝ) * Real.log (n : ℝ) / (c n * p n) ≤ (n : ℝ) / (k n : ℝ) := hs.2.2.2.2.2.1
          have h3 : 1 ≤ q_m * ((n : ℝ) / (k n : ℝ)) ^ 2 := by
            have ha : (1 / 8 : ℝ) * (Real.log (n : ℝ) / c n) ≤ q_m * ((n : ℝ) / (k n : ℝ)) := by
              have hb := mul_le_mul hqm_ge h2 (by positivity) (by positivity)
              have hrw : (1 / 2 : ℝ) * p n * ((1 / 4 : ℝ) * Real.log (n : ℝ) / (c n * p n))
                  = (1 / 8 : ℝ) * (Real.log (n : ℝ) / c n) := by field_simp [hp_pos.ne', hc_pos.ne']; ring
              linarith only [hb, hrw]
            have hc1000 : (1000 : ℝ) ≤ Real.log (n : ℝ) / c n := by
              rw [le_div_iff₀ hc_pos]; linarith only [hc_hi]
            have hb : (1 : ℝ) ≤ (n : ℝ) / (k n : ℝ) := (one_le_div hk_pos).mpr (by exact_mod_cast hs.2.2.1)
            nlinarith only [ha, hc1000, hb]
          rw [div_le_div_iff₀ hqm_pos hk_pos]
          have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (k n : ℝ))
          have hrw : (k n : ℝ) ^ 2 * (q_m * ((n : ℝ) / (k n : ℝ)) ^ 2) = q_m * (n : ℝ) ^ 2 := by field_simp [hk_pos.ne']
          nlinarith only [h4, hrw]
        have hF_ub : ((monoEdges σ).card : ℝ) ≤ 2 * (n : ℝ) ^ 2 / (k n : ℝ) := by
          have hcast : ((monoEdges σ).card : ℝ) = (F_bal : ℝ) + (((monoEdges σ).card - F_bal : ℕ) : ℝ) := by
            rw [Nat.cast_sub hF_ge]; ring
          linarith only [hcast, hFbal_le, hk_qm_le, hdiff_le,
            show (n : ℝ) ^ 2 / (k n : ℝ) + (n : ℝ) ^ 2 / (k n : ℝ) = 2 * (n : ℝ) ^ 2 / (k n : ℝ) by ring]
        have hF_div_N : ((monoEdges σ).card : ℝ) / (N : ℝ) ≤ 8 / (k n : ℝ) := by
          have h1 := div_le_div₀ (by positivity) hF_ub (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
          have hrw : 2 * (n : ℝ) ^ 2 / (k n : ℝ) / ((n : ℝ) ^ 2 / 4) = 8 / (k n : ℝ) := by field_simp [hn_pos.ne', hk_pos.ne']; ring
          linarith only [h1, hrw]
        have hF_N8 : ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 8 := by
          have hk64 : (64 : ℝ) ≤ (k n : ℝ) := by
            have h1 : (64 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
              le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num))
            linarith only [h1, hs.2.2.2.1]
          have h1 : 8 / (k n : ℝ) ≤ 1 / 8 := by rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith only [hk64]
          have h2 := (div_le_iff₀ hN_pos).mp (le_trans hF_div_N h1)
          linarith only [h2]
        have hpPl_le : pPlant (p n) σ ≤ 1 / 3 := by
          unfold pPlant
          have hF_le_N : (monoEdges σ).card ≤ N := by exact_mod_cast (show ((monoEdges σ).card : ℝ) ≤ (N : ℝ) by linarith only [hF_N8, hN_pos])
          have hNF_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ((N - (monoEdges σ).card : ℕ) : ℝ) := by
            rw [Nat.cast_sub hF_le_N]; linarith only [hF_N8]
          rw [div_le_iff₀ (by linarith only [hNF_ge, hN_pos])]
          nlinarith only [hNF_ge, hp_le14, hN_pos]
        exact ⟨hF_ge, hdiff_le, hF_N8, hF_div_N, hpPl_le⟩
      -- Split `tvDist` across edge counts `M ∈ Finset.range (N + 1)`:
      have htv_nonneg : 0 ≤ tvDist (plantedMatchGnpWeight (p n) m T_m) (gnpWeight n (p n)) := tvDist_nonneg _ _
      dsimp only
      rw [Real.dist_eq, sub_zero, abs_of_nonneg htv_nonneg]
      set W₀ : ℕ → Prop := fun M => |(M : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * σ_bin
      have hpart_tv : tvDist (plantedMatchGnpWeight (p n) m T_m) (gnpWeight n (p n))
          = (1 / 2 : ℝ) * ∑ M ∈ Finset.range (N + 1),
              ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G| := by
        unfold tvDist; congr 1
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext G; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, graphsWithEdges,
            Finset.mem_filter, true_and, true_iff]
          exact ⟨G.edgeFinset.card, Nat.lt_succ_of_le (card_edgeFinset_le_choose_two G), rfl⟩
        · intro M₁ _ M₂ _ hne
          change Disjoint (graphsWithEdges n M₁) (graphsWithEdges n M₂)
          rw [Finset.disjoint_left]; intro G h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      -- Split sum over `M` into `W₀ M` and `¬ W₀ M`:
      have hsplit_W : ∑ M ∈ Finset.range (N + 1),
            ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|
          = (∑ M ∈ (Finset.range (N + 1)).filter W₀,
              ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|)
            + (∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|) :=
        (Finset.sum_filter_add_sum_filter_not _ W₀ _).symm
      -- Outside `W₀`: bounded by `2 / (ω₀ n)² ≤ 2 * η₁`!
      have hout_le : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
            ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|
          ≤ 2 * η₁ := by
        have hprior_nn : ∀ σ, 0 ≤ plantedPriorWeight m T_m σ := fun σ => by
          unfold plantedPriorWeight; split_ifs <;> positivity
        have hprior_sum : ∑ σ : Fin n → Fin (k n), plantedPriorWeight m T_m σ = 1 := by
          unfold plantedPriorWeight
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
            sum_choose_sub_monoEdges_eq hm_le T_m]
          have hpos : (0 : ℝ) < (((N.choose m : ℕ) : ℝ) * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ))) :=
            mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hm_le)) hEm_Tm_pos
          exact div_self hpos.ne'
        have hμ_nn : ∀ G, 0 ≤ plantedMatchGnpWeight (p n) m T_m G := fun G =>
          Finset.sum_nonneg fun σ _ => by
            by_cases hσ : σ ∈ T_m
            · refine mul_nonneg (hprior_nn σ) ?_
              unfold plantedKernelGnp; split_ifs
              · have hpPl := (hF_Tm σ hσ).2.2.2.2
                have hpPl0 : 0 ≤ pPlant (p n) σ := by unfold pPlant; positivity
                have h1m : 0 ≤ 1 - pPlant (p n) σ := by linarith only [hpPl]
                positivity
              · exact le_rfl
            · have h0 : plantedPriorWeight m T_m σ = 0 := by unfold plantedPriorWeight; simp [hσ]
              rw [h0, zero_mul]
        have htri_sum : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|
            ≤ (∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, plantedMatchGnpWeight (p n) m T_m G)
              + (∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun M _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun G _ => ?_
          have h1 := abs_sub (plantedMatchGnpWeight (p n) m T_m G) (gnpWeight n (p n) G)
          rw [abs_of_nonneg (hμ_nn G), abs_of_nonneg (gnpWeight_nonneg hp_pos.le (by linarith only [hp_le14]) G)] at h1
          exact h1
        have h1ω2 : 1 / (ω₀ n) ^ 2 ≤ η₁ := by
          rw [div_le_iff₀ (sq_pos_of_pos (by linarith only [hω₀4]))]
          have h1 := pow_le_pow_left₀ (by positivity) hω₀_η 2
          rw [div_pow, one_pow, Real.sq_sqrt hη₁_pos.le, div_le_iff₀ hη₁_pos] at h1
          linarith only [h1]
        have hout_N : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G ≤ 1 / (ω₀ n) ^ 2 := by
          have h1 : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G
              ≤ ∑ M ∈ Finset.range (N + 1),
                  (if ω₀ n * σ_bin ≤ |(M : ℝ) - p n * (N : ℝ)| then
                    ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)
                  else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun M hM => ?_
            have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
            have heq : ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G
                = ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M) := by
              have := gnpProb_edgeCard_eq (n := n) (p := p n) M; unfold gnpProb at this; dsimp only [N]
              convert this using 1; congr 1; ext G; simp [graphsWithEdges]
            rw [heq]
            by_cases hW : W₀ M
            · simp only [hW, not_true_eq_false, ite_false]
              split_ifs
              · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_pos.le _)) (pow_nonneg (by linarith only [hp_le14]) _)
              · exact le_rfl
            · have hge : ω₀ n * σ_bin ≤ |(M : ℝ) - p n * (N : ℝ)| := le_of_lt (not_le.mp hW)
              simp only [hW, not_false_eq_true, ite_true, hge, le_rfl]
          have hch := bin_chebyshev_ge (N' := N) hp_pos.le (by linarith only [hp_le14]) (mul_pos (by linarith only [hω₀4]) hσ_bin_pos)
          have hrw : p n * (1 - p n) * (N : ℝ) / (ω₀ n * σ_bin) ^ 2 = 1 / (ω₀ n) ^ 2 := by
            rw [mul_pow, show σ_bin ^ 2 = p n * (1 - p n) * (N : ℝ) from Real.sq_sqrt (by positivity)]
            field_simp [(show p n * (1 - p n) * (N : ℝ) ≠ 0 by positivity), (show ω₀ n ≠ 0 by linarith only [hω₀4])]
          linarith only [h1, hch, hrw]
        have hout_P : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, plantedMatchGnpWeight (p n) m T_m G ≤ 1 / (ω₀ n) ^ 2 := by
          -- Swap sums over `M, G` with `σ`, and apply `bin_chebyshev_ge` to `(N - F(σ), pPlant p σ)`!
          have hswap : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, plantedMatchGnpWeight (p n) m T_m G
              = ∑ σ ∈ T_m, plantedPriorWeight m T_m σ *
                  ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                    ∑ G ∈ graphsWithEdges n M, plantedKernelGnp (pPlant (p n) σ) σ G := by
            have h1 : ∀ M, ∑ G ∈ graphsWithEdges n M, plantedMatchGnpWeight (p n) m T_m G
                = ∑ σ ∈ T_m, plantedPriorWeight m T_m σ * ∑ G ∈ graphsWithEdges n M, plantedKernelGnp (pPlant (p n) σ) σ G := by
              intro M
              unfold plantedMatchGnpWeight
              rw [Finset.sum_comm]
              have hsub_Tm : ∑ σ : Fin n → Fin (k n), ∑ G ∈ graphsWithEdges n M, plantedPriorWeight m T_m σ * plantedKernelGnp (pPlant (p n) σ) σ G
                  = ∑ σ ∈ T_m, ∑ G ∈ graphsWithEdges n M, plantedPriorWeight m T_m σ * plantedKernelGnp (pPlant (p n) σ) σ G := by
                symm; refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
                refine Finset.sum_eq_zero fun G _ => ?_; unfold plantedPriorWeight; simp [hnot]
              rw [hsub_Tm]
              exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
            simp_rw [h1]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
          rw [hswap]
          have hper : ∀ σ ∈ T_m,
              ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, plantedKernelGnp (pPlant (p n) σ) σ G ≤ 1 / (ω₀ n) ^ 2 := by
            intro σ hσ
            set N' := N - (monoEdges σ).card
            set p' := pPlant (p n) σ
            have hF_info := hF_Tm σ hσ
            have hF_le_N : (monoEdges σ).card ≤ N := by
              exact_mod_cast (show ((monoEdges σ).card : ℝ) ≤ (N : ℝ) by linarith only [hF_info.2.2.1, hN_pos])
            have hN'_pos : (0 : ℝ) < (N' : ℝ) := by
              rw [Nat.cast_sub hF_le_N]; linarith only [hF_info.2.2.1, hN_pos]
            have hp'_pos : 0 < p' := by unfold p' pPlant; exact div_pos (mul_pos hp_pos hN_pos) hN'_pos
            have hp'_le1 : p' ≤ 1 := by linarith only [hF_info.2.2.2.2]
            have hp'_eq : p' * (N' : ℝ) = p n * (N : ℝ) := div_mul_cancel₀ _ hN'_pos.ne'
            have hp'_ge_p : p n ≤ p' := by
              dsimp only [p', pPlant]; rw [le_div_iff₀ hN'_pos]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le N (monoEdges σ).card) hp_pos.le
            have h1 : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                  ∑ G ∈ graphsWithEdges n M, plantedKernelGnp p' σ G
                ≤ ∑ M ∈ Finset.range (N' + 1),
                    (if ω₀ n * σ_bin ≤ |(M : ℝ) - p' * (N' : ℝ)| then
                      ((N'.choose M : ℕ) : ℝ) * p' ^ M * (1 - p') ^ (N' - M)
                    else 0) := by
              rw [Finset.sum_filter]
              have hsub_rng : Finset.range (N' + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
              rw [← Finset.sum_subset hsub_rng]
              · refine Finset.sum_le_sum fun M hM => ?_
                have hM_le : M ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)) (Nat.sub_le _ _)
                rw [sum_plantedKernelGnp_edgeCard hM_le p' σ, hp'_eq]
                by_cases hW : W₀ M
                · simp only [hW, not_true_eq_false, ite_false]
                  split_ifs
                  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp'_pos.le _)) (pow_nonneg (by linarith only [hp'_le1]) _)
                  · exact le_rfl
                · have hge : ω₀ n * σ_bin ≤ |(M : ℝ) - p n * (N : ℝ)| := le_of_lt (not_le.mp hW)
                  simp only [hW, not_false_eq_true, ite_true, hge]; exact le_rfl
              · intro M hM hnot
                have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
                have hM_gt : N' < M := by rw [Finset.mem_range] at hnot; omega
                by_cases hW : W₀ M
                · simp only [hW, not_true_eq_false, ite_false]
                · simp only [hW, not_false_eq_true, ite_true, sum_plantedKernelGnp_edgeCard hM_le p' σ,
                    show n.choose 2 - (monoEdges σ).card = N' from rfl, Nat.choose_eq_zero_of_lt hM_gt, Nat.cast_zero, zero_mul]
            have hch := bin_chebyshev_ge (N' := N') hp'_pos.le hp'_le1 (mul_pos (by linarith only [hω₀4]) hσ_bin_pos)
            have hvar_le : p' * (1 - p') * (N' : ℝ) ≤ p n * (1 - p n) * (N : ℝ) := by
              have hl : p' * (1 - p') * (N' : ℝ) = (p n * (N : ℝ)) * (1 - p') := by
                rw [show p' * (1 - p') * (N' : ℝ) = (p' * (N' : ℝ)) * (1 - p') by ring, hp'_eq]
              have hr : p n * (1 - p n) * (N : ℝ) = (p n * (N : ℝ)) * (1 - p n) := by ring
              rw [hl, hr]; exact mul_le_mul_of_nonneg_left (by linarith only [hp'_ge_p]) (by positivity)
            have hrw : p n * (1 - p n) * (N : ℝ) / (ω₀ n * σ_bin) ^ 2 = 1 / (ω₀ n) ^ 2 := by
              rw [mul_pow, show σ_bin ^ 2 = p n * (1 - p n) * (N : ℝ) from Real.sq_sqrt (by positivity)]
              field_simp [(show p n * (1 - p n) * (N : ℝ) ≠ 0 by positivity), (show ω₀ n ≠ 0 by linarith only [hω₀4])]
            exact le_trans h1 (le_trans hch (le_trans (div_le_div_of_nonneg_right hvar_le (sq_nonneg _)) (le_of_eq hrw)))
          have hsum_Tm : ∑ σ ∈ T_m, plantedPriorWeight m T_m σ = 1 := by
            rw [← hprior_sum]; refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
            unfold plantedPriorWeight; simp [hnot]
          have hle := Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hper σ hσ) (hprior_nn σ)
          rw [← Finset.sum_mul, hsum_Tm, one_mul] at hle; exact hle
        linarith only [htri_sum, hout_P, hout_N, h1ω2]
      -- Inside `W₀`: for EVERY `M` with `W₀ M`, bound `∑_{G ∈ graphsWithEdges n M} |plantedMatch G - gnpWeight G|`!
      have hR_sm : ω₀ n * σ_bin ≤ (1 / 8 : ℝ) * (p n * (N : ℝ)) := by
        have h1 : (1 / 4 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := hpN_ge
        have hsq : σ_bin ≤ Real.sqrt (p n * (N : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
        have hroot : 8 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          have h43 : (256 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
            le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num))
          nlinarith only [h1, h43, sq_nonneg (Real.log (n : ℝ))]
        have ha := mul_le_mul hω₀_le_log hsq hσ_bin_pos.le hlogn_pos.le
        have hb := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 8 : ℝ) * Real.sqrt (p n * (N : ℝ)) by linarith only [hroot]) (Real.sqrt_nonneg (p n * (N : ℝ)))
        rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hb
        linarith only [ha, hb]
      have hin_per_M : ∀ M ∈ (Finset.range (N + 1)).filter W₀,
          ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|
            ≤ (12 * η₁) * (((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)) := by
        intro M hM_mem
        have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hM_mem).1)
        have hMW₀ : |(M : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * σ_bin := (Finset.mem_filter.mp hM_mem).2
        have hMW : |(M : ℝ) - p n * (N : ℝ)| ≤ ω n * σ_bin :=
          le_trans hMW₀ (mul_le_mul_of_nonneg_right (hω₀_le_ω n) hσ_bin_pos.le)
        set BinN : ℝ := ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)
        have hBinN_nn : 0 ≤ BinN := by dsimp only [BinN]; positivity
        have hM_ab := abs_le.mp hMW
        have hMlo_M : M_minus n (p n) (ω n) ≤ M := by
          unfold M_minus
          by_cases hneg : p n * (N : ℝ) - ω n * σ_bin ≤ 0
          · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
          · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
        have hMhi_M : M ≤ M_plus n (p n) (ω n) := by
          unfold M_plus
          exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (N : ℝ) + ω n * σ_bin by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
        have hK1_M := K_gnm_monotone_m (by have := hs.1; omega) hMlo_M hM_le hη1
        have hK2_M := K_gnm_monotone_m (by have := hs.1; omega) hMhi_M (min_le_right _ _) hη1
        have htv_all_M : tvDist (plantedAllGnmWeight n M (k n)) (gnmUnifWeight n M) ≤ η₁ :=
          ((hqp M hM_le hMW).1 (k n) (by omega)
            (le_trans hkh (mul_le_mul_of_nonneg_left (by exact_mod_cast hK1_M) hc_pos.le))).2.1
        -- Uniform `log_hypergeom_linearization` for EVERY `σ ∈ T_m` at `M` vs `m`:
        set L_shift : ℝ := ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))
        set δ_lin : ℝ := 6000 * ω₀ n / Real.log (n : ℝ) + 6000 * (ω₀ n) ^ 2 / Real.log (n : ℝ)
        have hδ_lin_le : δ_lin ≤ η₁ / 5 := by
          dsimp only [δ_lin]
          linarith only [herr,
            show 6000 * ω₀ n / Real.log (n : ℝ) = (1 / 5 : ℝ) * (30000 * ω₀ n / Real.log (n : ℝ)) by ring,
            show 6000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = (1 / 5 : ℝ) * (30000 * (ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring]
        have hM_N2 : (M : ℝ) ≤ (N : ℝ) / 2 := by
          have h1 : (M : ℝ) ≤ (9 / 8 : ℝ) * (p n * (N : ℝ)) := by linarith only [(abs_le.mp hMW₀).2, hR_sm]
          nlinarith only [h1, hp_le14, hN_pos]
        have hm_N2 : (m : ℝ) ≤ (N : ℝ) / 2 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
        have hm_dev0 : |(m : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * σ_bin := by
          have h1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))], by linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]⟩
          nlinarith only [h1, hω₀4, hσ_bin_20]
        have hN_100 : 100 ≤ N := by
          have : (100 : ℝ) ≤ (N : ℝ) := by
            have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs.1
            nlinarith only [hN_ge, hnR]
          exact_mod_cast this
        have hN_200 : 200 ≤ N := by
          have : (200 : ℝ) ≤ (N : ℝ) := by
            have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs.1
            nlinarith only [hN_ge, hnR]
          exact_mod_cast this
        have hΔM_N8 : ω₀ n * σ_bin ≤ (N : ℝ) / 8 := by nlinarith only [hR_sm, hp_le14, hN_pos]
        have hlin_sig : ∀ σ ∈ T_m,
            0 < ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ)) ∧
            0 < ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) ∧
            |Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
              - Real.log ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
              + L_shift| ≤ δ_lin := by
          intro σ hσ
          have hFi := hF_Tm σ hσ
          have hM_feas : M ≤ N - (monoEdges σ).card := by
            have h1 : (M : ℝ) + ((monoEdges σ).card : ℝ) ≤ (N : ℝ) := by linarith only [hM_N2, hFi.2.2.1, hN_pos]
            have h2 : M + (monoEdges σ).card ≤ N := by exact_mod_cast h1
            omega
          have hm_feas : m ≤ N - (monoEdges σ).card := by
            have h1 : (m : ℝ) + ((monoEdges σ).card : ℝ) ≤ (N : ℝ) := by linarith only [hm_N2, hFi.2.2.1, hN_pos]
            have h2 : m + (monoEdges σ).card ≤ N := by exact_mod_cast h1
            omega
          refine ⟨div_pos (Nat.cast_pos.mpr (Nat.choose_pos hM_feas)) (Nat.cast_pos.mpr (Nat.choose_pos hM_le)),
            div_pos (Nat.cast_pos.mpr (Nat.choose_pos hm_feas)) (Nat.cast_pos.mpr (Nat.choose_pos hm_le)), ?_⟩
          have hl := log_hypergeom_linearization (N := N) (F := (monoEdges σ).card) (F_bal := F_bal) (m := m) (M := M)
            (p := p n) (ΔM := ω₀ n * σ_bin) hN_100 hp_pos hp_le14 hFi.1 hFi.2.2.1 hm_N2 hM_N2 hm_dev0 hMW₀ hΔM_N8
          -- Bound RHS of `hl` by `δ_lin`:
          have hMm_le : |(M : ℝ) - (m : ℝ)| ≤ 2 * ω₀ n * σ_bin := by
            have h1 := abs_sub_le (M : ℝ) (p n * (N : ℝ)) (m : ℝ)
            rw [abs_sub_comm (p n * (N : ℝ)) (m : ℝ)] at h1
            linarith only [h1, hMW₀, hm_dev0]
          have hσ_le_N : σ_bin ≤ Real.sqrt (p n) * (n : ℝ) := by
            dsimp only [σ_bin]
            have h1 : p n * (1 - p n) * (N : ℝ) ≤ p n * (n : ℝ) ^ 2 := by
              have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hn_pos]
              have h1p_le : 1 - p n ≤ 1 := by linarith only [hp_pos]
              have ha : p n * (1 - p n) ≤ p n := by nlinarith only [hp_pos, h1p_le]
              exact mul_le_mul ha hN_le hN_pos.le hp_pos.le
            have h2 := Real.sqrt_le_sqrt h1
            rwa [Real.sqrt_mul hp_pos.le, Real.sqrt_sq hn_pos.le] at h2
          -- Explicit Astra M5 Term 1 bound: `≤ 128 * c_n * ω₀ * √p / log k ≤ 200 * ω₀ / log n`!
          have ht1 : (2 * ω₀ n * σ_bin) * (2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ)) ≤ 200 * ω₀ n / Real.log (n : ℝ) := by
            have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hs.2.1
            have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k n : ℝ) := by
              have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hs.2.2.2.1; rwa [Real.log_rpow hn_pos] at h
            have hlogk_le_n : Real.log (k n : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hs.2.2.1)
            have hlogk_pos : 0 < Real.log (k n : ℝ) := by linarith only [hlogk_ge3, hlogn12]
            have hk_le : (k n : ℝ) ≤ 4 * c n * p n * (n : ℝ) / Real.log (n : ℝ) := by
              have h1 : (1 / 4 : ℝ) * Real.log (n : ℝ) / (c n * p n) ≤ (n : ℝ) / (k n : ℝ) := hs.2.2.2.2.2.1
              have h2 : (1 / 4 : ℝ) * Real.log (n : ℝ) * (k n : ℝ) ≤ c n * p n * (n : ℝ) := by
                have ha := (div_le_div_iff₀ (show 0 < c n * p n by positivity) hk_pos).mp h1
                nlinarith only [ha]
              rw [le_div_iff₀ hlogn_pos]; nlinarith only [h2]
            have hdiff_N : 2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ) ≤ 64 * c n / ((n : ℝ) * Real.log (n : ℝ)) := by
              have h1 : (((monoEdges σ).card - F_bal : ℕ) : ℝ) ≤ 8 * c n * (n : ℝ) / Real.log (n : ℝ) := by
                have ha := div_le_div₀ (by positivity) hk_le (by positivity : 0 < (1 / 2 : ℝ) * p n) hqm_ge
                have hrw : 4 * c n * p n * (n : ℝ) / Real.log (n : ℝ) / ((1 / 2 : ℝ) * p n) = 8 * c n * (n : ℝ) / Real.log (n : ℝ) := by
                  field_simp [hp_pos.ne', hlogn_pos.ne']; ring
                linarith only [hFi.2.1, ha, hrw]
              have h2 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2))
                (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
              have hrw : 2 * (8 * c n * (n : ℝ) / Real.log (n : ℝ)) / ((n : ℝ) ^ 2 / 4) = 64 * c n / ((n : ℝ) * Real.log (n : ℝ)) := by
                field_simp [hn_pos.ne', hlogn_pos.ne']; ring
              linarith only [h2, hrw]
            have ht1_astra : (2 * ω₀ n * σ_bin) * (2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ))
                ≤ 128 * c n * ω₀ n * Real.sqrt (p n) / Real.log (k n : ℝ) := by
              have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hσ_le_N (show 0 ≤ 2 * ω₀ n by linarith only [hω₀4]))
                hdiff_N (by positivity) (by positivity)
              have hrw : 2 * ω₀ n * (Real.sqrt (p n) * (n : ℝ)) * (64 * c n / ((n : ℝ) * Real.log (n : ℝ)))
                  = 128 * c n * ω₀ n * Real.sqrt (p n) / Real.log (n : ℝ) := by
                field_simp [hn_pos.ne', hlogn_pos.ne']; ring
              have hdivk : 128 * c n * ω₀ n * Real.sqrt (p n) / Real.log (n : ℝ)
                  ≤ 128 * c n * ω₀ n * Real.sqrt (p n) / Real.log (k n : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hlogk_pos hlogk_le_n
              linarith only [hprod, hrw, hdivk]
            have hc_sqrtp : c n * Real.sqrt (p n) ≤ 1 / 2 := by
              have h' : Real.sqrt (p n) ≤ Real.sqrt (p n * Real.log (n : ℝ)) :=
                Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hlogn12])
              have h2 := mul_le_mul_of_nonneg_left h' hc_pos.le
              linarith only [h2, hcp_sm]
            have hnum : 128 * c n * ω₀ n * Real.sqrt (p n) ≤ 64 * ω₀ n := by
              have h := mul_le_mul_of_nonneg_left hc_sqrtp (show 0 ≤ 128 * ω₀ n by linarith only [hω₀4])
              linarith only [h, show 128 * ω₀ n * (c n * Real.sqrt (p n)) = 128 * c n * ω₀ n * Real.sqrt (p n) by ring]
            have hdiv := div_le_div₀ (by linarith only [hω₀4]) hnum (by positivity : 0 < (1 / 3 : ℝ) * Real.log (n : ℝ)) hlogk_ge3
            have hrw : 64 * ω₀ n / ((1 / 3 : ℝ) * Real.log (n : ℝ)) = 192 * (ω₀ n / Real.log (n : ℝ)) := by ring
            have hnn_w : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
            linarith only [ht1_astra, hdiv, hrw, hnn_w,
              show 200 * ω₀ n / Real.log (n : ℝ) = 200 * (ω₀ n / Real.log (n : ℝ)) by ring]
          -- Term 2: `(2 * ω₀ * σ_bin) * (4 * (F / N)²) ≤ 5000 * ω₀ / log n`:
          have ht2 : (2 * ω₀ n * σ_bin) * (4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2) ≤ 5000 * ω₀ n / Real.log (n : ℝ) := by
            have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hs.2.1
            have hFN2 : 4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2 ≤ 256 / (k n : ℝ) ^ 2 := by
              have h1 := pow_le_pow_left₀ (by positivity) hFi.2.2.2.1 2
              have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)
              linarith only [h2, show 4 * (8 / (k n : ℝ)) ^ 2 = 256 / (k n : ℝ) ^ 2 by ring]
            have hσ_k2 : σ_bin / (k n : ℝ) ^ 2 ≤ 9 / Real.log (n : ℝ) := by
              have hk_lo_p : (1 / 3 : ℝ) * (n : ℝ) * p n / Real.log (n : ℝ) ≤ (k n : ℝ) := by
                have h1 := hs.2.2.2.2.2.2.1
                rw [div_le_iff₀ hlogn_pos]
                have ha := (div_le_iff₀ hk_pos).mp h1
                have hb := mul_le_mul_of_nonneg_right ha hp_pos.le
                have hrw : 3 * Real.log (n : ℝ) / p n * (k n : ℝ) * p n = 3 * Real.log (n : ℝ) * (k n : ℝ) := by
                  field_simp [hp_pos.ne']
                linarith only [hb, hrw]
              have hnp32 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) * (p n) ^ (3 / 2 : ℝ) := by
                have h1 := Real.rpow_le_rpow (by positivity) hplo (by norm_num : (0 : ℝ) ≤ 3 / 2)
                rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
                  show -(2 / 3 : ℝ) * (3 / 2 : ℝ) = -1 by norm_num,
                  ← Real.rpow_natCast (Real.log (n : ℝ)) 2, ← Real.rpow_mul hlogn_pos.le,
                  show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h1
                have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
                have hinv : (n : ℝ) * (n : ℝ) ^ (-1 : ℝ) = 1 := by
                  rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hn_pos.ne'
                rw [← mul_assoc, hinv, one_mul] at h2; exact h2
              have hp32_eq : (p n) ^ (3 / 2 : ℝ) = Real.sqrt (p n) * p n := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hp_pos.ne']; congr 1; norm_num
              have hsq_k : (1 / 9 : ℝ) * (n : ℝ) ^ 2 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2 ≤ (k n : ℝ) ^ 2 := by
                have h1 := pow_le_pow_left₀ (by positivity) hk_lo_p 2
                rw [div_pow, mul_pow, mul_pow] at h1; linarith only [h1, show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
              have hdiv_le : σ_bin / (k n : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (p n) ^ (3 / 2 : ℝ)) := by
                have h1 := div_le_div₀ (by positivity) hσ_le_N (by positivity : 0 < (1 / 9 : ℝ) * (n : ℝ) ^ 2 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2) hsq_k
                have hrw : Real.sqrt (p n) * (n : ℝ) / ((1 / 9 : ℝ) * (n : ℝ) ^ 2 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2)
                    = 9 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (p n) ^ (3 / 2 : ℝ)) := by
                  rw [hp32_eq]
                  have hsqp : Real.sqrt (p n) * Real.sqrt (p n) = p n := Real.mul_self_sqrt hp_pos.le
                  field_simp [hn_pos.ne', hp_pos.ne', hlogn_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']
                  nlinarith only [hsqp]
                linarith only [h1, hrw]
              have h2 := div_le_div_of_nonneg_left (show 0 ≤ 9 * (Real.log (n : ℝ)) ^ 2 by positivity) (by positivity) hnp32
              have hrw2 : 9 * (Real.log (n : ℝ)) ^ 2 / (Real.log (n : ℝ)) ^ 3 = 9 / Real.log (n : ℝ) := by
                field_simp [hlogn_pos.ne']
              linarith only [hdiv_le, h2, hrw2]
            have hprod := mul_le_mul_of_nonneg_left hFN2 (show 0 ≤ 2 * ω₀ n * σ_bin by positivity)
            have hprod2 := mul_le_mul_of_nonneg_left hσ_k2 (show 0 ≤ 512 * ω₀ n by linarith only [hω₀4])
            have hrw1 : (2 * ω₀ n * σ_bin) * (256 / (k n : ℝ) ^ 2) = 512 * ω₀ n * (σ_bin / (k n : ℝ) ^ 2) := by ring
            have hrw2 : 512 * ω₀ n * (9 / Real.log (n : ℝ)) = 4608 * (ω₀ n / Real.log (n : ℝ)) := by ring
            have hnn_w : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
            linarith only [hprod, hprod2, hrw1, hrw2, hnn_w,
              show 5000 * ω₀ n / Real.log (n : ℝ) = 5000 * (ω₀ n / Real.log (n : ℝ)) by ring]
          -- Term 3: `(2 * ω₀ * σ_bin) * (4 * F * (ω₀ * σ_bin) / N²) ≤ 200 * ω₀² / log n`:
          have ht3 : (2 * ω₀ n * σ_bin) * (4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2)
              ≤ 200 * (ω₀ n) ^ 2 / Real.log (n : ℝ) := by
            -- `8 * ω₀² * (F / N) * (σ_bin² / N) = 8 * ω₀² * (F / N) * p * (1 - p) ≤ 8 * ω₀² * (8 / k) * (2 / log n) ≤ 128 * ω₀² / log n`!
            have hσ2 : σ_bin ^ 2 / (N : ℝ) = p n * (1 - p n) := by
              rw [show σ_bin ^ 2 = p n * (1 - p n) * (N : ℝ) from Real.sq_sqrt (by positivity)]
              field_simp [hN_pos.ne']
            have hid : (2 * ω₀ n * σ_bin) * (4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2)
                = 8 * (ω₀ n) ^ 2 * (((monoEdges σ).card : ℝ) / (N : ℝ)) * (σ_bin ^ 2 / (N : ℝ)) := by ring
            rw [hid, hσ2]
            have hFN : ((monoEdges σ).card : ℝ) / (N : ℝ) ≤ 1 := le_trans hFi.2.2.2.1 (by
              rw [div_le_one (Nat.cast_pos.mpr hs.2.1)]
              have h1 : (8 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
                le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num))
              linarith only [h1, hs.2.2.2.1])
            have hp_2 : p n * (1 - p n) ≤ 2 / Real.log (n : ℝ) := by
              have h1 : p n ≤ 2 / Real.log (n : ℝ) := hp_le2
              nlinarith only [h1, hp_pos]
            have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hFN (show 0 ≤ 8 * (ω₀ n) ^ 2 by positivity)) hp_2 (by positivity) (by positivity)
            have hnn_w2 : 0 ≤ (ω₀ n) ^ 2 / Real.log (n : ℝ) := by positivity
            linarith only [hprod, hnn_w2,
              show 8 * (ω₀ n) ^ 2 * 1 * (2 / Real.log (n : ℝ)) = 16 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring,
              show 200 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 200 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring]
          have hmul_rhs : |(M : ℝ) - (m : ℝ)| * (2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ)
                + 4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2
                + 4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2)
              ≤ (2 * ω₀ n * σ_bin) * (2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ))
                + (2 * ω₀ n * σ_bin) * (4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2)
                + (2 * ω₀ n * σ_bin) * (4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2) := by
            have := mul_le_mul_of_nonneg_right hMm_le (by positivity : 0 ≤ 2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ)
              + 4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2
              + 4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2)
            linarith only [this, show (2 * ω₀ n * σ_bin) * (2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ)
                + 4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2
                + 4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2)
              = (2 * ω₀ n * σ_bin) * (2 * (((monoEdges σ).card - F_bal : ℕ) : ℝ) / (N : ℝ))
                + (2 * ω₀ n * σ_bin) * (4 * (((monoEdges σ).card : ℝ) / (N : ℝ)) ^ 2)
                + (2 * ω₀ n * σ_bin) * (4 * ((monoEdges σ).card : ℝ) * (ω₀ n * σ_bin) / (N : ℝ) ^ 2) by ring]
          dsimp only [L_shift, δ_lin]
          have hnn_w : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
          have hnn_w2 : 0 ≤ (ω₀ n) ^ 2 / Real.log (n : ℝ) := by positivity
          linarith only [hl, hmul_rhs, ht1, ht2, ht3, hnn_w, hnn_w2,
            show 200 * ω₀ n / Real.log (n : ℝ) = 200 * (ω₀ n / Real.log (n : ℝ)) by ring,
            show 5000 * ω₀ n / Real.log (n : ℝ) = 5000 * (ω₀ n / Real.log (n : ℝ)) by ring,
            show 6000 * ω₀ n / Real.log (n : ℝ) = 6000 * (ω₀ n / Real.log (n : ℝ)) by ring,
            show 200 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 200 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring,
            show 6000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 6000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring]
        -- Consequence 1: `exp(-L_shift - δ_lin) * E_m[Y_{T_m}] ≤ E_M[Y_{T_m}] ≤ exp(-L_shift + δ_lin) * E_m[Y_{T_m}]`!
        have hEM_Tm_bounds : Real.exp (-L_shift - δ_lin) * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ))
              ≤ gnmExp n M (fun H => (coloringSubsetCount T_m H : ℝ)) ∧
            gnmExp n M (fun H => (coloringSubsetCount T_m H : ℝ))
              ≤ Real.exp (-L_shift + δ_lin) * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) := by
          rw [gnmExp_coloringSubsetCount, gnmExp_coloringSubsetCount, Finset.mul_sum, Finset.mul_sum]
          constructor <;> refine Finset.sum_le_sum fun σ hσ => ?_
          · rw [← card_monoEdges σ]
            obtain ⟨hP_M, hP_m, hlin⟩ := hlin_sig σ hσ
            have h1 := (abs_le.mp hlin).1
            have h2 : Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                ≥ (-L_shift - δ_lin) + Real.log ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by linarith only [h1]
            have h3 := Real.exp_le_exp.mpr h2
            rwa [Real.exp_log hP_M, Real.exp_add, Real.exp_log hP_m] at h3
          · rw [← card_monoEdges σ]
            obtain ⟨hP_M, hP_m, hlin⟩ := hlin_sig σ hσ
            have h1 := (abs_le.mp hlin).2
            have h2 : Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                ≤ (-L_shift + δ_lin) + Real.log ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by linarith only [h1]
            have h3 := Real.exp_le_exp.mpr h2
            rwa [Real.exp_log hP_M, Real.exp_add, Real.exp_log hP_m] at h3
        have hEM_Tm_pos : 0 < gnmExp n M (fun H => (coloringSubsetCount T_m H : ℝ)) :=
          lt_of_lt_of_le (mul_pos (Real.exp_pos _) hEm_Tm_pos) hEM_Tm_bounds.1
        -- Consequence 2: For every `σ ∈ T_m`, `plantedPriorWeight m T_m σ` is within `exp(± 2 δ_lin)` of `plantedPriorWeight M T_m σ`,
        -- and `Bin(N - F(σ), pPlant p σ, M)` is within `exp(± η₁)` of `BinN`!
        have hweight_ratio : ∀ σ ∈ T_m,
            Real.exp (-(2 * η₁)) * (plantedPriorWeight M T_m σ * BinN)
              ≤ plantedPriorWeight m T_m σ * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ)
                  * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M)) ∧
            plantedPriorWeight m T_m σ * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ)
                  * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M))
              ≤ Real.exp (2 * η₁) * (plantedPriorWeight M T_m σ * BinN) := by
          intro σ hσ
          obtain ⟨hP_M, hP_m, hlin⟩ := hlin_sig σ hσ
          have hFi := hF_Tm σ hσ
          have hclt_r := binomial_ratio_local_clt_close (N := N) (F := (monoEdges σ).card) (M := M)
            (p := p n) (R := ω₀ n) hN_200 hp_pos hp_le14 hFi.2.2.1 (by linarith only [hω₀4]) hσ_bin_20 hMW₀ hR_sm
          dsimp only at hclt_r
          have hclt_le : 400 * (ω₀ n) ^ 3 / σ_bin
              + 4 * (ω₀ n) ^ 2 * p n * (((monoEdges σ).card : ℝ) / (N : ℝ))
              + 4 * p n * (((monoEdges σ).card : ℝ) / (N : ℝ)) ≤ η₁ := by
            have h1 : 400 * (ω₀ n) ^ 3 / σ_bin ≤ η₁ / 3 := by
              have hσ_lo : (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ σ_bin := by
                have h23 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
                have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn12]
                have hm1 := mul_le_mul h23 hlog1 zero_le_one (Real.rpow_pos_of_pos hn_pos _).le
                rw [mul_one] at hm1
                linarith only [hσ_bin_ge, mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
              have ha := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hω₀4]) hω₀_le_log 3) (by norm_num : (0 : ℝ) ≤ 400))
                (by positivity : 0 < (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) hσ_lo
              have hrw : 400 * (Real.log (n : ℝ)) ^ 3 / ((1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))
                  = 1600 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
              have hfrac_nn : 0 ≤ (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
              linarith only [ha, hrw, hclt, hfrac_nn,
                show 10000 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) = 10000 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ)) by ring]
            have hnn_w : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
            have hnn_w2 : 0 ≤ (ω₀ n) ^ 2 / Real.log (n : ℝ) := by positivity
            have h2 : 4 * (ω₀ n) ^ 2 * p n * (((monoEdges σ).card : ℝ) / (N : ℝ)) ≤ η₁ / 3 := by
              have hp2 : p n ≤ 2 / Real.log (n : ℝ) := hp_le2
              have hFN1 : ((monoEdges σ).card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith only [hFi.2.2.1, hN_pos])
              have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hp2 (show 0 ≤ 4 * (ω₀ n) ^ 2 by positivity)) hFN1 (by positivity) (by positivity)
              rw [mul_one, show 4 * (ω₀ n) ^ 2 * (2 / Real.log (n : ℝ)) = 8 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring] at hprod
              linarith only [hprod, herr, hnn_w, hnn_w2,
                show 30000 * ω₀ n / Real.log (n : ℝ) = 30000 * (ω₀ n / Real.log (n : ℝ)) by ring,
                show 30000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 30000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring]
            have h3 : 4 * p n * (((monoEdges σ).card : ℝ) / (N : ℝ)) ≤ η₁ / 3 := by
              have hp2 : p n ≤ 2 / Real.log (n : ℝ) := hp_le2
              have hFN1 : ((monoEdges σ).card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith only [hFi.2.2.1, hN_pos])
              have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 4)) hFN1 (by positivity) (by positivity)
              rw [mul_one, show 4 * (2 / Real.log (n : ℝ)) = 8 / Real.log (n : ℝ) by ring] at hprod
              have h4 : 8 / Real.log (n : ℝ) ≤ 8 * (ω₀ n / Real.log (n : ℝ)) := by
                have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ω₀ n by linarith only [hω₀4]) (show 0 ≤ 8 / Real.log (n : ℝ) by positivity)
                linarith only [this, show ω₀ n * (8 / Real.log (n : ℝ)) = 8 * (ω₀ n / Real.log (n : ℝ)) by ring]
              linarith only [hprod, h4, herr, hnn_w, hnn_w2,
                show 30000 * ω₀ n / Real.log (n : ℝ) = 30000 * (ω₀ n / Real.log (n : ℝ)) by ring,
                show 30000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 30000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring]
            linarith only [h1, h2, h3]
          -- Express `plantedPriorWeight m T_m σ / plantedPriorWeight M T_m σ`:
          have hpr_m_eq : plantedPriorWeight m T_m σ
              = ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
                / gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) := by
            unfold plantedPriorWeight; simp only [hσ, ite_true, sum_choose_sub_monoEdges_eq hm_le T_m]
            have hch : (((N.choose m : ℕ) : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hm_le)).ne'
            dsimp only [N] at hch ⊢; field_simp [hch, hEm_Tm_pos.ne']
          have hpr_M_eq : plantedPriorWeight M T_m σ
              = ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                / gnmExp n M (fun H => (coloringSubsetCount T_m H : ℝ)) := by
            unfold plantedPriorWeight; simp only [hσ, ite_true, sum_choose_sub_monoEdges_eq hM_le T_m]
            have hch : (((N.choose M : ℕ) : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hM_le)).ne'
            dsimp only [N] at hch ⊢; field_simp [hch, hEM_Tm_pos.ne']
          have hpr_M_pos : 0 < plantedPriorWeight M T_m σ := by rw [hpr_M_eq]; exact div_pos hP_M hEM_Tm_pos
          have hpr_ratio : Real.exp (-(2 * δ_lin)) * plantedPriorWeight M T_m σ ≤ plantedPriorWeight m T_m σ ∧
              plantedPriorWeight m T_m σ ≤ Real.exp (2 * δ_lin) * plantedPriorWeight M T_m σ := by
            have hP_lo : Real.exp (L_shift - δ_lin) * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                ≤ ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
              have h1 := Real.exp_le_exp.mpr (show L_shift - δ_lin + Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                ≤ Real.log ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) by linarith only [(abs_le.mp hlin).2])
              rwa [Real.exp_add, Real.exp_log hP_M, Real.exp_log hP_m] at h1
            have hP_hi : ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
                ≤ Real.exp (L_shift + δ_lin) * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ)) := by
              have h1 := Real.exp_le_exp.mpr (show Real.log ((((N - (monoEdges σ).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
                ≤ L_shift + δ_lin + Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ)) by linarith only [(abs_le.mp hlin).1])
              rwa [Real.exp_add, Real.exp_log hP_M, Real.exp_log hP_m] at h1
            rw [hpr_m_eq, hpr_M_eq]
            constructor
            · rw [mul_div_assoc', div_le_div_iff₀ hEM_Tm_pos hEm_Tm_pos]
              have hmul := mul_le_mul hP_lo hEM_Tm_bounds.1 (by positivity) (by positivity)
              have hexp : Real.exp (L_shift - δ_lin) * Real.exp (-L_shift - δ_lin) = Real.exp (-(2 * δ_lin)) := by
                rw [← Real.exp_add]; congr 1; ring
              have hrw : Real.exp (L_shift - δ_lin) * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                    * (Real.exp (-L_shift - δ_lin) * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)))
                  = Real.exp (-(2 * δ_lin)) * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                    * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) := by rw [← hexp]; ring
              linarith only [hmul, hrw]
            · rw [mul_div_assoc', div_le_div_iff₀ hEm_Tm_pos hEM_Tm_pos]
              have hmul := mul_le_mul hP_hi hEM_Tm_bounds.2 (by positivity) (by positivity)
              have hexp : Real.exp (L_shift + δ_lin) * Real.exp (-L_shift + δ_lin) = Real.exp (2 * δ_lin) := by
                rw [← Real.exp_add]; congr 1; ring
              have hrw : Real.exp (L_shift + δ_lin) * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                    * (Real.exp (-L_shift + δ_lin) * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)))
                  = Real.exp (2 * δ_lin) * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
                    * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) := by rw [← hexp]; ring
              linarith only [hmul, hrw]
          have hpPl_def : pPlant (p n) σ = p n * (N : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ) := rfl
          have hbin_lo : Real.exp (-η₁) * BinN
              ≤ (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M) := by
            rw [hpPl_def]
            have h1 := Real.exp_le_exp.mpr (show -η₁ ≤ Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ)
                * (p n * (N : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ)) ^ M
                * (1 - p n * (N : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ)) ^ (N - (monoEdges σ).card - M) / BinN) by
              linarith only [(abs_le.mp hclt_r.2.2).1, hclt_le])
            rw [Real.exp_log (div_pos hclt_r.2.1 hclt_r.1)] at h1
            exact (le_div_iff₀ hclt_r.1).mp h1
          have hbin_hi : (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M)
              ≤ Real.exp η₁ * BinN := by
            rw [hpPl_def]
            have h1 := Real.exp_le_exp.mpr (show Real.log ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ)
                * (p n * (N : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ)) ^ M
                * (1 - p n * (N : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ)) ^ (N - (monoEdges σ).card - M) / BinN) ≤ η₁ by
              linarith only [(abs_le.mp hclt_r.2.2).2, hclt_le])
            rw [Real.exp_log (div_pos hclt_r.2.1 hclt_r.1)] at h1
            exact (div_le_iff₀ hclt_r.1).mp h1
          have hpr_m_nn : 0 ≤ plantedPriorWeight m T_m σ := by unfold plantedPriorWeight; split_ifs; positivity
          have hbin_nn : 0 ≤ (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M) := by
            rw [hpPl_def]; exact hclt_r.2.1.le
          constructor
          · have hm := mul_le_mul hpr_ratio.1 hbin_lo (mul_nonneg (Real.exp_pos _).le hBinN_nn) hpr_m_nn
            have hexp : Real.exp (-(2 * η₁)) ≤ Real.exp (-(2 * δ_lin)) * Real.exp (-η₁) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hδ_lin_le, hη₁_pos])
            have h2 := mul_le_mul_of_nonneg_right hexp (mul_nonneg hpr_M_pos.le hBinN_nn)
            linarith only [hm, h2, show Real.exp (-(2 * δ_lin)) * plantedPriorWeight M T_m σ * (Real.exp (-η₁) * BinN)
              = Real.exp (-(2 * δ_lin)) * Real.exp (-η₁) * (plantedPriorWeight M T_m σ * BinN) by ring]
          · have hm := mul_le_mul hpr_ratio.2 hbin_hi hbin_nn (mul_nonneg (Real.exp_pos _).le hpr_M_pos.le)
            have hexp : Real.exp (2 * δ_lin) * Real.exp η₁ ≤ Real.exp (2 * η₁) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hδ_lin_le, hη₁_pos])
            have h2 := mul_le_mul_of_nonneg_right hexp (mul_nonneg hpr_M_pos.le hBinN_nn)
            linarith only [hm, h2, show Real.exp (2 * δ_lin) * plantedPriorWeight M T_m σ * (Real.exp η₁ * BinN)
              = Real.exp (2 * δ_lin) * Real.exp η₁ * (plantedPriorWeight M T_m σ * BinN) by ring]
        -- Consequence 3: Pointwise on `G ∈ graphsWithEdges n M`:
        -- `plantedMatchGnpWeight G ∈ [exp(-2 η₁), exp(2 η₁)] * (BinN * plantedGnmWeight M T_m G)`!
        have hpt_G : ∀ G ∈ graphsWithEdges n M,
            |plantedMatchGnpWeight (p n) m T_m G - BinN * plantedGnmWeight M T_m G|
              ≤ (4 * η₁) * (BinN * plantedGnmWeight M T_m G) := by
          intro G hG
          have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
          have hterm_eq : ∀ σ ∈ T_m,
              plantedKernelGnp (pPlant (p n) σ) σ G
                = ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ)
                    * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M))
                  * plantedKernelGnm M σ G := by
            intro σ _
            unfold plantedKernelGnp plantedKernelGnm
            simp only [hc, true_and]
            split_ifs with hprop
            · have hfeas : M ≤ N - (monoEdges σ).card := by rw [← hc]; exact edgeCard_le_choose_two_sub_monoEdges hprop
              have hch : (((N - (monoEdges σ).card).choose M : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hfeas)).ne'
              dsimp only [N] at hch ⊢; field_simp [hch]
            · simp
          have hsum_match : plantedMatchGnpWeight (p n) m T_m G
              = ∑ σ ∈ T_m, plantedPriorWeight m T_m σ
                  * ((((N - (monoEdges σ).card).choose M : ℕ) : ℝ)
                      * (pPlant (p n) σ) ^ M * (1 - pPlant (p n) σ) ^ (N - (monoEdges σ).card - M))
                  * plantedKernelGnm M σ G := by
            unfold plantedMatchGnpWeight
            rw [← Finset.sum_subset (Finset.subset_univ T_m) (fun σ _ hnot => by unfold plantedPriorWeight; simp [hnot])]
            exact Finset.sum_congr rfl fun σ hσ => by rw [hterm_eq σ hσ]; ring
          have hsum_gnm : BinN * plantedGnmWeight M T_m G
              = ∑ σ ∈ T_m, (plantedPriorWeight M T_m σ * BinN) * plantedKernelGnm M σ G := by
            unfold plantedGnmWeight
            rw [← Finset.sum_subset (Finset.subset_univ T_m) (fun σ _ hnot => by unfold plantedPriorWeight; simp [hnot]),
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun σ _ => by ring
          have hk_nn : ∀ σ : Fin n → Fin (k n), 0 ≤ plantedKernelGnm M σ G := fun σ => by
            unfold plantedKernelGnm; split_ifs <;> positivity
          have hlo : Real.exp (-(2 * η₁)) * (BinN * plantedGnmWeight M T_m G) ≤ plantedMatchGnpWeight (p n) m T_m G := by
            rw [hsum_match, hsum_gnm, Finset.mul_sum]
            refine Finset.sum_le_sum fun σ hσ => ?_
            have h1 := mul_le_mul_of_nonneg_right (hweight_ratio σ hσ).1 (hk_nn σ)
            linarith only [h1, mul_assoc (Real.exp (-(2 * η₁))) (plantedPriorWeight M T_m σ * BinN) (plantedKernelGnm M σ G)]
          have hhi : plantedMatchGnpWeight (p n) m T_m G ≤ Real.exp (2 * η₁) * (BinN * plantedGnmWeight M T_m G) := by
            rw [hsum_match, hsum_gnm, Finset.mul_sum]
            refine Finset.sum_le_sum fun σ hσ => ?_
            have h1 := mul_le_mul_of_nonneg_right (hweight_ratio σ hσ).2 (hk_nn σ)
            linarith only [h1, mul_assoc (Real.exp (2 * η₁)) (plantedPriorWeight M T_m σ * BinN) (plantedKernelGnm M σ G)]
          have hη₁_sm : 2 * η₁ ≤ 1 / 4 := by have : η₁ ≤ 1 / 16 := min_le_right _ _; linarith only [this]
          have hexp_lo : 1 - 4 * η₁ ≤ Real.exp (-(2 * η₁)) := by linarith [Real.add_one_le_exp (-(2 * η₁)), hη₁_pos]
          have hexp_hi : Real.exp (2 * η₁) ≤ 1 + 4 * η₁ := by
            have h1 := Real.add_one_le_exp (-(2 * η₁))
            have h2 : 1 - 2 * η₁ ≤ (Real.exp (2 * η₁))⁻¹ := by rw [← Real.exp_neg]; linarith only [h1]
            have h3 : Real.exp (2 * η₁) ≤ 1 / (1 - 2 * η₁) := by
              rw [le_div_iff₀ (by linarith only [hη₁_sm])]
              have ha := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (2 * η₁)).le
              rwa [mul_inv_cancel₀ (Real.exp_pos (2 * η₁)).ne'] at ha
            have h4 : 1 / (1 - 2 * η₁) ≤ 1 + 4 * η₁ := by
              rw [div_le_iff₀ (by linarith only [hη₁_sm])]; nlinarith only [hη₁_sm, hη₁_pos]
            exact le_trans h3 h4
          have hgnm_nn : 0 ≤ BinN * plantedGnmWeight M T_m G := by
            rw [hsum_gnm]; refine Finset.sum_nonneg fun σ _ => mul_nonneg (mul_nonneg (by unfold plantedPriorWeight; split_ifs; positivity) hBinN_nn) (hk_nn σ)
          rw [abs_le]; constructor
          · nlinarith only [hlo, hexp_lo, hgnm_nn]
          · nlinarith only [hhi, hexp_hi, hgnm_nn]
        -- Consequence 4: Bound `TV(G*_{T_m}(n, M), G*_all(n, M)) ≤ η₁` using `hstruct` (`log_Z_all_unit_edge_linearization`) + `hEM_Tm_bounds` + `hgap_m`!
        have htv_Tm_all_M : tvDist (plantedGnmWeight M T_m) (plantedAllGnmWeight n M (k n)) ≤ η₁ := by
          have hsym : tvDist (plantedGnmWeight M T_m) (plantedAllGnmWeight n M (k n))
              = tvDist (plantedAllGnmWeight n M (k n)) (plantedGnmWeight M T_m) := by
            unfold tvDist; congr 1; exact Finset.sum_congr rfl fun G _ => abs_sub_comm _ _
          rw [hsym]
          refine le_trans (tvDist_plantedGnm_subset_le hM_le (Finset.subset_univ T_m) hEM_Tm_pos) ?_
          -- Compare `E_M[Y_all] / E_M[Y_{T_m}]`:
          have hE_all_eq : ∀ M' : ℕ, gnmExp n M' (fun H => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin (k n))) H : ℝ))
              = ((k n).factorial : ℝ) * gnmExp n M' (fun H => Z_all H (k n)) := fun M' => by
            unfold Z_all Y_all gnmExp
            have hpt : ∀ H : SimpleGraph (Fin n),
                (coloringSubsetCount Finset.univ H : ℝ) = (Fintype.card (H.Coloring (Fin (k n))) : ℝ) := fun H => by
              rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
            simp_rw [hpt]; rw [← Finset.sum_div, div_right_comm, mul_div_cancel₀ _ hfac_pos.ne']
          have hlin_all := hs.2.2.2.2.2.2.2.2.2 M hM_le hMW₀
          have hEm_all_pos : 0 < gnmExp n m (fun H => Z_all H (k n)) := by
            have h1 : gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) ≤ gnmExp n m (fun H => Z_all H (k n)) := by
              unfold Z_tame Z_all Y_all tameColoringCount gnmExp
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => div_le_div_of_nonneg_right ?_ hfac_pos.le) (Nat.cast_nonneg _)
              rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
            exact lt_of_lt_of_le hsm_m.2.2.2.2.2.1 h1
          have hEM_all_pos : 0 < gnmExp n M (fun H => Z_all H (k n)) := by
            have h1 : gnmExp n M (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ)
                ≤ gnmExp n M (fun H => Z_all H (k n)) := by
              rw [div_le_iff₀ hfac_pos, mul_comm, ← hE_all_eq M]
              unfold gnmExp; refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => ?_) (Nat.cast_nonneg _)
              exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T_m))
            exact lt_of_lt_of_le (div_pos hEM_Tm_pos hfac_pos) h1
          have hEM_all_ub : gnmExp n M (fun H => Z_all H (k n))
              ≤ Real.exp (-L_shift + (δ_lin + 16 * (k n : ℝ) ^ (-(1 / 32 : ℝ)))) * gnmExp n m (fun H => Z_all H (k n)) := by
            have h1 := Real.exp_le_exp.mpr (show Real.log (gnmExp n M (fun H => Z_all H (k n)))
                ≤ (-L_shift + (δ_lin + 16 * (k n : ℝ) ^ (-(1 / 32 : ℝ)))) + Real.log (gnmExp n m (fun H => Z_all H (k n))) by
              dsimp only [L_shift, δ_lin]
              have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k n : ℝ) := by
                have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hs.2.2.2.1; rwa [Real.log_rpow hn_pos] at h
              have hc_sqrtp : c n * Real.sqrt (p n) ≤ 1 / 2 := by
                have h' : Real.sqrt (p n) ≤ Real.sqrt (p n * Real.log (n : ℝ)) :=
                  Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hlogn12])
                have h2 := mul_le_mul_of_nonneg_left h' hc_pos.le
                linarith only [h2, hcp_sm]
              have ht1_le : 128 * c n * ω₀ n * Real.sqrt (p n) / Real.log (k n : ℝ) ≤ 200 * ω₀ n / Real.log (n : ℝ) := by
                have hnum : 128 * c n * ω₀ n * Real.sqrt (p n) ≤ 64 * ω₀ n := by
                  have h := mul_le_mul_of_nonneg_left hc_sqrtp (show 0 ≤ 128 * ω₀ n by linarith only [hω₀4])
                  linarith only [h, show 128 * ω₀ n * (c n * Real.sqrt (p n)) = 128 * c n * ω₀ n * Real.sqrt (p n) by ring]
                have hdiv := div_le_div₀ (by linarith only [hω₀4]) hnum (by positivity : 0 < (1 / 3 : ℝ) * Real.log (n : ℝ)) hlogk_ge3
                have hrw : 64 * ω₀ n / ((1 / 3 : ℝ) * Real.log (n : ℝ)) = 192 * (ω₀ n / Real.log (n : ℝ)) := by ring
                have hnn : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
                linarith only [hdiv, hrw, hnn, show 200 * ω₀ n / Real.log (n : ℝ) = 200 * (ω₀ n / Real.log (n : ℝ)) by ring]
              have hnn_w : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
              have hnn_w2 : 0 ≤ (ω₀ n) ^ 2 / Real.log (n : ℝ) := by positivity
              linarith only [(abs_le.mp hlin_all).2, ht1_le, hnn_w, hnn_w2,
                show 200 * ω₀ n / Real.log (n : ℝ) + 800 * ω₀ n / Real.log (n : ℝ) = 1000 * (ω₀ n / Real.log (n : ℝ)) by ring,
                show 6000 * ω₀ n / Real.log (n : ℝ) = 6000 * (ω₀ n / Real.log (n : ℝ)) by ring,
                show 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 1000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring,
                show 6000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 6000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring])
            rwa [Real.exp_add, Real.exp_log hEM_all_pos, Real.exp_log hEm_all_pos] at h1
          have hEm_all_le_Tm : gnmExp n m (fun H => Z_all H (k n))
              ≤ (1 + 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ))) * (gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ)) := by
            have hZT : gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
                = gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ) := by
              unfold Z_tame tameColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
            rw [← hZT]
            have h1 := (div_le_iff₀ hsm_m.2.2.2.2.2.1).mp hgap_m
            have h2 : (1 + 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ))) * gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
                = gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
                  + 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ)) * gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) := by ring
            dsimp only [t_m, L2_m, q_m, N] at h1 h2 ⊢
            linarith only [h1, h2]
          have hkp_le : 40 * (k n : ℝ) ^ (-(1 / 32 : ℝ)) ≤ η₁ := by
            have hmono := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hs.2.2.2.1 (by norm_num : -(1 / 32 : ℝ) ≤ 0)
            linarith only [hgap, mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 40)]
          have hrat_ub : gnmExp n M (fun H => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin (k n))) H : ℝ))
              ≤ Real.exp (2 * δ_lin + 20 * (k n : ℝ) ^ (-(1 / 32 : ℝ)))
                * gnmExp n M (fun H => (coloringSubsetCount T_m H : ℝ)) := by
            rw [hE_all_eq M]
            have h1 := mul_le_mul_of_nonneg_left (le_trans hEM_all_ub (mul_le_mul_of_nonneg_left hEm_all_le_Tm (Real.exp_pos _).le)) hfac_pos.le
            have h1p : 1 + 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ)) ≤ Real.exp (4 * (k n : ℝ) ^ (-(1 / 32 : ℝ))) := by
              linarith [Real.add_one_le_exp (4 * (k n : ℝ) ^ (-(1 / 32 : ℝ)))]
            have h2 : Real.exp (-L_shift + (δ_lin + 16 * (k n : ℝ) ^ (-(1 / 32 : ℝ))))
                  * (1 + 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ)))
                ≤ Real.exp (2 * δ_lin + 20 * (k n : ℝ) ^ (-(1 / 32 : ℝ))) * Real.exp (-L_shift - δ_lin) := by
              have ha := mul_le_mul_of_nonneg_left h1p (Real.exp_pos (-L_shift + (δ_lin + 16 * (k n : ℝ) ^ (-(1 / 32 : ℝ))))).le
              rw [← Real.exp_add] at ha
              rw [← Real.exp_add]
              exact le_trans ha (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl))
            have h3 := mul_le_mul_of_nonneg_right h2 hEm_Tm_pos.le
            have h4 := mul_le_mul_of_nonneg_left hEM_Tm_bounds.1 (Real.exp_pos (2 * δ_lin + 20 * (k n : ℝ) ^ (-(1 / 32 : ℝ)))).le
            have hsimp : ((k n).factorial : ℝ) * (Real.exp (-L_shift + (δ_lin + 16 * (k n : ℝ) ^ (-(1 / 32 : ℝ))))
                  * ((1 + 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ))) * (gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ))))
                = Real.exp (-L_shift + (δ_lin + 16 * (k n : ℝ) ^ (-(1 / 32 : ℝ))))
                  * (1 + 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ))) * gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) := by
              field_simp [hfac_pos.ne']
            rw [hsimp] at h1
            linarith only [h1, h3, h4, mul_assoc (Real.exp (2 * δ_lin + 20 * (k n : ℝ) ^ (-(1 / 32 : ℝ))))
              (Real.exp (-L_shift - δ_lin)) (gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)))]
          have hexp_le : Real.exp (2 * δ_lin + 20 * (k n : ℝ) ^ (-(1 / 32 : ℝ))) ≤ 1 + η₁ := by
            have harg : 2 * δ_lin + 20 * (k n : ℝ) ^ (-(1 / 32 : ℝ)) ≤ (9 / 10 : ℝ) * η₁ := by
              linarith only [hδ_lin_le, hkp_le]
            have h1 := Real.exp_le_exp.mpr harg
            have hη_sm : (9 / 10 : ℝ) * η₁ ≤ 1 / 4 := by have : η₁ ≤ 1 / 16 := min_le_right _ _; linarith only [this]
            have h2 : Real.exp ((9 / 10 : ℝ) * η₁) ≤ 1 / (1 - (9 / 10 : ℝ) * η₁) := by
              rw [le_div_iff₀ (by linarith only [hη_sm])]
              have ha := mul_le_mul_of_nonneg_left (show 1 - (9 / 10 : ℝ) * η₁ ≤ (Real.exp ((9 / 10 : ℝ) * η₁))⁻¹ by
                rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-((9 / 10 : ℝ) * η₁))]) (Real.exp_pos ((9 / 10 : ℝ) * η₁)).le
              rwa [mul_inv_cancel₀ (Real.exp_pos ((9 / 10 : ℝ) * η₁)).ne'] at ha
            have h3 : 1 / (1 - (9 / 10 : ℝ) * η₁) ≤ 1 + η₁ := by
              have hη16 : η₁ ≤ 1 / 16 := min_le_right _ _
              rw [div_le_iff₀ (by linarith only [hη_sm])]; nlinarith only [hη16, hη₁_pos]
            exact le_trans h1 (le_trans h2 h3)
          rw [div_le_iff₀ hEM_Tm_pos]
          nlinarith only [hrat_ub, hexp_le, hEM_Tm_pos]
        -- Consequence 5: Combine `hpt_G` + `htv_Tm_all_M` + `htv_all_M` on `graphsWithEdges n M`!
        have hgnp_eq_Bin : ∀ G ∈ graphsWithEdges n M, gnpWeight n (p n) G = BinN * gnmUnifWeight n M G := by
          intro G hG
          have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
          unfold gnpWeight gnmUnifWeight
          simp only [hc, ite_true]
          have hch : (((N.choose M : ℕ) : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hM_le)).ne'
          dsimp only [BinN, N] at hch ⊢; field_simp [hch]
        have htri_M : ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|
            ≤ (∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - BinN * plantedGnmWeight M T_m G|)
              + (∑ G ∈ graphsWithEdges n M, |BinN * plantedGnmWeight M T_m G - BinN * gnmUnifWeight n M G|) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun G hG => ?_
          rw [hgnp_eq_Bin G hG]
          exact abs_sub_le _ _ _
        have hterm1 : ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - BinN * plantedGnmWeight M T_m G|
            ≤ (4 * η₁) * BinN := by
          refine le_trans (Finset.sum_le_sum hpt_G) ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have hsum_eq1 : ∑ G ∈ graphsWithEdges n M, plantedGnmWeight M T_m G = 1 := by
            rw [← sum_plantedGnmWeight hM_le T_m hEM_Tm_pos]
            refine Finset.sum_subset (Finset.subset_univ _) fun G _ hnot => ?_
            have hne : G.edgeFinset.card ≠ M := fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
            rw [plantedGnmWeight_eq_radon_nikodym hM_le T_m hEM_Tm_pos G]; unfold gnmUnifWeight; simp [hne]
          rw [hsum_eq1, mul_one]
        have hterm2 : ∑ G ∈ graphsWithEdges n M, |BinN * plantedGnmWeight M T_m G - BinN * gnmUnifWeight n M G|
            ≤ (4 * η₁) * BinN := by
          have hpt : ∀ G ∈ graphsWithEdges n M,
              |BinN * plantedGnmWeight M T_m G - BinN * gnmUnifWeight n M G|
                = BinN * |plantedGnmWeight M T_m G - gnmUnifWeight n M G| := fun G _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg hBinN_nn]
          rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
          have hsub_all : ∑ G ∈ graphsWithEdges n M, |plantedGnmWeight M T_m G - gnmUnifWeight n M G|
              ≤ 2 * tvDist (plantedGnmWeight M T_m) (gnmUnifWeight n M) := by
            unfold tvDist
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (graphsWithEdges n M))
              (fun G _ _ => abs_nonneg (plantedGnmWeight M T_m G - gnmUnifWeight n M G))
            linarith only [h1]
          have htv_tot := tvDist_triangle (plantedGnmWeight M T_m) (plantedAllGnmWeight n M (k n)) (gnmUnifWeight n M)
          have h1 : 2 * tvDist (plantedGnmWeight M T_m) (gnmUnifWeight n M) ≤ 4 * η₁ := by
            linarith only [htv_tot, htv_Tm_all_M, htv_all_M]
          have h2 := mul_le_mul_of_nonneg_left (le_trans hsub_all h1) hBinN_nn
          linarith only [h2, mul_comm BinN (4 * η₁)]
        linarith only [htri_M, hterm1, hterm2, show (0 : ℝ) ≤ η₁ * BinN by positivity]
      -- Sum `hin_per_M` over `M ∈ W₀` (total Binomial mass ≤ 1) and combine with `hout_le`:
      have hin_le : ∑ M ∈ (Finset.range (N + 1)).filter W₀,
            ∑ G ∈ graphsWithEdges n M, |plantedMatchGnpWeight (p n) m T_m G - gnpWeight n (p n) G|
          ≤ 12 * η₁ := by
        refine le_trans (Finset.sum_le_sum hin_per_M) ?_
        rw [← Finset.mul_sum]
        have hbin_sum1 : ∑ M ∈ (Finset.range (N + 1)).filter W₀,
              ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M) ≤ 1 := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M _ _ => by positivity) ?_
          have h := add_pow (p n) (1 - p n) N; rw [add_sub_cancel, one_pow] at h
          exact le_of_eq ((Finset.sum_congr rfl fun M _ => by ring).trans h.symm)
        nlinarith only [hbin_sum1, hη₁_pos]
      have hη₁_le : η₁ ≤ η / 16 := min_le_left _ _
      rw [hpart_tv, hsplit_W]
      linarith only [hin_le, hout_le, hη₁_le, hη]
    exact Filter.eventually_atTop.mp hall
  · -- PART (3): Edge-density-matched equitable planting quietness `TV(G*_eq,match, G(n, p)) → 0`!
    rw [Metric.tendsto_atTop]
    intro η hη
    set η₁ : ℝ := min (η / 16) (1 / 16)
    have hη₁_pos : 0 < η₁ := lt_min (by positivity) (by norm_num)
    have hqp_eq := thm_1_5_2_quiet_planting_equitable_gnm_extended p ω c hp_lo hp_log hc_lo hc_p hc_log hω_top hω_ub η₁ hη₁_pos
    have hω₀_big : ∀ᶠ n : ℕ in atTop, max 4 (1 / Real.sqrt η₁) ≤ ω₀ n := hω₀_top.eventually_ge_atTop _
    have herr_sm : ∀ᶠ n : ℕ in atTop,
        100 * ω₀ n / Real.log (n : ℝ) + 100 * (ω₀ n) ^ 2 / Real.log (n : ℝ) ≤ η₁ := by
      have hsum : Tendsto (fun n : ℕ => 100 * (ω₀ n / Real.log (n : ℝ)) + 100 * ((ω₀ n) ^ 2 / Real.log (n : ℝ))) atTop (nhds 0) := by
        simpa using (hω₀_div_log.const_mul 100).add (hω₀2_div_log.const_mul 100)
      filter_upwards [hsum.eventually (Iic_mem_nhds hη₁_pos)] with n hn
      linarith only [hn, show 100 * (ω₀ n / Real.log (n : ℝ)) = 100 * ω₀ n / Real.log (n : ℝ) by ring,
        show 100 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) = 100 * (ω₀ n) ^ 2 / Real.log (n : ℝ) by ring]
    have hclt_sm : ∀ᶠ n : ℕ in atTop, 10000 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) ≤ η₁ := by
      have h1 : Tendsto (fun n : ℕ => 10000 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_log_pow_div_rpow_zero 3 (by norm_num : (0 : ℝ) < 1 / 3)).const_mul 10000
      filter_upwards [h1.eventually (Iic_mem_nhds hη₁_pos)] with n hn
      linarith only [hn, show 10000 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ)) = 10000 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) by ring]
    have hall : ∀ᶠ n : ℕ in atTop,
        dist (tvDist (plantedEqMatchGnpWeight n (k_eq n) (p n)) (gnpWeight n (p n))) 0 < η := by
      filter_upwards [eventually_ge_atTop 10000, hp_lo, hp_sm_ev, hc_lo, hlog_big, hn001_ev, hlog2_ev,
        hω_top.eventually_ge_atTop 4, hω_ub, hω₀_big, hkeq_lo, hkeq_hi, hqp_eq, herr_sm, hclt_sm] with
        n hn hplo hpsml hc1 hlogn12 hn001 _hlog2r hω4 hωhi hω₀b hkl hkh hqp herr hclt
      set N := n.choose 2
      set m := Nat.floor (p n * (N : ℝ))
      set F_bal := equitableMonoPairs n (k_eq n)
      set σ_bin := Real.sqrt (p n * (1 - p n) * (N : ℝ))
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hc_pos : 0 < c n := by linarith only [hc1]
      have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
        dsimp only [N]; rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hnR, show (n : ℝ) * ((n : ℝ) - 1) / 2 = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 by ring]
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
      have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
      have hp_hi_base : p n ≤ 1 / (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (10 : ℝ) ^ 6)).mp hpsml,
          show p n * (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ)) = p n * Real.log (n : ℝ) * (2 * (10 : ℝ) ^ 6) by ring]
      have hp_le2 : p n ≤ 2 / Real.log (n : ℝ) :=
        le_trans hp_hi_base (by rw [div_le_div_iff₀ (by positivity) hlogn_pos]; nlinarith only [hlogn12])
      have hp_le14 : p n ≤ 1 / 4 := le_trans hp_le2 (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
      have h1p : (3 / 4 : ℝ) ≤ 1 - p n := by linarith only [hp_le14]
      have hω₀4 : 4 ≤ ω₀ n := le_trans (le_max_left _ _) hω₀b
      have hω₀_η : 1 / Real.sqrt η₁ ≤ ω₀ n := le_trans (le_max_right _ _) hω₀b
      have hω₀_le_log : ω₀ n ≤ Real.log (n : ℝ) := le_trans (hω₀_le_ω n) hωhi
      have hpN_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by
        have h1 := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
        have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
            = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 := by ring
        rw [hrw, hsp] at h1; exact h1
      have hσ_bin_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ) ≤ σ_bin := by
        dsimp only [σ_bin]; rw [Real.le_sqrt (by positivity) (by positivity)]
        have h1 := mul_le_mul hpN_ge h1p (by norm_num) (by positivity)
        have hsp : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
        have hrw1 : p n * (N : ℝ) * (1 - p n) = p n * (1 - p n) * (N : ℝ) := by ring
        have hrw2 : ((1 / 4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2
            = (1 / 16 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by rw [mul_pow, mul_pow, hsp]; ring
        rw [hrw1] at h1; rw [hrw2]
        nlinarith only [h1, show (0 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 by positivity]
      have hσ_bin_20 : 20 ≤ σ_bin := by
        have h23 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        nlinarith only [hσ_bin_ge, h23, hlogn12]
      have hσ_bin_pos : 0 < σ_bin := by linarith only [hσ_bin_20]
      have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
      -- Locate `k_eq n ≥ n^{1/3}` so `F_bal ≤ N / 8`!
      have hm1 : 1 ≤ m := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ p n * (N : ℝ) by
        have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        norm_num; nlinarith only [hpN_ge, h43, hlogn12])
      have hm_le : m ≤ N := Nat.floor_le_of_le (by nlinarith only [hp_le14, hN_pos])
      have hm_lt : m < N := by
        have h1 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
        exact_mod_cast (show (m : ℝ) < (N : ℝ) by linarith only [h1, hN_pos])
      have hm_win : |(m : ℝ) - p n * (N : ℝ)| ≤ ω n * σ_bin := by
        have h1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))], by linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]⟩
        nlinarith only [h1, hσ_bin_20, hω4]
      have hMhi_m : m ≤ M_plus n (p n) (ω n) := by
        unfold M_plus
        exact le_min (by exact_mod_cast le_trans (show (m : ℝ) ≤ p n * (N : ℝ) + ω n * σ_bin by linarith only [(abs_le.mp hm_win).2]) (Nat.le_ceil _)) hm_le
      have hKeq_m_le := K_eq_gnm_monotone_m (by omega) hMhi_m (min_le_right _ _) hη1
      have hpm_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) / (N : ℝ) := by
        have h1 : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
        have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        rw [le_div_iff₀ hN_pos]; nlinarith only [h1, hpN_ge, h43, hlogn12, hplo, hN_pos]
      have hpm_hi3 : (m : ℝ) / (N : ℝ) ≤ 3 / Real.log (n : ℝ) := by
        have h1 : (m : ℝ) / (N : ℝ) ≤ p n := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
        exact le_trans h1 (le_trans hp_le2 (div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le))
      have hloc_m := threshold_qs_sharp_location hn hm1 hm_lt hlogn12 hn001 hpm_lo hpm_hi3
        (one_div_le_one_div_of_le (by linarith only [hω4]) hωhi) hη1
      dsimp only at hloc_m
      have hkeq_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k_eq n : ℝ) :=
        le_trans hloc_m.1 (by exact_mod_cast (show K_gnm n m (1 / ω n) ≤ k_eq n by have := hloc_m.2.2.1; omega))
      have hkeq1 : 1 ≤ k_eq n := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        exact_mod_cast le_trans h1 hkeq_n13
      have hkeq_pos : (0 : ℝ) < (k_eq n : ℝ) := Nat.cast_pos.mpr hkeq1
      have hFbal_N8 : (F_bal : ℝ) ≤ (N : ℝ) / 8 := by
        have h1 := equitableMonoPairs_le_ns_half (n := n) hkeq1
        have hkeq64 : (64 : ℝ) ≤ (k_eq n : ℝ) := by
          have ha : (64 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
            le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
          linarith only [ha, hkeq_n13]
        have h2 : (n : ℝ) / (k_eq n : ℝ) ≤ (n : ℝ) / 64 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hkeq64
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [h1, h2, hN_ge, hnR]
      have hFbal_le_N : F_bal ≤ N := by exact_mod_cast (show (F_bal : ℝ) ≤ (N : ℝ) by linarith only [hFbal_N8, hN_pos])
      set N_eq := N - F_bal
      have hNeq_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ (N_eq : ℝ) := by
        dsimp only [N_eq]; rw [Nat.cast_sub hFbal_le_N]; linarith only [hFbal_N8]
      have hNeq_pos : (0 : ℝ) < (N_eq : ℝ) := lt_of_lt_of_le (by positivity) hNeq_ge
      set p_eq : ℝ := p n * (N : ℝ) / (N_eq : ℝ)
      have hpeq_pos : 0 < p_eq := div_pos (mul_pos hp_pos hN_pos) hNeq_pos
      have hpeq_eq : p_eq * (N_eq : ℝ) = p n * (N : ℝ) := div_mul_cancel₀ _ hNeq_pos.ne'
      have hpeq_ge_p : p n ≤ p_eq := by
        dsimp only [p_eq]; rw [le_div_iff₀ hNeq_pos]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le N F_bal) hp_pos.le
      have hpeq_13 : p_eq ≤ 1 / 3 := by
        dsimp only [p_eq]; rw [div_le_iff₀ hNeq_pos]; nlinarith only [hNeq_ge, hp_le14, hN_pos]
      have hcard_eq_pos : 0 < (equitableColorings n (k_eq n)).card := by
        have hmul := card_equitableColorings_mul_factorial (n := n) (k := k_eq n) hkeq1
        by_contra h0; push Not at h0
        rw [Nat.le_zero.mp h0, zero_mul, zero_mul, zero_mul, zero_mul] at hmul
        exact (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos n)).ne' hmul.symm
      have hcard_eq_posR : (0 : ℝ) < ((equitableColorings n (k_eq n)).card : ℝ) := Nat.cast_pos.mpr hcard_eq_pos
      -- Note that for EVERY `σ ∈ equitableColorings n (k_eq n)`, `(monoEdges σ).card = F_bal` and `pPlant (p n) σ = p_eq`!
      have hF_const : ∀ σ ∈ equitableColorings n (k_eq n), (monoEdges σ).card = F_bal ∧ pPlant (p n) σ = p_eq := by
        intro σ hσ
        have hF : (monoEdges σ).card = F_bal := card_monoEdges_of_equitable hkeq1 hσ
        exact ⟨hF, by unfold pPlant; dsimp only [p_eq, N_eq, N]; rw [hF]⟩
      -- Split `tvDist` over `W₀` vs `¬ W₀`:
      have htv_nn : 0 ≤ tvDist (plantedEqMatchGnpWeight n (k_eq n) (p n)) (gnpWeight n (p n)) := tvDist_nonneg _ _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg htv_nn]
      set W₀ : ℕ → Prop := fun M => |(M : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * σ_bin
      have hpart_tv : tvDist (plantedEqMatchGnpWeight n (k_eq n) (p n)) (gnpWeight n (p n))
          = (1 / 2 : ℝ) * ∑ M ∈ Finset.range (N + 1),
              ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G| := by
        unfold tvDist; congr 1
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext G; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, graphsWithEdges,
            Finset.mem_filter, true_and, true_iff]
          exact ⟨G.edgeFinset.card, Nat.lt_succ_of_le (card_edgeFinset_le_choose_two G), rfl⟩
        · intro M₁ _ M₂ _ hne
          change Disjoint (graphsWithEdges n M₁) (graphsWithEdges n M₂)
          rw [Finset.disjoint_left]; intro G h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsplit_W := (Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) W₀
        (fun M => ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G|)).symm
      -- Outside `W₀`: ≤ 2 / (ω₀ n)² ≤ 2 * η₁!
      have hout_le : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
            ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G| ≤ 2 * η₁ := by
        have hμ_nn : ∀ G, 0 ≤ plantedEqMatchGnpWeight n (k_eq n) (p n) G := fun G => by
          unfold plantedEqMatchGnpWeight
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ hσ => ?_)
          unfold plantedKernelGnp; split_ifs
          · rw [(hF_const σ hσ).2]
            have h1m : 0 ≤ 1 - p_eq := by linarith only [hpeq_13]
            exact mul_nonneg (pow_nonneg hpeq_pos.le _) (pow_nonneg h1m _)
          · exact le_rfl
        have htri_sum : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G|
            ≤ (∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, plantedEqMatchGnpWeight n (k_eq n) (p n) G)
              + (∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun M _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun G _ => ?_
          have h1 := abs_sub (plantedEqMatchGnpWeight n (k_eq n) (p n) G) (gnpWeight n (p n) G)
          rw [abs_of_nonneg (hμ_nn G), abs_of_nonneg (gnpWeight_nonneg hp_pos.le (by linarith only [hp_le14]) G)] at h1
          exact h1
        have h1ω2 : 1 / (ω₀ n) ^ 2 ≤ η₁ := by
          rw [div_le_iff₀ (sq_pos_of_pos (by linarith only [hω₀4]))]
          have h1 := pow_le_pow_left₀ (by positivity) hω₀_η 2
          rw [div_pow, one_pow, Real.sq_sqrt hη₁_pos.le, div_le_iff₀ hη₁_pos] at h1; linarith only [h1]
        have hout_N : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G ≤ 1 / (ω₀ n) ^ 2 := by
          have h1 : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G
              ≤ ∑ M ∈ Finset.range (N + 1),
                  (if ω₀ n * σ_bin ≤ |(M : ℝ) - p n * (N : ℝ)| then
                    ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)
                  else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun M hM => ?_
            have heq : ∑ G ∈ graphsWithEdges n M, gnpWeight n (p n) G
                = ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M) := by
              have := gnpProb_edgeCard_eq (n := n) (p := p n) M; unfold gnpProb at this; dsimp only [N]
              convert this using 1; congr 1; ext G; simp [graphsWithEdges]
            rw [heq]
            by_cases hW : W₀ M
            · simp only [hW, not_true_eq_false, ite_false]
              split_ifs
              · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_pos.le _)) (pow_nonneg (by linarith only [hp_le14]) _)
              · exact le_rfl
            · have hge : ω₀ n * σ_bin ≤ |(M : ℝ) - p n * (N : ℝ)| := le_of_lt (not_le.mp hW)
              simp only [hW, not_false_eq_true, ite_true, hge, le_rfl]
          have hch := bin_chebyshev_ge (N' := N) hp_pos.le (by linarith only [hp_le14]) (mul_pos (by linarith only [hω₀4]) hσ_bin_pos)
          have hrw : p n * (1 - p n) * (N : ℝ) / (ω₀ n * σ_bin) ^ 2 = 1 / (ω₀ n) ^ 2 := by
            rw [mul_pow, show σ_bin ^ 2 = p n * (1 - p n) * (N : ℝ) from Real.sq_sqrt (by positivity)]
            field_simp [(show p n * (1 - p n) * (N : ℝ) ≠ 0 by positivity), (show ω₀ n ≠ 0 by linarith only [hω₀4])]
          linarith only [h1, hch, hrw]
        have hout_P : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
              ∑ G ∈ graphsWithEdges n M, plantedEqMatchGnpWeight n (k_eq n) (p n) G ≤ 1 / (ω₀ n) ^ 2 := by
          have hslice : ∀ M ≤ N, ∑ G ∈ graphsWithEdges n M, plantedEqMatchGnpWeight n (k_eq n) (p n) G
              = ((N_eq.choose M : ℕ) : ℝ) * p_eq ^ M * (1 - p_eq) ^ (N_eq - M) := by
            intro M hM_le
            unfold plantedEqMatchGnpWeight
            rw [← Finset.mul_sum, Finset.sum_comm]
            have hcongr : ∑ σ ∈ equitableColorings n (k_eq n), ∑ G ∈ graphsWithEdges n M, plantedKernelGnp (pPlant (p n) σ) σ G
                = ∑ _σ ∈ equitableColorings n (k_eq n), ((N_eq.choose M : ℕ) : ℝ) * p_eq ^ M * (1 - p_eq) ^ (N_eq - M) := by
              refine Finset.sum_congr rfl fun σ hσ => ?_
              rw [sum_plantedKernelGnp_edgeCard hM_le, (hF_const σ hσ).1, (hF_const σ hσ).2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hcard_eq_posR.ne', one_mul]
          have h1 : ∑ M ∈ (Finset.range (N + 1)).filter (fun M => ¬ W₀ M),
                ∑ G ∈ graphsWithEdges n M, plantedEqMatchGnpWeight n (k_eq n) (p n) G
              ≤ ∑ M ∈ Finset.range (N_eq + 1),
                  (if ω₀ n * σ_bin ≤ |(M : ℝ) - p_eq * (N_eq : ℝ)| then
                    ((N_eq.choose M : ℕ) : ℝ) * p_eq ^ M * (1 - p_eq) ^ (N_eq - M)
                  else 0) := by
            rw [Finset.sum_filter]
            have hsub_rng : Finset.range (N_eq + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
            rw [← Finset.sum_subset hsub_rng]
            · refine Finset.sum_le_sum fun M hM => ?_
              have hM_le : M ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)) (Nat.sub_le _ _)
              rw [hslice M hM_le, hpeq_eq]
              by_cases hW : W₀ M
              · simp only [hW, not_true_eq_false, ite_false]
                split_ifs
                · have h1m : 0 ≤ 1 - p_eq := by linarith only [hpeq_13]
                  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpeq_pos.le _)) (pow_nonneg h1m _)
                · exact le_rfl
              · have hge : ω₀ n * σ_bin ≤ |(M : ℝ) - p n * (N : ℝ)| := le_of_lt (not_le.mp hW)
                simp only [hW, not_false_eq_true, ite_true, hge, le_rfl]
            · intro M hM hnot
              have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
              have hM_gt : N_eq < M := by rw [Finset.mem_range] at hnot; omega
              by_cases hW : W₀ M
              · simp only [hW, not_true_eq_false, ite_false]
              · simp only [hW, not_false_eq_true, ite_true, hslice M hM_le, Nat.choose_eq_zero_of_lt hM_gt, Nat.cast_zero, zero_mul]
          have hch := bin_chebyshev_ge (N' := N_eq) hpeq_pos.le (by linarith only [hpeq_13]) (mul_pos (by linarith only [hω₀4]) hσ_bin_pos)
          have hvar_le : p_eq * (1 - p_eq) * (N_eq : ℝ) ≤ p n * (1 - p n) * (N : ℝ) := by
            have hl : p_eq * (1 - p_eq) * (N_eq : ℝ) = (p n * (N : ℝ)) * (1 - p_eq) := by
              rw [show p_eq * (1 - p_eq) * (N_eq : ℝ) = (p_eq * (N_eq : ℝ)) * (1 - p_eq) by ring, hpeq_eq]
            have hr : p n * (1 - p n) * (N : ℝ) = (p n * (N : ℝ)) * (1 - p n) := by ring
            rw [hl, hr]; exact mul_le_mul_of_nonneg_left (by linarith only [hpeq_ge_p]) (by positivity)
          have hrw : p n * (1 - p n) * (N : ℝ) / (ω₀ n * σ_bin) ^ 2 = 1 / (ω₀ n) ^ 2 := by
            rw [mul_pow, show σ_bin ^ 2 = p n * (1 - p n) * (N : ℝ) from Real.sq_sqrt (by positivity)]
            field_simp [(show p n * (1 - p n) * (N : ℝ) ≠ 0 by positivity), (show ω₀ n ≠ 0 by linarith only [hω₀4])]
          exact le_trans h1 (le_trans hch (le_trans (div_le_div_of_nonneg_right hvar_le (sq_nonneg _)) (le_of_eq hrw)))
        linarith only [htri_sum, hout_P, hout_N, h1ω2]
      -- Inside `W₀`: exact factorization `plantedEqMatchGnpWeight G = Bin(N_eq, p_eq, M) * plantedEqGnmWeight n M (k_eq n) G`!
      have hR_sm : ω₀ n * σ_bin ≤ (1 / 8 : ℝ) * (p n * (N : ℝ)) := by
        have hsq : σ_bin ≤ Real.sqrt (p n * (N : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
        have hroot : 8 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          have h43 : (256 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
            le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
          nlinarith only [hpN_ge, h43, sq_nonneg (Real.log (n : ℝ))]
        have ha := mul_le_mul hω₀_le_log hsq hσ_bin_pos.le hlogn_pos.le
        have hb := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 8 : ℝ) * Real.sqrt (p n * (N : ℝ)) by linarith only [hroot]) (Real.sqrt_nonneg (p n * (N : ℝ)))
        rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hb
        linarith only [ha, hb]
      have hN_200 : 200 ≤ N := by
        have : (200 : ℝ) ≤ (N : ℝ) := by
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hN_ge, hnR]
        exact_mod_cast this
      have hin_per_M : ∀ M ∈ (Finset.range (N + 1)).filter W₀,
          ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G|
            ≤ (6 * η₁) * (((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)) := by
        intro M hM_mem
        have hM_le : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hM_mem).1)
        have hMW₀ : |(M : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * σ_bin := (Finset.mem_filter.mp hM_mem).2
        have hMW : |(M : ℝ) - p n * (N : ℝ)| ≤ ω n * σ_bin :=
          le_trans hMW₀ (mul_le_mul_of_nonneg_right (hω₀_le_ω n) hσ_bin_pos.le)
        set BinN : ℝ := ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M)
        set BinEq : ℝ := ((N_eq.choose M : ℕ) : ℝ) * p_eq ^ M * (1 - p_eq) ^ (N_eq - M)
        have hclt_r := binomial_ratio_local_clt_close (N := N) (F := F_bal) (M := M)
          (p := p n) (R := ω₀ n) hN_200 hp_pos hp_le14 hFbal_N8 (by linarith only [hω₀4]) hσ_bin_20 hMW₀ hR_sm
        dsimp only at hclt_r
        have hclt_le : 400 * (ω₀ n) ^ 3 / σ_bin + 4 * (ω₀ n) ^ 2 * p n * ((F_bal : ℝ) / (N : ℝ))
            + 4 * p n * ((F_bal : ℝ) / (N : ℝ)) ≤ η₁ := by
          have h1 : 400 * (ω₀ n) ^ 3 / σ_bin ≤ η₁ / 3 := by
            have hσ_lo : (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ σ_bin := by
              have h23 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
              have hpos13 : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
              have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn12]
              have hm1 := mul_le_mul h23 hlog1 zero_le_one (Real.rpow_pos_of_pos hn_pos _).le
              rw [mul_one] at hm1
              linarith only [hσ_bin_ge, mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
            have ha := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hω₀4]) hω₀_le_log 3) (by norm_num : (0 : ℝ) ≤ 400))
              (by positivity : 0 < (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) hσ_lo
            have hrw : 400 * (Real.log (n : ℝ)) ^ 3 / ((1 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))
                = 1600 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) := by ring
            have hfrac_nn : 0 ≤ (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
            linarith only [ha, hrw, hclt, hfrac_nn,
              show 1600 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) = 1600 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ)) by ring,
              show 10000 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ) = 10000 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 3 : ℝ)) by ring]
          have hFN1 : (F_bal : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith only [hFbal_N8, hN_pos])
          have hp2 : p n ≤ 2 / Real.log (n : ℝ) := hp_le2
          have h2 : 4 * (ω₀ n) ^ 2 * p n * ((F_bal : ℝ) / (N : ℝ)) ≤ η₁ / 3 := by
            have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hp2 (show 0 ≤ 4 * (ω₀ n) ^ 2 by positivity)) hFN1 (by positivity) (by positivity)
            rw [mul_one, show 4 * (ω₀ n) ^ 2 * (2 / Real.log (n : ℝ)) = 8 * (ω₀ n) ^ 2 / Real.log (n : ℝ) by ring] at hprod
            have hnn1 : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
            have hnn2 : 0 ≤ (ω₀ n) ^ 2 / Real.log (n : ℝ) := by positivity
            linarith only [hprod, herr, hnn1, hnn2,
              show 100 * ω₀ n / Real.log (n : ℝ) = 100 * (ω₀ n / Real.log (n : ℝ)) by ring,
              show 100 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 100 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring,
              show 8 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 8 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring]
          have h3 : 4 * p n * ((F_bal : ℝ) / (N : ℝ)) ≤ η₁ / 3 := by
            have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 4)) hFN1 (by positivity) (by positivity)
            rw [mul_one, show 4 * (2 / Real.log (n : ℝ)) = 8 / Real.log (n : ℝ) by ring] at hprod
            have h4 : 8 / Real.log (n : ℝ) ≤ 8 * ω₀ n / Real.log (n : ℝ) := by
              have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ω₀ n by linarith only [hω₀4]) (show 0 ≤ 8 / Real.log (n : ℝ) by positivity)
              linarith only [this, show ω₀ n * (8 / Real.log (n : ℝ)) = 8 * ω₀ n / Real.log (n : ℝ) by ring]
            have hnn1 : 0 ≤ ω₀ n / Real.log (n : ℝ) := by positivity
            have hnn2 : 0 ≤ (ω₀ n) ^ 2 / Real.log (n : ℝ) := by positivity
            linarith only [hprod, h4, herr, hnn1, hnn2,
              show 100 * ω₀ n / Real.log (n : ℝ) = 100 * (ω₀ n / Real.log (n : ℝ)) by ring,
              show 100 * (ω₀ n) ^ 2 / Real.log (n : ℝ) = 100 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) by ring,
              show 8 * ω₀ n / Real.log (n : ℝ) = 8 * (ω₀ n / Real.log (n : ℝ)) by ring]
          linarith only [h1, h2, h3]
        have hBin_diff : |BinEq - BinN| ≤ (2 * η₁) * BinN := by
          have hlo : Real.exp (-η₁) * BinN ≤ BinEq := by
            have h1 := Real.exp_le_exp.mpr (show -η₁ ≤ Real.log (BinEq / BinN) by linarith only [(abs_le.mp hclt_r.2.2).1, hclt_le])
            rw [Real.exp_log (div_pos hclt_r.2.1 hclt_r.1)] at h1
            exact (le_div_iff₀ hclt_r.1).mp h1
          have hhi : BinEq ≤ Real.exp η₁ * BinN := by
            have h1 := Real.exp_le_exp.mpr (show Real.log (BinEq / BinN) ≤ η₁ by linarith only [(abs_le.mp hclt_r.2.2).2, hclt_le])
            rw [Real.exp_log (div_pos hclt_r.2.1 hclt_r.1)] at h1
            exact (div_le_iff₀ hclt_r.1).mp h1
          have hη_sm : η₁ ≤ 1 / 4 := le_trans (min_le_right _ _) (by norm_num)
          have hexp_lo : 1 - 2 * η₁ ≤ Real.exp (-η₁) := by linarith [Real.add_one_le_exp (-η₁), hη₁_pos]
          have hexp_hi : Real.exp η₁ ≤ 1 + 2 * η₁ := by
            have h2 : Real.exp η₁ ≤ 1 / (1 - η₁) := by
              rw [le_div_iff₀ (by linarith only [hη_sm])]
              have ha := mul_le_mul_of_nonneg_left (show 1 - η₁ ≤ (Real.exp η₁)⁻¹ by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-η₁)]) (Real.exp_pos η₁).le
              rwa [mul_inv_cancel₀ (Real.exp_pos η₁).ne'] at ha
            have h3 : 1 / (1 - η₁) ≤ 1 + 2 * η₁ := by rw [div_le_iff₀ (by linarith only [hη_sm])]; nlinarith only [hη_sm, hη₁_pos]
            exact le_trans h2 h3
          rw [abs_le]; constructor <;> nlinarith only [hlo, hhi, hexp_lo, hexp_hi, hclt_r.1]
        -- Show `M ≤ N_eq` so `C(N_eq, M) > 0` and `plantedEqMatchGnpWeight G = BinEq * plantedEqGnmWeight n M (k_eq n) G`!
        have hM_le_Neq : M ≤ N_eq := by
          have h1 : (M : ℝ) ≤ (9 / 8 : ℝ) * (p n * (N : ℝ)) := by linarith only [(abs_le.mp hMW₀).2, hR_sm]
          have h2 : (M : ℝ) ≤ (N_eq : ℝ) := by nlinarith only [h1, hp_le14, hNeq_ge, hN_pos]
          exact_mod_cast h2
        have hch_eq_pos : (0 : ℝ) < ((N_eq.choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_le_Neq)
        have hEeq_M_pos : 0 < gnmExp n M (fun H => (coloringSubsetCount (equitableColorings n (k_eq n)) H : ℝ)) := by
          have h1 := (Z_eq_and_all_gnm_pos (n := n) (m := M) (k := k_eq n) hkeq1 (by omega)).1
          rw [Z_eq_gnm_eq_div_factorial] at h1
          exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp h1
        have hfac_G : ∀ G ∈ graphsWithEdges n M,
            plantedEqMatchGnpWeight n (k_eq n) (p n) G = BinEq * plantedEqGnmWeight n M (k_eq n) G := by
          intro G hG
          have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
          unfold plantedEqMatchGnpWeight plantedEqGnmWeight plantedGnmWeight
          have hsub_eq : ∑ σ : Fin n → Fin (k_eq n), plantedPriorWeight M (equitableColorings n (k_eq n)) σ * plantedKernelGnm M σ G
              = ∑ σ ∈ equitableColorings n (k_eq n), plantedPriorWeight M (equitableColorings n (k_eq n)) σ * plantedKernelGnm M σ G := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => by unfold plantedPriorWeight; simp [hnot]
          rw [hsub_eq, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          have hpr_const : plantedPriorWeight M (equitableColorings n (k_eq n)) σ = 1 / ((equitableColorings n (k_eq n)).card : ℝ) := by
            unfold plantedPriorWeight; simp only [hσ, ite_true]
            have hsum : ∑ τ ∈ equitableColorings n (k_eq n), (((N - (monoEdges τ).card).choose M : ℕ) : ℝ)
                = ((equitableColorings n (k_eq n)).card : ℝ) * ((N_eq.choose M : ℕ) : ℝ) := by
              have hc' : ∑ τ ∈ equitableColorings n (k_eq n), (((N - (monoEdges τ).card).choose M : ℕ) : ℝ)
                  = ∑ _τ ∈ equitableColorings n (k_eq n), ((N_eq.choose M : ℕ) : ℝ) :=
                Finset.sum_congr rfl fun τ hτ => by rw [(hF_const τ hτ).1]
              rw [hc', Finset.sum_const, nsmul_eq_mul]
            rw [hsum, (hF_const σ hσ).1]
            have hch_ne : (((N_eq.choose M : ℕ) : ℝ)) ≠ 0 := hch_eq_pos.ne'
            dsimp only [N_eq, N] at hch_ne ⊢; field_simp [hch_ne, hcard_eq_posR.ne']
          rw [hpr_const]
          unfold plantedKernelGnp plantedKernelGnm
          simp only [hc, true_and, (hF_const σ hσ).1, (hF_const σ hσ).2]
          split_ifs
          · have hch_ne : (((N_eq.choose M : ℕ) : ℝ)) ≠ 0 := hch_eq_pos.ne'
            dsimp only [BinEq, N_eq, N] at hch_ne ⊢; field_simp [hch_ne, hcard_eq_posR.ne']
          · simp
        have hgnp_eq_Bin : ∀ G ∈ graphsWithEdges n M, gnpWeight n (p n) G = BinN * gnmUnifWeight n M G := by
          intro G hG
          have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
          unfold gnpWeight gnmUnifWeight; simp only [hc, ite_true]
          have hch : (((N.choose M : ℕ) : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hM_le)).ne'
          dsimp only [BinN, N] at hch ⊢; field_simp [hch]
        have hM_ab := abs_le.mp hMW
        have hMlo_M : M_minus n (p n) (ω n) ≤ M := by
          unfold M_minus
          by_cases hneg : p n * (N : ℝ) - ω n * σ_bin ≤ 0
          · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
          · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
        have hMhi_M : M ≤ M_plus n (p n) (ω n) := by
          unfold M_plus
          exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (N : ℝ) + ω n * σ_bin by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
        have hK1_M := K_eq_gnm_monotone_m (by omega) hMlo_M hM_le hη1
        have hK2_M := K_eq_gnm_monotone_m (by omega) hMhi_M (min_le_right _ _) hη1
        have htv_eq_M : tvDist (plantedEqGnmWeight n M (k_eq n)) (gnmUnifWeight n M) ≤ η₁ :=
          (hqp M hM_le hMW).1 (k_eq n) (by omega)
            (le_trans hkh (mul_le_mul_of_nonneg_left (by exact_mod_cast hK1_M) hc_pos.le))
        have htri_M : ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G|
            ≤ (∑ G ∈ graphsWithEdges n M, |BinEq - BinN| * plantedEqGnmWeight n M (k_eq n) G)
              + (∑ G ∈ graphsWithEdges n M, BinN * |plantedEqGnmWeight n M (k_eq n) G - gnmUnifWeight n M G|) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun G hG => ?_
          rw [hfac_G G hG, hgnp_eq_Bin G hG]
          have hpeq_nn : 0 ≤ plantedEqGnmWeight n M (k_eq n) G := by
            unfold plantedEqGnmWeight plantedGnmWeight
            refine Finset.sum_nonneg fun σ _ => mul_nonneg (by unfold plantedPriorWeight; split_ifs <;> positivity)
              (by unfold plantedKernelGnm; split_ifs <;> positivity)
          have h1 := abs_sub_le (BinEq * plantedEqGnmWeight n M (k_eq n) G) (BinN * plantedEqGnmWeight n M (k_eq n) G) (BinN * gnmUnifWeight n M G)
          rw [← sub_mul, abs_mul, abs_of_nonneg hpeq_nn, ← mul_sub, abs_mul, abs_of_nonneg hclt_r.1.le] at h1
          exact h1
        have hsum_eq1 : ∑ G ∈ graphsWithEdges n M, plantedEqGnmWeight n M (k_eq n) G = 1 := by
          unfold plantedEqGnmWeight
          rw [← sum_plantedGnmWeight hM_le (equitableColorings n (k_eq n)) hEeq_M_pos]
          refine Finset.sum_subset (Finset.subset_univ _) fun G _ hnot => ?_
          have hne : G.edgeFinset.card ≠ M := fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          rw [plantedGnmWeight_eq_radon_nikodym hM_le _ hEeq_M_pos G]; unfold gnmUnifWeight; simp [hne]
        have hterm1 : ∑ G ∈ graphsWithEdges n M, |BinEq - BinN| * plantedEqGnmWeight n M (k_eq n) G ≤ (2 * η₁) * BinN := by
          rw [← Finset.mul_sum, hsum_eq1, mul_one]; exact hBin_diff
        have hterm2 : ∑ G ∈ graphsWithEdges n M, BinN * |plantedEqGnmWeight n M (k_eq n) G - gnmUnifWeight n M G| ≤ (2 * η₁) * BinN := by
          rw [← Finset.mul_sum]
          have hsub_all : ∑ G ∈ graphsWithEdges n M, |plantedEqGnmWeight n M (k_eq n) G - gnmUnifWeight n M G|
              ≤ 2 * tvDist (plantedEqGnmWeight n M (k_eq n)) (gnmUnifWeight n M) := by
            unfold tvDist
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (graphsWithEdges n M))
              (fun G _ _ => abs_nonneg (plantedEqGnmWeight n M (k_eq n) G - gnmUnifWeight n M G))
            linarith only [h1]
          have h2 := mul_le_mul_of_nonneg_left (le_trans hsub_all (show 2 * tvDist (plantedEqGnmWeight n M (k_eq n)) (gnmUnifWeight n M) ≤ 2 * η₁ by linarith only [htv_eq_M])) hclt_r.1.le
          linarith only [h2, mul_comm BinN (2 * η₁)]
        linarith only [htri_M, hterm1, hterm2, show (0 : ℝ) ≤ η₁ * BinN by positivity]
      have hin_le : ∑ M ∈ (Finset.range (N + 1)).filter W₀,
            ∑ G ∈ graphsWithEdges n M, |plantedEqMatchGnpWeight n (k_eq n) (p n) G - gnpWeight n (p n) G| ≤ 6 * η₁ := by
        refine le_trans (Finset.sum_le_sum hin_per_M) ?_
        rw [← Finset.mul_sum]
        have hbin_sum1 : ∑ M ∈ (Finset.range (N + 1)).filter W₀,
              ((N.choose M : ℕ) : ℝ) * (p n) ^ M * (1 - p n) ^ (N - M) ≤ 1 := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M _ _ => by positivity) ?_
          have h := add_pow (p n) (1 - p n) N; rw [add_sub_cancel, one_pow] at h
          exact le_of_eq ((Finset.sum_congr rfl fun M _ => by ring).trans h.symm)
        nlinarith only [hbin_sum1, hη₁_pos]
      have hη₁_le : η₁ ≤ η / 16 := min_le_left _ _
      rw [hpart_tv, hsplit_W]
      linarith only [hin_le, hout_le, hη₁_le, hη]
    exact Filter.eventually_atTop.mp hall

end ChiGnpE2E
