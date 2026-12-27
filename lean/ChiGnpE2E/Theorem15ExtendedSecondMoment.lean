module

public import ChiGnpE2E.Theorem15ExtendedRegionII
import Mathlib.Tactic

/-!
# Theorem 1.5 Extended `k`-Window Master Single-Scale Second-Moment Engine (Prop. 7.1)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Closes Paper 13 v3 Proposition 7.1 at every single `(n, M, k)` in the extended colour window
`[K(n, M, 1/ω) + 1, c_n K(n, M, 1/ω)]` (for tame/all colourings) and
`[K_eq(n, M, 1/ω) + 1, c_n K_eq(n, M, 1/ω)]` (for equitable colourings), whenever
`n^{-2/3} (log n)^2 / 2 ≤ p_M ≤ 1 / (10^6 * log n)`, `1 ≤ c_val ≤ log n / 1000`, and
`c_val * √(p_M * log n) ≤ 1 / 10^6`:
- `extended_subset_second_moment_subcase_ii`: unified Subcase (ii) (`2 log k - q_M s > p_M^{1/4}`)
  second-moment closure for any `tameColorings n k t_A L2_A` sandwiching `equitableColorings n k`
  and `tameColorings n k t_cap L2_cap`, combining `extended_Z_eq_stirling_lower`,
  `extended_lifted_margin_bounds_small`, `extended_regionII_oriented_sum_lifted`,
  `engine2_regionI_single` / `extended_generic_engine1_regionI_single`, and
  `extended_regionIII_profile_avg_engine2` / `extended_regionIII_profile_avg_engine1`.
- `extended_second_moment_single`: master single-scale extended second-moment + tame-mass theorem
  for `Z_tame` / `Z_all` across `[K + 1, c_val * K]` (splitting at `2 log k - q_M s ≤ p_M^{1/4}`).
- `extended_eq_second_moment_single`: master single-scale extended second-moment theorem for `Z_eq`
  across `[K_eq + 1, c_val * K_eq]` (splitting at `2 log k - q_M s ≤ p_M^{1/4}`).
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical BigOperators

/-! ### Part 1: Unified Subcase (ii) Second-Moment Engine (`2 log k - q_M s > p_M^{1/4}`) -/

set_option maxHeartbeats 1200000 in
/-- **Unified Subcase (ii) Extended-Window Second-Moment Engine (`2 * log k - q_M * s > p_M^{1/4}`):**
Works simultaneously for `A = tameColorings n k t_cap L2_cap` AND `A = equitableColorings n k`
across BOTH Engine 1 (`p_M ≤ n^{-0.145}`) and Engine 2 (`p_M > n^{-0.145}`)! -/
theorem extended_subset_second_moment_subcase_ii
    {n M k : ℕ} {t_A L2_A c_val : ℝ}
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hc1 : 1 ≤ c_val) (hc_hi : c_val ≤ Real.log (n : ℝ) / 1000)
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)))
    (hc_p_sm : c_val * Real.sqrt (((M : ℝ) / (n.choose 2 : ℝ)) * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 6)
    (hqs_lo : (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val
      ≤ (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (hgap_lo : ((M : ℝ) / (n.choose 2 : ℝ)) ^ (1 / 4 : ℝ)
      < 2 * Real.log (k : ℝ) - (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (_htA_nn : 0 ≤ t_A)
    (htA_le : t_A ≤ Real.sqrt ((9 / 4 : ℝ) * Real.log (k : ℝ) / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))))
    (heq_sub : equitableColorings n k ⊆ tameColorings n k t_A L2_A)
    (hA_sub : tameColorings n k t_A L2_A ⊆ tameColorings n k
      (Real.sqrt ((9 / 4 : ℝ) * Real.log (k : ℝ) / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))))
      (2 * (k : ℝ) / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))))) :
    let A := tameColorings n k t_A L2_A
    0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) ∧
    gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
      / (gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
      ≤ 1 + 3 / Real.log (n : ℝ) := by
  intro A
  set N : ℕ := n.choose 2
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set t_cap : ℝ := Real.sqrt ((9 / 4 : ℝ) * Real.log (k : ℝ) / q_M)
  set L2_cap : ℝ := 2 * (k : ℝ) / q_M
  set q_star : ℝ := 2 * Real.log (k : ℝ) / s
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hc_pos : 0 < c_val := by linarith only [hc1]
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlog_rpow1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
  have hlog_rpow4 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ) :=
    le_trans hlog_rpow1 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
  have hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ) :=
    le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hpM_2log : p_M ≤ 2 / Real.log (n : ℝ) :=
    by refine le_trans hpM_hi ?_; rw [div_le_div_iff₀ (by positivity) hlogn_pos]; nlinarith only [hlogn]
  have hpM_sm : p_M ≤ 1 / (10 : ℝ) ^ 18 := by
    refine le_trans hpM_hi ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hlogn]
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hqM_le_2p : q_M ≤ 2 * p_M := by
    dsimp only [q_M]; have h := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm]); nlinarith only [h, hpM_pos, hpM_sm]
  have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_lo; rwa [Real.log_rpow hn_pos] at h
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge3, hlogn]
  have hqs_le_2logk : q_M * s ≤ 2 * Real.log (k : ℝ) := by
    have hp14 : 0 < p_M ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hpM_pos _
    linarith only [hgap_lo, hp14]
  have hqs_ge550 : 550 ≤ q_M * s := by
    have h1 : 550 ≤ (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val := by
      rw [le_div_iff₀ hc_pos]; linarith only [hc_hi]
    linarith only [h1, hqs_lo]
  have hcq_sm : c_val * Real.sqrt (q_M * Real.log (n : ℝ)) ≤ 1 / 40000 := by
    have h1 : Real.sqrt (q_M * Real.log (n : ℝ)) ≤ Real.sqrt 2 * Real.sqrt (p_M * Real.log (n : ℝ)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hqM_le_2p, hlogn_pos])
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : c_val * Real.sqrt (q_M * Real.log (n : ℝ)) ≤ 2 * (c_val * Real.sqrt (p_M * Real.log (n : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_left h1 hc_pos.le
      linarith only [hm, mul_le_mul_of_nonneg_right hsq2 (show 0 ≤ c_val * Real.sqrt (p_M * Real.log (n : ℝ)) by positivity)]
    linarith only [h2, hc_p_sm]
  have hcp_log_sm : c_val * p_M * Real.log (n : ℝ) ≤ 1 / (10 : ℝ) ^ 9 := by
    have hsr_plog : Real.sqrt (p_M * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have h := (le_div_iff₀ (show (0 : ℝ) < (10 : ℝ) ^ 6 * Real.log (n : ℝ) by positivity)).mp hpM_hi
      nlinarith only [h]
    have hm := mul_le_mul hc_p_sm hsr_plog (Real.sqrt_nonneg _) (by positivity)
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hm
    linarith only [hm]
  have hs_ge_log2 : (Real.log (n : ℝ)) ^ 2 ≤ s := by
    have h1 : (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val ≤ (2 * p_M) * s :=
      le_trans hqs_lo (mul_le_mul_of_nonneg_right hqM_le_2p hs_pos.le)
    have h2 : (55 / 100 : ℝ) * Real.log (n : ℝ) ≤ 2 * (c_val * p_M) * s := by
      have hm := mul_le_mul_of_nonneg_right h1 hc_pos.le
      rw [div_mul_cancel₀ _ hc_pos.ne'] at hm
      linarith only [hm, show 2 * p_M * s * c_val = 2 * (c_val * p_M) * s by ring]
    have h3 := mul_le_mul_of_nonneg_right h2 hlogn_pos.le
    have hrew : 2 * (c_val * p_M) * s * Real.log (n : ℝ) = 2 * (c_val * p_M * Real.log (n : ℝ)) * s := by ring
    have h4 : 2 * (c_val * p_M * Real.log (n : ℝ)) * s ≤ (2 / (10 : ℝ) ^ 9) * s :=
      mul_le_mul_of_nonneg_right (by linarith only [hcp_log_sm]) hs_pos.le
    nlinarith only [h3, hrew, h4, sq_nonneg (Real.log (n : ℝ))]
  -- Astra M5 original-margin check at `q_star = 2 * log k / s`:
  have htcap_nn : 0 ≤ t_cap := Real.sqrt_nonneg _
  have htcap_le10 : t_cap ≤ 10 * Real.sqrt (Real.log (n : ℝ) / q_M) := by
    dsimp only [t_cap]
    have h1 : (9 / 4 : ℝ) * Real.log (k : ℝ) / q_M ≤ 100 * (Real.log (n : ℝ) / q_M) := by
      rw [show (9 / 4 : ℝ) * Real.log (k : ℝ) / q_M = ((9 / 4 : ℝ) * Real.log (k : ℝ)) / q_M by ring,
          show 100 * (Real.log (n : ℝ) / q_M) = (100 * Real.log (n : ℝ)) / q_M by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hlogk_le, hlogn]) hqM_pos.le
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 100), show Real.sqrt 100 = 10 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
    exact h2
  have hqstar_tcap : q_star * t_cap ≤ 1 / 1000 := by
    have ha_l2_const : ∑ _i : Fin k, (((n / k : ℕ) : ℝ) - s) ^ 2 ≤ 2 * (k : ℝ) / q_M := by
      have hdev : |((n / k : ℕ) : ℝ) - s| ≤ 1 := by
        have hdiv : ((n / k : ℕ) : ℝ) * (k : ℝ) + ((n % k : ℕ) : ℝ) = (n : ℝ) := by
          have := Nat.div_add_mod n k; exact_mod_cast (by linarith : (n / k) * k + n % k = n)
        have hrem : (0 : ℝ) ≤ ((n % k : ℕ) : ℝ) ∧ ((n % k : ℕ) : ℝ) < (k : ℝ) :=
          ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt n hk1⟩
        have hdiff : ((n / k : ℕ) : ℝ) - s = -(((n % k : ℕ) : ℝ) / (k : ℝ)) := by
          dsimp only [s]; field_simp [hk_pos.ne']; linarith only [hdiv]
        rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hrem.1 hk_pos.le)]
        exact (div_le_one hk_pos).mpr hrem.2.le
      have hsq1 : (((n / k : ℕ) : ℝ) - s) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hdev 2; rwa [sq_abs, one_pow] at this
      have hsum : ∑ _i : Fin k, (((n / k : ℕ) : ℝ) - s) ^ 2 ≤ (k : ℝ) := by
        calc _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun _ _ => hsq1
          _ = (k : ℝ) := by simp
      have hq1 : q_M ≤ 1 := by linarith only [hqM_le_2p, hpM_sm]
      exact le_trans hsum ((le_div_iff₀ hqM_pos).mpr (by nlinarith only [hq1, hk_pos]))
    have hdummy := extended_lifted_margin_bounds_small (n := n) (k := k) (q_M := q_M) (t_cap := t_cap) (c_val := c_val)
      (by omega) hk1 hkn hqM_pos hc_pos (by linarith only [hlogn])
      (by
        have hpos : 0 ≤ Real.log (n : ℝ) / c_val := by positivity
        linarith only [hqs_lo, hpos, show (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val = (55 / 100 : ℝ) * (Real.log (n : ℝ) / c_val) by ring,
          show (1 / 2 : ℝ) * Real.log (n : ℝ) / c_val = (1 / 2 : ℝ) * (Real.log (n : ℝ) / c_val) by ring])
      hcq_sm htcap_le10 (fun _ => n / k) ha_l2_const
    exact hdummy.1
  have hqtcap_le : q_M * t_cap / 2 ≤ 1 / 100 := by
    have hq_le : q_M ≤ q_star := (le_div_iff₀ hs_pos).mpr hqs_le_2logk
    have := mul_le_mul_of_nonneg_right hq_le htcap_nn
    linarith only [this, hqstar_tcap]
  have htcap_sq : t_cap ^ 2 ≤ 3 * Real.log (n : ℝ) * s := by
    dsimp only [t_cap]; rw [Real.sq_sqrt (by positivity), div_le_iff₀ hqM_pos]
    have hrew : 3 * Real.log (n : ℝ) * s * q_M = 3 * Real.log (n : ℝ) * (q_M * s) := by ring
    rw [hrew]; nlinarith only [hlogk_le, hqs_ge550, hlogn]
  have htcap_ge1 : 1 ≤ t_cap := by
    dsimp only [t_cap]; rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, one_le_div hqM_pos]
    have hq1 : q_M ≤ 1 := by linarith only [hqM_le_2p, hpM_sm]
    linarith only [hq1, hlogk_ge3, hlogn]
  have htcap_s100k : t_cap ≤ s / 100000 := by
    have hqs_star : q_star * s = 2 * Real.log (k : ℝ) := div_mul_cancel₀ _ hs_pos.ne'
    have hqstar_pos : 0 < q_star := div_pos (by positivity) hs_pos
    exact (mul_le_mul_iff_right₀ hqstar_pos).mp (by nlinarith only [hqstar_tcap, hqs_star, hlogk_ge3, hlogn])
  -- 1. First-moment lower bound via `extended_Z_eq_stirling_lower` + `equitableColorings n k ⊆ A`!
  have hp14_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) ≤ p_M ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hpM_lo (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2) ^ (1 / 4 : ℝ)
        = (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast (Real.log (n : ℝ)) 2, ← Real.rpow_mul hlogn_pos.le]
      norm_num
    have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
      have h4 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at h4
    rw [h2] at h1
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf (by positivity)) (by positivity)) h1
  have hp14_n : (1 / 2 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ) ≤ p_M ^ (1 / 4 : ℝ) * (n : ℝ) := by
    have hlog12 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith only [hlogn]) (by norm_num)
    have h1 : (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ p_M ^ (1 / 4 : ℝ) := by
      nlinarith only [hp14_ge, hlog12, Real.rpow_pos_of_pos hn_pos (-(1 / 6 : ℝ))]
    have hm := mul_le_mul_of_nonneg_right h1 hn_pos.le
    have hsp : (n : ℝ) ^ (-(1 / 6 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (5 / 6 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    linarith only [hm, hsp, show (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) * (n : ℝ) = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(1 / 6 : ℝ)) * (n : ℝ)) by ring]
  have hk_err : (k : ℝ) * (1 + Real.log (10 * (n : ℝ))) ≤ (1 / 200 : ℝ) * p_M ^ (1 / 4 : ℝ) * (n : ℝ) := by
    have hlog10n : 1 + Real.log (10 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) hn_pos.ne']
      have h10 : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
      linarith only [h10, hlogn]
    have hk_ub : (k : ℝ) ≤ 4 * c_val * p_M * (n : ℝ) / Real.log (n : ℝ) := by
      have h1 : (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val ≤ (2 * p_M) * ((n : ℝ) / (k : ℝ)) :=
        le_trans hqs_lo (mul_le_mul_of_nonneg_right hqM_le_2p hs_pos.le)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hc_pos.le) hk_pos.le
      rw [div_mul_cancel₀ _ hc_pos.ne'] at h2
      have hrew : 2 * p_M * ((n : ℝ) / (k : ℝ)) * c_val * (k : ℝ) = 2 * c_val * p_M * (n : ℝ) := by
        field_simp [hk_pos.ne']
      rw [hrew] at h2
      rw [le_div_iff₀ hlogn_pos]; nlinarith only [h2, hk_pos, hlogn_pos]
    have hm := mul_le_mul hk_ub hlog10n (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 10 * (n : ℝ) by linarith only [hn_ge1])]) (by positivity)
    have hcan : 4 * c_val * p_M * (n : ℝ) / Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) = 8 * c_val * p_M * (n : ℝ) := by
      field_simp [hlogn_pos.ne']; ring
    rw [hcan] at hm
    have hcp_le : 8 * c_val * p_M ≤ (1 / 200 : ℝ) * p_M ^ (1 / 4 : ℝ) := by
      have hsp : p_M = p_M ^ (1 / 2 : ℝ) * p_M ^ (1 / 4 : ℝ) * p_M ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hpM_pos, ← Real.rpow_add hpM_pos]; norm_num
      have hsr : p_M ^ (1 / 2 : ℝ) = Real.sqrt p_M := (Real.sqrt_eq_rpow p_M).symm
      have hsr_log : c_val * Real.sqrt p_M ≤ 1 / (10 : ℝ) ^ 6 := by
        have h1 : Real.sqrt p_M ≤ Real.sqrt (p_M * Real.log (n : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith only [hpM_pos, hlogn])
        exact le_trans (mul_le_mul_of_nonneg_left h1 hc_pos.le) hc_p_sm
      have hp14_1 : p_M ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hpM_pos.le (by linarith only [hpM_sm]) (by norm_num)
      conv_lhs => rw [hsp, hsr]
      have hprod : 8 * c_val * (Real.sqrt p_M * p_M ^ (1 / 4 : ℝ) * p_M ^ (1 / 4 : ℝ))
          = 8 * (c_val * Real.sqrt p_M) * p_M ^ (1 / 4 : ℝ) * p_M ^ (1 / 4 : ℝ) := by ring
      rw [hprod]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hsr_log, hp14_1, Real.rpow_pos_of_pos hpM_pos (1 / 4 : ℝ)]) (by positivity)
    exact le_trans hm (mul_le_mul_of_nonneg_right hcp_le hn_pos.le)
  have hs_le_n23 : s ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp only [s]; rw [div_le_iff₀ hk_pos]
    have hsp : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [mul_le_mul_of_nonneg_left hk_lo (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).le, hsp]
  have hs2_err : 4 * p_M * s ^ 2 ≤ (1 / 200 : ℝ) * p_M ^ (1 / 4 : ℝ) * (n : ℝ) := by
    have hps_le : p_M * s ≤ 2 * Real.log (n : ℝ) := by
      have h1 := le_trans (mul_le_mul_of_nonneg_right hqM_ge_p hs_pos.le) hqs_le_2logk
      linarith only [h1, hlogk_le]
    have h1 : 4 * p_M * s ^ 2 ≤ 8 * Real.log (n : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hm := mul_le_mul hps_le hs_le_n23 hs_pos.le (by positivity)
      linarith only [hm, show 4 * p_M * s ^ 2 = 4 * (p_M * s * s) by ring]
    have h2 : 8 * Real.log (n : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (1 / 400 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ) := by
      have ha := mul_le_mul_of_nonneg_right hlog_rpow1 (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).le
      have hsp1 : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 1000 + 2 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]
      have hsp2 : (n : ℝ) ^ (5 / 6 : ℝ) = (n : ℝ) ^ (5 / 6 - (1 / 1000 + 2 / 3) : ℝ) * (n : ℝ) ^ (1 / 1000 + 2 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hgap : (3200 : ℝ) ≤ (n : ℝ) ^ (5 / 6 - (1 / 1000 + 2 / 3) : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      nlinarith only [ha, hsp1, hsp2, hgap, Real.rpow_pos_of_pos hn_pos (1 / 1000 + 2 / 3 : ℝ)]
    linarith only [h1, h2, hp14_n]
  have hZeq_lo : Real.exp ((49 / 100 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ)) ≤ Z_eq_gnm n M k :=
    extended_Z_eq_stirling_lower hn (by omega) hkn hM1 hM_lt hlogn (by linarith only [hpM_sm]) hgap_lo hk_err hs2_err
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hEZ_ge : Real.exp ((49 / 100 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ))
      ≤ gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) / (k.factorial : ℝ) := by
    refine le_trans hZeq_lo ?_
    rw [Z_eq_gnm_eq_div_factorial]
    refine div_le_div_of_nonneg_right ?_ hfac_pos.le
    unfold gnmExp
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => ?_) (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ heq_sub)
  have hEpos : 0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) := by
    have h1 := (le_div_iff₀ hfac_pos).mp hEZ_ge
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hfac_pos) h1
  -- 2. Shared Region II bound via `extended_regionII_oriented_sum_lifted`!
  have hF_le_N8 : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 8 := fun σ hσ => by
    rw [card_monoEdges σ]; push_cast
    have ha : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (s + t_cap) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc : ((colorClassFinset σ c).card : ℝ) ≤ s + t_cap := by
        linarith only [(abs_le.mp ((Finset.mem_filter.mp (hA_sub hσ)).2.1 c)).2]
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at ha
    have hs_le : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast (show 1000 ≤ k by omega))
    nlinarith only [ha, htcap_s100k, hs_le, hN_ge, hn_pos]
  have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hF_sum : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ N := fun σ hσ τ hτ => by
    exact_mod_cast (show (((monoEdges σ).card + (monoEdges τ).card : ℕ) : ℝ) ≤ (N : ℝ) by
      push_cast; linarith only [hF_le_N8 σ hσ, hF_le_N8 τ hτ, hN_pos])
  have hmA : ∀ σ ∈ A, M ≤ N - (monoEdges σ).card := fun σ hσ => by
    have hnat : (monoEdges σ).card + M ≤ N := by
      exact_mod_cast (show (((monoEdges σ).card + M : ℕ) : ℝ) ≤ (N : ℝ) by
        push_cast; linarith only [hF_le_N8 σ hσ, hM_N8, hN_pos])
    omega
  have hR2_le : gnmSecondMomentRegion (n := n) (m := M) A (isRegionII (1 / 4 : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
    have hR2_raw : gnmSecondMomentRegion (n := n) (m := M) A (isRegionII (1 / 4 : ℝ))
        ≤ ((k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)))
            * (4 * Real.exp ((251 / 1000 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ) + 3001 * s)) := by
      refine gnm_regionII_le_of_oriented_sum A hM_lt.le (by positivity)
        (tameColorings_perm_inv n k t_A L2_A) hF_sum hmA hEpos fun σ hσ => ?_
      have hsub_filt : A.filter (isOptimalOriented (1 / 4 : ℝ) σ)
          ⊆ (tameColorings n k t_cap L2_cap).filter (isOptimalOriented (1 / 4 : ℝ) σ) :=
        Finset.filter_subset_filter _ hA_sub
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_filt fun τ _ _ =>
        div_nonneg (gnmProb_nonneg _ _ _) (gnmProb_nonneg _ _ _)) ?_
      exact extended_regionII_oriented_sum_lifted hn hk94 hkn hM1 hM_lt hk_lo hlogn hn001 hlog2_rpow
        (by linarith only [hpM_sm]) hqs_le_2logk hs_ge_log2 hqstar_tcap htcap_nn σ (hA_sub hσ)
    refine le_trans hR2_raw ?_
    have hinv : (k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))
        ≤ Real.exp (-((49 / 100 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ))) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hEpos (Real.exp_pos _), one_mul]
      have := (le_div_iff₀ hfac_pos).mp hEZ_ge; rwa [mul_comm]
    have hm := mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ 4 * Real.exp ((251 / 1000 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ) + 3001 * s))
    refine le_trans hm ?_
    rw [mul_left_comm, ← Real.exp_add]
    have h3001s : 3001 * s ≤ (1 / 100 : ℝ) * (p_M ^ (1 / 4 : ℝ) * (n : ℝ)) := by
      have hsp : (n : ℝ) ^ (5 / 6 : ℝ) = (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h16 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
        le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
      nlinarith only [hs_le_n23, hp14_n, hsp, h16, Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)]
    have hexp_arg : -((49 / 100 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ))
        + ((251 / 1000 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ) + 3001 * s)
        ≤ -(1 / 10 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ) := by
      have hgap_n : p_M ^ (1 / 4 : ℝ) * (n : ℝ) ≤ (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hgap_lo.le hn_pos.le
      nlinarith only [h3001s, hgap_n, hp14_n, hs_pos]
    have h4exp : 4 * Real.exp (-(1 / 10 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
      rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      have hX : 4 * Real.log (n : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ) := by
        have hsp : (n : ℝ) ^ (5 / 6 : ℝ) = (n : ℝ) ^ (5 / 6 - 1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hge : (40 : ℝ) ≤ (n : ℝ) ^ (5 / 6 - 1 / 1000 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [hsp, hge, hlog_rpow1, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
      have hexp := Real.add_one_le_exp ((1 / 10 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ))
      have hinv_rw : 4 ≤ 1 / Real.log (n : ℝ) * Real.exp ((1 / 10 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ)) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hlogn_pos]; linarith only [hX, hexp]
      exact hinv_rw
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by norm_num)) h4exp
  have hn20_log : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn_pos]
    have ha := mul_le_mul_of_nonneg_left hlog_rpow1 (Real.rpow_pos_of_pos hn_pos (-(1 / 20 : ℝ))).le
    have hsp : (n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(49 / 1000 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hle1 : (n : ℝ) ^ (-(49 / 1000 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
      exact Real.one_le_rpow hn_ge1 (by norm_num)
    linarith only [ha, hsp, hle1]
  -- 3. Split at `p_M ≤ n^{-0.145}` (Engine 1) vs `n^{-0.145} < p_M` (Engine 2)!
  refine ⟨hEpos, ?_⟩
  by_cases hp_split : p_M ≤ (n : ℝ) ^ (-(145 / 1000 : ℝ))
  · -- **ENGINE 1 (`p_M ≤ n^{-0.145}`)**
    have hpM_hi1 : p_M ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by
      have h1 : (n : ℝ) ^ (-(145 / 1000 : ℝ)) ≤ (n : ℝ) ^ (-(14 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      linarith only [hp_split, h1, Real.rpow_pos_of_pos hn_pos (-(14 / 100 : ℝ))]
    have hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) := by
      have h1 : 550 ≤ 2 * (n : ℝ) ^ (-(145 / 1000 : ℝ)) * ((n : ℝ) / (k : ℝ)) :=
        le_trans hqs_ge550 (mul_le_mul_of_nonneg_right (le_trans hqM_le_2p (by linarith only [hp_split])) hs_pos.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hk_pos.le
      have hsp : (n : ℝ) ^ (-(145 / 1000 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (855 / 1000 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have hrew : 2 * (n : ℝ) ^ (-(145 / 1000 : ℝ)) * ((n : ℝ) / (k : ℝ)) * (k : ℝ) = 2 * (n : ℝ) ^ (855 / 1000 : ℝ) := by
        rw [← hsp]; field_simp [hk_pos.ne']
      rw [hrew] at h2
      have hmono : (n : ℝ) ^ (855 / 1000 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      linarith only [h2, hmono, hk_pos]
    have hs_rpow12 : (n : ℝ) ^ (12 / 100 : ℝ) ≤ s := by
      dsimp only [s]; rw [le_div_iff₀ hk_pos]
      have hsp : (n : ℝ) ^ (12 / 100 : ℝ) * (n : ℝ) ^ (88 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [mul_le_mul_of_nonneg_left hk_hi (Real.rpow_pos_of_pos hn_pos (12 / 100 : ℝ)).le, hsp]
    have htcap_s10log : t_cap ≤ s / (10 * Real.log (n : ℝ)) := by
      have hsq : t_cap ^ 2 ≤ (s / (10 * Real.log (n : ℝ))) ^ 2 := by
        rw [div_pow]
        have h300 : 300 * (Real.log (n : ℝ)) ^ 3 ≤ s := by
          have hl3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
            have h1 := pow_le_pow_left₀ hlogn_pos.le hlog_rpow1 3
            have h2 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            linarith only [h1, h2]
          have hsp : (n : ℝ) ^ (12 / 100 : ℝ) = (n : ℝ) ^ (117 / 1000 : ℝ) * (n : ℝ) ^ (3 / 1000 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have h117 : (300 : ℝ) ≤ (n : ℝ) ^ (117 / 1000 : ℝ) :=
            le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          nlinarith only [hs_rpow12, hl3, hsp, h117, Real.rpow_pos_of_pos hn_pos (3 / 1000 : ℝ)]
        rw [le_div_iff₀ (by positivity)]
        have hrw : 3 * Real.log (n : ℝ) * s * (10 * Real.log (n : ℝ)) ^ 2 = (300 * (Real.log (n : ℝ)) ^ 3) * s := by ring
        nlinarith only [htcap_sq, h300, hrw, hs_pos]
      exact le_of_sq_le_sq hsq (by positivity)
    set s_max : ℕ := Nat.floor (s + t_cap)
    set ρ_D : ℕ := extendedCutoff n s_max c_val
    have hs_max_lo : s ≤ (s_max : ℝ) := by
      have h1 := Nat.lt_floor_add_one (s + t_cap)
      linarith only [h1, htcap_ge1]
    have hs_max_add : (s_max : ℝ) ≤ s + t_cap := Nat.floor_le (by positivity)
    have hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * s := le_trans hs_max_add (by linarith only [htcap_s100k, hs_pos])
    have hs_max_1 : 1 ≤ s_max := by exact_mod_cast le_trans (by nlinarith only [hs_ge_log2, hlogn] : (1 : ℝ) ≤ s) hs_max_lo
    have hR1 : gnmSecondMomentRegion (n := n) (m := M) A (isRegionI ρ_D) ≤ 1 + 1 / Real.log (n : ℝ) :=
      extended_generic_engine1_regionI_single A hA_sub (tameColorings_profile_inv n k t_A L2_A) hEpos
        hn hk94 hkn hM1 hM_lt hlogn hn001 hlog2_rpow hc1 hc_hi hk_lo hk_hi hpM_lo hpM_hi1
        hqs_lo (by linarith only [hqs_le_2logk]) htcap_nn htcap_ge1 htcap_sq htcap_s10log
    have hR3 : gnmSecondMomentRegion (n := n) (m := M) A (isRegionIII ρ_D (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      refine gnm_secondMomentRegion_le_of_profile_avg A (isRegionIII ρ_D (1 / 4 : ℝ)) hM_lt.le
        (tameColorings_profile_inv n k t_A L2_A) hF_sum hmA hEpos fun σ hσ τ₀ hτ₀ => ?_
      obtain ⟨_, hσ_tame, _⟩ := Finset.mem_filter.mp (hA_sub hσ)
      obtain ⟨_, hτ_tame, _⟩ := Finset.mem_filter.mp (hA_sub hτ₀)
      exact extended_regionIII_profile_avg_engine1 hn hk94 hkn hM1 hM_lt hs_max_1 hlogn hn001 hlog2_rpow
        hc1 hc_hi hk_lo hk_hi hpM_lo hpM_hi1 hqs_lo (by linarith only [hqs_le_2logk]) hqtcap_le
        htcap_nn htcap_sq htcap_s10log hs_max_lo hs_max_add σ τ₀ hσ_tame hτ_tame
        (fun i => Nat.le_floor (by linarith only [(abs_le.mp (hσ_tame i)).2]))
        (fun j => Nat.le_floor (by linarith only [(abs_le.mp (hτ_tame j)).2]))
    have hsep : ((k * (ρ_D - 1) : ℕ) : ℝ) < (1 - (1 / 4 : ℝ)) * (n : ℝ) := by
      have hρ_le : (ρ_D : ℝ) ≤ 301 * (s_max : ℝ) ^ 2 / (n : ℝ) + 12 * (Real.log (n : ℝ)) ^ 2 := by
        dsimp only [ρ_D, extendedCutoff, engine1Cutoff]
        have ha : (Nat.ceil (300 * (s_max : ℝ) ^ 2 / (n : ℝ)) : ℝ) ≤ 300 * (s_max : ℝ) ^ 2 / (n : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have hb : (Nat.ceil (4 * Real.log (n : ℝ)) : ℝ) ≤ 4 * Real.log (n : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have hc' : (Nat.ceil (10000 * c_val * Real.sqrt (Real.log (n : ℝ))) : ℝ) ≤ 10000 * c_val * Real.sqrt (Real.log (n : ℝ)) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hsr : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by rw [Real.sqrt_le_left hlogn_pos.le]; nlinarith only [hlogn]
        have h12 : 10000 * c_val * Real.sqrt (Real.log (n : ℝ)) + 1 ≤ 12 * (Real.log (n : ℝ)) ^ 2 := by
          have hm := mul_le_mul (show 10000 * c_val ≤ 10 * Real.log (n : ℝ) by linarith only [hc_hi]) hsr (Real.sqrt_nonneg _) (by positivity)
          nlinarith only [hm, hlogn]
        rw [Nat.cast_max, Nat.cast_max]
        conv_rhs at ha => rw [mul_div_assoc (300 : ℝ)]
        rw [mul_div_assoc (301 : ℝ)]
        refine max_le (max_le ?_ ?_) ?_
        · nlinarith only [ha, hlogn, show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity]
        · nlinarith only [hb, hlogn, show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity]
        · nlinarith only [hc', h12, show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity]
      have hR_le : ((k * (ρ_D - 1) : ℕ) : ℝ) ≤ (k : ℝ) * (ρ_D : ℝ) := by exact_mod_cast Nat.mul_le_mul_left k (Nat.sub_le ρ_D 1)
      have hterm1 : (k : ℝ) * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
        have hsq : (s_max : ℝ) ^ 2 ≤ (121 / 100 : ℝ) * s ^ 2 := by have := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_max_hi 2; linarith only [this]
        have ha : (k : ℝ) * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 365 * s := by
          have hm := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 301)) hn_pos.le) hk_pos.le
          have hrew : (k : ℝ) * (301 * ((121 / 100 : ℝ) * s ^ 2) / (n : ℝ)) = (301 * 121 / 100 : ℝ) * s := by dsimp only [s]; field_simp [hk_pos.ne', hn_pos.ne']
          linarith only [hm, hrew, hs_pos]
        have hs_n : s ≤ (n : ℝ) / 10000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast (show 10000 ≤ k by omega))
        linarith only [ha, hs_n, hn_pos]
      have hterm2 : (k : ℝ) * (12 * (Real.log (n : ℝ)) ^ 2) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
        have hm := mul_le_mul hk_hi hlog2_rpow (sq_nonneg _) (by positivity)
        have hsp : (n : ℝ) ^ (88 / 100 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (881 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have hsp2 : (n : ℝ) = (n : ℝ) ^ (119 / 1000 : ℝ) * (n : ℝ) ^ (881 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have h119 : (48 : ℝ) ≤ (n : ℝ) ^ (119 / 1000 : ℝ) := le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [hm, hsp, hsp2, h119, Real.rpow_pos_of_pos hn_pos (881 / 1000 : ℝ)]
      have hmul := mul_le_mul_of_nonneg_left hρ_le hk_pos.le; rw [mul_add] at hmul
      linarith only [hR_le, hmul, hterm1, hterm2, hn_pos]
    have hdecomp := gnm_second_moment_three_region_decomp (n := n) (m := M) (r₀ := ρ_D) (θ_near := 1 / 4) A hsep hF_sum hmA hEpos
    linarith only [hdecomp, hR1, hR2_le, hR3, hn20_log,
      show 1 + 1 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 1 + 3 / Real.log (n : ℝ) by ring]
  · -- **ENGINE 2 (`n^{-0.145} < p_M`)**
    push Not at hp_split
    have hs_ub2 : s ≤ 3 * Real.log (n : ℝ) * (n : ℝ) ^ (145 / 1000 : ℝ) := by
      have h1 : s ≤ 3 * Real.log (n : ℝ) / q_M := (le_div_iff₀ hqM_pos).mpr (by linarith only [hqs_le_2logk, hlogk_le, hlogn])
      have hq_inv : 1 / q_M ≤ (n : ℝ) ^ (145 / 1000 : ℝ) := by
        rw [one_div_le hqM_pos (Real.rpow_pos_of_pos hn_pos _), one_div, ← Real.rpow_neg hn_pos.le]
        exact le_trans hp_split.le hqM_ge_p
      have hm := mul_le_mul_of_nonneg_left hq_inv (show 0 ≤ 3 * Real.log (n : ℝ) by positivity)
      linarith only [h1, hm, show 3 * Real.log (n : ℝ) / q_M = 3 * Real.log (n : ℝ) * (1 / q_M) by ring]
    have hk_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ) := by
      have h1 : (n : ℝ) / (k : ℝ) ≤ 3 * Real.log (n : ℝ) * (n : ℝ) ^ (145 / 1000 : ℝ) := hs_ub2
      have h2 := (div_le_iff₀ hk_pos).mp h1
      have h3 : 3 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (15 / 1000 : ℝ) := by
        have hsp : (n : ℝ) ^ (15 / 1000 : ℝ) = (n : ℝ) ^ (14 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have hge3 : (3 : ℝ) ≤ (n : ℝ) ^ (14 / 1000 : ℝ) := le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [hsp, hge3, hlog_rpow1, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
      have hsp2 : (n : ℝ) ^ (15 / 1000 : ℝ) * (n : ℝ) ^ (145 / 1000 : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hsp3 : (n : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hm := mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hn_pos (145 / 1000 : ℝ)).le
      nlinarith only [h2, hm, hsp2, hsp3, hk_pos, Real.rpow_pos_of_pos hn_pos (16 / 100 : ℝ)]
    set s_max : ℕ := Nat.ceil (s + t_cap)
    have hs_max_ge : s + t_cap ≤ (s_max : ℝ) := Nat.le_ceil _
    have hs_max_le : (s_max : ℝ) ≤ s + t_cap + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * s := by nlinarith only [hs_max_le, htcap_s100k, hs_ge_log2, hlogn]
    have hs_max_1 : 1 ≤ s_max := by exact_mod_cast (show (1 : ℝ) ≤ (s_max : ℝ) by nlinarith only [hs_ge_log2, hlogn, hs_max_ge, htcap_nn])
    have hs_max_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
      have h1 : (s_max : ℝ) ≤ 6 * Real.log (n : ℝ) * (n : ℝ) ^ (145 / 1000 : ℝ) := by linarith only [hs_max_hi, hs_ub2]
      have h3 : 6 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (15 / 1000 : ℝ) := by
        have hsp : (n : ℝ) ^ (15 / 1000 : ℝ) = (n : ℝ) ^ (14 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have hge6 : (6 : ℝ) ≤ (n : ℝ) ^ (14 / 1000 : ℝ) := le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [hsp, hge6, hlog_rpow1, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
      have hsp2 : (n : ℝ) ^ (15 / 1000 : ℝ) * (n : ℝ) ^ (145 / 1000 : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hm := mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hn_pos (145 / 1000 : ℝ)).le
      linarith only [h1, hm, hsp2]
    have hpM_s2 : p_M * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 4000 := by
      have hps : p_M * (s_max : ℝ) ≤ 3 * Real.log (n : ℝ) := by
        have h1 := mul_le_mul hqM_ge_p hs_max_hi (Nat.cast_nonneg _) hqM_pos.le
        linarith only [h1, hqs_le_2logk, hlogk_le, hlogn]
      have hm := mul_le_mul hps (le_trans hs_max_hi (mul_le_mul_of_nonneg_left hs_ub2 (by norm_num))) (Nat.cast_nonneg _) (by positivity)
      have hrew : 3 * Real.log (n : ℝ) * ((11 / 10 : ℝ) * (3 * Real.log (n : ℝ) * (n : ℝ) ^ (145 / 1000 : ℝ)))
          = (99 / 10 : ℝ) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (145 / 1000 : ℝ) := by ring
      have hsmall : (99 / 10 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (15 / 1000 : ℝ) / 4000 := by
        have hsp : (n : ℝ) ^ (15 / 1000 : ℝ) = (n : ℝ) ^ (14 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have hge : (40000 : ℝ) ≤ (n : ℝ) ^ (14 / 1000 : ℝ) := le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [hsp, hge, hlog2_rpow, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
      have hsp2 : (n : ℝ) ^ (15 / 1000 : ℝ) * (n : ℝ) ^ (145 / 1000 : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have h2 := mul_le_mul_of_nonneg_right hsmall (Real.rpow_pos_of_pos hn_pos (145 / 1000 : ℝ)).le
      linarith only [hm, hrew, h2, hsp2, show p_M * (s_max : ℝ) * (s_max : ℝ) = p_M * (s_max : ℝ) ^ 2 by ring,
        show (n : ℝ) ^ (15 / 1000 : ℝ) / 4000 * (n : ℝ) ^ (145 / 1000 : ℝ) = ((n : ℝ) ^ (15 / 1000 : ℝ) * (n : ℝ) ^ (145 / 1000 : ℝ)) / 4000 by ring]
    have hR1 : gnmSecondMomentRegion (n := n) (m := M) A (isRegionI 3) ≤ 1 + (n : ℝ) ^ (-(1 / 20 : ℝ)) :=
      engine2_regionI_single hn hk1 hs_max_1 hM_lt hEpos (by linarith only [hs_max_ge, htA_le])
        hs_max_rpow (by linarith only [hlogn]) hpM_2log (le_trans hpM_s2 (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))) hn04 hlog_rpow4
    have hR3 : gnmSecondMomentRegion (n := n) (m := M) A (isRegionIII 3 (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      refine gnm_secondMomentRegion_le_of_profile_avg A (isRegionIII 3 (1 / 4 : ℝ)) hM_lt.le
        (tameColorings_profile_inv n k t_A L2_A) hF_sum hmA hEpos fun σ hσ τ₀ hτ₀ => ?_
      obtain ⟨_, hσ_tame, _⟩ := Finset.mem_filter.mp (hA_sub hσ)
      obtain ⟨_, hτ_tame, _⟩ := Finset.mem_filter.mp (hA_sub hτ₀)
      exact extended_regionIII_profile_avg_engine2 hn (by omega) hkn hM1 hM_lt hs_max_1 htcap_nn hk_rpow hs_max_rpow
        hlogn hn001 hlog2_rpow hpM_2log hpM_s2 (by linarith only [hqs_ge550]) (by linarith only [hqs_le_2logk]) hqtcap_le
        htcap_s100k hs_max_hi hs_ge_log2 σ τ₀ hσ_tame hτ_tame
        (fun i => by
          have h1 : ((colorClassFinset σ i).card : ℝ) ≤ (s_max : ℝ) :=
            le_trans (by linarith only [(abs_le.mp (hσ_tame i)).2]) hs_max_ge
          exact_mod_cast h1)
        (fun j => by
          have h1 : ((colorClassFinset τ₀ j).card : ℝ) ≤ (s_max : ℝ) :=
            le_trans (by linarith only [(abs_le.mp (hτ_tame j)).2]) hs_max_ge
          exact_mod_cast h1)
    have hsep : ((k * (3 - 1) : ℕ) : ℝ) < (1 - (1 / 4 : ℝ)) * (n : ℝ) := by
      have h1 : 2 * (k : ℝ) ≤ (2 / 1000 : ℝ) * (n : ℝ) := by
        have hs1000 : (1000 : ℝ) ≤ s := by nlinarith only [hs_ge_log2, hlogn]
        have := (le_div_iff₀ hk_pos).mp hs1000; linarith only [this]
      have hcast : ((k * (3 - 1) : ℕ) : ℝ) = 2 * (k : ℝ) := by norm_num; ring
      linarith only [hcast, h1, hn_pos]
    have hdecomp := gnm_second_moment_three_region_decomp (n := n) (m := M) (r₀ := 3) (θ_near := 1 / 4) A hsep hF_sum hmA hEpos
    linarith only [hdecomp, hR1, hR2_le, hR3, hn20_log,
      show 1 + 1 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 1 + 3 / Real.log (n : ℝ) by ring]

/-! ### Part 2: Master Single-Scale Extended Second-Moment Theorems (`[K + 1, c_n K]` and `[K_eq + 1, c_n K_eq]`) -/

set_option maxHeartbeats 1200000 in
/-- **EXTENDED-WINDOW UNIFORM-`M` SECOND-MOMENT ENGINE FOR `Z_tame` / `Z_all` (`[K + 1, c_val * K]`):**
Closes Paper 13 v3 Proposition 7.1 for ordinary colourings at every single `(n, M, k)` with
`K_gnm n M (1/ω_val) + 1 ≤ k ≤ c_val * K_gnm n M (1/ω_val)`:
- Subcase (i) (`2 log k - q_M s ≤ p_M^{1/4}`): monotonicity gives `|q_M s - 2 log k| ≤ 1 / 100`,
  closing via `Z_all_gnm_multistep_lower` + `generic_subset_second_moment_unified_coarse`.
- Subcase (ii) (`2 log k - q_M s > p_M^{1/4}`): closes via `extended_subset_second_moment_subcase_ii`.
- Across BOTH subcases: `extended_tame_mass_single` gives `(E[Z_all] - E[Z_tame]) / E[Z_tame] ≤ 4 * k^{-1/32}`! -/
theorem extended_second_moment_single {n M k : ℕ} {ω_val c_val : ℝ}
    (hn : 10000 ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hc1 : 1 ≤ c_val) (hc_hi : c_val ≤ Real.log (n : ℝ) / 1000)
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)))
    (hc_p_sm : c_val * Real.sqrt (((M : ℝ) / (n.choose 2 : ℝ)) * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 6)
    (hω4 : 4 ≤ ω_val) (hωhi : ω_val ≤ Real.log (n : ℝ))
    (hk_lo_K : K_gnm n M (1 / ω_val) + 1 ≤ k)
    (hk_hi_K : (k : ℝ) ≤ c_val * (K_gnm n M (1 / ω_val) : ℝ)) :
    let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    let t_cap : ℝ := Real.sqrt ((9 / 4 : ℝ) * Real.log (k : ℝ) / q_M)
    let L2_cap : ℝ := 2 * (k : ℝ) / q_M
    (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val ≤ q_M * ((n : ℝ) / (k : ℝ)) ∧
    q_M * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) + 1 / 100 ∧
    t_cap < (n : ℝ) / (k : ℝ) ∧
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ∧
    k ≤ n ∧
    0 < gnmExp n M (fun G => Z_tame G k t_cap L2_cap) ∧
    (gnmExp n M (fun G => Z_all G k) - gnmExp n M (fun G => Z_tame G k t_cap L2_cap))
      / gnmExp n M (fun G => Z_tame G k t_cap L2_cap) ≤ 4 * (k : ℝ) ^ (-(1 / 32 : ℝ)) ∧
    gnmExp n M (fun G => (Z_tame G k t_cap L2_cap) ^ 2)
      / (gnmExp n M (fun G => Z_tame G k t_cap L2_cap)) ^ 2 ≤ 1 + 3 / Real.log (n : ℝ) := by
  intro p_M q_M t_cap L2_cap
  set K := K_gnm n M (1 / ω_val)
  set d := k - K
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc_pos : 0 < c_val := by linarith only [hc1]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hpM_hi3 : p_M ≤ 3 / Real.log (n : ℝ) :=
    by refine le_trans hpM_hi ?_; rw [div_le_div_iff₀ (by positivity) hlogn_pos]; nlinarith only [hlogn]
  have hpM_hi15 : p_M ≤ (2 - (1 : ℝ) / 2) / Real.log (n : ℝ) :=
    by refine le_trans hpM_hi ?_; rw [div_le_div_iff₀ (by positivity) hlogn_pos]; nlinarith only [hlogn]
  have hpM_sm : p_M ≤ 1 / (10 : ℝ) ^ 18 := by
    refine le_trans hpM_hi ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hlogn]
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hqM_le_2p : q_M ≤ 2 * p_M := by
    dsimp only [q_M]; have h := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm]); nlinarith only [h, hpM_pos, hpM_sm]
  have hloc := threshold_qs_sharp_location hn hM1 hM_lt hlogn hn001 hpM_lo hpM_hi3
    (one_div_le_one_div_of_le (by linarith only [hω4]) hωhi)
    (by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4])
  dsimp only at hloc
  obtain ⟨hK_n13, hK94, hK_le_Keq, hKeq_le_n, _, hK_qs, _⟩ := hloc
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK_le_k : K ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk94 : (10 : ℕ) ^ 94 + 1 ≤ k := by omega
  have hk_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := le_trans hK_n13 (by exact_mod_cast hK_le_k)
  have hlogK_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hK_n13; rwa [Real.log_rpow hn_pos] at h
  have h200 : 200 / Real.log (n : ℝ) ≤ 1 / 1000 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn]
  have hK_qs_lo : (66 / 100 : ℝ) * Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (K : ℝ)) := by
    linarith only [(abs_le.mp hK_qs).1, hlogK_ge3, h200, hlogn]
  have hqs_lo : (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val ≤ q_M * ((n : ℝ) / (k : ℝ)) := by
    have hdiv : (n : ℝ) / (c_val * (K : ℝ)) ≤ (n : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left hn_pos.le hk_pos hk_hi_K
    have hm := mul_le_mul_of_nonneg_left hdiv hqM_pos.le
    have hrew : q_M * ((n : ℝ) / (c_val * (K : ℝ))) = (q_M * ((n : ℝ) / (K : ℝ))) / c_val := by ring
    have hstep := div_le_div_of_nonneg_right hK_qs_lo hc_pos.le
    have hpos : 0 ≤ Real.log (n : ℝ) / c_val := by positivity
    linarith only [hm, hrew, hstep, hpos,
      show (66 / 100 : ℝ) * Real.log (n : ℝ) / c_val = (66 / 100 : ℝ) * (Real.log (n : ℝ) / c_val) by ring,
      show (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val = (55 / 100 : ℝ) * (Real.log (n : ℝ) / c_val) by ring]
  have hcp_log_sm : c_val * p_M * Real.log (n : ℝ) ≤ 1 / (10 : ℝ) ^ 9 := by
    have hsr_plog : Real.sqrt (p_M * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have h := (le_div_iff₀ (show (0 : ℝ) < (10 : ℝ) ^ 6 * Real.log (n : ℝ) by positivity)).mp hpM_hi
      nlinarith only [h]
    have hm := mul_le_mul hc_p_sm hsr_plog (Real.sqrt_nonneg _) (by positivity)
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hm; linarith only [hm]
  have hs_ge_log2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ) := by
    have h1 : (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val ≤ (2 * p_M) * ((n : ℝ) / (k : ℝ)) :=
      le_trans hqs_lo (mul_le_mul_of_nonneg_right hqM_le_2p (by positivity))
    have h2 : (55 / 100 : ℝ) * Real.log (n : ℝ) ≤ 2 * (c_val * p_M) * ((n : ℝ) / (k : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right h1 hc_pos.le
      rw [div_mul_cancel₀ _ hc_pos.ne'] at hm
      linarith only [hm, show 2 * p_M * ((n : ℝ) / (k : ℝ)) * c_val = 2 * (c_val * p_M) * ((n : ℝ) / (k : ℝ)) by ring]
    have h3 := mul_le_mul_of_nonneg_right h2 hlogn_pos.le
    have hrew : 2 * (c_val * p_M) * ((n : ℝ) / (k : ℝ)) * Real.log (n : ℝ)
        = 2 * (c_val * p_M * Real.log (n : ℝ)) * ((n : ℝ) / (k : ℝ)) := by ring
    have h4 : 2 * (c_val * p_M * Real.log (n : ℝ)) * ((n : ℝ) / (k : ℝ)) ≤ (2 / (10 : ℝ) ^ 9) * ((n : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hcp_log_sm]) (by positivity)
    nlinarith only [h3, hrew, h4, sq_nonneg (Real.log (n : ℝ))]
  have hkn : k ≤ n := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by nlinarith only [hs_ge_log2, hlogn]
    exact_mod_cast (one_le_div hk_pos).mp h1
  have hqs_hi : q_M * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) + 1 / 100 := by
    have hmono_q : q_M * ((n : ℝ) / (k : ℝ)) ≤ q_M * ((n : ℝ) / (K : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le hK_pos (by exact_mod_cast hK_le_k)) hqM_pos.le
    have hmono_log : Real.log (K : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast hK_le_k)
    linarith only [hmono_q, hmono_log, (abs_le.mp hK_qs).2, h200]
  have hqs_ge200 : 200 ≤ q_M * ((n : ℝ) / (k : ℝ)) := by
    have h1 : 200 ≤ (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val := by rw [le_div_iff₀ hc_pos]; linarith only [hc_hi, hlogn]
    linarith only [h1, hqs_lo]
  have htcap_lt_s : t_cap < (n : ℝ) / (k : ℝ) := by
    have hsq : t_cap ^ 2 < ((n : ℝ) / (k : ℝ)) ^ 2 := by
      dsimp only [t_cap]; rw [Real.sq_sqrt (by positivity), div_lt_iff₀ hqM_pos]
      have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
      have hrew : ((n : ℝ) / (k : ℝ)) ^ 2 * q_M = (q_M * ((n : ℝ) / (k : ℝ))) * ((n : ℝ) / (k : ℝ)) := by ring
      rw [hrew]; nlinarith only [hqs_ge200, hs_ge_log2, hlogk_le, hlogn]
    nlinarith only [hsq, Real.sqrt_nonneg ((9 / 4 : ℝ) * Real.log (k : ℝ) / q_M), div_pos hn_pos hk_pos]
  -- Tame mass equivalence across BOTH Subcase (i) and Subcase (ii) via `extended_tame_mass_single` (`ε = 1`)!
  let s := (n : ℝ) / (k : ℝ)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_n13; rwa [Real.log_rpow hn_pos] at h
  have hs_hi : s ≤ (n : ℝ) / 100 := by
    dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast (show 100 ≤ k by omega))
  have hσ_le_n13 : 1 / Real.sqrt q_M ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ q_M := by
      have hlog2 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
      have h2 := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)))
      linarith only [h2, hpM_lo, hqM_ge_p]
    have hsq : (1 / Real.sqrt q_M) ^ 2 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hqM_pos.le, div_le_iff₀ hqM_pos]
      have hrw : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [hrw]
      have hsp : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).le, hsp]
    nlinarith only [hsq, show 0 < 1 / Real.sqrt q_M by positivity, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
  have hσ_small : 1 / Real.sqrt q_M ≤ (n : ℝ) / 10000 := by
    have h1 : (10000 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    have hsp : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hσ_le_n13, h1, hsp, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
  have hlogk_ge : (10 : ℝ) ^ 10 / (1 : ℝ) ^ 2 ≤ Real.log (k : ℝ) := by
    linarith only [hlogn, hlogk_ge3]
  have hsqrtk_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith [Real.sq_sqrt hk_pos.le, Real.sqrt_nonneg (k : ℝ)]
  have hσ_le_k : 1 / Real.sqrt q_M ≤ (k : ℝ) := le_trans hσ_le_n13 hk_n13
  have hk_pow_small : 4 * (10 : ℝ) ^ 10 * (k : ℝ) ^ (-(1 / 32 : ℝ)) ≤ 1 / 2 := by
    have hlog_ge : 100 ≤ (1 / 32 : ℝ) * Real.log (k : ℝ) := by
      linarith only [hlogk_ge]
    have hkp : (k : ℝ) ^ (-(1 / 32 : ℝ)) ≤ Real.exp (-100) := by
      rw [Real.rpow_def_of_pos hk_pos]; exact Real.exp_le_exp.mpr (by linarith only [hlog_ge])
    have he100 : Real.exp 100 ≥ (10 : ℝ) ^ 12 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 100
      rw [← Real.exp_natCast_mul] at h2; norm_num at h2; linarith
    have he_inv : Real.exp (-100) ≤ 1 / (10 : ℝ) ^ 12 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) he100
    linarith only [mul_le_mul_of_nonneg_left (le_trans hkp he_inv) (by positivity : (0 : ℝ) ≤ 4 * (10 : ℝ) ^ 10)]
  have hhigh : Real.sqrt (k : ℝ) * (1 / Real.sqrt q_M) * (3 / 4 : ℝ) ^ k ≤ 1 / 1600 := by
    have h43 : (k : ℝ) ^ 3 ≤ (4 / 3 : ℝ) ^ k := by
      have hbin := add_pow (1 / 3 : ℝ) 1 k
      have hmem : 4 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hterm := Finset.single_le_sum (f := fun i => (1 / 3 : ℝ) ^ i * 1 ^ (k - i) * (k.choose i : ℝ))
        (fun _ _ => by positivity) hmem
      have hge : (1 / 3 : ℝ) ^ 4 * (k.choose 4 : ℝ) ≤ (4 / 3 : ℝ) ^ k := by
        rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num]
        simpa using le_trans hterm (le_of_eq hbin.symm)
      have hch4 : (k : ℝ) ^ 3 ≤ (1 / 3 : ℝ) ^ 4 * (k.choose 4 : ℝ) := by
        have hnat : 24 * k.choose 4 = k * (k - 1) * (k - 2) * (k - 3) := by
          have := Nat.descFactorial_eq_factorial_mul_choose k 4
          simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero, mul_one] at this
          linarith
        have hR : 24 * (k.choose 4 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
          have h' : ((24 * k.choose 4 : ℕ) : ℝ) = ((k * (k - 1) * (k - 2) * (k - 3) : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at h'
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 3 ≤ k)] at h'
          push_cast at h'; exact h'
        have hk10000 : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100000 ≤ k by omega)
        have hm1 : (9 / 10 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 1 := by linarith only [hk10000]
        have hm2 : (9 / 10 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 2 := by linarith only [hk10000]
        have hm3 : (9 / 10 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 3 := by linarith only [hk10000]
        have h12 : (81 / 100 : ℝ) * (k : ℝ) ^ 2 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
          have := mul_le_mul hm1 hm2 (by positivity) (by linarith only [hk10000])
          linarith only [this, show (9 / 10 : ℝ) * (k : ℝ) * ((9 / 10 : ℝ) * (k : ℝ)) = (81 / 100 : ℝ) * (k : ℝ) ^ 2 by ring]
        have hprod : (1 / 2 : ℝ) * (k : ℝ) ^ 3 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
          have h12_nn : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := by nlinarith only [hk10000]
          have := mul_le_mul h12 hm3 (by positivity) h12_nn
          have h729 : (1 / 2 : ℝ) * (k : ℝ) ^ 3 ≤ (729 / 1000 : ℝ) * (k : ℝ) ^ 3 := by
            have : 0 ≤ (k : ℝ) ^ 3 := pow_nonneg hk_pos.le 3; nlinarith only [this]
          linarith only [this, h729, show (81 / 100 : ℝ) * (k : ℝ) ^ 2 * ((9 / 10 : ℝ) * (k : ℝ)) = (729 / 1000 : ℝ) * (k : ℝ) ^ 3 by ring]
        have hprod2 : (1 / 2 : ℝ) * (k : ℝ) ^ 4 ≤ 24 * (k.choose 4 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hprod hk_pos.le
          linarith only [this, hR,
            show (k : ℝ) * ((1 / 2 : ℝ) * (k : ℝ) ^ 3) = (1 / 2 : ℝ) * (k : ℝ) ^ 4 by ring,
            show (k : ℝ) * (((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3)) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) by ring]
        have hmul := mul_le_mul_of_nonneg_right (show (4000 : ℝ) ≤ (k : ℝ) by linarith only [hk10000]) (pow_nonneg hk_pos.le 3)
        linarith only [hprod2, hmul, show (4000 : ℝ) * (k : ℝ) ^ 3 = 4000 * (k : ℝ) ^ 3 by ring,
          show (k : ℝ) * (k : ℝ) ^ 3 = (k : ℝ) ^ 4 by ring]
      exact le_trans hch4 hge
    have hprod : Real.sqrt (k : ℝ) * (1 / Real.sqrt q_M) ≤ (k : ℝ) ^ 2 := by
      have := mul_le_mul hsqrtk_le hσ_le_k (by positivity) hk_pos.le; rwa [← sq] at this
    have hk1600 : (1600 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1600 ≤ k by omega)
    have h1 : (k : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k ≤ 1 / (k : ℝ) := by
      have hinv : (3 / 4 : ℝ) ^ k = ((4 / 3 : ℝ) ^ k)⁻¹ := by rw [← inv_pow]; norm_num
      rw [hinv, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos (by norm_num) k) hk_pos, one_mul]
      linarith only [h43, show (k : ℝ) ^ 2 * (k : ℝ) = (k : ℝ) ^ 3 by ring]
    exact le_trans (mul_le_mul_of_nonneg_right hprod (by positivity))
      (le_trans h1 (one_div_le_one_div_of_le (by norm_num) hk1600))
  have hl2_tail : 1000 * Real.sqrt (k : ℝ) * (1 / Real.sqrt q_M) * (92 / 100 : ℝ) ^ k
      ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 32 : ℝ)) := by
    have hk_exp : (92 / 100 : ℝ) ^ k ≤ Real.exp (-(k : ℝ) / 20) := by
      have h1 : (92 / 100 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
      calc (92 / 100 : ℝ) ^ k ≤ (Real.exp (-(1 / 20 : ℝ))) ^ k := pow_le_pow_left₀ (by norm_num) h1 k
        _ = Real.exp ((k : ℝ) * (-(1 / 20 : ℝ))) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp (-(k : ℝ) / 20) := by congr 1; ring
    have hprod : 1000 * Real.sqrt (k : ℝ) * (1 / Real.sqrt q_M) ≤ 1000 * (k : ℝ) ^ 2 := by
      have := mul_le_mul hsqrtk_le hσ_le_k (by positivity) hk_pos.le
      rw [← sq] at this; nlinarith only [this]
    have hlogk_k : 4 * Real.log (k : ℝ) + 100 ≤ (k : ℝ) / 20 := by
      have h1 : Real.log (k : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos (1 / 2 : ℝ))
        rw [Real.log_rpow hk_pos] at h; linarith
      have h2 : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
      have h3 : (1000 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
        have hk106 : (1000 : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast (show 1000 ^ 2 ≤ k by omega)
        nlinarith [h2, Real.rpow_pos_of_pos hk_pos (1 / 2 : ℝ)]
      nlinarith only [h1, h2, h3, hk_pos]
    have hbound : 1000 * (k : ℝ) ^ 2 * Real.exp (-(k : ℝ) / 20) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 32 : ℝ)) := by
      have h1 : (k : ℝ) ^ (-(1 / 32 : ℝ)) ≥ (k : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by norm_num)
      have h2 : (k : ℝ) ^ (-1 : ℝ) = 1 / (k : ℝ) := by rw [Real.rpow_neg_one, inv_eq_one_div]
      suffices hs : 2000 * (k : ℝ) ^ 3 ≤ Real.exp ((k : ℝ) / 20) by
        rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
        have h3 : 1000 * (k : ℝ) ^ 2 / Real.exp ((k : ℝ) / 20) ≤ (1 / 2 : ℝ) * (1 / (k : ℝ)) := by
          rw [show (1 / 2 : ℝ) * (1 / (k : ℝ)) = 1 / (2 * (k : ℝ)) by ring,
            div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
          linarith only [hs, show 1000 * (k : ℝ) ^ 2 * (2 * (k : ℝ)) = 2000 * (k : ℝ) ^ 3 by ring]
        linarith only [h3, h1, h2]
      have h3 : 2000 * (k : ℝ) ^ 3 ≤ Real.exp (4 * Real.log (k : ℝ) + 100) := by
        rw [Real.exp_add, show 4 * Real.log (k : ℝ) = ((4 : ℕ) : ℝ) * Real.log (k : ℝ) by norm_num,
          Real.exp_natCast_mul, Real.exp_log hk_pos]
        have he100 : (2000 : ℝ) ≤ Real.exp 100 := by
          have h12 : (2 : ℝ) ^ (12 : ℕ) ≤ (Real.exp 1) ^ (12 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 12
          rw [← Real.exp_natCast_mul] at h12; norm_num at h12
          exact le_trans (by norm_num) (le_trans h12 (Real.exp_le_exp.mpr (by norm_num)))
        have hk4 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
          have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith [pow_nonneg hk_pos.le 3]
        nlinarith [pow_nonneg hk_pos.le 3]
      exact le_trans h3 (Real.exp_le_exp.mpr hlogk_k)
    exact le_trans (mul_le_mul hprod hk_exp (by positivity) (by positivity)) hbound
  have htm := extended_tame_mass_single (ε := 1) zero_lt_one (by norm_num) hn hk94 hkn hM1 hM_lt
    (by linarith only [hlogn]) (le_trans hpM_hi15 (div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le))
    (by linarith only [hqM_le_2p, hpM_sm]) (by rw [div_le_iff₀ hqM_pos]; linarith only [hqs_ge200])
    hs_hi hσ_small hlogk_ge hhigh hl2_tail hk_pow_small
  dsimp only at htm
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hZT_eq : gnmExp n M (fun G => Z_tame G k t_cap L2_cap)
      = gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
    unfold Z_tame gnmExp; rw [← Finset.sum_div, div_right_comm]
  have hZT2_eq : gnmExp n M (fun G => (Z_tame G k t_cap L2_cap) ^ 2)
      = gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ) ^ 2) / (k.factorial : ℝ) ^ 2 := by
    unfold Z_tame gnmExp; simp_rw [div_pow]; rw [← Finset.sum_div, div_right_comm]
  have hZall_eq : gnmExp n M (fun G => Z_all G k)
      = gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) / (k.factorial : ℝ) := by
    unfold Z_all Y_all gnmExp; rw [← Finset.sum_div, div_right_comm]
  have htcap_eq : t_cap = Real.sqrt ((2 + (1 : ℝ) / 4) * Real.log (k : ℝ) / q_M) := by
    dsimp only [t_cap]; norm_num
  have htm_pos : 0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) := by
    rw [htcap_eq]; exact htm.1
  have htm_rat : (gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
        - gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)))
        / gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
      ≤ 4 * (k : ℝ) ^ (-(1 / 32 : ℝ)) := by
    rw [htcap_eq]; exact htm.2
  refine ⟨hqs_lo, hqs_hi, htcap_lt_s, hk_n13, hkn, ?_, ?_, ?_⟩
  · rw [hZT_eq]; exact div_pos htm_pos hfac_pos
  · rw [hZall_eq, hZT_eq, ← sub_div, div_div_div_cancel_right₀ hfac_pos.ne']; exact htm_rat
  · rw [hZT2_eq, hZT_eq, div_pow, div_div_div_cancel_right₀ (pow_pos hfac_pos 2).ne']
    -- Split into Subcase (i) vs Subcase (ii) at `2 * log k - q_M * s ≤ p_M^{1/4}`!
    by_cases hsub : 2 * Real.log (k : ℝ) - q_M * ((n : ℝ) / (k : ℝ)) ≤ p_M ^ (1 / 4 : ℝ)
    · -- **SUBCASE (i):** `|q_M * (n / k) - 2 * log k| ≤ 1 / 100` ⇒ verbatim v2 pipeline!
      have hp14_sm : p_M ^ (1 / 4 : ℝ) ≤ 1 / 100 := by
        have h1 : p_M ≤ (1 / 100 : ℝ) ^ (4 : ℝ) := by norm_num; linarith only [hpM_sm]
        have h2 := Real.rpow_le_rpow hpM_pos.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
      have hqs_close : |q_M * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100 :=
        abs_le.mpr ⟨by linarith only [hsub, hp14_sm], by linarith only [hqs_hi]⟩
      have hd1 : 1 ≤ d := by omega
      have hk_eq : k = K + d := by omega
      have hK_spec := K_gnm_spec (n := n) (m := M) (η := 1 / ω_val) (by omega) hM_lt.le
        (by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4])
      have hmulti := Z_all_gnm_multistep_lower (n := n) (M := M) (k := K) (d := d)
        hn hK1 hd1 (by omega) hM1 hM_lt hlogn hn001 hpM_lo hpM_hi3 (by rwa [← hk_eq])
      rw [← hk_eq] at hmulti
      have htm_half : (1 / 2 : ℝ) * Z_all_gnm n M k
          ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
        rw [Z_all_gnm_eq_div_factorial]
        have hk32 : 4 * (k : ℝ) ^ (-(1 / 32 : ℝ)) ≤ 1 := by
          have hk4 : (4 : ℝ) ^ (32 : ℝ) ≤ (k : ℝ) := by
            have h1 : (4 : ℝ) ^ (32 : ℝ) ≤ (10 : ℝ) ^ 94 := by norm_num
            exact le_trans h1 (by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k by omega))
          have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hk4 (by norm_num : -(1 / 32 : ℝ) ≤ 0)
          rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; linarith only [h2]
        have h1 : gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
            ≤ 2 * gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) := by
          have h := (div_le_iff₀ htm_pos).mp (le_trans htm_rat hk32); linarith only [h]
        have h2 := div_le_div_of_nonneg_right h1 hfac_pos.le
        rw [mul_div_assoc] at h2
        linarith only [h2]
      have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_n13; rwa [Real.log_rpow hn_pos] at h
      have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge3, hlogn]
      have hEZ_big : 4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ)))
          ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
        have h1 : (1 / (2 * ω_val)) * Real.exp ((d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) - 3 * Real.log (n : ℝ))
            ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) / (k.factorial : ℝ) := by
          have hb := le_trans (mul_le_mul_of_nonneg_right hK_spec.2.2.1 (Real.exp_pos _).le) hmulti.2
          have hc := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          linarith only [hc, htm_half, show (1 / 2 : ℝ) * (1 / ω_val * Real.exp ((d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) - 3 * Real.log (n : ℝ)))
              = 1 / (2 * ω_val) * Real.exp ((d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) - 3 * Real.log (n : ℝ)) by ring]
        refine le_trans ?_ h1
        have hlog2ω : 4 * Real.log (n : ℝ) * (2 * ω_val) ≤ Real.exp (3 * Real.log (n : ℝ)) := by
          have h1' : 8 * (Real.log (n : ℝ)) ^ 2 ≤ Real.exp (3 * Real.log (n : ℝ)) := by
            have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 3 * Real.log (n : ℝ) by positivity) 4
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
            norm_num at hsum; nlinarith only [hsum, hlogn]
          nlinarith only [h1', hωhi, hlogn_pos]
        have hcoeff : 4 * Real.log (n : ℝ) ≤ (1 / (2 * ω_val)) * Real.exp (3 * Real.log (n : ℝ)) := by
          rw [one_div_mul_eq_div, le_div_iff₀ (by linarith only [hω4])]; exact hlog2ω
        have hexp_gap : 2 * ((n : ℝ) / (k : ℝ)) + 3 * Real.log (n : ℝ)
            ≤ (d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) - 3 * Real.log (n : ℝ) := by
          have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have h20 : 20 / Real.log (k : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogk_pos (by norm_num)]; linarith only [hlogk_ge3, hlogn]
          have hhalf : (1 / 2 : ℝ) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ)
              ≤ (d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) := by
            have h1' : (1 / 2 : ℝ) ≤ (d : ℝ) * (1 - 20 / Real.log (k : ℝ)) := by nlinarith only [hd1R, h20]
            have hm := mul_le_mul_of_nonneg_right h1' (show 0 ≤ ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) by positivity)
            linarith only [hm, show (1 / 2 : ℝ) * (((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ)) = (1 / 2 : ℝ) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) by ring,
              show (d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * (((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ)) = (d : ℝ) * (1 - 20 / Real.log (k : ℝ)) * ((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) by ring]
          have h6log : 6 * Real.log (n : ℝ) ≤ (n : ℝ) / (k : ℝ) := by nlinarith only [hs_ge_log2, hlogn]
          nlinarith only [hhalf, h6log, hlogk_ge3, hlogn, div_pos hn_pos hk_pos]
        have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_gap) (show 0 ≤ 1 / (2 * ω_val) by positivity)
        rw [Real.exp_add] at h2
        have h3 := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos (2 * ((n : ℝ) / (k : ℝ)))).le
        linarith only [h2, h3, show (1 / (2 * ω_val)) * Real.exp (3 * Real.log (n : ℝ)) * Real.exp (2 * ((n : ℝ) / (k : ℝ)))
          = (1 / (2 * ω_val)) * (Real.exp (2 * ((n : ℝ) / (k : ℝ))) * Real.exp (3 * Real.log (n : ℝ))) by ring]
      have hEZ_ge1 : 1 ≤ gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_cap L2_cap) G : ℝ)) / (k.factorial : ℝ) := by
        have h4 : (1 : ℝ) ≤ 4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ))) := by
          have he1 : 1 ≤ Real.exp (2 * ((n : ℝ) / (k : ℝ))) := Real.one_le_exp (by positivity)
          nlinarith only [hlogn, he1]
        exact le_trans h4 hEZ_big
      have hsm := generic_subset_second_moment_unified_coarse (ε := 1) zero_lt_one (by norm_num) hn hk1 hkn hM1 hM_lt
        (by rw [max_eq_left (by norm_num)]; exact hlogn) hn001 hlog2_rpow hpM_lo hpM_hi15 hqs_close
        (Real.sqrt_nonneg _) (by rw [← htcap_eq]) (by rw [← htcap_eq])
        (by rwa [← htcap_eq])
      dsimp only at hsm
      have hrem : ((k.factorial : ℝ) / gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)))
          * (4 * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) ≤ 1 / Real.log (n : ℝ) := by
        have hinv : (k.factorial : ℝ) / gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
            ≤ 1 / (4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) := by
          rw [div_le_div_iff₀ htm_pos (by positivity), one_mul]
          have := (le_div_iff₀ hfac_pos).mp hEZ_big; rwa [mul_comm]
        have hm := mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ 4 * Real.exp (2 * ((n : ℝ) / (k : ℝ))))
        have hrw : 1 / (4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ))))
            * (4 * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) = 1 / Real.log (n : ℝ) := by
          field_simp [hlogn_pos.ne', (Real.exp_pos (2 * ((n : ℝ) / (k : ℝ)))).ne']
        linarith only [hm, hrw]
      rw [← htcap_eq] at hsm
      exact le_trans hsm.2 (le_trans (add_le_add le_rfl hrem) (le_of_eq (by ring)))
    · -- **SUBCASE (ii):** `p_M^{1/4} < 2 * log k - q_M * s` ⇒ `extended_subset_second_moment_subcase_ii`!
      push Not at hsub
      have heq_sub : equitableColorings n k ⊆ tameColorings n k t_cap L2_cap := by
        have ht1 : 1 ≤ t_cap := by
          dsimp only [t_cap]; rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, one_le_div hqM_pos]
          have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
            have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_n13; rwa [Real.log_rpow hn_pos] at h
          have hq1 : q_M ≤ 1 := by linarith only [hqM_le_2p, hpM_sm]
          linarith only [hq1, hlogk_ge3, hlogn]
        have hL2 : (k : ℝ) ≤ L2_cap := by
          dsimp only [L2_cap]; rw [le_div_iff₀ hqM_pos]
          have hq1 : q_M ≤ 1 := by linarith only [hqM_le_2p, hpM_sm]
          nlinarith only [hq1, hk_pos]
        exact equitableColorings_subset_tameColorings hk1 ht1 (by linarith only [hL2, hk_pos])
      have hsm := extended_subset_second_moment_subcase_ii hn hk94 hkn hM1 hM_lt hlogn hn001 hlog2_rpow
        hc1 hc_hi hk_n13 hpM_lo hpM_hi hc_p_sm hqs_lo hsub (Real.sqrt_nonneg _) le_rfl heq_sub (Finset.Subset.refl _)
      exact hsm.2

set_option maxHeartbeats 1200000 in
/-- **EXTENDED-WINDOW UNIFORM-`M` SECOND-MOMENT ENGINE FOR EQUITABLE COLORINGS `Z_eq` (`[K_eq + 1, c_val * K_eq]`):**
Closes Paper 13 v3 Proposition 7.1 for equitable colourings at every single `(n, M, k)` with
`K_eq_gnm n M (1/ω_val) + 1 ≤ k ≤ c_val * K_eq_gnm n M (1/ω_val)`. -/
theorem extended_eq_second_moment_single {n M k : ℕ} {ω_val c_val : ℝ}
    (hn : 10000 ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hc1 : 1 ≤ c_val) (hc_hi : c_val ≤ Real.log (n : ℝ) / 1000)
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)))
    (hc_p_sm : c_val * Real.sqrt (((M : ℝ) / (n.choose 2 : ℝ)) * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 6)
    (hω4 : 4 ≤ ω_val) (hωhi : ω_val ≤ Real.log (n : ℝ))
    (hk_lo_K : K_eq_gnm n M (1 / ω_val) + 1 ≤ k)
    (hk_hi_K : (k : ℝ) ≤ c_val * (K_eq_gnm n M (1 / ω_val) : ℝ)) :
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ∧
    k ≤ n ∧
    0 < gnmExp n M (fun G => Z_eq G k) ∧
    gnmExp n M (fun G => (Z_eq G k) ^ 2)
      / (gnmExp n M (fun G => Z_eq G k)) ^ 2 ≤ 1 + 3 / Real.log (n : ℝ) := by
  set p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set K := K_eq_gnm n M (1 / ω_val)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc_pos : 0 < c_val := by linarith only [hc1]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hpM_hi3 : p_M ≤ 3 / Real.log (n : ℝ) :=
    by refine le_trans hpM_hi ?_; rw [div_le_div_iff₀ (by positivity) hlogn_pos]; nlinarith only [hlogn]
  have hpM_hi15 : p_M ≤ (2 - (1 : ℝ) / 2) / Real.log (n : ℝ) :=
    by refine le_trans hpM_hi ?_; rw [div_le_div_iff₀ (by positivity) hlogn_pos]; nlinarith only [hlogn]
  have hpM_sm : p_M ≤ 1 / (10 : ℝ) ^ 18 := by
    refine le_trans hpM_hi ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hlogn]
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hqM_le_2p : q_M ≤ 2 * p_M := by
    dsimp only [q_M]; have h := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm]); nlinarith only [h, hpM_pos, hpM_sm]
  have hqM_le_3log : q_M ≤ 3 / Real.log (n : ℝ) := by
    have h1 : 2 * p_M ≤ 2 / Real.log (n : ℝ) := by
      have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hlogn_pos (show Real.log (n : ℝ) ≤ (10 : ℝ) ^ 6 * Real.log (n : ℝ) by nlinarith only [hlogn])
      linarith only [hpM_hi, h, show 2 * (1 / Real.log (n : ℝ)) = 2 / Real.log (n : ℝ) by ring]
    linarith only [hqM_le_2p, h1, show 2 / Real.log (n : ℝ) ≤ 3 / Real.log (n : ℝ) from div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le]
  have hloc := threshold_qs_sharp_location hn hM1 hM_lt hlogn hn001 hpM_lo hpM_hi3
    (one_div_le_one_div_of_le (by linarith only [hω4]) hωhi)
    (by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4])
  dsimp only at hloc
  obtain ⟨hKall_n13, hKall94, hKall_le_K, _, _, _, hKeq_qs⟩ := hloc
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (K : ℝ) := le_trans hKall_n13 (by exact_mod_cast hKall_le_K)
  have hK_le_k : K ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk94 : (10 : ℕ) ^ 94 + 1 ≤ k := by omega
  have hk_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := le_trans hK_n13 (by exact_mod_cast hK_le_k)
  have hlogK_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hK_n13; rwa [Real.log_rpow hn_pos] at h
  have h200 : 200 / Real.log (n : ℝ) ≤ 1 / 1000 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn]
  have hK_qs_lo : (66 / 100 : ℝ) * Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (K : ℝ)) := by
    linarith only [(abs_le.mp hKeq_qs).1, hlogK_ge3, h200, hlogn]
  have hqs_lo : (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val ≤ q_M * ((n : ℝ) / (k : ℝ)) := by
    have hdiv : (n : ℝ) / (c_val * (K : ℝ)) ≤ (n : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left hn_pos.le hk_pos hk_hi_K
    have hm := mul_le_mul_of_nonneg_left hdiv hqM_pos.le
    have hrew : q_M * ((n : ℝ) / (c_val * (K : ℝ))) = (q_M * ((n : ℝ) / (K : ℝ))) / c_val := by ring
    have hstep := div_le_div_of_nonneg_right hK_qs_lo hc_pos.le
    have hpos : 0 ≤ Real.log (n : ℝ) / c_val := by positivity
    linarith only [hm, hrew, hstep, hpos,
      show (66 / 100 : ℝ) * Real.log (n : ℝ) / c_val = (66 / 100 : ℝ) * (Real.log (n : ℝ) / c_val) by ring,
      show (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val = (55 / 100 : ℝ) * (Real.log (n : ℝ) / c_val) by ring]
  have hcp_log_sm : c_val * p_M * Real.log (n : ℝ) ≤ 1 / (10 : ℝ) ^ 9 := by
    have hsr_plog : Real.sqrt (p_M * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have h := (le_div_iff₀ (show (0 : ℝ) < (10 : ℝ) ^ 6 * Real.log (n : ℝ) by positivity)).mp hpM_hi
      nlinarith only [h]
    have hm := mul_le_mul hc_p_sm hsr_plog (Real.sqrt_nonneg _) (by positivity)
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hm; linarith only [hm]
  have hs_ge_log2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ) := by
    have h1 : (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val ≤ (2 * p_M) * ((n : ℝ) / (k : ℝ)) :=
      le_trans hqs_lo (mul_le_mul_of_nonneg_right hqM_le_2p (by positivity))
    have h2 : (55 / 100 : ℝ) * Real.log (n : ℝ) ≤ 2 * (c_val * p_M) * ((n : ℝ) / (k : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right h1 hc_pos.le
      rw [div_mul_cancel₀ _ hc_pos.ne'] at hm
      linarith only [hm, show 2 * p_M * ((n : ℝ) / (k : ℝ)) * c_val = 2 * (c_val * p_M) * ((n : ℝ) / (k : ℝ)) by ring]
    have h3 := mul_le_mul_of_nonneg_right h2 hlogn_pos.le
    have hrew : 2 * (c_val * p_M) * ((n : ℝ) / (k : ℝ)) * Real.log (n : ℝ)
        = 2 * (c_val * p_M * Real.log (n : ℝ)) * ((n : ℝ) / (k : ℝ)) := by ring
    have h4 : 2 * (c_val * p_M * Real.log (n : ℝ)) * ((n : ℝ) / (k : ℝ)) ≤ (2 / (10 : ℝ) ^ 9) * ((n : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hcp_log_sm]) (by positivity)
    nlinarith only [h3, hrew, h4, sq_nonneg (Real.log (n : ℝ))]
  have hkn : k ≤ n := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by nlinarith only [hs_ge_log2, hlogn]
    exact_mod_cast (one_le_div hk_pos).mp h1
  set t_eq : ℝ := 1 - 1 / (2 * (k : ℝ))
  have heq_tame : equitableColorings n k = tameColorings n k t_eq (k : ℝ) :=
    equitableColorings_eq_tameColorings (n := n) (k := k) hk1
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hZeq_exp : gnmExp n M (fun G => Z_eq G k)
      = gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_eq (k : ℝ)) G : ℝ)) / (k.factorial : ℝ) := by
    rw [← heq_tame]; unfold Z_eq equitableColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
  have hZeq2_exp : gnmExp n M (fun G => (Z_eq G k) ^ 2)
      = gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_eq (k : ℝ)) G : ℝ) ^ 2) / (k.factorial : ℝ) ^ 2 := by
    rw [← heq_tame]; unfold Z_eq equitableColoringCount gnmExp; simp_rw [div_pow]; rw [← Finset.sum_div, div_right_comm]
  have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_n13; rwa [Real.log_rpow hn_pos] at h
  have hteq_nn : 0 ≤ t_eq := by
    dsimp only [t_eq]
    have : 1 / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1]
    linarith only [this]
  have hteq_le1 : t_eq ≤ 1 := by dsimp only [t_eq]; linarith [show 0 ≤ 1 / (2 * (k : ℝ)) by positivity]
  have ht1_le : t_eq ≤ Real.sqrt ((9 / 4 : ℝ) * Real.log (k : ℝ) / q_M) := by
    refine le_trans hteq_le1 ?_
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, one_le_div hqM_pos]
    have hq1 : q_M ≤ 1 := by linarith only [hqM_le_2p, hpM_sm]
    nlinarith only [hq1, hlogk_ge3, hlogn]
  have hL2_le : (k : ℝ) ≤ 2 * (k : ℝ) / q_M := by
    have hq1 : q_M ≤ 1 := by linarith only [hqM_le_2p, hpM_sm]
    rw [le_div_iff₀ hqM_pos]; nlinarith only [hq1, hk_pos]
  have hA_sub : tameColorings n k t_eq (k : ℝ) ⊆
      tameColorings n k (Real.sqrt ((9 / 4 : ℝ) * Real.log (k : ℝ) / q_M)) (2 * (k : ℝ) / q_M) := by
    intro σ hσ; rw [tameColorings, Finset.mem_filter] at hσ ⊢
    exact ⟨Finset.mem_univ _, fun c => le_trans (hσ.2.1 c) ht1_le, le_trans hσ.2.2 hL2_le⟩
  refine ⟨hk_n13, hkn, ?_⟩
  by_cases hsub : 2 * Real.log (k : ℝ) - q_M * ((n : ℝ) / (k : ℝ)) ≤ p_M ^ (1 / 4 : ℝ)
  · -- **SUBCASE (i):** Monotonicity gives `|q_M * (n / k') - 2 * log k'| ≤ 1 / 100` for ALL `k' ∈ [K, k]`!
    have hp14_sm : p_M ^ (1 / 4 : ℝ) ≤ 1 / 100 := by
      have h1 : p_M ≤ (1 / 100 : ℝ) ^ (4 : ℝ) := by norm_num; linarith only [hpM_sm]
      have h2 := Real.rpow_le_rpow hpM_pos.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
    have hqs_Icc : ∀ k' : ℕ, K ≤ k' → k' ≤ k → |q_M * ((n : ℝ) / (k' : ℝ)) - 2 * Real.log (k' : ℝ)| ≤ 1 / 100 := by
      intro k' hk'1 hk'2
      have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq_lo' : q_M * ((n : ℝ) / (k : ℝ)) ≤ q_M * ((n : ℝ) / (k' : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le hk'_pos (by exact_mod_cast hk'2)) hqM_pos.le
      have hq_hi' : q_M * ((n : ℝ) / (k' : ℝ)) ≤ q_M * ((n : ℝ) / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le hK_pos (by exact_mod_cast hk'1)) hqM_pos.le
      have hlog_lo' : Real.log (K : ℝ) ≤ Real.log (k' : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast hk'1)
      have hlog_hi' : Real.log (k' : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hk'_pos (by exact_mod_cast hk'2)
      exact abs_le.mpr ⟨by linarith only [hq_lo', hlog_hi', hsub, hp14_sm],
        by linarith only [hq_hi', hlog_lo', (abs_le.mp hKeq_qs).2, h200]⟩
    have hqs_close : |q_M * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100 := hqs_Icc k hK_le_k le_rfl
    have hs_lo_all : ∀ k' : ℕ, K ≤ k' → k' ≤ k → (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k' : ℝ) := by
      intro k' hk'1 hk'2
      have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / (k' : ℝ) :=
        div_le_div_of_nonneg_left hn_pos.le hk'_pos (by exact_mod_cast hk'2)
      nlinarith only [hs_ge_log2, hdiv]
    have hstep_eq : ∀ k' : ℕ, K ≤ k' → k' < k →
        Z_eq_gnm n M k' * Real.exp (4 * ((n : ℝ) / (k : ℝ))) ≤ Z_eq_gnm n M (k' + 1) := by
      intro k' hk'1 hk'2
      have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk'_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k' : ℝ) := le_trans hK_n13 (by exact_mod_cast hk'1)
      have hk'100 : 100 ≤ k' := by omega
      have hFM : equitableMonoPairs n k' + M ≤ n.choose 2 := by
        have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
          rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hnR]
        have hFeq := equitableMonoPairs_le_ns_half (n := n) (by omega : 1 ≤ k')
        have hs_le : (n : ℝ) / (k' : ℝ) ≤ (n : ℝ) / 100 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast hk'100)
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hF_le : (equitableMonoPairs n k' : ℝ) ≤ (n.choose 2 : ℝ) / 2 := by nlinarith only [hFeq, hs_le, hnR, hN_ge, hn_pos]
        have hM_le : (M : ℝ) ≤ (n.choose 2 : ℝ) / 4 := by
          have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
        exact_mod_cast (show ((equitableMonoPairs n k' + M : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) by push_cast; linarith only [hF_le, hM_le, hN_pos])
      have hs'_ge : (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / ((k' + 1 : ℕ) : ℝ) := hs_lo_all (k' + 1) (by omega) (by omega)
      have hs'_nat : (1 / 8 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ ((n / (k' + 1) : ℕ) : ℝ) := by
        have hdiv : (n : ℝ) / ((k' + 1 : ℕ) : ℝ) - 1 ≤ ((n / (k' + 1) : ℕ) : ℝ) := by
          have h := Nat.div_add_mod n (k' + 1); have hm := Nat.mod_lt n (show 0 < k' + 1 by omega)
          have hR : ((k' + 1 : ℕ) : ℝ) * ((n / (k' + 1) : ℕ) : ℝ) + ((n % (k' + 1) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h
          have hmR : ((n % (k' + 1) : ℕ) : ℝ) < ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast hm
          rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k' + 1))]; nlinarith only [hR, hmR]
        nlinarith only [hdiv, hs'_ge, hlogn]
      have hs0_ge : (n : ℝ) / (k : ℝ) - 1 ≤ ((n / k' : ℕ) : ℝ) := by
        have h1 : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / (k' : ℝ) := div_le_div_of_nonneg_left hn_pos.le hk'_pos (by exact_mod_cast hk'2.le)
        have hdiv : (n : ℝ) / (k' : ℝ) - 1 ≤ ((n / k' : ℕ) : ℝ) := by
          have h := Nat.div_add_mod n k'; have hm := Nat.mod_lt n (show 0 < k' by omega)
          have hR : (k' : ℝ) * ((n / k' : ℕ) : ℝ) + ((n % k' : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h
          have hmR : ((n % k' : ℕ) : ℝ) < (k' : ℝ) := by exact_mod_cast hm
          rw [sub_le_iff_le_add, div_le_iff₀ hk'_pos]; nlinarith only [hR, hmR]
        linarith only [h1, hdiv]
      have hsk_ge : (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ) := hs_lo_all k hK_le_k le_rfl
      have hsk_le_s' : (n : ℝ) / (k : ℝ) ≤ ((n / (k' + 1) : ℕ) : ℝ) + 1 := by
        have h1 : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / ((k' + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show k' + 1 ≤ k by omega))
        have hdiv : (n : ℝ) / ((k' + 1 : ℕ) : ℝ) - 1 ≤ ((n / (k' + 1) : ℕ) : ℝ) := by
          have h := Nat.div_add_mod n (k' + 1); have hm := Nat.mod_lt n (show 0 < k' + 1 by omega)
          have hR : ((k' + 1 : ℕ) : ℝ) * ((n / (k' + 1) : ℕ) : ℝ) + ((n % (k' + 1) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h
          have hmR : ((n % (k' + 1) : ℕ) : ℝ) < ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast hm
          rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k' + 1))]; nlinarith only [hR, hmR]
        linarith only [h1, hdiv]
      have hlogk'_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k' : ℝ) := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk'_n13; rwa [Real.log_rpow hn_pos] at h
      by_cases hcase : n / k' ≤ k'
      · have hs0_1 : 1 ≤ n / k' := by exact_mod_cast (show (1 : ℝ) ≤ ((n / k' : ℕ) : ℝ) by nlinarith only [hs0_ge, hsk_ge, hlogn])
        have hst := zero_stirling_step_eq_ge_sqrt (by omega) (by omega) (by omega) hs0_1 hcase hM_lt hFM
        dsimp only at hst
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n M k')) hst
        have hε_le : max (0 : ℝ) (2 * Real.log (k' : ℝ) - q_M * ((n : ℝ) / (k' : ℝ))) ≤ 1 / 100 :=
          max_le (by norm_num) (by linarith only [(abs_le.mp (hqs_Icc k' hk'1 hk'2.le)).1])
        have hs0_big : Real.exp 10 ≤ ((n / k' : ℕ) : ℝ) := by
          have h1 : Real.exp 10 ≤ (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
            have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 10
            rw [← Real.exp_natCast_mul] at h2; norm_num at h2; nlinarith only [h2, hlogn]
          nlinarith only [h1, hs0_ge, hsk_ge, hlogn]
        have hlogs0 : (10 : ℝ) ≤ Real.log ((n / k' : ℕ) : ℝ) := by
          have h := Real.log_le_log (Real.exp_pos 10) hs0_big; rwa [Real.log_exp] at h
        have h3log : 3 * Real.log (n : ℝ) ≤ (n : ℝ) / (k : ℝ) := by nlinarith only [hsk_ge, hlogn]
        have hs0_ge_half : (1 / 2 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ ((n / k' : ℕ) : ℝ) := by nlinarith only [hs0_ge, hsk_ge, hlogn]
        nlinarith only [hlogs0, hε_le, h3log, hs0_ge_half, hsk_ge, hlogn]
      · push Not at hcase
        have hst := zero_stirling_step_eq_lt_sqrt hn hk'100 hcase (by nlinarith only [hs'_nat, hlogn])
          hM_lt hFM (by linarith only [(abs_le.mp (hqs_Icc k' hk'1 hk'2.le)).1])
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n M k')) hst
        have hs'_ge_half : (1 / 2 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ ((n / (k' + 1) : ℕ) : ℝ) := by nlinarith only [hsk_le_s', hsk_ge, hlogn]
        nlinarith only [hs'_ge_half, hlogk'_ge3, hlogn, hsk_ge]
    have hZeq_step : Z_eq_gnm n M K * Real.exp (4 * ((n : ℝ) / (k : ℝ))) ≤ Z_eq_gnm n M k := by
      have haux : ∀ j : ℕ, K + 1 ≤ j → j ≤ k → Z_eq_gnm n M K * Real.exp (4 * ((n : ℝ) / (k : ℝ))) ≤ Z_eq_gnm n M j := by
        intro j hj1 hj2
        induction j, hj1 using Nat.le_induction with
        | base => exact hstep_eq K le_rfl (by omega)
        | succ j hj1' ih =>
          have h1 := ih (by omega); have h2 := hstep_eq j (by omega) (by omega)
          have h3 : Z_eq_gnm n M j ≤ Z_eq_gnm n M j * Real.exp (4 * ((n : ℝ) / (k : ℝ))) :=
            le_mul_of_one_le_right (Z_eq_gnm_nonneg n M j) (Real.one_le_exp (by positivity))
          exact le_trans h1 (le_trans h3 h2)
      exact haux k hk_lo_K le_rfl
    have hK_spec := K_eq_gnm_spec (n := n) (m := M) (η := 1 / ω_val) (by omega) hM_lt.le
      (by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4])
    have hZeq_big : 4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ))) ≤ Z_eq_gnm n M k := by
      have h1 : (1 / ω_val) * Real.exp (4 * ((n : ℝ) / (k : ℝ))) ≤ Z_eq_gnm n M k :=
        le_trans (mul_le_mul_of_nonneg_right hK_spec.2.2.1 (Real.exp_pos _).le) hZeq_step
      refine le_trans ?_ h1
      have hlog4ω : 4 * Real.log (n : ℝ) * ω_val ≤ Real.exp (2 * ((n : ℝ) / (k : ℝ))) := by
        have h1' : (Real.log (n : ℝ)) ^ 2 ≤ 2 * ((n : ℝ) / (k : ℝ)) := by nlinarith only [hs_ge_log2]
        have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * ((n : ℝ) / (k : ℝ)) by positivity) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum; norm_num at hsum
        have hs4 : (4 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by nlinarith only [h1', hlogn]
        nlinarith only [hsum, hs4, hs_ge_log2, hωhi, hlogn]
      have hcoeff : 4 * Real.log (n : ℝ) ≤ (1 / ω_val) * Real.exp (2 * ((n : ℝ) / (k : ℝ))) := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by linarith only [hω4])]; exact hlog4ω
      have h2 := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos (2 * ((n : ℝ) / (k : ℝ)))).le
      rw [mul_assoc (1 / ω_val), ← Real.exp_add, show 2 * ((n : ℝ) / (k : ℝ)) + 2 * ((n : ℝ) / (k : ℝ)) = 4 * ((n : ℝ) / (k : ℝ)) by ring] at h2
      exact h2
    have hEZ_eq : gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_eq (k : ℝ)) G : ℝ)) / (k.factorial : ℝ)
        = Z_eq_gnm n M k := by rw [← heq_tame, Z_eq_gnm_eq_div_factorial]; rfl
    have hEZ_ge1 : 1 ≤ gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_eq (k : ℝ)) G : ℝ)) / (k.factorial : ℝ) := by
      rw [hEZ_eq]
      have h1 : (1 : ℝ) ≤ 4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ))) := by
        nlinarith only [hlogn, Real.one_le_exp (show 0 ≤ 2 * ((n : ℝ) / (k : ℝ)) by positivity)]
      exact le_trans h1 hZeq_big
    have hsm := generic_subset_second_moment_unified_coarse (ε := 1) zero_lt_one (by norm_num) hn hk1 hkn hM1 hM_lt
      (by rw [max_eq_left (by norm_num)]; exact hlogn) hn001 hlog2_rpow hpM_lo hpM_hi15 hqs_close
      hteq_nn (by convert ht1_le using 2; norm_num; rfl) (by convert hA_sub using 3; norm_num; rfl) hEZ_ge1
    dsimp only at hsm
    refine ⟨?_, ?_⟩
    · rw [hZeq_exp]; exact div_pos hsm.1 hfac_pos
    · rw [hZeq2_exp, hZeq_exp, div_pow, div_div_div_cancel_right₀ (pow_pos hfac_pos 2).ne']
      have hrem : ((k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_eq (k : ℝ)) G : ℝ)))
          * (4 * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) ≤ 1 / Real.log (n : ℝ) := by
        have hinv : (k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount (tameColorings n k t_eq (k : ℝ)) G : ℝ))
            ≤ 1 / (4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) := by
          rw [div_le_div_iff₀ hsm.1 (by positivity), one_mul]
          have := (le_div_iff₀ hfac_pos).mp (by rwa [hEZ_eq] : 4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ))) ≤ _)
          rwa [mul_comm]
        have hm := mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ 4 * Real.exp (2 * ((n : ℝ) / (k : ℝ))))
        have hrw : 1 / (4 * Real.log (n : ℝ) * Real.exp (2 * ((n : ℝ) / (k : ℝ))))
            * (4 * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) = 1 / Real.log (n : ℝ) := by
          field_simp [hlogn_pos.ne', (Real.exp_pos (2 * ((n : ℝ) / (k : ℝ)))).ne']
        linarith only [hm, hrw]
      linarith only [hsm.2, hrem, show 1 + 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 1 + 3 / Real.log (n : ℝ) by ring]
  · -- **SUBCASE (ii):** `p_M^{1/4} < 2 * log k - q_M * s` ⇒ `extended_subset_second_moment_subcase_ii`!
    push Not at hsub
    have hsm := extended_subset_second_moment_subcase_ii hn hk94 hkn hM1 hM_lt hlogn hn001 hlog2_rpow
      hc1 hc_hi hk_n13 hpM_lo hpM_hi hc_p_sm hqs_lo hsub hteq_nn ht1_le (by rw [heq_tame]) hA_sub
    refine ⟨?_, ?_⟩
    · rw [hZeq_exp]; exact div_pos hsm.1 hfac_pos
    · rw [hZeq2_exp, hZeq_exp, div_pow, div_div_div_cancel_right₀ (pow_pos hfac_pos 2).ne']
      exact hsm.2

end ChiGnpE2E
