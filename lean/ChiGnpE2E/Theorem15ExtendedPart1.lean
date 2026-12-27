module

public import ChiGnpE2E.Theorem15Part1LLNAndCLT
public import ChiGnpE2E.Theorem15ExtendedSecondMoment
import Mathlib.Tactic

@[expose] public section

/-!
# Theorem 1.5 Part 1 on the Extended `k`-Window `[K + 1, c_n K]`

Paper 13 v3 (*Sharp Concentration and Gaussian Fluctuations of the Chromatic Number of Random Graphs*):
extends Theorem 1.5(1) — uniform-`M` LLN, conditional LLN in `G(n, p)`, unit-edge linearization with the
explicit Astra M5 `O(c_n * ω₀ * √p / log k)` error bound, Log-Normal CLT, and unconditional LLN failure —
from `[K + 1, K + K / (1000 log n)]` out to `[K(n, M) + 1, c_n * K(n, M)]` (and `[K_eq + 1, c_n * K_eq]`)
for every sequence `1 ≤ c_n = o(min((p log n)^{-1/2}, log n))` when `n^{-2/3} (log n)^2 ≤ p(n) ≪ (log n)^{-1}`.

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

open scoped Classical BigOperators
open Filter Topology

namespace ChiGnpE2E

/-- Uniform concentration for the ordinary and equitable extended windows. -/
theorem thm_1_5_1_lln_uniform_gnm_extended {δ : ℝ} (hδ : 0 < δ)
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
          let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
          let q_M : ℝ := -Real.log (1 - p_M)
          (∀ k : ℕ, K_gnm n M (1 / ω n) + 1 ≤ k →
            (k : ℝ) ≤ c n * (K_gnm n M (1 / ω n) : ℝ) →
            let t_cap : ℝ := Real.sqrt ((9 / 4 : ℝ) * Real.log (k : ℝ) / q_M)
            let L2_cap : ℝ := 2 * (k : ℝ) / q_M
            gnmProb n M (fun G => δ ≤ |Z_tame G k t_cap L2_cap / gnmExp n M (fun H => Z_tame H k t_cap L2_cap) - 1|) ≤ η ∧
            gnmProb n M (fun G => δ ≤ |Z_surj G k / gnmExp n M (fun H => Z_surj H k) - 1|) ≤ η ∧
            gnmProb n M (fun G => δ ≤ |Z_all G k / gnmExp n M (fun H => Z_all H k) - 1|) ≤ η ∧
            gnmProb n M (fun G => δ ≤ |Y_all G k / gnmExp n M (fun H => Y_all H k) - 1|) ≤ η) ∧
          (∀ k : ℕ, K_eq_gnm n M (1 / ω n) + 1 ≤ k →
            (k : ℝ) ≤ c n * (K_eq_gnm n M (1 / ω n) : ℝ) →
            gnmProb n M (fun G => δ ≤ |Z_eq G k / gnmExp n M (fun H => Z_eq H k) - 1|) ≤ η) := by
  intro η hη
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) (100 / (δ ^ 2 * η)) ≤ Real.log (n : ℝ) :=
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
  have hgap_ev : ∀ᶠ n : ℕ in atTop,
      4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(1 / 32 : ℝ)) ≤ min (δ / 3) (δ * η / 6) := by
    have h1 : Tendsto (fun n : ℕ => 4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(1 / 32 : ℝ))) atTop (nhds 0) := by
      have hrw : (fun n : ℕ => 4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(1 / 32 : ℝ)))
          =ᶠ[atTop] (fun n : ℕ => 4 * (n : ℝ) ^ (-(1 / 96 : ℝ))) := by
        filter_upwards [eventually_ge_atTop 1] with n _
        rw [← Real.rpow_mul (Nat.cast_nonneg n)]; congr 2; ring
      refine Tendsto.congr' hrw.symm ?_
      have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 96 : ℝ))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 96)).comp tendsto_natCast_atTop_atTop
      simpa using h0.const_mul 4
    exact h1.eventually (Iic_mem_nhds (lt_min (by positivity) (by positivity)))
  filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hlog2_ev, hp_lo, hp_sm_ev,
    hc_lo, hcp_ev, hclog_ev, hω_top.eventually_ge_atTop 4, hω_ub, hgap_ev] with
    n hn hlog_all hn001 hlog2r hplo hpsml hc1 hcp_sm hclog_sm hω4 hωhi hgap_n
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_all
  have hlog_η : 100 / (δ ^ 2 * η) ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog_all
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc_hi : c n ≤ Real.log (n : ℝ) / 1000 := by
    have h := (div_le_iff₀ hlogn_pos).mp hclog_sm; linarith only [h]
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
  have hp_hi_base : p n ≤ 1 / (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (10 : ℝ) ^ 6)).mp hpsml,
      show p n * (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ)) = p n * Real.log (n : ℝ) * (2 * (10 : ℝ) ^ 6) by ring]
  have hp_lt1 : p n < 1 := lt_of_le_of_lt hp_hi_base (by rw [div_lt_one (by positivity)]; nlinarith only [hlogn12])
  have hwin_sm : ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ (1 / 4 : ℝ) * (p n * (n.choose 2 : ℝ)) := by
    have hpN_ge : 16 * (Real.log (n : ℝ)) ^ 2 ≤ p n * (n.choose 2 : ℝ) := by
      have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) ≤ p n * (n.choose 2 : ℝ) :=
        mul_le_mul hplo hN_ge (by positivity) hp_pos.le
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      have h43 : (64 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
        have := le_trans (show (64 : ℝ) ≤ (10 : ℝ) ^ 6 by norm_num) hn001
        exact le_trans this (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
      have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
          = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
      rw [hrw] at h1; nlinarith only [h1, h43, sq_nonneg (Real.log (n : ℝ))]
    have hsq1 : Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p n), hN_pos])
    have ha : 4 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith only [hpN_ge]
    have hb := mul_le_mul hωhi hsq1 (Real.sqrt_nonneg _) hlogn_pos.le
    have hc := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (p n * (n.choose 2 : ℝ)) by linarith only [ha])
      (Real.sqrt_nonneg (p n * (n.choose 2 : ℝ)))
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hc
    linarith only [hb, hc]
  intro M hM_le hM_win
  have hM_ab := abs_le.mp hM_win
  have hpM_ge_p : (3 / 4 : ℝ) * p n ≤ (M : ℝ) / (n.choose 2 : ℝ) :=
    (le_div_iff₀ hN_pos).mpr (by linarith only [hM_ab.1, hwin_sm])
  have hpM_le_2p : (M : ℝ) / (n.choose 2 : ℝ) ≤ (5 / 4 : ℝ) * p n :=
    (div_le_iff₀ hN_pos).mpr (by linarith only [hM_ab.2, hwin_sm])
  have hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ) := by
    nlinarith only [hpM_ge_p, hplo, hp_pos]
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
    have hpos : (1 : ℝ) ≤ (M : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hpM_lo hN_pos.le; rw [div_mul_cancel₀ _ hN_pos.ne'] at h1
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 by positivity)
      have hrw : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
          = ((n : ℝ) ^ (4 / 3 : ℝ) / 8) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
      rw [hrw] at h2; nlinarith only [h1, h2, h43, hlogn12]
    exact_mod_cast hpos
  have hM_lt : M < n.choose 2 := by
    have h1 : (M : ℝ) / (n.choose 2 : ℝ) < 1 := lt_of_le_of_lt hpM_hi (by rw [div_lt_one (by positivity)]; nlinarith only [hlogn12])
    exact_mod_cast (div_lt_one hN_pos).mp h1
  have h9_log : (9 / δ ^ 2) * (3 / Real.log (n : ℝ)) ≤ η / 2 := by
    have h1 : 100 ≤ δ ^ 2 * η * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (show 0 < δ ^ 2 * η by positivity)).mp hlog_η]
    rw [show (9 / δ ^ 2) * (3 / Real.log (n : ℝ)) = 27 / (δ ^ 2 * Real.log (n : ℝ)) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h1]
  refine ⟨?_, ?_⟩
  · intro k hk_lo hk_hi
    have hsm := extended_second_moment_single hn hM1 hM_lt hlogn12 hn001 hlog2 hc1 hc_hi hpM_lo hpM_hi hcp_M hω4 hωhi hk_lo hk_hi
    dsimp only at hsm
    obtain ⟨_, _, htcap_lt, hk_n13, _, hEpos, hgap_k, hrat⟩ := hsm
    set p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
    set q_M : ℝ := -Real.log (1 - p_M)
    set t_cap : ℝ := Real.sqrt ((9 / 4 : ℝ) * Real.log (k : ℝ) / q_M)
    set L2_cap : ℝ := 2 * (k : ℝ) / q_M
    have hgap_k' : 4 * (k : ℝ) ^ (-(1 / 32 : ℝ)) ≤ min (δ / 3) (δ * η / 6) := by
      have hmono : (k : ℝ) ^ (-(1 / 32 : ℝ)) ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(1 / 32 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hk_n13 (by norm_num)
      linarith only [hgap_n, mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 4)]
    have h3_gap : (3 / δ) * (4 * (k : ℝ) ^ (-(1 / 32 : ℝ))) ≤ η / 2 := by
      have h1 := le_trans hgap_k' (min_le_right _ _)
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 / δ by positivity)
      have hrw : (3 / δ) * (δ * η / 6) = η / 2 := by field_simp [hδ.ne']; ring
      linarith only [hm, hrw]
    have hsw : ∀ (Z : SimpleGraph (Fin n) → ℝ), (∀ G, Z_tame G k t_cap L2_cap ≤ Z G) →
        (∀ G, Z G ≤ Z_all G k) →
        gnmProb n M (fun G => δ ≤ |Z G / gnmExp n M Z - 1|) ≤ η := fun Z h1 h2 =>
      le_trans (gnmProb_ratio_lln_of_sandwich hM_le (fun G => Z_tame G k t_cap L2_cap) Z (fun G => Z_all G k)
        hδ (le_trans hgap_k' (min_le_left _ _)) h1 h2 hEpos hrat hgap_k) (by linarith only [h9_log, h3_gap])
    have hY_eq : gnmProb n M (fun G => δ ≤ |Y_all G k / gnmExp n M (fun H => Y_all H k) - 1|)
        = gnmProb n M (fun G => δ ≤ |Z_all G k / gnmExp n M (fun H => Z_all H k) - 1|) := by
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hEZ : gnmExp n M (fun H => Z_all H k) = gnmExp n M (fun H => Y_all H k) / (k.factorial : ℝ) := by
        unfold Z_all gnmExp; rw [← Finset.sum_div, div_right_comm]
      congr 1; ext G; rw [hEZ]; unfold Z_all; rw [div_div_div_cancel_right₀ hfac_pos.ne']
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hsw _ (fun _ => le_rfl) (fun G => le_trans (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).1 (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).2)
    · exact hsw _ (fun G => (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).1) (fun G => (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).2)
    · exact hsw _ (fun G => le_trans (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).1 (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).2) (fun _ => le_rfl)
    · rw [hY_eq]
      exact hsw _ (fun G => le_trans (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).1 (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_cap) htcap_lt G).2) (fun _ => le_rfl)
  · intro k hk_lo hk_hi
    have hsm := extended_eq_second_moment_single hn hM1 hM_lt hlogn12 hn001 hlog2 hc1 hc_hi hpM_lo hpM_hi hcp_M hω4 hωhi hk_lo hk_hi
    have hch := gnmProb_chebyshev_ratio_lln hM_le (fun G => Z_eq G k) hsm.2.2.1 hδ
    have hsub1 : gnmExp n M (fun G => (Z_eq G k) ^ 2) / (gnmExp n M (fun G => Z_eq G k)) ^ 2 - 1 ≤ 3 / Real.log (n : ℝ) := by
      linarith only [hsm.2.2.2]
    have h1 := le_trans hch (mul_le_mul_of_nonneg_left hsub1 (by positivity))
    have h2 : (1 / δ ^ 2) * (3 / Real.log (n : ℝ)) ≤ (9 / δ ^ 2) * (3 / Real.log (n : ℝ)) := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg δ)) (by positivity)
    linarith only [h1, h2, h9_log, hη]

/-- **THEOREM 1.5(1) — CONDITIONAL LLN IN `G(n, p)`:**
Integrating `thm_1_5_1_lln_uniform_gnm_extended` over `M = e(G) ∈ 𝓜` gives the conditional LLN
`Z(G) / E[Z | e(G)] → 1` in probability under `G(n, p)` for `Z ∈ {Z_surj, Z_all, Y_all}`
(for any extended-window sequence `k(n)` in `[K(n, M_plus) + 1, c_n * K(n, M_minus)]`)
and for `Z_eq` (for `k_eq(n)` in `[K_eq(n, M_plus) + 1, c_n * K_eq(n, M_minus)]`). -/
theorem thm_1_5_1_cond_lln_gnp_extended {δ : ℝ} (hδ : 0 < δ)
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
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        δ ≤ |Z_surj G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_surj H (k n)) - 1|)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        δ ≤ |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1|)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        δ ≤ |Y_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Y_all H (k n)) - 1|)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        δ ≤ |Z_eq G (k_eq n) / gnmExp n G.edgeFinset.card (fun H => Z_eq H (k_eq n)) - 1|)) atTop (nhds 0) := by
  have hunif := thm_1_5_1_lln_uniform_gnm_extended hδ p ω c hp_lo hp_log hc_lo hc_p hc_log hω_top hω_ub
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  have hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [eventually_ge_atTop 10, hp_lo, hlog_big] with n _ hlo hlog
    have : 0 < Real.log (n : ℝ) := by linarith only [hlog]
    exact lt_of_lt_of_le (by positivity) hlo
  have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
    filter_upwards [hp_log.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)), hlog_big] with n hhi hlog
    nlinarith only [hhi, hlog]
  have hwin : Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
          ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)))) atTop (nhds 1) :=
    tendsto_gnpProb_edgeCard_window p ω hp0 hp1 hω_top
  -- Helper: from uniform `gnmProb ≤ η / 2` on the edge window, deduce `gnpProb → 0`:
  have hreduce : ∀ (E : (n : ℕ) → SimpleGraph (Fin n) → Prop),
      (∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        gnmProb n M (E n) ≤ η) →
      Tendsto (fun n : ℕ => gnpProb n (p n) (E n)) atTop (nhds 0) := by
    intro E hE
    rw [Metric.tendsto_atTop]
    intro η hη
    have hE' := hE (η / 2) (by positivity)
    have hwin' : ∀ᶠ n : ℕ in atTop,
        1 - η / 4 ≤ gnpProb n (p n) (fun G =>
          |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
            ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))) :=
      hwin.eventually (Ici_mem_nhds (by linarith))
    have hall : ∀ᶠ n : ℕ in atTop, dist (gnpProb n (p n) (E n)) 0 < η := by
      filter_upwards [hp0, hp1, hE', hwin'] with n hp_pos hp_lt1 hEn hwn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (gnpProb_nonneg hp_pos.le hp_lt1.le _)]
      set W : SimpleGraph (Fin n) → Prop := fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
          ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
      have hdecomp := gnpProb_eq_sum_gnmProb n (p n) (E n)
      have hW_decomp := gnpProb_eq_sum_gnmProb n (p n) W
      have h1_eq : ∑ M ∈ Finset.range (n.choose 2 + 1), gnpProb n (p n) (fun G => G.edgeFinset.card = M) = 1 := by
        have h := gnpProb_eq_sum_gnmProb n (p n) (fun _ => True)
        rw [show gnpProb n (p n) (fun _ => True) = 1 from by simpa [gnpProb] using gnpProb_univ n (p n)] at h
        have h2 : ∑ M ∈ Finset.range (n.choose 2 + 1), gnpProb n (p n) (fun G => G.edgeFinset.card = M) * gnmProb n M (fun _ => True)
            = ∑ M ∈ Finset.range (n.choose 2 + 1), gnpProb n (p n) (fun G => G.edgeFinset.card = M) := by
          refine Finset.sum_congr rfl fun M hM => ?_
          have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
          rw [show gnmProb n M (fun _ => True) = 1 from by simpa [gnmProb] using gnmProb_univ hM_le, mul_one]
        linarith only [h, h2]
      have hsum_le : ∑ M ∈ Finset.range (n.choose 2 + 1),
            gnpProb n (p n) (fun G => G.edgeFinset.card = M) * gnmProb n M (E n)
          ≤ ∑ M ∈ Finset.range (n.choose 2 + 1),
            gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (if |(M : ℝ) - p n * (n.choose 2 : ℝ)|
              ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) then η / 2 else 1) := by
        refine Finset.sum_le_sum fun M hM => ?_
        have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
        refine mul_le_mul_of_nonneg_left ?_ (gnpProb_nonneg hp_pos.le hp_lt1.le _)
        split_ifs with hMW
        · exact hEn M hM_le hMW
        · exact gnmProb_le_one hM_le _
      have hrhs : ∑ M ∈ Finset.range (n.choose 2 + 1),
            gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (if |(M : ℝ) - p n * (n.choose 2 : ℝ)|
              ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) then η / 2 else 1)
          = (η / 2) * gnpProb n (p n) W + (1 - gnpProb n (p n) W) := by
        have hW_eq : gnpProb n (p n) W = ∑ M ∈ Finset.range (n.choose 2 + 1),
            gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (if |(M : ℝ) - p n * (n.choose 2 : ℝ)|
              ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) then (1 : ℝ) else 0) := by
          rw [hW_decomp]
          refine Finset.sum_congr rfl fun M hM => ?_
          have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
          congr 1; split_ifs with hMW
          · rw [← gnmProb_univ hM_le]; unfold gnmProb; congr 1
            refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
            ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
            exact and_iff_left_of_imp fun hcard => by dsimp only [W]; rwa [hcard]
          · rw [gnmProb_eq_exp_indicator]; unfold gnmExp; rw [div_eq_zero_iff]; left
            refine Finset.sum_eq_zero fun G hG => ?_
            have hcard : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
            have hnot : ¬ W G := by dsimp only [W]; rwa [hcard]
            simp [hnot]
        have h1mW : 1 - gnpProb n (p n) W = ∑ M ∈ Finset.range (n.choose 2 + 1),
            gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (if |(M : ℝ) - p n * (n.choose 2 : ℝ)|
              ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) then (0 : ℝ) else 1) := by
          conv_lhs => rw [← h1_eq, hW_eq]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun M _ => ?_
          split_ifs <;> ring
        rw [h1mW, hW_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun M _ => ?_
        split_ifs <;> ring
      have hW_le1 : gnpProb n (p n) W ≤ 1 := gnpProb_le_one hp_pos.le hp_lt1.le _
      have hW_nn : 0 ≤ gnpProb n (p n) W := gnpProb_nonneg hp_pos.le hp_lt1.le _
      nlinarith only [hdecomp, hsum_le, hrhs, hwn, hW_le1, hW_nn, hη]
    exact Filter.eventually_atTop.mp hall
  have hM_mono : ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M ≤ n.choose 2 →
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
      M_minus n (p n) (ω n) ≤ M ∧ M ≤ M_plus n (p n) (ω n) ∧
      K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) ≤ K_gnm n M (1 / ω n) ∧
      K_gnm n M (1 / ω n) ≤ K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) ∧
      K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) ≤ K_eq_gnm n M (1 / ω n) ∧
      K_eq_gnm n M (1 / ω n) ≤ K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) := by
    filter_upwards [eventually_ge_atTop 10, hp0, hp1, hω_top.eventually_ge_atTop 4] with n hn hp_pos hp_lt1 hω4
    intro M hM_le hM_win
    have hM_ab := abs_le.mp hM_win
    have hMlo : M_minus n (p n) (ω n) ≤ M := by
      unfold M_minus
      by_cases hneg : p n * (n.choose 2 : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ 0
      · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
      · push Not at hneg; rw [max_eq_right hneg.le]
        exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
    have hMhi : M ≤ M_plus n (p n) (ω n) := by
      unfold M_plus
      exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (n.choose 2 : ℝ) + ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
    have hMhi_le : M_plus n (p n) (ω n) ≤ n.choose 2 := min_le_right _ _
    have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
    exact ⟨hMlo, hMhi,
      K_gnm_monotone_m (by omega) hMlo hM_le hη1, K_gnm_monotone_m (by omega) hMhi hMhi_le hη1,
      K_eq_gnm_monotone_m (by omega) hMlo hM_le hη1, K_eq_gnm_monotone_m (by omega) hMhi hMhi_le hη1⟩
  have hK_range : ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M ≤ n.choose 2 →
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
      (K_gnm n M (1 / ω n) + 1 ≤ k n ∧ (k n : ℝ) ≤ c n * (K_gnm n M (1 / ω n) : ℝ)) ∧
      (K_eq_gnm n M (1 / ω n) + 1 ≤ k_eq n ∧ (k_eq n : ℝ) ≤ c n * (K_eq_gnm n M (1 / ω n) : ℝ)) := by
    filter_upwards [hM_mono, hk_lo, hk_hi, hkeq_lo, hkeq_hi, hc_lo] with n hMm hkl hkh hkeql hkeqh hc1
    intro M hM_le hM_win
    obtain ⟨_, _, hK1, hK2, hKe1, hKe2⟩ := hMm M hM_le hM_win
    refine ⟨⟨by omega, le_trans hkh (mul_le_mul_of_nonneg_left (by exact_mod_cast hK1) (by linarith only [hc1]))⟩,
      ⟨by omega, le_trans hkeqh (mul_le_mul_of_nonneg_left (by exact_mod_cast hKe1) (by linarith only [hc1]))⟩⟩
  have hgnm_card_eq : ∀ {n M : ℕ} (P : ℕ → SimpleGraph (Fin n) → Prop),
      gnmProb n M (fun G => P G.edgeFinset.card G) = gnmProb n M (P M) := by
    intro n M P; unfold gnmProb; congr 1
    refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
    ext G; simp only [graphsWithEdges, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1.2] at h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1.2]; exact h2⟩
  refine ⟨hreduce _ fun η hη => ?_, hreduce _ fun η hη => ?_, hreduce _ fun η hη => ?_, hreduce _ fun η hη => ?_⟩
  · filter_upwards [hunif η hη, hK_range] with n hu hKr M hM_le hM_win
    rw [hgnm_card_eq (fun m G => δ ≤ |Z_surj G (k n) / gnmExp n m (fun H => Z_surj H (k n)) - 1|)]
    exact ((hu M hM_le hM_win).1 (k n) (hKr M hM_le hM_win).1.1 (hKr M hM_le hM_win).1.2).2.1
  · filter_upwards [hunif η hη, hK_range] with n hu hKr M hM_le hM_win
    rw [hgnm_card_eq (fun m G => δ ≤ |Z_all G (k n) / gnmExp n m (fun H => Z_all H (k n)) - 1|)]
    exact ((hu M hM_le hM_win).1 (k n) (hKr M hM_le hM_win).1.1 (hKr M hM_le hM_win).1.2).2.2.1
  · filter_upwards [hunif η hη, hK_range] with n hu hKr M hM_le hM_win
    rw [hgnm_card_eq (fun m G => δ ≤ |Y_all G (k n) / gnmExp n m (fun H => Y_all H (k n)) - 1|)]
    exact ((hu M hM_le hM_win).1 (k n) (hKr M hM_le hM_win).1.1 (hKr M hM_le hM_win).1.2).2.2.2
  · filter_upwards [hunif η hη, hK_range] with n hu hKr M hM_le hM_win
    rw [hgnm_card_eq (fun m G => δ ≤ |Z_eq G (k_eq n) / gnmExp n m (fun H => Z_eq H (k_eq n)) - 1|)]
    exact (hu M hM_le hM_win).2 (k_eq n) (hKr M hM_le hM_win).2.1 (hKr M hM_le hM_win).2.2

set_option maxHeartbeats 800000 in
/-- **UNIFORM UNIT-EDGE LINEARIZATION FOR `log E_{G(n, M)}[Z_all]`:**
Across the full density range `n^{-2/3} (log n)^2 ≤ p(n)` with `p(n) log n → 0`, for any
`ω(n) → ∞` with `ω(n) ≤ log n`, any `ω₀(n) → ∞` with `ω₀ ≤ ω`, and any extended-window `k(n)`,
uniformly over all `M` with `|M - p n * C(n, 2)| ≤ ω₀ n * √(p n (1 - p n) C(n, 2))`:
`log E_{G(n, M)}[Z_all] - log E_{G(n, m)}[Z_all] = -(F_bal / ((1 - p) N)) * (M - m) + O(c_n ω₀ √p / log k + ω₀² / log n + k^{-1/32})`,
together with `σ_edge / ((n / k) * √p / √2) = 1 + O(1 / log n)` and `σ_edge ≥ (1/10) (log n)^{3/2}`. -/
theorem log_Z_all_unit_edge_linearization_extended
    (p ω ω₀ c : ℕ → ℝ) (k : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_log : Tendsto (fun n : ℕ => p n * Real.log (n : ℝ)) atTop (nhds 0))
    (hc_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ c n)
    (hc_p : Tendsto (fun n : ℕ => c n * Real.sqrt (p n * Real.log (n : ℝ))) atTop (nhds 0))
    (hc_log : Tendsto (fun n : ℕ => c n / Real.log (n : ℝ)) atTop (nhds 0))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hω₀_top : Tendsto ω₀ atTop atTop)
    (hω₀_le_ω : ∀ n, ω₀ n ≤ ω n)
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      (k n : ℝ) ≤ c n * (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let s : ℝ := (n : ℝ) / (k n : ℝ)
      let F_bal := equitableMonoPairs n (k n)
      let σ_e := sigma_edge n (p n) (k n)
      10000 ≤ n ∧ 1 ≤ k n ∧ k n ≤ n ∧ (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k n : ℝ) ∧
      (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s ∧
      (1 / 4 : ℝ) * Real.log (n : ℝ) / (c n * p n) ≤ s ∧
      s ≤ 3 * Real.log (n : ℝ) / p n ∧
      (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ σ_e ∧
      |σ_e / (s * Real.sqrt (p n) / Real.sqrt 2) - 1| ≤ 10 / Real.log (n : ℝ) ∧
      (∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        |Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
          + ((F_bal : ℝ) / ((1 - p n) * (n.choose 2 : ℝ))) * ((M : ℝ) - (m : ℝ))|
          ≤ 128 * c n * ω₀ n * Real.sqrt (p n) / Real.log (k n : ℝ)
            + 800 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ)
            + 16 * (k n : ℝ) ^ (-(1 / 32 : ℝ))) := by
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
  filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hlog2_ev, hp_lo, hp_sm_ev,
    hc_lo, hcp_ev, hclog_ev, hω_top.eventually_ge_atTop 4, hω_ub, hω₀_top.eventually_ge_atTop 4, hk_lo, hk_hi] with
    n hn hlogn12 hn001 hlog2r hplo hpsml hc1 hcp_sm hclog_sm hω4 hωhi hω₀4 hkl hkh
  set N := n.choose 2
  set m := Nat.floor (p n * (N : ℝ))
  set s : ℝ := (n : ℝ) / (k n : ℝ)
  set F_bal := equitableMonoPairs n (k n)
  set σ_e := sigma_edge n (p n) (k n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc_pos : 0 < c n := by linarith only [hc1]
  have hc_hi : c n ≤ Real.log (n : ℝ) / 1000 := by
    have h := (div_le_iff₀ hlogn_pos).mp hclog_sm; linarith only [h]
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]; have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hn_pos]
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
  have hω₀_le : ω₀ n ≤ ω n := hω₀_le_ω n
  have hω₀_log : ω₀ n ≤ Real.log (n : ℝ) := le_trans hω₀_le hωhi
  have hpN_ge : 16 * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by
    have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) ≤ p n * (N : ℝ) :=
      mul_le_mul hplo hN_ge (by positivity) hp_pos.le
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
    have h43 : (64 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
      have := le_trans (show (64 : ℝ) ≤ (10 : ℝ) ^ 6 by norm_num) hn001
      exact le_trans this (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
    have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
        = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
    rw [hrw] at h1; nlinarith only [h1, h43, sq_nonneg (Real.log (n : ℝ))]
  have hwin_sm1 : ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ (1 / 4 : ℝ) * (p n * (N : ℝ)) := by
    have hsq1 : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ Real.sqrt (p n * (N : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
    have ha : 4 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith only [hpN_ge]
    have hb := mul_le_mul hωhi hsq1 (Real.sqrt_nonneg _) hlogn_pos.le
    have hc := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (p n * (N : ℝ)) by linarith only [ha])
      (Real.sqrt_nonneg (p n * (N : ℝ)))
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hc
    linarith only [hb, hc]
  -- Helper: any `M` in the `ω`-window satisfies `extended_second_moment_single` at `k n`!
  have hM_sm : ∀ M : ℕ, M ≤ N →
      |(M : ℝ) - p n * (N : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) →
      let p_M : ℝ := (M : ℝ) / (N : ℝ)
      let q_M : ℝ := -Real.log (1 - p_M)
      let t_cap : ℝ := Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_M)
      let L2_cap : ℝ := 2 * (k n : ℝ) / q_M
      1 ≤ M ∧ M < N ∧ (1 / 2 : ℝ) * p n ≤ p_M ∧
      (55 / 100 : ℝ) * Real.log (n : ℝ) / c n ≤ q_M * s ∧
      q_M * s ≤ 2 * Real.log (k n : ℝ) + 1 / 100 ∧
      (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k n : ℝ) ∧
      k n ≤ n ∧
      0 < gnmExp n M (fun G => Z_tame G (k n) t_cap L2_cap) ∧
      (gnmExp n M (fun G => Z_all G (k n)) - gnmExp n M (fun G => Z_tame G (k n) t_cap L2_cap))
        / gnmExp n M (fun G => Z_tame G (k n) t_cap L2_cap) ≤ 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ)) := by
    intro M hM_le hM_win
    have hM_ab := abs_le.mp hM_win
    have hpM_ge : (1 / 2 : ℝ) * p n ≤ (M : ℝ) / (N : ℝ) := by
      have h1 : (3 / 4 : ℝ) * (p n * (N : ℝ)) ≤ (M : ℝ) := by linarith only [hM_ab.1, hwin_sm1]
      have h2 : (3 / 4 : ℝ) * p n ≤ (M : ℝ) / (N : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith only [h1])
      linarith only [h2, hp_pos]
    have hpM_le_2p : (M : ℝ) / (N : ℝ) ≤ (5 / 4 : ℝ) * p n :=
      (div_le_iff₀ hN_pos).mpr (by linarith only [hM_ab.2, hwin_sm1])
    have hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (N : ℝ) := by
      nlinarith only [hpM_ge, hplo]
    have hpM_hi : (M : ℝ) / (N : ℝ) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by
      have h1 : (5 / 4 : ℝ) * (1 / (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ))) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by
        rw [show (5 / 4 : ℝ) * (1 / (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ))) = (5 / 8 : ℝ) * (1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ))) by ring]
        have : (0 : ℝ) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by positivity
        linarith only [this]
      linarith only [hpM_le_2p, mul_le_mul_of_nonneg_left hp_hi_base (by norm_num : (0 : ℝ) ≤ 5 / 4), h1]
    have hcp_M : c n * Real.sqrt (((M : ℝ) / (N : ℝ)) * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
      have h1 : Real.sqrt (((M : ℝ) / (N : ℝ)) * Real.log (n : ℝ))
          ≤ Real.sqrt 2 * Real.sqrt (p n * Real.log (n : ℝ)) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by nlinarith only [hpM_le_2p, hp_pos, hlogn_pos])
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
      linarith only [h2, hcp_sm, mul_le_mul_of_nonneg_right hsq2 (show 0 ≤ c n * Real.sqrt (p n * Real.log (n : ℝ)) by positivity)]
    have hM1 : 1 ≤ M := by
      have h1 := mul_le_mul_of_nonneg_right hpM_lo hN_pos.le; rw [div_mul_cancel₀ _ hN_pos.ne'] at h1
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
      have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 by positivity)
      have hrw : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
          = ((n : ℝ) ^ (4 / 3 : ℝ) / 8) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
      rw [hrw] at h2; exact_mod_cast (show (1 : ℝ) ≤ (M : ℝ) by nlinarith only [h1, h2, h43, hlogn12])
    have hM_lt : M < N := by
      have h1 : (M : ℝ) / (N : ℝ) < 1 := lt_of_le_of_lt hpM_hi (by rw [div_lt_one (by positivity)]; nlinarith only [hlogn12])
      exact_mod_cast (div_lt_one hN_pos).mp h1
    have hMlo : M_minus n (p n) (ω n) ≤ M := by
      unfold M_minus
      by_cases hneg : p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ 0
      · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
      · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
    have hMhi : M ≤ M_plus n (p n) (ω n) := by
      unfold M_plus
      exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (N : ℝ) + ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
    have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
    have hMplus_le : M_plus n (p n) (ω n) ≤ n.choose 2 := min_le_right _ _
    have hK1 := K_gnm_monotone_m (by omega) hMlo hM_le hη1
    have hK2 := K_gnm_monotone_m (by omega) hMhi hMplus_le hη1
    have hsm := extended_second_moment_single (k := k n) hn hM1 hM_lt hlogn12 hn001 hlog2 hc1 hc_hi hpM_lo hpM_hi hcp_M hω4 hωhi
      (by omega) (le_trans hkh (mul_le_mul_of_nonneg_left (by exact_mod_cast hK1) hc_pos.le))
    dsimp only at hsm
    exact ⟨hM1, hM_lt, hpM_ge, hsm.1, hsm.2.1, hsm.2.2.2.1, hsm.2.2.2.2.1, hsm.2.2.2.2.2.1, hsm.2.2.2.2.2.2.1⟩
  -- Apply `hM_sm` at `m = ⌊p N⌋₊`:
  have hm_le : m ≤ N := Nat.floor_le_of_le (by nlinarith only [hp_le14, hN_pos])
  have hσ_ge1 : 1 ≤ Real.sqrt (p n * (1 - p n) * (N : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h1 : 16 * (Real.log (n : ℝ)) ^ 2 * (3 / 4 : ℝ) ≤ p n * (N : ℝ) * (1 - p n) :=
      mul_le_mul hpN_ge h1p (by norm_num) (by positivity)
    have hrw : p n * (N : ℝ) * (1 - p n) = p n * (1 - p n) * (N : ℝ) := by ring
    nlinarith only [h1, hrw, hlogn12]
  have hm_dev1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor
    · linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
    · linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]
  have hm_win : |(m : ℝ) - p n * (N : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) := by
    nlinarith only [hm_dev1, hσ_ge1, hω4]
  have hsm_m := hM_sm m hm_le hm_win
  dsimp only at hsm_m
  obtain ⟨hm1, hm_lt, hpm_ge, hqm_qs_lo, hqm_qs_hi, hk_n13, hkn, hEtm_pos, htm_gap⟩ := hsm_m
  have hk1 : 1 ≤ k n := by
    have : (1 : ℝ) ≤ (k n : ℝ) := le_trans (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)) hk_n13
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk1
  have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k n : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_n13; rwa [Real.log_rpow hn_pos] at h
  have hlogk_pos : 0 < Real.log (k n : ℝ) := by linarith only [hlogk_ge3, hlogn12]
  set p_m : ℝ := (m : ℝ) / (N : ℝ)
  set q_m : ℝ := -Real.log (1 - p_m)
  have hpm_nn : 0 ≤ p_m := by positivity
  have hpm_le_p : p_m ≤ p n := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
  have hqm_ge_p : p_m ≤ q_m := by
    dsimp only [q_m]; linarith only [log_one_sub_le (show p_m < 1 by linarith only [hpm_le_p, hp_le14])]
  have hqm_le_2p : q_m ≤ 2 * p n := by
    have hq := le_log_one_sub_quad hpm_nn (by linarith only [hpm_le_p, hp_le14])
    dsimp only [q_m]; nlinarith only [hq, hpm_nn, hpm_le_p, hp_le14, hp_pos]
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogk_le_n : Real.log (k n : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hs_lo_p : (1 / 4 : ℝ) * Real.log (n : ℝ) / (c n * p n) ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := le_trans hqm_qs_lo (mul_le_mul_of_nonneg_right hqm_le_2p hs_pos.le)
    have h2 := mul_le_mul_of_nonneg_right h1 hc_pos.le
    rw [div_mul_cancel₀ _ hc_pos.ne'] at h2
    nlinarith only [h2, hs_pos, hp_pos, hc_pos, hlogn_pos]
  have hcp_log_sm : c n * p n * Real.log (n : ℝ) ≤ 1 / (10 : ℝ) ^ 9 := by
    have hsr : Real.sqrt (p n * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith only [hpsml]
    have hm := mul_le_mul hcp_sm hsr (Real.sqrt_nonneg _) (by positivity)
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hm; linarith only [hm]
  have hs_lo6 : (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s := by
    have h1 := (div_le_iff₀ (by positivity : 0 < c n * p n)).mp hs_lo_p
    have h2 := mul_le_mul_of_nonneg_right h1 hlogn_pos.le
    have hrew : s * (c n * p n) * Real.log (n : ℝ) = (c n * p n * Real.log (n : ℝ)) * s := by ring
    have h3 : (c n * p n * Real.log (n : ℝ)) * s ≤ (1 / (10 : ℝ) ^ 9) * s :=
      mul_le_mul_of_nonneg_right hcp_log_sm hs_pos.le
    nlinarith only [h2, hrew, h3, sq_nonneg (Real.log (n : ℝ))]
  have hs_hi_p : s ≤ 3 * Real.log (n : ℝ) / p n := by
    have hpm_9 : (9 / 10 : ℝ) * p n ≤ p_m := by
      have h1 : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
      have h2 : (10 : ℝ) ≤ p n * (N : ℝ) := by nlinarith only [hpN_ge, hlogn12]
      rw [show p_m = (m : ℝ) / (N : ℝ) from rfl, le_div_iff₀ hN_pos]
      linarith only [h1, h2]
    have h1 : (9 / 10 : ℝ) * p n * s ≤ 2 * Real.log (n : ℝ) + 1 := by
      have ha := mul_le_mul_of_nonneg_right (le_trans hpm_9 hqm_ge_p) hs_pos.le
      linarith only [ha, hqm_qs_hi, hlogk_le_n]
    rw [le_div_iff₀ hp_pos]; nlinarith only [h1, hlogn12]
  -- Compute exact ratio `σ_e / (s * √p / √2)` and lower bound `σ_e ≥ (1/10) (log n)^{3/2}`!
  have hFeq_lo : (n : ℝ) * (s - 1) / 2 ≤ (F_bal : ℝ) := by
    have hge_id := equitableMonoPairs_ge_ns_sub (n := n) hk1
    have hrw : (n : ℝ) * (s - 1) / 2 = (n : ℝ) ^ 2 / (2 * (k n : ℝ)) - (n : ℝ) / 2 := by dsimp only [s]; ring
    linarith only [hge_id, hrw]
  have hFeq_hi : (F_bal : ℝ) ≤ (n : ℝ) * (s + 1) / 2 := equitableMonoPairs_le_ns_half hk1
  have hσ_ratio : |σ_e / (s * Real.sqrt (p n) / Real.sqrt 2) - 1| ≤ 10 / Real.log (n : ℝ) := by
    have hden_pos : 0 < s * Real.sqrt (p n) / Real.sqrt 2 := by positivity
    have hσ_eq : σ_e / (s * Real.sqrt (p n) / Real.sqrt 2)
        = ((F_bal : ℝ) / ((n : ℝ) * s / 2)) * Real.sqrt (((n : ℝ) ^ 2 / 2) / ((1 - p n) * (N : ℝ))) := by
      dsimp only [σ_e, sigma_edge, F_bal, N]
      have hsq1 : Real.sqrt (p n / ((1 - p n) * (n.choose 2 : ℝ)))
          = Real.sqrt (p n) / Real.sqrt ((1 - p n) * (n.choose 2 : ℝ)) := Real.sqrt_div hp_pos.le _
      have hsq2 : Real.sqrt (((n : ℝ) ^ 2 / 2) / ((1 - p n) * (n.choose 2 : ℝ)))
          = ((n : ℝ) / Real.sqrt 2) / Real.sqrt ((1 - p n) * (n.choose 2 : ℝ)) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]
      rw [hsq1, hsq2]
      have hNpos' : (0 : ℝ) < (n.choose 2 : ℝ) := hN_pos
      field_simp [hn_pos.ne', hs_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).ne',
        (Real.sqrt_pos.mpr (show 0 < (1 - p n) * (n.choose 2 : ℝ) by positivity)).ne']
      rw [Real.sq_sqrt (by norm_num)]
    rw [hσ_eq]
    have hA_lo : 1 - 1 / Real.log (n : ℝ) ≤ (F_bal : ℝ) / ((n : ℝ) * s / 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hs_ge_log : Real.log (n : ℝ) ≤ s := by nlinarith only [hs_lo6, hlogn12]
      have h1 : 1 / Real.log (n : ℝ) ≥ 1 / s := one_div_le_one_div_of_le hlogn_pos hs_ge_log
      have h2 : (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2) ≤ (n : ℝ) * (s - 1) / 2 := by
        have h3 : (1 - 1 / s) * ((n : ℝ) * s / 2) = (n : ℝ) * (s - 1) / 2 := by field_simp [hs_pos.ne']
        have hm := mul_le_mul_of_nonneg_right (show 1 - 1 / Real.log (n : ℝ) ≤ 1 - 1 / s by linarith only [h1]) (show 0 ≤ (n : ℝ) * s / 2 by positivity)
        linarith only [hm, h3]
      linarith only [h2, hFeq_lo]
    have hA_hi : (F_bal : ℝ) / ((n : ℝ) * s / 2) ≤ 1 + 1 / Real.log (n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hs_ge_log : Real.log (n : ℝ) ≤ s := by nlinarith only [hs_lo6, hlogn12]
      have h1 : 1 / s ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlogn_pos hs_ge_log
      have h2 : (n : ℝ) * (s + 1) / 2 ≤ (1 + 1 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2) := by
        have h3 : (1 + 1 / s) * ((n : ℝ) * s / 2) = (n : ℝ) * (s + 1) / 2 := by field_simp [hs_pos.ne']
        have hm := mul_le_mul_of_nonneg_right (show 1 + 1 / s ≤ 1 + 1 / Real.log (n : ℝ) by linarith only [h1]) (show 0 ≤ (n : ℝ) * s / 2 by positivity)
        linarith only [hm, h3]
      linarith only [h2, hFeq_hi]
    have hB_lo : 1 ≤ Real.sqrt (((n : ℝ) ^ 2 / 2) / ((1 - p n) * (N : ℝ))) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, one_le_div (by positivity)]
      nlinarith only [hN_le, hp_pos, hN_pos]
    have hB_hi : Real.sqrt (((n : ℝ) ^ 2 / 2) / ((1 - p n) * (N : ℝ))) ≤ 1 + 4 / Real.log (n : ℝ) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hN_lo' : (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) ≤ (N : ℝ) := by
        dsimp only [N]; rw [choose_two_cast]
        have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
        have h1 : 1 / (n : ℝ) ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlogn_pos hlog_n
        have h2 : (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) ≤ (1 - 1 / (n : ℝ)) * ((n : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)
        have hrw : (1 - 1 / (n : ℝ)) * ((n : ℝ) ^ 2 / 2) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by field_simp [hn_pos.ne']
        linarith only [h2, hrw]
      have h1m : (1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) ≤ (1 - p n) * (N : ℝ) := by
        have ha : 1 - 2 / Real.log (n : ℝ) ≤ 1 - p n := by linarith only [hp_le2]
        have h12 : 0 ≤ 1 - 2 / Real.log (n : ℝ) := by
          have : 2 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
          linarith only [this]
        have h11 : 0 ≤ (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) := by
          have : 1 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
          exact mul_nonneg (by linarith only [this]) (by positivity)
        have hb := mul_le_mul ha hN_lo' h11 (by linarith only [hp_le14])
        linarith only [hb, show (1 - 2 / Real.log (n : ℝ)) * ((1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2))
          = (1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) by ring]
      have hsq_ge : 1 ≤ (1 + 4 / Real.log (n : ℝ)) ^ 2 * ((1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ))) := by
        set u := 1 / Real.log (n : ℝ)
        have hu_pos : 0 < u := one_div_pos.mpr hlogn_pos
        have hu_sm : u ≤ 1 / 100 := by
          dsimp only [u]; rw [one_div_le_one_div hlogn_pos (by norm_num)]; linarith only [hlogn12]
        have hrw : (1 + 4 * u) ^ 2 * ((1 - 2 * u) * (1 - u)) - 1
            = u * (5 - 6 * u - 32 * u ^ 2 + 32 * u ^ 3) := by ring
        have hpos : 0 ≤ 5 - 6 * u - 32 * u ^ 2 + 32 * u ^ 3 := by nlinarith only [hu_pos, hu_sm]
        have hmul : 0 ≤ u * (5 - 6 * u - 32 * u ^ 2 + 32 * u ^ 3) := mul_nonneg hu_pos.le hpos
        have hu4 : 4 / Real.log (n : ℝ) = 4 * u := by dsimp only [u]; ring
        have hu2 : 2 / Real.log (n : ℝ) = 2 * u := by dsimp only [u]; ring
        rw [hu4, hu2]; linarith only [hrw, hmul]
      have hm1 := mul_le_mul_of_nonneg_left h1m (sq_nonneg (1 + 4 / Real.log (n : ℝ)))
      have hm2 := mul_le_mul_of_nonneg_right hsq_ge (show 0 ≤ (n : ℝ) ^ 2 / 2 by positivity)
      linarith only [hm1, hm2, show (1 + 4 / Real.log (n : ℝ)) ^ 2 * ((1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2))
        = (1 + 4 / Real.log (n : ℝ)) ^ 2 * ((1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ))) * ((n : ℝ) ^ 2 / 2) by ring]
    have hinv10 : 1 / Real.log (n : ℝ) ≤ 1 / 10 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
    rw [abs_le]; constructor
    · have h1 := mul_le_mul hA_lo hB_lo (by norm_num) (by positivity)
      linarith only [h1, show 10 / Real.log (n : ℝ) - 1 / Real.log (n : ℝ) = 9 / Real.log (n : ℝ) by ring,
        show (0 : ℝ) ≤ 9 / Real.log (n : ℝ) by positivity]
    · have h1 := mul_le_mul hA_hi hB_hi (by positivity) (by positivity)
      have hsq : (1 / Real.log (n : ℝ)) * (4 / Real.log (n : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
        have : 4 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
        nlinarith only [this, one_div_pos.mpr hlogn_pos]
      linarith only [h1, hsq, show (1 + 1 / Real.log (n : ℝ)) * (1 + 4 / Real.log (n : ℝ))
        = 1 + 5 / Real.log (n : ℝ) + (1 / Real.log (n : ℝ)) * (4 / Real.log (n : ℝ)) by ring,
        show 5 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 6 / Real.log (n : ℝ) by ring,
        show 10 / Real.log (n : ℝ) - 6 / Real.log (n : ℝ) = 4 / Real.log (n : ℝ) by ring,
        show (0 : ℝ) ≤ 4 / Real.log (n : ℝ) by positivity]
  have hσ_lo : (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ σ_e := by
    have hsp_sharp : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ s * Real.sqrt (p n) := by
      have hm := mul_le_mul_of_nonneg_right hs_lo_p (Real.sqrt_nonneg (p n))
      have hrw : (1 / 4 : ℝ) * Real.log (n : ℝ) / (c n * p n) * Real.sqrt (p n)
          = (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / (c n * Real.sqrt (p n * Real.log (n : ℝ))) := by
        have h32 : Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) = (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]; conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (n : ℝ))]
          rw [← Real.rpow_add hlogn_pos]; norm_num
        rw [Real.sqrt_mul hp_pos.le]
        field_simp [hc_pos.ne', hp_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr hlogn_pos).ne']
        rw [Real.sq_sqrt hp_pos.le, ← h32]; ring
      have hdiv : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)
          ≤ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / (c n * Real.sqrt (p n * Real.log (n : ℝ))) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [hcp_sm, Real.rpow_pos_of_pos hlogn_pos (3 / 2 : ℝ)]
      linarith only [hm, hrw, hdiv]
    have h910 : (9 / 10 : ℝ) * (s * Real.sqrt (p n) / Real.sqrt 2) ≤ σ_e := by
      have h10 : 10 / Real.log (n : ℝ) ≤ 1 / 10 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
      have hlo := (abs_le.mp hσ_ratio).1
      have hge910 : (9 / 10 : ℝ) ≤ σ_e / (s * Real.sqrt (p n) / Real.sqrt 2) := by linarith only [hlo, h10]
      exact (le_div_iff₀ (show 0 < s * Real.sqrt (p n) / Real.sqrt 2 by positivity)).mp hge910
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hdiv : (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ s * Real.sqrt (p n) / Real.sqrt 2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith only [hsp_sharp, hsq2, Real.rpow_pos_of_pos hlogn_pos (3 / 2 : ℝ)]
    nlinarith only [h910, hdiv, Real.rpow_pos_of_pos hlogn_pos (3 / 2 : ℝ)]
  refine ⟨hn, hk1, hkn, hk_n13, hs_lo6, hs_lo_p, hs_hi_p, hσ_lo, hσ_ratio, ?_⟩
  -- Finally prove uniform unit-edge linearization on `|M - p N| ≤ ω₀ σ`!
  intro M hM_le hM_win₀
  have hM_win : |(M : ℝ) - p n * (N : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) :=
    le_trans hM_win₀ (mul_le_mul_of_nonneg_right hω₀_le (Real.sqrt_nonneg _))
  have hsm_M := hM_sm M hM_le hM_win
  dsimp only at hsm_M
  obtain ⟨hM1, hM_lt, hpM_ge, _, _, _, _, hEtM_pos, htM_gap⟩ := hsm_M
  set σ := Real.sqrt (p n * (1 - p n) * (N : ℝ))
  set ΔM := ω₀ n * σ
  have hΔM_pos : 0 < ΔM := mul_pos (by linarith only [hω₀4]) (by linarith only [hσ_ge1])
  have hm_dev_Δ : |(m : ℝ) - p n * (N : ℝ)| ≤ ΔM := by nlinarith only [hm_dev1, hσ_ge1, hω₀4]
  have hM_sub_m : |(M : ℝ) - (m : ℝ)| ≤ 2 * ΔM := by
    have h := abs_sub ((M : ℝ) - p n * (N : ℝ)) ((m : ℝ) - p n * (N : ℝ))
    have hrw : (M : ℝ) - p n * (N : ℝ) - ((m : ℝ) - p n * (N : ℝ)) = (M : ℝ) - (m : ℝ) := by ring
    rw [hrw] at h; linarith only [h, hM_win₀, hm_dev_Δ]
  have hΔM_N8 : ΔM ≤ (N : ℝ) / 8 := by
    have h1 : ΔM ≤ (1 / 4 : ℝ) * (p n * (N : ℝ)) := le_trans (mul_le_mul_of_nonneg_right hω₀_le (Real.sqrt_nonneg _)) hwin_sm1
    nlinarith only [h1, hp_le14, hN_pos]
  have hm_N2 : (m : ℝ) ≤ (N : ℝ) / 2 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
  have hM_N2 : (M : ℝ) ≤ (N : ℝ) / 2 := by
    have h1 : (M : ℝ) ≤ p n * (N : ℝ) + ΔM := by linarith only [(abs_le.mp hM_win₀).2]
    nlinarith only [h1, hΔM_N8, hp_le14, hN_pos]
  set E_lin : ℝ := 128 * c n * ω₀ n * Real.sqrt (p n) / Real.log (k n : ℝ) + 800 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ)
  have hlin_pt : ∀ (q_val : ℝ) (σ_col : Fin n → Fin (k n)),
      (1 / 2 : ℝ) * p n ≤ q_val →
      σ_col ∈ tameColorings n (k n) (Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_val)) (2 * (k n : ℝ) / q_val) →
      |Real.log ((((N - (monoEdges σ_col).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
        - Real.log ((((N - (monoEdges σ_col).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
        + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))| ≤ E_lin := by
    intro q_val σ_col hq_ge hσ_mem
    have hq_pos : 0 < q_val := lt_of_lt_of_le (by positivity) hq_ge
    have hL2 := (Finset.mem_filter.mp hσ_mem).2.2
    have hF_ge : F_bal ≤ (monoEdges σ_col).card := equitableMonoPairs_le_card_monoEdges hk1 σ_col
    have hF_diff : (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) ≤ (k n : ℝ) / q_val := by
      have h1 := monoEdges_card_sub_equitable_le_half_L2 hk1 σ_col
      linarith only [h1, hL2, show (1 / 2 : ℝ) * (2 * (k n : ℝ) / q_val) = (k n : ℝ) / q_val by ring]
    have hF_ub : ((monoEdges σ_col).card : ℝ) ≤ (n : ℝ) * s := by
      have h1 : ((monoEdges σ_col).card : ℝ) ≤ (F_bal : ℝ) + (k n : ℝ) / q_val := by
        have := Nat.cast_sub (R := ℝ) hF_ge; linarith only [this, hF_diff]
      have hkq_le : (k n : ℝ) / q_val ≤ (n : ℝ) * s / 4 := by
        have hkn_le : (k n : ℝ) / (n : ℝ) ≤ 4 * c n * p n / Real.log (n : ℝ) := by
          rw [div_le_div_iff₀ hn_pos hlogn_pos]
          have h1' := (div_le_iff₀ (by positivity : 0 < c n * p n)).mp hs_lo_p
          have h2' := mul_le_mul_of_nonneg_right h1' hk_pos.le
          have hrw : s * (c n * p n) * (k n : ℝ) = (n : ℝ) * (c n * p n) := by dsimp only [s]; field_simp [hk_pos.ne']
          rw [hrw] at h2'; linarith only [h2']
        have hsq : ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ 16 * (c n) ^ 2 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
          calc ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ (4 * c n * p n / Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hkn_le 2
            _ = 16 * (c n) ^ 2 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by ring
        have hrat : (k n : ℝ) / q_val / ((n : ℝ) * s) ≤ 1 / 4 := by
          have hid : (k n : ℝ) / q_val / ((n : ℝ) * s) = ((k n : ℝ) / (n : ℝ)) ^ 2 / q_val := by
            dsimp only [s]; field_simp [hk_pos.ne', hn_pos.ne', hq_pos.ne']
          rw [hid]
          have h1' := div_le_div₀ (by positivity) hsq (by positivity : 0 < (1 / 2 : ℝ) * p n) hq_ge
          have hrw : 16 * (c n) ^ 2 * p n ^ 2 / Real.log (n : ℝ) ^ 2 / ((1 / 2 : ℝ) * p n)
              = 32 * ((c n) ^ 2 * (p n * Real.log (n : ℝ))) / (Real.log (n : ℝ)) ^ 3 := by
            field_simp [hp_pos.ne', hlogn_pos.ne']; ring
          have hcp2 : (c n) ^ 2 * (p n * Real.log (n : ℝ)) ≤ 1 := by
            have ha := pow_le_pow_left₀ (by positivity) hcp_sm 2
            rw [mul_pow, Real.sq_sqrt (by positivity)] at ha; linarith only [ha]
          have h2' : 32 * ((c n) ^ 2 * (p n * Real.log (n : ℝ))) / (Real.log (n : ℝ)) ^ 3 ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (pow_pos hlogn_pos 3) (by norm_num)]
            have hlog3 : (10 : ℝ) ^ 36 ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn12, sq_nonneg (Real.log (n : ℝ))]
            nlinarith only [hcp2, hlog3]
          linarith only [h1', hrw, h2']
        exact (div_le_iff₀ (by positivity)).mp hrat |> fun h => by linarith only [h]
      have h1s : (n : ℝ) * (s + 1) / 2 ≤ (3 / 4 : ℝ) * ((n : ℝ) * s) := by
        have h2_le : (2 : ℝ) ≤ s := by nlinarith only [hs_lo6, hlogn12]
        nlinarith only [h2_le, hn_pos]
      linarith only [h1, hFeq_hi, hkq_le, h1s]
    have hF_N8 : ((monoEdges σ_col).card : ℝ) ≤ (N : ℝ) / 8 := by
      have hk_ge32 : (32 : ℝ) ≤ (k n : ℝ) := by
        have h1 : (32 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))
        linarith only [h1, hk_n13]
      have hns : (n : ℝ) * s ≤ (n : ℝ) ^ 2 / 32 := by
        dsimp only [s]; rw [show (n : ℝ) * ((n : ℝ) / (k n : ℝ)) = (n : ℝ) ^ 2 / (k n : ℝ) by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hk_ge32
      linarith only [hF_ub, hns, hN_ge]
    have hN100 : 100 ≤ N := by
      dsimp only [N]; rw [Nat.choose_two_right]
      have := Nat.mul_le_mul hn (show 99 ≤ n - 1 by omega)
      omega
    have hlin := log_hypergeom_linearization hN100
      hp_pos hp_le14 hF_ge hF_N8 hm_N2 hM_N2 hm_dev_Δ hM_win₀ hΔM_N8
    refine le_trans hlin ?_
    have hσ_le : σ ≤ Real.sqrt (p n) * (n : ℝ) := by
      dsimp only [σ]
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hp_pos.le]
      have h1' : p n * (1 - p n) * (N : ℝ) ≤ p n * (N : ℝ) := by
        have hsq : 0 ≤ p n ^ 2 * (N : ℝ) := mul_nonneg (sq_nonneg (p n)) hN_pos.le
        linarith only [hsq, show p n * (1 - p n) * (N : ℝ) = p n * (N : ℝ) - p n ^ 2 * (N : ℝ) by ring]
      nlinarith only [h1', hN_le, hp_pos]
    -- Explicit Astra M5 Term 1 bound: `O(c_n * ω₀ * √p / log k)`!
    have hT1 : 2 * ΔM * (2 * (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) / (N : ℝ))
        ≤ 128 * c n * ω₀ n * Real.sqrt (p n) / Real.log (k n : ℝ) := by
      have h1 : (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) ≤ 2 * (k n : ℝ) / p n := by
        have ha := div_le_div_of_nonneg_left hk_pos.le (by positivity : 0 < (1 / 2 : ℝ) * p n) hq_ge
        linarith only [hF_diff, ha, show (k n : ℝ) / ((1 / 2 : ℝ) * p n) = 2 * (k n : ℝ) / p n by ring]
      have hk_le_np : (k n : ℝ) ≤ 4 * c n * (n : ℝ) * p n / Real.log (n : ℝ) := by
        have ha := (div_le_iff₀ (by positivity : 0 < c n * p n)).mp hs_lo_p
        have hb := mul_le_mul_of_nonneg_right ha hk_pos.le
        have hrw : s * (c n * p n) * (k n : ℝ) = c n * (n : ℝ) * p n := by dsimp only [s]; field_simp [hk_pos.ne']
        rw [hrw] at hb; rw [le_div_iff₀ hlogn_pos]; linarith only [hb]
      have h2 : (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) ≤ 8 * c n * (n : ℝ) / Real.log (n : ℝ) := by
        have ha := div_le_div_of_nonneg_right (show 2 * (k n : ℝ) ≤ 8 * c n * (n : ℝ) * p n / Real.log (n : ℝ) by
          linarith only [hk_le_np, show 2 * (4 * c n * (n : ℝ) * p n / Real.log (n : ℝ)) = 8 * c n * (n : ℝ) * p n / Real.log (n : ℝ) by ring]) hp_pos.le
        have hrw : 8 * c n * (n : ℝ) * p n / Real.log (n : ℝ) / p n = 8 * c n * (n : ℝ) / Real.log (n : ℝ) := by field_simp [hp_pos.ne']
        linarith only [h1, ha, hrw]
      have h3 : 2 * (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) / (N : ℝ) ≤ 64 * c n / ((n : ℝ) * Real.log (n : ℝ)) := by
        have ha := div_le_div₀ (by positivity) (show 2 * (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) ≤ 16 * c n * (n : ℝ) / Real.log (n : ℝ) by
          linarith only [h2, show 2 * (8 * c n * (n : ℝ) / Real.log (n : ℝ)) = 16 * c n * (n : ℝ) / Real.log (n : ℝ) by ring])
          (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
        have hrw : 16 * c n * (n : ℝ) / Real.log (n : ℝ) / ((n : ℝ) ^ 2 / 4) = 64 * c n / ((n : ℝ) * Real.log (n : ℝ)) := by
          field_simp [hn_pos.ne', hlogn_pos.ne']; ring
        linarith only [ha, hrw]
      have h4 : 2 * ΔM ≤ 2 * ω₀ n * (Real.sqrt (p n) * (n : ℝ)) := by
        dsimp only [ΔM]; nlinarith only [hσ_le, hω₀4]
      have hm := mul_le_mul h4 h3 (by positivity) (by positivity)
      have hrw : 2 * ω₀ n * (Real.sqrt (p n) * (n : ℝ)) * (64 * c n / ((n : ℝ) * Real.log (n : ℝ)))
          = 128 * c n * ω₀ n * Real.sqrt (p n) / Real.log (n : ℝ) := by
        field_simp [hn_pos.ne', hlogn_pos.ne']; ring
      have hdivk : 128 * c n * ω₀ n * Real.sqrt (p n) / Real.log (n : ℝ)
          ≤ 128 * c n * ω₀ n * Real.sqrt (p n) / Real.log (k n : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogk_pos hlogk_le_n
      linarith only [hm, hrw, hdivk]
    have hT2 : 2 * ΔM * (4 * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2) ≤ 800 * ω₀ n / Real.log (n : ℝ) := by
      have hk_ge_np : (n : ℝ) * p n / (3 * Real.log (n : ℝ)) ≤ (k n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 := (le_div_iff₀ hp_pos).mp hs_hi_p
        have h2 := mul_le_mul_of_nonneg_right h1 hk_pos.le
        have hrw : s * p n * (k n : ℝ) = (n : ℝ) * p n := by dsimp only [s]; field_simp [hk_pos.ne']
        rw [hrw] at h2; linarith only [h2]
      have hΔM_le : 2 * ΔM ≤ 2 * ω₀ n * (Real.sqrt (p n) * (n : ℝ)) := by
        dsimp only [ΔM]; nlinarith only [hσ_le, hω₀4]
      have hnp32 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) * p n * Real.sqrt (p n) := by
        have h1 : (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) ≤ Real.sqrt (p n) := by
          rw [Real.le_sqrt (by positivity) hp_pos.le, mul_pow,
            ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
          norm_num; exact hplo
        have h2 := mul_le_mul hplo h1 (by positivity) (by positivity)
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / (n : ℝ) := by
          rw [← Real.rpow_add hn_pos, show -(2 / 3 : ℝ) + -(1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_eq_one_div]
        have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ))
            = (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by
          rw [show (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ))
            = ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ))) * (Real.log (n : ℝ)) ^ 3 by ring, hsp]; ring
        rw [hrw] at h2
        have h3 := (div_le_iff₀ hn_pos).mp h2
        linarith only [h3, show p n * Real.sqrt (p n) * (n : ℝ) = (n : ℝ) * p n * Real.sqrt (p n) by ring]
      have hN_ge3 : (n : ℝ) ^ 2 / 3 ≤ (N : ℝ) := by
        dsimp only [N]; rw [choose_two_cast]
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hnR]
      have hFN3 : ((monoEdges σ_col).card : ℝ) / (N : ℝ) ≤ 3 / (k n : ℝ) := by
        have ha := div_le_div₀ (by positivity) hF_ub (by positivity : 0 < (n : ℝ) ^ 2 / 3) hN_ge3
        have hrw' : (n : ℝ) * s / ((n : ℝ) ^ 2 / 3) = 3 / (k n : ℝ) := by dsimp only [s]; field_simp [hn_pos.ne', hk_pos.ne']
        linarith only [ha, hrw']
      have hFN_p3 : ((monoEdges σ_col).card : ℝ) / (N : ℝ) ≤ 9 * Real.log (n : ℝ) / ((n : ℝ) * p n) := by
        have ha := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by positivity) hk_ge_np
        have hrw' : 3 / ((n : ℝ) * p n / (3 * Real.log (n : ℝ))) = 9 * Real.log (n : ℝ) / ((n : ℝ) * p n) := by
          field_simp [hn_pos.ne', hp_pos.ne', hlogn_pos.ne']; ring
        linarith only [hFN3, ha, hrw']
      have hsq3 : (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2 ≤ 81 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * p n ^ 2) := by
        calc (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2 ≤ (9 * Real.log (n : ℝ) / ((n : ℝ) * p n)) ^ 2 := pow_le_pow_left₀ (by positivity) hFN_p3 2
          _ = 81 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * p n ^ 2) := by ring
      have hm3 := mul_le_mul hΔM_le (mul_le_mul_of_nonneg_left hsq3 (by norm_num : (0 : ℝ) ≤ 4)) (by positivity) (by positivity)
      have hrw3 : 2 * ω₀ n * (Real.sqrt (p n) * (n : ℝ)) * (4 * (81 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * p n ^ 2)))
          = 648 * ω₀ n * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * p n * Real.sqrt (p n)) := by
        field_simp [hn_pos.ne', hp_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']
        rw [Real.sq_sqrt hp_pos.le]; ring
      have hdiv3 := div_le_div_of_nonneg_left (show 0 ≤ 648 * ω₀ n * (Real.log (n : ℝ)) ^ 2 by positivity)
        (pow_pos hlogn_pos 3) hnp32
      have hrw4 : 648 * ω₀ n * (Real.log (n : ℝ)) ^ 2 / (Real.log (n : ℝ)) ^ 3 = 648 * ω₀ n / Real.log (n : ℝ) := by
        field_simp [hlogn_pos.ne']
      have hle800 : 648 * ω₀ n / Real.log (n : ℝ) ≤ 800 * ω₀ n / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hω₀4]) hlogn_pos.le
      linarith only [hm3, hrw3, hdiv3, hrw4, hle800]
    have hT3 : 2 * ΔM * (4 * ((monoEdges σ_col).card : ℝ) * ΔM / (N : ℝ) ^ 2) ≤ 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) := by
      have hσ2 : σ ^ 2 ≤ p n * (N : ℝ) := by
        dsimp only [σ]; rw [Real.sq_sqrt (by positivity)]; nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)]
      have hΔM2 : ΔM ^ 2 ≤ (ω₀ n) ^ 2 * (p n * (N : ℝ)) := by
        dsimp only [ΔM]; rw [mul_pow]; exact mul_le_mul_of_nonneg_left hσ2 (sq_nonneg _)
      have hFN : ((monoEdges σ_col).card : ℝ) / (N : ℝ) ≤ 4 / (k n : ℝ) := by
        have ha := div_le_div₀ (by positivity) hF_ub (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
        have hrw : (n : ℝ) * s / ((n : ℝ) ^ 2 / 4) = 4 / (k n : ℝ) := by dsimp only [s]; field_simp [hn_pos.ne', hk_pos.ne']
        linarith only [ha, hrw]
      have hrew : 2 * ΔM * (4 * ((monoEdges σ_col).card : ℝ) * ΔM / (N : ℝ) ^ 2)
          = 8 * (ΔM ^ 2 / (N : ℝ)) * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) := by ring
      rw [hrew]
      have h1 : ΔM ^ 2 / (N : ℝ) ≤ (ω₀ n) ^ 2 * p n := by
        rw [div_le_iff₀ hN_pos]; linarith only [hΔM2]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)) hFN (by positivity) (by positivity)
      have h3 : 8 * ((ω₀ n) ^ 2 * p n) * (4 / (k n : ℝ)) ≤ 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) := by
        have hp_k : p n / (k n : ℝ) ≤ 2 / Real.log (n : ℝ) := by
          have h1' : p n / (k n : ℝ) ≤ p n := div_le_self hp_pos.le (by exact_mod_cast hk1)
          linarith only [h1', hp_le2]
        have hm := mul_le_mul_of_nonneg_left hp_k (show 0 ≤ 32 * (ω₀ n) ^ 2 by positivity)
        have hrw : 8 * ((ω₀ n) ^ 2 * p n) * (4 / (k n : ℝ)) = 32 * (ω₀ n) ^ 2 * (p n / (k n : ℝ)) := by ring
        have hrw2 : 32 * (ω₀ n) ^ 2 * (2 / Real.log (n : ℝ)) = 64 * (ω₀ n) ^ 2 / Real.log (n : ℝ) := by ring
        have hle : 64 * (ω₀ n) ^ 2 / Real.log (n : ℝ) ≤ 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (ω₀ n)]) hlogn_pos.le
        linarith only [hm, hrw, hrw2, hle]
      exact le_trans h2 h3
    have hmul_ab := mul_le_mul_of_nonneg_right hM_sub_m (show 0 ≤ 2 * (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) / (N : ℝ)
      + 4 * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2 + 4 * ((monoEdges σ_col).card : ℝ) * ΔM / (N : ℝ) ^ 2 by positivity)
    dsimp only [E_lin]
    linarith only [hmul_ab, hT1, hT2, hT3,
      show 2 * ΔM * (2 * (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) / (N : ℝ)
          + 4 * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2 + 4 * ((monoEdges σ_col).card : ℝ) * ΔM / (N : ℝ) ^ 2)
        = 2 * ΔM * (2 * (((monoEdges σ_col).card - F_bal : ℕ) : ℝ) / (N : ℝ))
          + 2 * ΔM * (4 * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2)
          + 2 * ΔM * (4 * ((monoEdges σ_col).card : ℝ) * ΔM / (N : ℝ) ^ 2) by ring]
  -- Use `T_m ⊆ univ` for the LOWER bound and `T_M ⊆ univ` for the UPPER bound!
  set L_shift : ℝ := -((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))
  have hfac_pos : (0 : ℝ) < ((k n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hEall_M_pos : 0 < gnmExp n M (fun H => Z_all H (k n)) := by
    have h1 : gnmExp n M (fun H => Z_tame H (k n) (Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / (-Real.log (1 - (M : ℝ) / (N : ℝ)))))
        (2 * (k n : ℝ) / (-Real.log (1 - (M : ℝ) / (N : ℝ))))) ≤ gnmExp n M (fun H => Z_all H (k n)) := by
      unfold gnmExp Z_tame Z_all Y_all tameColoringCount
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => div_le_div_of_nonneg_right ?_ hfac_pos.le) (Nat.cast_nonneg _)
      rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
    exact lt_of_lt_of_le hEtM_pos h1
  have hEall_m_pos : 0 < gnmExp n m (fun H => Z_all H (k n)) := by
    have h1 : gnmExp n m (fun H => Z_tame H (k n) (Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_m)) (2 * (k n : ℝ) / q_m))
        ≤ gnmExp n m (fun H => Z_all H (k n)) := by
      unfold gnmExp Z_tame Z_all Y_all tameColoringCount
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => div_le_div_of_nonneg_right ?_ hfac_pos.le) (Nat.cast_nonneg _)
      rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
    exact lt_of_lt_of_le hEtm_pos h1
  have hsum_cmp : ∀ (M₁ M₂ : ℕ) (q_val : ℝ), (1 / 2 : ℝ) * p n ≤ q_val →
      (M₁ = M ∧ M₂ = m ∨ M₁ = m ∧ M₂ = M) →
      let A := tameColorings n (k n) (Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_val)) (2 * (k n : ℝ) / q_val)
      Real.exp (-((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M₁ : ℝ) - (M₂ : ℝ)) - E_lin)
        * gnmExp n M₂ (fun H => (coloringSubsetCount A H : ℝ))
        ≤ gnmExp n M₁ (fun H => (coloringSubsetCount A H : ℝ)) := by
    intro M₁ M₂ q_val hq_ge hcases A
    rw [gnmExp_coloringSubsetCount, gnmExp_coloringSubsetCount, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ_col hσ_mem => ?_
    have hpt := hlin_pt q_val σ_col hq_ge hσ_mem
    have hF_le : ((monoEdges σ_col).card : ℝ) ≤ (N : ℝ) / 8 := by
      have hq_pos : 0 < q_val := lt_of_lt_of_le (by positivity) hq_ge
      have hL2 := (Finset.mem_filter.mp hσ_mem).2.2
      have hF_ge := equitableMonoPairs_le_card_monoEdges hk1 σ_col
      have h1 : ((monoEdges σ_col).card : ℝ) ≤ (F_bal : ℝ) + (k n : ℝ) / q_val := by
        have := monoEdges_card_sub_equitable_le_half_L2 hk1 σ_col; rw [Nat.cast_sub hF_ge] at this
        linarith only [this, hL2, show (1 / 2 : ℝ) * (2 * (k n : ℝ) / q_val) = (k n : ℝ) / q_val by ring]
      have hk_ge32 : (32 : ℝ) ≤ (k n : ℝ) :=
        le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))) hk_n13
      have hkq : (k n : ℝ) / q_val ≤ (n : ℝ) * s / 4 := by
        have hkn_le : (k n : ℝ) / (n : ℝ) ≤ 4 * c n * p n / Real.log (n : ℝ) := by
          rw [div_le_div_iff₀ hn_pos hlogn_pos]
          have h1' := (div_le_iff₀ (by positivity : 0 < c n * p n)).mp hs_lo_p
          have h2' := mul_le_mul_of_nonneg_right h1' hk_pos.le
          have hrw : s * (c n * p n) * (k n : ℝ) = (n : ℝ) * (c n * p n) := by dsimp only [s]; field_simp [hk_pos.ne']
          rw [hrw] at h2'; linarith only [h2']
        have hsq : ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ 16 * (c n) ^ 2 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
          calc ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ (4 * c n * p n / Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hkn_le 2
            _ = 16 * (c n) ^ 2 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by ring
        have hrat : (k n : ℝ) / q_val / ((n : ℝ) * s) ≤ 1 / 4 := by
          have hid : (k n : ℝ) / q_val / ((n : ℝ) * s) = ((k n : ℝ) / (n : ℝ)) ^ 2 / q_val := by
            dsimp only [s]; field_simp [hk_pos.ne', hn_pos.ne', hq_pos.ne']
          rw [hid]
          have h1' := div_le_div₀ (by positivity) hsq (by positivity : 0 < (1 / 2 : ℝ) * p n) hq_ge
          have hrw : 16 * (c n) ^ 2 * p n ^ 2 / Real.log (n : ℝ) ^ 2 / ((1 / 2 : ℝ) * p n)
              = 32 * ((c n) ^ 2 * (p n * Real.log (n : ℝ))) / (Real.log (n : ℝ)) ^ 3 := by
            field_simp [hp_pos.ne', hlogn_pos.ne']; ring
          have hcp2 : (c n) ^ 2 * (p n * Real.log (n : ℝ)) ≤ 1 := by
            have ha := pow_le_pow_left₀ (by positivity) hcp_sm 2
            rw [mul_pow, Real.sq_sqrt (by positivity)] at ha; linarith only [ha]
          have h2' : 32 * ((c n) ^ 2 * (p n * Real.log (n : ℝ))) / (Real.log (n : ℝ)) ^ 3 ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (pow_pos hlogn_pos 3) (by norm_num)]
            have hlog3 : (10 : ℝ) ^ 36 ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn12, sq_nonneg (Real.log (n : ℝ))]
            nlinarith only [hcp2, hlog3]
          linarith only [h1', hrw, h2']
        exact (div_le_iff₀ (by positivity)).mp hrat |> fun h => by linarith only [h]
      have hns : (n : ℝ) * s ≤ (n : ℝ) ^ 2 / 32 := by
        dsimp only [s]; rw [show (n : ℝ) * ((n : ℝ) / (k n : ℝ)) = (n : ℝ) ^ 2 / (k n : ℝ) by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hk_ge32
      have h1s : (n : ℝ) * (s + 1) / 2 ≤ (3 / 4 : ℝ) * ((n : ℝ) * s) := by
        have h2_le : (2 : ℝ) ≤ s := by nlinarith only [hs_lo6, hlogn12]
        nlinarith only [h2_le, hn_pos]
      linarith only [h1, hFeq_hi, hkq, h1s, hns, hN_ge]
    have hposM : 0 < (((N - (monoEdges σ_col).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ) := by
      have hFM : (monoEdges σ_col).card + M ≤ N := by
        exact_mod_cast (show (((monoEdges σ_col).card + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_le, hM_N2, hN_pos])
      exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos hM_le))
    have hposm : 0 < (((N - (monoEdges σ_col).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ) := by
      have hFm : (monoEdges σ_col).card + m ≤ N := by
        exact_mod_cast (show (((monoEdges σ_col).card + m : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_le, hm_N2, hN_pos])
      exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos hm_le))
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      have hlo := (abs_le.mp hpt).1
      have hexp := Real.exp_le_exp.mpr (show -((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ)) - E_lin
          + Real.log ((((N - (monoEdges σ_col).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
        ≤ Real.log ((((N - (monoEdges σ_col).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ)) by linarith only [hlo])
      rw [Real.exp_add, Real.exp_log hposm, Real.exp_log hposM] at hexp
      rw [← card_monoEdges σ_col]; exact hexp
    · rw [h1, h2]
      have hhi := (abs_le.mp hpt).2
      have hexp := Real.exp_le_exp.mpr (show -((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((m : ℝ) - (M : ℝ)) - E_lin
          + Real.log ((((N - (monoEdges σ_col).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
        ≤ Real.log ((((N - (monoEdges σ_col).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) by linarith only [hhi])
      rw [Real.exp_add, Real.exp_log hposM, Real.exp_log hposm] at hexp
      rw [← card_monoEdges σ_col]; exact hexp
  have hlog_1p : Real.log (1 + 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ))) ≤ 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ)) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ)) by positivity)]
  have hlo_bound : L_shift - E_lin - 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ))
      ≤ Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n))) := by
    have h1 := hsum_cmp M m q_m (le_trans hpm_ge hqm_ge_p) (Or.inl ⟨rfl, rfl⟩)
    dsimp only at h1
    have h2 := div_le_div_of_nonneg_right h1 hfac_pos.le
    rw [mul_div_assoc] at h2
    have hdiv_eq : ∀ M', gnmExp n M' (fun H => (coloringSubsetCount (tameColorings n (k n)
          (Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_m)) (2 * (k n : ℝ) / q_m)) H : ℝ)) / ((k n).factorial : ℝ)
        = gnmExp n M' (fun H => Z_tame H (k n) (Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_m)) (2 * (k n : ℝ) / q_m)) := by
      intro M'; unfold Z_tame tameColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
    rw [hdiv_eq M, hdiv_eq m] at h2
    have hT_le_all : gnmExp n M (fun H => Z_tame H (k n) (Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_m)) (2 * (k n : ℝ) / q_m))
        ≤ gnmExp n M (fun H => Z_all H (k n)) := by
      unfold gnmExp Z_tame Z_all Y_all tameColoringCount
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => div_le_div_of_nonneg_right ?_ hfac_pos.le) (Nat.cast_nonneg _)
      rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
    have hall_le_Tm : gnmExp n m (fun H => Z_all H (k n))
        ≤ (1 + 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ)))
          * gnmExp n m (fun H => Z_tame H (k n) (Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_m)) (2 * (k n : ℝ) / q_m)) := by
      have := (div_le_iff₀ hEtm_pos).mp htm_gap; linarith only [this]
    have hlog1 := Real.log_le_log (mul_pos (Real.exp_pos _) hEtm_pos) (le_trans h2 hT_le_all)
    rw [Real.log_mul (Real.exp_pos _).ne' hEtm_pos.ne', Real.log_exp] at hlog1
    have hlog2 := Real.log_le_log hEall_m_pos hall_le_Tm
    rw [Real.log_mul (by positivity) hEtm_pos.ne'] at hlog2
    dsimp only [L_shift]; linarith only [hlog1, hlog2, hlog_1p]
  have hhi_bound : Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
      ≤ L_shift + E_lin + 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ)) := by
    set q_M := -Real.log (1 - (M : ℝ) / (N : ℝ))
    have hqM_ge : (1 / 2 : ℝ) * p n ≤ q_M := by
      have h1 : (M : ℝ) / (N : ℝ) ≤ q_M := by
        dsimp only [q_M]; linarith only [log_one_sub_le (show (M : ℝ) / (N : ℝ) < 1 from (div_lt_one hN_pos).mpr (by exact_mod_cast hM_lt))]
      exact le_trans hpM_ge h1
    have h1 := hsum_cmp m M q_M hqM_ge (Or.inr ⟨rfl, rfl⟩)
    dsimp only at h1
    have h2 := div_le_div_of_nonneg_right h1 hfac_pos.le
    rw [mul_div_assoc] at h2
    have hdiv_eq : ∀ M', gnmExp n M' (fun H => (coloringSubsetCount (tameColorings n (k n)
          (Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_M)) (2 * (k n : ℝ) / q_M)) H : ℝ)) / ((k n).factorial : ℝ)
        = gnmExp n M' (fun H => Z_tame H (k n) (Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_M)) (2 * (k n : ℝ) / q_M)) := by
      intro M'; unfold Z_tame tameColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
    rw [hdiv_eq m, hdiv_eq M] at h2
    have hT_le_all : gnmExp n m (fun H => Z_tame H (k n) (Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_M)) (2 * (k n : ℝ) / q_M))
        ≤ gnmExp n m (fun H => Z_all H (k n)) := by
      unfold gnmExp Z_tame Z_all Y_all tameColoringCount
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => div_le_div_of_nonneg_right ?_ hfac_pos.le) (Nat.cast_nonneg _)
      rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
    have hall_le_TM : gnmExp n M (fun H => Z_all H (k n))
        ≤ (1 + 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ)))
          * gnmExp n M (fun H => Z_tame H (k n) (Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_M)) (2 * (k n : ℝ) / q_M)) := by
      have := (div_le_iff₀ hEtM_pos).mp htM_gap; linarith only [this]
    have hlog1 := Real.log_le_log (mul_pos (Real.exp_pos _) hEtM_pos) (le_trans h2 hT_le_all)
    rw [Real.log_mul (Real.exp_pos _).ne' hEtM_pos.ne', Real.log_exp] at hlog1
    have hlog2 := Real.log_le_log hEall_M_pos hall_le_TM
    rw [Real.log_mul (by positivity) hEtM_pos.ne'] at hlog2
    dsimp only [L_shift]; linarith only [hlog1, hlog2, hlog_1p]
  rw [abs_le]; constructor <;>
    linarith only [hlo_bound, hhi_bound, show (0 : ℝ) ≤ (k n : ℝ) ^ (-(1 / 32 : ℝ)) by positivity]

set_option maxHeartbeats 400000 in
/-- **THEOREM 1.5(1) — LOG-NORMAL CLT & UNCONDITIONAL LLN FAILURE IN `G(n, p)`:**
Across the full density range `n^{-2/3} (log n)^2 ≤ p(n)` with `p(n) log n → 0`, for any
`ω(n) → ∞` with `ω(n) ≤ log n` and any extended-window `k(n)`
(`K(n, M_plus) + 1 ≤ k n ≤ c_n * K(n, M_minus)`):
1. `σ_edge(n, p(n), k(n)) / ((n / k(n)) * √(p(n)) / √2) → 1` and `σ_edge → ∞`.
2. **Log-Normal CLT:** for every `t : ℝ`,
   `P_{G(n, p(n))}(0 < Z_all(G, k n) ∧ (log Z_all(G, k n) - log E_{G(n, m n)}[Z_all(·, k n)]) / σ_edge ≤ t) → stdNormalCDF t`.
3. **Unconditional LLN failure:** for every `δ > 0`,
   `P_{G(n, p(n))}(Z_all(G, k n) / E_{G(n, p(n))}[Z_all(·, k n)] ≤ exp(-(1/2 - δ) * σ_edge²)) → 1`. -/
theorem thm_1_5_1_lognormal_clt_and_uncond_failure_gnp_extended
    (p ω c : ℕ → ℝ) (k : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_log : Tendsto (fun n : ℕ => p n * Real.log (n : ℝ)) atTop (nhds 0))
    (hc_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ c n)
    (hc_p : Tendsto (fun n : ℕ => c n * Real.sqrt (p n * Real.log (n : ℝ))) atTop (nhds 0))
    (hc_log : Tendsto (fun n : ℕ => c n / Real.log (n : ℝ)) atTop (nhds 0))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      (k n : ℝ) ≤ c n * (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ)) :
    Tendsto (fun n : ℕ => sigma_edge n (p n) (k n) / (((n : ℝ) / (k n : ℝ)) * Real.sqrt (p n) / Real.sqrt 2)) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ => sigma_edge n (p n) (k n)) atTop atTop ∧
    (∀ t : ℝ, Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      gnpProb n (p n) (fun G =>
        0 < Z_all G (k n) ∧
        (Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n))))
          / sigma_edge n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        Z_all G (k n) / gnpExp n (p n) (fun H => Z_all H (k n))
          ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k n)) ^ 2))) atTop (nhds 1)) := by
  let ω₀ : ℕ → ℝ := fun n => min (ω n) (Real.log (Real.log (n : ℝ)))
  have hloglog_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_nat_atTop
  have hω₀_top : Tendsto ω₀ atTop atTop := Filter.tendsto_atTop.mpr fun b => by
    filter_upwards [hω_top.eventually_ge_atTop b, hloglog_top.eventually_ge_atTop b] with n h1 h2
    exact le_min h1 h2
  have hω₀_le_ω : ∀ n, ω₀ n ≤ ω n := fun n => min_le_left _ _
  have hω₀_div_log : Tendsto (fun n : ℕ => ω₀ n / Real.log (n : ℝ)) atTop (nhds 0) := by
    have hhi : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_nat_atTop).congr
        fun n => by simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hω₀_top.eventually_ge_atTop 0, tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h1 h2
      exact div_nonneg h1 (by linarith)
    · filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h2
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)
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
  have hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [eventually_ge_atTop 10, hp_lo, hlog_big] with n _ hlo hlog12
    have : 0 < Real.log (n : ℝ) := by linarith only [hlog12]
    exact lt_of_lt_of_le (by positivity) hlo
  have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
    filter_upwards [hp_sm_ev, hlog_big] with n hhi hlog12
    nlinarith only [hhi, hlog12]
  have hvar_top : Tendsto (fun n : ℕ => p n * (1 - p n) * (n.choose 2 : ℝ)) atTop atTop := by
    have hlo : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 3)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono' atTop ?_ hlo
    filter_upwards [eventually_ge_atTop 100, hp_lo, hp_sm_ev, hlog_big] with n hn hplo hpsml hlog12
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      rw [choose_two_cast]
      have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    have hp_half : p n ≤ 1 / 2 := by nlinarith only [hpsml, hlog12]
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
    have hlog2_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog12]
    have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ p n := by nlinarith only [hplo, hlog2_ge1, Real.rpow_pos_of_pos hn_pos (-(2 / 3 : ℝ))]
    have h2 := mul_le_mul h1 hN_ge (by positivity) (lt_of_lt_of_le (by positivity) h1).le
    rw [show (n : ℝ) ^ (-(2 / 3 : ℝ)) * ((n : ℝ) ^ 2 / 4) = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2) by ring, hsp] at h2
    nlinarith only [h2, hp_half, Real.rpow_pos_of_pos hn_pos (4 / 3 : ℝ)]
  have hstruct := log_Z_all_unit_edge_linearization_extended p ω ω₀ c k hp_lo hp_log hc_lo hc_p hc_log hω_top hω_ub hω₀_top hω₀_le_ω hk_lo hk_hi
  -- Common helper: whp event `Good_G := {e(G) ∈ 𝓜_{ω₀} ∧ |Z_all(G) / E[Z_all | e(G)] - 1| < 1/2}` has probability → 1!
  have hGood_tendsto_one : Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ∧
        |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1| < 1 / 2)) atTop (nhds 1) := by
    have hwin₀ := tendsto_gnpProb_edgeCard_window p ω₀ hp0 hp1 hω₀_top
    have hunif := thm_1_5_1_lln_uniform_gnm_extended (δ := 1 / 2) (by norm_num) p ω c hp_lo hp_log hc_lo hc_p hc_log hω_top hω_ub
    rw [Metric.tendsto_atTop]
    intro η hη
    have hu' := hunif (η / 2) (by positivity)
    have hw' : ∀ᶠ n : ℕ in atTop,
        1 - η / 2 < gnpProb n (p n) (fun G =>
          |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))) :=
      hwin₀.eventually (Ioi_mem_nhds (by linarith))
    have hall : ∀ᶠ n : ℕ in atTop,
        dist (gnpProb n (p n) (fun G =>
          |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ∧
          |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1| < 1 / 2)) 1 < η := by
      filter_upwards [eventually_ge_atTop 10, hp0, hp1, hc_lo, hω_top.eventually_ge_atTop 4, hlog_big,
        hk_lo, hk_hi, hu', hw'] with n hn hp_pos hp_lt1 hc1 hω4 hlog hkl hkh hun hwn
      set W₀ : SimpleGraph (Fin n) → Prop := fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
      set Good : SimpleGraph (Fin n) → Prop := fun G =>
        W₀ G ∧ |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1| < 1 / 2
      have hle1 : gnpProb n (p n) Good ≤ 1 := gnpProb_le_one hp_pos.le hp_lt1.le _
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
      -- Lower bound `gnpProb n (p n) Good ≥ (1 - η / 2) * gnpProb n (p n) W₀`:
      have hge : (1 - η / 2) * gnpProb n (p n) W₀ ≤ gnpProb n (p n) Good := by
        rw [gnpProb_eq_sum_gnmProb n (p n) Good, gnpProb_eq_sum_gnmProb n (p n) W₀, Finset.mul_sum]
        refine Finset.sum_le_sum fun M hM => ?_
        have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
        have hwt_nn : 0 ≤ gnpProb n (p n) (fun G => G.edgeFinset.card = M) := gnpProb_nonneg hp_pos.le hp_lt1.le _
        by_cases hMW₀ : |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
        · have hMW : |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) :=
            le_trans hMW₀ (mul_le_mul_of_nonneg_right (hω₀_le_ω n) (Real.sqrt_nonneg _))
          have hM_ab := abs_le.mp hMW
          have hMlo : M_minus n (p n) (ω n) ≤ M := by
            unfold M_minus
            by_cases hneg : p n * (n.choose 2 : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ 0
            · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
            · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
          have hMhi : M ≤ M_plus n (p n) (ω n) := by
            unfold M_plus
            exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (n.choose 2 : ℝ) + ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
          have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
          have hMplus_le : M_plus n (p n) (ω n) ≤ n.choose 2 := min_le_right _ _
          have hK1 := K_gnm_monotone_m (by omega) hMlo hM_le hη1
          have hK2 := K_gnm_monotone_m (by omega) hMhi hMplus_le hη1
          have hbad_le := ((hun M hM_le hMW).1 (k n) (by omega)
            (le_trans hkh (mul_le_mul_of_nonneg_left (by exact_mod_cast hK1) (by linarith only [hc1])))).2.2.1
          have hW₀_1 : gnmProb n M W₀ = 1 := by
            rw [← gnmProb_univ hM_le]; unfold gnmProb; congr 1
            refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
            ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
            exact and_iff_left_of_imp fun hc => by dsimp only [W₀]; rwa [hc]
          have hGood_eq : gnmProb n M Good = 1 - gnmProb n M (fun G => (1 / 2 : ℝ) ≤ |Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n)) - 1|) := by
            rw [← gnmProb_compl hM_le]; unfold gnmProb; congr 1
            refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
            ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hc, hG⟩; refine ⟨hc, ?_⟩; dsimp only [Good] at hG; rw [hc] at hG; linarith [hG.2]
            · rintro ⟨hc, hG⟩; refine ⟨hc, ?_⟩; dsimp only [Good, W₀]; rw [hc]; exact ⟨hMW₀, not_le.mp hG⟩
          rw [hW₀_1, mul_one, hGood_eq]
          have h1 : 1 - η / 2 ≤ 1 - gnmProb n M (fun G => (1 / 2 : ℝ) ≤ |Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n)) - 1|) := by
            linarith only [hbad_le]
          have h2 := mul_le_mul_of_nonneg_left h1 hwt_nn
          linarith only [h2, show (1 - η / 2) * gnpProb n (p n) (fun G => G.edgeFinset.card = M)
            = gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (1 - η / 2) by ring]
        · have hW₀_0 : gnmProb n M W₀ = 0 := by
            rw [gnmProb_eq_exp_indicator]; unfold gnmExp; rw [div_eq_zero_iff]; left
            refine Finset.sum_eq_zero fun G hG => ?_
            have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
            have hnot : ¬ W₀ G := by dsimp only [W₀]; rwa [hc]
            simp [hnot]
          rw [hW₀_0, mul_zero, mul_zero]
          exact mul_nonneg hwt_nn (gnmProb_nonneg n M _)
      have hW_le1 : gnpProb n (p n) W₀ ≤ 1 := gnpProb_le_one hp_pos.le hp_lt1.le _
      have hW_nn : 0 ≤ gnpProb n (p n) W₀ := gnpProb_nonneg hp_pos.le hp_lt1.le _
      nlinarith only [hge, hwn, hW_le1, hW_nn, hη]
    exact Filter.eventually_atTop.mp hall
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1a) `sigma_edge / (s * √p / √2) → 1`:
    rw [Metric.tendsto_atTop]
    intro η hη
    have hlog_η : ∀ᶠ n : ℕ in atTop, 10 / Real.log (n : ℝ) < η :=
      (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop).eventually (Iio_mem_nhds hη)
    have hall : ∀ᶠ n : ℕ in atTop,
        dist (sigma_edge n (p n) (k n) / (((n : ℝ) / (k n : ℝ)) * Real.sqrt (p n) / Real.sqrt 2)) 1 < η := by
      filter_upwards [hstruct, hlog_η] with n hs hηn
      rw [Real.dist_eq]; exact lt_of_le_of_lt hs.2.2.2.2.2.2.2.2.1 hηn
    exact Filter.eventually_atTop.mp hall
  · -- (1b) `sigma_edge → ∞`:
    have hlo : Tendsto (fun n : ℕ => (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_log_nat_atTop)
    refine tendsto_atTop_mono' atTop ?_ hlo
    filter_upwards [hstruct] with n hs; exact hs.2.2.2.2.2.2.2.1
  · -- (2) **LOG-NORMAL CLT:** Slutsky combining `hGood_tendsto_one`, `hstruct`, and `binomial_clt_gnp`!
    intro t
    rw [Metric.tendsto_atTop]
    intro η hη
    set δ_sl : ℝ := min (η / 8) (1 / 4)
    have hδ_pos : 0 < δ_sl := lt_min (by positivity) (by norm_num)
    have hclt_lo := (binomial_clt_gnp p hp0 hp1 hvar_top (-(t - δ_sl))).eventually (Metric.ball_mem_nhds _ (show 0 < η / 4 by positivity))
    have hclt_hi := (binomial_clt_gnp p hp0 hp1 hvar_top (-(t + 2 * δ_sl))).eventually (Metric.ball_mem_nhds _ (show 0 < η / 4 by positivity))
    have hgood_ev := hGood_tendsto_one.eventually (Ioi_mem_nhds (show 1 - η / 4 < 1 by linarith))
    have herr_ev : ∀ᶠ n : ℕ in atTop,
        1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) ≤ 1 := by
      have hω₀2_div : Tendsto (fun n : ℕ => (ω₀ n) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
        have hhi : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) :=
          ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_log_nat_atTop).congr
            fun n => by simp
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
        · filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h2; positivity
        · filter_upwards [hω₀_top.eventually_ge_atTop 0, tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h1 h2
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h1 (min_le_right _ _) 2) (by linarith)
      have hsum : Tendsto (fun n : ℕ => 1000 * (ω₀ n / Real.log (n : ℝ)) + 1000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ))) atTop (nhds 0) := by
        simpa using (hω₀_div_log.const_mul 1000).add (hω₀2_div.const_mul 1000)
      filter_upwards [hsum.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
      linarith only [hn, show 1000 * (ω₀ n / Real.log (n : ℝ)) = 1000 * ω₀ n / Real.log (n : ℝ) by ring,
        show 1000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) = 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) by ring]
    have hσ_big : ∀ᶠ n : ℕ in atTop, 30 / δ_sl ≤ sigma_edge n (p n) (k n) ∧ 30 / δ_sl ≤ Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
      have h1 : ∀ᶠ n : ℕ in atTop, 30 / δ_sl ≤ (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) :=
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 10)
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_log_nat_atTop)).eventually_ge_atTop _
      have h2 := hvar_top.eventually_ge_atTop ((30 / δ_sl) ^ 2)
      filter_upwards [hstruct, h1, h2] with n hs h1n h2n
      exact ⟨le_trans h1n hs.2.2.2.2.2.2.2.1, Real.le_sqrt_of_sq_le h2n⟩
    have hall : ∀ᶠ n : ℕ in atTop,
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        dist (gnpProb n (p n) (fun G =>
          0 < Z_all G (k n) ∧
          (Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n))))
            / sigma_edge n (p n) (k n) ≤ t)) (stdNormalCDF t) < η := by
      filter_upwards [hp0, hp1, hlog_big, hc_lo, hcp_ev, hω₀_top.eventually_ge_atTop 4, hstruct, hclt_lo, hclt_hi, hgood_ev, herr_ev, hσ_big] with
        n hp_pos hp_lt1 hlogn12 hc1 hcp_sm hω₀4 hs hlo hhi hgood herr hσb
      set N := n.choose 2
      set m := Nat.floor (p n * (N : ℝ))
      set σ_e := sigma_edge n (p n) (k n)
      set σ_bin := Real.sqrt (p n * (1 - p n) * (N : ℝ))
      set F_bal := equitableMonoPairs n (k n)
      have hσe_pos : 0 < σ_e := lt_of_lt_of_le (by positivity) hσb.1
      have hσb_pos : 0 < σ_bin := lt_of_lt_of_le (by positivity) hσb.2
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by have := hs.1; omega))
      have h1p : 0 < 1 - p n := by linarith
      have hF_pos : 0 < (F_bal : ℝ) := by
        -- From `σ_e > 0` and `sigma_edge = F_bal * √(...)`:
        by_contra hle; push Not at hle
        have h0 : (F_bal : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
        have : σ_e = 0 := by dsimp only [σ_e, sigma_edge]; rw [h0, zero_mul]
        linarith only [hσe_pos, this]
      -- Exact identity `(F_bal / ((1 - p) N)) / σ_e = 1 / σ_bin`!
      have hscale : ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) / σ_e = 1 / σ_bin := by
        dsimp only [σ_e, sigma_edge, σ_bin, F_bal, N]
        have hNpos' : (0 : ℝ) < (n.choose 2 : ℝ) := hN_pos
        rw [Real.sqrt_div hp_pos.le, mul_assoc (p n), Real.sqrt_mul hp_pos.le]
        have hsq : Real.sqrt ((1 - p n) * (n.choose 2 : ℝ)) ^ 2 = (1 - p n) * (n.choose 2 : ℝ) :=
          Real.sq_sqrt (by positivity)
        field_simp [hF_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr (show 0 < (1 - p n) * (n.choose 2 : ℝ) by positivity)).ne']
        rw [hsq]
        exact mul_div_cancel_left₀ _ hF_pos.ne'
      -- On `Good G`: `0 < Z_all G` and `|(log Z_all G - log E_m) / σ_e + ((e(G) - p N) / σ_bin)| < δ_sl`!
      set Good : SimpleGraph (Fin n) → Prop := fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * σ_bin ∧
        |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1| < 1 / 2
      have hGood_approx : ∀ G, Good G →
          0 < Z_all G (k n) ∧
          |(Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n)))) / σ_e
            + ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin| < δ_sl := by
        intro G hG
        set M := G.edgeFinset.card
        have hM_le : M ≤ N := card_edgeFinset_le_choose_two G
        have hlin := hs.2.2.2.2.2.2.2.2.2 M hM_le hG.1
        have hEZ_pos : 0 < gnmExp n M (fun H => Z_all H (k n)) := by
          by_contra hle; push Not at hle
          have h0 : gnmExp n M (fun H => Z_all H (k n)) = 0 :=
            le_antisymm hle (div_nonneg (Finset.sum_nonneg fun H _ => Z_all_nonneg H (k n)) (Nat.cast_nonneg _))
          have h2 := hG.2; rw [h0, div_zero, zero_sub, abs_neg, abs_one] at h2; linarith
        have hZ_lo : (1 / 2 : ℝ) * gnmExp n M (fun H => Z_all H (k n)) < Z_all G (k n) := by
          have := (abs_lt.mp hG.2).1
          have := (lt_div_iff₀ hEZ_pos).mp (by linarith : (1 / 2 : ℝ) < Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n)))
          linarith
        have hZ_hi : Z_all G (k n) < (3 / 2 : ℝ) * gnmExp n M (fun H => Z_all H (k n)) := by
          have := (abs_lt.mp hG.2).2
          have := (div_lt_iff₀ hEZ_pos).mp (by linarith : Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n)) < 3 / 2)
          linarith
        have hZ_pos : 0 < Z_all G (k n) := lt_trans (by positivity) hZ_lo
        refine ⟨hZ_pos, ?_⟩
        have hlog_ratio : |Real.log (Z_all G (k n)) - Real.log (gnmExp n M (fun H => Z_all H (k n)))| ≤ 1 := by
          rw [← Real.log_div hZ_pos.ne' hEZ_pos.ne', abs_le]; constructor
          · have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n))) :=
              Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (by rw [le_div_iff₀ hEZ_pos]; linarith only [hZ_lo])
            have h2 : -1 ≤ Real.log (1 / 2 : ℝ) := by
              rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
            linarith only [h1, h2]
          · have h1 : Real.log (Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n))) ≤ Real.log (3 / 2 : ℝ) :=
              Real.log_le_log (div_pos hZ_pos hEZ_pos) (by rw [div_le_iff₀ hEZ_pos]; linarith only [hZ_hi])
            have h2 : Real.log (3 / 2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
            linarith only [h1, h2]
        have hlin2 : |Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
            + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))| ≤ 17 := by
          have hk1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hs.2.1
          have hkp : (k n : ℝ) ^ (-(1 / 32 : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg (by positivity), inv_le_one₀ (Real.rpow_pos_of_pos (by positivity) _)]
            exact Real.one_le_rpow hk1 (by positivity)
          have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
          have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hs.1; omega)
          have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k n : ℝ) := by
            have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos' _) hs.2.2.2.1; rwa [Real.log_rpow hn_pos'] at h
          have hc_sqrtp : c n * Real.sqrt (p n) ≤ 1 / 2 := by
            have h1 : Real.sqrt (p n) ≤ Real.sqrt (p n * Real.log (n : ℝ)) :=
              Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hlogn12])
            have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c n by linarith only [hc1])
            linarith only [h2, hcp_sm]
          have ht1_le : 128 * c n * ω₀ n * Real.sqrt (p n) / Real.log (k n : ℝ) ≤ 200 * ω₀ n / Real.log (n : ℝ) := by
            have hnum : 128 * c n * ω₀ n * Real.sqrt (p n) ≤ 64 * ω₀ n := by
              have h := mul_le_mul_of_nonneg_left hc_sqrtp (show 0 ≤ 128 * ω₀ n by linarith only [hω₀4])
              linarith only [h, show 128 * ω₀ n * (c n * Real.sqrt (p n)) = 128 * c n * ω₀ n * Real.sqrt (p n) by ring]
            have hdiv := div_le_div₀ (by linarith only [hω₀4]) hnum (by positivity : 0 < (1 / 3 : ℝ) * Real.log (n : ℝ)) hlogk_ge3
            have hrw : 64 * ω₀ n / ((1 / 3 : ℝ) * Real.log (n : ℝ)) = 192 * (ω₀ n / Real.log (n : ℝ)) := by ring
            have hnn : 0 ≤ ω₀ n / Real.log (n : ℝ) := div_nonneg (by linarith only [hω₀4]) hlogn_pos.le
            linarith only [hdiv, hrw, hnn, show 200 * ω₀ n / Real.log (n : ℝ) = 200 * (ω₀ n / Real.log (n : ℝ)) by ring]
          linarith only [hlin, ht1_le, herr, hkp,
            show 200 * ω₀ n / Real.log (n : ℝ) + 800 * ω₀ n / Real.log (n : ℝ) = 1000 * ω₀ n / Real.log (n : ℝ) by ring]
        have hm_pN : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor
          · linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
          · linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]
        have hid : (Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n)))) / σ_e
              + ((M : ℝ) - p n * (N : ℝ)) / σ_bin
            = (Real.log (Z_all G (k n)) - Real.log (gnmExp n M (fun H => Z_all H (k n)))) / σ_e
              + (Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
                + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e
              + ((m : ℝ) - p n * (N : ℝ)) / σ_bin := by
          rw [show ((M : ℝ) - p n * (N : ℝ)) / σ_bin = ((M : ℝ) - p n * (N : ℝ)) * (1 / σ_bin) by ring,
            show ((m : ℝ) - p n * (N : ℝ)) / σ_bin = ((m : ℝ) - p n * (N : ℝ)) * (1 / σ_bin) by ring, ← hscale]
          field_simp [hσe_pos.ne']; ring
        rw [hid]
        have htri : |(Real.log (Z_all G (k n)) - Real.log (gnmExp n M (fun H => Z_all H (k n)))) / σ_e
              + (Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
                + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e
              + ((m : ℝ) - p n * (N : ℝ)) / σ_bin|
            ≤ 1 / σ_e + 17 / σ_e + 1 / σ_bin := by
          have ha : |(Real.log (Z_all G (k n)) - Real.log (gnmExp n M (fun H => Z_all H (k n)))) / σ_e| ≤ 1 / σ_e := by
            rw [abs_div, abs_of_pos hσe_pos]; exact div_le_div_of_nonneg_right hlog_ratio hσe_pos.le
          have hb : |(Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
                + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e| ≤ 17 / σ_e := by
            rw [abs_div, abs_of_pos hσe_pos]; exact div_le_div_of_nonneg_right hlin2 hσe_pos.le
          have hc : |((m : ℝ) - p n * (N : ℝ)) / σ_bin| ≤ 1 / σ_bin := by
            rw [abs_div, abs_of_pos hσb_pos]; exact div_le_div_of_nonneg_right hm_pN hσb_pos.le
          have h1 := abs_add_le ((Real.log (Z_all G (k n)) - Real.log (gnmExp n M (fun H => Z_all H (k n)))) / σ_e
              + (Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
                + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e) (((m : ℝ) - p n * (N : ℝ)) / σ_bin)
          have h2 := abs_add_le ((Real.log (Z_all G (k n)) - Real.log (gnmExp n M (fun H => Z_all H (k n)))) / σ_e)
            ((Real.log (gnmExp n M (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_all H (k n)))
              + ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e)
          linarith only [h1, h2, ha, hb, hc]
        have h1 : 18 / σ_e ≤ (18 / 30 : ℝ) * δ_sl := by
          have := (div_le_iff₀ hδ_pos).mp hσb.1
          rw [div_le_iff₀ hσe_pos]; nlinarith only [this, hδ_pos]
        have h2 : 1 / σ_bin ≤ (1 / 30 : ℝ) * δ_sl := by
          have := (div_le_iff₀ hδ_pos).mp hσb.2
          rw [div_le_iff₀ hσb_pos]; nlinarith only [this, hδ_pos]
        linarith only [htri, h1, h2, hδ_pos, show 1 / σ_e + 17 / σ_e = 18 / σ_e by ring]
      set Ev : SimpleGraph (Fin n) → Prop := fun G =>
        0 < Z_all G (k n) ∧ (Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n)))) / σ_e ≤ t
      -- Upper bound on `P(Ev)`: `Ev ⊆ {X > -(t + 2 δ_sl)} ∪ ¬Good`:
      have hP_ub : gnpProb n (p n) Ev ≤ 1 - gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t + 2 * δ_sl))
          + (1 - gnpProb n (p n) Good) := by
        have hmono : gnpProb n (p n) Ev ≤ gnpProb n (p n) (fun G => ¬ (((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t + 2 * δ_sl)) ∨ ¬ Good G) := by
          refine gnpProb_mono hp_pos.le hp_lt1.le fun G hE => ?_
          by_contra hnot; push Not at hnot
          have hG := (hGood_approx G hnot.2).2
          linarith only [(abs_lt.mp hG).1, hE.2, hnot.1, hδ_pos]
        have hu := gnpProb_union_le hp_pos.le hp_lt1.le
          (fun G => ¬ (((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t + 2 * δ_sl))) (fun G => ¬ Good G)
        rw [gnpProb_compl, gnpProb_compl] at hu
        linarith only [hmono, hu]
      -- Lower bound on `P(Ev)`: `{X > -(t - δ_sl)} ∩ Good ⊆ Ev`:
      have hP_lb : 1 - gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t - δ_sl))
          - (1 - gnpProb n (p n) Good) ≤ gnpProb n (p n) Ev := by
        have hmono : gnpProb n (p n) (fun G => ¬ Ev G)
            ≤ gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t - δ_sl) ∨ ¬ Good G) := by
          refine gnpProb_mono hp_pos.le hp_lt1.le fun G hnotE => ?_
          by_contra hnot; push Not at hnot
          apply hnotE
          have hG := hGood_approx G hnot.2
          exact ⟨hG.1, by linarith only [(abs_lt.mp hG.2).2, hnot.1]⟩
        have hu := gnpProb_union_le hp_pos.le hp_lt1.le
          (fun G => ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t - δ_sl)) (fun G => ¬ Good G)
        rw [gnpProb_compl] at hu
        have hc := gnpProb_compl (n := n) (p n) Ev
        linarith only [hmono, hu, hc]
      rw [Real.dist_eq] at hlo hhi
      have hsym_lo := stdNormalCDF_symm (t - δ_sl)
      have hsym_hi := stdNormalCDF_symm (t + 2 * δ_sl)
      have hlip_lo := stdNormalCDF_sub_le_abs (t - δ_sl) t
      have hlip_hi := stdNormalCDF_sub_le_abs (t + 2 * δ_sl) t
      rw [show t - δ_sl - t = -δ_sl by ring, abs_neg, abs_of_pos hδ_pos] at hlip_lo
      rw [show t + 2 * δ_sl - t = 2 * δ_sl by ring, abs_of_pos (show 0 < 2 * δ_sl by linarith only [hδ_pos])] at hlip_hi
      have hδ_le : δ_sl ≤ η / 8 := min_le_left _ _
      change dist (gnpProb n (p n) Ev) (stdNormalCDF t) < η
      rw [Real.dist_eq, abs_lt]; constructor
      · linarith only [hP_lb, (abs_lt.mp hlo).2, hgood, hsym_lo, (abs_le.mp hlip_lo).1, hδ_le, hη]
      · linarith only [hP_ub, (abs_lt.mp hhi).1, hgood, hsym_hi, (abs_le.mp hlip_hi).2, hδ_le, hη]
    exact Filter.eventually_atTop.mp hall
  · -- (3) **UNCONDITIONAL LLN FAILURE** via `hypergeom_le_exp_neg_sq_mul_gnp`!
    intro δ hδ
    have hlog_big' : ∀ᶠ n : ℕ in atTop, max (10000 / δ ^ 2) 10000 ≤ Real.log (n : ℝ) :=
      tendsto_log_nat_atTop.eventually_ge_atTop _
    have herr_ev : ∀ᶠ n : ℕ in atTop,
        1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) ≤ 1 := by
      have hω₀2_div : Tendsto (fun n : ℕ => (ω₀ n) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
        have hhi : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) :=
          ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_log_nat_atTop).congr
            fun n => by simp
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
        · filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h2; positivity
        · filter_upwards [hω₀_top.eventually_ge_atTop 0, tendsto_log_nat_atTop.eventually_ge_atTop 1] with n h1 h2
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h1 (min_le_right _ _) 2) (by linarith)
      have hsum : Tendsto (fun n : ℕ => 1000 * (ω₀ n / Real.log (n : ℝ)) + 1000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ))) atTop (nhds 0) := by
        simpa using (hω₀_div_log.const_mul 1000).add (hω₀2_div.const_mul 1000)
      filter_upwards [hsum.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
      linarith only [hn, show 1000 * (ω₀ n / Real.log (n : ℝ)) = 1000 * ω₀ n / Real.log (n : ℝ) by ring,
        show 1000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ)) = 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) by ring]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hGood_tendsto_one tendsto_const_nhds ?_ ?_
    · filter_upwards [hp0, hp1, hlog_big, hn001_ev, hlog2_ev, hp_lo, hp_sm_ev, hc_lo, hcp_ev, hclog_ev,
        hω_top.eventually_ge_atTop 4, hω_ub, hω₀_top.eventually_ge_atTop 4, hk_lo, hk_hi, hstruct, herr_ev, hlog_big'] with
        n hp_pos hp_lt1 hlogn12 hn001 hlog2r hplo hpsml hc1 hcp_sm hclog_sm hω4 hωhi hω₀4 hkl hkh hs herr hbig
      refine gnpProb_mono hp_pos.le hp_lt1.le fun G hG => ?_
      set N := n.choose 2
      set m := Nat.floor (p n * (N : ℝ))
      set M := G.edgeFinset.card
      set σ_e := sigma_edge n (p n) (k n)
      set σ_bin := Real.sqrt (p n * (1 - p n) * (N : ℝ))
      set F_bal := equitableMonoPairs n (k n)
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hs.1; omega)
      have hc_pos : 0 < c n := by linarith only [hc1]
      have hc_hi : c n ≤ Real.log (n : ℝ) / 1000 := by
        have h := (div_le_iff₀ hlogn_pos).mp hclog_sm; linarith only [h]
      have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
        dsimp only [N]; rw [choose_two_cast]
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs.1
        nlinarith only [hnR]
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
      have hp_hi_base : p n ≤ 1 / (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (10 : ℝ) ^ 6)).mp hpsml,
          show p n * (2 * (10 : ℝ) ^ 6 * Real.log (n : ℝ)) = p n * Real.log (n : ℝ) * (2 * (10 : ℝ) ^ 6) by ring]
      have hp_le2 : p n ≤ 2 / Real.log (n : ℝ) :=
        le_trans hp_hi_base (by rw [div_le_div_iff₀ (by positivity) hlogn_pos]; nlinarith only [hlogn12])
      have hp_le14 : p n ≤ 1 / 4 := le_trans hp_le2 (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
      have h1p : (3 / 4 : ℝ) ≤ 1 - p n := by linarith only [hp_le14]
      have hσe_lo : (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ σ_e := hs.2.2.2.2.2.2.2.1
      have hσe_pos : 0 < σ_e := lt_of_lt_of_le (by positivity) hσe_lo
      have hM_le : M ≤ N := card_edgeFinset_le_choose_two G
      have hm_le : m ≤ N := Nat.floor_le_of_le (by nlinarith only [hp_le14, hN_pos])
      -- Step A: `E_{G(n, m)}[Z_all] ≤ 2 * exp(-(1/2) σ_e² + 3) * E_{G(n, p)}[Z_all]` via `hypergeom_le_exp_neg_sq_mul_gnp` on `T_m`!
      set q_m := -Real.log (1 - (m : ℝ) / (N : ℝ))
      set t_m := Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_m)
      set L2_m := 2 * (k n : ℝ) / q_m
      set T_m := tameColorings n (k n) t_m L2_m
      have hfac_pos : (0 : ℝ) < ((k n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hE_gnp_pos : 0 < gnpExp n (p n) (fun H => Z_all H (k n)) := by
        unfold Z_all Y_all gnpExp
        simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]; refine div_pos ?_ hfac_pos
        have hbot : (0 : ℝ) < gnpWeight n (p n) (⊥ : SimpleGraph (Fin n)) * (Fintype.card ((⊥ : SimpleGraph (Fin n)).Coloring (Fin (k n))) : ℝ) := by
          have hw : 0 < gnpWeight n (p n) ⊥ := by
            unfold gnpWeight
            exact mul_pos (pow_pos hp_pos _) (pow_pos (by linarith only [hp_lt1]) _)
          have hc : 0 < Fintype.card ((⊥ : SimpleGraph (Fin n)).Coloring (Fin (k n))) := by
            rw [Fintype.card_pos_iff]
            exact ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, hs.2.1⟩) (fun {u v} h => by simp at h)⟩
          exact mul_pos hw (Nat.cast_pos.mpr hc)
        exact lt_of_lt_of_le hbot (Finset.single_le_sum (f := fun H => gnpWeight n (p n) H * (Fintype.card (H.Coloring (Fin (k n))) : ℝ))
          (fun H _ => mul_nonneg (gnpWeight_nonneg hp_pos.le hp_lt1.le H) (Nat.cast_nonneg _)) (Finset.mem_univ ⊥))
      have hEm_le_Ep : gnmExp n m (fun H => Z_all H (k n)) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => Z_all H (k n)) := by
        -- Apply `tame_mass_half_of_qs_close` at `m`:
        have hm1 : 1 ≤ m := by
          have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) ≤ p n * (N : ℝ) :=
            mul_le_mul hplo hN_ge (by positivity) hp_pos.le
          have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
          have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
          have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
          rw [hrw] at h1
          exact Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ p n * (N : ℝ) by norm_num; nlinarith only [h1, h43, hlogn12])
        have hm_lt : m < N := by
          have h1 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
          exact_mod_cast (show (m : ℝ) < (N : ℝ) by linarith only [h1, hN_pos])
        have hpm_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) / (N : ℝ) := by
          have h1 : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
          have h2 : (10 : ℝ) ≤ p n * (N : ℝ) := by
            have ha := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
            have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
              rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
            have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
            have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
            rw [hrw] at ha; nlinarith only [ha, h43, hlogn12]
          rw [le_div_iff₀ hN_pos]; nlinarith only [h1, h2, hplo, hN_pos]
        have hpm_le_p : (m : ℝ) / (N : ℝ) ≤ p n := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
        have hpm_hi : (m : ℝ) / (N : ℝ) ≤ 1 / ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) :=
          le_trans hpm_le_p (le_trans hp_hi_base (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hlogn12])))
        have hcp_m : c n * Real.sqrt (((m : ℝ) / (N : ℝ)) * Real.log (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
          have h1 : Real.sqrt (((m : ℝ) / (N : ℝ)) * Real.log (n : ℝ)) ≤ Real.sqrt (p n * Real.log (n : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hpm_le_p hlogn_pos.le)
          have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
          linarith only [h2, hcp_sm]
        have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
        have hpN_ge10 : (10 : ℝ) ≤ p n * (N : ℝ) := by
          have ha := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
          have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
          have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
          have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
          rw [hrw] at ha; nlinarith only [ha, h43, hlogn12]
        have hσ_ge1 : 1 ≤ σ_bin := by
          dsimp only [σ_bin]; rw [Real.le_sqrt (by norm_num) (by positivity)]
          have h2' := mul_le_mul hpN_ge10 h1p (by norm_num) (by positivity)
          have hrw2 : p n * (N : ℝ) * (1 - p n) = p n * (1 - p n) * (N : ℝ) := by ring
          nlinarith only [h2', hrw2]
        have hm_win : |(m : ℝ) - p n * (N : ℝ)| ≤ ω n * σ_bin := by
          have h1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))], by linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]⟩
          nlinarith only [h1, hσ_ge1, hω4]
        have hMlo : M_minus n (p n) (ω n) ≤ m := by
          unfold M_minus
          by_cases hneg : p n * (N : ℝ) - ω n * σ_bin ≤ 0
          · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
          · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [(abs_le.mp hm_win).1])
        have hMhi : m ≤ M_plus n (p n) (ω n) := by
          unfold M_plus
          exact le_min (by exact_mod_cast le_trans (show (m : ℝ) ≤ p n * (N : ℝ) + ω n * σ_bin by linarith only [(abs_le.mp hm_win).2]) (Nat.le_ceil _)) hm_le
        have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
        have hMplus_le : M_plus n (p n) (ω n) ≤ n.choose 2 := min_le_right _ _
        have hK1 := K_gnm_monotone_m (by have := hs.1; omega) hMlo hm_le hη1
        have hK2 := K_gnm_monotone_m (by have := hs.1; omega) hMhi hMplus_le hη1
        have hsm_m := extended_second_moment_single (k := k n) hs.1 hm1 hm_lt hlogn12 hn001 hlog2 hc1 hc_hi hpm_lo hpm_hi hcp_m hω4 hωhi
          (by omega) (le_trans hkh (mul_le_mul_of_nonneg_left (by exact_mod_cast hK1) hc_pos.le))
        dsimp only at hsm_m
        -- `E_m[Z_all] ≤ 2 * E_m[Y_{T_m}] / k!` directly from `hsm_m` (`4 * k^{-1/32} ≤ 1`):
        have hZall_le_2T : gnmExp n m (fun H => Z_all H (k n))
            ≤ 2 * (gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ)) := by
          have hZT_eq : gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
              = gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ) := by
            unfold Z_tame tameColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
          rw [← hZT_eq]
          have hEt_pos : 0 < gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) := hsm_m.2.2.2.2.2.1
          have hgap_m : (gnmExp n m (fun H => Z_all H (k n)) - gnmExp n m (fun H => Z_tame H (k n) t_m L2_m))
              / gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) ≤ 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ)) := hsm_m.2.2.2.2.2.2.1
          have h4k_le1 : 4 * (k n : ℝ) ^ (-(1 / 32 : ℝ)) ≤ 1 := by
            have hk_pos' : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hs.2.1
            have h4_le : (4 : ℝ) ≤ (k n : ℝ) ^ (1 / 32 : ℝ) := by
              have ha : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by linarith only [hn001]
              have hb : (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 / 96 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
              have hc : (n : ℝ) ^ (1 / 96 : ℝ) = ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (1 / 32 : ℝ) := by
                rw [← Real.rpow_mul hn_pos.le]; congr 1; norm_num
              have hd : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (1 / 32 : ℝ) ≤ (k n : ℝ) ^ (1 / 32 : ℝ) :=
                Real.rpow_le_rpow (Real.rpow_pos_of_pos hn_pos _).le hs.2.2.2.1 (by norm_num)
              linarith only [ha, hb, hc, hd]
            rw [Real.rpow_neg hk_pos'.le, show 4 * ((k n : ℝ) ^ (1 / 32 : ℝ))⁻¹ = 4 / (k n : ℝ) ^ (1 / 32 : ℝ) by ring,
              div_le_one (Real.rpow_pos_of_pos hk_pos' _)]
            exact h4_le
          have h1 := (div_le_iff₀ hEt_pos).mp (le_trans hgap_m h4k_le1)
          linarith only [h1]
        -- Compare `E_m[Y_{T_m}]` vs `E_p[Y_{T_m}]` term by term via `hypergeom_le_exp_neg_sq_mul_gnp`!
        have hTm_cmp : gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ))
            ≤ Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => (coloringSubsetCount T_m H : ℝ)) := by
          rw [gnmExp_coloringSubsetCount, gnpExp_coloringSubsetCount, Finset.mul_sum]
          refine Finset.sum_le_sum fun σ_col hσ_mem => ?_
          have hF_ge : F_bal ≤ (monoEdges σ_col).card := equitableMonoPairs_le_card_monoEdges hs.2.1 σ_col
          have hF_le_N8 : ((monoEdges σ_col).card : ℝ) ≤ (N : ℝ) / 8 := by
            have hq_ge : (1 / 2 : ℝ) * p n ≤ q_m := by
              have h1 : (m : ℝ) / (N : ℝ) ≤ q_m := by dsimp only [q_m]; linarith only [log_one_sub_le (show (m : ℝ) / (N : ℝ) < 1 from (div_lt_one hN_pos).mpr (by exact_mod_cast hm_lt))]
              have h2 : (1 / 2 : ℝ) * p n ≤ (m : ℝ) / (N : ℝ) := by
                have ha : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
                rw [le_div_iff₀ hN_pos]; linarith only [ha, hpN_ge10]
              exact le_trans h2 h1
            have hq_pos : 0 < q_m := lt_of_lt_of_le (by positivity) hq_ge
            have hL2 := (Finset.mem_filter.mp hσ_mem).2.2
            dsimp only [L2_m] at hL2
            have h1 : ((monoEdges σ_col).card : ℝ) ≤ (F_bal : ℝ) + (k n : ℝ) / q_m := by
              have := monoEdges_card_sub_equitable_le_half_L2 hs.2.1 σ_col; rw [Nat.cast_sub hF_ge] at this
              linarith only [this, hL2, show (1 / 2 : ℝ) * (2 * (k n : ℝ) / q_m) = (k n : ℝ) / q_m by ring]
            have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hs.2.1
            have hk_ge32 : (32 : ℝ) ≤ (k n : ℝ) :=
              le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)))) hs.2.2.2.1
            have hkn_le : (k n : ℝ) / (n : ℝ) ≤ 4 * c n * p n / Real.log (n : ℝ) := by
              rw [div_le_div_iff₀ hn_pos hlogn_pos]
              have h1' := (div_le_iff₀ (by positivity : 0 < c n * p n)).mp hs.2.2.2.2.2.1
              have h2' := mul_le_mul_of_nonneg_right h1' hk_pos.le
              have hrw : (n : ℝ) / (k n : ℝ) * (c n * p n) * (k n : ℝ) = (n : ℝ) * (c n * p n) := by field_simp [hk_pos.ne']
              rw [hrw] at h2'; linarith only [h2']
            have hsq : ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ 16 * (c n) ^ 2 * p n ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
              calc ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ (4 * c n * p n / Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hkn_le 2
                _ = 16 * (c n) ^ 2 * p n ^ 2 / (Real.log (n : ℝ)) ^ 2 := by ring
            have hkq : (k n : ℝ) / q_m ≤ (n : ℝ) * ((n : ℝ) / (k n : ℝ)) / 4 := by
              have hrat : (k n : ℝ) / q_m / ((n : ℝ) * ((n : ℝ) / (k n : ℝ))) ≤ 1 / 4 := by
                have hid : (k n : ℝ) / q_m / ((n : ℝ) * ((n : ℝ) / (k n : ℝ))) = ((k n : ℝ) / (n : ℝ)) ^ 2 / q_m := by
                  field_simp [hk_pos.ne', hn_pos.ne', hq_pos.ne']
                rw [hid]
                have h1' := div_le_div₀ (by positivity) hsq (by positivity : 0 < (1 / 2 : ℝ) * p n) hq_ge
                have hrw : 16 * (c n) ^ 2 * p n ^ 2 / Real.log (n : ℝ) ^ 2 / ((1 / 2 : ℝ) * p n)
                    = 32 * ((c n) ^ 2 * (p n * Real.log (n : ℝ))) / (Real.log (n : ℝ)) ^ 3 := by
                  field_simp [hp_pos.ne', hlogn_pos.ne']; ring
                have hcp2 : (c n) ^ 2 * (p n * Real.log (n : ℝ)) ≤ 1 := by
                  have ha := pow_le_pow_left₀ (by positivity) hcp_sm 2
                  rw [mul_pow, Real.sq_sqrt (by positivity)] at ha; linarith only [ha]
                have h2' : 32 * ((c n) ^ 2 * (p n * Real.log (n : ℝ))) / (Real.log (n : ℝ)) ^ 3 ≤ 1 / 4 := by
                  rw [div_le_div_iff₀ (pow_pos hlogn_pos 3) (by norm_num)]
                  have hlog3 : (10 : ℝ) ^ 36 ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn12, sq_nonneg (Real.log (n : ℝ))]
                  nlinarith only [hcp2, hlog3]
                linarith only [h1', hrw, h2']
              exact (div_le_iff₀ (by positivity)).mp hrat |> fun h => by linarith only [h]
            have hFeq_hi := equitableMonoPairs_le_ns_half (n := n) hs.2.1
            have h1s : (n : ℝ) * ((n : ℝ) / (k n : ℝ) + 1) / 2 ≤ (3 / 4 : ℝ) * ((n : ℝ) * ((n : ℝ) / (k n : ℝ))) := by
              have h2_le : (2 : ℝ) ≤ (n : ℝ) / (k n : ℝ) := by nlinarith only [hs.2.2.2.2.1, hlogn12]
              nlinarith only [h2_le, hn_pos]
            have hns : (n : ℝ) * ((n : ℝ) / (k n : ℝ)) ≤ (n : ℝ) ^ 2 / 32 := by
              rw [show (n : ℝ) * ((n : ℝ) / (k n : ℝ)) = (n : ℝ) ^ 2 / (k n : ℝ) by ring]
              exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hk_ge32
            linarith only [h1, hFeq_hi, hkq, h1s, hns, hN_ge]
          have h2F : 2 * (monoEdges σ_col).card ≤ N := by
            exact_mod_cast (show ((2 * (monoEdges σ_col).card : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_le_N8, hN_pos])
          have hFm_lt : (monoEdges σ_col).card + m < N := by
            have hmN4 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
            exact_mod_cast (show (((monoEdges σ_col).card + m : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith only [hF_le_N8, hmN4, hN_pos])
          have hhyp := hypergeom_le_exp_neg_sq_mul_gnp (N := n.choose 2) (F := (monoEdges σ_col).card) (m := m) (p := p n)
            hp_pos.le hp_lt1 (by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]) h2F hFm_lt
          rw [← card_monoEdges σ_col]
          refine le_trans hhyp (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg (by linarith only [hp_lt1]) _))
          have hσe_sq : σ_e ^ 2 = (F_bal : ℝ) ^ 2 * (p n / ((1 - p n) * (N : ℝ))) := by
            dsimp only [σ_e, sigma_edge]; rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hF_geR : (F_bal : ℝ) ≤ ((monoEdges σ_col).card : ℝ) := by exact_mod_cast hF_ge
          have hsq_ge : (F_bal : ℝ) ^ 2 - (F_bal : ℝ) ≤ ((monoEdges σ_col).card : ℝ) * (((monoEdges σ_col).card : ℝ) - 1) := by
            rcases Nat.eq_zero_or_pos (monoEdges σ_col).card with h0 | hpos
            · have hF0 : F_bal = 0 := by omega
              rw [h0, hF0]; norm_num
            · have h1 : (1 : ℝ) ≤ ((monoEdges σ_col).card : ℝ) := by exact_mod_cast hpos
              nlinarith only [hF_geR, Nat.cast_nonneg (α := ℝ) F_bal, h1]
          have hterm1 : (1 / 2 : ℝ) * σ_e ^ 2 - 1 ≤ p n * ((monoEdges σ_col).card : ℝ) * (((monoEdges σ_col).card : ℝ) - 1) / (2 * (1 - p n) * (N : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hsq_ge (show 0 ≤ p n / (2 * (1 - p n) * (N : ℝ)) by positivity)
            have hrw1 : p n / (2 * (1 - p n) * (N : ℝ)) * (((monoEdges σ_col).card : ℝ) * (((monoEdges σ_col).card : ℝ) - 1))
                = p n * ((monoEdges σ_col).card : ℝ) * (((monoEdges σ_col).card : ℝ) - 1) / (2 * (1 - p n) * (N : ℝ)) := by ring
            have hrw2 : p n / (2 * (1 - p n) * (N : ℝ)) * ((F_bal : ℝ) ^ 2 - (F_bal : ℝ))
                = (1 / 2 : ℝ) * σ_e ^ 2 - p n * (F_bal : ℝ) / (2 * (1 - p n) * (N : ℝ)) := by
              rw [hσe_sq]; field_simp [hN_pos.ne', (show 1 - p n ≠ 0 by linarith only [h1p])]
            have hFbal_le : (F_bal : ℝ) ≤ (N : ℝ) := le_trans hF_geR (by linarith only [hF_le_N8, hN_pos])
            have hlin_sm : p n * (F_bal : ℝ) / (2 * (1 - p n) * (N : ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]; nlinarith only [hFbal_le, hp_le14, h1p, hN_pos]
            linarith only [h1, hrw1, hrw2, hlin_sm]
          have hterm2 : 2 * ((monoEdges σ_col).card : ℝ) / ((1 - p n) * (N : ℝ)) ≤ 2 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith only [hF_le_N8, h1p, hN_pos]
          linarith only [hterm1, hterm2]
        have hTm_le_Ep : gnpExp n (p n) (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ)
            ≤ gnpExp n (p n) (fun H => Z_all H (k n)) := by
          unfold Z_all Y_all gnpExp; simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ =>
            mul_le_mul_of_nonneg_left ?_ (gnpWeight_nonneg hp_pos.le hp_lt1.le H)) hfac_pos.le
          rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
        have hdiv := div_le_div_of_nonneg_right hTm_cmp hfac_pos.le
        rw [mul_div_assoc] at hdiv
        have h1 := le_trans hdiv (mul_le_mul_of_nonneg_left hTm_le_Ep (Real.exp_pos _).le)
        linarith only [hZall_le_2T, mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)]
      -- Step B: On `Good G`, `Z_all G ≤ 2 * E_M[Z_all] ≤ 2 * exp((ω₀ + 1) σ_e + 18) * E_m[Z_all]`!
      have hEZM_pos : 0 < gnmExp n M (fun H => Z_all H (k n)) := by
        by_contra hle; push Not at hle
        have h0 : gnmExp n M (fun H => Z_all H (k n)) = 0 :=
          le_antisymm hle (div_nonneg (Finset.sum_nonneg fun H _ => Z_all_nonneg H (k n)) (Nat.cast_nonneg _))
        have h2 := hG.2; rw [h0, div_zero, zero_sub, abs_neg, abs_one] at h2; linarith
      have hZG_le : Z_all G (k n) ≤ 2 * gnmExp n M (fun H => Z_all H (k n)) := by
        have h1 := (div_lt_iff₀ hEZM_pos).mp (by linarith only [(abs_lt.mp hG.2).2] : Z_all G (k n) / gnmExp n M (fun H => Z_all H (k n)) < 3 / 2)
        linarith only [h1, hEZM_pos]
      have hlin := hs.2.2.2.2.2.2.2.2.2 M hM_le hG.1
      have hEZm_pos : 0 < gnmExp n m (fun H => Z_all H (k n)) := by
        rw [gnmExp_Z_all_eq]
        have hFm : equitableMonoPairs n (k n) + m ≤ N := by
          have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hs.2.1
          have hk_ge32 : (32 : ℝ) ≤ (k n : ℝ) :=
            le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)))) hs.2.2.2.1
          have hFeq := equitableMonoPairs_le_ns_half (n := n) hs.2.1
          have h1 : (equitableMonoPairs n (k n) : ℝ) ≤ (N : ℝ) / 2 := by
            have hns : (n : ℝ) * ((n : ℝ) / (k n : ℝ)) ≤ (n : ℝ) ^ 2 / 32 := by
              rw [show (n : ℝ) * ((n : ℝ) / (k n : ℝ)) = (n : ℝ) ^ 2 / (k n : ℝ) by ring]
              exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hk_ge32
            have h2_le : (2 : ℝ) ≤ (n : ℝ) / (k n : ℝ) := by nlinarith only [hs.2.2.2.2.1, hlogn12]
            nlinarith only [hFeq, hns, hN_ge, hn_pos, h2_le]
          have hmN4 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
          exact_mod_cast (show ((equitableMonoPairs n (k n) + m : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [h1, hmN4, hN_pos])
        exact (Z_eq_and_all_gnm_pos hs.2.1 hFm).2
      have hEM_le_Em : gnmExp n M (fun H => Z_all H (k n)) ≤ Real.exp ((ω₀ n + 1) * σ_e + 18) * gnmExp n m (fun H => Z_all H (k n)) := by
        have h1 := (abs_le.mp hlin).2
        have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hs.2.1
        have hkp1 : (k n : ℝ) ^ (-(1 / 32 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg hk_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hk_pos _)]
          exact Real.one_le_rpow (by exact_mod_cast hs.2.1) (by positivity)
        have hshift_le : -((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ)) ≤ (ω₀ n + 1) * σ_e := by
          have hσb_ge1 : 1 ≤ σ_bin := by
            dsimp only [σ_bin]; rw [Real.le_sqrt (by norm_num) (by positivity)]
            have ha := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
            have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
              rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
            have h43 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hs.1; omega)) (by norm_num)
            have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
            rw [hrw] at ha
            have h1' : (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by nlinarith only [ha, h43, sq_nonneg (Real.log (n : ℝ))]
            have h2' := mul_le_mul h1' h1p (by norm_num) (by positivity)
            have hrw2 : p n * (N : ℝ) * (1 - p n) = p n * (1 - p n) * (N : ℝ) := by ring
            nlinarith only [h2', hrw2, hlogn12]
          have hMm : |(M : ℝ) - (m : ℝ)| ≤ (ω₀ n + 1) * σ_bin := by
            have h1' := abs_sub ((M : ℝ) - p n * (N : ℝ)) ((m : ℝ) - p n * (N : ℝ))
            have hrw : (M : ℝ) - p n * (N : ℝ) - ((m : ℝ) - p n * (N : ℝ)) = (M : ℝ) - (m : ℝ) := by ring
            rw [hrw] at h1'
            have hm1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))], by linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]⟩
            nlinarith only [h1', hG.1, hm1, hσb_ge1]
          have hF_σ : ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * σ_bin = σ_e := by
            dsimp only [σ_e, sigma_edge, σ_bin, F_bal, N]
            have hNpos' : (0 : ℝ) < (n.choose 2 : ℝ) := hN_pos
            rw [Real.sqrt_div hp_pos.le, mul_assoc (p n), Real.sqrt_mul hp_pos.le]
            have hsq : Real.sqrt ((1 - p n) * (n.choose 2 : ℝ)) ^ 2 = (1 - p n) * (n.choose 2 : ℝ) :=
              Real.sq_sqrt (by positivity)
            field_simp [(Real.sqrt_pos.mpr (show 0 < (1 - p n) * (n.choose 2 : ℝ) by positivity)).ne']
            rw [hsq]; ring
          have habs : -((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ)) ≤ ((F_bal : ℝ) / ((1 - p n) * (N : ℝ))) * |(M : ℝ) - (m : ℝ)| := by
            have hnn : 0 ≤ (F_bal : ℝ) / ((1 - p n) * (N : ℝ)) := by positivity
            have hneg : -((M : ℝ) - (m : ℝ)) ≤ |(M : ℝ) - (m : ℝ)| := neg_le_abs _
            have hm := mul_le_mul_of_nonneg_left hneg hnn
            linarith only [hm]
          have hm := mul_le_mul_of_nonneg_left hMm (show 0 ≤ (F_bal : ℝ) / ((1 - p n) * (N : ℝ)) by positivity)
          rw [show (F_bal : ℝ) / ((1 - p n) * (N : ℝ)) * ((ω₀ n + 1) * σ_bin) = (ω₀ n + 1) * ((F_bal : ℝ) / ((1 - p n) * (N : ℝ)) * σ_bin) by ring, hF_σ] at hm
          linarith only [habs, hm]
        have hlog_ub : Real.log (gnmExp n M (fun H => Z_all H (k n))) ≤ (ω₀ n + 1) * σ_e + 18 + Real.log (gnmExp n m (fun H => Z_all H (k n))) := by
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
          linarith only [h1, ht1_le, herr, hkp1, hshift_le,
            show 200 * ω₀ n / Real.log (n : ℝ) + 800 * ω₀ n / Real.log (n : ℝ) = 1000 * ω₀ n / Real.log (n : ℝ) by ring]
        have hexp := Real.exp_le_exp.mpr hlog_ub
        rwa [Real.exp_add, Real.exp_log hEZM_pos, Real.exp_log hEZm_pos] at hexp
      -- Combine Steps A and B:
      rw [div_le_iff₀ hE_gnp_pos]
      have hcomb : Z_all G (k n) ≤ 4 * Real.exp ((ω₀ n + 1) * σ_e + 21 - (1 / 2 : ℝ) * σ_e ^ 2) * gnpExp n (p n) (fun H => Z_all H (k n)) := by
        have h1 := le_trans hZG_le (mul_le_mul_of_nonneg_left (le_trans hEM_le_Em (mul_le_mul_of_nonneg_left hEm_le_Ep (Real.exp_pos _).le)) (by norm_num : (0 : ℝ) ≤ 2))
        refine le_trans h1 (le_of_eq ?_)
        rw [show 2 * (Real.exp ((ω₀ n + 1) * σ_e + 18) * (2 * Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => Z_all H (k n))))
            = 4 * (Real.exp ((ω₀ n + 1) * σ_e + 18) * Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3)) * gnpExp n (p n) (fun H => Z_all H (k n)) by ring,
          ← Real.exp_add]
        congr 3; ring
      refine le_trans hcomb (mul_le_mul_of_nonneg_right ?_ hE_gnp_pos.le)
      have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h; linarith
      have hprod : 4 * Real.exp ((ω₀ n + 1) * σ_e + 21 - (1 / 2 : ℝ) * σ_e ^ 2)
          ≤ Real.exp ((ω₀ n + 1) * σ_e + 23 - (1 / 2 : ℝ) * σ_e ^ 2) := by
        have hm := mul_le_mul_of_nonneg_right h4_le (Real.exp_pos ((ω₀ n + 1) * σ_e + 21 - (1 / 2 : ℝ) * σ_e ^ 2)).le
        rw [← Real.exp_add] at hm; convert hm using 2; ring
      refine le_trans hprod (Real.exp_le_exp.mpr ?_)
      -- Need `(ω₀ n + 1) * σ_e + 23 ≤ δ * σ_e ^ 2`!
      -- Since `ω₀ n ≤ log n` and `σ_e ≥ (1/10) (log n)^{3/2}`, `(log n)^3 ≤ 100 σ_e^2` and `hbig` gives `1000 (log n)^2 + 1000 / δ^2 ≤ (log n)^3`!
      have hσe_sq_ge : (1 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤ σ_e ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hσe_lo 2
        rw [mul_pow, ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hlogn_pos.le] at h1
        norm_num at h1; exact h1
      have hω1_le : ω₀ n + 1 ≤ 2 * Real.log (n : ℝ) := by
        have : ω₀ n ≤ Real.log (n : ℝ) := le_trans (hω₀_le_ω n) hωhi
        linarith only [this, hlogn12]
      have hδσ : 2 * Real.log (n : ℝ) ≤ (δ / 2) * σ_e := by
        have hsq : (2 * Real.log (n : ℝ)) ^ 2 ≤ ((δ / 2) * σ_e) ^ 2 := by
          have h1 : 10000 / δ ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hbig
          have h2 : 10000 ≤ δ ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hδ)).mp h1]
          have h3 : 4 * (Real.log (n : ℝ)) ^ 2 ≤ (δ ^ 2 / 400) * (Real.log (n : ℝ)) ^ 3 := by
            have hm := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.log (n : ℝ)))
            have hrw : (Real.log (n : ℝ)) ^ 2 * (δ ^ 2 * Real.log (n : ℝ)) = δ ^ 2 * (Real.log (n : ℝ)) ^ 3 := by ring
            rw [hrw] at hm; nlinarith only [hm, sq_nonneg (Real.log (n : ℝ))]
          rw [mul_pow, mul_pow]; nlinarith only [h3, hσe_sq_ge, sq_nonneg δ]
        have hpos : 0 ≤ (δ / 2) * σ_e := by positivity
        nlinarith only [hsq, hlogn_pos, hpos]
      have h23 : (23 : ℝ) ≤ (δ / 2) * σ_e ^ 2 := by
        have h1 : 10000 / δ ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hbig
        have h2 : 10000 ≤ δ ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hδ)).mp h1]
        have hlog3_ge : (10 : ℝ) ^ 36 ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn12, sq_nonneg (Real.log (n : ℝ))]
        have hσ_lo1 : (10000 : ℝ) ≤ σ_e ^ 2 := by linarith only [hσe_sq_ge, hlog3_ge]
        by_cases hδ1 : δ ≤ 1
        · have h3 : 10000 ≤ δ * Real.log (n : ℝ) := by nlinarith only [h2, hδ, hδ1, hlogn_pos]
          have h4 : 100 ≤ δ * σ_e ^ 2 := by
            have hm := mul_le_mul_of_nonneg_left hσe_sq_ge hδ.le
            have hlog2_ge : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn12]
            have hrw : (Real.log (n : ℝ)) ^ 3 = (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) := by ring
            rw [hrw] at hm
            nlinarith only [hm, h3, hlog2_ge, hlogn_pos]
          linarith only [h4]
        · push Not at hδ1; nlinarith only [hδ1, hσ_lo1]
      nlinarith only [hω1_le, hδσ, h23, hσe_pos]
    · filter_upwards [hp0, hp1] with n hp_pos hp_lt1
      exact gnpProb_le_one hp_pos.le hp_lt1.le _

end ChiGnpE2E
