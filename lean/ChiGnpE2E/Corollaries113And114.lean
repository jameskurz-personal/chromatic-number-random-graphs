module

public import ChiGnpE2E.Theorem16aFull
public import ChiGnpE2E.Theorem16cCoexistence
public import ChiGnpE2E.V3Window17Unconditional
public import ChiGnpE2E.ZeroGapAlonKrivelevich
public import ChiGnpE2E.MainTheorem11
public import ChiGnpE2E.EquitablePersistence
import Mathlib.Tactic

/-!
# Corollaries 1.13 and 1.14: All Sequences up to `4 / ln n` and Ordinary vs. Equitable Colouring

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Closes Corollaries 1.13 and 1.14 of Paper 13 v4 in BOTH `G(n, p)` and `G(n, ⌊p N⌋)`:

- **Corollary 1.13 (`main_cor_1_13_all_sequences_up_to_4`):**
  For ANY sequence `0 ≤ p(n) ≤ 4 / ln n` eventually, setting `σ_ext n := 0` when `p n < 1 / ln n`
  and `v3Sigma n (p n)` otherwise:
  (a) If `σ_ext → 0`, then `χ(G)` is concentrated on two consecutive integers whp in both models;
      if `σ_ext ↛ 0`, then `χ(G)` is not concentrated on any bounded number of integers in either model.
  (b) For every fixed `A < 17`, if `0 ≤ p(n) ≤ critP A n` eventually, then `χ(G)` is concentrated on
      two consecutive integers whp in both models. This is false at `A = 17` (witnessed by `critP 17`).

- **Corollary 1.14 (`main_cor_1_14_ordinary_vs_equitable`):**
  For fixed `c > 2` and `p(n) = c / ln n`, in both `G(n, p)` and `G(n, ⌊p N⌋)`:
  - `χ_eq(G)` lies whp in `{K_eq n, K_eq n + 1}` as `n → ∞` through all integers;
  - `χ(G)` falls in every interval `[y, y + ℓ]` of bounded length `ℓ` with probability `o(1)`
    (uniformly in `y`) along a set of integers of exact natural density `2 - 4 / c` if `c ≤ 4`,
    and along all `n` if `c > 4`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Elementary Inequalities and Zero-Gap Glue Below `1 / ln n` -/

/-- For every `u ≥ 0`, `Real.log (1 + u) ≤ Real.sqrt u`. -/
lemma log_one_add_le_sqrt {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u) ≤ Real.sqrt u := by
  set t := Real.sqrt u
  have ht : 0 ≤ t := Real.sqrt_nonneg u
  have hsq : t ^ 2 = u := Real.sq_sqrt hu
  have hexp : 1 + u ≤ Real.exp t := by
    have hs := Real.sum_le_exp_of_nonneg ht 4
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    have hpoly : 1 + t ^ 2 ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
      have hnonneg : 0 ≤ t * ((t - 3 / 2) ^ 2 + 15 / 4) / 6 := by positivity
      linarith [show 1 + t + t ^ 2 / 2 + t ^ 3 / 6 - (1 + t ^ 2) = t * ((t - 3 / 2) ^ 2 + 15 / 4) / 6 by ring]
    linarith
  have hlog := Real.log_le_log (by positivity) hexp
  rwa [Real.log_exp] at hlog

/-- Self-contained zero-gap two-point concentration for `0 ≤ p n ≤ 1 / ln n` (gluing
`ZeroGapAlonKrivelevich` below `n^{-11/20}` and `MainTheorem11` above it). -/
private lemma zero_gap_below_one_div_log (p : ℕ → ℝ)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ 1 / Real.log (n : ℝ)) :
    (∃ k : ℕ → ℕ, Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
      atTop (𝓝 1)) ∧
    (∃ k' : ℕ → ℕ, Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        G.chromaticNumber = (k' n : ℕ∞) ∨ G.chromaticNumber = ((k' n + 1 : ℕ) : ℕ∞)))
      atTop (𝓝 1)) := by
  let a : ℕ → ℝ := fun n => (n : ℝ) ^ (-(11 / 20 : ℝ))
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : ∀ r : ℝ, 0 < r → ∀ d : ℕ, ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ d ≤ (n : ℝ) ^ r := by
    intro r hr d
    have h := (isLittleO_log_rpow_rpow_atTop (d : ℝ) hr).bound one_pos
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with n hn hn1
    have h1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg h1 d),
      Real.norm_of_nonneg (by positivity), one_mul] at hn
    exact hn
  have ha_lo : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ a n := by
    filter_upwards [hratio (7 / 60) (by norm_num) 2, eventually_ge_atTop 1] with n hn hn1
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
    calc (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2
        ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (7 / 60 : ℝ) := by gcongr
      _ = a n := by rw [← Real.rpow_add hnp]; norm_num [a]
  have ha_hi : ∀ᶠ n : ℕ in atTop, a n ≤ (2 - 1 : ℝ) / Real.log (n : ℝ) := by
    have hdec : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(11 / 40 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 11 / 40 by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hratio (11 / 40) (by norm_num) 1, hlog.eventually_gt_atTop 0,
      eventually_ge_atTop 1, hdec.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hn hL hn1 hsm
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [le_div_iff₀ hL]; rw [pow_one] at hn
    calc a n * Real.log (n : ℝ) ≤ a n * (n : ℝ) ^ (11 / 40 : ℝ) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = (n : ℝ) ^ (-(11 / 40 : ℝ)) := by
          rw [show a n = (n : ℝ) ^ (-(11 / 20 : ℝ)) from rfl, ← Real.rpow_add hnp]; norm_num
      _ ≤ 2 - 1 := by linarith
  have hmin0 : ∀ᶠ n : ℕ in atTop, 0 ≤ min (p n) (a n) := by
    filter_upwards [hp0] with n hn using le_min hn (by positivity)
  have hmin1 : ∀ᶠ n : ℕ in atTop, min (p n) (a n) ≤ (n : ℝ) ^ (-(11 / 20 : ℝ)) :=
    Eventually.of_forall fun n => min_le_right _ _
  obtain ⟨k₁, hk₁⟩ := alon_krivelevich_two_point_gnp (fun n => min (p n) (a n)) hmin0 hmin1
  obtain ⟨k₂, hk₂⟩ := alon_krivelevich_two_point_gnm (fun n => min (p n) (a n)) hmin0 hmin1
  obtain ⟨h₃, h₄⟩ := main_thm_1_1a_common_center (ε := 1) one_pos (by norm_num) (fun n => max (p n) (a n))
    (fun n => Real.log (Real.log (n : ℝ)))
    (by filter_upwards [ha_lo] with n hn using hn.trans (le_max_right _ _))
    (by filter_upwards [hp_hi, ha_hi] with n h1 h2 using max_le (by linarith) h2)
    (Real.tendsto_log_atTop.comp hlog)
    (by filter_upwards [hlog.eventually_gt_atTop 0] with n hn; linarith [Real.log_le_sub_one_of_pos hn])
  refine ⟨⟨fun n => if p n ≤ a n then k₁ n else
      K_gnm n (M_ceil n (max (p n) (a n)) (Real.log (Real.log (n : ℝ))))
        (1 / Real.log (Real.log (n : ℝ))), ?_⟩,
    ⟨fun n => if p n ≤ a n then k₂ n else
      K_gnm n (M_ceil n (max (p n) (a n)) (Real.log (Real.log (n : ℝ))))
        (1 / Real.log (Real.log (n : ℝ))), ?_⟩⟩
  · refine (Tendsto.if' (p := fun n => p n ≤ a n) hk₁ h₃).congr fun n => ?_
    by_cases h : p n ≤ a n
    · simp only [h, ite_true, min_eq_left]
    · simp only [h, ite_false, max_eq_left (le_of_not_ge h)]
  · refine (Tendsto.if' (p := fun n => p n ≤ a n) hk₂ h₄).congr fun n => ?_
    by_cases h : p n ≤ a n
    · simp only [h, ite_true, min_eq_left]
    · simp only [h, ite_false, max_eq_left (le_of_not_ge h)]

private lemma eventually_100_L4_le_n_cor : ∀ᶠ n : ℕ in atTop, 100 * (v3L n) ^ 4 ≤ (n : ℝ) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 4 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 4 one_ne_zero
  filter_upwards [(h1.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
    eventually_ge_atTop 2] with n hlt hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2 := (div_lt_iff₀ hn_pos).mp hlt
  change 100 * (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ); linarith

/-- Extended width `σ_ext`: equals `0` if `p n < 1 / ln n` and `v3Sigma n (p n)` otherwise. -/
noncomputable def v3ExtendedSigma (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  if p n * Real.log (n : ℝ) < 1 then 0 else v3Sigma n (p n)

/-- For fixed `A < 17`, any sequence `0 ≤ p n ≤ critP A n` has `v3ExtendedSigma p n → 0`. -/
lemma v3ExtendedSigma_tendsto_zero_of_le_critP {A : ℝ} (hA : A < 17) (p : ℕ → ℝ)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ critP A n) :
    Tendsto (v3ExtendedSigma p) atTop (𝓝 0) := by
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcrit_nar := v3_crit_narrow A
  have hexp_neg : 0 < (17 - A) / 4 := by linarith
  have hlim : Tendsto (fun n : ℕ => 16 * Real.exp 10 * (v3L n) ^ (-((17 - A) / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (v3L n) ^ (-((17 - A) / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hexp_neg).comp hLtop
    simpa using h1.const_mul (16 * Real.exp 10)
  have hll_zero : Tendsto (fun n => Real.log (v3L n) / v3L n) atTop (𝓝 0) := tendsto_logL_div_L_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · -- Nonnegativity of `v3ExtendedSigma p n`
    filter_upwards [hp0, hp_hi, hcrit_nar, hLtop.eventually_ge_atTop (10 ^ 4),
      eventually_100_L4_le_n_cor,
      hll_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 800))] with n h0 hhi ⟨_, hcr4⟩ hL hLn hll800
    have hLpos : 0 < v3L n := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
    unfold v3ExtendedSigma
    split_ifs with hlt
    · exact le_rfl
    · push Not at hlt
      have hp_pos : 0 < p n := by
        by_contra hnp; push Not at hnp
        have : p n * Real.log (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnp hLpos.le
        linarith
      have hp4 : p n * v3L n ≤ 4 :=
        (mul_le_mul_of_nonneg_right hhi hLpos.le).trans hcr4
      change 1 ≤ p n * v3L n at hlt
      have hp1 : p n ≤ 1 / 2 := by
        have : p n ≤ 4 / v3L n := (le_div_iff₀ hLpos).mpr hp4
        have : 4 / v3L n ≤ 1 / 2 := by rw [div_le_iff₀ hLpos]; linarith
        linarith
      have hH_lo : 100 * Real.log (v3L n) ≤ v3H (p n) := by
        have hq_ub := v3q_le_p_add_sq hp_pos.le hp1
        have hq_pos := v3q_pos hp_pos (by linarith)
        have h1 : 1 / (2 * p n) ≤ v3H (p n) := by unfold v3H; exact one_div_le_one_div_of_le hq_pos (by nlinarith)
        have h2 : v3L n / 8 ≤ 1 / (2 * p n) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        have hlog_sm : Real.log (v3L n) ≤ v3L n / 800 := by
          have := (div_lt_iff₀ hLpos).mp hll800; linarith
        linarith
      have hH_hi : v3H (p n) ≤ (3 / 2 : ℝ) * v3L n := by
        have h1 : v3H (p n) ≤ 1 / p n := by unfold v3H; exact one_div_le_one_div_of_le hp_pos (v3q_ge_p (by linarith))
        have h2 : 1 / p n ≤ v3L n := by rw [div_le_iff₀ hp_pos]; linarith
        linarith
      have hloc := v3ACut_location_bounds hL hp_pos hp1 hH_lo hH_hi hLn
      have hpos := v3_s0_D_pos_of_norm hL hp_pos hp1 hH_lo hH_hi
      have hμp : 0 < v3Mu n (p n) (v3ACut n (p n)) :=
        lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith))) hloc.2.1.1
      have hHpos : 0 < v3H (p n) := v3H_pos hp_pos (by linarith)
      have hTpos : 0 < v3TwoLayerT n (p n) := by
        unfold v3TwoLayerT
        exact div_pos (mul_pos hn_pos (Real.exp_pos _)) (mul_pos hLpos (Real.rpow_pos_of_pos hHpos _))
      have hTa_mem : v3ACut n (p n) ∈ ({v3ACut n (p n) - 2, v3ACut n (p n) - 1, v3ACut n (p n)} : Finset ℕ) := by simp
      have hTap : 0 ≤ v3TProxy n (p n) (v3ACut n (p n)) :=
        le_trans (mul_pos (Real.exp_pos _) hTpos).le (hloc.2.2.2.2.1 (v3ACut n (p n)) hTa_mem).1
      unfold v3Sigma v3RhoProxy
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.log_nonneg (by linarith [div_nonneg hTap hμp.le]))) (by linarith [hpos.2.2.1])
  · -- Upper bound `v3ExtendedSigma p n ≤ 16 * e^{10} * L^{(A - 17)/4}`
    filter_upwards [hp0, hp_hi, hcrit_nar, hLtop.eventually_ge_atTop (max (10 ^ 4) (100 * (|A| + 10))),
      eventually_100_L4_le_n_cor,
      hll_zero.eventually (Iio_mem_nhds (show 0 < 1 / (10 * (|A| + 10)) by positivity)),
      hll_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 800))]
      with n h0 hhi ⟨_, hcr4⟩ hLbig hLn hll hll800
    have hL : (10 ^ 4 : ℝ) ≤ v3L n := le_trans (le_max_left _ _) hLbig
    have hLpos : 0 < v3L n := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
    unfold v3ExtendedSigma
    split_ifs with hlt
    · positivity
    · push Not at hlt
      have hp_pos : 0 < p n := by
        by_contra hnp; push Not at hnp
        have : p n * Real.log (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnp hLpos.le
        linarith
      have hp4 : p n * v3L n ≤ 4 :=
        (mul_le_mul_of_nonneg_right hhi hLpos.le).trans hcr4
      change 1 ≤ p n * v3L n at hlt
      have hp1 : p n ≤ 1 / 2 := by
        have : p n ≤ 4 / v3L n := (le_div_iff₀ hLpos).mpr hp4
        have : 4 / v3L n ≤ 1 / 2 := by rw [div_le_iff₀ hLpos]; linarith
        linarith
      have hcr_pos : 0 < critP A n := lt_of_lt_of_le hp_pos hhi
      have hcr_le : critP A n ≤ 1 / 2 := by
        have : critP A n ≤ 4 / v3L n := (le_div_iff₀ hLpos).mpr hcr4
        have : 4 / v3L n ≤ 1 / 2 := by rw [div_le_iff₀ hLpos]; linarith
        linarith
      have hH_lo : 100 * Real.log (v3L n) ≤ v3H (p n) := by
        have hq_ub := v3q_le_p_add_sq hp_pos.le hp1
        have hq_pos := v3q_pos hp_pos (by linarith)
        have h1 : 1 / (2 * p n) ≤ v3H (p n) := by unfold v3H; exact one_div_le_one_div_of_le hq_pos (by nlinarith)
        have h2 : v3L n / 8 ≤ 1 / (2 * p n) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        have hlog_sm : Real.log (v3L n) ≤ v3L n / 800 := by
          have := (div_lt_iff₀ hLpos).mp hll800; linarith
        linarith
      have hH_hi : v3H (p n) ≤ (3 / 2 : ℝ) * v3L n := by
        have h1 : v3H (p n) ≤ 1 / p n := by unfold v3H; exact one_div_le_one_div_of_le hp_pos (v3q_ge_p (by linarith))
        have h2 : 1 / p n ≤ v3L n := by rw [div_le_iff₀ hp_pos]; linarith
        linarith
      have hH_ge_cr : v3H (critP A n) ≤ v3H (p n) := by
        unfold v3H v3q
        have hq_p : 0 < -Real.log (1 - p n) := v3q_pos hp_pos (by linarith)
        have hq_le : -Real.log (1 - p n) ≤ -Real.log (1 - critP A n) := by
          have := Real.log_le_log (by linarith : 0 < 1 - critP A n) (by linarith : 1 - critP A n ≤ 1 - p n)
          linarith
        exact one_div_le_one_div_of_le hq_p hq_le
      have hHcr_lb : v3L n / 2 - (A / 4) * Real.log (v3L n) - 4 ≤ v3H (critP A n) := by
        have hq_ub := v3q_le_p_add_sq hcr_pos.le hcr_le
        have hq_pos := v3q_pos hcr_pos (by linarith)
        have hcr_eq : critP A n = (2 + A * Real.log (v3L n) / v3L n) / v3L n := rfl
        have hcr_sq : (critP A n) ^ 2 ≤ 16 / (v3L n) ^ 2 := by
          have h1 : critP A n ≤ 4 / v3L n := (le_div_iff₀ hLpos).mpr hcr4
          have h2 := pow_le_pow_left₀ hcr_pos.le h1 2
          rwa [div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] at h2
        set δ := (A / 2) * (Real.log (v3L n) / v3L n) + 8 / v3L n
        have hq_ub2 : v3q (critP A n) ≤ (2 / v3L n) * (1 + δ) := by
          have heq : (2 / v3L n) * (1 + δ) = critP A n + 16 / (v3L n) ^ 2 := by
            dsimp only [δ]; rw [hcr_eq]; field_simp [hLpos.ne']; ring
          linarith
        have h1δ_pos : 0 < 1 + δ := by
          have h1 : |δ| ≤ |A / 2 * (Real.log (v3L n) / v3L n)| + |8 / v3L n| :=
            abs_add_le ((A / 2) * (Real.log (v3L n) / v3L n)) (8 / v3L n)
          have h1a : |A / 2 * (Real.log (v3L n) / v3L n)| = |A| / 2 * (Real.log (v3L n) / v3L n) := by
            rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
              abs_of_pos (div_pos (Real.log_pos (by linarith)) hLpos)]
          have h1b : |8 / v3L n| = 8 / v3L n := abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 8) hLpos)
          have h2 : |A| / 2 * (Real.log (v3L n) / v3L n) ≤ 1 / 10 := by
            have hmul := mul_le_mul_of_nonneg_left hll.le (show 0 ≤ |A| / 2 by positivity)
            have hrat : |A| / 2 * (1 / (10 * (|A| + 10))) ≤ 1 / 10 := by
              rw [show |A| / 2 * (1 / (10 * (|A| + 10))) = |A| / (20 * (|A| + 10)) by field_simp; ring,
                div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith [abs_nonneg A]
            exact hmul.trans hrat
          have h3 : 8 / v3L n ≤ 1 / 10 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
          linarith [(abs_le.mp (show |δ| ≤ 1 / 4 by linarith)).1]
        have hH_inv : (v3L n / 2) * (1 / (1 + δ)) ≤ v3H (critP A n) := by
          unfold v3H
          refine (le_of_eq ?_).trans (one_div_le_one_div_of_le hq_pos hq_ub2)
          field_simp [hLpos.ne', h1δ_pos.ne']
        have h1mδ : 1 - δ ≤ 1 / (1 + δ) := by
          rw [le_div_iff₀ h1δ_pos]; nlinarith [sq_nonneg δ]
        have hmul := mul_le_mul_of_nonneg_left h1mδ (show 0 ≤ v3L n / 2 by positivity)
        have hlin : (v3L n / 2) * (1 - δ) = v3L n / 2 - (A / 4) * Real.log (v3L n) - 4 := by
          dsimp only [δ]; field_simp [hLpos.ne']; ring
        linarith
      have hH_ge4 : v3L n / 4 ≤ v3H (p n) := by
        have h2 : |A| * Real.log (v3L n) ≤ v3L n / 10 := by
          have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hLpos).mp hll).le (abs_nonneg A)
          have h3 : |A| * (1 / (10 * (|A| + 10)) * v3L n) ≤ v3L n / 10 := by
            have : |A| / (10 * (|A| + 10)) ≤ 1 / 10 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg A]
            have := mul_le_mul_of_nonneg_right this hLpos.le
            linarith [show |A| * (1 / (10 * (|A| + 10)) * v3L n) = |A| / (10 * (|A| + 10)) * v3L n by ring,
              show 1 / 10 * v3L n = v3L n / 10 by ring]
          exact this.trans h3
        have hA_le : A * Real.log (v3L n) ≤ |A| * Real.log (v3L n) :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (Real.log_nonneg (by linarith))
        linarith
      have hloc := v3ACut_location_bounds hL hp_pos hp1 hH_lo hH_hi hLn
      have hsb := v3S0_and_v3D_bounds hL hp_pos hp1 hH_lo (by linarith)
      have hμp : 0 < v3Mu n (p n) (v3ACut n (p n)) :=
        lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith))) hloc.2.1.1
      have hHpos : 0 < v3H (p n) := v3H_pos hp_pos (by linarith)
      have hTpos : 0 < v3TwoLayerT n (p n) := by
        unfold v3TwoLayerT
        exact div_pos (mul_pos hn_pos (Real.exp_pos _)) (mul_pos hLpos (Real.rpow_pos_of_pos hHpos _))
      have hTa_mem : v3ACut n (p n) ∈ ({v3ACut n (p n) - 2, v3ACut n (p n) - 1, v3ACut n (p n)} : Finset ℕ) := by simp
      have hTap : 0 ≤ v3TProxy n (p n) (v3ACut n (p n)) :=
        le_trans (mul_pos (Real.exp_pos _) hTpos).le (hloc.2.2.2.2.1 (v3ACut n (p n)) hTa_mem).1
      have hD_lb : v3H (p n) * (v3L n) ^ 2 ≤ v3D n (p n) := by
        have hlog_sm := v3L_log_le_div100 hL
        have hsub : (9 / 10 : ℝ) * v3L n ≤ v3L n - 3 * Real.log (v3L n) := by linarith
        have hsq : (81 / 100 : ℝ) * (v3L n) ^ 2 ≤ (v3L n - 3 * Real.log (v3L n)) ^ 2 := by nlinarith
        nlinarith [hsb.2.2.2.2.1]
      have hDpos : 0 < v3D n (p n) := lt_of_lt_of_le (mul_pos hHpos (pow_pos hLpos 2)) hD_lb
      have hsig_le : v3Sigma n (p n) ≤ Real.sqrt (v3TProxy n (p n) (v3ACut n (p n))) / v3D n (p n) := by
        unfold v3Sigma v3RhoProxy
        refine div_le_div_of_nonneg_right ?_ hDpos.le
        have h1 := log_one_add_le_sqrt (div_nonneg hTap hμp.le)
        calc Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) *
              Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)))
            ≤ Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) *
              Real.sqrt (v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n))) :=
              mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ = Real.sqrt (v3TProxy n (p n) (v3ACut n (p n))) := by
              rw [← Real.sqrt_mul hμp.le, mul_div_cancel₀ _ hμp.ne']
      have hTa_le : Real.sqrt (v3TProxy n (p n) (v3ACut n (p n))) ≤ Real.exp 6 * Real.sqrt (v3TwoLayerT n (p n)) := by
        have h1 := (hloc.2.2.2.2.1 (v3ACut n (p n)) (by simp)).2
        calc Real.sqrt (v3TProxy n (p n) (v3ACut n (p n)))
            ≤ Real.sqrt (Real.exp 12 * v3TwoLayerT n (p n)) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt (Real.exp 12) * Real.sqrt (v3TwoLayerT n (p n)) := Real.sqrt_mul (Real.exp_pos _).le _
          _ = Real.exp 6 * Real.sqrt (v3TwoLayerT n (p n)) := by rw [← Real.exp_half]; norm_num
      have hsqrtT_eq : Real.sqrt (v3TwoLayerT n (p n))
          = Real.exp (v3L n / 2 - v3H (p n)) / ((v3L n) ^ (1 / 2 : ℝ) * (v3H (p n)) ^ (3 / 4 : ℝ)) := by
        unfold v3TwoLayerT
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul hn_pos.le, Real.sqrt_mul hLpos.le,
          ← Real.exp_half, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hHpos.le, Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
        congr 1
        · congr 1; unfold v3L; ring
        · congr 2; norm_num
      have hnum_le : Real.exp (v3L n / 2 - v3H (p n)) ≤ Real.exp 4 * (v3L n) ^ (A / 4 : ℝ) := by
        have hexp_eq : (v3L n) ^ (A / 4 : ℝ) = Real.exp ((A / 4) * Real.log (v3L n)) := by
          rw [Real.rpow_def_of_pos hLpos, mul_comm]
        rw [hexp_eq, ← Real.exp_add, Real.exp_le_exp]; linarith
      have hden_ge : (1 / 16 : ℝ) * (v3L n) ^ (17 / 4 : ℝ)
          ≤ (v3L n) ^ (1 / 2 : ℝ) * (v3H (p n)) ^ (3 / 4 : ℝ) * (v3H (p n) * (v3L n) ^ 2) := by
        have hH_pow : (v3L n / 4) ^ (7 / 4 : ℝ) ≤ (v3H (p n)) ^ (7 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hH_ge4 (by norm_num)
        have h4_le : (1 / 16 : ℝ) * (v3L n) ^ (7 / 4 : ℝ) ≤ (v3L n / 4) ^ (7 / 4 : ℝ) := by
          rw [show v3L n / 4 = v3L n * (4 : ℝ)⁻¹ from div_eq_mul_inv _ _,
            Real.mul_rpow hLpos.le (by positivity),
            show (1 / 16 : ℝ) * (v3L n) ^ (7 / 4 : ℝ) = (v3L n) ^ (7 / 4 : ℝ) * (1 / 16 : ℝ) by ring]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hLpos _).le
          rw [Real.inv_rpow (by norm_num), one_div, inv_le_inv₀ (by positivity) (by positivity)]
          calc (4 : ℝ) ^ (7 / 4 : ℝ) ≤ (4 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 16 := by norm_num
        have hrew : (v3L n) ^ (1 / 2 : ℝ) * (v3H (p n)) ^ (3 / 4 : ℝ) * (v3H (p n) * (v3L n) ^ 2)
            = (v3H (p n)) ^ (7 / 4 : ℝ) * (v3L n) ^ (5 / 2 : ℝ) := by
          have hH1 : (v3H (p n)) ^ (3 / 4 : ℝ) * v3H (p n) = (v3H (p n)) ^ (7 / 4 : ℝ) := by
            conv_lhs => arg 2; rw [← Real.rpow_one (v3H (p n))]
            rw [← Real.rpow_add hHpos]; norm_num
          have hL1 : (v3L n) ^ (1 / 2 : ℝ) * (v3L n) ^ 2 = (v3L n) ^ (5 / 2 : ℝ) := by
            rw [show (v3L n) ^ 2 = (v3L n) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hLpos]; norm_num
          calc (v3L n) ^ (1 / 2 : ℝ) * (v3H (p n)) ^ (3 / 4 : ℝ) * (v3H (p n) * (v3L n) ^ 2)
              = ((v3H (p n)) ^ (3 / 4 : ℝ) * v3H (p n)) * ((v3L n) ^ (1 / 2 : ℝ) * (v3L n) ^ 2) := by ring
            _ = (v3H (p n)) ^ (7 / 4 : ℝ) * (v3L n) ^ (5 / 2 : ℝ) := by rw [hH1, hL1]
        rw [hrew]
        calc (1 / 16 : ℝ) * (v3L n) ^ (17 / 4 : ℝ)
            = ((1 / 16 : ℝ) * (v3L n) ^ (7 / 4 : ℝ)) * (v3L n) ^ (5 / 2 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hLpos]; norm_num
          _ ≤ (v3H (p n)) ^ (7 / 4 : ℝ) * (v3L n) ^ (5 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (h4_le.trans hH_pow) (Real.rpow_pos_of_pos hLpos _).le
      calc v3Sigma n (p n)
          ≤ Real.sqrt (v3TProxy n (p n) (v3ACut n (p n))) / v3D n (p n) := hsig_le
        _ ≤ Real.exp 6 * Real.sqrt (v3TwoLayerT n (p n)) / (v3H (p n) * (v3L n) ^ 2) :=
            div_le_div₀ (by positivity) hTa_le (by positivity) hD_lb
        _ = Real.exp 6 * Real.exp (v3L n / 2 - v3H (p n))
            / ((v3L n) ^ (1 / 2 : ℝ) * (v3H (p n)) ^ (3 / 4 : ℝ) * (v3H (p n) * (v3L n) ^ 2)) := by
            rw [hsqrtT_eq, mul_div_assoc', div_div]
        _ ≤ Real.exp 6 * (Real.exp 4 * (v3L n) ^ (A / 4 : ℝ)) / ((1 / 16 : ℝ) * (v3L n) ^ (17 / 4 : ℝ)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le (Real.exp_pos _).le)
              (by positivity) hden_ge
        _ = 16 * Real.exp 10 * (v3L n) ^ (-((17 - A) / 4 : ℝ)) := by
            have he10 : Real.exp 6 * Real.exp 4 = Real.exp 10 := by rw [← Real.exp_add]; norm_num
            have hrpow : (v3L n) ^ (A / 4 : ℝ) / (v3L n) ^ (17 / 4 : ℝ) = (v3L n) ^ (-((17 - A) / 4 : ℝ)) := by
              rw [← Real.rpow_sub hLpos]; congr 1; ring
            rw [← mul_assoc, he10, mul_div_mul_comm, hrpow]
            ring

/-! ### Part 2: Flagship Export — Corollary 1.13 (`cor:v3-zerogap`) -/

/-- **Corollary 1.13 (All sequences up to `4 / ln n`):**
Let `p : ℕ → ℝ` satisfy `0 ≤ p n ≤ 4 / ln n` eventually, and let `σ_ext := v3ExtendedSigma p`.
(a) If `σ_ext → 0`, then both `χ(G(n, p))` and `χ(G(n, ⌊p N⌋))` are concentrated on two
    consecutive integers whp. If `σ_ext ↛ 0`, then neither is concentrated on any bounded number
    of integers.
(b) For every fixed `A < 17`, if `0 ≤ p n ≤ critP A n` eventually, then both `χ(G(n, p))` and
    `χ(G(n, ⌊p N⌋))` are concentrated on two consecutive integers whp. This is false at `A = 17`. -/
theorem main_cor_1_13_all_sequences_up_to_4 :
    (∀ p : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, 0 ≤ p n) →
      (∀ᶠ n : ℕ in atTop, p n ≤ 4 / Real.log (n : ℝ)) →
      (Tendsto (v3ExtendedSigma p) atTop (𝓝 0) →
        (∃ k : ℕ → ℕ, Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
          G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
          atTop (𝓝 1)) ∧
        (∃ k' : ℕ → ℕ, Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
          G.chromaticNumber = (k' n : ℕ∞) ∨ G.chromaticNumber = ((k' n + 1 : ℕ) : ℕ∞)))
          atTop (𝓝 1))) ∧
      (¬ Tendsto (v3ExtendedSigma p) atTop (𝓝 0) →
        (¬ ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) ∧
          Tendsto (fun n => gnpProb n (p n) (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (𝓝 1)) ∧
        (¬ ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) ∧
          Tendsto (fun n => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ)))
            (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (𝓝 1)))) ∧
    (∀ A : ℝ, A < 17 → ∀ p : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, 0 ≤ p n) →
      (∀ᶠ n : ℕ in atTop, p n ≤ critP A n) →
      (∃ k : ℕ → ℕ, Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
        atTop (𝓝 1)) ∧
      (∃ k' : ℕ → ℕ, Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        G.chromaticNumber = (k' n : ℕ∞) ∨ G.chromaticNumber = ((k' n + 1 : ℕ) : ℕ∞)))
        atTop (𝓝 1))) ∧
    ((¬ ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) ∧
        Tendsto (fun n => gnpProb n (critP 17 n) (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (𝓝 1)) ∧
     (¬ ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) ∧
        Tendsto (fun n => gnmProb n (Nat.floor (critP 17 n * (n.choose 2 : ℝ)))
          (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (𝓝 1))) := by
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Part (a)
  have hpartA : ∀ p : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, 0 ≤ p n) →
      (∀ᶠ n : ℕ in atTop, p n ≤ 4 / Real.log (n : ℝ)) →
      (Tendsto (v3ExtendedSigma p) atTop (𝓝 0) →
        (∃ k : ℕ → ℕ, Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
          G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
          atTop (𝓝 1)) ∧
        (∃ k' : ℕ → ℕ, Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
          G.chromaticNumber = (k' n : ℕ∞) ∨ G.chromaticNumber = ((k' n + 1 : ℕ) : ℕ∞)))
          atTop (𝓝 1))) ∧
      (¬ Tendsto (v3ExtendedSigma p) atTop (𝓝 0) →
        (¬ ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) ∧
          Tendsto (fun n => gnpProb n (p n) (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (𝓝 1)) ∧
        (¬ ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) ∧
          Tendsto (fun n => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ)))
            (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (𝓝 1))) := by
    intro p hp0 hp4
    let Aset : ℕ → Prop := fun n => p n * Real.log (n : ℝ) < 1
    let p_lo : ℕ → ℝ := fun n => if Aset n then p n else 0
    let p_hi : ℕ → ℝ := fun n => if Aset n then 1 / Real.log (n : ℝ) else p n
    have hp_hi_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p_hi n * Real.log (n : ℝ) := by
      filter_upwards [hLtop.eventually_gt_atTop 0] with n hL
      have hLne : Real.log (n : ℝ) ≠ 0 := hL.ne'
      dsimp only [p_hi]
      split_ifs with hA
      · rw [one_div_mul_cancel hLne]
      · exact not_lt.mp hA
    have hp_hi_hi : ∀ᶠ n : ℕ in atTop, p_hi n * Real.log (n : ℝ) ≤ 4 := by
      filter_upwards [hp4, hLtop.eventually_gt_atTop 0] with n h4 hL
      have hLne : Real.log (n : ℝ) ≠ 0 := hL.ne'
      dsimp only [p_hi]
      split_ifs with hA
      · rw [one_div_mul_cancel hLne]; norm_num
      · exact (le_div_iff₀ hL).mp h4
    constructor
    · -- `σ_ext → 0` ⇒ two-point concentration in both models
      intro hσ0
      obtain ⟨⟨k_lo, hk_lo⟩, ⟨k'_lo, hk'_lo⟩⟩ := zero_gap_below_one_div_log p_lo
        (by filter_upwards [hp0] with n h0; dsimp only [p_lo]; split_ifs <;> linarith)
        (by filter_upwards [hLtop.eventually_gt_atTop 0] with n hL
            dsimp only [p_lo]; split_ifs with hA
            · exact ((lt_div_iff₀ hL).mpr hA).le
            · positivity)
      -- On `p_hi`, `v3Sigma n (p_hi n) → 0`!
      have hσ_hi : Tendsto (fun n => v3Sigma n (p_hi n)) atTop (𝓝 0) := by
        -- On `Aset n`, `p_hi n = 1 / log n`, which has `v3H (1 / log n) > log n / 2`, so `v3Sigma → 0`!
        have h1L_sig : Tendsto (fun n => v3Sigma n (1 / Real.log (n : ℝ))) atTop (𝓝 0) := by
          have hp1L_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ (1 / Real.log (n : ℝ)) * Real.log (n : ℝ) := by
            filter_upwards [hLtop.eventually_gt_atTop 0] with n hL
            have hLne : Real.log (n : ℝ) ≠ 0 := hL.ne'
            rw [one_div_mul_cancel hLne]
          have hp1L_hi : ∀ᶠ n : ℕ in atTop, (1 / Real.log (n : ℝ)) * Real.log (n : ℝ) ≤ 4 := by
            filter_upwards [hLtop.eventually_gt_atTop 0] with n hL
            have hLne : Real.log (n : ℝ) ≠ 0 := hL.ne'
            rw [one_div_mul_cancel hLne]; norm_num
          have hHgt : ∀ᶠ n in Filter.map id atTop, v3L n / 2 < v3H (1 / Real.log (n : ℝ)) := by
            rw [Filter.map_id]
            filter_upwards [hLtop.eventually_ge_atTop 10] with n hL
            have hLpos : 0 < v3L n := by linarith
            have hp0' : 0 < 1 / Real.log (n : ℝ) := one_div_pos.mpr hLpos
            have hp1' : 1 / Real.log (n : ℝ) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (show (2 : ℝ) ≤ Real.log (n : ℝ) by change 10 ≤ Real.log (n : ℝ) at hL; linarith)
            have hq_pos := v3q_pos hp0' (by linarith)
            have hq_ub := v3q_le_p_add_sq hp0'.le hp1'
            have h1 : 1 / (1 / v3L n + (1 / v3L n) ^ 2) ≤ v3H (1 / Real.log (n : ℝ)) := by
              unfold v3H; exact one_div_le_one_div_of_le hq_pos hq_ub
            have h2 : v3L n / 2 < 1 / (1 / v3L n + (1 / v3L n) ^ 2) := by
              rw [lt_div_iff₀ (by positivity)]
              have heq : v3L n / 2 * (1 / v3L n + (1 / v3L n) ^ 2) = 1 / 2 + 1 / (2 * v3L n) := by
                field_simp [hLpos.ne']
              rw [heq]
              have : 1 / (2 * v3L n) < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
              linarith
            linarith
          have h0 := (v3_narrow_H_gt_half_Ra_and_sigma_zero hp1L_lo hp1L_hi tendsto_id hHgt).2
          simpa [Filter.map_id] using h0
        refine (Tendsto.if' (p := Aset) h1L_sig hσ0).congr fun n => ?_
        dsimp only [p_hi, v3ExtendedSigma]
        by_cases hA : Aset n
        · simp [hA]
        · have hA' : ¬ (p n * Real.log (n : ℝ) < 1) := hA
          simp [hA, hA']
      obtain ⟨_, htri⟩ := main_thm_1_6a_full_trichotomy p_hi hp_hi_lo hp_hi_hi
      obtain ⟨k_hi, hk_hi_gnp, hk_hi_gnm⟩ := (htri id tendsto_id).1 hσ_hi
      refine ⟨⟨fun n => if Aset n then k_lo n else k_hi n, ?_⟩,
        ⟨fun n => if Aset n then k'_lo n else k_hi n, ?_⟩⟩
      · refine (Tendsto.if' (p := Aset) hk_lo hk_hi_gnp).congr fun n => ?_
        by_cases hA : Aset n <;> simp [hA, p_lo, p_hi]
      · refine (Tendsto.if' (p := Aset) hk'_lo hk_hi_gnm).congr fun n => ?_
        by_cases hA : Aset n <;> simp [hA, p_lo, p_hi]
    · -- `¬ σ_ext → 0` ⇒ no bounded concentration in either model
      intro hnot
      rw [Metric.tendsto_nhds] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      have hbad : ∀ M : ℕ, ∃ n : ℕ, M < n ∧ ε ≤ |v3ExtendedSigma p n| := by
        intro M
        by_contra hall; push Not at hall
        apply hfreq
        filter_upwards [eventually_gt_atTop M] with n hn
        simpa [Real.dist_eq] using hall n hn
      let φ : ℕ → ℕ := Nat.rec (hbad 0).choose (fun _ prev => (hbad prev).choose)
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => (hbad (φ k)).choose_spec.1
      have hφ_far : ∀ k, ε ≤ |v3ExtendedSigma p (φ k)| := fun k => by
        cases k with
        | zero => exact (hbad 0).choose_spec.2
        | succ k => exact (hbad (φ k)).choose_spec.2
      have hφ_notA : ∀ k, ¬ Aset (φ k) := by
        intro k hA
        have h0 : v3ExtendedSigma p (φ k) = 0 := by unfold v3ExtendedSigma; exact ite_eq_left hA
        have := hφ_far k; rw [h0, abs_zero] at this; linarith
      have hφ_eq : ∀ k, p_hi (φ k) = p (φ k) := fun k => by dsimp only [p_hi]; exact ite_eq_right (hφ_notA k)
      have hσ_n0 : ¬ Tendsto (fun j => v3Sigma (φ j) (p_hi (φ j))) atTop (𝓝 0) := by
        intro hlim
        obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
        have h1 : v3ExtendedSigma p (φ k) = v3Sigma (φ k) (p_hi (φ k)) := by
          unfold v3ExtendedSigma; rw [ite_eq_right (hφ_notA k), hφ_eq k]
        rw [Real.dist_eq, sub_zero, ← h1] at hk
        linarith [hφ_far k]
      have hiff := main_thm_1_6a_full_concentration_iff p_hi φ hφ_mono.tendsto_atTop
        hp_hi_lo hp_hi_hi
      constructor
      · rintro ⟨B, S, hSB, hlim⟩
        apply hσ_n0
        refine hiff.1.mpr ⟨B, fun j => S (φ j), fun j => hSB (φ j), ?_⟩
        exact (hlim.comp hφ_mono.tendsto_atTop).congr fun j => by simp only [Function.comp_apply, hφ_eq j]
      · rintro ⟨B, S, hSB, hlim⟩
        apply hσ_n0
        refine hiff.2.mpr ⟨B, fun j => S (φ j), fun j => hSB (φ j), ?_⟩
        exact (hlim.comp hφ_mono.tendsto_atTop).congr fun j => by simp only [Function.comp_apply, hφ_eq j]
  refine ⟨hpartA, ?_, ?_⟩
  · -- Part (b)(i): `A < 17` and `0 ≤ p ≤ critP A`
    intro A hA p hp0 hp_cr
    have hp4 : ∀ᶠ n : ℕ in atTop, p n ≤ 4 / Real.log (n : ℝ) := by
      filter_upwards [hp_cr, v3_crit_narrow A, hLtop.eventually_gt_atTop 0] with n h1 ⟨_, h4⟩ hL
      exact h1.trans ((le_div_iff₀ hL).mpr h4)
    exact (hpartA p hp0 hp4).1 (v3ExtendedSigma_tendsto_zero_of_le_critP hA p hp0 hp_cr)
  · -- Part (b)(ii): False at `A = 17`
    have hno17 := (v3_theorem_1_6b_at_17).2.2
    have h17_nar := v3_crit_narrow 17
    constructor
    · rintro ⟨B, S, hSB, hlim⟩
      refine hno17 false ⟨B, fun n => (S n).image (Nat.cast : ℕ → ℤ),
        Eventually.of_forall fun n => (Finset.card_image_le).trans (hSB n), ?_⟩
      have h1 := hlim.const_sub 1; rw [sub_self] at h1
      refine h1.congr' ?_
      filter_upwards [h17_nar, hLtop.eventually_ge_atTop 10] with n _ _
      change 1 - gnpProb n (critP 17 n) _ = gnpProb n (critP 17 n) _
      rw [← gnpProb_compl (critP 17 n)]
      refine congrArg (gnpProb n (critP 17 n)) (funext fun G => propext ?_)
      simp [v3Chi]
    · rintro ⟨B, S, hSB, hlim⟩
      refine hno17 true ⟨B, fun n => (S n).image (Nat.cast : ℕ → ℤ),
        Eventually.of_forall fun n => (Finset.card_image_le).trans (hSB n), ?_⟩
      have h1 := hlim.const_sub 1; rw [sub_self] at h1
      refine h1.congr' ?_
      filter_upwards [h17_nar, hLtop.eventually_ge_atTop 10] with n ⟨_, h4⟩ hL
      have hLpos : 0 < v3L n := by linarith
      have hp1 : critP 17 n ≤ 1 := by
        have h2 : critP 17 n ≤ 4 / v3L n := (le_div_iff₀ hLpos).mpr h4
        have : 4 / v3L n ≤ 1 := by rw [div_le_one hLpos]; linarith
        linarith
      have hfl : Nat.floor (critP 17 n * (n.choose 2 : ℝ)) ≤ n.choose 2 :=
        Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hp1)
      change 1 - gnmProb n _ _ = gnmProb n _ _
      rw [← gnmProb_compl hfl]
      refine congrArg (gnmProb n _) (funext fun G => propext ?_)
      simp [v3Chi]

/-! ### Part 3: Flagship Export — Corollary 1.14 (`cor:v3-split`) -/

/-- **Corollary 1.14 (Ordinary versus equitable colouring):**
Fix `c > 2` and let `p(n) = c / ln n`.
1. There exists `K_eq : ℕ → ℕ` such that `χ_eq(G) ∈ {K_eq n, K_eq n + 1}` whp as `n → ∞`
   through ALL integers, in both `G(n, p)` and `G(n, ⌊p N⌋)`.
2. For ordinary colouring `χ(G)`, in both models:
   - If `c ≤ 4`, there exists a set `S_G : Set ℕ` of exact natural density `2 - 4 / c` such that
     for every bounded length `ℓ : ℝ` and every `ε > 0`, eventually along `atTop ⊓ 𝓟 S_G`,
     every interval `[y, y + ℓ]` has probability `≤ ε`.
   - If `4 < c`, for every bounded length `ℓ : ℝ` and every `ε > 0`, eventually through ALL `n`,
     every interval `[y, y + ℓ]` has probability `≤ ε`. -/
theorem main_cor_1_14_ordinary_vs_equitable {c : ℝ} (hc2 : 2 < c) :
    let p : ℕ → ℝ := fun n => c / Real.log (n : ℝ)
    (∃ K_eq : ℕ → ℕ,
      Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        equitableChromaticNumber G = (K_eq n : ℕ∞) ∨
        equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        equitableChromaticNumber G = (K_eq n : ℕ∞) ∨
        equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞))) atTop (𝓝 1)) ∧
    (c ≤ 4 → ∃ S_G : Set ℕ,
      Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => n ∈ S_G)).card : ℝ) / (N : ℝ))
        atTop (𝓝 (2 - 4 / c)) ∧
      ∀ ℓ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ 𝓟 S_G, ∀ y : ℝ,
        gnpProb n (p n) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
          (G.chromaticNumber.toNat : ℝ) ≤ y + ℓ) ≤ ε ∧
        gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
          y ≤ (G.chromaticNumber.toNat : ℝ) ∧ (G.chromaticNumber.toNat : ℝ) ≤ y + ℓ) ≤ ε) ∧
    (4 < c → ∀ ℓ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      gnpProb n (p n) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
        (G.chromaticNumber.toNat : ℝ) ≤ y + ℓ) ≤ ε ∧
      gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        y ≤ (G.chromaticNumber.toNat : ℝ) ∧ (G.chromaticNumber.toNat : ℝ) ≤ y + ℓ) ≤ ε) := by
  intro p
  have hc0 : 0 < c := by linarith
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Equitable two-point concentration through ALL `n` via `chi_eq_two_point_upto_C`
    refine chi_eq_two_point_upto_C hc0 p ?_ (Eventually.of_forall fun _ => le_rfl)
    have hpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      have h := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 2 / 3)).bound one_pos
      filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with n hn hn1
      have h1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h1 _),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul] at hn
      have hrw : (Real.log (n : ℝ)) ^ (3 : ℝ) = (Real.log (n : ℝ)) ^ (3 : ℕ) := by simp
      rwa [hrw] at hn
    filter_upwards [hpow, hLtop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn hL hn1
    have hnp : (0 : ℝ) < (n : ℝ) := by positivity
    have hL' : 0 < Real.log (n : ℝ) := hL
    dsimp only [p]
    rw [le_div_iff₀ hL', Real.rpow_neg hnp.le, inv_mul_eq_div, div_mul_eq_mul_div,
      div_le_iff₀ (Real.rpow_pos_of_pos hnp _)]
    have h1 : (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ 3 := by ring
    rw [h1]
    have h2 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ c * (n : ℝ) ^ (2 / 3 : ℝ) := by
      nlinarith [Real.rpow_pos_of_pos hnp (2 / 3 : ℝ)]
    linarith
  · -- Part 2: `2 < c ≤ 4` — density `2 - 4 / c` uniform bounded-interval anti-concentration
    intro hc4
    obtain ⟨_, ⟨S_G, hSG_dens, hSG_σ, _⟩, _, _, _⟩ := main_thm_1_6c_coexistence hc2 hc4
    have hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ) := by
      filter_upwards [hLtop.eventually_gt_atTop 0] with n hL
      have hLne : Real.log (n : ℝ) ≠ 0 := hL.ne'
      dsimp only [p]; rw [div_mul_cancel₀ _ hLne]; linarith
    have hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4 := by
      filter_upwards [hLtop.eventually_gt_atTop 0] with n hL
      have hLne : Real.log (n : ℝ) ≠ 0 := hL.ne'
      dsimp only [p]; rw [div_mul_cancel₀ _ hLne]; linarith
    have hR := v3Range_of_narrow hp_lo hp_hi
    have hdiff := v3_narrow_sigmaTot_sub_sigmaOne_zero hp_lo hp_hi
    obtain ⟨_, _, _, hHlim⟩ := log_ratio_facts_two_to_four hc2 hc4
    refine ⟨S_G, hSG_dens, fun ℓ ε hε => ?_⟩
    -- Prove uniformly for each model `M` by subsequence contradiction + `v3_interval_uniform`!
    have hmodel : ∀ M : V3Model, ∀ᶠ n : ℕ in atTop ⊓ 𝓟 S_G, ∀ y : ℝ,
        v3Prob M n (p n) (fun G => y ≤ v3ChiReal G ∧ v3ChiReal G ≤ y + ℓ) ≤ ε := by
      intro M
      by_contra hnot
      have hbad : ∀ N₀ : ℕ, ∃ n : ℕ, N₀ < n ∧ n ∈ S_G ∧ ∃ y : ℝ,
          ε < v3Prob M n (p n) (fun G => y ≤ v3ChiReal G ∧ v3ChiReal G ≤ y + ℓ) := by
        intro N₀
        by_contra hall; push Not at hall
        apply hnot
        rw [eventually_inf_principal]
        filter_upwards [eventually_gt_atTop N₀] with n hn hS using hall n hn hS
      let φ : ℕ → ℕ := Nat.rec (hbad 0).choose (fun _ prev => (hbad prev).choose)
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => (hbad (φ k)).choose_spec.1
      have hφ_S : ∀ k, φ k ∈ S_G := fun k => by
        cases k with
        | zero => exact (hbad 0).choose_spec.2.1
        | succ k => exact (hbad (φ k)).choose_spec.2.1
      have hφ_bad : ∀ k, ∃ y : ℝ,
          ε < v3Prob M (φ k) (p (φ k)) (fun G => y ≤ v3ChiReal G ∧ v3ChiReal G ≤ y + ℓ) := fun k => by
        cases k with
        | zero => exact (hbad 0).choose_spec.2.2
        | succ k => exact (hbad (φ k)).choose_spec.2.2
      have hσ1 : Tendsto (fun k => v3Sigma (φ k) (p (φ k))) atTop atTop :=
        hSG_σ.comp (tendsto_inf.mpr ⟨hφ_mono.tendsto_atTop, tendsto_principal.mpr (Eventually.of_forall hφ_S)⟩)
      have hσtot : Tendsto (fun k => v3TwoLayerSigma (φ k) (p (φ k))) atTop atTop :=
        tendsto_atTop_mono' atTop (hφ_mono.tendsto_atTop.eventually hdiff.1) hσ1
      have hHle : ∀ᶠ k in atTop, v3H (p (φ k)) ≤ v3L (φ k) / 2 := by
        filter_upwards [(hHlim.comp hφ_mono.tendsto_atTop).eventually
          (Iio_mem_nhds (show 2 / c < 1 by rw [div_lt_one hc0]; linarith)),
          (hLtop.comp hφ_mono.tendsto_atTop).eventually_gt_atTop 0] with k hH hL
        dsimp only [Function.comp_apply] at hH hL
        have := (div_lt_one hL).mp hH; linarith
      have Q := hR.seq hφ_mono.tendsto_atTop hHle
      have hℓ0 : Tendsto (fun k => ℓ / v3TwoLayerSigma (φ k) (p (φ k))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hσtot
      obtain ⟨k, hk⟩ := (v3_interval_uniform Q hσtot M hℓ0 hε).exists
      obtain ⟨y, hy⟩ := hφ_bad k
      linarith [hk y]
    filter_upwards [hmodel V3Model.gnp, hmodel V3Model.gnm] with n h1 h2 y
    exact ⟨h1 y, h2 y⟩
  · -- Part 3: `4 < c` — all `n` uniform bounded-interval anti-concentration via `thm17_every_n_above_52`
    intro hc4 ℓ ε hε
    have hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ) := by
      filter_upwards [hLtop.eventually_gt_atTop 0] with n hL
      have hLne : Real.log (n : ℝ) ≠ 0 := hL.ne'
      dsimp only [p]; rw [div_mul_cancel₀ _ hLne]; linarith
    have hp_hi : Tendsto (fun n : ℕ => p n * Real.log (Real.log (n : ℝ))) atTop (𝓝 0) := by
      have h1 := tendsto_logL_div_L_atTop.const_mul c
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hLtop.eventually_gt_atTop 0] with n _
      dsimp only [p, v3L]; ring
    have hp_strip : ∀ᶠ n : ℕ in atTop,
        4 + (53 : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ p n * Real.log (n : ℝ) := by
      have hlim : Tendsto (fun n : ℕ => 4 + (53 : ℝ) * (Real.log (v3L n) / v3L n)) atTop (𝓝 4) := by
        simpa using (tendsto_logL_div_L_atTop.const_mul 53).const_add 4
      filter_upwards [hlim.eventually (Iio_mem_nhds hc4), hLtop.eventually_gt_atTop 0] with n hn hL
      have hLne : Real.log (n : ℝ) ≠ 0 := hL.ne'
      dsimp only [p]; rw [div_mul_cancel₀ _ hLne]
      have hrew : (53 : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
          = 53 * (Real.log (v3L n) / v3L n) := by unfold v3L; ring
      linarith
    have hσ_top := thm17_width_above_52 (show (52 : ℝ) < 53 by norm_num) ⟨hp_lo, hp_hi⟩ hp_strip
    have hev := (thm17_every_n_above_52 (show (52 : ℝ) < 53 by norm_num) ⟨hp_lo, hp_hi⟩ hp_strip).2.2
      (fun _ => ℓ) (tendsto_const_nhds.div_atTop hσ_top) ε hε
    exact hev

end ChiGnpE2E
