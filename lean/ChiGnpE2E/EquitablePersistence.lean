module

public import ChiGnpE2E.Theorem14EquitableMain
import Mathlib.Tactic

/-!
# Paper 13 v3 — Persistence of Equitable Two-Point Concentration up to `C / ln n` (`EquitablePersistence`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves **Paper 13 v3 Theorem 1.4(a) extended / Theorem 1.8** end-to-end in Lean 4.37.0 over native
Mathlib `SimpleGraph (Fin n)` and native `equitableChromaticNumber`:
for EVERY fixed `C > 0` and EVERY edge density `p(n)` satisfying
`n^{-2/3} (log n)^2 ≤ p(n) ≤ C / log n`, BOTH `χ_eq(G(n, p(n)))` and `χ_eq(G(n, ⌊p(n) C(n, 2)⌋))`
retain explicit two-point concentration on `{K_eq, K_eq + 1}` whp at the SAME common first-moment
threshold `K_eq`, and likewise `χ_eq(G(n, m(n))) ∈ {K_eq, K_eq + 1}` whp for every `m(n)` in the
same range.

Architecture (incorporating Wave 140A §2.8 & §4 hotfixes):
1. **Equitable Tame Identity & Dense-Band Sharp Threshold Location:**
   - `equitableColorings_eq_tameColorings_L2`: `equitableColorings n k = tameColorings n k (1 - 1 / (2 k)) (2 k / q)`
     whenever `0 < q ≤ 1`.
   - `threshold_qs_sharp_location_dense_C`: locates both `K_gnm` and `K_eq_gnm` on the dense
     logarithmic band `1 / (4 log n) ≤ M / N ≤ C / log n` for arbitrary `C ≥ 2`, giving
     `n^{0.84} ≤ K ≤ K_eq ≤ n`, `(1 / (5 C)) (log n)^2 ≤ n / K_eq ≤ 10 (log n)^2`, and
     `|q_M (n / K_eq) - 2 log K_eq| ≤ 200 C / log n`.
2. **Dense-Band Region I & Region III for Arbitrary `C ≥ 2`:**
   - `equitable_regionI_single_dense_C`: Region I closure `R_I ≤ 1 + n^{-1/20}` via
     `engine2_regionI_profile_avg_le`.
   - `equitable_giant_bracket_le` & `equitable_giant_weight_le`: equitable Region III giant
     analysis with `t_cap = 1` and NO `htcap_sq_lo` or `q log k ≤ 2` assumption — every equitable
     giant has `(G_{ij} - s)_+ ≤ 1`, so `alpha_G_secant_decoupling` directly yields `-0.39 r s`
     unconditionally for all `C > 0` and all `r ≥ 1`!
   - `regionIII_giant_weight_G2_AC`: standalone general G2 bound with `A(C) = max 9 (4.5 C + 1)`
     preserving the exact `-0.128765` (`≤ -0.12 r s`) margin for `T_η` profiles.
   - `equitable_regionIII_profile_avg_dense_C`: full Region III closure `R_III ≤ n^{-1/20}` reusing
     `perm_heavy_skeleton_decomp`, `regionIII_secant_decoupling`, and `regionIII_medium_sum_le`.
3. **Dense-Band Region II via `regionII_oriented_sum_sharp_core` & Full-Range Glue:**
   - `equitable_second_moment_single_dense_C`: combines Region I, Region II (direct call to the
     already `C`-independent `regionII_oriented_sum_sharp_core` at `δ = 1`), and Region III via
     `gnm_second_moment_three_region_decomp`.
   - `equitable_window_lower_and_second_moment_upto_C`: glues the dense band `1 / (2 log n) ≤ p ≤ C / log n`
     pointwise at `1 / log n` with `equitable_window_lower_and_second_moment` (at `ε = 1`).
   - `main_thm_1_8_equitable_common_center`, `main_thm_1_8_equitable_gnm`, `chi_eq_two_point_upto_C`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Equitable Tame Identity & Dense-Band Sharp Threshold Location for Arbitrary `C ≥ 2` -/

/-- For any `0 < k` and `0 < q ≤ 1`, `equitableColorings n k` coincides with
`tameColorings n k (1 - 1 / (2 * k)) (2 * k / q)` (since every equitable coloring has
`|a_c - n / k| ≤ 1 - 1 / (2 k) < 1`, hence `∑_c (a_c - n / k)^2 ≤ k ≤ 2 k / q`). -/
theorem equitableColorings_eq_tameColorings_L2 {n k : ℕ} {q : ℝ}
    (hk : 0 < k) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    equitableColorings n k = tameColorings n k (1 - 1 / (2 * (k : ℝ))) (2 * (k : ℝ) / q) := by
  rw [equitableColorings_eq_tameColorings hk]
  ext σ
  simp only [tameColorings, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, le_trans h2 ?_⟩
    rw [le_div_iff₀ hq0]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith only [hq1, hk_nn]
  · rintro ⟨h1, _⟩
    refine ⟨h1, ?_⟩
    have hpt : ∀ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 ≤ 1 := fun c => by
      have hab := h1 c
      have hle1 : 1 - 1 / (2 * (k : ℝ)) ≤ 1 := by
        have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
        linarith only [this]
      have hab1 : |((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ 1 := le_trans hab hle1
      rw [← sq_abs]
      nlinarith only [hab1, abs_nonneg (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ))]
    calc ∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2
        ≤ ∑ _c : Fin k, (1 : ℝ) := Finset.sum_le_sum fun c _ => hpt c
      _ = (k : ℝ) := by simp

set_option maxHeartbeats 800000 in
/-- **Dense-Band Sharp Threshold Location for Arbitrary `C ≥ 2`:**
For any `C ≥ 2`, `10000 ≤ n`, `1 ≤ M < n.choose 2`, `max (10^12) (10^6 * C^2) ≤ log n`,
`10^6 ≤ n^{1/1000}`, `(log n)^2 ≤ n^{1/1000}`, `(1 / 4) / log n ≤ M / N ≤ C / log n`, and
`1 / log n ≤ η ≤ 1`, locates both `K := K_gnm n M η` and `K_eq := K_eq_gnm n M η`:
- `n^{0.84} ≤ K`, `10^94 + 1 ≤ K ≤ K_eq ≤ n`,
- `(1 / (5 * C)) * (log n)^2 ≤ n / K_eq` and `n / K ≤ 10 * (log n)^2`,
- `|q_M * (n / K) - 2 * log K| ≤ (200 * C) / log n` and
  `|q_M * (n / K_eq) - 2 * log K_eq| ≤ (200 * C) / log n`. -/
theorem threshold_qs_sharp_location_dense_C {C : ℝ} (hC2 : 2 ≤ C)
    {n M : ℕ} {η : ℝ}
    (hn : 10000 ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 6 * C ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 4 : ℝ) / Real.log (n : ℝ) ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ C / Real.log (n : ℝ))
    (hη_lo : 1 / Real.log (n : ℝ) ≤ η) (hη_hi : η ≤ 1) :
    let N := n.choose 2
    let q_M : ℝ := -Real.log (1 - (M : ℝ) / (N : ℝ))
    let K := K_gnm n M η
    let K_eq := K_eq_gnm n M η
    (n : ℝ) ^ (84 / 100 : ℝ) ≤ (K : ℝ) ∧ (10 : ℕ) ^ 94 + 1 ≤ K ∧ K ≤ K_eq ∧ K_eq ≤ n ∧
    (1 / (5 * C)) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (K_eq : ℝ) ∧
    (n : ℝ) / (K : ℝ) ≤ 10 * (Real.log (n : ℝ)) ^ 2 ∧
    |q_M * ((n : ℝ) / (K : ℝ)) - 2 * Real.log (K : ℝ)| ≤ (200 * C) / Real.log (n : ℝ) ∧
    |q_M * ((n : ℝ) / (K_eq : ℝ)) - 2 * Real.log (K_eq : ℝ)| ≤ (200 * C) / Real.log (n : ℝ) := by
  intro N q_M K K_eq
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  have hC_pos : 0 < C := by linarith only [hC2]
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlognC2 : (10 : ℝ) ^ 6 * C ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hC_div_log : C / Real.log (n : ℝ) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [div_le_div_iff₀ hlogn_pos (by positivity)]
    have hC1 : C ≤ C ^ 2 := by nlinarith only [hC2]
    nlinarith only [hlognC2, hC1]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hpM_sm : p_M ≤ 1 / (10 : ℝ) ^ 6 := le_trans hpM_hi hC_div_log
  have hqM_ge_p : p_M ≤ q_M := by
    dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hqM_lo : (1 / 4 : ℝ) / Real.log (n : ℝ) ≤ q_M := le_trans hpM_lo hqM_ge_p
  have hqM_hi : q_M ≤ (11 / 10 : ℝ) * C / Real.log (n : ℝ) := by
    dsimp only [q_M]
    have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm])
    have h2 : p_M + p_M ^ 2 ≤ (11 / 10 : ℝ) * p_M := by nlinarith only [hpM_sm, hpM_pos]
    have h3 : (11 / 10 : ℝ) * p_M ≤ (11 / 10 : ℝ) * C / Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hpM_hi (by norm_num : (0 : ℝ) ≤ 11 / 10)
      linarith only [this, show (11 / 10 : ℝ) * (C / Real.log (n : ℝ)) = (11 / 10 : ℝ) * C / Real.log (n : ℝ) by ring]
    linarith only [h1, h2, h3]
  have hK_spec := K_gnm_spec (by omega : 1 ≤ n) hM_lt.le hη_hi
  have hKeq_spec := K_eq_gnm_spec (by omega : 1 ≤ n) hM_lt.le hη_hi
  have hK_le_Keq : K ≤ K_eq := K_gnm_le_K_eq_gnm (by omega : 1 ≤ n) hM_lt.le hη_hi
  have hK1 : 1 ≤ K := hK_spec.1
  have hKn : K ≤ n := hK_spec.2.1
  have hKeq1 : 1 ≤ K_eq := hKeq_spec.1
  have hKeqn : K_eq ≤ n := hKeq_spec.2.1
  -- Step 1: Upper bound on `q_M * (n / k)` for ANY `k` with `1 / log n ≤ Z_all_gnm n M k`:
  have hupper_qs : ∀ k : ℕ, 1 ≤ k → k ≤ n → 1 / Real.log (n : ℝ) ≤ Z_all_gnm n M k →
      q_M * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) + (2 * C) / Real.log (n : ℝ) := by
    intro k hk1 hkn hZk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hcrude := Z_all_gnm_le_crude_exp (by omega : 2 ≤ n) hk1 hM_lt
    have hlog := Real.log_le_log (by positivity) (le_trans hZk hcrude)
    rw [Real.log_div one_ne_zero hlogn_pos.ne', Real.log_one, zero_sub, Real.log_exp] at hlog
    have hk3 : 3 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk_le2 : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
      have hlogk_le1 : Real.log (k : ℝ) ≤ 1 := le_trans (Real.log_le_log hk_pos hk_le2) (by linarith [Real.log_two_lt_d9])
      have hnk_ge : (n : ℝ) / 4 ≤ (n : ℝ) / (k : ℝ) - 1 := by
        have h1 : (n : ℝ) / 2 ≤ (n : ℝ) / (k : ℝ) := div_le_div_of_nonneg_left hn_pos.le hk_pos hk_le2
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [h1, hnR]
      have hq_nk : 10 ≤ q_M * ((n : ℝ) / (k : ℝ) - 1) := by
        have h1 := mul_le_mul hqM_lo hnk_ge (by positivity) (by positivity)
        have h2 : (1 / 4 : ℝ) / Real.log (n : ℝ) * ((n : ℝ) / 4) = (n : ℝ) / (16 * Real.log (n : ℝ)) := by ring
        have h3 : 10 ≤ (n : ℝ) / (16 * Real.log (n : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn12]
          have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (999 / 1000 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          have h999 : (160 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) :=
            le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          nlinarith only [hlog_n, hsp, h999, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
        linarith only [h1, h2, h3]
      have hll : Real.log (Real.log (n : ℝ)) ≤ (n : ℝ) :=
        le_trans (Real.log_le_self hlogn_pos.le) (Real.log_le_self hn_pos.le)
      have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
      have hn10k : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hrewq : q_M * (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) = (n : ℝ) * (q_M * ((n : ℝ) / (k : ℝ) - 1)) := by ring
      nlinarith only [hlog, hk_le2, hlogk_le1, hlogk_nn, hq_nk, hll, hn10k, hrewq, hk_pos]
    have hlogk_ge1 : 1 ≤ Real.log (k : ℝ) := by
      have h1 : Real.exp 1 ≤ (k : ℝ) := by
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
    have hll_n : 2 * Real.log (Real.log (n : ℝ)) / (n : ℝ) ≤ (1 / 10 : ℝ) / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hlogn_pos]
      have hll : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := Real.log_le_self hlogn_pos.le
      have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (999 / 1000 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have h999 : (20 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      nlinarith only [hll, hlog2_rpow, hsp, h999, hlogn_pos, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
    have h1 : q_M * ((n : ℝ) / (k : ℝ) - 1) ≤ 2 * Real.log (k : ℝ) + 2 * Real.log (Real.log (n : ℝ)) / (n : ℝ) := by
      have hkn_nn : 0 ≤ (k : ℝ) * (Real.log (k : ℝ) - 1) := by nlinarith only [hk_pos, hlogk_ge1]
      have h2 : (n : ℝ) * (q_M * ((n : ℝ) / (k : ℝ) - 1)) ≤ (n : ℝ) * (2 * Real.log (k : ℝ)) + 2 * Real.log (Real.log (n : ℝ)) := by
        linarith only [hlog, hkn_nn, show q_M * (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2 = (n : ℝ) * (q_M * ((n : ℝ) / (k : ℝ) - 1)) / 2 by ring]
      have hdiv := div_le_div_of_nonneg_right h2 hn_pos.le
      rwa [mul_div_cancel_left₀ _ hn_pos.ne', add_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
    have hsumC : (1 / 10 : ℝ) / Real.log (n : ℝ) + (11 / 10 : ℝ) * C / Real.log (n : ℝ) ≤ (2 * C) / Real.log (n : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hC2]) hlogn_pos.le
    linarith only [h1, hll_n, hqM_hi, hsumC, show q_M * ((n : ℝ) / (k : ℝ) - 1) = q_M * ((n : ℝ) / (k : ℝ)) - q_M by ring]
  have hK_ub_qs := hupper_qs K hK1 hKn (le_trans hη_lo hK_spec.2.2.1)
  have hKeq_ub_qs := hupper_qs K_eq hKeq1 hKeqn (le_trans (le_trans hη_lo hKeq_spec.2.2.1) (Z_eq_gnm_le_Z_all_gnm n M K_eq))
  -- Step 2: From `hK_ub_qs` and `q_M ≥ 1 / (4 log n)`, deduce `n / K ≤ 10 * (log n)^2`, `n^{0.84} ≤ K`, `10^94 + 1 ≤ K`:
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hs_K_hi : (n : ℝ) / (K : ℝ) ≤ 10 * (Real.log (n : ℝ)) ^ 2 := by
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast hKn)
    have h2C : (2 * C) / Real.log (n : ℝ) ≤ 1 := by
      have : (2 * C) / Real.log (n : ℝ) = 2 * (C / Real.log (n : ℝ)) := by ring
      linarith only [this, hC_div_log]
    have hqs_le : q_M * ((n : ℝ) / (K : ℝ)) ≤ (5 / 2 : ℝ) * Real.log (n : ℝ) := by
      linarith only [hK_ub_qs, hlogK_le, h2C, hlogn12]
    have h1 := le_trans (mul_le_mul_of_nonneg_right hqM_lo (by positivity : 0 ≤ (n : ℝ) / (K : ℝ))) hqs_le
    have h2 := mul_le_mul_of_nonneg_left h1 hlogn_pos.le
    have hrew : Real.log (n : ℝ) * ((1 / 4 : ℝ) / Real.log (n : ℝ) * ((n : ℝ) / (K : ℝ)))
        = (1 / 4 : ℝ) * ((n : ℝ) / (K : ℝ)) := by field_simp [hlogn_pos.ne']
    rw [hrew] at h2
    nlinarith only [h2]
  have hK_lo84 : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (K : ℝ) := by
    have h1 : (n : ℝ) ≤ 10 * (Real.log (n : ℝ)) ^ 2 * (K : ℝ) := (div_le_iff₀ hK_pos).mp hs_K_hi
    have h2 : 10 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
      have hsp : (n : ℝ) ^ (16 / 100 : ℝ) = (n : ℝ) ^ (159 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h159 : (10 : ℝ) ≤ (n : ℝ) ^ (159 / 1000 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      nlinarith only [hsp, h159, hlog2_rpow, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
    have hsp2 : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [h1, h2, hsp2, hK_pos, Real.rpow_pos_of_pos hn_pos (16 / 100 : ℝ)]
  have hK94 : (10 : ℕ) ^ 94 + 1 ≤ K := by
    have h1 : ((10 : ℝ) ^ 94 + 1) ≤ (n : ℝ) ^ (84 / 100 : ℝ) := by
      have h2 := pow_le_pow_left₀ (by positivity) hn001 20
      have h3 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ (20 : ℕ) = (n : ℝ) ^ (20 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have h4 : ((10 : ℝ) ^ 6) ^ (20 : ℕ) = (10 : ℝ) ^ 120 := by norm_num
      have h5 : (10 : ℝ) ^ 94 + 1 ≤ (10 : ℝ) ^ 120 := by norm_num
      linarith only [h2, h3, h4, h5, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (20 / 1000 : ℝ) ≤ 84 / 100 by norm_num)]
    exact_mod_cast le_trans h1 hK_lo84
  -- Step 3: Upper bound `K_eq ≤ k_hi := ⌈4 * n * q_M / log n⌉ ≤ 5 * C * n / (log n)^2`:
  set k_hi : ℕ := Nat.ceil (4 * (n : ℝ) * q_M / Real.log (n : ℝ))
  have hkhi_ge : 4 * (n : ℝ) * q_M / Real.log (n : ℝ) ≤ (k_hi : ℝ) := Nat.le_ceil _
  have hkhi_le : (k_hi : ℝ) ≤ 4 * (n : ℝ) * q_M / Real.log (n : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hkhi_ge_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k_hi : ℝ) := by
    have h1 : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ 4 * (n : ℝ) * q_M / Real.log (n : ℝ) := by
      have ha := mul_le_mul_of_nonneg_left hqM_lo (show 0 ≤ 4 * (n : ℝ) / Real.log (n : ℝ) by positivity)
      have hr1 : 4 * (n : ℝ) / Real.log (n : ℝ) * ((1 / 4 : ℝ) / Real.log (n : ℝ)) = (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
      have hr2 : 4 * (n : ℝ) / Real.log (n : ℝ) * q_M = 4 * (n : ℝ) * q_M / Real.log (n : ℝ) := by ring
      linarith only [ha, hr1, hr2]
    have h2 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlogn_pos)]
      have hsp : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        calc (n : ℝ) ^ (1 / 3 + 1 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      nlinarith only [hlog2_rpow, hsp, Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)]
    linarith only [hkhi_ge, h1, h2]
  have hkhi_1 : 1 ≤ k_hi := by
    have : (1 : ℝ) ≤ (k_hi : ℝ) := le_trans (Real.one_le_rpow hn_ge1 (by norm_num)) hkhi_ge_n13
    exact_mod_cast this
  have hkhi_le_n : k_hi ≤ n ∧ (k_hi : ℝ) ≤ 5 * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have h1 : 4 * (n : ℝ) * q_M / Real.log (n : ℝ) ≤ (44 / 10 : ℝ) * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      have ha := mul_le_mul_of_nonneg_left hqM_hi (show 0 ≤ 4 * (n : ℝ) / Real.log (n : ℝ) by positivity)
      have hr1 : 4 * (n : ℝ) / Real.log (n : ℝ) * q_M = 4 * (n : ℝ) * q_M / Real.log (n : ℝ) := by ring
      have hr2 : 4 * (n : ℝ) / Real.log (n : ℝ) * ((11 / 10 : ℝ) * C / Real.log (n : ℝ))
          = (44 / 10 : ℝ) * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
      linarith only [ha, hr1, hr2]
    have h2 : (1 : ℝ) ≤ (6 / 10 : ℝ) * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlogn_pos), one_mul]
      have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      nlinarith only [hlog2_rpow, hsp, hC2, hn_pos]
    have h3 : (k_hi : ℝ) ≤ 5 * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      linarith only [hkhi_le, h1, h2,
        show (44 / 10 : ℝ) * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 + (6 / 10 : ℝ) * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2
            = 5 * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring]
    have h4 : 5 * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hlogn_pos)]
      have hC_l : 5 * C ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlognC2, hlogn12, hC2]
      nlinarith only [hC_l, hn_pos]
    exact ⟨by exact_mod_cast le_trans h3 h4, h3⟩
  have hKeq_le_khi : K_eq ≤ k_hi := by
    have hkhi_pos : (0 : ℝ) < (k_hi : ℝ) := Nat.cast_pos.mpr hkhi_1
    have hFeq_le := equitableMonoPairs_le_ns_half (n := n) hkhi_1
    have hs_hi_le : (n : ℝ) / (k_hi : ℝ) ≤ Real.log (n : ℝ) / (4 * q_M) := by
      rw [div_le_div_iff₀ hkhi_pos (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hkhi_ge hlogn_pos.le
      rw [mul_div_cancel₀ _ hlogn_pos.ne'] at hm; linarith only [hm]
    have hFeq_N8 : (equitableMonoPairs n k_hi : ℝ) ≤ (N : ℝ) / 8 := by
      have hk1000 : (1000 : ℝ) ≤ (k_hi : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) hkhi_ge_n13))
      have hs_n : (n : ℝ) / (k_hi : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000
      have h1n : (1 : ℝ) ≤ (n : ℝ) / 1000 := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hnR]
      nlinarith only [hFeq_le, hs_n, h1n, hN_ge, hn_pos]
    have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by
      have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
    have hMF : M + equitableMonoPairs n k_hi < N := by
      exact_mod_cast (show ((M + equitableMonoPairs n k_hi : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith only [hFeq_N8, hM_N8, hN_pos])
    have hlb := Z_eq_gnm_ge_equitable (by omega : 2 ≤ n) hkhi_1 hkhi_le_n.1 hMF
    dsimp only at hlb
    set p_e : ℝ := (M : ℝ) / ((N - equitableMonoPairs n k_hi : ℕ) : ℝ)
    set q_e : ℝ := -Real.log (1 - p_e)
    have hNF_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ((N - equitableMonoPairs n k_hi : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : equitableMonoPairs n k_hi ≤ N)]; linarith only [hFeq_N8]
    have hpe_le : p_e ≤ (8 / 7 : ℝ) * p_M := by
      have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (7 / 8 : ℝ) * (N : ℝ)) hNF_ge
      linarith only [h1, show (M : ℝ) / ((7 / 8 : ℝ) * (N : ℝ)) = (8 / 7 : ℝ) * p_M by dsimp only [p_M]; ring]
    have hpe_sm : p_e ≤ 2 / (10 : ℝ) ^ 6 := by linarith only [hpe_le, hpM_sm]
    have hqe_le : q_e ≤ (12 / 10 : ℝ) * q_M := by
      have h1 : q_e ≤ p_e + p_e ^ 2 := by
        dsimp only [q_e]; linarith only [le_log_one_sub_quad (show 0 ≤ p_e by dsimp only [p_e]; positivity) (by linarith only [hpe_sm])]
      have hpe_nn : 0 ≤ p_e := by dsimp only [p_e]; positivity
      nlinarith only [h1, hpe_le, hpe_sm, hpe_nn, hqM_ge_p]
    have hlog_khi : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k_hi : ℝ) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hkhi_ge_n13; rwa [Real.log_rpow hn_pos] at this
    have hqe_term : q_e * ((n : ℝ) / (k_hi : ℝ) + 1) / 2 ≤ (16 / 100 : ℝ) * Real.log (n : ℝ) := by
      have h1 : q_e * ((n : ℝ) / (k_hi : ℝ)) ≤ (3 / 10 : ℝ) * Real.log (n : ℝ) := by
        have ha := mul_le_mul hqe_le hs_hi_le (by positivity) (by positivity)
        have hrew : (12 / 10 : ℝ) * q_M * (Real.log (n : ℝ) / (4 * q_M)) = (3 / 10 : ℝ) * Real.log (n : ℝ) := by
          field_simp [hqM_pos.ne']; ring
        linarith only [ha, hrew]
      have h2 : q_e ≤ 1 := by
        have hq1 : q_M ≤ 1 / 2 := by
          have : (11 / 10 : ℝ) * C / Real.log (n : ℝ) = (11 / 10 : ℝ) * (C / Real.log (n : ℝ)) := by ring
          linarith only [hqM_hi, this, hC_div_log]
        linarith only [hqe_le, hq1]
      linarith only [h1, h2, hlogn12]
    have hpen : (k_hi : ℝ) * (2 * Real.log (n : ℝ) + 5) ≤ (1 / 100 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hkhi_le_n.2 (show 0 ≤ 2 * Real.log (n : ℝ) + 5 by linarith only [hlogn12])
      have h2 : 5 * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 * (2 * Real.log (n : ℝ) + 5) ≤ 15 * C * (n : ℝ) / Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]
        have hlin : 5 * (2 * Real.log (n : ℝ) + 5) ≤ 15 * Real.log (n : ℝ) := by linarith only [hlogn12]
        have hcnl : 0 ≤ C * (n : ℝ) * Real.log (n : ℝ) := by positivity
        nlinarith only [hlin, hcnl]
      have h3 : 15 * C * (n : ℝ) / Real.log (n : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
        rw [div_le_iff₀ hlogn_pos]
        have hsq : 15 * C ≤ (1 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlognC2, hlogn12, hC2]
        nlinarith only [hsq, hn_pos]
      linarith only [h1, h2, h3]
    have hexp_ge0 : 0 ≤ (n : ℝ) * (Real.log (k_hi : ℝ) - q_e * ((n : ℝ) / (k_hi : ℝ) + 1) / 2) - (k_hi : ℝ) * (2 * Real.log (n : ℝ) + 5) := by
      nlinarith only [hlog_khi, hqe_term, hpen, hn_pos, hlogn12]
    have hZ1 : η ≤ Z_eq_gnm n M k_hi := le_trans hη_hi (le_trans (Real.one_le_exp hexp_ge0) hlb)
    by_contra hgt; push Not at hgt
    have := hKeq_spec.2.2.2 k_hi hkhi_1 hgt
    linarith only [this, hZ1]
  have hs_eq_lo : (1 / (5 * C)) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (K_eq : ℝ) := by
    have hKeq_pos : (0 : ℝ) < (K_eq : ℝ) := Nat.cast_pos.mpr hKeq1
    have hKeq_le : (K_eq : ℝ) ≤ 5 * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := le_trans (by exact_mod_cast hKeq_le_khi) hkhi_le_n.2
    rw [le_div_iff₀ hKeq_pos]
    have hm := mul_le_mul_of_nonneg_left hKeq_le (show 0 ≤ (1 / (5 * C)) * (Real.log (n : ℝ)) ^ 2 by positivity)
    have hrew : (1 / (5 * C)) * (Real.log (n : ℝ)) ^ 2 * (5 * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) = (n : ℝ) := by
      field_simp [hC_pos.ne', (sq_pos_of_pos hlogn_pos).ne']
    linarith only [hm, hrew]
  -- Step 4: Lower bound on `q_M * (n / k)` for `K ≤ k ≤ K_eq` with `Z_eq_gnm n M (k - 1) < 1`:
  have hlower_qs : ∀ k : ℕ, K ≤ k → k ≤ K_eq → Z_eq_gnm n M (k - 1) < 1 →
      2 * Real.log (k : ℝ) - (200 * C) / Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (k : ℝ)) := by
    intro k hk_ge hk_le hZlt
    set km := k - 1
    have hk_big : (10 : ℕ) ^ 94 + 1 ≤ k := le_trans hK94 hk_ge
    have hkm1 : 1 ≤ km := by omega
    have hkmn : km ≤ n := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkm_pos : (0 : ℝ) < (km : ℝ) := Nat.cast_pos.mpr hkm1
    have hFeq_le := equitableMonoPairs_le_ns_half (n := n) hkm1
    have hkm_ge1000 : (1000 : ℝ) ≤ (km : ℝ) := by exact_mod_cast (show 1000 ≤ km by omega)
    have hFeq_N8 : (equitableMonoPairs n km : ℝ) ≤ (N : ℝ) / 8 := by
      have hs_km_n : (n : ℝ) / (km : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hkm_ge1000
      have h1n : (1 : ℝ) ≤ (n : ℝ) / 1000 := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hnR]
      nlinarith only [hFeq_le, hs_km_n, h1n, hN_ge, hn_pos]
    have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
    have hMF : M + equitableMonoPairs n km < N := by
      exact_mod_cast (show ((M + equitableMonoPairs n km : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith only [hFeq_N8, hM_N8, hN_pos])
    have hlb := Z_eq_gnm_ge_equitable (by omega : 2 ≤ n) hkm1 hkmn hMF
    dsimp only at hlb
    set p_e : ℝ := (M : ℝ) / ((N - equitableMonoPairs n km : ℕ) : ℝ)
    set q_e : ℝ := -Real.log (1 - p_e)
    have hneg : (n : ℝ) * (Real.log (km : ℝ) - q_e * ((n : ℝ) / (km : ℝ) + 1) / 2) - (km : ℝ) * (2 * Real.log (n : ℝ) + 5) < 0 := by
      by_contra hge; push Not at hge; linarith [Real.one_le_exp hge, lt_of_le_of_lt hlb hZlt]
    have hdiv_n : Real.log (km : ℝ) - ((km : ℝ) / (n : ℝ)) * (2 * Real.log (n : ℝ) + 5)
        < q_e * ((n : ℝ) / (km : ℝ) + 1) / 2 := by
      have h1 : (n : ℝ) * (Real.log (km : ℝ) - ((km : ℝ) / (n : ℝ)) * (2 * Real.log (n : ℝ) + 5))
          < (n : ℝ) * (q_e * ((n : ℝ) / (km : ℝ) + 1) / 2) := by
        have hrew : (n : ℝ) * (((km : ℝ) / (n : ℝ)) * (2 * Real.log (n : ℝ) + 5)) = (km : ℝ) * (2 * Real.log (n : ℝ) + 5) := by
          field_simp [hn_pos.ne']
        linarith only [hneg, hrew]
      exact lt_of_mul_lt_mul_left h1 hn_pos.le
    have hpen : ((km : ℝ) / (n : ℝ)) * (2 * Real.log (n : ℝ) + 5) ≤ (15 * C) / Real.log (n : ℝ) := by
      have hkm_le_Keq : (km : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast (show km ≤ K_eq by omega)
      have hkm_div : (km : ℝ) / (n : ℝ) ≤ (5 * C) / (Real.log (n : ℝ)) ^ 2 := by
        have h1 : (K_eq : ℝ) / (n : ℝ) ≤ (5 * C) / (Real.log (n : ℝ)) ^ 2 := by
          rw [div_le_div_iff₀ hn_pos (sq_pos_of_pos hlogn_pos)]
          have hm := (le_div_iff₀ (Nat.cast_pos.mpr hKeq1)).mp hs_eq_lo
          have hm2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 5 * C by positivity)
          have hrw : 5 * C * ((1 / (5 * C)) * (Real.log (n : ℝ)) ^ 2 * (K_eq : ℝ)) = (K_eq : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
            field_simp [hC_pos.ne']
          linarith only [hm2, hrw, show 5 * C * (n : ℝ) = (n : ℝ) * (5 * C) by ring]
        exact le_trans (div_le_div_of_nonneg_right hkm_le_Keq hn_pos.le) h1
      have h2 := mul_le_mul_of_nonneg_right hkm_div (show 0 ≤ 2 * Real.log (n : ℝ) + 5 by linarith only [hlogn12])
      have h3 : (5 * C) / (Real.log (n : ℝ)) ^ 2 * (2 * Real.log (n : ℝ) + 5) ≤ (15 * C) / Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]
        have hlin : 5 * C * (2 * Real.log (n : ℝ) + 5) ≤ 15 * C * Real.log (n : ℝ) := by nlinarith only [hlogn12, hC_pos]
        nlinarith only [hlin, hlogn_pos]
      linarith only [h2, h3]
    have hlog_km : Real.log (k : ℝ) - 1 / Real.log (n : ℝ) ≤ Real.log (km : ℝ) := by
      have h1 : Real.log ((k : ℝ) / (km : ℝ)) ≤ (k : ℝ) / (km : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hkm_pos)
      rw [Real.log_div hk_pos.ne' hkm_pos.ne'] at h1
      have h2 : (k : ℝ) / (km : ℝ) - 1 = 1 / (km : ℝ) := by
        have : (k : ℝ) = (km : ℝ) + 1 := by exact_mod_cast (show k = km + 1 by omega)
        rw [this]; field_simp [hkm_pos.ne']; ring
      have h3 : 1 / (km : ℝ) ≤ 1 / Real.log (n : ℝ) := by
        refine one_div_le_one_div_of_le hlogn_pos ?_
        have hlog_le : 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) := by
          have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn12]
          have hsp : (n : ℝ) ^ (839 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (84 / 100 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have h839 : (2 : ℝ) ≤ (n : ℝ) ^ (839 / 1000 : ℝ) :=
            le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          nlinarith only [hlog_n, hsp, h839, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
        have hk_ge84 : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ) := le_trans hK_lo84 (by exact_mod_cast hk_ge)
        have : (k : ℝ) = (km : ℝ) + 1 := by exact_mod_cast (show k = km + 1 by omega)
        linarith only [hlog_le, hk_ge84, this, hlogn12]
      linarith only [h1, h2, h3]
    have hqe_ub : q_e * ((n : ℝ) / (km : ℝ) + 1) ≤ q_M * ((n : ℝ) / (k : ℝ)) + (20 * C) / Real.log (n : ℝ) := by
      have hNF_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ((N - equitableMonoPairs n km : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : equitableMonoPairs n km ≤ N)]; linarith only [hFeq_N8]
      have hpe_le : p_e ≤ (8 / 7 : ℝ) * p_M := by
        have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (7 / 8 : ℝ) * (N : ℝ)) hNF_ge
        linarith only [h1, show (M : ℝ) / ((7 / 8 : ℝ) * (N : ℝ)) = (8 / 7 : ℝ) * p_M by dsimp only [p_M]; ring]
      have hpe_sm : p_e ≤ 2 / (10 : ℝ) ^ 6 := by linarith only [hpe_le, hpM_sm]
      have hpe_ge : p_M ≤ p_e := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by linarith only [hNF_ge, hN_pos]) (by exact_mod_cast Nat.sub_le N _)
      have hdp : p_e - p_M ≤ (8 / 7 : ℝ) * p_M * ((equitableMonoPairs n km : ℝ) / (N : ℝ)) := by
        have heq : p_e - p_M = p_e * ((equitableMonoPairs n km : ℝ) / (N : ℝ)) := by
          dsimp only [p_e, p_M]; rw [Nat.cast_sub (by omega : equitableMonoPairs n km ≤ N)]
          have hne : (N : ℝ) - (equitableMonoPairs n km : ℝ) ≠ 0 := by linarith only [hFeq_N8, hN_pos]
          field_simp [hN_pos.ne', hne]; ring
        rw [heq]; exact mul_le_mul_of_nonneg_right hpe_le (by positivity)
      have hdq : q_e - q_M ≤ 2 * (p_e - p_M) := by
        dsimp only [q_e, q_M]
        have h1 : (1 - p_M) / (1 - p_e) = 1 + (p_e - p_M) / (1 - p_e) := by
          field_simp [show (1 - p_e : ℝ) ≠ 0 by linarith only [hpe_sm]]; ring
        have h2 : Real.log ((1 - p_M) / (1 - p_e)) = -Real.log (1 - p_e) - (-Real.log (1 - p_M)) := by
          rw [Real.log_div (by linarith only [hpM_sm]) (by linarith only [hpe_sm])]; ring
        have h3 : Real.log (1 + (p_e - p_M) / (1 - p_e)) ≤ (p_e - p_M) / (1 - p_e) := by
          have hpos : 0 < 1 + (p_e - p_M) / (1 - p_e) := by
            have h1' : 0 ≤ p_e - p_M := by linarith only [hpe_ge]
            have h2' : 0 < 1 - p_e := by linarith only [hpe_sm]
            positivity
          linarith only [Real.log_le_sub_one_of_pos hpos]
        have h4 : (p_e - p_M) / (1 - p_e) ≤ 2 * (p_e - p_M) := by
          rw [div_le_iff₀ (by linarith only [hpe_sm])]; nlinarith only [hpe_ge, hpe_sm]
        rw [h1] at h2; linarith only [h2, h3, h4]
      have hF_N : (equitableMonoPairs n km : ℝ) / (N : ℝ) ≤ 4 / (km : ℝ) := by
        rw [div_le_div_iff₀ hN_pos hkm_pos]
        have h1 : (n : ℝ) / (km : ℝ) + 1 ≤ 2 * ((n : ℝ) / (km : ℝ)) := by
          have hs1 : (1 : ℝ) ≤ (n : ℝ) / (km : ℝ) := (one_le_div hkm_pos).mpr (by exact_mod_cast hkmn)
          linarith only [hs1]
        have h2 : (equitableMonoPairs n km : ℝ) ≤ (n : ℝ) ^ 2 / (km : ℝ) := by
          have := mul_le_mul_of_nonneg_left h1 hn_pos.le
          have hrw : (n : ℝ) * (2 * ((n : ℝ) / (km : ℝ))) / 2 = (n : ℝ) ^ 2 / (km : ℝ) := by ring
          linarith only [hFeq_le, this, hrw]
        have h3 := mul_le_mul_of_nonneg_right h2 hkm_pos.le
        rw [div_mul_cancel₀ _ hkm_pos.ne'] at h3; linarith only [h3, hN_ge]
      have hqe_close : q_e ≤ q_M * (1 + 10 / (km : ℝ)) := by
        have h1 : q_e - q_M ≤ (16 / 7 : ℝ) * p_M * (4 / (km : ℝ)) :=
          le_trans hdq (le_trans (by linarith only [hdp]) (mul_le_mul_of_nonneg_left hF_N (by positivity)))
        have h2 : (16 / 7 : ℝ) * p_M * (4 / (km : ℝ)) ≤ q_M * (10 / (km : ℝ)) := by
          have ha : (64 / 7 : ℝ) * p_M ≤ 10 * q_M := by linarith only [hqM_ge_p, hpM_pos]
          have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1 / (km : ℝ) by positivity)
          linarith only [hb, show (16 / 7 : ℝ) * p_M * (4 / (km : ℝ)) = (64 / 7 : ℝ) * p_M * (1 / (km : ℝ)) by ring,
            show q_M * (10 / (km : ℝ)) = 10 * q_M * (1 / (km : ℝ)) by ring]
        linarith only [h1, h2]
      have hnk_ratio : (n : ℝ) / (km : ℝ) = ((n : ℝ) / (k : ℝ)) * (1 + 1 / (km : ℝ)) := by
        have : (k : ℝ) = (km : ℝ) + 1 := by exact_mod_cast (show k = km + 1 by omega)
        rw [this]; field_simp [hkm_pos.ne', show (km : ℝ) + 1 ≠ 0 by positivity]
      have hqM_nk : q_M * ((n : ℝ) / (k : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
        have h1 : q_M * ((n : ℝ) / (k : ℝ)) ≤ q_M * ((n : ℝ) / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le hK_pos (by exact_mod_cast hk_ge)) hqM_pos.le
        have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast hKn)
        have h2C : (2 * C) / Real.log (n : ℝ) ≤ 1 := by
          have : (2 * C) / Real.log (n : ℝ) = 2 * (C / Real.log (n : ℝ)) := by ring
          linarith only [this, hC_div_log]
        linarith only [h1, hK_ub_qs, hlogK_le, h2C, hlogn12]
      have h12_km : 12 / (km : ℝ) * (3 * Real.log (n : ℝ)) ≤ (10 * C) / Real.log (n : ℝ) := by
        have hkm_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) ≤ (km : ℝ) := by
          have hk_ge84 : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ) := le_trans hK_lo84 (by exact_mod_cast hk_ge)
          have hk_eq : (k : ℝ) = (km : ℝ) + 1 := by exact_mod_cast (show k = km + 1 by omega)
          have hn84_2 : (2 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) :=
            le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          linarith only [hk_ge84, hn84_2, hk_eq]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hkm_pos hlogn_pos]
        have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (839 / 1000 : ℝ) = (n : ℝ) ^ (84 / 100 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h839 : (72 : ℝ) ≤ (n : ℝ) ^ (839 / 1000 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [hlog2_rpow, hsp, h839, hkm_lo, hC2, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
      have hprod : (1 + 10 / (km : ℝ)) * (1 + 1 / (km : ℝ)) ≤ 1 + 12 / (km : ℝ) := by
        have h1 : 10 / (km : ℝ) ^ 2 ≤ 1 / (km : ℝ) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hkm_pos) hkm_pos]; nlinarith only [hkm_ge1000, hkm_pos]
        have hexp : (1 + 10 / (km : ℝ)) * (1 + 1 / (km : ℝ)) = 1 + 11 / (km : ℝ) + 10 / (km : ℝ) ^ 2 := by ring
        linarith only [hexp, h1, show 11 / (km : ℝ) + 1 / (km : ℝ) = 12 / (km : ℝ) by ring]
      have hmain : q_e * ((n : ℝ) / (km : ℝ)) ≤ q_M * ((n : ℝ) / (k : ℝ)) + (10 * C) / Real.log (n : ℝ) := by
        rw [hnk_ratio]
        have h1 := mul_le_mul_of_nonneg_right hqe_close (show 0 ≤ (n : ℝ) / (k : ℝ) * (1 + 1 / (km : ℝ)) by positivity)
        have h2 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ q_M * ((n : ℝ) / (k : ℝ)) by positivity)
        have h3 := mul_le_mul_of_nonneg_left hqM_nk (show 0 ≤ 12 / (km : ℝ) by positivity)
        linarith only [h1, h2, h3, h12_km,
          show q_M * (1 + 10 / (km : ℝ)) * ((n : ℝ) / (k : ℝ) * (1 + 1 / (km : ℝ)))
              = q_M * ((n : ℝ) / (k : ℝ)) * ((1 + 10 / (km : ℝ)) * (1 + 1 / (km : ℝ))) by ring,
          show q_M * ((n : ℝ) / (k : ℝ)) * (1 + 12 / (km : ℝ))
              = q_M * ((n : ℝ) / (k : ℝ)) + 12 / (km : ℝ) * (q_M * ((n : ℝ) / (k : ℝ))) by ring]
      have hqe_10C : q_e ≤ (10 * C) / Real.log (n : ℝ) := by
        have h1 : 10 / (km : ℝ) ≤ 1 := by rw [div_le_one hkm_pos]; linarith only [hkm_ge1000]
        have h2 : q_e ≤ 2 * q_M := by nlinarith only [hqe_close, h1, hqM_pos]
        have h3 : 2 * ((11 / 10 : ℝ) * C / Real.log (n : ℝ)) ≤ (10 * C) / Real.log (n : ℝ) := by
          rw [show 2 * ((11 / 10 : ℝ) * C / Real.log (n : ℝ)) = ((22 / 10 : ℝ) * C) / Real.log (n : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith only [hC_pos]) hlogn_pos.le
        linarith only [h2, hqM_hi, h3]
      linarith only [hmain, hqe_10C,
        show q_e * ((n : ℝ) / (km : ℝ) + 1) = q_e * ((n : ℝ) / (km : ℝ)) + q_e by ring,
        show (10 * C) / Real.log (n : ℝ) + (10 * C) / Real.log (n : ℝ) = (20 * C) / Real.log (n : ℝ) by ring]
    have hsum200 : 2 * ((15 * C) / Real.log (n : ℝ)) + 2 * (1 / Real.log (n : ℝ)) + (20 * C) / Real.log (n : ℝ)
        ≤ (200 * C) / Real.log (n : ℝ) := by
      rw [show 2 * ((15 * C) / Real.log (n : ℝ)) + 2 * (1 / Real.log (n : ℝ)) + (20 * C) / Real.log (n : ℝ)
          = (50 * C + 2) / Real.log (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hC2]) hlogn_pos.le
    linarith only [hdiv_n, hpen, hlog_km, hqe_ub, hsum200]
  have hK_lb_qs : 2 * Real.log (K : ℝ) - (200 * C) / Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (K : ℝ)) := by
    refine hlower_qs K le_rfl hK_le_Keq ?_
    exact lt_of_le_of_lt (Z_eq_gnm_le_Z_all_gnm n M (K - 1))
      (lt_of_lt_of_le (hK_spec.2.2.2 (K - 1) (by omega) (by omega)) hη_hi)
  have hKeq_lb_qs : 2 * Real.log (K_eq : ℝ) - (200 * C) / Real.log (n : ℝ) ≤ q_M * ((n : ℝ) / (K_eq : ℝ)) := by
    refine hlower_qs K_eq hK_le_Keq le_rfl ?_
    exact lt_of_lt_of_le (hKeq_spec.2.2.2 (K_eq - 1) (by omega) (by omega)) hη_hi
  have h2_le_200 : (2 * C) / Real.log (n : ℝ) ≤ (200 * C) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hC_pos]) hlogn_pos.le
  refine ⟨hK_lo84, hK94, hK_le_Keq, hKeqn, hs_eq_lo, hs_K_hi, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [hK_lb_qs, hK_ub_qs, h2_le_200]
  · rw [abs_le]; constructor <;> linarith only [hKeq_lb_qs, hKeq_ub_qs, h2_le_200]

/-! ### Part 2: Dense-Band Region I Closure for Arbitrary `C ≥ 2` -/

set_option maxHeartbeats 600000 in
/-- **Dense-Band Region I Closure for Arbitrary `C ≥ 2`:**
Relaxes `p_M ≤ 2 / log n` in `engine2_regionI_single` to `p_M ≤ C / log n` whenever
`max (10^12) (10^6 * C^2) ≤ log n` and `C ≤ n^{4/100}` (automatic from `log n ≥ 10^6 C^2` and
`(log n)^2 ≤ n^{1/1000}`!), yielding `R_I ≤ 1 + n^{-1/20}`. -/
theorem equitable_regionI_single_dense_C {C : ℝ} (hC2 : 2 ≤ C)
    {n M k s_max : ℕ} {t_cap L2_cap : ℝ}
    (hn : 10000 ≤ n) (_hk : 1 ≤ k) (hs_max : 1 ≤ s_max)
    (hM_lt : M < n.choose 2)
    (hEpos : 0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)))
    (hs_ub : (n : ℝ) / (k : ℝ) + t_cap ≤ (s_max : ℝ))
    (hs_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ))
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 6 * C ^ 2) ≤ Real.log (n : ℝ))
    (hp_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ C / Real.log (n : ℝ))
    (hps2 : ((M : ℝ) / (n.choose 2 : ℝ)) * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 1000)
    (hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ)) :
    gnmSecondMomentRegion (n := n) (m := M) (tameColorings n k t_cap L2_cap) (isRegionI 3)
      ≤ 1 + (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  set N := n.choose 2
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set A := tameColorings n k t_cap L2_cap
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlognC2 : (10 : ℝ) ^ 6 * C ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hC_div_log : C / Real.log (n : ℝ) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [div_le_div_iff₀ hlogn_pos (by positivity)]
    have hC1 : C ≤ C ^ 2 := by nlinarith only [hC2]
    nlinarith only [hlognC2, hC1]
  have hp_le02 : p_M ≤ 1 / 50 := le_trans hp_hi (le_trans hC_div_log (by norm_num))
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hclass_le : ∀ σ ∈ A, ∀ c : Fin k, (colorClassFinset σ c).card ≤ s_max := fun σ hσ c => by
    have hleR : ((colorClassFinset σ c).card : ℝ) ≤ (s_max : ℝ) := by
      linarith [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).2]
    exact_mod_cast hleR
  have hF_le : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := fun σ hσ => by
    rw [card_monoEdges σ]; push_cast
    have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc_le : ((colorClassFinset σ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hclass_le σ hσ c
      nlinarith only [hc_le, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at hsum; exact hsum
  have hF_le_N8 : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 8 := fun σ hσ => by
    have h1 := hF_le σ hσ
    have h2 : (s_max : ℝ) ≤ (n : ℝ) / 16 := by
      have h84 : (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) ^ (4 / 100 : ℝ) * (n : ℝ) ^ (80 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hge16 : (16 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) := by
        nlinarith only [h84, hn04, Real.one_le_rpow hn_ge1 (show (0 : ℝ) ≤ 80 / 100 by norm_num)]
      have hprod : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hs_rpow, hge16, hprod, hrpow_pos (16 / 100 : ℝ)]
    nlinarith only [h1, h2, hN_ge, hn_pos]
  have hM_le_N4 : (M : ℝ) ≤ (N : ℝ) / 4 := by linarith [(div_le_iff₀ hN_pos).mp hp_le02]
  have hF_sum_le : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card + M ≤ N := fun σ hσ τ hτ => by
    have hR : ((monoEdges σ).card : ℝ) + ((monoEdges τ).card : ℝ) + (M : ℝ) ≤ (N : ℝ) := by
      linarith [hF_le_N8 σ hσ, hF_le_N8 τ hτ, hM_le_N4]
    exact_mod_cast hR
  refine gnm_secondMomentRegion_le_of_profile_avg A (isRegionI 3) hM_lt.le
    (tameColorings_profile_inv n k t_cap L2_cap)
    (fun σ hσ τ hτ => by have := hF_sum_le σ hσ τ hτ; omega)
    (fun σ hσ => by have := hF_sum_le σ hσ σ hσ; omega) hEpos ?_
  intro σ hσ τ₀ hτ₀
  set F₁ := (monoEdges σ).card
  set F₂ := (monoEdges τ₀).card
  set lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)
  set c₀ : ℕ := min (Nat.floor lam) (min F₁ F₂)
  set C_max : ℕ := Nat.floor (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ))
  set q_cut : ℕ := n / 10
  set Q_max : ℝ := (n : ℝ) ^ (92 / 100 : ℝ)
  have hlam_le : lam ≤ (s_max : ℝ) ^ 2 := by
    dsimp only [lam]; rw [div_le_iff₀ hN_pos]
    have hmul := mul_le_mul (hF_le σ hσ) (hF_le τ₀ hτ₀) (Nat.cast_nonneg _) (by positivity)
    nlinarith only [hmul, hN_ge, sq_nonneg (s_max : ℝ)]
  have hs2_le : (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (32 / 100 : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 2
    have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 2 = (n : ℝ) ^ (32 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h1, h2]
  have hC_le : (C_max : ℝ) ≤ 20 * (n : ℝ) ^ (32 / 100 : ℝ) := by
    have hfl : (C_max : ℝ) ≤ 10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have hlog32 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (32 / 100 : ℝ) := le_trans hlog_rpow (hrpow_mono _ _ (by norm_num))
    linarith only [hfl, hs2_le, hlog32]
  have hC_ge : 10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ) - 1 ≤ (C_max : ℝ) := by
    linarith [Nat.lt_floor_add_one (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ))]
  have hQ_half : (C_max : ℝ) * (s_max : ℝ) ^ 2 ≤ Q_max / 2 := by
    have h1 := mul_le_mul hC_le hs2_le (sq_nonneg _) (by positivity)
    have h64 : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (32 / 100 : ℝ) = (n : ℝ) ^ (64 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h92 : Q_max = (n : ℝ) ^ (28 / 100 : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) := by
      dsimp only [Q_max]; rw [← Real.rpow_add hn_pos]; norm_num
    have h28 : (40 : ℝ) ≤ (n : ℝ) ^ (28 / 100 : ℝ) :=
      le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
    nlinarith only [h1, h64, h92, h28, hrpow_pos (64 / 100 : ℝ)]
  have hCq : C_max < q_cut := by
    have h32_small : 20 * (n : ℝ) ^ (32 / 100 : ℝ) + 2 ≤ (n : ℝ) / 10 := by
      have h68 : (220 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      have hmul : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (68 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [h68, hmul, Real.one_le_rpow hn_ge1 (show (0 : ℝ) ≤ 32 / 100 by norm_num)]
    have hq_ge : (n : ℝ) / 10 - 1 ≤ (q_cut : ℝ) := by
      have hR : (n : ℝ) < 10 * ((n / 10 : ℕ) : ℝ) + 10 := by exact_mod_cast (show n < 10 * (n / 10) + 10 by omega)
      dsimp only [q_cut]; linarith only [hR]
    exact_mod_cast (by linarith only [hC_le, h32_small, hq_ge] : (C_max : ℝ) < (q_cut : ℝ))
  have hqn : 2 * q_cut < n := by dsimp only [q_cut]; omega
  have hF_pos_ge : (n : ℝ) / 2 ≤ (n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2 := by
    have hq_le : (q_cut : ℝ) ≤ (n : ℝ) / 10 := by
      dsimp only [q_cut]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 10
    have hs2_n10 : 2 * (s_max : ℝ) ^ 2 ≤ (n : ℝ) / 10 := by
      have h68 : (20 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      have hmul : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (68 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hs2_le, h68, hmul, hrpow_pos (32 / 100 : ℝ)]
    linarith only [hq_le, hs2_n10]
  have havg := engine2_regionI_profile_avg_le (n := n) (m := M) (k := k) (s_max := s_max)
    (C_max := C_max) (q_cut := q_cut) (c₀ := c₀) (by omega) hs_max hM_lt σ τ₀
    (hclass_le σ hσ) (hclass_le τ₀ hτ₀) (hF_sum_le σ hσ τ₀ hτ₀)
    (le_trans (min_le_right _ _) (min_le_left _ _))
    (le_trans (min_le_right _ _) (min_le_right _ _))
    (hrpow_pos (92 / 100 : ℝ)) hQ_half hCq hqn (by linarith)
  dsimp only at havg
  refine le_trans havg ?_
  set M0 : ℕ := N - F₁ - F₂ + c₀ + 1
  set θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ))
  set f_den : ℝ := 2 * ((n : ℝ) - 2 * (C_max : ℝ) - 2 * (s_max : ℝ) ^ 2)
  set α₂ : ℝ := (2 * lam * ((n : ℝ) - 1) + Q_max) / f_den
  set α_mid : ℝ := (n : ℝ) * (s_max : ℝ) ^ 2 / (2 * ((n : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2))
  set E_cancel : ℝ :=
    lam * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ)))
      + ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
  have hM0_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ (M0 : ℝ) := by
    have hle : F₁ + F₂ ≤ N := by have := hF_sum_le σ hσ τ₀ hτ₀; omega
    have hcast : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
      dsimp only [M0]
      have : N - F₁ - F₂ = N - (F₁ + F₂) := by omega
      rw [Nat.cast_add, Nat.cast_add, this, Nat.cast_sub hle, Nat.cast_add]; ring
    linarith only [hcast, hF_le_N8 σ hσ, hF_le_N8 τ₀ hτ₀, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
  have hM0m_ge : (N : ℝ) / 2 ≤ ((M0 - M : ℕ) : ℝ) := by
    have hle : M ≤ M0 := by have := hF_sum_le σ hσ τ₀ hτ₀; dsimp only [M0]; omega
    rw [Nat.cast_sub hle]; linarith only [hM0_ge, hM_le_N4]
  have hNm_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_le_N4]
  have hexpθ_sub : Real.exp θ - 1 ≤ 2 * p_M := by
    have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by linarith only [hM0_ge, hN_pos]
    have hM0m_pos : (0 : ℝ) < ((M0 - M : ℕ) : ℝ) := by linarith only [hM0m_ge, hN_pos]
    have hexp_eq : Real.exp θ = (M0 : ℝ) / ((M0 - M : ℕ) : ℝ) := Real.exp_log (div_pos hM0_pos hM0m_pos)
    have hsub : (M0 : ℝ) / ((M0 - M : ℕ) : ℝ) - 1 = (M : ℝ) / ((M0 - M : ℕ) : ℝ) := by
      have hle : M ≤ M0 := by have := hF_sum_le σ hσ τ₀ hτ₀; dsimp only [M0]; omega
      have hc : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub hle
      field_simp [ne_of_gt hM0m_pos]; linarith only [hc]
    rw [hexp_eq, hsub]
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (N : ℝ) / 2) hM0m_ge
    linarith [show (M : ℝ) / ((N : ℝ) / 2) = 2 * p_M by dsimp only [p_M]; ring]
  have hθ_le : θ ≤ 2 * p_M := by linarith [Real.add_one_le_exp θ, hexpθ_sub]
  have hθ_nn : 0 ≤ θ := Real.log_nonneg ((one_le_div (by linarith only [hM0m_ge, hN_pos])).mpr (by exact_mod_cast Nat.sub_le M0 M))
  have hexpθ_le2 : Real.exp θ ≤ 2 := by linarith only [hexpθ_sub, hp_le02]
  have hEcancel_le : E_cancel ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hc0_le : (c₀ : ℝ) ≤ lam := le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by dsimp only [lam]; positivity))
    have ht1 : lam * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ)))
        ≤ 16 * (s_max : ℝ) ^ 3 / (n : ℝ) := by
      have hden_ge : (3 / 8 : ℝ) * (N : ℝ) ^ 2 ≤ ((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ) := by
        have := mul_le_mul hM0m_ge hNm_ge (by positivity) (by positivity); linarith
      have hM_le : (M : ℝ) ≤ (N : ℝ) / 50 := by linarith only [(div_le_iff₀ hN_pos).mp hp_le02]
      have hnum_le : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) ≤ ((N : ℝ) / 50) * ((n : ℝ) * (s_max : ℝ)) :=
        mul_le_mul hM_le (by linarith only [hF_le σ hσ, hF_le τ₀ hτ₀]) (by positivity) (by linarith only [hN_pos])
      have hdiv : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))
          ≤ 16 * (s_max : ℝ) / (n : ℝ) := by
        rw [div_le_iff₀ (mul_pos (by linarith only [hM0m_ge, hN_pos]) (by linarith only [hNm_ge, hN_pos]))]
        have h1 : 16 * (s_max : ℝ) / (n : ℝ) * ((3 / 8 : ℝ) * (N : ℝ) ^ 2)
            = 6 * (s_max : ℝ) * ((N : ℝ) / (n : ℝ)) * (N : ℝ) := by field_simp [hn_pos.ne']; ring
        have hNn : (n : ℝ) / 4 ≤ (N : ℝ) / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; linarith only [hN_ge]
        have h2 : ((N : ℝ) / 50) * ((n : ℝ) * (s_max : ℝ)) ≤ 6 * (s_max : ℝ) * ((N : ℝ) / (n : ℝ)) * (N : ℝ) := by
          have h2a : (n : ℝ) / 50 ≤ 6 * ((N : ℝ) / (n : ℝ)) := by linarith only [hNn, hn_pos]
          have h2b := mul_le_mul_of_nonneg_right h2a (mul_nonneg hN_pos.le (Nat.cast_nonneg s_max))
          linarith only [h2b,
            show ((N : ℝ) / 50) * ((n : ℝ) * (s_max : ℝ)) = ((n : ℝ) / 50) * ((N : ℝ) * (s_max : ℝ)) by ring,
            show 6 * (s_max : ℝ) * ((N : ℝ) / (n : ℝ)) * (N : ℝ) = (6 * ((N : ℝ) / (n : ℝ))) * ((N : ℝ) * (s_max : ℝ)) by ring]
        have h3 := mul_le_mul_of_nonneg_left hden_ge (show 0 ≤ 16 * (s_max : ℝ) / (n : ℝ) by positivity)
        linarith only [hnum_le, h1, h2, h3]
      have hmul := mul_le_mul hlam_le hdiv (by positivity) (sq_nonneg _)
      linarith [show (s_max : ℝ) ^ 2 * (16 * (s_max : ℝ) / (n : ℝ)) = 16 * (s_max : ℝ) ^ 3 / (n : ℝ) by ring]
    have ht2 : ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
        ≤ 16 * (s_max : ℝ) ^ 3 / (n : ℝ) := by
      have hMN_le : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith only [hNm_ge, hN_pos])).mpr (by linarith only [hNm_ge, hM_le_N4])
      have hF1c0 : (F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ) ≤ 2 * (s_max : ℝ) ^ 3 / (n : ℝ) := by
        rw [div_le_iff₀ hN_pos]
        have hmul := mul_le_mul (hF_le σ hσ) (le_trans hc0_le hlam_le) (Nat.cast_nonneg _) (by positivity)
        have h1 : 2 * (s_max : ℝ) ^ 3 / (n : ℝ) * ((n : ℝ) ^ 2 / 4) = (n : ℝ) * (s_max : ℝ) ^ 3 / 2 := by
          field_simp [hn_pos.ne']; ring
        have h2 := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ 2 * (s_max : ℝ) ^ 3 / (n : ℝ) by positivity)
        nlinarith only [hmul, h1, h2]
      have hmul := mul_le_mul hMN_le hF1c0 (div_nonneg (by positivity) hN_pos.le) zero_le_one
      have hs3_nn : 0 ≤ (s_max : ℝ) ^ 3 / (n : ℝ) := div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hn_pos.le
      linarith only [hmul, hs3_nn, show 2 * (s_max : ℝ) ^ 3 / (n : ℝ) = 2 * ((s_max : ℝ) ^ 3 / (n : ℝ)) by ring,
        show 16 * (s_max : ℝ) ^ 3 / (n : ℝ) = 16 * ((s_max : ℝ) ^ 3 / (n : ℝ)) by ring]
    have hs3_le : 32 * (s_max : ℝ) ^ 3 / (n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hs3 : (s_max : ℝ) ^ 3 ≤ (n : ℝ) ^ (48 / 100 : ℝ) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 3
        have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 3 = (n : ℝ) ^ (48 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h1, h2]
      rw [div_le_iff₀ hn_pos]
      have hmul : (n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (95 / 100 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have hsplit : (n : ℝ) ^ (95 / 100 : ℝ) = (n : ℝ) ^ (47 / 100 : ℝ) * (n : ℝ) ^ (48 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h47 : (256 : ℝ) ≤ (n : ℝ) ^ (47 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [hs3, hmul, hsplit, h47, hrpow_pos (48 / 100 : ℝ)]
    dsimp only [E_cancel]
    linarith only [ht1, ht2, hs3_le, show 16 * (s_max : ℝ) ^ 3 / (n : ℝ) + 16 * (s_max : ℝ) ^ 3 / (n : ℝ) = 32 * (s_max : ℝ) ^ 3 / (n : ℝ) by ring]
  have hfden_ge : (n : ℝ) ≤ f_den := by
    have hCqR : (C_max : ℝ) ≤ (q_cut : ℝ) := by exact_mod_cast hCq.le
    dsimp only [f_den]; linarith only [hF_pos_ge, hCqR]
  have hα₂_diff_le : (α₂ - lam) * (Real.exp θ - 1) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hdiff_eq : α₂ - lam = (2 * lam * (2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1) + Q_max) / f_den := by
      dsimp only [α₂, f_den]
      field_simp [show (n : ℝ) - 2 * (C_max : ℝ) - 2 * (s_max : ℝ) ^ 2 ≠ 0 by linarith only [hfden_ge, hn_pos]]; ring
    have hnum_le : 2 * lam * (2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1) + Q_max ≤ 2 * Q_max := by
      have hbr_nn : 0 ≤ 2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1 := by
        have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
        nlinarith only [hs1, (Nat.cast_nonneg C_max : (0 : ℝ) ≤ _)]
      have h1 : 2 * lam * (2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1)
          ≤ 2 * (n : ℝ) ^ (32 / 100 : ℝ) * (42 * (n : ℝ) ^ (32 / 100 : ℝ)) :=
        mul_le_mul (by linarith only [le_trans hlam_le hs2_le]) (by linarith only [hC_le, hs2_le]) hbr_nn (by positivity)
      have h64 : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (32 / 100 : ℝ) = (n : ℝ) ^ (64 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h92 : Q_max = (n : ℝ) ^ (28 / 100 : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) := by
        dsimp only [Q_max]; rw [← Real.rpow_add hn_pos]; norm_num
      have h28 : (84 : ℝ) ≤ (n : ℝ) ^ (28 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [h1, h64, h92, h28, hrpow_pos (64 / 100 : ℝ)]
    have hα₂_diff : α₂ - lam ≤ 2 * Q_max / (n : ℝ) := by
      rw [hdiff_eq]
      exact le_trans (div_le_div_of_nonneg_right hnum_le (by linarith only [hfden_ge, hn_pos]))
        (div_le_div_of_nonneg_left (by dsimp only [Q_max]; positivity) hn_pos hfden_ge)
    have hmul := mul_le_mul hα₂_diff hexpθ_sub (by linarith only [Real.add_one_le_exp θ, hθ_nn]) (by dsimp only [Q_max]; positivity)
    have hQn : Q_max / (n : ℝ) = (n : ℝ) ^ (-(8 / 100 : ℝ)) := by
      dsimp only [Q_max]; conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]; norm_num
    have hrew : (2 * Q_max / (n : ℝ)) * (2 * p_M) = 4 * p_M * (n : ℝ) ^ (-(8 / 100 : ℝ)) := by rw [← hQn]; ring
    have h85 : (n : ℝ) ^ (-(8 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := hrpow_mono _ _ (by norm_num)
    nlinarith only [hmul, hrew, h85, hp_le02, hrpow_pos (-(8 / 100 : ℝ)), hrpow_pos (-(1 / 20 : ℝ))]
  have hα₂_nn : 0 ≤ α₂ := by
    dsimp only [α₂, lam, Q_max]
    exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hN_pos.le)) (by linarith only [hn_ge1])) (hrpow_pos _).le)
      (by linarith only [hfden_ge, hn_pos])
  have h4α₂ : 4 * α₂ ≤ ((C_max + 1 : ℕ) : ℝ) := by
    have hnum_le : 2 * lam * ((n : ℝ) - 1) + Q_max ≤ 2 * (s_max : ℝ) ^ 2 * (n : ℝ) + (n : ℝ) := by
      have h1 : 2 * lam * ((n : ℝ) - 1) ≤ 2 * (s_max : ℝ) ^ 2 * (n : ℝ) := by nlinarith only [hlam_le, hn_ge1, sq_nonneg (s_max : ℝ)]
      have hQ_le_n : Q_max ≤ (n : ℝ) := by
        dsimp only [Q_max]; calc (n : ℝ) ^ (92 / 100 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono _ _ (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      linarith only [h1, hQ_le_n]
    have hα₂_le : α₂ ≤ 2 * (s_max : ℝ) ^ 2 + 1 := by
      dsimp only [α₂]
      refine le_trans (div_le_div_of_nonneg_right hnum_le (by linarith only [hfden_ge, hn_pos]))
        (le_trans (div_le_div_of_nonneg_left (by positivity) hn_pos hfden_ge) (le_of_eq (by field_simp [hn_pos.ne'])))
    push_cast; linarith only [hα₂_le, hC_ge, hlogn12]
  have hgeom24 : 4 * (3 / 4 : ℝ) ^ (C_max + 1) ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hC1_ge : 10 * Real.log (n : ℝ) ≤ ((C_max + 1 : ℕ) : ℝ) := by push_cast; nlinarith only [hC_ge, sq_nonneg (s_max : ℝ)]
    have hlog34 : Real.log (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) := by
      have h := log_one_sub_le (x := 1 / 4) (by norm_num); linarith [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
    have hpow_le : (3 / 4 : ℝ) ^ (C_max + 1) ≤ (n : ℝ) ^ (-(25 / 10 : ℝ)) := by
      rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 3 / 4) (C_max + 1)), Real.log_pow, Real.rpow_def_of_pos hn_pos]
      exact Real.exp_le_exp.mpr (by nlinarith only [hC1_ge, hlog34, hlogn12])
    have h25 : (n : ℝ) ^ (-(25 / 10 : ℝ)) = (n : ℝ) ^ (-(49 / 20 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hinv : (n : ℝ) ^ (-(49 / 20 : ℝ)) ≤ 1 / 96 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num))))
    nlinarith only [hpow_le, h25, hinv, hrpow_pos (-(1 / 20 : ℝ))]
  have hden_ge : 1 - (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))
      ≤ ∑ r ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ r / (r.factorial : ℝ) :=
    le_trans (by linarith only [hgeom24, hrpow_pos (-(1 / 20 : ℝ))]) (poisson_prefix_ge C_max hα₂_nn h4α₂)
  have hn05_small : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 100 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num))))
  have hterm1 :
      Real.exp (E_cancel + (α₂ - lam) * (Real.exp θ - 1))
          / (∑ r ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ r / (r.factorial : ℝ))
        ≤ 1 + (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hexp_le : Real.exp (E_cancel + (α₂ - lam) * (Real.exp θ - 1)) ≤ 1 + (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hsum_exp : E_cancel + (α₂ - lam) * (Real.exp θ - 1) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        linarith only [hEcancel_le, hα₂_diff_le]
      refine le_trans (Real.exp_le_exp.mpr hsum_exp) ?_
      have hq := exp_quad_upper_on_interval (u := (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))) (by linarith only [hn05_small])
      nlinarith only [hq, hn05_small, hrpow_pos (-(1 / 20 : ℝ))]
    rw [div_le_iff₀ (by linarith only [hden_ge, hn05_small])]
    have h1 := mul_le_mul_of_nonneg_left hden_ge (show 0 ≤ 1 + (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) by positivity)
    nlinarith only [hexp_le, h1, hn05_small, hrpow_pos (-(1 / 20 : ℝ))]
  have hpref_le2 : Real.exp (E_cancel - lam * (Real.exp θ - 1)) ≤ 2 := by
    have hlam_nn : 0 ≤ lam * (Real.exp θ - 1) :=
      mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hN_pos.le) (by linarith only [Real.add_one_le_exp θ, hθ_nn])
    have hstep1 : Real.exp (E_cancel - lam * (Real.exp θ - 1)) ≤ Real.exp ((1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith only [hEcancel_le, hlam_nn])
    have hq := exp_quad_upper_on_interval (u := (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))) (by linarith only [hn05_small])
    nlinarith only [hstep1, hq, hn05_small, hrpow_pos (-(1 / 20 : ℝ))]
  have htailA : 2 * Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4))
      ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hθC : θ * (C_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
      have hC_ub : (C_max : ℝ) ≤ 10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ) := Nat.floor_le (by positivity)
      have h1 : θ * (C_max : ℝ) ≤ (2 * p_M) * (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ)) :=
        mul_le_mul hθ_le hC_ub (Nat.cast_nonneg _) (by dsimp only [p_M]; positivity)
      -- Here is the ONLY `C`-dependent line in Region I: `20 * p_M * log n ≤ 20 * C ≤ n^{0.16} / 2`!
      have h2 : 20 * (p_M * Real.log (n : ℝ)) ≤ 20 * C := by
        have := (le_div_iff₀ hlogn_pos).mp hp_hi; linarith only [this]
      have h3 : 20 * C ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 2 := by
        have hC_log : 40 * C ≤ Real.log (n : ℝ) := by nlinarith only [hlognC2, hC2]
        have hlog16 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := le_trans hlog_rpow (hrpow_mono _ _ (by norm_num))
        linarith only [hC_log, hlog16]
      linarith [show (2 * p_M) * (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ))
          = 20 * (p_M * (s_max : ℝ) ^ 2) + 20 * (p_M * Real.log (n : ℝ)) by ring, h1, h2, h3, hps2]
    have hQ2_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (20 / 100 : ℝ) ≤ Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4) := by
      rw [le_div_iff₀ (by positivity)]
      have hQ2 : Q_max ^ 2 = (n : ℝ) ^ (184 / 100 : ℝ) := by
        dsimp only [Q_max]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hs4 : (s_max : ℝ) ^ 4 ≤ (n : ℝ) ^ (64 / 100 : ℝ) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 4
        have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 4 = (n : ℝ) ^ (64 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h1, h2]
      have hprod : (n : ℝ) ^ (20 / 100 : ℝ) * (n : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) = (n : ℝ) ^ (184 / 100 : ℝ) := by
        conv_lhs => lhs; rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hs4 (show 0 ≤ (n : ℝ) ^ (20 / 100 : ℝ) * (n : ℝ) by positivity)
      linarith only [hQ2, hprod, hmul]
    have hgap : 2 * Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (20 / 100 : ℝ) - (n : ℝ) ^ (16 / 100 : ℝ) := by
      have hsplit : (n : ℝ) ^ (20 / 100 : ℝ) = (n : ℝ) ^ (4 / 100 : ℝ) * (n : ℝ) ^ (16 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hlog16 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := le_trans hlog_rpow (hrpow_mono _ _ (by norm_num))
      nlinarith only [hsplit, hn04, hlog16, hrpow_pos (16 / 100 : ℝ)]
    have hexp_le : Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4)) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; exact Real.exp_le_exp.mpr (by linarith only [hθC, hQ2_ge, hgap])
    have h2n2 : 2 * (n : ℝ) ^ (-(2 : ℝ)) ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hsp : (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ) ^ (-(39 / 20 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(39 / 20 : ℝ)) ≤ 1 / 48 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num))))
      nlinarith only [hsp, hinv, hrpow_pos (-(1 / 20 : ℝ))]
    linarith only [hexp_le, h2n2]
  have htailB : ∑ r ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp θ) ^ r / (r.factorial : ℝ)
      ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hαmid_le : α_mid ≤ (s_max : ℝ) ^ 2 := by
      dsimp only [α_mid]; rw [div_le_iff₀ (by linarith only [hF_pos_ge, hn_pos])]; nlinarith only [hF_pos_ge, sq_nonneg (s_max : ℝ)]
    have hαmid_nn : 0 ≤ α_mid := div_nonneg (by positivity) (by linarith only [hF_pos_ge, hn_pos])
    have h4mid : 4 * (α_mid * Real.exp θ) ≤ ((C_max + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith only [hαmid_le, hexpθ_le2, hαmid_nn, hC_ge, hlogn12]
    exact le_trans (poisson_tail_le_geom C_max q_cut (mul_nonneg hαmid_nn (Real.exp_pos _).le) h4mid) hgeom24
  have htailC : Real.exp (θ * ((n : ℝ) / 2)) * ((F₁.choose q_cut : ℕ) : ℝ)
        * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut
      ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hq_pos : 1 ≤ q_cut := by dsimp only [q_cut]; omega
    have hch_le : ((F₁.choose q_cut : ℕ) : ℝ) ≤ (Real.exp 1 * (F₁ : ℝ) / (q_cut : ℝ)) ^ q_cut := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (q_cut : ℝ)) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]
        have hq1 : (1 : ℝ) ≤ (q_cut : ℝ) := by exact_mod_cast hq_pos
        nlinarith only [Real.pi_gt_three, hq1]
      exact le_trans (choose_le_stirling F₁ hq_pos) (div_le_self (by positivity) hsq1)
    have hq_ge : (n : ℝ) / 11 ≤ (q_cut : ℝ) := by
      have hR : (n : ℝ) < 10 * ((n / 10 : ℕ) : ℝ) + 10 := by exact_mod_cast (show n < 10 * (n / 10) + 10 by omega)
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [q_cut]; linarith only [hR, hnR]
    have hn2q_ge : (n : ℝ) / 2 ≤ ((n - 2 * q_cut : ℕ) : ℝ) := by
      have hq_le : (q_cut : ℝ) ≤ (n : ℝ) / 10 := by
        dsimp only [q_cut]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 10
      rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hq_le]
    have hbase_le : (Real.exp 1 * (F₁ : ℝ) / (q_cut : ℝ)) * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ≤ 1 / Real.exp 1 := by
      have h1 : Real.exp 1 * (F₁ : ℝ) / (q_cut : ℝ) ≤ 17 * (s_max : ℝ) := by
        rw [div_le_iff₀ (by linarith only [hq_ge, hn_pos])]
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        nlinarith only [he3, hF_le σ hσ, hq_ge, hn_pos, (Nat.cast_nonneg s_max : (0 : ℝ) ≤ _)]
      have h2 : (s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ) ≤ 2 * (s_max : ℝ) / (n : ℝ) := by
        have := div_le_div_of_nonneg_left (Nat.cast_nonneg s_max) (by positivity : 0 < (n : ℝ) / 2) hn2q_ge
        linarith [show (s_max : ℝ) / ((n : ℝ) / 2) = 2 * (s_max : ℝ) / (n : ℝ) by ring]
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : 34 * (s_max : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 3 := by
        rw [div_le_iff₀ hn_pos]
        have h68 : (102 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
          le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
        have hmul : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (68 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith only [hs2_le, h68, hmul, hrpow_pos (32 / 100 : ℝ)]
      have h13 : (1 / 3 : ℝ) ≤ 1 / Real.exp 1 := one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      linarith [show 17 * (s_max : ℝ) * (2 * (s_max : ℝ) / (n : ℝ)) = 34 * (s_max : ℝ) ^ 2 / (n : ℝ) by ring, h3, h4, h13]
    have hprod_le : ((F₁.choose q_cut : ℕ) : ℝ) * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut ≤ Real.exp (-(q_cut : ℝ)) := by
      calc _ ≤ (Real.exp 1 * (F₁ : ℝ) / (q_cut : ℝ)) ^ q_cut * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut :=
              mul_le_mul_of_nonneg_right hch_le (by positivity)
        _ = ((Real.exp 1 * (F₁ : ℝ) / (q_cut : ℝ)) * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ))) ^ q_cut := (mul_pow _ _ _).symm
        _ ≤ (1 / Real.exp 1) ^ q_cut := pow_le_pow_left₀ (by positivity) hbase_le q_cut
        _ = Real.exp (-(q_cut : ℝ)) := by rw [one_div, ← Real.exp_neg, ← Real.exp_natCast_mul]; congr 1; ring
    have hexp_comb : Real.exp (θ * ((n : ℝ) / 2)) * Real.exp (-(q_cut : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
      have hθn : θ * ((n : ℝ) / 2) ≤ (n : ℝ) / 50 := by nlinarith only [hθ_le, hp_le02, hn_pos]
      have h2logn : 2 * Real.log (n : ℝ) ≤ (n : ℝ) / 50 := by
        have h96 : (100 : ℝ) ≤ (n : ℝ) ^ (96 / 100 : ℝ) :=
          le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
        have hmul : (n : ℝ) ^ (4 / 100 : ℝ) * (n : ℝ) ^ (96 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith only [hlog_rpow, h96, hmul, hrpow_pos (4 / 100 : ℝ)]
      linarith only [hθn, h2logn, hq_ge]
    have hn2_le : (n : ℝ) ^ (-(2 : ℝ)) ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hsp : (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ) ^ (-(39 / 20 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(39 / 20 : ℝ)) ≤ 1 / 24 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num))))
      nlinarith only [hsp, hinv, hrpow_pos (-(1 / 20 : ℝ))]
    calc _ = Real.exp (θ * ((n : ℝ) / 2)) * (((F₁.choose q_cut : ℕ) : ℝ) * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut) := by ring
      _ ≤ Real.exp (θ * ((n : ℝ) / 2)) * Real.exp (-(q_cut : ℝ)) := mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ ≤ (n : ℝ) ^ (-(2 : ℝ)) := hexp_comb
      _ ≤ (1 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := hn2_le
  have htails_nn : 0 ≤ 2 * Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4))
      + (∑ r ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp θ) ^ r / (r.factorial : ℝ))
      + Real.exp (θ * ((n : ℝ) / 2)) * ((F₁.choose q_cut : ℕ) : ℝ) * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut := by
    have h2 : 0 ≤ ∑ r ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp θ) ^ r / (r.factorial : ℝ) :=
      Finset.sum_nonneg fun r _ => div_nonneg (pow_nonneg (mul_nonneg (div_nonneg (by positivity) (by linarith only [hF_pos_ge, hn_pos])) (Real.exp_pos _).le) r) (Nat.cast_nonneg _)
    linarith [h2, show (0 : ℝ) ≤ 2 * Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (n : ℝ) * (s_max : ℝ) ^ 4)) by positivity,
      show (0 : ℝ) ≤ Real.exp (θ * ((n : ℝ) / 2)) * ((F₁.choose q_cut : ℕ) : ℝ) * ((s_max : ℝ) / ((n - 2 * q_cut : ℕ) : ℝ)) ^ q_cut by positivity]
  have htail_tot := mul_le_mul hpref_le2 (by linarith only [htailA, htailB, htailC] : _ ≤ (3 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))) htails_nn zero_le_two
  exact le_trans (add_le_add hterm1 htail_tot) (by linarith only [hrpow_pos (-(1 / 20 : ℝ))])

/-! ### Part 3: Equitable Region III Closure for Arbitrary `C ≥ 2` (Zero `htcap_sq_lo`, Zero `q log k ≤ 2`!) -/

set_option maxHeartbeats 600000 in
/-- **Dense-Band Residual Light-Table Bound for Arbitrary `C ≥ 2`:**
Relaxes `θ ≤ 4 / log n` in `engine2_residual_light_table_single` to `θ ≤ 2 * C / log n`
(when `max (10^12) (10^6 * C^2) ≤ log n`). -/
theorem equitable_residual_light_table_single_C {C : ℝ} (hC2 : 2 ≤ C)
    {n n' k s_max : ℕ} {θ : ℝ}
    (hn : 10000 ≤ n) (hn'_lo : n / 2 ≤ n') (hn'_hi : n' ≤ n) (hs_max : 1 ≤ s_max)
    (σ' τ' : Fin n' → Fin k)
    (hσ' : ∀ i : Fin k, (colorClassFinset σ' i).card ≤ s_max)
    (hτ' : ∀ j : Fin k, (colorClassFinset τ' j).card ≤ s_max)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ ≤ 2 * C / Real.log (n : ℝ))
    (hs_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ))
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 6 * C ^ 2) ≤ Real.log (n : ℝ))
    (hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hθs2 : θ * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 1000) :
    let lam' : ℝ := ((monoEdges σ').card : ℝ) * ((monoEdges τ').card : ℝ) / (n'.choose 2 : ℝ)
    (∑ π : Equiv.Perm (Fin n'),
        if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π w)) i j ≤ 2
        then Real.exp (θ * (overlapBadEdges σ' (fun w => τ' (π w)) : ℝ)) else 0)
      / (n'.factorial : ℝ)
      ≤ 2 * Real.exp (lam' * (Real.exp θ - 1)) := by
  intro lam'
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlognC2 : (10 : ℝ) ^ 6 * C ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn'_ge : (n : ℝ) / 3 ≤ (n' : ℝ) := by
    have hR : (n : ℝ) ≤ 2 * (n' : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * n' + 1 by omega)
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hR, hnR]
  have hn'_le : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_hi
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by linarith only [hn'_ge, hn_pos]
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  set C_max : ℕ := Nat.floor (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ))
  set q_cut : ℕ := n' / 10
  set Q_max : ℝ := (n : ℝ) ^ (92 / 100 : ℝ)
  have hF_le : ∀ ρ : Fin n' → Fin k, (∀ c, (colorClassFinset ρ c).card ≤ s_max) →
      ((monoEdges ρ).card : ℝ) ≤ (n' : ℝ) * (s_max : ℝ) / 2 := fun ρ hρ => by
    rw [card_monoEdges ρ]; push_cast
    have hsum : ∑ c : Fin k, ((colorClassFinset ρ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc : ((colorClassFinset ρ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ c
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) = (n' : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at hsum; exact hsum
  have hN'_ge : (n' : ℝ) ^ 2 / 4 ≤ (n'.choose 2 : ℝ) := by
    rw [choose_two_cast]
    have hn'R : (1000 : ℝ) ≤ (n' : ℝ) := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hn'_ge, hnR]
    nlinarith only [hn'R]
  have hN'_pos : (0 : ℝ) < (n'.choose 2 : ℝ) := by linarith only [hN'_ge, show (0 : ℝ) < (n' : ℝ) ^ 2 / 4 by positivity]
  have hlam'_le : lam' ≤ (s_max : ℝ) ^ 2 := by
    dsimp only [lam']; rw [div_le_iff₀ hN'_pos]
    have hmul := mul_le_mul (hF_le σ' hσ') (hF_le τ' hτ') (Nat.cast_nonneg _) (by positivity)
    nlinarith only [hmul, hN'_ge, sq_nonneg (s_max : ℝ)]
  have hs2_le : (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (32 / 100 : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 2
    have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 2 = (n : ℝ) ^ (32 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h1, h2]
  have hC_le : (C_max : ℝ) ≤ 20 * (n : ℝ) ^ (32 / 100 : ℝ) := by
    have hfl : (C_max : ℝ) ≤ 10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have hlog32 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (32 / 100 : ℝ) := le_trans hlog_rpow (hrpow_mono _ _ (by norm_num))
    linarith only [hfl, hs2_le, hlog32]
  have hC_ge : 10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ) - 1 ≤ (C_max : ℝ) := by
    linarith [Nat.lt_floor_add_one (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ))]
  have hQ_half : (C_max : ℝ) * (s_max : ℝ) ^ 2 ≤ Q_max / 2 := by
    have h1 := mul_le_mul hC_le hs2_le (sq_nonneg _) (by positivity)
    have h64 : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (32 / 100 : ℝ) = (n : ℝ) ^ (64 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h92 : Q_max = (n : ℝ) ^ (28 / 100 : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) := by
      dsimp only [Q_max]; rw [← Real.rpow_add hn_pos]; norm_num
    have h28 : (40 : ℝ) ≤ (n : ℝ) ^ (28 / 100 : ℝ) :=
      le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
    nlinarith only [h1, h64, h92, h28, hrpow_pos (64 / 100 : ℝ)]
  have hCq : C_max < q_cut := by
    have h32_sm : 20 * (n : ℝ) ^ (32 / 100 : ℝ) + 2 ≤ (n : ℝ) / 30 := by
      have h68 : (700 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      have hmul : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (68 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [h68, hmul, Real.one_le_rpow hn_ge1 (show (0 : ℝ) ≤ 32 / 100 by norm_num)]
    have hq_ge : (n' : ℝ) / 10 - 1 ≤ (q_cut : ℝ) := by
      have hR : (n' : ℝ) < 10 * ((n' / 10 : ℕ) : ℝ) + 10 := by exact_mod_cast (show n' < 10 * (n' / 10) + 10 by omega)
      dsimp only [q_cut]; linarith only [hR]
    exact_mod_cast (by linarith only [hC_le, h32_sm, hq_ge, hn'_ge] : (C_max : ℝ) < (q_cut : ℝ))
  have hqn : 2 * q_cut < n' := by dsimp only [q_cut]; omega
  have hF_pos_ge : (n' : ℝ) / 2 ≤ (n' : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2 := by
    have hq_le : (q_cut : ℝ) ≤ (n' : ℝ) / 10 := by
      dsimp only [q_cut]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n' 10
    have hs2_n10 : 2 * (s_max : ℝ) ^ 2 ≤ (n' : ℝ) / 10 := by
      have h68 : (60 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      have hmul : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (68 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hs2_le, h68, hmul, hrpow_pos (32 / 100 : ℝ), hn'_ge]
    linarith only [hq_le, hs2_n10]
  have hperm := engine2_perm_exp_tilt_bound (n := n') (k := k) (s_max := s_max) (C_max := C_max)
    (q_cut := q_cut) (by omega) hs_max σ' τ' hσ' hτ' hθ0 (hrpow_pos (92 / 100 : ℝ)) hQ_half hCq hqn
    (by linarith only [hF_pos_ge, hn'_pos])
  dsimp only at hperm
  refine le_trans hperm ?_
  set f_den : ℝ := 2 * ((n' : ℝ) - 2 * (C_max : ℝ) - 2 * (s_max : ℝ) ^ 2)
  set α₂ : ℝ := (2 * lam' * ((n' : ℝ) - 1) + Q_max) / f_den
  set α_mid : ℝ := (n' : ℝ) * (s_max : ℝ) ^ 2 / (2 * ((n' : ℝ) - 2 * (q_cut : ℝ) - 2 * (s_max : ℝ) ^ 2))
  have hθ_sm : θ ≤ 2 / (10 : ℝ) ^ 6 := by
    have h1 : 2 * C / Real.log (n : ℝ) ≤ 2 / (10 : ℝ) ^ 6 := by
      rw [div_le_div_iff₀ hlogn_pos (by positivity)]
      have hC1 : C ≤ C ^ 2 := by nlinarith only [hC2]
      nlinarith only [hlognC2, hC1]
    exact le_trans hθ_hi h1
  have hexpθ_sub : Real.exp θ - 1 ≤ 2 * θ := by
    have hq := exp_quad_upper_on_interval (u := θ) (by linarith only [hθ_sm])
    nlinarith only [hq, hθ0, hθ_sm]
  have hexpθ_le2 : Real.exp θ ≤ 2 := by linarith only [hexpθ_sub, hθ_sm]
  have hfden_ge : (n' : ℝ) ≤ f_den := by
    have hCqR : (C_max : ℝ) ≤ (q_cut : ℝ) := by exact_mod_cast hCq.le
    dsimp only [f_den]; linarith only [hF_pos_ge, hCqR]
  have hα₂_diff : α₂ - lam' ≤ 6 * Q_max / (n : ℝ) := by
    have hdiff_eq : α₂ - lam' = (2 * lam' * (2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1) + Q_max) / f_den := by
      dsimp only [α₂, f_den]
      field_simp [show (n' : ℝ) - 2 * (C_max : ℝ) - 2 * (s_max : ℝ) ^ 2 ≠ 0 by linarith only [hfden_ge, hn'_pos]]; ring
    have hnum_le : 2 * lam' * (2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1) + Q_max ≤ 2 * Q_max := by
      have hbr_nn : 0 ≤ 2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1 := by
        have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
        nlinarith only [hs1, (Nat.cast_nonneg C_max : (0 : ℝ) ≤ _)]
      have h1 := mul_le_mul (by linarith only [le_trans hlam'_le hs2_le] : 2 * lam' ≤ 2 * (n : ℝ) ^ (32 / 100 : ℝ))
        (by linarith only [hC_le, hs2_le] : 2 * (C_max : ℝ) + 2 * (s_max : ℝ) ^ 2 - 1 ≤ 42 * (n : ℝ) ^ (32 / 100 : ℝ)) hbr_nn (by positivity)
      have h64 : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (32 / 100 : ℝ) = (n : ℝ) ^ (64 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h92 : Q_max = (n : ℝ) ^ (28 / 100 : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) := by
        dsimp only [Q_max]; rw [← Real.rpow_add hn_pos]; norm_num
      have h28 : (84 : ℝ) ≤ (n : ℝ) ^ (28 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [h1, h64, h92, h28, hrpow_pos (64 / 100 : ℝ)]
    rw [hdiff_eq]
    have h1 := div_le_div_of_nonneg_right (c := f_den) hnum_le (by linarith only [hfden_ge, hn'_pos])
    have h2 := div_le_div_of_nonneg_left (show 0 ≤ 2 * Q_max by dsimp only [Q_max]; positivity) (by positivity : 0 < (n : ℝ) / 3) (le_trans hn'_ge hfden_ge)
    exact le_trans h1 (le_trans h2 (le_of_eq (by ring)))
  have hα₂_nn : 0 ≤ α₂ := by
    dsimp only [α₂, lam', Q_max]
    have hn'1 : 0 ≤ (n' : ℝ) - 1 := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hn'_ge, hnR]
    exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hN'_pos.le)) hn'1) (hrpow_pos _).le)
      (by linarith only [hfden_ge, hn'_pos])
  have h4α₂ : 4 * α₂ ≤ ((C_max + 1 : ℕ) : ℝ) := by
    have hnum_le : 2 * lam' * ((n' : ℝ) - 1) + Q_max ≤ 2 * (s_max : ℝ) ^ 2 * (n' : ℝ) + 3 * (n' : ℝ) := by
      have h1 : 2 * lam' * ((n' : ℝ) - 1) ≤ 2 * (s_max : ℝ) ^ 2 * (n' : ℝ) := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hlam'_le, hn'_ge, hnR, sq_nonneg (s_max : ℝ)]
      have hQ_le_3n' : Q_max ≤ 3 * (n' : ℝ) := by
        have hQn : Q_max ≤ (n : ℝ) := by
          dsimp only [Q_max]; calc (n : ℝ) ^ (92 / 100 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono _ _ (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        linarith only [hQn, hn'_ge]
      linarith only [h1, hQ_le_3n']
    have hα₂_le : α₂ ≤ 2 * (s_max : ℝ) ^ 2 + 3 := by
      dsimp only [α₂]
      refine le_trans (div_le_div_of_nonneg_right hnum_le (by linarith only [hfden_ge, hn'_pos]))
        (le_trans (div_le_div_of_nonneg_left (by positivity) hn'_pos hfden_ge) (le_of_eq (by field_simp [hn'_pos.ne'])))
    push_cast; linarith only [hα₂_le, hC_ge, hlogn12]
  have hgeom100 : 4 * (3 / 4 : ℝ) ^ (C_max + 1) ≤ 1 / 100 := by
    have hC1_ge : 10 * Real.log (n : ℝ) ≤ ((C_max + 1 : ℕ) : ℝ) := by push_cast; nlinarith only [hC_ge, sq_nonneg (s_max : ℝ)]
    have hlog34 : Real.log (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) := by
      have h := log_one_sub_le (x := 1 / 4) (by norm_num); linarith [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
    have hpow_le : (3 / 4 : ℝ) ^ (C_max + 1) ≤ (n : ℝ) ^ (-(25 / 10 : ℝ)) := by
      rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 3 / 4) (C_max + 1)), Real.log_pow, Real.rpow_def_of_pos hn_pos]
      exact Real.exp_le_exp.mpr (by nlinarith only [hC1_ge, hlog34, hlogn12])
    have hinv : (n : ℝ) ^ (-(25 / 10 : ℝ)) ≤ 1 / 400 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num))))
    linarith only [hpow_le, hinv]
  have hden_ge : (99 / 100 : ℝ) ≤ ∑ r ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ r / (r.factorial : ℝ) :=
    le_trans (by linarith only [hgeom100]) (poisson_prefix_ge C_max hα₂_nn h4α₂)
  have hterm1 : Real.exp (α₂ * (Real.exp θ - 1))
        / (∑ r ∈ Finset.range (C_max + 1), Real.exp (-α₂) * α₂ ^ r / (r.factorial : ℝ))
      ≤ (3 / 2 : ℝ) * Real.exp (lam' * (Real.exp θ - 1)) := by
    have hdiff_sm : (α₂ - lam') * (Real.exp θ - 1) ≤ 1 / 10 := by
      have hexp_nn : 0 ≤ Real.exp θ - 1 := by linarith only [Real.add_one_le_exp θ, hθ0]
      have h1 := mul_le_mul hα₂_diff hexpθ_sub hexp_nn (by dsimp only [Q_max]; positivity)
      have hQn : Q_max / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; dsimp only [Q_max]
        calc (n : ℝ) ^ (92 / 100 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono _ _ (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      nlinarith only [h1, hQn, hθ_sm, hθ0, show 6 * Q_max / (n : ℝ) * (2 * θ) = 12 * (Q_max / (n : ℝ)) * θ by ring]
    have hexp_split : Real.exp (α₂ * (Real.exp θ - 1)) = Real.exp ((α₂ - lam') * (Real.exp θ - 1)) * Real.exp (lam' * (Real.exp θ - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [div_le_iff₀ (by linarith only [hden_ge])]
    have hq := exp_quad_upper_on_interval (u := 1 / 10) (by norm_num)
    have h1 := Real.exp_le_exp.mpr hdiff_sm
    linarith only [h1, hq, hden_ge]
  have hlam'_exp_ge1 : (1 : ℝ) ≤ Real.exp (lam' * (Real.exp θ - 1)) :=
    Real.one_le_exp (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hN'_pos.le) (by linarith only [Real.add_one_le_exp θ, hθ0]))
  have htailA : 2 * Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (n' : ℝ) * (s_max : ℝ) ^ 4)) ≤ 1 / 10 := by
    have hθC : θ * (C_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
      have hC_ub : (C_max : ℝ) ≤ 10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ) := Nat.floor_le (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hC_ub hθ0
      have h2 : 10 * (θ * Real.log (n : ℝ)) ≤ 20 * C := by
        have := (le_div_iff₀ hlogn_pos).mp hθ_hi; linarith only [this]
      have h3 : 20 * C ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 2 := by
        have hC_log : 40 * C ≤ Real.log (n : ℝ) := by nlinarith only [hlognC2, hC2]
        have hlog16 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := le_trans hlog_rpow (hrpow_mono _ _ (by norm_num))
        linarith only [hC_log, hlog16]
      linarith [show θ * (10 * (s_max : ℝ) ^ 2 + 10 * Real.log (n : ℝ)) = 10 * (θ * (s_max : ℝ) ^ 2) + 10 * (θ * Real.log (n : ℝ)) by ring,
        h1, h2, h3, hθs2]
    have hQ2_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (20 / 100 : ℝ) ≤ Q_max ^ 2 / (2 * (n' : ℝ) * (s_max : ℝ) ^ 4) := by
      rw [le_div_iff₀ (by positivity)]
      have hQ2 : Q_max ^ 2 = (n : ℝ) ^ (184 / 100 : ℝ) := by
        dsimp only [Q_max]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hs4 : (s_max : ℝ) ^ 4 ≤ (n : ℝ) ^ (64 / 100 : ℝ) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 4
        have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 4 = (n : ℝ) ^ (64 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h1, h2]
      have hprod : (n : ℝ) ^ (20 / 100 : ℝ) * (n : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) = (n : ℝ) ^ (184 / 100 : ℝ) := by
        conv_lhs => lhs; rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      have hmul1 : (n' : ℝ) * (s_max : ℝ) ^ 4 ≤ (n : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) := mul_le_mul hn'_le hs4 (by positivity) hn_pos.le
      have hmul2 := mul_le_mul_of_nonneg_left hmul1 (hrpow_pos (20 / 100 : ℝ)).le
      linarith only [hQ2, hprod, hmul2,
        show (1 / 2 : ℝ) * (n : ℝ) ^ (20 / 100 : ℝ) * (2 * (n' : ℝ) * (s_max : ℝ) ^ 4)
            = (n : ℝ) ^ (20 / 100 : ℝ) * ((n' : ℝ) * (s_max : ℝ) ^ 4) by ring,
        show (n : ℝ) ^ (20 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ))
            = (n : ℝ) ^ (20 / 100 : ℝ) * (n : ℝ) * (n : ℝ) ^ (64 / 100 : ℝ) by ring]
    have hgap : 2 * Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (20 / 100 : ℝ) - (n : ℝ) ^ (16 / 100 : ℝ) := by
      have hsplit : (n : ℝ) ^ (20 / 100 : ℝ) = (n : ℝ) ^ (4 / 100 : ℝ) * (n : ℝ) ^ (16 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hlog16 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := le_trans hlog_rpow (hrpow_mono _ _ (by norm_num))
      nlinarith only [hsplit, hn04, hlog16, hrpow_pos (16 / 100 : ℝ)]
    have hexp_le : Real.exp (θ * (C_max : ℝ) - Q_max ^ 2 / (2 * (n' : ℝ) * (s_max : ℝ) ^ 4)) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; exact Real.exp_le_exp.mpr (by linarith only [hθC, hQ2_ge, hgap])
    have hinv : (n : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 20 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num))))
    linarith only [hexp_le, hinv]
  have htailB : ∑ r ∈ Finset.Ico (C_max + 1) q_cut, (α_mid * Real.exp θ) ^ r / (r.factorial : ℝ) ≤ 1 / 10 := by
    have hαmid_le : α_mid ≤ (s_max : ℝ) ^ 2 := by
      dsimp only [α_mid]; rw [div_le_iff₀ (by linarith only [hF_pos_ge, hn'_pos])]; nlinarith only [hF_pos_ge, sq_nonneg (s_max : ℝ)]
    have hαmid_nn : 0 ≤ α_mid := div_nonneg (by positivity) (by linarith only [hF_pos_ge, hn'_pos])
    have h4mid : 4 * (α_mid * Real.exp θ) ≤ ((C_max + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith only [hαmid_le, hexpθ_le2, hαmid_nn, hC_ge, hlogn12]
    exact le_trans (poisson_tail_le_geom C_max q_cut (mul_nonneg hαmid_nn (Real.exp_pos _).le) h4mid) (by linarith only [hgeom100])
  have htailC : Real.exp (θ * ((n' : ℝ) / 2)) * (((monoEdges σ').card.choose q_cut : ℕ) : ℝ)
        * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut ≤ 1 / 10 := by
    have hq_pos : 1 ≤ q_cut := by
      have hn'10 : 10 ≤ n' := by omega
      dsimp only [q_cut]; omega
    have hch_le : (((monoEdges σ').card.choose q_cut : ℕ) : ℝ) ≤ (Real.exp 1 * ((monoEdges σ').card : ℝ) / (q_cut : ℝ)) ^ q_cut := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (q_cut : ℝ)) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]
        have hq1 : (1 : ℝ) ≤ (q_cut : ℝ) := by exact_mod_cast hq_pos
        nlinarith only [Real.pi_gt_three, hq1]
      exact le_trans (choose_le_stirling _ hq_pos) (div_le_self (by positivity) hsq1)
    have hq_ge : (n' : ℝ) / 11 ≤ (q_cut : ℝ) := by
      have hR : (n' : ℝ) < 10 * ((n' / 10 : ℕ) : ℝ) + 10 := by exact_mod_cast (show n' < 10 * (n' / 10) + 10 by omega)
      have hn'R : (1000 : ℝ) ≤ (n' : ℝ) := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hn'_ge, hnR]
      dsimp only [q_cut]; linarith only [hR, hn'R]
    have hn2q_ge : (n' : ℝ) / 2 ≤ ((n' - 2 * q_cut : ℕ) : ℝ) := by
      have hq_le : (q_cut : ℝ) ≤ (n' : ℝ) / 10 := by
        dsimp only [q_cut]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n' 10
      rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hq_le]
    have hbase_le : (Real.exp 1 * ((monoEdges σ').card : ℝ) / (q_cut : ℝ)) * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ)) ≤ 1 / Real.exp 1 := by
      have h1 : Real.exp 1 * ((monoEdges σ').card : ℝ) / (q_cut : ℝ) ≤ 17 * (s_max : ℝ) := by
        rw [div_le_iff₀ (by linarith only [hq_ge, hn'_pos])]
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        nlinarith only [he3, hF_le σ' hσ', hq_ge, hn'_pos, (Nat.cast_nonneg s_max : (0 : ℝ) ≤ _)]
      have h2 : (s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ) ≤ 2 * (s_max : ℝ) / (n' : ℝ) := by
        have := div_le_div_of_nonneg_left (Nat.cast_nonneg s_max) (by positivity : 0 < (n' : ℝ) / 2) hn2q_ge
        linarith [show (s_max : ℝ) / ((n' : ℝ) / 2) = 2 * (s_max : ℝ) / (n' : ℝ) by ring]
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : 34 * (s_max : ℝ) ^ 2 / (n' : ℝ) ≤ 1 / 3 := by
        rw [div_le_iff₀ hn'_pos]
        have h68 : (306 : ℝ) ≤ (n : ℝ) ^ (68 / 100 : ℝ) :=
          le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
        have hmul : (n : ℝ) ^ (32 / 100 : ℝ) * (n : ℝ) ^ (68 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith only [hs2_le, h68, hmul, hrpow_pos (32 / 100 : ℝ), hn'_ge]
      have h13 : (1 / 3 : ℝ) ≤ 1 / Real.exp 1 := one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      linarith [show 17 * (s_max : ℝ) * (2 * (s_max : ℝ) / (n' : ℝ)) = 34 * (s_max : ℝ) ^ 2 / (n' : ℝ) by ring, h3, h4, h13]
    have hprod_le : (((monoEdges σ').card.choose q_cut : ℕ) : ℝ) * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut ≤ Real.exp (-(q_cut : ℝ)) := by
      calc _ ≤ (Real.exp 1 * ((monoEdges σ').card : ℝ) / (q_cut : ℝ)) ^ q_cut * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut :=
              mul_le_mul_of_nonneg_right hch_le (by positivity)
        _ = ((Real.exp 1 * ((monoEdges σ').card : ℝ) / (q_cut : ℝ)) * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ))) ^ q_cut := (mul_pow _ _ _).symm
        _ ≤ (1 / Real.exp 1) ^ q_cut := pow_le_pow_left₀ (by positivity) hbase_le q_cut
        _ = Real.exp (-(q_cut : ℝ)) := by rw [one_div, ← Real.exp_neg, ← Real.exp_natCast_mul]; congr 1; ring
    have hexp_comb : Real.exp (θ * ((n' : ℝ) / 2)) * Real.exp (-(q_cut : ℝ)) ≤ 1 / 10 := by
      rw [← Real.exp_add]
      have hθn' : θ * ((n' : ℝ) / 2) ≤ (n' : ℝ) / 50 := by nlinarith only [hθ_sm, hn'_pos]
      have hn'R : (1000 : ℝ) ≤ (n' : ℝ) := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hn'_ge, hnR]
      have hneg10 : θ * ((n' : ℝ) / 2) + -(q_cut : ℝ) ≤ -10 := by linarith only [hθn', hq_ge, hn'R]
      refine le_trans (Real.exp_le_exp.mpr hneg10) ?_
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 10) (by norm_num), one_mul]
      linarith [Real.add_one_le_exp (10 : ℝ)]
    calc _ = Real.exp (θ * ((n' : ℝ) / 2)) * ((((monoEdges σ').card.choose q_cut : ℕ) : ℝ) * ((s_max : ℝ) / ((n' - 2 * q_cut : ℕ) : ℝ)) ^ q_cut) := by ring
      _ ≤ Real.exp (θ * ((n' : ℝ) / 2)) * Real.exp (-(q_cut : ℝ)) := mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ ≤ 1 / 10 := hexp_comb
  dsimp only [α₂, α_mid, f_den, lam', Q_max, C_max, q_cut] at hterm1 htailA htailB htailC hlam'_exp_ge1 ⊢
  linarith only [hterm1, htailA, htailB, htailC, hlam'_exp_ge1]

set_option maxHeartbeats 600000 in
/-- **Dense-Band Residual Light-Table Bound for `2 * h ≤ n` and Arbitrary `C ≥ 2`.** -/
theorem equitable_residual_half_bound_C {C : ℝ} (hC2 : 2 ≤ C)
    {n M k s_max h : ℕ} {t_cap : ℝ}
    (hn : 10000 ≤ n) (_hk : 1 ≤ k) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2) (hs_max : 1 ≤ s_max)
    (hh_half : 2 * h ≤ n) (htcap_nn : 0 ≤ t_cap) (htcap_le : t_cap ≤ (s_max : ℝ))
    (hs_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ))
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 6 * C ^ 2) ≤ Real.log (n : ℝ))
    (hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ C / Real.log (n : ℝ))
    (hpM_s2 : ((M : ℝ) / (n.choose 2 : ℝ)) * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 4000)
    (σ τ₀ : Fin n → Fin k)
    (hσ_tame : ∀ i : Fin k, |((colorClassFinset σ i).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hτ_tame : ∀ j : Fin k, |((colorClassFinset τ₀ j).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max)
    (H : Fin k → Fin k → ℕ) (hh_eq : h = ∑ i : Fin k, ∑ j : Fin k, H i j)
    (hH_row : ∀ i : Fin k, ∑ j : Fin k, H i j ≤ (colorClassFinset σ i).card)
    (hH_col : ∀ j : Fin k, ∑ i : Fin k, H i j ≤ (colorClassFinset τ₀ j).card)
    (σ' τ' : Fin (n - h) → Fin k)
    (hσ' : ∀ i : Fin k, (colorClassFinset σ' i).card = (colorClassFinset σ i).card - ∑ j : Fin k, H i j)
    (hτ' : ∀ j : Fin k, (colorClassFinset τ' j).card = (colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j) :
    let N := n.choose 2
    let F₁ := (monoEdges σ).card
    let F₂ := (monoEdges τ₀).card
    let p_M : ℝ := (M : ℝ) / (N : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    (∑ π' : Equiv.Perm (Fin (n - h)),
        if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0) / ((n - h).factorial : ℝ)
      ≤ 3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)) := by
  intro N F₁ F₂ p_M q_M
  let n' : ℕ := n - h
  set c₀ : ℕ := skeletonBadEdges H
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlognC2 : (10 : ℝ) ^ 6 * C ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn'_ge : (n : ℝ) / 2 ≤ (n' : ℝ) := by
    have hnat : n ≤ 2 * n' := by dsimp only [n']; omega
    have hR : (n : ℝ) ≤ 2 * (n' : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by linarith only [hn'_ge, hn_pos]
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_nn : 0 ≤ p_M := by dsimp only [p_M]; positivity
  have hpM_sm : p_M ≤ 1 / (10 : ℝ) ^ 6 := by
    refine le_trans hpM_hi ?_
    rw [div_le_div_iff₀ hlogn_pos (by positivity)]
    have hC1 : C ≤ C ^ 2 := by nlinarith only [hC2]
    nlinarith only [hlognC2, hC1]
  have hF_bound : ∀ ρ : Fin n → Fin k, (∀ c, (colorClassFinset ρ c).card ≤ s_max) →
      ((monoEdges ρ).card : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := fun ρ hρ => by
    rw [card_monoEdges ρ]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset ρ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc : ((colorClassFinset ρ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ c
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
  have hF1_le : (F₁ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound σ hσ_max
  have hF2_le : (F₂ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound τ₀ hτ_max
  have hsmax_n : (s_max : ℝ) ≤ (n : ℝ) / 100 := by
    have h84 : (100 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) :=
      le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
    have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hs_rpow, h84, hmul, hrpow_pos (16 / 100 : ℝ)]
  have hF1_N8 : (F₁ : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [hF1_le, hsmax_n, hN_ge, hn_pos]
  have hF2_N8 : (F₂ : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [hF2_le, hsmax_n, hN_ge, hn_pos]
  have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hsumF_le : F₁ + F₂ + M ≤ N := by
    exact_mod_cast (show ((F₁ + F₂ + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF1_N8, hF2_N8, hM_N8, hN_pos])
  have hc₀_le_F1 : c₀ ≤ F₁ := by
    dsimp only [c₀, skeletonBadEdges, F₁]; rw [card_monoEdges σ]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : ∀ (S : Finset (Fin k)) (g : Fin k → ℕ), ∑ j ∈ S, (g j).choose 2 ≤ (∑ j ∈ S, g j).choose 2 := by
      intro S g; induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        have hadd : ∀ a b : ℕ, a.choose 2 + b.choose 2 ≤ (a + b).choose 2 := fun a b => by
          have ha : 2 * a.choose 2 = a * (a - 1) := by rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd
          have hb : 2 * b.choose 2 = b * (b - 1) := by rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self b).two_dvd
          have hab : 2 * (a + b).choose 2 = (a + b) * (a + b - 1) := by rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (a + b)).two_dvd
          rcases a with _ | a <;> rcases b with _ | b
          · simp
          · simp
          · simp
          · have : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
            rw [this] at hab; rw [Nat.add_sub_cancel] at ha; rw [Nat.add_sub_cancel] at hb; nlinarith
        exact le_trans (Nat.add_le_add_left ih _) (hadd _ _)
    exact le_trans (h1 Finset.univ (H i)) (Nat.choose_le_choose 2 (hH_row i))
  have hc₀_le_F2 : c₀ ≤ F₂ := by
    dsimp only [c₀, skeletonBadEdges, F₂]; rw [card_monoEdges τ₀, Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : ∀ (S : Finset (Fin k)) (g : Fin k → ℕ), ∑ i ∈ S, (g i).choose 2 ≤ (∑ i ∈ S, g i).choose 2 := by
      intro S g; induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        have hadd : ∀ a b : ℕ, a.choose 2 + b.choose 2 ≤ (a + b).choose 2 := fun a b => by
          have ha : 2 * a.choose 2 = a * (a - 1) := by rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd
          have hb : 2 * b.choose 2 = b * (b - 1) := by rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self b).two_dvd
          have hab : 2 * (a + b).choose 2 = (a + b) * (a + b - 1) := by rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (a + b)).two_dvd
          rcases a with _ | a <;> rcases b with _ | b
          · simp
          · simp
          · simp
          · have : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
            rw [this] at hab; rw [Nat.add_sub_cancel] at ha; rw [Nat.add_sub_cancel] at hb; nlinarith
        exact le_trans (Nat.add_le_add_left ih _) (hadd _ _)
    exact le_trans (h1 Finset.univ (fun i => H i j)) (Nat.choose_le_choose 2 (hH_col j))
  set M0 : ℕ := N - F₁ - F₂ + c₀ + 1
  set θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ))
  have hM0_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ (M0 : ℝ) := by
    have hcast : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
      dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    linarith only [hcast, hF1_N8, hF2_N8, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by linarith only [hM0_ge, hN_pos]
  have hM0m_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((M0 - M : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; linarith only [hM0_ge, hM_N8]
  have hM0m_pos : (0 : ℝ) < ((M0 - M : ℕ) : ℝ) := by linarith only [hM0m_ge, hN_pos]
  have hNm_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N8]
  have hNm_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := by linarith only [hNm_ge, hN_pos]
  have hθ_nn : 0 ≤ θ := Real.log_nonneg ((one_le_div hM0m_pos).mpr (by exact_mod_cast Nat.sub_le M0 M))
  have hθ_le_2p : θ ≤ 2 * p_M := by
    dsimp only [θ]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hM0_pos hM0m_pos)
    have hrew : (M0 : ℝ) / ((M0 - M : ℕ) : ℝ) - 1 = (M : ℝ) / ((M0 - M : ℕ) : ℝ) := by
      have hc : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
      rw [hc]; field_simp [show (M0 : ℝ) - (M : ℝ) ≠ 0 by linarith only [hM0m_ge, hN_pos, hc]]; ring
    have h2 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (1 / 2 : ℝ) * (N : ℝ)) hM0m_ge
    linarith [h1, hrew, h2, show (M : ℝ) / ((1 / 2 : ℝ) * (N : ℝ)) = 2 * p_M by dsimp only [p_M]; ring]
  have hθ_hi : θ ≤ 2 * C / Real.log (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hpM_hi zero_le_two
    linarith [hθ_le_2p, this, show 2 * (C / Real.log (n : ℝ)) = 2 * C / Real.log (n : ℝ) by ring]
  have hθs2 : θ * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 1000 := by
    have h1 := mul_le_mul_of_nonneg_right hθ_le_2p (sq_nonneg (s_max : ℝ))
    linarith only [h1, hpM_s2, show 2 * p_M * (s_max : ℝ) ^ 2 = 2 * (p_M * (s_max : ℝ) ^ 2) by ring, hrpow_pos (16 / 100 : ℝ)]
  have hR_pos : 0 < hypergeomOverlapRatio N M F₁ F₂ c₀ := by
    unfold hypergeomOverlapRatio
    have h1 : (0 : ℝ) < (((N - F₁ - F₂ + c₀).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : (0 : ℝ) < ((N.choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h3 : (0 : ℝ) < (((N - F₁).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h4 : (0 : ℝ) < (((N - F₂).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  have htan : (∑ π' : Equiv.Perm (Fin n'),
        if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 then
          hypergeomOverlapRatio N M F₁ F₂ (c₀ + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0) / (n'.factorial : ℝ)
      ≤ hypergeomOverlapRatio N M F₁ F₂ c₀
        * ((∑ π' : Equiv.Perm (Fin n'),
            if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 then
              Real.exp (θ * (overlapBadEdges σ' (fun w => τ' (π' w)) : ℝ))
            else 0) / (n'.factorial : ℝ)) := by
    rw [mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun π' _ => ?_
    split_ifs with hL2
    · have henv := (hypergeom_overlap_global_tangent_envelope (N := N) (m := M) (F₁ := F₁) (F₂ := F₂)
        (by omega) (by omega) c₀ (c₀ + overlapBadEdges σ' (fun v => τ' (π' v)))).2
      refine le_trans henv (le_of_eq ?_)
      dsimp only [θ, M0]; congr 2; push_cast; ring
    · simp
  have hres := equitable_residual_light_table_single_C hC2 hn (by omega) (Nat.sub_le n h) hs_max
    σ' τ' (fun i => by rw [hσ' i]; exact le_trans (Nat.sub_le _ _) (hσ_max i))
    (fun j => by rw [hτ' j]; exact le_trans (Nat.sub_le _ _) (hτ_max j))
    hθ_nn hθ_hi hs_rpow hlogn hn04 hlog_rpow hθs2
  dsimp only at hres
  have hcomb1 := le_trans htan (mul_le_mul_of_nonneg_left hres hR_pos.le)
  have hcancel := hypergeom_poisson_mgf_cancellation_bound (N := N) (m := M) (F₁ := F₁) (F₂ := F₂) (c₀ := c₀)
    hsumF_le hc₀_le_F1 hc₀_le_F2 hM_lt
  dsimp only at hcancel
  set lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)
  set lam' : ℝ := ((monoEdges σ').card : ℝ) * ((monoEdges τ').card : ℝ) / (n'.choose 2 : ℝ)
  have hs2_le : (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (32 / 100 : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 2
    have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 2 = (n : ℝ) ^ (32 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h1, h2]
  have hlam_le : lam ≤ (s_max : ℝ) ^ 2 := by
    dsimp only [lam]; rw [div_le_iff₀ hN_pos]
    have hmul := mul_le_mul hF1_le hF2_le (Nat.cast_nonneg _) (by positivity)
    nlinarith only [hmul, hN_ge, sq_nonneg (s_max : ℝ)]
  have hc₀_le_sh : (c₀ : ℝ) ≤ (s_max : ℝ) * (h : ℝ) / 2 := by
    dsimp only [c₀, skeletonBadEdges]; push_cast
    have h1 : ∑ i : Fin k, ∑ j : Fin k, ((H i j).choose 2 : ℝ)
        ≤ ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [choose_two_cast]
      have hHij : (H i j : ℝ) ≤ (s_max : ℝ) := by
        exact_mod_cast le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_trans (hH_row i) (hσ_max i))
      nlinarith only [hHij, (Nat.cast_nonneg (H i j) : (0 : ℝ) ≤ _)]
    have hsum_h : ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) = (h : ℝ) := by rw [hh_eq]; push_cast; rfl
    calc _ ≤ ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) * (s_max : ℝ) / 2 := h1
      _ = (∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ)) * (s_max : ℝ) / 2 := by simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      _ = (s_max : ℝ) * (h : ℝ) / 2 := by rw [hsum_h]; ring
  -- Bound the 3 error pieces using `C * (s_max^2 / n) ≤ 1 / 1000` (from `C ≤ log n ≤ n^{0.04}` and `s_max^2 / n ≤ n^{-0.68}`)!
  have hC_s2n : C * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / 10000 := by
    have h1 : (s_max : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (-(68 / 100 : ℝ)) := by
      rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one hn_pos.ne', show -(68 / 100 : ℝ) + 1 = 32 / 100 by norm_num]; exact hs2_le
    have hC_rpow : C ≤ (n : ℝ) ^ (4 / 100 : ℝ) := by
      have : C ≤ Real.log (n : ℝ) := by nlinarith only [hlognC2, hC2]
      exact le_trans this hlog_rpow
    have hprod := mul_le_mul hC_rpow h1 (by positivity) (by positivity)
    rw [← Real.rpow_add hn_pos] at hprod
    have hinv : (n : ℝ) ^ (4 / 100 + -(68 / 100) : ℝ) ≤ 1 / 10000 := by
      have hrew : (4 / 100 + -(68 / 100) : ℝ) = -(64 / 100 : ℝ) := by norm_num
      rw [hrew, Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num))))
    linarith only [hprod, hinv]
  have hEcancel_le :
      lam * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ)))
        + ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
      ≤ 1 / 20 + (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) := by
    have h1 : lam * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))) ≤ 1 / 20 := by
      have hnum : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) ≤ p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) := by
        rw [show (M : ℝ) = p_M * (N : ℝ) by dsimp only [p_M]; field_simp [hN_pos.ne']]
        exact mul_le_mul_of_nonneg_left (by linarith only [hF1_le, hF2_le]) (mul_nonneg hpM_nn hN_pos.le)
      have hden : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ) := by nlinarith only [hM0m_ge, hNm_ge, hN_pos]
      have hfrac : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ)) ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
        refine le_trans (div_le_div₀ (by positivity) hnum (by positivity) hden) ?_
        have hrw : p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 4 : ℝ) * (N : ℝ) ^ 2) = 4 * p_M * (n : ℝ) * (s_max : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne']
        rw [hrw, div_le_iff₀ hN_pos]
        have hm := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) by positivity)
        have hrw2 : 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((n : ℝ) ^ 2 / 4) = 4 * p_M * (n : ℝ) * (s_max : ℝ) := by field_simp [hn_pos.ne']; ring
        linarith only [hm, hrw2]
      have hprod := mul_le_mul hlam_le hfrac (by positivity) (sq_nonneg _)
      have hs3 : (s_max : ℝ) ^ 3 ≤ (n : ℝ) ^ (48 / 100 : ℝ) := by
        have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 3
        have hb : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 3 = (n : ℝ) ^ (48 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [ha, hb]
      have h52 : 16 * ((s_max : ℝ) ^ 3 / (n : ℝ)) ≤ 1 / 20 := by
        have h1' : (s_max : ℝ) ^ 3 / (n : ℝ) ≤ (n : ℝ) ^ (-(52 / 100 : ℝ)) := by
          rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one hn_pos.ne', show -(52 / 100 : ℝ) + 1 = 48 / 100 by norm_num]; exact hs3
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div] at h1'
        have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 320) (le_trans (by norm_num) (le_trans hn04 (hrpow_mono (4 / 100 : ℝ) (52 / 100 : ℝ) (by norm_num))))
        linarith only [h1', hinv]
      have hp1 : p_M ≤ 1 := by linarith only [hpM_sm]
      nlinarith only [hprod, h52, hp1, hpM_nn, show (s_max : ℝ) ^ 2 * (16 * p_M * (s_max : ℝ) / (n : ℝ)) = p_M * (16 * ((s_max : ℝ) ^ 3 / (n : ℝ))) by ring]
    have h2 : ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ)) ≤ (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) := by
      have hMNm : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 2 * p_M := by
        have := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (1 / 2 : ℝ) * (N : ℝ)) hNm_ge
        linarith [this, show (M : ℝ) / ((1 / 2 : ℝ) * (N : ℝ)) = 2 * p_M by dsimp only [p_M]; ring]
      have hF1c : (F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ) ≤ ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) := by
        rw [div_le_iff₀ hN_pos]
        have hm1 := mul_le_mul hF1_le hc₀_le_sh (Nat.cast_nonneg _) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) by positivity)
        have hrw : ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) * ((n : ℝ) ^ 2 / 4) = (n : ℝ) * (s_max : ℝ) / 2 * ((s_max : ℝ) * (h : ℝ) / 2) := by
          field_simp [hn_pos.ne']; ring
        linarith only [hm1, hm2, hrw]
      have hprod := mul_le_mul hMNm hF1c (by positivity) (by positivity)
      have hcoef : 2 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / (3 * Real.log (n : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpM_hi zero_le_two) (show 0 ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity)
        have hrw : 2 * (C / Real.log (n : ℝ)) * ((s_max : ℝ) ^ 2 / (n : ℝ)) = (2 * (C * ((s_max : ℝ) ^ 2 / (n : ℝ)))) / Real.log (n : ℝ) := by ring
        have hb : (2 * (C * ((s_max : ℝ) ^ 2 / (n : ℝ)))) / Real.log (n : ℝ) ≤ (1 / 3 : ℝ) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hC_s2n]) hlogn_pos.le
        linarith only [ha, hrw, hb, show (1 / 3 : ℝ) / Real.log (n : ℝ) = 1 / (3 * Real.log (n : ℝ)) by ring]
      have hm := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg h)
      linarith only [hprod, hm, show 2 * p_M * (((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ)) = 2 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) by ring]
    linarith only [h1, h2]
  have hθq_le : (θ - q_M) * (c₀ : ℝ) ≤ (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) := by
    have hθ_sub_q : θ - q_M ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
      have hdiff_eq : θ - q_M = Real.log (((M0 : ℝ) * ((N - M : ℕ) : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ))) := by
        have h1mp : 1 - p_M = ((N - M : ℕ) : ℝ) / (N : ℝ) := by
          dsimp only [p_M]; rw [Nat.cast_sub hM_lt.le]; field_simp [hN_pos.ne']; rfl
        dsimp only [θ, q_M]
        rw [h1mp, Real.log_div hNm_pos.ne' hN_pos.ne', Real.log_div hM0_pos.ne' hM0m_pos.ne',
          Real.log_div (mul_pos hM0_pos hNm_pos).ne' (mul_pos hM0m_pos hN_pos).ne',
          Real.log_mul hM0_pos.ne' hNm_pos.ne', Real.log_mul hM0m_pos.ne' hN_pos.ne']; ring
      rw [hdiff_eq]
      have hlog1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hM0_pos hNm_pos) (mul_pos hM0m_pos hN_pos))
      have hsub : ((M0 : ℝ) * ((N - M : ℕ) : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ)) - 1
          = (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ)) := by
        have hNm_c : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := Nat.cast_sub hM_lt.le
        have hM0m_c : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
        rw [hNm_c, hM0m_c]; field_simp [show (M0 : ℝ) - (M : ℝ) ≠ 0 by linarith only [hM0m_ge, hN_pos, hM0m_c], hN_pos.ne']; ring
      have hNM0 : (N : ℝ) - (M0 : ℝ) ≤ (F₁ : ℝ) + (F₂ : ℝ) := by
        have hcast : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
          dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        linarith only [hcast, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
      have hnum : (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) ≤ p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) := by
        rw [show (M : ℝ) = p_M * (N : ℝ) by dsimp only [p_M]; field_simp [hN_pos.ne']]
        exact mul_le_mul_of_nonneg_left (by linarith only [hNM0, hF1_le, hF2_le]) (mul_nonneg hpM_nn hN_pos.le)
      have hden : (1 / 2 : ℝ) * (N : ℝ) ^ 2 ≤ ((M0 - M : ℕ) : ℝ) * (N : ℝ) := by nlinarith only [hM0m_ge, hN_pos]
      have h1 := le_trans (div_le_div_of_nonneg_right hnum (mul_pos hM0m_pos hN_pos).le) (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      have h3 : p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 2 : ℝ) * (N : ℝ) ^ 2) = 2 * p_M * (n : ℝ) * (s_max : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne']
      have h4 : 2 * p_M * (n : ℝ) * (s_max : ℝ) / (N : ℝ) ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
        rw [div_le_iff₀ hN_pos]
        have hm := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) by positivity)
        have hrw : 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((n : ℝ) ^ 2 / 4) = 4 * p_M * (n : ℝ) * (s_max : ℝ) := by field_simp [hn_pos.ne']; ring
        nlinarith only [hm, hrw, show 0 ≤ p_M * (n : ℝ) * (s_max : ℝ) by positivity]
      linarith only [hlog1, hsub, h1, h3, h4]
    have hmul := mul_le_mul hθ_sub_q hc₀_le_sh (Nat.cast_nonneg _) (by positivity)
    have hcoef : 8 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / (3 * Real.log (n : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpM_hi (by norm_num : (0 : ℝ) ≤ 8)) (show 0 ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity)
      have hrw : 8 * (C / Real.log (n : ℝ)) * ((s_max : ℝ) ^ 2 / (n : ℝ)) = (8 * (C * ((s_max : ℝ) ^ 2 / (n : ℝ)))) / Real.log (n : ℝ) := by ring
      have hb : (8 * (C * ((s_max : ℝ) ^ 2 / (n : ℝ)))) / Real.log (n : ℝ) ≤ (1 / 3 : ℝ) / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hC_s2n]) hlogn_pos.le
      linarith only [ha, hrw, hb, show (1 / 3 : ℝ) / Real.log (n : ℝ) = 1 / (3 * Real.log (n : ℝ)) by ring]
    have hm2 := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg h)
    linarith only [hmul, hm2, show 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((s_max : ℝ) * (h : ℝ) / 2) = 8 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) by ring]
  have hlam_diff_le : (lam' - lam) * (Real.exp θ - 1) ≤ 1 / 20 + (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) := by
    have hF_drop : ∀ (ρ : Fin n → Fin k) (ρ' : Fin n' → Fin k) (d : Fin k → ℕ),
        (∀ c, |((colorClassFinset ρ c).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap) →
        (∀ c, d c ≤ (colorClassFinset ρ c).card) → (∑ c : Fin k, d c = h) →
        (∀ c, (colorClassFinset ρ' c).card = (colorClassFinset ρ c).card - d c) →
        ((monoEdges ρ').card : ℝ) / (n' : ℝ) ≤ ((monoEdges ρ).card : ℝ) / (n : ℝ) + 2 * (h : ℝ) * (t_cap + 1) / (n : ℝ) := by
      intro ρ ρ' d hρ_tame hd_le hd_sum hρ'_eq
      set s := (n : ℝ) / (k : ℝ)
      have hdiff_F : ((monoEdges ρ').card : ℝ) ≤ ((monoEdges ρ).card : ℝ) - ((s - t_cap - 1) / 2) * (h : ℝ) := by
        rw [card_monoEdges ρ', card_monoEdges ρ]; push_cast
        have hsum_step : ∑ c : Fin k, (((colorClassFinset ρ c).card.choose 2 : ℝ) - ((colorClassFinset ρ' c).card.choose 2 : ℝ))
            ≥ ∑ c : Fin k, ((s - t_cap - 1) / 2) * (d c : ℝ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [hρ'_eq c, choose_two_cast, choose_two_cast, Nat.cast_sub (hd_le c)]
          set a_c : ℝ := ((colorClassFinset ρ c).card : ℝ)
          set d_c : ℝ := (d c : ℝ)
          have hda : d_c ≤ a_c := by dsimp only [d_c, a_c]; exact_mod_cast hd_le c
          have ha_lo : s - t_cap ≤ a_c := by linarith only [(abs_le.mp (hρ_tame c)).1]
          have hid : a_c * (a_c - 1) / 2 - (a_c - d_c) * (a_c - d_c - 1) / 2 = d_c * (2 * a_c - d_c - 1) / 2 := by ring
          rw [hid]; nlinarith only [hda, (Nat.cast_nonneg (d c) : (0 : ℝ) ≤ _), ha_lo]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_step
        have hd_sumR : ∑ c : Fin k, (d c : ℝ) = (h : ℝ) := by exact_mod_cast hd_sum
        rw [hd_sumR] at hsum_step; linarith only [hsum_step]
      have hF_ub : ((monoEdges ρ).card : ℝ) ≤ (n : ℝ) * (s + t_cap) / 2 := by
        rw [card_monoEdges ρ]; push_cast
        have h1 : ∑ c : Fin k, ((colorClassFinset ρ c).card.choose 2 : ℝ) ≤ ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) * (s + t_cap) / 2 := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [choose_two_cast]; have hc : ((colorClassFinset ρ c).card : ℝ) ≤ s + t_cap := by linarith only [(abs_le.mp (hρ_tame c)).2]
          nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ c).card : (0 : ℝ) ≤ _)]
        have htot : ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ
        rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
      have hnum : (n : ℝ) * ((monoEdges ρ').card : ℝ) - (n' : ℝ) * ((monoEdges ρ).card : ℝ) ≤ (n : ℝ) * (h : ℝ) * (t_cap + 1) := by
        rw [show (n' : ℝ) = (n : ℝ) - (h : ℝ) from Nat.cast_sub (by omega)]
        nlinarith only [mul_le_mul_of_nonneg_left hdiff_F hn_pos.le, mul_le_mul_of_nonneg_left hF_ub (Nat.cast_nonneg h), hn_pos, (Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
      rw [← sub_le_iff_le_add', show ((monoEdges ρ').card : ℝ) / (n' : ℝ) - ((monoEdges ρ).card : ℝ) / (n : ℝ)
          = ((n : ℝ) * ((monoEdges ρ').card : ℝ) - (n' : ℝ) * ((monoEdges ρ).card : ℝ)) / ((n : ℝ) * (n' : ℝ)) by field_simp [hn_pos.ne', hn'_pos.ne']]
      refine le_trans (div_le_div_of_nonneg_right hnum (mul_pos hn_pos hn'_pos).le) ?_
      have h2 := div_le_div_of_nonneg_left (show 0 ≤ (n : ℝ) * (h : ℝ) * (t_cap + 1) by positivity)
        (show 0 < (n : ℝ) * ((n : ℝ) / 2) by positivity) (mul_le_mul_of_nonneg_left hn'_ge hn_pos.le)
      linarith [h2, show (n : ℝ) * (h : ℝ) * (t_cap + 1) / ((n : ℝ) * ((n : ℝ) / 2)) = 2 * (h : ℝ) * (t_cap + 1) / (n : ℝ) by field_simp [hn_pos.ne']]
    have hd1 := hF_drop σ σ' (fun i => ∑ j : Fin k, H i j) hσ_tame hH_row hh_eq.symm hσ'
    have hd2 := hF_drop τ₀ τ' (fun j => ∑ i : Fin k, H i j) hτ_tame hH_col (by rw [Finset.sum_comm]; exact hh_eq.symm) hτ'
    set δ : ℝ := 2 * (h : ℝ) * (t_cap + 1) / (n : ℝ)
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
    have hδ_le : δ ≤ 2 * (s_max : ℝ) := by
      dsimp only [δ]; rw [div_le_iff₀ hn_pos]
      have hh_n : (h : ℝ) ≤ (n : ℝ) / 2 := by
        have hR : 2 * (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh_half
        linarith only [hR]
      have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
      nlinarith only [hh_n, htcap_le, hs1, hn_pos]
    have hFn1 : (F₁ : ℝ) / (n : ℝ) ≤ (s_max : ℝ) / 2 := by rw [div_le_iff₀ hn_pos]; linarith only [hF1_le]
    have hFn2 : (F₂ : ℝ) / (n : ℝ) ≤ (s_max : ℝ) / 2 := by rw [div_le_iff₀ hn_pos]; linarith only [hF2_le]
    have hprod_n : (((monoEdges σ').card : ℝ) / (n' : ℝ)) * (((monoEdges τ').card : ℝ) / (n' : ℝ))
        ≤ ((F₁ : ℝ) / (n : ℝ)) * ((F₂ : ℝ) / (n : ℝ)) + 3 * (s_max : ℝ) * δ := by
      have hmul := mul_le_mul hd1 hd2 (div_nonneg (Nat.cast_nonneg _) hn'_pos.le) (by positivity)
      nlinarith only [hmul, hFn1, hFn2, hδ_nn, hδ_le]
    have hlam'_bound : lam' ≤ lam + 8 * (s_max : ℝ) * δ + 4 * (s_max : ℝ) ^ 2 / (n : ℝ) := by
      have hn'm1_pos : (0 : ℝ) < (n' : ℝ) - 1 := by linarith only [hn'_ge, hnR]
      have hlam'_eq : lam' = (2 * (n' : ℝ) / ((n' : ℝ) - 1)) * ((((monoEdges σ').card : ℝ) / (n' : ℝ)) * (((monoEdges τ').card : ℝ) / (n' : ℝ))) := by
        dsimp only [lam']; rw [choose_two_cast]; field_simp [hn'_pos.ne', hn'm1_pos.ne']
      have hlam_ge : 2 * (((F₁ : ℝ) / (n : ℝ)) * ((F₂ : ℝ) / (n : ℝ))) ≤ lam := by
        dsimp only [lam]; rw [choose_two_cast, le_div_iff₀ (by nlinarith only [hnR])]
        have hrew : 2 * ((F₁ : ℝ) / (n : ℝ) * ((F₂ : ℝ) / (n : ℝ))) * ((n : ℝ) * ((n : ℝ) - 1) / 2)
            = (F₁ : ℝ) * (F₂ : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) := by field_simp [hn_pos.ne']
        rw [hrew]; have hle1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
        nlinarith only [hle1, mul_nonneg (Nat.cast_nonneg F₁ : (0 : ℝ) ≤ _) (Nat.cast_nonneg F₂ : (0 : ℝ) ≤ _)]
      have hfac_n' : 2 * (n' : ℝ) / ((n' : ℝ) - 1) ≤ 2 + 6 / (n : ℝ) := by
        rw [div_le_iff₀ hn'm1_pos]
        have h1 : (n : ℝ) / 3 ≤ (n' : ℝ) - 1 := by linarith only [hn'_ge, hnR]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 / (n : ℝ) by positivity)
        have h3 : 6 / (n : ℝ) * ((n : ℝ) / 3) = 2 := by field_simp [hn_pos.ne']; ring
        linarith only [h2, h3]
      have hfac_le3 : 2 * (n' : ℝ) / ((n' : ℝ) - 1) ≤ 25 / 10 := by
        have : 6 / (n : ℝ) ≤ 5 / 10 := by rw [div_le_iff₀ hn_pos]; linarith only [hnR]
        linarith only [hfac_n', this]
      have hprod_le_s2 : ((F₁ : ℝ) / (n : ℝ)) * ((F₂ : ℝ) / (n : ℝ)) ≤ (s_max : ℝ) ^ 2 / 4 := by
        linarith [mul_le_mul hFn1 hFn2 (div_nonneg (Nat.cast_nonneg _) hn_pos.le) (by positivity)]
      rw [hlam'_eq]
      have h1 := mul_le_mul_of_nonneg_left hprod_n (show 0 ≤ 2 * (n' : ℝ) / ((n' : ℝ) - 1) by positivity); rw [mul_add] at h1
      have h2 := mul_le_mul_of_nonneg_right hfac_n' (mul_nonneg (div_nonneg (Nat.cast_nonneg F₁) hn_pos.le) (div_nonneg (Nat.cast_nonneg F₂) hn_pos.le)); rw [add_mul] at h2
      have h3 := mul_le_mul_of_nonneg_right hfac_le3 (show 0 ≤ 3 * (s_max : ℝ) * δ by positivity)
      have h4 := mul_le_mul_of_nonneg_left hprod_le_s2 (show 0 ≤ 6 / (n : ℝ) by positivity)
      linarith only [h1, h2, h3, h4, hlam_ge, show (6 / (n : ℝ)) * ((s_max : ℝ) ^ 2 / 4) = (3 / 2) * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring,
        show 4 * (s_max : ℝ) ^ 2 / (n : ℝ) = 4 * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring,
        show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity, show (0 : ℝ) ≤ (s_max : ℝ) * δ by positivity]
    have hθ_sm : θ ≤ 2 / (10 : ℝ) ^ 6 := by linarith only [hθ_le_2p, hpM_sm]
    have hexp_sub : Real.exp θ - 1 ≤ 4 * p_M := by
      have hq := exp_quad_upper_on_interval (u := θ) (by linarith only [hθ_sm])
      nlinarith only [hq, hθ_nn, hθ_sm, hθ_le_2p]
    have hexp_nn : 0 ≤ Real.exp θ - 1 := by linarith only [Real.add_one_le_exp θ, hθ_nn]
    have hmul := mul_le_mul_of_nonneg_right (show lam' - lam ≤ 8 * (s_max : ℝ) * δ + 4 * (s_max : ℝ) ^ 2 / (n : ℝ) by linarith only [hlam'_bound]) hexp_nn
    have hmul2 := mul_le_mul_of_nonneg_left hexp_sub (show 0 ≤ 8 * (s_max : ℝ) * δ + 4 * (s_max : ℝ) ^ 2 / (n : ℝ) by positivity)
    have htermA : 4 * p_M * (4 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / 20 := by
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpM_hi (by norm_num : (0 : ℝ) ≤ 16)) (show 0 ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity)
      have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn12]
      have hb : 16 * (C / Real.log (n : ℝ)) * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 16 * (C * ((s_max : ℝ) ^ 2 / (n : ℝ))) := by
        rw [show 16 * (C / Real.log (n : ℝ)) * ((s_max : ℝ) ^ 2 / (n : ℝ)) = (16 * (C * ((s_max : ℝ) ^ 2 / (n : ℝ)))) / Real.log (n : ℝ) by ring]
        exact div_le_self (by positivity) hlog1
      linarith only [ha, hb, hC_s2n, show 4 * p_M * (4 * (s_max : ℝ) ^ 2 / (n : ℝ)) = 16 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) by ring]
    have htermB : 4 * p_M * (8 * (s_max : ℝ) * δ) ≤ (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) := by
      have ht1 : t_cap + 1 ≤ 2 * (s_max : ℝ) := by
        have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max
        linarith only [htcap_le, hs1]
      have hδ_ub : δ ≤ 4 * (s_max : ℝ) * (h : ℝ) / (n : ℝ) := by
        dsimp only [δ]
        have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht1 (show 0 ≤ 2 * (h : ℝ) by positivity)) hn_pos.le
        linarith only [h2, show 2 * (h : ℝ) * (2 * (s_max : ℝ)) / (n : ℝ) = 4 * (s_max : ℝ) * (h : ℝ) / (n : ℝ) by ring]
      have hprod := mul_le_mul_of_nonneg_left hδ_ub (show 0 ≤ 4 * p_M * (8 * (s_max : ℝ)) by positivity)
      have hcoef : 128 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / (3 * Real.log (n : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpM_hi (by norm_num : (0 : ℝ) ≤ 128)) (show 0 ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity)
        have hrw : 128 * (C / Real.log (n : ℝ)) * ((s_max : ℝ) ^ 2 / (n : ℝ)) = (128 * (C * ((s_max : ℝ) ^ 2 / (n : ℝ)))) / Real.log (n : ℝ) := by ring
        have hb : (128 * (C * ((s_max : ℝ) ^ 2 / (n : ℝ)))) / Real.log (n : ℝ) ≤ (1 / 3 : ℝ) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hC_s2n]) hlogn_pos.le
        linarith only [ha, hrw, hb, show (1 / 3 : ℝ) / Real.log (n : ℝ) = 1 / (3 * Real.log (n : ℝ)) by ring]
      have hm' := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg h)
      linarith only [hprod, hm', show 4 * p_M * (8 * (s_max : ℝ)) * (4 * (s_max : ℝ) * (h : ℝ) / (n : ℝ)) = 128 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) by ring]
    linarith only [hmul, hmul2, htermA, htermB,
      show (8 * (s_max : ℝ) * δ + 4 * (s_max : ℝ) ^ 2 / (n : ℝ)) * (4 * p_M) = 4 * p_M * (8 * (s_max : ℝ) * δ) + 4 * p_M * (4 * (s_max : ℝ) ^ 2 / (n : ℝ)) by ring]
  refine le_trans hcomb1 ?_
  have hlog_comb : Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀ * Real.exp (lam' * (Real.exp θ - 1)))
      ≤ 1 / 10 + q_M * (c₀ : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) := by
    rw [Real.log_mul hR_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hsplit_h : (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) + (1 / (3 * Real.log (n : ℝ))) * (h : ℝ) + (1 / (3 * Real.log (n : ℝ))) * (h : ℝ)
        = (1 / Real.log (n : ℝ)) * (h : ℝ) := by ring
    linarith only [hcancel, hEcancel_le, hθq_le, hlam_diff_le, hsplit_h]
  have hexp_comb := Real.exp_le_exp.mpr hlog_comb
  rw [Real.exp_log (mul_pos hR_pos (Real.exp_pos _))] at hexp_comb
  have h2e : 2 * Real.exp (1 / 10 : ℝ) ≤ 3 := by linarith [exp_quad_upper_on_interval (u := 1 / 10) (by norm_num)]
  have hrhs_eq : Real.exp (1 / 10 + q_M * (c₀ : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ))
      = Real.exp (1 / 10 : ℝ) * Real.exp (q_M * (c₀ : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul_2 := mul_le_mul_of_nonneg_left hexp_comb zero_le_two
  rw [hrhs_eq] at hmul_2
  have hmul_3 := mul_le_mul_of_nonneg_right h2e (Real.exp_pos (q_M * (c₀ : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ))).le
  linarith only [hmul_2, hmul_3,
    show hypergeomOverlapRatio N M F₁ F₂ c₀ * (2 * Real.exp (lam' * (Real.exp θ - 1)))
      = 2 * (hypergeomOverlapRatio N M F₁ F₂ c₀ * Real.exp (lam' * (Real.exp θ - 1))) by ring,
    show 2 * (Real.exp (1 / 10 : ℝ) * Real.exp (q_M * (c₀ : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)))
      = (2 * Real.exp (1 / 10 : ℝ)) * Real.exp (q_M * (c₀ : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)) by ring]

set_option maxHeartbeats 600000 in
/-- **Dense-Band Residual Light-Table Bound for `h > n / 2` and Arbitrary `C ≥ 2`:**
Yields `≤ 3 * exp (q_M * C(H) + (1 / log n) * h + (C / log n) * n)` (note `C / log n ≤ 1 / 10^6`). -/
theorem equitable_residual_large_bound_C {C : ℝ} (hC2 : 2 ≤ C)
    {n M k s_max h : ℕ}
    (hn : 10000 ≤ n) (hM_lt : M < n.choose 2) (hs_max : 1 ≤ s_max) (_hh_le_n : h ≤ n)
    (hs_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ))
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 6 * C ^ 2) ≤ Real.log (n : ℝ))
    (hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ C / Real.log (n : ℝ))
    (σ τ₀ : Fin n → Fin k)
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max)
    (H : Fin k → Fin k → ℕ) (hh_eq : h = ∑ i : Fin k, ∑ j : Fin k, H i j)
    (hH_row : ∀ i : Fin k, ∑ j : Fin k, H i j ≤ (colorClassFinset σ i).card)
    (hH_col : ∀ j : Fin k, ∑ i : Fin k, H i j ≤ (colorClassFinset τ₀ j).card)
    (σ' τ' : Fin (n - h) → Fin k)
    (hσ' : ∀ i : Fin k, (colorClassFinset σ' i).card = (colorClassFinset σ i).card - ∑ j : Fin k, H i j)
    (hτ' : ∀ j : Fin k, (colorClassFinset τ' j).card = (colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j) :
    let N := n.choose 2
    let F₁ := (monoEdges σ).card
    let F₂ := (monoEdges τ₀).card
    let p_M : ℝ := (M : ℝ) / (N : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    (∑ π' : Equiv.Perm (Fin (n - h)),
        if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0) / ((n - h).factorial : ℝ)
      ≤ 3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)
          + (C / Real.log (n : ℝ)) * (n : ℝ)) := by
  intro N F₁ F₂ p_M q_M
  let n' : ℕ := n - h
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlognC2 : (10 : ℝ) ^ 6 * C ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_nn : 0 ≤ p_M := by dsimp only [p_M]; positivity
  have hpM_sm : p_M ≤ 1 / (10 : ℝ) ^ 6 := by
    refine le_trans hpM_hi ?_
    rw [div_le_div_iff₀ hlogn_pos (by positivity)]
    have hC1 : C ≤ C ^ 2 := by nlinarith only [hC2]
    nlinarith only [hlognC2, hC1]
  have hF_bound : ∀ ρ : Fin n → Fin k, (∀ c, (colorClassFinset ρ c).card ≤ s_max) →
      ((monoEdges ρ).card : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := fun ρ hρ => by
    rw [card_monoEdges ρ]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset ρ c).card.choose 2 : ℝ) ≤ ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]; have hc : ((colorClassFinset ρ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ c
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
  have hF1_le : (F₁ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound σ hσ_max
  have hF2_le : (F₂ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound τ₀ hτ_max
  have hsmax_n : (s_max : ℝ) ≤ (n : ℝ) / 100 := by
    have h84 : (100 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) := le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num)))
    have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hs_rpow, h84, hmul, hrpow_pos (16 / 100 : ℝ)]
  have hF1_N8 : (F₁ : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [hF1_le, hsmax_n, hN_ge, hn_pos]
  have hF2_N8 : (F₂ : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [hF2_le, hsmax_n, hN_ge, hn_pos]
  have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hsumF_le : F₁ + F₂ + M ≤ N := by
    exact_mod_cast (show ((F₁ + F₂ + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF1_N8, hF2_N8, hM_N8, hN_pos])
  have hNm_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N8]
  have hNm_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := by linarith only [hNm_ge, hN_pos]
  have hs2_le : (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (32 / 100 : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 2
    have h2 : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 2 = (n : ℝ) ^ (32 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h1, h2]
  have hC_s2n : C * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / 10000 := by
    have h1 : (s_max : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (-(68 / 100 : ℝ)) := by
      rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one hn_pos.ne', show -(68 / 100 : ℝ) + 1 = 32 / 100 by norm_num]; exact hs2_le
    have hC_rpow : C ≤ (n : ℝ) ^ (4 / 100 : ℝ) := le_trans (by nlinarith only [hlognC2, hC2]) hlog_rpow
    have hprod := mul_le_mul hC_rpow h1 (by positivity) (by positivity)
    rw [← Real.rpow_add hn_pos] at hprod
    have hinv : (n : ℝ) ^ (4 / 100 + -(68 / 100) : ℝ) ≤ 1 / 10000 := by
      rw [show (4 / 100 + -(68 / 100) : ℝ) = -(64 / 100 : ℝ) by norm_num, Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn04 (hrpow_mono _ _ (by norm_num))))
    linarith only [hprod, hinv]
  have hlam_le : (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ) ≤ (s_max : ℝ) ^ 2 := by
    rw [div_le_iff₀ hN_pos]
    have hmul := mul_le_mul hF1_le hF2_le (Nat.cast_nonneg _) (by positivity)
    nlinarith only [hmul, hN_ge, sq_nonneg (s_max : ℝ)]
  have hcH_le_sh : (skeletonBadEdges H : ℝ) ≤ (s_max : ℝ) * (h : ℝ) / 2 := by
    dsimp only [skeletonBadEdges]; push_cast
    have h1 : ∑ i : Fin k, ∑ j : Fin k, ((H i j).choose 2 : ℝ) ≤ ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [choose_two_cast]
      have hHij : (H i j : ℝ) ≤ (s_max : ℝ) := by
        exact_mod_cast le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_trans (hH_row i) (hσ_max i))
      nlinarith only [hHij, (Nat.cast_nonneg (H i j) : (0 : ℝ) ≤ _)]
    have hsum_h : ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) = (h : ℝ) := by rw [hh_eq]; push_cast; rfl
    calc _ ≤ ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) * (s_max : ℝ) / 2 := h1
      _ = (∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ)) * (s_max : ℝ) / 2 := by simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      _ = (s_max : ℝ) * (h : ℝ) / 2 := by rw [hsum_h]; ring
  have hpt : ∀ π' : Equiv.Perm (Fin n'),
      (if ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0)
        ≤ 3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) + (C / Real.log (n : ℝ)) * (n : ℝ)) := by
    intro π'
    split_ifs with hL2
    · set cL : ℕ := overlapBadEdges σ' (fun w => τ' (π' w))
      set c₀ : ℕ := skeletonBadEdges H + cL
      have hch_add : ∀ x y : ℕ, x.choose 2 + y.choose 2 ≤ (x + y).choose 2 := fun x y => by
        have h1 : 2 * x.choose 2 = x * (x - 1) := by rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self x).two_dvd
        have h2 : 2 * y.choose 2 = y * (y - 1) := by rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self y).two_dvd
        have h3 : 2 * (x + y).choose 2 = (x + y) * (x + y - 1) := by rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (x + y)).two_dvd
        rcases x with _ | x <;> rcases y with _ | y
        · simp
        · simp
        · simp
        · have : x + 1 + (y + 1) - 1 = x + y + 1 := by omega
          rw [this] at h3; rw [Nat.add_sub_cancel] at h1; rw [Nat.add_sub_cancel] at h2; nlinarith
      have hsum_ch : ∀ (S : Finset (Fin k)) (g : Fin k → ℕ), ∑ j ∈ S, (g j).choose 2 ≤ (∑ j ∈ S, g j).choose 2 := by
        intro S g; induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact le_trans (Nat.add_le_add_left ih _) (hch_add _ _)
      have hc₀_le_F1 : c₀ ≤ F₁ := by
        dsimp only [c₀, skeletonBadEdges, cL, overlapBadEdges, F₁]; rw [card_monoEdges σ, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hsum_ch Finset.univ (fun j => H i j)
        have h2 := hsum_ch Finset.univ (fun j => overlapMatrix σ' (fun w => τ' (π' w)) i j)
        rw [sum_overlapMatrix_col, hσ' i] at h2
        have h3 := le_trans (Nat.add_le_add h1 h2) (hch_add _ _)
        rwa [Nat.add_sub_of_le (hH_row i)] at h3
      have hc₀_le_F2 : c₀ ≤ F₂ := by
        dsimp only [c₀, skeletonBadEdges, cL, overlapBadEdges, F₂]; rw [card_monoEdges τ₀, Finset.sum_comm]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => (overlapMatrix σ' (fun w => τ' (π' w)) i j).choose 2), ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := hsum_ch Finset.univ (fun i => H i j)
        have h2 := hsum_ch Finset.univ (fun i => overlapMatrix σ' (fun w => τ' (π' w)) i j)
        have hrow_perm : ∑ i : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j = (colorClassFinset τ' j).card := by
          rw [sum_overlapMatrix_row]; unfold colorClassFinset
          refine Finset.card_bij (fun w _ => π' w) (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
            (fun _ _ _ _ h => π'.injective h)
            (fun w hw => ⟨π'.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, π'.apply_symm_apply w⟩)
        rw [hrow_perm, hτ' j] at h2
        have h3 := le_trans (Nat.add_le_add h1 h2) (hch_add _ _)
        rwa [Nat.add_sub_of_le (hH_col j)] at h3
      have hcL_le : (cL : ℝ) ≤ (n : ℝ) / 2 := by
        have hnat : 2 * cL ≤ n' := by
          dsimp only [cL, overlapBadEdges]; rw [Finset.mul_sum]
          calc ∑ i : Fin k, 2 * ∑ j : Fin k, (overlapMatrix σ' (fun w => τ' (π' w)) i j).choose 2
              = ∑ i : Fin k, ∑ j : Fin k, 2 * (overlapMatrix σ' (fun w => τ' (π' w)) i j).choose 2 := Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
            _ ≤ ∑ i : Fin k, ∑ j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                have hle := hL2 i j; interval_cases (overlapMatrix σ' (fun w => τ' (π' w)) i j) <;> decide
            _ = n' := sum_overlapMatrix_total σ' (fun w => τ' (π' w))
        have hR : 2 * (cL : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hnat (Nat.sub_le n h))
        linarith only [hR]
      have hcancel := hypergeom_poisson_mgf_cancellation_bound (N := N) (m := M) (F₁ := F₁) (F₂ := F₂) (c₀ := c₀) hsumF_le hc₀_le_F1 hc₀_le_F2 hM_lt
      dsimp only at hcancel
      set M0 : ℕ := N - F₁ - F₂ + c₀ + 1
      set θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ))
      have hM0_ge : (9 / 10 : ℝ) * (N : ℝ) ≤ (M0 : ℝ) := by
        have hF1_50 : (F₁ : ℝ) ≤ (N : ℝ) / 50 := by nlinarith only [hF1_le, hsmax_n, hN_ge, hn_pos]
        have hF2_50 : (F₂ : ℝ) ≤ (N : ℝ) / 50 := by nlinarith only [hF2_le, hsmax_n, hN_ge, hn_pos]
        have hcast : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
          dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        linarith only [hcast, hF1_50, hF2_50, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
      have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by linarith only [hM0_ge, hN_pos]
      have hM0m_ge45 : (4 / 5 : ℝ) * (N : ℝ) ≤ ((M0 - M : ℕ) : ℝ) := by
        have hM_50 : (M : ℝ) ≤ (N : ℝ) / 50 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
        rw [Nat.cast_sub (by omega)]; linarith only [hM0_ge, hM_50]
      have hM0m_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((M0 - M : ℕ) : ℝ) := by linarith only [hM0m_ge45, hN_pos]
      have hM0m_pos : (0 : ℝ) < ((M0 - M : ℕ) : ℝ) := by linarith only [hM0m_ge, hN_pos]
      have hθ_nn : 0 ≤ θ := Real.log_nonneg ((one_le_div hM0m_pos).mpr (by exact_mod_cast Nat.sub_le M0 M))
      have hθ_le_54p : θ ≤ (5 / 4 : ℝ) * p_M := by
        dsimp only [θ]
        have h1 := Real.log_le_sub_one_of_pos (div_pos hM0_pos hM0m_pos)
        have hrew : (M0 : ℝ) / ((M0 - M : ℕ) : ℝ) - 1 = (M : ℝ) / ((M0 - M : ℕ) : ℝ) := by
          have hc : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
          rw [hc]; field_simp [show (M0 : ℝ) - (M : ℝ) ≠ 0 by linarith only [hM0m_ge, hN_pos, hc]]; ring
        have h2 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (4 / 5 : ℝ) * (N : ℝ)) hM0m_ge45
        linarith [h1, hrew, h2, show (M : ℝ) / ((4 / 5 : ℝ) * (N : ℝ)) = (5 / 4 : ℝ) * p_M by dsimp only [p_M]; ring]
      have hθ_sub_q : θ - q_M ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
        have hdiff_eq : θ - q_M = Real.log (((M0 : ℝ) * ((N - M : ℕ) : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ))) := by
          have h1mp : 1 - p_M = ((N - M : ℕ) : ℝ) / (N : ℝ) := by
            dsimp only [p_M]; rw [Nat.cast_sub hM_lt.le]; field_simp [hN_pos.ne']; rfl
          dsimp only [θ, q_M]
          rw [h1mp, Real.log_div hNm_pos.ne' hN_pos.ne', Real.log_div hM0_pos.ne' hM0m_pos.ne',
            Real.log_div (mul_pos hM0_pos hNm_pos).ne' (mul_pos hM0m_pos hN_pos).ne',
            Real.log_mul hM0_pos.ne' hNm_pos.ne', Real.log_mul hM0m_pos.ne' hN_pos.ne']; ring
        rw [hdiff_eq]
        have hlog1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hM0_pos hNm_pos) (mul_pos hM0m_pos hN_pos))
        have hsub : ((M0 : ℝ) * ((N - M : ℕ) : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ)) - 1
            = (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ)) := by
          have hNm_c : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := Nat.cast_sub hM_lt.le
          have hM0m_c : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
          rw [hNm_c, hM0m_c]; field_simp [show (M0 : ℝ) - (M : ℝ) ≠ 0 by linarith only [hM0m_ge, hN_pos, hM0m_c], hN_pos.ne']; ring
        have hNM0 : (N : ℝ) - (M0 : ℝ) ≤ (F₁ : ℝ) + (F₂ : ℝ) := by
          have hcast : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
            dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          linarith only [hcast, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
        have hnum : (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) ≤ p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) := by
          rw [show (M : ℝ) = p_M * (N : ℝ) by dsimp only [p_M]; field_simp [hN_pos.ne']]
          exact mul_le_mul_of_nonneg_left (by linarith only [hNM0, hF1_le, hF2_le]) (mul_nonneg hpM_nn hN_pos.le)
        have hden : (1 / 2 : ℝ) * (N : ℝ) ^ 2 ≤ ((M0 - M : ℕ) : ℝ) * (N : ℝ) := by nlinarith only [hM0m_ge, hN_pos]
        have h1 := le_trans (div_le_div_of_nonneg_right hnum (mul_pos hM0m_pos hN_pos).le) (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        have h3 : p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 2 : ℝ) * (N : ℝ) ^ 2) = 2 * p_M * (n : ℝ) * (s_max : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne']
        have h4 : 2 * p_M * (n : ℝ) * (s_max : ℝ) / (N : ℝ) ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
          rw [div_le_iff₀ hN_pos]
          have hm := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) by positivity)
          have hrw : 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((n : ℝ) ^ 2 / 4) = 4 * p_M * (n : ℝ) * (s_max : ℝ) := by field_simp [hn_pos.ne']; ring
          nlinarith only [hm, hrw, show 0 ≤ p_M * (n : ℝ) * (s_max : ℝ) by positivity]
        linarith only [hlog1, hsub, h1, h3, h4]
      have hlam_exp_nn : 0 ≤ (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ) * (Real.exp θ - 1) :=
        mul_nonneg (by positivity) (by linarith only [Real.add_one_le_exp θ, hθ_nn])
      have hE1 : ((F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)) * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))) ≤ 1 / 2 := by
        have hnum : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) ≤ p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) := by
          rw [show (M : ℝ) = p_M * (N : ℝ) by dsimp only [p_M]; field_simp [hN_pos.ne']]
          exact mul_le_mul_of_nonneg_left (by linarith only [hF1_le, hF2_le]) (mul_nonneg hpM_nn hN_pos.le)
        have hden : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ) := by nlinarith only [hM0m_ge, hNm_ge, hN_pos]
        have hfrac : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ)) ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
          refine le_trans (div_le_div₀ (by positivity) hnum (by positivity) hden) ?_
          have hrw : p_M * (N : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 4 : ℝ) * (N : ℝ) ^ 2) = 4 * p_M * (n : ℝ) * (s_max : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne']
          rw [hrw, div_le_iff₀ hN_pos]
          have hm := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) by positivity)
          have hrw2 : 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((n : ℝ) ^ 2 / 4) = 4 * p_M * (n : ℝ) * (s_max : ℝ) := by field_simp [hn_pos.ne']; ring
          linarith only [hm, hrw2]
        have hprod := mul_le_mul hlam_le hfrac (by positivity) (sq_nonneg _)
        have hs3 : (s_max : ℝ) ^ 3 ≤ (n : ℝ) ^ (48 / 100 : ℝ) := by
          have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_rpow 3
          have hb : ((n : ℝ) ^ (16 / 100 : ℝ)) ^ 3 = (n : ℝ) ^ (48 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          linarith only [ha, hb]
        have h52 : 16 * ((s_max : ℝ) ^ 3 / (n : ℝ)) ≤ 1 / 2 := by
          have h1' : (s_max : ℝ) ^ 3 / (n : ℝ) ≤ (n : ℝ) ^ (-(52 / 100 : ℝ)) := by
            rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one hn_pos.ne', show -(52 / 100 : ℝ) + 1 = 48 / 100 by norm_num]; exact hs3
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div] at h1'
          have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32) (le_trans (by norm_num) (le_trans hn04 (hrpow_mono (4 / 100 : ℝ) (52 / 100 : ℝ) (by norm_num))))
          linarith only [h1', hinv]
        have hp1 : p_M ≤ 1 := by linarith only [hpM_sm]
        nlinarith only [hprod, h52, hp1, hpM_nn, show (s_max : ℝ) ^ 2 * (16 * p_M * (s_max : ℝ) / (n : ℝ)) = p_M * (16 * ((s_max : ℝ) ^ 3 / (n : ℝ))) by ring]
      have hE2 : ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
          ≤ (1 / (2 * Real.log (n : ℝ))) * (h : ℝ) + (C / (4 * Real.log (n : ℝ))) * (n : ℝ) := by
        have hMNm : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 2 * p_M := by
          have := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (1 / 2 : ℝ) * (N : ℝ)) hNm_ge
          linarith [this, show (M : ℝ) / ((1 / 2 : ℝ) * (N : ℝ)) = 2 * p_M by dsimp only [p_M]; ring]
        have hF1_N : (F₁ : ℝ) / (N : ℝ) ≤ 2 * (s_max : ℝ) / (n : ℝ) := by
          rw [div_le_iff₀ hN_pos]
          have hm := mul_le_mul_of_nonneg_left hN_ge (show 0 ≤ 2 * (s_max : ℝ) / (n : ℝ) by positivity)
          have hrw : 2 * (s_max : ℝ) / (n : ℝ) * ((n : ℝ) ^ 2 / 4) = (n : ℝ) * (s_max : ℝ) / 2 := by field_simp [hn_pos.ne']; ring
          linarith only [hm, hrw, hF1_le]
        have hc0_ub : (c₀ : ℝ) ≤ (s_max : ℝ) * (h : ℝ) / 2 + (n : ℝ) / 2 := by dsimp only [c₀]; push_cast; linarith only [hcH_le_sh, hcL_le]
        have hprod1 : ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
            ≤ (4 * p_M * (s_max : ℝ) / (n : ℝ)) * ((s_max : ℝ) * (h : ℝ) / 2 + (n : ℝ) / 2) := by
          have h1 := mul_le_mul hMNm hF1_N (by positivity) (by positivity)
          rw [show 2 * p_M * (2 * (s_max : ℝ) / (n : ℝ)) = 4 * p_M * (s_max : ℝ) / (n : ℝ) by ring] at h1
          have h2 := mul_le_mul h1 hc0_ub (Nat.cast_nonneg c₀) (by positivity)
          linarith only [h2, show ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) / (N : ℝ)) * (c₀ : ℝ) = ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ)) by ring]
        have ha : (4 * p_M * (s_max : ℝ) / (n : ℝ)) * ((s_max : ℝ) * (h : ℝ) / 2) ≤ (1 / (2 * Real.log (n : ℝ))) * (h : ℝ) := by
          have hcoef : 2 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / (2 * Real.log (n : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpM_hi zero_le_two) (show 0 ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity)
            have hrw : 2 * (C / Real.log (n : ℝ)) * ((s_max : ℝ) ^ 2 / (n : ℝ)) = (2 * (C * ((s_max : ℝ) ^ 2 / (n : ℝ)))) / Real.log (n : ℝ) := by ring
            have h2 : (2 * (C * ((s_max : ℝ) ^ 2 / (n : ℝ)))) / Real.log (n : ℝ) ≤ (1 / 2 : ℝ) / Real.log (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith only [hC_s2n]) hlogn_pos.le
            linarith only [h1, hrw, h2, show (1 / 2 : ℝ) / Real.log (n : ℝ) = 1 / (2 * Real.log (n : ℝ)) by ring]
          have hm := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg h)
          linarith only [hm, show (4 * p_M * (s_max : ℝ) / (n : ℝ)) * ((s_max : ℝ) * (h : ℝ) / 2) = 2 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) by ring]
        have hb : (4 * p_M * (s_max : ℝ) / (n : ℝ)) * ((n : ℝ) / 2) ≤ (C / (4 * Real.log (n : ℝ))) * (n : ℝ) := by
          have hs1_n : (s_max : ℝ) / (n : ℝ) ≤ 1 / 100 := by
            have := div_le_div_of_nonneg_right hsmax_n hn_pos.le
            rwa [show (n : ℝ) / 100 / (n : ℝ) = 1 / 100 by field_simp [hn_pos.ne']] at this
          have hcoef : 2 * p_M * ((s_max : ℝ) / (n : ℝ)) ≤ C / (4 * Real.log (n : ℝ)) := by
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hpM_hi zero_le_two) hs1_n (by positivity) (by positivity)
            have hrw : 2 * (C / Real.log (n : ℝ)) * (1 / 100 : ℝ) = (C / 50) / Real.log (n : ℝ) := by ring
            have h2 : (C / 50) / Real.log (n : ℝ) ≤ (C / 4) / Real.log (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith only [hC2]) hlogn_pos.le
            linarith only [h1, hrw, h2, show (C / 4) / Real.log (n : ℝ) = C / (4 * Real.log (n : ℝ)) by ring]
          have hm := mul_le_mul_of_nonneg_right hcoef hn_pos.le
          linarith only [hm, show (4 * p_M * (s_max : ℝ) / (n : ℝ)) * ((n : ℝ) / 2) = 2 * p_M * ((s_max : ℝ) / (n : ℝ)) * (n : ℝ) by ring]
        linarith only [hprod1, ha, hb]
      have hθcH : (θ - q_M) * (skeletonBadEdges H : ℝ) ≤ (1 / (2 * Real.log (n : ℝ))) * (h : ℝ) := by
        have hmul := mul_le_mul hθ_sub_q hcH_le_sh (Nat.cast_nonneg _) (by positivity)
        have hcoef : 8 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / (2 * Real.log (n : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpM_hi (by norm_num : (0 : ℝ) ≤ 8)) (show 0 ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity)
          have hrw : 8 * (C / Real.log (n : ℝ)) * ((s_max : ℝ) ^ 2 / (n : ℝ)) = (8 * (C * ((s_max : ℝ) ^ 2 / (n : ℝ)))) / Real.log (n : ℝ) := by ring
          have h2 : (8 * (C * ((s_max : ℝ) ^ 2 / (n : ℝ)))) / Real.log (n : ℝ) ≤ (1 / 2 : ℝ) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hC_s2n]) hlogn_pos.le
          linarith only [h1, hrw, h2, show (1 / 2 : ℝ) / Real.log (n : ℝ) = 1 / (2 * Real.log (n : ℝ)) by ring]
        have hm := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg h)
        linarith only [hmul, hm, show 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((s_max : ℝ) * (h : ℝ) / 2) = 8 * p_M * ((s_max : ℝ) ^ 2 / (n : ℝ)) * (h : ℝ) by ring]
      have hθcL : θ * (cL : ℝ) ≤ (5 * C / (8 * Real.log (n : ℝ))) * (n : ℝ) := by
        have hθ_hi : θ ≤ (5 / 4 : ℝ) * C / Real.log (n : ℝ) := by
          have ha := mul_le_mul_of_nonneg_left hpM_hi (by norm_num : (0 : ℝ) ≤ 5 / 4)
          linarith [hθ_le_54p, ha, show (5 / 4 : ℝ) * (C / Real.log (n : ℝ)) = (5 / 4 : ℝ) * C / Real.log (n : ℝ) by ring]
        have h1 := mul_le_mul hθ_hi hcL_le (Nat.cast_nonneg cL) (by positivity)
        linarith only [h1, show (5 / 4 : ℝ) * C / Real.log (n : ℝ) * ((n : ℝ) / 2) = (5 * C / (8 * Real.log (n : ℝ))) * (n : ℝ) by ring]
      have hR_pos : 0 < hypergeomOverlapRatio N M F₁ F₂ c₀ := by
        unfold hypergeomOverlapRatio
        have h1 : (0 : ℝ) < (((N - F₁ - F₂ + c₀).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have h2 : (0 : ℝ) < ((N.choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have h3 : (0 : ℝ) < (((N - F₁).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have h4 : (0 : ℝ) < (((N - F₂).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        positivity
      have hlog_R : Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀)
          ≤ 1 / 2 + q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) + (C / Real.log (n : ℝ)) * (n : ℝ) := by
        have hc0_eq : (c₀ : ℝ) = (skeletonBadEdges H : ℝ) + (cL : ℝ) := by dsimp only [c₀]; push_cast; rfl
        have hsplit1 : θ * (c₀ : ℝ) = q_M * (skeletonBadEdges H : ℝ) + (θ - q_M) * (skeletonBadEdges H : ℝ) + θ * (cL : ℝ) := by rw [hc0_eq]; ring
        have hsplit_h : (1 / (2 * Real.log (n : ℝ))) * (h : ℝ) + (1 / (2 * Real.log (n : ℝ))) * (h : ℝ) = (1 / Real.log (n : ℝ)) * (h : ℝ) := by ring
        have hsplit_n : (C / (4 * Real.log (n : ℝ))) * (n : ℝ) + (5 * C / (8 * Real.log (n : ℝ))) * (n : ℝ) ≤ (C / Real.log (n : ℝ)) * (n : ℝ) := by
          have hrew : (C / Real.log (n : ℝ)) * (n : ℝ) - ((C / (4 * Real.log (n : ℝ))) * (n : ℝ) + (5 * C / (8 * Real.log (n : ℝ))) * (n : ℝ))
              = (C / (8 * Real.log (n : ℝ))) * (n : ℝ) := by ring
          have hnn : 0 ≤ (C / (8 * Real.log (n : ℝ))) * (n : ℝ) := by positivity
          linarith only [hrew, hnn]
        linarith only [hcancel, hlam_exp_nn, hE1, hE2, hθcH, hθcL, hsplit1, hsplit_h, hsplit_n]
      have hexp_R := Real.exp_le_exp.mpr hlog_R
      rw [Real.exp_log hR_pos] at hexp_R
      refine le_trans hexp_R ?_
      have hehalf : Real.exp (1 / 2 : ℝ) ≤ 3 := by linarith [exp_quad_upper_on_interval (u := 1 / 2) (by norm_num)]
      rw [show (1 / 2 : ℝ) + q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) + (C / Real.log (n : ℝ)) * (n : ℝ)
          = (1 / 2 : ℝ) + (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) + (C / Real.log (n : ℝ)) * (n : ℝ)) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right hehalf (Real.exp_pos _).le
    · positivity
  have hcard_perm : ((Finset.univ : Finset (Equiv.Perm (Fin n'))).card : ℝ) = (n'.factorial : ℝ) := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  calc _ ≤ ∑ _π' : Equiv.Perm (Fin n'),
            3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) + (C / Real.log (n : ℝ)) * (n : ℝ)) :=
          Finset.sum_le_sum fun π' _ => hpt π'
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_perm, mul_comm]

private lemma giant_entropy_le_eq {a h M : ℝ} (ha : 0 < a) (hh0 : 0 < h) (hha : h ≤ a)
    (hM0 : 0 < M) (hMa : M ≤ a) (hdiff : a - h ≤ M) :
    h * Real.log (a / h) - (a - h) * Real.log ((a - h) / a) ≤ M * (Real.log (a / M) + 2) := by
  have ht1 : h * Real.log (a / h) ≤ M := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hh0)
    have h2 := mul_le_mul_of_nonneg_left h1 hh0.le
    have hrw : h * (a / h - 1) = a - h := by field_simp [hh0.ne']
    linarith only [h2, hrw, hdiff]
  have ht2 : -(a - h) * Real.log ((a - h) / a) ≤ M * (Real.log (a / M) + 1) := by
    rcases eq_or_lt_of_le hha with rfl | hlt
    · simp only [sub_self, neg_zero, zero_mul]
      exact mul_nonneg hM0.le (by linarith only [Real.log_nonneg ((one_le_div hM0).mpr hMa)])
    · have hd0 : 0 < a - h := sub_pos.mpr hlt
      have hrew : -((a - h) * Real.log ((a - h) / a)) = (a - h) * Real.log (a / (a - h)) := by
        rw [Real.log_div hd0.ne' ha.ne', Real.log_div ha.ne' hd0.ne']; ring
      have hsplit : (a - h) * Real.log (a / (a - h))
          = (a - h) * Real.log (a / M) + (a - h) * Real.log (M / (a - h)) := by
        rw [Real.log_div ha.ne' hd0.ne', Real.log_div ha.ne' hM0.ne', Real.log_div hM0.ne' hd0.ne']; ring
      have hlog_nn : 0 ≤ Real.log (a / M) := Real.log_nonneg ((one_le_div hM0).mpr hMa)
      have ha' := mul_le_mul_of_nonneg_right hdiff hlog_nn
      have hb' : (a - h) * Real.log (M / (a - h)) ≤ M := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hM0 hd0)
        have h2 := mul_le_mul_of_nonneg_left h1 hd0.le
        have hrw : (a - h) * (M / (a - h) - 1) = M - (a - h) := by field_simp [hd0.ne']
        linarith only [h2, hrw, hd0]
      linarith only [hrew, hsplit, ha', hb']
  linarith only [ht1, ht2]

/-- **Equitable Single-Giant Bracket Bound (Wave 140A §2.8 Hotfix — NO `htcap_sq_lo`, NO `q log k ≤ 2`!):**
For ANY equitable profiles `a, b` (`|a - s| ≤ 1`, `|b - s| ≤ 1`) and ANY giant cell `h ≥ 0.85 s`
with `h ≤ a, h ≤ b`, the single-giant bracket satisfies `≤ -h + (2 / 100) * s` uniformly for ALL `C > 0`! -/
theorem equitable_giant_bracket_le {n k a b h : ℕ} {q_M ε_tot : ℝ}
    (hn : 10000 ≤ n) (hk : 10 ^ 94 ≤ k) (_hkn : k ≤ n)
    (hqM_pos : 0 < q_M) (_hqM_le1 : q_M ≤ 1) (_hεtot_nn : 0 ≤ ε_tot)
    (hk_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ))
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hqs_lo : 2 * Real.log (k : ℝ) - 1 / 100 ≤ q_M * ((n : ℝ) / (k : ℝ)))
    (hqs_hi : q_M * ((n : ℝ) / (k : ℝ)) / 2 - Real.log (k : ℝ) ≤ 1 / 100)
    (hs_lo : (10 : ℝ) ^ 6 ≤ (n : ℝ) / (k : ℝ))
    (hs_hi : (n : ℝ) / (k : ℝ) ≤ 10 * (Real.log (n : ℝ)) ^ 2)
    (hlogk_s : 1000 * Real.log (k : ℝ) ≤ (n : ℝ) / (k : ℝ))
    (hεtot_le : ε_tot ≤ 1 / 10000)
    (ha_eq : |(a : ℝ) - (n : ℝ) / (k : ℝ)| ≤ 1)
    (hb_eq : |(b : ℝ) - (n : ℝ) / (k : ℝ)| ≤ 1)
    (hh_lo : (85 / 100 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ (h : ℝ))
    (hha : h ≤ a) (hhb : h ≤ b) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    (h : ℝ) * Real.log ((a : ℝ) * (b : ℝ) / (n : ℝ)) - Real.log (h.factorial : ℝ)
        + q_M * (h.choose 2 : ℝ) + ε_tot * (h : ℝ)
        - (a : ℝ) * gFun ((h : ℝ) / (a : ℝ)) - (b : ℝ) * gFun ((h : ℝ) / (b : ℝ))
      ≤ -(h : ℝ) + (2 / 100 : ℝ) * s := by
  intro s
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_rpow; rwa [Real.log_rpow hn_pos] at this
  have hlogk_big : (10 : ℝ) ^ 11 ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn]
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith only [hh_lo, hs_pos]
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le hh_pos (by exact_mod_cast hha)
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le hh_pos (by exact_mod_cast hhb)
  have ha_hi : (a : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp ha_eq).2, hs_lo]
  have hb_hi : (b : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp hb_eq).2, hs_lo]
  have hh_hi : (h : ℝ) ≤ (11 / 10 : ℝ) * s := le_trans (by exact_mod_cast hha) ha_hi
  have hhaR : (h : ℝ) ≤ (a : ℝ) := by exact_mod_cast hha
  have hhbR : (h : ℝ) ≤ (b : ℝ) := by exact_mod_cast hhb
  have hneg_log_fac : -Real.log (h.factorial : ℝ) ≤ (h : ℝ) - (h : ℝ) * Real.log (h : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg h) (h + 1)
    have hterm := le_trans (Finset.single_le_sum
      (f := fun j => (h : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self h))) hsum
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos h))).mp hterm
    have hlog := Real.log_le_log (pow_pos hh_pos h) h1
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (Nat.cast_pos.mpr (Nat.factorial_pos h)).ne',
        Real.log_exp] at hlog
    linarith only [hlog]
  have hexpand :
      (h : ℝ) * Real.log ((a : ℝ) * (b : ℝ) / (n : ℝ)) + ((h : ℝ) - (h : ℝ) * Real.log (h : ℝ))
        - (a : ℝ) * gFun ((h : ℝ) / (a : ℝ)) - (b : ℝ) * gFun ((h : ℝ) / (b : ℝ))
      = -(h : ℝ) - (h : ℝ) * Real.log (k : ℝ) + (h : ℝ) * Real.log ((h : ℝ) / s)
        + ((h : ℝ) * Real.log ((a : ℝ) / (h : ℝ)) - ((a : ℝ) - (h : ℝ)) * Real.log (((a : ℝ) - (h : ℝ)) / (a : ℝ)))
        + ((h : ℝ) * Real.log ((b : ℝ) / (h : ℝ)) - ((b : ℝ) - (h : ℝ)) * Real.log (((b : ℝ) - (h : ℝ)) / (b : ℝ))) := by
    unfold gFun
    have h1a : 1 - (h : ℝ) / (a : ℝ) = ((a : ℝ) - (h : ℝ)) / (a : ℝ) := by field_simp [ha_pos.ne']
    have h1b : 1 - (h : ℝ) / (b : ℝ) = ((b : ℝ) - (h : ℝ)) / (b : ℝ) := by field_simp [hb_pos.ne']
    rw [h1a, h1b, Real.log_div (mul_pos ha_pos hb_pos).ne' hn_pos.ne', Real.log_mul ha_pos.ne' hb_pos.ne',
        Real.log_div hh_pos.ne' hs_pos.ne', Real.log_div ha_pos.ne' hh_pos.ne', Real.log_div hb_pos.ne' hh_pos.ne']
    have hlogs : Real.log s = Real.log (n : ℝ) - Real.log (k : ℝ) := Real.log_div hn_pos.ne' hk_pos.ne'
    rw [hlogs]; field_simp [ha_pos.ne', hb_pos.ne']; ring
  set t : ℝ := (h : ℝ) - s
  have hqt_step : q_M * (h.choose 2 : ℝ) - (h : ℝ) * Real.log (k : ℝ)
      ≤ (q_M * t / 2) * (h : ℝ) + (1 / 100 : ℝ) * (h : ℝ) := by
    rw [choose_two_cast]
    have h1 : q_M * ((h : ℝ) * ((h : ℝ) - 1) / 2) ≤ q_M * ((h : ℝ) * (h : ℝ) / 2) := by nlinarith only [hqM_pos, hh_pos]
    have h2 : q_M * ((h : ℝ) * (h : ℝ) / 2) - (h : ℝ) * Real.log (k : ℝ)
        = (q_M * t / 2) * (h : ℝ) + (q_M * s / 2 - Real.log (k : ℝ)) * (h : ℝ) := by dsimp only [t]; ring
    have h3 := mul_le_mul_of_nonneg_right hqs_hi hh_pos.le
    linarith only [h1, h2, h3]
  have hε_h : (ε_tot + 1 / 100 : ℝ) * (h : ℝ) ≤ (12 / 1000 : ℝ) * s := by
    have h1 := mul_le_mul (show ε_tot + 1 / 100 ≤ 101 / 10000 by linarith only [hεtot_le]) hh_hi hh_pos.le (by positivity)
    linarith only [h1, hs_pos]
  -- Tiny entropy bound for any `M ≤ 2`: `Real.log (1.1 * s) ≤ (1 / 1000) * s`!
  have hlog_s_le : Real.log ((11 / 10 : ℝ) * s) ≤ (1 / 1000 : ℝ) * s := by
    have h1 : (11 / 10 : ℝ) * s ≤ 11 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hs_hi]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (pow_pos hlogn_pos 2).ne', Real.log_pow] at h2; push_cast at h2
    have hlog11 : Real.log 11 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11)]
    have hll : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / 100 := by
      have ha : Real.log (Real.log (n : ℝ)) ≤ 4 * Real.sqrt (Real.sqrt (Real.log (n : ℝ))) := by
        have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlogn_pos))
        have h4 : Real.log (Real.log (n : ℝ)) = 4 * Real.log (Real.sqrt (Real.sqrt (Real.log (n : ℝ)))) := by
          rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hlogn_pos.le]; ring
        linarith only [hsq, h4]
      have hb : 400 ≤ Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.sqrt (Real.log (n : ℝ))) := by
        have hsq1 : (10 : ℝ) ^ 6 ≤ Real.sqrt (Real.log (n : ℝ)) := by
          rw [Real.le_sqrt (by positivity) hlogn_pos.le]; linarith only [hlogn]
        have hsq2 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (Real.log (n : ℝ))) := by
          rw [Real.le_sqrt zero_le_one (Real.sqrt_nonneg _)]; linarith only [hsq1]
        nlinarith only [hsq1, hsq2]
      have hc : Real.sqrt (Real.sqrt (Real.log (n : ℝ))) * (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.sqrt (Real.log (n : ℝ)))) = Real.log (n : ℝ) := by
        have h1' : Real.sqrt (Real.sqrt (Real.log (n : ℝ))) * Real.sqrt (Real.sqrt (Real.log (n : ℝ))) = Real.sqrt (Real.log (n : ℝ)) :=
          Real.mul_self_sqrt (Real.sqrt_nonneg _)
        have h2' : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
          Real.mul_self_sqrt hlogn_pos.le
        calc _ = Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (Real.sqrt (Real.log (n : ℝ))) * Real.sqrt (Real.sqrt (Real.log (n : ℝ)))) := by ring
          _ = Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) := by rw [h1']
          _ = Real.log (n : ℝ) := h2'
      nlinarith only [ha, hb, hc, Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlogn_pos)]
    have h3 : Real.log ((11 / 10 : ℝ) * s) ≤ (3 / 100 : ℝ) * Real.log (k : ℝ) := by
      linarith only [h2, hlog11, hll, hlogk_ge, hlogn]
    linarith only [h3, hlogk_s, hlogk_big]
  have hent_2 : ∀ x : ℝ, (0 : ℝ) < x → x ≤ (11 / 10 : ℝ) * s → (h : ℝ) ≤ x → x - (h : ℝ) ≤ 2 →
      (h : ℝ) * Real.log (x / (h : ℝ)) - (x - (h : ℝ)) * Real.log ((x - (h : ℝ)) / x) ≤ (25 / 10000 : ℝ) * s := by
    intro x hx0 hx_hi hhx hdiff
    have h2_le_x : (2 : ℝ) ≤ x := by linarith only [hhx, hh_lo, hs_lo]
    refine le_trans (giant_entropy_le_eq hx0 hh_pos hhx two_pos h2_le_x hdiff) ?_
    have h1 : Real.log (x / 2) ≤ Real.log ((11 / 10 : ℝ) * s) :=
      Real.log_le_log (by positivity) (by linarith only [hx_hi, hs_pos])
    linarith only [h1, hlog_s_le, hs_lo]
  by_cases ht_nn : 0 ≤ t
  · -- Case (i): Oversized equitable giant (`0 ≤ t ≤ 1`)!
    have ht_le1 : t ≤ 1 := by dsimp only [t]; linarith only [hhaR, (abs_le.mp ha_eq).2]
    have hEa := hent_2 (a : ℝ) ha_pos ha_hi hhaR (by dsimp only [t] at ht_nn; linarith only [(abs_le.mp ha_eq).2, ht_nn])
    have hEb := hent_2 (b : ℝ) hb_pos hb_hi hhbR (by dsimp only [t] at ht_nn; linarith only [(abs_le.mp hb_eq).2, ht_nn])
    have hlog_hs : (h : ℝ) * Real.log ((h : ℝ) / s) ≤ 2 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hh_pos hs_pos)
      have hrew : (h : ℝ) / s - 1 = t / s := by dsimp only [t]; field_simp [hs_pos.ne']
      have h2 := mul_le_mul_of_nonneg_left (by linarith only [h1, hrew] : Real.log ((h : ℝ) / s) ≤ t / s) hh_pos.le
      have h3 : (h : ℝ) * (t / s) ≤ ((11 / 10 : ℝ) * s) * (1 / s) :=
        mul_le_mul hh_hi (div_le_div_of_nonneg_right ht_le1 hs_pos.le) (div_nonneg ht_nn hs_pos.le) (by positivity)
      have h4 : ((11 / 10 : ℝ) * s) * (1 / s) = 11 / 10 := by field_simp [hs_pos.ne']
      linarith only [h2, h3, h4]
    have hqt_ub : (q_M * t / 2) * (h : ℝ) ≤ (2 / 1000 : ℝ) * s := by
      have h1 : (q_M * t / 2) * (h : ℝ) ≤ (q_M * s / 2) * (11 / 10 : ℝ) := by
        have ha : q_M * t / 2 ≤ q_M / 2 := by nlinarith only [hqM_pos, ht_le1]
        have hb := mul_le_mul ha hh_hi hh_pos.le (by positivity)
        linarith only [hb, show q_M / 2 * ((11 / 10 : ℝ) * s) = (q_M * s / 2) * (11 / 10 : ℝ) by ring]
      have h2 : q_M * s / 2 ≤ Real.log (k : ℝ) + 1 / 100 := by linarith only [hqs_hi]
      linarith only [h1, h2, hlogk_s, hlogk_big, hs_lo]
    linarith only [hneg_log_fac, hexpand, hqt_step, hε_h, hEa, hEb, hlog_hs, hqt_ub, hs_lo]
  · -- Case (ii): Undersized equitable giant (`-0.15 s ≤ t < 0`)!
    push Not at ht_nn
    set δ : ℝ := -t / s
    have hδ_pos : 0 < δ := div_pos (by linarith only [ht_nn]) hs_pos
    have hδ_le : δ ≤ 15 / 100 := by dsimp only [δ, t]; rw [div_le_iff₀ hs_pos]; linarith only [hh_lo]
    have hlog_hs_np : (h : ℝ) * Real.log ((h : ℝ) / s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh_pos.le (Real.log_nonpos (div_pos hh_pos hs_pos).le ((div_le_one hs_pos).mpr (by dsimp only [t] at ht_nn; linarith only [ht_nn])))
    have hqt_neg : (q_M * t / 2) * (h : ℝ) ≤ -(80 / 100 : ℝ) * Real.log (k : ℝ) * δ * s := by
      have ht_eq : t = -(δ * s) := by dsimp only [δ]; field_simp [hs_pos.ne']
      have h1 : (80 / 100 : ℝ) * Real.log (k : ℝ) * s ≤ (q_M * s / 2) * (h : ℝ) := by
        have hqs_ge : (199 / 100 : ℝ) * Real.log (k : ℝ) ≤ q_M * s := by linarith only [hqs_lo, hlogk_big]
        have hm := mul_le_mul (show (199 / 200 : ℝ) * Real.log (k : ℝ) ≤ q_M * s / 2 by linarith only [hqs_ge]) hh_lo (by positivity) (by positivity)
        nlinarith only [hm, hlogk_big, hs_pos]
      have hrew : (q_M * t / 2) * (h : ℝ) = -δ * ((q_M * s / 2) * (h : ℝ)) := by rw [ht_eq]; ring
      nlinarith only [hrew, h1, hδ_pos]
    have hξa : (a : ℝ) - (h : ℝ) ≤ δ * s + 1 := by
      have ht_eq : t = -(δ * s) := by dsimp only [δ]; field_simp [hs_pos.ne']
      dsimp only [t] at ht_eq; linarith only [(abs_le.mp ha_eq).2, ht_eq]
    have hξb : (b : ℝ) - (h : ℝ) ≤ δ * s + 1 := by
      have ht_eq : t = -(δ * s) := by dsimp only [δ]; field_simp [hs_pos.ne']
      dsimp only [t] at ht_eq; linarith only [(abs_le.mp hb_eq).2, ht_eq]
    by_cases hδ_sm : δ * s ≤ 1
    · have hEa := hent_2 (a : ℝ) ha_pos ha_hi hhaR (by linarith only [hξa, hδ_sm])
      have hEb := hent_2 (b : ℝ) hb_pos hb_hi hhbR (by linarith only [hξb, hδ_sm])
      have hqt_np : (q_M * t / 2) * (h : ℝ) ≤ 0 := by
        have : 0 < Real.log (k : ℝ) * δ * s := mul_pos (mul_pos (by linarith only [hlogk_big]) hδ_pos) hs_pos
        linarith only [hqt_neg, this]
      linarith only [hneg_log_fac, hexpand, hqt_step, hε_h, hlog_hs_np, hqt_np, hEa, hEb, hs_pos,
        show (ε_tot + 1 / 100 : ℝ) * (h : ℝ) = ε_tot * (h : ℝ) + (1 / 100 : ℝ) * (h : ℝ) by ring]
    · push Not at hδ_sm
      have h2δ_le_a : 2 * δ * s ≤ (a : ℝ) := by nlinarith only [(abs_le.mp ha_eq).1, hs_lo, hδ_le, hs_pos]
      have h2δ_le_b : 2 * δ * s ≤ (b : ℝ) := by nlinarith only [(abs_le.mp hb_eq).1, hs_lo, hδ_le, hs_pos]
      have hlog_invδ : Real.log ((11 / 10 : ℝ) * s / (2 * δ * s)) + 2 ≤ (16 / 100 : ℝ) * Real.log (k : ℝ) := by
        have harg : (11 / 10 : ℝ) * s / (2 * δ * s) ≤ (11 / 10 : ℝ) * s := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ 2 * δ * s := by linarith only [hδ_sm]
          nlinarith only [this, hs_pos]
        have h1 : Real.log ((11 / 10 : ℝ) * s / (2 * δ * s)) ≤ Real.log (11 * (Real.log (n : ℝ)) ^ 2) :=
          Real.log_le_log (by positivity) (le_trans harg (by nlinarith only [hs_hi]))
        rw [Real.log_mul (by norm_num) (pow_pos hlogn_pos 2).ne', Real.log_pow] at h1; push_cast at h1
        have hlog11 : Real.log 11 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11)]
        have hll : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / 100 := by
          have ha : Real.log (Real.log (n : ℝ)) ≤ 4 * Real.sqrt (Real.sqrt (Real.log (n : ℝ))) := by
            have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlogn_pos))
            have h4 : Real.log (Real.log (n : ℝ)) = 4 * Real.log (Real.sqrt (Real.sqrt (Real.log (n : ℝ)))) := by
              rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hlogn_pos.le]; ring
            linarith only [hsq, h4]
          have hb : 400 ≤ Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.sqrt (Real.log (n : ℝ))) := by
            have hsq1 : (10 : ℝ) ^ 6 ≤ Real.sqrt (Real.log (n : ℝ)) := by rw [Real.le_sqrt (by positivity) hlogn_pos.le]; linarith only [hlogn]
            have hsq2 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (Real.log (n : ℝ))) := by rw [Real.le_sqrt zero_le_one (Real.sqrt_nonneg _)]; linarith only [hsq1]
            nlinarith only [hsq1, hsq2]
          have hc : Real.sqrt (Real.sqrt (Real.log (n : ℝ))) * (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.sqrt (Real.log (n : ℝ)))) = Real.log (n : ℝ) := by
            calc _ = Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (Real.sqrt (Real.log (n : ℝ))) * Real.sqrt (Real.sqrt (Real.log (n : ℝ)))) := by ring
              _ = Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]
              _ = Real.log (n : ℝ) := Real.mul_self_sqrt hlogn_pos.le
          nlinarith only [ha, hb, hc, Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlogn_pos)]
        linarith only [h1, hlog11, hll, hlogk_ge, hlogn]
      have hEa : (h : ℝ) * Real.log ((a : ℝ) / (h : ℝ)) - ((a : ℝ) - (h : ℝ)) * Real.log (((a : ℝ) - (h : ℝ)) / (a : ℝ))
          ≤ (35 / 100 : ℝ) * Real.log (k : ℝ) * δ * s := by
        refine le_trans (giant_entropy_le_eq ha_pos hh_pos hhaR (by positivity) h2δ_le_a (by linarith only [hξa, hδ_sm])) ?_
        have hlog_le : Real.log ((a : ℝ) / (2 * δ * s)) ≤ Real.log ((11 / 10 : ℝ) * s / (2 * δ * s)) :=
          Real.log_le_log (div_pos ha_pos (by positivity)) (div_le_div_of_nonneg_right ha_hi (by positivity))
        have h1 : Real.log ((a : ℝ) / (2 * δ * s)) + 2 ≤ (16 / 100 : ℝ) * Real.log (k : ℝ) := by linarith only [hlog_le, hlog_invδ]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * δ * s by positivity)
        have hpos_lds : 0 < Real.log (k : ℝ) * δ * s := mul_pos (mul_pos (by linarith only [hlogk_big]) hδ_pos) hs_pos
        linarith only [h2, hpos_lds, show 2 * δ * s * ((16 / 100 : ℝ) * Real.log (k : ℝ)) = (32 / 100 : ℝ) * (Real.log (k : ℝ) * δ * s) by ring]
      have hEb : (h : ℝ) * Real.log ((b : ℝ) / (h : ℝ)) - ((b : ℝ) - (h : ℝ)) * Real.log (((b : ℝ) - (h : ℝ)) / (b : ℝ))
          ≤ (35 / 100 : ℝ) * Real.log (k : ℝ) * δ * s := by
        refine le_trans (giant_entropy_le_eq hb_pos hh_pos hhbR (by positivity) h2δ_le_b (by linarith only [hξb, hδ_sm])) ?_
        have hlog_le : Real.log ((b : ℝ) / (2 * δ * s)) ≤ Real.log ((11 / 10 : ℝ) * s / (2 * δ * s)) :=
          Real.log_le_log (div_pos hb_pos (by positivity)) (div_le_div_of_nonneg_right hb_hi (by positivity))
        have h1 : Real.log ((b : ℝ) / (2 * δ * s)) + 2 ≤ (16 / 100 : ℝ) * Real.log (k : ℝ) := by linarith only [hlog_le, hlog_invδ]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * δ * s by positivity)
        have hpos_lds : 0 < Real.log (k : ℝ) * δ * s := mul_pos (mul_pos (by linarith only [hlogk_big]) hδ_pos) hs_pos
        linarith only [h2, hpos_lds, show 2 * δ * s * ((16 / 100 : ℝ) * Real.log (k : ℝ)) = (32 / 100 : ℝ) * (Real.log (k : ℝ) * δ * s) by ring]
      have hpos_lds : 0 < Real.log (k : ℝ) * δ * s := mul_pos (mul_pos (by linarith only [hlogk_big]) hδ_pos) hs_pos
      linarith only [hneg_log_fac, hexpand, hqt_step, hε_h, hlog_hs_np, hqt_neg, hEa, hEb, hpos_lds, hs_pos,
        show (ε_tot + 1 / 100 : ℝ) * (h : ℝ) = ε_tot * (h : ℝ) + (1 / 100 : ℝ) * (h : ℝ) by ring]

/-- **Equitable Multi-Giant Weight Bound (Wave 140A §2.8 Hotfix — NO G1/G2 Split Needed!):**
For ANY equitable profiles `a, b` and ANY giant partial matching `G` with `α_G = h_G / n ≤ 3 / 4`:
1. Always `log W(G) ≤ -(35 / 100) * r * s` (uniformly for ALL `C > 0` and ALL `r ≥ 1`!),
2. Whenever `h_G ≥ (49 / 100) * n`, `log W(G) ≤ -(20 / 100) * n`! -/
theorem equitable_giant_weight_le {n k : ℕ} {q_M ε_tot : ℝ}
    (hn : 10000 ≤ n) (hk : 10 ^ 94 ≤ k) (hkn : k ≤ n)
    (hqM_pos : 0 < q_M) (hqM_le1 : q_M ≤ 1) (hεtot_nn : 0 ≤ ε_tot)
    (hk_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ))
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hqs_lo : 2 * Real.log (k : ℝ) - 1 / 100 ≤ q_M * ((n : ℝ) / (k : ℝ)))
    (hqs_hi : q_M * ((n : ℝ) / (k : ℝ)) / 2 - Real.log (k : ℝ) ≤ 1 / 100)
    (hs_lo : (10 : ℝ) ^ 6 ≤ (n : ℝ) / (k : ℝ))
    (hs_hi : (n : ℝ) / (k : ℝ) ≤ 10 * (Real.log (n : ℝ)) ^ 2)
    (hlogk_s : 1000 * Real.log (k : ℝ) ≤ (n : ℝ) / (k : ℝ))
    (hεtot_le : ε_tot ≤ 1 / 10000)
    (a b : Fin k → ℕ)
    (ha_eq : ∀ i : Fin k, |(a i : ℝ) - (n : ℝ) / (k : ℝ)| ≤ 1)
    (hb_eq : ∀ j : Fin k, |(b j : ℝ) - (n : ℝ) / (k : ℝ)| ≤ 1)
    (G : Fin k → Fin k → ℕ)
    (hG_match_row : ∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => 0 < G i j)).card ≤ 1)
    (hG_giant : ∀ i j : Fin k, 0 < G i j →
      (85 / 100 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ (G i j : ℝ) ∧ G i j ≤ a i ∧ G i j ≤ b j)
    (hαG_le : ((∑ i : Fin k, ∑ j : Fin k, G i j : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let r : ℕ := ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card
    let h_G : ℕ := ∑ i : Fin k, ∑ j : Fin k, G i j
    let logWG : ℝ :=
      (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ))
        + ∑ i : Fin k, ∑ j : Fin k,
            if 0 < G i j then
              (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ))
                - Real.log ((G i j).factorial : ℝ)
                + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
                - (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ))
                - (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
            else 0
    logWG ≤ -(35 / 100 : ℝ) * (r : ℝ) * s
    ∧ ((49 / 100 : ℝ) * (n : ℝ) ≤ (h_G : ℝ) → logWG ≤ -(20 / 100 : ℝ) * (n : ℝ)) := by
  intro s r h_G logWG
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  set E : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => 0 < G p.1 p.2)
  set α_G : ℝ := (h_G : ℝ) / (n : ℝ)
  have hαG_nn : 0 ≤ α_G := by dsimp only [α_G]; positivity
  have hhG_E : ∑ p ∈ E, (G p.1 p.2 : ℝ) = (h_G : ℝ) := by
    dsimp only [h_G]; push_cast; rw [← Fintype.sum_prod_type']
    refine Finset.sum_subset (Finset.subset_univ E) fun p _ hp => ?_
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hp; simp [hp]
  have hlogWG_step : logWG ≤ (1 - α_G) * (n : ℝ) * Real.log (1 - α_G) + (2 / 100 : ℝ) * (r : ℝ) * s := by
    have hsum_le :
        (∑ i : Fin k, ∑ j : Fin k,
            if 0 < G i j then
              (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((G i j).factorial : ℝ)
                + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
                - (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ)) - (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
            else 0)
        ≤ ∑ i : Fin k, ∑ j : Fin k, if 0 < G i j then -(G i j : ℝ) + (2 / 100 : ℝ) * s else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hpos
      · obtain ⟨hlo, hha, hhb⟩ := hG_giant i j hpos
        exact equitable_giant_bracket_le hn hk hkn hqM_pos hqM_le1 hεtot_nn hk_rpow hlogn hqs_lo hqs_hi
          hs_lo hs_hi hlogk_s hεtot_le (ha_eq i) (hb_eq j) hlo hha hhb
      · exact le_rfl
    have hsum_eq :
        (∑ i : Fin k, ∑ j : Fin k, if 0 < G i j then -(G i j : ℝ) + (2 / 100 : ℝ) * s else 0)
        = -(h_G : ℝ) + (2 / 100 : ℝ) * (r : ℝ) * s := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      change ∑ p ∈ E, (-(G p.1 p.2 : ℝ) + (2 / 100 : ℝ) * s) = _
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hhG_E, Finset.sum_const, nsmul_eq_mul]
      dsimp only [r]; ring
    have hg_eq : (n : ℝ) * gFun α_G = (h_G : ℝ) + (1 - α_G) * (n : ℝ) * Real.log (1 - α_G) := by
      unfold gFun; dsimp only [α_G]; field_simp [hn_pos.ne']
    dsimp only [logWG]; linarith only [hsum_le, hsum_eq, hg_eq]
  have hterm1 : (1 - α_G) * (n : ℝ) * Real.log (1 - α_G) ≤ -(462 / 1000 : ℝ) * (h_G : ℝ) := by
    have hsec := (alpha_G_secant_decoupling hαG_nn hαG_le).2.2
    have h1 := mul_le_mul_of_nonneg_left hsec hn_pos.le
    have hr1 : (n : ℝ) * ((1 - α_G) * Real.log (1 - α_G)) = (1 - α_G) * (n : ℝ) * Real.log (1 - α_G) := by ring
    have hr2 : (n : ℝ) * (-(462 / 1000 : ℝ) * α_G) = -(462 / 1000 : ℝ) * (h_G : ℝ) := by dsimp only [α_G]; field_simp [hn_pos.ne']
    linarith only [h1, hr1, hr2]
  have hhG_ge : (85 / 100 : ℝ) * (r : ℝ) * s ≤ (h_G : ℝ) := by
    rw [← hhG_E]
    calc (85 / 100 : ℝ) * (r : ℝ) * s = ∑ _p ∈ E, ((85 / 100 : ℝ) * s) := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [r]; ring
      _ ≤ ∑ p ∈ E, (G p.1 p.2 : ℝ) := Finset.sum_le_sum fun p hp => (hG_giant p.1 p.2 (Finset.mem_filter.mp hp).2).1
  refine ⟨?_, ?_⟩
  · have hrs_nn : 0 ≤ (r : ℝ) * s := mul_nonneg (Nat.cast_nonneg r) hs_pos.le
    nlinarith only [hlogWG_step, hterm1, hhG_ge, hrs_nn]
  · intro hhG49
    have hr_le_k : r ≤ k := by
      have hinj : Set.InjOn Prod.fst (E : Set (Fin k × Fin k)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
        have h2 : 0 < G p₁.1 p₂.2 := heq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
        exact Prod.ext heq (Finset.card_le_one.mp (hG_match_row p₁.1)
          p₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          p₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
      calc r = (E.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
        _ = k := Fintype.card_fin k
    have hrs_le_n : (r : ℝ) * s ≤ (n : ℝ) := by
      have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
      linarith only [mul_le_mul_of_nonneg_right (by exact_mod_cast hr_le_k : (r : ℝ) ≤ (k : ℝ)) hs_pos.le, hks]
    nlinarith only [hlogWG_step, hterm1, hhG49, hrs_le_n, hn_pos]

/-- **General G2 Margin for `T_η` Profiles at Arbitrary `C > 0` (`A(C) := max 9 (4.5 C + 1)`):**
Standalone reusable lemma (Wave 140A §2.8 B11) proving that whenever `q_M * log k ≤ C`,
`r ≥ max 9 (9 / 2 * C + 1) * k / log k`, and `a` satisfies the `L²` tame bound `≤ 2 k / q_M`,
the Region III G2 oversized-giant excess is still bounded by `(1 / 3) * u * r * s`, preserving the
exact `-0.128765` (`≤ -0.12 r s`) quadratic margin! -/
theorem regionIII_giant_weight_G2_AC {n k : ℕ} {C q_M : ℝ}
    (hC_pos : 0 < C) (hqM_pos : 0 < q_M) (hk2 : 2 ≤ k)
    (hq_logk : q_M * Real.log (k : ℝ) ≤ C)
    (a : Fin k → ℕ)
    (ha_l2 : ∑ i : Fin k, ((a i : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 ≤ 2 * (k : ℝ) / q_M)
    (G : Fin k → Fin k → ℕ)
    (hG_match_row : ∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => 0 < G i j)).card ≤ 1)
    (hG_le_a : ∀ i j : Fin k, 0 < G i j → G i j ≤ a i)
    (hr_big : max 9 ((9 / 2 : ℝ) * C + 1) * (k : ℝ) / Real.log (k : ℝ)
      ≤ (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card : ℝ)) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let E : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => 0 < G p.1 p.2)
    let E_pos : Finset (Fin k × Fin k) := E.filter (fun p => s < (G p.1 p.2 : ℝ))
    let r : ℕ := E.card
    let u : ℝ := Real.sqrt ((E_pos.card : ℝ) / (r : ℝ))
    (q_M * s / 2) * (∑ p ∈ E_pos, ((G p.1 p.2 : ℝ) - s)) ≤ (1 / 3 : ℝ) * u * (r : ℝ) * s
    ∧ -(462 / 1000 : ℝ) * (85 / 100 + 15 / 100 * u ^ 2) + (1 / 3 : ℝ) * u ≤ -(12 / 100 : ℝ) := by
  intro s E E_pos r u
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  set A_C : ℝ := max 9 ((9 / 2 : ℝ) * C + 1)
  have hAC_ge : (9 / 2 : ℝ) * C ≤ A_C := le_trans (by linarith) (le_max_right _ _)
  have hAC_pos : 0 < A_C := lt_of_lt_of_le (by positivity) hAC_ge
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_big
  have hEpos_le : (E_pos.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ E)
  have hθ0 : 0 ≤ (E_pos.card : ℝ) / (r : ℝ) := div_nonneg (Nat.cast_nonneg _) hr_pos.le
  have hθ1 : (E_pos.card : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hEpos_le
  have hu1 : u ≤ 1 := by dsimp only [u]; rw [Real.sqrt_le_one]; exact hθ1
  have hu2 : u ^ 2 = (E_pos.card : ℝ) / (r : ℝ) := Real.sq_sqrt hθ0
  have hcs_Epos : ∑ p ∈ E_pos, ((G p.1 p.2 : ℝ) - s) ≤ Real.sqrt ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M)) := by
    have hinj : Set.InjOn Prod.fst (E_pos : Set (Fin k × Fin k)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hg1 : 0 < G p₁.1 p₁.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1).2
      have hg2 : 0 < G p₁.1 p₂.2 := heq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1).2
      exact Prod.ext heq (Finset.card_le_one.mp (hG_match_row p₁.1)
        p₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1⟩) p₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg2⟩))
    set I_pos : Finset (Fin k) := E_pos.image Prod.fst
    have hsum_le_I : ∑ p ∈ E_pos, ((G p.1 p.2 : ℝ) - s) ≤ ∑ i ∈ I_pos, ((a i : ℝ) - s) := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_le_sum fun p hp => by
        have h1 : (G p.1 p.2 : ℝ) ≤ (a p.1 : ℝ) := by exact_mod_cast hG_le_a p.1 p.2 (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        linarith only [h1]
    have hcs := region_III_multigiant_cauchy_schwarz hqM_pos (fun i => (a i : ℝ) - s) I_pos ha_l2
    rw [Finset.card_image_of_injOn hinj] at hcs
    exact le_trans hsum_le_I hcs
  have hqk : 9 * q_M * (k : ℝ) ≤ 2 * (r : ℝ) := by
    have h1 : A_C * (k : ℝ) ≤ (r : ℝ) * Real.log (k : ℝ) := (div_le_iff₀ hlogk_pos).mp hr_big
    have h2 := mul_le_mul_of_nonneg_left h1 hqM_pos.le
    have h3 : q_M * ((r : ℝ) * Real.log (k : ℝ)) ≤ (r : ℝ) * C := by
      rw [show q_M * ((r : ℝ) * Real.log (k : ℝ)) = (r : ℝ) * (q_M * Real.log (k : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hq_logk hr_pos.le
    have h4 : (9 / 2 : ℝ) * C * (q_M * (k : ℝ)) ≤ (r : ℝ) * C := by
      have h4a : (9 / 2 : ℝ) * C * (q_M * (k : ℝ)) ≤ A_C * (q_M * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hAC_ge (by positivity)
      linarith only [h4a, h2, h3, show q_M * (A_C * (k : ℝ)) = A_C * (q_M * (k : ℝ)) by ring]
    nlinarith only [h4, hC_pos]
  constructor
  · have hsq : ((q_M / 2) * Real.sqrt ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M))) ^ 2 ≤ ((1 / 3 : ℝ) * u * (r : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, hu2]
      have hr1 : (q_M / 2) ^ 2 * ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M)) = (E_pos.card : ℝ) * (q_M * (k : ℝ) / 2) := by
        field_simp [hqM_pos.ne']
      have hr2 : (1 / 3 : ℝ) ^ 2 * ((E_pos.card : ℝ) / (r : ℝ)) * (r : ℝ) ^ 2 = (E_pos.card : ℝ) * ((r : ℝ) / 9) := by
        field_simp [hr_pos.ne']; ring
      rw [hr1, hr2]; exact mul_le_mul_of_nonneg_left (by linarith only [hqk]) (Nat.cast_nonneg _)
    have hlin : (q_M / 2) * Real.sqrt ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M)) ≤ (1 / 3 : ℝ) * u * (r : ℝ) := by
      nlinarith only [hsq, show 0 ≤ (q_M / 2) * Real.sqrt ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M)) by positivity,
        show 0 ≤ (1 / 3 : ℝ) * u * (r : ℝ) by positivity]
    have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
    have h1 := mul_le_mul_of_nonneg_left hcs_Epos (show 0 ≤ q_M * s / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hlin hs_nn
    linarith only [h1, h2, show q_M * s / 2 * Real.sqrt ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M)) = (q_M / 2) * Real.sqrt ((E_pos.card : ℝ) * (2 * (k : ℝ) / q_M)) * s by ring]
  · have hdiff : (1 - u) * (1 / 3 - (693 / 10000 : ℝ) * (1 + u)) ≥ 0 :=
      mul_nonneg (by linarith only [hu1]) (by linarith only [hu1])
    linarith only [hdiff]

private lemma exists_coloring_of_profile_eq {m k : ℕ} (d : Fin k → ℕ) (hd : ∑ c : Fin k, d c = m) :
    ∃ ρ : Fin m → Fin k, ∀ c : Fin k, (colorClassFinset ρ c).card = d c := by
  have hmul := card_maps_with_profile_mul_prod_factorial d hd
  have hpos : 0 < ((Finset.univ : Finset (Fin m → Fin k)).filter
      (fun ρ => ∀ c : Fin k, (colorClassFinset ρ c).card = d c)).card := by
    by_contra h0
    have heq : ((Finset.univ : Finset (Fin m → Fin k)).filter
        (fun ρ => ∀ c : Fin k, (colorClassFinset ρ c).card = d c)).card = 0 := by omega
    rw [heq, zero_mul] at hmul; exact (Nat.factorial_pos m).ne hmul
  rcases Finset.card_pos.mp hpos with ⟨ρ, hρ⟩
  exact ⟨ρ, (Finset.mem_filter.mp hρ).2⟩

set_option maxHeartbeats 1200000 in
/-- **Dense-Band Equitable Region III Profile-Average Bound (`≤ n^{-1/20}`) for Arbitrary `C ≥ 2`:**
Combines `perm_heavy_skeleton_decomp`, `regionIII_secant_decoupling`, `regionIII_medium_sum_le`,
`equitable_residual_half_bound_C`, `equitable_residual_large_bound_C`, and `equitable_giant_weight_le`. -/
theorem equitable_regionIII_profile_avg_dense_C {C : ℝ} (hC2 : 2 ≤ C)
    {n M k s_max : ℕ}
    (hn : 10000 ≤ n) (hk : 10 ^ 94 ≤ k) (hkn : k ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hs_max : 1 ≤ s_max)
    (hk_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ))
    (hs_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ))
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 6 * C ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ C / Real.log (n : ℝ))
    (hpM_s2 : ((M : ℝ) / (n.choose 2 : ℝ)) * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 4000)
    (hqs_lo : 2 * Real.log (k : ℝ) - 1 / 100 ≤ (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (hqs_ub : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) + 1 / 100)
    (hsmax_le : (s_max : ℝ) ≤ (11 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)))
    (hs_lo : (10 : ℝ) ^ 6 ≤ (n : ℝ) / (k : ℝ))
    (hs_hi : (n : ℝ) / (k : ℝ) ≤ 10 * (Real.log (n : ℝ)) ^ 2)
    (hlogk_s : 1000 * Real.log (k : ℝ) ≤ (n : ℝ) / (k : ℝ))
    (σ τ₀ : Fin n → Fin k)
    (hσ_eq : ∀ i : Fin k, |((colorClassFinset σ i).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ 1)
    (hτ_eq : ∀ j : Fin k, |((colorClassFinset τ₀ j).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ 1)
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max) :
    let b : Fin k → ℕ := fun j => (colorClassFinset τ₀ j).card
    (∑ τ ∈ mapsWithProfile (n := n) b,
        if isRegionIII 3 (1 / 4 : ℝ) σ τ then
          gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
            / (gnmProb n M (fun G => isProperMap G σ) * gnmProb n M (fun G => isProperMap G τ))
        else 0) / ((mapsWithProfile (n := n) b).card : ℝ)
      ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  intro b
  set N : ℕ := n.choose 2
  set F₁ : ℕ := (monoEdges σ).card
  set F₂ : ℕ := (monoEdges τ₀).card
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set a : Fin k → ℕ := fun i => (colorClassFinset σ i).card
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlognC2 : (10 : ℝ) ^ 6 * C ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ) :=
    le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
  have hC_div_log : C / Real.log (n : ℝ) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [div_le_div_iff₀ hlogn_pos (by positivity)]
    have hC1 : C ≤ C ^ 2 := by nlinarith only [hC2]
    nlinarith only [hlognC2, hC1]
  have hpM_pos : 0 < p_M := div_pos (by positivity) (by exact_mod_cast (show 0 < N from Nat.choose_pos (by omega)))
  have hpM_sm : p_M ≤ 1 / (10 : ℝ) ^ 6 := le_trans hpM_hi hC_div_log
  have hqM_pos : 0 < q_M := by
    dsimp only [q_M]
    have : Real.log (1 - p_M) < 0 := Real.log_neg (by linarith only [hpM_sm]) (by linarith only [hpM_pos])
    linarith only [this]
  have hqM_le1 : q_M ≤ 1 := by
    dsimp only [q_M]; have h := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm])
    nlinarith only [h, hpM_sm, hpM_pos]
  have ha_pos : ∀ i : Fin k, 1 ≤ a i := fun i => by
    have h1 : (9 / 10 : ℝ) * s ≤ (a i : ℝ) := by linarith only [(abs_le.mp (hσ_eq i)).1, hs_lo]
    exact_mod_cast (by linarith only [h1, hs_lo] : (1 : ℝ) ≤ (a i : ℝ))
  have hb_pos : ∀ j : Fin k, 1 ≤ b j := fun j => by
    have h1 : (9 / 10 : ℝ) * s ≤ (b j : ℝ) := by linarith only [(abs_le.mp (hτ_eq j)).1, hs_lo]
    exact_mod_cast (by linarith only [h1, hs_lo] : (1 : ℝ) ≤ (b j : ℝ))
  have hF_le_N8 : ∀ ρ : Fin n → Fin k, (∀ c, (colorClassFinset ρ c).card ≤ s_max) →
      ((monoEdges ρ).card : ℝ) ≤ (N : ℝ) / 8 := fun ρ hρ => by
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
      dsimp only [N]; rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    rw [card_monoEdges ρ]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset ρ c).card.choose 2 : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := by
      have ha : ∑ c : Fin k, ((colorClassFinset ρ c).card.choose 2 : ℝ) ≤ ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) * (s_max : ℝ) / 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]; have hc : ((colorClassFinset ρ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ c
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset ρ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ
      rw [← Finset.sum_div, ← Finset.sum_mul, htot] at ha; exact ha
    have hsmax_n : (s_max : ℝ) ≤ (n : ℝ) / 100 := by
      have h84 : (100 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) := le_trans (by norm_num) (le_trans hn04 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hs_rpow, h84, hmul, Real.rpow_pos_of_pos hn_pos (16 / 100 : ℝ)]
    nlinarith only [h1, hsmax_n, hN_ge, hn_pos]
  -- Convert to `Equiv.Perm (Fin n)` average and stratify by `heavySkeleton`:
  have hτ₀_mem : τ₀ ∈ mapsWithProfile (n := n) b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  rw [avg_mapsWithProfile_eq_avg_perm b τ₀ hτ₀_mem]
  have hrew_perm :
      (∑ π : Equiv.Perm (Fin n),
          if isRegionIII 3 (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) then
            gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G (fun v => τ₀ (π v)))
              / (gnmProb n M (fun G => isProperMap G σ) * gnmProb n M (fun G => isProperMap G (fun v => τ₀ (π v))))
          else 0)
        = ∑ π : Equiv.Perm (Fin n),
            if isRegionIII 3 (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) then
              hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
            else 0 := by
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs
    · have hprof_π : ∀ j : Fin k, (colorClassFinset (fun v => τ₀ (π v)) j).card = b j := fun j => by
        dsimp only [b]; unfold colorClassFinset
        refine Finset.card_bij (fun v _ => π v) (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ _ _ h => π.injective h)
          (fun w hw => ⟨π.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, π.apply_symm_apply w⟩)
      have hFτ_eq : (monoEdges (fun v => τ₀ (π v))).card = F₂ := by
        dsimp only [F₂]; rw [card_monoEdges, card_monoEdges]; exact Finset.sum_congr rfl fun j _ => by rw [hprof_π j]
      have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N from Nat.choose_pos (by omega))
        have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
      have hF_sum : F₁ + F₂ ≤ N := by exact_mod_cast (show ((F₁ + F₂ : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_le_N8 σ hσ_max, hF_le_N8 τ₀ hτ_max, (Nat.cast_nonneg N : (0 : ℝ) ≤ _)])
      have hm1 : M ≤ N - F₁ := by
        have hnat : F₁ + M ≤ N := by exact_mod_cast (show ((F₁ + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_le_N8 σ hσ_max, hM_N8, (Nat.cast_nonneg N : (0 : ℝ) ≤ _)])
        omega
      have hm2 : M ≤ N - F₂ := by
        have hnat : F₂ + M ≤ N := by exact_mod_cast (show ((F₂ + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_le_N8 τ₀ hτ_max, hM_N8, (Nat.cast_nonneg N : (0 : ℝ) ≤ _)])
        omega
      rw [gnmProb_isProperMap_and_div_eq_hypergeomOverlapRatio σ (fun v => τ₀ (π v))
        (by dsimp only [F₁, F₂] at hF_sum; rw [hFτ_eq]; exact hF_sum) (by dsimp only [F₁] at hm1; exact hm1) (by dsimp only [F₂] at hm2; rw [hFτ_eq]; exact hm2), hFτ_eq]
    · rfl
  rw [hrew_perm]
  let R3Perms : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π => isRegionIII 3 (1 / 4 : ℝ) σ (fun v => τ₀ (π v))
  let ValidSkel : Finset (Fin k → Fin k → ℕ) := R3Perms.image fun π => heavySkeleton σ (fun v => τ₀ (π v))
  have hstrat :
      (∑ π : Equiv.Perm (Fin n),
          if isRegionIII 3 (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) then
            hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
          else 0) / (n.factorial : ℝ)
        ≤ ∑ H ∈ ValidSkel,
            (∑ π : Equiv.Perm (Fin n),
                if heavySkeleton σ (fun v => τ₀ (π v)) = H then
                  hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
                else 0) / (n.factorial : ℝ) := by
    rw [← Finset.sum_div, ← Finset.sum_filter]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π => heavySkeleton σ (fun v => τ₀ (π v))) (t := ValidSkel) (fun π hπ => Finset.mem_image.mpr ⟨π, hπ, rfl⟩)]
    refine Finset.sum_le_sum fun H _ => ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun π hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩) fun π _ _ => by unfold hypergeomOverlapRatio; positivity
  refine le_trans hstrat ?_
  let giantOf : (Fin k → Fin k → ℕ) → (Fin k → Fin k → ℕ) := fun H i j => if (85 / 100 : ℝ) * s ≤ (H i j : ℝ) then H i j else 0
  let medOf : (Fin k → Fin k → ℕ) → (Fin k → Fin k → ℕ) := fun H i j => if (H i j : ℝ) < (85 / 100 : ℝ) * s then H i j else 0
  set m₂ : ℕ := Nat.floor ((85 / 100 : ℝ) * s)
  set ε_tot : ℝ := 1 / 10000
  have hεtot_le : ε_tot ≤ 1 / 100 := by dsimp only [ε_tot]; norm_num
  let w_cell : Fin k → Fin k → ℕ → ℝ := fun i j m =>
    (((a i : ℝ) * (b j : ℝ) / (n : ℝ)) * Real.exp ε_tot) ^ m / (m.factorial : ℝ) * Real.exp (q_M * (m.choose 2 : ℝ))
  let M_wt : (Fin k → Fin k → ℕ) → ℝ := fun Hm =>
    ∏ i : Fin k, ∏ j : Fin k, if Hm i j = 0 then (1 : ℝ) else Real.exp (4 * (Hm i j : ℝ)) * w_cell i j (Hm i j)
  have hH_props : ∀ H ∈ ValidSkel,
      (∀ i j : Fin k, H i j = 0 ∨ 3 ≤ H i j) ∧ (∃ i j : Fin k, 3 ≤ H i j) ∧
      (∀ i : Fin k, ∑ j : Fin k, H i j ≤ a i) ∧ (∀ j : Fin k, ∑ i : Fin k, H i j ≤ b j) ∧
      (∀ i j : Fin k, H i j = giantOf H i j + medOf H i j) ∧
      (∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => 0 < giantOf H i j)).card ≤ 1) ∧
      (∀ j : Fin k, (Finset.univ.filter (fun i : Fin k => 0 < giantOf H i j)).card ≤ 1) ∧
      (((∑ i : Fin k, ∑ j : Fin k, giantOf H i j : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4) ∧
      (∀ i j : Fin k, medOf H i j = 0 ∨ medOf H i j ∈ Finset.Icc 3 m₂) := by
    intro H hH; rcases Finset.mem_image.mp hH with ⟨π, hπ, rfl⟩
    have hR3 : isRegionIII 3 (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) := (Finset.mem_filter.mp hπ).2
    have htrich : ∀ i j, heavySkeleton σ (fun v => τ₀ (π v)) i j = 0 ∨ 3 ≤ heavySkeleton σ (fun v => τ₀ (π v)) i j := fun i j => by
      unfold heavySkeleton; split_ifs with h3; right; exact h3; left; rfl
    have hne : ∃ i j, 3 ≤ heavySkeleton σ (fun v => τ₀ (π v)) i j := by
      have hnotI := hR3.1; unfold isRegionI at hnotI; push Not at hnotI
      rcases hnotI with ⟨i, j, hij⟩; exact ⟨i, j, by unfold heavySkeleton; simp only [hij, ↓reduceIte]⟩
    have hrow : ∀ i, ∑ j : Fin k, heavySkeleton σ (fun v => τ₀ (π v)) i j ≤ a i := fun i =>
      le_trans (Finset.sum_le_sum fun j _ => by unfold heavySkeleton; split_ifs <;> omega) (le_of_eq (sum_overlapMatrix_col σ (fun v => τ₀ (π v)) i))
    have hcol : ∀ j, ∑ i : Fin k, heavySkeleton σ (fun v => τ₀ (π v)) i j ≤ b j := fun j =>
      le_trans (Finset.sum_le_sum fun i _ => by unfold heavySkeleton; split_ifs; exact le_rfl; exact Nat.zero_le _) (le_of_eq (by
        rw [sum_overlapMatrix_row]; dsimp only [b]; unfold colorClassFinset
        exact Finset.card_bij (fun v _ => π v) (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ _ _ h => π.injective h)
          (fun w hw => ⟨π.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, π.apply_symm_apply w⟩)))
    have hadd : ∀ i j, heavySkeleton σ (fun v => τ₀ (π v)) i j = giantOf (heavySkeleton σ (fun v => τ₀ (π v))) i j + medOf (heavySkeleton σ (fun v => τ₀ (π v))) i j := fun i j => by
      dsimp only [giantOf, medOf]
      by_cases hge : (85 / 100 : ℝ) * s ≤ (heavySkeleton σ (fun v => τ₀ (π v)) i j : ℝ)
      · simp only [hge, not_lt.mpr hge, ↓reduceIte, add_zero]
      · simp only [hge, not_le.mp hge, ↓reduceIte, zero_add]
    have hmrow : ∀ i, (Finset.univ.filter (fun j : Fin k => 0 < giantOf (heavySkeleton σ (fun v => τ₀ (π v))) i j)).card ≤ 1 := fun i =>
      Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => by
        by_contra hne_j
        have h1 : (85 / 100 : ℝ) * s ≤ (heavySkeleton σ (fun v => τ₀ (π v)) i j₁ : ℝ) := by
          have hp := (Finset.mem_filter.mp hj₁).2; dsimp only [giantOf] at hp; split_ifs at hp with hge; exact hge; omega
        have h2 : (85 / 100 : ℝ) * s ≤ (heavySkeleton σ (fun v => τ₀ (π v)) i j₂ : ℝ) := by
          have hp := (Finset.mem_filter.mp hj₂).2; dsimp only [giantOf] at hp; split_ifs at hp with hge; exact hge; omega
        have hsum2 : heavySkeleton σ (fun v => τ₀ (π v)) i j₁ + heavySkeleton σ (fun v => τ₀ (π v)) i j₂ ≤ a i :=
          le_trans (by rw [← Finset.sum_pair hne_j]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) (hrow i)
        have ha_ub : (a i : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp (hσ_eq i)).2, hs_lo]
        have hsum2R : (heavySkeleton σ (fun v => τ₀ (π v)) i j₁ : ℝ) + (heavySkeleton σ (fun v => τ₀ (π v)) i j₂ : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hsum2
        linarith only [h1, h2, hsum2R, ha_ub, hs_pos]
    have hmcol : ∀ j, (Finset.univ.filter (fun i : Fin k => 0 < giantOf (heavySkeleton σ (fun v => τ₀ (π v))) i j)).card ≤ 1 := fun j =>
      Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => by
        by_contra hne_i
        have h1 : (85 / 100 : ℝ) * s ≤ (heavySkeleton σ (fun v => τ₀ (π v)) i₁ j : ℝ) := by
          have hp := (Finset.mem_filter.mp hi₁).2; dsimp only [giantOf] at hp; split_ifs at hp with hge; exact hge; omega
        have h2 : (85 / 100 : ℝ) * s ≤ (heavySkeleton σ (fun v => τ₀ (π v)) i₂ j : ℝ) := by
          have hp := (Finset.mem_filter.mp hi₂).2; dsimp only [giantOf] at hp; split_ifs at hp with hge; exact hge; omega
        have hsum2 : heavySkeleton σ (fun v => τ₀ (π v)) i₁ j + heavySkeleton σ (fun v => τ₀ (π v)) i₂ j ≤ b j :=
          le_trans (by rw [← Finset.sum_pair (f := fun i => heavySkeleton σ (fun v => τ₀ (π v)) i j) hne_i]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) (hcol j)
        have hb_ub : (b j : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp (hτ_eq j)).2, hs_lo]
        have hsum2R : (heavySkeleton σ (fun v => τ₀ (π v)) i₁ j : ℝ) + (heavySkeleton σ (fun v => τ₀ (π v)) i₂ j : ℝ) ≤ (b j : ℝ) := by exact_mod_cast hsum2
        linarith only [h1, h2, hsum2R, hb_ub, hs_pos]
    have hαG : ((∑ i : Fin k, ∑ j : Fin k, giantOf (heavySkeleton σ (fun v => τ₀ (π v))) i j : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4 := by
      let G0 := giantOf (heavySkeleton σ (fun v => τ₀ (π v)))
      let U_m : Finset (Fin k) := Finset.univ.filter fun i => ∃ j, 0 < G0 i j
      let V_m : Finset (Fin k) := Finset.univ.filter fun j => ∃ i, 0 < G0 i j
      choose f_m hf_m using (fun i (hi : i ∈ U_m) => (Finset.mem_filter.mp hi).2)
      have hf_mem : ∀ i (hi : i ∈ U_m), f_m i hi ∈ V_m := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hf_m i hi⟩⟩
      have hf_inj : ∀ i₁ (h₁ : i₁ ∈ U_m) i₂ (h₂ : i₂ ∈ U_m), f_m i₁ h₁ = f_m i₂ h₂ → i₁ = i₂ := fun i₁ h₁ i₂ h₂ heq =>
        Finset.card_le_one.mp (hmcol (f_m i₁ h₁)) i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_m i₁ h₁⟩)
          i₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hf_m i₂ h₂⟩)
      have hbij_UV : U_m.card = V_m.card :=
        Finset.card_bij (fun i hi => f_m i hi) hf_mem hf_inj fun j hj => by
          rcases (Finset.mem_filter.mp hj).2 with ⟨i, hij⟩
          have hi : i ∈ U_m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hij⟩⟩
          exact ⟨i, hi, Finset.card_le_one.mp (hmrow i) (f_m i hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_m i hi⟩) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩
      let e_rest : {i : Fin k // i ∈ U_mᶜ} ≃ {j : Fin k // j ∈ V_mᶜ} :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl, hbij_UV])
      let ρ_fun : Fin k → Fin k := fun i => if hi : i ∈ U_m then f_m i hi else (e_rest ⟨i, Finset.mem_compl.mpr hi⟩).1
      have hρ_inj : Function.Injective ρ_fun := fun i₁ i₂ heq => by
        dsimp only [ρ_fun] at heq
        by_cases h1 : i₁ ∈ U_m <;> by_cases h2 : i₂ ∈ U_m
        · simp only [h1, h2, ↓reduceDIte] at heq; exact hf_inj i₁ h1 i₂ h2 heq
        · simp only [h1, h2, ↓reduceDIte] at heq; exact ((Finset.mem_compl.mp (e_rest ⟨i₂, Finset.mem_compl.mpr h2⟩).2) (heq ▸ hf_mem i₁ h1)).elim
        · simp only [h1, h2, ↓reduceDIte] at heq; exact ((Finset.mem_compl.mp (e_rest ⟨i₁, Finset.mem_compl.mpr h1⟩).2) (heq.symm ▸ hf_mem i₂ h2)).elim
        · simp only [h1, h2, ↓reduceDIte] at heq; exact congrArg Subtype.val (e_rest.injective (Subtype.ext heq))
      let ρ : Equiv.Perm (Fin k) := Equiv.ofBijective ρ_fun ((Finite.injective_iff_bijective).mp hρ_inj)
      have hdiag_ge : ∑ i : Fin k, ∑ j : Fin k, G0 i j ≤ ∑ i : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i (ρ i) :=
        Finset.sum_le_sum fun i _ => by
          by_cases hi : i ∈ U_m
          · have hsing : ∑ j : Fin k, G0 i j = G0 i (f_m i hi) :=
              Finset.sum_eq_single (f_m i hi) (fun j _ hne => by
                by_contra hpos; exact hne (Finset.card_le_one.mp (hmrow i) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hpos⟩) (f_m i hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_m i hi⟩)))
                (fun h => (h (Finset.mem_univ _)).elim)
            rw [hsing, show ρ i = f_m i hi by change ρ_fun i = _; simp [ρ_fun, hi]]
            dsimp only [G0, giantOf, heavySkeleton]; split_ifs <;> omega
          · rw [Finset.sum_eq_zero fun j _ => by by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, Nat.pos_of_ne_zero hne⟩⟩)]
            exact Nat.zero_le _
      have hnotII := hR3.2; unfold isRegionII at hnotII; push Not at hnotII
      have hmov_gt := hnotII ρ; unfold movedVertices at hmov_gt
      rw [Nat.cast_sub (sum_overlapMatrix_perm_le_n σ (fun v => τ₀ (π v)) ρ)] at hmov_gt
      have hdiagR : ((∑ i : Fin k, ∑ j : Fin k, G0 i j : ℕ) : ℝ) ≤ ((∑ i : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i (ρ i) : ℕ) : ℝ) := by exact_mod_cast hdiag_ge
      rw [div_le_iff₀ hn_pos]; linarith only [hmov_gt, hdiagR]
    have hmed_Icc : ∀ i j, medOf (heavySkeleton σ (fun v => τ₀ (π v))) i j = 0 ∨ medOf (heavySkeleton σ (fun v => τ₀ (π v))) i j ∈ Finset.Icc 3 m₂ := fun i j => by
      dsimp only [medOf]
      by_cases hlt : (heavySkeleton σ (fun v => τ₀ (π v)) i j : ℝ) < (85 / 100 : ℝ) * s
      · simp only [hlt, ↓reduceIte]; rcases htrich i j with h0 | h3; exact Or.inl h0; exact Or.inr (Finset.mem_Icc.mpr ⟨h3, Nat.le_floor hlt.le⟩)
      · simp only [hlt, ↓reduceIte, true_or]
    exact ⟨htrich, hne, hrow, hcol, hadd, hmrow, hmcol, hαG, hmed_Icc⟩
  have hskel_bound : ∀ H ∈ ValidSkel,
      let G := giantOf H
      let Hm := medOf H
      let h_G : ℕ := ∑ i : Fin k, ∑ j : Fin k, G i j
      let h_med : ℕ := ∑ i : Fin k, ∑ j : Fin k, Hm i j
      let r : ℕ := ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card
      (∑ π : Equiv.Perm (Fin n),
          if heavySkeleton σ (fun v => τ₀ (π v)) = H then
            hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
          else 0) / (n.factorial : ℝ)
        ≤ (if r = 0 then
              if 2 * (h_G + h_med) ≤ n then 3 * M_wt Hm
              else 3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) * M_wt Hm
            else
              3 * Real.exp (-(10 / 100 : ℝ) * (r : ℝ) * s) * M_wt Hm) := by
    intro H hH G Hm h_G h_med r
    obtain ⟨htrich, _, hrow, hcol, hadd, hmrow, hmcol, hαG, _⟩ := hH_props H hH
    set h : ℕ := ∑ i : Fin k, ∑ j : Fin k, H i j
    have hh_eq : h = h_G + h_med := by
      dsimp only [h, h_G, h_med]
      calc _ = ∑ i : Fin k, ∑ j : Fin k, (G i j + Hm i j) := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hadd i j
        _ = _ := by simp_rw [Finset.sum_add_distrib]
    have hh_le_n : h ≤ n := le_trans (Finset.sum_le_sum fun i _ => hrow i) (le_of_eq (sum_card_colorClassFinset σ))
    have hsum_a' : ∑ i : Fin k, (a i - ∑ j : Fin k, H i j) = n - h := by
      have h1 : ∑ i : Fin k, (a i - ∑ j : Fin k, H i j) + ∑ i : Fin k, ∑ j : Fin k, H i j = ∑ i : Fin k, a i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hrow i)
      have h2 : ∑ i : Fin k, a i = n := sum_card_colorClassFinset σ
      have hh : ∑ i : Fin k, ∑ j : Fin k, H i j = h := rfl
      omega
    have hsum_b' : ∑ j : Fin k, (b j - ∑ i : Fin k, H i j) = n - h := by
      have h1 : ∑ j : Fin k, (b j - ∑ i : Fin k, H i j) + ∑ j : Fin k, ∑ i : Fin k, H i j = ∑ j : Fin k, b j := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hcol j)
      have h2 : ∑ j : Fin k, b j = n := sum_card_colorClassFinset τ₀
      have h3 : ∑ j : Fin k, ∑ i : Fin k, H i j = h := by rw [Finset.sum_comm]
      omega
    obtain ⟨σ', hσ'⟩ := exists_coloring_of_profile_eq (fun i => a i - ∑ j : Fin k, H i j) hsum_a'
    obtain ⟨τ', hτ'⟩ := exists_coloring_of_profile_eq (fun j => b j - ∑ i : Fin k, H i j) hsum_b'
    have hdec := perm_heavy_skeleton_decomp σ τ₀ H htrich hrow hcol σ' τ' hσ' hτ'
      (fun c => hypergeomOverlapRatio N M F₁ F₂ c) (fun _ => by unfold hypergeomOverlapRatio; positivity)
    dsimp only at hdec
    set P_ex : ℝ := (((n - h).factorial : ℝ) / (n.factorial : ℝ))
      * (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ)))
      * (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ)))
      * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ))
    have hPex_pos : 0 < P_ex := by
      dsimp only [P_ex]
      exact mul_pos (mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
        (Finset.prod_pos fun i _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
        (Finset.prod_pos fun j _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
        (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    have hlog_Pex : Real.log P_ex
        ≤ (∑ i : Fin k, ∑ j : Fin k, ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)))
          + (n : ℝ) * gFun ((h : ℝ) / (n : ℝ))
          - ∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, H i j : ℕ) : ℝ) / (a i : ℝ))
          - ∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, H i j : ℕ) : ℝ) / (b j : ℝ))
          + (1 / 15000 : ℝ) * (h : ℝ) := by
      have hPex_rew : P_ex
          = (1 / ((n.factorial : ℝ) / (((n - h).factorial : ℝ) * (n : ℝ) ^ h)))
            * (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)))
            * (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)))
            * (∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ)) := by
        have hpow_a : ∏ i : Fin k, ∏ j : Fin k, (a i : ℝ) ^ (H i j) = ∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j) :=
          Finset.prod_congr rfl fun i _ => Finset.prod_pow_eq_pow_sum Finset.univ (fun j => H i j) (a i : ℝ)
        have hpow_b : ∏ i : Fin k, ∏ j : Fin k, (b j : ℝ) ^ (H i j) = ∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j) := by
          rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum Finset.univ (fun i => H i j) (b j : ℝ)
        have hpow_n : ∏ i : Fin k, ∏ j : Fin k, (n : ℝ) ^ (H i j) = (n : ℝ) ^ h := by
          dsimp only [h]
          calc _ = ∏ i : Fin k, (n : ℝ) ^ (∑ j : Fin k, H i j) := Finset.prod_congr rfl fun i _ => Finset.prod_pow_eq_pow_sum Finset.univ (fun j => H i j) (n : ℝ)
            _ = _ := Finset.prod_pow_eq_pow_sum Finset.univ (fun i => ∑ j : Fin k, H i j) (n : ℝ)
        have hprod4 : ∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ)
            = ((∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j)) * (∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j)) / (n : ℝ) ^ h)
                * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ)) := by
          simp_rw [div_pow, mul_pow, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
          rw [hpow_a, hpow_b, hpow_n]; simp only [Finset.prod_const_one]; ring
        have hprod2 : ∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j))
            = (∏ i : Fin k, ((a i).factorial : ℝ) / ((a i - ∑ j : Fin k, H i j).factorial : ℝ)) / (∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j)) := by
          simp_rw [← div_div, Finset.prod_div_distrib]
        have hprod3 : ∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j))
            = (∏ j : Fin k, ((b j).factorial : ℝ) / ((b j - ∑ i : Fin k, H i j).factorial : ℝ)) / (∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j)) := by
          simp_rw [← div_div, Finset.prod_div_distrib]
        rw [hprod2, hprod3, hprod4]
        have hpa : (∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j)) ≠ 0 := (Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (ha_pos i)) _).ne'
        have hpb : (∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j)) ≠ 0 := (Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.mpr (hb_pos j)) _).ne'
        dsimp only [P_ex]; field_simp [hpa, hpb, (pow_pos hn_pos h).ne', (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne', (Nat.cast_pos.mpr (Nat.factorial_pos (n - h))).ne']
      have hp1_pos : (0 : ℝ) < 1 / ((n.factorial : ℝ) / (((n - h).factorial : ℝ) * (n : ℝ) ^ h)) :=
        one_div_pos.mpr (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hn_pos h)))
      have hp2_pos : (0 : ℝ) < ∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)) :=
        Finset.prod_pos fun i _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (ha_pos i)) _))
      have hp3_pos : (0 : ℝ) < ∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)) :=
        Finset.prod_pos fun j _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (hb_pos j)) _))
      have hp4_pos : (0 : ℝ) < ∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ) :=
        Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => div_pos (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
      rw [hPex_rew, Real.log_mul (mul_pos (mul_pos hp1_pos hp2_pos) hp3_pos).ne' hp4_pos.ne',
        Real.log_mul (mul_pos hp1_pos hp2_pos).ne' hp3_pos.ne', Real.log_mul hp1_pos.ne' hp2_pos.ne', one_div, Real.log_inv]
      rw [Real.log_prod fun i _ => (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (ha_pos i)) _))).ne',
        Real.log_prod fun j _ => (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (hb_pos j)) _))).ne',
        Real.log_prod fun i _ => (Finset.prod_pos fun j _ => div_pos (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne']
      have hlog_p4 : ∑ i : Fin k, Real.log (∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ))
          = ∑ i : Fin k, ∑ j : Fin k, ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)) :=
        Finset.sum_congr rfl fun i _ => by
          rw [Real.log_prod fun j _ => (div_pos (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne']
          exact Finset.sum_congr rfl fun j _ => by
            rw [Real.log_div (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _).ne' (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne', Real.log_pow]
      rw [hlog_p4]
      have hden_ge := log_falling_div_pow_ge_neg_g (by omega : 1 ≤ n) hh_le_n
      have herr_coef : ∀ x : ℕ, (9 / 10 : ℝ) * s ≤ (x : ℝ) → (x : ℝ) ≤ (11 / 10 : ℝ) * s →
          4 * Real.log (Real.exp 1 * (x : ℝ)) / (x : ℝ) ≤ 1 / 30000 := fun x hx_lo hx_hi => by
        have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith only [hx_lo, hs_pos]
        have hx_le_11 : (x : ℝ) ≤ 11 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hx_hi, hs_hi]
        have hlogx : Real.log (Real.exp 1 * (x : ℝ)) ≤ 11 + 2 * Real.log (Real.log (n : ℝ)) := by
          rw [Real.log_mul (Real.exp_pos 1).ne' hx_pos.ne', Real.log_exp]
          have h1 := Real.log_le_log hx_pos hx_le_11
          rw [Real.log_mul (by norm_num) (pow_pos hlogn_pos 2).ne', Real.log_pow] at h1; push_cast at h1
          have hlog11 : Real.log 11 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11)]
          linarith only [h1, hlog11]
        have hll : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / 100000 := by
          have ha : Real.log (Real.log (n : ℝ)) ≤ 4 * Real.sqrt (Real.sqrt (Real.log (n : ℝ))) := by
            have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlogn_pos))
            have h4 : Real.log (Real.log (n : ℝ)) = 4 * Real.log (Real.sqrt (Real.sqrt (Real.log (n : ℝ)))) := by
              rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hlogn_pos.le]; ring
            linarith only [hsq, h4]
          have hb : (400000 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.sqrt (Real.log (n : ℝ))) := by
            have hsq1 : (10 : ℝ) ^ 6 ≤ Real.sqrt (Real.log (n : ℝ)) := by rw [Real.le_sqrt (by positivity) hlogn_pos.le]; linarith only [hlogn12]
            have hsq2 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (Real.log (n : ℝ))) := by rw [Real.le_sqrt zero_le_one (Real.sqrt_nonneg _)]; linarith only [hsq1]
            nlinarith only [hsq1, hsq2]
          have hc : Real.sqrt (Real.sqrt (Real.log (n : ℝ))) * (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.sqrt (Real.log (n : ℝ)))) = Real.log (n : ℝ) := by
            calc _ = Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (Real.sqrt (Real.log (n : ℝ))) * Real.sqrt (Real.sqrt (Real.log (n : ℝ)))) := by ring
              _ = Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]
              _ = Real.log (n : ℝ) := Real.mul_self_sqrt hlogn_pos.le
          nlinarith only [ha, hb, hc, Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlogn_pos)]
        have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
          have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_rpow; rwa [Real.log_rpow hn_pos] at this
        have hx_ge : 750 * Real.log (n : ℝ) ≤ (x : ℝ) := by linarith only [hx_lo, hlogk_s, hlogk_ge]
        rw [div_le_div_iff₀ hx_pos (by norm_num)]
        linarith only [hlogx, hll, hx_ge, hlogn12]
      have hsum_row : ∑ i : Fin k, Real.log (((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)))
          ≤ -(∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, H i j : ℕ) : ℝ) / (a i : ℝ))) + (1 / 30000 : ℝ) * (h : ℝ) := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => log_falling_div_pow_le_neg_g_err (ha_pos i) (hrow i)
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1
        have h2 : ∑ i : Fin k, 4 * Real.log (Real.exp 1 * (a i : ℝ)) / (a i : ℝ) * ((∑ j : Fin k, H i j : ℕ) : ℝ)
            ≤ (1 / 30000 : ℝ) * (h : ℝ) := by
          have ha_err : ∀ i : Fin k, 4 * Real.log (Real.exp 1 * (a i : ℝ)) / (a i : ℝ) ≤ 1 / 30000 := fun i =>
            herr_coef (a i) (by linarith only [(abs_le.mp (hσ_eq i)).1, hs_lo]) (by linarith only [(abs_le.mp (hσ_eq i)).2, hs_lo])
          calc _ ≤ ∑ i : Fin k, (1 / 30000 : ℝ) * ((∑ j : Fin k, H i j : ℕ) : ℝ) :=
                  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha_err i) (Nat.cast_nonneg _)
            _ = (1 / 30000 : ℝ) * (h : ℝ) := by rw [← Finset.mul_sum]; congr 1; dsimp only [h]; push_cast; rfl
        linarith only [h1, h2]
      have hsum_col : ∑ j : Fin k, Real.log (((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)))
          ≤ -(∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, H i j : ℕ) : ℝ) / (b j : ℝ))) + (1 / 30000 : ℝ) * (h : ℝ) := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ => log_falling_div_pow_le_neg_g_err (hb_pos j) (hcol j)
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1
        have h2 : ∑ j : Fin k, 4 * Real.log (Real.exp 1 * (b j : ℝ)) / (b j : ℝ) * ((∑ i : Fin k, H i j : ℕ) : ℝ)
            ≤ (1 / 30000 : ℝ) * (h : ℝ) := by
          have hb_err : ∀ j : Fin k, 4 * Real.log (Real.exp 1 * (b j : ℝ)) / (b j : ℝ) ≤ 1 / 30000 := fun j =>
            herr_coef (b j) (by linarith only [(abs_le.mp (hτ_eq j)).1, hs_lo]) (by linarith only [(abs_le.mp (hτ_eq j)).2, hs_lo])
          calc _ ≤ ∑ j : Fin k, (1 / 30000 : ℝ) * ((∑ i : Fin k, H i j : ℕ) : ℝ) :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb_err j) (Nat.cast_nonneg _)
            _ = (1 / 30000 : ℝ) * (h : ℝ) := by rw [← Finset.mul_sum]; congr 1; dsimp only [h]; rw [Finset.sum_comm]; push_cast; rfl
        linarith only [h1, h2]
      linarith only [hden_ge, hsum_row, hsum_col]
    have hsec := regionIII_secant_decoupling (by omega : 1 ≤ n) a b G Hm ha_pos hb_pos
      (fun i => by have := hrow i; exact le_of_eq_of_le (Finset.sum_congr rfl fun j _ => (hadd i j).symm) this)
      (fun j => by have := hcol j; exact le_of_eq_of_le (Finset.sum_congr rfl fun i _ => (hadd i j).symm) this)
      hmrow hmcol (by rw [show ∑ i, ∑ j, (G i j + Hm i j) = h from by dsimp only [h]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hadd i j).symm]; exact hh_le_n)
      hαG
    dsimp only at hsec
    have hMwt_pos : 0 < M_wt Hm := by
      dsimp only [M_wt]; refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
      split_ifs; exact one_pos
      dsimp only [w_cell]
      exact mul_pos (Real.exp_pos _) (mul_pos (div_pos (pow_pos (mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) (Real.exp_pos _)) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _))
    have hlog_Mwt : Real.log (M_wt Hm)
        = 4 * (h_med : ℝ)
          + ∑ i : Fin k, ∑ j : Fin k,
              if 0 < Hm i j then
                (Hm i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((Hm i j).factorial : ℝ)
                  + q_M * ((Hm i j).choose 2 : ℝ) + ε_tot * (Hm i j : ℝ)
              else 0 := by
      dsimp only [M_wt]
      rw [Real.log_prod fun i _ => (Finset.prod_pos fun j _ => by
            split_ifs; exact one_pos
            dsimp only [w_cell]; exact mul_pos (Real.exp_pos _) (mul_pos (div_pos (pow_pos (mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) (Real.exp_pos _)) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _))).ne']
      have hterm : ∀ i : Fin k, Real.log (∏ j : Fin k, if Hm i j = 0 then (1 : ℝ) else Real.exp (4 * (Hm i j : ℝ)) * w_cell i j (Hm i j))
          = ∑ j : Fin k, (4 * (Hm i j : ℝ) + if 0 < Hm i j then
              (Hm i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((Hm i j).factorial : ℝ)
                + q_M * ((Hm i j).choose 2 : ℝ) + ε_tot * (Hm i j : ℝ) else 0) := fun i => by
        rw [Real.log_prod fun j _ => ne_of_gt (by
              split_ifs; exact one_pos
              dsimp only [w_cell]; exact mul_pos (Real.exp_pos _) (mul_pos (div_pos (pow_pos (mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) (Real.exp_pos _)) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _)))]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h0 : Hm i j = 0
        · simp only [h0, ↓reduceIte]; simp
        · have hpos : 0 < Hm i j := Nat.pos_of_ne_zero h0
          simp only [h0, hpos, ↓reduceIte]; dsimp only [w_cell]
          have hμ_ij : (0 : ℝ) < (a i : ℝ) * (b j : ℝ) / (n : ℝ) := div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos
          have hpow_pos : (0 : ℝ) < ((a i : ℝ) * (b j : ℝ) / (n : ℝ) * Real.exp ε_tot) ^ (Hm i j) := pow_pos (mul_pos hμ_ij (Real.exp_pos _)) _
          have hfac_p : (0 : ℝ) < ((Hm i j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos (div_pos hpow_pos hfac_p) (Real.exp_pos _)).ne', Real.log_exp,
              Real.log_mul (div_pos hpow_pos hfac_p).ne' (Real.exp_pos _).ne', Real.log_div hpow_pos.ne' hfac_p.ne',
              Real.log_pow, Real.log_mul hμ_ij.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; dsimp only [h_med]; push_cast; rfl
    have hsplit_cell :
        (∑ i : Fin k, ∑ j : Fin k,
            ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)
              + q_M * ((H i j).choose 2 : ℝ) + ε_tot * (H i j : ℝ)))
        = (∑ i : Fin k, ∑ j : Fin k,
            if 0 < G i j then
              (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((G i j).factorial : ℝ)
                + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
            else 0)
          + (∑ i : Fin k, ∑ j : Fin k,
            if 0 < Hm i j then
              (Hm i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((Hm i j).factorial : ℝ)
                + q_M * ((Hm i j).choose 2 : ℝ) + ε_tot * (Hm i j : ℝ)
            else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [G, Hm, giantOf, medOf]
      by_cases h0 : H i j = 0
      · have h0lt : ¬((85 / 100 : ℝ) * s ≤ (0 : ℝ)) := by linarith only [hs_pos]
        have h0lt' : (0 : ℝ) < (85 / 100 : ℝ) * s := by linarith only [hs_pos]
        have hch0 : (0 : ℕ).choose 2 = 0 := by decide
        simp only [h0, hch0, Nat.cast_zero, h0lt, h0lt', lt_irrefl, ↓reduceIte, zero_mul, Nat.factorial_zero, Nat.cast_one, Real.log_one, sub_zero, mul_zero, add_zero]
      · have hpos : 0 < H i j := Nat.pos_of_ne_zero h0
        by_cases hge : (85 / 100 : ℝ) * s ≤ (H i j : ℝ)
        · simp only [hge, not_lt.mpr hge, hpos, lt_irrefl 0, ↓reduceIte, add_zero]
        · simp only [hge, not_le.mp hge, hpos, lt_irrefl 0, ↓reduceIte, zero_add]
    have hG_giants : ∀ i j : Fin k, 0 < G i j → (85 / 100 : ℝ) * s ≤ (G i j : ℝ) ∧ G i j ≤ a i ∧ G i j ≤ b j := by
      intro i j hpos; dsimp only [G, giantOf] at hpos ⊢
      split_ifs at hpos with hge
      · simp only [hge, ↓reduceIte]
        exact ⟨trivial, le_trans (Finset.single_le_sum (f := fun j => H i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (hrow i),
          le_trans (Finset.single_le_sum (f := fun i => H i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hcol j)⟩
      · omega
    have hWG := equitable_giant_weight_le hn hk hkn hqM_pos hqM_le1 (by positivity)
      hk_rpow hlogn12 hqs_lo (by linarith only [hqs_ub]) hs_lo hs_hi hlogk_s le_rfl
      a b hσ_eq hτ_eq G hmrow hG_giants hαG
    dsimp only at hWG
    set logWG : ℝ := (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ))
      + ∑ i : Fin k, ∑ j : Fin k,
          if 0 < G i j then
            (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((G i j).factorial : ℝ)
              + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
              - (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ)) - (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
          else 0
    have hmaster_log :
        Real.log P_ex + q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)
          ≤ logWG + Real.log (M_wt Hm) - (1613 / 1000 : ℝ) * (h_med : ℝ) := by
      have htot_sum : (∑ i : Fin k, ∑ j : Fin k,
            ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)))
          + q_M * (skeletonBadEdges H : ℝ) + ε_tot * (h : ℝ)
          = ∑ i : Fin k, ∑ j : Fin k,
              ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)
                + q_M * ((H i j).choose 2 : ℝ) + ε_tot * (H i j : ℝ)) := by
        dsimp only [skeletonBadEdges, h]; push_cast; simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hrow_eq : ∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, (G i j + Hm i j) : ℕ) : ℝ) / (a i : ℝ))
          = ∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, H i j : ℕ) : ℝ) / (a i : ℝ)) :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.sum_congr rfl fun j _ => (hadd i j).symm]
      have hcol_eq : ∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, (G i j + Hm i j) : ℕ) : ℝ) / (b j : ℝ))
          = ∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, H i j : ℕ) : ℝ) / (b j : ℝ)) :=
        Finset.sum_congr rfl fun j _ => by rw [Finset.sum_congr rfl fun i _ => (hadd i j).symm]
      rw [hrow_eq, hcol_eq, ← hh_eq] at hsec
      have hG_comb :
          (∑ i : Fin k, ∑ j : Fin k,
              if 0 < G i j then
                (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((G i j).factorial : ℝ)
                  + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
              else 0)
            - (∑ i : Fin k, ∑ j : Fin k,
              if 0 < G i j then
                (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ)) + (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
              else 0)
            = logWG - (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ)) := by
        dsimp only [logWG]
        have hsub : ∀ f₁ f₂ : Fin k → Fin k → ℝ,
            (∑ i : Fin k, ∑ j : Fin k, f₁ i j) - (∑ i : Fin k, ∑ j : Fin k, f₂ i j)
              = ∑ i : Fin k, ∑ j : Fin k, (f₁ i j - f₂ i j) := fun f₁ f₂ => by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm
        rw [hsub]; symm; rw [add_sub_cancel_left]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> ring
      have hε_sum : (1 / 15000 : ℝ) * (h : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) ≤ ε_tot * (h : ℝ) := by
        have hinv : 1 / Real.log (n : ℝ) ≤ 1 / 30000 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
        have h1 := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg h)
        dsimp only [ε_tot]; linarith only [h1]
      linarith only [hlog_Pex, hsec, htot_sum, hsplit_cell, hlog_Mwt, hG_comb, hε_sum]
    by_cases hhalf : 2 * h ≤ n
    · have hres := equitable_residual_half_bound_C hC2 hn (by omega) hM1 hM_lt hs_max hhalf zero_le_one
        (by exact_mod_cast hs_max) hs_rpow hlogn hn04 hlog_rpow hpM_hi hpM_s2 σ τ₀ hσ_eq hτ_eq hσ_max hτ_max
        H rfl hrow hcol σ' τ' hσ' hτ'
      dsimp only at hres
      have h1 := le_trans hdec (mul_le_mul_of_nonneg_left hres hPex_pos.le)
      have hprod_le : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)))
          ≤ 3 * Real.exp (logWG + Real.log (M_wt Hm)) := by
        have heq1 : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)))
            = 3 * Real.exp (Real.log P_ex + q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)) := by
          rw [show P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ)))
              = 3 * (Real.exp (Real.log P_ex) * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ))) by rw [Real.exp_log hPex_pos]; ring,
            ← Real.exp_add]; congr 2; ring
        rw [heq1]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hmaster_log, (Nat.cast_nonneg h_med : (0 : ℝ) ≤ _)])) (by norm_num)
      refine le_trans (le_trans h1 hprod_le) ?_
      rw [Real.exp_add, Real.exp_log hMwt_pos]
      split_ifs with hr0 h2h
      · have hlogWG_0 : logWG ≤ 0 := by have h := hWG.1; dsimp only [r] at hr0; rw [hr0] at h; simp at h; exact h
        have hexp1 : Real.exp logWG ≤ 1 := by simpa using Real.exp_le_exp.mpr hlogWG_0
        nlinarith only [hexp1, hMwt_pos]
      · omega
      · have hWG10 : logWG ≤ -(10 / 100 : ℝ) * (r : ℝ) * s := by
          have hrs_nn : 0 ≤ (r : ℝ) * s := mul_nonneg (Nat.cast_nonneg r) hs_pos.le
          nlinarith only [hWG.1, hrs_nn]
        have hmul := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hWG10) hMwt_pos.le
        nlinarith only [hmul]
    · push Not at hhalf
      have hres := equitable_residual_large_bound_C hC2 hn hM_lt hs_max hh_le_n hs_rpow hlogn hn04 hlog_rpow hpM_hi
        σ τ₀ hσ_max hτ_max H rfl hrow hcol σ' τ' hσ' hτ'
      dsimp only at hres
      have h1 := le_trans hdec (mul_le_mul_of_nonneg_left hres hPex_pos.le)
      have hprod_le : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) + (C / Real.log (n : ℝ)) * (n : ℝ)))
          ≤ 3 * Real.exp (logWG + (C / Real.log (n : ℝ)) * (n : ℝ) - (1613 / 1000 : ℝ) * (h_med : ℝ)) * M_wt Hm := by
        have heq1 : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) + (C / Real.log (n : ℝ)) * (n : ℝ)))
            = 3 * Real.exp (Real.log P_ex + q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) + (C / Real.log (n : ℝ)) * (n : ℝ)) := by
          rw [show P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) + (C / Real.log (n : ℝ)) * (n : ℝ)))
              = 3 * (Real.exp (Real.log P_ex) * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / Real.log (n : ℝ)) * (h : ℝ) + (C / Real.log (n : ℝ)) * (n : ℝ))) by rw [Real.exp_log hPex_pos]; ring,
            ← Real.exp_add]; congr 2; ring
        have heq2 : 3 * Real.exp (logWG + (C / Real.log (n : ℝ)) * (n : ℝ) - (1613 / 1000 : ℝ) * (h_med : ℝ)) * M_wt Hm
            = 3 * Real.exp (logWG + Real.log (M_wt Hm) - (1613 / 1000 : ℝ) * (h_med : ℝ) + (C / Real.log (n : ℝ)) * (n : ℝ)) := by
          conv_lhs => rhs; rw [← Real.exp_log hMwt_pos]
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hmaster_log])) (by norm_num)
      refine le_trans (le_trans h1 hprod_le) ?_
      split_ifs with hr0 h2h
      · omega
      · have hhG0 : h_G = 0 := by
          have hE0 := Finset.card_eq_zero.mp hr0
          dsimp only [h_G]; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          by_contra hne
          have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
          rw [hE0] at hmem; exact Finset.notMem_empty _ hmem
        have hhmed_half : (n : ℝ) / 2 ≤ (h_med : ℝ) := by
          have hR : (n : ℝ) ≤ 2 * (h_med : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * h_med)
          linarith only [hR]
        have hlogWG0 : logWG ≤ 0 := by have h := hWG.1; dsimp only [r] at hr0; rw [hr0] at h; simp at h; exact h
        have hexp_le : Real.exp (logWG + (C / Real.log (n : ℝ)) * (n : ℝ) - (1613 / 1000 : ℝ) * (h_med : ℝ))
            ≤ Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hlogWG0, hC_div_log, hhmed_half, hn_pos])
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 3)) hMwt_pos.le
      · have hexp_le : Real.exp (logWG + (C / Real.log (n : ℝ)) * (n : ℝ) - (1613 / 1000 : ℝ) * (h_med : ℝ))
            ≤ Real.exp (-(10 / 100 : ℝ) * (r : ℝ) * s) := by
          refine Real.exp_le_exp.mpr ?_
          by_cases hmed_big : (1 / 100 : ℝ) * (n : ℝ) ≤ (h_med : ℝ)
          · have hcrush : (C / Real.log (n : ℝ)) * (n : ℝ) - (1613 / 1000 : ℝ) * (h_med : ℝ) ≤ 0 := by nlinarith only [hC_div_log, hmed_big, hn_pos]
            have hrs_nn : 0 ≤ (r : ℝ) * s := mul_nonneg (Nat.cast_nonneg r) hs_pos.le
            nlinarith only [hWG.1, hcrush, hrs_nn]
          · push Not at hmed_big
            have hhG_49 : (49 / 100 : ℝ) * (n : ℝ) ≤ (h_G : ℝ) := by
              have hR : (n : ℝ) < 2 * ((h_G : ℝ) + (h_med : ℝ)) := by exact_mod_cast (by omega : n < 2 * (h_G + h_med))
              linarith only [hR, hmed_big]
            have hWG_n := hWG.2 hhG_49
            have hrs_le_n : (r : ℝ) * s ≤ (n : ℝ) := by
              have hr_le_k : r ≤ k := by
                set E_G : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => 0 < G p.1 p.2)
                have hinj : Set.InjOn Prod.fst (E_G : Set (Fin k × Fin k)) := by
                  intro p₁ hp₁ p₂ hp₂ heq
                  have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
                  have h2 : 0 < G p₁.1 p₂.2 := heq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
                  exact Prod.ext heq (Finset.card_le_one.mp (hmrow p₁.1) p₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩) p₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
                calc r = (E_G.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
                  _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
                  _ = k := Fintype.card_fin k
              have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
              linarith only [mul_le_mul_of_nonneg_right (by exact_mod_cast hr_le_k : (r : ℝ) ≤ (k : ℝ)) hs_pos.le, hks]
            nlinarith only [hWG_n, hC_div_log, hrs_le_n, hn_pos, (Nat.cast_nonneg h_med : (0 : ℝ) ≤ _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 3)) hMwt_pos.le
  -- Sum over `ValidSkel` via `regionIII_medium_sum_le` and giant counting!
  let MedVal : Finset ℕ := insert 0 (Finset.Icc 3 m₂)
  let AllMed : Finset (Fin k → Fin k → ℕ) := Fintype.piFinset fun _i => Fintype.piFinset fun _j => MedVal
  have hMed_prod : ∑ Hm ∈ AllMed, M_wt Hm
      = ∏ i : Fin k, ∏ j : Fin k, (1 + ∑ m ∈ Finset.Icc 3 m₂, Real.exp (4 * (m : ℝ)) * w_cell i j m) := by
    dsimp only [AllMed, M_wt]; symm
    calc ∏ i : Fin k, ∏ j : Fin k, (1 + ∑ m ∈ Finset.Icc 3 m₂, Real.exp (4 * (m : ℝ)) * w_cell i j m)
        = ∏ i : Fin k, ∏ j : Fin k, ∑ m ∈ MedVal, (if m = 0 then (1 : ℝ) else Real.exp (4 * (m : ℝ)) * w_cell i j m) := by
          refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
          dsimp only [MedVal]; rw [Finset.sum_insert (by simp)]; simp only [↓reduceIte]; congr 1
          exact Finset.sum_congr rfl fun m hm => by have hm3 := (Finset.mem_Icc.mp hm).1; simp only [show m ≠ 0 by omega, ↓reduceIte]
      _ = ∏ i : Fin k, ∑ row ∈ Fintype.piFinset (fun _j : Fin k => MedVal),
            ∏ j : Fin k, (if row j = 0 then (1 : ℝ) else Real.exp (4 * (row j : ℝ)) * w_cell i j (row j)) :=
          Finset.prod_congr rfl fun i _ => prod_sum_eq_sum_piFinset _ _
      _ = _ := prod_sum_eq_sum_piFinset _ _
  have hmed_sum_le := regionIII_medium_sum_le hn hk hkn hs_max hqM_pos (by dsimp only [ε_tot]; positivity) hεtot_le
    hk_rpow hs_rpow hsmax_le (by linarith only [hqs_ub]) (by linarith only [hlogn12]) hn001 (by linarith only [hs_lo]) a b hσ_max hτ_max
  dsimp only at hmed_sum_le
  have hAllMed_le : ∑ Hm ∈ AllMed, M_wt Hm ≤ Real.exp (2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
    rw [hMed_prod]
    calc ∏ i : Fin k, ∏ j : Fin k, (1 + ∑ m ∈ Finset.Icc 3 m₂, Real.exp (4 * (m : ℝ)) * w_cell i j m)
        ≤ ∏ i : Fin k, ∏ j : Fin k, Real.exp (∑ m ∈ Finset.Icc 3 m₂, Real.exp (4 * (m : ℝ)) * w_cell i j m) :=
          Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => by dsimp only [w_cell]; positivity))
            (fun i _ => Finset.prod_le_prod₀ (fun j _ => add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => by dsimp only [w_cell]; positivity))
              fun j _ => by linarith [Real.add_one_le_exp (∑ m ∈ Finset.Icc 3 m₂, Real.exp (4 * (m : ℝ)) * w_cell i j m)])
      _ = Real.exp (∑ i : Fin k, ∑ j : Fin k, ∑ m ∈ Finset.Icc 3 m₂, Real.exp (4 * (m : ℝ)) * w_cell i j m) := by simp_rw [← Real.exp_sum]
      _ ≤ _ := Real.exp_le_exp.mpr hmed_sum_le
  have hn14_sm : 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 10 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    have hge : (20 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := le_trans (by norm_num) (le_trans hn04 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 20) hge]
  have hAllMed_le2 : ∑ Hm ∈ AllMed, M_wt Hm ≤ 2 := by
    refine le_trans hAllMed_le ?_
    have hq := exp_quad_upper_on_interval (u := 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) (by linarith only [hn14_sm])
    nlinarith only [hq, hn14_sm, show 0 ≤ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) by positivity]
  have hAllMed_ne0 : ∑ Hm ∈ AllMed.erase 0, M_wt Hm ≤ 4 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h0_mem : (0 : Fin k → Fin k → ℕ) ∈ AllMed := Fintype.mem_piFinset.mpr fun _ => Fintype.mem_piFinset.mpr fun _ => Finset.mem_insert_self 0 _
    have hM0 : M_wt 0 = 1 := by dsimp only [M_wt]; simp
    have hsum_eq : ∑ Hm ∈ AllMed, M_wt Hm = M_wt 0 + ∑ Hm ∈ AllMed.erase 0, M_wt Hm := (Finset.add_sum_erase AllMed M_wt h0_mem).symm
    have hq := exp_quad_upper_on_interval (u := 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) (by linarith only [hn14_sm])
    nlinarith only [hAllMed_le, hsum_eq, hM0, hq, hn14_sm, show 0 ≤ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) by positivity]
  refine le_trans (Finset.sum_le_sum hskel_bound) ?_
  let isR0 : (Fin k → Fin k → ℕ) → Prop := fun H => ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card = 0
  let isHalf : (Fin k → Fin k → ℕ) → Prop := fun H => 2 * ((∑ i, ∑ j, giantOf H i j) + (∑ i, ∑ j, medOf H i j)) ≤ n
  rw [← Finset.sum_filter_add_sum_filter_not ValidSkel isR0]
  have hS1_split :
      ∑ H ∈ ValidSkel.filter isR0,
        (if isR0 H then if isHalf H then 3 * M_wt (medOf H) else 3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) * M_wt (medOf H)
          else 3 * Real.exp (-(10 / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H))
      = (∑ H ∈ (ValidSkel.filter isR0).filter isHalf, 3 * M_wt (medOf H))
        + (∑ H ∈ (ValidSkel.filter isR0).filter (fun H => ¬ isHalf H), 3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) * M_wt (medOf H)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (ValidSkel.filter isR0) isHalf]
    congr 1
    · exact Finset.sum_congr rfl fun H hH => by obtain ⟨hH1, hH2⟩ := Finset.mem_filter.mp hH; simp only [(Finset.mem_filter.mp hH1).2, hH2, ↓reduceIte]
    · exact Finset.sum_congr rfl fun H hH => by obtain ⟨hH1, hH2⟩ := Finset.mem_filter.mp hH; simp only [(Finset.mem_filter.mp hH1).2, hH2, ↓reduceIte]
  have hmed_inj_r0 : Set.InjOn medOf ((ValidSkel.filter isR0 : Finset _) : Set _) := by
    intro H₁ h₁ H₂ h₂ heq
    have h1V := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1
    have h2V := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1
    have hr1 : isR0 H₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    have hr2 : isR0 H₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
    have hG0 : ∀ H, isR0 H → ∀ i j, giantOf H i j = 0 := fun H hr i j => by
      by_contra hne
      have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      rw [Finset.card_eq_zero.mp hr] at hmem; exact Finset.notMem_empty _ hmem
    funext i j
    rw [(hH_props H₁ h1V).2.2.2.2.1 i j, (hH_props H₂ h2V).2.2.2.2.1 i j, hG0 H₁ hr1 i j, hG0 H₂ hr2 i j, zero_add, zero_add]
    exact congrFun (congrFun heq i) j
  have hmed_in_AllMed : ∀ H ∈ ValidSkel, medOf H ∈ AllMed := fun H hH =>
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => by
      rcases (hH_props H hH).2.2.2.2.2.2.2.2 i j with h0 | hI
      · exact h0 ▸ Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem hI
  have hCase1A : ∑ H ∈ (ValidSkel.filter isR0).filter isHalf, 3 * M_wt (medOf H) ≤ 12 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Finset.mul_sum]
    have hsub : ((ValidSkel.filter isR0).filter isHalf).image medOf ⊆ AllMed.erase 0 := by
      intro Hm hHm; rcases Finset.mem_image.mp hHm with ⟨H, hH, rfl⟩
      have hHV := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).1
      have hr0 : isR0 H := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2
      refine Finset.mem_erase.mpr ⟨?_, hmed_in_AllMed H hHV⟩
      intro hzero; rcases (hH_props H hHV).2.1 with ⟨i, j, hij⟩
      have hG0 : giantOf H i j = 0 := by
        by_contra hne
        have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
        rw [Finset.card_eq_zero.mp hr0] at hmem; exact Finset.notMem_empty _ hmem
      have hadd := (hH_props H hHV).2.2.2.2.1 i j
      have hm0 : medOf H i j = 0 := congrFun (congrFun hzero i) j
      omega
    have hsum_le : ∑ H ∈ (ValidSkel.filter isR0).filter isHalf, M_wt (medOf H) ≤ ∑ Hm ∈ AllMed.erase 0, M_wt Hm := by
      rw [← Finset.sum_image (fun H₁ h₁ H₂ h₂ heq => hmed_inj_r0 (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 heq)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun Hm _ _ => Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
        split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity
    linarith only [hsum_le, hAllMed_ne0]
  have hCase1B : ∑ H ∈ (ValidSkel.filter isR0).filter (fun H => ¬ isHalf H), 3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) * M_wt (medOf H)
      ≤ 6 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) := by
    rw [← Finset.mul_sum]
    have hsub : ((ValidSkel.filter isR0).filter (fun H => ¬ isHalf H)).image medOf ⊆ AllMed := fun Hm hHm => by
      rcases Finset.mem_image.mp hHm with ⟨H, hH, rfl⟩
      exact hmed_in_AllMed H (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).1
    have hsum_le : ∑ H ∈ (ValidSkel.filter isR0).filter (fun H => ¬ isHalf H), M_wt (medOf H) ≤ ∑ Hm ∈ AllMed, M_wt Hm := by
      rw [← Finset.sum_image (fun H₁ h₁ H₂ h₂ heq => hmed_inj_r0 (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 heq)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun Hm _ _ => Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
        split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsum_le hAllMed_le2) (show 0 ≤ 3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) by positivity)
    linarith only [hmul]
  have hCase2 :
      ∑ H ∈ ValidSkel.filter (fun H => ¬ isR0 H),
        (if isR0 H then if isHalf H then 3 * M_wt (medOf H) else 3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) * M_wt (medOf H)
          else 3 * Real.exp (-(10 / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H))
      ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    let S2 := ValidSkel.filter (fun H => ¬ isR0 H)
    have hrew : ∑ H ∈ S2,
          (if isR0 H then if isHalf H then 3 * M_wt (medOf H) else 3 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) * M_wt (medOf H)
            else 3 * Real.exp (-(10 / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H))
        = ∑ H ∈ S2, 3 * Real.exp (-(10 / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H) :=
      Finset.sum_congr rfl fun H hH => by simp only [(Finset.mem_filter.mp hH).2, ↓reduceIte]
    rw [hrew]
    let ValidGiants := S2.image giantOf
    have hpair_inj : Set.InjOn (fun H => (giantOf H, medOf H)) (S2 : Set _) := by
      intro H₁ h₁ H₂ h₂ heq; funext i j
      rw [(hH_props H₁ (Finset.mem_filter.mp h₁).1).2.2.2.2.1 i j, (hH_props H₂ (Finset.mem_filter.mp h₂).1).2.2.2.2.1 i j]
      have hG := congrFun (congrFun (congrArg Prod.fst heq) i) j
      have hM := congrFun (congrFun (congrArg Prod.snd heq) i) j
      dsimp only at hG hM; rw [hG, hM]
    have hsum_prod :
        ∑ H ∈ S2, 3 * Real.exp (-(10 / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H)
        ≤ (∑ G ∈ ValidGiants, 3 * Real.exp (-(10 / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card : ℝ) * s))
            * (∑ Hm ∈ AllMed, M_wt Hm) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hsub : S2.image (fun H => (giantOf H, medOf H)) ⊆ ValidGiants ×ˢ AllMed := fun q hq => by
        rcases Finset.mem_image.mp hq with ⟨H, hH, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨H, hH, rfl⟩, hmed_in_AllMed H (Finset.mem_filter.mp hH).1⟩
      have himg : ∑ q ∈ S2.image (fun H => (giantOf H, medOf H)),
          3 * Real.exp (-(10 / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < q.1 p.1 p.2)).card : ℝ) * s) * M_wt q.2
          = ∑ H ∈ S2, 3 * Real.exp (-(10 / 100 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H) :=
        Finset.sum_image (fun H₁ h₁ H₂ h₂ heq => hpair_inj h₁ h₂ heq)
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
        split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity)
    refine le_trans hsum_prod ?_
    let rOf : (Fin k → Fin k → ℕ) → ℕ := fun G => ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card
    have hr_in : ∀ G ∈ ValidGiants, rOf G ∈ Finset.Icc 1 k := by
      intro G hG; rcases Finset.mem_image.mp hG with ⟨H, hH, rfl⟩
      have hr_ne0 : rOf (giantOf H) ≠ 0 := (Finset.mem_filter.mp hH).2
      have hmrow := (hH_props H (Finset.mem_filter.mp hH).1).2.2.2.2.2.1
      have hr_le_k : rOf (giantOf H) ≤ k := by
        set E_G : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => 0 < giantOf H p.1 p.2)
        have hinj : Set.InjOn Prod.fst (E_G : Set (Fin k × Fin k)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
          have h2 : 0 < giantOf H p₁.1 p₂.2 := heq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
          exact Prod.ext heq (Finset.card_le_one.mp (hmrow p₁.1) p₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩) p₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        calc rOf (giantOf H) = (E_G.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
          _ = k := Fintype.card_fin k
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr_ne0, hr_le_k⟩
    have hcard_Gr : ∀ r ∈ Finset.Icc 1 k, ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ) ≤ ((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) ^ r := by
      intro r _
      let Supp : (Fin k → Fin k → ℕ) → Finset (Fin k × Fin k) := fun G => Finset.univ.filter (fun p => 0 < G p.1 p.2)
      have hS_maps : ∀ G ∈ ValidGiants.filter (fun G => rOf G = r), Supp G ∈ (Finset.univ : Finset (Fin k × Fin k)).powersetCard r := fun G hG =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hG).2⟩
      have hfib_S : ∀ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powersetCard r,
          ((ValidGiants.filter (fun G => rOf G = r)).filter (fun G => Supp G = S)).card ≤ (s_max + 1) ^ r := by
        intro S hS; have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
        let toFun : (Fin k → Fin k → ℕ) → ({p // p ∈ S} → Fin (s_max + 1)) := fun G p => ⟨min (G p.1.1 p.1.2) s_max, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        have hinj : Set.InjOn toFun (((ValidGiants.filter (fun G => rOf G = r)).filter (fun G => Supp G = S)) : Set _) := by
          intro G₁ h₁ G₂ h₂ heq
          have hS1 : Supp G₁ = S := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
          have hS2 : Supp G₂ = S := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
          have hle_smax : ∀ G ∈ ValidGiants, ∀ i j, G i j ≤ s_max := fun G hG i j => by
            rcases Finset.mem_image.mp hG with ⟨H, hH, rfl⟩
            have hrow := (hH_props H (Finset.mem_filter.mp hH).1).2.2.1 i
            have h1 : giantOf H i j ≤ H i j := by dsimp only [giantOf]; split_ifs <;> omega
            exact le_trans h1 (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_trans hrow (hσ_max i)))
          have hG1V := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1).1
          have hG2V := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1).1
          funext i j; by_cases hp : (i, j) ∈ S
          · have hval := congrArg Fin.val (congrFun heq ⟨(i, j), hp⟩); dsimp only [toFun] at hval
            rwa [Nat.min_eq_left (hle_smax G₁ hG1V i j), Nat.min_eq_left (hle_smax G₂ hG2V i j)] at hval
          · have h01 : G₁ i j = 0 := by by_contra hne; apply hp; rw [← hS1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
            have h02 : G₂ i j = 0 := by by_contra hne; apply hp; rw [← hS2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
            rw [h01, h02]
        have hcard_le := Finset.card_le_card_of_injOn toFun (fun _ _ => Finset.mem_univ _) hinj
        rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hScard] at hcard_le
      have htot_nat : (ValidGiants.filter (fun G => rOf G = r)).card ≤ (k * k).choose r * (s_max + 1) ^ r := by
        rw [Finset.card_eq_sum_card_fiberwise hS_maps]
        calc _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin k × Fin k)).powersetCard r, (s_max + 1) ^ r := Finset.sum_le_sum hfib_S
          _ = ((Finset.univ : Finset (Fin k × Fin k)).powersetCard r).card * (s_max + 1) ^ r := by simp
          _ = (k * k).choose r * (s_max + 1) ^ r := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hchoose_le : ((k * k).choose r : ℝ) ≤ ((k : ℝ) ^ 2) ^ r := by
        have h3 := le_trans (choose_le_pow_div_factorial (k * k) r) (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r))
        rwa [show ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 by push_cast; ring] at h3
      have htotR : ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ)
          ≤ ((k * k).choose r : ℝ) * ((s_max : ℝ) + 1) ^ r := by exact_mod_cast htot_nat
      refine le_trans htotR ?_
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hchoose_le (by positivity)
    have hbase_tiny : ((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) * Real.exp (-(10 / 100 : ℝ) * s) ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
      have hks_le : (k : ℝ) ^ 2 * ((s_max : ℝ) + 1) ≤ (n : ℝ) ^ (4 : ℝ) := by
        have hs1 : (s_max : ℝ) ≤ (n : ℝ) := le_trans hs_rpow (le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (16 / 100 : ℝ) ≤ 1)) (by rw [Real.rpow_one]))
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [show (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
        exact mul_le_mul (pow_le_pow_left₀ hk_pos.le (by exact_mod_cast hkn) 2) (by nlinarith only [hs1, hnR]) (by positivity) (by positivity)
      have h1 : ((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) * Real.exp (-(10 / 100 : ℝ) * s) ≤ Real.exp (4 * Real.log (n : ℝ) - (10 / 100 : ℝ) * s) := by
        rw [← show (n : ℝ) ^ (4 : ℝ) * Real.exp (-(10 / 100 : ℝ) * s) = Real.exp (4 * Real.log (n : ℝ) - (10 / 100 : ℝ) * s) by
          rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]; congr 1; ring]
        exact mul_le_mul_of_nonneg_right hks_le (Real.exp_pos _).le
      refine le_trans h1 ?_; rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
      have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_rpow; rwa [Real.log_rpow hn_pos] at this
      linarith only [hlogk_s, hlogk_ge, hlogn12]
    have hGsum : ∑ G ∈ ValidGiants, 3 * Real.exp (-(10 / 100 : ℝ) * (rOf G : ℝ) * s) ≤ 3 * (n : ℝ) ^ (-(9 : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hr_in]
      calc ∑ r ∈ Finset.Icc 1 k, ∑ G ∈ ValidGiants.filter (fun G => rOf G = r), 3 * Real.exp (-(10 / 100 : ℝ) * (rOf G : ℝ) * s)
          ≤ ∑ r ∈ Finset.Icc 1 k, 3 * (n : ℝ) ^ (-(10 : ℝ)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            rw [Finset.sum_congr rfl fun G hG => by rw [(Finset.mem_filter.mp hG).2], Finset.sum_const, nsmul_eq_mul]
            have hpow : (((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) ^ r) * Real.exp (-(10 / 100 : ℝ) * (r : ℝ) * s)
                = (((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) * Real.exp (-(10 / 100 : ℝ) * s)) ^ r := by
              conv_rhs => rw [mul_pow, ← Real.exp_natCast_mul]
              congr 2; ring
            have hle1 : ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ) * Real.exp (-(10 / 100 : ℝ) * (r : ℝ) * s) ≤ ((n : ℝ) ^ (-(10 : ℝ))) ^ r := by
              refine le_trans (mul_le_mul_of_nonneg_right (hcard_Gr r hr) (Real.exp_pos _).le) ?_
              rw [hpow]; exact pow_le_pow_left₀ (by positivity) hbase_tiny r
            have hpow_le : ((n : ℝ) ^ (-(10 : ℝ))) ^ r ≤ (n : ℝ) ^ (-(10 : ℝ)) :=
              pow_le_of_le_one (by positivity) (by rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]; exact (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mpr (Real.one_le_rpow hn_ge1 (by norm_num))) (by omega)
            nlinarith only [hle1, hpow_le]
        _ = ((Finset.Icc 1 k).card : ℝ) * (3 * (n : ℝ) ^ (-(10 : ℝ))) := by simp
        _ ≤ (n : ℝ) * (3 * (n : ℝ) ^ (-(10 : ℝ))) := mul_le_mul_of_nonneg_right (by rw [Nat.card_Icc]; exact_mod_cast (show k + 1 - 1 ≤ n by omega)) (by positivity)
        _ = 3 * (n : ℝ) ^ (-(9 : ℝ)) := by
            have h9 : (n : ℝ) * (n : ℝ) ^ (-(10 : ℝ)) = (n : ℝ) ^ (-(9 : ℝ)) := by
              conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos]; norm_num
            linarith only [h9, show (n : ℝ) * (3 * (n : ℝ) ^ (-(10 : ℝ))) = 3 * ((n : ℝ) * (n : ℝ) ^ (-(10 : ℝ))) by ring]
    have hfin := mul_le_mul hGsum hAllMed_le2 (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
      split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity) (by positivity)
    have h6_le : 6 * (n : ℝ) ^ (-(9 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hsp : (n : ℝ) ^ (-(9 : ℝ)) = (n : ℝ) ^ (-(35 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(35 / 4 : ℝ)) ≤ 1 / 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn04 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))))
      nlinarith only [hsp, hinv, Real.rpow_pos_of_pos hn_pos (-(1 / 4 : ℝ))]
    linarith only [hfin, h6_le]
  have h1B_tiny : 6 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h6e : (6 : ℝ) ≤ Real.exp 2 := by
      have h2 : (25 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h2, hsq]
    have hexp_le : 6 * Real.exp (-(7 / 10 : ℝ) * (n : ℝ)) ≤ Real.exp (-(1 / 4 : ℝ) * Real.log (n : ℝ)) := by
      refine le_trans (mul_le_mul_of_nonneg_right h6e (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hlogn_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hlogn_n, hnR]
    rwa [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-(1 / 4 : ℝ))]
  have h14_to_20 : 14 * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hsp : (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hinv : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 14 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn04 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))))
    nlinarith only [hsp, hinv, Real.rpow_pos_of_pos hn_pos (-(1 / 20 : ℝ))]
  linarith only [hS1_split, hCase1A, hCase1B, hCase2, h1B_tiny, h14_to_20]

set_option maxHeartbeats 1200000 in
/-- **Dense-Band Single-`(n, M, k)` Equitable Second-Moment Closure for Arbitrary `C ≥ 2`:**
Combines `equitable_regionI_single_dense_C`, `gnm_regionII_le_of_oriented_sum` +
`regionII_oriented_sum_sharp_core` (at `δ = 1`), and `equitable_regionIII_profile_avg_dense_C` via
`gnm_second_moment_three_region_decomp`, proving for EVERY `C ≥ 2` and `M / N ∈ [1 / (2 log n), C / log n]`
that `E[Y_eq^2] / E[Y_eq]^2 ≤ 1 + 2 / log n + (k! / E[Y_eq]) * (4 * exp (2 * n / k))`. -/
theorem equitable_second_moment_single_dense_C {C : ℝ} (hC2 : 2 ≤ C)
    {n M k : ℕ}
    (hn : 10000 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 6 * C ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) / Real.log (n : ℝ) ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ C / Real.log (n : ℝ))
    (hqs_sharp : |(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100)
    (hZeq_ge1 : 1 ≤ Z_eq_gnm n M k) :
    0 < gnmExp n M (fun G => (equitableColoringCount G k : ℝ)) ∧
    gnmExp n M (fun G => (equitableColoringCount G k : ℝ) ^ 2)
        / (gnmExp n M (fun G => (equitableColoringCount G k : ℝ))) ^ 2
      ≤ 1 + 2 / Real.log (n : ℝ)
        + ((k.factorial : ℝ) / gnmExp n M (fun G => (equitableColoringCount G k : ℝ)))
          * (4 * Real.exp (2 * ((n : ℝ) / (k : ℝ)))) := by
  set N : ℕ := n.choose 2
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlognC2 : (10 : ℝ) ^ 6 * C ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hN_pos_nat : 0 < N := Nat.choose_pos (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hC_div_log : C / Real.log (n : ℝ) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [div_le_div_iff₀ hlogn_pos (by positivity)]
    have hC1 : C ≤ C ^ 2 := by nlinarith only [hC2]
    nlinarith only [hlognC2, hC1]
  have hpM_sm : p_M ≤ 1 / (10 : ℝ) ^ 6 := le_trans hpM_hi hC_div_log
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hqM_le_11p : q_M ≤ (11 / 10 : ℝ) * p_M := by
    dsimp only [q_M]; have h := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm])
    nlinarith only [h, hpM_sm, hpM_pos]
  have hqM_sm : q_M ≤ (11 / 10 : ℝ) / (10 : ℝ) ^ 6 := by linarith only [hqM_le_11p, hpM_sm]
  have hqM_le_2C : q_M ≤ (11 / 10 : ℝ) * C / Real.log (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hpM_hi (by norm_num : (0 : ℝ) ≤ 11 / 10)
    linarith only [hqM_le_11p, this, show (11 / 10 : ℝ) * (C / Real.log (n : ℝ)) = (11 / 10 : ℝ) * C / Real.log (n : ℝ) by ring]
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hs_hi : s ≤ 10 * (Real.log (n : ℝ)) ^ 2 := by
    have h1 : q_M * s ≤ 3 * Real.log (n : ℝ) := by linarith only [(abs_le.mp hqs_sharp).2, hlogk_le, hlogn12]
    have h2 : (1 / 2 : ℝ) / Real.log (n : ℝ) * s ≤ q_M * s := mul_le_mul_of_nonneg_right (le_trans hpM_lo hqM_ge_p) hs_pos.le
    have h3 : (1 / 2 : ℝ) / Real.log (n : ℝ) * s ≤ 3 * Real.log (n : ℝ) := le_trans h2 h1
    have h4 := mul_le_mul_of_nonneg_left h3 hlogn_pos.le
    have hrew : Real.log (n : ℝ) * ((1 / 2 : ℝ) / Real.log (n : ℝ) * s) = (1 / 2 : ℝ) * s := by field_simp [hlogn_pos.ne']
    nlinarith only [h4, hrew, sq_pos_of_pos hlogn_pos]
  have hk_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ) := by
    have h10 : (10 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
      have ha : (10 : ℝ) ≤ (n : ℝ) ^ (159 / 1000 : ℝ) := le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      have hsp : (n : ℝ) ^ (159 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [ha, hlog2_le, hsp, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
    have hs_le : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := le_trans hs_hi h10
    have hmul := (div_le_iff₀ hk_pos).mp hs_le
    have hsp : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hmul, hsp, Real.rpow_pos_of_pos hn_pos (16 / 100 : ℝ)]
  have hk94 : (10 : ℕ) ^ 94 + 1 ≤ k := by
    have h1 : ((10 : ℝ) ^ 94 + 1) ≤ (n : ℝ) ^ (84 / 100 : ℝ) := by
      have h2 := pow_le_pow_left₀ (by positivity) hn001 20
      have h3 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ (20 : ℕ) = (n : ℝ) ^ (20 / 1000 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have h4 : ((10 : ℝ) ^ 6) ^ (20 : ℕ) = (10 : ℝ) ^ 120 := by norm_num
      linarith only [h2, h3, h4, show (10 : ℝ) ^ 94 + 1 ≤ (10 : ℝ) ^ 120 by norm_num, Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (20 / 1000 : ℝ) ≤ 84 / 100)]
    exact_mod_cast le_trans h1 hk_rpow
  have hlogk_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_rpow; rwa [Real.log_rpow hn_pos] at this
  have hlogk_big : (8 : ℝ) * (10 : ℝ) ^ 9 ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn12]
  have hs_ge_Clog : (10 : ℝ) ^ 6 * Real.log (n : ℝ) ≤ s := by
    have hqs_ge : (16 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_M * s := by linarith only [(abs_le.mp hqs_sharp).1, hlogk_ge, hlogn12]
    have h1 : (16 / 10 : ℝ) * Real.log (n : ℝ) ≤ ((11 / 10 : ℝ) * C / Real.log (n : ℝ)) * s :=
      le_trans hqs_ge (mul_le_mul_of_nonneg_right hqM_le_2C hs_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hlogn_pos.le
    have hrew : Real.log (n : ℝ) * ((11 / 10 : ℝ) * C / Real.log (n : ℝ) * s) = (11 / 10 : ℝ) * C * s := by field_simp [hlogn_pos.ne']
    rw [hrew] at h2
    have h3 : (11 / 10 : ℝ) * C * ((10 : ℝ) ^ 6 * Real.log (n : ℝ)) ≤ (16 / 10 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      have hC1 : C ≤ C ^ 2 := by nlinarith only [hC2]
      have h4 : (11 / 10 : ℝ) * ((10 : ℝ) ^ 6 * C) ≤ (16 / 10 : ℝ) * Real.log (n : ℝ) := by nlinarith only [hlognC2, hC1]
      nlinarith only [h4, hlogn_pos]
    nlinarith only [h2, h3, show (0 : ℝ) < (11 / 10 : ℝ) * C by positivity]
  have hlogk_s : 1000 * Real.log (k : ℝ) ≤ s := by linarith only [hs_ge_Clog, hlogk_le, hlogn12]
  have hs_lo : (10 : ℝ) ^ 6 ≤ s := by linarith only [hs_ge_Clog, hlogn12]
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ) :=
    le_trans (by nlinarith only [hlogn12] : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2)
      (le_trans hlog2_le (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
  have hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ) :=
    le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
  -- Identify `equitableColorings n k = tameColorings n k t_cap L2_cap` via `equitableColorings_eq_tameColorings_L2`!
  set t_cap : ℝ := 1 - 1 / (2 * (k : ℝ))
  set L2_cap : ℝ := 2 * (k : ℝ) / q_M
  set A := tameColorings n k t_cap L2_cap
  have hA_eq : equitableColorings n k = A := equitableColorings_eq_tameColorings_L2 hk1 hqM_pos (by linarith only [hqM_sm])
  have hE_eq : gnmExp n M (fun G => (equitableColoringCount G k : ℝ)) = gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) := by
    unfold equitableColoringCount; rw [hA_eq]
  have hE2_eq : gnmExp n M (fun G => (equitableColoringCount G k : ℝ) ^ 2) = gnmExp n M (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
    unfold equitableColoringCount; rw [hA_eq]
  have hEpos : 0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)) := by
    rw [← hE_eq]
    have h1 : (k.factorial : ℝ) ≤ gnmExp n M (fun G => (equitableColoringCount G k : ℝ)) := by
      rw [Z_eq_gnm_eq_div_factorial] at hZeq_ge1
      have := (one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hZeq_ge1
      exact this
    exact lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.factorial_pos k)) h1
  set s_max : ℕ := Nat.ceil (s + 1)
  have hsmax_ge : s + 1 ≤ (s_max : ℝ) := Nat.le_ceil _
  have hsmax_le_s2 : (s_max : ℝ) ≤ s + 2 := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s + 1)).le
    linarith only [this]
  have hsmax_le : (s_max : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [hsmax_le_s2, hs_lo]
  have hsmax_1 : 1 ≤ s_max := by exact_mod_cast (show (1 : ℝ) ≤ (s_max : ℝ) by linarith only [hsmax_ge, hs_pos])
  have hsmax_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
    have h1 : (s_max : ℝ) ≤ 11 * (Real.log (n : ℝ)) ^ 2 := by linarith only [hsmax_le, hs_hi]
    have h11 : (11 : ℝ) ≤ (n : ℝ) ^ (159 / 1000 : ℝ) := le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    have hsp : (n : ℝ) ^ (159 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [h1, h11, hlog2_le, hsp, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
  have hpM_s2 : p_M * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 4000 := by
    have h1 : (s_max : ℝ) ^ 2 ≤ 121 * (Real.log (n : ℝ)) ^ 4 := by
      have ha : (s_max : ℝ) ≤ 11 * (Real.log (n : ℝ)) ^ 2 := by linarith only [hsmax_le, hs_hi]
      have hb := pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2
      linarith only [hb, show (11 * (Real.log (n : ℝ)) ^ 2) ^ 2 = 121 * (Real.log (n : ℝ)) ^ 4 by ring]
    have h2 : p_M * (s_max : ℝ) ^ 2 ≤ (1 / (10 : ℝ) ^ 6) * (121 * (Real.log (n : ℝ)) ^ 4) :=
      mul_le_mul hpM_sm h1 (sq_nonneg _) (by positivity)
    have hlog4 : (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) ^ (2 / 1000 : ℝ) := by
      have ha := pow_le_pow_left₀ (sq_nonneg _) hlog2_le 2
      have hb : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith only [ha, hb, show ((Real.log (n : ℝ)) ^ 2) ^ 2 = (Real.log (n : ℝ)) ^ 4 by ring]
    have hsp : (n : ℝ) ^ (158 / 1000 : ℝ) * (n : ℝ) ^ (2 / 1000 : ℝ) = (n : ℝ) ^ (16 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have h158 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (158 / 1000 : ℝ) := le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
    nlinarith only [h2, hlog4, hsp, h158, Real.rpow_pos_of_pos hn_pos (2 / 1000 : ℝ)]
  -- Verify `F_sum` and `hmA` for `A`:
  have hF_le_N8 : ∀ σ ∈ A, ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 8 := fun σ hσ => by
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
      dsimp only [N]; rw [choose_two_cast]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    rw [card_monoEdges σ]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := by
      have ha : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (s_max : ℝ) / 2 := by
        refine Finset.sum_le_sum fun c _ => ?_; rw [choose_two_cast]
        have hc : ((colorClassFinset σ c).card : ℝ) ≤ (s_max : ℝ) := by
          have ht1 : t_cap ≤ 1 := by dsimp only [t_cap]; linarith only [show (0 : ℝ) < 1 / (2 * (k : ℝ)) by positivity]
          linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).2, ht1, hsmax_ge]
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
      rwa [← Finset.sum_div, ← Finset.sum_mul, htot] at ha
    have hsmax_n : (s_max : ℝ) ≤ (n : ℝ) / 100 := by
      have h84 : (100 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) := le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      have hmul : (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (84 / 100 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith only [hsmax_rpow, h84, hmul, Real.rpow_pos_of_pos hn_pos (16 / 100 : ℝ)]
    nlinarith only [h1, hsmax_n, hN_ge, hn_pos]
  have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hF_sum : ∀ σ ∈ A, ∀ τ ∈ A, (monoEdges σ).card + (monoEdges τ).card ≤ N := fun σ hσ τ hτ => by
    exact_mod_cast (show (((monoEdges σ).card + (monoEdges τ).card : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_le_N8 σ hσ, hF_le_N8 τ hτ, hN_pos])
  have hmA : ∀ σ ∈ A, M ≤ N - (monoEdges σ).card := fun σ hσ => by
    have hnat : (monoEdges σ).card + M ≤ N := by exact_mod_cast (show (((monoEdges σ).card + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_le_N8 σ hσ, hM_N8, hN_pos])
    omega
  -- Three-region decomposition!
  have hsep : ((k * (3 - 1) : ℕ) : ℝ) < (1 - (1 / 4 : ℝ)) * (n : ℝ) := by
    have h2s : 2 * (k : ℝ) < (3 / 4 : ℝ) * (n : ℝ) := by
      have h1 : (n : ℝ) = (k : ℝ) * s := by dsimp only [s]; field_simp [hk_pos.ne']
      nlinarith only [h1, hs_lo, hk_pos]
    push_cast; linarith only [h2s]
  have hdecomp := gnm_second_moment_three_region_decomp (m := M) (r₀ := 3) (θ_near := 1 / 4) A hsep hF_sum hmA hEpos
  -- Region I: `R_I ≤ 1 + n^{-1/20}`!
  have hRI : gnmSecondMomentRegion (n := n) (m := M) A (isRegionI 3) ≤ 1 + (n : ℝ) ^ (-(1 / 20 : ℝ)) :=
    equitable_regionI_single_dense_C hC2 hn hk1 hsmax_1 hM_lt hEpos
      (by have ht1 : t_cap ≤ 1 := by dsimp only [t_cap]; linarith only [show (0 : ℝ) < 1 / (2 * (k : ℝ)) by positivity]
          linarith only [ht1, hsmax_ge])
      hsmax_rpow hlogn hpM_hi (by linarith only [hpM_s2, Real.rpow_pos_of_pos hn_pos (16 / 100 : ℝ)]) hn04 hlog_rpow
  -- Region II: `R_II ≤ (k! / E[Y_A]) * (4 * exp (2 * s))` via `regionII_oriented_sum_sharp_core` at `δ = 1`!
  have hRII : gnmSecondMomentRegion (n := n) (m := M) A (isRegionII (1 / 4 : ℝ))
      ≤ ((k.factorial : ℝ) / gnmExp n M (fun G => (coloringSubsetCount A G : ℝ))) * (4 * Real.exp (2 * s)) := by
    have hperm : ∀ σ ∈ A, ∀ π : Equiv.Perm (Fin k), (fun v => π (σ v)) ∈ A := fun σ hσ π => by
      rw [← hA_eq] at hσ ⊢
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
      have hcard : (colorClassFinset (fun v => π (σ v)) c).card = (colorClassFinset σ (π.symm c)).card := by
        unfold colorClassFinset; congr 1; ext v; simp [Equiv.eq_symm_apply]
      rw [hcard]; exact (Finset.mem_filter.mp hσ).2 (π.symm c)
    refine gnm_regionII_le_of_oriented_sum A hM_lt.le (by positivity) hperm hF_sum hmA hEpos fun σ hσ => ?_
    have hr1_eq : max 500 (Nat.ceil (s / (Real.log (k : ℝ)) ^ 2)) = 500 := by
      refine max_eq_left (Nat.ceil_le.mpr ?_)
      push_cast
      rw [div_le_iff₀ (sq_pos_of_pos (by linarith only [hlogk_big]))]
      have h1 : (7 / 10 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith only [hlogk_ge, hlogn12]
      nlinarith only [hs_hi, h1, sq_nonneg (Real.log (n : ℝ))]
    have htcap_nn : 0 ≤ t_cap := by
      dsimp only [t_cap]; have : 1 / (2 * (k : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1])
      linarith only [this]
    have htcap_le1 : t_cap ≤ 1 := by dsimp only [t_cap]; linarith only [show (0 : ℝ) < 1 / (2 * (k : ℝ)) by positivity]
    have hk_015 : (10 : ℝ) ^ 8 ≤ (k : ℝ) ^ (15 / 100 : ℝ) := by
      have h1 : (10 : ℝ) ^ 14 ≤ (k : ℝ) ^ (15 / 100 : ℝ) := by
        have h94 : ((10 : ℝ) ^ 94) ≤ (k : ℝ) := by exact_mod_cast (show 10 ^ 94 ≤ k by omega)
        have h2 := Real.rpow_le_rpow (by positivity) h94 (by norm_num : (0 : ℝ) ≤ 15 / 100)
        have h3 : ((10 : ℝ) ^ 94) ^ (15 / 100 : ℝ) = (10 : ℝ) ^ ((94 : ℝ) * (15 / 100)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        have h4 : (10 : ℝ) ^ (14 : ℝ) ≤ (10 : ℝ) ^ ((94 : ℝ) * (15 / 100)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [show (10 : ℝ) ^ (14 : ℝ) = (10 : ℝ) ^ 14 by norm_cast] at h4
        linarith only [h2, h3, h4]
      linarith only [h1]
    have hs_le_k002 : s ≤ (k : ℝ) ^ (2 / 1000 : ℝ) := by
      have h1 : s ≤ (n : ℝ) ^ (15 / 10000 : ℝ) := by
        have h10 : (10 : ℝ) ≤ (n : ℝ) ^ (5 / 10000 : ℝ) := by
          have ha := Real.rpow_le_rpow (by positivity) hn001 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_mul hn_pos.le] at ha; norm_num at ha
          have hb : (10 : ℝ) ^ 3 ≤ ((10 : ℝ) ^ 6) ^ (1 / 2 : ℝ) := by
            rw [show ((10 : ℝ) ^ 6) = (10 : ℝ) ^ (6 : ℝ) by norm_cast, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith only [ha, hb]
        have hsp : (n : ℝ) ^ (5 / 10000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (15 / 10000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith only [hs_hi, h10, hlog2_le, hsp, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
      have h2 : (n : ℝ) ^ (15 / 10000 : ℝ) ≤ (k : ℝ) ^ (2 / 1000 : ℝ) := by
        have ha := Real.rpow_le_rpow (Real.rpow_pos_of_pos hn_pos _).le hk_rpow (by norm_num : (0 : ℝ) ≤ 2 / 1000)
        rw [← Real.rpow_mul hn_pos.le] at ha
        exact le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) ha
      exact le_trans h1 h2
    have hcore := regionII_oriented_sum_sharp_core (n := n) (M := M) (k := k) (t_cap := t_cap) (L2_cap := L2_cap) (δ := 1)
      zero_lt_one le_rfl hn hk94 hkn hM1 hM_lt hlogk_big hs_lo hk_015 hlogk_s
      (le_trans hqs_sharp (by norm_num))
      (by nlinarith only [hqM_sm, htcap_le1, hqM_pos])
      (by rw [hr1_eq]; push_cast; nlinarith only [hqM_sm, htcap_le1, hqM_pos])
      htcap_nn (by linarith only [htcap_le1, hs_lo])
      (by linarith only [hpM_sm])
      (by linarith only [hqM_sm])
      (by rw [hr1_eq]; push_cast; norm_num; linarith only [hqM_sm])
      (by rw [hr1_eq]; push_cast; linarith only [hs_ge_Clog, hlogn12])
      (by rw [hr1_eq]; push_cast
          have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have h1 : Real.exp 1 * s / 500 ≤ (k : ℝ) ^ (5 / 100 : ℝ) := by
            have ha : Real.exp 1 * s / 500 ≤ s := by nlinarith only [he, hs_pos]
            exact le_trans ha (le_trans hs_le_k002 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by norm_num)))
          have hsp : (k : ℝ) ^ (5 / 100 : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ)) = (k : ℝ) ^ (-(60 / 100 : ℝ)) := by rw [← Real.rpow_add hk_pos]; norm_num
          dsimp only [s] at h1
          linarith only [mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hk_pos (-(65 / 100 : ℝ))).le, hsp])
      (by rw [hr1_eq]; push_cast
          have h1 : s * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ 1 := by
            have hsp : (k : ℝ) ^ (2 / 1000 : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ)) = (k : ℝ) ^ (-(648 / 1000 : ℝ)) := by rw [← Real.rpow_add hk_pos]; norm_num
            have hle1 : (k : ℝ) ^ (-(648 / 1000 : ℝ)) ≤ 1 := by
              rw [Real.rpow_neg hk_pos.le, inv_eq_one_div]
              exact (div_le_one (Real.rpow_pos_of_pos hk_pos _)).mpr (Real.one_le_rpow (by exact_mod_cast hk1) (by norm_num))
            linarith only [mul_le_mul_of_nonneg_right hs_le_k002 (Real.rpow_pos_of_pos hk_pos (-(65 / 100 : ℝ))).le, hsp, hle1]
          dsimp only [s] at h1
          linarith only [h1, hlogk_big])
      (by rw [hr1_eq]; push_cast
          have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have h1 : Real.exp 1 * (s + t_cap) / 500 ≤ (k : ℝ) ^ (9 / 1000 : ℝ) := by
            have ha : Real.exp 1 * (s + t_cap) / 500 ≤ s := by nlinarith only [he, Real.exp_pos 1, hs_lo, htcap_le1]
            exact le_trans ha (le_trans hs_le_k002 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by norm_num)))
          have hsp : (k : ℝ) ^ (9 / 1000 : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ)) = (k : ℝ) ^ (-(20 / 1000 : ℝ)) := by rw [← Real.rpow_add hk_pos]; norm_num
          dsimp only [s] at h1
          linarith only [mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hk_pos (-(29 / 1000 : ℝ))).le, hsp])
      (by have h1 : q_M * s ≤ 3 * Real.log (n : ℝ) := by linarith only [(abs_le.mp hqs_sharp).2, hlogk_le, hlogn12]
          have h2 : 4000 * (3 * Real.log (n : ℝ)) ≤ (k : ℝ) ^ (86 / 100 : ℝ) := by
            have ha : 12000 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
              have h12 : (12000 : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by linarith only [hn001]
              have hlog1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := le_trans (by nlinarith only [hlogn12]) hlog2_le
              have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add hn_pos]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
              nlinarith only [h12, hlog1, hsp, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
            have hb : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) ^ (86 / 100 : ℝ) := by
              have hc := Real.rpow_le_rpow (Real.rpow_pos_of_pos hn_pos _).le hk_rpow (by norm_num : (0 : ℝ) ≤ 86 / 100)
              rw [← Real.rpow_mul hn_pos.le] at hc
              exact le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) hc
            linarith only [ha, hb]
          have hmul := mul_le_mul_of_nonneg_right (show 4000 * q_M * s ≤ (k : ℝ) ^ (86 / 100 : ℝ) by linarith only [h1, h2]) (Real.rpow_pos_of_pos hk_pos (-(86 / 100 : ℝ))).le
          rw [← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero] at hmul; exact hmul)
      (by linarith only [hs_ge_Clog, hlogn12])
      rfl σ hσ
    simpa only [show (1 + 1 : ℝ) = 2 by norm_num] using hcore
  -- Region III: `R_III ≤ n^{-1/20}` via `gnm_secondMomentRegion_le_of_profile_avg` + `equitable_regionIII_profile_avg_dense_C`!
  have hRIII : gnmSecondMomentRegion (n := n) (m := M) A (isRegionIII 3 (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hprof_inv : ∀ σ τ : Fin n → Fin k, (∀ c : Fin k, (colorClassFinset σ c).card = (colorClassFinset τ c).card) → (σ ∈ A ↔ τ ∈ A) := fun σ τ hc => by
      simp only [A, tameColorings, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> (intro ⟨h1, h2⟩; refine ⟨fun c => ?_, ?_⟩)
      · rw [← hc c]; exact h1 c
      · simpa only [← hc] using h2
      · rw [hc c]; exact h1 c
      · simpa only [← hc] using h2
    refine gnm_secondMomentRegion_le_of_profile_avg A (isRegionIII 3 (1 / 4 : ℝ)) hM_lt.le hprof_inv hF_sum hmA hEpos fun σ hσ τ₀ hτ₀ => ?_
    have ht1 : t_cap ≤ 1 := by dsimp only [t_cap]; linarith only [show (0 : ℝ) < 1 / (2 * (k : ℝ)) by positivity]
    exact equitable_regionIII_profile_avg_dense_C hC2 hn (by omega) hkn hM1 hM_lt hsmax_1 hk_rpow hsmax_rpow
      hlogn hn001 hlog_rpow hpM_hi hpM_s2 (by linarith only [(abs_le.mp hqs_sharp).1]) (by linarith only [(abs_le.mp hqs_sharp).2])
      hsmax_le hs_lo hs_hi hlogk_s σ τ₀
      (fun i => le_trans ((Finset.mem_filter.mp hσ).2.1 i) ht1)
      (fun j => le_trans ((Finset.mem_filter.mp hτ₀).2.1 j) ht1)
      (fun i => by exact_mod_cast (show ((colorClassFinset σ i).card : ℝ) ≤ (s_max : ℝ) by linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 i)).2, ht1, hsmax_ge]))
      (fun j => by exact_mod_cast (show ((colorClassFinset τ₀ j).card : ℝ) ≤ (s_max : ℝ) by linarith only [(abs_le.mp ((Finset.mem_filter.mp hτ₀).2.1 j)).2, ht1, hsmax_ge]))
  have hn20_le : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le hlogn_pos (le_trans hlog_rpow (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
  rw [hE_eq, hE2_eq]
  refine ⟨hEpos, ?_⟩
  rw [hdecomp]
  dsimp only [s] at hRII ⊢
  linarith only [hRI, hRII, hRIII, hn20_le, show 2 / Real.log (n : ℝ) = 2 * (1 / Real.log (n : ℝ)) by ring]

set_option maxHeartbeats 1200000 in
/-- **Dense-Band Single-`n` Window Lower-Tail & Second-Moment Closure for Arbitrary `C ≥ 2`:**
Deterministic single-`n` analogue of `equitable_window_lower_and_second_moment` covering the dense
regime `1 / log n ≤ p ≤ C / log n` (for ANY fixed `C ≥ 2`), with ZERO `p ≤ 2 / log n` ceiling! -/
theorem equitable_window_lower_and_second_moment_dense_C {C : ℝ} (hC2 : 2 ≤ C)
    {n : ℕ} {p ω : ℝ}
    (hn : 10000 ≤ n)
    (hlogn : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 6 * (2 * C) ^ 2) ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hp_lo : 1 / Real.log (n : ℝ) ≤ p)
    (hp_hi : p ≤ C / Real.log (n : ℝ))
    (hωlo : 4 ≤ ω) (hωhi : ω ≤ Real.log (n : ℝ)) (hωsp : ω * Real.sqrt p ≤ 1 / 100) :
    ∀ M_ref : ℕ, M_ref ≤ n.choose 2 →
      |(M_ref : ℝ) - p * (n.choose 2 : ℝ)| ≤ ω * Real.sqrt (p * (1 - p) * (n.choose 2 : ℝ)) + 1 →
      let K_eq := K_eq_gnm n M_ref (1 / ω)
      ∀ M : ℕ, M_ref ≤ M → M ≤ n.choose 2 →
        |(M : ℝ) - p * (n.choose 2 : ℝ)| ≤ ω * Real.sqrt (p * (1 - p) * (n.choose 2 : ℝ)) →
        (∑ k' ∈ Finset.Ico 1 K_eq, Z_eq_gnm n M k' ≤ 2 / ω) ∧
        0 < gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ)) ∧
        gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2)
            / (gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ))) ^ 2
          ≤ 1 + 3 / Real.log (n : ℝ) := by
  intro M_ref hMref_le hMref_win K_eq M hMref_M hM_le hM_win
  set N := n.choose 2
  set k := K_eq + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn
  have hlogn2C2 : (10 : ℝ) ^ 6 * (2 * C) ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have h2C2 : 2 ≤ 2 * C := by linarith only [hC2]
  have h2C_div_log : 2 * C / Real.log (n : ℝ) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [div_le_div_iff₀ hlogn_pos (by positivity)]
    have h1 : 2 * C ≤ (2 * C) ^ 2 := by nlinarith only [h2C2]
    nlinarith only [hlogn2C2, h1]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hn_pos]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  have hp_sm : p ≤ 1 / (10 : ℝ) ^ 6 := le_trans hp_hi (by linarith only [h2C_div_log, show C / Real.log (n : ℝ) ≤ 2 * C / Real.log (n : ℝ) by exact div_le_div_of_nonneg_right (by linarith only [hC2]) hlogn_pos.le])
  have hp_lt1 : p < 1 := by linarith only [hp_sm]
  have hlog_le_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := le_trans (by nlinarith only [hlogn12]) hlog2_le
  have hwin_sm : ω * Real.sqrt (p * (1 - p) * (N : ℝ)) + 1 ≤ (1 / 4 : ℝ) * (p * (N : ℝ)) := by
    have hpN_ge : (n : ℝ) ^ 2 / (4 * Real.log (n : ℝ)) ≤ p * (N : ℝ) := by
      have hm := mul_le_mul hp_lo hN_ge (by positivity) (by positivity)
      linarith only [hm, show 1 / Real.log (n : ℝ) * ((n : ℝ) ^ 2 / 4) = (n : ℝ) ^ 2 / (4 * Real.log (n : ℝ)) by ring]
    have hsq : Real.sqrt (p * (1 - p) * (N : ℝ)) ≤ Real.sqrt (p * (N : ℝ)) := Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg p])
    have hsb : 8 * Real.log (n : ℝ) ≤ Real.sqrt (p * (N : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have h1 : 64 * (Real.log (n : ℝ)) ^ 2 * (4 * Real.log (n : ℝ)) ≤ (n : ℝ) ^ 2 := by
        have ha : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
          have h1 := pow_le_pow_left₀ hlogn_pos.le hlog_le_rpow 3
          have h2 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ (3 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          linarith only [h1, h2]
        have hb : (256 : ℝ) * (n : ℝ) ^ (3 / 1000 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
          have hc : (256 : ℝ) ≤ (n : ℝ) ^ (1997 / 1000 : ℝ) := le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          have hsp : (n : ℝ) ^ (1997 / 1000 : ℝ) * (n : ℝ) ^ (3 / 1000 : ℝ) = (n : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          have hm := mul_le_mul_of_nonneg_right hc (Real.rpow_pos_of_pos hn_pos (3 / 1000 : ℝ)).le
          linarith only [hm, hsp]
        rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 by norm_cast] at hb
        linarith only [mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 256), hb,
          show 64 * (Real.log (n : ℝ)) ^ 2 * (4 * Real.log (n : ℝ)) = 256 * (Real.log (n : ℝ)) ^ 3 by ring]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log (n : ℝ))).mpr h1
      have hsq_eq : (8 * Real.log (n : ℝ)) ^ 2 = 64 * (Real.log (n : ℝ)) ^ 2 := by ring
      nlinarith only [hpN_ge, h2, hsq_eq, hlogn_pos]
    have h1 : ω * Real.sqrt (p * (N : ℝ)) ≤ (1 / 8 : ℝ) * (p * (N : ℝ)) := by
      have hb := mul_le_mul_of_nonneg_right (by linarith only [hωhi, hsb] : ω ≤ (1 / 8 : ℝ) * Real.sqrt (p * (N : ℝ))) (Real.sqrt_nonneg (p * (N : ℝ)))
      rwa [mul_assoc, Real.mul_self_sqrt (by positivity)] at hb
    have h2 : (1 : ℝ) ≤ (1 / 8 : ℝ) * (p * (N : ℝ)) := by
      have : (8 : ℝ) ≤ Real.sqrt (p * (N : ℝ)) := by linarith only [hsb, hlogn12]
      nlinarith [Real.sq_sqrt (show 0 ≤ p * (N : ℝ) by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsq (by linarith only [hωlo] : 0 ≤ ω), h1, h2]
  have hwindow_p : ∀ M' : ℕ, M' ≤ N → |(M' : ℝ) - p * (N : ℝ)| ≤ ω * Real.sqrt (p * (1 - p) * (N : ℝ)) + 1 →
      1 ≤ M' ∧ M' < N ∧ (1 / 2 : ℝ) / Real.log (n : ℝ) ≤ (M' : ℝ) / (N : ℝ) ∧
      (M' : ℝ) / (N : ℝ) ≤ (2 * C) / Real.log (n : ℝ) ∧
      |(M' : ℝ) / (N : ℝ) - p| ≤ (ω * Real.sqrt (p * (1 - p) * (N : ℝ)) + 1) / (N : ℝ) := by
    intro M' _ hM'w
    have hM'lo : (3 / 4 : ℝ) * (p * (N : ℝ)) ≤ (M' : ℝ) := by linarith only [(abs_le.mp hM'w).1, hwin_sm]
    have hM'hi : (M' : ℝ) ≤ (5 / 4 : ℝ) * (p * (N : ℝ)) := by linarith only [(abs_le.mp hM'w).2, hwin_sm]
    have hM'1 : 1 ≤ M' := by exact_mod_cast (show (1 : ℝ) ≤ (M' : ℝ) by linarith only [hM'lo, hwin_sm, show 0 ≤ ω * Real.sqrt (p * (1 - p) * (N : ℝ)) by positivity])
    have hpM'_lo : (1 / 2 : ℝ) / Real.log (n : ℝ) ≤ (M' : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]
      have h1 := mul_le_mul_of_nonneg_right hp_lo hN_pos.le
      have hpos : 0 ≤ (1 / Real.log (n : ℝ)) * (N : ℝ) := by positivity
      linarith only [hM'lo, h1, hpos, show (1 / 2 : ℝ) / Real.log (n : ℝ) * (N : ℝ) = (1 / 2 : ℝ) * (1 / Real.log (n : ℝ) * (N : ℝ)) by ring]
    have hpM'_hi : (M' : ℝ) / (N : ℝ) ≤ (2 * C) / Real.log (n : ℝ) := by
      rw [div_le_iff₀ hN_pos]
      have h1 := mul_le_mul_of_nonneg_right hp_hi hN_pos.le
      have hpos : 0 ≤ (C / Real.log (n : ℝ)) * (N : ℝ) := by positivity
      linarith only [hM'hi, h1, hpos, show (2 * C) / Real.log (n : ℝ) * (N : ℝ) = 2 * ((C / Real.log (n : ℝ)) * (N : ℝ)) by ring]
    have hM'lt : M' < N := by exact_mod_cast (div_lt_one hN_pos).mp (lt_of_le_of_lt hpM'_hi (by linarith only [h2C_div_log]))
    have habs : |(M' : ℝ) / (N : ℝ) - p| ≤ (ω * Real.sqrt (p * (1 - p) * (N : ℝ)) + 1) / (N : ℝ) := by
      rw [abs_le]; constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hN_pos, add_mul, neg_mul, div_mul_cancel₀ _ hN_pos.ne']; linarith only [(abs_le.mp hM'w).1]
      · rw [sub_le_iff_le_add, div_le_iff₀ hN_pos, add_mul, div_mul_cancel₀ _ hN_pos.ne']; linarith only [(abs_le.mp hM'w).2]
    exact ⟨hM'1, hM'lt, hpM'_lo, hpM'_hi, habs⟩
  obtain ⟨hMref_1, hMref_lt, hpMref_lo, hpMref_hi, hpMref_abs⟩ := hwindow_p M_ref hMref_le hMref_win
  obtain ⟨hM_1, hM_lt, hpM_lo, hpM_hi, hpM_abs⟩ := hwindow_p M hM_le (by linarith only [hM_win])
  have hη_lo : 1 / Real.log (n : ℝ) ≤ 1 / ω := one_div_le_one_div_of_le (by linarith only [hωlo]) hωhi
  have hη_hi : 1 / ω ≤ 1 := (div_le_one (by linarith only [hωlo])).mpr (by linarith only [hωlo])
  have hloc_ref := threshold_qs_sharp_location_dense_C h2C2 hn hMref_1 hMref_lt hlogn hn001 hlog2_le
    (le_trans (div_le_div_of_nonneg_right (by norm_num) hlogn_pos.le) hpMref_lo) hpMref_hi hη_lo hη_hi
  dsimp only at hloc_ref
  obtain ⟨hK_lo_n84, hK94, hK_le_Keq, hKeqn, hs_eq_lo, _, _, hKeq_qs_ref⟩ := hloc_ref
  have hKeq94 : (10 : ℕ) ^ 94 + 1 ≤ K_eq := le_trans hK94 hK_le_Keq
  have hKeq1 : 1 ≤ K_eq := by omega
  have hKeq_lo_n84 : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (K_eq : ℝ) := le_trans hK_lo_n84 (by exact_mod_cast hK_le_Keq)
  have h200C : (200 * (2 * C)) / Real.log (n : ℝ) ≤ 1 / 1000 := by
    have h1 := mul_le_mul_of_nonneg_left h2C_div_log (by norm_num : (0 : ℝ) ≤ 200)
    linarith only [h1, show 200 * (2 * C / Real.log (n : ℝ)) = 200 * (2 * C) / Real.log (n : ℝ) by ring]
  set p_ref : ℝ := (M_ref : ℝ) / (N : ℝ)
  set q_ref : ℝ := -Real.log (1 - p_ref)
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  have hKeq_pos : (0 : ℝ) < (K_eq : ℝ) := Nat.cast_pos.mpr hKeq1
  have hlogKeq_ge : (84 / 100 : ℝ) * Real.log (n : ℝ) ≤ Real.log (K_eq : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hKeq_lo_n84; rwa [Real.log_rpow hn_pos] at this
  have hs_eq_big : (10 : ℝ) ^ 5 * Real.log (n : ℝ) ≤ (n : ℝ) / (K_eq : ℝ) := by
    have h1 : (1 / (5 * (2 * C))) * ((10 : ℝ) ^ 6 * (2 * C) ^ 2) * Real.log (n : ℝ) ≤ (1 / (5 * (2 * C))) * (Real.log (n : ℝ)) ^ 2 := by
      have ha := mul_le_mul_of_nonneg_left hlogn2C2 (show 0 ≤ 1 / (5 * (2 * C)) * Real.log (n : ℝ) by positivity)
      linarith only [ha, show 1 / (5 * (2 * C)) * Real.log (n : ℝ) * ((10 : ℝ) ^ 6 * (2 * C) ^ 2) = 1 / (5 * (2 * C)) * ((10 : ℝ) ^ 6 * (2 * C) ^ 2) * Real.log (n : ℝ) by ring,
        show 1 / (5 * (2 * C)) * Real.log (n : ℝ) * Real.log (n : ℝ) = 1 / (5 * (2 * C)) * (Real.log (n : ℝ)) ^ 2 by ring]
    have h2 : (10 : ℝ) ^ 5 * Real.log (n : ℝ) ≤ (1 / (5 * (2 * C))) * ((10 : ℝ) ^ 6 * (2 * C) ^ 2) * Real.log (n : ℝ) := by
      have hrew : (1 / (5 * (2 * C))) * ((10 : ℝ) ^ 6 * (2 * C) ^ 2) = 2 * (10 : ℝ) ^ 5 * (2 * C) := by field_simp [show (2 * C : ℝ) ≠ 0 by linarith only [h2C2]]; ring
      rw [hrew]; nlinarith only [h2C2, hlogn_pos]
    linarith only [hs_eq_lo, h1, h2]
  -- Part A: Lower tail `∑_{k'=1}^{K_eq - 1} Z_eq_gnm n M k' ≤ 2 / ω`!
  have hsum_lower : ∑ k' ∈ Finset.Ico 1 K_eq, Z_eq_gnm n M k' ≤ 2 / ω := by
    refine le_trans (Finset.sum_le_sum fun k' hk' => Z_eq_gnm_antitone_m (Finset.mem_Ico.mp hk').1 hMref_M hM_le) ?_
    set k_mid : ℕ := K_eq / 10
    have hkmid_1 : 1 ≤ k_mid := by omega
    have hkmid_le : k_mid ≤ K_eq := Nat.div_le_self K_eq 10
    have hKeq_spec := K_eq_gnm_spec (by omega : 1 ≤ n) hMref_lt.le hη_hi
    refine sum_Z_eq_gnm_lt_K_eq_le hKeqn hkmid_1 hkmid_le (by positivity) ?_ ?_ (fun _ => by rw [← one_div]; exact (hKeq_spec.2.2.2 (K_eq - 1) (by omega) (by omega)).le) ?_
    · intro k' hk'1 hk'lt
      refine Z_eq_gnm_small_k_le (by omega) hk'1 (by omega) hMref_lt ?_
      have hqref_s : (16 / 10 : ℝ) * Real.log (n : ℝ) ≤ q_ref * ((n : ℝ) / (K_eq : ℝ)) := by
        linarith only [(abs_le.mp hKeq_qs_ref).1, hlogKeq_ge, h200C, hlogn12]
      have hk'_le : (k' : ℝ) ≤ (K_eq : ℝ) / 10 := by
        have hR : 10 * (k' : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast (show 10 * k' ≤ K_eq by omega)
        linarith only [hR]
      have hdiv : 10 * ((n : ℝ) / (K_eq : ℝ)) ≤ (n : ℝ) / (k' : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hk'1)]
        have := mul_le_mul_of_nonneg_left hk'_le (show 0 ≤ (n : ℝ) / (K_eq : ℝ) by positivity)
        have hrw : (n : ℝ) / (K_eq : ℝ) * ((K_eq : ℝ) / 10) = (n : ℝ) / 10 := by field_simp [hKeq_pos.ne']
        linarith only [this, hrw]
      have hqref_pos : 0 < q_ref := by dsimp only [q_ref]; linarith only [log_one_sub_le (show p_ref < 1 by exact (div_lt_one hN_pos).mpr (by exact_mod_cast hMref_lt)), div_pos (Nat.cast_pos.mpr hMref_1) hN_pos]
      have hq1 : q_ref ≤ 1 := by
        have h1 : p_ref ≤ 1 / (10 : ℝ) ^ 6 := le_trans hpMref_hi h2C_div_log
        dsimp only [q_ref]; nlinarith only [le_log_one_sub_quad (by positivity : 0 ≤ p_ref) (by linarith only [h1]), h1, (by positivity : 0 ≤ p_ref)]
      have h1 := mul_le_mul_of_nonneg_left hdiv hqref_pos.le
      nlinarith only [h1, hqref_s, hq1, hlogn12]
    · intro k' hk'ge hk'lt
      have hk'1 : 1 ≤ k' := by omega
      have hk'n : k' ≤ n := by omega
      have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'1
      have hFeq_N8 : (equitableMonoPairs n k' : ℝ) ≤ (N : ℝ) / 8 := by
        have h1 := equitableMonoPairs_le_ns_half (n := n) hk'1
        have hs_n : (n : ℝ) / (k' : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast (show 1000 ≤ k' by omega))
        have h1n : (1 : ℝ) ≤ (n : ℝ) / 1000 := by
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith only [hnR]
        nlinarith only [h1, hs_n, h1n, hN_ge, hn_pos]
      have hM_N8 : (M_ref : ℝ) ≤ (N : ℝ) / 8 := by linarith only [(div_le_iff₀ hN_pos).mp (le_trans hpMref_hi (le_trans h2C_div_log (by norm_num : (1 : ℝ) / (10 : ℝ) ^ 6 ≤ 1 / 8))), hN_pos]
      have hFM : equitableMonoPairs n k' + M_ref ≤ N := by exact_mod_cast (show ((equitableMonoPairs n k' + M_ref : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hFeq_N8, hM_N8, hN_pos])
      have hqref_nn : 0 ≤ q_ref := by dsimp only [q_ref]; linarith only [log_one_sub_le (show p_ref < 1 by exact (div_lt_one hN_pos).mpr (by exact_mod_cast hMref_lt)), (by positivity : 0 ≤ p_ref)]
      have hqs_ge : 2 * Real.log (k' : ℝ) - 1 ≤ q_ref * ((n : ℝ) / (k' : ℝ)) := by
        have h1 : q_ref * ((n : ℝ) / (K_eq : ℝ)) ≤ q_ref * ((n : ℝ) / (k' : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le hk'_pos (by exact_mod_cast (show k' ≤ K_eq by omega))) hqref_nn
        have h2 : Real.log (k' : ℝ) ≤ Real.log (K_eq : ℝ) := Real.log_le_log hk'_pos (by exact_mod_cast (show k' ≤ K_eq by omega))
        linarith only [h1, h2, (abs_le.mp hKeq_qs_ref).1, h200C]
      have hs0_ge : (10 : ℝ) ^ 4 * Real.log (n : ℝ) ≤ ((n / (k' + 1) : ℕ) : ℝ) := by
        have h1 : (n : ℝ) / (K_eq : ℝ) ≤ (n : ℝ) / ((k' + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hn_pos.le (by positivity) (by exact_mod_cast (show k' + 1 ≤ K_eq by omega))
        have h2 : (n : ℝ) / ((k' + 1 : ℕ) : ℝ) - 1 < ((n / (k' + 1) : ℕ) : ℝ) := by
          have : n < (k' + 1) * (n / (k' + 1) + 1) := by have := Nat.div_add_mod n (k' + 1); have := Nat.mod_lt n (by omega : 0 < k' + 1); nlinarith
          have hR : (n : ℝ) < (((n / (k' + 1) : ℕ) : ℝ) + 1) * ((k' + 1 : ℕ) : ℝ) := by
            have hR' : (n : ℝ) < ((k' + 1 : ℕ) : ℝ) * (((n / (k' + 1) : ℕ) : ℝ) + 1) := by exact_mod_cast this
            linarith only [hR', mul_comm ((k' + 1 : ℕ) : ℝ) (((n / (k' + 1) : ℕ) : ℝ) + 1)]
          linarith only [(div_lt_iff₀ (by positivity : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ))).mpr hR]
        linarith only [hs_eq_big, h1, h2, hlogn12]
      by_cases hsq : n / k' ≤ k'
      · have hs0_1 : 1 ≤ n / k' := le_trans (by exact_mod_cast (show (1 : ℝ) ≤ ((n / (k' + 1) : ℕ) : ℝ) by linarith only [hs0_ge, hlogn12])) (Nat.div_le_div_left (Nat.le_succ k') (by omega))
        have hst := zero_stirling_step_eq_ge_sqrt (by omega) hk'1 hk'n hs0_1 hsq hMref_lt hFM
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n M_ref k')) hst
        have hε_le : max 0 (2 * Real.log (k' : ℝ) - q_ref * ((n : ℝ) / (k' : ℝ))) ≤ 1 := max_le zero_le_one (by linarith only [hqs_ge])
        have hs0_k' : (10 : ℝ) ^ 4 * Real.log (n : ℝ) ≤ ((n / k' : ℕ) : ℝ) := le_trans hs0_ge (by exact_mod_cast Nat.div_le_div_left (Nat.le_succ k') (by omega))
        have hlogs0 : 2 ≤ Real.log ((n / k' : ℕ) : ℝ) := by
          have h1 : Real.exp 2 ≤ ((n / k' : ℕ) : ℝ) := by
            have : Real.exp 2 ≤ 10 := by have := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 2; rw [← Real.exp_natCast_mul] at this; norm_num at this; linarith
            linarith only [this, hs0_k', hlogn12]
          have := Real.log_le_log (Real.exp_pos 2) h1; rwa [Real.log_exp] at this
        nlinarith only [hε_le, hs0_k', hlogs0, hlogn12]
      · push Not at hsq
        have hst := zero_stirling_step_eq_lt_sqrt hn (by omega : 100 ≤ k') hsq (by linarith only [hs0_ge, hlogn12]) hMref_lt hFM hqs_ge
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n M_ref k')) hst
        have hlogk' : 1 ≤ Real.log (k' : ℝ) := by
          have hk100 : Real.exp 1 ≤ (k' : ℝ) := by
            have h100 : (100 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show 100 ≤ k' by omega)
            linarith [Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) hk100; rwa [Real.log_exp] at this
        nlinarith only [hs0_ge, hlogk', hlogn12]
    · have h1 : Real.exp ((n : ℝ) * Real.log (n : ℝ)) ≥ (n : ℝ) ^ 2 * (2 * Real.log (n : ℝ)) := by
        have h2 : (n : ℝ) * Real.log (n : ℝ) ≥ 4 * Real.log (n : ℝ) := by
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hnR, hlogn_pos]
        have h3 : Real.exp (4 * Real.log (n : ℝ)) = (n : ℝ) ^ (4 : ℕ) := by rw [show (4 : ℝ) * Real.log (n : ℝ) = ((4 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hn_pos]
        have h4 : (n : ℝ) ^ 2 * (2 * Real.log (n : ℝ)) ≤ (n : ℝ) ^ (4 : ℕ) := by
          have hl : 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 10 ≤ n by omega)
            nlinarith only [Real.log_le_self hn_pos.le, hn10]
          nlinarith only [hl, sq_pos_of_pos hn_pos]
        exact le_trans h4 (h3 ▸ Real.exp_le_exp.mpr h2)
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      have h2 : (n : ℝ) / Real.exp ((n : ℝ) * Real.log (n : ℝ)) ≤ (1 / 2 : ℝ) * (1 / Real.log (n : ℝ)) := by
        rw [div_le_iff₀ (Real.exp_pos _)]
        have hrew : (1 / 2 : ℝ) * (1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 * (2 * Real.log (n : ℝ))) = (n : ℝ) ^ 2 := by field_simp [hlogn_pos.ne']
        have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 / 2 : ℝ) * (1 / Real.log (n : ℝ)) by positivity)
        linarith only [hm, hrew, show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith only [hn_ge1]]
      rw [← one_div]; exact le_trans h2 (mul_le_mul_of_nonneg_left hη_lo (by norm_num))
  -- Part B: Lower bound `Z_eq_gnm n M k ≥ Real.exp (3 * s_k)`!
  have hk_1 : 1 ≤ k := by omega
  have hk_n : k ≤ n := by
    have hKeq_le_n2 : (K_eq : ℝ) ≤ (n : ℝ) / 2 := by
      have := (le_div_iff₀ hKeq_pos).mp (by linarith only [hs_eq_big, hlogn12] : (2 : ℝ) ≤ (n : ℝ) / (K_eq : ℝ)); linarith
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact_mod_cast (show ((K_eq + 1 : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; linarith only [hKeq_le_n2, hnR])
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_1
  set s_k : ℝ := (n : ℝ) / (k : ℝ)
  have hs_k_big : (5 : ℝ) * (10 : ℝ) ^ 4 * Real.log (n : ℝ) ≤ s_k := by
    have h2 : s_k = ((n : ℝ) / (K_eq : ℝ)) * ((K_eq : ℝ) / (k : ℝ)) := by dsimp only [s_k]; field_simp [hKeq_pos.ne', hk_pos.ne']
    have h1' : (10 / 11 : ℝ) ≤ (K_eq : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hk_pos]; dsimp only [k]; push_cast
      have hK10 : (10 : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast (show 10 ≤ K_eq by omega)
      linarith only [hK10]
    rw [h2]; nlinarith only [hs_eq_big, h1', hlogn12]
  have hZeq_ref_k : Real.exp (4 * s_k) ≤ Z_eq_gnm n M_ref k := by
    have hKeq_spec := K_eq_gnm_spec (by omega : 1 ≤ n) hMref_lt.le hη_hi
    have hZ_Keq : 1 / ω ≤ Z_eq_gnm n M_ref K_eq := hKeq_spec.2.2.1
    have hFeq_N8 : (equitableMonoPairs n K_eq : ℝ) ≤ (N : ℝ) / 8 := by
      have h1 := equitableMonoPairs_le_ns_half (n := n) hKeq1
      have hs_n : (n : ℝ) / (K_eq : ℝ) ≤ (n : ℝ) / 1000 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast (show 1000 ≤ K_eq by omega))
      have h1n : (1 : ℝ) ≤ (n : ℝ) / 1000 := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hnR]
      nlinarith only [h1, hs_n, h1n, hN_ge, hn_pos]
    have hM_N8 : (M_ref : ℝ) ≤ (N : ℝ) / 8 := by linarith only [(div_le_iff₀ hN_pos).mp (le_trans hpMref_hi (le_trans h2C_div_log (by norm_num : (1 : ℝ) / (10 : ℝ) ^ 6 ≤ 1 / 8))), hN_pos]
    have hFM : equitableMonoPairs n K_eq + M_ref ≤ N := by exact_mod_cast (show ((equitableMonoPairs n K_eq + M_ref : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hFeq_N8, hM_N8, hN_pos])
    have hstep_big : Z_eq_gnm n M_ref K_eq * Real.exp (5 * s_k) ≤ Z_eq_gnm n M_ref k := by
      have hs0_k : s_k - 1 < ((n / k : ℕ) : ℝ) := by
        have : n < k * (n / k + 1) := by have := Nat.div_add_mod n k; have := Nat.mod_lt n hk_1; nlinarith
        have hR : (n : ℝ) < (((n / k : ℕ) : ℝ) + 1) * (k : ℝ) := by
          have hR' : (n : ℝ) < (k : ℝ) * (((n / k : ℕ) : ℝ) + 1) := by exact_mod_cast this
          linarith only [hR', mul_comm (k : ℝ) (((n / k : ℕ) : ℝ) + 1)]
        linarith only [(div_lt_iff₀ hk_pos).mpr hR]
      have hs0_Keq : s_k - 1 ≤ ((n / K_eq : ℕ) : ℝ) := le_trans hs0_k.le (by exact_mod_cast Nat.div_le_div_left (Nat.le_succ K_eq) hKeq1)
      have hs0_ge10 : (10 : ℝ) ^ 4 * Real.log (n : ℝ) ≤ ((n / k : ℕ) : ℝ) := by linarith only [hs0_k, hs_k_big, hlogn12]
      by_cases hsq : n / K_eq ≤ K_eq
      · have hs0_1 : 1 ≤ n / K_eq := by exact_mod_cast (show (1 : ℝ) ≤ ((n / K_eq : ℕ) : ℝ) by linarith only [hs0_Keq, hs_k_big, hlogn12])
        have hst := zero_stirling_step_eq_ge_sqrt (by omega) hKeq1 hKeqn hs0_1 hsq hMref_lt hFM
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n M_ref K_eq)) hst
        have hε_le : max 0 (2 * Real.log (K_eq : ℝ) - q_ref * ((n : ℝ) / (K_eq : ℝ))) ≤ 1 :=
          max_le zero_le_one (by linarith only [(abs_le.mp hKeq_qs_ref).1, h200C])
        have hlogs0 : 12 ≤ Real.log ((n / K_eq : ℕ) : ℝ) := by
          have h1 : Real.exp 12 ≤ ((n / K_eq : ℕ) : ℝ) := by
            have he12 : Real.exp 12 ≤ (10 : ℝ) ^ 6 := by
              have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 12
              rw [← Real.exp_natCast_mul] at h2; norm_num at h2; linarith
            linarith only [he12, hs0_Keq, hs_k_big, hlogn12]
          have := Real.log_le_log (Real.exp_pos 12) h1; rwa [Real.log_exp] at this
        have hs0_ge_910 : (9 / 10 : ℝ) * s_k ≤ ((n / K_eq : ℕ) : ℝ) := by linarith only [hs0_Keq, hs_k_big, hlogn12]
        nlinarith only [hε_le, hlogs0, hs0_ge_910, hs_k_big, hlogn12]
      · push Not at hsq
        have hqs_ge : 2 * Real.log (K_eq : ℝ) - 1 ≤ q_ref * ((n : ℝ) / (K_eq : ℝ)) := by
          linarith only [(abs_le.mp hKeq_qs_ref).1, h200C]
        have hst := zero_stirling_step_eq_lt_sqrt hn (by omega : 100 ≤ K_eq) hsq (by linarith only [hs0_ge10, hlogn12]) hMref_lt hFM hqs_ge
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Z_eq_gnm_nonneg n M_ref K_eq)) hst
        have hs0_ge_910 : (9 / 10 : ℝ) * s_k ≤ ((n / k : ℕ) : ℝ) := by linarith only [hs0_k, hs_k_big, hlogn12]
        nlinarith only [hlogKeq_ge, hs0_ge_910, hlogn12]
    have h1 := le_trans (mul_le_mul_of_nonneg_right (le_trans hη_lo hZ_Keq) (Real.exp_pos _).le) hstep_big
    refine le_trans ?_ h1; rw [one_div_mul_eq_div, le_div_iff₀ hlogn_pos]
    have hlog_le_exp : Real.log (n : ℝ) ≤ Real.exp s_k := le_trans (by linarith only [hs_k_big, hlogn12] : Real.log (n : ℝ) ≤ s_k + 1) (Real.add_one_le_exp s_k)
    have hm := mul_le_mul_of_nonneg_left hlog_le_exp (Real.exp_pos (4 * s_k)).le
    rwa [← Real.exp_add, show 4 * s_k + s_k = 5 * s_k by ring] at hm
  have hZeq_M_k : Real.exp (3 * s_k) ≤ Z_eq_gnm n M k := by
    have hFeq_le : (equitableMonoPairs n k : ℝ) ≤ (n : ℝ) * (s_k + 1) / 2 := equitableMonoPairs_le_ns_half (n := n) hk_1
    have hs_n : s_k ≤ (n : ℝ) / 1000 := by dsimp only [s_k]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast (show 1000 ≤ k by omega))
    have h1n : (1 : ℝ) ≤ (n : ℝ) / 1000 := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hnR]
    have hF8 : (equitableMonoPairs n k : ℝ) ≤ (N : ℝ) / 8 := by nlinarith only [hFeq_le, hs_n, h1n, hN_ge, hn_pos]
    have hM8 : (M : ℝ) ≤ (N : ℝ) / 8 := by linarith only [(div_le_iff₀ hN_pos).mp (le_trans hpM_hi (le_trans h2C_div_log (by norm_num : (1 : ℝ) / (10 : ℝ) ^ 6 ≤ 1 / 8))), hN_pos]
    have hFM : equitableMonoPairs n k + M ≤ N := by exact_mod_cast (show ((equitableMonoPairs n k + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF8, hM8, hN_pos])
    have hwin := choose_sub_div_choose_window_ratio_ge (N := N) (F := equitableMonoPairs n k) hMref_M hFM hM_lt
    have htransfer : (1 - (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ)) ^ (M - M_ref) * Z_eq_gnm n M_ref k ≤ Z_eq_gnm n M k := by
      rw [Z_eq_gnm_eq_div_factorial, Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount hk_1, gnmExp_equitableColoringCount hk_1]
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwin (Nat.cast_nonneg (equitableColorings n k).card)) (Nat.cast_nonneg k.factorial)
      dsimp only [N] at hdiv ⊢
      linarith only [hdiv,
        show (1 - (equitableMonoPairs n k : ℝ) / ((n.choose 2 - M : ℕ) : ℝ)) ^ (M - M_ref) * (((equitableColorings n k).card : ℝ) * (((n.choose 2 - equitableMonoPairs n k).choose M_ref : ℕ) : ℝ) / ((n.choose 2).choose M_ref : ℝ) / (k.factorial : ℝ))
            = ((equitableColorings n k).card : ℝ) * ((1 - (equitableMonoPairs n k : ℝ) / ((n.choose 2 - M : ℕ) : ℝ)) ^ (M - M_ref) * ((((n.choose 2 - equitableMonoPairs n k).choose M_ref : ℕ) : ℝ) / ((n.choose 2).choose M_ref : ℝ))) / (k.factorial : ℝ) by ring,
        show ((equitableColorings n k).card : ℝ) * ((((n.choose 2 - equitableMonoPairs n k).choose M : ℕ) : ℝ) / ((n.choose 2).choose M : ℝ)) / (k.factorial : ℝ)
            = ((equitableColorings n k).card : ℝ) * (((n.choose 2 - equitableMonoPairs n k).choose M : ℕ) : ℝ) / ((n.choose 2).choose M : ℝ) / (k.factorial : ℝ) by ring]
    have hNM_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_le]; linarith only [hM8]
    have hNM_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := by linarith only [hNM_ge, hN_pos]
    have hx_le : (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hNM_pos (by norm_num)]; linarith only [hF8, hNM_ge, hN_pos]
    have hdrop_lb : Real.exp (-s_k) ≤ (1 - (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ)) ^ (M - M_ref) := by
      have hbase : Real.exp (-2 * ((equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ))) ≤ 1 - (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ) := by
        have hlog := le_log_one_sub_quad (show 0 ≤ (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ) by positivity) hx_le
        have := Real.exp_le_exp.mpr (show -2 * ((equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ)) ≤ Real.log (1 - (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ)) by nlinarith only [hlog, hx_le, show 0 ≤ (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ) by positivity])
        rwa [Real.exp_log (by linarith only [hx_le])] at this
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hbase (M - M_ref); rw [← Real.exp_natCast_mul] at hpow
      refine le_trans (Real.exp_le_exp.mpr ?_) hpow
      have hMdiff : ((M - M_ref : ℕ) : ℝ) ≤ 3 * ω * Real.sqrt (p * (N : ℝ)) := by
        rw [Nat.cast_sub hMref_M]
        have h1 : (M : ℝ) - (M_ref : ℝ) ≤ 2 * ω * Real.sqrt (p * (1 - p) * (N : ℝ)) + 1 := by linarith only [(abs_le.mp hM_win).2, (abs_le.mp hMref_win).1]
        have hsq : Real.sqrt (p * (1 - p) * (N : ℝ)) ≤ Real.sqrt (p * (N : ℝ)) := Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg p])
        have h1le : (1 : ℝ) ≤ ω * Real.sqrt (p * (N : ℝ)) := by
          have : (1 : ℝ) ≤ Real.sqrt (p * (N : ℝ)) := by rw [Real.le_sqrt zero_le_one (by positivity)]; norm_num; linarith only [hwin_sm, show 0 ≤ ω * Real.sqrt (p * (1 - p) * (N : ℝ)) by positivity]
          nlinarith only [this, hωlo]
        linarith only [h1, mul_le_mul_of_nonneg_left hsq (by linarith only [hωlo] : 0 ≤ ω), h1le]
      have hF_NM : (equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ) ≤ 4 * s_k / (n : ℝ) := by
        have h1' : (equitableMonoPairs n k : ℝ) ≤ (3 / 5 : ℝ) * (n : ℝ) * s_k := by nlinarith only [hFeq_le, hs_k_big, hlogn12, hn_pos]
        rw [div_le_div_iff₀ hNM_pos hn_pos]; nlinarith only [h1', hNM_ge, hN_ge, hs_k_big, hlogn12]
      have hprod : 2 * ((M - M_ref : ℕ) : ℝ) * ((equitableMonoPairs n k : ℝ) / ((N - M : ℕ) : ℝ)) ≤ s_k := by
        have ha := mul_le_mul hMdiff hF_NM (by positivity) (by positivity)
        have hsqN : Real.sqrt (p * (N : ℝ)) ≤ Real.sqrt p * (n : ℝ) := by
          rw [Real.sqrt_mul hp_pos.le]; exact mul_le_mul_of_nonneg_left (by rw [Real.sqrt_le_iff]; exact ⟨hn_pos.le, hN_le⟩) (Real.sqrt_nonneg _)
        have h1 : 2 * (3 * ω * Real.sqrt (p * (N : ℝ))) * (4 * s_k / (n : ℝ)) ≤ 24 * (ω * Real.sqrt p) * s_k := by
          have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqN (show 0 ≤ 2 * (3 * ω) by linarith only [hωlo])) (show 0 ≤ 4 * s_k / (n : ℝ) by positivity)
          have hrew : 2 * (3 * ω) * (Real.sqrt p * (n : ℝ)) * (4 * s_k / (n : ℝ)) = 24 * (ω * Real.sqrt p) * s_k := by field_simp [hn_pos.ne']; ring
          linarith only [hc, hrew, show 2 * (3 * ω * Real.sqrt (p * (N : ℝ))) * (4 * s_k / (n : ℝ)) = 2 * (3 * ω) * Real.sqrt (p * (N : ℝ)) * (4 * s_k / (n : ℝ)) by ring]
        nlinarith only [ha, h1, hωsp, hs_k_big, hlogn12]
      linarith only [hprod]
    have hmul := mul_le_mul hdrop_lb hZeq_ref_k (Real.exp_pos _).le (pow_nonneg (by linarith only [hx_le]) _)
    rw [← Real.exp_add] at hmul; refine le_trans (le_trans (le_of_eq ?_) hmul) htransfer; congr 1; ring
  -- Part C: Apply `equitable_second_moment_single_dense_C`!
  have hqs_M_k : |q_M * s_k - 2 * Real.log (k : ℝ)| ≤ 1 / 100 := by
    have hq_diff : |q_M - q_ref| * s_k ≤ 1 / 1000 := by
      have hp_diff : |p_M - p_ref| ≤ 2 * (ω * Real.sqrt (p * (1 - p) * (N : ℝ)) + 1) / (N : ℝ) := by
        have h1 : |p_M - p_ref| ≤ |p_M - p| + |p_ref - p| := by have := abs_sub_le p_M p p_ref; rwa [abs_sub_comm p p_ref] at this
        linarith only [h1, hpM_abs, hpMref_abs, show (ω * Real.sqrt (p * (1 - p) * (N : ℝ)) + 1) / (N : ℝ) + (ω * Real.sqrt (p * (1 - p) * (N : ℝ)) + 1) / (N : ℝ) = 2 * (ω * Real.sqrt (p * (1 - p) * (N : ℝ)) + 1) / (N : ℝ) by ring]
      have hpM_sm : p_M ≤ 1 / 10 := le_trans hpM_hi (le_trans h2C_div_log (by norm_num))
      have hpref_sm : p_ref ≤ 1 / 10 := le_trans hpMref_hi (le_trans h2C_div_log (by norm_num))
      have hq_lip : |q_M - q_ref| ≤ 2 * |p_M - p_ref| := by
        have h1 : ∀ a b : ℝ, a ≤ b → b ≤ 1 / 10 → 0 ≤ a → (-Real.log (1 - b)) - (-Real.log (1 - a)) ≤ 2 * (b - a) := fun a b hab hb ha => by
          have heq : (1 - a) / (1 - b) = 1 + (b - a) / (1 - b) := by field_simp [show (1 - b : ℝ) ≠ 0 by linarith]; ring
          have h2 : Real.log ((1 - a) / (1 - b)) = (-Real.log (1 - b)) - (-Real.log (1 - a)) := by rw [Real.log_div (by linarith) (by linarith)]; ring
          have h3 : Real.log (1 + (b - a) / (1 - b)) ≤ (b - a) / (1 - b) := by
            have hpos : 0 < 1 + (b - a) / (1 - b) := by
              have hba : 0 ≤ b - a := by linarith
              have h1b : 0 < 1 - b := by linarith
              positivity
            linarith [Real.log_le_sub_one_of_pos hpos]
          have h4 : (b - a) / (1 - b) ≤ 2 * (b - a) := by rw [div_le_iff₀ (by linarith)]; nlinarith
          rw [heq] at h2; linarith only [h2, h3, h4]
        rcases le_total p_M p_ref with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          have hqle : q_M ≤ q_ref := by dsimp only [q_M, q_ref]; linarith only [Real.log_le_log (show 0 < 1 - p_ref by linarith only [hpref_sm]) (show 1 - p_ref ≤ 1 - p_M by linarith only [hle])]
          rw [abs_of_nonpos (sub_nonpos.mpr hqle), neg_sub]; exact h1 p_M p_ref hle hpref_sm (by positivity)
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          have hqle : q_ref ≤ q_M := by dsimp only [q_M, q_ref]; linarith only [Real.log_le_log (show 0 < 1 - p_M by linarith only [hpM_sm]) (show 1 - p_M ≤ 1 - p_ref by linarith only [hle])]
          rw [abs_of_nonneg (sub_nonneg.mpr hqle)]; exact h1 p_ref p_M hle hpM_sm (by positivity)
      have hdev_n : ω * Real.sqrt (p * (1 - p) * (N : ℝ)) + 1 ≤ (n : ℝ) := by
        have hsq : Real.sqrt (p * (1 - p) * (N : ℝ)) ≤ Real.sqrt p * (n : ℝ) :=
          le_trans (Real.sqrt_le_sqrt (show p * (1 - p) * (N : ℝ) ≤ p * (n : ℝ) ^ 2 by
            have h1mp : 1 - p ≤ 1 := by linarith only [hp_pos]
            have h2 : p * (1 - p) ≤ p := by nlinarith only [hp_pos, h1mp]
            nlinarith only [h2, hN_le, hN_pos, hp_pos])) (by rw [Real.sqrt_mul hp_pos.le, Real.sqrt_sq hn_pos.le])
        have h1 : ω * (Real.sqrt p * (n : ℝ)) ≤ (1 / 100 : ℝ) * (n : ℝ) := by linarith only [mul_le_mul_of_nonneg_right hωsp hn_pos.le, show ω * (Real.sqrt p * (n : ℝ)) = ω * Real.sqrt p * (n : ℝ) by ring]
        have hn100 : (1 : ℝ) ≤ (99 / 100 : ℝ) * (n : ℝ) := by
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith only [hnR]
        linarith only [mul_le_mul_of_nonneg_left hsq (by linarith only [hωlo] : 0 ≤ ω), h1, hn100]
      have h1 : |q_M - q_ref| ≤ 16 / (n : ℝ) := by
        have ha : 2 * (ω * Real.sqrt (p * (1 - p) * (N : ℝ)) + 1) / (N : ℝ) ≤ 8 / (n : ℝ) := by rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hdev_n, hN_ge, hn_pos]
        linarith only [hq_lip, hp_diff, ha, show 2 * (8 / (n : ℝ)) = 16 / (n : ℝ) by ring]
      have h2 : s_k ≤ (n : ℝ) / 16000 := by dsimp only [s_k]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast (show 16000 ≤ k by omega))
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith only [hm, show 16 / (n : ℝ) * ((n : ℝ) / 16000) = 1 / 1000 by field_simp [hn_pos.ne']; ring]
    have hqref_diff : |q_ref * s_k - q_ref * ((n : ℝ) / (K_eq : ℝ))| ≤ 1 / 1000 := by
      have hle : s_k ≤ (n : ℝ) / (K_eq : ℝ) := div_le_div_of_nonneg_left hn_pos.le hKeq_pos (by exact_mod_cast (show K_eq ≤ k by omega))
      have hqref_nn : 0 ≤ q_ref := by dsimp only [q_ref]; linarith only [log_one_sub_le (show p_ref < 1 by exact (div_lt_one hN_pos).mpr (by exact_mod_cast hMref_lt)), (by positivity : 0 ≤ p_ref)]
      rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hle hqref_nn)), neg_sub]
      have heq : q_ref * ((n : ℝ) / (K_eq : ℝ)) - q_ref * s_k = (q_ref * ((n : ℝ) / (K_eq : ℝ))) / (k : ℝ) := by
        dsimp only [s_k, k]; push_cast; field_simp [hKeq_pos.ne', show (K_eq : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [heq]
      have hqs_ub : q_ref * ((n : ℝ) / (K_eq : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
        have hlogK_le : Real.log (K_eq : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hKeq_pos (by exact_mod_cast hKeqn)
        linarith only [(abs_le.mp hKeq_qs_ref).2, hlogK_le, h200C, hlogn12]
      have hk_big : 3000 * Real.log (n : ℝ) ≤ (k : ℝ) := by
        have h1 : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ) := le_trans hKeq_lo_n84 (by exact_mod_cast (show K_eq ≤ k by omega))
        have h2 : 3000 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) := by
          have h3 : (3000 : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by linarith only [hn001]
          have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (n : ℝ) ^ (84 / 100 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          nlinarith only [h3, hlog_le_rpow, hsp, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
        exact le_trans h2 h1
      rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith only [hqs_ub, hk_big]
    have hlog_diff : |2 * Real.log (k : ℝ) - 2 * Real.log (K_eq : ℝ)| ≤ 1 / 1000 := by
      have hle : Real.log (K_eq : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hKeq_pos (by exact_mod_cast (show K_eq ≤ k by omega))
      rw [abs_of_nonneg (by linarith only [hle])]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hKeq_pos); rw [Real.log_div hk_pos.ne' hKeq_pos.ne'] at h1
      have h2 : (k : ℝ) / (K_eq : ℝ) - 1 = 1 / (K_eq : ℝ) := by dsimp only [k]; push_cast; field_simp [hKeq_pos.ne']; ring
      have h3 : 2 / (K_eq : ℝ) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ hKeq_pos (by norm_num)]
        have hK2000 : (2000 : ℝ) ≤ (K_eq : ℝ) := by exact_mod_cast (show 2000 ≤ K_eq by omega)
        linarith only [hK2000]
      linarith only [h1, h2, h3, show 2 * (1 / (K_eq : ℝ)) = 2 / (K_eq : ℝ) by ring]
    have htri : |q_M * s_k - 2 * Real.log (k : ℝ)|
        ≤ |q_M - q_ref| * s_k + |q_ref * s_k - q_ref * ((n : ℝ) / (K_eq : ℝ))|
          + |q_ref * ((n : ℝ) / (K_eq : ℝ)) - 2 * Real.log (K_eq : ℝ)| + |2 * Real.log (k : ℝ) - 2 * Real.log (K_eq : ℝ)| := by
      rw [← show |q_M * s_k - q_ref * s_k| = |q_M - q_ref| * s_k by rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < s_k)]]
      have hA := abs_sub_le (q_M * s_k) (q_ref * s_k) (2 * Real.log (k : ℝ))
      have hB := abs_sub_le (q_ref * s_k) (q_ref * ((n : ℝ) / (K_eq : ℝ))) (2 * Real.log (k : ℝ))
      have hC := abs_sub_le (q_ref * ((n : ℝ) / (K_eq : ℝ))) (2 * Real.log (K_eq : ℝ)) (2 * Real.log (k : ℝ))
      rw [abs_sub_comm (2 * Real.log (K_eq : ℝ)) (2 * Real.log (k : ℝ))] at hC
      linarith only [hA, hB, hC]
    linarith only [htri, hq_diff, hqref_diff, hKeq_qs_ref, h200C, hlog_diff]
  have hsm := equitable_second_moment_single_dense_C h2C2 hn hk_1 hk_n hM_1 hM_lt hlogn hn001 hlog2_le hpM_lo hpM_hi hqs_M_k
    (le_trans (Real.one_le_exp (by positivity)) hZeq_M_k)
  refine ⟨hsum_lower, hsm.1, le_trans hsm.2 ?_⟩
  have hinv_le : (k.factorial : ℝ) / gnmExp n M (fun G => (equitableColoringCount G k : ℝ)) ≤ Real.exp (-3 * s_k) := by
    have h1 : Real.exp (3 * s_k) ≤ gnmExp n M (fun G => (equitableColoringCount G k : ℝ)) / (k.factorial : ℝ) := by
      simpa only [Z_eq_gnm_eq_div_factorial, equitableColoringCount] using hZeq_M_k
    rw [neg_mul, Real.exp_neg, ← one_div, div_le_div_iff₀ hsm.1 (Real.exp_pos _), one_mul]
    linarith only [(le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h1]
  have hrem : (k.factorial : ℝ) / gnmExp n M (fun G => (equitableColoringCount G k : ℝ)) * (4 * Real.exp (2 * s_k)) ≤ 1 / Real.log (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hinv_le (show 0 ≤ 4 * Real.exp (2 * s_k) by positivity)
    have h2 : Real.exp (-3 * s_k) * (4 * Real.exp (2 * s_k)) = 4 / Real.exp s_k := by
      rw [mul_comm _ (4 * _), mul_assoc, ← Real.exp_add, show 2 * s_k + -3 * s_k = -s_k by ring, Real.exp_neg, ← div_eq_mul_inv]
    have h3 : 4 / Real.exp s_k ≤ 1 / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ (Real.exp_pos _) hlogn_pos, one_mul]
      exact le_trans (by linarith only [hs_k_big, hlogn12] : 4 * Real.log (n : ℝ) ≤ s_k + 1) (Real.add_one_le_exp s_k)
    linarith only [h1, h2, h3]
  dsimp only [s_k] at hrem
  linarith only [hrem, show 1 + 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 1 + 3 / Real.log (n : ℝ) by ring]

/-- **Full-Range Uniform Equitable Window Lower-Tail & Second-Moment Closure for EVERY Fixed `C > 0`:**
Glues `equitable_window_lower_and_second_moment` (on `n^{-2/3} (log n)^2 ≤ p n ≤ 1 / log n`, via
pointwise clamping `min (p n) (1 / log n)`) with `equitable_window_lower_and_second_moment_dense_C`
(on `1 / log n ≤ p n ≤ C / log n`), covering ALL `p(n) ∈ [n^{-2/3} (log n)^2, C / log n]` seamlessly! -/
theorem equitable_window_lower_and_second_moment_upto_C {C : ℝ} (_hC0 : 0 < C)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ C / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hω_sqrtp : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt (p n) ≤ 1 / 100) :
    ∀ᶠ n : ℕ in atTop,
      ∀ M_ref : ℕ, M_ref ≤ n.choose 2 →
        |(M_ref : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) + 1 →
        let K_eq := K_eq_gnm n M_ref (1 / ω n)
        ∀ M : ℕ, M_ref ≤ M → M ≤ n.choose 2 →
          |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
          (∑ k' ∈ Finset.Ico 1 K_eq, Z_eq_gnm n M k' ≤ 2 / ω n) ∧
          0 < gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ)) ∧
          gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2)
              / (gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ))) ^ 2
            ≤ 1 + 3 / Real.log (n : ℝ) := by
  set C' : ℝ := max 2 C
  have hC'2 : 2 ≤ C' := le_max_left 2 C
  let p_lo : ℕ → ℝ := fun n => min (p n) (1 / Real.log (n : ℝ))
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 6 * (2 * C') ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_rpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hplo_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p_lo n := by
    filter_upwards [eventually_ge_atTop 10, hp_lo, hlog_big, hn001_big, hlog2_rpow] with n hn hlo hlog hn001 hlog2r
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog12]
    have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
    refine le_min hlo ?_
    rw [le_div_iff₀ hlog_pos]
    have hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := le_trans (by nlinarith only [hlog12]) hlog2_le
      have h2 := pow_le_pow_left₀ hlog_pos.le h1 3
      have h3 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ (3 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      exact le_trans (h3 ▸ h2) (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hn_pos]; norm_num
    have hm := mul_le_mul_of_nonneg_left hlog3 (Real.rpow_pos_of_pos hn_pos (-(2 / 3 : ℝ))).le
    linarith only [hm, hsp, show (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) = (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 3 by ring]
  have hplo_hi : ∀ᶠ n : ℕ in atTop, p_lo n ≤ (2 - 1) / Real.log (n : ℝ) :=
    Filter.Eventually.of_forall fun n => by
      dsimp only [p_lo]; rw [show (2 - 1 : ℝ) = 1 by norm_num]; exact min_le_right _ _
  have hplo_sqrt : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt (p_lo n) ≤ 1 / 100 := by
    filter_upwards [hω_top.eventually_ge_atTop (0 : ℝ), hω_sqrtp] with n hω0 hsp
    exact le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hω0) hsp
  have hlow := equitable_window_lower_and_second_moment (ε := 1) zero_lt_one (by norm_num) p_lo ω
    hplo_lo hplo_hi hω_top hω_ub hplo_sqrt
  filter_upwards [eventually_ge_atTop 10000, hlow, hp_hi, hlog_big, hn001_big, hlog2_rpow,
    hω_top.eventually_ge_atTop (4 : ℝ), hω_ub, hω_sqrtp] with n hn hlow_n hphi hlog hn001 hlog2r hω4 hωhi hωsp
  by_cases hle : p n ≤ 1 / Real.log (n : ℝ)
  · have hpeq : p_lo n = p n := min_eq_left hle
    simpa only [hpeq] using hlow_n
  · push Not at hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
    have hphi' : p n ≤ C' / Real.log (n : ℝ) := le_trans hphi (div_le_div_of_nonneg_right (le_max_right 2 C) (by linarith only [hlog12]))
    exact equitable_window_lower_and_second_moment_dense_C hC'2 hn hlog hn001 hlog2_le hle.le hphi' hω4 hωhi hωsp

/-- **UNCONDITIONAL PAPER 13 v3 THEOREM 1.8 (PERSISTENCE OF EXPLICIT 2-POINT CONCENTRATION OF `χ_eq`
PAST THE `2 / ln n` WALL FOR EVERY FIXED `C > 0`, IN BOTH `G(n, p)` AND `G(n, ⌊p C(n, 2)⌋)`):**
Directly on native Mathlib `SimpleGraph (Fin n)` and native `equitableChromaticNumber`: for EVERY
fixed `C > 0` (including arbitrarily large `C ≫ 2`, far above the ordinary-chromatic breakdown threshold
`2 / ln n`!), every `p(n) ∈ [n^{-2/3} (log n)^2, C / log n]`, and every `ω(n) → ∞` with `ω(n) ≤ log n`
and `ω(n) √p(n) ≤ 1 / 100`, at the SINGLE common threshold `K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)`,
BOTH `χ_eq(G(n, p(n)))` and `χ_eq(G(n, ⌊p(n) C(n, 2)⌋))` retain explicit 2-point concentration
`{K_eq, K_eq + 1}` with probability tending to `1`! -/
theorem main_thm_1_8_equitable_common_center {C : ℝ} (hC0 : 0 < C)
    (p ω : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ C / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hω_sqrtp : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt (p n) ≤ 1 / 100) :
    Tendsto
      (fun n : ℕ =>
        let K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        gnpProb n (p n) (fun G =>
          equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) ∧
    Tendsto
      (fun n : ℕ =>
        let K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        gnmProb n m (fun G =>
          equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) := by
  have heq_win := equitable_window_lower_and_second_moment_upto_C hC0 p ω hp_lo hp_hi hω_top hω_ub hω_sqrtp
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) (10 * C) ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  set δ : ℕ → ℝ := fun n => 3 / Real.log (n : ℝ)
  have hδ_zero : Tendsto δ atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
  have hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [eventually_ge_atTop 10, hp_lo, hlog_big] with n hn hlo hlog
    have : 0 < Real.log (n : ℝ) := by linarith only [le_trans (le_max_left _ _) hlog]
    exact lt_of_lt_of_le (by positivity) hlo
  have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
    filter_upwards [hp_hi, hlog_big] with n hhi hlog
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [le_trans (le_max_left _ _) hlog]
    have h1 : C / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hlog_pos (by norm_num)]; linarith only [le_trans (le_max_right _ _) hlog, hC0]
    linarith only [hhi, h1]
  have h1_sub : Tendsto (fun n : ℕ => 1 - 2 / ω n - δ n / (1 + δ n)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 2 / ω n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hω_top
    have h2 : Tendsto (fun n : ℕ => δ n / (1 + δ n)) atTop (nhds 0) := by
      have hden : Tendsto (fun n : ℕ => 1 + δ n) atTop (nhds 1) := by simpa using tendsto_const_nhds.add hδ_zero
      simpa [Pi.div_def] using hδ_zero.div hden one_ne_zero
    simpa using (tendsto_const_nhds.sub h1).sub h2
  have hwin_prob : ∀ᶠ n : ℕ in atTop,
      let K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
      ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        1 - 2 / ω n - δ n / (1 + δ n)
          ≤ gnmProb n M (fun G =>
              equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)) := by
    filter_upwards [eventually_ge_atTop 10000, heq_win, hp0, hp1, hlog_big, hω_top.eventually_ge_atTop (4 : ℝ)] with
      n hn heq_n hp0n hp1n hlog hω4
    dsimp only; intro M hM_le hM_win
    set N := n.choose 2
    set M_C := M_ceil n (p n) (ω n)
    set K_eq := K_eq_gnm n M_C (1 / ω n)
    have hlog12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
    have hMC_le_M : M_C ≤ M := Nat.ceil_le.mpr (max_le (Nat.cast_nonneg M) (by linarith only [(abs_le.mp hM_win).1]))
    have hMC_le_N : M_C ≤ N := le_trans hMC_le_M hM_le
    have hMC_win : |(M_C : ℝ) - p n * (N : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) + 1 := by
      have h1 : p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) ≤ (M_C : ℝ) := le_trans (le_max_right 0 _) (Nat.le_ceil _)
      have h2 : (M_C : ℝ) ≤ max 0 (p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) + 1 := (Nat.ceil_lt_add_one (le_max_left 0 _)).le
      have h3 : max 0 (p n * (N : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) ≤ p n * (N : ℝ) :=
        max_le (by positivity) (by linarith only [mul_nonneg (by linarith only [hω4] : 0 ≤ ω n) (Real.sqrt_nonneg (p n * (1 - p n) * (N : ℝ)))])
      rw [abs_le]; constructor <;> linarith only [h1, h2, h3, mul_nonneg (by linarith only [hω4] : 0 ≤ ω n) (Real.sqrt_nonneg (p n * (1 - p n) * (N : ℝ)))]
    obtain ⟨hsum_lo, hEpos, hrat⟩ := heq_n M_C hMC_le_N hMC_win M hMC_le_M hM_le hM_win
    have hKeq_spec := K_eq_gnm_spec (by omega : 1 ≤ n) hMC_le_N (show 1 / ω n ≤ 1 from (div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4]))
    have hlo_prob : 1 - 2 / ω n ≤ gnmProb n M (fun G => (K_eq : ℕ∞) ≤ equitableChromaticNumber G) :=
      le_trans (by linarith only [hsum_lo]) (gnmProb_equitableChromaticNumber_ge_of_sum (Nat.le_succ_of_le hKeq_spec.2.1) hM_le)
    have hEX2_pos : 0 < gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2) := by
      by_contra hle; push Not at hle
      have h0 : gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2) = 0 :=
        le_antisymm hle (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      have hsum0 : ∑ G ∈ graphsWithEdges n M, (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2 = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right (Nat.cast_pos.mpr (Nat.choose_pos hM_le)).ne'
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => sq_nonneg _)).mp hsum0
      have hE0 : gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ)) = 0 := by
        unfold gnmExp; rw [div_eq_zero_iff]; left; exact Finset.sum_eq_zero fun G hG => sq_eq_zero_iff.mp (hall0 G hG)
      linarith only [hEpos, hE0]
    have hδ_nn : 0 ≤ δ n := div_nonneg (by norm_num) (by linarith only [hlog12])
    have hhi_prob : 1 - δ n / (1 + δ n) ≤ gnmProb n M (fun G => equitableChromaticNumber G ≤ ((K_eq + 1 : ℕ) : ℕ∞)) := by
      have hpz := gnmProb_equitableChromaticNumber_le_of_second_moment (n := n) (m := M) (by omega : 1 ≤ K_eq + 1) hEX2_pos
      have hinv : 1 / (1 + δ n) ≤ (gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ))) ^ 2 / gnmExp n M (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by linarith only [hδ_nn]) hEX2_pos, one_mul]; linarith only [(div_le_iff₀ (pow_pos hEpos 2)).mp hrat]
      rw [show 1 - δ n / (1 + δ n) = 1 / (1 + δ n) by field_simp [show 1 + δ n ≠ 0 by linarith only [hδ_nn]]; ring]
      exact le_trans hinv hpz
    have hunion := gnmProb_union_le n M (fun G => ¬ (K_eq : ℕ∞) ≤ equitableChromaticNumber G) (fun G => ¬ equitableChromaticNumber G ≤ ((K_eq + 1 : ℕ) : ℕ∞))
    rw [gnmProb_compl hM_le, gnmProb_compl hM_le] at hunion
    have hcompl := gnmProb_compl hM_le (fun G => equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞))
    have hmono : gnmProb n M (fun G => ¬ (equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)))
        ≤ gnmProb n M (fun G => ¬ (K_eq : ℕ∞) ≤ equitableChromaticNumber G ∨ ¬ equitableChromaticNumber G ≤ ((K_eq + 1 : ℕ) : ℕ∞)) := by
      refine gnmProb_mono n M fun G hnot => ?_; by_contra hboth; push Not at hboth; apply hnot
      cases h : equitableChromaticNumber G with
      | top => rw [h] at hboth; exact (not_le_of_gt (WithTop.coe_lt_top (K_eq + 1)) hboth.2).elim
      | coe a =>
        rw [h] at hboth
        have h1 : K_eq ≤ a := by exact_mod_cast hboth.1
        have h2 : a ≤ K_eq + 1 := by exact_mod_cast hboth.2
        rcases (show a = K_eq ∨ a = K_eq + 1 by omega) with rfl | rfl <;> simp
    linarith only [hlo_prob, hhi_prob, hunion, hcompl, hmono]
  constructor
  · have hwin_gnp := tendsto_gnpProb_edgeCard_window p ω hp0 hp1 hω_top
    have hprod_lim : Tendsto (fun n : ℕ => (1 - 2 / ω n - δ n / (1 + δ n)) *
        gnpProb n (p n) (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))))
        atTop (nhds 1) := by simpa using h1_sub.mul hwin_gnp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [hp0, hp1, hwin_prob] with n hp0n hp1n hwp
      set K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
      set W : SimpleGraph (Fin n) → Prop := fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
      rw [gnpProb_eq_sum_gnmProb n (p n) (fun G => equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)),
          gnpProb_eq_sum_gnmProb n (p n) W, Finset.mul_sum]
      refine Finset.sum_le_sum fun M hM => ?_
      have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
      have hwt_nn : 0 ≤ gnpProb n (p n) (fun G => G.edgeFinset.card = M) := gnpProb_nonneg hp0n.le hp1n.le _
      by_cases hMw : |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
      · have hind : gnmProb n M W = 1 := by
          rw [← gnmProb_univ hM_le]; unfold gnmProb; congr 1
          refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
          ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact and_iff_left_of_imp fun hcard => by dsimp only [W]; rwa [hcard]
        rw [hind, mul_one]; linarith only [mul_le_mul_of_nonneg_left (hwp M hM_le hMw) hwt_nn]
      · have hind : gnmProb n M W = 0 := by
          rw [gnmProb_eq_exp_indicator]; unfold gnmExp; rw [div_eq_zero_iff]; left
          exact Finset.sum_eq_zero fun G hG => by
            have hnot : ¬ W G := by dsimp only [W]; rwa [(Finset.mem_filter.mp hG).2]
            simp [hnot]
        rw [hind, mul_zero, mul_zero]; exact mul_nonneg hwt_nn (gnmProb_nonneg n M _)
    · filter_upwards [hp0, hp1] with n hp0n hp1n; exact gnpProb_le_one hp0n.le hp1n.le _
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1_sub tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 10000, hp0, hp1, hp_lo, hp_hi, hlog_big, hω_top.eventually_ge_atTop (4 : ℝ), hwin_prob] with
        n hn hp0n hp1n hplo hphi hlog hω4 hwp
      set m := Nat.floor (p n * (n.choose 2 : ℝ))
      have hm_le : m ≤ n.choose 2 := Nat.floor_le_of_le (by nlinarith only [hp1n, (Nat.cast_nonneg (n.choose 2) : (0 : ℝ) ≤ _)])
      have hm_win : |(m : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
        have h1 : (m : ℝ) ≤ p n * (n.choose 2 : ℝ) := Nat.floor_le (by positivity)
        have h2 : p n * (n.choose 2 : ℝ) - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (p n * (n.choose 2 : ℝ))]
        have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
          rw [choose_two_cast]
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hnR]
        have hlog12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
          rw [Real.le_sqrt zero_le_one (by positivity)]; norm_num
          have h1mp : (1 / 2 : ℝ) ≤ 1 - p n := by
            have : C / Real.log (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith only [hlog12]) (by norm_num)]; linarith only [le_trans (le_max_right _ _) hlog, hC0]
            linarith only [hphi, this]
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          have hpN_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ p n * (n.choose 2 : ℝ) := by
            have hm := mul_le_mul hplo hN_ge (by positivity) (by positivity)
            rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast] at hm
            rw [show (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (2 : ℝ) / 4) = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 by ring, hsp] at hm
            exact hm
          have hpN_big : (2 : ℝ) ≤ p n * (n.choose 2 : ℝ) := by nlinarith only [hpN_ge, Real.one_le_rpow hn_ge1 (by norm_num : (0 : ℝ) ≤ 4 / 3), hlog12]
          nlinarith only [hpN_big, h1mp, hp0n]
        rw [abs_le]; constructor <;> nlinarith only [h1, h2, hsq1, hω4]
      exact hwp m hm_le hm_win
    · filter_upwards [hp0, hp1] with n hp0n hp1n
      exact gnmProb_le_one (Nat.floor_le_of_le (by nlinarith only [hp1n, (Nat.cast_nonneg (n.choose 2) : (0 : ℝ) ≤ _)])) _

/-- **UNCONDITIONAL PAPER 13 v3 THEOREM 1.8 IN `G(n, m)` FOR ANY SEQUENCE `m(n)` UP TO `C / ln n`:**
For EVERY fixed `C > 0`, every `m(n)` with `n^{-2/3} (log n)^2 ≤ m(n) / C(n, 2) ≤ C / log n`, and
every `ω(n) → ∞` with `ω(n) ≤ log n` and `ω(n) √(m(n) / C(n, 2)) ≤ 1 / 100`,
`χ_eq(G(n, m(n))) ∈ {K_eq, K_eq + 1}` whp at `K_eq := K_eq_gnm n (m n) (1 / ω n)`! -/
theorem main_thm_1_8_equitable_gnm {C : ℝ} (hC0 : 0 < C)
    (m : ℕ → ℕ) (ω : ℕ → ℝ)
    (hm_le : ∀ᶠ n : ℕ in atTop, m n ≤ n.choose 2)
    (hm_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m n : ℝ) / (n.choose 2 : ℝ))
    (hm_hi : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / (n.choose 2 : ℝ) ≤ C / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hω_sqrtp : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt ((m n : ℝ) / (n.choose 2 : ℝ)) ≤ 1 / 100) :
    Tendsto
      (fun n : ℕ =>
        let K_eq := K_eq_gnm n (m n) (1 / ω n)
        gnmProb n (m n) (fun G =>
          equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) := by
  let p : ℕ → ℝ := fun n => (m n : ℝ) / (n.choose 2 : ℝ)
  have heq_win := equitable_window_lower_and_second_moment_upto_C hC0 p ω hm_lo hm_hi hω_top hω_ub hω_sqrtp
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
  set δ : ℕ → ℝ := fun n => 3 / Real.log (n : ℝ)
  have hδ_zero : Tendsto δ atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
  have h1_sub : Tendsto (fun n : ℕ => 1 - 2 / ω n - δ n / (1 + δ n)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 2 / ω n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hω_top
    have h2 : Tendsto (fun n : ℕ => δ n / (1 + δ n)) atTop (nhds 0) := by
      have hden : Tendsto (fun n : ℕ => 1 + δ n) atTop (nhds 1) := by simpa using tendsto_const_nhds.add hδ_zero
      simpa [Pi.div_def] using hδ_zero.div hden one_ne_zero
    simpa using (tendsto_const_nhds.sub h1).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1_sub tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 10000, hm_le, heq_win, hlog_big, hω_top.eventually_ge_atTop (4 : ℝ)] with
      n hn hmn heq_n hlog hω4
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hwin_m : |(m n : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
      rw [show p n * (n.choose 2 : ℝ) = (m n : ℝ) from div_mul_cancel₀ _ hN_pos.ne', sub_self, abs_zero]
      exact mul_nonneg (by linarith only [hω4]) (Real.sqrt_nonneg _)
    set K_eq := K_eq_gnm n (m n) (1 / ω n)
    obtain ⟨hsum_lo, hEpos, hrat⟩ := heq_n (m n) hmn (by linarith only [hwin_m]) (m n) le_rfl hmn hwin_m
    have hKeq_spec := K_eq_gnm_spec (by omega : 1 ≤ n) hmn (show 1 / ω n ≤ 1 from (div_le_one (by linarith only [hω4])).mpr (by linarith only [hω4]))
    have hlo_prob : 1 - 2 / ω n ≤ gnmProb n (m n) (fun G => (K_eq : ℕ∞) ≤ equitableChromaticNumber G) :=
      le_trans (by linarith only [hsum_lo]) (gnmProb_equitableChromaticNumber_ge_of_sum (Nat.le_succ_of_le hKeq_spec.2.1) hmn)
    have hEX2_pos : 0 < gnmExp n (m n) (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2) := by
      by_contra hle; push Not at hle
      have h0 : gnmExp n (m n) (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2) = 0 :=
        le_antisymm hle (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      have hsum0 : ∑ G ∈ graphsWithEdges n (m n), (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2 = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right (Nat.cast_pos.mpr (Nat.choose_pos hmn)).ne'
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => sq_nonneg _)).mp hsum0
      have hE0 : gnmExp n (m n) (fun G => (equitableColoringCount G (K_eq + 1) : ℝ)) = 0 := by
        unfold gnmExp; rw [div_eq_zero_iff]; left; exact Finset.sum_eq_zero fun G hG => sq_eq_zero_iff.mp (hall0 G hG)
      linarith only [hEpos, hE0]
    have hδ_nn : 0 ≤ δ n := div_nonneg (by norm_num) (by linarith only [hlog])
    have hhi_prob : 1 - δ n / (1 + δ n) ≤ gnmProb n (m n) (fun G => equitableChromaticNumber G ≤ ((K_eq + 1 : ℕ) : ℕ∞)) := by
      have hpz := gnmProb_equitableChromaticNumber_le_of_second_moment (n := n) (m := m n) (by omega : 1 ≤ K_eq + 1) hEX2_pos
      have hinv : 1 / (1 + δ n) ≤ (gnmExp n (m n) (fun G => (equitableColoringCount G (K_eq + 1) : ℝ))) ^ 2 / gnmExp n (m n) (fun G => (equitableColoringCount G (K_eq + 1) : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by linarith only [hδ_nn]) hEX2_pos, one_mul]; linarith only [(div_le_iff₀ (pow_pos hEpos 2)).mp hrat]
      rw [show 1 - δ n / (1 + δ n) = 1 / (1 + δ n) by field_simp [show 1 + δ n ≠ 0 by linarith only [hδ_nn]]; ring]
      exact le_trans hinv hpz
    have hunion := gnmProb_union_le n (m n) (fun G => ¬ (K_eq : ℕ∞) ≤ equitableChromaticNumber G) (fun G => ¬ equitableChromaticNumber G ≤ ((K_eq + 1 : ℕ) : ℕ∞))
    rw [gnmProb_compl hmn, gnmProb_compl hmn] at hunion
    have hcompl := gnmProb_compl hmn (fun G => equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞))
    have hmono : gnmProb n (m n) (fun G => ¬ (equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞)))
        ≤ gnmProb n (m n) (fun G => ¬ (K_eq : ℕ∞) ≤ equitableChromaticNumber G ∨ ¬ equitableChromaticNumber G ≤ ((K_eq + 1 : ℕ) : ℕ∞)) := by
      refine gnmProb_mono n (m n) fun G hnot => ?_; by_contra hboth; push Not at hboth; apply hnot
      cases h : equitableChromaticNumber G with
      | top => rw [h] at hboth; exact (not_le_of_gt (WithTop.coe_lt_top (K_eq + 1)) hboth.2).elim
      | coe a =>
        rw [h] at hboth
        have h1 : K_eq ≤ a := by exact_mod_cast hboth.1
        have h2 : a ≤ K_eq + 1 := by exact_mod_cast hboth.2
        rcases (show a = K_eq ∨ a = K_eq + 1 by omega) with rfl | rfl <;> simp
    linarith only [hlo_prob, hhi_prob, hunion, hcompl, hmono]
  · filter_upwards [hm_le] with n hmn; exact gnmProb_le_one hmn _

/-- **Convenient `G(n, p)` Corollary of Paper 13 v3 Theorem 1.8 (`chi_eq_two_point_upto_C`):**
For EVERY fixed `C > 0` and EVERY `p(n) ∈ [n^{-2/3} (log n)^2, C / log n]`, choosing the canonical
diverging sequence `ω(n) := min (Real.log (Real.log n)) (1 / (100 * Real.sqrt (p n)))`, there exists
an explicit integer sequence `K_eq(n)` such that BOTH `χ_eq(G(n, p(n)))` and `χ_eq(G(n, ⌊p(n) C(n, 2)⌋))`
concentrate on `{K_eq(n), K_eq(n) + 1}` whp! -/
theorem chi_eq_two_point_upto_C {C : ℝ} (hC0 : 0 < C)
    (p : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ C / Real.log (n : ℝ)) :
    ∃ K_eq : ℕ → ℕ,
      Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞))) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞))) atTop (nhds 1) := by
  let ω : ℕ → ℝ := fun n => min (Real.log (Real.log (n : ℝ))) (1 / (100 * Real.sqrt (p n)))
  have hω_top : Tendsto ω atTop atTop := by
    rw [tendsto_atTop]; intro B
    have hll_big : ∀ᶠ n : ℕ in atTop, B ≤ Real.log (Real.log (n : ℝ)) :=
      (Real.tendsto_log_atTop.comp tendsto_log_nat_atTop).eventually_ge_atTop B
    have hlog_big : ∀ᶠ n : ℕ in atTop, max 1 (C * (100 * max 1 B) ^ 2) ≤ Real.log (n : ℝ) := tendsto_log_nat_atTop.eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop 10, hp_lo, hp_hi, hlog_big, hll_big] with n hn hlo hhi hlog hll
    refine le_min hll ?_
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [le_trans (le_max_left _ _) hlog]
    have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hlo
    have hsq_pos : 0 < Real.sqrt (p n) := Real.sqrt_pos.mpr hp_pos
    have h1 : Real.sqrt (p n) ≤ 1 / (100 * max 1 B) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      refine le_trans hhi ?_
      rw [div_pow, one_pow, div_le_div_iff₀ hlog_pos (by positivity), one_mul]
      exact le_trans (le_max_right _ _) hlog
    have h2 : max 1 B ≤ 1 / (100 * Real.sqrt (p n)) := by
      rw [le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 100 * max 1 B by positivity)
      rw [mul_one_div_cancel (by positivity : (100 * max 1 B : ℝ) ≠ 0)] at hm
      linarith only [hm, show max 1 B * (100 * Real.sqrt (p n)) = 100 * max 1 B * Real.sqrt (p n) by ring]
    exact le_trans (le_max_right 1 B) h2
  have hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ) := by
    filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop (1 : ℝ)] with n hlog
    exact le_trans (min_le_left _ _) (Real.log_le_self (by linarith only [hlog]))
  have hω_sqrtp : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt (p n) ≤ 1 / 100 := by
    filter_upwards [eventually_ge_atTop 10, hp_lo, tendsto_log_nat_atTop.eventually_ge_atTop (1 : ℝ)] with n hn hlo hlog
    have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hlo
    have h1 : ω n * Real.sqrt (p n) ≤ (1 / (100 * Real.sqrt (p n))) * Real.sqrt (p n) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
    rwa [show 1 / (100 * Real.sqrt (p n)) * Real.sqrt (p n) = 1 / 100 by field_simp [(Real.sqrt_pos.mpr hp_pos).ne']] at h1
  exact ⟨fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n),
    main_thm_1_8_equitable_common_center hC0 p ω hp_lo hp_hi hω_top hω_ub hω_sqrtp⟩

end ChiGnpE2E
