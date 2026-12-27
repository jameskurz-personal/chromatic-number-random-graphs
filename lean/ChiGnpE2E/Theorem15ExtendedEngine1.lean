module

public import ChiGnpE2E.Theorem15Part2QuietPlanting
import Mathlib.Tactic

/-!
# Theorem 1.5 Extended `k`-Window Engine 1 (Tame Mass, Stirling Lower Bound, Engine 1 DP & Region I)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Single-scale building blocks for Paper 13 v3 Proposition 7.1 across the extended colour window
`k ∈ [K(n, M) + 1, c_n K(n, M)]` (and `[K_eq(n, M) + 1, c_n K_eq(n, M)]`):
- `extended_tame_mass_single`: tame + `L^2` mass equivalence under `200 ≤ q_M * s`.
- `extended_Z_eq_stirling_lower`: direct Stirling lower bound
  `exp(0.49 * (2 * log k - q_M * s) * n) ≤ Z_eq_gnm n M k` when `2 * log k - q_M * s > p_M^{1/4}`.
- `extendedCutoff`, `extended_engine1_dp_single`, `extended_generic_engine1_regionI_single`:
  Engine 1 backward Doob DP and Region I bound at raised cutoff
  `ρ_D = max(engine1Cutoff n s_max, ⌈10000 c_val √(log n)⌉)`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical BigOperators

/-! ### Part 2: Extended-Window Tame-Profile Mass Equivalence -/

set_option maxHeartbeats 600000 in
/-- **Extended-Window Tame-Profile Mass Equivalence in `G(n, M)`:**
Generalizes `engine1_tame_mass_single` from `(1/2) log n ≤ q_M * s` down to `200 ≤ q_M * s`,
covering the ENTIRE extended `k`-window `[K + 1, c_n K]` whenever `q_M ≤ 1 / 25000^2`! -/
theorem extended_tame_mass_single {n M k : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε2 : ε < 2)
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hM_pos : 1 ≤ M) (_hM_lt : M < n.choose 2)
    (hlogn : 100 ≤ Real.log (n : ℝ))
    (hp_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ))
    (hq_small : -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) ≤ 1 / (25000 : ℝ) ^ 2)
    (hs_lo : 200 / (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) ≤ (n : ℝ) / (k : ℝ))
    (hs_hi : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / 100)
    (hσ_small : 1 / Real.sqrt (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) ≤ (n : ℝ) / 10000)
    (hlogk_ge : (10 : ℝ) ^ 10 / ε ^ 2 ≤ Real.log (k : ℝ))
    (hhigh : Real.sqrt k * (1 / Real.sqrt (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))))
      * (3 / 4 : ℝ) ^ k ≤ 1 / 1600)
    (hl2_tail : 1000 * Real.sqrt k * (1 / Real.sqrt (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))))
      * (92 / 100 : ℝ) ^ k ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)))
    (hk_pow_small : 4 * (10 : ℝ) ^ 10 * (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 / 2) :
    let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k : ℝ) / q_M)
    let L2_cap : ℝ := 2 * (k : ℝ) / q_M
    0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
    ∧ (gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
        - gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)))
        / gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ))
      ≤ 4 * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
  intro p_M q_M t_cap L2_cap
  set N := n.choose 2
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set x₀ := Nat.floor ((n : ℝ) * (s - 1) / 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hp_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM_pos) hN_pos
  have hp_le02 : p_M ≤ 1 / 50 := by
    have : 2 / Real.log (n : ℝ) ≤ 2 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogn
    linarith
  have hq_pos : 0 < q_M := by
    dsimp only [q_M]
    linarith [log_one_sub_le (show p_M < 1 by linarith)]
  have h1s_ge : 1 ≤ s := by
    dsimp only [s]; rw [one_le_div hk_pos]; exact_mod_cast hkn
  have hx0_le : (x₀ : ℝ) ≤ (n : ℝ) ^ 2 / 200 := by
    have hfl : (x₀ : ℝ) ≤ (n : ℝ) * (s - 1) / 2 := Nat.floor_le (by nlinarith only [hn_pos, h1s_ge])
    nlinarith only [hfl, hs_hi, hn_pos]
  have hx0_lt_N4 : (x₀ : ℝ) ≤ (N : ℝ) / 4 := by linarith
  have hqs_ge200 : 200 ≤ q_M * s := by
    have h1 := (div_le_iff₀ hq_pos).mp hs_lo
    linarith only [h1]
  have hL2_le : L2_cap ≤ (n : ℝ) / 100 := by
    dsimp only [L2_cap]
    have hk_eq : (k : ℝ) = (n : ℝ) / s := by dsimp only [s]; field_simp [ne_of_gt hk_pos]
    have hrew : 2 * (k : ℝ) / q_M = 2 * ((n : ℝ) / (q_M * s)) := by rw [hk_eq]; ring
    rw [hrew]
    have h1 := div_le_div_of_nonneg_left hn_pos.le (by norm_num : (0 : ℝ) < 200) hqs_ge200
    linarith only [h1]
  have hFhi_sub_le : ((Nat.ceil (L2_cap / 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 50 := by
    have hL2_nn : 0 ≤ L2_cap / 2 := by dsimp only [L2_cap]; positivity
    have hceil : (Nat.ceil (L2_cap / 2) : ℝ) < L2_cap / 2 + 1 := Nat.ceil_lt_add_one hL2_nn
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; linarith only [hceil, hL2_le, hnR]
  have hFhi_le_N4 : ((Nat.ceil (L2_cap / 2) + 1 : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hFhi_sub_le, hN_ge, hnR]
  have hM_le_N4 : (M : ℝ) ≤ (N : ℝ) / 4 := by
    have h1 := (div_le_iff₀ hN_pos).mp hp_le02; linarith
  have hFmax_lt : x₀ + Nat.ceil (L2_cap / 2) + 1 + M < N := by
    have hsumR : (x₀ : ℝ) + ((Nat.ceil (L2_cap / 2) + 1 : ℕ) : ℝ) + (M : ℝ) < (N : ℝ) := by linarith
    have hcast : ((x₀ + Nat.ceil (L2_cap / 2) + 1 + M : ℕ) : ℝ) < (N : ℝ) := by push_cast at hsumR ⊢; linarith
    exact_mod_cast hcast
  have hx0_lt : x₀ + M < N := by omega
  set p_eff : ℝ := (M : ℝ) / ((N - x₀ : ℕ) : ℝ)
  set q_eff : ℝ := -Real.log (1 - p_eff)
  have hNx0_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ ((N - x₀ : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; linarith
  have hNx0_pos : (0 : ℝ) < ((N - x₀ : ℕ) : ℝ) := by linarith
  have hp_eff_ge : p_M ≤ p_eff :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg M) hNx0_pos (by exact_mod_cast Nat.sub_le N x₀)
  have hp_eff_le : p_eff ≤ (4 / 3 : ℝ) * p_M := by
    dsimp only [p_eff, p_M]
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (3 / 4 : ℝ) * (N : ℝ)) hNx0_ge
    linarith [show (M : ℝ) / ((3 / 4 : ℝ) * (N : ℝ)) = (4 / 3 : ℝ) * ((M : ℝ) / (N : ℝ)) by ring]
  have hq_eff_ge : q_M ≤ q_eff := by
    dsimp only [q_M, q_eff]
    linarith [Real.log_le_log (by linarith : 0 < 1 - p_eff) (by linarith : 1 - p_eff ≤ 1 - p_M)]
  have hq_eff_pos : 0 < q_eff := lt_of_lt_of_le hq_pos hq_eff_ge
  have hq_eff_le : q_eff ≤ 1 / (18000 : ℝ) ^ 2 := by
    have hq_le_2p : q_eff ≤ p_eff + p_eff ^ 2 := by
      have := le_log_one_sub_quad (show 0 ≤ p_eff by linarith) (show p_eff ≤ 1 / 2 by linarith)
      dsimp only [q_eff]; linarith
    have hp_le_qM : p_M ≤ q_M := by dsimp only [q_M]; linarith [log_one_sub_le (show p_M < 1 by linarith)]
    have hsq : p_eff ^ 2 ≤ (3 / 100 : ℝ) * p_eff := by nlinarith only [hp_eff_le, hp_le02, hp_eff_ge, hp_pos]
    have h1 : q_eff ≤ (103 / 100 : ℝ) * ((4 / 3 : ℝ) * q_M) := by nlinarith only [hq_le_2p, hsq, hp_eff_le, hp_le_qM]
    have h2 : (103 / 100 : ℝ) * (4 / 3 : ℝ) * (1 / (25000 : ℝ) ^ 2) ≤ 1 / (18000 : ℝ) ^ 2 := by norm_num
    have hq_small' : q_M ≤ 1 / (25000 : ℝ) ^ 2 := hq_small
    nlinarith only [h1, h2, hq_small']
  have hs_lo' : 200 / q_M ≤ s := hs_lo
  have hs_hi' : s ≤ (n : ℝ) / 100 := hs_hi
  have hs_pos : 0 < s := by linarith
  have hs_lt_n : s < (n : ℝ) := by linarith
  obtain ⟨ν, hν_pos, hν_mean⟩ := exists_tiltedMean_eq (by omega : 1 ≤ n) q_eff hs_pos hs_lt_n
  obtain ⟨a₀, ha₀_le, hinc, hdec⟩ := exists_tiltedMode n hν_pos hq_eff_pos.le
  set σ₀_eff := 1 / Real.sqrt q_eff
  have hσ_eff_le : σ₀_eff ≤ 1 / Real.sqrt q_M :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hq_pos) (Real.sqrt_le_sqrt hq_eff_ge)
  have hσ_eff_sq : σ₀_eff ^ 2 = 1 / q_eff := by
    dsimp only [σ₀_eff]; rw [div_pow, one_pow, Real.sq_sqrt hq_eff_pos.le]
  have hs_ge200 : 200 * σ₀_eff ^ 2 ≤ finMean n (tiltedPMF n ν q_eff) := by
    rw [hν_mean, hσ_eff_sq]
    have h1 : 1 / q_eff ≤ 1 / q_M := one_div_le_one_div_of_le hq_pos hq_eff_ge
    linarith [show 200 * (1 / q_M) = 200 / q_M by ring]
  have hs_hi_n : finMean n (tiltedPMF n ν q_eff) + (1 / 2) * σ₀_eff ^ 2 ≤ (n : ℝ) := by
    rw [hν_mean, hσ_eff_sq]
    have h1 : 1 / q_eff ≤ 1 / q_M := one_div_le_one_div_of_le hq_pos hq_eff_ge
    have h2 : 1 / q_M ≤ (n : ℝ) / 2 := by linarith [show 200 / q_M = 200 * (1 / q_M) by ring]
    linarith
  have hint := tilted_mode_interior_of_mean hν_pos hq_eff_pos hq_eff_le ha₀_le hinc hdec hs_ge200 hs_hi_n
  have hq_eff_10k : q_eff ≤ 1 / 10000 := le_trans hq_eff_le (by norm_num)
  have hm := tiltedPMF_master_lclt_hypotheses hν_pos hq_eff_pos hq_eff_10k ha₀_le hinc hdec hint.1 hint.2
  have hmean_dist : |s - (a₀ : ℝ)| ≤ 240 * σ₀_eff := by
    have := hm.2.2.2.2.1; rw [hν_mean] at this; exact this
  have ha₀_hi4 : a₀ + ⌊4 * σ₀_eff⌋₊ ≤ n := by
    have ha₀_leR : (a₀ : ℝ) ≤ s + 240 * σ₀_eff := by linarith [(abs_le.mp hmean_dist).1]
    have hfl : (⌊4 * σ₀_eff⌋₊ : ℝ) ≤ 4 * σ₀_eff := Nat.floor_le (by positivity)
    have hsumR : (a₀ : ℝ) + (⌊4 * σ₀_eff⌋₊ : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hsumR
  have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le (by positivity) hlogk_ge
  have htcap_ge : 20000 / ε * σ₀_eff ≤ t_cap := by
    have h1 : (20000 / ε) ^ 2 * (1 / q_eff) ≤ (2 + ε / 4) * Real.log (k : ℝ) / q_M := by
      have hdiv_le : 1 / q_eff ≤ 1 / q_M := one_div_le_one_div_of_le hq_pos hq_eff_ge
      have hcoef : (20000 / ε) ^ 2 ≤ (2 + ε / 4) * Real.log (k : ℝ) := by
        have hrew : (20000 / ε) ^ 2 = 4 * (10 : ℝ) ^ 8 / ε ^ 2 := by ring
        have hsmall : 4 * (10 : ℝ) ^ 8 / ε ^ 2 ≤ (10 : ℝ) ^ 10 / ε ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
        have h2ge : 2 ≤ 2 + ε / 4 := by linarith
        nlinarith only [hrew, hsmall, hlogk_ge, h2ge, hlogk_pos]
      have hmul := mul_le_mul hcoef hdiv_le (by positivity) (by positivity)
      linarith [show (2 + ε / 4) * Real.log (k : ℝ) * (1 / q_M) = (2 + ε / 4) * Real.log (k : ℝ) / q_M by ring]
    have hsq_eq : (20000 / ε * σ₀_eff) ^ 2 = (20000 / ε) ^ 2 * (1 / q_eff) := by rw [mul_pow, hσ_eff_sq]
    rw [Real.le_sqrt (by positivity) (by positivity), hsq_eq]; exact h1
  have hσ_eff_ge100 : 100 ≤ σ₀_eff := by
    dsimp only [σ₀_eff]; rw [le_div_iff₀ (Real.sqrt_pos.mpr hq_eff_pos)]
    have hsq : Real.sqrt q_eff ≤ 1 / 100 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  set u₀ := ⌊t_cap - 240 * σ₀_eff⌋₊
  have hu₀_le : 240 * σ₀_eff + (u₀ : ℝ) ≤ t_cap := by
    have hdiff_nn : 0 ≤ t_cap - 240 * σ₀_eff := by
      have : 240 ≤ 20000 / ε := by rw [le_div_iff₀ hε0]; linarith
      nlinarith only [this, htcap_ge, hσ_eff_ge100]
    linarith [Nat.floor_le hdiff_nn]
  have hu₀_ge : (1 - ε / 64) * t_cap ≤ (u₀ : ℝ) - 1 := by
    have hfl : t_cap - 240 * σ₀_eff - 1 ≤ (u₀ : ℝ) := by linarith [Nat.lt_floor_add_one (t_cap - 240 * σ₀_eff)]
    have h1 : 240 * σ₀_eff + 2 ≤ (ε / 64) * t_cap := by
      have h242 : 242 * σ₀_eff ≤ (ε / 64) * (20000 / ε * σ₀_eff) := by
        have hrew : (ε / 64) * (20000 / ε * σ₀_eff) = (20000 / 64 : ℝ) * σ₀_eff := by field_simp [ne_of_gt hε0]
        rw [hrew]; linarith
      have hmul := mul_le_mul_of_nonneg_left htcap_ge (show 0 ≤ ε / 64 by positivity)
      linarith
    linarith
  have hu₀_1 : 1 ≤ u₀ := by
    have : (1 : ℝ) ≤ (u₀ : ℝ) := by
      have : 0 ≤ (1 - ε / 64) * t_cap := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      linarith
    exact_mod_cast this
  have hhigh_eff : Real.sqrt k * σ₀_eff * (3 / 4 : ℝ) ^ k ≤ 1 / 1600 := by
    have h1 := mul_le_mul_of_nonneg_left hσ_eff_le (Real.sqrt_nonneg k)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) k)
    linarith
  have hL2_eff : 2 * (k : ℝ) / q_eff ≤ L2_cap :=
    div_le_div_of_nonneg_left (by positivity) hq_pos hq_eff_ge
  have htame_prob := tiltedPMF_tame_compl_prob_le hk94 hν_pos hq_eff_pos hq_eff_10k ha₀_le hinc hdec
    hint.1 ha₀_hi4 hhigh_eff hν_mean hu₀_1 hu₀_le hL2_eff
  dsimp only at htame_prob
  have hterm1_le : 4 * (10 : ℝ) ^ 10 * (k : ℝ) * Real.exp (-(q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))
      ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
    have hexp_ge : (1 + ε / 16) * Real.log (k : ℝ) ≤ (q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1) := by
      have hu₀_sq : ((1 - ε / 64) * t_cap) ^ 2 ≤ (u₀ : ℝ) * ((u₀ : ℝ) - 1) := by
        have hnn : 0 ≤ (1 - ε / 64) * t_cap := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        have hu1 : (1 - ε / 64) * t_cap ≤ (u₀ : ℝ) := by linarith
        nlinarith only [hu₀_ge, hu1, hnn]
      have htcap_sq : t_cap ^ 2 = (2 + ε / 4) * Real.log (k : ℝ) / q_M :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith only [hε0]) hlogk_pos.le) hq_pos.le)
      have hcoef : 1 + ε / 16 ≤ (1 - ε / 64) ^ 2 * (1 + ε / 8) := by
        have hdiff : (1 - ε / 64) ^ 2 * (1 + ε / 8) - (1 + ε / 16)
            = ε * (1 / 32 - 15 / 4096 * ε + ε ^ 2 / 32768) := by ring
        have hinner : 0 ≤ 1 / 32 - 15 / 4096 * ε + ε ^ 2 / 32768 := by nlinarith only [hε0, hε2]
        nlinarith only [hdiff, hinner, hε0]
      have h1 : (q_M / 2) * ((1 - ε / 64) * t_cap) ^ 2
          = (1 - ε / 64) ^ 2 * (1 + ε / 8) * Real.log (k : ℝ) := by
        rw [mul_pow, htcap_sq]; field_simp [ne_of_gt hq_pos]; ring
      have h2 : (q_M / 2) * ((1 - ε / 64) * t_cap) ^ 2 ≤ (q_eff / 2) * ((u₀ : ℝ) * ((u₀ : ℝ) - 1)) :=
        mul_le_mul (by linarith only [hq_eff_ge]) hu₀_sq (sq_nonneg _) (by linarith only [hq_eff_pos])
      have h3 : (1 + ε / 16) * Real.log (k : ℝ) ≤ (1 - ε / 64) ^ 2 * (1 + ε / 8) * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hlogk_pos.le
      linarith only [h1, h2, h3]
    have hexp_le : Real.exp (-(q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) ≤ (k : ℝ) ^ (-(1 + ε / 16 : ℝ)) := by
      rw [Real.rpow_def_of_pos hk_pos]; exact Real.exp_le_exp.mpr (by linarith only [hexp_ge])
    have hmul_k : (k : ℝ) * (k : ℝ) ^ (-(1 + ε / 16 : ℝ)) = (k : ℝ) ^ (-(ε / 32 : ℝ)) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
      have hk1 : (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      conv_lhs => lhs; rw [hk1]
      rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; ring
    have h4_nn : (0 : ℝ) ≤ 4 * (10 : ℝ) ^ 10 * (k : ℝ) := by positivity
    calc
      4 * (10 : ℝ) ^ 10 * (k : ℝ) * Real.exp (-(q_eff / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))
          ≤ 4 * (10 : ℝ) ^ 10 * (k : ℝ) * (k : ℝ) ^ (-(1 + ε / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le h4_nn
      _ = (4 * (10 : ℝ) ^ 10 * (k : ℝ) ^ (-(ε / 32 : ℝ))) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
            rw [mul_assoc, hmul_k]; ring
      _ ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_pow_small (Real.rpow_nonneg hk_pos.le _)
  have hterm2_le : 1000 * Real.sqrt k * σ₀_eff * (92 / 100 : ℝ) ^ k ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hσ_eff_le (show 0 ≤ 1000 * Real.sqrt k by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 92 / 100) k)
    linarith
  set P_tot := sumProb n k (tiltedPMF n ν q_eff) n
  set isTameProf : (Fin k → ℕ) → Prop := fun α =>
    (∀ c : Fin k, |(α c : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap) ∧
    (∑ c : Fin k, ((α c : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2) ≤ L2_cap
  set P_bad := ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun α => (∑ c : Fin k, (α c : ℕ)) = n ∧ ¬ isTameProf (fun c => (α c : ℕ))),
    ∏ c : Fin k, tiltedPMF n ν q_eff (α c : ℕ)
  have hPtot_pos : 0 < P_tot := htame_prob.1
  have hratio_le : P_bad / P_tot ≤ (k : ℝ) ^ (-(ε / 32 : ℝ)) := by linarith [htame_prob.2]
  have hk_pow_le_half : (k : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 / 2 := by
    have hnn : 0 ≤ (k : ℝ) ^ (-(ε / 32 : ℝ)) := Real.rpow_nonneg hk_pos.le _
    linarith
  have hPbad_lt : P_bad < P_tot := by
    have h1 : P_bad ≤ (1 / 2 : ℝ) * P_tot := (div_le_iff₀ hPtot_pos).mp (le_trans hratio_le hk_pow_le_half)
    linarith
  have hgnm := gnm_tame_mass_ratio_bound (n := n) (M := M) (k := k)
    (t_cap := t_cap) (L2_cap := L2_cap) (ν := ν) (by omega) hν_pos (by dsimp only [L2_cap]; positivity)
    hx0_lt hFmax_lt
  dsimp only at hgnm
  have hgnm_res := hgnm.resolve_right (not_le.mpr hPbad_lt)
  set F_hi := x₀ + Nat.ceil (L2_cap / 2) + 1
  set err : ℝ := (M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) ^ 2 / (((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ))
  have herr_le : err ≤ 1 / 2 := by
    have hNFM_ge : (N : ℝ) / 4 ≤ ((N - F_hi - M : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      dsimp only [F_hi]; push_cast at hFhi_le_N4 ⊢; linarith only [hx0_lt_N4, hFhi_le_N4, hM_le_N4]
    have hdiff_eq : ((F_hi - x₀ : ℕ) : ℝ) = ((Nat.ceil (L2_cap / 2) + 1 : ℕ) : ℝ) := by
      dsimp only [F_hi]; congr 1; omega
    have hden_ge : (3 / 16 : ℝ) * (N : ℝ) ^ 2 ≤ ((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ) := by
      have h1 := mul_le_mul hNx0_ge hNFM_ge (by linarith only [hN_pos]) (by linarith only [hNx0_pos])
      linarith only [h1]
    have hnum_le : (M : ℝ) * ((F_hi - x₀ : ℕ) : ℝ) ^ 2 ≤ (1 / 50 : ℝ) * (N : ℝ) * ((n : ℝ) ^ 2 / 2500) := by
      have hM_le : (M : ℝ) ≤ (1 / 50 : ℝ) * (N : ℝ) := (div_le_iff₀ hN_pos).mp hp_le02
      have hsq : ((F_hi - x₀ : ℕ) : ℝ) ^ 2 ≤ ((n : ℝ) / 50) ^ 2 := by
        rw [hdiff_eq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hFhi_sub_le 2
      have h1 := mul_le_mul hM_le hsq (sq_nonneg _) (by positivity)
      rwa [show ((n : ℝ) / 50) ^ 2 = (n : ℝ) ^ 2 / 2500 by ring] at h1
    have hden_pos : 0 < ((N - x₀ : ℕ) : ℝ) * ((N - F_hi - M : ℕ) : ℝ) :=
      mul_pos hNx0_pos (by linarith only [hNFM_ge, hN_pos])
    dsimp only [err]
    rw [div_le_iff₀ hden_pos]
    have hn2_4N : (n : ℝ) ^ 2 ≤ 4 * (N : ℝ) := by linarith only [hN_ge]
    nlinarith only [hnum_le, hden_ge, hn2_4N, hN_pos]
  have hexp_err : Real.exp err ≤ 2 := by
    refine le_trans (Real.exp_le_exp.mpr herr_le) ?_
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have hPdiff_ge : (1 / 2 : ℝ) * P_tot ≤ P_tot - P_bad := by
    have := (div_le_iff₀ hPtot_pos).mp (le_trans hratio_le hk_pow_le_half); linarith
  have hfrac_bad : P_bad / (P_tot - P_bad) ≤ 2 * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
    have hPbad_nn : 0 ≤ P_bad :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν_pos q_eff _
    calc
      P_bad / (P_tot - P_bad) ≤ P_bad / ((1 / 2 : ℝ) * P_tot) :=
          div_le_div_of_nonneg_left hPbad_nn (by positivity) hPdiff_ge
      _ = 2 * (P_bad / P_tot) := by ring
      _ ≤ 2 * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by linarith
  have hcoef_le : Real.exp err * (P_bad / (P_tot - P_bad)) ≤ 4 * (k : ℝ) ^ (-(ε / 32 : ℝ)) := by
    have hmul := mul_le_mul hexp_err hfrac_bad (div_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν_pos q_eff _)
      (by linarith)) zero_le_two
    linarith
  have hEall_pos : 0 < gnmExp n M (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) := by
    have hFeq_lt : M + equitableMonoPairs n k < N := by
      have hFeq_le : (equitableMonoPairs n k : ℝ) ≤ (n : ℝ) * (s + 1) / 2 :=
        equitableMonoPairs_le_ns_half (n := n) (k := k) (by omega)
      have hFeq_N4 : (equitableMonoPairs n k : ℝ) ≤ (N : ℝ) / 4 := by
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hFeq_le, hs_hi', hN_ge, hnR]
      have hsumR : (M : ℝ) + (equitableMonoPairs n k : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast (show ((M + equitableMonoPairs n k : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith)
    have hZpos : 0 < Z_all_gnm n M k :=
      lt_of_lt_of_le (Real.exp_pos _) (Z_all_gnm_ge_equitable (by omega) (by omega) hkn hFeq_lt)
    rw [Z_all_gnm_eq_div_factorial] at hZpos
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hZpos
  have hEtame_nn : 0 ≤ gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hEtame_pos : 0 < gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) := by
    by_contra hle; push Not at hle
    have h0 : gnmExp n M (fun G => (tameColoringCount G k t_cap L2_cap : ℝ)) = 0 := le_antisymm hle hEtame_nn
    rw [h0, sub_zero, mul_zero] at hgnm_res
    linarith
  refine ⟨hEtame_pos, ?_⟩
  rw [div_le_iff₀ hEtame_pos]
  exact le_trans hgnm_res (mul_le_mul_of_nonneg_right hcoef_le hEtame_pos.le)

/-! ### Part 3: Direct Stirling Lower Bound for `Z_eq_gnm` Above the Threshold -/

/-- **Direct Stirling Lower Bound for `Z_eq_gnm` (Paper 13 v3 Prop. 7.1 Subcase (ii)):**
Whenever `2 * log k - q_M * s > p_M^{1/4}` (so `δ * n * log k > p_M^{1/4} * n ≫ k * log n + p_M * s^2`),
direct Stirling evaluation of `Z_eq_gnm n M k` gives
`exp((49 / 100) * (2 * log k - q_M * s) * n) ≤ Z_eq_gnm n M k`! -/
theorem extended_Z_eq_stirling_lower {n M k : ℕ}
    (hn : 10000 ≤ n) (hk1 : 100 ≤ k) (hkn : k ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (_hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hpM_sm : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 10000)
    (hgap_lo : ((M : ℝ) / (n.choose 2 : ℝ)) ^ (1 / 4 : ℝ)
      < 2 * Real.log (k : ℝ) - (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (hk_err : (k : ℝ) * (1 + Real.log (10 * (n : ℝ)))
      ≤ (1 / 200 : ℝ) * ((M : ℝ) / (n.choose 2 : ℝ)) ^ (1 / 4 : ℝ) * (n : ℝ))
    (hs2_err : 4 * ((M : ℝ) / (n.choose 2 : ℝ)) * ((n : ℝ) / (k : ℝ)) ^ 2
      ≤ (1 / 200 : ℝ) * ((M : ℝ) / (n.choose 2 : ℝ)) ^ (1 / 4 : ℝ) * (n : ℝ)) :
    let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    let s : ℝ := (n : ℝ) / (k : ℝ)
    Real.exp ((49 / 100 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ)) ≤ Z_eq_gnm n M k := by
  intro p_M q_M s
  set N := n.choose 2
  set F := equitableMonoPairs n k
  set s₀ := n / k
  set r := n % k
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hp_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hgap_pos : 0 < 2 * Real.log (k : ℝ) - q_M * s :=
    lt_trans (Real.rpow_pos_of_pos hp_pos _) hgap_lo
  have hF_le_ns2 : (F : ℝ) ≤ (n : ℝ) * s / 2 := by
    have h2F : 2 * F ≤ s₀ * n := by
      have h2ch : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m => by
        rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
      have hdiv := Nat.div_add_mod n k
      have hr_lt : r < k := Nat.mod_lt n (by omega)
      have hs₀_pos : 1 ≤ s₀ := Nat.div_pos hkn (by omega)
      have hF_def : F = (k - r) * s₀.choose 2 + r * (s₀ + 1).choose 2 := rfl
      have h1 : 2 * F = (k - r) * (s₀ * (s₀ - 1)) + r * ((s₀ + 1) * s₀) := by
        calc 2 * F = (k - r) * (2 * s₀.choose 2) + r * (2 * (s₀ + 1).choose 2) := by rw [hF_def]; ring
          _ = (k - r) * (s₀ * (s₀ - 1)) + r * ((s₀ + 1) * s₀) := by rw [h2ch s₀, h2ch (s₀ + 1), Nat.add_sub_cancel]
      have h2 : (k - r) * (s₀ * (s₀ - 1)) + r * ((s₀ + 1) * s₀)
          = s₀ * ((k - r) * (s₀ - 1) + r * (s₀ + 1)) := by ring
      have h3 : (k - r) * (s₀ - 1) + r * (s₀ + 1) ≤ n := by
        have hdiv' : k * s₀ + r = n := hdiv
        zify [hr_lt.le, hs₀_pos] at hdiv' hr_lt ⊢
        nlinarith only [hdiv', hr_lt]
      rw [h1, h2]; exact Nat.mul_le_mul_left s₀ h3
    have h2FR : 2 * (F : ℝ) ≤ (s₀ : ℝ) * (n : ℝ) := by exact_mod_cast h2F
    have hs₀_le : (s₀ : ℝ) ≤ s := by
      dsimp only [s₀, s]; rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
    nlinarith only [h2FR, hs₀_le, hn_pos]
  have hF_le_N8 : (F : ℝ) ≤ (N : ℝ) / 8 := by
    have hs_le : s ≤ (n : ℝ) / 100 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by exact_mod_cast hk1)
    nlinarith only [hF_le_ns2, hs_le, hN_ge, hn_pos]
  have hM_le_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by
    have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hFM_le : F + M ≤ N := by
    exact_mod_cast (show ((F + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_le_N8, hM_le_N8, hN_pos])
  have hFN_lt : F < N := by
    exact_mod_cast (show (F : ℝ) < (N : ℝ) by linarith only [hF_le_N8, hN_pos])
  -- Exact expression `Z_eq_gnm n M k = (|equitableColorings n k| / k!) * C(N - F, M) / C(N, M)`:
  have hZeq_eq : Z_eq_gnm n M k = (((equitableColorings n k).card : ℝ) / (k.factorial : ℝ))
      * ((((N - F).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ)) := by
    rw [Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount (by omega)]
    dsimp only [N, F]; ring
  rw [hZeq_eq]
  -- 1. Lower bound on `|equitableColorings n k| / k!`:
  have hcard_id := card_equitableColorings_mul_factorial (n := n) (k := k) (by omega)
  have hcard_ge : ((n.factorial : ℝ) / (((s₀.factorial : ℝ) ^ (k - r) * ((s₀ + 1).factorial : ℝ) ^ r) * (k.factorial : ℝ)))
      ≤ ((equitableColorings n k).card : ℝ) / (k.factorial : ℝ) := by
    have h1 : (n.factorial : ℝ) ≤ ((equitableColorings n k).card : ℝ)
        * ((s₀.factorial : ℝ) ^ (k - r) * ((s₀ + 1).factorial : ℝ) ^ r) := by
      have hch1 : (1 : ℕ) ≤ k.choose r := Nat.choose_pos (Nat.mod_lt n (by omega)).le
      have hnat : n.factorial ≤ (equitableColorings n k).card * (s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ r) := by
        have hmul_pos : 0 < r.factorial * (k - r).factorial := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        have hch_id : k.choose r * (r.factorial * (k - r).factorial) = k.factorial := by
          rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (Nat.mod_lt n (by omega)).le
        have hlhs : r.factorial * (k - r).factorial * n.factorial ≤ k.factorial * n.factorial := by
          rw [← hch_id]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hch1)
        have hrhs : k.factorial * n.factorial
            = (r.factorial * (k - r).factorial) * ((equitableColorings n k).card * (s₀.factorial ^ (k - r) * (s₀ + 1).factorial ^ r)) := by
          rw [← hcard_id]; dsimp only [s₀, r]; ring
        exact Nat.le_of_mul_le_mul_left (by rw [← hrhs]; exact hlhs) hmul_pos
      exact_mod_cast hnat
    have hfac_pos : (0 : ℝ) < (s₀.factorial : ℝ) ^ (k - r) * ((s₀ + 1).factorial : ℝ) ^ r := by positivity
    have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [div_le_div_iff₀ (mul_pos hfac_pos hkfac_pos) hkfac_pos]
    nlinarith only [h1, hkfac_pos]
  have hlog_card : (n : ℝ) * Real.log (k : ℝ) - (k : ℝ) * (1 + Real.log (10 * (n : ℝ)))
      ≤ Real.log (((equitableColorings n k).card : ℝ) / (k.factorial : ℝ)) := by
    have hpos_lhs : 0 < (n.factorial : ℝ) / (((s₀.factorial : ℝ) ^ (k - r) * ((s₀ + 1).factorial : ℝ) ^ r) * (k.factorial : ℝ)) := by positivity
    have hle_log := Real.log_le_log hpos_lhs hcard_ge
    refine le_trans ?_ hle_log
    have hfac_p : (0 : ℝ) < (s₀.factorial : ℝ) ^ (k - r) * ((s₀ + 1).factorial : ℝ) ^ r := by positivity
    have hkfac_p : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [Real.log_div (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne' (mul_pos hfac_p hkfac_p).ne',
        Real.log_mul hfac_p.ne' hkfac_p.ne',
        Real.log_mul (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos s₀)) _).ne'
          (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos (s₀ + 1))) _).ne',
        Real.log_pow, Real.log_pow]
    -- `log (n!) ≥ n log n - n` via `log_factorial_stirling_bounds`:
    have hst_n := (log_factorial_stirling_bounds (by omega : 1 ≤ n)).1
    have hpi_ge1 : (1 : ℝ) ≤ 2 * Real.pi * (n : ℝ) := by
      have hpi3 := Real.pi_gt_three
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hpi3, hnR]
    have hlog_n_lo : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
      have h0 : 0 ≤ Real.log (2 * Real.pi * (n : ℝ)) := Real.log_nonneg hpi_ge1
      linarith only [hst_n, h0]
    -- `log (k!) ≤ k log k`:
    have hlog_k_hi : Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := by
      have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
      have h2 := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos k)) h1
      rwa [Real.log_pow] at h2
    have hs₀_pos : 1 ≤ s₀ := Nat.div_pos hkn (by omega)
    have hs₀_le_s : (s₀ : ℝ) ≤ s := by
      dsimp only [s₀, s]; rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
    have hr_le : r ≤ k := (Nat.mod_lt n (by omega)).le
    have hsum_eq : ((k - r : ℕ) : ℝ) * (s₀ : ℝ) + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ) = (n : ℝ) := by
      have hnat : (k - r) * s₀ + r * (s₀ + 1) = n := by
        have hdiv := Nat.div_add_mod n k
        have hkr : (k - r) + r = k := Nat.sub_add_cancel hr_le
        calc (k - r) * s₀ + r * (s₀ + 1) = ((k - r) + r) * s₀ + r := by ring
          _ = k * s₀ + r := by rw [hkr]
          _ = n := hdiv
      exact_mod_cast hnat
    have hsum_kr : ((k - r : ℕ) : ℝ) + (r : ℝ) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr_le
    have hlog_s1 : Real.log (s + 1) ≤ Real.log s + 1 / s := by
      have h1 : Real.log (s + 1) - Real.log s = Real.log ((s + 1) / s) := (Real.log_div (by positivity) hs_pos.ne').symm
      have h2 : Real.log ((s + 1) / s) ≤ (s + 1) / s - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h3 : (s + 1) / s - 1 = 1 / s := by field_simp [hs_pos.ne']; ring
      linarith only [h1, h2, h3]
    have hn_div_s : (n : ℝ) * (1 / s) = (k : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne', hn_pos.ne']
    have hlog_s : Real.log s = Real.log (n : ℝ) - Real.log (k : ℝ) := Real.log_div hn_pos.ne' hk_pos.ne'
    have h1s : 1 ≤ s := by dsimp only [s]; rw [one_le_div hk_pos]; exact_mod_cast hkn
    have hlog_a_sharp : ∀ a : ℕ, 1 ≤ a → (a : ℝ) ≤ s + 1 →
        Real.log (a.factorial : ℝ) ≤ (a : ℝ) * Real.log (s + 1) - (a : ℝ) + Real.log (10 * s) := fun a ha1 hale => by
      have hst := (log_factorial_stirling_bounds ha1).2
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
      have h1 : (a : ℝ) * Real.log (a : ℝ) ≤ (a : ℝ) * Real.log (s + 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log ha_pos hale) ha_pos.le
      have h2 : (1 / 2 : ℝ) * Real.log (2 * Real.pi * (a : ℝ)) + 1 / (12 * (a : ℝ)) ≤ Real.log (10 * s) := by
        have hpi : 2 * Real.pi * (a : ℝ) ≤ 16 * s := by have := Real.pi_lt_four; nlinarith only [this, hale, h1s, ha_pos]
        have hlog_le := Real.log_le_log (by positivity : 0 < 2 * Real.pi * (a : ℝ)) hpi
        have h12 : 1 / (12 * (a : ℝ)) ≤ 1 / 12 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [show (1 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha1]
        -- Need `(1/2) log(16 s) + 1/12 ≤ log(10 s)`, i.e. `log(16 s) + 1/6 ≤ log(100 s^2)`, i.e. `16 s * e^{1/6} ≤ 100 s^2`:
        have he16 : Real.exp (1 / 6 : ℝ) ≤ 2 := by
          have hq := exp_quad_upper_on_interval (u := 1 / 6) (by norm_num); linarith only [hq]
        have hprod : 16 * s * Real.exp (1 / 6 : ℝ) ≤ (10 * s) ^ 2 := by nlinarith only [he16, h1s]
        have hlogp := Real.log_le_log (by positivity) hprod
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hlogp
        push_cast at hlogp; linarith only [hlog_le, h12, hlogp]
      linarith only [hst, h1, h2]
    have ha1' := hlog_a_sharp s₀ hs₀_pos (by linarith only [hs₀_le_s])
    have ha2' := hlog_a_sharp (s₀ + 1) (by omega) (by push_cast; linarith only [hs₀_le_s])
    have hfac_sum' : ((k - r : ℕ) : ℝ) * Real.log (s₀.factorial : ℝ) + (r : ℝ) * Real.log ((s₀ + 1).factorial : ℝ)
        ≤ (n : ℝ) * Real.log (s + 1) - (n : ℝ) + (k : ℝ) * Real.log (10 * s) := by
      have h1 := mul_le_mul_of_nonneg_left ha1' (Nat.cast_nonneg (k - r))
      have h2 := mul_le_mul_of_nonneg_left ha2' (Nat.cast_nonneg r)
      have hadd := add_le_add h1 h2
      have hrw : ((k - r : ℕ) : ℝ) * ((s₀ : ℝ) * Real.log (s + 1) - (s₀ : ℝ) + Real.log (10 * s))
            + (r : ℝ) * (((s₀ + 1 : ℕ) : ℝ) * Real.log (s + 1) - ((s₀ + 1 : ℕ) : ℝ) + Real.log (10 * s))
          = (((k - r : ℕ) : ℝ) * (s₀ : ℝ) + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ)) * Real.log (s + 1)
            - (((k - r : ℕ) : ℝ) * (s₀ : ℝ) + (r : ℝ) * ((s₀ + 1 : ℕ) : ℝ))
            + (((k - r : ℕ) : ℝ) + (r : ℝ)) * Real.log (10 * s) := by ring
      rw [hrw, hsum_eq, hsum_kr] at hadd; exact hadd
    have hlog10 : Real.log (10 * s) + Real.log (k : ℝ) = Real.log (10 * (n : ℝ)) := by
      rw [← Real.log_mul (by positivity) hk_pos.ne']
      congr 1; dsimp only [s]; field_simp [hk_pos.ne']
    have hn_log_s1 := mul_le_mul_of_nonneg_left hlog_s1 hn_pos.le
    rw [mul_add, hn_div_s, hlog_s] at hn_log_s1
    nlinarith only [hlog_n_lo, hlog_k_hi, hfac_sum', hn_log_s1, hlog10]
  -- 2. Lower bound on `C(N - F, M) / C(N, M)`:
  have hprob_ge := choose_sub_div_choose_ge_pow_eff hFM_le hFN_lt
  have hNF_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ((N - F : ℕ) : ℝ) := by
    rw [Nat.cast_sub hFN_lt.le]; linarith only [hF_le_N8]
  have hNF_pos : (0 : ℝ) < ((N - F : ℕ) : ℝ) := by linarith only [hNF_ge, hN_pos]
  have hp_eff_lt1 : (M : ℝ) / ((N - F : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hNF_pos]; linarith only [hM_le_N8, hNF_ge, hN_pos]
  have hlog_prob : -q_M * (F : ℝ) - 4 * p_M * s ^ 2
      ≤ Real.log ((((N - F).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ)) := by
    have hpow_pos : 0 < (1 - (M : ℝ) / ((N - F : ℕ) : ℝ)) ^ F := pow_pos (by linarith only [hp_eff_lt1]) F
    have hle := Real.log_le_log hpow_pos hprob_ge
    rw [Real.log_pow] at hle
    refine le_trans ?_ hle
    -- `log(1 - M / (N - F)) - log(1 - p_M) = log(1 - (M / (N - F) - p_M) / (1 - p_M)) ≥ -2 * (M / (N - F) - p_M) / (1 - p_M)`!
    set Δp : ℝ := (M : ℝ) / ((N - F : ℕ) : ℝ) - p_M
    have hΔp_eq : Δp = p_M * (F : ℝ) / ((N - F : ℕ) : ℝ) := by
      dsimp only [Δp, p_M]
      rw [Nat.cast_sub hFN_lt.le]
      have hne : (N : ℝ) - (F : ℝ) ≠ 0 := by linarith only [hF_le_N8, hN_pos]
      change (M : ℝ) / ((N : ℝ) - (F : ℝ)) - (M : ℝ) / (N : ℝ) = ((M : ℝ) / (N : ℝ)) * (F : ℝ) / ((N : ℝ) - (F : ℝ))
      field_simp [hN_pos.ne', hne]; ring
    have hΔp_nn : 0 ≤ Δp := by rw [hΔp_eq]; positivity
    have hΔp_le : Δp ≤ 2 * (p_M * (F : ℝ) / (N : ℝ)) := by
      rw [hΔp_eq]
      have h1 := div_le_div_of_nonneg_left (show 0 ≤ p_M * (F : ℝ) by positivity) (by positivity : 0 < (7 / 8 : ℝ) * (N : ℝ)) hNF_ge
      linarith only [h1, show p_M * (F : ℝ) / ((7 / 8 : ℝ) * (N : ℝ)) = (8 / 7 : ℝ) * (p_M * (F : ℝ) / (N : ℝ)) by ring,
        show (0 : ℝ) ≤ p_M * (F : ℝ) / (N : ℝ) by positivity]
    have h1mp_pos : 0 < 1 - p_M := by linarith only [hpM_sm]
    have hrat_le : Δp / (1 - p_M) ≤ 1 / 2 := by
      rw [div_le_iff₀ h1mp_pos]
      have hFN : (F : ℝ) / (N : ℝ) ≤ 1 / 8 := (div_le_iff₀ hN_pos).mpr (by linarith only [hF_le_N8])
      have h1 : 2 * (p_M * (F : ℝ) / (N : ℝ)) = 2 * p_M * ((F : ℝ) / (N : ℝ)) := by ring
      nlinarith only [hΔp_le, hFN, h1, hpM_sm, hp_pos]
    have hlog_diff : -2 * (Δp / (1 - p_M)) ≤ Real.log (1 - (M : ℝ) / ((N - F : ℕ) : ℝ)) + q_M := by
      have hrew : 1 - (M : ℝ) / ((N - F : ℕ) : ℝ) = (1 - p_M) * (1 - Δp / (1 - p_M)) := by
        dsimp only [Δp]; field_simp [h1mp_pos.ne']; ring
      rw [hrew, Real.log_mul h1mp_pos.ne' (by linarith only [hrat_le])]
      have hq := le_log_one_sub_quad (div_nonneg hΔp_nn h1mp_pos.le) hrat_le
      dsimp only [q_M]; nlinarith only [hq, hrat_le, div_nonneg hΔp_nn h1mp_pos.le]
    have hF_mul := mul_le_mul_of_nonneg_left hlog_diff (Nat.cast_nonneg F)
    have herr_F : (F : ℝ) * (2 * (Δp / (1 - p_M))) ≤ 4 * p_M * s ^ 2 := by
      have hF2 : (F : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * s ^ 2 / 4 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg F) hF_le_ns2 2
        linarith only [this, show ((n : ℝ) * s / 2) ^ 2 = (n : ℝ) ^ 2 * s ^ 2 / 4 by ring]
      have hF2_N : (F : ℝ) ^ 2 / (N : ℝ) ≤ s ^ 2 := by
        rw [div_le_iff₀ hN_pos]; nlinarith only [hF2, hN_ge, sq_nonneg s]
      have h1' : Δp / (1 - p_M) ≤ (3 / 2 : ℝ) * (p_M * (F : ℝ) / (N : ℝ)) := by
        rw [div_le_iff₀ h1mp_pos]
        have hΔ87 : Δp ≤ (8 / 7 : ℝ) * (p_M * (F : ℝ) / (N : ℝ)) := by
          rw [hΔp_eq]
          have ha := div_le_div_of_nonneg_left (show 0 ≤ p_M * (F : ℝ) by positivity) (by positivity : 0 < (7 / 8 : ℝ) * (N : ℝ)) hNF_ge
          linarith only [ha, show p_M * (F : ℝ) / ((7 / 8 : ℝ) * (N : ℝ)) = (8 / 7 : ℝ) * (p_M * (F : ℝ) / (N : ℝ)) by ring]
        have hnn : 0 ≤ p_M * (F : ℝ) / (N : ℝ) := by positivity
        nlinarith only [hΔ87, hpM_sm, hnn]
      have h2' := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 2 * (F : ℝ) by positivity)
      have hrew' : 2 * (F : ℝ) * ((3 / 2 : ℝ) * (p_M * (F : ℝ) / (N : ℝ))) = 3 * p_M * ((F : ℝ) ^ 2 / (N : ℝ)) := by ring
      nlinarith only [h2', hrew', hF2_N, hp_pos, sq_nonneg s]
    linarith only [hF_mul, herr_F]
  -- 3. Combine: `log Z_eq ≥ (1/2) (2 log k - q_M s) n - k(1 + log(10n)) - 4 p_M s^2 ≥ 0.49 (2 log k - q_M s) n`!
  have hqM_pos : 0 < q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm]), hp_pos]
  have hqF_le : q_M * (F : ℝ) ≤ q_M * ((n : ℝ) * s / 2) := mul_le_mul_of_nonneg_left hF_le_ns2 hqM_pos.le
  have hcard_pos : 0 < ((equitableColorings n k).card : ℝ) / (k.factorial : ℝ) :=
    lt_of_lt_of_le (by positivity) hcard_ge
  have hprob_pos : 0 < (((N - F).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos hM_lt.le))
  rw [← Real.exp_log (mul_pos hcard_pos hprob_pos), Real.log_mul hcard_pos.ne' hprob_pos.ne']
  refine Real.exp_le_exp.mpr ?_
  have herr_tot : (k : ℝ) * (1 + Real.log (10 * (n : ℝ))) + 4 * p_M * s ^ 2
      ≤ (1 / 100 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ) := by
    have h1 : (k : ℝ) * (1 + Real.log (10 * (n : ℝ))) + 4 * p_M * s ^ 2
        ≤ (1 / 100 : ℝ) * p_M ^ (1 / 4 : ℝ) * (n : ℝ) := by linarith only [hk_err, hs2_err]
    nlinarith only [h1, hgap_lo, hn_pos]
  linarith only [hlog_card, hlog_prob, hqF_le, herr_tot,
    show (n : ℝ) * Real.log (k : ℝ) - q_M * ((n : ℝ) * s / 2) = (1 / 2 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ) by ring]

/-! ### Part 4: Extended Engine 1 Doob-DP Cutoff and Region I Closure -/

/-- Raised Engine 1 heavy-cell / Doob-DP truncation cutoff for the extended `k`-window:
`ρ_D := max (engine1Cutoff n s_max) ⌈10000 * c_val * √(log n)⌉`. -/
noncomputable def extendedCutoff (n s_max : ℕ) (c_val : ℝ) : ℕ :=
  max (engine1Cutoff n s_max) (Nat.ceil (10000 * c_val * Real.sqrt (Real.log (n : ℝ))))

set_option maxHeartbeats 1200000 in
/-- **Extended Single-Scale Engine 1 Doob-DP Light-Table Bound (Paper 13 v3 Prop. 7.1):**
Extends `engine1_dp_single` to `t * s ≥ (1/4) * log n / c_val` and `t_cap^2 ≤ 3 * log n * s`
by raising the backward-induction cutoff to `extendedCutoff n s_max c_val` and directly invoking
Master Theorem 3.6 (`engine1_doob_dp_bound`). -/
theorem extended_engine1_dp_single {n n' k s_max : ℕ} {t t_cap c_val : ℝ}
    (hn : 10000 ≤ n) (hn'_lo : n / 2 ≤ n') (hn'_hi : n' ≤ n)
    (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hc1 : 1 ≤ c_val) (hc_hi : c_val ≤ Real.log (n : ℝ) / 1000)
    (_hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ))
    (ht_lo : (1 / 4 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ t)
    (ht_hi : t ≤ 6 * (n : ℝ) ^ (-(14 / 100 : ℝ)))
    (hts_lo : (1 / 4 : ℝ) * Real.log (n : ℝ) / c_val ≤ t * ((n : ℝ) / (k : ℝ)))
    (hts_hi : t * ((n : ℝ) / (k : ℝ)) ≤ 6 * Real.log (n : ℝ))
    (hs_max_lo : (n : ℝ) / (k : ℝ) ≤ (s_max : ℝ))
    (hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)))
    (htcap_nn : 0 ≤ t_cap) (htcap_sq : t_cap ^ 2 ≤ 3 * Real.log (n : ℝ) * ((n : ℝ) / (k : ℝ)))
    (σ₀ τ₀ : Fin n' → Fin k)
    (hσ_hi : ∀ i : Fin k, (colorClassFinset σ₀ i).card ≤ s_max)
    (hτ_hi : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max)
    (hdef_sum : ∑ i : Fin k, max (0 : ℝ) ((s_max : ℝ) - 2 * t_cap - ((colorClassFinset σ₀ i).card : ℝ)) ≤ ((n - n' : ℕ) : ℝ))
    (hktop_le : (((Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ₀ i).card < s_max)).card : ℝ)
        * ((s_max : ℝ) / 2) ≤ ((n - n' : ℕ) : ℝ)) :
    let ρ := extendedCutoff n s_max c_val
    (∑ p : Equiv.Perm (Fin n'),
        if isRegionI ρ σ₀ (τ₀ ∘ p) then Real.exp (t * (overlapBadEdges σ₀ (τ₀ ∘ p) : ℝ)) else 0)
      / (n'.factorial : ℝ)
      ≤ Real.exp (
          (Real.exp t - 1) * (((monoEdges σ₀).card : ℝ) * ((monoEdges τ₀).card : ℝ) / (n'.choose 2 : ℝ))
          + (1 / 100 : ℝ) * ((n - n' : ℕ) : ℝ)
          + (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))) := by
  intro ρ
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set h_def : ℝ := ((n - n' : ℕ) : ℝ)
  set k_top : ℕ := ((Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ₀ i).card < s_max)).card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
  have hc_pos : 0 < c_val := by linarith only [hc1]
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  -- Basic bounds on `s`, `s_max`, `t`, `ρ`:
  have hs_ge_rpow : (n : ℝ) ^ (12 / 100 : ℝ) ≤ s := by
    dsimp only [s]; rw [le_div_iff₀ hk_pos]
    have hmul : (n : ℝ) ^ (12 / 100 : ℝ) * (n : ℝ) ^ (88 / 100 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hk_hi, hmul, hrpow_pos (12 / 100 : ℝ)]
  have hs_le_n23 : s ≤ 24 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
    have h1 : s ≤ 6 * Real.log (n : ℝ) / t := (le_div_iff₀ ht0).mpr (by linarith only [hts_hi])
    have h2 : 6 * Real.log (n : ℝ) / t ≤ 6 * Real.log (n : ℝ) / ((1 / 4 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ht_lo
    have h3 : 6 * Real.log (n : ℝ) / ((1 / 4 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2)
        = 24 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      field_simp [hlogn_pos.ne', (hrpow_pos (2 / 3 : ℝ)).ne']; ring
    linarith only [h1, h2, h3]
  have hsmax_ge_rpow : (n : ℝ) ^ (12 / 100 : ℝ) ≤ (s_max : ℝ) := le_trans hs_ge_rpow hs_max_lo
  have hsmax_le_n23 : (s_max : ℝ) ≤ 27 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by positivity
    linarith only [hs_max_hi, hs_le_n23, hpos,
      show 24 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 24 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring,
      show 27 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 27 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring]
  have hs_max_100k : 100000 ≤ s_max := by
    have h1 : (100000 : ℝ) ≤ (s_max : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (le_trans (hrpow_mono (1 / 1000 : ℝ) (12 / 100 : ℝ) (by norm_num)) hsmax_ge_rpow))
    exact_mod_cast h1
  have hsmax_pos : (0 : ℝ) < (s_max : ℝ) := by positivity
  have hsmax_le_n : (s_max : ℝ) ≤ (n : ℝ) := by
    have h1 : 27 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn]
    have h2 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := hrpow_mono _ _ (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    have h3 : 27 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = (27 / Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) := by ring
    nlinarith only [hsmax_le_n23, h1, h2, h3, hrpow_pos (2 / 3 : ℝ)]
  have hn14_tiny : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hsq : ((10 : ℝ) ^ 6) ^ 2 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hn001 2
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [hsq, hrw, hrpow_mono (2 / 1000 : ℝ) (14 / 100 : ℝ) (by norm_num),
      show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
  have ht1 : t ≤ 1 / 10000 := by linarith only [ht_hi, hn14_tiny]
  have hθ'_le : Real.exp t - 1 ≤ (11 / 10 : ℝ) * t := by
    have hq := exp_quad_upper_on_interval (u := t) (by linarith only [ht1])
    nlinarith only [hq, ht0, ht1]
  have hθ'_ge : t ≤ Real.exp t - 1 := by linarith only [Real.add_one_le_exp t]
  have htsmax_lo : (1 / 4 : ℝ) * Real.log (n : ℝ) / c_val ≤ t * (s_max : ℝ) :=
    le_trans hts_lo (mul_le_mul_of_nonneg_left hs_max_lo ht0.le)
  have htsmax_hi : t * (s_max : ℝ) ≤ 7 * Real.log (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hs_max_hi ht0.le
    linarith only [h1, hts_hi, hlogn_pos]
  -- Bounds on `ρ = extendedCutoff n s_max c_val`:
  have hρ_ge_e1 : engine1Cutoff n s_max ≤ ρ := le_max_left _ _
  have hρ_ge_4log : 4 * Real.log (n : ℝ) ≤ (ρ : ℝ) :=
    le_trans (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))) (Nat.cast_le.mpr hρ_ge_e1)
  have hρ_ge_300 : 300 * (s_max : ℝ) ^ 2 / (n : ℝ) ≤ (ρ : ℝ) :=
    le_trans (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_left _ _))) (Nat.cast_le.mpr hρ_ge_e1)
  have hρ_ge_c : 10000 * c_val * Real.sqrt (Real.log (n : ℝ)) ≤ (ρ : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  have hρ_1000 : 1000 ≤ ρ := by
    have h1 : (1000 : ℝ) ≤ (ρ : ℝ) := by linarith only [hρ_ge_4log, hlogn]
    exact_mod_cast h1
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by positivity
  have hsr_log_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    rw [Real.sqrt_le_left hlogn_pos.le]; nlinarith only [hlogn]
  have hsr_log_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) hlogn_pos.le]; linarith only [hlogn]
  have hc_sr_le : 10001 * c_val * Real.sqrt (Real.log (n : ℝ)) ≤ 11 * (Real.log (n : ℝ)) ^ 2 := by
    have h1 : c_val * Real.sqrt (Real.log (n : ℝ)) ≤ (Real.log (n : ℝ) / 1000) * Real.log (n : ℝ) :=
      mul_le_mul hc_hi hsr_log_le (Real.sqrt_nonneg _) (by positivity)
    nlinarith only [h1, sq_nonneg (Real.log (n : ℝ))]
  have hρ_le_sum : (ρ : ℝ) ≤ 301 * (s_max : ℝ) ^ 2 / (n : ℝ) + 16 * (Real.log (n : ℝ)) ^ 2 := by
    dsimp only [ρ, extendedCutoff, engine1Cutoff]
    have h1 : (Nat.ceil (300 * (s_max : ℝ) ^ 2 / (n : ℝ)) : ℝ) ≤ 300 * (s_max : ℝ) ^ 2 / (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (Nat.ceil (4 * Real.log (n : ℝ)) : ℝ) ≤ 4 * Real.log (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h3 : (Nat.ceil (10000 * c_val * Real.sqrt (Real.log (n : ℝ))) : ℝ)
        ≤ 10000 * c_val * Real.sqrt (Real.log (n : ℝ)) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    rw [Nat.cast_max, Nat.cast_max]
    have hlog2 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
    refine max_le (max_le ?_ ?_) ?_
    · have h301 : 301 * (s_max : ℝ) ^ 2 / (n : ℝ) = 300 * (s_max : ℝ) ^ 2 / (n : ℝ) + (s_max : ℝ) ^ 2 / (n : ℝ) := by ring
      linarith only [h1, h301, hlogn, hlog2, show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity]
    · linarith only [h2, hlogn, hlog2, show (0 : ℝ) ≤ 301 * (s_max : ℝ) ^ 2 / (n : ℝ) by positivity]
    · have hc1' : (1 : ℝ) ≤ c_val * Real.sqrt (Real.log (n : ℝ)) := by nlinarith only [hc1, hsr_log_ge]
      linarith only [h3, hc_sr_le, hc1', show (0 : ℝ) ≤ 301 * (s_max : ℝ) ^ 2 / (n : ℝ) by positivity]
  -- KEY MASTER SMALLNESS BOUND: `t * ρ^2 ≤ 1 / 10^13`!
  have htρ2_tiny : t * (ρ : ℝ) ^ 2 ≤ 1 / (10 : ℝ) ^ 13 := by
    have hcase1 : t * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ^ 2 ≤ 1 / (4 * (10 : ℝ) ^ 13) := by
      have hrew : t * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ^ 2
          = 301 ^ 2 * (t * (s_max : ℝ)) * ((s_max : ℝ) ^ 3 / (n : ℝ) ^ 2) := by ring
      rw [hrew]
      have hs3 : (s_max : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 27 ^ 3 / (Real.log (n : ℝ)) ^ 3 := by
        have h1 : (s_max : ℝ) ^ 3 ≤ (27 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) ^ 3 :=
          pow_le_pow_left₀ hsmax_pos.le hsmax_le_n23 3
        have h2 : (27 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) ^ 3
            = 27 ^ 3 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by
          rw [div_pow, mul_pow,
            show ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
        rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
        have h3 : 27 ^ 3 / (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ 2 = 27 ^ 3 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by ring
        linarith only [h1, h2, h3]
      have hmul := mul_le_mul (show 301 ^ 2 * (t * (s_max : ℝ)) ≤ 301 ^ 2 * (7 * Real.log (n : ℝ)) by linarith only [htsmax_hi])
        hs3 (by positivity) (by positivity)
      have hcan : 301 ^ 2 * (7 * Real.log (n : ℝ)) * (27 ^ 3 / (Real.log (n : ℝ)) ^ 3)
          = (301 ^ 2 * 7 * 27 ^ 3 : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
        field_simp [hlogn_pos.ne']
      have hlog2_ge : (10 : ℝ) ^ 24 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn]
      have hdiv_le : (301 ^ 2 * 7 * 27 ^ 3 : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (301 ^ 2 * 7 * 27 ^ 3 : ℝ) / (10 : ℝ) ^ 24 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog2_ge
      have hnum : (301 ^ 2 * 7 * 27 ^ 3 : ℝ) / (10 : ℝ) ^ 24 ≤ 1 / (4 * (10 : ℝ) ^ 13) := by norm_num
      linarith only [hmul, hcan, hdiv_le, hnum]
    have hcase2 : t * (16 * (Real.log (n : ℝ)) ^ 2) ^ 2 ≤ 1 / (4 * (10 : ℝ) ^ 13) := by
      have h1 : t * (16 * (Real.log (n : ℝ)) ^ 2) ^ 2 = 256 * (t * (Real.log (n : ℝ)) ^ 4) := by ring
      rw [h1]
      have hlog4_rpow : (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) ^ (2 / 1000 : ℝ) := by
        have ha := pow_le_pow_left₀ (sq_nonneg (Real.log (n : ℝ))) hlog2_rpow 2
        have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [ha, hrw, show ((Real.log (n : ℝ)) ^ 2) ^ 2 = (Real.log (n : ℝ)) ^ 4 by ring]
      have h2 := mul_le_mul ht_hi hlog4_rpow (by positivity) (by positivity)
      have hsp : (n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (2 / 1000 : ℝ) = (n : ℝ) ^ (-(138 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h138 : (n : ℝ) ^ (-(138 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 18 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
        have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (138 / 1000 : ℝ) (by norm_num),
          show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
      linarith only [h2, hsp, h138,
        show 6 * (n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (2 / 1000 : ℝ) = 6 * ((n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (2 / 1000 : ℝ)) by ring]
    have hsq_le : (ρ : ℝ) ^ 2 ≤ 2 * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ^ 2 + 2 * (16 * (Real.log (n : ℝ)) ^ 2) ^ 2 := by
      have h1 := pow_le_pow_left₀ hρ_pos.le hρ_le_sum 2
      nlinarith only [h1, sq_nonneg (301 * (s_max : ℝ) ^ 2 / (n : ℝ) - 16 * (Real.log (n : ℝ)) ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hsq_le ht0.le
    linarith only [hmul, hcase1, hcase2]
  -- Also `s_max / ρ ≥ n^{11/100}`!
  have hsmax_div_ρ : (n : ℝ) ^ (11 / 100 : ℝ) ≤ (s_max : ℝ) / (ρ : ℝ) := by
    rw [le_div_iff₀ hρ_pos]
    have h1 : (n : ℝ) ^ (11 / 100 : ℝ) * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ (s_max : ℝ) / 2 := by
      have hrew : (n : ℝ) ^ (11 / 100 : ℝ) * (301 * (s_max : ℝ) ^ 2 / (n : ℝ))
          = (301 * (n : ℝ) ^ (11 / 100 : ℝ) * (s_max : ℝ) / (n : ℝ)) * (s_max : ℝ) := by ring
      rw [hrew]
      have hfac : 301 * (n : ℝ) ^ (11 / 100 : ℝ) * (s_max : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hn_pos]
        have ha : (s_max : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
          have h27 : 27 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn]
          nlinarith only [hsmax_le_n23, h27, hrpow_pos (2 / 3 : ℝ),
            show 27 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = (27 / Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) by ring]
        have hb := mul_le_mul_of_nonneg_left ha (hrpow_pos (11 / 100 : ℝ)).le
        have hsp : (n : ℝ) ^ (11 / 100 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (233 / 300 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hsp2 : (n : ℝ) = (n : ℝ) ^ (67 / 300 : ℝ) * (n : ℝ) ^ (233 / 300 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hbig : (602 : ℝ) ≤ (n : ℝ) ^ (67 / 300 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (67 / 300 : ℝ) (by norm_num)))
        rw [hsp] at hb
        nlinarith only [hb, hsp2, hbig, hrpow_pos (233 / 300 : ℝ),
          show 301 * (n : ℝ) ^ (11 / 100 : ℝ) * (s_max : ℝ) = 301 * ((n : ℝ) ^ (11 / 100 : ℝ) * (s_max : ℝ)) by ring]
      nlinarith only [hfac, hsmax_pos]
    have h2 : (n : ℝ) ^ (11 / 100 : ℝ) * (16 * (Real.log (n : ℝ)) ^ 2) ≤ (s_max : ℝ) / 2 := by
      have ha := mul_le_mul_of_nonneg_left (show 16 * (Real.log (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ (1 / 1000 : ℝ) by linarith only [hlog2_rpow])
        (hrpow_pos (11 / 100 : ℝ)).le
      have hsp : (n : ℝ) ^ (11 / 100 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (111 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hsp2 : (n : ℝ) ^ (12 / 100 : ℝ) = (n : ℝ) ^ (9 / 1000 : ℝ) * (n : ℝ) ^ (111 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hbig : (32 : ℝ) ≤ (n : ℝ) ^ (9 / 1000 : ℝ) :=
        le_trans (by norm_num) (le_trans hn001 (hrpow_mono (1 / 1000 : ℝ) (9 / 1000 : ℝ) (by norm_num)))
      have hrew : (n : ℝ) ^ (11 / 100 : ℝ) * (16 * (n : ℝ) ^ (1 / 1000 : ℝ)) = 16 * (n : ℝ) ^ (111 / 1000 : ℝ) := by
        rw [← hsp]; ring
      nlinarith only [ha, hrew, hsp2, hbig, hsmax_ge_rpow, hrpow_pos (111 / 1000 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_left hρ_le_sum (hrpow_pos (11 / 100 : ℝ)).le
    linarith only [hmul, h1, h2]
  -- Choose DP parameters `R_star`, `M_A`, `τ_tail`, `δ_glob`!
  set R_star : ℝ := 1000 * Real.sqrt ((ρ : ℝ) * Real.log (n : ℝ)) + 2000 * Real.log (n : ℝ)
  set M_A : ℝ := 1 / 10
  set τ_tail : ℝ := 2 * (n : ℝ) ^ (-(100 : ℝ))
  set δ_glob : ℝ := min (1 / (80 * Real.sqrt (12 * (ρ : ℝ)))) ((1 / (1000 * (ρ : ℝ) * (s_max : ℝ))) ^ (1 / 4 : ℝ))
  have hR_le_1000ρ : R_star ≤ 1000 * (ρ : ℝ) := by
    have hlog_le : Real.log (n : ℝ) ≤ (ρ : ℝ) / 4 := by linarith only [hρ_ge_4log]
    have hsq : Real.sqrt ((ρ : ℝ) * Real.log (n : ℝ)) ≤ (ρ : ℝ) / 2 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hlog_le, hρ_pos]
    dsimp only [R_star]; linarith only [hsq, hlog_le]
  set S_top := (Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ₀ i).card < s_max)
  set S_bot := (Finset.univ : Finset (Fin k)).filter (fun i => s_max ≤ 4 * (colorClassFinset σ₀ i).card)
  have hnbot_ge_n5 : (n : ℝ) / 5 ≤ ((∑ i ∈ S_bot, (colorClassFinset σ₀ i).card : ℕ) : ℝ) := by
    have hn'_ge : (n : ℝ) / 2 - 1 ≤ (n' : ℝ) := by
      have hR : (n : ℝ) ≤ 2 * (n' : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * n' + 1 by omega)
      linarith only [hR]
    have hpart : (∑ i ∈ S_top, (colorClassFinset σ₀ i).card) + (∑ i ∈ S_bot, (colorClassFinset σ₀ i).card) = n' := by
      conv_rhs => rw [← sum_card_colorClassFinset σ₀]
      have hcompl : S_bot = (Finset.univ : Finset (Fin k)).filter (fun i => ¬ 4 * (colorClassFinset σ₀ i).card < s_max) := by
        ext i; simp only [S_bot, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hcompl]; exact Finset.sum_filter_add_sum_filter_not _ _ _
    have htop_sum : ((∑ i ∈ S_top, (colorClassFinset σ₀ i).card : ℕ) : ℝ) ≤ h_def / 2 := by
      push_cast
      calc ∑ i ∈ S_top, ((colorClassFinset σ₀ i).card : ℝ)
          ≤ ∑ _i ∈ S_top, (s_max : ℝ) / 4 := Finset.sum_le_sum fun i hi => by
            have hlt : 4 * (colorClassFinset σ₀ i).card < s_max := (Finset.mem_filter.mp hi).2
            have hR : 4 * ((colorClassFinset σ₀ i).card : ℝ) < (s_max : ℝ) := by exact_mod_cast hlt
            linarith only [hR]
        _ = (k_top : ℝ) * ((s_max : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ h_def / 2 := by linarith only [hktop_le]
    have hhdef_eq : h_def = (n : ℝ) - (n' : ℝ) := by dsimp only [h_def]; rw [Nat.cast_sub hn'_hi]
    have hpartR : ((∑ i ∈ S_top, (colorClassFinset σ₀ i).card : ℕ) : ℝ)
        + ((∑ i ∈ S_bot, (colorClassFinset σ₀ i).card : ℕ) : ℝ) = (n' : ℝ) := by exact_mod_cast hpart
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hpartR, htop_sum, hhdef_eq, hn'_ge, hnR]
  have hbot_ne : S_bot.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty, Nat.cast_zero] at hnbot_ge_n5
    linarith only [hnbot_ge_n5, hn_pos]
  have hcap_top : s_max ^ 2 ≤ 12 * ρ * ∑ i ∈ S_bot, (colorClassFinset σ₀ i).card := by
    have h1 : (s_max : ℝ) ^ 2 ≤ 12 * (ρ : ℝ) * ((∑ i ∈ S_bot, (colorClassFinset σ₀ i).card : ℕ) : ℝ) := by
      have ha : 300 * (s_max : ℝ) ^ 2 ≤ (ρ : ℝ) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hρ_ge_300
      have hb := mul_le_mul_of_nonneg_left hnbot_ge_n5 (show 0 ≤ 12 * (ρ : ℝ) by positivity)
      nlinarith only [ha, hb, sq_nonneg (s_max : ℝ)]
    exact_mod_cast (by simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h1 : ((s_max ^ 2 : ℕ) : ℝ) ≤ ((12 * ρ * ∑ i ∈ S_bot, (colorClassFinset σ₀ i).card : ℕ) : ℝ))
  have htail_glob : ∀ (b_c : ℕ), b_c ≤ s_max → ∀ (x_c y_c : ℝ),
      0 < x_c → x_c ≤ 4 / 5 → x_c * (b_c : ℝ) ≤ 13 * (ρ : ℝ) →
      0 < y_c → y_c ≤ 9 / 10 → |y_c - x_c| * (b_c : ℝ) ≤ 1 / 2 →
      ∑ m ∈ (range (b_c + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x_c * (b_c : ℝ)|),
        binomPMF b_c y_c m ≤ τ_tail := by
    intro b_c _ x_c y_c _ _ hxb hy0 hy910 hdiff
    have hR2_pos : 0 < R_star / 2 := by dsimp only [R_star]; positivity
    have hsub : (range (b_c + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x_c * (b_c : ℝ)|)
        ⊆ (range (b_c + 1)).filter (fun m : ℕ => R_star / 2 < |(m : ℝ) - y_c * (b_c : ℝ)|) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmr, hgt⟩
      refine Finset.mem_filter.mpr ⟨hmr, ?_⟩
      have htri : |(m : ℝ) - x_c * (b_c : ℝ)| ≤ |(m : ℝ) - y_c * (b_c : ℝ)| + |y_c - x_c| * (b_c : ℝ) := by
        have heq : (m : ℝ) - x_c * (b_c : ℝ) = ((m : ℝ) - y_c * (b_c : ℝ)) + (y_c - x_c) * (b_c : ℝ) := by ring
        rw [heq]
        have := abs_add_le ((m : ℝ) - y_c * (b_c : ℝ)) ((y_c - x_c) * (b_c : ℝ))
        have hmul_abs : |(y_c - x_c) * (b_c : ℝ)| = |y_c - x_c| * (b_c : ℝ) := by
          rw [abs_mul]; congr 1; exact abs_of_nonneg (Nat.cast_nonneg b_c)
        linarith only [this, hmul_abs]
      have hR_big : 2 ≤ R_star := by dsimp only [R_star]; linarith only [hlogn, Real.sqrt_nonneg ((ρ : ℝ) * Real.log (n : ℝ))]
      linarith only [hgt, htri, hdiff, hR_big]
    have hbern := binom_bernstein_tail_le b_c hy0.le (by linarith only [hy910]) hR2_pos
    dsimp only at hbern
    have hsum_le : ∑ m ∈ (range (b_c + 1)).filter (fun m : ℕ => R_star < |(m : ℝ) - x_c * (b_c : ℝ)|), binomPMF b_c y_c m
        ≤ ∑ m ∈ (range (b_c + 1)).filter (fun m : ℕ => R_star / 2 < |(m : ℝ) - y_c * (b_c : ℝ)|), binomPMF b_c y_c m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by
        unfold binomPMF; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy0.le _)) (pow_nonneg (by linarith only [hy910]) _)
    refine le_trans (le_trans hsum_le hbern) ?_
    dsimp only [τ_tail]; rw [Real.rpow_def_of_pos hn_pos]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    set σ2 : ℝ := (b_c : ℝ) * y_c * (1 - y_c)
    have hσ2_le : σ2 ≤ 14 * (ρ : ℝ) := by
      have hyb : y_c * (b_c : ℝ) ≤ 14 * (ρ : ℝ) := by
        have h1 : y_c * (b_c : ℝ) - x_c * (b_c : ℝ) ≤ |y_c - x_c| * (b_c : ℝ) := by
          have := le_abs_self (y_c - x_c)
          nlinarith only [this, (Nat.cast_nonneg b_c : (0 : ℝ) ≤ _)]
        have hρ1 : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast (show 1 ≤ ρ by omega)
        linarith only [h1, hdiff, hxb, hρ1]
      dsimp only [σ2]; nlinarith only [hyb, hy0, hy910, (Nat.cast_nonneg b_c : (0 : ℝ) ≤ _)]
    have hσ2_nn : 0 ≤ σ2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hy0.le) (by linarith only [hy910])
    have hden_pos : 0 < 4 * (σ2 + R_star / 2) := by linarith only [hσ2_nn, hR2_pos]
    have hrat_ge : 100 * Real.log (n : ℝ) ≤ (R_star / 2) ^ 2 / (4 * (σ2 + R_star / 2)) := by
      rw [le_div_iff₀ hden_pos]
      have hA : 500 * Real.sqrt ((ρ : ℝ) * Real.log (n : ℝ)) ≤ R_star / 2 := by dsimp only [R_star]; linarith only [hlogn_pos]
      have hB : 1000 * Real.log (n : ℝ) ≤ R_star / 2 := by dsimp only [R_star]; linarith only [Real.sqrt_nonneg ((ρ : ℝ) * Real.log (n : ℝ))]
      have hsqA : 250000 * ((ρ : ℝ) * Real.log (n : ℝ)) ≤ (R_star / 2) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hA 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1; linarith only [h1]
      have hsqB : 1000 * Real.log (n : ℝ) * (R_star / 2) ≤ (R_star / 2) ^ 2 := by nlinarith only [hB, hR2_pos]
      have h1 : 400 * Real.log (n : ℝ) * σ2 ≤ 5600 * ((ρ : ℝ) * Real.log (n : ℝ)) := by
        nlinarith only [hσ2_le, hlogn_pos]
      nlinarith only [hsqA, hsqB, h1, hlogn_pos, hR2_pos]
    linarith only [hrat_ge]
  have hn100_tiny : (n : ℝ) ^ (-(100 : ℝ)) * (n : ℝ) ^ (10 : ℝ) ≤ (n : ℝ) ^ (-(90 : ℝ)) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hn90_le : (n : ℝ) ^ (-(90 : ℝ)) ≤ 1 / (10 : ℝ) ^ 30 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h5 : ((10 : ℝ) ^ 6) ^ 5 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hn001 5
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 5 = (n : ℝ) ^ (5 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h5, hrw, hrpow_mono (5 / 1000 : ℝ) 90 (by norm_num),
      show ((10 : ℝ) ^ 6) ^ 5 = (10 : ℝ) ^ 30 by norm_num]
  have hks5_le : (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) ≤ 2 * (n : ℝ) ^ (6 : ℝ) := by
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hs5 : (s_max : ℝ) ^ 5 ≤ (n : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ hsmax_pos.le hsmax_le_n 5
    have h1n : (1 : ℝ) ≤ (n : ℝ) ^ (5 : ℕ) := one_le_pow₀ hn_ge1
    have hmul : (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) ≤ (n : ℝ) * (2 * (n : ℝ) ^ (5 : ℕ)) :=
      mul_le_mul hk_le_n (by linarith only [hs5, h1n]) (by positivity) hn_pos.le
    have hrw : (n : ℝ) * (2 * (n : ℝ) ^ (5 : ℕ)) = 2 * (n : ℝ) ^ (6 : ℝ) := by
      have h6 : (n : ℝ) ^ (6 : ℝ) = (n : ℝ) ^ (6 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
      rw [h6]; ring
    exact le_trans hmul (le_of_eq hrw)
  have hks5τ : (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail ≤ 4 * (n : ℝ) ^ (-(90 : ℝ)) := by
    dsimp only [τ_tail]
    have h1 := mul_le_mul_of_nonneg_right hks5_le (show 0 ≤ 2 * (n : ℝ) ^ (-(100 : ℝ)) by positivity)
    have h6_10 : (n : ℝ) ^ (6 : ℝ) ≤ (n : ℝ) ^ (10 : ℝ) := hrpow_mono 6 10 (by norm_num)
    have h2 : 2 * (n : ℝ) ^ (6 : ℝ) * (2 * (n : ℝ) ^ (-(100 : ℝ))) ≤ 4 * ((n : ℝ) ^ (-(100 : ℝ)) * (n : ℝ) ^ (10 : ℝ)) := by
      nlinarith only [h6_10, hrpow_pos (-(100 : ℝ))]
    linarith only [h1, h2, hn100_tiny]
  have hs_le_ks5 : ∀ p : ℕ, p ≤ 5 → ((s_max : ℝ) ^ p + 1) ≤ (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) := fun p hp => by
    have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast (show 1 ≤ s_max by omega)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hp_le : (s_max : ℝ) ^ p ≤ (s_max : ℝ) ^ 5 := pow_le_pow_right₀ hs1 hp
    nlinarith only [hp_le, hk1, pow_nonneg hsmax_pos.le 5]
  have hδ0 : 0 < δ_glob := by dsimp only [δ_glob]; exact lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_le : δ_glob ≤ 1 / (80 * Real.sqrt (12 * (ρ : ℝ))) := min_le_left _ _
  have hδ_quartic : 500 * (ρ : ℝ) * (s_max : ℝ) * δ_glob ^ 4 ≤ 1 / 2 := by
    have h1 : δ_glob ≤ (1 / (1000 * (ρ : ℝ) * (s_max : ℝ))) ^ (1 / 4 : ℝ) := min_le_right _ _
    have hpow := pow_le_pow_left₀ hδ0.le h1 4
    have h4 : ((1 / (1000 * (ρ : ℝ) * (s_max : ℝ))) ^ (1 / 4 : ℝ)) ^ 4 = 1 / (1000 * (ρ : ℝ) * (s_max : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h4] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 500 * (ρ : ℝ) * (s_max : ℝ) by positivity)
    have hcan : 500 * (ρ : ℝ) * (s_max : ℝ) * (1 / (1000 * (ρ : ℝ) * (s_max : ℝ))) = 1 / 2 := by
      field_simp [hρ_pos.ne', hsmax_pos.ne']; ring
    linarith only [hmul, hcan]
  have hρ_ge1 : (1000 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ_1000
  have hsrρ : Real.sqrt (13 * (ρ : ℝ)) ≤ (ρ : ℝ) := by
    rw [Real.sqrt_le_left hρ_pos.le]; nlinarith only [hρ_ge1]
  have hsrρ1 : Real.sqrt (ρ : ℝ) ≤ (ρ : ℝ) := by
    rw [Real.sqrt_le_left hρ_pos.le]; nlinarith only [hρ_ge1]
  -- Crucial extended-window overcap product: `ρ * (exp t - 1) * s_max ≥ 2500 * (log n)^{3/2}`!
  have hρts_ge : 2500 * Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (ρ : ℝ) * ((Real.exp t - 1) * (s_max : ℝ)) := by
    have h1 : (1 / 4 : ℝ) * Real.log (n : ℝ) / c_val ≤ (Real.exp t - 1) * (s_max : ℝ) :=
      le_trans htsmax_lo (mul_le_mul_of_nonneg_right hθ'_ge hsmax_pos.le)
    have h2 := mul_le_mul hρ_ge_c h1 (by positivity) hρ_pos.le
    have hcan : 10000 * c_val * Real.sqrt (Real.log (n : ℝ)) * ((1 / 4 : ℝ) * Real.log (n : ℝ) / c_val)
        = 2500 * Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
      field_simp [hc_pos.ne']; ring
    linarith only [h2, hcan]
  have htsmax_ge1 : (1 : ℝ) ≤ t * (s_max : ℝ) := by
    have h1 : (250 : ℝ) ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) / c_val := by
      rw [le_div_iff₀ hc_pos]; linarith only [hc_hi]
    linarith only [h1, htsmax_lo]
  -- Invoke Master Theorem 3.6 (`engine1_doob_dp_bound`)!
  have hdp := engine1_doob_dp_bound (n' := n') (k := k) (s_max := s_max) (ρ := ρ) (r₀ := ρ)
    σ₀ τ₀ (t := t) (R_star := R_star) (M_A := M_A) (τ_tail := τ_tail) (δ_glob := δ_glob)
    (δ_row := 2 * t_cap) (h_def := h_def)
    (Nat.le_succ ρ) hs_max_100k hρ_1000 hσ_hi hτ_hi (by positivity) (Nat.cast_nonneg _)
    hdef_sum hbot_ne hcap_top ht0 ht1
    (by nlinarith only [hθ'_le, htρ2_tiny, sq_nonneg (ρ : ℝ)])
    (by nlinarith only [htρ2_tiny, hρ_ge1, ht0])
    (by nlinarith only [htρ2_tiny])
    (by nlinarith only [htρ2_tiny, hρ_ge1, ht0])
    (by
      have h1 : (1 + Real.sqrt (13 * (ρ : ℝ))) ≤ 2 * (ρ : ℝ) := by linarith only [hsrρ, hρ_ge1]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t * (13 * (ρ : ℝ)) by positivity)
      nlinarith only [h2, htρ2_tiny])
    (by dsimp only [M_A]; norm_num) (by dsimp only [M_A]; norm_num)
    (by dsimp only [M_A]; nlinarith only [hθ'_le, htρ2_tiny, sq_nonneg (ρ : ℝ)])
    (by dsimp only [R_star]; positivity)
    (by
      have hR2 : R_star ^ 2 ≤ 10 ^ 6 * (ρ : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by dsimp only [R_star]; positivity) hR_le_1000ρ 2
        linarith only [this, show (1000 * (ρ : ℝ)) ^ 2 = 10 ^ 6 * (ρ : ℝ) ^ 2 by ring]
      have h1 : R_star ^ 2 + R_star + 13 * (ρ : ℝ) ≤ (10 ^ 6 + 1013) * (ρ : ℝ) ^ 2 := by
        nlinarith only [hR2, hR_le_1000ρ, hρ_ge1]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * t / 2 by positivity)
      linarith only [h2, htρ2_tiny,
        show 3 * t / 2 * ((10 ^ 6 + 1013) * (ρ : ℝ) ^ 2) = (3 * (10 ^ 6 + 1013) / 2 : ℝ) * (t * (ρ : ℝ) ^ 2) by ring])
    (by
      have h1 : (Real.exp t - 1) * (ρ : ℝ) * R_star ≤ (11 / 10 : ℝ) * t * (ρ : ℝ) * (1000 * (ρ : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hθ'_le hρ_pos.le) hR_le_1000ρ (by dsimp only [R_star]; positivity) (by positivity)
      nlinarith only [h1, htρ2_tiny])
    (by
      have h1 : 1 + Real.sqrt (ρ : ℝ) ≤ 2 * (ρ : ℝ) := by linarith only [hsrρ1, hρ_ge1]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hθ'_le hρ_pos.le) h1 (by positivity) (by positivity)
      nlinarith only [h2, htρ2_tiny])
    (by dsimp only [τ_tail]; positivity)
    (by
      have h1 := mul_le_mul_of_nonneg_right (hs_le_ks5 4 (by norm_num)) (show 0 ≤ τ_tail by dsimp only [τ_tail]; positivity)
      linarith only [h1, hks5τ, hn90_le])
    (by
      have hk_le : (k : ℝ) * ((s_max : ℝ) ^ 3 + 1) ≤ (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) := by
        have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast (show 1 ≤ s_max by omega)
        exact mul_le_mul_of_nonneg_left (by linarith only [pow_le_pow_right₀ hs1 (show 3 ≤ 5 by norm_num)]) hk_pos.le
      have h1 : 30 * (k : ℝ) * ((s_max : ℝ) ^ 3 + 1) * τ_tail ≤ 120 * (n : ℝ) ^ (-(90 : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hk_le (show 0 ≤ τ_tail by dsimp only [τ_tail]; positivity)
        nlinarith only [this, hks5τ]
      have hrhs_ge : (1 / 10 : ℝ) * t * ((s_max : ℝ) ^ 2 / (20 * (n' : ℝ))) ≥ (n : ℝ) ^ (-(2 : ℝ)) := by
        have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast (show 1 ≤ s_max by omega)
        have hn'_le : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_hi
        have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (show 0 < n' by omega)
        have hrew : (1 / 10 : ℝ) * t * ((s_max : ℝ) ^ 2 / (20 * (n' : ℝ)))
            = ((t * (s_max : ℝ)) * (s_max : ℝ)) / (200 * (n' : ℝ)) := by ring
        rw [hrew, ge_iff_le, le_div_iff₀ (by positivity)]
        have h200 : 200 * (n' : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) ≤ 1 := by
          have h1' : (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ) ^ (-(1 : ℝ)) := by
            conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
          have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hinv : (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 10000 := by
            rw [Real.rpow_neg hn_pos.le, Real.rpow_one, inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num) hnR
          nlinarith only [hn'_le, h1', hinv, hrpow_pos (-(2 : ℝ))]
        nlinarith only [htsmax_ge1, hs1, h200]
      have hn90_n2 : 120 * (n : ℝ) ^ (-(90 : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
        have hsp : (n : ℝ) ^ (-(90 : ℝ)) = (n : ℝ) ^ (-(88 : ℝ)) * (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h88 : (n : ℝ) ^ (-(88 : ℝ)) ≤ 1 / 120 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn001 (hrpow_mono _ _ (by norm_num))))
        nlinarith only [hsp, h88, hrpow_pos (-(2 : ℝ))]
      linarith only [h1, hrhs_ge, hn90_n2])
    (by
      have hk_le : (k : ℝ) * ((s_max : ℝ) ^ 4 + 1) ≤ (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) := by
        have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast (show 1 ≤ s_max by omega)
        exact mul_le_mul_of_nonneg_left (by linarith only [pow_le_pow_right₀ hs1 (show 4 ≤ 5 by norm_num)]) hk_pos.le
      have h1 : 400 * (k : ℝ) * ((s_max : ℝ) ^ 4 + 1) * τ_tail ≤ 1600 * (n : ℝ) ^ (-(90 : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hk_le (show 0 ≤ τ_tail by dsimp only [τ_tail]; positivity)
        nlinarith only [this, hks5τ]
      have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max_100k
      linarith only [h1, hn90_le, hsR])
    (by linarith only [hks5τ, hn90_le])
    htail_glob hδ0 hδ_le hδ_quartic
    (by
      rw [div_le_iff₀ (by positivity)]
      have hbig : (2 * (10 : ℝ) ^ 10 : ℝ) ≤ (ρ : ℝ) * ((Real.exp t - 1) * (s_max : ℝ)) := by
        nlinarith only [hρts_ge, hlogn, hsr_log_ge]
      have h2 := mul_le_mul_of_nonneg_left hbig hρ_pos.le
      nlinarith only [h2, hρ_pos, show 0.10 * (Real.exp t - 1) * (ρ : ℝ) ^ 2 * ((s_max : ℝ) / 20)
          = (1 / 200 : ℝ) * ((ρ : ℝ) * ((ρ : ℝ) * ((Real.exp t - 1) * (s_max : ℝ)))) by ring])
    (by
      have hlog_le : Real.log (3 * Real.sqrt (s_max : ℝ)) ≤ Real.log (n : ℝ) := by
        refine Real.log_le_log (by positivity) ?_
        have hsq : Real.sqrt (s_max : ℝ) ≤ (s_max : ℝ) / 10 := by
          rw [Real.sqrt_le_left (by positivity)]
          have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max_100k
          nlinarith only [hsR]
        linarith only [hsq, hsmax_le_n]
      have h3 : 10000 * Real.log (n : ℝ) ≤ (ρ : ℝ) * ((Real.exp t - 1) * (s_max : ℝ)) := by
        nlinarith only [hρts_ge, hsr_log_ge, hlogn_pos]
      linarith only [hlog_le, h3, hlogn_pos,
        show 0.015 * (ρ : ℝ) * (Real.exp t - 1) * ((s_max : ℝ) / 4)
            = (15 / 4000 : ℝ) * ((ρ : ℝ) * ((Real.exp t - 1) * (s_max : ℝ))) by ring])
    (by
      have h3 : 10000 * Real.log (n : ℝ) ≤ (ρ : ℝ) * ((Real.exp t - 1) * (s_max : ℝ)) := by
        nlinarith only [hρts_ge, hsr_log_ge, hlogn_pos]
      linarith only [h3, hlogn,
        show 0.019 * (ρ : ℝ) * (Real.exp t - 1) * ((s_max : ℝ) / 4)
            = (19 / 4000 : ℝ) * ((ρ : ℝ) * ((Real.exp t - 1) * (s_max : ℝ))) by ring])
  dsimp only at hdp
  refine le_trans hdp (Real.exp_le_exp.mpr ?_)
  set η_bulk : ℝ := (2 * t_cap + 1) / (s_max : ℝ) + 600 * t * (1 + 13 * (ρ : ℝ)) + 200 / (s_max : ℝ) ^ 2
  have hn'm1_ge : (n : ℝ) / 3 ≤ (n' : ℝ) - 1 := by
    have hR : (n : ℝ) ≤ 2 * (n' : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * n' + 1 by omega)
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hR, hnR]
  have hn'm1_pos : (0 : ℝ) < (n' : ℝ) - 1 := by linarith only [hn'm1_ge, hn_pos]
  have hn'_le : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_hi
  have hlogk1_le : 1 + Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      push_cast; linarith only [this, hn_ge1]
    have h1 := Real.log_le_log (by positivity) hk1_le
    rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, hlog2, hlogn]
  have hlogk1_pos : 0 < 1 + Real.log ((k + 1 : ℕ) : ℝ) := by
    have hnn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))
    linarith only [hnn]
  have hdecay_13 : (n : ℝ) ^ (-(13 / 200 : ℝ)) ≤ (1 / (10 : ℝ) ^ 18) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hsp : (n : ℝ) ^ (-(13 / 200 : ℝ)) = (n : ℝ) ^ (-(3 / 200 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h3 : (n : ℝ) ^ (-(3 / 200 : ℝ)) ≤ 1 / (10 : ℝ) ^ 18 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hp3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
      have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith only [hp3, hrw, hrpow_mono (3 / 1000 : ℝ) (3 / 200 : ℝ) (by norm_num),
        show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
    nlinarith only [hsp, h3, hrpow_pos (-(1 / 20 : ℝ))]
  have ht_sr_sρ : t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)) ≤ 650 * (n : ℝ) ^ (-(13 / 200 : ℝ)) := by
    have hsq : (t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ))) ^ 2 ≤ (650 * (n : ℝ) ^ (-(13 / 200 : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow,
        show ((n : ℝ) ^ (-(13 / 200 : ℝ))) ^ 2 = (n : ℝ) ^ (-(13 / 100 : ℝ)) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
      have h1 : t ^ 2 * ((s_max : ℝ) * (ρ : ℝ))
          ≤ 301 * (t * (s_max : ℝ)) ^ 2 * ((s_max : ℝ) / (n : ℝ)) + 16 * (t * (s_max : ℝ)) * (t * (Real.log (n : ℝ)) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hρ_le_sum (show 0 ≤ t ^ 2 * (s_max : ℝ) by positivity)
        linarith only [this, show t ^ 2 * (s_max : ℝ) * (301 * (s_max : ℝ) ^ 2 / (n : ℝ) + 16 * (Real.log (n : ℝ)) ^ 2)
            = 301 * (t * (s_max : ℝ)) ^ 2 * ((s_max : ℝ) / (n : ℝ)) + 16 * (t * (s_max : ℝ)) * (t * (Real.log (n : ℝ)) ^ 2) by ring]
      have hA : 301 * (t * (s_max : ℝ)) ^ 2 * ((s_max : ℝ) / (n : ℝ)) ≤ 400000 * (n : ℝ) ^ (-(13 / 100 : ℝ)) := by
        have hts2 : (t * (s_max : ℝ)) ^ 2 ≤ 49 * (Real.log (n : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) htsmax_hi 2; linarith only [this]
        have hsdiv : (s_max : ℝ) / (n : ℝ) ≤ 27 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
          rw [div_le_iff₀ hn_pos]
          have hsp : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
          rw [show 27 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) * (n : ℝ)
              = 27 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)) / Real.log (n : ℝ) by ring, hsp]
          exact hsmax_le_n23
        have hmul := mul_le_mul (show 301 * (t * (s_max : ℝ)) ^ 2 ≤ 301 * 49 * (Real.log (n : ℝ)) ^ 2 by linarith only [hts2])
          hsdiv (by positivity) (by positivity)
        have hcan : 301 * 49 * (Real.log (n : ℝ)) ^ 2 * (27 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ))
            = 301 * 49 * 27 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by field_simp [hlogn_pos.ne']
        have hprod : Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (-(13 / 100 : ℝ)) := by
          have ha := mul_le_mul_of_nonneg_right hlog_rpow (hrpow_pos (-(1 / 3 : ℝ))).le
          have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (1 / 1000 - 1 / 3 : ℝ) := by
            rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
          exact le_trans ha (by rw [hsp]; exact hrpow_mono _ _ (by norm_num))
        linarith only [hmul, hcan, hprod, hrpow_pos (-(13 / 100 : ℝ))]
      have hB : 16 * (t * (s_max : ℝ)) * (t * (Real.log (n : ℝ)) ^ 2) ≤ 700 * (n : ℝ) ^ (-(13 / 100 : ℝ)) := by
        have h1' : 16 * (t * (s_max : ℝ)) * (t * (Real.log (n : ℝ)) ^ 2)
            ≤ 16 * (7 * Real.log (n : ℝ)) * (6 * (n : ℝ) ^ (-(14 / 100 : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul (by linarith only [htsmax_hi]) (mul_le_mul_of_nonneg_right ht_hi (sq_nonneg _)) (by positivity) (by positivity)
        have hrew : 16 * (7 * Real.log (n : ℝ)) * (6 * (n : ℝ) ^ (-(14 / 100 : ℝ)) * (Real.log (n : ℝ)) ^ 2)
            = 672 * ((Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (-(14 / 100 : ℝ))) := by ring
        have hprod : (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(13 / 100 : ℝ)) := by
          have hl3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
            have ha := pow_le_pow_left₀ hlogn_pos.le hlog_rpow 3
            have hb : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            linarith only [ha, hb]
          have ha := mul_le_mul_of_nonneg_right hl3 (hrpow_pos (-(14 / 100 : ℝ))).le
          have hsp : (n : ℝ) ^ (3 / 1000 : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ)) = (n : ℝ) ^ (-(137 / 1000 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          exact le_trans ha (by rw [hsp]; exact hrpow_mono _ _ (by norm_num))
        linarith only [h1', hrew, hprod, hrpow_pos (-(13 / 100 : ℝ))]
      have hpos13 := hrpow_pos (-(13 / 100 : ℝ))
      linarith only [h1, hA, hB, hpos13]
    nlinarith only [hsq, show 0 ≤ t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)) by positivity, hrpow_pos (-(13 / 200 : ℝ))]
  have hρ_le_smax : (ρ : ℝ) ≤ (s_max : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (11 / 100 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    have := (le_div_iff₀ hρ_pos).mp (le_trans h1 hsmax_div_ρ)
    linarith only [this]
  have htρ_le : t * (ρ : ℝ) ≤ 650 * (n : ℝ) ^ (-(13 / 200 : ℝ)) := by
    have h1 : (ρ : ℝ) ≤ Real.sqrt ((s_max : ℝ) * (ρ : ℝ)) := by
      rw [Real.le_sqrt hρ_pos.le (by positivity)]; nlinarith only [hρ_le_smax, hρ_pos]
    linarith only [mul_le_mul_of_nonneg_left h1 ht0.le, ht_sr_sρ]
  have ht_sr_s : t * Real.sqrt (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) ≤ 20 * (n : ℝ) ^ (-(13 / 200 : ℝ)) := by
    have hsq : (t * Real.sqrt (s_max : ℝ)) ^ 2 ≤ 42 * Real.log (n : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt hsmax_pos.le]
      have h1 : t ^ 2 * (s_max : ℝ) = t * (t * (s_max : ℝ)) := by ring
      rw [h1]
      have h2 := mul_le_mul ht_hi htsmax_hi (by positivity) (by positivity)
      linarith only [h2]
    have hsq2 : (t * Real.sqrt (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ))) ^ 2
        ≤ 168 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by
      rw [mul_pow]
      have hl2 : (1 + Real.log ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ hlogk1_pos.le hlogk1_le 2; linarith only [this]
      have hmul := mul_le_mul hsq hl2 (sq_nonneg _) (by positivity)
      linarith only [hmul]
    have hlog3 : (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(13 / 100 : ℝ)) := by
      have hl3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
        have h1 := pow_le_pow_left₀ hlogn_pos.le hlog_rpow 3
        have h2 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h1, h2]
      have ha := mul_le_mul_of_nonneg_right hl3 (hrpow_pos (-(14 / 100 : ℝ))).le
      have hsp : (n : ℝ) ^ (3 / 1000 : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ)) = (n : ℝ) ^ (-(137 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      exact le_trans ha (by rw [hsp]; exact hrpow_mono _ _ (by norm_num))
    have hsq_fin : (t * Real.sqrt (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ))) ^ 2
        ≤ (20 * (n : ℝ) ^ (-(13 / 200 : ℝ))) ^ 2 := by
      conv_rhs =>
        rw [mul_pow,
          show ((n : ℝ) ^ (-(13 / 200 : ℝ))) ^ 2 = (n : ℝ) ^ (-(13 / 100 : ℝ)) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
      linarith only [hsq2, hlog3, hrpow_pos (-(13 / 100 : ℝ))]
    nlinarith only [hsq_fin, show 0 ≤ t * Real.sqrt (s_max : ℝ) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) by positivity, hrpow_pos (-(13 / 200 : ℝ))]
  have hterm_bracket :
      ((s_max : ℝ) / ((n' : ℝ) - 1)) * (
          200001 * t ^ 2 * (n' : ℝ)
          + 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (n' : ℝ)
          + 12 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          + 1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          + 46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def)
        ≤ (1 / 200 : ℝ) * h_def + (1 / 32 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hn'_div : (n' : ℝ) / ((n' : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hn'm1_pos]
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hn'm1_ge, hnR]
    have hs_div_n' : (s_max : ℝ) / ((n' : ℝ) - 1) ≤ 81 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
      have h1 : (s_max : ℝ) / ((n' : ℝ) - 1) ≤ (s_max : ℝ) / ((n : ℝ) / 3) :=
        div_le_div_of_nonneg_left hsmax_pos.le (by positivity) hn'm1_ge
      have h2 : (s_max : ℝ) / ((n : ℝ) / 3) = 3 * ((s_max : ℝ) / (n : ℝ)) := by ring
      have h3 : (s_max : ℝ) / (n : ℝ) ≤ 27 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
        rw [div_le_iff₀ hn_pos]
        have hsp : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [show 27 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) * (n : ℝ)
            = 27 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)) / Real.log (n : ℝ) by ring, hsp]
        exact hsmax_le_n23
      linarith only [h1, h2, h3,
        show 3 * (27 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ)) = 81 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) by ring]
    have hp1 : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (200001 * t ^ 2 * (n' : ℝ)) ≤ (1 / 256 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hrew : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (200001 * t ^ 2 * (n' : ℝ))
          = 200001 * (t * (t * (s_max : ℝ))) * ((n' : ℝ) / ((n' : ℝ) - 1)) := by ring
      rw [hrew]
      have h1 : t * (t * (s_max : ℝ)) ≤ 42 * Real.log (n : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by
        have := mul_le_mul ht_hi htsmax_hi (by positivity) (by positivity); linarith only [this]
      have h2 : Real.log (n : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(13 / 200 : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_right hlog_rpow (hrpow_pos (-(14 / 100 : ℝ))).le
        have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(14 / 100 : ℝ)) = (n : ℝ) ^ (-(139 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        exact le_trans ha (by rw [hsp]; exact hrpow_mono _ _ (by norm_num))
      have h3 := mul_le_mul (show 200001 * (t * (t * (s_max : ℝ))) ≤ 200001 * 42 * (n : ℝ) ^ (-(13 / 200 : ℝ)) by linarith only [h1, h2])
        hn'_div (by positivity) (by positivity)
      linarith only [h3, hdecay_13, hrpow_pos (-(1 / 20 : ℝ))]
    have hp2 : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (n' : ℝ))
        ≤ (1 / 256 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hrew : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (n' : ℝ))
          = 175000 * (t * (s_max : ℝ)) ^ 2 * (t * (1 + 13 * (ρ : ℝ))) * ((n' : ℝ) / ((n' : ℝ) - 1)) := by ring
      rw [hrew]
      have hts2 : (t * (s_max : ℝ)) ^ 2 ≤ 49 * (Real.log (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) htsmax_hi 2; linarith only [this]
      have ht1ρ : t * (1 + 13 * (ρ : ℝ)) ≤ 14 * (t * (ρ : ℝ)) := by nlinarith only [ht0, hρ_ge1]
      have hprod : (Real.log (n : ℝ)) ^ 2 * (t * (ρ : ℝ)) ≤ 650 * (n : ℝ) ^ (-(6 / 100 : ℝ)) := by
        have h1 := mul_le_mul hlog2_rpow htρ_le (by positivity) (by positivity)
        have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(13 / 200 : ℝ)) = (n : ℝ) ^ (-(64 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hle := hrpow_mono (-(64 / 1000 : ℝ)) (-(6 / 100 : ℝ)) (by norm_num)
        linarith only [h1, hsp, hle,
          show (n : ℝ) ^ (1 / 1000 : ℝ) * (650 * (n : ℝ) ^ (-(13 / 200 : ℝ)))
              = 650 * ((n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(13 / 200 : ℝ))) by ring]
      have h6_20 : (n : ℝ) ^ (-(6 / 100 : ℝ)) ≤ (1 / (10 : ℝ) ^ 18) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        have hsp : (n : ℝ) ^ (-(6 / 100 : ℝ)) = (n : ℝ) ^ (-(1 / 100 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h100 : (n : ℝ) ^ (-(1 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 18 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
          have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (1 / 100 : ℝ) (by norm_num),
            show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
        nlinarith only [hsp, h100, hrpow_pos (-(1 / 20 : ℝ))]
      have hm1 : 175000 * (t * (s_max : ℝ)) ^ 2 * (t * (1 + 13 * (ρ : ℝ)))
          ≤ 175000 * 49 * 14 * 650 * (n : ℝ) ^ (-(6 / 100 : ℝ)) := by
        have ha := mul_le_mul (show 175000 * (t * (s_max : ℝ)) ^ 2 ≤ 175000 * 49 * (Real.log (n : ℝ)) ^ 2 by linarith only [hts2])
          ht1ρ (by positivity) (by positivity)
        linarith only [ha, hprod]
      have hm2 := mul_le_mul hm1 hn'_div (by positivity) (by positivity)
      linarith only [hm2, h6_20, hrpow_pos (-(1 / 20 : ℝ))]
    have hp34 : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (12 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ)))
        ≤ (1 / 256 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have h1 : 12 * t + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 ≤ 800020 * (t * (s_max : ℝ)) ^ 2 := by
        nlinarith only [htsmax_ge1, ht1]
      have hts2 : (t * (s_max : ℝ)) ^ 2 ≤ 49 * (Real.log (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) htsmax_hi 2; linarith only [this]
      have hmul := mul_le_mul hs_div_n'
        (mul_le_mul (le_trans h1 (show 800020 * (t * (s_max : ℝ)) ^ 2 ≤ 800020 * (49 * (Real.log (n : ℝ)) ^ 2) by linarith only [hts2]))
          hlogk1_le hlogk1_pos.le (by positivity))
        (by positivity) (by positivity)
      have hcan : (81 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ)) * (800020 * (49 * (Real.log (n : ℝ)) ^ 2) * (2 * Real.log (n : ℝ)))
          = 81 * 800020 * 49 * 2 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by
        field_simp [hlogn_pos.ne']
      have hprod : (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (-(13 / 200 : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_right hlog2_rpow (hrpow_pos (-(1 / 3 : ℝ))).le
        have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (1 / 1000 - 1 / 3 : ℝ) := by
          rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
        exact le_trans ha (by rw [hsp]; exact hrpow_mono _ _ (by norm_num))
      have hrew_l : 12 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ)) + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
          = (12 * t + 800004 * t ^ 2 * (s_max : ℝ) ^ 2) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) := by ring
      rw [hrew_l]; linarith only [hmul, hcan, hprod, hdecay_13, hrpow_pos (-(1 / 20 : ℝ))]
    -- Piece 5: with `t_cap^2 ≤ 3 * log n * s_max`, `η_bulk^2 * s_max ≤ 200 * log n`!
    have hp5 : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 + Real.log ((k + 1 : ℕ) : ℝ)))
        ≤ (1 / 256 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hη_sq : η_bulk ^ 2 ≤ 3 * ((2 * t_cap + 1) / (s_max : ℝ)) ^ 2
          + 3 * (600 * t * (1 + 13 * (ρ : ℝ))) ^ 2 + 3 * (200 / (s_max : ℝ) ^ 2) ^ 2 := by
        dsimp only [η_bulk]
        nlinarith only [sq_nonneg ((2 * t_cap + 1) / (s_max : ℝ) - 600 * t * (1 + 13 * (ρ : ℝ))),
          sq_nonneg (600 * t * (1 + 13 * (ρ : ℝ)) - 200 / (s_max : ℝ) ^ 2),
          sq_nonneg ((2 * t_cap + 1) / (s_max : ℝ) - 200 / (s_max : ℝ) ^ 2)]
      have htcap_le_sq : (2 * t_cap + 1) ^ 2 ≤ 30 * Real.log (n : ℝ) * (s_max : ℝ) := by
        have ht2 : t_cap ^ 2 ≤ 3 * Real.log (n : ℝ) * (s_max : ℝ) :=
          le_trans htcap_sq (mul_le_mul_of_nonneg_left hs_max_lo (by positivity))
        have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max_100k
        have h1 : (2 * t_cap + 1) ^ 2 ≤ 8 * t_cap ^ 2 + 2 := by nlinarith only [sq_nonneg (2 * t_cap - 1)]
        nlinarith only [h1, ht2, hlogn, hsR]
      have hη13 : 3 * ((2 * t_cap + 1) / (s_max : ℝ)) ^ 2 + 3 * (200 / (s_max : ℝ) ^ 2) ^ 2
          ≤ 100 * Real.log (n : ℝ) / (s_max : ℝ) := by
        have ha : ((2 * t_cap + 1) / (s_max : ℝ)) ^ 2 ≤ 30 * Real.log (n : ℝ) / (s_max : ℝ) := by
          rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hsmax_pos) hsmax_pos]; nlinarith only [htcap_le_sq, hsmax_pos]
        have hb : (200 / (s_max : ℝ) ^ 2) ^ 2 ≤ Real.log (n : ℝ) / (s_max : ℝ) := by
          rw [div_pow, ← pow_mul, div_le_div_iff₀ (pow_pos hsmax_pos 4) hsmax_pos]
          have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max_100k
          have hs2 : (100000 : ℝ) ≤ (s_max : ℝ) ^ 2 := by nlinarith only [hsR]
          have hs3 : (40000 : ℝ) ≤ (s_max : ℝ) ^ 3 := by nlinarith only [hsR, hs2]
          have hs4 : (40000 : ℝ) * (s_max : ℝ) ≤ (s_max : ℝ) ^ 4 := by
            rw [show (s_max : ℝ) ^ 4 = (s_max : ℝ) ^ 3 * (s_max : ℝ) by ring]
            nlinarith only [hs3, hsmax_pos]
          nlinarith only [hs4, hsmax_pos, hlogn]
        linarith only [ha, hb, show 3 * (30 * Real.log (n : ℝ) / (s_max : ℝ)) + 3 * (Real.log (n : ℝ) / (s_max : ℝ))
            = 93 * (Real.log (n : ℝ) / (s_max : ℝ)) by ring,
          show 100 * Real.log (n : ℝ) / (s_max : ℝ) = 100 * (Real.log (n : ℝ) / (s_max : ℝ)) by ring,
          show (0 : ℝ) ≤ Real.log (n : ℝ) / (s_max : ℝ) by positivity]
      have hrew : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 + Real.log ((k + 1 : ℕ) : ℝ)))
          = 1200 * (η_bulk ^ 2 * (s_max : ℝ)) * ((s_max : ℝ) / ((n' : ℝ) - 1)) * (t * (s_max : ℝ)) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ)) := by ring
      rw [hrew]
      have hη_smax : η_bulk ^ 2 * (s_max : ℝ) ≤ 100 * Real.log (n : ℝ) + 3 * (8400 * (t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)))) ^ 2 * (ρ : ℝ) := by
        have h1 : 3 * (600 * t * (1 + 13 * (ρ : ℝ))) ^ 2 * (s_max : ℝ)
            ≤ 3 * (8400 * (t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)))) ^ 2 * (ρ : ℝ) := by
          have ha : 600 * t * (1 + 13 * (ρ : ℝ)) ≤ 8400 * (t * (ρ : ℝ)) := by nlinarith only [ht0, hρ_ge1]
          have hb := pow_le_pow_left₀ (by positivity) ha 2
          have hc := mul_le_mul_of_nonneg_right hb hsmax_pos.le
          have hrew2 : (8400 * (t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)))) ^ 2 * (ρ : ℝ)
              = (8400 * (t * (ρ : ℝ))) ^ 2 * (s_max : ℝ) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          linarith only [hc, hrew2]
        have h2 : (3 * ((2 * t_cap + 1) / (s_max : ℝ)) ^ 2 + 3 * (200 / (s_max : ℝ) ^ 2) ^ 2) * (s_max : ℝ)
            ≤ 100 * Real.log (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hη13 hsmax_pos.le
          rwa [div_mul_cancel₀ _ hsmax_pos.ne'] at this
        have h3 := mul_le_mul_of_nonneg_right hη_sq hsmax_pos.le
        linarith only [h1, h2, h3]
      have hη_smax_clean : η_bulk ^ 2 * (s_max : ℝ) ≤ 101 * Real.log (n : ℝ) := by
        have h1 : 3 * (8400 * (t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)))) ^ 2 * (ρ : ℝ) ≤ Real.log (n : ℝ) := by
          have hrew2 : 3 * (8400 * (t * Real.sqrt ((s_max : ℝ) * (ρ : ℝ)))) ^ 2 * (ρ : ℝ)
              = 3 * 8400 ^ 2 * ((t * (ρ : ℝ) ^ 2) * (t * (s_max : ℝ))) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          rw [hrew2]
          have hmul := mul_le_mul htρ2_tiny htsmax_hi (by positivity) (by positivity)
          linarith only [hmul, hlogn_pos]
        linarith only [hη_smax, h1]
      have hts2 : (t * (s_max : ℝ)) ^ 2 ≤ 49 * (Real.log (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) htsmax_hi 2; linarith only [this]
      have hm1 := mul_le_mul (show 1200 * (η_bulk ^ 2 * (s_max : ℝ)) ≤ 1200 * 101 * Real.log (n : ℝ) by linarith only [hη_smax_clean])
        hs_div_n' (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 hts2 (by positivity) (by positivity)
      have hm3 := mul_le_mul hm2 hlogk1_le hlogk1_pos.le (by positivity)
      have hcan : 1200 * 101 * Real.log (n : ℝ) * (81 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ))
            * (49 * (Real.log (n : ℝ)) ^ 2) * (2 * Real.log (n : ℝ))
          = 1200 * 101 * 81 * 49 * 2 * ((Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by
        field_simp [hlogn_pos.ne']
      have hprod : (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (-(13 / 200 : ℝ)) := by
        have hl3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 / 1000 : ℝ) := by
          have h1 := pow_le_pow_left₀ hlogn_pos.le hlog_rpow 3
          have h2 : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          linarith only [h1, h2]
        have ha := mul_le_mul_of_nonneg_right hl3 (hrpow_pos (-(1 / 3 : ℝ))).le
        have hsp : (n : ℝ) ^ (3 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (3 / 1000 - 1 / 3 : ℝ) := by
          rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
        exact le_trans ha (by rw [hsp]; exact hrpow_mono _ _ (by norm_num))
      linarith only [hm3, hcan, hprod, hdecay_13, hrpow_pos (-(1 / 20 : ℝ))]
    have hp6 : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def) ≤ (1 / 200 : ℝ) * h_def := by
      have hrew : ((s_max : ℝ) / ((n' : ℝ) - 1)) * (46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def)
          = (46080 * ((s_max : ℝ) / ((n' : ℝ) - 1)) * (t * (s_max : ℝ)) ^ 2) * h_def := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hts2 : (t * (s_max : ℝ)) ^ 2 ≤ 49 * (Real.log (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) htsmax_hi 2; linarith only [this]
      have h1 := mul_le_mul (show 46080 * ((s_max : ℝ) / ((n' : ℝ) - 1)) ≤ 46080 * (81 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ)) by linarith only [hs_div_n'])
        hts2 (by positivity) (by positivity)
      have hcan : 46080 * (81 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ)) * (49 * (Real.log (n : ℝ)) ^ 2)
          = 46080 * 81 * 49 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by field_simp [hlogn_pos.ne']
      have hprod : Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / (10 : ℝ) ^ 18 := by
        have ha := mul_le_mul_of_nonneg_right hlog_rpow (hrpow_pos (-(1 / 3 : ℝ))).le
        have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (-(1 / 3 - 1 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        conv_rhs at ha => rw [hsp, Real.rpow_neg hn_pos.le, inv_eq_one_div]
        refine le_trans ha (one_div_le_one_div_of_le (by positivity) ?_)
        have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
        have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (1 / 3 - 1 / 1000 : ℝ) (by norm_num),
          show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
      linarith only [h1, hcan, hprod]
    linarith only [hp1, hp2, hp34, hp5, hp6, hrpow_pos (-(1 / 20 : ℝ)),
      show ((s_max : ℝ) / ((n' : ℝ) - 1)) * (
            200001 * t ^ 2 * (n' : ℝ)
            + 175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (n' : ℝ)
            + 12 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ))
            + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
            + 1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 + Real.log ((k + 1 : ℕ) : ℝ))
            + 46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def)
        = ((s_max : ℝ) / ((n' : ℝ) - 1)) * (200001 * t ^ 2 * (n' : ℝ))
          + ((s_max : ℝ) / ((n' : ℝ) - 1)) * (175000 * t ^ 3 * (1 + 13 * (ρ : ℝ)) * (s_max : ℝ) * (n' : ℝ))
          + ((s_max : ℝ) / ((n' : ℝ) - 1)) * (12 * t * (1 + Real.log ((k + 1 : ℕ) : ℝ))
              + 800004 * t ^ 2 * (s_max : ℝ) ^ 2 * (1 + Real.log ((k + 1 : ℕ) : ℝ)))
          + ((s_max : ℝ) / ((n' : ℝ) - 1)) * (1200 * η_bulk ^ 2 * t ^ 2 * (s_max : ℝ) ^ 3 * (1 + Real.log ((k + 1 : ℕ) : ℝ)))
          + ((s_max : ℝ) / ((n' : ℝ) - 1)) * (46080 * t ^ 2 * (s_max : ℝ) ^ 2 * h_def) by ring]
  have hterm_ktop : (k_top : ℝ) * deltaCTopVal k s_max ρ t τ_tail ≤ (1 / 200 : ℝ) * h_def := by
    have hΔ_le : deltaCTopVal k s_max ρ t τ_tail ≤ (1 / 400 : ℝ) * (s_max : ℝ) := by
      unfold deltaCTopVal
      have hlog_le : (1 / 2 : ℝ) * Real.log (2 * Real.pi * (s_max : ℝ)) + 3 ≤ (1 / 1000 : ℝ) * (s_max : ℝ) := by
        have h1 : Real.log (2 * Real.pi * (s_max : ℝ)) ≤ 2 * Real.sqrt (s_max : ℝ) + 5 := by
          have h2 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (s_max : ℝ) by positivity)
          have h3 : Real.log (2 * Real.pi * (s_max : ℝ)) = Real.log (2 * Real.pi) + 2 * Real.log (Real.sqrt (s_max : ℝ)) := by
            rw [Real.log_mul (by positivity) hsmax_pos.ne']
            congr 1; conv_lhs => rw [← Real.sq_sqrt hsmax_pos.le]
            rw [Real.log_pow]; push_cast; ring
          have h2pi : Real.log (2 * Real.pi) ≤ 2 * Real.pi - 1 := Real.log_le_sub_one_of_pos (by positivity)
          have hpi4 : Real.pi < 4 := Real.pi_lt_four
          linarith only [h2, h3, h2pi, hpi4]
        have hs12 : (10 : ℝ) ^ 12 ≤ (s_max : ℝ) := by
          have hsq := pow_le_pow_left₀ (by positivity) hn001 2
          have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          linarith only [hsq, hrw, hrpow_mono (2 / 1000 : ℝ) (12 / 100 : ℝ) (by norm_num), hsmax_ge_rpow,
            show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
        have hsq : Real.sqrt (s_max : ℝ) ≤ (s_max : ℝ) / 2000 := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hs12]
        linarith only [h1, hsq, hs12]
      have h2t : 2 * t * (s_max : ℝ) ≤ (1 / 1000 : ℝ) * (s_max : ℝ) := by nlinarith only [ht1, hsmax_pos]
      have h600 : 600 * (Real.exp t - 1) ^ 2 * (ρ : ℝ) ^ 2 * (s_max : ℝ) ≤ (1 / 10000 : ℝ) * (s_max : ℝ) := by
        have h1 : (Real.exp t - 1) ^ 2 * (ρ : ℝ) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 * t * (t * (ρ : ℝ) ^ 2) := by
          have := pow_le_pow_left₀ (by linarith only [hθ'_ge, ht0]) hθ'_le 2
          nlinarith only [this, sq_nonneg (ρ : ℝ)]
        have h2 : 600 * ((11 / 10 : ℝ) ^ 2 * t * (t * (ρ : ℝ) ^ 2)) ≤ 1 / 10000 := by
          nlinarith only [ht1, ht0, htρ2_tiny]
        nlinarith only [h1, h2, hsmax_pos]
      have h3M : 3000000 * t ^ 3 * (ρ : ℝ) * (1 + (ρ : ℝ)) * (s_max : ℝ) ≤ (1 / 10000 : ℝ) * (s_max : ℝ) := by
        have h1 : (ρ : ℝ) * (1 + (ρ : ℝ)) ≤ 2 * (ρ : ℝ) ^ 2 := by nlinarith only [hρ_ge1]
        have h2 : t ^ 3 * (2 * (ρ : ℝ) ^ 2) = 2 * t ^ 2 * (t * (ρ : ℝ) ^ 2) := by ring
        have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3000000 * t ^ 3 by positivity)
        have h4 : 3000000 * t ^ 3 * (2 * (ρ : ℝ) ^ 2) ≤ 1 / 10000 := by
          nlinarith only [h2, ht1, ht0, htρ2_tiny]
        rw [mul_assoc (3000000 * t ^ 3)]
        exact mul_le_mul_of_nonneg_right (le_trans h3 h4) hsmax_pos.le
      have h4τ : 4 * ((k : ℝ) * ((s_max : ℝ) ^ 2 + 1)) * τ_tail ≤ (1 / 10000 : ℝ) * (s_max : ℝ) := by
        have hk_le : (k : ℝ) * ((s_max : ℝ) ^ 2 + 1) ≤ (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) := by
          have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast (show 1 ≤ s_max by omega)
          exact mul_le_mul_of_nonneg_left (by linarith only [pow_le_pow_right₀ hs1 (show 2 ≤ 5 by norm_num)]) hk_pos.le
        have h1 := mul_le_mul_of_nonneg_right hk_le (show 0 ≤ τ_tail by dsimp only [τ_tail]; positivity)
        have hsR : (100000 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs_max_100k
        linarith only [h1, hks5τ, hn90_le, hsR]
      linarith only [hlog_le, h2t, h600, h3M, h4τ]
    have hmul := mul_le_mul_of_nonneg_left hΔ_le (Nat.cast_nonneg k_top)
    linarith only [hmul, hktop_le]
  have hterm_tail :
      2 * 10 ^ 8 * (k : ℝ) * Real.sqrt (s_max : ℝ)
        * ((k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail
          + Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2)
          + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20)))
        ≤ (1 / 32 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hexp1 : Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2) ≤ (n : ℝ) ^ (-(90 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
      have harg : 90 * Real.log (n : ℝ) ≤ (1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2 := by
        dsimp only [δ_glob]
        rcases le_total (1 / (80 * Real.sqrt (12 * (ρ : ℝ)))) ((1 / (1000 * (ρ : ℝ) * (s_max : ℝ))) ^ (1 / 4 : ℝ)) with hle | hle
        · rw [min_eq_left hle]
          have hsq : (1 / (80 * Real.sqrt (12 * (ρ : ℝ)))) ^ 2 = 1 / (76800 * (ρ : ℝ)) := by
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          rw [hsq]
          have hrew : (1 / 800000 : ℝ) * ((s_max : ℝ) / 20) * (1 / (76800 * (ρ : ℝ)))
              = ((s_max : ℝ) / (ρ : ℝ)) / (12288 * (10 : ℝ) ^ 8) := by ring
          rw [hrew, le_div_iff₀ (by positivity)]
          have hsp : (n : ℝ) ^ (11 / 100 : ℝ) = (n : ℝ) ^ (109 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hbig : (90 * 12288 * (10 : ℝ) ^ 8 : ℝ) ≤ (n : ℝ) ^ (109 / 1000 : ℝ) := by
            have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
            have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (109 / 1000 : ℝ) (by norm_num),
              show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
          nlinarith only [hsmax_div_ρ, hsp, hbig, hlog_rpow, hrpow_pos (1 / 1000 : ℝ)]
        · rw [min_eq_right hle]
          have hsq : ((1 / (1000 * (ρ : ℝ) * (s_max : ℝ))) ^ (1 / 4 : ℝ)) ^ 2 = 1 / Real.sqrt (1000 * (ρ : ℝ) * (s_max : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
            have h12 : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
            rw [h12, Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
          rw [hsq]
          have hrew : (1 / 800000 : ℝ) * ((s_max : ℝ) / 20) * (1 / Real.sqrt (1000 * (ρ : ℝ) * (s_max : ℝ)))
              = Real.sqrt ((s_max : ℝ) / (ρ : ℝ)) / (16 * (10 : ℝ) ^ 6 * Real.sqrt 1000) := by
            have h1 : Real.sqrt (1000 * (ρ : ℝ) * (s_max : ℝ)) = Real.sqrt 1000 * (Real.sqrt (ρ : ℝ) * Real.sqrt (s_max : ℝ)) := by
              rw [mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul hρ_pos.le]
            have h2 : Real.sqrt ((s_max : ℝ) / (ρ : ℝ)) = Real.sqrt (s_max : ℝ) / Real.sqrt (ρ : ℝ) :=
              Real.sqrt_div hsmax_pos.le (ρ : ℝ)
            have h3 : (s_max : ℝ) = Real.sqrt (s_max : ℝ) * Real.sqrt (s_max : ℝ) := (Real.mul_self_sqrt hsmax_pos.le).symm
            rw [h1, h2]
            field_simp [(Real.sqrt_pos.mpr hρ_pos).ne', (Real.sqrt_pos.mpr hsmax_pos).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1000)).ne']
            linarith only [h3, show (s_max : ℝ) = Real.sqrt (s_max : ℝ) ^ 2 by rw [Real.sq_sqrt hsmax_pos.le]]
          rw [hrew, le_div_iff₀ (by positivity)]
          have hsr_ge : (n : ℝ) ^ (11 / 200 : ℝ) ≤ Real.sqrt ((s_max : ℝ) / (ρ : ℝ)) := by
            rw [Real.le_sqrt (by positivity) (by positivity)]
            have h2 : ((n : ℝ) ^ (11 / 200 : ℝ)) ^ 2 = (n : ℝ) ^ (11 / 100 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            rw [h2]; exact hsmax_div_ρ
          have hsr1000 : Real.sqrt 1000 ≤ 32 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have hsp : (n : ℝ) ^ (11 / 200 : ℝ) = (n : ℝ) ^ (54 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hbig : (90 * 16 * (10 : ℝ) ^ 6 * 32 : ℝ) ≤ (n : ℝ) ^ (54 / 1000 : ℝ) := by
            have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
            have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (54 / 1000 : ℝ) (by norm_num),
              show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
          have hmul := mul_le_mul_of_nonneg_left hsr1000 (show 0 ≤ 90 * Real.log (n : ℝ) * (16 * (10 : ℝ) ^ 6) by positivity)
          nlinarith only [hmul, hsr_ge, hsp, hbig, hlog_rpow, hrpow_pos (1 / 1000 : ℝ)]
      linarith only [harg]
    have hexp2 : Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20)) ≤ (n : ℝ) ^ (-(90 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
      have harg : 90 * Real.log (n : ℝ) ≤ (1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20) := by
        have hrew : (1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20)
            = ((s_max : ℝ) / (ρ : ℝ)) / (8 * (10 : ℝ) ^ 11) := by ring
        rw [hrew, le_div_iff₀ (by positivity)]
        have hsp : (n : ℝ) ^ (11 / 100 : ℝ) = (n : ℝ) ^ (109 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hbig : (90 * 8 * (10 : ℝ) ^ 11 : ℝ) ≤ (n : ℝ) ^ (109 / 1000 : ℝ) := by
          have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
          have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (109 / 1000 : ℝ) (by norm_num),
            show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
        nlinarith only [hsmax_div_ρ, hsp, hbig, hlog_rpow, hrpow_pos (1 / 1000 : ℝ)]
      linarith only [harg]
    have hksr : (k : ℝ) * Real.sqrt (s_max : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
      have hk_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have hsr_n : Real.sqrt (s_max : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_left hn_pos.le]; nlinarith only [hsmax_le_n, hn_ge1]
      have h1 := mul_le_mul hk_n hsr_n (Real.sqrt_nonneg _) hn_pos.le
      rw [Real.rpow_two]; linarith only [h1]
    have h1 := mul_le_mul (show 2 * 10 ^ 8 * (k : ℝ) * Real.sqrt (s_max : ℝ) ≤ 2 * 10 ^ 8 * (n : ℝ) ^ (2 : ℝ) by linarith only [hksr])
      (show (k : ℝ) * ((s_max : ℝ) ^ 5 + 1) * τ_tail + Real.exp (-(1 / 800000) * ((s_max : ℝ) / 20) * δ_glob ^ 2)
          + Real.exp (-(1 / (4 * (10 ^ 10 : ℝ) * (ρ : ℝ))) * ((s_max : ℝ) / 20)) ≤ 6 * (n : ℝ) ^ (-(90 : ℝ)) by linarith only [hks5τ, hexp1, hexp2])
      (by positivity) (by positivity)
    have hsp : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(90 : ℝ)) = (n : ℝ) ^ (-(88 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h88 : (n : ℝ) ^ (-(88 : ℝ)) ≤ (1 / (10 : ℝ) ^ 18) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hsp2 : (n : ℝ) ^ (-(88 : ℝ)) = (n : ℝ) ^ (-(1759 / 20 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(1759 / 20 : ℝ)) ≤ 1 / (10 : ℝ) ^ 18 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
        have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (1759 / 20 : ℝ) (by norm_num),
          show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
      nlinarith only [hsp2, hinv, hrpow_pos (-(1 / 20 : ℝ))]
    linarith only [h1, hsp, h88, hrpow_pos (-(1 / 20 : ℝ)),
      show 2 * 10 ^ 8 * (n : ℝ) ^ (2 : ℝ) * (6 * (n : ℝ) ^ (-(90 : ℝ))) = 12 * 10 ^ 8 * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(90 : ℝ))) by ring]
  have hterm_610k : 610000 * t ^ 2 * (s_max : ℝ) * (ρ : ℝ) ≤ (1 / 32 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hrew : 610000 * t ^ 2 * (s_max : ℝ) * (ρ : ℝ) = 610000 * (t * (s_max : ℝ)) * (t * (ρ : ℝ)) := by ring
    rw [hrew]
    have h1 := mul_le_mul (show 610000 * (t * (s_max : ℝ)) ≤ 610000 * 7 * Real.log (n : ℝ) by linarith only [htsmax_hi])
      htρ_le (by positivity) (by positivity)
    have hprod : Real.log (n : ℝ) * (n : ℝ) ^ (-(13 / 200 : ℝ)) ≤ (1 / (10 : ℝ) ^ 18) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_right hlog_rpow (hrpow_pos (-(13 / 200 : ℝ))).le
      have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(13 / 200 : ℝ)) = (n : ℝ) ^ (-(14 / 1000 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(14 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 18 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h3 : ((10 : ℝ) ^ 6) ^ 3 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hn001 3
        have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith only [h3, hrw, hrpow_mono (3 / 1000 : ℝ) (14 / 1000 : ℝ) (by norm_num),
          show ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 by norm_num]
      rw [hsp] at ha; nlinarith only [ha, hinv, hrpow_pos (-(1 / 20 : ℝ))]
    linarith only [h1, hprod, hrpow_pos (-(1 / 20 : ℝ)),
      show 610000 * 7 * Real.log (n : ℝ) * (650 * (n : ℝ) ^ (-(13 / 200 : ℝ)))
          = 610000 * 7 * 650 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(13 / 200 : ℝ))) by ring]
  linarith only [hterm_bracket, hterm_ktop, hterm_610k, ht_sr_s, ht_sr_sρ, htρ_le, hterm_tail, hdecay_13, hrpow_pos (-(1 / 20 : ℝ))]

set_option maxHeartbeats 800000 in
/-- **Extended Generic Single-Scale Engine 1 Region-I Bound (`≤ 1 + 1 / log n`):**
Applies `extended_engine1_dp_single` + `hypergeom_poisson_mgf_cancellation_sharp` to ANY
profile-invariant subset `A ⊆ tameColorings n k t_cap L2_cap` on the extended `k`-window! -/
theorem extended_generic_engine1_regionI_single {n M k : ℕ} {t_cap L2_cap c_val : ℝ}
    (A : Finset (Fin n → Fin k))
    (hA_sub : A ⊆ tameColorings n k t_cap L2_cap)
    (hprof_inv : ∀ σ τ : Fin n → Fin k,
      (∀ c : Fin k, (colorClassFinset σ c).card = (colorClassFinset τ c).card) → (σ ∈ A ↔ τ ∈ A))
    (hEpos : 0 < gnmExp n M (fun G => (coloringSubsetCount A G : ℝ)))
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_le : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hc1 : 1 ≤ c_val) (hc_hi : c_val ≤ Real.log (n : ℝ) / 1000)
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)))
    (hqs_lo : (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val ≤ (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (hqs_hi : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) + 1 / 100)
    (htcap_nn : 0 ≤ t_cap) (htcap_ge1 : 1 ≤ t_cap)
    (htcap_sq : t_cap ^ 2 ≤ 3 * Real.log (n : ℝ) * ((n : ℝ) / (k : ℝ)))
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / (10 * Real.log (n : ℝ))) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let ρ_D : ℕ := extendedCutoff n (Nat.floor (s + t_cap)) c_val
    gnmSecondMomentRegion (n := n) (m := M) A (isRegionI ρ_D) ≤ 1 + 1 / Real.log (n : ℝ) := by
  intro s ρ_D
  set N : ℕ := n.choose 2
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s_max : ℕ := Nat.floor (s + t_cap)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_le, hlogn]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hn14_sm : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
  have hpM_sm : p_M ≤ 1 / 50000 := by linarith only [hpM_hi, hn14_sm]
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have ht_s10 : t_cap ≤ (1 / 10 : ℝ) * s := by
    have h1' := (le_div_iff₀ (show 0 < 10 * Real.log (n : ℝ) by positivity)).mp htcap_s
    nlinarith only [h1', hlogn, htcap_nn]
  have hsmax_lo : s ≤ (s_max : ℝ) := by
    have h1 : s + t_cap - 1 ≤ (s_max : ℝ) := by linarith only [Nat.lt_floor_add_one (s + t_cap)]
    linarith only [h1, htcap_ge1]
  have hsmax_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * s :=
    le_trans (Nat.floor_le (by positivity)) (by linarith only [ht_s10])
  have hsmax_pos : (0 : ℝ) < (s_max : ℝ) := lt_of_lt_of_le hs_pos hsmax_lo
  have hsmax_le_n23 : (s_max : ℝ) ≤ 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
    have h1 : s ≤ 3 * Real.log (n : ℝ) / q_M :=
      (le_div_iff₀ hqM_pos).mpr (by linarith only [hqs_hi, hlogk_le, hlogn])
    have h2 : 3 * Real.log (n : ℝ) / q_M ≤ 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (le_trans hpM_lo hqM_ge_p)
    have h3 : 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2)
        = 6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      field_simp [hlogn_pos.ne', (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).ne']; ring
    have hpos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by positivity
    linarith only [hsmax_hi, h1, h2, h3, hpos,
      show 6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 6 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring,
      show 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 10 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring]
  have hF_le : ∀ ρ₀ : Fin n → Fin k, (∀ c, (colorClassFinset ρ₀ c).card ≤ s_max) →
      ((monoEdges ρ₀).card : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := fun ρ₀ hρ₀ => by
    rw [card_monoEdges ρ₀]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc : ((colorClassFinset ρ₀ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ₀ c
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ₀ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ₀
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
  have hsmax_n32_g : (s_max : ℝ) ≤ (n : ℝ) / 32 := by
    have hdiv : (s_max : ℝ) / (n : ℝ) ≤ 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have hsp : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [show 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) * (n : ℝ)
          = 10 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)) / Real.log (n : ℝ) by ring, hsp]
      exact hsmax_le_n23
    have hn13 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h2 := pow_le_pow_left₀ (by positivity) hn001 2
      have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 1 / 3 by norm_num),
        show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
    have h10 : 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) ≤ 10 * (1 / (10 : ℝ) ^ 12) / 1 :=
      div_le_div₀ (by positivity) (by linarith only [hn13]) zero_lt_one (by linarith only [hlogn])
    have h1 : (s_max : ℝ) / (n : ℝ) ≤ 1 / 32 := by linarith only [hdiv, h10]
    exact (div_le_iff₀ hn_pos).mp h1 |> fun h => by linarith only [h]
  have hF_N16_all : ∀ ρ₀ ∈ A, ((monoEdges ρ₀).card : ℝ) ≤ (N : ℝ) / 16 := fun ρ₀ hρ₀A => by
    have hρ₀ := hA_sub hρ₀A
    have hhi : ∀ c : Fin k, (colorClassFinset ρ₀ c).card ≤ s_max := fun c =>
      Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp hρ₀).2.1 c)).2])
    nlinarith only [hF_le ρ₀ hhi, hsmax_n32_g, hN_ge, hn_pos]
  have hM_N16_g : (M : ℝ) ≤ (N : ℝ) / 16 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  refine gnm_secondMomentRegion_le_of_profile_avg A (isRegionI ρ_D) hM_lt.le hprof_inv
    (fun σ hσA τ hτA => by
      exact_mod_cast (show (((monoEdges σ).card + (monoEdges τ).card : ℕ) : ℝ) ≤ (N : ℝ) by
        push_cast; linarith only [hF_N16_all σ hσA, hF_N16_all τ hτA, hN_pos]))
    (fun σ hσA => by
      have hle : M + (monoEdges σ).card ≤ N := by
        exact_mod_cast (show ((M + (monoEdges σ).card : ℕ) : ℝ) ≤ (N : ℝ) by
          push_cast; linarith only [hM_N16_g, hF_N16_all σ hσA, hN_pos])
      omega)
    hEpos fun σ hσA τ₀ hτ₀A => ?_
  have hσ := hA_sub hσA
  have hτ₀ := hA_sub hτ₀A
  have hσ_hi : ∀ c : Fin k, (colorClassFinset σ c).card ≤ s_max := fun c =>
    Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 c)).2])
  have hτ_hi : ∀ c : Fin k, (colorClassFinset τ₀ c).card ≤ s_max := fun c =>
    Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp hτ₀).2.1 c)).2])
  set b : Fin k → ℕ := fun c => (colorClassFinset τ₀ c).card
  set F₁ : ℕ := (monoEdges σ).card
  set F₂ : ℕ := (monoEdges τ₀).card
  have hF1_le : (F₁ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_le σ hσ_hi
  have hF2_le : (F₂ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_le τ₀ hτ_hi
  have hsmax_n32 : (s_max : ℝ) ≤ (n : ℝ) / 32 := by
    have h1 : (s_max : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      have h10 : 10 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn]
      nlinarith only [hsmax_le_n23, h10, Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ),
        show 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = (10 / Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) by ring]
    have hsp : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have h32 : (32 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    nlinarith only [h1, hsp, h32, Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)]
  have hF1_N16 : (F₁ : ℝ) ≤ (N : ℝ) / 16 := by nlinarith only [hF1_le, hsmax_n32, hN_ge, hn_pos]
  have hF2_N16 : (F₂ : ℝ) ≤ (N : ℝ) / 16 := by nlinarith only [hF2_le, hsmax_n32, hN_ge, hn_pos]
  have hM_N16 : (M : ℝ) ≤ (N : ℝ) / 16 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hF4_N : 4 * (F₁ + F₂) ≤ N := by
    exact_mod_cast (show (4 * ((F₁ : ℝ) + (F₂ : ℝ))) ≤ (N : ℝ) by linarith only [hF1_N16, hF2_N16, hN_pos])
  have hM2_N : 2 * M ≤ N := by
    exact_mod_cast (show (2 * (M : ℝ)) ≤ (N : ℝ) by linarith only [hM_N16, hN_pos])
  set M0 : ℕ := N - F₁ - F₂ + 1
  set θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ))
  have hτ₀_mem : τ₀ ∈ mapsWithProfile (n := n) b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  dsimp only
  rw [avg_mapsWithProfile_eq_avg_perm b τ₀ hτ₀_mem]
  have hperm_le :
      (∑ π : Equiv.Perm (Fin n),
          if isRegionI ρ_D σ (τ₀ ∘ π) then
            gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G (τ₀ ∘ π))
              / (gnmProb n M (fun G => isProperMap G σ) * gnmProb n M (fun G => isProperMap G (τ₀ ∘ π)))
          else 0) / (n.factorial : ℝ)
        ≤ hypergeomOverlapRatio N M F₁ F₂ 0
          * ((∑ π : Equiv.Perm (Fin n),
              if isRegionI ρ_D σ (τ₀ ∘ π) then Real.exp (θ * (overlapBadEdges σ (τ₀ ∘ π) : ℝ)) else 0) / (n.factorial : ℝ)) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => ?_) (Nat.cast_nonneg _)
    split_ifs with hreg
    · have hFτ_eq : (monoEdges (τ₀ ∘ π)).card = F₂ := by
        dsimp only [F₂]; rw [card_monoEdges, card_monoEdges]
        refine Finset.sum_congr rfl fun j _ => congrArg (fun x : ℕ => x.choose 2) ?_
        refine Finset.card_bij (fun v _ => π v) ?_ (fun _ _ _ _ h => π.injective h) ?_
        · intro v hv; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hv ⊢; exact hv
        · intro w hw; refine ⟨π.symm w, ?_, π.apply_symm_apply w⟩
          simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hw ⊢; simpa using hw
      have htan := gnm_pair_ratio_le_tangent_envelope (n := n) (m := M) σ (τ₀ ∘ π)
        (by rw [hFτ_eq]; omega) (by rw [hFτ_eq]; omega) 0
      dsimp only at htan; rw [hFτ_eq] at htan
      dsimp only [N, F₁, M0, θ]
      simpa only [Nat.add_zero, Nat.sub_zero, Nat.cast_zero, sub_zero, mul_comm _ (Real.log _)] using htan
    · rw [mul_zero]
  have hM0_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ (M0 : ℝ) := by
    have hR : 3 * (N : ℝ) ≤ 4 * (M0 : ℝ) := by exact_mod_cast (show 3 * N ≤ 4 * M0 by dsimp only [M0]; omega)
    linarith only [hR]
  have hM0_le : (M0 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show M0 ≤ N + 1 by dsimp only [M0]; omega)
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by linarith only [hM0_ge, hN_pos]
  have hM0m_pos : (0 : ℝ) < ((M0 - M : ℕ) : ℝ) := by exact_mod_cast (show 0 < M0 - M by dsimp only [M0]; omega)
  have hθ_eq : θ = -Real.log (1 - (M : ℝ) / (M0 : ℝ)) := by
    dsimp only [θ]
    have hrew : 1 - (M : ℝ) / (M0 : ℝ) = ((M0 - M : ℕ) : ℝ) / (M0 : ℝ) := by
      rw [Nat.cast_sub (by dsimp only [M0]; omega)]; field_simp [hM0_pos.ne']
    rw [hrew, Real.log_div hM0m_pos.ne' hM0_pos.ne', Real.log_div hM0_pos.ne' hM0m_pos.ne']; ring
  have hMM0_le : (M : ℝ) / (M0 : ℝ) ≤ (4 / 3 : ℝ) * p_M := by
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (3 / 4 : ℝ) * (N : ℝ)) hM0_ge
    linarith only [h1, show (M : ℝ) / ((3 / 4 : ℝ) * (N : ℝ)) = (4 / 3 : ℝ) * p_M by dsimp only [p_M]; ring]
  have hMM0_ge : (1 / 2 : ℝ) * p_M ≤ (M : ℝ) / (M0 : ℝ) := by
    have h1n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) hM0_pos (show (M0 : ℝ) ≤ 2 * (N : ℝ) by linarith only [hM0_le, hN_ge, h1n2])
    linarith only [h1, show (M : ℝ) / (2 * (N : ℝ)) = (1 / 2 : ℝ) * p_M by dsimp only [p_M]; ring]
  have hθ_lo : (1 / 2 : ℝ) * p_M ≤ θ := by
    rw [hθ_eq]; linarith only [log_one_sub_le (show (M : ℝ) / (M0 : ℝ) < 1 by linarith only [hMM0_le, hpM_sm]), hMM0_ge]
  have hθ_hi : θ ≤ 2 * p_M := by
    rw [hθ_eq]
    have hMM0_nn : 0 ≤ (M : ℝ) / (M0 : ℝ) := by positivity
    have h1 := le_log_one_sub_quad hMM0_nn (by linarith only [hMM0_le, hpM_sm])
    nlinarith only [h1, hMM0_le, hMM0_nn, hpM_sm, hpM_pos]
  have hdef_0 : ∑ i : Fin k, max (0 : ℝ) ((s_max : ℝ) - 2 * t_cap - ((colorClassFinset σ i).card : ℝ)) ≤ ((n - n : ℕ) : ℝ) := by
    rw [Nat.sub_self, Nat.cast_zero]
    refine le_of_eq (Finset.sum_eq_zero fun i _ => max_eq_left ?_)
    have h1 : (s_max : ℝ) ≤ s + t_cap := Nat.floor_le (by positivity)
    have h2 : s - t_cap ≤ ((colorClassFinset σ i).card : ℝ) := by linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 i)).1]
    linarith only [h1, h2]
  have hktop_0 : (((Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ i).card < s_max)).card : ℝ)
      * ((s_max : ℝ) / 2) ≤ ((n - n : ℕ) : ℝ) := by
    have hempty : (Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ i).card < s_max) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _
      have h1 : (9 / 10 : ℝ) * s ≤ ((colorClassFinset σ i).card : ℝ) := by
        linarith only [(abs_le.mp ((Finset.mem_filter.mp hσ).2.1 i)).1, ht_s10]
      have hnat : s_max ≤ 4 * (colorClassFinset σ i).card := by
        exact_mod_cast (show (s_max : ℝ) ≤ 4 * ((colorClassFinset σ i).card : ℝ) by linarith only [h1, hsmax_hi, hs_pos])
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul, Nat.sub_self, Nat.cast_zero]
  have hdp := extended_engine1_dp_single (n := n) (n' := n) (k := k) (s_max := s_max)
    (t := θ) (t_cap := t_cap) (c_val := c_val)
    hn (Nat.div_le_self n 2) le_rfl hk94 hkn hlogn hn001 hlog2_le hc1 hc_hi hk_lo hk_hi
    (by linarith only [hθ_lo, hpM_lo])
    (by linarith only [hθ_hi, hpM_hi, Real.rpow_pos_of_pos hn_pos (-(14 / 100 : ℝ))])
    (by
      have hq_101 : q_M ≤ (101 / 100 : ℝ) * p_M := by
        dsimp only [q_M]; have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm]); nlinarith only [h1, hpM_pos, hpM_sm]
      have h1 : (49 / 100 : ℝ) * q_M ≤ θ := by nlinarith only [hθ_lo, hq_101, hpM_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
      have hc_pos : 0 < c_val := by linarith only [hc1]
      have hpos_div : 0 ≤ Real.log (n : ℝ) / c_val := div_nonneg hlogn_pos.le hc_pos.le
      nlinarith only [h2, hqs_lo, hpos_div,
        show (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val = (55 / 100 : ℝ) * (Real.log (n : ℝ) / c_val) by ring,
        show (1 / 4 : ℝ) * Real.log (n : ℝ) / c_val = (1 / 4 : ℝ) * (Real.log (n : ℝ) / c_val) by ring])
    (by
      have h1 := mul_le_mul_of_nonneg_right (le_trans hθ_hi (show 2 * p_M ≤ 2 * q_M by linarith only [hqM_ge_p])) hs_pos.le
      linarith only [h1, hqs_hi, hlogk_le, hlogn])
    hsmax_lo hsmax_hi htcap_nn htcap_sq σ τ₀ hσ_hi hτ_hi hdef_0 hktop_0
  dsimp only at hdp; rw [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero] at hdp
  have hcancel := hypergeom_poisson_mgf_cancellation_sharp (N := N) (m := M) (F₁ := F₁) (F₂ := F₂) (c₀ := 0)
    (by exact_mod_cast (show 0 < N by exact_mod_cast hN_pos)) hF4_N hM2_N (Nat.zero_le _) (Nat.zero_le _) (by rw [Nat.cast_zero]; positivity)
  dsimp only at hcancel
  have hR_pos : 0 < hypergeomOverlapRatio N M F₁ F₂ 0 := by
    unfold hypergeomOverlapRatio
    have h1 : 0 < ((N - F₁ - F₂ + 0).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : 0 < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h3 : 0 < ((N - F₁).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h4 : 0 < ((N - F₂).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  have hcomb : hypergeomOverlapRatio N M F₁ F₂ 0
      * Real.exp ((Real.exp θ - 1) * ((F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)) + (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)))
      ≤ Real.exp (1 / (2 * Real.log (n : ℝ))) := by
    rw [← Real.exp_log hR_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    set lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)
    have hlam_le : lam ≤ (s_max : ℝ) ^ 2 := by
      dsimp only [lam]; rw [div_le_iff₀ hN_pos]
      have h1 := mul_le_mul hF1_le hF2_le (Nat.cast_nonneg _) (by positivity)
      nlinarith only [h1, hN_ge, sq_nonneg (s_max : ℝ)]
    have hF12_div : ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hF1_le, hF2_le, hN_ge, hsmax_pos, hn_pos]
    have hM_div_Nm : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 2 * p_M := by
      have hNM : (N : ℝ) / 2 ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N16, hN_pos]
      have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (N : ℝ) / 2) hNM
      linarith only [h1, show (M : ℝ) / ((N : ℝ) / 2) = 2 * p_M by dsimp only [p_M]; ring]
    have hps_le : p_M * (s_max : ℝ) ≤ 4 * Real.log (n : ℝ) := by
      have h1 := mul_le_mul hqM_ge_p hsmax_hi hsmax_pos.le hqM_pos.le
      linarith only [h1, hqs_hi, hlogk_le, hlogn]
    have herr1 : 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
          * (((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ))
        ≤ 1 / (8 * Real.log (n : ℝ)) := by
      have hsum_div : ((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) + p_M := by
        have : ((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ) = ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) + p_M := by dsimp only [p_M]; ring
        linarith only [this, hF12_div]
      have hpartA : 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ))
          ≤ 1 / (16 * Real.log (n : ℝ)) := by
        have hrew : 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ))
            = 1280 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) ^ 3 / (n : ℝ) ^ 2) := by ring
        rw [hrew]
        have hs3 : (s_max : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 1000 / (Real.log (n : ℝ)) ^ 3 := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hsmax_le_n23 3
          have h2 : (10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) ^ 3 = 1000 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by
            rw [div_pow, mul_pow, show (10 : ℝ) ^ 3 = 1000 by norm_num,
              show ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
          rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
          linarith only [h1, h2, show 1000 / (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ 2 = 1000 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 by ring]
        have hmul := mul_le_mul (show 1280 * (p_M * (s_max : ℝ)) ≤ 5120 * Real.log (n : ℝ) by linarith only [hps_le])
          hs3 (by positivity) (by positivity)
        have hcan : 5120 * Real.log (n : ℝ) * (1000 / (Real.log (n : ℝ)) ^ 3) = 5120000 / (Real.log (n : ℝ)) ^ 2 := by
          field_simp [hlogn_pos.ne']; ring
        have hdiv_le : 5120000 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / (16 * Real.log (n : ℝ)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (by positivity)]; nlinarith only [hlogn]
        linarith only [hmul, hcan, hdiv_le]
      have hpartB : 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * p_M
          ≤ 1 / (16 * Real.log (n : ℝ)) := by
        have hrew : 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * p_M
            = 320 * (p_M * (s_max : ℝ)) ^ 2 * ((s_max : ℝ) / (n : ℝ)) := by ring
        rw [hrew]
        have hps2 : (p_M * (s_max : ℝ)) ^ 2 ≤ 16 * (Real.log (n : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hps_le 2; linarith only [this]
        have hsdiv : (s_max : ℝ) / (n : ℝ) ≤ 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
          rw [div_le_iff₀ hn_pos]
          have hsp : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
          rw [show 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) * (n : ℝ)
              = 10 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)) / Real.log (n : ℝ) by ring, hsp]
          exact hsmax_le_n23
        have hmul := mul_le_mul (show 320 * (p_M * (s_max : ℝ)) ^ 2 ≤ 5120 * (Real.log (n : ℝ)) ^ 2 by linarith only [hps2])
          hsdiv (by positivity) (by positivity)
        have hcan : 5120 * (Real.log (n : ℝ)) ^ 2 * (10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ))
            = 51200 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by field_simp [hlogn_pos.ne']; ring
        have hsmall : 51200 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) ≤ 1 / (16 * Real.log (n : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hl2 := mul_le_mul_of_nonneg_right hlog2_le (Real.rpow_pos_of_pos hn_pos (-(1 / 3 : ℝ))).le
          have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (-(1 / 3 - 1 / 1000 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          have hinv : (n : ℝ) ^ (-(1 / 3 - 1 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
            rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
            refine one_div_le_one_div_of_le (by positivity) ?_
            have h2 := pow_le_pow_left₀ (by positivity) hn001 2
            have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 1 / 3 - 1 / 1000 by norm_num),
              show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
          rw [hsp] at hl2
          linarith only [hl2, hinv,
            show 51200 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) * (16 * Real.log (n : ℝ))
                = 819200 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) by ring]
        linarith only [hmul, hcan, hsmall]
      have hcomb_e1 : 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
            * (((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ))
          ≤ 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ) + p_M) := by
        have h1 := mul_le_mul (show 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) ≤ 80 * p_M by linarith only [hM_div_Nm])
          hlam_le (by dsimp only [lam]; positivity) (by positivity)
        have h2 := mul_le_mul h1 hF12_div (by positivity) (by positivity)
        exact mul_le_mul h2 hsum_div (by positivity) (by positivity)
      linarith only [hcomb_e1, hpartA, hpartB,
        show 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ) + p_M)
            = 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ))
              + 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * p_M by ring,
        show 1 / (16 * Real.log (n : ℝ)) + 1 / (16 * Real.log (n : ℝ)) = 1 / (8 * Real.log (n : ℝ)) by ring]
    have herr2 : 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (((0 : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ))
        ≤ 1 / (8 * Real.log (n : ℝ)) := by
      simp only [Nat.cast_zero, zero_div, zero_add]
      have h1 : 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (1 / (N : ℝ)) ≤ 8 * p_M * (s_max : ℝ) ^ 2 / (N : ℝ) := by
        have ha := mul_le_mul (show 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) ≤ 8 * p_M by linarith only [hM_div_Nm])
          hlam_le (by dsimp only [lam]; positivity) (by positivity)
        have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1 / (N : ℝ) by positivity)
        linarith only [hb, show 8 * p_M * (s_max : ℝ) ^ 2 * (1 / (N : ℝ)) = 8 * p_M * (s_max : ℝ) ^ 2 / (N : ℝ) by ring]
      have h2 : 8 * p_M * (s_max : ℝ) ^ 2 / (N : ℝ) ≤ 1 / (8 * Real.log (n : ℝ)) := by
        rw [div_le_div_iff₀ hN_pos (by positivity)]
        have hs_le : (s_max : ℝ) ≤ (n : ℝ) := by
          have h10 : 10 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn]
          have h23 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
            calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
              _ = (n : ℝ) := Real.rpow_one _
          nlinarith only [hsmax_le_n23, h10, h23, Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ),
            show 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = (10 / Real.log (n : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) by ring]
        have hmul : 64 * (p_M * (s_max : ℝ)) * Real.log (n : ℝ) * (s_max : ℝ) ≤ 256 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) := by
          have ha : 64 * (p_M * (s_max : ℝ)) * Real.log (n : ℝ) ≤ 256 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hps_le, hlogn_pos]
          exact mul_le_mul ha hs_le (Nat.cast_nonneg _) (by positivity)
        have hlog2_n : 256 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / 4 := by
          have hsp : (n : ℝ) = (n : ℝ) ^ (999 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          have h999 : (1024 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) :=
            le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
          nlinarith only [hlog2_le, hsp, h999, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
        have hrew : 8 * p_M * (s_max : ℝ) ^ 2 * (8 * Real.log (n : ℝ)) = 64 * (p_M * (s_max : ℝ)) * Real.log (n : ℝ) * (s_max : ℝ) := by ring
        nlinarith only [hmul, hlog2_n, hN_ge, hrew, hn_pos]
      exact le_trans h1 h2
    have h18_log : (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / (4 * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hlog_rpow (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) by positivity)
      have hsp : (n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(49 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h49 : (n : ℝ) ^ (-(49 / 1000 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
        exact Real.one_le_rpow hn_ge1 (by norm_num)
      linarith only [h1, hsp, h49,
        show (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) * (4 * Real.log (n : ℝ)) = (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) * Real.log (n : ℝ) by ring,
        show (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ)) by ring]
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hcancel
    linarith only [hcancel, herr1, herr2, h18_log,
      show 1 / (8 * Real.log (n : ℝ)) + 1 / (8 * Real.log (n : ℝ)) + 1 / (4 * Real.log (n : ℝ)) = 1 / (2 * Real.log (n : ℝ)) by ring]
  have hexp_log : Real.exp (1 / (2 * Real.log (n : ℝ))) ≤ 1 + 1 / Real.log (n : ℝ) := by
    have hu : 1 / (2 * Real.log (n : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlogn]
    have hq := exp_quad_upper_on_interval (u := 1 / (2 * Real.log (n : ℝ))) (by linarith only [hu])
    have hsq : 2 * (1 / (2 * Real.log (n : ℝ))) ^ 2 ≤ 1 / (2 * Real.log (n : ℝ)) := by
      have h1 : 1 / (2 * Real.log (n : ℝ)) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlogn]
      nlinarith only [h1, div_pos zero_lt_one (show 0 < 2 * Real.log (n : ℝ) by positivity)]
    linarith only [hq, hsq, show 1 / (2 * Real.log (n : ℝ)) + 1 / (2 * Real.log (n : ℝ)) = 1 / Real.log (n : ℝ) by ring]
  exact le_trans hperm_le (le_trans (mul_le_mul_of_nonneg_left hdp hR_pos.le) (le_trans hcomb hexp_log))


end ChiGnpE2E
