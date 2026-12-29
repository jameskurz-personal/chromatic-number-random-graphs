module

public import ChiGnpE2E.V3TwoLayerNorm
import Mathlib.Tactic

/-!
# Theorem 1.7(a) Attainment of Extreme Width Exponents & General Phase-Hitting (`Theorem17aAttainment`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Closes the unformalized clause of Theorem 1.7(a) in Paper 13 v4:
1. For fixed `c > 4` and `p(n) = c / ln n`:
   `n^{1/4 - 1/c - o(1)} ≤ σ_tot ≤ n^{1/2 - 1/c + o(1)}` for all large `n`, and BOTH extreme
   exponents `1/4 - 1/c` and `1/2 - 1/c` are attained along strictly increasing subsequences.
2. For fixed `0 < γ < 1` and `p(n) = (ln n)^{-γ}`:
   `n^{1/4 - o(1)} ≤ σ_tot ≤ n^{1/2 + o(1)}` for all large `n`, and BOTH extreme exponents
   `1/4` and `1/2` are attained along strictly increasing subsequences.

Also exports reusable analytic lemmas:
- `v3_log_sigmaOne_div_L_tendsto` (used in Theorem 1.6(c)),
- `v3_log_sigmaTot_div_L_tendsto`,
- `exists_phase_hitting_subseq` (discrete IVT phase hitting for any slowly decreasing density `p`).
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Elementary helpers -/

lemma tendsto_logL_div_L_atTop : Tendsto (fun n : ℕ => Real.log (v3L n) / v3L n) atTop (𝓝 0) := by
  simpa [Function.comp_def, v3L] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_nat_atTop

lemma v3L_log_le_div100 {x : ℝ} (hx : 10 ^ 4 ≤ x) : Real.log x ≤ x / 100 := by
  have hx0 : 0 < x := by linarith
  have h2 : 0 < x / 1000 := by positivity
  have h3 : Real.log x = Real.log (x / 1000) + Real.log 1000 := by
    rw [← Real.log_mul h2.ne' (by norm_num)]; congr 1; ring
  have h4 : Real.log (x / 1000) ≤ x / 1000 := by linarith [Real.log_le_sub_one_of_pos h2]
  have h5 : Real.log 1000 ≤ 7 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h7]
    calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
      _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
  linarith

lemma log_min_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (min a b) = min (Real.log a) (Real.log b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log ha h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hb h)]

lemma log_max_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (max a b) = max (Real.log a) (Real.log b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hb h)]

lemma min_div_pos {a b c : ℝ} (hc : 0 ≤ c) : min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

lemma max_div_pos {a b c : ℝ} (hc : 0 ≤ c) : max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

lemma exp_nat_mul_log {x : ℝ} (hx : 0 < x) (k : ℕ) : Real.exp ((k : ℝ) * Real.log x) = x ^ k := by
  rw [Real.exp_natCast_mul, Real.exp_log hx]

/-- `log(1 + u) ≥ u / 2` for `0 ≤ u ≤ 1`. -/
lemma log_one_add_ge_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : u / 2 ≤ Real.log (1 + u) := by
  have h1 : 0 < 1 + u := by linarith
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 + u) by positivity)
  rw [one_div, Real.log_inv] at h2
  have h3 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1.ne']; ring
  have h4 : u / 2 ≤ u / (1 + u) := by rw [div_le_div_iff₀ (by norm_num) h1]; nlinarith
  linarith

/-- For all `μ > 0, T > 0`: `(1/4) * min μ (T^2 / μ) ≤ μ * (log(1 + T / μ))^2`. -/
lemma mu_sq_log_one_add_ge_min {μ T : ℝ} (hμ : 0 < μ) (hT : 0 < T) :
    (1 / 4 : ℝ) * min μ (T ^ 2 / μ) ≤ μ * (Real.log (1 + T / μ)) ^ 2 := by
  set u := T / μ
  have hu : 0 < u := div_pos hT hμ
  by_cases h1 : 1 ≤ u
  · have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog : (1 / 2 : ℝ) ≤ Real.log (1 + u) :=
      hlog2.trans (Real.log_le_log (by norm_num) (by linarith))
    have hsq : (1 / 4 : ℝ) ≤ (Real.log (1 + u)) ^ 2 := by nlinarith
    calc (1 / 4 : ℝ) * min μ (T ^ 2 / μ) ≤ (1 / 4 : ℝ) * μ :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ ≤ μ * (Real.log (1 + u)) ^ 2 := by nlinarith
  · push Not at h1
    have hlog : u / 2 ≤ Real.log (1 + u) := log_one_add_ge_half hu.le h1.le
    have hsq : u ^ 2 / 4 ≤ (Real.log (1 + u)) ^ 2 := by nlinarith
    have hmul : (1 / 4 : ℝ) * (T ^ 2 / μ) = μ * (u ^ 2 / 4) := by
      dsimp only [u]; field_simp [hμ.ne']
    calc (1 / 4 : ℝ) * min μ (T ^ 2 / μ) ≤ (1 / 4 : ℝ) * (T ^ 2 / μ) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = μ * (u ^ 2 / 4) := hmul
      _ ≤ μ * (Real.log (1 + u)) ^ 2 := mul_le_mul_of_nonneg_left hsq hμ.le

/-- Upper sandwich: `μ * (log(1 + T / μ))^2 ≤ T^2 / μ` for all `μ > 0, T ≥ 0`. -/
lemma mu_sq_log_one_add_le_sq_div {μ T : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T) :
    μ * (Real.log (1 + T / μ)) ^ 2 ≤ T ^ 2 / μ := by
  have hu : 0 ≤ T / μ := div_nonneg hT hμ.le
  have hlog : Real.log (1 + T / μ) ≤ T / μ := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + T / μ by linarith)]
  have hlog0 : 0 ≤ Real.log (1 + T / μ) := Real.log_nonneg (by linarith)
  have hsq : (Real.log (1 + T / μ)) ^ 2 ≤ (T / μ) ^ 2 := by nlinarith
  calc μ * (Real.log (1 + T / μ)) ^ 2 ≤ μ * (T / μ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hμ.le
    _ = T ^ 2 / μ := by field_simp [hμ.ne']

/-! ### Part 2: Standing analytic hypotheses & exact width exponents -/

/-- Standing analytic hypothesis for `V3TwoLayerNorm` along a filter `l`. -/
def V3NormHyp (p : ℕ → ℝ) (l : Filter ℕ) : Prop :=
  ∀ᶠ n : ℕ in l, 10 ^ 4 ≤ v3L n ∧ 0 < p n ∧ p n ≤ 1 / 2 ∧
    100 * Real.log (v3L n) ≤ v3H (p n) ∧ v3H (p n) ≤ (3 / 2 : ℝ) * v3L n ∧
    100 * (v3L n) ^ 4 ≤ (n : ℝ)

lemma v3_s0_D_pos_of_norm {n : ℕ} {p : ℝ}
    (hL : 10 ^ 4 ≤ v3L n) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hHlo : 100 * Real.log (v3L n) ≤ v3H p) (hHhi : v3H p ≤ (3 / 2 : ℝ) * v3L n) :
    1 ≤ v3H p ∧ 1 ≤ v3S0 n p ∧ 1 ≤ v3D n p ∧ v3S0 n p ≤ (v3L n) ^ 3 ∧ v3D n p ≤ (v3L n) ^ 4 := by
  have hLpos : 0 < v3L n := by linarith
  have hlog1 : 1 ≤ Real.log (v3L n) := by rw [Real.le_log_iff_exp_le hLpos]; linarith [Real.exp_one_lt_d9]
  have hH1 : 1 ≤ v3H p := by linarith
  have hlog_sm : Real.log (v3L n) ≤ v3L n / 100 := v3L_log_le_div100 hL
  have hsb := v3S0_and_v3D_bounds hL hp0 hp1 hHlo (by linarith)
  have hLsub : (9 / 10 : ℝ) * v3L n ≤ v3L n - 3 * Real.log (v3L n) := by linarith
  have hLsub2 : (81 / 100 : ℝ) * (v3L n) ^ 2 ≤ (v3L n - 3 * Real.log (v3L n)) ^ 2 := by nlinarith
  refine ⟨hH1, by nlinarith [hsb.1], by nlinarith [hsb.2.2.2.2.1], ?_, ?_⟩
  · have h1 : 2 * v3H p * v3L n ≤ 3 * (v3L n) ^ 2 := by nlinarith
    have h2 : 3 * (v3L n) ^ 2 ≤ (v3L n) ^ 3 := by nlinarith
    linarith [hsb.2.1]
  · have h1 : 2 * v3H p * (v3L n) ^ 2 ≤ 3 * (v3L n) ^ 3 := by nlinarith
    have hL4 : (v3L n) ^ 4 = v3L n * (v3L n) ^ 3 := by ring
    have h2 : 3 * (v3L n) ^ 3 ≤ (v3L n) ^ 4 := by nlinarith [pow_pos hLpos 3]
    linarith [hsb.2.2.2.2.2]

private lemma v3_logT_and_logD_tendsto {p : ℕ → ℝ} {l : Filter ℕ}
    (hl : l ≤ atTop) (hN : V3NormHyp p l) {h₀ : ℝ}
    (hh : Tendsto (fun n => 2 * v3H (p n) / v3L n) l (𝓝 h₀)) :
    Tendsto (fun n => Real.log (v3TwoLayerT n (p n)) / v3L n) l (𝓝 (1 - h₀)) ∧
    Tendsto (fun n => Real.log (v3D n (p n)) / v3L n) l (𝓝 0) := by
  have hlogL_div_L : Tendsto (fun n => Real.log (v3L n) / v3L n) l (𝓝 0) :=
    tendsto_logL_div_L_atTop.mono_left hl
  constructor
  · have hlo : Tendsto (fun n => 1 - 2 * v3H (p n) / v3L n - 4 * (Real.log (v3L n) / v3L n)) l
        (𝓝 (1 - h₀)) := by simpa using (tendsto_const_nhds.sub hh).sub (hlogL_div_L.const_mul 4)
    have hhi : Tendsto (fun n => 1 - 2 * v3H (p n) / v3L n) l (𝓝 (1 - h₀)) :=
      tendsto_const_nhds.sub hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hN] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩
      have hLpos : 0 < v3L n := by linarith
      have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
      have hn : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
      have hT_eq : Real.log (v3TwoLayerT n (p n))
          = v3L n - 2 * v3H (p n) - Real.log (v3L n) - (3 / 2 : ℝ) * Real.log (v3H (p n)) := by
        unfold v3TwoLayerT
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_mul hLpos.ne' (Real.rpow_pos_of_pos hHpos _).ne',
          Real.log_rpow hHpos]
        dsimp only [v3L]; ring
      have hlogH : Real.log (v3H (p n)) ≤ 2 * Real.log (v3L n) := by
        have h1 : v3H (p n) ≤ v3L n ^ 2 := by nlinarith
        have h2 := Real.log_le_log hHpos h1
        rw [Real.log_pow] at h2; push_cast at h2; exact h2
      rw [hT_eq]
      calc 1 - 2 * v3H (p n) / v3L n - 4 * (Real.log (v3L n) / v3L n)
          = (v3L n - 2 * v3H (p n) - 4 * Real.log (v3L n)) / v3L n := by field_simp [hLpos.ne']
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hLpos.le
    · filter_upwards [hN] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩
      have hLpos : 0 < v3L n := by linarith
      have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
      have hH1 : 1 ≤ v3H (p n) := (v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi).1
      have hn : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
      have hT_eq : Real.log (v3TwoLayerT n (p n))
          = v3L n - 2 * v3H (p n) - Real.log (v3L n) - (3 / 2 : ℝ) * Real.log (v3H (p n)) := by
        unfold v3TwoLayerT
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_mul hLpos.ne' (Real.rpow_pos_of_pos hHpos _).ne',
          Real.log_rpow hHpos]
        dsimp only [v3L]; ring
      have hlogL0 : 0 ≤ Real.log (v3L n) := Real.log_nonneg (by linarith)
      have hlogH0 : 0 ≤ Real.log (v3H (p n)) := Real.log_nonneg hH1
      rw [hT_eq]
      calc (v3L n - 2 * v3H (p n) - Real.log (v3L n) - (3 / 2 : ℝ) * Real.log (v3H (p n))) / v3L n
          ≤ (v3L n - 2 * v3H (p n)) / v3L n := div_le_div_of_nonneg_right (by linarith) hLpos.le
        _ = 1 - 2 * v3H (p n) / v3L n := by field_simp [hLpos.ne']
  · have hhi : Tendsto (fun n => 4 * (Real.log (v3L n) / v3L n)) l (𝓝 0) := by
      simpa using hlogL_div_L.const_mul 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hN] with n ⟨hL, hp0, hp1, hHlo, hHhi, _⟩
      have hLpos : 0 < v3L n := by linarith
      have hD1 := (v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi).2.2.1
      exact div_nonneg (Real.log_nonneg hD1) hLpos.le
    · filter_upwards [hN] with n ⟨hL, hp0, hp1, hHlo, hHhi, _⟩
      have hLpos : 0 < v3L n := by linarith
      have hpos := v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi
      have h1 := Real.log_le_log (by linarith [hpos.2.2.1]) hpos.2.2.2.2
      rw [Real.log_pow] at h1; push_cast at h1
      calc Real.log (v3D n (p n)) / v3L n ≤ 4 * Real.log (v3L n) / v3L n :=
            div_le_div_of_nonneg_right h1 hLpos.le
        _ = 4 * (Real.log (v3L n) / v3L n) := by ring

/-- Under `V3NormHyp`, if `log μ_a / L → x₀` and `2 H / L → h₀`, then
`log σ_n / L → min x₀ (2 - 2 h₀ - x₀) / 2`. -/
theorem v3_log_sigmaOne_div_L_tendsto {p : ℕ → ℝ} {l : Filter ℕ}
    (hl : l ≤ atTop) (hN : V3NormHyp p l) {x₀ h₀ : ℝ}
    (hx : Tendsto (fun n => Real.log (v3Mu n (p n) (v3ACut n (p n))) / v3L n) l (𝓝 x₀))
    (hh : Tendsto (fun n => 2 * v3H (p n) / v3L n) l (𝓝 h₀)) :
    Tendsto (fun n => Real.log (v3Sigma n (p n)) / v3L n) l
      (𝓝 (min x₀ (2 - 2 * h₀ - x₀) / 2)) := by
  have hLtop : Tendsto v3L l atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left hl
  have hlogL_div_L : Tendsto (fun n => Real.log (v3L n) / v3L n) l (𝓝 0) :=
    tendsto_logL_div_L_atTop.mono_left hl
  have hinvL : Tendsto (fun n => 1 / v3L n) l (𝓝 0) := tendsto_const_nhds.div_atTop hLtop
  obtain ⟨hlogT, hlogD⟩ := v3_logT_and_logD_tendsto hl hN hh
  have hlogTa : Tendsto (fun n => Real.log (v3TProxy n (p n) (v3ACut n (p n))) / v3L n) l
      (𝓝 (1 - h₀)) := by
    have hlo : Tendsto (fun n => Real.log (v3TwoLayerT n (p n)) / v3L n - 12 * (1 / v3L n)) l
        (𝓝 (1 - h₀)) := by simpa using hlogT.sub (hinvL.const_mul 12)
    have hhi : Tendsto (fun n => Real.log (v3TwoLayerT n (p n)) / v3L n + 12 * (1 / v3L n)) l
        (𝓝 (1 - h₀)) := by simpa using hlogT.add (hinvL.const_mul 12)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hN] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩
      have hLpos : 0 < v3L n := by linarith
      have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
      have hn : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
      have hTpos : 0 < v3TwoLayerT n (p n) := by unfold v3TwoLayerT; positivity
      have hloc := (v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn).2.2.2.2.1 (v3ACut n (p n)) (by simp)
      have h1 := Real.log_le_log (by positivity) hloc.1
      rw [Real.log_mul (Real.exp_pos _).ne' hTpos.ne', Real.log_exp] at h1
      calc Real.log (v3TwoLayerT n (p n)) / v3L n - 12 * (1 / v3L n)
          = (-12 + Real.log (v3TwoLayerT n (p n))) / v3L n := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h1 hLpos.le
    · filter_upwards [hN] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩
      have hLpos : 0 < v3L n := by linarith
      have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
      have hn : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
      have hTpos : 0 < v3TwoLayerT n (p n) := by unfold v3TwoLayerT; positivity
      have hloc := (v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn).2.2.2.2.1 (v3ACut n (p n)) (by simp)
      have hTapos : 0 < v3TProxy n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) hloc.1
      have h1 := Real.log_le_log hTapos hloc.2
      rw [Real.log_mul (Real.exp_pos _).ne' hTpos.ne', Real.log_exp] at h1
      calc _ ≤ (12 + Real.log (v3TwoLayerT n (p n))) / v3L n := div_le_div_of_nonneg_right h1 hLpos.le
        _ = Real.log (v3TwoLayerT n (p n)) / v3L n + 12 * (1 / v3L n) := by ring
  have h2Ta_mu : Tendsto (fun n => (2 * Real.log (v3TProxy n (p n) (v3ACut n (p n)))
      - Real.log (v3Mu n (p n) (v3ACut n (p n)))) / v3L n) l (𝓝 (2 - 2 * h₀ - x₀)) := by
    have h1 := (hlogTa.const_mul 2).sub hx
    have heq : 2 * (1 - h₀) - x₀ = 2 - 2 * h₀ - x₀ := by ring
    rw [heq] at h1
    exact h1.congr fun n => by ring
  have hmin := hx.min h2Ta_mu
  have hlo : Tendsto (fun n => (min (Real.log (v3Mu n (p n) (v3ACut n (p n))) / v3L n)
      ((2 * Real.log (v3TProxy n (p n) (v3ACut n (p n)))
        - Real.log (v3Mu n (p n) (v3ACut n (p n)))) / v3L n)
      - Real.log 4 * (1 / v3L n)) / 2 - Real.log (v3D n (p n)) / v3L n) l
      (𝓝 (min x₀ (2 - 2 * h₀ - x₀) / 2)) := by
    simpa using ((hmin.sub (hinvL.const_mul (Real.log 4))).div_const 2).sub hlogD
  have hhi : Tendsto (fun n => (min (Real.log (v3Mu n (p n) (v3ACut n (p n))) / v3L n +
        2 * Real.log (3 * v3L n) / v3L n)
      ((2 * Real.log (v3TProxy n (p n) (v3ACut n (p n)))
        - Real.log (v3Mu n (p n) (v3ACut n (p n)))) / v3L n)) / 2 - Real.log (v3D n (p n)) / v3L n) l
      (𝓝 (min x₀ (2 - 2 * h₀ - x₀) / 2)) := by
    have hlog3L : Tendsto (fun n => 2 * Real.log (3 * v3L n) / v3L n) l (𝓝 0) := by
      have h1 : Tendsto (fun n => 2 * (Real.log 3 * (1 / v3L n) + Real.log (v3L n) / v3L n)) l (𝓝 0) := by
        simpa using ((hinvL.const_mul (Real.log 3)).add hlogL_div_L).const_mul 2
      refine h1.congr' ?_
      filter_upwards [hN] with n ⟨hL, _⟩
      have hLpos : 0 < v3L n := by linarith
      rw [Real.log_mul (by norm_num) hLpos.ne']; ring
    simpa using (((hx.add hlog3L).min h2Ta_mu).div_const 2).sub hlogD
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hN] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩
    have hLpos : 0 < v3L n := by linarith
    have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
    have hn : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
    have hloc := v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn
    have hlogLpos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
    have hμpos : 0 < v3Mu n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) hloc.2.1.1
    have hTpos : 0 < v3TwoLayerT n (p n) := by unfold v3TwoLayerT; positivity
    have hTapos : 0 < v3TProxy n (p n) (v3ACut n (p n)) :=
      lt_of_lt_of_le (by positivity) (hloc.2.2.2.2.1 _ (by simp)).1
    have hDpos : 0 < v3D n (p n) := by linarith [(v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi).2.2.1]
    set μ := v3Mu n (p n) (v3ACut n (p n))
    set Ta := v3TProxy n (p n) (v3ACut n (p n))
    have hlog1p : 0 < Real.log (1 + Ta / μ) := Real.log_pos (by linarith [div_pos hTapos hμpos])
    have hsig : v3Sigma n (p n) = Real.sqrt (μ * (Real.log (1 + Ta / μ)) ^ 2) / v3D n (p n) := by
      unfold v3Sigma v3RhoProxy; rw [Real.sqrt_mul hμpos.le, Real.sqrt_sq hlog1p.le]
    have hlow := mu_sq_log_one_add_ge_min hμpos hTapos
    have hminpos : 0 < min μ (Ta ^ 2 / μ) := lt_min hμpos (by positivity)
    have hlog_low := Real.log_le_log (by positivity) hlow
    rw [Real.log_mul (by norm_num) hminpos.ne', one_div, Real.log_inv,
      log_min_pos hμpos (by positivity), Real.log_div (pow_ne_zero 2 hTapos.ne') hμpos.ne',
      Real.log_pow] at hlog_low
    push_cast at hlog_low
    have hlog_sig : Real.log (v3Sigma n (p n)) / v3L n
        = (Real.log (μ * (Real.log (1 + Ta / μ)) ^ 2) / v3L n) / 2 - Real.log (v3D n (p n)) / v3L n := by
      rw [hsig, Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' hDpos.ne',
        Real.log_sqrt (by positivity)]; ring
    rw [hlog_sig]
    have hstep := div_le_div_of_nonneg_right hlog_low hLpos.le
    rw [add_div, neg_div, min_div_pos hLpos.le] at hstep
    linarith [show Real.log 4 * (1 / v3L n) = Real.log 4 / v3L n by ring]
  · filter_upwards [hN] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩
    have hLpos : 0 < v3L n := by linarith
    have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
    have hn : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
    have hloc := v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn
    have hlogLpos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
    have hμpos : 0 < v3Mu n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) hloc.2.1.1
    have hTpos : 0 < v3TwoLayerT n (p n) := by unfold v3TwoLayerT; positivity
    have hTapos : 0 < v3TProxy n (p n) (v3ACut n (p n)) :=
      lt_of_lt_of_le (by positivity) (hloc.2.2.2.2.1 _ (by simp)).1
    have hDpos : 0 < v3D n (p n) := by linarith [(v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi).2.2.1]
    set μ := v3Mu n (p n) (v3ACut n (p n))
    set Ta := v3TProxy n (p n) (v3ACut n (p n))
    have hlog1p : 0 < Real.log (1 + Ta / μ) := Real.log_pos (by linarith [div_pos hTapos hμpos])
    have hsig : v3Sigma n (p n) = Real.sqrt (μ * (Real.log (1 + Ta / μ)) ^ 2) / v3D n (p n) := by
      unfold v3Sigma v3RhoProxy; rw [Real.sqrt_mul hμpos.le, Real.sqrt_sq hlog1p.le]
    have hlog_sig : Real.log (v3Sigma n (p n)) / v3L n
        = (Real.log (μ * (Real.log (1 + Ta / μ)) ^ 2) / v3L n) / 2 - Real.log (v3D n (p n)) / v3L n := by
      rw [hsig, Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' hDpos.ne',
        Real.log_sqrt (by positivity)]; ring
    rw [hlog_sig]
    have hTa_ub : Ta ≤ Real.exp 12 * (n : ℝ) := by
      have h1 := (hloc.2.2.2.2.1 (v3ACut n (p n)) (by simp)).2
      have h2 : v3TwoLayerT n (p n) ≤ (n : ℝ) := by
        unfold v3TwoLayerT
        have hH1 : 1 ≤ v3H (p n) := (v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi).1
        have hden : 1 ≤ v3L n * v3H (p n) ^ (3 / 2 : ℝ) := by
          have : 1 ≤ v3H (p n) ^ (3 / 2 : ℝ) := Real.one_le_rpow hH1 (by norm_num)
          nlinarith
        have hexp : Real.exp (-2 * v3H (p n)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        calc (n : ℝ) * Real.exp (-2 * v3H (p n)) / (v3L n * v3H (p n) ^ (3 / 2 : ℝ))
            ≤ (n : ℝ) * 1 / 1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp hn.le) zero_lt_one hden
          _ = (n : ℝ) := by ring
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    have h1p_ub : 1 + Ta / μ ≤ Real.exp (3 * v3L n) := by
      have hTa_div : Ta / μ ≤ Real.exp 12 * (n : ℝ) * Real.log (v3L n) := by
        rw [div_le_iff₀ hμpos]
        calc Ta ≤ Real.exp 12 * (n : ℝ) := hTa_ub
          _ = Real.exp 12 * (n : ℝ) * Real.log (v3L n) * (1 / Real.log (v3L n)) := by field_simp [hlogLpos.ne']
          _ ≤ Real.exp 12 * (n : ℝ) * Real.log (v3L n) * μ := mul_le_mul_of_nonneg_left hloc.2.1.1 (by positivity)
      have hlogL_le_n : Real.log (v3L n) ≤ (n : ℝ) := by
        have h1 : Real.log (v3L n) ≤ v3L n := by linarith [Real.log_le_sub_one_of_pos hLpos]
        have h2 : v3L n ≤ (v3L n) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        linarith
      have h3 : 1 + Ta / μ ≤ Real.exp 12 * (n : ℝ) ^ 2 + 1 := by
        nlinarith [Real.exp_pos 12, hTa_div, hlogL_le_n]
      have hsq : (n : ℝ) ^ 2 = Real.exp (2 * v3L n) := by
        rw [show (n : ℝ) = Real.exp (v3L n) from (Real.exp_log hn).symm, ← Real.exp_natCast_mul]; push_cast; ring_nf
      have h4 : Real.exp 12 * (n : ℝ) ^ 2 + 1 ≤ 2 * Real.exp (12 + 2 * v3L n) := by
        rw [hsq, ← Real.exp_add]; linarith [Real.one_le_exp (show (0 : ℝ) ≤ 12 + 2 * v3L n by linarith)]
      have h5 : 2 * Real.exp (12 + 2 * v3L n) ≤ Real.exp (3 * v3L n) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc 2 * Real.exp (12 + 2 * v3L n) ≤ Real.exp 1 * Real.exp (12 + 2 * v3L n) :=
              mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
          _ = Real.exp (13 + 2 * v3L n) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (3 * v3L n) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hlog1p_le : Real.log (1 + Ta / μ) ≤ 3 * v3L n := by
      have := Real.log_le_log (by positivity) h1p_ub; rwa [Real.log_exp] at this
    have hub1 : Real.log (μ * (Real.log (1 + Ta / μ)) ^ 2) / v3L n
        ≤ Real.log μ / v3L n + 2 * Real.log (3 * v3L n) / v3L n := by
      have hle : μ * (Real.log (1 + Ta / μ)) ^ 2 ≤ μ * (3 * v3L n) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog1p.le hlog1p_le 2) hμpos.le
      have hlog := Real.log_le_log (by positivity) hle
      have hmul_r : Real.log (μ * (3 * v3L n) ^ 2) = Real.log μ + 2 * Real.log (3 * v3L n) := by
        rw [Real.log_mul hμpos.ne' (by positivity), Real.log_pow]; push_cast; rfl
      rw [hmul_r] at hlog
      calc Real.log (μ * (Real.log (1 + Ta / μ)) ^ 2) / v3L n
          ≤ (Real.log μ + 2 * Real.log (3 * v3L n)) / v3L n := div_le_div_of_nonneg_right hlog hLpos.le
        _ = _ := add_div _ _ _
    have hub2 : Real.log (μ * (Real.log (1 + Ta / μ)) ^ 2) / v3L n
        ≤ (2 * Real.log Ta - Real.log μ) / v3L n := by
      have hle := mu_sq_log_one_add_le_sq_div hμpos hTapos.le
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_div (pow_ne_zero 2 hTapos.ne') hμpos.ne', Real.log_pow] at hlog
      push_cast at hlog
      exact div_le_div_of_nonneg_right hlog hLpos.le
    have hmin_ub : Real.log (μ * (Real.log (1 + Ta / μ)) ^ 2) / v3L n
        ≤ min (Real.log μ / v3L n + 2 * Real.log (3 * v3L n) / v3L n)
            ((2 * Real.log Ta - Real.log μ) / v3L n) := le_min hub1 hub2
    linarith

/-- Under `V3NormHyp`, if `log μ_a / L → x₀` and `2 H / L → h₀`, then
`log σ_tot / L → max (min x₀ (2 - 2 h₀ - x₀)) (1 - 2 h₀ - x₀) / 2`. -/
theorem v3_log_sigmaTot_div_L_tendsto {p : ℕ → ℝ} {l : Filter ℕ}
    (hl : l ≤ atTop) (hN : V3NormHyp p l) {x₀ h₀ : ℝ}
    (hx : Tendsto (fun n => Real.log (v3Mu n (p n) (v3ACut n (p n))) / v3L n) l (𝓝 x₀))
    (hh : Tendsto (fun n => 2 * v3H (p n) / v3L n) l (𝓝 h₀)) :
    Tendsto (fun n => Real.log (v3TwoLayerSigma n (p n)) / v3L n) l
      (𝓝 (max (min x₀ (2 - 2 * h₀ - x₀)) (1 - 2 * h₀ - x₀) / 2)) := by
  have hLtop : Tendsto v3L l atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left hl
  have hlogL_div_L : Tendsto (fun n => Real.log (v3L n) / v3L n) l (𝓝 0) :=
    tendsto_logL_div_L_atTop.mono_left hl
  have hinvL : Tendsto (fun n => 1 / v3L n) l (𝓝 0) := tendsto_const_nhds.div_atTop hLtop
  have hsig1 := v3_log_sigmaOne_div_L_tendsto hl hN hx hh
  obtain ⟨hlogT, hlogD⟩ := v3_logT_and_logD_tendsto hl hN hh
  let termA : ℕ → ℝ := fun n =>
    v3Mu n (p n) (v3ACut n (p n)) *
      (Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)))) ^ 2
  let termB : ℕ → ℝ := fun n =>
    v3Mu n (p n) (v3ACut n (p n) - 1) *
      (Real.log (1 + v3TProxy n (p n) (v3ACut n (p n) - 1) / v3Mu n (p n) (v3ACut n (p n) - 1))) ^ 2
  have hlogA : Tendsto (fun n => Real.log (termA n) / v3L n) l (𝓝 (min x₀ (2 - 2 * h₀ - x₀))) := by
    have h1 := (hsig1.add hlogD).const_mul 2
    have hlim : 2 * (min x₀ (2 - 2 * h₀ - x₀) / 2 + 0) = min x₀ (2 - 2 * h₀ - x₀) := by ring
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards [hN] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩
    have hLpos : 0 < v3L n := by linarith
    have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
    have hn : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
    have hloc := v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn
    have hlogLpos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
    have hμpos : 0 < v3Mu n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) hloc.2.1.1
    have hTpos : 0 < v3TwoLayerT n (p n) := by unfold v3TwoLayerT; positivity
    have hTapos : 0 < v3TProxy n (p n) (v3ACut n (p n)) :=
      lt_of_lt_of_le (by positivity) (hloc.2.2.2.2.1 _ (by simp)).1
    have hDpos : 0 < v3D n (p n) := by linarith [(v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi).2.2.1]
    have hlog1p : 0 < Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n))) :=
      Real.log_pos (by linarith [div_pos hTapos hμpos])
    have hsig : v3Sigma n (p n) = Real.sqrt (termA n) / v3D n (p n) := by
      unfold v3Sigma v3RhoProxy; dsimp only [termA]; rw [Real.sqrt_mul hμpos.le, Real.sqrt_sq hlog1p.le]
    rw [hsig, Real.log_div (Real.sqrt_pos.mpr (by dsimp only [termA]; positivity)).ne' hDpos.ne',
      Real.log_sqrt (by dsimp only [termA]; positivity)]
    field_simp [hLpos.ne']; ring
  have hlogB : Tendsto (fun n => Real.log (termB n) / v3L n) l (𝓝 (1 - 2 * h₀ - x₀)) := by
    have hlo : Tendsto (fun n => 2 * (Real.log (v3TwoLayerT n (p n)) / v3L n)
        - Real.log (v3Mu n (p n) (v3ACut n (p n))) / v3L n - 1
        - (24 + Real.log 80) * (1 / v3L n)) l (𝓝 (1 - 2 * h₀ - x₀)) := by
      have h1 := (((hlogT.const_mul 2).sub hx).sub (tendsto_const_nhds (x := (1 : ℝ)))).sub
        (hinvL.const_mul (24 + Real.log 80))
      have heq : 2 * (1 - h₀) - x₀ - 1 - (24 + Real.log 80) * 0 = 1 - 2 * h₀ - x₀ := by ring
      rwa [heq] at h1
    have hhi : Tendsto (fun n => 2 * (Real.log (v3TwoLayerT n (p n)) / v3L n)
        - Real.log (v3Mu n (p n) (v3ACut n (p n))) / v3L n - 1
        + (24 + Real.log 2) * (1 / v3L n) + 3 * (Real.log (v3L n) / v3L n)) l (𝓝 (1 - 2 * h₀ - x₀)) := by
      have h1 := ((((hlogT.const_mul 2).sub hx).sub (tendsto_const_nhds (x := (1 : ℝ)))).add
        (hinvL.const_mul (24 + Real.log 2))).add (hlogL_div_L.const_mul 3)
      have heq : 2 * (1 - h₀) - x₀ - 1 + (24 + Real.log 2) * 0 + 3 * 0 = 1 - 2 * h₀ - x₀ := by ring
      rwa [heq] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hN] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩
      have hLpos : 0 < v3L n := by linarith
      have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
      have hn : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
      have hloc := v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn
      have hpos := v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi
      have hlogLpos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
      have hμa_pos : 0 < v3Mu n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) hloc.2.1.1
      have hs0_ge1 : 1 ≤ v3S0 n (p n) := hpos.2.1
      have hs0_pos : 0 < v3S0 n (p n) := by linarith
      have hμb_pos : 0 < v3Mu n (p n) (v3ACut n (p n) - 1) := lt_of_lt_of_le (by positivity) hloc.2.2.1.1
      have hTpos : 0 < v3TwoLayerT n (p n) := by unfold v3TwoLayerT; positivity
      have hTb_bds := hloc.2.2.2.2.1 (v3ACut n (p n) - 1) (by simp)
      have hTb_pos : 0 < v3TProxy n (p n) (v3ACut n (p n) - 1) := lt_of_lt_of_le (by positivity) hTb_bds.1
      have hTb_le1 : v3TProxy n (p n) (v3ACut n (p n) - 1) / v3Mu n (p n) (v3ACut n (p n) - 1) ≤ 1 := by
        refine hloc.2.2.2.2.2.trans ?_
        have h1 : (v3L n) ^ 4 = Real.exp (4 * Real.log (v3L n)) := by
          simpa using (exp_nat_mul_log hLpos 4).symm
        rw [h1, ← Real.exp_add, Real.exp_le_one_iff]; linarith
      have hlog_ge := log_one_add_ge_half (div_pos hTb_pos hμb_pos).le hTb_le1
      have hB_ge : (1 / 4 : ℝ) * (v3TProxy n (p n) (v3ACut n (p n) - 1) ^ 2
          / v3Mu n (p n) (v3ACut n (p n) - 1)) ≤ termB n := by
        dsimp only [termB]
        have hsq : (v3TProxy n (p n) (v3ACut n (p n) - 1) / v3Mu n (p n) (v3ACut n (p n) - 1)) ^ 2 / 4
            ≤ (Real.log (1 + v3TProxy n (p n) (v3ACut n (p n) - 1) / v3Mu n (p n) (v3ACut n (p n) - 1))) ^ 2 := by
          have hp2 := pow_le_pow_left₀ (by positivity) hlog_ge 2
          linarith [show (v3TProxy n (p n) (v3ACut n (p n) - 1) / v3Mu n (p n) (v3ACut n (p n) - 1) / 2) ^ 2
            = (v3TProxy n (p n) (v3ACut n (p n) - 1) / v3Mu n (p n) (v3ACut n (p n) - 1)) ^ 2 / 4 by ring]
        have hmul := mul_le_mul_of_nonneg_left hsq hμb_pos.le
        have heq : (1 / 4 : ℝ) * (v3TProxy n (p n) (v3ACut n (p n) - 1) ^ 2 / v3Mu n (p n) (v3ACut n (p n) - 1))
            = v3Mu n (p n) (v3ACut n (p n) - 1)
              * ((v3TProxy n (p n) (v3ACut n (p n) - 1) / v3Mu n (p n) (v3ACut n (p n) - 1)) ^ 2 / 4) := by
          field_simp [hμb_pos.ne']
        linarith
      have hμb_ub : v3Mu n (p n) (v3ACut n (p n) - 1) ≤ 20 * (n : ℝ) * v3Mu n (p n) (v3ACut n (p n)) := by
        calc v3Mu n (p n) (v3ACut n (p n) - 1)
            ≤ 20 * ((n : ℝ) / v3S0 n (p n)) * v3Mu n (p n) (v3ACut n (p n)) := hloc.2.2.1.2
          _ ≤ 20 * (n : ℝ) * v3Mu n (p n) (v3ACut n (p n)) := by
              have : (n : ℝ) / v3S0 n (p n) ≤ (n : ℝ) := div_le_self hn.le hs0_ge1
              gcongr
      have hB_ge2 : Real.exp (-24) * (v3TwoLayerT n (p n)) ^ 2
          / (80 * (n : ℝ) * v3Mu n (p n) (v3ACut n (p n))) ≤ termB n := by
        refine le_trans ?_ hB_ge
        have hnum : Real.exp (-24) * (v3TwoLayerT n (p n)) ^ 2 ≤ (v3TProxy n (p n) (v3ACut n (p n) - 1)) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hTb_bds.1 2
          rw [mul_pow, ← Real.exp_natCast_mul] at h1
          simpa [show (2 : ℝ) * (-12) = -24 by norm_num] using h1
        have hdiv := div_le_div₀ (by positivity) hnum hμb_pos hμb_ub
        have heq : Real.exp (-24) * (v3TwoLayerT n (p n)) ^ 2 / (80 * (n : ℝ) * v3Mu n (p n) (v3ACut n (p n)))
            = (1 / 4 : ℝ) * (Real.exp (-24) * (v3TwoLayerT n (p n)) ^ 2
                / (20 * (n : ℝ) * v3Mu n (p n) (v3ACut n (p n)))) := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
      have hlog := Real.log_le_log (by positivity) hB_ge2
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero 2 hTpos.ne'), Real.log_exp, Real.log_pow,
        Real.log_mul (by positivity) hμa_pos.ne', Real.log_mul (by norm_num) hn.ne'] at hlog
      push_cast at hlog
      have hstep := div_le_div_of_nonneg_right hlog hLpos.le
      have hL_eq : Real.log (n : ℝ) = v3L n := rfl
      rw [hL_eq] at hstep
      have hrew : (-24 + 2 * Real.log (v3TwoLayerT n (p n)) -
            (Real.log 80 + v3L n + Real.log (v3Mu n (p n) (v3ACut n (p n))))) / v3L n
          = 2 * (Real.log (v3TwoLayerT n (p n)) / v3L n)
            - Real.log (v3Mu n (p n) (v3ACut n (p n))) / v3L n - 1
            - (24 + Real.log 80) * (1 / v3L n) := by field_simp [hLpos.ne']; ring
      linarith
    · filter_upwards [hN] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩
      have hLpos : 0 < v3L n := by linarith
      have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
      have hn : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
      have hloc := v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn
      have hpos := v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi
      have hlogLpos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
      have hμa_pos : 0 < v3Mu n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) hloc.2.1.1
      have hs0_pos : 0 < v3S0 n (p n) := by linarith [hpos.2.1]
      have hs0_ub : v3S0 n (p n) ≤ v3L n ^ 3 := hpos.2.2.2.1
      have hμb_pos : 0 < v3Mu n (p n) (v3ACut n (p n) - 1) := lt_of_lt_of_le (by positivity) hloc.2.2.1.1
      have hTpos : 0 < v3TwoLayerT n (p n) := by unfold v3TwoLayerT; positivity
      have hTb_bds := hloc.2.2.2.2.1 (v3ACut n (p n) - 1) (by simp)
      have hTb_pos : 0 < v3TProxy n (p n) (v3ACut n (p n) - 1) := lt_of_lt_of_le (by positivity) hTb_bds.1
      have hB_pos : 0 < termB n := mul_pos hμb_pos (pow_pos (Real.log_pos (by linarith [div_pos hTb_pos hμb_pos])) 2)
      have hB_le := mu_sq_log_one_add_le_sq_div hμb_pos hTb_pos.le
      have hμb_lo : (1 / 2 : ℝ) * ((n : ℝ) / v3L n ^ 3) * v3Mu n (p n) (v3ACut n (p n))
          ≤ v3Mu n (p n) (v3ACut n (p n) - 1) := by
        calc (1 / 2 : ℝ) * ((n : ℝ) / v3L n ^ 3) * v3Mu n (p n) (v3ACut n (p n))
            ≤ (1 / 2 : ℝ) * ((n : ℝ) / v3S0 n (p n)) * v3Mu n (p n) (v3ACut n (p n)) := by gcongr
          _ ≤ _ := hloc.2.2.1.1
      have hB_le2 : termB n ≤ 2 * Real.exp 24 * (v3TwoLayerT n (p n)) ^ 2 * v3L n ^ 3
          / ((n : ℝ) * v3Mu n (p n) (v3ACut n (p n))) := by
        refine hB_le.trans ?_
        have hnum : (v3TProxy n (p n) (v3ACut n (p n) - 1)) ^ 2 ≤ Real.exp 24 * (v3TwoLayerT n (p n)) ^ 2 := by
          have h1 := pow_le_pow_left₀ hTb_pos.le hTb_bds.2 2
          rw [mul_pow, ← Real.exp_natCast_mul] at h1
          simpa [show (2 : ℝ) * 12 = 24 by norm_num] using h1
        have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hμb_lo
        refine hdiv.trans (le_of_eq ?_)
        field_simp [hn.ne', hμa_pos.ne', hLpos.ne']
      have hlog := Real.log_le_log hB_pos hB_le2
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (pow_ne_zero 3 hLpos.ne'),
        Real.log_mul (by positivity) (pow_ne_zero 2 hTpos.ne'),
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
        Real.log_pow, Real.log_pow, Real.log_mul hn.ne' hμa_pos.ne'] at hlog
      push_cast at hlog
      have hstep := div_le_div_of_nonneg_right hlog hLpos.le
      have hL_eq : Real.log (n : ℝ) = v3L n := rfl
      rw [hL_eq] at hstep
      have hrew : (Real.log 2 + 24 + 2 * Real.log (v3TwoLayerT n (p n)) + 3 * Real.log (v3L n)
            - (v3L n + Real.log (v3Mu n (p n) (v3ACut n (p n))))) / v3L n
          = 2 * (Real.log (v3TwoLayerT n (p n)) / v3L n)
            - Real.log (v3Mu n (p n) (v3ACut n (p n))) / v3L n - 1
            + (24 + Real.log 2) * (1 / v3L n) + 3 * (Real.log (v3L n) / v3L n) := by
        field_simp [hLpos.ne']; ring
      linarith
  have hmax := hlogA.max hlogB
  have hlo : Tendsto (fun n => max (Real.log (termA n) / v3L n) (Real.log (termB n) / v3L n) / 2
      - Real.log (v3D n (p n)) / v3L n) l
      (𝓝 (max (min x₀ (2 - 2 * h₀ - x₀)) (1 - 2 * h₀ - x₀) / 2)) := by
    simpa using (hmax.div_const 2).sub hlogD
  have hhi : Tendsto (fun n => (max (Real.log (termA n) / v3L n) (Real.log (termB n) / v3L n)
      + Real.log 2 * (1 / v3L n)) / 2 - Real.log (v3D n (p n)) / v3L n) l
      (𝓝 (max (min x₀ (2 - 2 * h₀ - x₀)) (1 - 2 * h₀ - x₀) / 2)) := by
    simpa using ((hmax.add (hinvL.const_mul (Real.log 2))).div_const 2).sub hlogD
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hN] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩
    have hLpos : 0 < v3L n := by linarith
    have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
    have hn : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
    have hloc := v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn
    have hpos := v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi
    have hlogLpos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
    have hμa_pos : 0 < v3Mu n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) hloc.2.1.1
    have hs0_pos : 0 < v3S0 n (p n) := by linarith [hpos.2.1]
    have hμb_pos : 0 < v3Mu n (p n) (v3ACut n (p n) - 1) := lt_of_lt_of_le (by positivity) hloc.2.2.1.1
    have hTpos : 0 < v3TwoLayerT n (p n) := by unfold v3TwoLayerT; positivity
    have hTa_pos : 0 < v3TProxy n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) (hloc.2.2.2.2.1 _ (by simp)).1
    have hTb_pos : 0 < v3TProxy n (p n) (v3ACut n (p n) - 1) := lt_of_lt_of_le (by positivity) (hloc.2.2.2.2.1 _ (by simp)).1
    have hApos : 0 < termA n := mul_pos hμa_pos (pow_pos (Real.log_pos (by linarith [div_pos hTa_pos hμa_pos])) 2)
    have hBpos : 0 < termB n := mul_pos hμb_pos (pow_pos (Real.log_pos (by linarith [div_pos hTb_pos hμb_pos])) 2)
    have hDpos : 0 < v3D n (p n) := by linarith [hpos.2.2.1]
    have hsig : Real.log (v3TwoLayerSigma n (p n)) / v3L n
        = (Real.log (termA n + termB n) / v3L n) / 2 - Real.log (v3D n (p n)) / v3L n := by
      unfold v3TwoLayerSigma v3TwoLayerA
      rw [Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' hDpos.ne',
        Real.log_sqrt (by positivity)]; ring
    rw [hsig]
    have h1 : Real.log (max (termA n) (termB n)) ≤ Real.log (termA n + termB n) :=
      Real.log_le_log (lt_max_of_lt_left hApos) (max_le (by linarith) (by linarith))
    rw [log_max_pos hApos hBpos] at h1
    have h3 := div_le_div_of_nonneg_right h1 hLpos.le
    rw [max_div_pos hLpos.le] at h3
    linarith
  · filter_upwards [hN] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩
    have hLpos : 0 < v3L n := by linarith
    have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
    have hn : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
    have hloc := v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn
    have hpos := v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi
    have hlogLpos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
    have hμa_pos : 0 < v3Mu n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) hloc.2.1.1
    have hs0_pos : 0 < v3S0 n (p n) := by linarith [hpos.2.1]
    have hμb_pos : 0 < v3Mu n (p n) (v3ACut n (p n) - 1) := lt_of_lt_of_le (by positivity) hloc.2.2.1.1
    have hTpos : 0 < v3TwoLayerT n (p n) := by unfold v3TwoLayerT; positivity
    have hTa_pos : 0 < v3TProxy n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) (hloc.2.2.2.2.1 _ (by simp)).1
    have hTb_pos : 0 < v3TProxy n (p n) (v3ACut n (p n) - 1) := lt_of_lt_of_le (by positivity) (hloc.2.2.2.2.1 _ (by simp)).1
    have hApos : 0 < termA n := mul_pos hμa_pos (pow_pos (Real.log_pos (by linarith [div_pos hTa_pos hμa_pos])) 2)
    have hBpos : 0 < termB n := mul_pos hμb_pos (pow_pos (Real.log_pos (by linarith [div_pos hTb_pos hμb_pos])) 2)
    have hDpos : 0 < v3D n (p n) := by linarith [hpos.2.2.1]
    have hsig : Real.log (v3TwoLayerSigma n (p n)) / v3L n
        = (Real.log (termA n + termB n) / v3L n) / 2 - Real.log (v3D n (p n)) / v3L n := by
      unfold v3TwoLayerSigma v3TwoLayerA
      rw [Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' hDpos.ne',
        Real.log_sqrt (by positivity)]; ring
    rw [hsig]
    have h1 : Real.log (termA n + termB n) ≤ Real.log (2 * max (termA n) (termB n)) :=
      Real.log_le_log (by positivity) (by linarith [le_max_left (termA n) (termB n), le_max_right (termA n) (termB n)])
    rw [Real.log_mul (by norm_num) (lt_max_of_lt_left hApos).ne', log_max_pos hApos hBpos] at h1
    have h3 := div_le_div_of_nonneg_right h1 hLpos.le
    rw [add_div, max_div_pos hLpos.le] at h3
    linarith [show Real.log 2 * (1 / v3L n) = Real.log 2 / v3L n by ring]

/-! ### Part 3: General Discrete Phase-Hitting Lemma (modularly split) -/

private lemma v3L_step_le {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ v3L (n + 1) - v3L n ∧ v3L (n + 1) - v3L n ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : v3L n ≤ v3L (n + 1) := Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
  refine ⟨by linarith, ?_⟩
  unfold v3L
  rw [← Real.log_div (by positivity) hn_pos.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
  push_cast; field_simp [hn_pos.ne']; ring

/-- One-step growth of `v3Mu n (p n) j` when `0 ≤ p n - p (n+1) ≤ 2 * p n / (n * L)`. -/
lemma v3Mu_step_bounds {n j : ℕ} {p : ℕ → ℝ}
    (hL : 10 ^ 4 ≤ v3L n) (hp0 : 0 < p n) (hp1 : p n ≤ 1 / 2)
    (_hHlo : 100 * Real.log (v3L n) ≤ v3H (p n)) (_hHhi : v3H (p n) ≤ (3 / 2 : ℝ) * v3L n)
    (hLn : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hdec : p (n + 1) ≤ p n) (hstep : p n - p (n + 1) ≤ 2 * p n / ((n : ℝ) * v3L n))
    (hj : (j : ℝ) ≤ 5 * (v3L n) ^ 2) :
    v3Mu n (p n) j ≤ v3Mu (n + 1) (p (n + 1)) j ∧
    v3Mu (n + 1) (p (n + 1)) j ≤ Real.exp 1 * v3Mu n (p n) j := by
  have hLpos : 0 < v3L n := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
  have h2j : 2 * j ≤ n := by
    have hsq : (v3L n) ^ 2 ≤ (v3L n) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast (show (2 : ℝ) * (j : ℝ) ≤ (n : ℝ) by linarith)
  have h1p : 0 < 1 - p n := by linarith
  have h1p' : 0 < 1 - p (n + 1) := by linarith
  have hch_pos : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hmu_pos : 0 < v3Mu n (p n) j := by unfold v3Mu; positivity
  constructor
  · unfold v3Mu
    exact mul_le_mul (by exact_mod_cast Nat.choose_le_choose j (Nat.le_succ n))
      (pow_le_pow_left₀ h1p.le (by linarith) _) (pow_nonneg h1p.le _) (Nat.cast_nonneg _)
  · have hx : 0 < (n : ℝ) + 1 - j := by
      have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : j ≤ n)
      linarith
    have hid : ((n + 1).choose j : ℝ) / (n.choose j : ℝ) = ((n : ℝ) + 1) / ((n : ℝ) + 1 - j) := by
      rw [div_eq_div_iff hch_pos.ne' hx.ne', mul_comm ((n : ℝ) + 1)]
      have h2 := (Nat.choose_mul_succ_eq n j).symm
      have h3 := congrArg (Nat.cast (R := ℝ)) h2
      push_cast [Nat.cast_sub (show j ≤ n + 1 by omega)] at h3; exact h3
    have hrat : v3Mu (n + 1) (p (n + 1)) j / v3Mu n (p n) j
        = (((n : ℝ) + 1) / ((n : ℝ) + 1 - j)) * ((1 - p (n + 1)) / (1 - p n)) ^ (j.choose 2) := by
      unfold v3Mu; rw [mul_div_mul_comm, hid, div_pow]
    rw [← div_le_iff₀ hmu_pos, hrat]
    have hfac1 : ((n : ℝ) + 1) / ((n : ℝ) + 1 - j) ≤ Real.exp (1 / 2) := by
      have h1 : ((n : ℝ) + 1) / ((n : ℝ) + 1 - j) ≤ 1 + 2 * (j : ℝ) / (n : ℝ) := by
        rw [div_le_iff₀ hx]
        have h2j' : 2 * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2j
        field_simp [hn_pos.ne']; nlinarith
      have h2 : 2 * (j : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hn_pos]
        have hsq : (v3L n) ^ 2 ≤ (v3L n) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      exact h1.trans ((by linarith : 1 + 2 * (j : ℝ) / (n : ℝ) ≤ 1 / 2 + 1).trans (Real.add_one_le_exp _))
    have hfac2 : ((1 - p (n + 1)) / (1 - p n)) ^ (j.choose 2) ≤ Real.exp (1 / 2) := by
      have hq : Real.log ((1 - p (n + 1)) / (1 - p n)) ≤ 2 * (p n - p (n + 1)) := by
        refine (Real.log_le_sub_one_of_pos (div_pos h1p' h1p)).trans ?_
        rw [div_sub_one h1p.ne', div_le_iff₀ h1p]; nlinarith
      have hB : (j.choose 2 : ℝ) ≤ (j : ℝ) ^ 2 / 2 := by
        rw [choose_two_cast]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hpow_eq : ((1 - p (n + 1)) / (1 - p n)) ^ (j.choose 2)
          = Real.exp ((j.choose 2 : ℝ) * Real.log ((1 - p (n + 1)) / (1 - p n))) := by
        rw [Real.exp_natCast_mul, Real.exp_log (div_pos h1p' h1p)]
      rw [hpow_eq, Real.exp_le_exp]
      have h0 : 0 ≤ Real.log ((1 - p (n + 1)) / (1 - p n)) :=
        Real.log_nonneg ((one_le_div h1p).mpr (by linarith))
      have hmul : (j.choose 2 : ℝ) * Real.log ((1 - p (n + 1)) / (1 - p n)) ≤ (j : ℝ) ^ 2 * (p n - p (n + 1)) := by
        nlinarith [mul_le_mul hB hq h0 (by positivity)]
      refine hmul.trans ?_
      have hj2 : (j : ℝ) ^ 2 ≤ 25 * (v3L n) ^ 4 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2
        linarith [show (5 * v3L n ^ 2) ^ 2 = 25 * v3L n ^ 4 by ring]
      have hp_step : p n - p (n + 1) ≤ 1 / ((n : ℝ) * v3L n) :=
        hstep.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
      have h3 := mul_le_mul hj2 hp_step (by linarith) (by positivity)
      refine h3.trans ?_
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc (((n : ℝ) + 1) / ((n : ℝ) + 1 - j)) * ((1 - p (n + 1)) / (1 - p n)) ^ (j.choose 2)
        ≤ Real.exp (1 / 2) * Real.exp (1 / 2) := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      _ = Real.exp 1 := by rw [← Real.exp_add]; norm_num

private lemma v3ACut_mono_and_step1 {p : ℕ → ℝ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, (10 ^ 4 ≤ v3L n ∧ 0 < p n ∧ p n ≤ 1 / 2 ∧
      100 * Real.log (v3L n) ≤ v3H (p n) ∧ v3H (p n) ≤ (3 / 2 : ℝ) * v3L n ∧
      100 * (v3L n) ^ 4 ≤ (n : ℝ)) ∧
      p (n + 1) ≤ p n ∧ p n - p (n + 1) ≤ 2 * p n / ((n : ℝ) * v3L n)) :
    (∀ n ≥ N₀, v3ACut n (p n) ≤ v3ACut (n + 1) (p (n + 1))) ∧
    (∀ n ≥ N₀, v3ACut (n + 1) (p (n + 1)) ≤ v3ACut n (p n) + 1) ∧
    Tendsto (fun n => v3ACut n (p n)) atTop atTop := by
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩, hd, hs⟩ := hN₀ n hn
    have hLpos : 0 < v3L n := by linarith
    have hloc := v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn
    have hsb := v3S0_and_v3D_bounds hL hp0 hp1 hHlo (by linarith)
    set a := v3ACut n (p n)
    have ha_le : (a : ℝ) ≤ 5 * (v3L n) ^ 2 := by
      have : v3S0 n (p n) ≤ 3 * (v3L n) ^ 2 := by nlinarith [hsb.2.1]
      nlinarith [hloc.1.2]
    have ha_le_n : a ≤ n + 1 := by
      have hsq : (v3L n) ^ 2 ≤ (v3L n) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have : (a : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hmu_ge : 1 / Real.log (v3L (n + 1)) ≤ v3Mu (n + 1) (p (n + 1)) a := by
      have h1 : 1 / Real.log (v3L (n + 1)) ≤ 1 / Real.log (v3L n) :=
        one_div_le_one_div_of_le (Real.log_pos (by linarith))
          (Real.log_le_log hLpos (Real.log_le_log (lt_of_lt_of_le (by positivity) hLn) (by exact_mod_cast Nat.le_succ n)))
      exact h1.trans (hloc.2.1.1.trans (v3Mu_step_bounds hL hp0 hp1 hHlo hHhi hLn hd hs ha_le).1)
    unfold v3ACut
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le_n), hmu_ge⟩)
  · intro n hn
    by_contra hgt; push Not at hgt
    obtain ⟨⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩, hd, hs⟩ := hN₀ n hn
    obtain ⟨⟨hL', hp0', hp1', hHlo', hHhi', hLn'⟩, _, _⟩ := hN₀ (n + 1) (by omega)
    have hLpos : 0 < v3L n := by linarith
    have hL'pos : 0 < v3L (n + 1) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
    have hL4_ge1 : (1 : ℝ) ≤ (v3L n) ^ 4 := one_le_pow₀ (by linarith)
    have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) by linarith)
    have hloc' := v3ACut_location_bounds hL' hp0' hp1' hHlo' hHhi' hLn'
    have hsb' := v3S0_and_v3D_bounds hL' hp0' hp1' hHlo' (by linarith)
    set a' := v3ACut (n + 1) (p (n + 1))
    have hL'_le : v3L (n + 1) ≤ v3L n + 1 := by
      have h1 := (v3L_step_le hn1).2
      have h2 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
      linarith
    have ha'_le : ((a' - 1 : ℕ) : ℝ) ≤ 5 * (v3L n) ^ 2 := by
      have h1 : (a' : ℝ) ≤ 3 * (v3L (n + 1)) ^ 2 + 3 * v3L (n + 1) + 4 := by nlinarith [hloc'.1.2, hsb'.2.1]
      have h2 : ((a' - 1 : ℕ) : ℝ) ≤ (a' : ℝ) := by exact_mod_cast Nat.sub_le a' 1
      nlinarith
    have hmu_lt : v3Mu n (p n) (a' - 1) < 1 / Real.log (v3L n) := by
      by_contra hge; push Not at hge
      have hsq : (v3L n) ^ 2 ≤ (v3L n) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hle_n : a' - 1 ≤ n := by exact_mod_cast (show ((a' - 1 : ℕ) : ℝ) ≤ (n : ℝ) by linarith)
      have hle := Finset.le_sup (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩ :
          a' - 1 ∈ (Finset.range (n + 1)).filter (fun j => 1 / Real.log (v3L n) ≤ v3Mu n (p n) j))
      change a' - 1 ≤ v3ACut n (p n) at hle; omega
    have hstep_ub := (v3Mu_step_bounds hL hp0 hp1 hHlo hHhi hLn hd hs ha'_le).2
    have hmu'_lo := hloc'.2.2.2.1.2.1
    have hpos' := v3_s0_D_pos_of_norm hL' hp0' hp1' hHlo' hHhi'
    have hs0'_pos : 0 < v3S0 (n + 1) (p (n + 1)) := by linarith [hpos'.2.1]
    have hs0' : v3S0 (n + 1) (p (n + 1)) ≤ 3 * (v3L (n + 1)) ^ 2 := by nlinarith [hsb'.2.1]
    have hlogLpos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
    have hlogL'pos : 0 < Real.log (v3L (n + 1)) := Real.log_pos (by linarith)
    have hlogL'_le : Real.log (v3L (n + 1)) ≤ 2 * Real.log (v3L n) := by
      have h2 := Real.log_le_log hL'pos (show v3L (n + 1) ≤ (v3L n) ^ 2 by nlinarith)
      rw [Real.log_pow] at h2; push_cast at h2; exact h2
    have hcontra : Real.exp 1 / Real.log (v3L n)
        < (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) / (v3S0 (n + 1) (p (n + 1)) * Real.log (v3L (n + 1))) := by
      rw [div_lt_div_iff₀ hlogLpos (by positivity)]
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h1 : Real.exp 1 * (v3S0 (n + 1) (p (n + 1)) * Real.log (v3L (n + 1)))
          < 18 * (v3L (n + 1)) ^ 2 * Real.log (v3L n) := by
        have h1a : v3S0 (n + 1) (p (n + 1)) * Real.log (v3L (n + 1)) ≤ 6 * (v3L (n + 1)) ^ 2 * Real.log (v3L n) := by
          nlinarith [mul_le_mul hs0' hlogL'_le hlogL'pos.le (by positivity)]
        have h1b : Real.exp 1 * (v3S0 (n + 1) (p (n + 1)) * Real.log (v3L (n + 1)))
            ≤ Real.exp 1 * (6 * (v3L (n + 1)) ^ 2 * Real.log (v3L n)) :=
          mul_le_mul_of_nonneg_left h1a (Real.exp_pos 1).le
        have h1c : Real.exp 1 * (6 * (v3L (n + 1)) ^ 2 * Real.log (v3L n))
            < 3 * (6 * (v3L (n + 1)) ^ 2 * Real.log (v3L n)) :=
          mul_lt_mul_of_pos_right he (by positivity)
        linarith
      have hsq' : (v3L (n + 1)) ^ 2 ≤ (v3L (n + 1)) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have hmu_lt' : Real.exp 1 * v3Mu n (p n) (a' - 1) < Real.exp 1 / Real.log (v3L n) := by
      have := mul_lt_mul_of_pos_left hmu_lt (Real.exp_pos 1); rwa [mul_one_div] at this
    linarith
  · refine tendsto_atTop_atTop.mpr fun K => ?_
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hLtop.eventually_ge_atTop (max (K : ℝ) (10 ^ 4)))
    refine ⟨max M N₀, fun n hn => ?_⟩
    obtain ⟨⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩, _, _⟩ := hN₀ n (le_trans (le_max_right _ _) hn)
    have hloc := v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn
    have hsb := v3S0_and_v3D_bounds hL hp0 hp1 hHlo (by linarith)
    have hLpos : 0 < v3L n := by linarith
    have hlog1 : 1 ≤ Real.log (v3L n) := by rw [Real.le_log_iff_exp_le hLpos]; linarith [Real.exp_one_lt_d9]
    have hlog_sm := v3L_log_le_div100 hL
    have hK : (K : ℝ) ≤ v3L n := le_trans (le_max_left _ _) (hM n (le_trans (le_max_left _ _) hn))
    have haR : (K : ℝ) ≤ (v3ACut n (p n) : ℝ) := by nlinarith [hloc.1.1, hsb.1]
    exact_mod_cast haR

set_option maxHeartbeats 600000 in
private lemma exists_phase_hit_one {p : ℕ → ℝ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, (10 ^ 4 ≤ v3L n ∧ 0 < p n ∧ p n ≤ 1 / 2 ∧
      100 * Real.log (v3L n) ≤ v3H (p n) ∧ v3H (p n) ≤ (3 / 2 : ℝ) * v3L n ∧
      100 * (v3L n) ^ 4 ≤ (n : ℝ)) ∧
      p (n + 1) ≤ p n ∧ p n - p (n + 1) ≤ 2 * p n / ((n : ℝ) * v3L n))
    (M : ℕ) {t ε : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hε : 0 < ε) :
    ∃ n : ℕ, M < n ∧ |Real.log (v3Mu n (p n) (v3ACut n (p n))) / v3L n - t| ≤ ε := by
  obtain ⟨ha_mono, ha_step1, ha_top⟩ := v3ACut_mono_and_step1 hN₀
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim_hi : Tendsto (fun n => 1 - (Real.log (6 * Real.exp 1) + 4 * Real.log (v3L n)) / v3L n)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => Real.log (6 * Real.exp 1) * (1 / v3L n) + 4 * (Real.log (v3L n) / v3L n))
        atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hLtop).const_mul (Real.log (6 * Real.exp 1))).add
        (tendsto_logL_div_L_atTop.const_mul 4)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1; rw [sub_zero] at h2
    exact h2.congr fun n => by ring
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    ((hLtop.eventually_ge_atTop (max (3 / ε) (3 / t))).and (hlim_hi.eventually (Ioi_mem_nhds ht1)))
  set M₂ := max (max (M + 1) N₀) M₁
  obtain ⟨n₁, hn₁⟩ := ((ha_top.eventually_gt_atTop (v3ACut M₂ (p M₂))).and (eventually_ge_atTop M₂)).exists
  set j := v3ACut n₁ (p n₁)
  have hex1 : ∃ n : ℕ, M₂ ≤ n ∧ j ≤ v3ACut n (p n) := ⟨n₁, hn₁.2, le_rfl⟩
  set nLo := Nat.find hex1
  have hnLo_ge : M₂ ≤ nLo := (Nat.find_spec hex1).1
  have hnLo_a_ge : j ≤ v3ACut nLo (p nLo) := (Nat.find_spec hex1).2
  have hnLo_gt : M₂ < nLo := by
    rcases eq_or_lt_of_le hnLo_ge with heq | hlt
    · exfalso; rw [← heq] at hnLo_a_ge; exact absurd hnLo_a_ge (not_le.mpr hn₁.1)
    · exact hlt
  have hnLo_prev_lt : v3ACut (nLo - 1) (p (nLo - 1)) < j := by
    have hmin := Nat.find_min hex1 (show nLo - 1 < nLo by omega); push Not at hmin; exact hmin (by omega)
  have hnLo_a : v3ACut nLo (p nLo) = j := by
    have hs := ha_step1 (nLo - 1) (by omega); rw [show nLo - 1 + 1 = nLo by omega] at hs; omega
  obtain ⟨n₂, hn₂⟩ := ((ha_top.eventually_ge_atTop (j + 1)).and (eventually_ge_atTop nLo)).exists
  have hex2 : ∃ n : ℕ, nLo ≤ n ∧ j + 1 ≤ v3ACut n (p n) := ⟨n₂, hn₂.2, hn₂.1⟩
  set nHi' := Nat.find hex2
  have hnHi'_ge : nLo ≤ nHi' := (Nat.find_spec hex2).1
  have hnHi'_a_ge : j + 1 ≤ v3ACut nHi' (p nHi') := (Nat.find_spec hex2).2
  have hnHi'_gt : nLo < nHi' := by
    rcases eq_or_lt_of_le hnHi'_ge with heq | hlt
    · exfalso; rw [← heq, hnLo_a] at hnHi'_a_ge; omega
    · exact hlt
  set nHi := nHi' - 1
  have hnHi_ge : nLo ≤ nHi := by omega
  have hnHi_a_lt : v3ACut nHi (p nHi) < j + 1 := by
    have hmin := Nat.find_min hex2 (show nHi < nHi' by omega); push Not at hmin; exact hmin (by omega)
  have ha_const : ∀ n, nLo ≤ n → n ≤ nHi → v3ACut n (p n) = j := by
    intro n h1 h2
    have hmono : ∀ m d, N₀ ≤ m → v3ACut m (p m) ≤ v3ACut (m + d) (p (m + d)) := by
      intro m d hm; induction d with
      | zero => exact le_rfl
      | succ d ih => exact ih.trans (ha_mono (m + d) (by omega))
    have hl1 := hmono nLo (n - nLo) (by omega); rw [show nLo + (n - nLo) = n by omega, hnLo_a] at hl1
    have hl2 := hmono n (nHi - n) (by omega); rw [show n + (nHi - n) = nHi by omega] at hl2
    omega
  have hnHi'_a : v3ACut (nHi + 1) (p (nHi + 1)) = j + 1 := by
    have hs := ha_step1 nHi (by omega); have haHi := ha_const nHi hnHi_ge le_rfl
    rw [show nHi + 1 = nHi' by omega] at hs ⊢; omega
  -- Phase at `nLo` is `< t`
  have hph_lo : Real.log (v3Mu nLo (p nLo) j) / v3L nLo < t := by
    obtain ⟨⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩, hd, hs⟩ := hN₀ (nLo - 1) (by omega)
    obtain ⟨⟨hL', hp0', hp1', hHlo', hHhi', hLn'⟩, _, _⟩ := hN₀ nLo (by omega)
    have hLpos : 0 < v3L (nLo - 1) := by linarith
    have hL'pos : 0 < v3L nLo := by linarith
    have hloc' := v3ACut_location_bounds hL' hp0' hp1' hHlo' hHhi' hLn'
    have hsb' := v3S0_and_v3D_bounds hL' hp0' hp1' hHlo' (by linarith)
    have hnLo_eq : nLo - 1 + 1 = nLo := by omega
    have hnp : (0 : ℝ) < ((nLo - 1 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hLn
    have hL4_ge1 : (1 : ℝ) ≤ (v3L (nLo - 1)) ^ 4 := one_le_pow₀ (by linarith)
    have h1n : 1 ≤ nLo - 1 := by exact_mod_cast (show (1 : ℝ) ≤ ((nLo - 1 : ℕ) : ℝ) by linarith)
    have hL'_le : v3L nLo ≤ v3L (nLo - 1) + 1 := by
      have h1 := (v3L_step_le h1n).2; rw [hnLo_eq] at h1
      have h2 : 1 / ((nLo - 1 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one hnp]; linarith
      linarith
    have hj_le : (j : ℝ) ≤ 5 * (v3L (nLo - 1)) ^ 2 := by rw [← hnLo_a]; nlinarith [hloc'.1.2, hsb'.2.1]
    have hmu_prev_lt : v3Mu (nLo - 1) (p (nLo - 1)) j < 1 / Real.log (v3L (nLo - 1)) := by
      by_contra hge; push Not at hge
      have hsq : (v3L (nLo - 1)) ^ 2 ≤ (v3L (nLo - 1)) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hle_prev : j ≤ nLo - 1 := by exact_mod_cast (show (j : ℝ) ≤ ((nLo - 1 : ℕ) : ℝ) by linarith)
      have hle := Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩ :
        j ∈ (Finset.range (nLo - 1 + 1)).filter (fun i => 1 / Real.log (v3L (nLo - 1)) ≤ v3Mu (nLo - 1) (p (nLo - 1)) i))
      change j ≤ v3ACut (nLo - 1) (p (nLo - 1)) at hle; omega
    have hmu_lo_le : v3Mu nLo (p nLo) j ≤ Real.exp 1 := by
      have hst := (v3Mu_step_bounds hL hp0 hp1 hHlo hHhi hLn hd hs hj_le).2; rw [hnLo_eq] at hst
      have hlog1 : 1 ≤ Real.log (v3L (nLo - 1)) := by rw [Real.le_log_iff_exp_le hLpos]; linarith [Real.exp_one_lt_d9]
      have : v3Mu (nLo - 1) (p (nLo - 1)) j ≤ 1 := hmu_prev_lt.le.trans (div_le_one_of_le₀ hlog1 (by linarith))
      nlinarith [Real.exp_pos 1]
    have hmu_lo_pos : 0 < v3Mu nLo (p nLo) j := by
      rw [← hnLo_a]; exact lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith))) hloc'.2.1.1
    have hlog_le : Real.log (v3Mu nLo (p nLo) j) ≤ 1 := by
      have := Real.log_le_log hmu_lo_pos hmu_lo_le; rwa [Real.log_exp] at this
    have hLbig : 3 / t ≤ v3L nLo := le_trans (le_max_right _ _) (hM₁ nLo (by omega)).1
    rw [div_lt_iff₀ hL'pos]
    have h3t : 3 ≤ t * v3L nLo := by rwa [div_le_iff₀ ht0, mul_comm] at hLbig
    linarith
  -- Phase at `nHi` is `> t`
  have hph_hi : t < Real.log (v3Mu nHi (p nHi) j) / v3L nHi := by
    obtain ⟨⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩, hd, hs⟩ := hN₀ nHi (by omega)
    obtain ⟨⟨hL', hp0', hp1', hHlo', hHhi', hLn'⟩, _, _⟩ := hN₀ (nHi + 1) (by omega)
    have hLpos : 0 < v3L nHi := by linarith
    have hL'pos : 0 < v3L (nHi + 1) := by linarith
    have hnp : (0 : ℝ) < (nHi : ℝ) := lt_of_lt_of_le (by positivity) hLn
    have hL4_ge1 : (1 : ℝ) ≤ (v3L nHi) ^ 4 := one_le_pow₀ (by linarith)
    have h1n : 1 ≤ nHi := by exact_mod_cast (show (1 : ℝ) ≤ (nHi : ℝ) by linarith)
    have hloc' := v3ACut_location_bounds hL' hp0' hp1' hHlo' hHhi' hLn'
    have hsb' := v3S0_and_v3D_bounds hL' hp0' hp1' hHlo' (by linarith)
    have hL'_le : v3L (nHi + 1) ≤ v3L nHi + 1 := by
      have h1 := (v3L_step_le h1n).2
      have h2 : 1 / (nHi : ℝ) ≤ 1 := by rw [div_le_one hnp]; linarith
      linarith
    have hj_le : (j : ℝ) ≤ 5 * (v3L nHi) ^ 2 := by
      have h1 : (j : ℝ) ≤ (v3ACut (nHi + 1) (p (nHi + 1)) : ℝ) := by rw [hnHi'_a]; push_cast; linarith
      nlinarith [hloc'.1.2, hsb'.2.1]
    have hst := (v3Mu_step_bounds hL hp0 hp1 hHlo hHhi hLn hd hs hj_le).2
    have hmu'_lo : (1 / 2 : ℝ) * ((nHi + 1 : ℕ) : ℝ) / (v3S0 (nHi + 1) (p (nHi + 1)) * Real.log (v3L (nHi + 1)))
        ≤ v3Mu (nHi + 1) (p (nHi + 1)) j := by
      have := hloc'.2.2.2.1.2.1; rwa [hnHi'_a, Nat.add_sub_cancel] at this
    have hpos' := v3_s0_D_pos_of_norm hL' hp0' hp1' hHlo' hHhi'
    have hs0'_pos : 0 < v3S0 (nHi + 1) (p (nHi + 1)) := by linarith [hpos'.2.1]
    have hs0' : v3S0 (nHi + 1) (p (nHi + 1)) ≤ 3 * (v3L (nHi + 1)) ^ 2 := by nlinarith [hsb'.2.1]
    have hlogL'pos : 0 < Real.log (v3L (nHi + 1)) := Real.log_pos (by linarith)
    have hlogL'_le : Real.log (v3L (nHi + 1)) ≤ v3L (nHi + 1) := by linarith [Real.log_le_sub_one_of_pos hL'pos]
    have hden : v3S0 (nHi + 1) (p (nHi + 1)) * Real.log (v3L (nHi + 1)) ≤ 3 * (v3L nHi) ^ 4 := by
      have hL2 : v3L (nHi + 1) ≤ 2 * v3L nHi := by linarith
      have h1 : (v3L (nHi + 1)) ^ 3 ≤ 8 * (v3L nHi) ^ 3 := by
        have := pow_le_pow_left₀ hL'pos.le hL2 3
        linarith [show (2 * v3L nHi) ^ 3 = 8 * (v3L nHi) ^ 3 by ring]
      have h2 : 8 * (v3L nHi) ^ 3 ≤ (v3L nHi) ^ 4 := by
        have hL4 : (v3L nHi) ^ 4 = v3L nHi * (v3L nHi) ^ 3 := by ring
        nlinarith [pow_pos hLpos 3]
      have h3 : v3S0 (nHi + 1) (p (nHi + 1)) * Real.log (v3L (nHi + 1))
          ≤ 3 * (v3L (nHi + 1)) ^ 2 * v3L (nHi + 1) :=
        mul_le_mul hs0' hlogL'_le hlogL'pos.le (by positivity)
      have h4 : 3 * (v3L (nHi + 1)) ^ 2 * v3L (nHi + 1) = 3 * (v3L (nHi + 1)) ^ 3 := by ring
      linarith
    have hdiv : (nHi : ℝ) / (6 * (v3L nHi) ^ 4)
        ≤ (1 / 2 : ℝ) * ((nHi + 1 : ℕ) : ℝ) / (v3S0 (nHi + 1) (p (nHi + 1)) * Real.log (v3L (nHi + 1))) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hle1 : (nHi : ℝ) ≤ ((nHi + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ nHi
      nlinarith
    have hmu_hi_ge : (nHi : ℝ) / (6 * Real.exp 1 * (v3L nHi) ^ 4) ≤ v3Mu nHi (p nHi) j := by
      have hchain := (hdiv.trans hmu'_lo).trans hst
      have hrew : (nHi : ℝ) / (6 * Real.exp 1 * (v3L nHi) ^ 4)
          = ((nHi : ℝ) / (6 * (v3L nHi) ^ 4)) / Real.exp 1 := by field_simp [(Real.exp_pos 1).ne']
      rw [hrew, div_le_iff₀ (Real.exp_pos 1)]
      linarith [hchain]
    have hlog := Real.log_le_log (by positivity) hmu_hi_ge
    rw [Real.log_div hnp.ne' (by positivity), Real.log_mul (by positivity) (pow_ne_zero 4 hLpos.ne'),
      Real.log_pow] at hlog
    push_cast at hlog
    have hstep := div_le_div_of_nonneg_right hlog hLpos.le
    change (v3L nHi - (Real.log (6 * Real.exp 1) + 4 * Real.log (v3L nHi))) / v3L nHi ≤ _ at hstep
    have hrew : (v3L nHi - (Real.log (6 * Real.exp 1) + 4 * Real.log (v3L nHi))) / v3L nHi
        = 1 - (Real.log (6 * Real.exp 1) + 4 * Real.log (v3L nHi)) / v3L nHi := by field_simp [hLpos.ne']
    have hbig : t < 1 - (Real.log (6 * Real.exp 1) + 4 * Real.log (v3L nHi)) / v3L nHi := (hM₁ nHi (by omega)).2
    linarith
  -- Discrete IVT on `[nLo, nHi]`
  have hex_cross : ∃ n : ℕ, nLo ≤ n ∧ t ≤ Real.log (v3Mu n (p n) j) / v3L n := ⟨nHi, hnHi_ge, hph_hi.le⟩
  set nStar := Nat.find hex_cross
  have hnStar_ge : nLo ≤ nStar := (Nat.find_spec hex_cross).1
  have hnStar_ph : t ≤ Real.log (v3Mu nStar (p nStar) j) / v3L nStar := (Nat.find_spec hex_cross).2
  have hnStar_le : nStar ≤ nHi := Nat.find_min' hex_cross ⟨hnHi_ge, hph_hi.le⟩
  have hnStar_gt : nLo < nStar := by
    rcases eq_or_lt_of_le hnStar_ge with heq | hlt
    · exfalso; rw [← heq] at hnStar_ph; linarith
    · exact hlt
  have hnStar_prev_lt : Real.log (v3Mu (nStar - 1) (p (nStar - 1)) j) / v3L (nStar - 1) < t := by
    have hmin := Nat.find_min hex_cross (show nStar - 1 < nStar by omega); push Not at hmin; exact hmin (by omega)
  obtain ⟨⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩, hd, hs⟩ := hN₀ (nStar - 1) (by omega)
  obtain ⟨⟨hL', hp0', hp1', hHlo', hHhi', hLn'⟩, _, _⟩ := hN₀ nStar (by omega)
  have hLpos : 0 < v3L (nStar - 1) := by linarith
  have hL'pos : 0 < v3L nStar := by linarith
  have hnStar_eq : nStar - 1 + 1 = nStar := by omega
  have hloc := v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn
  have hsb := v3S0_and_v3D_bounds hL hp0 hp1 hHlo (by linarith)
  have hj_le : (j : ℝ) ≤ 5 * (v3L (nStar - 1)) ^ 2 := by
    rw [← ha_const (nStar - 1) (by omega) (by omega)]; nlinarith [hloc.1.2, hsb.2.1]
  have hst := v3Mu_step_bounds hL hp0 hp1 hHlo hHhi hLn hd hs hj_le
  rw [hnStar_eq] at hst
  have hmu_prev_pos : 0 < v3Mu (nStar - 1) (p (nStar - 1)) j := by
    rw [← ha_const (nStar - 1) (by omega) (by omega)]
    exact lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith))) hloc.2.1.1
  have hlog_step : Real.log (v3Mu nStar (p nStar) j) ≤ Real.log (v3Mu (nStar - 1) (p (nStar - 1)) j) + 1 := by
    have h1 := Real.log_le_log (lt_of_lt_of_le hmu_prev_pos hst.1) hst.2
    rw [Real.log_mul (Real.exp_pos 1).ne' hmu_prev_pos.ne', Real.log_exp] at h1; linarith
  have hL_mono : v3L (nStar - 1) ≤ v3L nStar :=
    Real.log_le_log (lt_of_lt_of_le (by positivity) hLn) (by exact_mod_cast (by omega : nStar - 1 ≤ nStar))
  have hLbig : 3 / ε ≤ v3L nStar := le_trans (le_max_left _ _) (hM₁ nStar (by omega)).1
  have h1L : 1 / v3L nStar ≤ ε / 3 := by
    rw [div_le_iff₀ hL'pos]; have : 3 ≤ ε * v3L nStar := by rwa [div_le_iff₀ hε, mul_comm] at hLbig
    linarith
  have hprev_div : Real.log (v3Mu (nStar - 1) (p (nStar - 1)) j) / v3L nStar ≤ t + 1 / v3L nStar := by
    by_cases hneg : 0 ≤ Real.log (v3Mu (nStar - 1) (p (nStar - 1)) j)
    · have hdiv := div_le_div_of_nonneg_left hneg hLpos hL_mono
      linarith [hdiv, show 0 ≤ 1 / v3L nStar by positivity]
    · push Not at hneg
      have h1 : Real.log (v3Mu (nStar - 1) (p (nStar - 1)) j) / v3L nStar ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hneg.le hL'pos.le
      linarith [show 0 ≤ 1 / v3L nStar by positivity]
  have h2 : Real.log (v3Mu nStar (p nStar) j) / v3L nStar
      ≤ Real.log (v3Mu (nStar - 1) (p (nStar - 1)) j) / v3L nStar + 1 / v3L nStar := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hlog_step hL'pos.le
  refine ⟨nStar, by omega, ?_⟩
  rw [ha_const nStar hnStar_ge hnStar_le, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **General Discrete Phase-Hitting Lemma:**
For any density sequence `p` satisfying `V3NormHyp p atTop` and `0 ≤ p n - p (n+1) ≤ 2 p n / (n L)`
eventually, and ANY target sequence `x : ℕ → ℝ` with `∀ k, 0 < x k ∧ x k < 1` and `x → x₀`,
there exists a strictly increasing subsequence `φ : ℕ → ℕ` such that
`log (v3Mu (φ k) (p (φ k)) (v3ACut (φ k) (p (φ k)))) / v3L (φ k) → x₀`. -/
theorem exists_phase_hitting_subseq {p : ℕ → ℝ}
    (hN : V3NormHyp p atTop)
    (hdec : ∀ᶠ n : ℕ in atTop, p (n + 1) ≤ p n)
    (hstep : ∀ᶠ n : ℕ in atTop, p n - p (n + 1) ≤ 2 * p n / ((n : ℝ) * v3L n))
    {x : ℕ → ℝ} {x₀ : ℝ} (hx0 : ∀ k, 0 < x k ∧ x k < 1) (hx_lim : Tendsto x atTop (𝓝 x₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => Real.log (v3Mu (φ k) (p (φ k)) (v3ACut (φ k) (p (φ k)))) / v3L (φ k))
        atTop (𝓝 x₀) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hN.and (hdec.and hstep))
  let step : ℕ → ℕ → ℕ := fun k prev =>
    (exists_phase_hit_one hN₀ prev (hx0 k).1 (hx0 k).2 (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))).choose
  let φ : ℕ → ℕ := Nat.rec (step 0 0) (fun k prev => step (k + 1) prev)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    (exists_phase_hit_one hN₀ (φ k) (hx0 (k + 1)).1 (hx0 (k + 1)).2 (by positivity)).choose_spec.1
  have hφ_err : ∀ k : ℕ,
      |Real.log (v3Mu (φ k) (p (φ k)) (v3ACut (φ k) (p (φ k)))) / v3L (φ k) - x k| ≤ 1 / ((k : ℝ) + 1) := by
    intro k; cases k with
    | zero => exact (exists_phase_hit_one hN₀ 0 (hx0 0).1 (hx0 0).2 (by positivity)).choose_spec.2
    | succ k => exact (exists_phase_hit_one hN₀ (φ k) (hx0 (k + 1)).1 (hx0 (k + 1)).2 (by positivity)).choose_spec.2
  refine ⟨φ, hφ_mono, ?_⟩
  have hzero : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hdiff : Tendsto (fun k => Real.log (v3Mu (φ k) (p (φ k)) (v3ACut (φ k) (p (φ k)))) / v3L (φ k) - x k)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact hφ_err k) hzero
  simpa using hdiff.add hx_lim

/-! ### Part 4: Verification of `V3NormHyp` and step bounds for `c / ln n` and `(ln n)^{-γ}` -/

private lemma eventually_100_L4_le_n : ∀ᶠ n : ℕ in atTop, 100 * (v3L n) ^ 4 ≤ (n : ℝ) := by
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun x : ℝ => x ^ 4 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
  filter_upwards [(h1.comp hLtop).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
    eventually_gt_atTop 0] with n h2 h3
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h3
  have h4 : (v3L n) ^ 4 * Real.exp (-v3L n) < 1 / 100 := h2
  have h5 : Real.exp (-v3L n) = 1 / (n : ℝ) := by unfold v3L; rw [Real.exp_neg, Real.exp_log hnp, one_div]
  rw [h5, mul_one_div, div_lt_iff₀ hnp] at h4; linarith

private lemma log_ratio_facts (c : ℝ) (hc4 : 4 < c) :
    let p : ℕ → ℝ := fun n => c / Real.log (n : ℝ)
    V3NormHyp p atTop ∧
    (∀ᶠ n : ℕ in atTop, p (n + 1) ≤ p n) ∧
    (∀ᶠ n : ℕ in atTop, p n - p (n + 1) ≤ 2 * p n / ((n : ℝ) * v3L n)) ∧
    Tendsto (fun n => 2 * v3H (p n) / v3L n) atTop (𝓝 (2 / c)) := by
  intro p
  have hc0 : 0 < c := by linarith
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hH_lim : Tendsto (fun n => 2 * v3H (p n) / v3L n) atTop (𝓝 (2 / c)) := by
    have hp0_lim : Tendsto p atTop (𝓝 0) := tendsto_const_nhds.div_atTop hLtop
    have hlo : Tendsto (fun n => (2 / c) / (1 + p n)) atTop (𝓝 (2 / c)) := by
      have h1 := (tendsto_const_nhds (x := (2 / c : ℝ))).div (hp0_lim.const_add 1) (by norm_num)
      simpa [Pi.div_def] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hLtop.eventually_ge_atTop (max 10 (2 * c))] with n hL
      have hLpos : 0 < v3L n := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hL)
      have hp_pos : 0 < p n := div_pos hc0 hLpos
      have hp_le : p n ≤ 1 / 2 := by
        dsimp only [p]; change c / v3L n ≤ 1 / 2; rw [div_le_iff₀ hLpos]
        linarith [le_trans (le_max_right _ _) hL]
      have hq_pos := v3q_pos hp_pos (by linarith)
      have hq_ub := v3q_le_p_add_sq hp_pos.le hp_le
      have h1 : 1 / (p n * (1 + p n)) ≤ v3H (p n) := by
        unfold v3H; exact one_div_le_one_div_of_le hq_pos (by nlinarith)
      have h2 : (2 / c) / (1 + p n) = 2 * (1 / (p n * (1 + p n))) / v3L n := by
        have hLne : Real.log (n : ℝ) ≠ 0 := hLpos.ne'
        dsimp only [p]; unfold v3L
        field_simp [hc0.ne', hLne, (show (1 : ℝ) + c / Real.log (n : ℝ) ≠ 0 by positivity)]
      rw [h2]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hLpos.le
    · filter_upwards [hLtop.eventually_ge_atTop (max 10 (2 * c))] with n hL
      have hLpos : 0 < v3L n := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hL)
      have hp_pos : 0 < p n := div_pos hc0 hLpos
      have hp_le : p n ≤ 1 / 2 := by
        dsimp only [p]; change c / v3L n ≤ 1 / 2; rw [div_le_iff₀ hLpos]
        linarith [le_trans (le_max_right _ _) hL]
      have hq_lb := v3q_ge_p (p := p n) (by linarith)
      have h1 : v3H (p n) ≤ 1 / p n := by unfold v3H; exact one_div_le_one_div_of_le hp_pos hq_lb
      have h2 : 2 * (1 / p n) / v3L n = 2 / c := by
        have hLne : Real.log (n : ℝ) ≠ 0 := hLpos.ne'
        dsimp only [p]; unfold v3L; field_simp [hc0.ne', hLne]
      calc 2 * v3H (p n) / v3L n ≤ 2 * (1 / p n) / v3L n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hLpos.le
        _ = 2 / c := h2
  refine ⟨?_, ?_, ?_, hH_lim⟩
  · filter_upwards [hLtop.eventually_ge_atTop (max (10 ^ 4) (2 * c)), eventually_100_L4_le_n,
      tendsto_logL_div_L_atTop.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (400 * c) by positivity)),
      hH_lim.eventually (Ioo_mem_nhds (show 1 / c < 2 / c by exact div_lt_div_of_pos_right (by norm_num) hc0)
        (show 2 / c < 1 by rw [div_lt_one hc0]; linarith))] with n hL hLn hll hH
    have hL4 : (10 ^ 4 : ℝ) ≤ v3L n := le_trans (le_max_left _ _) hL
    have hLpos : 0 < v3L n := by linarith
    have hp_pos : 0 < p n := div_pos hc0 hLpos
    have hp_le : p n ≤ 1 / 2 := by
      dsimp only [p]; change c / v3L n ≤ 1 / 2; rw [div_le_iff₀ hLpos]
      linarith [le_trans (le_max_right _ _) hL]
    refine ⟨hL4, hp_pos, hp_le, ?_, ?_, hLn⟩
    · have h1 := (div_lt_iff₀ hLpos).mp hll
      have h2 := (lt_div_iff₀ hLpos).mp hH.1
      have h3 : 100 * Real.log (v3L n) < (1 / (4 * c)) * v3L n := by
        have := mul_lt_mul_of_pos_left h1 (by norm_num : (0 : ℝ) < 100)
        linarith [show (100 : ℝ) * (1 / (400 * c) * v3L n) = (1 / (4 * c)) * v3L n by ring]
      have h4 : (1 / (2 * c)) * v3L n < v3H (p n) := by
        linarith [show (1 / c) * v3L n = 2 * ((1 / (2 * c)) * v3L n) by ring]
      have h5 : (1 / (4 * c)) * v3L n ≤ (1 / (2 * c)) * v3L n := by
        have : 1 / (4 * c) ≤ 1 / (2 * c) := one_div_le_one_div_of_le (by positivity) (by linarith)
        nlinarith
      linarith
    · have h2 := (div_lt_iff₀ hLpos).mp hH.2; linarith
  · filter_upwards [hLtop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hL hn
    have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
      have := (v3L_step_le hn).1; unfold v3L at this; linarith
    exact div_le_div_of_nonneg_left hc0.le hL hle
  · filter_upwards [hLtop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hL hn
    have hst := v3L_step_le hn
    have hL' : 0 < v3L (n + 1) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have heq : p n - p (n + 1) = c * (v3L (n + 1) - v3L n) / (v3L n * v3L (n + 1)) := by
      have hLne : Real.log (n : ℝ) ≠ 0 := hL.ne'
      have hL'ne : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 := hL'.ne'
      dsimp only [p]; unfold v3L; field_simp [hLne, hL'ne]
    rw [heq]
    have h1 : c * (v3L (n + 1) - v3L n) / (v3L n * v3L (n + 1))
        ≤ c * (1 / (n : ℝ)) / (v3L n * v3L n) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hst.2 hc0.le) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hL.le)
    have h2 : c * (1 / (n : ℝ)) / (v3L n * v3L n) = p n / ((n : ℝ) * v3L n) := by
      dsimp only [p]; unfold v3L; field_simp [hL.ne', hn_pos.ne']
    have h3 : p n / ((n : ℝ) * v3L n) ≤ 2 * p n / ((n : ℝ) * v3L n) := by
      have : 0 ≤ p n := div_nonneg hc0.le hL.le
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith

private lemma rpow_log_facts (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let p : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ (-γ)
    V3NormHyp p atTop ∧
    (∀ᶠ n : ℕ in atTop, p (n + 1) ≤ p n) ∧
    (∀ᶠ n : ℕ in atTop, p n - p (n + 1) ≤ 2 * p n / ((n : ℝ) * v3L n)) ∧
    Tendsto (fun n => 2 * v3H (p n) / v3L n) atTop (𝓝 0) := by
  intro p
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp0_lim : Tendsto p atTop (𝓝 0) := (tendsto_rpow_neg_atTop hγ0).comp hLtop
  have hlogL_div_Lγ : Tendsto (fun n => Real.log (v3L n) / (v3L n) ^ γ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hγ0).tendsto_div_nhds_zero.comp hLtop
  have hLγ_div_L : Tendsto (fun n => (v3L n) ^ γ / v3L n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(1 - γ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by linarith)
    refine (h1.comp hLtop).congr' ?_
    filter_upwards [hLtop.eventually_gt_atTop 0] with n hL
    dsimp only [Function.comp_apply]
    rw [show -(1 - γ) = γ - 1 by ring, Real.rpow_sub hL, Real.rpow_one]
  have hH_lim : Tendsto (fun n => 2 * v3H (p n) / v3L n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hLγ_div_L.const_mul 2) ?_ ?_
    · filter_upwards [hLtop.eventually_gt_atTop 1, hp0_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hL hp
      have hLpos : 0 < Real.log (n : ℝ) := by unfold v3L at hL; linarith
      have hp0 : 0 < p n := Real.rpow_pos_of_pos hLpos _
      have hH0 : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
      positivity
    · filter_upwards [hLtop.eventually_gt_atTop 1, hp0_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hL hp
      have hLpos : 0 < v3L n := by linarith
      have hLpos' : 0 < Real.log (n : ℝ) := hLpos
      have hp0 : 0 < p n := Real.rpow_pos_of_pos hLpos' _
      have h1 : v3H (p n) ≤ 1 / p n := by unfold v3H; exact one_div_le_one_div_of_le hp0 (v3q_ge_p (by linarith))
      have h2 : 1 / p n = (v3L n) ^ γ := by
        dsimp only [p]; unfold v3L; rw [one_div, Real.rpow_neg hLpos'.le, inv_inv]
      rw [h2] at h1
      calc 2 * v3H (p n) / v3L n ≤ 2 * (v3L n) ^ γ / v3L n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hLpos.le
        _ = 2 * ((v3L n) ^ γ / v3L n) := by ring
  refine ⟨?_, ?_, ?_, hH_lim⟩
  · filter_upwards [hLtop.eventually_ge_atTop (10 ^ 4), eventually_100_L4_le_n,
      hp0_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hlogL_div_Lγ.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 300)),
      hH_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hL hLn hp hll hH
    have hLpos : 0 < v3L n := by linarith
    have hLpos' : 0 < Real.log (n : ℝ) := hLpos
    have hp0 : 0 < p n := Real.rpow_pos_of_pos hLpos' _
    refine ⟨hL, hp0, hp.le, ?_, ?_, hLn⟩
    · have hq_pos := v3q_pos hp0 (by linarith)
      have hq_ub := v3q_le_p_add_sq hp0.le hp.le
      have hH_ge : (1 / 2 : ℝ) * (v3L n) ^ γ ≤ v3H (p n) := by
        have h1 : 1 / (2 * p n) ≤ v3H (p n) := by unfold v3H; exact one_div_le_one_div_of_le hq_pos (by nlinarith)
        have h2 : 1 / (2 * p n) = (1 / 2 : ℝ) * (v3L n) ^ γ := by
          dsimp only [p]; unfold v3L; rw [one_div, mul_inv, Real.rpow_neg hLpos'.le, inv_inv, one_div]
        linarith
      have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hLpos _)).mp hll
      have hLγ_pos : 0 < (v3L n) ^ γ := Real.rpow_pos_of_pos hLpos _
      linarith
    · have h1 := (div_lt_iff₀ hLpos).mp hH; linarith
  · filter_upwards [hLtop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hL hn
    have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
      have := (v3L_step_le hn).1; unfold v3L at this; linarith
    exact Real.rpow_le_rpow_of_nonpos hL hle (by linarith)
  · filter_upwards [hLtop.eventually_ge_atTop 10, eventually_ge_atTop 1] with n hL hn
    have hLpos : 0 < v3L n := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hst := v3L_step_le hn
    set δ := (v3L (n + 1) - v3L n) / v3L n
    have hδ0 : 0 ≤ δ := div_nonneg hst.1 hLpos.le
    have hratio : v3L n * (1 + δ) = v3L (n + 1) := by dsimp only [δ]; field_simp [hLpos.ne']; ring
    have hpow : p (n + 1) = p n * (1 + δ) ^ (-γ) := by
      dsimp only [p]; change (v3L (n + 1)) ^ (-γ) = (v3L n) ^ (-γ) * (1 + δ) ^ (-γ)
      rw [← Real.mul_rpow hLpos.le (by linarith), hratio]
    have hbern : 1 - δ ≤ (1 + δ) ^ (-γ) := by
      have h1 : (1 + δ) ^ γ ≤ 1 + δ := by
        calc (1 + δ) ^ γ ≤ (1 + δ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hγ1.le
          _ = 1 + δ := Real.rpow_one _
      have h2 : (1 + δ)⁻¹ ≤ (1 + δ) ^ (-γ) := by
        rw [Real.rpow_neg (by linarith)]; exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) h1
      have h3 : 1 - δ ≤ (1 + δ)⁻¹ := by
        have hpos : 0 < 1 + δ := by linarith
        have hmul : (1 - δ) * (1 + δ) ≤ 1 := by nlinarith [sq_nonneg δ]
        exact (le_div_iff₀ hpos).mpr (by linarith) |>.trans_eq (one_div _)
      exact h3.trans h2
    have hp_pos : 0 < p n := Real.rpow_pos_of_pos hLpos _
    have hdiff : p n - p (n + 1) ≤ p n * δ := by rw [hpow]; nlinarith
    have hδ_ub : δ ≤ 1 / ((n : ℝ) * v3L n) := by
      dsimp only [δ]; rw [div_le_div_iff₀ hLpos (by positivity)]
      have h1 : (v3L (n + 1) - v3L n) * (n : ℝ) ≤ 1 := (le_div_iff₀ hn_pos).mp hst.2
      have h2 := mul_le_mul_of_nonneg_right h1 hLpos.le
      linarith [show (v3L (n + 1) - v3L n) * ((n : ℝ) * v3L n) = (v3L (n + 1) - v3L n) * (n : ℝ) * v3L n by ring]
    calc p n - p (n + 1) ≤ p n * δ := hdiff
      _ ≤ p n * (1 / ((n : ℝ) * v3L n)) := mul_le_mul_of_nonneg_left hδ_ub hp_pos.le
      _ ≤ 2 * p n / ((n : ℝ) * v3L n) := by
          rw [show p n * (1 / ((n : ℝ) * v3L n)) = p n / ((n : ℝ) * v3L n) by ring]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! ### Part 5: Theorem 1.7(a) — Attainment of Both Extreme Exponents -/

private lemma exp_neg40_le_ten_neg15 : Real.exp (-40) ≤ (10 : ℝ) ^ (-15 : ℤ) := by
  rw [zpow_neg, Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h40 : (Real.exp 1) ^ 40 = Real.exp 40 := by rw [← Real.exp_natCast_mul]; norm_num
  calc (10 : ℝ) ^ (15 : ℤ) ≤ (2.71 : ℝ) ^ 40 := by norm_num
    _ ≤ (Real.exp 1) ^ 40 := pow_le_pow_left₀ (by norm_num) he.le 40
    _ = Real.exp 40 := h40

/-- **Theorem 1.7(a), attainment of both extreme exponents for `p(n) = c / ln n` (`c > 4`).** -/
theorem main_thm_1_7a_exponents_log {c : ℝ} (hc4 : 4 < c) :
    let p : ℕ → ℝ := fun n => c / Real.log (n : ℝ)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 4 - 1 / c - ε) ≤ v3TwoLayerSigma n (p n) ∧
      v3TwoLayerSigma n (p n) ≤ (n : ℝ) ^ (1 / 2 - 1 / c + ε)) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => Real.log (v3TwoLayerSigma (φ k) (p (φ k))) / Real.log (φ k : ℝ))
        atTop (𝓝 (1 / 2 - 1 / c))) ∧
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k => Real.log (v3TwoLayerSigma (ψ k) (p (ψ k))) / Real.log (ψ k : ℝ))
        atTop (𝓝 (1 / 4 - 1 / c))) := by
  intro p
  obtain ⟨hN, hdec, hstep, hHlim⟩ := log_ratio_facts c hc4
  have hc0 : 0 < c := by linarith
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    have hH_div : Tendsto (fun n => v3H (p n) / v3L n) atTop (𝓝 (1 / c)) := by
      have := hHlim.div_const 2; rw [show 2 / c / 2 = 1 / c by ring] at this
      exact this.congr fun n => by ring
    have h1c_lt : 1 / c < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hc4
    filter_upwards [hN,
      hH_div.eventually (Ioo_mem_nhds (show 1 / c - ε / 2 < 1 / c by linarith)
        (show 1 / c < 1 / c + ε / 2 by linarith)),
      hH_div.eventually (Iio_mem_nhds (show 1 / c < (1 / c + 1 / 4) / 2 by linarith)),
      tendsto_logL_div_L_atTop.eventually (Iio_mem_nhds (show (0 : ℝ) < min (ε / 100) ((1 / 4 - 1 / c) / 10) by
        exact lt_min (by positivity) (by linarith))),
      hLtop.eventually_ge_atTop (max (10 ^ 4) (200 / ε))] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩ hHε hHmid hll hLbig
    have hLpos : 0 < v3L n := by linarith
    have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
    have hbd := v3TwoLayerSigma_bounds hL hp0 hp1 hHlo hHhi hLn
    have hL_ge : 200 / ε ≤ v3L n := le_trans (le_max_right _ _) hLbig
    have hH1 : 1 ≤ v3H (p n) := (v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi).1
    have hll_eps : Real.log (v3L n) / v3L n < ε / 100 := lt_of_lt_of_le hll (min_le_left _ _)
    have hll_gap : Real.log (v3L n) / v3L n < (1 / 4 - 1 / c) / 10 := lt_of_lt_of_le hll (min_le_right _ _)
    have hHleL : v3H (p n) ≤ v3L n := by
      have h1 := (div_lt_iff₀ hLpos).mp hHmid; nlinarith
    constructor
    · have hcond : v3H (p n) * (v3L n) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * v3H (p n)) := by
        have h2H : 2 * v3H (p n) ≤ (1 / c + 1 / 4) * v3L n := by
          have h1 := (div_lt_iff₀ hLpos).mp hHmid; linarith
        have h1 : (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * v3H (p n)) = Real.exp (v3L n / 2 - 2 * v3H (p n)) := by
          rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]; congr 1; unfold v3L; ring
        have h2 : v3H (p n) * (v3L n) ^ (1 / 2 : ℝ) ≤ (v3L n) ^ 2 := by
          have hs : (v3L n) ^ (1 / 2 : ℝ) ≤ v3L n :=
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
          nlinarith
        rw [h1]
        have h3 : (v3L n) ^ 2 = Real.exp (2 * Real.log (v3L n)) := by simpa using (exp_nat_mul_log hLpos 2).symm
        refine h2.trans (h3 ▸ Real.exp_le_exp.mpr ?_)
        have h4 := (div_lt_iff₀ hLpos).mp hll_gap
        have h5 : (1 / 4 - 1 / c) * v3L n ≤ v3L n / 2 - 2 * v3H (p n) := by linarith
        nlinarith
      refine le_trans ?_ (hbd.2 hcond)
      rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos]
      have hden : (v3H (p n)) ^ (3 / 2 : ℝ) * (v3L n) ^ (9 / 4 : ℝ) ≤ (v3L n) ^ (4 : ℝ) := by
        have h1 : (v3H (p n)) ^ (3 / 2 : ℝ) ≤ (v3L n) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hHpos.le hHleL (by norm_num)
        calc (v3H (p n)) ^ (3 / 2 : ℝ) * (v3L n) ^ (9 / 4 : ℝ)
            ≤ (v3L n) ^ (3 / 2 : ℝ) * (v3L n) ^ (9 / 4 : ℝ) := by gcongr
          _ = (v3L n) ^ ((3 / 2 : ℝ) + (9 / 4 : ℝ)) := (Real.rpow_add hLpos _ _).symm
          _ ≤ (v3L n) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hden_eq : (v3L n) ^ (4 : ℝ) = Real.exp (4 * Real.log (v3L n)) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
      have hstep1 : Real.exp (-40) * Real.exp (Real.log (n : ℝ) * (1 / 4 : ℝ)) * Real.exp (-v3H (p n)) / (v3L n) ^ (4 : ℝ)
          ≤ (10 : ℝ) ^ (-15 : ℤ) * Real.exp (Real.log (n : ℝ) * (1 / 4 : ℝ)) * Real.exp (-v3H (p n))
            / ((v3H (p n)) ^ (3 / 2 : ℝ) * (v3L n) ^ (9 / 4 : ℝ)) :=
        div_le_div₀ (by positivity) (by gcongr; exact exp_neg40_le_ten_neg15) (by positivity) hden
      refine le_trans ?_ hstep1
      rw [hden_eq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
      change v3L n * (1 / 4 - 1 / c - ε) ≤ _
      have hHhi' := (div_lt_iff₀ hLpos).mp hHε.2
      have hll4 : 4 * Real.log (v3L n) < (ε / 25) * v3L n := by linarith [(div_lt_iff₀ hLpos).mp hll_eps]
      have h40 : 40 ≤ (ε / 5) * v3L n := by
        have : 200 ≤ ε * v3L n := by rwa [div_le_iff₀ hε, mul_comm] at hL_ge
        linarith
      change _ ≤ -40 + v3L n * (1 / 4 : ℝ) + -v3H (p n) - 4 * Real.log (v3L n)
      linarith
    · refine hbd.1.trans ?_
      have hden : 1 ≤ (v3H (p n)) ^ (7 / 4 : ℝ) * (v3L n) ^ (5 / 2 : ℝ) := by
        have h1 : 1 ≤ (v3H (p n)) ^ (7 / 4 : ℝ) := Real.one_le_rpow hH1 (by norm_num)
        have h2 : 1 ≤ (v3L n) ^ (5 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith
      refine (div_le_self (by positivity) hden).trans ?_
      rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos]
      have h104 : (10 ^ 4 : ℝ) ≤ Real.exp 10 := by
        have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h10]; calc (10 ^ 4 : ℝ) ≤ (2.71 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he.le 10
      calc 10 ^ 4 * Real.exp (Real.log (n : ℝ) * (1 / 2 : ℝ)) * Real.exp (-v3H (p n))
          ≤ Real.exp 10 * Real.exp (Real.log (n : ℝ) * (1 / 2 : ℝ)) * Real.exp (-v3H (p n)) := by gcongr
        _ = Real.exp (10 + v3L n / 2 - v3H (p n)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold v3L; ring
        _ ≤ Real.exp (Real.log (n : ℝ) * (1 / 2 - 1 / c + ε)) := by
            refine Real.exp_le_exp.mpr ?_
            change 10 + v3L n / 2 - v3H (p n) ≤ v3L n * (1 / 2 - 1 / c + ε)
            have hHlo' := (lt_div_iff₀ hLpos).mp hHε.1
            have h10 : 10 ≤ (ε / 2) * v3L n := by
              have : 200 ≤ ε * v3L n := by rwa [div_le_iff₀ hε, mul_comm] at hL_ge
              linarith
            linarith
  · have hx_in : 0 < 1 - 2 / c ∧ 1 - 2 / c < 1 := by
      have : 2 / c < 1 / 2 := by rw [div_lt_iff₀ hc0]; linarith
      exact ⟨by linarith, by linarith [div_pos zero_lt_two hc0]⟩
    obtain ⟨φ, hφ, hph⟩ := exists_phase_hitting_subseq hN hdec hstep
      (x := fun _ => 1 - 2 / c) (fun _ => hx_in) tendsto_const_nhds
    refine ⟨φ, hφ, ?_⟩
    have hlim := v3_log_sigmaTot_div_L_tendsto hφ.tendsto_atTop (hφ.tendsto_atTop.eventually hN)
      (tendsto_map'_iff.mpr hph) (hHlim.comp hφ.tendsto_atTop)
    have hval : max (min (1 - 2 / c) (2 - 2 * (2 / c) - (1 - 2 / c)))
        (1 - 2 * (2 / c) - (1 - 2 / c)) / 2 = 1 / 2 - 1 / c := by
      rw [show 2 - 2 * (2 / c) - (1 - 2 / c) = 1 - 2 / c by ring, min_self,
        show 1 - 2 * (2 / c) - (1 - 2 / c) = -(2 / c) by ring,
        max_eq_left (by linarith [hx_in.1, div_pos zero_lt_two hc0])]; ring
    rw [hval] at hlim; exact tendsto_map'_iff.mp hlim
  · have hx_in : 0 < 1 / 2 - 2 / c ∧ 1 / 2 - 2 / c < 1 := by
      have : 2 / c < 1 / 2 := by rw [div_lt_iff₀ hc0]; linarith
      exact ⟨by linarith, by linarith [div_pos zero_lt_two hc0]⟩
    obtain ⟨ψ, hψ, hph⟩ := exists_phase_hitting_subseq hN hdec hstep
      (x := fun _ => 1 / 2 - 2 / c) (fun _ => hx_in) tendsto_const_nhds
    refine ⟨ψ, hψ, ?_⟩
    have hlim := v3_log_sigmaTot_div_L_tendsto hψ.tendsto_atTop (hψ.tendsto_atTop.eventually hN)
      (tendsto_map'_iff.mpr hph) (hHlim.comp hψ.tendsto_atTop)
    have hval : max (min (1 / 2 - 2 / c) (2 - 2 * (2 / c) - (1 / 2 - 2 / c)))
        (1 - 2 * (2 / c) - (1 / 2 - 2 / c)) / 2 = 1 / 4 - 1 / c := by
      rw [show 2 - 2 * (2 / c) - (1 / 2 - 2 / c) = 3 / 2 - 2 / c by ring, min_eq_left (by linarith),
        show 1 - 2 * (2 / c) - (1 / 2 - 2 / c) = 1 / 2 - 2 / c by ring, max_self]; ring
    rw [hval] at hlim; exact tendsto_map'_iff.mp hlim

/-- **Theorem 1.7(a), attainment of both extreme exponents for `p(n) = (ln n)^{-γ}` (`0 < γ < 1`).** -/
theorem main_thm_1_7a_exponents_rpow {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let p : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ (-γ)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 4 - ε) ≤ v3TwoLayerSigma n (p n) ∧
      v3TwoLayerSigma n (p n) ≤ (n : ℝ) ^ (1 / 2 + ε)) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => Real.log (v3TwoLayerSigma (φ k) (p (φ k))) / Real.log (φ k : ℝ))
        atTop (𝓝 (1 / 2))) ∧
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k => Real.log (v3TwoLayerSigma (ψ k) (p (ψ k))) / Real.log (ψ k : ℝ))
        atTop (𝓝 (1 / 4))) := by
  intro p
  obtain ⟨hN, hdec, hstep, hHlim⟩ := rpow_log_facts γ hγ0 hγ1
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    have hH_div : Tendsto (fun n => v3H (p n) / v3L n) atTop (𝓝 0) := by
      have := hHlim.div_const 2; rw [zero_div] at this
      exact this.congr fun n => by ring
    filter_upwards [hN,
      hH_div.eventually (Iio_mem_nhds (show (0 : ℝ) < min (ε / 2) (1 / 8) by positivity)),
      tendsto_logL_div_L_atTop.eventually (Iio_mem_nhds (show (0 : ℝ) < min (ε / 100) (1 / 40) by positivity)),
      hLtop.eventually_ge_atTop (max (10 ^ 4) (200 / ε))] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩ hHsm hll hLbig
    have hLpos : 0 < v3L n := by linarith
    have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
    have hbd := v3TwoLayerSigma_bounds hL hp0 hp1 hHlo hHhi hLn
    have hL_ge : 200 / ε ≤ v3L n := le_trans (le_max_right _ _) hLbig
    have hH1 : 1 ≤ v3H (p n) := (v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi).1
    have hH_eps : v3H (p n) / v3L n < ε / 2 := lt_of_lt_of_le hHsm (min_le_left _ _)
    have hH_8 : v3H (p n) / v3L n < 1 / 8 := lt_of_lt_of_le hHsm (min_le_right _ _)
    have hll_eps : Real.log (v3L n) / v3L n < ε / 100 := lt_of_lt_of_le hll (min_le_left _ _)
    have hll_40 : Real.log (v3L n) / v3L n < 1 / 40 := lt_of_lt_of_le hll (min_le_right _ _)
    have hHleL : v3H (p n) ≤ v3L n := by linarith [(div_lt_iff₀ hLpos).mp hH_8]
    constructor
    · have hcond : v3H (p n) * (v3L n) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * v3H (p n)) := by
        have h2H : 2 * v3H (p n) ≤ (1 / 4 : ℝ) * v3L n := by linarith [(div_lt_iff₀ hLpos).mp hH_8]
        have h1 : (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * v3H (p n)) = Real.exp (v3L n / 2 - 2 * v3H (p n)) := by
          rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]; congr 1; unfold v3L; ring
        have h2 : v3H (p n) * (v3L n) ^ (1 / 2 : ℝ) ≤ (v3L n) ^ 2 := by
          have hs : (v3L n) ^ (1 / 2 : ℝ) ≤ v3L n :=
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
          nlinarith
        rw [h1]
        have h3 : (v3L n) ^ 2 = Real.exp (2 * Real.log (v3L n)) := by simpa using (exp_nat_mul_log hLpos 2).symm
        refine h2.trans (h3 ▸ Real.exp_le_exp.mpr ?_)
        linarith [(div_lt_iff₀ hLpos).mp hll_40]
      refine le_trans ?_ (hbd.2 hcond)
      rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos]
      have hden : (v3H (p n)) ^ (3 / 2 : ℝ) * (v3L n) ^ (9 / 4 : ℝ) ≤ (v3L n) ^ (4 : ℝ) := by
        have h1 : (v3H (p n)) ^ (3 / 2 : ℝ) ≤ (v3L n) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hHpos.le hHleL (by norm_num)
        calc (v3H (p n)) ^ (3 / 2 : ℝ) * (v3L n) ^ (9 / 4 : ℝ)
            ≤ (v3L n) ^ (3 / 2 : ℝ) * (v3L n) ^ (9 / 4 : ℝ) := by gcongr
          _ = (v3L n) ^ ((3 / 2 : ℝ) + (9 / 4 : ℝ)) := (Real.rpow_add hLpos _ _).symm
          _ ≤ (v3L n) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hden_eq : (v3L n) ^ (4 : ℝ) = Real.exp (4 * Real.log (v3L n)) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
      have hstep1 : Real.exp (-40) * Real.exp (Real.log (n : ℝ) * (1 / 4 : ℝ)) * Real.exp (-v3H (p n)) / (v3L n) ^ (4 : ℝ)
          ≤ (10 : ℝ) ^ (-15 : ℤ) * Real.exp (Real.log (n : ℝ) * (1 / 4 : ℝ)) * Real.exp (-v3H (p n))
            / ((v3H (p n)) ^ (3 / 2 : ℝ) * (v3L n) ^ (9 / 4 : ℝ)) :=
        div_le_div₀ (by positivity) (by gcongr; exact exp_neg40_le_ten_neg15) (by positivity) hden
      refine le_trans ?_ hstep1
      rw [hden_eq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
      change v3L n * (1 / 4 - ε) ≤ -40 + v3L n * (1 / 4 : ℝ) + -v3H (p n) - 4 * Real.log (v3L n)
      have hHhi' := (div_lt_iff₀ hLpos).mp hH_eps
      have hll4 : 4 * Real.log (v3L n) < (ε / 25) * v3L n := by linarith [(div_lt_iff₀ hLpos).mp hll_eps]
      have h40 : 40 ≤ (ε / 5) * v3L n := by
        have : 200 ≤ ε * v3L n := by rwa [div_le_iff₀ hε, mul_comm] at hL_ge
        linarith
      linarith
    · refine hbd.1.trans ?_
      have hden : 1 ≤ (v3H (p n)) ^ (7 / 4 : ℝ) * (v3L n) ^ (5 / 2 : ℝ) := by
        have h1 : 1 ≤ (v3H (p n)) ^ (7 / 4 : ℝ) := Real.one_le_rpow hH1 (by norm_num)
        have h2 : 1 ≤ (v3L n) ^ (5 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith
      refine (div_le_self (by positivity) hden).trans ?_
      rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos]
      have h104 : (10 ^ 4 : ℝ) ≤ Real.exp 10 := by
        have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h10]; calc (10 ^ 4 : ℝ) ≤ (2.71 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he.le 10
      calc 10 ^ 4 * Real.exp (Real.log (n : ℝ) * (1 / 2 : ℝ)) * Real.exp (-v3H (p n))
          ≤ Real.exp 10 * Real.exp (Real.log (n : ℝ) * (1 / 2 : ℝ)) * Real.exp (-v3H (p n)) := by gcongr
        _ = Real.exp (10 + v3L n / 2 - v3H (p n)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold v3L; ring
        _ ≤ Real.exp (Real.log (n : ℝ) * (1 / 2 + ε)) := by
            refine Real.exp_le_exp.mpr ?_
            change 10 + v3L n / 2 - v3H (p n) ≤ v3L n * (1 / 2 + ε)
            have h10 : 10 ≤ (ε / 2) * v3L n := by
              have : 200 ≤ ε * v3L n := by rwa [div_le_iff₀ hε, mul_comm] at hL_ge
              linarith
            linarith
  · let xSeq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hx_in : ∀ k : ℕ, 0 < xSeq k ∧ xSeq k < 1 := by
      intro k; dsimp only [xSeq]
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hlt1 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact ⟨by linarith, by linarith [one_div_pos.mpr hpos]⟩
    have hx_lim : Tendsto xSeq atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      simpa [xSeq] using tendsto_const_nhds.sub h0
    obtain ⟨φ, hφ, hph⟩ := exists_phase_hitting_subseq hN hdec hstep hx_in hx_lim
    refine ⟨φ, hφ, ?_⟩
    have hlim := v3_log_sigmaTot_div_L_tendsto hφ.tendsto_atTop (hφ.tendsto_atTop.eventually hN)
      (tendsto_map'_iff.mpr hph) (hHlim.comp hφ.tendsto_atTop)
    have hval : max (min (1 : ℝ) (2 - 2 * 0 - 1)) (1 - 2 * 0 - 1) / 2 = 1 / 2 := by norm_num
    rw [hval] at hlim; exact tendsto_map'_iff.mp hlim
  · obtain ⟨ψ, hψ, hph⟩ := exists_phase_hitting_subseq hN hdec hstep
      (x := fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) tendsto_const_nhds
    refine ⟨ψ, hψ, ?_⟩
    have hlim := v3_log_sigmaTot_div_L_tendsto hψ.tendsto_atTop (hψ.tendsto_atTop.eventually hN)
      (tendsto_map'_iff.mpr hph) (hHlim.comp hψ.tendsto_atTop)
    have hval : max (min (1 / 2 : ℝ) (2 - 2 * 0 - 1 / 2)) (1 - 2 * 0 - 1 / 2) / 2 = 1 / 4 := by norm_num
    rw [hval] at hlim; exact tendsto_map'_iff.mp hlim

end ChiGnpE2E
