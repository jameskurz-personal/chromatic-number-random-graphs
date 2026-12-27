module

public import Mathlib
public import ChiGnpE2E.V3LargeSupplyCenter

/-!
# Large-Supply Saddle Mode, Shared Fixed-Edge Center, and Rounded Profile (Paper 13 v3 §11.4)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Builds directly on `V3LargeSupplyCenter.lean` (`tilted_gaussian_Z_and_mean`,
`v3_log_factorial_stirling`) and `V3Saddle.lean` (`v3SInt_step_k_bounds`, `tilted_legendre_min`,
`exists_v3_rounded_histogram`) to establish:
1. `v3SaddleNu_mode_approx`: exact continuous mode `x_*` for `v3SaddleNu A₀ q s` with
   `|x_* - s| ≤ 16 log L / √H`.
2. `v3_tiltedZ_log_asymp` and `v3_finVariance_tiltedPMF_ge`: sharp `log Z(ν)` asymptotic and
   variance lower bound `H / 120 ≤ finVariance`.
3. `v3_top_pmf_upper_le` and `v3_top_pmf_ratio_v3TProxy`: sharp comparison of `k * π_a(k)` with
   `v3TProxy n p a`.
4. `v3SInt_step_k_asymptotic`, `v3TiltedPot_step_and_center`, and
   `v3UncondPot_sub_R_approx_v3TiltedPot`: proves `v3ZCenter n p ∈ [v3BandLo, v3BandHi]` is the
   unique zero of `v3Pwl (v3TiltedPot n p)` with slope `v3D n p ± 5 L^2`, that
   `|(v3UncondPot n p k - T_k^2 / (2 μ)) - v3TiltedPot n p k| ≤ 5` across the band, and that
   `|n / k - v3S0 n p| ≤ 10 log L / L` whenever `|k - v3ZCenter n p| ≤ L^60`.
5. `exists_v3_large_supply_profile`: explicit integer histogram `m` on `[i_lo, a]` with
   `m a = ⌊k π_a⌋`, exact `(n, k)` totals, exponential moment `(11)` bound `≤ 2`, and
   Stirling/multinomial lower bound `≥ v3SInt a q n k - 50 L^2`.
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators

/-! ### Part 1: Saddle Mode Existence, `log Z(ν)` Asymptotic, and Variance Lower Bound -/

/-- Elementary helper: under `V3LargeSupplyBounds n p`, `Real.log (v3L n) ≤ Real.sqrt (v3H p) / 10`. -/
theorem v3_logL_le_sqrtH_div_10 {n : ℕ} {p : ℝ} (hb : V3LargeSupplyBounds n p) :
    Real.log (v3L n) ≤ Real.sqrt (v3H p) / 10 := by
  set L := v3L n
  set H := v3H p
  have hL : (10 ^ 6 : ℝ) ≤ L := hb.L_ge
  have hL_pos : 0 < L := by linarith only [hL]
  set w := Real.sqrt (Real.sqrt L)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL_pos)
  have hw4 : w ^ 4 = L := by
    have h1' : w ^ 2 = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg L)
    have h2' : (w ^ 2) ^ 2 = L := by rw [h1']; exact Real.sq_sqrt hL_pos.le
    linarith only [h2', show (w ^ 2) ^ 2 = w ^ 4 by ring]
  have hw_ge : (31 : ℝ) ≤ w := by
    by_contra hlt; push Not at hlt
    have hpow : w ^ 4 ≤ 31 ^ 4 := pow_le_pow_left₀ hw_pos.le hlt.le 4
    rw [hw4] at hpow; norm_num at hpow; linarith only [hpow, hL]
  have hlog31 : Real.log 31 ≤ 7 / 2 := by
    have h1 : (31 : ℝ) ≤ Real.exp (7 / 2 : ℝ) := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 2) 8
      norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
    calc Real.log 31 ≤ Real.log (Real.exp (7 / 2 : ℝ)) := Real.log_le_log (by norm_num) h1
      _ = 7 / 2 := Real.log_exp _
  have hlog_w : Real.log w ≤ (7 / 2 : ℝ) + w / 31 - 1 := by
    have h1 : Real.log (w / 31) ≤ w / 31 - 1 := Real.log_le_sub_one_of_pos (div_pos hw_pos (by norm_num))
    rw [Real.log_div hw_pos.ne' (by norm_num)] at h1
    linarith only [h1, hlog31]
  have hL4 : Real.log L = 4 * Real.log w := by
    dsimp only [w]; rw [Real.log_sqrt (Real.sqrt_nonneg L), Real.log_sqrt hL_pos.le]; ring
  have hlogL_half : Real.log L ≤ (1 / 2 : ℝ) * w := by
    have h1 : Real.log L ≤ 10 + (4 / 31 : ℝ) * w := by
      have : 4 * ((7 / 2 : ℝ) + w / 31 - 1) = 10 + (4 / 31 : ℝ) * w := by ring
      linarith only [hL4, hlog_w, this]
    linarith only [h1, hw_ge]
  have h5w_sq : (5 * w) ^ 2 ≤ H := by
    have hw2 : (961 : ℝ) ≤ w ^ 2 := by nlinarith only [hw_ge]
    have h1 : (101 : ℝ) * w ^ 2 ≤ w ^ 4 := by nlinarith only [hw2, sq_nonneg w]
    rw [hw4] at h1
    have h2 : (5 * w) ^ 2 = 25 * w ^ 2 := by ring
    have h3 : (25 : ℝ) * w ^ 2 ≤ L / (401 / 100 : ℝ) := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith only [h1]
    linarith only [h2, h3, hb.H_lo]
  have h5w : 5 * w ≤ Real.sqrt H := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 5 * w)]; exact Real.sqrt_le_sqrt h5w_sq
  linarith only [hlogL_half, h5w]

/-- Exact continuous mode `x_*` for `ν = v3SaddleNu A₀ (v3q p) s` whenever `|s - s₀| ≤ 3`
and `A₀ ∈ {a - 1, a}`:
`log ν = q * (x_* - 1/2) + log (x_* + 1/2)` and `|x_* - s| ≤ 16 * log L / √H`. -/
theorem v3SaddleNu_mode_approx {n A₀ : ℕ} {p s : ℝ}
    (hb : V3LargeSupplyBounds n p)
    (hA₀_lo : v3ACut n p - 1 ≤ A₀) (hA₀_hi : A₀ ≤ v3ACut n p)
    (hs_close : |s - v3S0 n p| ≤ 3) :
    let ν := v3SaddleNu A₀ (v3q p) s
    ∃ xstar : ℝ,
      Real.log ν = v3q p * (xstar - 1 / 2) + Real.log (xstar + 1 / 2)
      ∧ |xstar - s| ≤ 16 * Real.log (v3L n) / Real.sqrt (v3H p) := by
  intro ν
  set L := v3L n
  set q := v3q p
  set H := v3H p
  have hL : (10 ^ 6 : ℝ) ≤ L := hb.L_ge
  have hL_pos : 0 < L := by linarith only [hL]
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hb.q_lo
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hb.H_lo
  have hH_ge : (240000 : ℝ) ≤ H := by linarith only [hb.H_lo, hL]
  have hsqrtH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  have hsqrtH_ge : (480 : ℝ) ≤ Real.sqrt H := by
    rw [show (480 : ℝ) = Real.sqrt (480 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith only [hH_ge])
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL])
  have hlogL_le_sqrtH : Real.log L ≤ Real.sqrt H / 10 := v3_logL_le_sqrtH_div_10 hb
  set δ : ℝ := 17 * Real.log L / Real.sqrt H
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_2 : δ ≤ 2 := by
    dsimp only [δ]; rw [div_le_iff₀ hsqrtH_pos]
    linarith only [hlogL_le_sqrtH, hsqrtH_pos]
  set x_lo : ℝ := s - δ
  set x_hi : ℝ := s + δ
  have hxlo_close : |x_lo - v3S0 n p| ≤ 10 := by
    dsimp only [x_lo]
    have := abs_le.mp hs_close
    exact abs_le.mpr ⟨by linarith only [this.1, hδ_le_2], by linarith only [this.2, hδ_pos]⟩
  have hxhi_close : |x_hi - v3S0 n p| ≤ 10 := by
    dsimp only [x_hi]
    have := abs_le.mp hs_close
    exact abs_le.mpr ⟨by linarith only [this.1, hδ_pos], by linarith only [this.2, hδ_le_2]⟩
  have hs_lo : L ^ 2 / 4 ≤ s := by
    have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
    linarith only [(abs_le.mp hs_close).1, hb.s0_range_lo, this]
  have hs_pos : 0 < s := by nlinarith only [hs_lo, hL]
  have hs_lt_A0 : s < (A₀ : ℝ) := by
    have h1000 : 1 ≤ v3ACut n p := by have := hb.a_nat_lo; omega
    have hA0_r : (v3ACut n p : ℝ) - 1 ≤ (A₀ : ℝ) := by
      have hcast : ((v3ACut n p - 1 : ℕ) : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_lo
      rw [Nat.cast_sub h1000, Nat.cast_one] at hcast; exact hcast
    linarith only [hb.a_lo, hA0_r, (abs_le.mp hs_close).2, hH_ge]
  have hA₀_ge1 : 1 ≤ A₀ := by have := hb.a_nat_lo; omega
  have hν_spec := v3SaddleNu_spec hA₀_ge1 q hs_pos hs_lt_A0
  have hν_pos : 0 < ν := hν_spec.1
  have hν_mean : finMean A₀ (tiltedPMF A₀ ν q) = s := hν_spec.2
  let f : ℝ → ℝ := fun x => q * (x - 1 / 2) + Real.log (x + 1 / 2)
  have hxlo_pos : 0 < x_lo + 1 / 2 := by dsimp only [x_lo]; nlinarith only [hs_lo, hδ_le_2, hL]
  -- Evaluate `tilted_gaussian_Z_and_mean` at `ν_lo = exp (f x_lo)` and `ν_hi = exp (f x_hi)`:
  have hm_lo := (tilted_gaussian_Z_and_mean hb hA₀_lo hA₀_hi (Real.exp_pos (f x_lo)) hxlo_close (Real.log_exp (f x_lo))).2.1
  have hm_hi := (tilted_gaussian_Z_and_mean hb hA₀_lo hA₀_hi (Real.exp_pos (f x_hi)) hxhi_close (Real.log_exp (f x_hi))).2.1
  have h16_lt_δ : 16 * Real.log L / Real.sqrt H < δ := by
    dsimp only [δ]; exact div_lt_div_of_pos_right (by linarith only [hlogL_pos]) hsqrtH_pos
  have hmean_lt_s : finMean A₀ (tiltedPMF A₀ (Real.exp (f x_lo)) q) < s := by
    have h1 : finMean A₀ (tiltedPMF A₀ (Real.exp (f x_lo)) q) - (s - δ) ≤ 16 * Real.log L / Real.sqrt H :=
      (abs_le.mp hm_lo).2
    linarith only [h1, h16_lt_δ]
  have hs_lt_mean : s < finMean A₀ (tiltedPMF A₀ (Real.exp (f x_hi)) q) := by
    have h1 : -(16 * Real.log L / Real.sqrt H) ≤ finMean A₀ (tiltedPMF A₀ (Real.exp (f x_hi)) q) - (s + δ) :=
      (abs_le.mp hm_hi).1
    linarith only [h1, h16_lt_δ]
  -- Strictly increasing mean function `t ↦ finMean A₀ (tiltedPMF A₀ (exp t) q)`:
  have hmean_smono : StrictMono (fun t : ℝ => finMean A₀ (tiltedPMF A₀ (Real.exp t) q)) :=
    strictMono_of_deriv_pos fun t => by
      rw [(hasDerivAt_finMean_tiltedPMF_exp A₀ q t).deriv]
      exact finVariance_tiltedPMF_pos hA₀_ge1 (Real.exp_pos t) q
  have hf_lo_lt : f x_lo < Real.log ν := by
    by_contra hge; push Not at hge
    have h1 := hmean_smono.monotone hge
    rw [Real.exp_log hν_pos, hν_mean] at h1
    linarith only [h1, hmean_lt_s]
  have hlogν_lt_hi : Real.log ν < f x_hi := by
    by_contra hge; push Not at hge
    have h1 := hmean_smono.monotone hge
    rw [Real.exp_log hν_pos, hν_mean] at h1
    linarith only [h1, hs_lt_mean]
  -- Intermediate value theorem for `f` on `[x_lo, x_hi]`:
  have hf_cont : ContinuousOn f (Set.Icc x_lo x_hi) := by
    refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) ?_
    refine ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
    linarith only [hx.1, hxlo_pos]
  have hmem : Real.log ν ∈ Set.Icc (f x_lo) (f x_hi) := ⟨hf_lo_lt.le, hlogν_lt_hi.le⟩
  rcases intermediate_value_Icc (show x_lo ≤ x_hi by dsimp only [x_lo, x_hi]; linarith only [hδ_pos])
      hf_cont hmem with ⟨xstar, hx_mem, hfx⟩
  have hx_close : |xstar - v3S0 n p| ≤ 10 := by
    have h1 := abs_le.mp hs_close
    dsimp only [x_lo, x_hi] at hx_mem
    exact abs_le.mpr ⟨by linarith only [hx_mem.1, h1.1, hδ_le_2], by linarith only [hx_mem.2, h1.2, hδ_le_2]⟩
  have hm_star := (tilted_gaussian_Z_and_mean hb hA₀_lo hA₀_hi hν_pos hx_close hfx.symm).2.1
  rw [hν_mean] at hm_star
  exact ⟨xstar, hfx.symm, by rw [abs_sub_comm]; exact hm_star⟩

/-- Sharp `log Z(ν)` asymptotic around continuous mode `x_*`:
`|log (tiltedZ A₀ ν q) - ((q / 2) * x_*^2 + x_* + (1/2) * log (H / x_*))| ≤ 6`
and
`|(log (tiltedZ A₀ ν q) - x_* * log ν) - (x_* - x_* * log x_* - (q / 2) * x_* * (x_* - 1) + (1/2) * log (H / x_*))| ≤ 6`. -/
theorem v3_tiltedZ_log_asymp {n A₀ : ℕ} {p ν xstar : ℝ}
    (hb : V3LargeSupplyBounds n p)
    (hA₀_lo : v3ACut n p - 1 ≤ A₀) (hA₀_hi : A₀ ≤ v3ACut n p)
    (hν : 0 < ν) (hx_close : |xstar - v3S0 n p| ≤ 10)
    (hmode : Real.log ν = v3q p * (xstar - 1 / 2) + Real.log (xstar + 1 / 2)) :
    let q := v3q p
    let H := v3H p
    |Real.log (tiltedZ A₀ ν q) - ((q / 2) * xstar ^ 2 + xstar + (1 / 2) * Real.log (H / xstar))| ≤ 6
    ∧ |(Real.log (tiltedZ A₀ ν q) - xstar * Real.log ν)
        - (xstar - xstar * Real.log xstar - (q / 2) * xstar * (xstar - 1) + (1 / 2) * Real.log (H / xstar))| ≤ 6 := by
  intro q H
  set L := v3L n
  set α := q + 1 / (xstar + 1 / 2)
  set istar := Nat.floor xstar
  set r₀ := tiltedWeight ν q istar * Real.exp ((α / 2) * ((istar : ℝ) - xstar) ^ 2)
  have hL : (10 ^ 6 : ℝ) ≤ L := hb.L_ge
  have hL_pos : 0 < L := by linarith only [hL]
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hb.q_lo
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hb.H_lo
  have hH_ge : (240000 : ℝ) ≤ H := by linarith only [hb.H_lo, hL]
  have hH_mul_q : H * q = 1 := by dsimp only [H, q, v3H]; exact one_div_mul_cancel hq_pos.ne'
  have hx_lo : L ^ 2 / 4 ≤ xstar := by
    have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
    linarith only [(abs_le.mp hx_close).1, hb.s0_range_lo, this]
  have hx10 : 10 ≤ xstar := by nlinarith only [hx_lo, hL]
  have hx_pos : 0 < xstar := by linarith only [hx10]
  have hx_half_pos : 0 < xstar + 1 / 2 := by linarith only [hx10]
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have histar_le : (istar : ℝ) ≤ xstar := Nat.floor_le hx_pos.le
  have histar_gt : xstar - 1 < (istar : ℝ) := by linarith only [Nat.lt_floor_add_one xstar]
  have histar_ge1 : 1 ≤ istar := Nat.le_floor (by norm_num; linarith only [hx10])
  have histar_pos : (0 : ℝ) < (istar : ℝ) := Nat.cast_pos.mpr histar_ge1
  have hZ_rel := (tilted_gaussian_Z_and_mean hb hA₀_lo hA₀_hi hν hx_close hmode).1
  have hlogL_le : Real.log L ≤ L / 500 := log_le_div_500 hL
  have h50 : 50 * Real.log L / H ≤ 1 / 2 := by
    rw [div_le_iff₀ hH_pos]
    have h1 : 50 * Real.log L ≤ L / 10 := by linarith only [hlogL_le]
    linarith only [h1, hb.H_lo, hL]
  set G_int := Real.sqrt (2 * Real.pi / α)
  have hG_pos : 0 < G_int := Real.sqrt_pos.mpr (by positivity)
  have hr0_pos : 0 < r₀ := mul_pos (tiltedWeight_pos hν q istar) (Real.exp_pos _)
  have hZ_pos : 0 < tiltedZ A₀ ν q := tiltedZ_pos A₀ hν q
  -- `|log(Z / (r₀ * G_int))| ≤ 1`:
  have hlog_Z_rat : |Real.log (tiltedZ A₀ ν q) - (Real.log r₀ + Real.log G_int)| ≤ 1 := by
    have hr := abs_le.mp hZ_rel
    have hlo : (1 / 2 : ℝ) ≤ tiltedZ A₀ ν q / (r₀ * G_int) := by linarith only [hr.1, h50]
    have hhi : tiltedZ A₀ ν q / (r₀ * G_int) ≤ 3 / 2 := by linarith only [hr.2, h50]
    have he_lo : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]; rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
    have he_hi : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : -1 ≤ Real.log (tiltedZ A₀ ν q / (r₀ * G_int)) := by
      rw [← Real.log_exp (-1)]; exact Real.log_le_log (Real.exp_pos _) (he_lo.trans hlo)
    have h2 : Real.log (tiltedZ A₀ ν q / (r₀ * G_int)) ≤ 1 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (by positivity) (hhi.trans he_hi)
    rw [Real.log_div hZ_pos.ne' (mul_pos hr0_pos hG_pos).ne', Real.log_mul hr0_pos.ne' hG_pos.ne'] at h1 h2
    exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
  -- `|log G_int - (1/2) * log H| ≤ 1`:
  have hlog_G : |Real.log G_int - (1 / 2) * Real.log H| ≤ 1 := by
    dsimp only [G_int]
    rw [Real.log_sqrt (by positivity), Real.log_div (by positivity) hα_pos.ne']
    have hα_ge : q ≤ α := by dsimp only [α]; linarith only [one_div_pos.mpr hx_half_pos]
    have hα_le : α ≤ 2 * q := by
      dsimp only [α]
      have h1 : 1 / (xstar + 1 / 2) ≤ q := by
        rw [div_le_iff₀ hx_half_pos]
        have h2 : (1 / L) * (L ^ 2 / 4) ≤ q * (xstar + 1 / 2) :=
          mul_le_mul hb.q_lo (by linarith only [hx_lo]) (by positivity) (by positivity)
        have h3 : (1 / L) * (L ^ 2 / 4) = L / 4 := by field_simp [hL_pos.ne']
        linarith only [h2, h3, hL]
      linarith only [h1]
    have hlog_q : -Real.log q = Real.log H := by
      dsimp only [H, v3H]; rw [Real.log_div (by norm_num) hq_pos.ne', Real.log_one]; ring
    have hlogα_lo : Real.log q ≤ Real.log α := Real.log_le_log hq_pos hα_ge
    have hlogα_hi : Real.log α ≤ Real.log q + Real.log 2 := by
      rw [← Real.log_mul hq_pos.ne' (by norm_num), mul_comm]; exact Real.log_le_log hα_pos hα_le
    have hpi_lo : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hpi_hi : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog2pi_lo : 1 ≤ Real.log (2 * Real.pi) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, hpi_lo])
    have hlog2pi_hi : Real.log (2 * Real.pi) ≤ 2 := by
      have h7 : (7 : ℝ) ≤ Real.exp 2 := by
        have he27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h2]; have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) he27 2; norm_num at this ⊢; linarith
      calc Real.log (2 * Real.pi) ≤ Real.log (Real.exp 2) := Real.log_le_log (by positivity) (hpi_hi.trans h7)
        _ = 2 := Real.log_exp 2
    exact abs_le.mpr ⟨by linarith only [hlogα_hi, hlog_q, hlog2pi_lo, hlog2_le],
      by linarith only [hlogα_lo, hlog_q, hlog2pi_hi]⟩
  -- Expand `log r₀ - xstar * log ν` using `v3_log_factorial_stirling`!
  have hst := v3_log_factorial_stirling histar_ge1
  have hlog_r0 : Real.log r₀ = (istar : ℝ) * Real.log ν - Real.log (istar.factorial : ℝ)
      - q * ((istar : ℝ) * ((istar : ℝ) - 1) / 2) + (α / 2) * ((istar : ℝ) - xstar) ^ 2 := by
    dsimp only [r₀]; unfold tiltedWeight
    have h1 : 0 < ν ^ istar / (istar.factorial : ℝ) := by positivity
    rw [Real.log_mul (mul_pos h1 (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul h1.ne' (Real.exp_pos _).ne',
      Real.log_div (pow_ne_zero _ hν.ne') (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
      Real.log_pow, Real.log_exp, Real.log_exp]
    have hch : (istar.choose 2 : ℝ) = (istar : ℝ) * ((istar : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ istar * (istar - 1) := (Nat.even_mul_pred_self istar).two_dvd
      rw [Nat.cast_div heven (by norm_num : ((2 : ℕ) : ℝ) ≠ 0), Nat.cast_mul, Nat.cast_sub histar_ge1]
      norm_num
    rw [hch]; ring
  -- Cancellation of `q` terms:
  have hq_alg :
      ((istar : ℝ) - xstar) * (q * (xstar - 1 / 2)) - q * ((istar : ℝ) * ((istar : ℝ) - 1) / 2)
        + (q / 2) * ((istar : ℝ) - xstar) ^ 2
        = -(q / 2) * xstar * (xstar - 1) := by ring
  -- Difference `(α - q) / 2 * (istar - xstar)^2 ≤ 1 / 10`:
  have hα_diff : 0 ≤ ((α - q) / 2) * ((istar : ℝ) - xstar) ^ 2 ∧ ((α - q) / 2) * ((istar : ℝ) - xstar) ^ 2 ≤ 1 / 10 := by
    have h1 : α - q = 1 / (xstar + 1 / 2) := by dsimp only [α]; ring
    rw [h1]
    have hsq1 : ((istar : ℝ) - xstar) ^ 2 ≤ 1 := by nlinarith only [histar_le, histar_gt]
    have h2 : 1 / (xstar + 1 / 2) / 2 ≤ 1 / 10 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hx10]
    exact ⟨by positivity, by nlinarith only [hsq1, h2, sq_nonneg ((istar : ℝ) - xstar)]⟩
  -- Log difference `|log(xstar + 1/2) - log istar| ≤ 2 / istar` and `|log xstar - log istar| ≤ 1 / istar`:
  have hlog_x_i : 0 ≤ Real.log xstar - Real.log (istar : ℝ) ∧ Real.log xstar - Real.log (istar : ℝ) ≤ 1 / (istar : ℝ) := by
    rw [← Real.log_div hx_pos.ne' histar_pos.ne']
    have hge1 : 1 ≤ xstar / (istar : ℝ) := (one_le_div histar_pos).mpr histar_le
    have hle := Real.log_le_sub_one_of_pos (div_pos hx_pos histar_pos)
    have hsub : xstar / (istar : ℝ) - 1 = (xstar - (istar : ℝ)) / (istar : ℝ) := by field_simp [histar_pos.ne']
    have hle1 : (xstar - (istar : ℝ)) / (istar : ℝ) ≤ 1 / (istar : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [histar_gt]) histar_pos.le
    exact ⟨Real.log_nonneg hge1, by linarith only [hle, hsub, hle1]⟩
  have hlog_xh_x : 0 ≤ Real.log (xstar + 1 / 2) - Real.log xstar ∧ Real.log (xstar + 1 / 2) - Real.log xstar ≤ 1 / (2 * xstar) := by
    rw [← Real.log_div hx_half_pos.ne' hx_pos.ne']
    have hge1 : 1 ≤ (xstar + 1 / 2) / xstar := (one_le_div hx_pos).mpr (by linarith only [hx10])
    have hle := Real.log_le_sub_one_of_pos (div_pos hx_half_pos hx_pos)
    have hsub : (xstar + 1 / 2) / xstar - 1 = 1 / (2 * xstar) := by field_simp [hx_pos.ne']; ring
    exact ⟨Real.log_nonneg hge1, by linarith only [hle, hsub]⟩
  have hlog_part :
      |((istar : ℝ) - xstar) * Real.log (xstar + 1 / 2)
        - (((istar : ℝ) + 1 / 2) * Real.log (istar : ℝ) - (istar : ℝ))
        - (xstar - xstar * Real.log xstar - (1 / 2) * Real.log xstar)| ≤ 3 := by
    have hid :
        ((istar : ℝ) - xstar) * Real.log (xstar + 1 / 2)
          - (((istar : ℝ) + 1 / 2) * Real.log (istar : ℝ) - (istar : ℝ))
          - (xstar - xstar * Real.log xstar - (1 / 2) * Real.log xstar)
          = ((istar : ℝ) - xstar) * (Real.log (xstar + 1 / 2) - Real.log xstar)
            + ((istar : ℝ) + 1 / 2) * (Real.log xstar - Real.log (istar : ℝ))
            + ((istar : ℝ) - xstar) := by ring
    rw [hid]
    have ht1 : |((istar : ℝ) - xstar) * (Real.log (xstar + 1 / 2) - Real.log xstar)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hlog_xh_x.1]
      have h1 : |(istar : ℝ) - xstar| ≤ 1 := abs_le.mpr ⟨by linarith only [histar_gt], by linarith only [histar_le]⟩
      have h2 : 1 / (2 * xstar) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hx10]
      nlinarith only [h1, h2, hlog_xh_x.1, hlog_xh_x.2]
    have ht2 : |((istar : ℝ) + 1 / 2) * (Real.log xstar - Real.log (istar : ℝ))| ≤ 3 / 2 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) hlog_x_i.1)]
      have h1 : ((istar : ℝ) + 1 / 2) * (Real.log xstar - Real.log (istar : ℝ)) ≤ ((istar : ℝ) + 1 / 2) * (1 / (istar : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_x_i.2 (by positivity)
      have h2 : ((istar : ℝ) + 1 / 2) * (1 / (istar : ℝ)) = 1 + 1 / (2 * (istar : ℝ)) := by field_simp [histar_pos.ne']
      have h3 : 1 / (2 * (istar : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ (istar : ℝ) := by exact_mod_cast histar_ge1
        linarith only [this]
      linarith only [h1, h2, h3]
    have ht3 : |(istar : ℝ) - xstar| ≤ 1 := abs_le.mpr ⟨by linarith only [histar_gt], by linarith only [histar_le]⟩
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)).trans (by norm_num)
  -- Combine into Conclusion 2 first!
  have hconcl2 :
      |(Real.log (tiltedZ A₀ ν q) - xstar * Real.log ν)
        - (xstar - xstar * Real.log xstar - (q / 2) * xstar * (xstar - 1) + (1 / 2) * Real.log (H / xstar))| ≤ 6 := by
    have hlog_Hx : (1 / 2) * Real.log (H / xstar) = (1 / 2) * Real.log H - (1 / 2) * Real.log xstar := by
      rw [Real.log_div hH_pos.ne' hx_pos.ne']; ring
    have hdecomp :
        (Real.log (tiltedZ A₀ ν q) - xstar * Real.log ν)
          - (xstar - xstar * Real.log xstar - (q / 2) * xstar * (xstar - 1) + (1 / 2) * Real.log (H / xstar))
          = (Real.log (tiltedZ A₀ ν q) - (Real.log r₀ + Real.log G_int))
            + (Real.log G_int - (1 / 2) * Real.log H)
            + (((istar : ℝ) - xstar) * Real.log (xstar + 1 / 2)
                - (((istar : ℝ) + 1 / 2) * Real.log (istar : ℝ) - (istar : ℝ))
                - (xstar - xstar * Real.log xstar - (1 / 2) * Real.log xstar))
            - (Real.log (istar.factorial : ℝ) - (((istar : ℝ) + 1 / 2) * Real.log (istar : ℝ) - (istar : ℝ)))
            + ((α - q) / 2) * ((istar : ℝ) - xstar) ^ 2 := by
      rw [hlog_Hx, hlog_r0, hmode]; linarith only [hq_alg]
    have h1 := abs_le.mp hlog_Z_rat
    have h2 := abs_le.mp hlog_G
    have h3 := abs_le.mp hlog_part
    rw [hdecomp]
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.1, hst.2, hα_diff.1],
      by linarith only [h1.2, h2.2, h3.2, hst.1, hα_diff.2]⟩
  -- Deduce Conclusion 1 from Conclusion 2 by adding `xstar * log ν = q * xstar * (xstar - 1/2) + xstar * log (xstar + 1/2)`:
  have hconcl1 : |Real.log (tiltedZ A₀ ν q) - ((q / 2) * xstar ^ 2 + xstar + (1 / 2) * Real.log (H / xstar))| ≤ 6 := by
    have hshift :
        (Real.log (tiltedZ A₀ ν q) - ((q / 2) * xstar ^ 2 + xstar + (1 / 2) * Real.log (H / xstar)))
          - ((Real.log (tiltedZ A₀ ν q) - xstar * Real.log ν)
              - (xstar - xstar * Real.log xstar - (q / 2) * xstar * (xstar - 1) + (1 / 2) * Real.log (H / xstar)))
          = xstar * (Real.log (xstar + 1 / 2) - Real.log xstar) := by
      rw [hmode]; ring
    have hxt : 0 ≤ xstar * (Real.log (xstar + 1 / 2) - Real.log xstar)
        ∧ xstar * (Real.log (xstar + 1 / 2) - Real.log xstar) ≤ 1 / 2 := by
      refine ⟨mul_nonneg hx_pos.le hlog_xh_x.1, ?_⟩
      have := mul_le_mul_of_nonneg_left hlog_xh_x.2 hx_pos.le
      have hrew : xstar * (1 / (2 * xstar)) = 1 / 2 := by field_simp [hx_pos.ne']
      linarith only [this, hrew]
    -- Wait: `hconcl2` had `1 + 1 + 3 + 1 + 0.1 = 6.1`? Wait: `hst` has `1/2 ≤ g ≤ 1`!
    -- Even better: `hconcl2` actually satisfies `|...| ≤ 5.2` (since `0.5 ≤ g ≤ 1` shifts by `+0.5` only)!
    -- Wait: `1 + 1 + 3 + 1 + 0.1 = 6.1`, so let's be exact: `h1.1 ≥ -1`, `h2.1 ≥ -1`, `h3.1 ≥ -3`, `-h4.2 ≥ -1`, `h5.1 ≥ 0` → `≥ -6`!
    -- And upper: `1 + 1 + 3 - 0.5 + 0.1 = 4.6`, plus `0.5` = `5.1 ≤ 6`!!
    have h1 := abs_le.mp hlog_Z_rat
    have h2 := abs_le.mp hlog_G
    have h3 := abs_le.mp hlog_part
    have h5 := hα_diff
    have hlog_Hx : (1 / 2) * Real.log (H / xstar) = (1 / 2) * Real.log H - (1 / 2) * Real.log xstar := by
      rw [Real.log_div hH_pos.ne' hx_pos.ne']; ring
    have hdecomp2 :
        Real.log (tiltedZ A₀ ν q) - ((q / 2) * xstar ^ 2 + xstar + (1 / 2) * Real.log (H / xstar))
          = (Real.log (tiltedZ A₀ ν q) - (Real.log r₀ + Real.log G_int))
            + (Real.log G_int - (1 / 2) * Real.log H)
            + (((istar : ℝ) - xstar) * Real.log (xstar + 1 / 2)
                - (((istar : ℝ) + 1 / 2) * Real.log (istar : ℝ) - (istar : ℝ))
                - (xstar - xstar * Real.log xstar - (1 / 2) * Real.log xstar))
            - (Real.log (istar.factorial : ℝ) - (((istar : ℝ) + 1 / 2) * Real.log (istar : ℝ) - (istar : ℝ)))
            + ((α - q) / 2) * ((istar : ℝ) - xstar) ^ 2
            + xstar * (Real.log (xstar + 1 / 2) - Real.log xstar) := by
      rw [hlog_Hx, hlog_r0, hmode]; linarith only [hq_alg]
    rw [hdecomp2]
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.1, hst.2, h5.1, hxt.1],
      by linarith only [h1.2, h2.2, h3.2, hst.1, h5.2, hxt.2]⟩
  exact ⟨hconcl1, hconcl2⟩

/-- Variance lower bound `H / 120 ≤ finVariance A₀ (tiltedPMF A₀ ν q)` for any mode `x_*`
within `10` of `v3S0 n p`. -/
theorem v3_finVariance_tiltedPMF_ge {n A₀ : ℕ} {p ν xstar : ℝ}
    (hb : V3LargeSupplyBounds n p)
    (hA₀_lo : v3ACut n p - 1 ≤ A₀) (hA₀_hi : A₀ ≤ v3ACut n p)
    (hν : 0 < ν) (hx_close : |xstar - v3S0 n p| ≤ 10)
    (hmode : Real.log ν = v3q p * (xstar - 1 / 2) + Real.log (xstar + 1 / 2)) :
    v3H p / 120 ≤ finVariance A₀ (tiltedPMF A₀ ν (v3q p)) := by
  set L := v3L n
  set q := v3q p
  set H := v3H p
  set α := q + 1 / (xstar + 1 / 2)
  set istar := Nat.floor xstar
  set r₀ := tiltedWeight ν q istar * Real.exp ((α / 2) * ((istar : ℝ) - xstar) ^ 2)
  have hL : (10 ^ 6 : ℝ) ≤ L := hb.L_ge
  have hL_pos : 0 < L := by linarith only [hL]
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hb.q_lo
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hb.H_lo
  have hH_ge : (240000 : ℝ) ≤ H := by linarith only [hb.H_lo, hL]
  have hH_mul_q : H * q = 1 := by dsimp only [H, q, v3H]; exact one_div_mul_cancel hq_pos.ne'
  have hsqrtH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  have hsqrtH_ge : (480 : ℝ) ≤ Real.sqrt H := by
    rw [show (480 : ℝ) = Real.sqrt (480 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith only [hH_ge])
  have hx_lo : L ^ 2 / 4 ≤ xstar := by
    have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
    linarith only [(abs_le.mp hx_close).1, hb.s0_range_lo, this]
  have hx10 : 10 ≤ xstar := by nlinarith only [hx_lo, hL]
  have hx_half_pos : 0 < xstar + 1 / 2 := by linarith only [hx10]
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_ge : q ≤ α := by dsimp only [α]; linarith only [one_div_pos.mpr hx_half_pos]
  have hα_le : α ≤ (101 / 100 : ℝ) * q := by
    dsimp only [α]
    have h1 : 1 / (xstar + 1 / 2) ≤ (1 / 100 : ℝ) * q := by
      rw [div_le_iff₀ hx_half_pos]
      have h2 : (1 / 100 : ℝ) * (1 / L) * (L ^ 2 / 4) ≤ (1 / 100 : ℝ) * q * (xstar + 1 / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb.q_lo (by norm_num)) (by linarith only [hx_lo]) (by positivity) (by positivity)
      have h3 : (1 / 100 : ℝ) * (1 / L) * (L ^ 2 / 4) = L / 400 := by field_simp [hL_pos.ne']; ring
      linarith only [h2, h3, hL]
    linarith only [h1]
  have htg := tilted_gaussian_Z_and_mean hb hA₀_lo hA₀_hi hν hx_close hmode
  have hZ_rel := htg.1
  have hmean_close := htg.2.1
  have hr0_pos : 0 < r₀ := mul_pos (tiltedWeight_pos hν q istar) (Real.exp_pos _)
  have hZ_pos : 0 < tiltedZ A₀ ν q := tiltedZ_pos A₀ hν q
  -- `tiltedZ A₀ ν q ≤ 4 * r₀ * √H`:
  have hZ_ub : tiltedZ A₀ ν q ≤ 4 * r₀ * Real.sqrt H := by
    have hG_le : Real.sqrt (2 * Real.pi / α) ≤ 3 * Real.sqrt H := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h9H : 2 * Real.pi / α ≤ 9 * H := by
        rw [div_le_iff₀ hα_pos]
        have h1 : 9 * H * q ≤ 9 * H * α := mul_le_mul_of_nonneg_left hα_ge (by positivity)
        have h2 : 9 * H * q = 9 * (H * q) := by ring
        rw [hH_mul_q, mul_one] at h2; linarith only [h1, h2, hpi4]
      calc Real.sqrt (2 * Real.pi / α) ≤ Real.sqrt (9 * H) := Real.sqrt_le_sqrt h9H
        _ = 3 * Real.sqrt H := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by norm_num]
    have h50 : 50 * Real.log L / H ≤ 1 / 3 := by
      rw [div_le_iff₀ hH_pos]
      have h1 : Real.log L ≤ Real.sqrt H / 10 := v3_logL_le_sqrtH_div_10 hb
      have hsq := Real.mul_self_sqrt hH_pos.le
      nlinarith only [h1, hsqrtH_ge, hsq]
    have h1 := (abs_le.mp hZ_rel).2
    have h2 : tiltedZ A₀ ν q ≤ (4 / 3 : ℝ) * (r₀ * Real.sqrt (2 * Real.pi / α)) :=
      (div_le_iff₀ (mul_pos hr0_pos (Real.sqrt_pos.mpr (by positivity)))).mp (by linarith only [h1, h50])
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_le hr0_pos.le) (by norm_num : (0 : ℝ) ≤ 4 / 3)
    linarith only [h2, h3]
  -- Mean deviation `|finMean - xstar| ≤ 2`:
  have hmean_2 : |finMean A₀ (tiltedPMF A₀ ν q) - xstar| ≤ 2 := by
    have h1 : 16 * Real.log L / Real.sqrt H ≤ 2 := by
      rw [div_le_iff₀ hsqrtH_pos]
      have := v3_logL_le_sqrtH_div_10 hb
      linarith only [this, hsqrtH_pos]
    exact hmean_close.trans h1
  -- Sum over the interval `B := Finset.Icc j_lo j_hi` where `j_lo = ⌈xstar + √H / 2⌉`, `j_hi = ⌊xstar + √H⌋`:
  set j_lo : ℕ := Nat.ceil (xstar + Real.sqrt H / 2)
  set j_hi : ℕ := Nat.floor (xstar + Real.sqrt H)
  have hjhi_le_A0 : j_hi ≤ A₀ := by
    have h1 : xstar + Real.sqrt H ≤ (A₀ : ℝ) := by
      have h1000 : 1 ≤ v3ACut n p := by have := hb.a_nat_lo; omega
      have hA0_r : (v3ACut n p : ℝ) - 1 ≤ (A₀ : ℝ) := by
        have hcast : ((v3ACut n p - 1 : ℕ) : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_lo
        rw [Nat.cast_sub h1000, Nat.cast_one] at hcast; exact hcast
      have hsqrt_le : Real.sqrt H ≤ H := by
        have hsq := Real.mul_self_sqrt hH_pos.le
        nlinarith only [hsqrtH_ge, hsq]
      linarith only [hb.a_lo, hA0_r, (abs_le.mp hx_close).2, hsqrt_le, hH_ge]
    have h2 : (j_hi : ℝ) ≤ (A₀ : ℝ) := (Nat.floor_le (by linarith only [hx10, hsqrtH_pos])).trans h1
    exact_mod_cast h2
  have hjlo_le_hi : j_lo ≤ j_hi := by
    have h1 : (j_lo : ℝ) < xstar + Real.sqrt H / 2 + 1 := Nat.ceil_lt_add_one (by linarith only [hx10, hsqrtH_pos])
    have h2 : xstar + Real.sqrt H - 1 < (j_hi : ℝ) := by linarith only [Nat.lt_floor_add_one (xstar + Real.sqrt H)]
    have h3 : (j_lo : ℝ) ≤ (j_hi : ℝ) := by linarith only [h1, h2, hsqrtH_ge]
    exact_mod_cast h3
  have hB_sub : Finset.Icc j_lo j_hi ⊆ Finset.range (A₀ + 1) := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hj).2.trans hjhi_le_A0))
  have hB_card : (49 / 100 : ℝ) * Real.sqrt H ≤ ((Finset.Icc j_lo j_hi).card : ℝ) := by
    have h1 : (Finset.Icc j_lo j_hi).card = j_hi + 1 - j_lo := Nat.card_Icc j_lo j_hi
    rw [h1, Nat.cast_sub (by omega : j_lo ≤ j_hi + 1)]; push_cast
    have h2 : (j_lo : ℝ) < xstar + Real.sqrt H / 2 + 1 := Nat.ceil_lt_add_one (by linarith only [hx10, hsqrtH_pos])
    have h3 : xstar + Real.sqrt H - 1 < (j_hi : ℝ) := by linarith only [Nat.lt_floor_add_one (xstar + Real.sqrt H)]
    linarith only [h2, h3, hsqrtH_ge]
  have hterm_lb : ∀ j ∈ Finset.Icc j_lo j_hi,
      (23 / 1200 : ℝ) * (H / Real.sqrt H) ≤ ((j : ℝ) - finMean A₀ (tiltedPMF A₀ ν q)) ^ 2 * tiltedPMF A₀ ν q j := by
    intro j hj
    have hj_lo : (j_lo : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hj_hi : (j : ℝ) ≤ (j_hi : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hj_le_A0 : j ≤ A₀ := (Finset.mem_Icc.mp hj).2.trans hjhi_le_A0
    have hj_ge_x : xstar + Real.sqrt H / 2 ≤ (j : ℝ) := (Nat.le_ceil _).trans hj_lo
    have hj_le_x : (j : ℝ) ≤ xstar + Real.sqrt H := hj_hi.trans (Nat.floor_le (by linarith only [hx10, hsqrtH_pos]))
    have hdist_sq : (23 / 100 : ℝ) * H ≤ ((j : ℝ) - finMean A₀ (tiltedPMF A₀ ν q)) ^ 2 := by
      have h1 : (49 / 100 : ℝ) * Real.sqrt H ≤ (j : ℝ) - finMean A₀ (tiltedPMF A₀ ν q) := by
        linarith only [hj_ge_x, (abs_le.mp hmean_2).2, hsqrtH_ge]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt hH_pos.le] at h2
      nlinarith only [h2, hH_pos]
    have hquarter : |(j : ℝ) - xstar| ≤ (xstar + 1 / 2) / 4 := by
      have h1 : |(j : ℝ) - xstar| ≤ Real.sqrt H := abs_le.mpr ⟨by linarith only [hj_ge_x, hsqrtH_pos], by linarith only [hj_le_x]⟩
      have h2 : Real.sqrt H ≤ L := by
        rw [show L = Real.sqrt (L ^ 2) by rw [Real.sqrt_sq hL_pos.le]]
        exact Real.sqrt_le_sqrt (by nlinarith only [hb.H_hi, hL])
      have h3 : L ≤ L ^ 2 / 16 := by nlinarith only [hL]
      linarith only [h1, h2, h3, hx_lo]
    have hquad := log_tiltedWeight_ratio_quad_approx hν hq_pos hx10 hmode j hquarter
    have hlog_w_ge : Real.log r₀ - 1 ≤ Real.log (tiltedWeight ν q j) := by
      have hlog_r0 : Real.log r₀ = Real.log (tiltedWeight ν q istar) + (α / 2) * ((istar : ℝ) - xstar) ^ 2 := by
        dsimp only [r₀]; rw [Real.log_mul (tiltedWeight_pos hν q istar).ne' (Real.exp_pos _).ne', Real.log_exp]
      have hj_abs : |(j : ℝ) - xstar| ≤ Real.sqrt H :=
        abs_le.mpr ⟨by linarith only [hj_ge_x, hsqrtH_pos], by linarith only [hj_le_x]⟩
      have hsq_le : ((j : ℝ) - xstar) ^ 2 ≤ H := by
        rw [← sq_abs]; calc |(j : ℝ) - xstar| ^ 2 ≤ (Real.sqrt H) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hj_abs 2
          _ = H := Real.sq_sqrt hH_pos.le
      have hαH : (α / 2) * ((j : ℝ) - xstar) ^ 2 ≤ 6 / 10 := by
        have h1 : (α / 2) * ((j : ℝ) - xstar) ^ 2 ≤ ((101 / 100 : ℝ) * q / 2) * H :=
          mul_le_mul (by linarith only [hα_le]) hsq_le (sq_nonneg _) (by positivity)
        have h2 : ((101 / 100 : ℝ) * q / 2) * H = (101 / 200 : ℝ) * (H * q) := by ring
        rw [hH_mul_q, mul_one] at h2; linarith only [h1, h2]
      have herr_le : (|(j : ℝ) - xstar| + 1) ^ 3 / (xstar + 1 / 2) ^ 2 ≤ 4 / 10 := by
        have hnum_b : |(j : ℝ) - xstar| + 1 ≤ 2 * Real.sqrt L := by
          have h1 : Real.sqrt H ≤ Real.sqrt L := Real.sqrt_le_sqrt hb.H_hi
          have h2 : (1 : ℝ) ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hL])
          linarith only [hj_abs, h1, h2]
        have hnum : (|(j : ℝ) - xstar| + 1) ^ 3 ≤ 8 * L * Real.sqrt L := by
          have h1 := pow_le_pow_left₀ (by positivity) hnum_b 3
          have h2 : (2 * Real.sqrt L) ^ 3 = 8 * (Real.sqrt L ^ 2) * Real.sqrt L := by ring
          rw [h2, Real.sq_sqrt hL_pos.le] at h1; exact h1
        have hden : (L ^ 2 / 4) ^ 2 ≤ (xstar + 1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hx_lo]) 2
        have h3 : (8 * L * Real.sqrt L) / (L ^ 2 / 4) ^ 2 ≤ 4 / 10 := by
          rw [div_le_iff₀ (by positivity)]
          have hsqL : Real.sqrt L ≤ L := by
            have hsq := Real.mul_self_sqrt hL_pos.le
            nlinarith only [hL, hsq, Real.sqrt_nonneg L]
          have hL2 : (10 ^ 12 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
          nlinarith only [hsqL, hL2, hL_pos, sq_nonneg L]
        exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans h3
      have hq1 := (abs_le.mp hquad).1
      linarith only [hlog_r0, hq1, hαH, herr_le]
    have hw_ge : r₀ / 3 ≤ tiltedWeight ν q j := by
      have he3 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      calc r₀ / 3 = r₀ * (1 / 3) := by ring
        _ ≤ r₀ * Real.exp (-1) := mul_le_mul_of_nonneg_left he3 hr0_pos.le
        _ = Real.exp (Real.log r₀ - 1) := by rw [Real.exp_sub, Real.exp_log hr0_pos, div_eq_mul_inv, ← Real.exp_neg]
        _ ≤ Real.exp (Real.log (tiltedWeight ν q j)) := Real.exp_le_exp.mpr hlog_w_ge
        _ = tiltedWeight ν q j := Real.exp_log (tiltedWeight_pos hν q j)
    have hpmf_ge : 1 / (12 * Real.sqrt H) ≤ tiltedPMF A₀ ν q j := by
      unfold tiltedPMF; simp only [hj_le_A0, ↓reduceIte]
      rw [div_le_div_iff₀ (by positivity) hZ_pos]
      nlinarith only [hw_ge, hZ_ub, hsqrtH_pos]
    have hmul := mul_le_mul hdist_sq hpmf_ge (by positivity) (by positivity)
    have hrew : (23 / 100 : ℝ) * H * (1 / (12 * Real.sqrt H)) = (23 / 1200 : ℝ) * (H / Real.sqrt H) := by ring
    linarith only [hmul, hrew]
  unfold finVariance
  calc H / 120
      ≤ ((49 / 100 : ℝ) * Real.sqrt H) * ((23 / 1200 : ℝ) * (H / Real.sqrt H)) := by
        have hrew : ((49 / 100 : ℝ) * Real.sqrt H) * ((23 / 1200 : ℝ) * (H / Real.sqrt H)) = (1127 / 120000 : ℝ) * H := by
          field_simp [hsqrtH_pos.ne']; ring
        rw [hrew]; nlinarith only [hH_pos]
    _ ≤ ((Finset.Icc j_lo j_hi).card : ℝ) * ((23 / 1200 : ℝ) * (H / Real.sqrt H)) :=
        mul_le_mul_of_nonneg_right hB_card (by positivity)
    _ = ∑ _j ∈ Finset.Icc j_lo j_hi, ((23 / 1200 : ℝ) * (H / Real.sqrt H)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.Icc j_lo j_hi, ((j : ℝ) - finMean A₀ (tiltedPMF A₀ ν q)) ^ 2 * tiltedPMF A₀ ν q j :=
        Finset.sum_le_sum hterm_lb
    _ ≤ ∑ j ∈ Finset.range (A₀ + 1), ((j : ℝ) - finMean A₀ (tiltedPMF A₀ ν q)) ^ 2 * tiltedPMF A₀ ν q j :=
        Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun j _ _ =>
          mul_nonneg (sq_nonneg _) (tiltedPMF_nonneg A₀ hν q j)

/-! ### Part 2: Top-Bin Demand `k * π_a(k)` vs `v3TProxy n p a` & Tilt Lipschitz Bound -/

/-- Uniform bound on `k * v3PiExtrap A₀ q (n / k) a` across the band `|n / k - s₀| ≤ 2`:
`k * v3PiExtrap A₀ q (n / k) a ≤ 10 ^ 9 * √n / (L ^ 2 * √L)`. -/
theorem v3_top_pmf_upper_le {n A₀ k : ℕ} {p : ℝ}
    (hb : V3LargeSupplyBounds n p)
    (hA₀_lo : v3ACut n p - 1 ≤ A₀) (hA₀_hi : A₀ ≤ v3ACut n p)
    (hk : 1 ≤ k) (hs_close : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 2) :
    (k : ℝ) * v3PiExtrap A₀ (v3q p) ((n : ℝ) / (k : ℝ)) (v3ACut n p)
      ≤ 10 ^ 9 * Real.sqrt (n : ℝ) / ((v3L n) ^ 2 * Real.sqrt (v3L n)) := by
  set L := v3L n
  set q := v3q p
  set H := v3H p
  set a := v3ACut n p
  set s := (n : ℝ) / (k : ℝ)
  set ν := v3SaddleNu A₀ q s
  have hL : (10 ^ 6 : ℝ) ≤ L := hb.L_ge
  have hL_pos : 0 < L := by linarith only [hL]
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hb.q_lo
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hb.H_lo
  have hH_ge : (240000 : ℝ) ≤ H := by linarith only [hb.H_lo, hL]
  have hH_mul_q : H * q = 1 := by dsimp only [H, q, v3H]; exact one_div_mul_cancel hq_pos.ne'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    have hL0 : L = 0 := by dsimp only [L, v3L]; rw [hn0]; simp
    linarith only [hL, hL0]
  have hn_exp : (n : ℝ) = Real.exp L := (Real.exp_log hn_pos).symm
  have hs_lo : L ^ 2 / 4 ≤ s := by
    have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
    linarith only [(abs_le.mp hs_close).1, hb.s0_range_lo, this]
  have hs_lt_A0 : s < (A₀ : ℝ) := by
    have h1000 : 1 ≤ a := by have := hb.a_nat_lo; omega
    have hA0_r : (a : ℝ) - 1 ≤ (A₀ : ℝ) := by
      have hcast : ((a - 1 : ℕ) : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_lo
      rw [Nat.cast_sub h1000, Nat.cast_one] at hcast; exact hcast
    linarith only [hb.a_lo, hA0_r, (abs_le.mp hs_close).2, hH_ge]
  have hA₀_ge1 : 1 ≤ A₀ := by have := hb.a_nat_lo; omega
  have hν_pos : 0 < ν := (v3SaddleNu_spec hA₀_ge1 q (div_pos hn_pos hk_pos) hs_lt_A0).1
  rcases v3SaddleNu_mode_approx hb hA₀_lo hA₀_hi (hs_close.trans (by norm_num)) with ⟨xstar, hmode, hx_s⟩
  have hlogL_le : Real.log L ≤ L / 500 := log_le_div_500 hL
  have hsqrtH_ge : (480 : ℝ) ≤ Real.sqrt H := by
    rw [show (480 : ℝ) = Real.sqrt (480 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith only [hH_ge])
  have hx_s_le2 : |xstar - s| ≤ 2 := by
    have hlogL_4 : Real.log L ≤ Real.sqrt H / 10 := v3_logL_le_sqrtH_div_10 hb
    exact hx_s.trans (by rw [div_le_iff₀ (Real.sqrt_pos.mpr hH_pos)]; linarith only [hlogL_4, Real.sqrt_pos.mpr hH_pos])
  have hx_close : |xstar - v3S0 n p| ≤ 10 := by
    have h1 := abs_le.mp hs_close
    have h2 := abs_le.mp hx_s_le2
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
  have hx_lo : L ^ 2 / 4 ≤ xstar := by
    have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
    linarith only [(abs_le.mp hx_close).1, hb.s0_range_lo, this]
  have hx10 : 10 ≤ xstar := by nlinarith only [hx_lo, hL]
  -- Apply `log_tiltedWeight_ratio_quad_approx` at `i = a`:
  have ha_dist_lo : 2 * H - 7 ≤ (a : ℝ) - xstar := by
    linarith only [hb.a_lo, (abs_le.mp hs_close).2, (abs_le.mp hx_s_le2).2]
  have ha_dist_hi : (a : ℝ) - xstar ≤ 2 * H + 8 := by
    linarith only [hb.a_hi, (abs_le.mp hs_close).1, (abs_le.mp hx_s_le2).1]
  have ha_quarter : |(a : ℝ) - xstar| ≤ (xstar + 1 / 2) / 4 := by
    have h1 : |(a : ℝ) - xstar| ≤ 2 * H + 8 := abs_le.mpr ⟨by linarith only [ha_dist_lo, hH_ge], ha_dist_hi⟩
    have h2 : 2 * L + 8 ≤ L ^ 2 / 16 := by nlinarith only [hL]
    linarith only [h1, hb.H_hi, h2, hx_lo]
  have hquad := log_tiltedWeight_ratio_quad_approx hν_pos hq_pos hx10 hmode a ha_quarter
  set α := q + 1 / (xstar + 1 / 2)
  set istar := Nat.floor xstar
  set r₀ := tiltedWeight ν q istar * Real.exp ((α / 2) * ((istar : ℝ) - xstar) ^ 2)
  have hZ_rel := (tilted_gaussian_Z_and_mean hb hA₀_lo hA₀_hi hν_pos hx_close hmode).1
  have hr0_pos : 0 < r₀ := mul_pos (tiltedWeight_pos hν_pos q istar) (Real.exp_pos _)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hZ_pos : 0 < tiltedZ A₀ ν q := tiltedZ_pos A₀ hν_pos q
  have hZ_ge : r₀ * Real.sqrt H ≤ tiltedZ A₀ ν q := by
    have h50 : 50 * Real.log L / H ≤ 1 / 2 := by
      rw [div_le_iff₀ hH_pos]
      have h1 : 50 * Real.log L ≤ L / 10 := by linarith only [hlogL_le]
      linarith only [h1, hb.H_lo, hL]
    have hG_ge : 2 * Real.sqrt H ≤ Real.sqrt (2 * Real.pi / α) := by
      have hα_le : α ≤ (101 / 100 : ℝ) * q := by
        dsimp only [α]
        have h1 : 1 / (xstar + 1 / 2) ≤ (1 / 100 : ℝ) * q := by
          rw [div_le_iff₀ (by linarith only [hx10])]
          have h2 : (1 / 100 : ℝ) * (1 / L) * (L ^ 2 / 4) ≤ (1 / 100 : ℝ) * q * (xstar + 1 / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb.q_lo (by norm_num)) (by linarith only [hx_lo]) (by positivity) (by positivity)
          have h3 : (1 / 100 : ℝ) * (1 / L) * (L ^ 2 / 4) = L / 400 := by field_simp [hL_pos.ne']; ring
          linarith only [h2, h3, hL]
        linarith only [h1]
      have h4H : 4 * H ≤ 2 * Real.pi / α := by
        rw [le_div_iff₀ hα_pos]
        have h1 : 4 * H * α ≤ 4 * H * ((101 / 100 : ℝ) * q) := mul_le_mul_of_nonneg_left hα_le (by positivity)
        have h2 : 4 * H * ((101 / 100 : ℝ) * q) = (404 / 100 : ℝ) * (H * q) := by ring
        rw [hH_mul_q, mul_one] at h2; linarith only [h1, h2, Real.pi_gt_three]
      calc 2 * Real.sqrt H = Real.sqrt (4 * H) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
        _ ≤ Real.sqrt (2 * Real.pi / α) := Real.sqrt_le_sqrt h4H
    have h1 := (abs_le.mp hZ_rel).1
    have h2 : (1 / 2 : ℝ) * (r₀ * Real.sqrt (2 * Real.pi / α)) ≤ tiltedZ A₀ ν q :=
      (le_div_iff₀ (mul_pos hr0_pos (Real.sqrt_pos.mpr (by positivity)))).mp (by linarith only [h1, h50])
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_ge hr0_pos.le) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [h2, h3]
  -- Bound `tiltedWeight ν q a ≤ r₀ * exp(1) * exp(-(α / 2) * (a - xstar)^2)`:
  have hw_ub : tiltedWeight ν q a ≤ r₀ * Real.exp (1 - (α / 2) * ((a : ℝ) - xstar) ^ 2) := by
    have herr : (|(a : ℝ) - xstar| + 1) ^ 3 / (xstar + 1 / 2) ^ 2 ≤ 1 := by
      have h1 : |(a : ℝ) - xstar| + 1 ≤ 3 * L := by
        have := abs_le.mpr ⟨by linarith only [ha_dist_lo, hH_ge], ha_dist_hi⟩
        linarith only [this, hb.H_hi, hL]
      have hnum : (|(a : ℝ) - xstar| + 1) ^ 3 ≤ 27 * L ^ 3 := by
        have := pow_le_pow_left₀ (by positivity) h1 3
        linarith only [this, show (3 * L) ^ 3 = 27 * L ^ 3 by ring]
      have hden : (L ^ 2 / 4) ^ 2 ≤ (xstar + 1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hx_lo]) 2
      calc _ ≤ (27 * L ^ 3) / (L ^ 2 / 4) ^ 2 := div_le_div₀ (by positivity) hnum (by positivity) hden
        _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hL, pow_pos hL_pos 3]
    have hlog_r0 : Real.log r₀ = Real.log (tiltedWeight ν q istar) + (α / 2) * ((istar : ℝ) - xstar) ^ 2 := by
      dsimp only [r₀]; rw [Real.log_mul (tiltedWeight_pos hν_pos q istar).ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlog_le : Real.log (tiltedWeight ν q a) ≤ Real.log r₀ + 1 - (α / 2) * ((a : ℝ) - xstar) ^ 2 := by
      linarith only [(abs_le.mp hquad).2, herr, hlog_r0]
    calc tiltedWeight ν q a = Real.exp (Real.log (tiltedWeight ν q a)) := (Real.exp_log (tiltedWeight_pos hν_pos q a)).symm
      _ ≤ Real.exp (Real.log r₀ + (1 - (α / 2) * ((a : ℝ) - xstar) ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith only [hlog_le])
      _ = r₀ * Real.exp (1 - (α / 2) * ((a : ℝ) - xstar) ^ 2) := by rw [Real.exp_add, Real.exp_log hr0_pos]
  -- Compare `k * v3PiExtrap A₀ q s a` to `v3TProxy n p a`, then apply `hb.TProxy_le`:
  have hcomp_exp :
      1 - (α / 2) * ((a : ℝ) - xstar) ^ 2
        ≤ 10 + (-((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p)) := by
    have hs0_pos : 0 < v3S0 n p := by nlinarith only [hb.s0_range_lo, hL]
    have hxs4 : |xstar - v3S0 n p| ≤ 4 := by
      have h1 := abs_le.mp hs_close; have h2 := abs_le.mp hx_s_le2
      exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
    have hdiff_sq : ((a : ℝ) - v3S0 n p) ^ 2 - ((a : ℝ) - xstar) ^ 2 ≤ 17 * H := by
      have hfac : ((a : ℝ) - v3S0 n p) ^ 2 - ((a : ℝ) - xstar) ^ 2
          = (xstar - v3S0 n p) * (2 * (a : ℝ) - xstar - v3S0 n p) := by ring
      rw [hfac]
      have h2 : |2 * (a : ℝ) - xstar - v3S0 n p| ≤ (41 / 10 : ℝ) * H := by
        have hxs := abs_le.mp hxs4
        exact abs_le.mpr ⟨by linarith only [hb.a_lo, hxs.2, hH_ge], by linarith only [hb.a_hi, hxs.1, hH_ge]⟩
      have hle := le_abs_self ((xstar - v3S0 n p) * (2 * (a : ℝ) - xstar - v3S0 n p))
      rw [abs_mul] at hle
      have hmul := mul_le_mul hxs4 h2 (abs_nonneg _) (by norm_num)
      linarith only [hle, hmul, hH_pos]
    have hq_part : (q / 2) * (((a : ℝ) - v3S0 n p) ^ 2 - ((a : ℝ) - xstar) ^ 2) ≤ 17 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hdiff_sq (by positivity : 0 ≤ q / 2)
      have h2 : (q / 2) * (17 * H) = (17 / 2 : ℝ) * (H * q) := by ring
      rw [hH_mul_q, mul_one] at h2; linarith only [h1, h2]
    have hinv_part : ((a : ℝ) - v3S0 n p) ^ 2 / (2 * v3S0 n p) - ((a : ℝ) - xstar) ^ 2 / (2 * (xstar + 1 / 2)) ≤ 1 / 2 := by
      have hden_le : xstar + 1 / 2 ≤ v3S0 n p + 5 := by linarith only [(abs_le.mp hxs4).2]
      have h1 : ((a : ℝ) - xstar) ^ 2 / (2 * (v3S0 n p + 5)) ≤ ((a : ℝ) - xstar) ^ 2 / (2 * (xstar + 1 / 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by linarith only [hx10]) (by linarith only [hden_le])
      have h2 : ((a : ℝ) - v3S0 n p) ^ 2 / (2 * v3S0 n p) - ((a : ℝ) - xstar) ^ 2 / (2 * (v3S0 n p + 5))
          = ((((a : ℝ) - v3S0 n p) ^ 2 - ((a : ℝ) - xstar) ^ 2) * v3S0 n p + 5 * ((a : ℝ) - v3S0 n p) ^ 2)
            / (2 * v3S0 n p * (v3S0 n p + 5)) := by field_simp [hs0_pos.ne', (show v3S0 n p + 5 ≠ 0 by positivity)]; ring
      have h3 : ((a : ℝ) - v3S0 n p) ^ 2 ≤ 5 * H ^ 2 := by
        have h1' : |(a : ℝ) - v3S0 n p| ≤ (21 / 10 : ℝ) * H :=
          abs_le.mpr ⟨by linarith only [hb.a_lo, hH_ge], by linarith only [hb.a_hi, hH_ge]⟩
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) h1' 2
        nlinarith only [this, sq_nonneg H]
      have hnum : (((a : ℝ) - v3S0 n p) ^ 2 - ((a : ℝ) - xstar) ^ 2) * v3S0 n p + 5 * ((a : ℝ) - v3S0 n p) ^ 2
          ≤ (17 * H) * v3S0 n p + 25 * H ^ 2 := by
        nlinarith only [hdiff_sq, h3, hs0_pos]
      have hle_half : ((17 * H) * v3S0 n p + 25 * H ^ 2) / (2 * v3S0 n p * (v3S0 n p + 5)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hs0_ge : L ^ 2 / 3 ≤ v3S0 n p := hb.s0_range_lo
        have hH_le_L : H ≤ L := hb.H_hi
        have hL2 : (10 ^ 12 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
        have h17 : 17 * H * v3S0 n p ≤ (1 / 2 : ℝ) * (v3S0 n p * v3S0 n p) := by
          have : 34 * H ≤ v3S0 n p := by nlinarith only [hs0_ge, hH_le_L, hL]
          nlinarith only [this, hs0_pos]
        have h25 : 25 * H ^ 2 ≤ (1 / 2 : ℝ) * (v3S0 n p * v3S0 n p) := by
          have hH2 : H ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hH_pos.le hH_le_L 2
          nlinarith only [hH2, hs0_ge, hL2, hs0_pos]
        nlinarith only [h17, h25, hs0_pos]
      have h4 : ((a : ℝ) - v3S0 n p) ^ 2 / (2 * v3S0 n p) - ((a : ℝ) - xstar) ^ 2 / (2 * (v3S0 n p + 5)) ≤ 1 / 2 := by
        rw [h2]; exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hle_half
      linarith only [h1, h4]
    have hq_eq : 1 / H = q := by field_simp [hH_pos.ne']; linarith only [hH_mul_q]
    have hrew1 : (α / 2) * ((a : ℝ) - xstar) ^ 2 = (q / 2) * ((a : ℝ) - xstar) ^ 2 + ((a : ℝ) - xstar) ^ 2 / (2 * (xstar + 1 / 2)) := by
      dsimp only [α]; field_simp [(show xstar + 1 / 2 ≠ 0 by linarith only [hx10])]
    have hrew2 : ((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p)
        = (q / 2) * ((a : ℝ) - v3S0 n p) ^ 2 + ((a : ℝ) - v3S0 n p) ^ 2 / (2 * v3S0 n p) := by
      rw [hq_eq]; ring
    linarith only [hrew1, hrew2, hq_part, hinv_part]
  have hs0_pos : 0 < v3S0 n p := by nlinarith only [hb.s0_range_lo, hL]
  have hk_le : (k : ℝ) ≤ (11 / 10 : ℝ) * ((n : ℝ) / v3S0 n p) := by
    have hs_ge : (10 / 11 : ℝ) * v3S0 n p ≤ s := by
      have : 2 ≤ (1 / 11 : ℝ) * v3S0 n p := by nlinarith only [hb.s0_range_lo, hL]
      linarith only [(abs_le.mp hs_close).1, this]
    dsimp only [s] at hs_ge
    rw [le_div_iff₀ hk_pos] at hs_ge
    rw [show (11 / 10 : ℝ) * ((n : ℝ) / v3S0 n p) = ((11 / 10 : ℝ) * (n : ℝ)) / v3S0 n p by ring,
      le_div_iff₀ hs0_pos]
    linarith only [hs_ge]
  have hsqrt2pi_le : Real.sqrt (2 * Real.pi * H) ≤ 3 * Real.sqrt H := by
    rw [Real.sqrt_mul (by positivity)]
    have hpi : Real.sqrt (2 * Real.pi) ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
    exact mul_le_mul_of_nonneg_right hpi (Real.sqrt_nonneg H)
  have he10 : Real.exp 10 ≤ 30000 := by
    have he272 : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h10]; have := pow_le_pow_left₀ (Real.exp_pos 1).le he272 10; norm_num at this ⊢; linarith
  have hpi_le : v3PiExtrap A₀ q s a ≤ Real.exp 10 / Real.sqrt H * Real.exp (-((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p)) := by
    unfold v3PiExtrap
    calc tiltedWeight ν q a / tiltedZ A₀ ν q
        ≤ (r₀ * Real.exp (1 - (α / 2) * ((a : ℝ) - xstar) ^ 2)) / (r₀ * Real.sqrt H) :=
          div_le_div₀ (by positivity) hw_ub (mul_pos hr0_pos (Real.sqrt_pos.mpr hH_pos)) hZ_ge
      _ = Real.exp (1 - (α / 2) * ((a : ℝ) - xstar) ^ 2) / Real.sqrt H := by
          field_simp [hr0_pos.ne', (Real.sqrt_pos.mpr hH_pos).ne']
      _ ≤ Real.exp (10 + (-((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p))) / Real.sqrt H :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hcomp_exp) (Real.sqrt_nonneg H)
      _ = Real.exp 10 / Real.sqrt H * Real.exp (-((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p)) := by
          rw [Real.exp_add]; ring
  have hvs_TProxy : (k : ℝ) * v3PiExtrap A₀ q s a ≤ 10 ^ 5 * v3TProxy n p a := by
    have hpi_nn : 0 ≤ v3PiExtrap A₀ q s a := div_nonneg (tiltedWeight_pos hν_pos q a).le hZ_pos.le
    have h1 := mul_le_mul hk_le hpi_le hpi_nn (by positivity)
    have h2 : (11 / 10 : ℝ) * ((n : ℝ) / v3S0 n p) * (Real.exp 10 / Real.sqrt H)
        ≤ 10 ^ 5 * ((n : ℝ) / (v3S0 n p * Real.sqrt (2 * Real.pi * H))) := by
      have h3 : (11 / 10 : ℝ) * Real.exp 10 * Real.sqrt (2 * Real.pi * H) ≤ 10 ^ 5 * Real.sqrt H := by
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left he10 (by norm_num : (0 : ℝ) ≤ 11 / 10))
          hsqrt2pi_le (Real.sqrt_nonneg _) (by norm_num)
        nlinarith only [hmul, Real.sqrt_pos.mpr hH_pos]
      have hden_pos : 0 < v3S0 n p * Real.sqrt (2 * Real.pi * H) := mul_pos hs0_pos (Real.sqrt_pos.mpr (by positivity))
      rw [show (11 / 10 : ℝ) * ((n : ℝ) / v3S0 n p) * (Real.exp 10 / Real.sqrt H)
          = ((11 / 10 : ℝ) * Real.exp 10 * (n : ℝ)) / (v3S0 n p * Real.sqrt H) by ring,
        show 10 ^ 5 * ((n : ℝ) / (v3S0 n p * Real.sqrt (2 * Real.pi * H)))
          = (10 ^ 5 * (n : ℝ)) / (v3S0 n p * Real.sqrt (2 * Real.pi * H)) by ring,
        div_le_div_iff₀ (mul_pos hs0_pos (Real.sqrt_pos.mpr hH_pos)) hden_pos]
      have hrew_l : (11 / 10 : ℝ) * Real.exp 10 * (n : ℝ) * (v3S0 n p * Real.sqrt (2 * Real.pi * H))
          = ((11 / 10 : ℝ) * Real.exp 10 * Real.sqrt (2 * Real.pi * H)) * ((n : ℝ) * v3S0 n p) := by ring
      have hrew_r : 10 ^ 5 * (n : ℝ) * (v3S0 n p * Real.sqrt H) = (10 ^ 5 * Real.sqrt H) * ((n : ℝ) * v3S0 n p) := by ring
      rw [hrew_l, hrew_r]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    unfold v3TProxy
    have hmul2 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p))).le
    linarith only [h1, hmul2]
  have hT := hb.TProxy_le
  have hmulT := mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 10 ^ 5)
  have hrew : 10 ^ 5 * (10 ^ 4 * Real.sqrt (n : ℝ) / (L ^ 2 * Real.sqrt L))
      = 10 ^ 9 * Real.sqrt (n : ℝ) / (L ^ 2 * Real.sqrt L) := by ring
  linarith only [hvs_TProxy, hmulT, hrew]

/-- Sharp log-ratio of `k * v3PiExtrap A₀ q (n / k) a` to `v3TProxy n p a` whenever
`|(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 10 * Real.log L / L`:
`|Real.log ((k : ℝ) * v3PiExtrap A₀ (v3q p) ((n : ℝ) / (k : ℝ)) (v3ACut n p) / v3TProxy n p (v3ACut n p))|
  ≤ 100 * Real.log L / Real.sqrt H`. -/
theorem v3_top_pmf_ratio_v3TProxy {n A₀ k : ℕ} {p : ℝ}
    (hb : V3LargeSupplyBounds n p)
    (hA₀_lo : v3ACut n p - 1 ≤ A₀) (hA₀_hi : A₀ ≤ v3ACut n p)
    (hk : 1 ≤ k) (hs_sharp : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 10 * Real.log (v3L n) / v3L n) :
    |Real.log ((k : ℝ) * v3PiExtrap A₀ (v3q p) ((n : ℝ) / (k : ℝ)) (v3ACut n p) / v3TProxy n p (v3ACut n p))|
      ≤ 100 * Real.log (v3L n) / Real.sqrt (v3H p) := by
  set L := v3L n
  set q := v3q p
  set H := v3H p
  set a := v3ACut n p
  set s := (n : ℝ) / (k : ℝ)
  set ν := v3SaddleNu A₀ q s
  have hL : (10 ^ 6 : ℝ) ≤ L := hb.L_ge
  have hL_pos : 0 < L := by linarith only [hL]
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hb.q_lo
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hb.H_lo
  have hH_ge : (240000 : ℝ) ≤ H := by linarith only [hb.H_lo, hL]
  have hH_mul_q : H * q = 1 := by dsimp only [H, q, v3H]; exact one_div_mul_cancel hq_pos.ne'
  have hsqrtH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  have hsqrtH_ge : (480 : ℝ) ≤ Real.sqrt H := by
    rw [show (480 : ℝ) = Real.sqrt (480 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith only [hH_ge])
  have hlogL_ge : 10 ≤ Real.log L := by
    have h1 : Real.exp 10 ≤ (10 ^ 6 : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h10]; have := pow_le_pow_left₀ (Real.exp_pos 1).le he3 10; norm_num at this ⊢; linarith
    calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 10) (h1.trans hL)
  have hlogL_pos : 0 < Real.log L := by linarith only [hlogL_ge]
  have hlogL_le : Real.log L ≤ L / 500 := log_le_div_500 hL
  have hlogL_4 : Real.log L ≤ Real.sqrt H / 10 := v3_logL_le_sqrtH_div_10 hb
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    have hL0 : L = 0 := by dsimp only [L, v3L]; rw [hn0]; simp
    linarith only [hL, hL0]
  have hs0_pos : 0 < v3S0 n p := by nlinarith only [hb.s0_range_lo, hL]
  have hs_close : |s - v3S0 n p| ≤ 1 := hs_sharp.trans (by
    rw [div_le_iff₀ hL_pos]; linarith only [hlogL_le, hL])
  have hs_lo : L ^ 2 / 4 ≤ s := by
    have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
    linarith only [(abs_le.mp hs_close).1, hb.s0_range_lo, this]
  have hs_pos : 0 < s := by nlinarith only [hs_lo, hL]
  have hs_lt_A0 : s < (A₀ : ℝ) := by
    have h1000 : 1 ≤ a := by have := hb.a_nat_lo; omega
    have hA0_r : (a : ℝ) - 1 ≤ (A₀ : ℝ) := by
      have hcast : ((a - 1 : ℕ) : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_lo
      rw [Nat.cast_sub h1000, Nat.cast_one] at hcast; exact hcast
    linarith only [hb.a_lo, hA0_r, (abs_le.mp hs_close).2, hH_ge]
  have hA₀_ge1 : 1 ≤ A₀ := by have := hb.a_nat_lo; omega
  have hν_pos : 0 < ν := (v3SaddleNu_spec hA₀_ge1 q (div_pos hn_pos hk_pos) hs_lt_A0).1
  rcases v3SaddleNu_mode_approx hb hA₀_lo hA₀_hi (hs_close.trans (by norm_num)) with ⟨xstar, hmode, hx_s⟩
  have hxs_s0 : |xstar - v3S0 n p| ≤ 17 * Real.log L / Real.sqrt H := by
    have h10L : 10 * Real.log L / L ≤ Real.log L / Real.sqrt H := by
      rw [div_le_div_iff₀ hL_pos hsqrtH_pos]
      have hsq : Real.sqrt H ≤ Real.sqrt L := Real.sqrt_le_sqrt hb.H_hi
      have h10sq : 10 * Real.sqrt L ≤ L := by
        have h1 : (10 : ℝ) ≤ Real.sqrt L := by
          rw [show (10 : ℝ) = Real.sqrt 100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by linarith only [hL])
        have h2 := Real.mul_self_sqrt hL_pos.le
        nlinarith only [h1, h2, Real.sqrt_nonneg L]
      nlinarith only [hsq, h10sq, hlogL_pos]
    have h1 := abs_le.mp hx_s; have h2 := abs_le.mp hs_sharp
    have h17 : 16 * Real.log L / Real.sqrt H + Real.log L / Real.sqrt H = 17 * Real.log L / Real.sqrt H := by ring
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h10L, h17], by linarith only [h1.2, h2.2, h10L, h17]⟩
  have hxs_le_2 : |xstar - v3S0 n p| ≤ 2 := hxs_s0.trans (by
    rw [div_le_iff₀ hsqrtH_pos]; linarith only [hlogL_4, hsqrtH_pos])
  have hx_close : |xstar - v3S0 n p| ≤ 10 := hxs_le_2.trans (by norm_num)
  have hx_lo : L ^ 2 / 4 ≤ xstar := by
    have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
    linarith only [(abs_le.mp hx_close).1, hb.s0_range_lo, this]
  have hx10 : 10 ≤ xstar := by nlinarith only [hx_lo, hL]
  have hx_half_pos : 0 < xstar + 1 / 2 := by linarith only [hx10]
  set α := q + 1 / (xstar + 1 / 2)
  set istar := Nat.floor xstar
  set r₀ := tiltedWeight ν q istar * Real.exp ((α / 2) * ((istar : ℝ) - xstar) ^ 2)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hr0_pos : 0 < r₀ := mul_pos (tiltedWeight_pos hν_pos q istar) (Real.exp_pos _)
  have hZ_pos : 0 < tiltedZ A₀ ν q := tiltedZ_pos A₀ hν_pos q
  have hG_pos : 0 < Real.sqrt (2 * Real.pi / α) := Real.sqrt_pos.mpr (by positivity)
  -- Decompose `log((k * π_a) / TProxy)` into 5 tiny pieces!
  have hdecomp :
      Real.log ((k : ℝ) * v3PiExtrap A₀ q s a / v3TProxy n p a)
        = Real.log (v3S0 n p / s)
          + Real.log (tiltedWeight ν q a / (r₀ * Real.exp (-(α / 2) * ((a : ℝ) - xstar) ^ 2)))
          - Real.log (tiltedZ A₀ ν q / (r₀ * Real.sqrt (2 * Real.pi / α)))
          + (1 / 2) * Real.log (α * H)
          + (((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p) - (α / 2) * ((a : ℝ) - xstar) ^ 2) := by
    unfold v3PiExtrap v3TProxy
    have hT_pos : 0 < (n : ℝ) / (v3S0 n p * Real.sqrt (2 * Real.pi * H))
        * Real.exp (-((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p)) := by positivity
    have hw_pos : 0 < tiltedWeight ν q a := tiltedWeight_pos hν_pos q a
    have hsqrt_rat : Real.sqrt (2 * Real.pi * H) / Real.sqrt (2 * Real.pi / α) = Real.sqrt (α * H) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1; field_simp [hα_pos.ne', Real.pi_pos.ne']
    have harg_eq :
        (k : ℝ) * (tiltedWeight ν q a / tiltedZ A₀ ν q)
            / ((n : ℝ) / (v3S0 n p * Real.sqrt (2 * Real.pi * H))
                * Real.exp (-((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p)))
          = (v3S0 n p / s)
            * (tiltedWeight ν q a / (r₀ * Real.exp (-(α / 2) * ((a : ℝ) - xstar) ^ 2)))
            / (tiltedZ A₀ ν q / (r₀ * Real.sqrt (2 * Real.pi / α)))
            * Real.sqrt (α * H)
            * Real.exp (((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p) - (α / 2) * ((a : ℝ) - xstar) ^ 2) := by
      rw [← hsqrt_rat, Real.exp_sub]
      dsimp only [s]
      have he1 : Real.exp (-((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p))
          = (Real.exp (((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have he2 : Real.exp (-(α / 2) * ((a : ℝ) - xstar) ^ 2)
          = (Real.exp ((α / 2) * ((a : ℝ) - xstar) ^ 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [he1, he2]
      field_simp [hk_pos.ne', hn_pos.ne', hs0_pos.ne', hZ_pos.ne', hr0_pos.ne', hG_pos.ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * H)).ne',
        (Real.exp_pos _).ne']
    rw [harg_eq,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_exp]
    ring
  -- Piece 1: `|log(s₀ / s)| ≤ log L / √H`:
  have hp1 : |Real.log (v3S0 n p / s)| ≤ Real.log L / Real.sqrt H := by
    have hrat : |v3S0 n p / s - 1| ≤ 1 / 2 := by
      rw [show v3S0 n p / s - 1 = (v3S0 n p - s) / s by field_simp [hs_pos.ne'], abs_div, abs_of_pos hs_pos,
        abs_sub_comm, div_le_iff₀ hs_pos]
      have : 1 ≤ s / 2 := by nlinarith only [hs_lo, hL]
      linarith only [hs_close, this]
    have hlog := log_one_add_sub_abs_le hrat
    have hrew : 1 + (v3S0 n p / s - 1) = v3S0 n p / s := by ring
    rw [hrew] at hlog
    have h1 : |Real.log (v3S0 n p / s)| ≤ 2 * |v3S0 n p / s - 1| := by
      rw [← sq_abs] at hlog
      have hsq : |v3S0 n p / s - 1| ^ 2 ≤ |v3S0 n p / s - 1| := by nlinarith only [hrat, abs_nonneg (v3S0 n p / s - 1)]
      have htri := abs_sub_abs_le_abs_sub (Real.log (v3S0 n p / s)) (v3S0 n p / s - 1)
      linarith only [hlog, hsq, htri]
    have h2 : 2 * |v3S0 n p / s - 1| ≤ Real.log L / Real.sqrt H := by
      rw [show v3S0 n p / s - 1 = (v3S0 n p - s) / s by field_simp [hs_pos.ne'], abs_div, abs_of_pos hs_pos,
        abs_sub_comm]
      calc 2 * (|s - v3S0 n p| / s) ≤ 2 * (1 / (L ^ 2 / 4)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hs_close (by positivity) hs_lo) (by norm_num)
        _ = 8 / L ^ 2 := by ring
        _ ≤ Real.log L / Real.sqrt H := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) hsqrtH_pos]
            have hsq : Real.sqrt H ≤ L := by
              have h1' : Real.sqrt H ≤ Real.sqrt L := Real.sqrt_le_sqrt hb.H_hi
              have h2' := Real.mul_self_sqrt hL_pos.le
              nlinarith only [h1', h2', hL, Real.sqrt_nonneg L]
            nlinarith only [hsq, hlogL_ge, hL]
    linarith only [h1, h2]
  -- Piece 2: pointwise quadratic error at `i = a`: `≤ Real.log L / √H`:
  have hp2 : |Real.log (tiltedWeight ν q a / (r₀ * Real.exp (-(α / 2) * ((a : ℝ) - xstar) ^ 2)))|
      ≤ Real.log L / Real.sqrt H := by
    have ha_dist_lo : 2 * H - 5 ≤ (a : ℝ) - xstar := by linarith only [hb.a_lo, (abs_le.mp hxs_le_2).2]
    have ha_dist_hi : (a : ℝ) - xstar ≤ 2 * H + 6 := by linarith only [hb.a_hi, (abs_le.mp hxs_le_2).1]
    have ha_quarter : |(a : ℝ) - xstar| ≤ (xstar + 1 / 2) / 4 := by
      have h1 : |(a : ℝ) - xstar| ≤ 2 * H + 6 := abs_le.mpr ⟨by linarith only [ha_dist_lo, hH_ge], ha_dist_hi⟩
      have h2 : 2 * L + 6 ≤ L ^ 2 / 16 := by nlinarith only [hL]
      linarith only [h1, hb.H_hi, h2, hx_lo]
    have hquad := log_tiltedWeight_ratio_quad_approx hν_pos hq_pos hx10 hmode a ha_quarter
    have hlog_rew :
        Real.log (tiltedWeight ν q a / (r₀ * Real.exp (-(α / 2) * ((a : ℝ) - xstar) ^ 2)))
          = (Real.log (tiltedWeight ν q a) - Real.log (tiltedWeight ν q istar))
            + (α / 2) * (((a : ℝ) - xstar) ^ 2 - ((istar : ℝ) - xstar) ^ 2) := by
      dsimp only [r₀]
      rw [Real.log_div (tiltedWeight_pos hν_pos q a).ne' (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (tiltedWeight_pos hν_pos q istar).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]; ring
    rw [hlog_rew]
    refine hquad.trans ?_
    have h1 : |(a : ℝ) - xstar| + 1 ≤ 3 * L := by
      have := abs_le.mpr ⟨by linarith only [ha_dist_lo, hH_ge], ha_dist_hi⟩
      linarith only [this, hb.H_hi, hL]
    have hnum : (|(a : ℝ) - xstar| + 1) ^ 3 ≤ 27 * L ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) h1 3
      linarith only [this, show (3 * L) ^ 3 = 27 * L ^ 3 by ring]
    have hden : (L ^ 2 / 4) ^ 2 ≤ (xstar + 1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hx_lo]) 2
    calc (|(a : ℝ) - xstar| + 1) ^ 3 / (xstar + 1 / 2) ^ 2
        ≤ (27 * L ^ 3) / (L ^ 2 / 4) ^ 2 := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 432 / L := by field_simp [hL_pos.ne']; ring
      _ ≤ Real.log L / Real.sqrt H := by
          rw [div_le_div_iff₀ hL_pos hsqrtH_pos]
          have hsq : Real.sqrt H ≤ Real.sqrt L := Real.sqrt_le_sqrt hb.H_hi
          have h1' : 432 * Real.sqrt L ≤ 10 * L := by
            have h44 : (44 : ℝ) ≤ Real.sqrt L := by
              rw [show (44 : ℝ) = Real.sqrt 1936 by rw [show (1936 : ℝ) = 44 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
              exact Real.sqrt_le_sqrt (by linarith only [hL])
            have h2' := Real.mul_self_sqrt hL_pos.le
            nlinarith only [h44, h2', Real.sqrt_nonneg L]
          nlinarith only [hsq, h1', hlogL_ge, hL_pos]
  -- Piece 3: `|log(Z / (r₀ * G_int))| ≤ Real.log L / √H`:
  have hp3 : |Real.log (tiltedZ A₀ ν q / (r₀ * Real.sqrt (2 * Real.pi / α)))| ≤ Real.log L / Real.sqrt H := by
    have hZ_rel := (tilted_gaussian_Z_and_mean hb hA₀_lo hA₀_hi hν_pos hx_close hmode).1
    have h50 : 50 * Real.log L / H ≤ 1 / 2 := by
      rw [div_le_iff₀ hH_pos]
      have hsq := Real.mul_self_sqrt hH_pos.le
      nlinarith only [hlogL_4, hsqrtH_ge, hsq]
    have hlog := log_one_add_sub_abs_le (hZ_rel.trans h50)
    have hrew : 1 + (tiltedZ A₀ ν q / (r₀ * Real.sqrt (2 * Real.pi / α)) - 1)
        = tiltedZ A₀ ν q / (r₀ * Real.sqrt (2 * Real.pi / α)) := by ring
    rw [hrew] at hlog
    have h1 : |Real.log (tiltedZ A₀ ν q / (r₀ * Real.sqrt (2 * Real.pi / α)))|
        ≤ 2 * (50 * Real.log L / H) := by
      set u := tiltedZ A₀ ν q / (r₀ * Real.sqrt (2 * Real.pi / α)) - 1
      rw [← sq_abs] at hlog
      have hu : |u| ≤ 50 * Real.log L / H := hZ_rel
      have hsq : |u| ^ 2 ≤ |u| := by nlinarith only [hu, h50, abs_nonneg u]
      have htri := abs_sub_abs_le_abs_sub (Real.log (tiltedZ A₀ ν q / (r₀ * Real.sqrt (2 * Real.pi / α)))) u
      linarith only [hlog, hsq, htri, hu]
    have h2 : 2 * (50 * Real.log L / H) ≤ Real.log L / Real.sqrt H := by
      rw [show 2 * (50 * Real.log L / H) = (100 * Real.log L) / H by ring,
        div_le_div_iff₀ hH_pos hsqrtH_pos]
      have hmul : 100 * Real.sqrt H ≤ H := by
        have hsq := Real.mul_self_sqrt hH_pos.le
        nlinarith only [hsqrtH_ge, hsq, hsqrtH_pos]
      nlinarith only [hmul, hlogL_pos]
    linarith only [h1, h2]
  -- Piece 4: `|(1/2) * log(α * H)| ≤ Real.log L / √H`:
  have hp4 : |(1 / 2) * Real.log (α * H)| ≤ Real.log L / Real.sqrt H := by
    have hαH_eq : α * H = 1 + H / (xstar + 1 / 2) := by
      dsimp only [α]; rw [add_mul, mul_comm q H, hH_mul_q]; ring
    have hge1 : 1 ≤ α * H := by rw [hαH_eq]; linarith only [div_pos hH_pos hx_half_pos]
    have hle : Real.log (α * H) ≤ H / (xstar + 1 / 2) := by
      have h1 := Real.log_le_sub_one_of_pos (mul_pos hα_pos hH_pos)
      rw [hαH_eq] at h1 ⊢; linarith only [h1]
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hge1))]
    have h2 : (1 / 2 : ℝ) * (H / (xstar + 1 / 2)) ≤ 2 / L := by
      have hden : L ^ 2 / 4 ≤ xstar + 1 / 2 := by linarith only [hx_lo]
      calc (1 / 2 : ℝ) * (H / (xstar + 1 / 2)) ≤ (1 / 2 : ℝ) * (L / (L ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ hL_pos.le hb.H_hi (by positivity) hden) (by norm_num)
        _ = 2 / L := by field_simp [hL_pos.ne']; ring
    have h3 : 2 / L ≤ Real.log L / Real.sqrt H := by
      rw [div_le_div_iff₀ hL_pos hsqrtH_pos]
      have hsq : Real.sqrt H ≤ L := by
        have h1' : Real.sqrt H ≤ Real.sqrt L := Real.sqrt_le_sqrt hb.H_hi
        have h2' := Real.mul_self_sqrt hL_pos.le
        nlinarith only [h1', h2', hL, Real.sqrt_nonneg L]
      nlinarith only [hsq, hlogL_ge, hL_pos]
    linarith only [hle, h2, h3]
  -- Piece 5: quadratic shift `|((a - s₀)^2 / 2) * (1/H + 1/s₀) - (α / 2) * (a - x_*)^2| ≤ 90 * Real.log L / √H`:
  have hp5 : |((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p) - (α / 2) * ((a : ℝ) - xstar) ^ 2|
      ≤ 90 * Real.log L / Real.sqrt H := by
    have hdiff_sq : |((a : ℝ) - v3S0 n p) ^ 2 - ((a : ℝ) - xstar) ^ 2| ≤ 85 * H * Real.log L / Real.sqrt H := by
      have hfac : ((a : ℝ) - v3S0 n p) ^ 2 - ((a : ℝ) - xstar) ^ 2
          = (xstar - v3S0 n p) * (2 * (a : ℝ) - xstar - v3S0 n p) := by ring
      rw [hfac, abs_mul]
      have h2 : |2 * (a : ℝ) - xstar - v3S0 n p| ≤ 5 * H := by
        have hxs := abs_le.mp hxs_le_2
        exact abs_le.mpr ⟨by linarith only [hb.a_lo, hxs.2, hH_ge], by linarith only [hb.a_hi, hxs.1, hH_ge]⟩
      have hmul := mul_le_mul hxs_s0 h2 (abs_nonneg _) (by positivity)
      linarith only [hmul, show 17 * Real.log L / Real.sqrt H * (5 * H) = 85 * H * Real.log L / Real.sqrt H by ring]
    have hq_part : |(q / 2) * (((a : ℝ) - v3S0 n p) ^ 2 - ((a : ℝ) - xstar) ^ 2)| ≤ 45 * Real.log L / Real.sqrt H := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < q / 2)]
      have h1 := mul_le_mul_of_nonneg_left hdiff_sq (by positivity : 0 ≤ q / 2)
      have h2 : (q / 2) * (85 * H * Real.log L / Real.sqrt H) = (85 / 2 : ℝ) * (H * q) * (Real.log L / Real.sqrt H) := by ring
      rw [hH_mul_q, mul_one] at h2
      have h45 : 45 * Real.log L / Real.sqrt H = 45 * (Real.log L / Real.sqrt H) := by ring
      have hnn : 0 ≤ Real.log L / Real.sqrt H := by positivity
      linarith only [h1, h2, h45, hnn]
    have hinv_part : |((a : ℝ) - v3S0 n p) ^ 2 / (2 * v3S0 n p) - ((a : ℝ) - xstar) ^ 2 / (2 * (xstar + 1 / 2))|
        ≤ 45 * Real.log L / Real.sqrt H := by
      have hrew : ((a : ℝ) - v3S0 n p) ^ 2 / (2 * v3S0 n p) - ((a : ℝ) - xstar) ^ 2 / (2 * (xstar + 1 / 2))
          = ((((a : ℝ) - v3S0 n p) ^ 2 - ((a : ℝ) - xstar) ^ 2) * (xstar + 1 / 2)
              + ((a : ℝ) - xstar) ^ 2 * (xstar + 1 / 2 - v3S0 n p))
            / (2 * v3S0 n p * (xstar + 1 / 2)) := by
        field_simp [hs0_pos.ne', hx_half_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 2 * v3S0 n p * (xstar + 1 / 2))]
      have ha_x_sq : ((a : ℝ) - xstar) ^ 2 ≤ 9 * H ^ 2 := by
        have h1 : |(a : ℝ) - xstar| ≤ 3 * H := abs_le.mpr ⟨by linarith only [hb.a_lo, (abs_le.mp hxs_le_2).2, hH_ge],
          by linarith only [hb.a_hi, (abs_le.mp hxs_le_2).1, hH_ge]⟩
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        linarith only [this, show (3 * H) ^ 2 = 9 * H ^ 2 by ring]
      have hnum1 : |(((a : ℝ) - v3S0 n p) ^ 2 - ((a : ℝ) - xstar) ^ 2) * (xstar + 1 / 2)|
          ≤ (85 * H * Real.log L / Real.sqrt H) * (xstar + 1 / 2) := by
        rw [abs_mul, abs_of_pos hx_half_pos]
        exact mul_le_mul_of_nonneg_right hdiff_sq hx_half_pos.le
      have hnum2 : |((a : ℝ) - xstar) ^ 2 * (xstar + 1 / 2 - v3S0 n p)| ≤ (9 * H ^ 2) * 3 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have h3 : |xstar + 1 / 2 - v3S0 n p| ≤ 3 := by
          have := abs_le.mp hxs_le_2; exact abs_le.mpr ⟨by linarith only [this.1], by linarith only [this.2]⟩
        exact mul_le_mul ha_x_sq h3 (abs_nonneg _) (by positivity)
      have h1 : (85 * H * Real.log L / Real.sqrt H) * (xstar + 1 / 2) / (2 * v3S0 n p * (xstar + 1 / 2))
          ≤ Real.log L / Real.sqrt H := by
        have hsimp : (85 * H * Real.log L / Real.sqrt H) * (xstar + 1 / 2) / (2 * v3S0 n p * (xstar + 1 / 2))
            = (85 * H / (2 * v3S0 n p)) * (Real.log L / Real.sqrt H) := by
          field_simp [hx_half_pos.ne', hs0_pos.ne', hsqrtH_pos.ne']
        rw [hsimp]
        have hle1 : 85 * H / (2 * v3S0 n p) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith only [hb.H_hi, hb.s0_range_lo, hL]
        have hnn : 0 ≤ Real.log L / Real.sqrt H := by positivity
        nlinarith only [hle1, hnn]
      have h2 : (9 * H ^ 2) * 3 / (2 * v3S0 n p * (xstar + 1 / 2)) ≤ Real.log L / Real.sqrt H := by
        have hden : 2 * (L ^ 2 / 3) * (L ^ 2 / 4) ≤ 2 * v3S0 n p * (xstar + 1 / 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hb.s0_range_lo (by norm_num)) (by linarith only [hx_lo]) (by positivity) (by positivity)
        have hH2 : H ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hH_pos.le hb.H_hi 2
        calc (9 * H ^ 2) * 3 / (2 * v3S0 n p * (xstar + 1 / 2))
            ≤ (27 * L ^ 2) / (2 * (L ^ 2 / 3) * (L ^ 2 / 4)) :=
              div_le_div₀ (by positivity) (by linarith only [hH2]) (by positivity) hden
          _ = 162 / L ^ 2 := by field_simp [hL_pos.ne']; ring
          _ ≤ Real.log L / Real.sqrt H := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) hsqrtH_pos]
              have hsq : Real.sqrt H ≤ L := by
                have h1' : Real.sqrt H ≤ Real.sqrt L := Real.sqrt_le_sqrt hb.H_hi
                have h2' := Real.mul_self_sqrt hL_pos.le
                nlinarith only [h1', h2', hL, Real.sqrt_nonneg L]
              nlinarith only [hsq, hlogL_ge, hL]
      have htri := (abs_add_le _ _).trans (add_le_add hnum1 hnum2)
      have hdiv := div_le_div_of_nonneg_right htri (by positivity : 0 ≤ 2 * v3S0 n p * (xstar + 1 / 2))
      rw [add_div] at hdiv
      have h45 : 45 * Real.log L / Real.sqrt H = 45 * (Real.log L / Real.sqrt H) := by ring
      have hnn : 0 ≤ Real.log L / Real.sqrt H := by positivity
      linarith only [hdiv, h1, h2, h45, hnn]
    have hq_eq : 1 / H = q := by field_simp [hH_pos.ne']; linarith only [hH_mul_q]
    have hsplit :
        ((a : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / H + 1 / v3S0 n p) - (α / 2) * ((a : ℝ) - xstar) ^ 2
          = (q / 2) * (((a : ℝ) - v3S0 n p) ^ 2 - ((a : ℝ) - xstar) ^ 2)
            + (((a : ℝ) - v3S0 n p) ^ 2 / (2 * v3S0 n p) - ((a : ℝ) - xstar) ^ 2 / (2 * (xstar + 1 / 2))) := by
      dsimp only [α]; rw [hq_eq]; field_simp [hs0_pos.ne', hx_half_pos.ne']; ring
    rw [hsplit]
    have h90 : 45 * Real.log L / Real.sqrt H + 45 * Real.log L / Real.sqrt H = 90 * Real.log L / Real.sqrt H := by ring
    exact ((abs_add_le _ _).trans (add_le_add hq_part hinv_part)).trans (by linarith only [h90])
  rw [hdecomp]
  have h1 := abs_le.mp hp1; have h2 := abs_le.mp hp2; have h3 := abs_le.mp hp3
  have h4 := abs_le.mp hp4; have h5 := abs_le.mp hp5
  have hsum : Real.log L / Real.sqrt H + Real.log L / Real.sqrt H + Real.log L / Real.sqrt H
      + Real.log L / Real.sqrt H + 90 * Real.log L / Real.sqrt H ≤ 100 * Real.log L / Real.sqrt H := by
    have hnn : 0 ≤ Real.log L / Real.sqrt H := by positivity
    have hrew : Real.log L / Real.sqrt H + Real.log L / Real.sqrt H + Real.log L / Real.sqrt H
        + Real.log L / Real.sqrt H + 90 * Real.log L / Real.sqrt H = 94 * (Real.log L / Real.sqrt H) := by ring
    have h100 : 100 * Real.log L / Real.sqrt H = 100 * (Real.log L / Real.sqrt H) := by ring
    linarith only [hnn, hrew, h100]
  exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.2, h4.1, h5.1, hsum],
    by linarith only [h1.2, h2.2, h3.1, h4.2, h5.2, hsum]⟩

/-- **Mean-Value Tilt Lipschitz Bound:**
For `s₁ ≤ s₂` both within `2` of `v3S0 n p` and `A₀ ∈ {a - 1, a}`,
`0 ≤ Real.log (v3SaddleNu A₀ q s₂) - Real.log (v3SaddleNu A₀ q s₁) ≤ (120 / v3H p) * (s₂ - s₁)`. -/
theorem v3_saddleNu_log_lip {n A₀ : ℕ} {p s₁ s₂ : ℝ}
    (hb : V3LargeSupplyBounds n p)
    (hA₀_lo : v3ACut n p - 1 ≤ A₀) (hA₀_hi : A₀ ≤ v3ACut n p)
    (hs1 : |s₁ - v3S0 n p| ≤ 2) (hs2 : |s₂ - v3S0 n p| ≤ 2) (hle : s₁ ≤ s₂) :
    0 ≤ Real.log (v3SaddleNu A₀ (v3q p) s₂) - Real.log (v3SaddleNu A₀ (v3q p) s₁)
      ∧ Real.log (v3SaddleNu A₀ (v3q p) s₂) - Real.log (v3SaddleNu A₀ (v3q p) s₁)
          ≤ (120 / v3H p) * (s₂ - s₁) := by
  set L := v3L n
  set q := v3q p
  set H := v3H p
  set ν₁ := v3SaddleNu A₀ q s₁
  set ν₂ := v3SaddleNu A₀ q s₂
  have hL : (10 ^ 6 : ℝ) ≤ L := hb.L_ge
  have hL_pos : 0 < L := by linarith only [hL]
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hb.q_lo
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hb.H_lo
  have hH_ge : (240000 : ℝ) ≤ H := by linarith only [hb.H_lo, hL]
  have hA₀_ge1 : 1 ≤ A₀ := by have := hb.a_nat_lo; omega
  have hspec : ∀ s : ℝ, |s - v3S0 n p| ≤ 2 → 0 < s ∧ s < (A₀ : ℝ) := fun s hs => by
    have hlo : L ^ 2 / 4 ≤ s := by
      have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
      linarith only [(abs_le.mp hs).1, hb.s0_range_lo, this]
    have h1000 : 1 ≤ v3ACut n p := by have := hb.a_nat_lo; omega
    have hA0_r : (v3ACut n p : ℝ) - 1 ≤ (A₀ : ℝ) := by
      have hcast : ((v3ACut n p - 1 : ℕ) : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_lo
      rw [Nat.cast_sub h1000, Nat.cast_one] at hcast; exact hcast
    exact ⟨by nlinarith only [hlo, hL], by linarith only [hb.a_lo, hA0_r, (abs_le.mp hs).2, hH_ge]⟩
  have hν1 := v3SaddleNu_spec hA₀_ge1 q (hspec s₁ hs1).1 (hspec s₁ hs1).2
  have hν2 := v3SaddleNu_spec hA₀_ge1 q (hspec s₂ hs2).1 (hspec s₂ hs2).2
  let Mfun : ℝ → ℝ := fun t => finMean A₀ (tiltedPMF A₀ (Real.exp t) q)
  have hM_smono : StrictMono Mfun := strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_finMean_tiltedPMF_exp A₀ q t).deriv]
    exact finVariance_tiltedPMF_pos hA₀_ge1 (Real.exp_pos t) q
  set t₁ := Real.log ν₁
  set t₂ := Real.log ν₂
  have hMt1 : Mfun t₁ = s₁ := by dsimp only [Mfun, t₁]; rw [Real.exp_log hν1.1]; exact hν1.2
  have hMt2 : Mfun t₂ = s₂ := by dsimp only [Mfun, t₂]; rw [Real.exp_log hν2.1]; exact hν2.2
  have ht_le : t₁ ≤ t₂ := by
    by_contra hlt; push Not at hlt
    have := hM_smono hlt
    rw [hMt1, hMt2] at this; linarith only [this, hle]
  refine ⟨by linarith only [ht_le], ?_⟩
  rcases eq_or_lt_of_le ht_le with heq | hlt
  · rw [heq, sub_self]; exact mul_nonneg (by positivity) (by linarith only [hle])
  -- Apply MVT to `Mfun` on `[t₁, t₂]`:
  rcases exists_hasDerivAt_eq_slope Mfun (fun t => finVariance A₀ (tiltedPMF A₀ (Real.exp t) q)) hlt
      (fun t _ => (hasDerivAt_finMean_tiltedPMF_exp A₀ q t).continuousAt.continuousWithinAt)
      (fun t _ => hasDerivAt_finMean_tiltedPMF_exp A₀ q t) with ⟨c, hc_mem, hc_eq⟩
  -- Find continuous mode `xstar` with `f(xstar) = c` and `|xstar - s₀| ≤ 10`:
  rcases v3SaddleNu_mode_approx hb hA₀_lo hA₀_hi (hs1.trans (by norm_num)) with ⟨x₁, hmode1, hx1⟩
  rcases v3SaddleNu_mode_approx hb hA₀_lo hA₀_hi (hs2.trans (by norm_num)) with ⟨x₂, hmode2, hx2⟩
  have hlogL_4 : Real.log L ≤ Real.sqrt H / 10 := v3_logL_le_sqrtH_div_10 hb
  have hsqrtH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  have h16 : 16 * Real.log L / Real.sqrt H ≤ 2 := by rw [div_le_iff₀ hsqrtH_pos]; linarith only [hlogL_4, hsqrtH_pos]
  have hx1_c : |x₁ - v3S0 n p| ≤ 10 := by
    have h1 := abs_le.mp hs1; have h2 := abs_le.mp (hx1.trans h16)
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
  have hx2_c : |x₂ - v3S0 n p| ≤ 10 := by
    have h1 := abs_le.mp hs2; have h2 := abs_le.mp (hx2.trans h16)
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
  let f : ℝ → ℝ := fun x => q * (x - 1 / 2) + Real.log (x + 1 / 2)
  have hx1_pos : 0 < x₁ + 1 / 2 := by
    have hlo : L ^ 2 / 4 ≤ x₁ := by
      have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
      linarith only [(abs_le.mp hx1_c).1, hb.s0_range_lo, this]
    nlinarith only [hlo, hL]
  have hx1_le_x2 : x₁ ≤ x₂ := by
    by_contra hgt; push Not at hgt
    have hx2_pos : 0 < x₂ + 1 / 2 := by
      have hlo : L ^ 2 / 4 ≤ x₂ := by
        have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
        linarith only [(abs_le.mp hx2_c).1, hb.s0_range_lo, this]
      nlinarith only [hlo, hL]
    have hlog_lt : Real.log (x₂ + 1 / 2) < Real.log (x₁ + 1 / 2) := Real.log_lt_log hx2_pos (by linarith only [hgt])
    have hf_lt : f x₂ < f x₁ := by dsimp only [f]; nlinarith only [hq_pos, hgt, hlog_lt]
    have hm1 : t₁ = f x₁ := hmode1
    have hm2 : t₂ = f x₂ := hmode2
    linarith only [hf_lt, hm1, hm2, hlt]
  have hf_cont : ContinuousOn f (Set.Icc x₁ x₂) :=
    ContinuousOn.add (Continuous.continuousOn (by fun_prop))
      (ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun x hx => by linarith only [hx.1, hx1_pos])
  have hc_in : c ∈ Set.Icc (f x₁) (f x₂) := by
    have hm1 : f x₁ = t₁ := hmode1.symm; have hm2 : f x₂ = t₂ := hmode2.symm
    rw [hm1, hm2]; exact ⟨hc_mem.1.le, hc_mem.2.le⟩
  rcases intermediate_value_Icc hx1_le_x2 hf_cont hc_in with ⟨xc, hxc_mem, hfxc⟩
  have hxc_c : |xc - v3S0 n p| ≤ 10 :=
    abs_le.mpr ⟨by linarith only [hxc_mem.1, (abs_le.mp hx1_c).1], by linarith only [hxc_mem.2, (abs_le.mp hx2_c).2]⟩
  have hvar_ge : H / 120 ≤ finVariance A₀ (tiltedPMF A₀ (Real.exp c) q) :=
    v3_finVariance_tiltedPMF_ge hb hA₀_lo hA₀_hi (Real.exp_pos c) hxc_c (by rw [Real.log_exp]; exact hfxc.symm)
  rw [hMt1, hMt2, eq_div_iff (by linarith only [hlt])] at hc_eq
  have hprod : (H / 120) * (t₂ - t₁) ≤ s₂ - s₁ := by
    have := mul_le_mul_of_nonneg_right hvar_ge (show 0 ≤ t₂ - t₁ by linarith only [hlt])
    linarith only [this, hc_eq]
  rw [show (120 / H) * (s₂ - s₁) = (120 * (s₂ - s₁)) / H by ring, le_div_iff₀ hH_pos]
  linarith only [hprod]

/-! ### Part 3: Band Bounds, `v3SInt` / `v3TiltedPot` Slope, Center `v3ZCenter`, and Potential Bridge -/

/-- The canonical band `[v3BandLo n p, v3BandHi n p]` is nonempty, positive, and every `k`
in `[v3BandLo n p, v3BandHi n p + 1]` satisfies `|(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 2`. -/
theorem v3Band_basic {n : ℕ} {p : ℝ} (hb : V3LargeSupplyBounds n p) :
    1000 ≤ v3BandLo n p
      ∧ v3BandLo n p ≤ v3BandHi n p
      ∧ (∀ k, v3BandLo n p ≤ k → k ≤ v3BandHi n p + 1 → |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 2) := by
  set L := v3L n
  set s₀ := v3S0 n p
  have hL : (10 ^ 6 : ℝ) ≤ L := hb.L_ge
  have hL_pos : 0 < L := by linarith only [hL]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    have hL0 : L = 0 := by dsimp only [L, v3L]; rw [hn0]; simp
    linarith only [hL, hL0]
  have hn_exp : (n : ℝ) = Real.exp L := (Real.exp_log hn_pos).symm
  have hs0_lo : L ^ 2 / 3 ≤ s₀ := hb.s0_range_lo
  have hs0_hi : s₀ ≤ 2 * L ^ 2 := hb.s0_range_hi
  have hs0_ge10 : 10 ≤ s₀ := by nlinarith only [hs0_lo, hL]
  have hs0_pos : 0 < s₀ := by linarith only [hs0_ge10]
  have hL10_lt_n : L ^ 10 < (n : ℝ) := by
    have h1 : 10 * Real.log L < L := by linarith only [log_le_div_500 hL, hL]
    rw [hn_exp, show L ^ 10 = Real.exp (10 * Real.log L) by
      rw [show (10 : ℝ) * Real.log L = ((10 : ℕ) : ℝ) * Real.log L by norm_num,
        Real.exp_natCast_mul, Real.exp_log hL_pos]]
    exact Real.exp_lt_exp.mpr h1
  have hlo_ge_L6 : L ^ 6 ≤ (n : ℝ) / (s₀ + 1) := by
    rw [le_div_iff₀ (by linarith only [hs0_pos])]
    have h1 : L ^ 6 * (s₀ + 1) ≤ L ^ 6 * (3 * L ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hs0_hi, hL]) (by positivity)
    have h2 : L ^ 6 * (3 * L ^ 2) = 3 * L ^ 8 := by ring
    have h3 : 3 * L ^ 8 ≤ L ^ 10 := by
      have : (3 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
      have := mul_le_mul_of_nonneg_right this (pow_nonneg hL_pos.le 8)
      linarith only [this, show L ^ 2 * L ^ 8 = L ^ 10 by ring]
    linarith only [h1, h2, h3, hL10_lt_n]
  have hbandLo_ge : 1000 ≤ v3BandLo n p := by
    unfold v3BandLo
    refine Nat.le_floor ?_
    have : (1000 : ℝ) ≤ L ^ 6 := by
      have h1 : (10 : ℝ) ≤ L := by linarith only [hL]
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) h1 6
      norm_num at this ⊢; linarith
    exact this.trans hlo_ge_L6
  have hmax_eq : max (1 : ℝ) (s₀ - 1) = s₀ - 1 := max_eq_right (by linarith only [hs0_ge10])
  have hbandLo_le_Hi : v3BandLo n p ≤ v3BandHi n p := by
    unfold v3BandLo v3BandHi
    have h1 : (Nat.floor ((n : ℝ) / (s₀ + 1)) : ℝ) ≤ (n : ℝ) / (s₀ + 1) := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) / (s₀ + 1) ≤ (n : ℝ) / max 1 (s₀ - 1) := by
      rw [hmax_eq]; exact div_le_div_of_nonneg_left hn_pos.le (by linarith only [hs0_ge10]) (by linarith)
    have h3 : (n : ℝ) / max 1 (s₀ - 1) ≤ (Nat.ceil ((n : ℝ) / max 1 (s₀ - 1)) : ℝ) := Nat.le_ceil _
    exact_mod_cast (h1.trans (h2.trans h3))
  refine ⟨hbandLo_ge, hbandLo_le_Hi, fun k hk1 hk2 => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge_lo : (n : ℝ) / (s₀ + 1) - 1 < (k : ℝ) := by
    have h1 : (n : ℝ) / (s₀ + 1) - 1 < (v3BandLo n p : ℝ) := by
      unfold v3BandLo; linarith only [Nat.lt_floor_add_one ((n : ℝ) / (s₀ + 1))]
    have h2 : (v3BandLo n p : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith only [h1, h2]
  have hk_le_hi : (k : ℝ) < (n : ℝ) / (s₀ - 1) + 2 := by
    have h1 : (v3BandHi n p : ℝ) < (n : ℝ) / (s₀ - 1) + 1 := by
      unfold v3BandHi; rw [hmax_eq]
      exact Nat.ceil_lt_add_one (div_nonneg hn_pos.le (by linarith only [hs0_ge10]))
    have h2 : (k : ℝ) ≤ (v3BandHi n p : ℝ) + 1 := by exact_mod_cast hk2
    linarith only [h1, h2]
  have hupper : (n : ℝ) / (k : ℝ) ≤ s₀ + 2 := by
    rw [div_le_iff₀ hk_pos]
    have h1 : (n : ℝ) / (s₀ + 2) ≤ (n : ℝ) / (s₀ + 1) - 1 := by
      have hdiff : (n : ℝ) / (s₀ + 1) - (n : ℝ) / (s₀ + 2) = (n : ℝ) / ((s₀ + 1) * (s₀ + 2)) := by
        field_simp [(show s₀ + 1 ≠ 0 by positivity), (show s₀ + 2 ≠ 0 by positivity)]; ring
      have hge1 : 1 ≤ (n : ℝ) / ((s₀ + 1) * (s₀ + 2)) := by
        rw [one_le_div (by positivity)]
        have h1' : (s₀ + 1) * (s₀ + 2) ≤ (3 * L ^ 2) * (3 * L ^ 2) :=
          mul_le_mul (by nlinarith only [hs0_hi, hL]) (by nlinarith only [hs0_hi, hL]) (by positivity) (by positivity)
        have h2' : (3 * L ^ 2) * (3 * L ^ 2) = 9 * L ^ 4 := by ring
        have h3' : 9 * L ^ 4 ≤ L ^ 10 := by
          have : (9 : ℝ) ≤ L ^ 6 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) (show (10 : ℝ) ≤ L by linarith only [hL]) 6
            norm_num at this ⊢; linarith
          have := mul_le_mul_of_nonneg_right this (pow_nonneg hL_pos.le 4)
          linarith only [this, show L ^ 6 * L ^ 4 = L ^ 10 by ring]
        linarith only [h1', h2', h3', hL10_lt_n]
      linarith only [hdiff, hge1]
    have h2 : (n : ℝ) / (s₀ + 2) ≤ (k : ℝ) := by linarith only [h1, hk_ge_lo]
    have h3 := (div_le_iff₀ (show 0 < s₀ + 2 by positivity)).mp h2
    linarith only [h3]
  have hlower : s₀ - 2 ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have h1 : (n : ℝ) / (s₀ - 1) + 2 ≤ (n : ℝ) / (s₀ - 2) := by
      have hdiff : (n : ℝ) / (s₀ - 2) - (n : ℝ) / (s₀ - 1) = (n : ℝ) / ((s₀ - 2) * (s₀ - 1)) := by
        field_simp [(show s₀ - 2 ≠ 0 by linarith only [hs0_ge10]), (show s₀ - 1 ≠ 0 by linarith only [hs0_ge10])]; ring
      have hge2 : 2 ≤ (n : ℝ) / ((s₀ - 2) * (s₀ - 1)) := by
        rw [le_div_iff₀ (by nlinarith only [hs0_ge10])]
        have h1' : 2 * ((s₀ - 2) * (s₀ - 1)) ≤ 2 * ((2 * L ^ 2) * (2 * L ^ 2)) := by
          have := mul_le_mul (show s₀ - 2 ≤ 2 * L ^ 2 by linarith only [hs0_hi])
            (show s₀ - 1 ≤ 2 * L ^ 2 by linarith only [hs0_hi]) (by linarith only [hs0_ge10]) (by positivity)
          linarith only [this]
        have h2' : 2 * ((2 * L ^ 2) * (2 * L ^ 2)) = 8 * L ^ 4 := by ring
        have h3' : 8 * L ^ 4 ≤ L ^ 10 := by
          have : (8 : ℝ) ≤ L ^ 6 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) (show (10 : ℝ) ≤ L by linarith only [hL]) 6
            norm_num at this ⊢; linarith
          have := mul_le_mul_of_nonneg_right this (pow_nonneg hL_pos.le 4)
          linarith only [this, show L ^ 6 * L ^ 4 = L ^ 10 by ring]
        linarith only [h1', h2', h3', hL10_lt_n]
      linarith only [hdiff, hge2]
    have h2 : (k : ℝ) ≤ (n : ℝ) / (s₀ - 2) := by linarith only [hk_le_hi, h1]
    have h3 := (le_div_iff₀ (show 0 < s₀ - 2 by linarith only [hs0_ge10])).mp h2
    linarith only [h3]
  exact abs_le.mpr ⟨by linarith only [hlower], by linarith only [hupper]⟩

/-- **Discrete Slope of `v3SInt` Across the Band:**
For `A₀ ∈ {a - 1, a}` and every `k ∈ [v3BandLo n p, v3BandHi n p]`,
`|(v3SInt A₀ (v3q p) n (k + 1) - v3SInt A₀ (v3q p) n k) - v3D n p| ≤ 4 * (v3L n) ^ 2`. -/
theorem v3SInt_step_k_asymptotic {n A₀ k : ℕ} {p : ℝ}
    (hb : V3LargeSupplyBounds n p)
    (hA₀_lo : v3ACut n p - 1 ≤ A₀) (hA₀_hi : A₀ ≤ v3ACut n p)
    (hk_lo : v3BandLo n p ≤ k) (hk_hi : k ≤ v3BandHi n p) :
    |(v3SInt A₀ (v3q p) n (k + 1) - v3SInt A₀ (v3q p) n k) - v3D n p| ≤ 4 * (v3L n) ^ 2 := by
  set L := v3L n
  set q := v3q p
  set H := v3H p
  set s₀ := v3S0 n p
  have hL : (10 ^ 6 : ℝ) ≤ L := hb.L_ge
  have hL_pos : 0 < L := by linarith only [hL]
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hb.q_lo
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hb.H_lo
  have hH_ge : (240000 : ℝ) ≤ H := by linarith only [hb.H_lo, hL]
  have hH_mul_q : H * q = 1 := by dsimp only [H, q, v3H]; exact one_div_mul_cancel hq_pos.ne'
  have hband := v3Band_basic hb
  have hk_ge1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    have hL0 : L = 0 := by dsimp only [L, v3L]; rw [hn0]; simp
    linarith only [hL, hL0]
  have hn_ge1 : 1 ≤ n := by
    by_contra hlt; have : n = 0 := by omega
    rw [this] at hn_pos; simp at hn_pos
  have hs_k : |(n : ℝ) / (k : ℝ) - s₀| ≤ 2 := hband.2.2 k hk_lo (by omega)
  have hs_k1 : |(n : ℝ) / ((k + 1 : ℕ) : ℝ) - s₀| ≤ 2 := hband.2.2 (k + 1) (by omega) (by omega)
  have hA₀_ge1 : 1 ≤ A₀ := by have := hb.a_nat_lo; omega
  have hsA : (n : ℝ) / (k : ℝ) < (A₀ : ℝ) := by
    have h1000 : 1 ≤ v3ACut n p := by have := hb.a_nat_lo; omega
    have hA0_r : (v3ACut n p : ℝ) - 1 ≤ (A₀ : ℝ) := by
      have hcast : ((v3ACut n p - 1 : ℕ) : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_lo
      rw [Nat.cast_sub h1000, Nat.cast_one] at hcast; exact hcast
    linarith only [hb.a_lo, hA0_r, (abs_le.mp hs_k).2, hH_ge]
  have hstep := v3SInt_step_k_bounds (A₀ := A₀) (v := n) (k := k) q hA₀_ge1 hn_ge1 hk_ge1 hsA
  -- Helper: for any `m ∈ {k, k + 1}`, `|log(Z(ν_m)) - log(k + 1) - D| ≤ 4 * L^2`:
  have hZ_est : ∀ m : ℕ, 1 ≤ m → |(n : ℝ) / (m : ℝ) - s₀| ≤ 2 →
      |Real.log (tiltedZ A₀ (v3SaddleNu A₀ q ((n : ℝ) / (m : ℝ))) q) - Real.log ((k + 1 : ℕ) : ℝ) - v3D n p|
        ≤ 4 * L ^ 2 := by
    intro m hm hsm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hsA_m : (n : ℝ) / (m : ℝ) < (A₀ : ℝ) := by
      have h1000 : 1 ≤ v3ACut n p := by have := hb.a_nat_lo; omega
      have hA0_r : (v3ACut n p : ℝ) - 1 ≤ (A₀ : ℝ) := by
        have hcast : ((v3ACut n p - 1 : ℕ) : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_lo
        rw [Nat.cast_sub h1000, Nat.cast_one] at hcast; exact hcast
      linarith only [hb.a_lo, hA0_r, (abs_le.mp hsm).2, hH_ge]
    have hν_pos : 0 < v3SaddleNu A₀ q ((n : ℝ) / (m : ℝ)) :=
      (v3SaddleNu_spec hA₀_ge1 q (div_pos hn_pos hm_pos) hsA_m).1
    rcases v3SaddleNu_mode_approx hb hA₀_lo hA₀_hi (hsm.trans (by norm_num)) with ⟨xstar, hmode, hx_m⟩
    have hlogL_4 : Real.log L ≤ Real.sqrt H / 10 := v3_logL_le_sqrtH_div_10 hb
    have h16 : 16 * Real.log L / Real.sqrt H ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hH_pos)]; linarith only [hlogL_4, Real.sqrt_pos.mpr hH_pos]
    have hxs4 : |xstar - s₀| ≤ 4 := by
      have h1 := abs_le.mp hsm; have h2 := abs_le.mp (hx_m.trans h16)
      exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
    have hZ := (v3_tiltedZ_log_asymp hb hA₀_lo hA₀_hi hν_pos (hxs4.trans (by norm_num)) hmode).1
    -- Compare `(q / 2) * xstar^2` with `v3D n p = (q / 2) * s₀^2`:
    have hD_eq : v3D n p = (q / 2) * s₀ ^ 2 := by
      have h1 := hb.D_eq
      dsimp only [q, H, v3H] at *
      have h2 : s₀ ^ 2 / (2 * (1 / q)) = (q / 2) * s₀ ^ 2 := by field_simp [hq_pos.ne']
      linarith only [h1, h2]
    have hq_diff : |(q / 2) * xstar ^ 2 - (q / 2) * s₀ ^ 2| ≤ 45 * L := by
      have hfac : (q / 2) * xstar ^ 2 - (q / 2) * s₀ ^ 2 = (q / 2) * (xstar - s₀) * (xstar + s₀) := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < q / 2)]
      have hsum_le : |xstar + s₀| ≤ 5 * L ^ 2 := by
        have h1 : s₀ ≤ 2 * L ^ 2 := hb.s0_range_hi
        have h2 : 0 < s₀ := by nlinarith only [hb.s0_range_lo, hL]
        have h3 := abs_le.mp hxs4
        have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
        exact abs_le.mpr ⟨by linarith only [h2, h3.1, hL2], by linarith only [h1, h3.2, hL2]⟩
      have hq_hi : q / 2 ≤ 21 / (10 * L) := by
        have h1 : (401 / 100 : ℝ) / L / 2 ≤ 21 / (10 * L) := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hL]
        linarith only [hb.q_hi, h1]
      calc (q / 2) * |xstar - s₀| * |xstar + s₀|
          ≤ (21 / (10 * L)) * 4 * (5 * L ^ 2) :=
            mul_le_mul (mul_le_mul hq_hi hxs4 (abs_nonneg _) (by positivity)) hsum_le (abs_nonneg _) (by positivity)
        _ = 42 * L := by field_simp [hL_pos.ne']; ring
        _ ≤ 45 * L := by linarith only [hL_pos]
    have hx_le : |xstar| ≤ 3 * L ^ 2 := by
      have h1 : 0 < s₀ := by nlinarith only [hb.s0_range_lo, hL]
      have h2 := abs_le.mp hxs4
      have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
      exact abs_le.mpr ⟨by linarith only [h1, h2.1, hL2], by linarith only [hb.s0_range_hi, h2.2, hL2]⟩
    have hlog_Hx : |(1 / 2) * Real.log (H / xstar)| ≤ L := by
      have hx_lo : L ^ 2 / 4 ≤ xstar := by
        have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
        linarith only [(abs_le.mp hxs4).1, hb.s0_range_lo, this]
      have hx_pos : 0 < xstar := by nlinarith only [hx_lo, hL]
      have hle1 : H / xstar ≤ 1 := by rw [div_le_one hx_pos]; nlinarith only [hb.H_hi, hx_lo, hL]
      have hge : 1 / (12 * L ^ 2) ≤ H / xstar := by
        rw [div_le_div_iff₀ (by positivity) hx_pos]
        have h1 : xstar ≤ 3 * L ^ 2 := (abs_le.mp hx_le).2
        have h2 : (1 : ℝ) ≤ 4 * H := by linarith only [hH_ge]
        nlinarith only [h1, h2, hx_pos]
      have hlog_neg : Real.log (H / xstar) ≤ 0 := Real.log_nonpos (by positivity) hle1
      have hlog_lo : -Real.log (12 * L ^ 2) ≤ Real.log (H / xstar) := by
        rw [← Real.log_inv, ← one_div]; exact Real.log_le_log (by positivity) hge
      have hlog12 : Real.log (12 * L ^ 2) ≤ 2 * L := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]
        have h12 : Real.log 12 ≤ 11 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)]
        have hlogL := log_le_div_500 hL
        push_cast; linarith only [h12, hlogL, hL]
      rw [abs_of_nonpos (by linarith only [hlog_neg])]; linarith only [hlog_lo, hlog12]
    have hlog_k1 : |Real.log ((k + 1 : ℕ) : ℝ)| ≤ 2 * L := by
      have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have h1 : (n : ℝ) / ((k + 1 : ℕ) : ℝ) ≥ 1 := by
          have : L ^ 2 / 4 ≤ (n : ℝ) / ((k + 1 : ℕ) : ℝ) := by
            have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
            linarith only [(abs_le.mp hs_k1).1, hb.s0_range_lo, this]
          nlinarith only [this, hL]
        exact (one_le_div (by positivity)).mp h1
      rw [abs_of_nonneg (Real.log_nonneg hk1_ge1)]
      calc Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hk1_le
        _ = L := rfl
        _ ≤ 2 * L := by linarith only [hL_pos]
    have h1 := abs_le.mp hZ; have h2 := abs_le.mp hq_diff; have h3 := abs_le.mp hx_le
    have h4 := abs_le.mp hlog_Hx; have h5 := abs_le.mp hlog_k1
    have hsmall : 6 + 45 * L + L + 2 * L ≤ L ^ 2 := by nlinarith only [hL]
    rw [hD_eq]
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.1, h4.1, h5.2, hsmall],
      by linarith only [h1.2, h2.2, h3.2, h4.2, h5.1, hsmall]⟩
  have hlo := hZ_est (k + 1) (by omega) hs_k1
  have hhi := hZ_est k hk_ge1 hs_k
  exact abs_le.mpr ⟨by linarith only [hstep.1, (abs_le.mp hlo).1],
    by linarith only [hstep.2, (abs_le.mp hhi).2]⟩

/-- **Discrete Slope of `v3TiltedPot` Across the Band:**
For every `k ∈ [v3BandLo n p, v3BandHi n p]`,
`|(v3TiltedPot n p (k + 1) - v3TiltedPot n p k) - v3D n p| ≤ 5 * (v3L n) ^ 2`
(in particular `0 < v3TiltedPot n p (k + 1) - v3TiltedPot n p k`). -/
theorem v3TiltedPot_step_k_asymptotic {n k : ℕ} {p : ℝ}
    (hb : V3LargeSupplyBounds n p)
    (hmu_lo : (n : ℝ) / (v3L n) ^ 50 < v3Mu n p (v3ACut n p))
    (hk_lo : v3BandLo n p ≤ k) (hk_hi : k ≤ v3BandHi n p) :
    |(v3TiltedPot n p (k + 1) - v3TiltedPot n p k) - v3D n p| ≤ 5 * (v3L n) ^ 2
      ∧ 0 < v3TiltedPot n p (k + 1) - v3TiltedPot n p k := by
  set L := v3L n
  set q := v3q p
  set H := v3H p
  set a := v3ACut n p
  set b := a - 1
  set μ := v3Mu n p a
  have hL : (10 ^ 6 : ℝ) ≤ L := hb.L_ge
  have hL_pos : 0 < L := by linarith only [hL]
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hb.H_lo
  have hH_ge : (240000 : ℝ) ≤ H := by linarith only [hb.H_lo, hL]
  have hband := v3Band_basic hb
  have hk_ge1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    have hL0 : L = 0 := by dsimp only [L, v3L]; rw [hn0]; simp
    linarith only [hL, hL0]
  have hn_exp : (n : ℝ) = Real.exp L := (Real.exp_log hn_pos).symm
  have hμ_pos : 0 < μ := lt_trans (by positivity) hmu_lo
  have hs_k : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 2 := hband.2.2 k hk_lo (by omega)
  have hs_k1 : |(n : ℝ) / ((k + 1 : ℕ) : ℝ) - v3S0 n p| ≤ 2 := hband.2.2 (k + 1) (by omega) (by omega)
  have hS_step := v3SInt_step_k_asymptotic (A₀ := b) hb le_rfl (Nat.sub_le a 1) hk_lo hk_hi
  -- Lipschitz bound `|log(1 + x) - log(1 + y)| ≤ |x - y|` for `x, y ≥ 0`:
  have hlog1_lip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |Real.log (1 + x) - Real.log (1 + y)| ≤ |x - y| := by
    intro x y hx hy
    have haux : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.log (1 + v) - Real.log (1 + u) ≤ v - u := by
      intro u v hu huv
      rw [← Real.log_div (by linarith only [hu, huv]) (by linarith only [hu])]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1 + v by linarith only [hu, huv]) (show 0 < 1 + u by linarith only [hu]))
      have h2 : (1 + v) / (1 + u) - 1 = (v - u) / (1 + u) := by field_simp [(show 1 + u ≠ 0 by linarith only [hu])]; ring
      have h3 : (v - u) / (1 + u) ≤ v - u := div_le_self (by linarith only [huv]) (by linarith only [hu])
      linarith only [h1, h2, h3]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith only [hx]) (by linarith only [hxy]))),
        abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub]
      exact haux x y hx hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith only [hy]) (by linarith only [hyx]))),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact haux y x hy hyx
  -- Bound `|(k + 1) * π_a(k + 1) - k * π_a(k)| ≤ 1`:
  set s₁ : ℝ := (n : ℝ) / ((k + 1 : ℕ) : ℝ)
  set s₂ : ℝ := (n : ℝ) / (k : ℝ)
  set ν₁ : ℝ := v3SaddleNu b q s₁
  set ν₂ : ℝ := v3SaddleNu b q s₂
  have hb_ge1 : 1 ≤ b := by have := hb.a_nat_lo; omega
  have hs_le : s₁ ≤ s₂ := div_le_div_of_nonneg_left hn_pos.le hk_pos (by exact_mod_cast Nat.le_succ k)
  have hs2_lt_b : s₂ < (b : ℝ) := by
    have h1000 : 1 ≤ a := by have := hb.a_nat_lo; omega
    have hb_r : (b : ℝ) = (a : ℝ) - 1 := by dsimp only [b]; rw [Nat.cast_sub h1000, Nat.cast_one]
    linarith only [hb.a_lo, hb_r, (abs_le.mp hs_k).2, hH_ge]
  have hν1_pos : 0 < ν₁ := (v3SaddleNu_spec hb_ge1 q (div_pos hn_pos hk1_pos) (lt_of_le_of_lt hs_le hs2_lt_b)).1
  have hν2_pos : 0 < ν₂ := (v3SaddleNu_spec hb_ge1 q (div_pos hn_pos hk_pos) hs2_lt_b).1
  have hlip := v3_saddleNu_log_lip (A₀ := b) hb le_rfl (Nat.sub_le a 1) hs_k1 hs_k hs_le
  have hs_diff : s₂ - s₁ ≤ 3 * L ^ 2 / (k : ℝ) := by
    have h1 : s₂ - s₁ = s₂ / ((k + 1 : ℕ) : ℝ) := by
      dsimp only [s₁, s₂]; push_cast; field_simp [hk_pos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]; ring
    rw [h1]
    have hs2_le : s₂ ≤ 3 * L ^ 2 := by
      have : (2 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
      linarith only [(abs_le.mp hs_k).2, hb.s0_range_hi, this]
    exact (div_le_div_of_nonneg_left (by positivity) hk_pos (by push_cast; linarith)).trans
      (div_le_div_of_nonneg_right hs2_le hk_pos.le)
  have ht_diff : 0 ≤ Real.log ν₂ - Real.log ν₁ ∧ Real.log ν₂ - Real.log ν₁ ≤ 1500 * L / (k : ℝ) := by
    refine ⟨hlip.1, hlip.2.trans ?_⟩
    have h1 : (120 / H) * (s₂ - s₁) ≤ (120 / (L / (401 / 100 : ℝ))) * (3 * L ^ 2 / (k : ℝ)) :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hb.H_lo) hs_diff (by linarith only [hs_le]) (by positivity)
    have h2 : (120 / (L / (401 / 100 : ℝ))) * (3 * L ^ 2 / (k : ℝ)) = (144360 / 100 : ℝ) * L / (k : ℝ) := by
      field_simp [hL_pos.ne', hk_pos.ne']; ring
    rw [h2] at h1
    refine h1.trans (div_le_div_of_nonneg_right ?_ hk_pos.le)
    linarith only [hL_pos]
  -- Compare `T₁ = (k + 1) * v3PiExtrap b q s₁ a` and `T₂ = k * v3PiExtrap b q s₂ a`:
  set T₁ := ((k + 1 : ℕ) : ℝ) * v3PiExtrap b q s₁ a
  set T₂ := (k : ℝ) * v3PiExtrap b q s₂ a
  have hT1_pos : 0 < T₁ := mul_pos hk1_pos (div_pos (tiltedWeight_pos hν1_pos q a) (tiltedZ_pos b hν1_pos q))
  have hT2_pos : 0 < T₂ := mul_pos hk_pos (div_pos (tiltedWeight_pos hν2_pos q a) (tiltedZ_pos b hν2_pos q))
  -- `|log(T₁ / T₂)| ≤ 1 / k + 2 * a * (log ν₂ - log ν₁) ≤ 10^4 * L^3 / k`:
  have hlog_Z_diff : 0 ≤ Real.log (tiltedZ b ν₂ q) - Real.log (tiltedZ b ν₁ q)
      ∧ Real.log (tiltedZ b ν₂ q) - Real.log (tiltedZ b ν₁ q) ≤ (b : ℝ) * (Real.log ν₂ - Real.log ν₁) := by
    have hν_le : ν₁ ≤ ν₂ := by
      rw [← Real.exp_log hν1_pos, ← Real.exp_log hν2_pos]
      exact Real.exp_le_exp.mpr (by linarith only [ht_diff.1])
    have hZ_mono : tiltedZ b ν₁ q ≤ tiltedZ b ν₂ q := by
      unfold tiltedZ; refine Finset.sum_le_sum fun j _ => ?_
      unfold tiltedWeight
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ hν1_pos.le hν_le j) (by positivity)) (Real.exp_pos _).le
    have hZ_ub : tiltedZ b ν₂ q ≤ (ν₂ / ν₁) ^ b * tiltedZ b ν₁ q := by
      unfold tiltedZ; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
      have hj_le : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      unfold tiltedWeight
      have hpow : ν₂ ^ j ≤ (ν₂ / ν₁) ^ b * ν₁ ^ j := by
        have h1 : ν₂ ^ j = (ν₂ / ν₁) ^ j * ν₁ ^ j := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j hν1_pos.ne')]
        rw [h1]
        have hge1 : 1 ≤ ν₂ / ν₁ := (one_le_div hν1_pos).mpr hν_le
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hge1 hj_le) (pow_nonneg hν1_pos.le j)
      have hmul := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg j.factorial))
        (Real.exp_pos (-q * (j.choose 2 : ℝ))).le
      linarith only [hmul, show (ν₂ / ν₁) ^ b * ν₁ ^ j / (j.factorial : ℝ) * Real.exp (-q * (j.choose 2 : ℝ))
        = (ν₂ / ν₁) ^ b * (ν₁ ^ j / (j.factorial : ℝ) * Real.exp (-q * (j.choose 2 : ℝ))) by ring]
    refine ⟨sub_nonneg.mpr (Real.log_le_log (tiltedZ_pos b hν1_pos q) hZ_mono), ?_⟩
    have h1 := Real.log_le_log (tiltedZ_pos b hν2_pos q) hZ_ub
    rw [Real.log_mul (pow_ne_zero b (div_pos hν2_pos hν1_pos).ne') (tiltedZ_pos b hν1_pos q).ne',
      Real.log_pow, Real.log_div hν2_pos.ne' hν1_pos.ne'] at h1
    linarith only [h1]
  have hlog_T_diff : |Real.log (T₁ / T₂)| ≤ 10 ^ 4 * L ^ 3 / (k : ℝ) := by
    have hlog_rew : Real.log (T₁ / T₂)
        = Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ))
          - (a : ℝ) * (Real.log ν₂ - Real.log ν₁)
          + (Real.log (tiltedZ b ν₂ q) - Real.log (tiltedZ b ν₁ q)) := by
      dsimp only [T₁, T₂]; unfold v3PiExtrap tiltedWeight
      have hrew_arg :
          (((k + 1 : ℕ) : ℝ) * (ν₁ ^ a / (a.factorial : ℝ) * Real.exp (-q * (a.choose 2 : ℝ)) / tiltedZ b ν₁ q))
            / ((k : ℝ) * (ν₂ ^ a / (a.factorial : ℝ) * Real.exp (-q * (a.choose 2 : ℝ)) / tiltedZ b ν₂ q))
          = (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (ν₁ / ν₂) ^ a * (tiltedZ b ν₂ q / tiltedZ b ν₁ q) := by
        rw [div_pow]
        field_simp [hk_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos a)).ne', (Real.exp_pos _).ne',
          (tiltedZ_pos b hν1_pos q).ne', (tiltedZ_pos b hν2_pos q).ne', (pow_ne_zero a hν2_pos.ne')]
      have hpos_k : 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := div_pos hk1_pos hk_pos
      have hpos_ν : 0 < (ν₁ / ν₂) ^ a := pow_pos (div_pos hν1_pos hν2_pos) a
      have hpos_Z : 0 < tiltedZ b ν₂ q / tiltedZ b ν₁ q := div_pos (tiltedZ_pos b hν2_pos q) (tiltedZ_pos b hν1_pos q)
      rw [hrew_arg, Real.log_mul (mul_pos hpos_k hpos_ν).ne' hpos_Z.ne', Real.log_mul hpos_k.ne' hpos_ν.ne',
        Real.log_pow, Real.log_div hν1_pos.ne' hν2_pos.ne',
        Real.log_div (tiltedZ_pos b hν2_pos q).ne' (tiltedZ_pos b hν1_pos q).ne']
      ring
    have hk_log : 0 ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ∧ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
      have hge1 : 1 ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr (by push_cast; linarith)
      have hle := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have hsub : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by push_cast; field_simp [hk_pos.ne']; ring
      exact ⟨Real.log_nonneg hge1, by linarith only [hle, hsub]⟩
    have ha_t : (a : ℝ) * (Real.log ν₂ - Real.log ν₁) ≤ 4000 * L ^ 3 / (k : ℝ) := by
      have h1 := mul_le_mul hb.a_nat_hi ht_diff.2 ht_diff.1 (by positivity)
      have h2 : (21 / 10 : ℝ) * L ^ 2 * (1500 * L / (k : ℝ)) = 3150 * L ^ 3 / (k : ℝ) := by ring
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by nlinarith only [pow_pos hL_pos 3]) hk_pos.le)
    have hb_le_a : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.sub_le a 1
    have hZ_le : Real.log (tiltedZ b ν₂ q) - Real.log (tiltedZ b ν₁ q) ≤ 4000 * L ^ 3 / (k : ℝ) :=
      hlog_Z_diff.2.trans ((mul_le_mul_of_nonneg_right hb_le_a ht_diff.1).trans ha_t)
    have h1k : 1 / (k : ℝ) ≤ 1000 * L ^ 3 / (k : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith only [hL, sq_nonneg L]) hk_pos.le
    have ha_t_nn : 0 ≤ (a : ℝ) * (Real.log ν₂ - Real.log ν₁) := mul_nonneg (Nat.cast_nonneg a) ht_diff.1
    have hL3k_nn : 0 ≤ L ^ 3 / (k : ℝ) := by positivity
    have hrew10 : 10 ^ 4 * L ^ 3 / (k : ℝ) = 10000 * (L ^ 3 / (k : ℝ)) := by ring
    have hrew4 : 4000 * L ^ 3 / (k : ℝ) = 4000 * (L ^ 3 / (k : ℝ)) := by ring
    have hrew1 : 1000 * L ^ 3 / (k : ℝ) = 1000 * (L ^ 3 / (k : ℝ)) := by ring
    rw [hrew4] at ha_t hZ_le; rw [hrew1] at h1k; rw [hrew10, hlog_rew]
    exact abs_le.mpr ⟨by linarith only [hk_log.1, ha_t, hlog_Z_diff.1, hL3k_nn],
      by linarith only [hk_log.2, ha_t_nn, hZ_le, h1k, hL3k_nn]⟩
  -- Hence `|T₁ - T₂| ≤ 1`:
  have hk_ge_nL : (n : ℝ) / (3 * L ^ 2) ≤ (k : ℝ) := by
    have hs2_le : (n : ℝ) / (k : ℝ) ≤ 3 * L ^ 2 := by
      have : (2 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
      linarith only [(abs_le.mp hs_k).2, hb.s0_range_hi, this]
    rw [div_le_iff₀ hk_pos] at hs2_le
    rw [div_le_iff₀ (by positivity)]; linarith only [hs2_le]
  have hL30_lt_sqn : 10 ^ 15 * L ^ 5 ≤ Real.sqrt (n : ℝ) := by
    have h1 : Real.log (10 ^ 15 * L ^ 5) ≤ L / 2 := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 5 hL_pos.ne'), Real.log_pow L 5]
      have h15 : Real.log (10 ^ 15 : ℝ) ≤ 40 := by
        have h1' : (10 ^ 15 : ℝ) ≤ Real.exp 40 := by
          have he27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h40 : Real.exp 40 = (Real.exp 1) ^ 40 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [h40]; have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) he27 40
          norm_num at this ⊢; linarith
        calc Real.log (10 ^ 15 : ℝ) ≤ Real.log (Real.exp 40) := Real.log_le_log (by norm_num) h1'
          _ = 40 := Real.log_exp 40
      have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
      have hlogL := log_le_div_500 hL
      rw [h5]
      calc Real.log (10 ^ 15 : ℝ) + 5 * Real.log L
          ≤ 40 + 5 * (L / 500) := add_le_add h15 (by linarith only [hlogL])
        _ ≤ L / 2 := by linarith only [hL]
    have hsq_eq : Real.sqrt (n : ℝ) = Real.exp (L / 2) := by
      rw [hn_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    rw [hsq_eq, ← Real.exp_log (by positivity : 0 < 10 ^ 15 * L ^ 5)]
    exact Real.exp_le_exp.mpr h1
  have hT_diff_le1 : |T₁ - T₂| ≤ 1 := by
    have h104_le_half : 10 ^ 4 * L ^ 3 / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hk_pos]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have h2 : 10 ^ 4 * L ^ 3 ≤ (1 / 2 : ℝ) * ((n : ℝ) / (3 * L ^ 2)) := by
        rw [show (1 / 2 : ℝ) * ((n : ℝ) / (3 * L ^ 2)) = (n : ℝ) / (6 * L ^ 2) by ring,
          le_div_iff₀ (by positivity)]
        have h1' : 10 ^ 4 * L ^ 3 * (6 * L ^ 2) ≤ (10 ^ 15 * L ^ 5) * (10 ^ 15 * L ^ 5) := by
          have hL5_ge1 : (1 : ℝ) ≤ L ^ 5 := one_le_pow₀ (by linarith only [hL])
          have : (6 * 10 ^ 4 : ℝ) ≤ 10 ^ 30 * L ^ 5 := by linarith only [hL5_ge1]
          have hmul := mul_le_mul_of_nonneg_right this (pow_nonneg hL_pos.le 5)
          linarith only [hmul, show 10 ^ 4 * L ^ 3 * (6 * L ^ 2) = 6 * 10 ^ 4 * L ^ 5 by ring,
            show (10 ^ 15 * L ^ 5) * (10 ^ 15 * L ^ 5) = 10 ^ 30 * L ^ 5 * L ^ 5 by ring]
        have h2' : (10 ^ 15 * L ^ 5) * (10 ^ 15 * L ^ 5) ≤ (n : ℝ) := by
          rw [← hsq]; exact mul_le_mul hL30_lt_sqn hL30_lt_sqn (by positivity) (Real.sqrt_nonneg _)
        linarith only [h1', h2']
      linarith only [h2, hk_ge_nL]
    have he := abs_le.mp hlog_T_diff
    have hexp_hi : T₁ / T₂ ≤ 1 + 2 * (10 ^ 4 * L ^ 3 / (k : ℝ)) := by
      have h1 : T₁ / T₂ ≤ Real.exp (10 ^ 4 * L ^ 3 / (k : ℝ)) := by
        rw [← Real.exp_log (div_pos hT1_pos hT2_pos)]; exact Real.exp_le_exp.mpr he.2
      set u := 10 ^ 4 * L ^ 3 / (k : ℝ)
      have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
      have h2 : 1 - u ≤ Real.exp (-u) := by linarith only [Real.add_one_le_exp (-u)]
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos u).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
      have h4 : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith only [h104_le_half, hu_nn]
      have h5 : Real.exp u ≤ 1 + 2 * u := by nlinarith only [h3, h4, h104_le_half, Real.exp_pos u]
      exact h1.trans h5
    have hexp_lo : 1 - 2 * (10 ^ 4 * L ^ 3 / (k : ℝ)) ≤ T₁ / T₂ := by
      have h1 : Real.exp (-(10 ^ 4 * L ^ 3 / (k : ℝ))) ≤ T₁ / T₂ := by
        rw [← Real.exp_log (div_pos hT1_pos hT2_pos)]; exact Real.exp_le_exp.mpr he.1
      have h2 : 1 - 2 * (10 ^ 4 * L ^ 3 / (k : ℝ)) ≤ Real.exp (-(10 ^ 4 * L ^ 3 / (k : ℝ))) := by
        have := Real.add_one_le_exp (-(10 ^ 4 * L ^ 3 / (k : ℝ)))
        have hnn : 0 ≤ 10 ^ 4 * L ^ 3 / (k : ℝ) := by positivity
        linarith only [this, hnn]
      exact h2.trans h1
    have hT2_ub : T₂ ≤ 10 ^ 9 * Real.sqrt (n : ℝ) / (L ^ 2 * Real.sqrt L) :=
      v3_top_pmf_upper_le (A₀ := b) hb le_rfl (Nat.sub_le a 1) hk_ge1 hs_k
    have habs_div : |T₁ - T₂| ≤ 2 * (10 ^ 4 * L ^ 3 / (k : ℝ)) * T₂ := by
      have hlo := (le_div_iff₀ hT2_pos).mp hexp_lo
      have hhi := (div_le_iff₀ hT2_pos).mp hexp_hi
      exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
    refine habs_div.trans ?_
    have hmul := mul_le_mul (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * 10 ^ 4 * L ^ 3)
      (by positivity : 0 < (n : ℝ) / (3 * L ^ 2)) hk_ge_nL) hT2_ub hT2_pos.le (by positivity)
    have hrew_l : 2 * (10 ^ 4 * L ^ 3 / (k : ℝ)) * T₂ = (2 * 10 ^ 4 * L ^ 3 / (k : ℝ)) * T₂ := by ring
    rw [hrew_l]
    refine hmul.trans ?_
    have hsimp : (2 * 10 ^ 4 * L ^ 3 / ((n : ℝ) / (3 * L ^ 2))) * (10 ^ 9 * Real.sqrt (n : ℝ) / (L ^ 2 * Real.sqrt L))
        = (6 * 10 ^ 13 * L ^ 3) / (Real.sqrt (n : ℝ) * Real.sqrt L) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have h1 : (2 * 10 ^ 4 * L ^ 3 / ((n : ℝ) / (3 * L ^ 2))) * (10 ^ 9 * Real.sqrt (n : ℝ) / (L ^ 2 * Real.sqrt L))
          = (6 * 10 ^ 13 * L ^ 3 * Real.sqrt (n : ℝ)) / ((n : ℝ) * Real.sqrt L) := by
        field_simp [hn_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne']; ring
      rw [h1, div_eq_div_iff (by positivity) (by positivity)]
      have h2 : 6 * 10 ^ 13 * L ^ 3 * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt L)
          = 6 * 10 ^ 13 * L ^ 3 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt L := by ring
      rw [h2, hsq]; ring
    rw [hsimp, div_le_one (by positivity)]
    have hsqrtL_ge1 : 1 ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hL])
    have h1 : 6 * 10 ^ 13 * L ^ 3 ≤ 10 ^ 15 * L ^ 5 := by
      have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
      nlinarith only [hL2, pow_pos hL_pos 3]
    nlinarith only [h1, hL30_lt_sqn, hsqrtL_ge1, Real.sqrt_pos.mpr hn_pos]
  -- Now finish `|v3TiltedPot (k + 1) - v3TiltedPot k - D| ≤ 5 * L^2`:
  have hlog_step : |μ * Real.log (1 + v3TildeRhoInt n p (k + 1)) - μ * Real.log (1 + v3TildeRhoInt n p k)| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos hμ_pos]
    have hr1_nn : 0 ≤ v3TildeRhoInt n p (k + 1) := div_nonneg hT1_pos.le hμ_pos.le
    have hr2_nn : 0 ≤ v3TildeRhoInt n p k := div_nonneg hT2_pos.le hμ_pos.le
    have h1 := mul_le_mul_of_nonneg_left (hlog1_lip _ _ hr1_nn hr2_nn) hμ_pos.le
    have h2 : μ * |v3TildeRhoInt n p (k + 1) - v3TildeRhoInt n p k| = |T₁ - T₂| := by
      unfold v3TildeRhoInt
      rw [← sub_div, abs_div, abs_of_pos hμ_pos, mul_div_cancel₀ _ hμ_pos.ne']
    linarith only [h1, h2, hT_diff_le1]
  have hdiff_eq : v3TiltedPot n p (k + 1) - v3TiltedPot n p k
      = (v3SInt b q n (k + 1) - v3SInt b q n k)
        + (μ * Real.log (1 + v3TildeRhoInt n p (k + 1)) - μ * Real.log (1 + v3TildeRhoInt n p k)) := by
    unfold v3TiltedPot; ring
  have h1 := abs_le.mp hS_step; have h2 := abs_le.mp hlog_step
  have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
  have hmain : |(v3TiltedPot n p (k + 1) - v3TiltedPot n p k) - v3D n p| ≤ 5 * L ^ 2 := by
    rw [hdiff_eq]
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, hL2_ge1], by linarith only [h1.2, h2.2, hL2_ge1]⟩
  refine ⟨hmain, ?_⟩
  have hD_lo : L ^ 3 / 4 ≤ v3D n p := hb.D_lo
  have h5L2 : 5 * L ^ 2 < L ^ 3 / 4 := by nlinarith only [hL, sq_nonneg L]
  linarith only [(abs_le.mp hmain).1, hD_lo, h5L2]

/-- **Stirling Evaluation of `v3SInt A₀ q n k` Across the Band:**
For `A₀ ∈ {a - 1, a}` and `k ∈ [v3BandLo, v3BandHi]`, letting `s := n / k`:
`|v3SInt A₀ q n k - (n * (log k - q * s / 2) + k * (q * s / 2 - log k + (1 / 2) * log (H / s)))| ≤ 10 * k`. -/
theorem v3_SInt_eval_band {n A₀ k : ℕ} {p : ℝ}
    (hb : V3LargeSupplyBounds n p)
    (hA₀_lo : v3ACut n p - 1 ≤ A₀) (hA₀_hi : A₀ ≤ v3ACut n p)
    (hk_lo : v3BandLo n p ≤ k) (hk_hi : k ≤ v3BandHi n p) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    |v3SInt A₀ (v3q p) n k
        - ((n : ℝ) * (Real.log (k : ℝ) - v3q p * s / 2)
            + (k : ℝ) * (v3q p * s / 2 - Real.log (k : ℝ) + (1 / 2) * Real.log (v3H p / s)))|
      ≤ 10 * (k : ℝ) := by
  intro s
  set L := v3L n
  set q := v3q p
  set H := v3H p
  set ν := v3SaddleNu A₀ q s
  have hL : (10 ^ 6 : ℝ) ≤ L := hb.L_ge
  have hL_pos : 0 < L := by linarith only [hL]
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hb.q_lo
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hb.H_lo
  have hH_ge : (240000 : ℝ) ≤ H := by linarith only [hb.H_lo, hL]
  have hH_mul_q : H * q = 1 := by dsimp only [H, q, v3H]; exact one_div_mul_cancel hq_pos.ne'
  have hband := v3Band_basic hb
  have hk_ge1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    have hL0 : L = 0 := by dsimp only [L, v3L]; rw [hn0]; simp
    linarith only [hL, hL0]
  have hn_ge1 : 1 ≤ n := by
    by_contra hlt; have : n = 0 := by omega
    rw [this] at hn_pos; simp at hn_pos
  have hs_close : |s - v3S0 n p| ≤ 2 := hband.2.2 k hk_lo (by omega)
  have hs_lo : L ^ 2 / 4 ≤ s := by
    have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
    linarith only [(abs_le.mp hs_close).1, hb.s0_range_lo, this]
  have hs_pos : 0 < s := by nlinarith only [hs_lo, hL]
  have hs_lt_A0 : s < (A₀ : ℝ) := by
    have h1000 : 1 ≤ v3ACut n p := by have := hb.a_nat_lo; omega
    have hA0_r : (v3ACut n p : ℝ) - 1 ≤ (A₀ : ℝ) := by
      have hcast : ((v3ACut n p - 1 : ℕ) : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_lo
      rw [Nat.cast_sub h1000, Nat.cast_one] at hcast; exact hcast
    linarith only [hb.a_lo, hA0_r, (abs_le.mp hs_close).2, hH_ge]
  have hA₀_ge1 : 1 ≤ A₀ := by have := hb.a_nat_lo; omega
  have hν_spec := v3SaddleNu_spec hA₀_ge1 q (div_pos hn_pos hk_pos) hs_lt_A0
  have hν_pos : 0 < ν := hν_spec.1
  -- Compare `v3Legendre A₀ q n k` with `k * log(tiltedZ A₀ ν₀ q) - n * log ν₀` at `ν₀ = exp(q(s - 1/2) + log(s + 1/2))`:
  set t₀ : ℝ := q * (s - 1 / 2) + Real.log (s + 1 / 2)
  set ν₀ : ℝ := Real.exp t₀
  have hν0_pos : 0 < ν₀ := Real.exp_pos t₀
  have hleg_ub : v3Legendre A₀ q n k ≤ (k : ℝ) * Real.log (tiltedZ A₀ ν₀ q) - (n : ℝ) * Real.log ν₀ :=
    tilted_legendre_min hA₀_ge1 q hk_pos hν_pos hν0_pos hν_spec.2
  -- Lower bound by MVT on `φ(t) = log(tiltedZ A₀ (exp t) q) - s * t` between `t* = log ν` and `t₀`:
  have hleg_lb : (k : ℝ) * Real.log (tiltedZ A₀ ν₀ q) - (n : ℝ) * Real.log ν₀ - (k : ℝ) ≤ v3Legendre A₀ q n k := by
    rcases v3SaddleNu_mode_approx hb hA₀_lo hA₀_hi (hs_close.trans (by norm_num)) with ⟨xstar, hmode, hx_s⟩
    have hlogL_4 : Real.log L ≤ Real.sqrt H / 10 := v3_logL_le_sqrtH_div_10 hb
    have hsqrtH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
    have h16 : 16 * Real.log L / Real.sqrt H ≤ 2 := by rw [div_le_iff₀ hsqrtH_pos]; linarith only [hlogL_4, hsqrtH_pos]
    have hx_s_le2 : |xstar - s| ≤ 2 := hx_s.trans h16
    set tstar : ℝ := Real.log ν
    -- `|tstar - t₀| ≤ 2 * q * |xstar - s|`:
    have ht_dist : |tstar - t₀| ≤ 2 * q * |xstar - s| := by
      have hdiff : tstar - t₀ = q * (xstar - s) + (Real.log (xstar + 1 / 2) - Real.log (s + 1 / 2)) := by
        have hm : Real.log ν = q * (xstar - 1 / 2) + Real.log (xstar + 1 / 2) := hmode
        dsimp only [tstar, t₀]; rw [hm]; ring
      have hlog_lip : |Real.log (xstar + 1 / 2) - Real.log (s + 1 / 2)| ≤ q * |xstar - s| := by
        have hmin_ge : L ^ 2 / 5 ≤ min (xstar + 1 / 2) (s + 1 / 2) := by
          have : L ^ 2 / 20 ≥ 10 := by nlinarith only [hL]
          exact le_min (by linarith only [(abs_le.mp hx_s_le2).1, hs_lo, this]) (by linarith only [hs_lo, this])
        have hlog_diff_le : ∀ a b : ℝ, L ^ 2 / 5 ≤ a → a ≤ b → Real.log b - Real.log a ≤ q * (b - a) := fun a b ha hab => by
          have ha_pos : 0 < a := by nlinarith only [ha, hL]
          have hb_pos : 0 < b := by linarith only [ha_pos, hab]
          rw [← Real.log_div hb_pos.ne' ha_pos.ne']
          have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
          have h2 : b / a - 1 = (b - a) / a := by field_simp [ha_pos.ne']
          have h3 : 1 / a ≤ q := by
            rw [div_le_iff₀ ha_pos]
            have h4 : (1 / L) * (L ^ 2 / 5) ≤ q * a := mul_le_mul hb.q_lo ha (by positivity) (by positivity)
            have h5 : (1 / L) * (L ^ 2 / 5) = L / 5 := by field_simp [hL_pos.ne']
            linarith only [h4, h5, hL]
          have h4 : (b - a) / a ≤ q * (b - a) := by
            rw [div_eq_mul_inv, ← one_div, mul_comm]; exact mul_le_mul_of_nonneg_right h3 (by linarith only [hab])
          calc Real.log (b / a) ≤ b / a - 1 := h1
            _ = (b - a) / a := h2
            _ ≤ q * (b - a) := h4
        rcases le_total (xstar + 1 / 2) (s + 1 / 2) with hle | hle
        · have h1 := hlog_diff_le (xstar + 1 / 2) (s + 1 / 2) ((le_min_iff.mp hmin_ge).1) hle
          rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by nlinarith only [(le_min_iff.mp hmin_ge).1, hL]) hle)),
            abs_of_nonpos (by linarith only [hle]), neg_sub]; linarith only [h1]
        · have h1 := hlog_diff_le (s + 1 / 2) (xstar + 1 / 2) ((le_min_iff.mp hmin_ge).2) hle
          rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by nlinarith only [(le_min_iff.mp hmin_ge).2, hL]) hle)),
            abs_of_nonneg (by linarith only [hle])]; linarith only [h1]
      rw [hdiff]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hq_pos]
      linarith only [hlog_lip]
    -- MVT on `φ(t) = log(tiltedZ A₀ (exp t) q) - s * t` with monotone derivative `finMean - s`:
    let φ : ℝ → ℝ := fun t => Real.log (tiltedZ A₀ (Real.exp t) q) - s * t
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (finMean A₀ (tiltedPMF A₀ (Real.exp t) q) - s) t := fun t =>
      (hasDerivAt_log_tiltedZ_exp A₀ q t).sub (by simpa using (hasDerivAt_id t).const_mul s)
    have hmean_mono : Monotone (fun t : ℝ => finMean A₀ (tiltedPMF A₀ (Real.exp t) q)) :=
      monotone_of_deriv_nonneg (fun t => (hasDerivAt_finMean_tiltedPMF_exp A₀ q t).differentiableAt) fun t => by
        rw [(hasDerivAt_finMean_tiltedPMF_exp A₀ q t).deriv]
        exact (finVariance_tiltedPMF_pos hA₀_ge1 (Real.exp_pos t) q).le
    have hmean_t0 : |finMean A₀ (tiltedPMF A₀ ν₀ q) - s| ≤ 2 := by
      have hm := (tilted_gaussian_Z_and_mean hb hA₀_lo hA₀_hi hν0_pos (hs_close.trans (by norm_num)) (Real.log_exp t₀)).2.1
      exact hm.trans h16
    have hφ_diff : φ t₀ - φ tstar ≤ 1 := by
      rcases le_total tstar t₀ with hle | hle
      · rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, sub_self]; norm_num
        · rcases exists_hasDerivAt_eq_slope φ (fun t => finMean A₀ (tiltedPMF A₀ (Real.exp t) q) - s) hlt
              (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt) (fun t _ => hφ_deriv t) with ⟨c, hc, hce⟩
          have hc_le : finMean A₀ (tiltedPMF A₀ (Real.exp c) q) - s ≤ 2 := by
            have := hmean_mono hc.2.le; linarith only [this, (abs_le.mp hmean_t0).2]
          rw [eq_div_iff (by linarith only [hlt])] at hce
          have h1 : φ t₀ - φ tstar ≤ 2 * (t₀ - tstar) := by nlinarith only [hc_le, hce, hlt]
          have h2 : t₀ - tstar ≤ 4 * q := by
            have := (abs_le.mp ht_dist).1; nlinarith only [this, hx_s_le2, hq_pos]
          have hq18 : q ≤ 1 / 8 := hb.q_hi.trans (by rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith only [hL])
          linarith only [h1, h2, hq18]
      · rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, sub_self]; norm_num
        · rcases exists_hasDerivAt_eq_slope φ (fun t => finMean A₀ (tiltedPMF A₀ (Real.exp t) q) - s) hlt
              (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt) (fun t _ => hφ_deriv t) with ⟨c, hc, hce⟩
          have hc_ge : -2 ≤ finMean A₀ (tiltedPMF A₀ (Real.exp c) q) - s := by
            have := hmean_mono hc.1.le; linarith only [this, (abs_le.mp hmean_t0).1]
          rw [eq_div_iff (by linarith only [hlt])] at hce
          have h1 : φ t₀ - φ tstar ≤ 2 * (tstar - t₀) := by nlinarith only [hc_ge, hce, hlt]
          have h2 : tstar - t₀ ≤ 4 * q := by
            have := (abs_le.mp ht_dist).2; nlinarith only [this, hx_s_le2, hq_pos]
          have hq18 : q ≤ 1 / 8 := hb.q_hi.trans (by rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith only [hL])
          linarith only [h1, h2, hq18]
    have hmul := mul_le_mul_of_nonneg_left hφ_diff hk_pos.le
    have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
    have hφ_k : (k : ℝ) * φ t₀ = (k : ℝ) * Real.log (tiltedZ A₀ ν₀ q) - (n : ℝ) * Real.log ν₀ := by
      dsimp only [φ, ν₀]; rw [Real.log_exp, mul_sub, ← mul_assoc, hks]
    have hφ_ks : (k : ℝ) * φ tstar = v3Legendre A₀ q n k := by
      dsimp only [φ, tstar, v3Legendre]; rw [Real.exp_log hν_pos, mul_sub, ← mul_assoc, hks]
    linarith only [hmul, hφ_k, hφ_ks]
  -- Apply `v3_tiltedZ_log_asymp` at `ν₀` (mode = `s`!) and `v3_log_factorial_stirling` at `n` and `k`!
  have hZ0 := (v3_tiltedZ_log_asymp hb hA₀_lo hA₀_hi hν0_pos (hs_close.trans (by norm_num)) (Real.log_exp t₀)).2
  have hst_n := v3_log_factorial_stirling hn_ge1
  have hst_k := v3_log_factorial_stirling hk_ge1
  have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
  have hlog_s : Real.log s = Real.log (n : ℝ) - Real.log (k : ℝ) := by
    dsimp only [s]; exact Real.log_div hn_pos.ne' hk_pos.ne'
  have halg :
      (((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ))
        - (((k : ℝ) + 1 / 2) * Real.log (k : ℝ) - (k : ℝ))
        + (k : ℝ) * (s - s * Real.log s - (q / 2) * s * (s - 1) + (1 / 2) * Real.log (H / s))
        = (n : ℝ) * (Real.log (k : ℝ) - q * s / 2)
          + (k : ℝ) * (q * s / 2 - Real.log (k : ℝ) + (1 / 2) * Real.log (H / s))
          + (k : ℝ) + (1 / 2) * Real.log s := by
    rw [hlog_s]
    have h1 : (k : ℝ) * (s * (Real.log (n : ℝ) - Real.log (k : ℝ))) = (n : ℝ) * (Real.log (n : ℝ) - Real.log (k : ℝ)) := by
      rw [← mul_assoc, hks]
    have h2 : (k : ℝ) * ((q / 2) * s * (s - 1)) = (n : ℝ) * (q * s / 2) - (k : ℝ) * (q * s / 2) := by
      have : (k : ℝ) * ((q / 2) * s * (s - 1)) = ((k : ℝ) * s) * (q * s / 2) - (k : ℝ) * (q * s / 2) := by ring
      rw [this, hks]
    have h3 : (k : ℝ) * (s - s * (Real.log (n : ℝ) - Real.log (k : ℝ)) - (q / 2) * s * (s - 1) + (1 / 2) * Real.log (H / s))
        = (k : ℝ) * s - (k : ℝ) * (s * (Real.log (n : ℝ) - Real.log (k : ℝ)))
          - (k : ℝ) * ((q / 2) * s * (s - 1)) + (k : ℝ) * ((1 / 2) * Real.log (H / s)) := by ring
    rw [h3, hks, h1, h2]; ring
  have hhalf_log_s : |(1 / 2) * Real.log s| ≤ (k : ℝ) := by
    have hs1 : 1 ≤ s := by nlinarith only [hs_lo, hL]
    have hs_le_k : Real.log s ≤ (k : ℝ) := by
      have h1 : Real.log s ≤ s := by linarith only [Real.log_le_sub_one_of_pos hs_pos]
      have h2 : s ≤ 3 * L ^ 2 := by
        have : (2 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
        linarith only [(abs_le.mp hs_close).2, hb.s0_range_hi, this]
      have hk_ge_1000 : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1000 ≤ k by omega)
      -- Even simpler: `log s ≤ log (3 L^2) ≤ 2 L`, and `k ≥ n / (3 L^2) ≥ L^6 ≥ 2 L`!
      have hlog3 : Real.log s ≤ 2 * L := by
        calc Real.log s ≤ Real.log (3 * L ^ 2) := Real.log_le_log hs_pos h2
          _ = Real.log 3 + 2 * Real.log L := by rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]; norm_num
          _ ≤ 2 * L := by
              have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
              linarith only [h3, log_le_div_500 hL, hL]
      have hk_ge_2L : 2 * L ≤ (k : ℝ) := by
        have hL10 : L ^ 10 < (n : ℝ) := by
          have h1' : 10 * Real.log L < L := by linarith only [log_le_div_500 hL, hL]
          have hn_exp : (n : ℝ) = Real.exp L := (Real.exp_log hn_pos).symm
          rw [hn_exp, show L ^ 10 = Real.exp (10 * Real.log L) by
            rw [show (10 : ℝ) * Real.log L = ((10 : ℕ) : ℝ) * Real.log L by norm_num,
              Real.exp_natCast_mul, Real.exp_log hL_pos]]
          exact Real.exp_lt_exp.mpr h1'
        have h3 : (n : ℝ) / (3 * L ^ 2) ≤ (k : ℝ) := by
          rw [div_le_iff₀ (by positivity)]; have := (div_le_iff₀ hk_pos).mp h2; linarith only [this]
        have h4 : 2 * L * (3 * L ^ 2) ≤ L ^ 10 := by
          have hL7 : (6 : ℝ) ≤ L ^ 7 := le_trans (by linarith only [hL])
            (by simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ L by linarith only [hL]) (show 1 ≤ 7 by norm_num))
          have := mul_le_mul_of_nonneg_right hL7 (pow_nonneg hL_pos.le 3)
          linarith only [this, show L ^ 7 * L ^ 3 = L ^ 10 by ring]
        have h5 : 2 * L ≤ (n : ℝ) / (3 * L ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith only [h4, hL10]
        linarith only [h3, h5]
      linarith only [hlog3, hk_ge_2L]
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hs1))]; linarith only [hs_le_k, hk_pos]
  have hZ0_k : |((k : ℝ) * Real.log (tiltedZ A₀ ν₀ q) - (n : ℝ) * Real.log ν₀)
      - (k : ℝ) * (s - s * Real.log s - (q / 2) * s * (s - 1) + (1 / 2) * Real.log (H / s))| ≤ 6 * (k : ℝ) := by
    have hrew : ((k : ℝ) * Real.log (tiltedZ A₀ ν₀ q) - (n : ℝ) * Real.log ν₀)
        - (k : ℝ) * (s - s * Real.log s - (q / 2) * s * (s - 1) + (1 / 2) * Real.log (H / s))
        = (k : ℝ) * ((Real.log (tiltedZ A₀ ν₀ q) - s * Real.log ν₀)
            - (s - s * Real.log s - (q / 2) * s * (s - 1) + (1 / 2) * Real.log (H / s))) := by
      have h1 : (k : ℝ) * (s * Real.log ν₀) = (n : ℝ) * Real.log ν₀ := by rw [← mul_assoc, hks]
      have h2 : (k : ℝ) * ((Real.log (tiltedZ A₀ ν₀ q) - s * Real.log ν₀)
            - (s - s * Real.log s - (q / 2) * s * (s - 1) + (1 / 2) * Real.log (H / s)))
          = (k : ℝ) * Real.log (tiltedZ A₀ ν₀ q) - (k : ℝ) * (s * Real.log ν₀)
            - (k : ℝ) * (s - s * Real.log s - (q / 2) * s * (s - 1) + (1 / 2) * Real.log (H / s)) := by ring
      rw [h2, h1]
    rw [hrew, abs_mul, abs_of_pos hk_pos]
    have := mul_le_mul_of_nonneg_left hZ0 hk_pos.le
    linarith only [this]
  unfold v3SInt
  have h1 := abs_le.mp hZ0_k; have h2 := abs_le.mp hhalf_log_s
  have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
  exact abs_le.mpr ⟨by linarith only [hleg_lb, h1.1, hst_n.1, hst_k.2, halg, h2.1, hk_ge1_r],
    by linarith only [hleg_ub, h1.2, hst_n.2, hst_k.1, halg, h2.2, hk_ge1_r]⟩

set_option maxHeartbeats 800000 in
/-- **Shared Fixed-Edge Center `v3ZCenter n p` Specification in the Large-Supply Regime:**
1. `v3TiltedPot n p (v3BandLo n p) ≤ 0 ≤ v3TiltedPot n p (v3BandHi n p)`;
2. `(v3BandLo n p : ℝ) ≤ v3ZCenter n p ≤ (v3BandHi n p : ℝ)` and `v3Pwl (v3TiltedPot n p) (v3ZCenter n p) = 0`;
3. Every `k : ℕ` with `|(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60` lies in `[v3BandLo, v3BandHi]` and satisfies
   `|(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 10 * Real.log (v3L n) / v3L n`. -/
theorem v3ZCenter_spec_large_supply {n : ℕ} {p : ℝ}
    (hb : V3LargeSupplyBounds n p)
    (hp_pos : 0 < p) (hp_hi : p * v3L n ≤ 4)
    (hmu_lo : (n : ℝ) / (v3L n) ^ 50 < v3Mu n p (v3ACut n p)) :
    v3TiltedPot n p (v3BandLo n p) ≤ 0
      ∧ 0 ≤ v3TiltedPot n p (v3BandHi n p)
      ∧ (v3BandLo n p : ℝ) ≤ v3ZCenter n p
      ∧ v3ZCenter n p ≤ (v3BandHi n p : ℝ)
      ∧ v3Pwl (v3TiltedPot n p) (v3ZCenter n p) = 0
      ∧ (∀ k : ℕ, |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60 →
          v3BandLo n p ≤ k ∧ k ≤ v3BandHi n p
            ∧ |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 10 * Real.log (v3L n) / v3L n) := by
  set L := v3L n
  set q := v3q p
  set H := v3H p
  set s₀ := v3S0 n p
  set a := v3ACut n p
  set b := a - 1
  set μ := v3Mu n p a
  have hL : (10 ^ 6 : ℝ) ≤ L := hb.L_ge
  have hL_pos : 0 < L := by linarith only [hL]
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hb.q_lo
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hb.H_lo
  have hH_mul_q : H * q = 1 := by dsimp only [H, q, v3H]; exact one_div_mul_cancel hq_pos.ne'
  have hband := v3Band_basic hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    have hL0 : L = 0 := by dsimp only [L, v3L]; rw [hn0]; simp
    linarith only [hL, hL0]
  have hn_exp : (n : ℝ) = Real.exp L := (Real.exp_log hn_pos).symm
  have hn_ge2 : 2 ≤ n := by
    have h2 : (2 : ℝ) < (n : ℝ) := by
      rw [hn_exp]; calc (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        _ < Real.exp L := Real.exp_lt_exp.mpr (by linarith only [hL])
    exact_mod_cast h2.le
  have hp_lt1 : p < 1 := by
    have : p ≤ 4 / L := (le_div_iff₀ hL_pos).mpr hp_hi
    have : 4 / L < 1 := (div_lt_one hL_pos).mpr (by linarith only [hL])
    linarith
  have hs0_spec := v3S0_spec hn_ge2 hp_pos hp_lt1
  have hs0_pos : 0 < s₀ := hs0_spec.1
  have hq_s0 : q * s₀ / 2 = L - Real.log s₀ := by
    have h1 := hs0_spec.2.2
    rw [Real.log_div hn_pos.ne' hs0_pos.ne', show Real.log (n : ℝ) = L from rfl] at h1
    have h2 := congrArg (fun x => q * x / 2) h1
    have h3 : q * (2 * H * (L - Real.log s₀)) / 2 = (H * q) * (L - Real.log s₀) := by ring
    rw [h3, hH_mul_q, one_mul] at h2; exact h2
  have hμ_pos : 0 < μ := lt_trans (by positivity) hmu_lo
  -- Bound `0 ≤ v3J0 n p ≤ 20 * L^3`:
  have hJ0_bounds : 0 ≤ v3J0 n p ∧ v3J0 n p ≤ 20 * L ^ 3 := by
    unfold v3J0
    have hp_le_half : p ≤ 1 / 2 := by
      have : p ≤ 4 / L := (le_div_iff₀ hL_pos).mpr hp_hi
      have : 4 / L ≤ 1 / 2 := by rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith only [hL]
      linarith
    have h1mp : 1 / 2 ≤ 1 - p := by linarith
    have hch2_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
      rw [Nat.cast_div heven (by norm_num : ((2 : ℕ) : ℝ) ≠ 0), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
        have he2 : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
        rw [hn_exp]; exact he2.trans (Real.exp_le_exp.mpr (by linarith only [hL]))
      norm_num; nlinarith only [hn4]
    refine ⟨by positivity, ?_⟩
    have hnum : (p / (1 - p)) * ((n : ℝ) * s₀ / 2) ^ 2 ≤ (8 / L) * ((n : ℝ) ^ 2 * L ^ 4) := by
      have hp1 : p / (1 - p) ≤ 8 / L := by
        rw [div_le_div_iff₀ (by linarith) hL_pos]; linarith only [hp_hi, h1mp, hp_pos]
      have hs : ((n : ℝ) * s₀ / 2) ^ 2 ≤ (n : ℝ) ^ 2 * L ^ 4 := by
        have h1 : (n : ℝ) * s₀ / 2 ≤ (n : ℝ) * L ^ 2 := by nlinarith only [hb.s0_range_hi, hn_pos]
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith only [h2, show ((n : ℝ) * L ^ 2) ^ 2 = (n : ℝ) ^ 2 * L ^ 4 by ring]
      exact mul_le_mul hp1 hs (sq_nonneg _) (by positivity)
    calc (p / (1 - p)) * ((n : ℝ) * s₀ / 2) ^ 2 / (2 * (n.choose 2 : ℝ))
        ≤ (8 / L) * ((n : ℝ) ^ 2 * L ^ 4) / (2 * ((n : ℝ) ^ 2 / 4)) :=
          div_le_div₀ (by positivity) hnum (by positivity) (by linarith only [hch2_ge])
      _ = 16 * L ^ 3 := by field_simp [hL_pos.ne', hn_pos.ne']; ring
      _ ≤ 20 * L ^ 3 := by nlinarith only [pow_pos hL_pos 3]
  -- Helper: `0 ≤ μ * log(1 + v3TildeRhoInt n p k) ≤ 10^9 * √n` for every `k ∈ [v3BandLo, v3BandHi]`:
  have htilted_term_bd : ∀ k, v3BandLo n p ≤ k → k ≤ v3BandHi n p →
      0 ≤ μ * Real.log (1 + v3TildeRhoInt n p k) ∧ μ * Real.log (1 + v3TildeRhoInt n p k) ≤ 10 ^ 9 * Real.sqrt (n : ℝ) := by
    intro k hk1 hk2
    have hk_ge1 : 1 ≤ k := by omega
    have hT_ub := v3_top_pmf_upper_le (A₀ := b) hb le_rfl (Nat.sub_le a 1) hk_ge1 (hband.2.2 k hk1 (by omega))
    have hT_nn : 0 ≤ (k : ℝ) * v3PiExtrap b q ((n : ℝ) / (k : ℝ)) a := by
      unfold v3PiExtrap
      have hb_ge1 : 1 ≤ b := by have := hb.a_nat_lo; omega
      have hs_lt : (n : ℝ) / (k : ℝ) < (b : ℝ) := by
        have h1000 : 1 ≤ a := by have := hb.a_nat_lo; omega
        have hb_r : (b : ℝ) = (a : ℝ) - 1 := by dsimp only [b]; rw [Nat.cast_sub h1000, Nat.cast_one]
        have hH_ge : (240000 : ℝ) ≤ H := by linarith only [hb.H_lo, hL]
        linarith only [hb.a_lo, hb_r, (abs_le.mp (hband.2.2 k hk1 (by omega))).2, hH_ge]
      have hν_pos : 0 < v3SaddleNu b q ((n : ℝ) / (k : ℝ)) :=
        (v3SaddleNu_spec hb_ge1 q (div_pos hn_pos (Nat.cast_pos.mpr hk_ge1)) hs_lt).1
      exact mul_nonneg (Nat.cast_nonneg k) (div_nonneg (tiltedWeight_pos hν_pos q a).le (tiltedZ_pos b hν_pos q).le)
    have hr_nn : 0 ≤ v3TildeRhoInt n p k := div_nonneg hT_nn hμ_pos.le
    refine ⟨mul_nonneg hμ_pos.le (Real.log_nonneg (by linarith only [hr_nn])), ?_⟩
    have h1 : Real.log (1 + v3TildeRhoInt n p k) ≤ v3TildeRhoInt n p k := by
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + v3TildeRhoInt n p k by linarith only [hr_nn])]
    have h2 : μ * Real.log (1 + v3TildeRhoInt n p k) ≤ (k : ℝ) * v3PiExtrap b q ((n : ℝ) / (k : ℝ)) a := by
      have := mul_le_mul_of_nonneg_left h1 hμ_pos.le
      unfold v3TildeRhoInt at this; rw [mul_div_cancel₀ _ hμ_pos.ne'] at this; exact this
    have h3 : 10 ^ 9 * Real.sqrt (n : ℝ) / (L ^ 2 * Real.sqrt L) ≤ 10 ^ 9 * Real.sqrt (n : ℝ) := by
      refine div_le_self (by positivity) ?_
      have h1' : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
      have h2' : (1 : ℝ) ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hL])
      nlinarith only [h1', h2']
    exact h2.trans (hT_ub.trans h3)
  -- Helper: evaluate `n * (log k - q s / 2)` for any `k ∈ [v3BandLo, v3BandHi]`!
  -- Notice `log k - q s / 2 = (L - log s) - (L - log s₀) - q (s - s₀) / 2 = -log(s / s₀) - (q / 2) * (s - s₀)`!
  have hmain_sign : ∀ k, v3BandLo n p ≤ k → k ≤ v3BandHi n p →
      Real.log (k : ℝ) - q * ((n : ℝ) / (k : ℝ)) / 2
        = -Real.log (((n : ℝ) / (k : ℝ)) / s₀) - (q / 2) * ((n : ℝ) / (k : ℝ) - s₀) := by
    intro k hk1 _
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogk : Real.log (k : ℝ) = L - Real.log ((n : ℝ) / (k : ℝ)) := by
      rw [Real.log_div hn_pos.ne' hk_pos.ne', show Real.log (n : ℝ) = L from rfl]; ring
    rw [hlogk, Real.log_div (div_pos hn_pos hk_pos).ne' hs0_pos.ne']
    linarith only [hq_s0]
  -- Useful growth bound: `L ^ 100 ≤ √n`:
  have hL100_le_sqn : L ^ 100 ≤ Real.sqrt (n : ℝ) := by
    have h1 : 100 * Real.log L ≤ L / 2 := by linarith only [log_le_div_500 hL, hL]
    have hsq_eq : Real.sqrt (n : ℝ) = Real.exp (L / 2) := by
      rw [hn_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    rw [hsq_eq, show L ^ 100 = Real.exp (100 * Real.log L) by
      rw [show (100 : ℝ) * Real.log L = ((100 : ℕ) : ℝ) * Real.log L by norm_num,
        Real.exp_natCast_mul, Real.exp_log hL_pos]]
    exact Real.exp_le_exp.mpr h1
  -- Endpoint 1: `v3TiltedPot n p (v3BandLo n p) ≤ 0`:
  have hlo_le : v3TiltedPot n p (v3BandLo n p) ≤ 0 := by
    set k := v3BandLo n p
    set s := (n : ℝ) / (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_ge : s₀ + 1 ≤ s := by
      have hk_le : (k : ℝ) ≤ (n : ℝ) / (s₀ + 1) := Nat.floor_le (by positivity)
      have h1 := (le_div_iff₀ (show 0 < s₀ + 1 by positivity)).mp hk_le
      exact (le_div_iff₀ hk_pos).mpr (by linarith only [h1])
    have hlog_ge0 : 0 ≤ Real.log (s / s₀) := Real.log_nonneg ((one_le_div hs0_pos).mpr (by linarith only [hs_ge]))
    have hterm1 : Real.log (k : ℝ) - q * s / 2 ≤ -(q / 2) := by
      rw [hmain_sign k le_rfl hband.2.1]; nlinarith only [hlog_ge0, hs_ge, hq_pos]
    have hS_ev := (abs_le.mp (v3_SInt_eval_band (A₀ := b) hb le_rfl (Nat.sub_le a 1) le_rfl hband.2.1)).2
    have hs_lo : L ^ 2 / 4 ≤ s := by
      have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
      linarith only [(abs_le.mp (hband.2.2 k le_rfl (by omega))).1, hb.s0_range_lo, this]
    have hH_s_le1 : H / s ≤ 1 := by rw [div_le_one (by nlinarith only [hs_lo, hL])]; nlinarith only [hb.H_hi, hs_lo, hL]
    have hlog_Hs_le0 : Real.log (H / s) ≤ 0 := Real.log_nonpos (by positivity) hH_s_le1
    have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
    have hS_le : v3SInt b q n k ≤ -(n : ℝ) / (4 * L) := by
      have h1 : (n : ℝ) * (Real.log (k : ℝ) - q * s / 2) ≤ -(n : ℝ) * (q / 2) := by
        have := mul_le_mul_of_nonneg_left hterm1 hn_pos.le; linarith only [this]
      have h2 : -(n : ℝ) * (q / 2) ≤ -(n : ℝ) / (2 * L) := by
        have hmul := mul_le_mul_of_nonneg_left hb.q_lo hn_pos.le
        have hrew1 : -(n : ℝ) * (q / 2) = -((n : ℝ) * q) / 2 := by ring
        have hrew2 : -(n : ℝ) / (2 * L) = -((n : ℝ) * (1 / L)) / 2 := by ring
        linarith only [hmul, hrew1, hrew2]
      have h3 : (k : ℝ) * (q * s / 2 - Real.log (k : ℝ) + (1 / 2) * Real.log (H / s)) + 10 * (k : ℝ) ≤ 20 * (k : ℝ) := by
        have hqs_le : q * s / 2 - Real.log (k : ℝ) ≤ 10 := by
          rw [show q * s / 2 - Real.log (k : ℝ) = -(Real.log (k : ℝ) - q * s / 2) by ring,
            hmain_sign k le_rfl hband.2.1]
          have hlog_le : Real.log (s / s₀) ≤ 1 := by
            have hs_le : s ≤ s₀ + 2 := by linarith only [(abs_le.mp (hband.2.2 k le_rfl (by omega))).2]
            have hs_pos : 0 < s := by nlinarith only [hs_lo, hL]
            have h1' : Real.log (s / s₀) ≤ s / s₀ - 1 := Real.log_le_sub_one_of_pos (div_pos hs_pos hs0_pos)
            have h2' : s / s₀ - 1 ≤ 1 := by rw [sub_le_iff_le_add, div_le_iff₀ hs0_pos]; nlinarith only [hs_le, hb.s0_range_lo, hL]
            linarith only [h1', h2']
          have hq2 : (q / 2) * (s - s₀) ≤ 1 := by
            have hs_le : s - s₀ ≤ 2 := (abs_le.mp (hband.2.2 k le_rfl (by omega))).2
            have hq_le1 : q ≤ 1 := hb.q_hi.trans (by rw [div_le_one hL_pos]; linarith only [hL])
            nlinarith only [hs_le, hq_le1, hq_pos, hs_ge]
          linarith only [hlog_le, hq2]
        nlinarith only [hqs_le, hlog_Hs_le0, hk_pos]
      have h4 : 20 * (k : ℝ) ≤ (n : ℝ) / (4 * L) := by
        have h1' : (k : ℝ) ≤ (n : ℝ) / (L ^ 2 / 4) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith only [hs_lo, hks]
        have h2' : 20 * ((n : ℝ) / (L ^ 2 / 4)) = 80 * (n : ℝ) / L ^ 2 := by ring
        have h3' : 80 * (n : ℝ) / L ^ 2 ≤ (n : ℝ) / (4 * L) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) (by positivity)]
          have h320 : 320 * L ≤ L ^ 2 := by nlinarith only [hL]
          nlinarith only [h320, hn_pos]
        linarith only [h1', h2', h3']
      have hhalf : -(n : ℝ) / (2 * L) + (n : ℝ) / (4 * L) = -(n : ℝ) / (4 * L) := by ring
      have hS_ev' : v3SInt b q n k - ((n : ℝ) * (Real.log (k : ℝ) - q * s / 2)
          + (k : ℝ) * (q * s / 2 - Real.log (k : ℝ) + (1 / 2) * Real.log (H / s))) ≤ 10 * (k : ℝ) := hS_ev
      linarith only [hS_ev', h1, h2, h3, h4, hhalf]
    have htil := (htilted_term_bd k le_rfl hband.2.1).2
    have hsqrt_small : 10 ^ 9 * Real.sqrt (n : ℝ) ≤ (n : ℝ) / (4 * L) := by
      have hsq := Real.mul_self_sqrt hn_pos.le
      rw [le_div_iff₀ (by positivity)]
      have h1 : 4 * 10 ^ 9 * L ≤ L ^ 100 := by
        have hL99 : (4 * 10 ^ 9 : ℝ) ≤ L ^ 99 := by
          have hL2 : (10 ^ 12 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
          have hL97 : (1 : ℝ) ≤ L ^ 97 := one_le_pow₀ (by linarith only [hL])
          have hmul := mul_le_mul_of_nonneg_left hL97 (by positivity : 0 ≤ L ^ 2)
          linarith only [hL2, hmul, show L ^ 2 * L ^ 97 = L ^ 99 by ring]
        have := mul_le_mul_of_nonneg_right hL99 hL_pos.le
        linarith only [this, show L ^ 99 * L = L ^ 100 by ring]
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hL100_le_sqn) (Real.sqrt_nonneg (n : ℝ))
      linarith only [h2, hsq]
    unfold v3TiltedPot
    have hzero : -(n : ℝ) / (4 * L) + (n : ℝ) / (4 * L) = 0 := by ring
    linarith only [hS_le, hJ0_bounds.1, htil, hsqrt_small, hzero]
  -- Endpoint 2: `0 ≤ v3TiltedPot n p (v3BandHi n p)`:
  have hhi_ge : 0 ≤ v3TiltedPot n p (v3BandHi n p) := by
    set k := v3BandHi n p
    set s := (n : ℝ) / (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs0_ge10 : 10 ≤ s₀ := by nlinarith only [hb.s0_range_lo, hL]
    have hs_le : s ≤ s₀ - 1 := by
      have hmax_eq : max (1 : ℝ) (s₀ - 1) = s₀ - 1 := max_eq_right (by linarith only [hs0_ge10])
      have hk_ge : (n : ℝ) / (s₀ - 1) ≤ (k : ℝ) := by unfold k v3BandHi; rw [hmax_eq]; exact Nat.le_ceil _
      have h1 := (div_le_iff₀ (show 0 < s₀ - 1 by linarith only [hs0_ge10])).mp hk_ge
      exact (div_le_iff₀ hk_pos).mpr (by linarith only [h1])
    have hlog_le0 : Real.log (s / s₀) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hs0_pos).mpr (by linarith only [hs_le]))
    have hterm1 : q / 2 ≤ Real.log (k : ℝ) - q * s / 2 := by
      rw [hmain_sign k hband.2.1 le_rfl]; nlinarith only [hlog_le0, hs_le, hq_pos]
    have hS_ev := (abs_le.mp (v3_SInt_eval_band (A₀ := b) hb le_rfl (Nat.sub_le a 1) hband.2.1 le_rfl)).1
    have hs_lo : L ^ 2 / 4 ≤ s := by
      have : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
      linarith only [(abs_le.mp (hband.2.2 k hband.2.1 (by omega))).1, hb.s0_range_lo, this]
    have hs_hi : s ≤ 3 * L ^ 2 := by
      have : (2 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
      linarith only [(abs_le.mp (hband.2.2 k hband.2.1 (by omega))).2, hb.s0_range_hi, this]
    have hlog_Hs_ge : -3 * Real.log L ≤ Real.log (H / s) := by
      have hge : 1 / (12 * L ^ 2) ≤ H / s := by
        rw [div_le_div_iff₀ (by positivity) (by nlinarith only [hs_lo, hL])]
        have hH_ge : (240000 : ℝ) ≤ H := by linarith only [hb.H_lo, hL]
        nlinarith only [hs_hi, hH_ge, hL_pos]
      have h1 : -Real.log (12 * L ^ 2) ≤ Real.log (H / s) := by
        rw [← Real.log_inv, ← one_div]; exact Real.log_le_log (by positivity) hge
      have hlogL_ge10 : 10 ≤ Real.log L := by
        have h1' : Real.exp 10 ≤ (10 ^ 6 : ℝ) := by
          have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [h10]; have := pow_le_pow_left₀ (Real.exp_pos 1).le he3 10; norm_num at this ⊢; linarith
        calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
          _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 10) (h1'.trans hL)
      have hlog12 : Real.log (12 * L ^ 2) ≤ 3 * Real.log L := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]
        have h12 : Real.log 12 ≤ 10 := by
          have : (12 : ℝ) ≤ Real.exp 10 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 3
            norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
          calc Real.log 12 ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) this
            _ = 10 := Real.log_exp 10
        push_cast; linarith only [h12, hlogL_ge10]
      linarith only [h1, hlog12]
    have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
    have hS_ge : (n : ℝ) / (4 * L) ≤ v3SInt b q n k := by
      have h1 : (n : ℝ) / (2 * L) ≤ (n : ℝ) * (Real.log (k : ℝ) - q * s / 2) := by
        have h1a := mul_le_mul_of_nonneg_left hterm1 hn_pos.le
        have h1b := mul_le_mul_of_nonneg_left hb.q_lo hn_pos.le
        have hrew : (n : ℝ) * (1 / L) / 2 = (n : ℝ) / (2 * L) := by ring
        linarith only [h1a, h1b, hrew]
      have hqs_ge : -10 ≤ q * s / 2 - Real.log (k : ℝ) := by
        rw [show q * s / 2 - Real.log (k : ℝ) = -(Real.log (k : ℝ) - q * s / 2) by ring,
          hmain_sign k hband.2.1 le_rfl]
        have hlog_ge : -1 ≤ Real.log (s / s₀) := by
          have hs_ge2 : s₀ - 2 ≤ s := by linarith only [(abs_le.mp (hband.2.2 k hband.2.1 (by omega))).1]
          have h1' : 1 / 2 ≤ s / s₀ := by rw [div_le_div_iff₀ (by norm_num) hs0_pos]; nlinarith only [hs_ge2, hb.s0_range_lo, hL]
          have h2' : Real.exp (-1) ≤ 1 / 2 := by
            rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
            exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
          calc (-1 : ℝ) = Real.log (Real.exp (-1)) := (Real.log_exp (-1)).symm
            _ ≤ Real.log (s / s₀) := Real.log_le_log (Real.exp_pos _) (h2'.trans h1')
        have hq2 : -1 ≤ (q / 2) * (s - s₀) := by
          have hs_ge2 : -2 ≤ s - s₀ := (abs_le.mp (hband.2.2 k hband.2.1 (by omega))).1
          have hq_le1 : q ≤ 1 := hb.q_hi.trans (by rw [div_le_one hL_pos]; linarith only [hL])
          nlinarith only [hs_ge2, hq_le1, hq_pos, hs_le]
        linarith only [hlog_ge, hq2]
      have h2 : -(2 * Real.log L + 20) * (k : ℝ)
          ≤ (k : ℝ) * (q * s / 2 - Real.log (k : ℝ) + (1 / 2) * Real.log (H / s)) - 10 * (k : ℝ) := by
        have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL])
        have h3 : -(2 * Real.log L + 20) ≤ q * s / 2 - Real.log (k : ℝ) + (1 / 2) * Real.log (H / s) - 10 := by
          linarith only [hqs_ge, hlog_Hs_ge, hlogL_pos]
        have := mul_le_mul_of_nonneg_left h3 hk_pos.le
        linarith only [this]
      have h3 : (2 * Real.log L + 20) * (k : ℝ) ≤ (n : ℝ) / (4 * L) := by
        have h1' : (k : ℝ) ≤ 4 * (n : ℝ) / L ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hL_pos)]; nlinarith only [hs_lo, hks]
        have h2' : 2 * Real.log L + 20 ≤ L / 16 := by linarith only [log_le_div_500 hL, hL]
        have h3' : (2 * Real.log L + 20) * (k : ℝ) ≤ (L / 16) * (4 * (n : ℝ) / L ^ 2) :=
          mul_le_mul h2' h1' hk_pos.le (by positivity)
        have h4' : (L / 16) * (4 * (n : ℝ) / L ^ 2) = (n : ℝ) / (4 * L) := by field_simp [hL_pos.ne']; ring
        linarith only [h3', h4']
      have hhalf : (n : ℝ) / (2 * L) - (n : ℝ) / (4 * L) = (n : ℝ) / (4 * L) := by ring
      have hS_ev' : -(10 * (k : ℝ)) ≤ v3SInt b q n k - ((n : ℝ) * (Real.log (k : ℝ) - q * s / 2)
          + (k : ℝ) * (q * s / 2 - Real.log (k : ℝ) + (1 / 2) * Real.log (H / s))) := hS_ev
      linarith only [hS_ev', h1, h2, h3, hhalf]
    have htil := (htilted_term_bd k hband.2.1 le_rfl).1
    have hJ0_small : 20 * L ^ 3 ≤ (n : ℝ) / (4 * L) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq := Real.mul_self_sqrt hn_pos.le
      have hL100_le_n : L ^ 100 ≤ (n : ℝ) := by
        have hge1 : 1 ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
        nlinarith only [hL100_le_sqn, hsq, hge1]
      have h80 : 20 * L ^ 3 * (4 * L) ≤ L ^ 100 := by
        have hL96 : (80 : ℝ) ≤ L ^ 96 := le_trans (by linarith only [hL])
          (by simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ L by linarith only [hL]) (show 1 ≤ 96 by norm_num))
        have := mul_le_mul_of_nonneg_right hL96 (pow_nonneg hL_pos.le 4)
        linarith only [this, show L ^ 96 * L ^ 4 = L ^ 100 by ring]
      linarith only [h80, hL100_le_n]
    unfold v3TiltedPot
    linarith only [hS_ge, hJ0_bounds.2, htil, hJ0_small]
  -- Deduce `v3ZCenter` exists uniquely in `[v3BandLo, v3BandHi]` with `v3Pwl = 0`!
  have hinc : ∀ k, v3BandLo n p ≤ k → k < v3BandHi n p → 0 < v3TiltedPot n p (k + 1) - v3TiltedPot n p k :=
    fun k h1 h2 => (v3TiltedPot_step_k_asymptotic hb hmu_lo h1 h2.le).2
  have hcond : v3BandLo n p ≤ v3BandHi n p ∧ v3TiltedPot n p (v3BandLo n p) ≤ 0
      ∧ 0 ≤ v3TiltedPot n p (v3BandHi n p)
      ∧ ∀ k, v3BandLo n p ≤ k → k < v3BandHi n p → 0 < v3TiltedPot n p (k + 1) - v3TiltedPot n p k :=
    ⟨hband.2.1, hlo_le, hhi_ge, hinc⟩
  have hZ_spec : (v3BandLo n p : ℝ) ≤ v3ZCenter n p ∧ v3ZCenter n p ≤ (v3BandHi n p : ℝ)
      ∧ v3Pwl (v3TiltedPot n p) (v3ZCenter n p) = 0 := by
    unfold v3ZCenter v3ZCenterIn; rw [dite_eq_left hcond]
    exact (exists_unique_v3Pwl_zero (v3TiltedPot n p) hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose_spec.1
  -- Sharp location of `v3ZCenter`: evaluate `v3TiltedPot` at `k₀ := Nat.floor (n / s₀)` to get
  -- `|v3TiltedPot k₀| ≤ 2 * k₀ * log L`, hence `|v3ZCenter - k₀| ≤ 4 * k₀ * log L / D`,
  -- so for any `|k - v3ZCenter| ≤ L ^ 60`, `k ∈ [v3BandLo, v3BandHi]` AND `|n / k - s₀| ≤ 10 * log L / L`!
  refine ⟨hlo_le, hhi_ge, hZ_spec.1, hZ_spec.2.1, hZ_spec.2.2, ?_⟩
  intro k hk_near
  set k₀ : ℕ := Nat.floor ((n : ℝ) / s₀)
  have hk0_in_band : v3BandLo n p ≤ k₀ ∧ k₀ ≤ v3BandHi n p := by
    constructor
    · unfold v3BandLo k₀
      exact Nat.floor_mono (div_le_div_of_nonneg_left hn_pos.le hs0_pos (by linarith))
    · unfold v3BandHi k₀
      have hmax_eq : max (1 : ℝ) (s₀ - 1) = s₀ - 1 := max_eq_right (by nlinarith only [hb.s0_range_lo, hL])
      rw [hmax_eq]
      have h1 : (Nat.floor ((n : ℝ) / s₀) : ℝ) ≤ (n : ℝ) / s₀ := Nat.floor_le (by positivity)
      have h2 : (n : ℝ) / s₀ ≤ (n : ℝ) / (s₀ - 1) := div_le_div_of_nonneg_left hn_pos.le (by nlinarith only [hb.s0_range_lo, hL]) (by linarith)
      have h3 : (n : ℝ) / (s₀ - 1) ≤ (Nat.ceil ((n : ℝ) / (s₀ - 1)) : ℝ) := Nat.le_ceil _
      exact_mod_cast (h1.trans (h2.trans h3))
  have hk0_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0_ge_lo : (n : ℝ) / s₀ - 1 < (k₀ : ℝ) := by linarith only [Nat.lt_floor_add_one ((n : ℝ) / s₀)]
  have hk0_le_hi : (k₀ : ℝ) ≤ (n : ℝ) / s₀ := Nat.floor_le (by positivity)
  have hs_k0_close : |(n : ℝ) / (k₀ : ℝ) - s₀| ≤ 3 * s₀ / (k₀ : ℝ) := by
    have hdiff : (n : ℝ) / (k₀ : ℝ) - s₀ = ((n : ℝ) / s₀ - (k₀ : ℝ)) * (s₀ / (k₀ : ℝ)) := by
      field_simp [hk0_pos.ne', hs0_pos.ne']
    rw [hdiff, abs_mul, abs_of_pos (div_pos hs0_pos hk0_pos)]
    have h1 : |(n : ℝ) / s₀ - (k₀ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith only [hk0_le_hi], by linarith only [hk0_ge_lo]⟩
    have := mul_le_mul_of_nonneg_right h1 (div_pos hs0_pos hk0_pos).le
    have h3 : 3 * s₀ / (k₀ : ℝ) = 3 * (s₀ / (k₀ : ℝ)) := by ring
    linarith only [this, div_pos hs0_pos hk0_pos, h3]
  -- Bound `|v3TiltedPot n p k₀| ≤ 2 * k₀ * Real.log L`:
  have hlogL_ge10 : 10 ≤ Real.log L := by
    have h1' : Real.exp 10 ≤ (10 ^ 6 : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h10]; have := pow_le_pow_left₀ (Real.exp_pos 1).le he3 10; norm_num at this ⊢; linarith
    calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 10) (h1'.trans hL)
  have hpot_k0 : |v3TiltedPot n p k₀| ≤ 3 * (k₀ : ℝ) * Real.log L := by
    have hS0 := v3_SInt_eval_band (A₀ := b) hb le_rfl (Nat.sub_le a 1) hk0_in_band.1 hk0_in_band.2
    set sk0 := (n : ℝ) / (k₀ : ℝ)
    have hsk0_pos : 0 < sk0 := div_pos hn_pos hk0_pos
    have hsk0_ge : s₀ ≤ sk0 := (le_div_iff₀ hk0_pos).mpr (by have := (le_div_iff₀ hs0_pos).mp hk0_le_hi; linarith only [this])
    have hmain_k0 : |Real.log (k₀ : ℝ) - q * sk0 / 2| ≤ 6 * L / (k₀ : ℝ) := by
      rw [hmain_sign k₀ hk0_in_band.1 hk0_in_band.2]
      have hlog_nn : 0 ≤ Real.log (sk0 / s₀) := Real.log_nonneg ((one_le_div hs0_pos).mpr hsk0_ge)
      have hlog_le : Real.log (sk0 / s₀) ≤ 3 / (k₀ : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hsk0_pos hs0_pos)
        have h2 : sk0 / s₀ - 1 = (sk0 - s₀) / s₀ := by field_simp [hs0_pos.ne']
        have h3 : (sk0 - s₀) / s₀ ≤ (3 * s₀ / (k₀ : ℝ)) / s₀ :=
          div_le_div_of_nonneg_right ((abs_le.mp hs_k0_close).2) hs0_pos.le
        have h4 : (3 * s₀ / (k₀ : ℝ)) / s₀ = 3 / (k₀ : ℝ) := by field_simp [hs0_pos.ne', hk0_pos.ne']
        linarith only [h1, h2, h3, h4]
      have hq_part : (q / 2) * (sk0 - s₀) ≤ 5 * L / (k₀ : ℝ) := by
        have h1 : (q / 2) * (sk0 - s₀) ≤ (q / 2) * (3 * s₀ / (k₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left ((abs_le.mp hs_k0_close).2) (by positivity)
        have h2 : (q / 2) * (3 * s₀ / (k₀ : ℝ)) = 3 * (q * s₀ / 2) / (k₀ : ℝ) := by ring
        have h3 : q * s₀ / 2 ≤ L := by
          have : 0 ≤ Real.log s₀ := Real.log_nonneg (by nlinarith only [hb.s0_range_lo, hL])
          linarith only [hq_s0, this]
        calc (q / 2) * (sk0 - s₀) ≤ (q / 2) * (3 * s₀ / (k₀ : ℝ)) := h1
          _ = 3 * (q * s₀ / 2) / (k₀ : ℝ) := h2
          _ ≤ 5 * L / (k₀ : ℝ) := div_le_div_of_nonneg_right (by linarith only [h3, hL_pos]) hk0_pos.le
      have h3L : 3 / (k₀ : ℝ) ≤ L / (k₀ : ℝ) := div_le_div_of_nonneg_right (by linarith only [hL]) hk0_pos.le
      rw [abs_of_nonpos (by nlinarith only [hlog_nn, hsk0_ge, hq_pos])]
      have h51 : 5 * L / (k₀ : ℝ) + L / (k₀ : ℝ) = 6 * L / (k₀ : ℝ) := by ring
      linarith only [hlog_le, hq_part, h3L, h51]
    have hterm1 : |(n : ℝ) * (Real.log (k₀ : ℝ) - q * sk0 / 2)| ≤ 6 * L * sk0 := by
      rw [abs_mul, abs_of_pos hn_pos]
      have h1 := mul_le_mul_of_nonneg_left hmain_k0 hn_pos.le
      have h2 : (n : ℝ) * (6 * L / (k₀ : ℝ)) = 6 * L * sk0 := by dsimp only [sk0]; ring
      linarith only [h1, h2]
    have hsk0_le : sk0 ≤ 3 * L ^ 2 := by
      have : (2 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
      linarith only [(abs_le.mp (hband.2.2 k₀ hk0_in_band.1 (by omega))).2, hb.s0_range_hi, this]
    have hk0_ge_L50 : L ^ 50 ≤ (k₀ : ℝ) := by
      have h1 : (n : ℝ) / s₀ - 1 ≥ L ^ 50 := by
        have hsq := Real.mul_self_sqrt hn_pos.le
        have hge1 : 1 ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
        have hL100_n : L ^ 100 ≤ (n : ℝ) := by nlinarith only [hL100_le_sqn, hsq, hge1]
        have h2 : (L ^ 50 + 1) * s₀ ≤ L ^ 100 := by
          have hL50 : (1 : ℝ) ≤ L ^ 50 := one_le_pow₀ (by linarith only [hL])
          have hL48 : (4 : ℝ) ≤ L ^ 48 := le_trans (by linarith only [hL])
            (by simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ L by linarith only [hL]) (show 1 ≤ 48 by norm_num))
          have hmul1 : (L ^ 50 + 1) * s₀ ≤ (2 * L ^ 50) * (2 * L ^ 2) :=
            mul_le_mul (by linarith only [hL50]) hb.s0_range_hi hs0_pos.le (by positivity)
          have hmul2 : 4 * L ^ 52 ≤ L ^ 100 := by
            have := mul_le_mul_of_nonneg_right hL48 (pow_nonneg hL_pos.le 52)
            linarith only [this, show L ^ 48 * L ^ 52 = L ^ 100 by ring]
          linarith only [hmul1, hmul2, show (2 * L ^ 50) * (2 * L ^ 2) = 4 * L ^ 52 by ring]
        have h3 : L ^ 50 + 1 ≤ (n : ℝ) / s₀ := (le_div_iff₀ hs0_pos).mpr (h2.trans hL100_n)
        linarith only [h3]
      linarith only [hk0_ge_lo, h1]
    have hlog_Hs_abs : |Real.log (H / sk0)| ≤ 3 * Real.log L := by
      have hle1 : H / sk0 ≤ 1 := by
        rw [div_le_one hsk0_pos]; nlinarith only [hb.H_hi, hsk0_ge, hb.s0_range_lo, hL]
      have hge : 1 / (12 * L ^ 2) ≤ H / sk0 := by
        rw [div_le_div_iff₀ (by positivity) hsk0_pos]
        have hH_ge : (240000 : ℝ) ≤ H := by linarith only [hb.H_lo, hL]
        nlinarith only [hsk0_le, hH_ge, hL_pos]
      have hlog12 : Real.log (12 * L ^ 2) ≤ 3 * Real.log L := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]
        have h12 : Real.log 12 ≤ 10 := by
          have : (12 : ℝ) ≤ Real.exp 10 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 3
            norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
          calc Real.log 12 ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) this
            _ = 10 := Real.log_exp 10
        push_cast; linarith only [h12, hlogL_ge10]
      rw [abs_of_nonpos (Real.log_nonpos (by positivity) hle1)]
      have h1 : -Real.log (12 * L ^ 2) ≤ Real.log (H / sk0) := by
        rw [← Real.log_inv, ← one_div]; exact Real.log_le_log (by positivity) hge
      linarith only [h1, hlog12]
    have htil_k0 := htilted_term_bd k₀ hk0_in_band.1 hk0_in_band.2
    have htil_small : 10 ^ 9 * Real.sqrt (n : ℝ) ≤ (k₀ : ℝ) := by
      have hsq := Real.mul_self_sqrt hn_pos.le
      have h1 : (n : ℝ) / (3 * L ^ 2) ≤ (k₀ : ℝ) := by
        have h2 : (n : ℝ) / s₀ - 1 ≥ (n : ℝ) / (3 * L ^ 2) := by
          have h3 : (n : ℝ) / (2 * L ^ 2) ≤ (n : ℝ) / s₀ := div_le_div_of_nonneg_left hn_pos.le hs0_pos hb.s0_range_hi
          have h4 : (n : ℝ) / (2 * L ^ 2) - (n : ℝ) / (3 * L ^ 2) = (n : ℝ) / (6 * L ^ 2) := by field_simp [hL_pos.ne']; ring
          have h5 : 1 ≤ (n : ℝ) / (6 * L ^ 2) := by
            rw [one_le_div (by positivity)]
            have hge1 : 1 ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
            have hL100_n : L ^ 100 ≤ (n : ℝ) := by nlinarith only [hL100_le_sqn, hsq, hge1]
            have h6 : 6 * L ^ 2 ≤ L ^ 100 := by
              have hL98 : (6 : ℝ) ≤ L ^ 98 := le_trans (by linarith only [hL])
                (by simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ L by linarith only [hL]) (show 1 ≤ 98 by norm_num))
              have := mul_le_mul_of_nonneg_right hL98 (sq_nonneg L)
              linarith only [this, show L ^ 98 * L ^ 2 = L ^ 100 by ring]
            linarith only [h6, hL100_n]
          linarith only [h3, h4, h5]
        linarith only [hk0_ge_lo, h2]
      have h2 : 10 ^ 9 * Real.sqrt (n : ℝ) ≤ (n : ℝ) / (3 * L ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h3 : 3 * 10 ^ 9 * L ^ 2 ≤ L ^ 100 := by
          have hL98 : (3 * 10 ^ 9 : ℝ) ≤ L ^ 98 := by
            have hL2 : (10 ^ 12 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
            have hL96 : (1 : ℝ) ≤ L ^ 96 := one_le_pow₀ (by linarith only [hL])
            have := mul_le_mul_of_nonneg_left hL96 (sq_nonneg L)
            linarith only [hL2, this, show L ^ 2 * L ^ 96 = L ^ 98 by ring]
          have := mul_le_mul_of_nonneg_right hL98 (sq_nonneg L)
          linarith only [this, show L ^ 98 * L ^ 2 = L ^ 100 by ring]
        have := mul_le_mul_of_nonneg_left (h3.trans hL100_le_sqn) (Real.sqrt_nonneg (n : ℝ))
        linarith only [this, hsq]
      exact h2.trans h1
    have h6L_small : 6 * L * sk0 + 20 * L ^ 3 ≤ (k₀ : ℝ) := by
      have h1 : 6 * L * sk0 + 20 * L ^ 3 ≤ 38 * L ^ 3 := by nlinarith only [hsk0_le, hL_pos]
      have h2 : 38 * L ^ 3 ≤ L ^ 50 := by
        have hL47 : (38 : ℝ) ≤ L ^ 47 := le_trans (by linarith only [hL])
          (by simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ L by linarith only [hL]) (show 1 ≤ 47 by norm_num))
        have := mul_le_mul_of_nonneg_right hL47 (pow_nonneg hL_pos.le 3)
        linarith only [this, show L ^ 47 * L ^ 3 = L ^ 50 by ring]
      linarith only [h1, h2, hk0_ge_L50]
    have hterm2 : |(k₀ : ℝ) * (q * sk0 / 2 - Real.log (k₀ : ℝ))| ≤ 6 * L := by
      rw [abs_mul, abs_of_pos hk0_pos, show q * sk0 / 2 - Real.log (k₀ : ℝ) = -(Real.log (k₀ : ℝ) - q * sk0 / 2) by ring, abs_neg]
      have := mul_le_mul_of_nonneg_left hmain_k0 hk0_pos.le
      rw [mul_div_cancel₀ _ hk0_pos.ne'] at this; exact this
    have h6L_k0 : 6 * L ≤ (k₀ : ℝ) := by
      have : 6 * L ≤ 6 * L * sk0 + 20 * L ^ 3 := by nlinarith only [hsk0_ge, hb.s0_range_lo, hL]
      linarith only [this, h6L_small]
    unfold v3TiltedPot
    have hS0_abs := abs_le.mp hS0
    have ht1 := abs_le.mp hterm1; have ht2 := abs_le.mp hterm2; have hHs := abs_le.mp hlog_Hs_abs
    have hmul_Hs : |(k₀ : ℝ) * ((1 / 2) * Real.log (H / sk0))| ≤ (3 / 2 : ℝ) * (k₀ : ℝ) * Real.log L := by
      rw [abs_mul, abs_of_pos hk0_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith only [hlog_Hs_abs, hk0_pos]
    have hHs_k := abs_le.mp hmul_Hs
    have hrew_S : (k₀ : ℝ) * (q * sk0 / 2 - Real.log (k₀ : ℝ) + (1 / 2) * Real.log (H / sk0))
        = (k₀ : ℝ) * (q * sk0 / 2 - Real.log (k₀ : ℝ)) + (k₀ : ℝ) * ((1 / 2) * Real.log (H / sk0)) := by ring
    rw [hrew_S] at hS0_abs
    have h13k0 : 13 * (k₀ : ℝ) ≤ (3 / 2 : ℝ) * (k₀ : ℝ) * Real.log L := by nlinarith only [hlogL_ge10, hk0_pos]
    have h20_nn : 0 ≤ 20 * L ^ 3 := by positivity
    exact abs_le.mpr ⟨by linarith only [hS0_abs.1, ht1.1, ht2.1, hHs_k.1, h6L_small, h6L_k0, hJ0_bounds.2, htil_k0.1, h13k0],
      by linarith only [hS0_abs.2, ht1.2, ht2.2, hHs_k.2, h6L_small, h6L_k0, hJ0_bounds.1, htil_k0.2, htil_small, h13k0, h20_nn]⟩
  -- Use `v3Pwl_slope_bounds` on `[v3BandLo, v3BandHi]` with `d_lo = v3D n p / 2`, `d_hi = 2 * v3D n p`:
  have hD_pos : 0 < v3D n p := lt_of_lt_of_le (by positivity) hb.D_lo
  have hslope : ∀ m, v3BandLo n p ≤ m → m < v3BandHi n p →
      v3D n p / 2 ≤ v3TiltedPot n p (m + 1) - v3TiltedPot n p m
        ∧ v3TiltedPot n p (m + 1) - v3TiltedPot n p m ≤ 2 * v3D n p := by
    intro m hm1 hm2
    have hs := (v3TiltedPot_step_k_asymptotic hb hmu_lo hm1 hm2.le).1
    have h5 : 5 * L ^ 2 ≤ v3D n p / 2 := by nlinarith only [hb.D_lo, hL]
    exact ⟨by linarith only [(abs_le.mp hs).1, h5], by linarith only [(abs_le.mp hs).2, h5, hD_pos]⟩
  -- Bound `|v3ZCenter n p - k₀| ≤ 6 * k₀ * Real.log L / v3D n p`:
  have hZ_k0_dist : |v3ZCenter n p - (k₀ : ℝ)| ≤ 6 * (k₀ : ℝ) * Real.log L / v3D n p := by
    rcases le_total (k₀ : ℝ) (v3ZCenter n p) with hle | hle
    · have hb1 := (v3Pwl_slope_bounds (v3TiltedPot n p) hslope (by exact_mod_cast hk0_in_band.1) hle hZ_spec.2.1).1
      rw [v3Pwl_nat, hZ_spec.2.2] at hb1
      rw [abs_of_nonneg (sub_nonneg.mpr hle), le_div_iff₀ hD_pos]
      linarith only [hb1, (abs_le.mp hpot_k0).1]
    · have hb1 := (v3Pwl_slope_bounds (v3TiltedPot n p) hslope hZ_spec.1 hle (by exact_mod_cast hk0_in_band.2)).1
      rw [v3Pwl_nat, hZ_spec.2.2] at hb1
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, le_div_iff₀ hD_pos]
      linarith only [hb1, (abs_le.mp hpot_k0).2]
  -- Deduce `|(k : ℝ) - (n : ℝ) / s₀| ≤ 8 * (n / s₀) * Real.log L / v3D n p`, hence `k ∈ [v3BandLo, v3BandHi]` and `|n / k - s₀| ≤ 10 log L / L`!
  have hD_eq : v3D n p = (q / 2) * s₀ ^ 2 := by
    have h1 := hb.D_eq; dsimp only [q, H, v3H] at *
    have h2 : s₀ ^ 2 / (2 * (1 / q)) = (q / 2) * s₀ ^ 2 := by field_simp [hq_pos.ne']
    linarith only [h1, h2]
  have hD_ge_s0L : (9 / 10 : ℝ) * s₀ * L ≤ v3D n p := by
    have hlog_s0 : Real.log s₀ ≤ 2 * Real.log L + 1 := by
      calc Real.log s₀ ≤ Real.log (2 * L ^ 2) := Real.log_le_log hs0_pos hb.s0_range_hi
        _ = Real.log 2 + 2 * Real.log L := by rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]; norm_num
        _ ≤ 2 * Real.log L + 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : (9 / 10 : ℝ) * L ≤ L - Real.log s₀ := by linarith only [hlog_s0, log_le_div_500 hL, hL]
    have h2 : v3D n p = s₀ * (L - Real.log s₀) := by
      rw [hD_eq, show (q / 2) * s₀ ^ 2 = s₀ * (q * s₀ / 2) by ring, hq_s0]
    rw [h2]; nlinarith only [h1, hs0_pos]
  have hk_ns0 : |(k : ℝ) - (n : ℝ) / s₀| ≤ 8 * ((n : ℝ) / s₀) * Real.log L / (s₀ * L) := by
    have hL60_small : L ^ 60 + 1 ≤ ((n : ℝ) / s₀) * Real.log L / (s₀ * L) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq := Real.mul_self_sqrt hn_pos.le
      have hge1 : 1 ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
      have hL100_n : L ^ 100 ≤ (n : ℝ) := by nlinarith only [hL100_le_sqn, hsq, hge1]
      have h1 : (L ^ 60 + 1) * (s₀ * L) * s₀ ≤ (n : ℝ) * Real.log L := by
        have hL60_1 : L ^ 60 + 1 ≤ 2 * L ^ 60 := by linarith only [one_le_pow₀ (show (1 : ℝ) ≤ L by linarith only [hL]) (n := 60)]
        have hs02 : s₀ * L * s₀ ≤ 4 * L ^ 5 := by
          have := pow_le_pow_left₀ hs0_pos.le hb.s0_range_hi 2
          nlinarith only [this, hL_pos, show (2 * L ^ 2) ^ 2 = 4 * L ^ 4 by ring]
        have hprod : (L ^ 60 + 1) * (s₀ * L) * s₀ ≤ 8 * L ^ 65 := by
          have h1' := mul_le_mul hL60_1 hs02 (by positivity) (by positivity)
          linarith only [h1', show (L ^ 60 + 1) * (s₀ * L) * s₀ = (L ^ 60 + 1) * (s₀ * L * s₀) by ring,
            show (2 * L ^ 60) * (4 * L ^ 5) = 8 * L ^ 65 by ring]
        have h8L : 8 * L ^ 65 ≤ L ^ 100 := by
          have hL35 : (8 : ℝ) ≤ L ^ 35 := le_trans (by linarith only [hL])
            (by simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ L by linarith only [hL]) (show 1 ≤ 35 by norm_num))
          have := mul_le_mul_of_nonneg_right hL35 (pow_nonneg hL_pos.le 65)
          linarith only [this, show L ^ 35 * L ^ 65 = L ^ 100 by ring]
        nlinarith only [hprod, h8L, hL100_n, hlogL_ge10]
      rw [show (n : ℝ) / s₀ * Real.log L = ((n : ℝ) * Real.log L) / s₀ by ring, le_div_iff₀ hs0_pos]
      linarith only [h1]
    have h6_le : 6 * (k₀ : ℝ) * Real.log L / v3D n p ≤ 7 * ((n : ℝ) / s₀) * Real.log L / (s₀ * L) := by
      calc 6 * (k₀ : ℝ) * Real.log L / v3D n p
          ≤ 6 * ((n : ℝ) / s₀) * Real.log L / ((9 / 10 : ℝ) * s₀ * L) :=
            div_le_div₀ (by positivity) (by nlinarith only [hk0_le_hi, hlogL_ge10]) (by positivity) hD_ge_s0L
        _ = (60 / 9 : ℝ) * (((n : ℝ) / s₀) * Real.log L / (s₀ * L)) := by ring
        _ ≤ 7 * ((n : ℝ) / s₀) * Real.log L / (s₀ * L) := by
            have hnn : 0 ≤ ((n : ℝ) / s₀) * Real.log L / (s₀ * L) := by positivity
            have h7 : 7 * ((n : ℝ) / s₀) * Real.log L / (s₀ * L) = 7 * (((n : ℝ) / s₀) * Real.log L / (s₀ * L)) := by ring
            linarith only [hnn, h7]
    have hk0_ns0 : |(k₀ : ℝ) - (n : ℝ) / s₀| ≤ 1 := abs_le.mpr ⟨by linarith only [hk0_ge_lo], by linarith only [hk0_le_hi]⟩
    have htri : |(k : ℝ) - (n : ℝ) / s₀| ≤ |(k : ℝ) - v3ZCenter n p| + |v3ZCenter n p - (k₀ : ℝ)| + |(k₀ : ℝ) - (n : ℝ) / s₀| := by
      calc |(k : ℝ) - (n : ℝ) / s₀|
          = |((k : ℝ) - v3ZCenter n p) + ((v3ZCenter n p - (k₀ : ℝ)) + ((k₀ : ℝ) - (n : ℝ) / s₀))| := by ring_nf
        _ ≤ |(k : ℝ) - v3ZCenter n p| + |(v3ZCenter n p - (k₀ : ℝ)) + ((k₀ : ℝ) - (n : ℝ) / s₀)| := abs_add_le _ _
        _ ≤ |(k : ℝ) - v3ZCenter n p| + (|v3ZCenter n p - (k₀ : ℝ)| + |(k₀ : ℝ) - (n : ℝ) / s₀|) :=
            add_le_add le_rfl (abs_add_le _ _)
        _ = _ := by ring
    have h8 : 7 * ((n : ℝ) / s₀) * Real.log L / (s₀ * L) + ((n : ℝ) / s₀) * Real.log L / (s₀ * L)
        = 8 * ((n : ℝ) / s₀) * Real.log L / (s₀ * L) := by ring
    linarith only [htri, hk_near, hZ_k0_dist, hk0_ns0, h6_le, hL60_small, h8]
  -- Now `|(k : ℝ) - n / s₀| ≤ 8 * (n / s₀) * log L / (s₀ * L) ≤ (n / s₀) / (2 * s₀)` immediately gives:
  -- (a) `v3BandLo ≤ k ≤ v3BandHi`, AND (b) `|n / k - s₀| ≤ 10 * log L / L`!
  have h8_small : 8 * Real.log L / (s₀ * L) ≤ 1 / (2 * (s₀ + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 8 * Real.log L * (2 * (s₀ + 1)) ≤ 16 * Real.log L * (2 * s₀) := by
      have : s₀ + 1 ≤ 2 * s₀ := by nlinarith only [hb.s0_range_lo, hL]
      nlinarith only [this, hlogL_ge10]
    have h2 : 32 * Real.log L ≤ L := by linarith only [log_le_div_500 hL, hL]
    nlinarith only [h1, h2, hs0_pos]
  have h8_small_110 : 8 * Real.log L / (s₀ * L) ≤ 1 / 10 := by
    refine h8_small.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hb.s0_range_lo, hL]
  have hk_band_lo : v3BandLo n p ≤ k := by
    have h1 : (n : ℝ) / (s₀ + 1) ≤ (k : ℝ) := by
      have hdiff : (n : ℝ) / s₀ - (n : ℝ) / (s₀ + 1) = ((n : ℝ) / s₀) * (1 / (s₀ + 1)) := by
        field_simp [hs0_pos.ne', (show s₀ + 1 ≠ 0 by positivity)]; ring
      have h2 : 8 * ((n : ℝ) / s₀) * Real.log L / (s₀ * L) ≤ ((n : ℝ) / s₀) * (1 / (2 * (s₀ + 1))) := by
        have hrew : 8 * ((n : ℝ) / s₀) * Real.log L / (s₀ * L) = ((n : ℝ) / s₀) * (8 * Real.log L / (s₀ * L)) := by ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left h8_small (by positivity)
      have h3 : ((n : ℝ) / s₀) * (1 / (2 * (s₀ + 1))) ≤ ((n : ℝ) / s₀) * (1 / (s₀ + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hs0_pos]
      linarith only [(abs_le.mp hk_ns0).1, hdiff, h2, h3]
    have hfl : (v3BandLo n p : ℝ) ≤ (n : ℝ) / (s₀ + 1) := Nat.floor_le (by positivity)
    exact_mod_cast (hfl.trans h1)
  have hk_band_hi : k ≤ v3BandHi n p := by
    have hmax_eq : max (1 : ℝ) (s₀ - 1) = s₀ - 1 := max_eq_right (by nlinarith only [hb.s0_range_lo, hL])
    have hs0_ge10 : 10 ≤ s₀ := by nlinarith only [hb.s0_range_lo, hL]
    have h1 : (k : ℝ) ≤ (n : ℝ) / (s₀ - 1) := by
      have hdiff : (n : ℝ) / (s₀ - 1) - (n : ℝ) / s₀ = ((n : ℝ) / s₀) * (1 / (s₀ - 1)) := by
        field_simp [hs0_pos.ne', (show s₀ - 1 ≠ 0 by linarith only [hs0_ge10])]; ring
      have h2 : 8 * ((n : ℝ) / s₀) * Real.log L / (s₀ * L) ≤ ((n : ℝ) / s₀) * (1 / (2 * (s₀ + 1))) := by
        have hrew : 8 * ((n : ℝ) / s₀) * Real.log L / (s₀ * L) = ((n : ℝ) / s₀) * (8 * Real.log L / (s₀ * L)) := by ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left h8_small (by positivity)
      have h3 : ((n : ℝ) / s₀) * (1 / (2 * (s₀ + 1))) ≤ ((n : ℝ) / s₀) * (1 / (s₀ - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by linarith only [hs0_ge10])]; linarith only [hs0_ge10]
      linarith only [(abs_le.mp hk_ns0).2, hdiff, h2, h3]
    have hcl : (n : ℝ) / (s₀ - 1) ≤ (v3BandHi n p : ℝ) := by unfold v3BandHi; rw [hmax_eq]; exact Nat.le_ceil _
    exact_mod_cast (h1.trans hcl)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge_910 : (9 / 10 : ℝ) * ((n : ℝ) / s₀) ≤ (k : ℝ) := by
    have hrew : 8 * ((n : ℝ) / s₀) * Real.log L / (s₀ * L) = ((n : ℝ) / s₀) * (8 * Real.log L / (s₀ * L)) := by ring
    have h1 := (abs_le.mp hk_ns0).1
    rw [hrew] at h1
    have h2 : ((n : ℝ) / s₀) * (8 * Real.log L / (s₀ * L)) ≤ ((n : ℝ) / s₀) * (1 / 10) :=
      mul_le_mul_of_nonneg_left h8_small_110 (by positivity)
    linarith only [h1, h2]
  have hs_sharp : |(n : ℝ) / (k : ℝ) - s₀| ≤ 10 * Real.log L / L := by
    have hrew : (n : ℝ) / (k : ℝ) - s₀ = s₀ * ((n : ℝ) / s₀ - (k : ℝ)) / (k : ℝ) := by
      field_simp [hk_pos.ne', hs0_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos hs0_pos, abs_of_pos hk_pos, abs_sub_comm]
    calc s₀ * |(k : ℝ) - (n : ℝ) / s₀| / (k : ℝ)
        ≤ s₀ * (8 * ((n : ℝ) / s₀) * Real.log L / (s₀ * L)) / ((9 / 10 : ℝ) * ((n : ℝ) / s₀)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hk_ns0 hs0_pos.le) (by positivity) hk_ge_910
      _ = (80 / 9 : ℝ) * (Real.log L / L) := by field_simp [hs0_pos.ne', hn_pos.ne', hL_pos.ne']; ring
      _ ≤ 10 * Real.log L / L := by
          have hnn : 0 ≤ Real.log L / L := by positivity
          have h10 : 10 * Real.log L / L = 10 * (Real.log L / L) := by ring
          linarith only [hnn, h10]
  exact ⟨hk_band_lo, hk_band_hi, hs_sharp⟩

end ChiGnpE2E
