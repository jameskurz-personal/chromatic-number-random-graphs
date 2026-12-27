module

public import ChiGnpE2E.V3DisjointFamily
public import ChiGnpE2E.V3Saddle
public import ChiGnpE2E.CriticalWindow17
import Mathlib.Tactic

/-!
# The critical window with the integer independent-set cutoff

Here the width uses the actual `v3ACut`. The displacement of that integer
from `s₀ + 2 H` enters the exponent before taking any limit.

The width limits and subsequence results are unconditional. The chromatic
limit laws below depend on `V3WindowTests`, the uniform first and second
moment estimates on typical disjoint fibres. This file does not establish
those estimates.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

private theorem v3L_top : Tendsto v3L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem v3LL_small :
    Tendsto (fun n => Real.log (v3L n) / v3L n) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp v3L_top

theorem v3_crit_H_ratio (A : ℝ) :
    Tendsto (fun n => 2 * critH A n / v3L n) atTop (𝓝 1) := by
  have h := (critWindow_twoH_asymp A).div_atTop v3L_top
  have h' : Tendsto (fun n => 1 / v3L n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop v3L_top
  have ht := ((h.sub (v3LL_small.const_mul (A / 2))).sub h').add_const 1
  simp only [mul_zero, sub_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [v3L_top.eventually_gt_atTop 0] with n hn
  unfold v3L at *
  field_simp
  ring

theorem v3_crit_regime (A : ℝ) : V3Regime (critP A) 1 := by
  have h := v3LL_small.const_mul A
  rw [mul_zero] at h
  refine ⟨one_pos, ?_, ?_⟩
  · filter_upwards [h.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)), v3L_top.eventually_gt_atTop 6] with n hn hL
    change -1 < A * (Real.log (v3L n) / v3L n) ∧ A * (Real.log (v3L n) / v3L n) < 1 at hn
    change 1 / v3L n ≤ (2 + A * Real.log (v3L n) / v3L n) / v3L n ∧
      (2 + A * Real.log (v3L n) / v3L n) / v3L n ≤ 1 / 2
    rw [mul_div_assoc, div_le_div_iff_of_pos_right (by linarith : 0 < v3L n),
      div_le_iff₀ (by linarith : 0 < v3L n)]
    constructor <;> linarith [hn.1, hn.2]
  · refine tendsto_atTop.2 fun b => ?_
    have hb := v3LL_small.const_mul b
    rw [mul_zero] at hb
    filter_upwards [hb.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      (v3_crit_H_ratio A).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      v3L_top.eventually_gt_atTop 1] with n hn hH hL
    change b * (Real.log (v3L n) / v3L n) < 1 / 4 at hn
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < v3L n)] at hn
    change 1 / 2 < 2 * critH A n / v3L n at hH
    rw [lt_div_iff₀ (by linarith : 0 < v3L n)] at hH
    change b ≤ critH A n / Real.log (v3L n)
    rw [le_div_iff₀ (Real.log_pos hL)]
    linarith

/-- Width factorization at the true integer cutoff. -/
theorem v3_sigma_factor {n : ℕ} {p : ℝ}
    (hm : 0 < v3Mu n p (v3ACut n p)) (ht : 0 < v3TProxy n p (v3ACut n p)) :
    v3Sigma n p = Real.sqrt (v3TProxy n p (v3ACut n p)) / v3D n p *
      critWidthFactor (v3RhoProxy n p) := by
  unfold v3Sigma critWidthFactor v3RhoProxy
  rw [Real.sqrt_div ht.le]
  have hs := Real.sqrt_pos.mpr ht
  have hu := Real.sqrt_pos.mpr hm
  rw [div_div_eq_mul_div]
  by_cases hd : v3D n p = 0
  · simp [hd]
  field_simp

/-- The signed error in the exponent after factoring out the continuous proxy. -/
noncomputable def v3CutShift (A : ℝ) (n : ℕ) : ℝ :=
  (v3ACut n (critP A n) : ℝ) - v3S0 n (critP A n) - 2 * critH A n

noncomputable def v3CutExponent (A : ℝ) (n : ℕ) : ℝ :=
  let d := v3CutShift A n
  1 / 2 - 2 * d - d ^ 2 / (2 * critH A n) -
    (2 * critH A n + d) ^ 2 / (2 * v3S0 n (critP A n))

theorem v3_cut_ratio {A : ℝ} {n : ℕ} (hn : 0 < (n : ℝ)) (hL : 0 < v3L n)
    (hH : 0 < critH A n) (hs : 0 < v3S0 n (critP A n)) :
    v3TProxy n (critP A n) (v3ACut n (critP A n)) / critTProxy A n =
      Real.exp (v3CutExponent A n) / (v3S0 n (critP A n) / (2 * critH A n * v3L n)) := by
  let H := critH A n
  let s := v3S0 n (critP A n)
  let a : ℝ := v3ACut n (critP A n)
  have he : -(a - s) ^ 2 / 2 * (1 / H + 1 / s) =
      v3CutExponent A n + (-2 * H - 1 / 2) := by
    change 0 < H at hH
    change 0 < s at hs
    change _ = 1 / 2 - 2 * (a - s - 2 * H) - (a - s - 2 * H) ^ 2 / (2 * H) -
      (2 * H + (a - s - 2 * H)) ^ 2 / (2 * s) + _
    field_simp
    ring
  change (n / (s * Real.sqrt (2 * Real.pi * H)) *
    Real.exp (-(a - s) ^ 2 / 2 * (1 / H + 1 / s))) /
    (n / ((2 * H * v3L n) * Real.sqrt (2 * Real.pi * H)) *
      Real.exp (-2 * H - 1 / 2)) = Real.exp _ / (s / (2 * H * v3L n))
  rw [he, Real.exp_add]
  change 0 < H at hH
  change 0 < s at hs
  field_simp

theorem v3_crit_shift_bounds (A : ℝ) :
    ∀ᶠ n in atTop, -10 ≤ v3CutShift A n ∧ v3CutShift A n ≤ 4 := by
  filter_upwards [v3ACut_bounds (v3_crit_regime A),
    (v3_crit_H_ratio A).eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n ha hh
  change 2 * v3H (critP A n) / v3L n < 2 at hh
  unfold v3CutShift
  change -10 ≤ (v3ACut n (critP A n) : ℝ) - v3S0 n (critP A n) - 2 * v3H (critP A n) ∧ _
  have heq : critH A n = v3H (critP A n) := rfl
  rw [heq]
  constructor <;> linarith only [ha.2.2.1, ha.2.2.2.1, hh]

/-- The factor from the integer cutoff is bounded along the full sequence.
Its convergence to one requires more control on the displacement. -/
theorem v3_crit_comparison (A : ℝ) :
    ∀ᶠ n in atTop,
      let p := critP A n
      let T := v3TProxy n p (v3ACut n p)
      0 < v3Mu n p (v3ACut n p) ∧ 0 < T ∧ 0 < critTProxy A n ∧
      T / critTProxy A n ≤ 2 * Real.exp 21 ∧
      0 < critD A n ∧ 1 / 2 ≤ v3D n p / critD A n := by
  have hr := v3_crit_regime A
  obtain ⟨_, hH, _, hs, hd, _⟩ := v3Regime_basic_asymp hr
  filter_upwards [v3L_top.eventually_gt_atTop 1, hH.eventually_gt_atTop 0, hr.2.1,
    eventually_ge_atTop 2, v3ACut_bounds hr, v3_crit_shift_bounds A,
    hs.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hd.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with n hl hh hp hn ha hδ hs' hd'
  have hl0 : 0 < v3L n := by linarith
  have hn0 : 0 < (n : ℝ) := by positivity
  have hs0 := (v3S0_spec hn ((one_div_pos.mpr hl0).trans_le hp.1)
    (hp.2.trans_lt (by norm_num))).1
  change 0 < critH A n at hh
  have hT : 0 < v3TProxy n (critP A n) (v3ACut n (critP A n)) := by
    have hh' : 0 < v3H (critP A n) := hh
    unfold v3TProxy
    positivity
  have hTc : 0 < critTProxy A n := by
    unfold critTProxy
    unfold v3L at hl0
    positivity
  have hD : 0 < critD A n := by
    unfold critD
    unfold v3L at hl0
    positivity
  refine ⟨(one_div_pos.mpr (Real.log_pos hl)).trans_le ha.1, hT, hTc, ?_, hD, le_of_lt hd'⟩
  rw [v3_cut_ratio hn0 hl0 hh hs0]
  have hex : v3CutExponent A n ≤ 21 := by
    unfold v3CutExponent
    dsimp only
    linarith only [hδ.1, show 0 ≤ (v3CutShift A n) ^ 2 / (2 * critH A n) by positivity,
      show 0 ≤ (2 * critH A n + v3CutShift A n) ^ 2 / (2 * v3S0 n (critP A n)) by positivity]
  change 1 / 2 < v3S0 n (critP A n) / (2 * critH A n * v3L n) at hs'
  exact (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hex) (by norm_num : (0 : ℝ) < 1 / 2)
    hs'.le).trans (by linarith)

theorem v3_crit_width_upper (A : ℝ) :
    ∀ᶠ n in atTop, 0 ≤ v3Sigma n (critP A n) ∧
      v3Sigma n (critP A n) ≤ 2 * Real.sqrt (2 * Real.exp 21) * critSigma A n rhoStar := by
  filter_upwards [v3_crit_comparison A] with n h
  obtain ⟨hm, ht, htc, hb, hdc, hdb⟩ := h
  have hd := (le_div_iff₀ hdc).mp hdb
  have hd0 : 0 < v3D n (critP A n) := lt_of_lt_of_le (by positivity) hd
  have hr : 0 < v3RhoProxy n (critP A n) := div_pos ht hm
  have hw : 0 ≤ critWidthFactor (v3RhoProxy n (critP A n)) :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
  rw [v3_sigma_factor hm ht]
  refine ⟨mul_nonneg (by positivity) hw, ?_⟩
  have hs := Real.sqrt_le_sqrt ((div_le_iff₀ htc).mp hb)
  rw [Real.sqrt_mul (by positivity)] at hs
  unfold critSigma
  rw [← mul_assoc, show 2 * Real.sqrt (2 * Real.exp 21) *
      (Real.sqrt (critTProxy A n) / critD A n) =
      Real.sqrt (2 * Real.exp 21) * Real.sqrt (critTProxy A n) / (1 / 2 * critD A n) by ring]
  exact mul_le_mul (div_le_div₀ (by positivity) hs (by positivity) hd)
    (critWidthFactor_le_rhoStar hr) hw (by positivity)

/-- The full-sequence, subcritical width limit, with no phase hypothesis. -/
theorem v3_crit_width_below {A : ℝ} (hA : A < 17) :
    Tendsto (fun n => v3Sigma n (critP A n)) atTop (𝓝 0) := by
  have hu := (critWindow_cutoff_17_trichotomy.1 A hA).1.const_mul (2 * Real.sqrt (2 * Real.exp 21))
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    ((v3_crit_width_upper A).mono fun _ h => h.1) ((v3_crit_width_upper A).mono fun _ h => h.2)

theorem v3_crit_s_ratio (A : ℝ) :
    Tendsto (fun n => v3S0 n (critP A n) / v3L n ^ 2) atTop (𝓝 1) := by
  have h := (v3Regime_basic_asymp (v3_crit_regime A)).2.2.2.1.mul (v3_crit_H_ratio A)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [v3L_top.eventually_gt_atTop 0,
    (v3Regime_basic_asymp (v3_crit_regime A)).2.1.eventually_gt_atTop 0] with n hL hH
  change _ / (2 * v3H (critP A n) * v3L n) * (2 * v3H (critP A n) / v3L n) = _
  field_simp

theorem v3_crit_T_ratio {A : ℝ} {l : Filter ℕ} (hl : l ≤ atTop)
    (hδ : Tendsto (v3CutShift A) l (𝓝 0)) :
    Tendsto (fun n => v3TProxy n (critP A n) (v3ACut n (critP A n)) / critTProxy A n)
      l (𝓝 1) := by
  obtain ⟨_, hh, _, hs, _, _⟩ := v3Regime_basic_asymp (v3_crit_regime A)
  have hH : Tendsto (fun n => 2 * critH A n) l atTop :=
    (hh.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).mono_left hl
  have he : Tendsto (v3CutExponent A) l (𝓝 0) := by
    have hu := ((v3_crit_H_ratio A).mono_left hl).add (hδ.div_atTop (v3L_top.mono_left hl))
    have hv := (hu.pow 2).div (((v3_crit_s_ratio A).mono_left hl).const_mul 2) (by norm_num)
    have ht := (((hδ.const_mul 2).const_sub (1 / 2 : ℝ)).sub ((hδ.pow 2).div_atTop hH)).sub hv
    norm_num at ht
    refine ht.congr' ?_
    filter_upwards [(v3L_top.mono_left hl).eventually_gt_atTop 0] with n hL
    unfold v3CutExponent
    dsimp only
    rw [← add_div, div_pow]
    by_cases hz : v3S0 n (critP A n) = 0
    · simp [hz]
    field_simp
  have he' := he.rexp.div (hs.mono_left hl) one_ne_zero
  rw [Real.exp_zero, div_one] at he'
  refine he'.congr' ?_
  filter_upwards [((v3_crit_regime A).2.1.filter_mono hl),
    (v3L_top.mono_left hl).eventually_gt_atTop 0, (eventually_ge_atTop 2).filter_mono hl,
    (hh.mono_left hl).eventually_gt_atTop 0] with n hp hL hn hH'
  exact (v3_cut_ratio (by positivity) hL hH'
    (v3S0_spec hn ((one_div_pos.mpr hL).trans_le hp.1) (hp.2.trans_lt (by norm_num))).1).symm

/-- Scale comparison on a subsequence with a positive finite limiting ratio. -/
theorem v3_crit_sigma_ratio {A ρ : ℝ} {l : Filter ℕ} (hl : l ≤ atTop)
    (hδ : Tendsto (v3CutShift A) l (𝓝 0)) (hρ : 0 < ρ)
    (hr : Tendsto (fun n => v3RhoProxy n (critP A n)) l (𝓝 ρ)) :
    Tendsto (fun n => v3Sigma n (critP A n) / critSigma A n ρ) l (𝓝 1) := by
  have hφ : 0 < critWidthFactor ρ :=
    div_pos (Real.log_pos (by linarith)) (Real.sqrt_pos.mpr hρ)
  have hφ' : Tendsto (fun n => critWidthFactor (v3RhoProxy n (critP A n))) l
      (𝓝 (critWidthFactor ρ)) :=
    ((hr.const_add 1).log (by positivity)).div hr.sqrt (Real.sqrt_pos.mpr hρ).ne'
  have hd := (v3Regime_basic_asymp (v3_crit_regime A)).2.2.2.2.1.mono_left hl
  have h := ((v3_crit_T_ratio hl hδ).sqrt.div hd one_ne_zero).mul (hφ'.div_const (critWidthFactor ρ))
  rw [Real.sqrt_one, div_one, div_self hφ.ne', one_mul] at h
  refine h.congr' ?_
  filter_upwards [(v3_crit_comparison A).filter_mono hl] with n hc
  obtain ⟨hm, ht, htc, _, hdc, hb⟩ := hc
  have hd' := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hb)
  have hd0 : 0 < v3D n (critP A n) := by simpa using (lt_div_iff₀ hdc).mp hd'
  simp only [Pi.div_apply]
  rw [v3_sigma_factor hm ht, Real.sqrt_div ht.le]
  unfold critSigma
  change _ / (v3D n (critP A n) / critD A n) * _ = _
  have ht0 := Real.sqrt_pos.mpr htc
  field_simp

private theorem v3_crit_shift_over_L (A : ℝ) :
    Tendsto (fun n => v3CutShift A n / v3L n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n => -10 / v3L n) atTop (𝓝 (0 : ℝ)) from tendsto_const_nhds.div_atTop v3L_top)
    (show Tendsto (fun n => 4 / v3L n) atTop (𝓝 (0 : ℝ)) from tendsto_const_nhds.div_atTop v3L_top) ?_ ?_
  · filter_upwards [v3_crit_shift_bounds A, v3L_top.eventually_ge_atTop 0] with n h hn
    exact div_le_div_of_nonneg_right h.1 hn
  · filter_upwards [v3_crit_shift_bounds A, v3L_top.eventually_ge_atTop 0] with n h hn
    exact div_le_div_of_nonneg_right h.2 hn

private theorem v3_crit_gap (A : ℝ) :
    Tendsto (fun n => ((v3ACut n (critP A n) : ℝ) - v3S0 n (critP A n)) / v3L n)
      atTop (𝓝 1) := by
  have h := (v3_crit_shift_over_L A).add (v3_crit_H_ratio A)
  rw [zero_add] at h
  exact h.congr fun n => by unfold v3CutShift; rw [← add_div, sub_add_cancel]

theorem v3_crit_a_ratio (A : ℝ) :
    Tendsto (fun n => (v3ACut n (critP A n) : ℝ) / v3L n ^ 2) atTop (𝓝 1) := by
  have h := ((v3_crit_gap A).div_atTop v3L_top).add (v3_crit_s_ratio A)
  rw [zero_add] at h
  exact h.congr fun n => by rw [div_div, ← sq, ← add_div, sub_add_cancel]

private theorem v3_log_scale {f : ℕ → ℝ} {b : ℝ} (hb : 0 < b) (d : ℕ)
    (h : Tendsto (fun n => f n / v3L n ^ d) atTop (𝓝 b)) :
    Tendsto (fun n => Real.log (f n) / v3L n) atTop (𝓝 0) := by
  have hh := ((h.log hb.ne').div_atTop v3L_top).add (v3LL_small.const_mul (d : ℝ))
  rw [mul_zero, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [v3L_top.eventually_gt_atTop 0, h.eventually (Ioi_mem_nhds hb)] with n hl hn
  have hne : f n ≠ 0 := by
    intro hz
    change 0 < f n / v3L n ^ d at hn
    simp [hz] at hn
  rw [Real.log_div hne (by positivity), Real.log_pow]
  ring

theorem v3_crit_logT (A : ℝ) :
    Tendsto (fun n => Real.log (v3TProxy n (critP A n) (v3ACut n (critP A n))) / v3L n)
      atTop (𝓝 0) := by
  have hH := v3_crit_H_ratio A
  have hs := v3_crit_s_ratio A
  have hδ := v3_crit_gap A
  have hh : Tendsto (fun n => 2 * Real.pi * critH A n / v3L n ^ 1) atTop (𝓝 Real.pi) := by
    have hh := hH.const_mul Real.pi
    rw [mul_one] at hh
    exact hh.congr fun n => by ring
  have h := (((v3_log_scale one_pos 2 hs).add ((v3_log_scale Real.pi_pos 1 hh).div_const 2)).const_sub 1).sub
    (((hδ.pow 2).div hH one_ne_zero).add ((((hδ.pow 2).div hs one_ne_zero).div_const 2).div_atTop v3L_top))
  norm_num at h
  refine h.congr' ?_
  filter_upwards [(v3_crit_regime A).2.1, (v3Regime_basic_asymp (v3_crit_regime A)).2.1.eventually_gt_atTop 0,
    eventually_ge_atTop 2, v3L_top.eventually_gt_atTop 0] with n hp hh' hn hl
  have hs0 := (v3S0_spec hn ((one_div_pos.mpr hl).trans_le hp.1) (hp.2.trans_lt (by norm_num))).1
  rw [show critH A n = v3H (critP A n) by rfl, v3TProxy]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul hs0.ne' (by positivity), Real.log_sqrt (by positivity), Real.log_exp]
  change _ = (v3L n - _ + _) / v3L n
  field_simp
  ring

private theorem v3_crit_log_gap (A : ℝ) :
    Tendsto (fun n => 2 * critH A n *
      Real.log ((v3ACut n (critP A n) : ℝ) / v3S0 n (critP A n))) atTop (𝓝 1) := by
  have hg := (v3_crit_H_ratio A).mul (v3_crit_gap A)
  have hlo := hg.div (v3_crit_a_ratio A) one_ne_zero
  have hhi := hg.div (v3_crit_s_ratio A) one_ne_zero
  norm_num at hlo hhi
  have hev : ∀ᶠ n in atTop, 0 < critH A n ∧ 0 < (v3ACut n (critP A n) : ℝ) ∧
      0 < v3S0 n (critP A n) ∧ 0 < v3L n := by
    filter_upwards [(v3Regime_basic_asymp (v3_crit_regime A)).2.1.eventually_gt_atTop 0,
      (v3_crit_a_ratio A).eventually (Ioi_mem_nhds zero_lt_one),
      (v3_crit_s_ratio A).eventually (Ioi_mem_nhds zero_lt_one), v3L_top.eventually_gt_atTop 0]
      with n hh ha hs hl
    rw [lt_div_iff₀ (by positivity), zero_mul] at ha hs
    exact ⟨hh, ha, hs, hl⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with n ⟨hh, ha, hs, hl⟩
    have h := Real.log_le_sub_one_of_pos (div_pos hs ha)
    rw [← inv_div, Real.log_inv] at h
    simp only [Pi.div_apply]
    apply le_trans _ (mul_le_mul_of_nonneg_left (neg_le.mp h) (by positivity : 0 ≤ 2 * critH A n))
    field_simp
    exact le_of_eq (by ring)
  · filter_upwards [hev] with n ⟨hh, ha, hs, hl⟩
    have h := Real.log_le_sub_one_of_pos (div_pos ha hs)
    simp only [Pi.div_apply]
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * critH A n)) _
    field_simp
    exact le_of_eq (by ring)

private theorem v3_crit_mu_error (A : ℝ) :
    let a := fun n => v3ACut n (critP A n)
    Tendsto (fun n => (Real.log (v3Mu n (critP A n) (a n)) -
      (a n : ℝ) * (Real.log (n / (a n : ℝ)) + 1 - v3q (critP A n) * ((a n : ℝ) - 1) / 2))
      / v3L n) atTop (𝓝 0) := by
  intro a
  have ha : Tendsto (fun n => (a n : ℝ) / v3L n ^ 2) atTop (𝓝 1) := v3_crit_a_ratio A
  have hlog := (v3_log_scale (by positivity : 0 < 2 * Real.pi) 2
    (f := fun n => 2 * Real.pi * a n) (by
      simpa only [mul_one, ← mul_div_assoc] using ha.const_mul (2 * Real.pi))).div_const 2
  rw [zero_div] at hlog
  have h4 : Tendsto (fun n : ℕ => (v3L n) ^ 4 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [v3L] using tendsto_log_pow_div_rpow_zero 4 (by norm_num : (0 : ℝ) < 1)
  have hsq : Tendsto (fun n => (a n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h := (ha.pow 2).mul h4
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [v3L_top.eventually_gt_atTop 0, eventually_ge_atTop 2] with n hl hn
    field_simp

  have htop : Tendsto (fun n => (a n : ℝ)) atTop atTop := by
    have h := ha.pos_mul_atTop zero_lt_one ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp v3L_top)
    refine h.congr' ?_
    filter_upwards [v3L_top.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have hb := (hsq.add (show Tendsto (fun n => 1 / (a n : ℝ)) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop htop)).div_atTop v3L_top
  have hlo := hb.neg.sub hlog
  have hhi := hb.sub hlog
  simp only [neg_zero, sub_zero] at hlo hhi
  have he : ∀ᶠ n in atTop, 0 < v3L n ∧
      |Real.log (v3Mu n (critP A n) (a n)) -
        ((a n : ℝ) * (Real.log (n / (a n : ℝ)) + 1 - v3q (critP A n) * ((a n : ℝ) - 1) / 2)
        - Real.log (2 * Real.pi * a n) / 2)| ≤ (a n : ℝ)^2 / n + 1 / a n := by
    filter_upwards [htop.eventually_ge_atTop 2, v3L_top.eventually_gt_atTop 0, eventually_ge_atTop 1,
      hsq.eventually (Iio_mem_nhds zero_lt_one), (v3_crit_regime A).2.1] with n ha2 hl hn hq hp
    have h2 : 2 * a n ≤ n := by
      change (a n : ℝ)^2 / n < 1 at hq
      rw [div_lt_one (by positivity)] at hq
      exact_mod_cast (show (2 : ℝ) * a n ≤ n by nlinarith)
    exact ⟨hl, log_v3Mu_bounds (by exact_mod_cast (show (1 : ℝ) ≤ a n by linarith)) h2
      ((one_div_pos.mpr hl).trans_le hp.1) (hp.2.trans_lt (by norm_num))⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [he] with n h <;> have hl := h.1 <;>
    have he' := abs_le.mp h.2 <;>
    rw [div_right_comm (Real.log _) _ (2 : ℝ)] <;>
    simp only [← neg_div, ← sub_div, div_le_div_iff_of_pos_right hl] <;> linarith only [he'.1, he'.2]

theorem v3_crit_shift_of_log_supply {A : ℝ} {l : Filter ℕ} (hl : l ≤ atTop)
    (hm : Tendsto (fun n => Real.log (v3Mu n (critP A n) (v3ACut n (critP A n))) / v3L n)
      l (𝓝 0)) : Tendsto (v3CutShift A) l (𝓝 0) := by
  have hmain := hm.sub ((v3_crit_mu_error A).mono_left hl)
  have ha := (v3_crit_H_ratio A).div (v3_crit_a_ratio A) one_ne_zero
  have ht := ((v3_crit_log_gap A).mono_left hl).const_sub 1
  have h := ht.sub (hmain.mul (ha.mono_left hl))
  simp only [sub_self, div_one, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [(v3_crit_regime A).2.1.filter_mono hl, (v3L_top.mono_left hl).eventually_gt_atTop 0,
    (eventually_ge_atTop 2).filter_mono hl,
    ((v3_crit_a_ratio A).mono_left hl).eventually (Ioi_mem_nhds zero_lt_one)] with n hp hl' hn ha'
  rw [lt_div_iff₀ (by positivity), zero_mul] at ha'
  have hn' : 0 < (n : ℝ) := by positivity
  have hsp := v3S0_spec hn ((one_div_pos.mpr hl').trans_le hp.1) (hp.2.trans_lt (by norm_num))
  have hs := hsp.1
  have hq := v3q_pos ((one_div_pos.mpr hl').trans_le hp.1) (hp.2.trans_lt (by norm_num))
  have hid := hsp.2.2
  rw [Real.log_div hn'.ne' hs.ne', v3H] at hid
  simp only [Pi.div_apply, v3CutShift, show critH A n = 1 / v3q (critP A n) by rfl,
    Real.log_div ha'.ne' hs.ne', Real.log_div hn'.ne' ha'.ne']
  field_simp
  field_simp at hid
  linear_combination (v3ACut n (critP A n) : ℝ) * hid

/-- A bounded positive limiting demand ratio forces the cutoff onto the
continuous saddle. This removes the displacement hypothesis in the width limit. -/
theorem v3_crit_shift_of_rho {A ρ : ℝ} {l : Filter ℕ} (hl : l ≤ atTop)
    (hρ : 0 < ρ) (hr : Tendsto (fun n => v3RhoProxy n (critP A n)) l (𝓝 ρ)) :
    Tendsto (v3CutShift A) l (𝓝 0) := by
  have hm : Tendsto (fun n => Real.log (v3Mu n (critP A n) (v3ACut n (critP A n))) / v3L n)
      l (𝓝 0) := by
    have h := ((v3_crit_logT A).mono_left hl).sub ((hr.log hρ.ne').div_atTop (v3L_top.mono_left hl))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [(v3_crit_comparison A).filter_mono hl] with n hc
    rw [v3RhoProxy, Real.log_div hc.2.1.ne' hc.1.ne', ← sub_div, sub_sub_cancel]
  exact v3_crit_shift_of_log_supply hl hm

/-- Exact scaled limit of the true chromatic width on any positive phase. -/
theorem v3_crit_scaled_limit {A ρ : ℝ} {l : Filter ℕ} (hl : l ≤ atTop)
    (hρ : 0 < ρ) (hr : Tendsto (fun n => v3RhoProxy n (critP A n)) l (𝓝 ρ)) :
    Tendsto (fun n => v3Sigma n (critP A n) / v3L n ^ ((A - 17) / 4 : ℝ)) l
      (𝓝 (Real.exp (1 / 4 : ℝ) * critWidthFactor ρ / Real.pi ^ (1 / 4 : ℝ))) := by
  have h := (v3_crit_sigma_ratio hl (v3_crit_shift_of_rho hl hρ hr) hρ hr).mul
    ((critWindow_sigma_scaled_limit A hρ).mono_left hl)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [(v3_crit_comparison A).filter_mono hl] with n hc
  have hp : 0 < critSigma A n ρ := mul_pos
    (div_pos (Real.sqrt_pos.mpr hc.2.2.1) hc.2.2.2.2.1)
    (div_pos (Real.log_pos (by linarith)) (Real.sqrt_pos.mpr hρ))
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']
  rfl

theorem v3_crit_at_max {l : Filter ℕ} (hl : l ≤ atTop)
    (hr : Tendsto (fun n => v3RhoProxy n (critP 17 n)) l (𝓝 rhoStar)) :
    Tendsto (fun n => v3Sigma n (critP 17 n)) l (𝓝 critWindowSigmaMax) := by
  have h := (v3_crit_sigma_ratio hl (v3_crit_shift_of_rho hl rhoStar_pos hr) rhoStar_pos hr).mul
    (critWindow_cutoff_17_trichotomy.2.1.2.mono_left hl)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [(critWindow_cutoff_17_trichotomy.2.1.2.mono_left hl).eventually
    (Ioi_mem_nhds (show 0 < critWindowSigmaMax by linarith [critWindowSigmaMax_gt]))] with n hpos
  exact div_mul_cancel₀ _ (ne_of_gt hpos)

theorem v3_crit_above {A : ℝ} (hA : 17 < A) {l : Filter ℕ} (hl : l ≤ atTop)
    (hr : Tendsto (fun n => v3RhoProxy n (critP A n)) l (𝓝 1)) :
    Tendsto (fun n => v3Sigma n (critP A n)) l atTop := by
  have hc := (critWindow_cutoff_17_trichotomy.2.2 A hA).1.mono_left hl
  have h := (v3_crit_sigma_ratio hl (v3_crit_shift_of_rho hl one_pos hr) one_pos hr).pos_mul_atTop
    one_pos hc
  refine h.congr' ?_
  filter_upwards [hc.eventually_gt_atTop 0] with n hpos
  exact div_mul_cancel₀ _ hpos.ne'

/-! ### Attainment of positive phases

At a strict increase of the cutoff the new top supply is small, while
the preceding layer has large supply. Between jumps a fixed layer cannot
increase its log supply by more than a vanishing amount in a single step.
-/

private theorem v3_crit_p_step {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ n in atTop, critP A n - critP A (n+1) ≤ (2 + 2*A) / (n+1 : ℕ) := by
  filter_upwards [v3L_top.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hl hn
  let x := v3L n
  let y := v3L (n+1)
  have hx : 2 ≤ x := hl
  have hn0 : 0 < (n : ℝ) := by positivity
  have hxy : x ≤ y := Real.log_le_log hn0 (by exact_mod_cast Nat.le_succ _)
  have hx0 : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hdiff : y - x ≤ 2 / ((n + 1 : ℕ) : ℝ) := by
    unfold x y v3L
    rw [← Real.log_div (by positivity) hn0.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    push_cast
    field_simp
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have h1 : 2 / x - 2 / y ≤ 2 / ((n + 1 : ℕ) : ℝ) := by
    refine le_trans ?_ hdiff
    field_simp
    have h2 : 2 ≤ x * y := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hxy)]
  have h2 : Real.log x / x ^ 2 - Real.log y / y ^ 2 ≤ 2 / ((n + 1 : ℕ) : ℝ) := by
    have hg := div_le_div_of_nonneg_right (Real.log_le_log hx0 hxy) (sq_nonneg y)
    refine (sub_le_sub_left hg _).trans (le_trans ?_ hdiff)
    rw [show Real.log x / x ^ 2 - Real.log x / y ^ 2 =
      (y - x) * (Real.log x * (y + x)) / (x ^ 2 * y ^ 2) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hxy)
    calc
      _ ≤ x * (2*y) := mul_le_mul ((Real.log_le_sub_one_of_pos hx0).trans (by linarith))
        (by linarith) (by positivity) hx0.le
      _ ≤ _ := by nlinarith [show 2 ≤ x*y by nlinarith, sq_nonneg (x*y-2)]
  change (2 + A * Real.log x / x) / x - (2 + A * Real.log y / y) / y ≤ _
  linarith only [h1, mul_le_mul_of_nonneg_left h2 hA,
    show (2 + A * Real.log x / x) / x = 2/x + A * (Real.log x / x^2) by ring,
    show (2 + A * Real.log y / y) / y = 2/y + A * (Real.log y / y^2) by ring,
    show (2 + 2*A) / ((n+1 : ℕ) : ℝ) = 2 / ((n+1 : ℕ) : ℝ) + A * (2 / ((n+1 : ℕ) : ℝ)) by ring]

private theorem v3_log_mu_succ {n j : ℕ} {p p' C : ℝ}
    (hp : p ≤ 1/2) (hp' : p' ≤ 1/2) (hC : 0 ≤ C)
    (hstep : p - p' ≤ C / ((n+1 : ℕ) : ℝ)) (hj : 2*j ≤ n+1) :
    Real.log (v3Mu (n+1) p' j) - Real.log (v3Mu n p j) ≤
      (2 * (j : ℝ) + 2 * C * j ^ 2) / ((n+1 : ℕ) : ℝ) := by
  let N : ℝ := (n+1 : ℕ)
  have hn : 0 < N := by unfold N; positivity
  have hj' : 2 * (j : ℝ) ≤ N := by unfold N; exact_mod_cast hj
  have hx : 0 < N - j := by linarith
  have hp0 : 0 < 1-p := by linarith
  have hp1 : 0 < 1-p' := by linarith
  have h₁ : Real.log ((n+1).choose j : ℝ) - Real.log (n.choose j : ℝ) ≤ 2*j/N := by
    have hch : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hch' : (0 : ℝ) < ((n+1).choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hid : ((n+1).choose j : ℝ) / (n.choose j : ℝ) = N / (N - j) := by
      rw [div_eq_div_iff hch.ne' hx.ne', mul_comm N]
      unfold N
      rw [← Nat.cast_sub (show j ≤ n+1 by omega)]
      exact_mod_cast (Nat.choose_mul_succ_eq n j).symm
    rw [← Real.log_div hch'.ne' hch.ne', hid]
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h₂ : Real.log (1-p') - Real.log (1-p) ≤ 2*C/N := by
    rw [← Real.log_div hp1.ne' hp0.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
    change p - p' ≤ C / N at hstep
    linarith only [hstep, mul_le_mul_of_nonneg_left hp (show 0 ≤ C / N by positivity),
      show 2*C/N*(1-p) = 2*(C/N)-2*(C/N)*p by ring]
  have h₃ : (j.choose 2 : ℝ) ≤ (j : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow j 2
  unfold v3Mu
  rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne' (by positivity),
    Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne' (by positivity),
    Real.log_pow, Real.log_pow]
  have h := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (j.choose 2))
  change _ ≤ (2 * (j : ℝ) + 2*C*j^2) / N
  linarith only [h₁, h, mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 2*C/N by positivity),
    show (2*(j : ℝ) + 2*C*j^2)/N = 2*j/N + (j : ℝ)^2 * (2*C/N) by ring]

private theorem v3_mu_uniform_step {A ε : ℝ} (hA : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j ≤ v3ACut (n+1) (critP A (n+1)), j ≤ n ∧
      Real.log (v3Mu (n+1) (critP A (n+1)) j) - Real.log (v3Mu n (critP A n) j) ≤ ε := by
  let C := 2 + 2*A
  let a := fun n => v3ACut n (critP A n)
  have h4 : Tendsto (fun n : ℕ => (v3L n) ^ 4 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [v3L] using tendsto_log_pow_div_rpow_zero 4 (by norm_num : (0 : ℝ) < 1)
  have hsq : Tendsto (fun n => (a n : ℝ) ^ 2 / n) atTop (𝓝 0) := by
    have h := ((v3_crit_a_ratio A).pow 2).mul h4
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [v3L_top.eventually_gt_atTop 0, eventually_ge_atTop 2] with n hl hn
    unfold a
    field_simp
  have hsn := hsq.comp (tendsto_add_atTop_nat 1)
  have hp := (v3_crit_regime A).2.1
  have hc : 0 < 2 + 2*C := by unfold C; positivity
  filter_upwards [hsn.eventually (Iio_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1/2)
      (div_pos he hc))), (v3_crit_p_step hA), hp, (tendsto_add_atTop_nat 1).eventually hp,
      ((v3_cut_top (v3_crit_regime A)).comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop 1]
    with n hs hstep hp0 hp1 ha
  intro j hj
  change 1 ≤ (a (n+1) : ℝ) at ha
  change (a (n+1) : ℝ)^2 / ((n+1 : ℕ) : ℝ) < min (1/2) (ε / (2 + 2*C)) at hs
  have hN : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have h₂ := (div_lt_iff₀ hN).mp (hs.trans_le (min_le_left _ _))
  have hj' : (j : ℝ) ≤ a (n+1) := by exact_mod_cast hj
  have hja : 2*j ≤ n+1 := by
    exact_mod_cast (show 2*(j : ℝ) ≤ ((n+1 : ℕ) : ℝ) by nlinarith only [hj', h₂, ha])
  refine ⟨by omega, (v3_log_mu_succ hp0.2 hp1.2 (by unfold C; positivity : 0 ≤ C) hstep hja).trans ?_⟩
  rw [div_le_iff₀ hN]
  have hu := (lt_div_iff₀ hc).mp (hs.trans_le (min_le_right _ _))
  rw [div_mul_eq_mul_div, div_lt_iff₀ hN] at hu
  have hca : 0 ≤ C := by unfold C; positivity
  linarith only [hu, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hj' 2) hca,
    show (j : ℝ) ≤ (a (n+1) : ℝ)^2 by nlinarith only [hj', ha]]

private theorem v3_crit_cut_mono {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ n in atTop, v3ACut n (critP A n) ≤ v3ACut (n+1) (critP A (n+1)) := by
  have hp := (v3_crit_regime A).2.1
  filter_upwards [(Real.tendsto_log_atTop.comp v3L_top).eventually_ge_atTop 1,
    v3L_top.eventually_gt_atTop 1, eventually_ge_atTop 1, hp, v3ACut_bounds (v3_crit_regime A)]
    with n hlog hl hn hpn hcut
  let x := v3L n
  let y := v3L (n+1)
  have hx : 0 < x := zero_lt_one.trans hl
  have hxy : x ≤ y := Real.log_le_log (by positivity : 0 < (n : ℝ)) (by exact_mod_cast Nat.le_succ _)
  have hy := hx.trans_le hxy
  change 1 ≤ Real.log x at hlog
  have h1 : Real.log y / y ≤ Real.log x / x := by
    have hb := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at hb
    have hmul := (le_div_iff₀ hx).mp (show Real.log y - Real.log x + 1 ≤ y / x by linarith)
    rw [div_le_div_iff₀ hy hx]
    nlinarith only [hmul, mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hxy)]
  have hp' : critP A (n+1) ≤ critP A n := by
    change (2 + A * Real.log y / y) / y ≤ (2 + A * Real.log x / x) / x
    rw [mul_div_assoc, mul_div_assoc]
    have hx' : 0 ≤ Real.log x := by linarith
    exact div_le_div₀ (by positivity) (by gcongr) hx hxy
  let a := v3ACut n (critP A n)
  have han : a ≤ n := by
    unfold a v3ACut
    exact Finset.sup_le fun i hi => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
  refine Finset.le_sup (f := id) (b := a) (s := (range (n+1+1)).filter
    (fun j => 1 / Real.log (v3L (n+1)) ≤ v3Mu (n+1) (critP A (n+1)) j)) ?_
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
  refine le_trans (div_le_div_of_nonneg_left zero_le_one (by linarith : 0 < Real.log x)
    (Real.log_le_log hx hxy)) (hcut.1.trans ?_)
  have hq : 0 ≤ 1 - critP A n := by linarith [hpn.2]
  unfold v3Mu
  exact mul_le_mul (Nat.cast_le.mpr (Nat.choose_le_succ _ _))
    (pow_le_pow_left₀ hq (by linarith) _) (by positivity) (by positivity)

noncomputable def v3LogSupply (A : ℝ) (n : ℕ) : ℝ :=
  Real.log (v3Mu n (critP A n) (v3ACut n (critP A n)))

private theorem v3_prev_layer_large (A b d : ℝ) :
    ∀ᶠ n in atTop, b + d * Real.log (v3L n) + 2 <
      Real.log (v3Mu n (critP A n) (v3ACut n (critP A n) - 1)) := by
  have ht := ((v3_log_scale one_pos 2 (v3_crit_s_ratio A)).add
    (v3LL_small.const_mul (d+1))).add
    (show Tendsto (fun n => (b+2) / v3L n) atTop (𝓝 0) from tendsto_const_nhds.div_atTop v3L_top)
  simp only [mul_zero, add_zero] at ht
  filter_upwards [ht.eventually (Iio_mem_nhds zero_lt_one), v3ACut_bounds (v3_crit_regime A),
    (v3_crit_regime A).2.1, v3L_top.eventually_gt_atTop 1, eventually_ge_atTop 2] with n h hc hp hl hn
  have hl0 := zero_lt_one.trans hl
  have hlog := Real.log_pos hl
  have hs := (v3S0_spec hn ((one_div_pos.mpr hl0).trans_le hp.1) (hp.2.trans_lt (by norm_num))).1
  have hlow := (mul_le_mul_of_nonneg_left hc.1
    (show (0 : ℝ) ≤ n / v3S0 n (critP A n) by positivity)).trans hc.2.2.2.2.1
  apply lt_of_lt_of_le _ (Real.log_le_log (by positivity) hlow)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) hs.ne',
    Real.log_div one_ne_zero hlog.ne', Real.log_one]
  rw [← mul_div_assoc, ← add_div, ← add_div, div_lt_one hl0] at h
  have h' : Real.log (Real.log (v3L n)) ≤ Real.log (v3L n) := by
    linarith [Real.log_le_sub_one_of_pos hlog]
  change _ < v3L n - _ + _
  linarith only [h, h']

private theorem v3_log_supply_cross {A : ℝ} (hA : 0 ≤ A) (b d : ℝ) (hd : 0 < d)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, let r := fun k => b + d * Real.log (v3L k)
      ; (v3ACut n (critP A n) < v3ACut (n+1) (critP A (n+1)) →
          r n < v3LogSupply A n ∧ v3LogSupply A (n+1) < r (n+1)) ∧
        (v3LogSupply A n < r n → v3LogSupply A (n+1) ≤ r (n+1) + ε) := by
  let r := fun k => b + d * Real.log (v3L k)
  have hr : Tendsto r atTop atTop :=
    tendsto_const_nhds.add_atTop ((Real.tendsto_log_atTop.comp v3L_top).const_mul_atTop hd)
  filter_upwards [v3_mu_uniform_step hA (lt_min he zero_lt_one),
    (tendsto_add_atTop_nat 1).eventually (v3_prev_layer_large A b d),
    v3_crit_cut_mono hA, (Real.tendsto_log_atTop.comp v3L_top).eventually_ge_atTop 1,
    v3L_top.eventually_gt_atTop 1, eventually_ge_atTop 1,
    hr.eventually_gt_atTop 2, (v3_crit_regime A).2.1] with n hstep hprev hmono hll hl hn hrn hp
  let a := v3ACut n (critP A n)
  let j := v3ACut (n+1) (critP A (n+1))
  have hrle : r n ≤ r (n+1) := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans hl)
      (Real.log_le_log (by positivity : 0 < (n : ℝ)) (by exact_mod_cast Nat.le_succ _))) hd.le)
  have hcut : ∀ i ≤ j, a < i → Real.log (v3Mu n (critP A n) i) ≤ 0 := by
    intro i hij hai
    have hin := (hstep i hij).1
    have hlt : v3Mu n (critP A n) i < 1 / Real.log (v3L n) := by
      by_contra! h
      exact hai.not_ge (Finset.le_sup (f := id)
        (s := (range (n+1)).filter (fun u => 1 / Real.log (v3L n) ≤ v3Mu n (critP A n) u))
        (b := i) (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩))
    exact Real.log_nonpos (v3Mu_nonneg _ _ (hp.2.trans (by norm_num)))
      (hlt.le.trans (one_div_le_one_div_of_le zero_lt_one hll |>.trans (by norm_num)))
  have hjump : a < j → r n < v3LogSupply A n ∧ v3LogSupply A (n+1) < r (n+1) := by
    intro haj
    have htop := (hstep j le_rfl).2.trans (min_le_right _ _)
    have hlow := (hstep (j-1) (Nat.sub_le _ _)).2.trans (min_le_right _ _)
    change r (n+1) + 2 < Real.log (v3Mu (n+1) (critP A (n+1)) (j-1)) at hprev
    have hbig : r n < Real.log (v3Mu n (critP A n) (j-1)) := by linarith only [hprev, hlow, hrle]
    have heq : a = j-1 := by
      by_contra hne
      linarith only [hbig, hrn, hcut (j-1) (by omega) (by omega)]
    change _ < Real.log (v3Mu n (critP A n) a) ∧ Real.log (v3Mu (n+1) (critP A (n+1)) j) < _
    rw [heq]
    exact ⟨hbig, by linarith only [htop, hcut j le_rfl haj, hrn, hrle]⟩
  refine ⟨hjump, fun h => ?_⟩
  change v3LogSupply A n < r n at h
  change v3LogSupply A (n+1) ≤ r (n+1) + ε
  rcases hmono.eq_or_lt with heq | hlt
  · have h₁ := (hstep j le_rfl).2.trans (min_le_left _ _)
    unfold v3LogSupply at h ⊢
    rw [heq] at h
    unfold j at h₁
    linarith only [h₁, h, hrle]
  · exact ((hjump hlt).2.le.trans (le_add_of_nonneg_right he.le))

private theorem v3_crit_log_hits {A : ℝ} (hA : 0 ≤ A) (b d : ℝ) (hd : 0 < d) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      Tendsto (fun i => v3LogSupply A (u i) - (b + d * Real.log (v3L (u i)))) atTop (𝓝 0) := by
  let a := fun n => v3ACut n (critP A n)
  let r := fun n => b + d * Real.log (v3L n)
  have hjump : ∀ N, ∃ n ≥ N, a n < a (n+1) := by
    intro N
    by_contra! h
    have hb : ∀ n ≥ N, a n ≤ a N := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact (h n hn).trans ih
    obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop N).and
      ((v3_cut_top (v3_crit_regime A)).eventually_gt_atTop (a N : ℝ))).exists
    exact hn'.not_ge (Nat.cast_le.mpr (hb n hn))
  have hit : ∀ k : ℕ, ∃ n ≥ k, 0 ≤ v3LogSupply A n - r n ∧
      v3LogSupply A n - r n ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨N,hN⟩ := eventually_atTop.1 (v3_log_supply_cross hA b d hd
      (by positivity : 0 < 1 / ((k : ℝ) + 1)))
    obtain ⟨i, hi, hi'⟩ := hjump (max N k)
    obtain ⟨j, hj, hj'⟩ := hjump (i+1)
    have hlo : v3LogSupply A (i+1) < r (i+1) := ((hN i (by omega)).1 hi').2
    have hhi : r j < v3LogSupply A j := ((hN j (by omega)).1 hj').1
    have hne : ∃ n, i+1 ≤ n ∧ r n ≤ v3LogSupply A n := ⟨j,hj,hhi.le⟩
    let n := Nat.find hne
    have hn : i+1 ≤ n ∧ r n ≤ v3LogSupply A n := Nat.find_spec hne
    have hlt : i+1 < n := hn.1.lt_of_ne (by
      intro he
      rw [← he] at hn
      exact hlo.not_ge hn.2)
    have hprev : v3LogSupply A (n-1) < r (n-1) := by
      by_contra! h
      have hm : n ≤ n-1 := Nat.find_min' hne ⟨by omega,h⟩
      omega
    have hbd := (hN (n-1) (by omega)).2 hprev
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hbd
    exact ⟨n, by omega, sub_nonneg.mpr hn.2, sub_le_iff_le_add'.mpr hbd⟩
  choose u hu hu' using hit
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨u, tendsto_atTop_mono hu tendsto_id, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht (fun n => (hu' n).1) (fun n => (hu' n).2)⟩

/-- Every prescribed positive phase occurs on a subsequence for A ≥ 17.
The moving target is C L^((A-5)/2) / ρ, where C is the critical demand
constant. The crossing argument uses no probability approximation. -/
theorem v3_crit_phase {A ρ : ℝ} (hA : 17 ≤ A) (hρ : 0 < ρ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun i => v3RhoProxy (u i) (critP A (u i))) atTop (𝓝 ρ) := by
  let C := Real.exp (1 / 2 : ℝ) / Real.sqrt Real.pi
  let d := (A - 5) / 2
  have hC : 0 < C := by unfold C; positivity
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨u,hu,h⟩ := v3_crit_log_hits (by linarith : 0 ≤ A) (Real.log (C / ρ)) d hd
  let l := Filter.map u atTop
  have hl : l ≤ atTop := hu
  have hh : Tendsto (fun n => v3LogSupply A n - (Real.log (C/ρ) + d * Real.log (v3L n)))
      l (𝓝 0) := tendsto_map'_iff.mpr h
  have hm : Tendsto (fun n => v3LogSupply A n / v3L n) l (𝓝 0) := by
    have h1 := hh.div_atTop (v3L_top.mono_left hl)
    have h2 : Tendsto (fun n => Real.log (C/ρ) / v3L n) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (v3L_top.mono_left hl)
    have h3 := (h1.add h2).add ((v3LL_small.mono_left hl).const_mul d)
    rw [mul_zero, zero_add, zero_add] at h3
    exact h3.congr fun n => by ring
  have hδ := v3_crit_shift_of_log_supply (A := A) hl hm
  have hμ : Tendsto (fun n => v3Mu n (critP A n) (v3ACut n (critP A n)) / v3L n ^ d)
      l (𝓝 (C / ρ)) := by
    have hh' := hh.rexp.mul_const (C/ρ)
    rw [Real.exp_zero, one_mul] at hh'
    refine hh'.congr' ?_
    filter_upwards [(v3_crit_comparison A).filter_mono hl,
      (v3L_top.mono_left hl).eventually_gt_atTop 0] with n hc hL
    rw [v3LogSupply, Real.exp_sub, Real.exp_add, Real.exp_log hc.1,
      Real.exp_log (div_pos hC hρ), mul_comm d, ← Real.rpow_def_of_pos hL]
    field_simp
  have hT : Tendsto (fun n => critTProxy A n / v3L n ^ d) l (𝓝 C) :=
    (critWindow_TProxy_limit A).mono_left hl
  have hr : Tendsto (fun n => v3RhoProxy n (critP A n)) l (𝓝 ρ) := by
    have h₁ := ((v3_crit_T_ratio hl hδ).mul hT).div hμ (div_pos hC hρ).ne'
    rw [one_mul, div_div_cancel₀ hC.ne'] at h₁
    refine h₁.congr' ?_
    filter_upwards [(v3_crit_comparison A).filter_mono hl,
      (v3L_top.mono_left hl).eventually_gt_atTop 0] with n hc hL
    obtain ⟨hm', _, ht', _⟩ := hc
    simp only [Pi.div_apply, v3RhoProxy]
    field_simp
  obtain ⟨v, hv, hvu⟩ := strictMono_subseq_of_tendsto_atTop hu
  exact ⟨u ∘ v, hvu, (tendsto_map'_iff.mp hr).comp hv.tendsto_atTop⟩

theorem v3_at_17_attainment :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun i => v3RhoProxy (u i) (critP 17 (u i))) atTop (𝓝 rhoStar) ∧
      Tendsto (fun i => v3Sigma (u i) (critP 17 (u i))) atTop (𝓝 critWindowSigmaMax) := by
  obtain ⟨u, hu, hr⟩ := v3_crit_phase (A := 17) le_rfl rhoStar_pos
  exact ⟨u, hu, hr, tendsto_map'_iff.mp (v3_crit_at_max (l := Filter.map u atTop)
    hu.tendsto_atTop (tendsto_map'_iff.mpr hr))⟩

theorem v3_above_17_attainment {A : ℝ} (hA : 17 < A) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun i => v3RhoProxy (u i) (critP A (u i))) atTop (𝓝 1) ∧
      Tendsto (fun i => v3Sigma (u i) (critP A (u i))) atTop atTop ∧
      Tendsto (fun i => v3Sigma (u i) (critP A (u i)) / v3L (u i) ^ ((A - 17) / 4 : ℝ))
        atTop (𝓝 (Real.exp (1 / 4 : ℝ) * critWidthFactor 1 / Real.pi ^ (1 / 4 : ℝ))) := by
  obtain ⟨u, hu, hr⟩ := v3_crit_phase hA.le one_pos
  have hl : Filter.map u atTop ≤ atTop := hu.tendsto_atTop
  have hr' : Tendsto (fun n => v3RhoProxy n (critP A n)) (Filter.map u atTop) (𝓝 1) :=
    tendsto_map'_iff.mpr hr
  exact ⟨u, hu, hr, tendsto_map'_iff.mp (v3_crit_above hA hl hr'),
    tendsto_map'_iff.mp (v3_crit_scaled_limit hl one_pos hr')⟩

/-- If the width stays above a positive constant, the log supply is o(L).
Only the lower cutoff bound and log(1+ρ) ≤ ρ are required. -/
private theorem v3_log_supply_of_width {l : Filter ℕ} (hl : l ≤ atTop) {c : ℝ} (hc : 0 < c)
    (hw : ∀ᶠ n in l, c < v3Sigma n (critP 17 n)) :
    Tendsto (fun n => v3LogSupply 17 n / v3L n) l (𝓝 0) := by
  have hu := (((v3_crit_logT 17).mono_left hl).sub
    (show Tendsto (fun n => Real.log c / v3L n) l (𝓝 0) from
      tendsto_const_nhds.div_atTop (v3L_top.mono_left hl))).const_mul 2
  rw [sub_zero, mul_zero] at hu
  have hb := v3LL_small.neg.mono_left hl
  rw [neg_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hu ?_ ?_
  · filter_upwards [(v3ACut_bounds (v3_crit_regime 17)).filter_mono hl,
      (v3L_top.mono_left hl).eventually_gt_atTop 1] with n ha hL
    have hL0 := zero_lt_one.trans hL
    have h := Real.log_le_log (by positivity : 0 < 1 / v3L n)
      ((one_div_le_one_div_of_le (Real.log_pos hL)
        (by linarith [Real.log_le_sub_one_of_pos hL0])).trans ha.1)
    rw [Real.log_div one_ne_zero hL0.ne', Real.log_one, zero_sub] at h
    rw [← neg_div]
    exact div_le_div_of_nonneg_right h hL0.le
  · filter_upwards [hw, (v3_crit_comparison 17).filter_mono hl,
      (v3L_top.mono_left hl).eventually_gt_atTop 2,
      ((v3Regime_basic_asymp (v3_crit_regime 17)).2.1.mono_left hl).eventually_ge_atTop 1]
      with n hn hh hL hH
    obtain ⟨hm, ht, _, _, hd, hbd⟩ := hh
    let p := critP 17 n
    let μ := v3Mu n p (v3ACut n p)
    let T := v3TProxy n p (v3ACut n p)
    change 0 < μ at hm
    change 0 < T at ht
    have hs := Real.sqrt_pos.mpr hm
    have hD : 1 ≤ v3D n p := by
      have h := (le_div_iff₀ hd).mp hbd
      change 1 / 2 * (2 * critH 17 n * v3L n ^ 2) ≤ v3D n p at h
      change 1 ≤ critH 17 n at hH
      nlinarith [mul_le_mul_of_nonneg_right hH (sq_nonneg (v3L n))]
    change c < Real.sqrt μ * Real.log (1 + T/μ) / v3D n p at hn
    have hsub : c * Real.sqrt μ ≤ T := by
      have h₁ := (lt_div_iff₀ (zero_lt_one.trans_le hD)).mp hn
      have h₂ : Real.log (1 + T/μ) ≤ T/μ := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + T/μ)]
      have h₃ : c ≤ Real.sqrt μ * (T/μ) := by
        linarith [mul_le_mul_of_nonneg_left h₂ hs.le, mul_le_mul_of_nonneg_left hD hc.le]
      refine (mul_le_mul_of_nonneg_right h₃ hs.le).trans_eq ?_
      rw [mul_right_comm, Real.mul_self_sqrt hm.le, mul_div_cancel₀ _ hm.ne']
    have h₄ := Real.log_le_log (mul_pos hc hs) hsub
    rw [Real.log_mul hc.ne' hs.ne', Real.log_sqrt hm.le] at h₄
    change Real.log μ / v3L n ≤ 2 * (Real.log T / v3L n - Real.log c / v3L n)
    rw [← sub_div, ← mul_div_assoc, div_le_div_iff_of_pos_right (by linarith : 0 < v3L n)]
    linarith

/-- Exact limsup at A = 17, with the maximum attained along a subsequence
of the actual integer cutoff, in addition to the continuous proxy result. -/
theorem v3_crit_limsup_17 :
    limsup (fun n => v3Sigma n (critP 17 n)) atTop = critWindowSigmaMax := by
  let σ := fun n => v3Sigma n (critP 17 n)
  let m := critWindowSigmaMax
  let l := (atTop : Filter ℕ) ⊓ 𝓟 {n | m < σ n}
  have hl : l ≤ atTop := inf_le_left
  have hm : 0 < m := by unfold m; linarith [critWindowSigmaMax_gt]
  have hw : ∀ᶠ n in l, m < σ n := (eventually_principal.mpr (fun _ hx => hx)).filter_mono inf_le_right
  have hδ := v3_crit_shift_of_log_supply (A := 17) hl (v3_log_supply_of_width hl hm hw)
  have hd := (v3Regime_basic_asymp (v3_crit_regime 17)).2.2.2.2.1.mono_left hl
  have hu := ((v3_crit_T_ratio hl hδ).sqrt.div hd one_ne_zero).mul
    (critWindow_cutoff_17_trichotomy.2.1.2.mono_left hl)
  rw [Real.sqrt_one, div_one, one_mul] at hu
  have hupper : ∀ x, m < x → ∀ᶠ n in atTop, σ n ≤ x := by
    intro x hx
    have he : ∀ᶠ n in l, σ n ≤ x := by
      filter_upwards [(v3_crit_comparison 17).filter_mono hl, hu.eventually (Iio_mem_nhds hx)]
        with n hc hn
      obtain ⟨hμ, ht, htc, _, hdc, hb⟩ := hc
      have hd0 : 0 < v3D n (critP 17 n) :=
        lt_of_lt_of_le (by positivity) ((le_div_iff₀ hdc).mp hb)
      unfold σ
      rw [v3_sigma_factor hμ ht]
      refine (mul_le_mul_of_nonneg_left (critWidthFactor_le_rhoStar (div_pos ht hμ))
        (by positivity : 0 ≤ Real.sqrt (v3TProxy n (critP 17 n) (v3ACut n (critP 17 n))) /
          v3D n (critP 17 n))).trans ?_
      apply le_trans _ (le_of_lt hn)
      simp only [Pi.div_apply, critSigma]
      rw [Real.sqrt_div ht.le]
      change _ ≤ _ / (v3D n (critP 17 n) / critD 17 n) * _
      have ht0 := Real.sqrt_pos.mpr htc
      apply le_of_eq

      field_simp
    rw [show l = _ from rfl, eventually_inf_principal] at he
    filter_upwards [he] with n h
    exact (le_total (σ n) m).elim (fun h' => h'.trans hx.le) (fun h' =>
      h'.eq_or_lt.elim (fun h'' => h''.symm.le.trans hx.le) h)
  obtain ⟨u, hu', _, hlim⟩ := v3_at_17_attainment
  let B := {x : ℝ | ∀ᶠ n in atTop, σ n ≤ x}
  have hlow : ∀ x ∈ B, m ≤ x := fun x hx => le_of_tendsto hlim (hu'.tendsto_atTop.eventually hx)
  have hb : B.Nonempty := ⟨m+1, hupper _ (by linarith)⟩
  change limsup σ atTop = m
  rw [limsup_eq]
  apply le_antisymm _ (le_csInf hb hlow)
  exact le_of_forall_gt_imp_ge_of_dense fun x hx =>
    csInf_le (show BddBelow B from ⟨m, hlow⟩) (hupper x hx)

/-! ### From positive widths to the supply CLT -/

theorem v3_mu_top_of_width {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop) {d : ℝ} (hd : 0 < d)
    (hw : ∀ᶠ n in l, d ≤ v3Sigma n (p n)) :
    Tendsto (fun n => v3Mu n (p n) (v3ACut n (p n))) l atTop := by
  obtain ⟨_, hH, _, hs, hD, _⟩ := v3Regime_basic_asymp hr
  have hL := v3L_top.mono_left hl
  have hsq := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (hL.const_mul_atTop (show 0 < d/2 by positivity))
  refine tendsto_atTop_mono' l ?_ hsq
  filter_upwards [hw, (v3ACut_bounds hr).filter_mono hl, hL.eventually_gt_atTop 2,
    (hH.mono_left hl).eventually_ge_atTop 1, (eventually_ge_atTop 2).filter_mono hl,
    (hs.mono_left hl).eventually (Ioi_mem_nhds (by norm_num : (1/2 : ℝ) < 1)),
    (hD.mono_left hl).eventually (Ioi_mem_nhds (by norm_num : (1/2 : ℝ) < 1))]
    with n hw' ha hL' hh hn hs' hD'
  let μ := v3Mu n (p n) (v3ACut n (p n))
  let T := v3TProxy n (p n) (v3ACut n (p n))
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by positivity
  have hl0 : 0 < v3L n := by linarith
  have hh0 : 0 < v3H (p n) := by linarith
  have hm : 1 / v3L n ≤ μ := (one_div_le_one_div_of_le (Real.log_pos (by linarith))
    (by linarith [Real.log_le_sub_one_of_pos hl0])).trans ha.1
  have hm0 : 0 < μ := (by positivity : 0 < 1 / v3L n).trans_le hm
  have hs1 : 1 ≤ v3S0 n (p n) := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * v3H (p n) * v3L n)).mp hs'
    nlinarith only [h, hL', mul_le_mul_of_nonneg_right hh hl0.le]
  have hs0 := zero_lt_one.trans_le hs1
  have hD2 : v3L n ^ 2 ≤ v3D n (p n) := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * v3H (p n) * v3L n ^ 2)).mp hD'
    linarith only [h, mul_le_mul_of_nonneg_right hh (sq_nonneg (v3L n))]
  have hD0 := (by positivity : 0 < v3L n ^ 2).trans_le hD2
  have ht : T ≤ n := by
    have hr' : 1 ≤ Real.sqrt (2 * Real.pi * v3H (p n)) :=
      Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
    unfold T v3TProxy
    refine le_trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_))
      (div_le_self hn0.le (one_le_mul_of_one_le_of_one_le hs1 hr'))
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)) (by positivity)
  have ht0 : 0 < T := by unfold T v3TProxy; positivity
  have hrho : T/μ ≤ n * v3L n := by
    exact (div_le_div₀ hn0.le ht (by positivity : 0 < 1/v3L n) hm).trans_eq (by field_simp)
  have hlog : Real.log (1+T/μ) ≤ 2*v3L n := by
    have hnL : v3L n ≤ n-1 := Real.log_le_sub_one_of_pos hn0
    have hsub : 1+T/μ ≤ (n : ℝ)^2 := by nlinarith
    refine (Real.log_le_log (by positivity) hsub).trans_eq ?_
    rw [Real.log_pow, Nat.cast_ofNat]
    rfl
  change d ≤ Real.sqrt μ * Real.log (1+T/μ) / v3D n (p n) at hw'
  have hroot : d/2 * v3L n ≤ Real.sqrt μ := by
    apply le_of_mul_le_mul_right _ hl0
    linarith only [(le_div_iff₀ hD0).mp hw', mul_le_mul_of_nonneg_left hD2 hd.le,
      mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg μ)]
  exact (pow_le_pow_left₀ (by positivity) hroot 2).trans_eq (Real.sq_sqrt hm0.le)

/-- Every positive critical phase is eventually in the disjoint range. -/
theorem v3_crit_small_supply {A ρ : ℝ} {l : Filter ℕ} (hl : l ≤ atTop)
    (hρ : 0 < ρ) (hr : Tendsto (fun n => v3RhoProxy n (critP A n)) l (𝓝 ρ)) :
    ∀ᶠ n in l, v3Mu n (critP A n) (v3ACut n (critP A n)) ≤ Real.sqrt n / v3L n ^ 4 := by
  have hm : Tendsto (fun n => Real.log (v3Mu n (critP A n) (v3ACut n (critP A n))) / v3L n)
      l (𝓝 0) := by
    have h := ((v3_crit_logT A).mono_left hl).sub ((hr.log hρ.ne').div_atTop (v3L_top.mono_left hl))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [(v3_crit_comparison A).filter_mono hl] with n hc
    rw [v3RhoProxy, Real.log_div hc.2.1.ne' hc.1.ne', ← sub_div, sub_sub_cancel]
  filter_upwards [hm.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/4)),
    (v3LL_small.mono_left hl).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/16)),
    (v3L_top.mono_left hl).eventually_gt_atTop 0, (eventually_ge_atTop 1).filter_mono hl,
    (v3_crit_comparison A).filter_mono hl] with n h h' hL hn hc
  apply (Real.log_le_log_iff hc.1 (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt (by positivity), Real.log_pow]
  push_cast
  unfold v3L at *
  linarith only [(div_lt_iff₀ hL).mp h, (div_lt_iff₀ hL).mp h']

/-- The cap below the exposed layer has vanishing demand squared
divided by supply, along all n in the critical window. -/
theorem v3_crit_Rb_zero (A : ℝ) :
    Tendsto (fun n => v3RProxy n (critP A n) (v3ACut n (critP A n) - 1)) atTop (𝓝 0) := by
  have h := (tendsto_log_pow_div_rpow_zero 3 (by norm_num : (0 : ℝ) < 1/2)).const_mul 200
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [v3_regime_prob (v3_crit_regime A)] with n hp
    exact div_nonneg (sq_nonneg _) (v3Mu_nonneg _ _ hp.2)
  · filter_upwards [v3ACut_bounds (v3_crit_regime A), v3_crit_comparison A,
      (v3_crit_logT A).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/4)),
      (v3_crit_s_ratio A).eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      v3L_top.eventually_gt_atTop 1, eventually_ge_atTop 1] with n ha hc ht hs hL hn
    let p := critP A n
    let a := v3ACut n p
    have hn0 : 0 < (n : ℝ) := by positivity
    have hl := zero_lt_one.trans hL
    have hu : v3TProxy n p a ^ 2 ≤ Real.sqrt n := by
      apply (Real.log_le_log_iff (pow_pos hc.2.1 2) (by positivity)).mp
      rw [Real.log_sqrt hn0.le, Real.log_pow]
      push_cast
      change 2 * Real.log (v3TProxy n p a) ≤ v3L n / 2
      linarith only [(div_lt_iff₀ hl).mp ht]
    have hm : 1 / v3L n ≤ v3Mu n p a :=
      (one_div_le_one_div_of_le (Real.log_pos hL)
        (by linarith [Real.log_le_sub_one_of_pos hl])).trans ha.1
    have hR : v3RProxy n p a ≤ Real.sqrt n / (1 / v3L n) :=
      div_le_div₀ (Real.sqrt_nonneg _) hu (by positivity) hm
    refine ha.2.2.2.2.2.trans ?_
    refine (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((div_lt_iff₀ (sq_pos_of_pos hl)).mp hs).le (by norm_num : (0 : ℝ) ≤ 100)) hn0.le)
      hR (div_nonneg (sq_nonneg _) hc.1.le) (by positivity)).trans_eq ?_
    rw [← Real.sqrt_eq_rpow]
    unfold v3L
    field_simp
    ring_nf
    rw [Real.sq_sqrt hn0.le]

/-! ### Conditioning the two colouring tests on the complete family -/

theorem v3_disjoint_cap {n a : ℕ} {G : SimpleGraph (Fin n)}
    (ha : 2 ≤ a) (hd : V3Disjoint G a) : indepSetCount G (a+1) = 0 := by
  by_contra h
  obtain ⟨T, hT⟩ := card_pos.mp (show 0 < (v3Family G (a+1)).card from Nat.pos_of_ne_zero h)
  obtain ⟨ht, hi⟩ := mem_filter.mp hT
  have hc := (mem_powersetCard.mp ht).2
  obtain ⟨S, hs, hsc⟩ := exists_subset_card_eq (show a ≤ T.card by omega)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have hxt := hs hx
  have he : (T.erase x).card = a := by rw [card_erase_of_mem hxt]; omega
  have hf : ∀ W ⊆ T, W.card = a → W ∈ v3Family G a := fun W hw hW =>
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hW⟩,
      fun u hu v hv => hi u (hw hu) v (hw hv)⟩
  have hn : S ≠ T.erase x := by intro h; rw [h] at hx; exact notMem_erase _ _ hx
  have hd' : Disjoint S (T.erase x) := hd (hf S hs hsc) (hf _ (erase_subset _ _) he) hn
  have hle := card_le_card (union_subset hs (erase_subset x T))
  rw [card_union_of_disjoint hd', hsc, he] at hle
  omega

theorem v3_chi_le {n k : ℕ} {G : SimpleGraph (Fin n)} :
    v3Chi G ≤ k ↔ G.Colorable k := by
  have ht : G.chromaticNumber ≠ ⊤ := SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
    ⟨_, (G.selfColoring).colorable⟩
  rw [← chromaticNumber_le_iff_colorable_bridge, v3Chi, Int.ofNat_le,
    ← ENat.natCast_le_natCast, ENat.natCast_toNat ht]

/-- Number of graphs in a fibre avoiding the additional edge mask B.
All masks live on the original n vertices, even for two different removals. -/
noncomputable def v3MaskCount {n : ℕ} (S : Finset (SimpleGraph (Fin n)))
    (B : Finset (Sym2 (Fin n))) : ℝ :=
  ((S.filter (fun G => Disjoint B G.edgeFinset)).card : ℝ)

theorem v3_mask_first {n k : ℕ} (S : Finset (SimpleGraph (Fin n))) (A : Finset (Fin n → Fin k)) :
    (∑ G ∈ S, (coloringSubsetCount A G : ℝ)) = ∑ f ∈ A, v3MaskCount S (monoEdges f) := by
  simp_rw [coloringSubsetCount_eq_sum_indicator]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  simp [v3MaskCount, isProperMap_iff_disjoint_monoEdges]

theorem v3_mask_second {n k : ℕ} (S : Finset (SimpleGraph (Fin n))) (A : Finset (Fin n → Fin k)) :
    (∑ G ∈ S, (coloringSubsetCount A G : ℝ)^2) =
      ∑ f ∈ A, ∑ g ∈ A, v3MaskCount S (monoEdges f ∪ monoEdges g) := by
  simp_rw [coloringSubsetCount_eq_sum_indicator, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  unfold v3MaskCount
  rw [← sum_boole]
  refine sum_congr rfl fun G _ => ?_
  simp only [isProperMap_iff_disjoint_monoEdges, disjoint_union_left]
  split_ifs <;> norm_num <;> tauto

/-- Finite estimates needed from the conditional counting argument.
The lower sum uses the full capped class. The upper sum may use any
selected set of assignments, including a union over different matchings. -/
def V3ColorTests {n : ℕ} (S : Finset (SimpleGraph (Fin n))) (p ε δ : ℝ) : Prop :=
  ∃ k j : ℕ, ∃ A : Finset (Fin n → Fin j), k ≤ n ∧
    (∀ G ∈ S, v3Prediction p G - ε*(1 + v3Sigma n p) ≤ (k : ℝ)+1 ∧
      (j : ℝ) ≤ v3Prediction p G + 1 + ε*(1 + v3Sigma n p)) ∧
    (∑ f ∈ boundedColorings n k (v3ACut n p), v3MaskCount S (monoEdges f)) ≤
      δ * S.card * k.factorial ∧
    0 < ∑ f ∈ A, v3MaskCount S (monoEdges f) ∧
    S.card * (∑ f ∈ A, ∑ g ∈ A, v3MaskCount S (monoEdges f ∪ monoEdges g)) ≤
      (1+δ) * (∑ f ∈ A, v3MaskCount S (monoEdges f))^2

theorem v3_tests_from_masks {n : ℕ} {S : Finset (SimpleGraph (Fin n))} {p ε δ : ℝ}
    (ha : 2 ≤ v3ACut n p) (ht : V3ColorTests S p ε δ) :
    V3MomentTests S (fun G => V3Disjoint G (v3ACut n p) ∧ V3LayerMiss p ε G) δ := by
  obtain ⟨k, j, A, hk, hkj, h1, hp, h2⟩ := ht
  have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  refine ⟨fun G => (truncatedColoringCount G k (v3ACut n p) : ℝ) / k.factorial,
    fun G => (coloringSubsetCount A G : ℝ), fun _ _ => by positivity, ?_, ?_,
    by rwa [v3_mask_first], by rwa [v3_mask_second, v3_mask_first]⟩
  · rintro G hG ⟨hd, hlo | hhi⟩
    · left
      have hl := hlo.trans_le (hkj G hG).1
      have hc : v3Chi G < (k : ℤ)+1 := by exact_mod_cast hl
      have hcol := (v3_chi_le (k := k) (G := G)).mp (by omega)
      exact (one_le_div hf).mpr (Nat.cast_le.mpr (factorial_le_truncatedColoringCount_of_no_large_indep
        hk (by omega) hcol (v3_disjoint_cap ha hd)))
    · right
      have hh := (hkj G hG).2.trans_lt hhi
      by_contra hne
      have hpos : 0 < coloringSubsetCount A G := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hne)
      obtain ⟨f, hf⟩ := card_pos.mp hpos
      have hc : G.Colorable j :=
        ⟨SimpleGraph.Coloring.mk f fun hadj => (mem_filter.mp hf).2 _ _ hadj⟩
      exact (not_le_of_gt hh) (by exact_mod_cast v3_chi_le.mpr hc)
  · rw [← sum_div, div_le_iff₀ hf]
    unfold truncatedColoringCount
    rwa [v3_mask_first]

/-- The remaining uniform estimate concerns reachable disjoint families
with bounded standardized noise, and contains no chromatic events. -/
def V3WindowTests (p : ℕ → ℝ) (l : Filter ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ B : ℝ, 0 < B → ∀ᶠ n in l, ∀ M : ℕ,
    |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
    ∀ G ∈ graphsWithEdges n M, V3Disjoint G (v3ACut n (p n)) → |v3SupplyNoise (p n) G| ≤ B →
    V3ColorTests ((graphsWithEdges n M).filter (fun H =>
      v3Family H (v3ACut n (p n)) = v3Family G (v3ACut n (p n)))) (p n) ε δ

private theorem v3_regime_edges {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c) :
    Tendsto (fun n => p n * (n.choose 2 : ℝ)) atTop atTop := by
  have hc := hr.1
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4)).const_mul_atTop hc)
  filter_upwards [hr.2.1, v3L_top.eventually_gt_atTop 0, eventually_ge_atTop 2] with n h hl hn
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : v3L n ≤ n := by unfold v3L; linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ))]
  have hp := (div_le_div_of_nonneg_left hc.le hl hL).trans h.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
  rw [choose_two_cast]
  field_simp
  nlinarith

private theorem v3_window_upper {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop) (E : ∀ n, SimpleGraph (Fin n) → Prop)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : ∀ᶠ n in l, ∀ M : ℕ,
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
      gnmProb n M (E n) ≤ δ) (fixed : Bool) :
    ∀ᶠ n in l, v3GraphLaw fixed n (p n) (E n) ≤ δ + δ := by
  have hm := v3_regime_edges hr
  cases fixed
  · let W := fun n => ∀ M : ℕ,
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
      gnmProb n M (E n) ≤ δ
    let P := fun n G => W n ∧ E n G
    have hw : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ M : ℕ,
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
        0 - η ≤ gnmProb n M (P n) ∧ gnmProb n M (P n) ≤ δ + η := by
      intro η hη
      filter_upwards with n
      intro M hM
      refine ⟨le_trans (by linarith : 0-η ≤ 0) (gnmProb_nonneg _ _ _), ?_⟩
      by_cases h : W n
      · simpa [P, h] using (h M hM).trans (le_add_of_nonneg_right hη.le)
      · simp [P, h, gnmProb, add_nonneg hd.le hη.le]
    have h := v3_gnpProb_sandwich_of_gnmProb_window p P (v3_regime_prob hr) hm
      hd.le le_rfl hd' hw δ hd
    filter_upwards [he, h.filter_mono hl] with n hn hb
    change W n at hn
    simpa [P, hn, v3GraphLaw] using hb.2
  · filter_upwards [he, (hm.mono_left hl).eventually_ge_atTop 1,
      (v3L_top.mono_left hl).eventually_ge_atTop 1] with n he' hm' hL
    refine le_trans (he' _ ?_) (le_add_of_nonneg_right hd.le)
    have hs : 1 ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) := Real.one_le_sqrt.mpr hm'
    refine le_trans ?_ (one_le_mul_of_one_le_of_one_le hL hs)
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le (zero_le_one.trans hm'),
      Nat.lt_floor_add_one (p n * (n.choose 2 : ℝ))]

private theorem v3_good_window {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop) (ht : V3WindowTests p l)
    {ε δ B : ℝ} (he : 0 < ε) (hd : 0 < δ) (hb : 0 < B) :
    ∀ᶠ n in l, ∀ M : ℕ,
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
      gnmProb n M (fun G => |v3SupplyNoise (p n) G| ≤ B ∧
        V3Disjoint G (v3ACut n (p n)) ∧ V3LayerMiss (p n) ε G) ≤ 2*δ := by
  filter_upwards [ht ε he δ hd B hb, (v3_cut_geometry hr).filter_mono hl] with n h hg
  intro M hM
  let a := v3ACut n (p n)
  let E := fun G : SimpleGraph (Fin n) => |v3SupplyNoise (p n) G| ≤ B ∧
    V3Disjoint G a ∧ V3LayerMiss (p n) ε G
  refine (v3_condition_on_family (a := a) E (fun _ => True) hd.le ?_).trans_eq (by simp [gnmProb])
  intro F hF _
  let S := (graphsWithEdges n M).filter (fun H => v3Family H a = F)
  by_cases hE : ∃ G ∈ S, E G
  · obtain ⟨G, hG, hB, hD, _⟩ := hE
    have h' := h M hM G (mem_filter.mp hG).1 hD hB
    change V3ColorTests ((graphsWithEdges n M).filter (fun H => v3Family H a = v3Family G a))
      (p n) ε δ at h'
    rw [(mem_filter.mp hG).2] at h'
    obtain ⟨L, Z, hL, hbad, hw⟩ := v3_tests_from_masks hg.1 h'
    exact ⟨L, Z, hL, fun X hx hX => hbad X hx hX.2, hw⟩
  · obtain ⟨G, hG, heq⟩ := mem_image.mp hF
    have hs : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨G, mem_filter.mpr ⟨hG, heq⟩⟩)
    change V3MomentTests S E δ
    refine ⟨fun _ => 0, fun _ => 1, fun _ _ => le_rfl, fun X hx hX =>
      (hE ⟨X, hx, hX⟩).elim, ?_, ?_, ?_⟩
    · simp [mul_nonneg hd.le hs.le]
    · simpa using hs
    · simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, ← sq]
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)

/-- Small-supply one-layer reduction with a common centre. All uniform
colouring estimates are isolated in V3WindowTests. -/
theorem v3_layer_of_window_tests {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4)
    (ht : V3WindowTests p l) (fixed : Bool) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => v3GraphLaw fixed n (p n) (V3LayerMiss (p n) ε)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let δ := min (η/8) (1/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : 2*δ ≤ 1 := by linarith [show δ ≤ 1/4 from min_le_right _ _]
  obtain ⟨B, hb, htight⟩ := v3_supply_tight hr hl hμ fixed δ hd
  have hu := v3_window_upper hr hl _ (by positivity) hd' (v3_good_window hr hl ht he hd hb) fixed
  filter_upwards [hu, htight, (v3_disjoint_whp hr hl hμ fixed).eventually (Iio_mem_nhds hd),
    (v3_regime_prob hr).filter_mono hl] with n h1 h2 h3 hp
  let P := v3GraphLaw fixed n (p n)
  let D := fun G : SimpleGraph (Fin n) => ¬ V3Disjoint G (v3ACut n (p n))
  let E := V3LayerMiss (p n) ε (n := n)
  let T := fun G : SimpleGraph (Fin n) => B < |v3SupplyNoise (p n) G|
  let W := fun G : SimpleGraph (Fin n) => |v3SupplyNoise (p n) G| ≤ B ∧
    V3Disjoint G (v3ACut n (p n)) ∧ E G
  have hsub : ∀ G, E G → D G ∨ (T G ∨ W G) := by
    intro G hG
    by_cases h : V3Disjoint G (v3ACut n (p n))
    · exact Or.inr (or_iff_not_imp_left.mpr fun h' => ⟨le_of_not_gt h', h, hG⟩)
    · exact Or.inl h
  have hbound : 0 ≤ P E ∧ P E ≤ P D + (P T + P W) := by
    cases fixed
    · exact ⟨gnpProb_nonneg hp.1 hp.2 _, (gnpProb_mono hp.1 hp.2 hsub).trans
        ((gnpProb_union_le hp.1 hp.2 D _).trans
          (add_le_add le_rfl (gnpProb_union_le hp.1 hp.2 T W)))⟩
    · exact ⟨gnmProb_nonneg _ _ _, (gnmProb_mono _ _ hsub).trans
        ((gnmProb_union_le _ _ D _).trans (add_le_add le_rfl (gnmProb_union_le _ _ T W)))⟩
  change dist (P E) 0 < η
  change P W ≤ 2*δ + 2*δ at h1
  change P T ≤ δ at h2
  change P D < δ at h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hbound.1]
  linarith only [hbound.2, h1, h2, h3, show δ ≤ η/8 from min_le_left _ _, hη]

theorem v3_two_point_of_window_tests {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4)
    (ht : V3WindowTests p l)
    (hs : Tendsto (fun n => v3Sigma n (p n)) l (𝓝 0)) (fixed : Bool) :
    Tendsto (fun n => v3GraphLaw fixed n (p n) (fun G =>
      v3Chi G ≠ v3FirstColor n (p n) ∧ v3Chi G ≠ v3FirstColor n (p n) + 1)) l (𝓝 0) :=
  v3_small_supply_two_point hr hl hμ fixed
    (v3_layer_of_window_tests hr hl hμ ht fixed _ (by norm_num)) hs

theorem v3_rounded_of_window_tests {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4)
    (ht : V3WindowTests p l)
    {t u : ℝ} (ht' : 0 < t) (hs : Tendsto (fun n => v3Sigma n (p n)) l (𝓝 t))
    (hu : Tendsto (fun n => v3ZCenter n (p n) - (⌊v3ZCenter n (p n)⌋ : ℤ)) l (𝓝 u))
    (fixed : Bool) (j : ℤ) :
    Tendsto (fun n => v3GraphLaw fixed n (p n)
      (fun G => v3Chi G - ⌊v3ZCenter n (p n)⌋ ≤ j)) l (𝓝 (stdNormalCDF ((j-u)/t))) :=
  v3_rounded_of_layer fixed ((v3_regime_prob hr).filter_mono hl)
    (v3_layer_of_window_tests hr hl hμ ht fixed)
    (v3_supply_clt hr hl hμ (v3_mu_top_of_width hr hl (half_pos ht')
      (hs.eventually (Ici_mem_nhds (half_lt_self ht')))) fixed) ht' hs hu j

theorem v3_gaussian_of_window_tests {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4)
    (ht : V3WindowTests p l) (hs : Tendsto (fun n => v3Sigma n (p n)) l atTop)
    (fixed : Bool) (x : ℝ) :
    Tendsto (fun n => v3GraphLaw fixed n (p n)
      (fun G => ((v3Chi G : ℝ) - v3ZCenter n (p n)) / v3Sigma n (p n) ≤ x))
      l (𝓝 (stdNormalCDF x)) :=
  v3_gaussian_of_layer fixed ((v3_regime_prob hr).filter_mono hl)
    (v3_layer_of_window_tests hr hl hμ ht fixed)
    (v3_supply_clt hr hl hμ (v3_mu_top_of_width hr hl one_pos (hs.eventually_ge_atTop 1))
      fixed) hs x

open MeasureTheory in
private theorem v3_interval_mass {x : ℝ} (hx : 0 ≤ x) :
    stdNormalCDF x < stdNormalCDF (x+1) := by
  have h1 : stdNormalCDF (x+1) = stdNormalCDF x + ∫ t in Set.Ioc x (x+1), stdNormalPDF t := by
    unfold stdNormalCDF
    rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn,
      Set.Iic_union_Ioc_eq_Iic (by linarith)]
  rw [h1, lt_add_iff_pos_right]
  have h2 : (∫ _t in Set.Ioc x (x+1), stdNormalPDF (x+1)) ≤
      ∫ t in Set.Ioc x (x+1), stdNormalPDF t := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) integrable_stdNormalPDF.integrableOn
      measurableSet_Ioc fun t ht => ?_
    unfold stdNormalPDF
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by linarith [pow_le_pow_left₀ (hx.trans ht.1.le) ht.2 2])
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at h2
  exact lt_of_lt_of_le (mul_pos (by linarith) (by unfold stdNormalPDF; positivity)) h2

/-- A uniform positive lower bound on σ rules out concentration on any
fixed number of integers. No limiting fractional part is needed. -/
theorem v3_unbounded_of_window_tests {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4)
    (ht : V3WindowTests p l) {d : ℝ} (hd : 0 < d)
    (hw : ∀ᶠ n in l, d ≤ v3Sigma n (p n)) (fixed : Bool)
    (k : ℕ) (S : ℕ → Finset ℤ) (hS : ∀ᶠ n in l, (S n).card ≤ k) :
    ¬ Tendsto (fun n => v3GraphLaw fixed n (p n) (fun G => v3Chi G ∉ S n)) l (𝓝 0) := by
  intro h
  have hc := v3_supply_clt hr hl hμ (v3_mu_top_of_width hr hl hd hw) fixed
  have hm := v3_layer_of_window_tests hr hl hμ ht fixed (1/2) (by norm_num)
  let r : ℝ := 3 + 3/d
  have hr' : 0 < r := by unfold r; positivity
  let x := fun i : Fin (k+1) => (i.val : ℝ)*r
  have hev : ∀ᶠ n in l, ∀ i : Fin (k+1), ∃ G : SimpleGraph (Fin n),
      v3Chi G ∈ S n ∧ ¬ V3LayerMiss (p n) (1/2) G ∧
      x i < v3SupplyNoise (p n) G ∧ v3SupplyNoise (p n) G ≤ x i + 1 := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hlim := ((hc (x i)).add h).add hm
    rw [add_zero, add_zero] at hlim
    have hlt := hlim.eventually_lt (hc (x i+1)) (v3_interval_mass (by unfold x; positivity))
    filter_upwards [hlt, (v3_regime_prob hr).filter_mono hl] with n hn hp
    by_contra hnone
    let A := fun G : SimpleGraph (Fin n) => v3SupplyNoise (p n) G ≤ x i
    let B := fun G : SimpleGraph (Fin n) => v3Chi G ∉ S n
    let C := V3LayerMiss (n := n) (p n) (1/2)
    have hsub : ∀ G : SimpleGraph (Fin n), v3SupplyNoise (p n) G ≤ x i + 1 →
        (A G ∨ B G) ∨ C G := by
      intro G hG
      by_contra! h'
      exact hnone ⟨G, not_not.mp h'.1.2, h'.2, lt_of_not_ge h'.1.1, hG⟩
    apply not_le_of_gt hn
    cases fixed
    · exact (gnpProb_mono hp.1 hp.2 hsub).trans ((gnpProb_union_le hp.1 hp.2 _ C).trans
        (add_le_add (gnpProb_union_le hp.1 hp.2 A B) le_rfl))
    · exact (gnmProb_mono _ _ hsub).trans ((gnmProb_union_le _ _ _ C).trans
        (add_le_add (gnmProb_union_le _ _ A B) le_rfl))
  obtain ⟨n, hG, hσ, hcard⟩ := (hev.and (hw.and hS)).exists
  choose G hG using hG
  have hσ0 := hd.trans_le hσ
  have hmono : StrictMono (fun i => v3Chi (G i)) := by
    intro i j hij
    have hv : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hx : x i + r ≤ x j := by
      simpa [x, add_mul] using mul_le_mul_of_nonneg_right hv hr'.le
    have hgap : 3*v3Sigma n (p n)+3 ≤ r*v3Sigma n (p n) := by
      unfold r
      have hb := mul_le_mul_of_nonneg_left hσ (show 0 ≤ 3/d by positivity)
      rw [div_mul_cancel₀ _ hd.ne'] at hb
      linarith only [hb]
    have hi := le_of_not_gt (not_or.mp ((hG i).2.1)).2
    have hj := le_of_not_gt (not_or.mp ((hG j).2.1)).1
    unfold v3Prediction at hi hj
    have hdiff : (v3Chi (G i) : ℝ) < (v3Chi (G j) : ℝ) := by
      linarith only [hi, hj, hgap, hσ0, mul_le_mul_of_nonneg_right hx hσ0.le,
        mul_le_mul_of_nonneg_right (hG i).2.2.2 hσ0.le, mul_lt_mul_of_pos_right (hG j).2.2.1 hσ0]
    exact_mod_cast hdiff
  have hle := card_le_card_of_injOn (s := (univ : Finset (Fin (k+1)))) (t := S n)
    (fun i => v3Chi (G i)) (fun i _ => (hG i).1) hmono.injective.injOn
  rw [card_univ, Fintype.card_fin] at hle
  omega

theorem V3WindowTests.mono {p : ℕ → ℝ} {l l' : Filter ℕ} (h : V3WindowTests p l)
    (hle : l' ≤ l) : V3WindowTests p l' :=
  fun ε he δ hd B hb => (h ε he δ hd B hb).filter_mono hle

theorem v3_sigma_nonneg {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c) :
    ∀ᶠ n in atTop, 0 ≤ v3Sigma n (p n) := by
  obtain ⟨_, hH, _, _, hD, _⟩ := v3Regime_basic_asymp hr
  filter_upwards [v3L_top.eventually_gt_atTop 1, hH.eventually_gt_atTop 0, v3_cut_geometry hr,
    eventually_ge_atTop 2, hD.eventually (Ioi_mem_nhds zero_lt_one)] with n hl hh hg hn hd
  have hs := (v3S0_spec hn hg.2.2.1 (hg.2.2.2.1.trans_lt (by norm_num))).1
  have hl0 := zero_lt_one.trans hl
  have hd' : 0 < v3D n (p n) := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * v3H (p n) * v3L n ^ 2)).mp hd
    rwa [zero_mul] at h
  have hρ : 0 ≤ v3RhoProxy n (p n) :=
    div_nonneg (by unfold v3TProxy; positivity) (v3Mu_nonneg _ _ (hg.2.2.2.1.trans (by norm_num)))
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))) hd'.le

/-- The bounded-support criterion on a small-supply subsequence, conditional
only on the two colouring tests. The covering sets may move with n. -/
theorem v3_bounded_iff_of_window_tests {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4)
    (ht : V3WindowTests p l) (fixed : Bool) :
    (∃ k : ℕ, ∃ S : ℕ → Finset ℤ, (∀ᶠ n in l, (S n).card ≤ k) ∧
      Tendsto (fun n => v3GraphLaw fixed n (p n) (fun G => v3Chi G ∉ S n)) l (𝓝 0)) ↔
      Tendsto (fun n => v3Sigma n (p n)) l (𝓝 0) := by
  constructor
  · rintro ⟨k, S, hS, h⟩
    refine Metric.tendsto_nhds.mpr fun d hd => ?_
    suffices hs : ∀ᶠ n in l, v3Sigma n (p n) < d by
      filter_upwards [hs, (v3_sigma_nonneg hr).filter_mono hl] with n hn hn'
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hn']
    by_contra hno
    have hf : ∃ᶠ n in l, d ≤ v3Sigma n (p n) := by
      intro h'
      exact hno (h'.mono fun _ hh => lt_of_not_ge hh)
    let l' := l ⊓ Filter.principal {n | d ≤ v3Sigma n (p n)}
    have : l'.NeBot := frequently_iff_neBot.mp hf
    have hle : l' ≤ l := inf_le_left
    have hw : ∀ᶠ n in l', d ≤ v3Sigma n (p n) :=
      eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
    exact v3_unbounded_of_window_tests hr (hle.trans hl) (hμ.filter_mono hle) (ht.mono hle)
      hd hw fixed k S (hS.filter_mono hle) (h.mono_left hle)
  · intro hs
    refine ⟨2, fun n => {v3FirstColor n (p n), v3FirstColor n (p n)+1}, ?_, ?_⟩
    · filter_upwards with n
      exact (card_insert_le _ _).trans (by simp)
    · simpa only [mem_insert, mem_singleton, not_or] using
        v3_two_point_of_window_tests hr hl hμ ht hs fixed

/-- At the maximizing phase the small-supply and width hypotheses are automatic. -/
theorem v3_17_rounded_of_window_tests {l : Filter ℕ} (hl : l ≤ atTop)
    (hρ : Tendsto (fun n => v3RhoProxy n (critP 17 n)) l (𝓝 rhoStar))
    (ht : V3WindowTests (critP 17) l) {u : ℝ}
    (hu : Tendsto (fun n => v3ZCenter n (critP 17 n) - (⌊v3ZCenter n (critP 17 n)⌋ : ℤ)) l (𝓝 u))
    (fixed : Bool) (j : ℤ) :
    Tendsto (fun n => v3GraphLaw fixed n (critP 17 n)
      (fun G => v3Chi G - ⌊v3ZCenter n (critP 17 n)⌋ ≤ j)) l
        (𝓝 (stdNormalCDF ((j-u)/critWindowSigmaMax))) :=
  v3_rounded_of_window_tests (v3_crit_regime 17) hl (v3_crit_small_supply hl rhoStar_pos hρ)
    ht (by linarith [critWindowSigmaMax_gt]) (v3_crit_at_max hl hρ) hu fixed j

theorem v3_above_17_gaussian_of_window_tests {A : ℝ} (hA : 17 < A)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hρ : Tendsto (fun n => v3RhoProxy n (critP A n)) l (𝓝 1))
    (ht : V3WindowTests (critP A) l) (fixed : Bool) (x : ℝ) :
    Tendsto (fun n => v3GraphLaw fixed n (critP A n)
      (fun G => ((v3Chi G : ℝ) - v3ZCenter n (critP A n)) / v3Sigma n (critP A n) ≤ x))
      l (𝓝 (stdNormalCDF x)) :=
  v3_gaussian_of_window_tests (v3_crit_regime A) hl (v3_crit_small_supply hl one_pos hρ)
    ht (v3_crit_above hA hl hρ) fixed x

/-- The density interval in Theorem 1.6(a) implies the saddle regime. -/
theorem v3_regime_one_four {p : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, 1 ≤ p n * v3L n ∧ p n * v3L n ≤ 4) :
    V3Regime p 1 := by
  have hp : ∀ᶠ n in atTop, 1 / v3L n ≤ p n ∧ p n ≤ 1/2 := by
    filter_upwards [h, v3L_top.eventually_gt_atTop 8] with n hn hl
    have hl0 : 0 < v3L n := by linarith
    exact ⟨(div_le_iff₀ hl0).mpr hn.1, (mul_le_mul_iff_left₀ hl0).mp (by linarith [hn.2])⟩
  refine ⟨one_pos, hp, tendsto_atTop.mpr fun b => ?_⟩
  have ht := v3LL_small.const_mul b
  rw [mul_zero] at ht
  filter_upwards [h, hp, v3L_top.eventually_gt_atTop 8,
    ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/8))] with n hn hpn hl ht'
  have hl0 : 0 < v3L n := by linarith
  have hp0 := (one_div_pos.mpr hl0).trans_le hpn.1
  have hq := v3q_pos hp0 (hpn.2.trans_lt (by norm_num))
  have hq' : v3q (p n) ≤ 2*p n := by nlinarith [v3q_le_p_add_sq hp0.le hpn.2, hpn.2]
  have hh : v3L n / 8 ≤ v3H (p n) := by
    rw [v3H, div_le_div_iff₀ (by norm_num) hq]
    linarith only [hn.2, mul_le_mul_of_nonneg_right hq' hl0.le]
  rw [le_div_iff₀ (Real.log_pos (by linarith))]
  rw [← mul_div_assoc, div_lt_iff₀ hl0] at ht'
  linarith only [hh, ht']

/-- Complement of the small-supply branch throughout the critical window. -/
theorem v3_crit_Ra_zero {A : ℝ} {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n : ℕ in l, Real.sqrt n / v3L n ^ 4 <
      v3Mu n (critP A n) (v3ACut n (critP A n))) :
    Tendsto (fun n => v3RProxy n (critP A n) (v3ACut n (critP A n))) l (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((v3L_top.mono_left hl).atTop_div_const (by norm_num : (0 : ℝ) < 8)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [(v3_crit_comparison A).filter_mono hl] with n h
    exact div_nonneg (sq_nonneg _) h.1.le
  filter_upwards [hμ, (v3_crit_comparison A).filter_mono hl, (v3L_top.mono_left hl).eventually_gt_atTop 0,
    (eventually_ge_atTop 2).filter_mono hl, ((v3_crit_logT A).mono_left hl).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/8)),
    (v3LL_small.mono_left hl).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/32))]
    with n hm hc hl0 hn ht hll
  have hm' := Real.log_le_log (by positivity) hm.le
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_pow] at hm'
  push_cast at hm'
  unfold v3RProxy
  apply (Real.log_le_log_iff (div_pos (pow_pos hc.2.1 2) hc.1) (Real.exp_pos _)).mp
  simp only [Function.comp_apply, Real.log_exp, Real.log_div (pow_pos hc.2.1 2).ne' hc.1.ne',
    Real.log_pow, Nat.cast_ofNat]
  unfold v3L at *
  linarith only [hm', (div_lt_iff₀ hl0).mp ht, (div_lt_iff₀ hl0).mp hll]

/-- Exact mask formula. The ambient universe retains the cross edges
and the edges at removed vertices, except for the forced absent pairs.
Valid for a single colouring and for the union mask of a pair. -/
theorem v3_mask_formula {n a M : ℕ} {F : Finset (Finset (Fin n))}
    (hF : F ⊆ univ.powersetCard a) (B : Finset (Sym2 (Fin n))) :
    let U := edgePairs n \ (F.biUnion indepEdges ∪ B)
    let S := (graphsWithEdges n M).filter (fun G => v3Family G a = F)
    v3MaskCount S B = (U.card.choose M : ℝ) * fixedCardProb U M
      (fun T => ∀ C ∈ extraIndepEdgeFamily n a F, ¬ Disjoint T C) := by
  intro U S
  let hit := fun T => ∀ C ∈ extraIndepEdgeFamily n a F, ¬ Disjoint T C
  have hmem (G : SimpleGraph (Fin n)) :
      G ∈ S.filter (fun H => Disjoint B H.edgeFinset) ↔
        G.edgeFinset ∈ (U.powersetCard M).filter hit := by
    have hu : G.edgeFinset ⊆ U ↔ Disjoint G.edgeFinset (F.biUnion indepEdges ∪ B) := by
      refine ⟨fun h => disjoint_left.mpr fun _ he => (Finset.mem_sdiff.mp (h he)).2, ?_⟩
      intro hd e he
      exact Finset.mem_sdiff.mpr ⟨edgeFinset_subset_edgePairs G he, disjoint_left.mp hd he⟩
    simp only [S, graphsWithEdges, mem_filter, mem_univ, true_and, v3_fiber_iff hF,
      mem_powersetCard, hu, disjoint_union_right, hit, disjoint_comm (a := B)]
    tauto
  have he : ((U.powersetCard M).filter hit).card =
      (S.filter (fun G => Disjoint B G.edgeFinset)).card := by
    have hs : ∀ T ∈ (U.powersetCard M).filter hit, T ⊆ edgePairs n :=
      fun _ ht => Subset.trans (mem_powersetCard.mp (mem_filter.mp ht).1).1 Finset.sdiff_subset
    refine card_bij (fun T _ => graphOfFinset T) ?_ ?_ ?_
    · intro T ht
      rwa [hmem, edgeFinset_graphOfFinset (hs _ ht)]
    · intro T ht W hw h
      rw [← edgeFinset_graphOfFinset (hs _ ht), ← edgeFinset_graphOfFinset (hs _ hw), h]
    · intro G hg
      exact ⟨G.edgeFinset, (hmem G).mp hg, graphOfFinset_edgeFinset G⟩
  unfold v3MaskCount fixedCardProb
  rw [← he]
  by_cases hM : M ≤ U.card
  · have hp : 0 < (U.card.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM)
    field_simp
    exact_mod_cast (show ((U.powersetCard M).filter hit).card = _ from
      congrArg Finset.card (by ext T; simp [hit]))

  · have hz : U.powersetCard M = ∅ := card_eq_zero.mp (by
      rw [card_powersetCard, Nat.choose_eq_zero_of_lt (lt_of_not_ge hM)])
    simp [hz]

end ChiGnpE2E
