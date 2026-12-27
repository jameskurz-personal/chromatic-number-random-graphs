module

public import Mathlib
public import ChiGnpE2E.V3LargeSupplySaddle

/-!
# Large-Supply Tilted Saddle, Shared Fixed-Edge Center `v3ZCenter`, and Rounded Histogram

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module completes the saddle-point, center-location, and profile-construction infrastructure
for Paper 13 v3, Section 11.4 (`1 ≤ p log n ≤ 4`, `μ_a > n / L^{50}`):

1. **Sharp Two-Sided Stirling Bounds**:
   `(m + 1/2) log m - m + 1/2 ≤ log(m!) ≤ (m + 1/2) log m - m + 1` for all `m ≥ 1`.
2. **Tilted PMF Gaussian Local Limit (`tilted_gaussian_Z_and_mean`, `v3SaddleNu_mode_approx`)**:
   Using exact telescoping around the continuous mode `x_*` solving
   `log ν = q (x_* - 1/2) + log(x_* + 1/2)` and our midpoint-rule Gaussian sum bounds from
   `V3LargeSupplySaddle`, we derive:
   - `tiltedZ A₀ ν q = (1 + O(log L / H)) * r₀ * √(2π / α)`
   - `|finMean A₀ (tiltedPMF A₀ ν q) - x_*| ≤ 10 log L / √H`
   - Exponential left-tail decay `≤ exp(-40 (log L)^2)` below `i_lo = ⌊x_* - 10 √H log L⌋`
   - Central bin lower bounds `≥ 1 / (4 √H)` and exponential moment `(11)` bound `≤ 3 / 2`
   - Exact top-bin agreement `k * v3PiExtrap A₀ q s a = (1 + O(log L / √L)) * v3TProxy n p a`.
3. **Shared Fixed-Edge Center `v3ZCenter` & Potential Linearization**:
   - Step slopes of `v3SInt`, `v3UncondPot`, and `v3TiltedPot` lie in `[D - 25 L, D + 25 L]`
     throughout `[v3BandLo n p, v3BandHi n p]`.
   - Endpoint signs `v3TiltedPot n p (v3BandLo n p) ≤ 0 ≤ v3TiltedPot n p (v3BandHi n p)`,
     so `v3ZCenter n p` is the unique zero of `v3Pwl (v3TiltedPot n p)` on the band and
     `|n / k - s₀| ≤ 10 log L / L` for all `|k - v3ZCenter n p| ≤ L^{60}`.
   - Exact comparison `|(v3UncondPot n p k - T_k^2 / (2 μ)) - v3TiltedPot n p k| ≤ 1`,
     linking the unconditioned large-supply potential directly to the shared center `v3ZCenter n p`.
4. **Explicit Rounded Integer Profile & Fixed-`M` First-Moment Lower Bound**:
   - Applies `exists_v3_rounded_histogram` on `[i_lo, a]` (`≤ 3 L` bins) with `m a = ⌊k π_a⌋`,
     giving an unordered profile lower bound `≥ v3UncondPot n p k - 20 L^2` uniformly for all
     typical edge counts `|M - p C(n, 2)| ≤ √(L * p * C(n, 2))`.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace ChiGnpE2E

/-! ### Part 1: Elementary Log Inequalities & Sharp Two-Sided Stirling -/

/-- For `|t| ≤ 1 / 2`, `|Real.log (1 + t) - t| ≤ t ^ 2`. -/
theorem log_one_add_sub_abs_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ t ^ 2 := by
  have h1t_pos : 0 < 1 + t := by linarith only [(abs_le.mp ht).1]
  have hup : Real.log (1 + t) - t ≤ t ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos h1t_pos
    linarith only [h1, sq_nonneg t]
  have hlo : -(t ^ 2) ≤ Real.log (1 + t) - t := by
    rcases le_or_gt 0 t with ht0 | ht0
    · have h1 : Real.log (1 / (1 + t)) ≤ 1 / (1 + t) - 1 :=
        Real.log_le_sub_one_of_pos (one_div_pos.mpr h1t_pos)
      rw [one_div, Real.log_inv] at h1
      have h2 : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1t_pos.ne']; ring
      have h3 : t - t ^ 2 ≤ t / (1 + t) := by
        rw [le_div_iff₀ h1t_pos]
        have : (t - t ^ 2) * (1 + t) = t - t ^ 3 := by ring
        nlinarith only [this, pow_nonneg ht0 3]
      linarith only [h1, h2, h3]
    · have hnt0 : 0 ≤ -t := by linarith only [ht0]
      have hnt12 : -t ≤ 1 / 2 := by linarith only [(abs_le.mp ht).1]
      have h1 := le_log_one_sub_quad hnt0 hnt12
      rw [show 1 - -t = 1 + t by ring, neg_sq] at h1
      linarith only [h1]
  exact abs_le.mpr ⟨hlo, hup⟩

/-- For `0 ≤ t ≤ 1 / 3`, `2 * t ≤ Real.log ((1 + t) / (1 - t)) ≤ 2 * t + t ^ 3`. -/
theorem log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht13 : t ≤ 1 / 3) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) ∧ Real.log ((1 + t) / (1 - t)) ≤ 2 * t + t ^ 3 := by
  have hderiv_log : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := fun x hx => by
    have h1x : (1 + x : ℝ) ≠ 0 := by linarith only [hx.1]
    have h1mx : (1 - x : ℝ) ≠ 0 := by linarith only [hx.2]
    have h1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
      simpa using hlin.log h1x
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 / (1 - x))) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      convert hlin.log h1mx using 1; ring
    have hsub := h1.sub h2
    have hcongr : (fun y : ℝ => Real.log ((1 + y) / (1 - y))) =ᶠ[nhds x]
        fun y : ℝ => Real.log (1 + y) - Real.log (1 - y) := by
      filter_upwards [eventually_lt_nhds (show x < 1 by linarith only [hx.2]),
        eventually_gt_nhds (show -1 < x by linarith only [hx.1])] with y hy1 hy2
      exact Real.log_div (by linarith only [hy2]) (by linarith only [hy1])
    refine (hsub.congr_of_eventuallyEq hcongr).congr_deriv ?_
    have h1x2 : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [h1x2]; field_simp [h1x, h1mx]; ring
  constructor
  · let f : ℝ → ℝ := fun y => Real.log ((1 + y) / (1 - y)) - 2 * y
    have hmono : MonotoneOn f (Set.Icc 0 (1 / 3)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) ?_ ?_ ?_
      · intro x hx
        have hd := (hderiv_log x hx).sub ((hasDerivAt_id x).const_mul 2)
        exact hd.continuousAt.continuousWithinAt
      · intro x hx
        have hd := (hderiv_log x (interior_subset hx)).sub ((hasDerivAt_id x).const_mul 2)
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        have hd : HasDerivAt f (2 / (1 - x ^ 2) - 2) x := by
          have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
          exact (hderiv_log x hx').fun_sub h2
        rw [hd.deriv]
        have hden : 0 < 1 - x ^ 2 := by nlinarith only [hx'.1, hx'.2]
        have hge : 2 ≤ 2 / (1 - x ^ 2) := by
          rw [le_div_iff₀ hden]; nlinarith only [sq_nonneg x]
        linarith only [hge]
    have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht13⟩ ht0
    dsimp only [f] at h0; norm_num at h0; linarith only [h0]
  · let g : ℝ → ℝ := fun y => 2 * y + y ^ 3 - Real.log ((1 + y) / (1 - y))
    have hmono : MonotoneOn g (Set.Icc 0 (1 / 3)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) ?_ ?_ ?_
      · intro x hx
        have hd := (((hasDerivAt_id x).const_mul 2).fun_add (hasDerivAt_pow 3 x)).fun_sub (hderiv_log x hx)
        exact hd.continuousAt.continuousWithinAt
      · intro x hx
        have hx' := interior_subset hx
        have hd := (((hasDerivAt_id x).const_mul 2).fun_add (hasDerivAt_pow 3 x)).fun_sub (hderiv_log x hx')
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        have hd : HasDerivAt g (2 * 1 + (3 : ℕ) * x ^ (3 - 1) - 2 / (1 - x ^ 2)) x :=
          (((hasDerivAt_id x).const_mul 2).fun_add (hasDerivAt_pow 3 x)).fun_sub (hderiv_log x hx')
        rw [hd.deriv]
        have hden : 0 < 1 - x ^ 2 := by nlinarith only [hx'.1, hx'.2]
        have hrew : 2 * 1 + (3 : ℕ) * x ^ (3 - 1) - 2 / (1 - x ^ 2)
            = x ^ 2 * (1 - 3 * x ^ 2) / (1 - x ^ 2) := by
          norm_num; field_simp [hden.ne']; ring
        rw [hrew]
        refine div_nonneg (mul_nonneg (sq_nonneg x) ?_) hden.le
        nlinarith only [hx'.1, hx'.2]
    have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht13⟩ ht0
    dsimp only [g] at h0; norm_num at h0; linarith only [h0]

/-- **Sharp Two-Sided Stirling Bound (Zero Integrals, Elementary Induction):**
For every `m ≥ 1`,
`((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) + 1 / 2 ≤ Real.log (m.factorial : ℝ)`
and
`Real.log (m.factorial : ℝ) ≤ ((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) + 1`. -/
theorem v3_log_factorial_stirling {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) + 1 / 2 ≤ Real.log (m.factorial : ℝ)
      ∧ Real.log (m.factorial : ℝ) ≤ ((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) + 1 := by
  let g : ℕ → ℝ := fun k => Real.log (k.factorial : ℝ) - (((k : ℝ) + 1 / 2) * Real.log (k : ℝ) - (k : ℝ))
  have hg1 : g 1 = 1 := by simp [g]
  have hstep : ∀ k : ℕ, 1 ≤ k →
      -(1 / (2 * (k : ℝ)) - 1 / (2 * ((k + 1 : ℕ) : ℝ))) ≤ g (k + 1) - g k ∧ g (k + 1) - g k ≤ 0 := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hdiff_eq : g (k + 1) - g k = 1 - ((k : ℝ) + 1 / 2) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      dsimp only [g]
      rw [Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul hk1_pos.ne' (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne',
        Real.log_div hk1_pos.ne' hk_pos.ne']
      push_cast; ring
    set t : ℝ := 1 / (2 * (k : ℝ) + 1)
    have ht0 : 0 ≤ t := by dsimp only [t]; positivity
    have ht13 : t ≤ 1 / 3 := by
      dsimp only [t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith only [this]
    have hrat_eq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = (1 + t) / (1 - t) := by
      dsimp only [t]; push_cast
      have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk_pos.ne', h1]; ring
    have hmul_t : ((k : ℝ) + 1 / 2) * (2 * t) = 1 := by
      dsimp only [t]; have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h1]
    have hmul_t3 : ((k : ℝ) + 1 / 2) * t ^ 3 = t ^ 2 / 2 := by
      dsimp only [t]; have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h1]
    have htb := log_one_add_div_one_sub_bounds ht0 ht13
    rw [← hrat_eq] at htb
    have hlo_m : 1 ≤ ((k : ℝ) + 1 / 2) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      have := mul_le_mul_of_nonneg_left htb.1 (show 0 ≤ (k : ℝ) + 1 / 2 by positivity)
      linarith only [this, hmul_t]
    have hhi_m : ((k : ℝ) + 1 / 2) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 + t ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_left htb.2 (show 0 ≤ (k : ℝ) + 1 / 2 by positivity)
      have hrew : ((k : ℝ) + 1 / 2) * (2 * t + t ^ 3) = ((k : ℝ) + 1 / 2) * (2 * t) + ((k : ℝ) + 1 / 2) * t ^ 3 := by ring
      linarith only [this, hrew, hmul_t, hmul_t3]
    have ht2_le : t ^ 2 / 2 ≤ 1 / (2 * (k : ℝ)) - 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
      have h1 : 1 / (2 * (k : ℝ)) - 1 / (2 * ((k + 1 : ℕ) : ℝ)) = 1 / (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk_pos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]; ring
      rw [h1]
      dsimp only [t]
      rw [div_pow, one_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith only [hk_pos]
    rw [hdiff_eq]
    exact ⟨by linarith only [hhi_m, ht2_le], by linarith only [hlo_m]⟩
  have hind : ∀ k : ℕ, 1 ≤ k → 1 / 2 ≤ g k - 1 / (2 * (k : ℝ)) ∧ g k ≤ 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [hg1]; norm_num
    | succ r hr ih =>
      have hs := hstep r hr
      exact ⟨by linarith only [ih.1, hs.1], by linarith only [ih.2, hs.2]⟩
  have hm_res := hind m hm
  have hinv_pos : 0 ≤ 1 / (2 * (m : ℝ)) := by positivity
  dsimp only [g] at hm_res
  exact ⟨by linarith only [hm_res.1, hinv_pos], by linarith only [hm_res.2]⟩

/-! ### Part 2: Exact Log-Ratio Telescoping & Tilted PMF Gaussian Local Limit -/

/-- Exact 1-step log-ratio of `tiltedWeight ν q`:
`log(w(j + 1)) - log(w(j)) = log ν - q * j - log(j + 1)`. -/
theorem v3_log_tiltedWeight_step {ν : ℝ} (hν : 0 < ν) (q : ℝ) (j : ℕ) :
    Real.log (tiltedWeight ν q (j + 1)) - Real.log (tiltedWeight ν q j)
      = Real.log ν - q * (j : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) := by
  unfold tiltedWeight
  have h1 : 0 < ν ^ (j + 1) / ((j + 1).factorial : ℝ) := by positivity
  have h2 : 0 < ν ^ j / (j.factorial : ℝ) := by positivity
  rw [Real.log_mul h1.ne' (Real.exp_pos _).ne', Real.log_mul h2.ne' (Real.exp_pos _).ne',
    Real.log_div (pow_ne_zero _ hν.ne') (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
    Real.log_div (pow_ne_zero _ hν.ne') (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
    Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp,
    Nat.factorial_succ, Nat.cast_mul,
    Real.log_mul (by positivity : ((j + 1 : ℕ) : ℝ) ≠ 0) (Nat.cast_pos.mpr (Nat.factorial_pos j)).ne']
  have hch : (((j + 1).choose 2 : ℕ) : ℝ) = (j.choose 2 : ℝ) + (j : ℝ) := by
    have hnat : (j + 1).choose 2 = j.choose 2 + j := by rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    exact_mod_cast hnat
  rw [hch]; push_cast; ring

/-- **Exact Quadratic Telescoping Bound for `log(tiltedWeight ν q i)` Around Continuous Mode `x_*`:**
If `Real.log ν = q * (x_* - 1 / 2) + Real.log (x_* + 1 / 2)` with `10 ≤ x_*` and `0 < q`,
then setting `α := q + 1 / (x_* + 1 / 2)` and `i_* := Nat.floor x_*`, for every `i : ℕ` with
`|(i : ℝ) - x_*| ≤ (x_* + 1 / 2) / 4`:
`|(log w(i) - log w(i_*)) + (α / 2) * ((i - x_*)^2 - (i_* - x_*)^2)| ≤ (|i - x_*| + 1)^3 / (x_* + 1/2)^2`. -/
theorem log_tiltedWeight_ratio_quad_approx {ν q xstar : ℝ} (hν : 0 < ν) (_hq : 0 < q)
    (hx : 10 ≤ xstar) (hmode : Real.log ν = q * (xstar - 1 / 2) + Real.log (xstar + 1 / 2))
    (i : ℕ) (hi : |(i : ℝ) - xstar| ≤ (xstar + 1 / 2) / 4) :
    let α := q + 1 / (xstar + 1 / 2)
    let istar := Nat.floor xstar
    |(Real.log (tiltedWeight ν q i) - Real.log (tiltedWeight ν q istar))
        + (α / 2) * (((i : ℝ) - xstar) ^ 2 - ((istar : ℝ) - xstar) ^ 2)|
      ≤ (|(i : ℝ) - xstar| + 1) ^ 3 / (xstar + 1 / 2) ^ 2 := by
  intro α istar
  have hx_pos : 0 < xstar + 1 / 2 := by linarith only [hx]
  have histar_le : (istar : ℝ) ≤ xstar := Nat.floor_le (by linarith only [hx])
  have histar_gt : xstar - 1 < (istar : ℝ) := by linarith only [Nat.lt_floor_add_one xstar]
  -- 1-step error bound for any `j : ℕ` with `|(j : ℝ) + 1/2 - xstar| ≤ (xstar + 1/2) / 2`:
  have h1step : ∀ j : ℕ, |(j : ℝ) + 1 / 2 - xstar| ≤ (xstar + 1 / 2) / 2 →
      |(Real.log (tiltedWeight ν q (j + 1)) - Real.log (tiltedWeight ν q j))
          + (α / 2) * ((((j + 1 : ℕ) : ℝ) - xstar) ^ 2 - ((j : ℝ) - xstar) ^ 2)|
        ≤ ((j : ℝ) + 1 / 2 - xstar) ^ 2 / (xstar + 1 / 2) ^ 2 := by
    intro j hj
    set δ := (j : ℝ) + 1 / 2 - xstar
    set t := δ / (xstar + 1 / 2)
    have ht_le : |t| ≤ 1 / 2 := by
      dsimp only [t]; rw [abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos]; linarith only [hj]
    have h1t_eq : 1 + t = ((j + 1 : ℕ) : ℝ) / (xstar + 1 / 2) := by
      dsimp only [t, δ]; push_cast; field_simp [hx_pos.ne']; ring
    have hlog_eq : Real.log (xstar + 1 / 2) - Real.log ((j + 1 : ℕ) : ℝ) = -Real.log (1 + t) := by
      rw [h1t_eq, Real.log_div (by positivity) hx_pos.ne']; ring
    have hstep_eq :
        (Real.log (tiltedWeight ν q (j + 1)) - Real.log (tiltedWeight ν q j))
          + (α / 2) * ((((j + 1 : ℕ) : ℝ) - xstar) ^ 2 - ((j : ℝ) - xstar) ^ 2)
          = -(Real.log (1 + t) - t) := by
      rw [v3_log_tiltedWeight_step hν q j, hmode]
      have hsub : q * (xstar - 1 / 2) + Real.log (xstar + 1 / 2) - q * (j : ℝ) - Real.log ((j + 1 : ℕ) : ℝ)
          = -q * δ + (Real.log (xstar + 1 / 2) - Real.log ((j + 1 : ℕ) : ℝ)) := by dsimp only [δ]; ring
      rw [hsub, hlog_eq]
      dsimp only [α, t, δ]; push_cast; field_simp [hx_pos.ne']; ring
    rw [hstep_eq, abs_neg]
    have hbd := log_one_add_sub_abs_le ht_le
    dsimp only [t] at hbd; rwa [div_pow] at hbd
  -- Helper: telescope over `Finset.Ico a b` for `a ≤ b`:
  have htelesc : ∀ a b : ℕ, a ≤ b →
      (∀ j, a ≤ j → j < b → |(j : ℝ) + 1 / 2 - xstar| ≤ (xstar + 1 / 2) / 2) →
      ∀ M : ℝ, (∀ j, a ≤ j → j < b → |(j : ℝ) + 1 / 2 - xstar| ≤ M) →
      |(Real.log (tiltedWeight ν q b) - Real.log (tiltedWeight ν q a))
          + (α / 2) * (((b : ℝ) - xstar) ^ 2 - ((a : ℝ) - xstar) ^ 2)|
        ≤ ((b - a : ℕ) : ℝ) * (M ^ 2 / (xstar + 1 / 2) ^ 2) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _ _ _; simp
    | succ m hm ih =>
      intro hmid M hM
      have hih := ih (fun j hj1 hj2 => hmid j hj1 (Nat.lt_succ_of_lt hj2)) M
        (fun j hj1 hj2 => hM j hj1 (Nat.lt_succ_of_lt hj2))
      have hlast := h1step m (hmid m hm (Nat.lt_succ_self m))
      have hm_sq : ((m : ℝ) + 1 / 2 - xstar) ^ 2 ≤ M ^ 2 := by
        have h1 := hM m hm (Nat.lt_succ_self m)
        have hM0 : 0 ≤ M := le_trans (abs_nonneg _) h1
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hlast_M :
          |(Real.log (tiltedWeight ν q (m + 1)) - Real.log (tiltedWeight ν q m))
              + (α / 2) * ((((m + 1 : ℕ) : ℝ) - xstar) ^ 2 - ((m : ℝ) - xstar) ^ 2)|
            ≤ M ^ 2 / (xstar + 1 / 2) ^ 2 :=
        hlast.trans (div_le_div_of_nonneg_right hm_sq (sq_nonneg _))
      have hsplit :
          (Real.log (tiltedWeight ν q (m + 1)) - Real.log (tiltedWeight ν q a))
              + (α / 2) * ((((m + 1 : ℕ) : ℝ) - xstar) ^ 2 - ((a : ℝ) - xstar) ^ 2)
            = ((Real.log (tiltedWeight ν q m) - Real.log (tiltedWeight ν q a))
                + (α / 2) * (((m : ℝ) - xstar) ^ 2 - ((a : ℝ) - xstar) ^ 2))
              + ((Real.log (tiltedWeight ν q (m + 1)) - Real.log (tiltedWeight ν q m))
                + (α / 2) * ((((m + 1 : ℕ) : ℝ) - xstar) ^ 2 - ((m : ℝ) - xstar) ^ 2)) := by ring
      rw [hsplit]
      have htri := abs_add_le
        ((Real.log (tiltedWeight ν q m) - Real.log (tiltedWeight ν q a))
          + (α / 2) * (((m : ℝ) - xstar) ^ 2 - ((a : ℝ) - xstar) ^ 2))
        ((Real.log (tiltedWeight ν q (m + 1)) - Real.log (tiltedWeight ν q m))
          + (α / 2) * ((((m + 1 : ℕ) : ℝ) - xstar) ^ 2 - ((m : ℝ) - xstar) ^ 2))
      have hsub_succ : ((m + 1 - a : ℕ) : ℝ) = ((m - a : ℕ) : ℝ) + 1 := by
        have : m + 1 - a = (m - a) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hsub_succ]
      linarith only [htri, hih, hlast_M]
  set M : ℝ := |(i : ℝ) - xstar| + 1
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hM_le_half : M ≤ (xstar + 1 / 2) / 2 := by dsimp only [M]; linarith only [hi, hx]
  rcases le_or_gt istar i with hle | hlt
  · have hbound := htelesc istar i hle
      (fun j hj1 hj2 => by
        have hj_lo : (istar : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have hj_hi : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hj2
        push_cast at hj_hi
        have habs : |(j : ℝ) + 1 / 2 - xstar| ≤ M := by
          rw [abs_le]; constructor
          · linarith only [hj_lo, histar_gt, abs_nonneg ((i : ℝ) - xstar)]
          · linarith only [hj_hi, (abs_le.mp hi).2, le_abs_self ((i : ℝ) - xstar)]
        exact habs.trans hM_le_half)
      M
      (fun j hj1 hj2 => by
        have hj_lo : (istar : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have hj_hi : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hj2
        push_cast at hj_hi
        rw [abs_le]; constructor
        · linarith only [hj_lo, histar_gt, abs_nonneg ((i : ℝ) - xstar)]
        · linarith only [hj_hi, le_abs_self ((i : ℝ) - xstar)])
    have hlen : ((i - istar : ℕ) : ℝ) ≤ M := by
      rw [Nat.cast_sub hle]; dsimp only [M]; linarith only [histar_gt, le_abs_self ((i : ℝ) - xstar)]
    calc _ ≤ ((i - istar : ℕ) : ℝ) * (M ^ 2 / (xstar + 1 / 2) ^ 2) := hbound
      _ ≤ M * (M ^ 2 / (xstar + 1 / 2) ^ 2) := mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = M ^ 3 / (xstar + 1 / 2) ^ 2 := by ring
  · have hbound := htelesc i istar hlt.le
      (fun j hj1 hj2 => by
        have hj_lo : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have hj_hi : ((j + 1 : ℕ) : ℝ) ≤ (istar : ℝ) := by exact_mod_cast hj2
        push_cast at hj_hi
        have habs : |(j : ℝ) + 1 / 2 - xstar| ≤ M := by
          rw [abs_le]; constructor
          · linarith only [hj_lo, neg_le_abs ((i : ℝ) - xstar)]
          · linarith only [hj_hi, histar_le, abs_nonneg ((i : ℝ) - xstar)]
        exact habs.trans hM_le_half)
      M
      (fun j hj1 hj2 => by
        have hj_lo : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have hj_hi : ((j + 1 : ℕ) : ℝ) ≤ (istar : ℝ) := by exact_mod_cast hj2
        push_cast at hj_hi
        rw [abs_le]; constructor
        · linarith only [hj_lo, neg_le_abs ((i : ℝ) - xstar)]
        · linarith only [hj_hi, histar_le, abs_nonneg ((i : ℝ) - xstar)])
    have hneg_eq :
        (Real.log (tiltedWeight ν q i) - Real.log (tiltedWeight ν q istar))
            + (α / 2) * (((i : ℝ) - xstar) ^ 2 - ((istar : ℝ) - xstar) ^ 2)
          = -((Real.log (tiltedWeight ν q istar) - Real.log (tiltedWeight ν q i))
            + (α / 2) * (((istar : ℝ) - xstar) ^ 2 - ((i : ℝ) - xstar) ^ 2)) := by ring
    rw [hneg_eq, abs_neg]
    have hlen : ((istar - i : ℕ) : ℝ) ≤ M := by
      rw [Nat.cast_sub hlt.le]; dsimp only [M]; linarith only [histar_le, neg_le_abs ((i : ℝ) - xstar)]
    calc _ ≤ ((istar - i : ℕ) : ℝ) * (M ^ 2 / (xstar + 1 / 2) ^ 2) := hbound
      _ ≤ M * (M ^ 2 / (xstar + 1 / 2) ^ 2) := mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = M ^ 3 / (xstar + 1 / 2) ^ 2 := by ring

/-- Monotonicity of `tiltedWeight ν q` outside the mode `x_*`:
- for `j₁ ≤ j₂` with `x_* ≤ j₁`, `tiltedWeight ν q j₂ ≤ tiltedWeight ν q j₁`;
- for `j₁ ≤ j₂` with `j₂ ≤ x_*`, `tiltedWeight ν q j₁ ≤ tiltedWeight ν q j₂`. -/
theorem tiltedWeight_antitone_right {ν q xstar : ℝ} (hν : 0 < ν) (hq : 0 < q)
    (hx : 1 ≤ xstar) (hmode : Real.log ν = q * (xstar - 1 / 2) + Real.log (xstar + 1 / 2))
    {j₁ j₂ : ℕ} (h1 : xstar ≤ (j₁ : ℝ)) (hle : j₁ ≤ j₂) :
    tiltedWeight ν q j₂ ≤ tiltedWeight ν q j₁ := by
  induction j₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ?_ ih
    have hm_ge : xstar ≤ (m : ℝ) := le_trans h1 (by exact_mod_cast hm)
    have hlog_step : Real.log (tiltedWeight ν q (m + 1)) - Real.log (tiltedWeight ν q m) ≤ 0 := by
      rw [v3_log_tiltedWeight_step hν q m, hmode]
      have hlog_le : Real.log (xstar + 1 / 2) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by linarith only [hx]) (by push_cast; linarith only [hm_ge])
      nlinarith only [hq, hm_ge, hlog_le]
    have hpos1 := tiltedWeight_pos hν q (m + 1)
    have hpos2 := tiltedWeight_pos hν q m
    rw [← Real.exp_log hpos1, ← Real.exp_log hpos2]
    exact Real.exp_le_exp.mpr (by linarith only [hlog_step])

theorem tiltedWeight_monotone_left {ν q xstar : ℝ} (hν : 0 < ν) (hq : 0 < q)
    (_hx : 1 ≤ xstar) (hmode : Real.log ν = q * (xstar - 1 / 2) + Real.log (xstar + 1 / 2))
    {j₁ j₂ : ℕ} (h2 : (j₂ : ℝ) ≤ xstar) (hle : j₁ ≤ j₂) :
    tiltedWeight ν q j₁ ≤ tiltedWeight ν q j₂ := by
  induction j₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ xstar := h2
    have hm_le : (m : ℝ) ≤ xstar := by push_cast at hm1_le; linarith only [hm1_le]
    refine (ih hm_le).trans ?_
    have hlog_step : 0 ≤ Real.log (tiltedWeight ν q (m + 1)) - Real.log (tiltedWeight ν q m) := by
      rw [v3_log_tiltedWeight_step hν q m, hmode]
      have hlog_ge : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (xstar + 1 / 2) :=
        Real.log_le_log (by positivity) (by push_cast at hm1_le ⊢; linarith only [hm1_le])
      push_cast at hm1_le
      nlinarith only [hq, hm1_le, hlog_ge]
    have hpos1 := tiltedWeight_pos hν q m
    have hpos2 := tiltedWeight_pos hν q (m + 1)
    rw [← Real.exp_log hpos1, ← Real.exp_log hpos2]
    exact Real.exp_le_exp.mpr (by linarith only [hlog_step])

set_option maxHeartbeats 800000 in
/-- **Master Tilted PMF Gaussian Local Limit Theorem (Large-Supply Regime):**
For any `hb : V3LargeSupplyBounds n p`, cap `A₀ ∈ {a - 1, a}`, `ν > 0`, and continuous mode `x_*`
solving `Real.log ν = q * (x_* - 1/2) + Real.log (x_* + 1/2)` with `|x_* - s₀| ≤ 10`:
setting `α := q + 1 / (x_* + 1/2)`, `i_* := Nat.floor x_*`,
`r₀ := tiltedWeight ν q i_* * Real.exp ((α / 2) * ((i_* : ℝ) - x_*) ^ 2)`,
and `i_lo := Nat.floor (x_* - 10 * Real.sqrt H * Real.log L)`:
1. `|tiltedZ A₀ ν q / (r₀ * Real.sqrt (2 * Real.pi / α)) - 1| ≤ 50 * Real.log L / H`;
2. `|finMean A₀ (tiltedPMF A₀ ν q) - x_*| ≤ 10 * Real.log L / Real.sqrt H`;
3. `∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo A₀, tiltedPMF A₀ ν q j ≤ Real.exp (-40 * (Real.log L) ^ 2)`;
4. `∀ j ≤ A₀, |(j : ℝ) - x_*| ≤ 2 → 1 / (4 * Real.sqrt H) ≤ tiltedPMF A₀ ν q j`;
5. `∑ j ∈ Finset.range (A₀ + 1), tiltedPMF A₀ ν q j * Real.exp (20 * q * |(j : ℝ) - x_*|) ≤ 3 / 2`. -/
theorem tilted_gaussian_Z_and_mean {n A₀ : ℕ} {p ν xstar : ℝ}
    (hb : V3LargeSupplyBounds n p)
    (hA₀_lo : v3ACut n p - 1 ≤ A₀) (hA₀_hi : A₀ ≤ v3ACut n p)
    (hν : 0 < ν) (hx_close : |xstar - v3S0 n p| ≤ 10)
    (hmode : Real.log ν = v3q p * (xstar - 1 / 2) + Real.log (xstar + 1 / 2)) :
    let L := v3L n
    let q := v3q p
    let H := v3H p
    let α := q + 1 / (xstar + 1 / 2)
    let istar := Nat.floor xstar
    let r₀ := tiltedWeight ν q istar * Real.exp ((α / 2) * ((istar : ℝ) - xstar) ^ 2)
    let i_lo := Nat.floor (xstar - 10 * Real.sqrt H * Real.log L)
    |tiltedZ A₀ ν q / (r₀ * Real.sqrt (2 * Real.pi / α)) - 1| ≤ 50 * Real.log L / H
      ∧ |finMean A₀ (tiltedPMF A₀ ν q) - xstar| ≤ 16 * Real.log L / Real.sqrt H
      ∧ (∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo A₀, tiltedPMF A₀ ν q j)
          ≤ Real.exp (-40 * (Real.log L) ^ 2)
      ∧ (∀ j ≤ A₀, |(j : ℝ) - xstar| ≤ 2 → 1 / (4 * Real.sqrt H) ≤ tiltedPMF A₀ ν q j)
      ∧ (∑ j ∈ Finset.range (A₀ + 1), tiltedPMF A₀ ν q j * Real.exp (20 * q * |(j : ℝ) - xstar|))
          ≤ 3 / 2 := by
  intro L q H α istar r₀ i_lo
  have hL : (10 ^ 6 : ℝ) ≤ L := hb.L_ge
  have hL_pos : 0 < L := by linarith only [hL]
  have hlogL_le : Real.log L ≤ L / 500 := log_le_div_500 hL
  have hlogL_ge : 10 ≤ Real.log L := by
    have h1 : Real.exp 10 ≤ (10 ^ 6 : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h10]; have := pow_le_pow_left₀ (Real.exp_pos 1).le he3 10; norm_num at this ⊢; linarith
    calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 10) (h1.trans hL)
  have hlogL_pos : 0 < Real.log L := by linarith only [hlogL_ge]
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hb.q_lo
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hb.H_lo
  have hH_lo : L / (401 / 100 : ℝ) ≤ H := hb.H_lo
  have hH_hi : H ≤ L := hb.H_hi
  have hH_mul_q : H * q = 1 := by dsimp only [H, q, v3H]; exact one_div_mul_cancel hq_pos.ne'
  have hH_ge : (240000 : ℝ) ≤ H := by linarith only [hH_lo, hL]
  have hsqrtH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  have hsqrtH_ge : (480 : ℝ) ≤ Real.sqrt H := by
    rw [show (480 : ℝ) = Real.sqrt 230400 by rw [show (230400 : ℝ) = 480 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith only [hH_ge])
  have hsqrtH_le : Real.sqrt H ≤ Real.sqrt L := Real.sqrt_le_sqrt hH_hi
  -- Sharp fourth-root log bound `Real.log L ≤ (1 / 2) * L^(1/4)` (valid for all `L ≥ 10^6`):
  have hlogL_le_4th : Real.log L ≤ (1 / 2 : ℝ) * Real.sqrt (Real.sqrt L) := by
    set w := Real.sqrt (Real.sqrt L)
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL_pos)
    have hw4 : w ^ 4 = L := by
      have h1 : w ^ 2 = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg L)
      have h2 : (w ^ 2) ^ 2 = L := by rw [h1]; exact Real.sq_sqrt hL_pos.le
      linarith only [h2, show (w ^ 2) ^ 2 = w ^ 4 by ring]
    have hw_ge : (31 : ℝ) ≤ w := by
      by_contra hlt; push Not at hlt
      have hpow : w ^ 4 ≤ 31 ^ 4 := pow_le_pow_left₀ hw_pos.le hlt.le 4
      rw [hw4] at hpow; norm_num at hpow; linarith only [hpow, hL]
    have hlog_div : Real.log L = Real.log (10 ^ 6 : ℝ) + 4 * Real.log (w / Real.sqrt 1000) := by
      have h1000 : Real.sqrt 1000 ^ 4 = (10 ^ 6 : ℝ) := by
        have h1 : Real.sqrt 1000 ^ 2 = 1000 := Real.sq_sqrt (by norm_num)
        have h2 : (Real.sqrt 1000 ^ 2) ^ 2 = (10 ^ 6 : ℝ) := by rw [h1]; norm_num
        linarith only [h2, show (Real.sqrt 1000 ^ 2) ^ 2 = Real.sqrt 1000 ^ 4 by ring]
      have hL_eq : L = (10 ^ 6 : ℝ) * (w / Real.sqrt 1000) ^ 4 := by
        rw [div_pow, h1000, hw4]; field_simp
      conv_lhs => rw [hL_eq]
      rw [Real.log_mul (by norm_num) (pow_ne_zero 4 (div_pos hw_pos (Real.sqrt_pos.mpr (by norm_num))).ne'), Real.log_pow]
      norm_num
    have hlog106 : Real.log (10 ^ 6 : ℝ) ≤ 14 := by
      have h1 : (10 ^ 6 : ℝ) ≤ Real.exp 14 := by
        have he27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h14 : Real.exp 14 = (Real.exp 1) ^ 14 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h14]
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) he27 14
        norm_num at this ⊢; linarith
      calc Real.log (10 ^ 6 : ℝ) ≤ Real.log (Real.exp 14) := Real.log_le_log (by norm_num) h1
        _ = 14 := Real.log_exp 14
    have hlog_w : Real.log (w / Real.sqrt 1000) ≤ w / Real.sqrt 1000 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hw_pos (Real.sqrt_pos.mpr (by norm_num)))
    have hs1000 : (31 : ℝ) ≤ Real.sqrt 1000 := by
      rw [show (31 : ℝ) = Real.sqrt 961 by rw [show (961 : ℝ) = 31 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h4w : 4 * (w / Real.sqrt 1000) ≤ (4 / 31 : ℝ) * w := by
      have h1 : w / Real.sqrt 1000 ≤ w / 31 := div_le_div_of_nonneg_left hw_pos.le (by norm_num) hs1000
      linarith only [h1]
    have h4logw : 4 * Real.log (w / Real.sqrt 1000) ≤ 4 * (w / Real.sqrt 1000) - 4 := by
      linarith only [hlog_w]
    change Real.log L ≤ (1 / 2 : ℝ) * w
    calc Real.log L = Real.log (10 ^ 6 : ℝ) + 4 * Real.log (w / Real.sqrt 1000) := hlog_div
      _ ≤ 14 + (4 * (w / Real.sqrt 1000) - 4) := add_le_add hlog106 h4logw
      _ ≤ 14 + ((4 / 31 : ℝ) * w - 4) := by linarith only [h4w]
      _ ≤ (1 / 2 : ℝ) * w := by linarith only [hw_ge]
  have hlogL_le_sqrtH_clean : Real.log L ≤ Real.sqrt H / 10 := by
    have hs1 : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have hs2 : 0 < Real.sqrt (Real.sqrt L) := Real.sqrt_pos.mpr hs1
    set w := Real.sqrt (Real.sqrt L)
    have hw_ge : (31 : ℝ) ≤ w := by
      have hw4 : w ^ 4 = L := by
        have h1 : w ^ 2 = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg L)
        have h2 : (w ^ 2) ^ 2 = L := by rw [h1]; exact Real.sq_sqrt hL_pos.le
        linarith only [h2, show (w ^ 2) ^ 2 = w ^ 4 by ring]
      by_contra hlt; push Not at hlt
      have hpow : w ^ 4 ≤ 31 ^ 4 := pow_le_pow_left₀ hs2.le hlt.le 4
      rw [hw4] at hpow; norm_num at hpow; linarith only [hpow, hL]
    have hsq : (5 * w) ^ 2 ≤ H := by
      have hw4 : w ^ 4 = L := by
        have h1 : w ^ 2 = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg L)
        have h2 : (w ^ 2) ^ 2 = L := by rw [h1]; exact Real.sq_sqrt hL_pos.le
        linarith only [h2, show (w ^ 2) ^ 2 = w ^ 4 by ring]
      have hw2 : (961 : ℝ) ≤ w ^ 2 := by nlinarith only [hw_ge]
      have h1 : (101 : ℝ) * w ^ 2 ≤ w ^ 4 := by nlinarith only [hw2, sq_nonneg w]
      rw [hw4] at h1
      have h2 : (5 * w) ^ 2 = 25 * w ^ 2 := by ring
      have h3 : (25 : ℝ) * w ^ 2 ≤ L / (401 / 100 : ℝ) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith only [h1]
      linarith only [h2, h3, hH_lo]
    have h5w : 5 * w ≤ Real.sqrt H := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 5 * w)]; exact Real.sqrt_le_sqrt hsq
    linarith only [hlogL_le_4th, h5w]
  -- Parameter bounds on `xstar` and `α`:
  have hs0_lo : L ^ 2 / 3 ≤ v3S0 n p := hb.s0_range_lo
  have hs0_hi : v3S0 n p ≤ 2 * L ^ 2 := hb.s0_range_hi
  have hx_lo : L ^ 2 / 4 ≤ xstar := by
    have h1 : L ^ 2 / 12 ≥ 10 := by nlinarith only [hL]
    linarith only [(abs_le.mp hx_close).1, hs0_lo, h1]
  have hx_hi : xstar ≤ 3 * L ^ 2 := by
    have h1 : (10 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
    linarith only [(abs_le.mp hx_close).2, hs0_hi, h1]
  have hx10 : 10 ≤ xstar := by nlinarith only [hx_lo, hL]
  have hx_half_pos : 0 < xstar + 1 / 2 := by linarith only [hx10]
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_ge : q ≤ α := by dsimp only [α]; linarith only [one_div_pos.mpr hx_half_pos]
  have hα_le : α ≤ (101 / 100 : ℝ) * q := by
    dsimp only [α]
    have h1 : 1 / (xstar + 1 / 2) ≤ (1 / 100 : ℝ) * q := by
      rw [div_le_iff₀ hx_half_pos]
      have h2 : (1 / 100 : ℝ) * (1 / L) * (L ^ 2 / 4) ≤ (1 / 100 : ℝ) * q * (xstar + 1 / 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hb.q_lo (by norm_num)) (by linarith only [hx_lo]) (by positivity) (by positivity)
      have h3 : (1 / 100 : ℝ) * (1 / L) * (L ^ 2 / 4) = L / 400 := by field_simp [hL_pos.ne']; ring
      linarith only [h2, h3, hL]
    linarith only [h1]
  -- Window `R := 10 * √H * log L`, `[i_lo, i_hi]` inside `[0, A₀]`:
  set R : ℝ := 10 * Real.sqrt H * Real.log L
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR_le_H : R ≤ H := by
    dsimp only [R]
    have h1 : 10 * Real.sqrt H * (Real.sqrt H / 10) = H := by
      have := Real.mul_self_sqrt hH_pos.le; nlinarith only [this]
    nlinarith only [hlogL_le_sqrtH_clean, hsqrtH_pos, h1]
  set i_hi : ℕ := Nat.ceil (xstar + R)
  have hi_hi_le_A0 : i_hi ≤ A₀ := by
    have h1 : xstar + R + 1 ≤ (A₀ : ℝ) := by
      have ha_lo := hb.a_lo
      have hA0_r : (v3ACut n p : ℝ) - 1 ≤ (A₀ : ℝ) := by
        have h1000 : 1 ≤ v3ACut n p := by have := hb.a_nat_lo; omega
        have hcast : ((v3ACut n p - 1 : ℕ) : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_lo
        rw [Nat.cast_sub h1000, Nat.cast_one] at hcast; exact hcast
      linarith only [ha_lo, hA0_r, (abs_le.mp hx_close).2, hR_le_H, hH_ge]
    have h2 : (i_hi : ℝ) < (A₀ : ℝ) + 1 := by
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ xstar + R by linarith only [hx10, hR_pos])
      linarith only [hceil, h1]
    have h3 : i_hi < A₀ + 1 := by exact_mod_cast (show (i_hi : ℝ) < ((A₀ + 1 : ℕ) : ℝ) by push_cast; exact h2)
    omega
  have hx_sub_R_ge1 : (1 : ℝ) ≤ xstar - R := by
    have : L ^ 2 / 4 - L ≥ 1 := by nlinarith only [hL]
    linarith only [hx_lo, hR_le_H, hH_hi, this]
  have hi_lo_le_hi : i_lo ≤ i_hi := by
    have h1 : (i_lo : ℝ) ≤ xstar - R := Nat.floor_le (by linarith only [hx_sub_R_ge1])
    have h2 : xstar + R ≤ (i_hi : ℝ) := Nat.le_ceil _
    have h3 : (i_lo : ℝ) ≤ (i_hi : ℝ) := by linarith only [h1, h2, hR_pos]
    exact_mod_cast h3
  have hi_lo_pos : 1 ≤ i_lo := by
    exact Nat.le_floor (by simpa only [Nat.cast_one] using hx_sub_R_ge1)
  -- Key properties of `[i_lo, i_hi]`:
  have hwin_lo : (i_lo : ℝ) - 1 / 2 ≤ xstar - R := by
    have := Nat.floor_le (show 0 ≤ xstar - R by linarith only [hx_sub_R_ge1])
    linarith only [this]
  have hwin_hi : xstar + R ≤ (i_hi : ℝ) + 1 / 2 := by
    have := Nat.le_ceil (xstar + R); linarith only [this]
  have hwin_card : ((Finset.Icc i_lo i_hi).card : ℝ) ≤ 2 * R + 3 := by
    have h1 : (Finset.Icc i_lo i_hi).card = i_hi + 1 - i_lo := Nat.card_Icc i_lo i_hi
    have h2 : (i_lo : ℝ) > xstar - R - 1 := by linarith only [Nat.lt_floor_add_one (xstar - R)]
    have h3 : (i_hi : ℝ) < xstar + R + 1 := Nat.ceil_lt_add_one (by linarith only [hx10, hR_pos])
    rw [h1, Nat.cast_sub (by omega : i_lo ≤ i_hi + 1)]; push_cast; linarith only [h2, h3]
  -- Sharp pointwise Gaussian error inside `[i_lo, i_hi]`: `≤ 2500 * H^(3/2) / (L^3 * L^(1/4))` (and `≤ 200 / L`):
  have hr0_pos : 0 < r₀ := mul_pos (tiltedWeight_pos hν q istar) (Real.exp_pos _)
  set ε_win : ℝ := 2500 * (H * Real.sqrt H) / (L ^ 3 * Real.sqrt (Real.sqrt L))
  have hε_win_pos : 0 < ε_win := by dsimp only [ε_win]; positivity
  have hε_win_le_L : ε_win ≤ 200 / L := by
    dsimp only [ε_win]
    set w := Real.sqrt (Real.sqrt L)
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL_pos)
    have hw4 : w ^ 4 = L := by
      have h1 : w ^ 2 = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg L)
      have h2 : (w ^ 2) ^ 2 = L := by rw [h1]; exact Real.sq_sqrt hL_pos.le
      linarith only [h2, show (w ^ 2) ^ 2 = w ^ 4 by ring]
    have hw_ge : (31 : ℝ) ≤ w := by
      by_contra hlt; push Not at hlt
      have hpow : w ^ 4 ≤ 31 ^ 4 := pow_le_pow_left₀ hw_pos.le hlt.le 4
      rw [hw4] at hpow; norm_num at hpow; linarith only [hpow, hL]
    rw [div_le_div_iff₀ (by positivity) hL_pos]
    have hH32 : H * Real.sqrt H ≤ L * Real.sqrt L :=
      mul_le_mul hH_hi hsqrtH_le (Real.sqrt_nonneg H) hL_pos.le
    have hLHS : 2500 * (H * Real.sqrt H) * L ≤ 2500 * (L ^ 2 * Real.sqrt L) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH32 (by norm_num : (0 : ℝ) ≤ 2500)) hL_pos.le
      linarith only [this, show 2500 * (L * Real.sqrt L) * L = 2500 * (L ^ 2 * Real.sqrt L) by ring]
    have hRHS : 2500 * (L ^ 2 * Real.sqrt L) ≤ 200 * (L ^ 3 * w) := by
      have h1 : Real.sqrt L = w ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg L)).symm
      have h2 : L = w ^ 4 := hw4.symm
      have h3 : (2500 : ℝ) ≤ 200 * w ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 31) hw_ge 3
        norm_num at this; linarith only [this]
      have h4 : 2500 * (L ^ 2 * w ^ 2) ≤ (200 * w ^ 3) * (L ^ 2 * w ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      have h5 : (200 * w ^ 3) * (L ^ 2 * w ^ 2) = 200 * (L ^ 2 * w ^ 4 * w) := by ring
      rw [← h2] at h5; rw [h1]
      linarith only [h4, h5]
    linarith only [hLHS, hRHS]
  have hwin_err_sharp : ∀ j ∈ Finset.Icc i_lo i_hi,
      |Real.log (tiltedWeight ν q j / (r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)))|
        ≤ ε_win := by
    intro j hj
    have hj_lo : (i_lo : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hj_hi : (j : ℝ) ≤ (i_hi : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hj_abs : |(j : ℝ) - xstar| ≤ R + 1 := by
      have h1 : xstar - R - 1 < (i_lo : ℝ) := by linarith only [Nat.lt_floor_add_one (xstar - R)]
      have h2 : (i_hi : ℝ) < xstar + R + 1 := Nat.ceil_lt_add_one (by linarith only [hx10, hR_pos])
      exact abs_le.mpr ⟨by linarith only [hj_lo, h1], by linarith only [hj_hi, h2]⟩
    have hj_quarter : |(j : ℝ) - xstar| ≤ (xstar + 1 / 2) / 4 := by
      have h1 : L + 1 ≤ L ^ 2 / 16 := by nlinarith only [hL]
      linarith only [hj_abs, hR_le_H, hH_hi, hx_lo, h1]
    have hquad := log_tiltedWeight_ratio_quad_approx hν hq_pos hx10 hmode j hj_quarter
    have hlog_rew :
        Real.log (tiltedWeight ν q j / (r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)))
          = (Real.log (tiltedWeight ν q j) - Real.log (tiltedWeight ν q istar))
            + (α / 2) * (((j : ℝ) - xstar) ^ 2 - ((istar : ℝ) - xstar) ^ 2) := by
      dsimp only [r₀]
      rw [Real.log_div (tiltedWeight_pos hν q j).ne' (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (tiltedWeight_pos hν q istar).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
      ring
    rw [hlog_rew]
    refine hquad.trans ?_
    set w := Real.sqrt (Real.sqrt L)
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL_pos)
    have hw4 : w ^ 4 = L := by
      have h1 : w ^ 2 = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg L)
      have h2 : (w ^ 2) ^ 2 = L := by rw [h1]; exact Real.sq_sqrt hL_pos.le
      linarith only [h2, show (w ^ 2) ^ 2 = w ^ 4 by ring]
    have hR_4th : R ≤ 5 * Real.sqrt H * w := by
      dsimp only [R]; nlinarith only [hlogL_le_4th, hsqrtH_pos]
    have h2_le : (2 : ℝ) ≤ (1 / 10 : ℝ) * Real.sqrt H * w := by
      have hw1 : (1 : ℝ) ≤ w := by
        by_contra hlt; push Not at hlt
        have hpow : w ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hw_pos.le hlt.le 4
        rw [hw4] at hpow; linarith only [hpow, hL]
      nlinarith only [hsqrtH_ge, hw1]
    have hnum_base : |(j : ℝ) - xstar| + 1 ≤ (51 / 10 : ℝ) * Real.sqrt H * w := by
      linarith only [hj_abs, hR_4th, h2_le]
    have hnum : (|(j : ℝ) - xstar| + 1) ^ 3 ≤ (51 / 10 : ℝ) ^ 3 * (H * Real.sqrt H) * w ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hnum_base 3
      have h2 : ((51 / 10 : ℝ) * Real.sqrt H * w) ^ 3 = (51 / 10 : ℝ) ^ 3 * (Real.sqrt H ^ 2 * Real.sqrt H) * w ^ 3 := by ring
      rw [h2, Real.sq_sqrt hH_pos.le] at h1; exact h1
    have hden : (L ^ 2 / 4) ^ 2 ≤ (xstar + 1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hx_lo]) 2
    calc (|(j : ℝ) - xstar| + 1) ^ 3 / (xstar + 1 / 2) ^ 2
        ≤ ((51 / 10 : ℝ) ^ 3 * (H * Real.sqrt H) * w ^ 3) / (L ^ 2 / 4) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (16 * (51 / 10 : ℝ) ^ 3) * (H * Real.sqrt H) / (L ^ 3 * w) := by
          field_simp [hL_pos.ne', hw_pos.ne']
          have h1 : w ^ 4 * 4 ^ 2 = L * 16 := by rw [hw4]; ring
          exact h1
      _ ≤ 2500 * (H * Real.sqrt H) / (L ^ 3 * w) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hnn : 0 ≤ H * Real.sqrt H := by positivity
          nlinarith only [hnn]
  have hwin_err : ∀ j ∈ Finset.Icc i_lo i_hi,
      |Real.log (tiltedWeight ν q j / (r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)))|
        ≤ 200 / L := fun j hj => (hwin_err_sharp j hj).trans hε_win_le_L
  -- Also sharp linear ratio on `[i_lo, i_hi]`:
  have hwin_diff_sharp : ∀ j ∈ Finset.Icc i_lo i_hi,
      |tiltedWeight ν q j - r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)|
        ≤ (2 * ε_win) * (r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)) := by
    intro j hj
    have he := abs_le.mp (hwin_err_sharp j hj)
    have hden_pos : 0 < r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2) := mul_pos hr0_pos (Real.exp_pos _)
    have hpos_q : 0 < tiltedWeight ν q j / (r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)) :=
      div_pos (tiltedWeight_pos hν q j) hden_pos
    have hlo1 := Real.exp_le_exp.mpr he.1
    have hhi1 := Real.exp_le_exp.mpr he.2
    rw [Real.exp_log hpos_q] at hlo1 hhi1
    have hε_half : ε_win ≤ 1 / 2 := hε_win_le_L.trans (by rw [div_le_iff₀ hL_pos]; linarith only [hL])
    have hexp_hi : Real.exp ε_win ≤ 1 + 2 * ε_win := by
      have h1 : 1 - ε_win ≤ Real.exp (-ε_win) := by linarith only [Real.add_one_le_exp (-ε_win)]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ε_win).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      have h3 : 1 ≤ (1 - ε_win) * (1 + 2 * ε_win) := by nlinarith only [hε_half, hε_win_pos]
      nlinarith only [h2, h3, hε_half, Real.exp_pos ε_win]
    have hexp_lo : 1 - 2 * ε_win ≤ Real.exp (-ε_win) := by
      linarith only [Real.add_one_le_exp (-ε_win), hε_win_pos]
    have h1 := (le_div_iff₀ hden_pos).mp (hexp_lo.trans hlo1)
    have h2 := (div_le_iff₀ hden_pos).mp (hhi1.trans hexp_hi)
    exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
  -- Pointwise ratio `exp(-200/L) ≤ w(j) / (r₀ * exp(-α(j - x_*)^2/2)) ≤ exp(200/L)` on `[i_lo, i_hi]`:
  have hwin_ratio : ∀ j ∈ Finset.Icc i_lo i_hi,
      Real.exp (-(200 / L)) * (r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)) ≤ tiltedWeight ν q j
        ∧ tiltedWeight ν q j ≤ Real.exp (200 / L) * (r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)) := by
    intro j hj
    have he := abs_le.mp (hwin_err j hj)
    have hden_pos : 0 < r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2) := mul_pos hr0_pos (Real.exp_pos _)
    have hpos_q : 0 < tiltedWeight ν q j / (r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)) :=
      div_pos (tiltedWeight_pos hν q j) hden_pos
    have hlo1 := Real.exp_le_exp.mpr he.1
    have hhi1 := Real.exp_le_exp.mpr he.2
    rw [Real.exp_log hpos_q] at hlo1 hhi1
    exact ⟨(le_div_iff₀ hden_pos).mp hlo1, (div_le_iff₀ hden_pos).mp hhi1⟩
  -- Tail sum outside `[i_lo, i_hi]`: `≤ r₀ * exp(-45 * (log L)^2)`:
  have hαR2_ge : 100 * (Real.log L) ^ 2 ≤ α * R ^ 2 := by
    have h1 : q * R ^ 2 = 100 * (Real.log L) ^ 2 := by
      dsimp only [R]; rw [mul_pow, mul_pow, Real.sq_sqrt hH_pos.le]
      calc q * (10 ^ 2 * H * Real.log L ^ 2) = 100 * (H * q) * Real.log L ^ 2 := by ring
        _ = 100 * Real.log L ^ 2 := by rw [hH_mul_q, mul_one]
    nlinarith only [hα_ge, h1, sq_nonneg R]
  have htail_pt_lo : tiltedWeight ν q i_lo ≤ r₀ * Real.exp (-49 * (Real.log L) ^ 2) := by
    have h1 := (hwin_ratio i_lo (Finset.mem_Icc.mpr ⟨le_rfl, hi_lo_le_hi⟩)).2
    have hdist : R ^ 2 ≤ ((i_lo : ℝ) - xstar) ^ 2 := by
      have hle := Nat.floor_le (show 0 ≤ xstar - R by linarith only [hx_sub_R_ge1])
      nlinarith only [hle, hR_pos]
    have hexp1 : 200 / L - (α / 2) * ((i_lo : ℝ) - xstar) ^ 2 ≤ -49 * (Real.log L) ^ 2 := by
      have h200 : 200 / L ≤ 1 := by rw [div_le_one hL_pos]; linarith only [hL]
      have hlog2 : 100 ≤ (Real.log L) ^ 2 := by nlinarith only [hlogL_ge]
      nlinarith only [h200, hα_pos, hdist, hαR2_ge, hlog2]
    calc tiltedWeight ν q i_lo
        ≤ Real.exp (200 / L) * (r₀ * Real.exp (-(α / 2) * ((i_lo : ℝ) - xstar) ^ 2)) := h1
      _ = r₀ * Real.exp (200 / L - (α / 2) * ((i_lo : ℝ) - xstar) ^ 2) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ r₀ * Real.exp (-49 * (Real.log L) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp1) hr0_pos.le
  have htail_pt_hi : tiltedWeight ν q i_hi ≤ r₀ * Real.exp (-49 * (Real.log L) ^ 2) := by
    have h1 := (hwin_ratio i_hi (Finset.mem_Icc.mpr ⟨hi_lo_le_hi, le_rfl⟩)).2
    have hdist : R ^ 2 ≤ ((i_hi : ℝ) - xstar) ^ 2 := by
      have hge := Nat.le_ceil (xstar + R)
      nlinarith only [hge, hR_pos]
    have hexp1 : 200 / L - (α / 2) * ((i_hi : ℝ) - xstar) ^ 2 ≤ -49 * (Real.log L) ^ 2 := by
      have h200 : 200 / L ≤ 1 := by rw [div_le_one hL_pos]; linarith only [hL]
      have hlog2 : 100 ≤ (Real.log L) ^ 2 := by nlinarith only [hlogL_ge]
      nlinarith only [h200, hα_pos, hdist, hαR2_ge, hlog2]
    calc tiltedWeight ν q i_hi
        ≤ Real.exp (200 / L) * (r₀ * Real.exp (-(α / 2) * ((i_hi : ℝ) - xstar) ^ 2)) := h1
      _ = r₀ * Real.exp (200 / L - (α / 2) * ((i_hi : ℝ) - xstar) ^ 2) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ r₀ * Real.exp (-49 * (Real.log L) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp1) hr0_pos.le
  have hA0_le : ((A₀ + 1 : ℕ) : ℝ) ≤ 3 * L ^ 2 := by
    have h1 : (A₀ : ℝ) ≤ (21 / 10 : ℝ) * L ^ 2 := (by exact_mod_cast hA₀_hi : (A₀ : ℝ) ≤ (v3ACut n p : ℝ)).trans hb.a_nat_hi
    have hL2 : (10 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
    push_cast; linarith only [h1, hL2]
  have htail_out :
      ∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi, tiltedWeight ν q j
        ≤ r₀ * Real.exp (-45 * (Real.log L) ^ 2) := by
    have hpt : ∀ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi,
        tiltedWeight ν q j ≤ r₀ * Real.exp (-49 * (Real.log L) ^ 2) := by
      intro j hj
      have hnot := (Finset.mem_sdiff.mp hj).2
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · have hle_x : (i_lo : ℝ) ≤ xstar := by
          have := Nat.floor_le (show 0 ≤ xstar - R by linarith only [hx_sub_R_ge1])
          linarith only [this, hR_pos]
        exact (tiltedWeight_monotone_left hν hq_pos (by linarith only [hx10]) hmode hle_x hlt.le).trans htail_pt_lo
      · have hge_x : xstar ≤ (i_hi : ℝ) := by
          have := Nat.le_ceil (xstar + R); linarith only [this, hR_pos]
        exact (tiltedWeight_antitone_right hν hq_pos (by linarith only [hx10]) hmode hge_x hgt.le).trans htail_pt_hi
    have hcard_le : (((Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi).card : ℝ) ≤ 3 * L ^ 2 := by
      have h1 : ((Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi).card ≤ A₀ + 1 :=
        (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
      have h1r : (((Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi).card : ℝ) ≤ ((A₀ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      exact h1r.trans hA0_le
    have h3L2_exp : 3 * L ^ 2 ≤ Real.exp (4 * (Real.log L) ^ 2) := by
      have hlog3 : Real.log (3 * L ^ 2) ≤ 4 * (Real.log L) ^ 2 := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]
        have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
        push_cast; nlinarith only [h3, hlogL_ge]
      rw [← Real.exp_log (by positivity : 0 < 3 * L ^ 2)]
      exact Real.exp_le_exp.mpr hlog3
    calc ∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi, tiltedWeight ν q j
        ≤ ∑ _j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi, (r₀ * Real.exp (-49 * (Real.log L) ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = (((Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi).card : ℝ) * (r₀ * Real.exp (-49 * (Real.log L) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (4 * (Real.log L) ^ 2) * (r₀ * Real.exp (-49 * (Real.log L) ^ 2)) :=
          mul_le_mul_of_nonneg_right (hcard_le.trans h3L2_exp) (by positivity)
      _ = r₀ * Real.exp (-45 * (Real.log L) ^ 2) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  -- Gaussian sum on `[i_lo, i_hi]`:
  have hgauss := gaussian_sum_approx hα_pos hR_pos xstar i_lo i_hi hi_lo_le_hi hwin_lo hwin_hi
  set G_int : ℝ := Real.sqrt (2 * Real.pi / α)
  have hG_ge : 2 * Real.sqrt H ≤ G_int := by
    dsimp only [G_int]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h4H : 4 * H ≤ 2 * Real.pi / α := by
      rw [le_div_iff₀ hα_pos]
      have h1 : 4 * H * α ≤ 4 * H * ((101 / 100 : ℝ) * q) := mul_le_mul_of_nonneg_left hα_le (by positivity)
      have h2 : 4 * H * ((101 / 100 : ℝ) * q) = (404 / 100 : ℝ) * (H * q) := by ring
      rw [hH_mul_q, mul_one] at h2
      linarith only [h1, h2, hpi3]
    calc 2 * Real.sqrt H = Real.sqrt (4 * H) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      _ ≤ Real.sqrt (2 * Real.pi / α) := Real.sqrt_le_sqrt h4H
  have hG_le : 3 * Real.sqrt H ≥ G_int := by
    dsimp only [G_int]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h9H : 2 * Real.pi / α ≤ 9 * H := by
      rw [div_le_iff₀ hα_pos]
      have h1 : 9 * H * q ≤ 9 * H * α := mul_le_mul_of_nonneg_left hα_ge (by positivity)
      have h2 : 9 * H * q = 9 * (H * q) := by ring
      rw [hH_mul_q, mul_one] at h2
      linarith only [h1, h2, hpi4]
    calc Real.sqrt (2 * Real.pi / α) ≤ Real.sqrt (9 * H) := Real.sqrt_le_sqrt h9H
      _ = 3 * Real.sqrt H := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by norm_num]
  have hG_pos : 0 < G_int := by linarith only [hG_ge, hsqrtH_pos]
  -- Bound the Gaussian sum relative error by `2 * log L / H`:
  have hgauss_err_le :
      ((Finset.Icc i_lo i_hi).card : ℝ) * (α / 24) + (2 / (α * R)) * Real.exp (-(α / 2) * R ^ 2)
        ≤ (2 * Real.log L / H) * G_int := by
    have hterm1 : ((Finset.Icc i_lo i_hi).card : ℝ) * (α / 24) ≤ (Real.log L / H) * G_int := by
      have hc : ((Finset.Icc i_lo i_hi).card : ℝ) ≤ 21 * Real.sqrt H * Real.log L := by
        have : (3 : ℝ) ≤ Real.sqrt H * Real.log L := by nlinarith only [hsqrtH_ge, hlogL_ge]
        dsimp only [R] at hwin_card; linarith only [hwin_card, this]
      have h1 : ((Finset.Icc i_lo i_hi).card : ℝ) * (α / 24)
          ≤ (21 * Real.sqrt H * Real.log L) * ((101 / 100 : ℝ) * q / 24) :=
        mul_le_mul hc (by linarith only [hα_le]) (by positivity) (by positivity)
      have h2 : (21 * Real.sqrt H * Real.log L) * ((101 / 100 : ℝ) * q / 24)
          = (2121 / 2400 : ℝ) * (Real.log L / H) * Real.sqrt H := by
        have hq_eq : q = 1 / H := by field_simp [hH_pos.ne']; linarith only [hH_mul_q]
        rw [hq_eq]; ring
      have h3 : (2121 / 2400 : ℝ) * (Real.log L / H) * Real.sqrt H ≤ (Real.log L / H) * G_int := by
        have hnn : 0 ≤ Real.log L / H := by positivity
        nlinarith only [hG_ge, hsqrtH_pos, hnn]
      linarith only [h1, h2, h3]
    have hterm2 : (2 / (α * R)) * Real.exp (-(α / 2) * R ^ 2) ≤ (Real.log L / H) * G_int := by
      have hpre : 2 / (α * R) ≤ Real.sqrt H := by
        rw [div_le_iff₀ (mul_pos hα_pos hR_pos)]
        have h1 : q * R * Real.sqrt H = 10 * Real.log L := by
          dsimp only [R]
          have hsq := Real.mul_self_sqrt hH_pos.le
          have : q * (10 * Real.sqrt H * Real.log L) * Real.sqrt H = 10 * (q * (Real.sqrt H * Real.sqrt H)) * Real.log L := by ring
          rw [this, hsq, mul_comm q H, hH_mul_q, mul_one]
        have h2 : q * R * Real.sqrt H ≤ α * R * Real.sqrt H :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_ge hR_pos.le) hsqrtH_pos.le
        linarith only [h1, h2, hlogL_ge]
      have hexp : Real.exp (-(α / 2) * R ^ 2) ≤ 1 / L := by
        have h1 : -(α / 2) * R ^ 2 ≤ -Real.log L := by nlinarith only [hαR2_ge, hlogL_ge]
        calc Real.exp (-(α / 2) * R ^ 2) ≤ Real.exp (-Real.log L) := Real.exp_le_exp.mpr h1
          _ = 1 / L := by rw [Real.exp_neg, Real.exp_log hL_pos, one_div]
      have h3 : (2 / (α * R)) * Real.exp (-(α / 2) * R ^ 2) ≤ Real.sqrt H * (1 / L) :=
        mul_le_mul hpre hexp (Real.exp_pos _).le hsqrtH_pos.le
      have h4 : Real.sqrt H * (1 / L) ≤ (Real.log L / H) * G_int := by
        have h1 : 1 / L ≤ Real.log L / H := by
          rw [div_le_div_iff₀ hL_pos hH_pos]; nlinarith only [hH_hi, hlogL_ge, hL_pos]
        have h1L_nn : 0 ≤ 1 / L := by positivity
        nlinarith only [h1, hG_ge, hsqrtH_pos, h1L_nn]
      linarith only [h3, h4]
    have hsum2 : (Real.log L / H) * G_int + (Real.log L / H) * G_int = (2 * Real.log L / H) * G_int := by ring
    linarith only [hterm1, hterm2, hsum2]
  -- Conclusion 1: `|tiltedZ A₀ ν q / (r₀ * G_int) - 1| ≤ 50 * Real.log L / H`:
  set S_g : ℝ := ∑ j ∈ Finset.Icc i_lo i_hi, Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)
  have hS_g_nn : 0 ≤ S_g := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hS_g_abs : |S_g - G_int| ≤ (2 * Real.log L / H) * G_int := hgauss.trans hgauss_err_le
  have hZ_split : tiltedZ A₀ ν q
      = (∑ j ∈ Finset.Icc i_lo i_hi, tiltedWeight ν q j)
        + (∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi, tiltedWeight ν q j) := by
    unfold tiltedZ
    have hsub : Finset.Icc i_lo i_hi ⊆ Finset.range (A₀ + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hj).2.trans hi_hi_le_A0))
    rw [← Finset.sum_sdiff hsub, add_comm]
  have hwin_sum_lo : Real.exp (-(200 / L)) * r₀ * S_g ≤ ∑ j ∈ Finset.Icc i_lo i_hi, tiltedWeight ν q j := by
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => (hwin_ratio j hj).1
  have hwin_sum_hi : ∑ j ∈ Finset.Icc i_lo i_hi, tiltedWeight ν q j ≤ Real.exp (200 / L) * r₀ * S_g := by
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => (hwin_ratio j hj).2
  have hexp_200_hi : Real.exp (200 / L) ≤ 1 + 400 / L := by
    have h1 : 1 - 200 / L ≤ Real.exp (-(200 / L)) := by linarith only [Real.add_one_le_exp (-(200 / L))]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (200 / L)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    have h3 : 200 / L ≤ 1 / 2 := by rw [div_le_iff₀ hL_pos]; linarith only [hL]
    have h400_eq : 400 / L = 2 * (200 / L) := by ring
    have h4 : 1 ≤ (1 - 200 / L) * (1 + 400 / L) := by rw [h400_eq]; nlinarith only [h3, show 0 ≤ 200 / L by positivity]
    nlinarith only [h2, h3, h4, Real.exp_pos (200 / L)]
  have hexp_200_lo : 1 - 200 / L ≤ Real.exp (-(200 / L)) := by linarith only [Real.add_one_le_exp (-(200 / L))]
  have h200L_le : 400 / L ≤ 40 * Real.log L / H := by
    rw [div_le_div_iff₀ hL_pos hH_pos]; nlinarith only [hH_hi, hlogL_ge, hL_pos]
  have htail_div_G : Real.exp (-45 * (Real.log L) ^ 2) / G_int ≤ Real.log L / H := by
    have h1 : Real.exp (-45 * (Real.log L) ^ 2) ≤ 1 / L := by
      calc Real.exp (-45 * (Real.log L) ^ 2) ≤ Real.exp (-Real.log L) :=
            Real.exp_le_exp.mpr (by nlinarith only [hlogL_ge])
        _ = 1 / L := by rw [Real.exp_neg, Real.exp_log hL_pos, one_div]
    have hG1 : 1 ≤ G_int := by linarith only [hG_ge, hsqrtH_ge]
    calc Real.exp (-45 * (Real.log L) ^ 2) / G_int ≤ (1 / L) / 1 := div_le_div₀ (by positivity) h1 (by norm_num) hG1
      _ = 1 / L := div_one _
      _ ≤ Real.log L / H := by rw [div_le_div_iff₀ hL_pos hH_pos]; nlinarith only [hH_hi, hlogL_ge, hL_pos]
  have hZ_rel : |tiltedZ A₀ ν q / (r₀ * G_int) - 1| ≤ 50 * Real.log L / H := by
    have hrG_pos : 0 < r₀ * G_int := mul_pos hr0_pos hG_pos
    have hlogH_small : Real.log L / H ≤ 1 / 1000 := by
      rw [div_le_iff₀ hH_pos]
      have h1 : Real.log L ≤ L / 500 := hlogL_le
      -- Wait: `L / 500` vs `H / 1000` fails! Use `log L ≤ √H / 10` and `√H ≥ 300`: `log L / H ≤ 1 / (10 √H) ≤ 1 / 3000`!
      have hsq := Real.mul_self_sqrt hH_pos.le
      nlinarith only [hlogL_le_sqrtH_clean, hsqrtH_ge, hsq]
    have hZ_lo_div : 1 - 50 * Real.log L / H ≤ tiltedZ A₀ ν q / (r₀ * G_int) := by
      have htail_nn : 0 ≤ ∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi, tiltedWeight ν q j :=
        Finset.sum_nonneg fun j _ => (tiltedWeight_pos hν q j).le
      have hZ_ge : (1 - 200 / L) * r₀ * ((1 - 2 * Real.log L / H) * G_int) ≤ tiltedZ A₀ ν q := by
        have hSg_lo : (1 - 2 * Real.log L / H) * G_int ≤ S_g := by linarith only [(abs_le.mp hS_g_abs).1]
        have h1 : (1 - 200 / L) * r₀ * ((1 - 2 * Real.log L / H) * G_int) ≤ Real.exp (-(200 / L)) * r₀ * S_g := by
          have hnn1 : 0 ≤ (1 - 2 * Real.log L / H) * G_int := by
            have h2div : 2 * Real.log L / H = 2 * (Real.log L / H) := by ring
            have : 0 ≤ 1 - 2 * Real.log L / H := by rw [h2div]; linarith only [hlogH_small]
            exact mul_nonneg this hG_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_right hexp_200_lo hr0_pos.le) hSg_lo hnn1 (by positivity)
        linarith only [h1, hwin_sum_lo, hZ_split, htail_nn]
      rw [le_div_iff₀ hrG_pos]
      have hprod : (1 - 50 * Real.log L / H) ≤ (1 - 200 / L) * (1 - 2 * Real.log L / H) := by
        have h200 : 200 / L ≤ 20 * (Real.log L / H) := by
          have h200' : 200 / L = (400 / L) / 2 := by ring
          have h40' : 40 * Real.log L / H = 40 * (Real.log L / H) := by ring
          linarith only [h200L_le, h200', h40']
        have hnn_log : 0 ≤ Real.log L / H := by positivity
        have hnn_200 : 0 ≤ 200 / L := by positivity
        rw [show 50 * Real.log L / H = 50 * (Real.log L / H) by ring,
          show 2 * Real.log L / H = 2 * (Real.log L / H) by ring]
        nlinarith only [h200, hlogH_small, hnn_log, hnn_200]
      have hrew : (1 - 200 / L) * r₀ * ((1 - 2 * Real.log L / H) * G_int)
          = ((1 - 200 / L) * (1 - 2 * Real.log L / H)) * (r₀ * G_int) := by ring
      nlinarith only [hZ_ge, hprod, hrew, hrG_pos]
    have hZ_hi_div : tiltedZ A₀ ν q / (r₀ * G_int) ≤ 1 + 50 * Real.log L / H := by
      have hSg_hi : S_g ≤ (1 + 2 * Real.log L / H) * G_int := by linarith only [(abs_le.mp hS_g_abs).2]
      have hwin_hi2 : ∑ j ∈ Finset.Icc i_lo i_hi, tiltedWeight ν q j
          ≤ (1 + 400 / L) * r₀ * ((1 + 2 * Real.log L / H) * G_int) :=
        hwin_sum_hi.trans (mul_le_mul (mul_le_mul_of_nonneg_right hexp_200_hi hr0_pos.le) hSg_hi hS_g_nn (by positivity))
      rw [div_le_iff₀ hrG_pos]
      have htail2 : r₀ * Real.exp (-45 * (Real.log L) ^ 2) ≤ (Real.log L / H) * (r₀ * G_int) := by
        have h1 := (div_le_iff₀ hG_pos).mp htail_div_G
        nlinarith only [h1, hr0_pos]
      have hprod : (1 + 400 / L) * (1 + 2 * Real.log L / H) + Real.log L / H ≤ 1 + 50 * Real.log L / H := by
        have hnn_log : 0 ≤ Real.log L / H := by positivity
        have hnn_400 : 0 ≤ 400 / L := by positivity
        have h400_le1 : 400 / L ≤ 1 := by rw [div_le_one hL_pos]; linarith only [hL]
        have h40' : 400 / L ≤ 40 * (Real.log L / H) := by rwa [show 40 * Real.log L / H = 40 * (Real.log L / H) by ring] at h200L_le
        rw [show 50 * Real.log L / H = 50 * (Real.log L / H) by ring,
          show 2 * Real.log L / H = 2 * (Real.log L / H) by ring]
        nlinarith only [h40', hlogH_small, hnn_log, hnn_400, h400_le1]
      have hrew : (1 + 400 / L) * r₀ * ((1 + 2 * Real.log L / H) * G_int)
          = ((1 + 400 / L) * (1 + 2 * Real.log L / H)) * (r₀ * G_int) := by ring
      nlinarith only [hZ_split, hwin_hi2, htail_out, htail2, hprod, hrew, hrG_pos]
    exact abs_le.mpr ⟨by linarith only [hZ_lo_div], by linarith only [hZ_hi_div]⟩
  -- Lower bound on `tiltedZ A₀ ν q`: `(1 / 2) * r₀ * G_int ≤ tiltedZ A₀ ν q`:
  have hZ_pos : 0 < tiltedZ A₀ ν q := tiltedZ_pos A₀ hν q
  have hZ_ge_half : (1 / 2 : ℝ) * (r₀ * G_int) ≤ tiltedZ A₀ ν q := by
    have hlogH_small : 50 * Real.log L / H ≤ 1 / 2 := by
      have hsq := Real.mul_self_sqrt hH_pos.le
      rw [div_le_iff₀ hH_pos]; nlinarith only [hlogL_le_sqrtH_clean, hsqrtH_ge, hsq]
    have h1 := (abs_le.mp hZ_rel).1
    have h2 : (1 / 2 : ℝ) ≤ tiltedZ A₀ ν q / (r₀ * G_int) := by linarith only [h1, hlogH_small]
    exact (le_div_iff₀ (mul_pos hr0_pos hG_pos)).mp h2
  -- Conclusion 2: `|finMean A₀ (tiltedPMF A₀ ν q) - xstar| ≤ 16 * Real.log L / Real.sqrt H`:
  have hmean_close : |finMean A₀ (tiltedPMF A₀ ν q) - xstar| ≤ 16 * Real.log L / Real.sqrt H := by
    have hdiff_eq : finMean A₀ (tiltedPMF A₀ ν q) - xstar
        = (∑ j ∈ Finset.range (A₀ + 1), ((j : ℝ) - xstar) * tiltedWeight ν q j) / tiltedZ A₀ ν q := by
      unfold finMean tiltedPMF
      have h1 : ∑ j ∈ Finset.range (A₀ + 1), (j : ℝ) * (if j ≤ A₀ then tiltedWeight ν q j / tiltedZ A₀ ν q else 0)
          = (∑ j ∈ Finset.range (A₀ + 1), (j : ℝ) * tiltedWeight ν q j) / tiltedZ A₀ ν q := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle : j ≤ A₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [hle, mul_div_assoc]
      rw [h1, eq_div_iff hZ_pos.ne', sub_mul, div_mul_cancel₀ _ hZ_pos.ne']
      unfold tiltedZ; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff_eq, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    have hsub : Finset.Icc i_lo i_hi ⊆ Finset.range (A₀ + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hj).2.trans hi_hi_le_A0))
    have hsplit_m :
        ∑ j ∈ Finset.range (A₀ + 1), ((j : ℝ) - xstar) * tiltedWeight ν q j
          = (∑ j ∈ Finset.Icc i_lo i_hi, ((j : ℝ) - xstar) * tiltedWeight ν q j)
            + (∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi, ((j : ℝ) - xstar) * tiltedWeight ν q j) := by
      rw [← Finset.sum_sdiff hsub, add_comm]
    have htail_m :
        |∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi, ((j : ℝ) - xstar) * tiltedWeight ν q j|
          ≤ 3 * L ^ 2 * (r₀ * Real.exp (-45 * (Real.log L) ^ 2)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi,
          |((j : ℝ) - xstar) * tiltedWeight ν q j| ≤ 3 * L ^ 2 * tiltedWeight ν q j := fun j hj => by
        rw [abs_mul, abs_of_pos (tiltedWeight_pos hν q j)]
        refine mul_le_mul_of_nonneg_right ?_ (tiltedWeight_pos hν q j).le
        have hj_le : (j : ℝ) ≤ 3 * L ^ 2 := by
          have : (j : ℝ) ≤ ((A₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1).le
          exact this.trans hA0_le
        exact abs_le.mpr ⟨by linarith only [hx_hi, Nat.cast_nonneg (α := ℝ) j], by linarith only [hj_le, hx10]⟩
      calc ∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi, |((j : ℝ) - xstar) * tiltedWeight ν q j|
          ≤ ∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi, (3 * L ^ 2 * tiltedWeight ν q j) := Finset.sum_le_sum hpt
        _ = 3 * L ^ 2 * ∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi, tiltedWeight ν q j := (Finset.mul_sum _ _ _).symm
        _ ≤ 3 * L ^ 2 * (r₀ * Real.exp (-45 * (Real.log L) ^ 2)) := mul_le_mul_of_nonneg_left htail_out (by positivity)
    have hwin_m :
        |∑ j ∈ Finset.Icc i_lo i_hi, ((j : ℝ) - xstar) * tiltedWeight ν q j|
          ≤ r₀ * (((Finset.Icc i_lo i_hi).card : ℝ) * (Real.sqrt α / 3)
              + (2 / α) * Real.exp (-(α / 2) * R ^ 2) + (2 * ε_win) * (R + 1) * S_g) := by
      have hdecomp :
          ∑ j ∈ Finset.Icc i_lo i_hi, ((j : ℝ) - xstar) * tiltedWeight ν q j
            = r₀ * (∑ j ∈ Finset.Icc i_lo i_hi, ((j : ℝ) - xstar) * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2))
              + ∑ j ∈ Finset.Icc i_lo i_hi, ((j : ℝ) - xstar)
                  * (tiltedWeight ν q j - r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdecomp]
      refine (abs_add_le _ _).trans ?_
      have hg1 := gaussian_first_moment_approx hα_pos hR_pos xstar i_lo i_hi hi_lo_le_hi hwin_lo hwin_hi
      have hpart1 : |r₀ * ∑ j ∈ Finset.Icc i_lo i_hi, ((j : ℝ) - xstar) * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)|
          ≤ r₀ * (((Finset.Icc i_lo i_hi).card : ℝ) * (Real.sqrt α / 3) + (2 / α) * Real.exp (-(α / 2) * R ^ 2)) := by
        rw [abs_mul, abs_of_pos hr0_pos]; exact mul_le_mul_of_nonneg_left hg1 hr0_pos.le
      have hpart2 : |∑ j ∈ Finset.Icc i_lo i_hi, ((j : ℝ) - xstar)
            * (tiltedWeight ν q j - r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2))|
          ≤ r₀ * ((2 * ε_win) * (R + 1) * S_g) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hpt : ∀ j ∈ Finset.Icc i_lo i_hi,
            |((j : ℝ) - xstar) * (tiltedWeight ν q j - r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2))|
              ≤ r₀ * (2 * ε_win) * (R + 1) * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2) := fun j hj => by
          rw [abs_mul]
          have hj_lo : (i_lo : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          have hj_hi : (j : ℝ) ≤ (i_hi : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
          have hj_abs : |(j : ℝ) - xstar| ≤ R + 1 := by
            have h1 : xstar - R - 1 < (i_lo : ℝ) := by linarith only [Nat.lt_floor_add_one (xstar - R)]
            have h2 : (i_hi : ℝ) < xstar + R + 1 := Nat.ceil_lt_add_one (by linarith only [hx10, hR_pos])
            exact abs_le.mpr ⟨by linarith only [hj_lo, h1], by linarith only [hj_hi, h2]⟩
          have hmul := mul_le_mul hj_abs (hwin_diff_sharp j hj) (abs_nonneg _) (by positivity)
          linarith only [hmul, show (R + 1) * ((2 * ε_win) * (r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)))
            = r₀ * (2 * ε_win) * (R + 1) * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2) by ring]
        calc _ ≤ ∑ j ∈ Finset.Icc i_lo i_hi, r₀ * (2 * ε_win) * (R + 1) * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2) :=
              Finset.sum_le_sum hpt
          _ = r₀ * ((2 * ε_win) * (R + 1) * S_g) := by rw [← Finset.mul_sum]; dsimp only [S_g]; ring
      linarith only [hpart1, hpart2]
    have hcomb :
        r₀ * (((Finset.Icc i_lo i_hi).card : ℝ) * (Real.sqrt α / 3)
            + (2 / α) * Real.exp (-(α / 2) * R ^ 2) + (2 * ε_win) * (R + 1) * S_g)
          + 3 * L ^ 2 * (r₀ * Real.exp (-45 * (Real.log L) ^ 2))
          ≤ (16 * Real.log L / Real.sqrt H) * ((1 / 2 : ℝ) * (r₀ * G_int)) := by
      have ht1 : ((Finset.Icc i_lo i_hi).card : ℝ) * (Real.sqrt α / 3) ≤ 4 * (Real.log L / Real.sqrt H) * G_int := by
        have hc : ((Finset.Icc i_lo i_hi).card : ℝ) ≤ 21 * Real.sqrt H * Real.log L := by
          have : (3 : ℝ) ≤ Real.sqrt H * Real.log L := by nlinarith only [hsqrtH_ge, hlogL_ge]
          dsimp only [R] at hwin_card; linarith only [hwin_card, this]
        have hsqrtα : Real.sqrt α ≤ (11 / 10 : ℝ) / Real.sqrt H := by
          have h1 : α ≤ (121 / 100 : ℝ) / H := by
            have hq_eq : q = 1 / H := by field_simp [hH_pos.ne']; linarith only [hH_mul_q]
            rw [hq_eq] at hα_le; linarith only [hα_le, show (101 / 100 : ℝ) * (1 / H) ≤ (121 / 100 : ℝ) / H by
              rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le]
          calc Real.sqrt α ≤ Real.sqrt ((121 / 100 : ℝ) / H) := Real.sqrt_le_sqrt h1
            _ = (11 / 10 : ℝ) / Real.sqrt H := by
                rw [Real.sqrt_div (by norm_num), show Real.sqrt (121 / 100 : ℝ) = 11 / 10 by
                  rw [show (121 / 100 : ℝ) = (11 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have h1 : ((Finset.Icc i_lo i_hi).card : ℝ) * (Real.sqrt α / 3)
            ≤ (21 * Real.sqrt H * Real.log L) * ((11 / 10 : ℝ) / Real.sqrt H / 3) :=
          mul_le_mul hc (by linarith only [hsqrtα]) (by positivity) (by positivity)
        have h2 : (21 * Real.sqrt H * Real.log L) * ((11 / 10 : ℝ) / Real.sqrt H / 3)
            = (77 / 10 : ℝ) * Real.log L := by field_simp [hsqrtH_pos.ne']; ring
        have h3 : (77 / 10 : ℝ) * Real.log L ≤ 4 * (Real.log L / Real.sqrt H) * G_int := by
          have hrew : 4 * (Real.log L / Real.sqrt H) * (2 * Real.sqrt H) = 8 * Real.log L := by
            field_simp [hsqrtH_pos.ne']; ring
          have hmul := mul_le_mul_of_nonneg_left hG_ge (show 0 ≤ 4 * (Real.log L / Real.sqrt H) by positivity)
          linarith only [hmul, hrew, hlogL_pos]
        linarith only [h1, h2, h3]
      have ht2 : (2 / α) * Real.exp (-(α / 2) * R ^ 2) ≤ (1 / 4 : ℝ) * (Real.log L / Real.sqrt H) * G_int := by
        have h2α : 2 / α ≤ 2 * H := by
          rw [div_le_iff₀ hα_pos]
          have h1 : 2 * H * q ≤ 2 * H * α := mul_le_mul_of_nonneg_left hα_ge (by positivity)
          linarith only [h1, show 2 * H * q = 2 * (H * q) by ring, hH_mul_q]
        have hexp : Real.exp (-(α / 2) * R ^ 2) ≤ 1 / L ^ 2 := by
          calc Real.exp (-(α / 2) * R ^ 2) ≤ Real.exp (-(2 * Real.log L)) :=
                Real.exp_le_exp.mpr (by nlinarith only [hαR2_ge, hlogL_ge])
            _ = 1 / L ^ 2 := by
                rw [Real.exp_neg, show (2 : ℝ) * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by norm_num,
                  Real.exp_natCast_mul, Real.exp_log hL_pos, one_div]
        have h1 : (2 / α) * Real.exp (-(α / 2) * R ^ 2) ≤ 2 * H / L ^ 2 := by
          have := mul_le_mul h2α hexp (Real.exp_pos _).le (by positivity)
          linarith only [this, show 2 * H * (1 / L ^ 2) = 2 * H / L ^ 2 by ring]
        have h2 : 2 * H / L ^ 2 ≤ (1 / 2 : ℝ) * Real.log L := by
          rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]; nlinarith only [hH_hi, hlogL_ge, hL]
        have h3 : (1 / 2 : ℝ) * Real.log L ≤ (1 / 4 : ℝ) * (Real.log L / Real.sqrt H) * G_int := by
          have hrew : (1 / 4 : ℝ) * (Real.log L / Real.sqrt H) * (2 * Real.sqrt H) = (1 / 2 : ℝ) * Real.log L := by
            field_simp [hsqrtH_pos.ne']; ring
          have hmul := mul_le_mul_of_nonneg_left hG_ge (show 0 ≤ (1 / 4 : ℝ) * (Real.log L / Real.sqrt H) by positivity)
          linarith only [hmul, hrew]
        linarith only [h1, h2, h3]
      have ht3 : (2 * ε_win) * (R + 1) * S_g ≤ (7 / 2 : ℝ) * (Real.log L / Real.sqrt H) * G_int := by
        have hSg_le : S_g ≤ (11 / 10 : ℝ) * G_int := by
          have hlogH_small : 2 * Real.log L / H ≤ 1 / 10 := by
            have hsq := Real.mul_self_sqrt hH_pos.le
            rw [div_le_iff₀ hH_pos]; nlinarith only [hlogL_le_sqrtH_clean, hsqrtH_ge, hsq]
          nlinarith only [(abs_le.mp hS_g_abs).2, hlogH_small, hG_pos]
        have hR1 : R + 1 ≤ (101 / 10 : ℝ) * Real.sqrt H * Real.log L := by
          dsimp only [R]; have : (1 : ℝ) ≤ (1 / 10 : ℝ) * Real.sqrt H * Real.log L := by nlinarith only [hsqrtH_ge, hlogL_ge]
          linarith only [this]
        have h1 : (2 * ε_win) * (R + 1) * S_g
            ≤ (2 * ε_win) * ((101 / 10 : ℝ) * Real.sqrt H * Real.log L) * ((11 / 10 : ℝ) * G_int) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR1 (by positivity)) hSg_le hS_g_nn (by positivity)
        -- Simplify `(2 * ε_win) * (101/10 * √H * log L) * (11/10) = 55550 * (H^2 * √H / (L^3 * w)) * (log L / √H)`:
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
        have hrew : (2 * ε_win) * ((101 / 10 : ℝ) * Real.sqrt H * Real.log L) * ((11 / 10 : ℝ) * G_int)
            = (55550 * (H ^ 2 * Real.sqrt H) / (L ^ 3 * w)) * (Real.log L / Real.sqrt H) * G_int := by
          dsimp only [ε_win]
          field_simp [hL_pos.ne', hw_pos.ne', hsqrtH_pos.ne']
          ring_nf
          rw [Real.sq_sqrt hH_pos.le]
        have hcoef : 55550 * (H ^ 2 * Real.sqrt H) / (L ^ 3 * w) ≤ 7 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hH25 : H ^ 2 * Real.sqrt H ≤ L ^ 2 * Real.sqrt L :=
            mul_le_mul (pow_le_pow_left₀ hH_pos.le hH_hi 2) hsqrtH_le (Real.sqrt_nonneg H) (sq_nonneg L)
          have hsqL : Real.sqrt L = w ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg L)).symm
          have h55 : (55550 : ℝ) ≤ (7 / 2 : ℝ) * w ^ 3 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 31) hw_ge 3
            norm_num at this; linarith only [this]
          have hmul1 : 55550 * (L ^ 2 * w ^ 2) ≤ ((7 / 2 : ℝ) * w ^ 3) * (L ^ 2 * w ^ 2) :=
            mul_le_mul_of_nonneg_right h55 (by positivity)
          have hmul2 : ((7 / 2 : ℝ) * w ^ 3) * (L ^ 2 * w ^ 2) = (7 / 2 : ℝ) * (L ^ 2 * w ^ 4 * w) := by ring
          rw [hw4] at hmul2; rw [hsqL] at hH25
          nlinarith only [hH25, hmul1, hmul2]
        rw [hrew] at h1
        have hnn : 0 ≤ (Real.log L / Real.sqrt H) * G_int := by positivity
        nlinarith only [h1, hcoef, hnn]
      have ht4 : 3 * L ^ 2 * Real.exp (-45 * (Real.log L) ^ 2) ≤ (1 / 4 : ℝ) * (Real.log L / Real.sqrt H) * G_int := by
        have h1 : 3 * L ^ 2 * Real.exp (-45 * (Real.log L) ^ 2) ≤ 1 := by
          have hlog3 : Real.log (3 * L ^ 2) ≤ 45 * (Real.log L) ^ 2 := by
            rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]
            have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
            push_cast; nlinarith only [h3, hlogL_ge]
          calc 3 * L ^ 2 * Real.exp (-45 * (Real.log L) ^ 2)
              = Real.exp (Real.log (3 * L ^ 2) - 45 * (Real.log L) ^ 2) := by
                rw [Real.exp_sub, Real.exp_log (by positivity), div_eq_mul_inv, ← Real.exp_neg, neg_mul]
            _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hlog3])
            _ = 1 := Real.exp_zero
        have h2 : (1 : ℝ) ≤ (1 / 4 : ℝ) * (Real.log L / Real.sqrt H) * G_int := by
          have hrew : (1 / 4 : ℝ) * (Real.log L / Real.sqrt H) * (2 * Real.sqrt H) = (1 / 2 : ℝ) * Real.log L := by
            field_simp [hsqrtH_pos.ne']; ring
          have hmul := mul_le_mul_of_nonneg_left hG_ge (show 0 ≤ (1 / 4 : ℝ) * (Real.log L / Real.sqrt H) by positivity)
          linarith only [hmul, hrew, hlogL_ge]
        linarith only [h1, h2]
      have hrew_rhs : (16 * Real.log L / Real.sqrt H) * ((1 / 2 : ℝ) * (r₀ * G_int))
          = r₀ * (8 * (Real.log L / Real.sqrt H) * G_int) := by ring
      rw [hrew_rhs]
      have hsum4 : ((Finset.Icc i_lo i_hi).card : ℝ) * (Real.sqrt α / 3)
          + (2 / α) * Real.exp (-(α / 2) * R ^ 2) + (2 * ε_win) * (R + 1) * S_g
          + 3 * L ^ 2 * Real.exp (-45 * (Real.log L) ^ 2)
          ≤ 8 * (Real.log L / Real.sqrt H) * G_int := by linarith only [ht1, ht2, ht3, ht4]
      have hmul_r0 := mul_le_mul_of_nonneg_left hsum4 hr0_pos.le
      linarith only [hmul_r0]
    rw [hsplit_m]
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ r₀ * (((Finset.Icc i_lo i_hi).card : ℝ) * (Real.sqrt α / 3)
                + (2 / α) * Real.exp (-(α / 2) * R ^ 2) + (2 * ε_win) * (R + 1) * S_g)
              + 3 * L ^ 2 * (r₀ * Real.exp (-45 * (Real.log L) ^ 2)) := add_le_add hwin_m htail_m
      _ ≤ (16 * Real.log L / Real.sqrt H) * ((1 / 2 : ℝ) * (r₀ * G_int)) := hcomb
      _ ≤ (16 * Real.log L / Real.sqrt H) * tiltedZ A₀ ν q :=
            mul_le_mul_of_nonneg_left hZ_ge_half (by positivity)
  -- Now Conclusions 3, 4, 5:
  have hleft_tail :
      (∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo A₀, tiltedPMF A₀ ν q j)
        ≤ Real.exp (-40 * (Real.log L) ^ 2) := by
    have hsub_t : (Finset.range (A₀ + 1)) \ Finset.Icc i_lo A₀
        ⊆ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi := by
      intro j hj
      have h1 := (Finset.mem_sdiff.mp hj).1
      have h2 := (Finset.mem_sdiff.mp hj).2
      refine Finset.mem_sdiff.mpr ⟨h1, fun h => h2 ?_⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2.trans hi_hi_le_A0⟩
    have hsum_eq :
        ∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo A₀, tiltedPMF A₀ ν q j
          = (∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo A₀, tiltedWeight ν q j) / tiltedZ A₀ ν q := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j ≤ A₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
      simp [tiltedPMF, hle]
    rw [hsum_eq, div_le_iff₀ hZ_pos]
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun j _ _ => (tiltedWeight_pos hν q j).le).trans htail_out
    have hG1 : 2 ≤ G_int := by linarith only [hG_ge, hsqrtH_ge]
    have hexp_le : Real.exp (-45 * (Real.log L) ^ 2) ≤ Real.exp (-40 * (Real.log L) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg (Real.log L)])
    calc _ ≤ r₀ * Real.exp (-45 * (Real.log L) ^ 2) := h1
      _ ≤ (r₀ * (G_int / 2)) * Real.exp (-40 * (Real.log L) ^ 2) := by
          have h1' : r₀ ≤ r₀ * (G_int / 2) := by nlinarith only [hr0_pos, hG1]
          exact mul_le_mul h1' hexp_le (Real.exp_pos _).le (by positivity)
      _ = Real.exp (-40 * (Real.log L) ^ 2) * ((1 / 2 : ℝ) * (r₀ * G_int)) := by ring
      _ ≤ Real.exp (-40 * (Real.log L) ^ 2) * tiltedZ A₀ ν q :=
          mul_le_mul_of_nonneg_left hZ_ge_half (Real.exp_pos _).le
  have hcenter_lb : ∀ j ≤ A₀, |(j : ℝ) - xstar| ≤ 2 → 1 / (4 * Real.sqrt H) ≤ tiltedPMF A₀ ν q j := by
    intro j hjA hj2
    have hj_in : j ∈ Finset.Icc i_lo i_hi := by
      have h1 : (i_lo : ℝ) ≤ (j : ℝ) := by
        have hfl := Nat.floor_le (show 0 ≤ xstar - R by linarith only [hx_sub_R_ge1])
        have hR2 : 2 ≤ R := by dsimp only [R]; nlinarith only [hsqrtH_ge, hlogL_ge]
        linarith only [hfl, (abs_le.mp hj2).1, hR2]
      have h2 : (j : ℝ) ≤ (i_hi : ℝ) := by
        have hcl := Nat.le_ceil (xstar + R)
        have hR2 : 2 ≤ R := by dsimp only [R]; nlinarith only [hsqrtH_ge, hlogL_ge]
        linarith only [hcl, (abs_le.mp hj2).2, hR2]
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hw_lb := (hwin_ratio j hj_in).1
    have hZ_ub : tiltedZ A₀ ν q ≤ (11 / 10 : ℝ) * (r₀ * G_int) := by
      have hlogH_small : 50 * Real.log L / H ≤ 1 / 10 := by
        have hsq := Real.mul_self_sqrt hH_pos.le
        rw [div_le_iff₀ hH_pos]; nlinarith only [hlogL_le_sqrtH_clean, hsqrtH_ge, hsq]
      have h1 := (abs_le.mp hZ_rel).2
      have h2 : tiltedZ A₀ ν q / (r₀ * G_int) ≤ 11 / 10 := by linarith only [h1, hlogH_small]
      exact (div_le_iff₀ (mul_pos hr0_pos hG_pos)).mp h2
    have hexp_ge : (9 / 10 : ℝ) ≤ Real.exp (-(200 / L)) * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2) := by
      rw [← Real.exp_add]
      have hsq4 : ((j : ℝ) - xstar) ^ 2 ≤ 4 := by
        rw [← sq_abs]
        have h1 : |(j : ℝ) - xstar| ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hj2 2
        linarith only [h1]
      have hα_tiny : α ≤ 1 / 1000 := by
        have h1 : q ≤ (401 / 100 : ℝ) / L := hb.q_hi
        have h2 : (401 / 100 : ℝ) / L ≤ 1 / 2000 := by rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith only [hL]
        linarith only [hα_le, h1, h2]
      have h200 : 200 / L ≤ 1 / 1000 := by rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith only [hL]
      have hsum_ge : -(1 / 10 : ℝ) ≤ -(200 / L) + -(α / 2) * ((j : ℝ) - xstar) ^ 2 := by
        nlinarith only [hsq4, hα_tiny, h200, hα_pos]
      exact le_trans (by linarith only [Real.add_one_le_exp (-(1 / 10) : ℝ)]) (Real.exp_le_exp.mpr hsum_ge)
    unfold tiltedPMF; simp only [hjA, ↓reduceIte]
    rw [div_le_div_iff₀ (by positivity) hZ_pos]
    calc 1 * tiltedZ A₀ ν q ≤ (11 / 10 : ℝ) * (r₀ * G_int) := by linarith only [hZ_ub]
      _ ≤ (11 / 10 : ℝ) * (r₀ * (3 * Real.sqrt H)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_le hr0_pos.le) (by norm_num)
      _ ≤ 4 * Real.sqrt H * ((9 / 10 : ℝ) * r₀) := by nlinarith only [hr0_pos, hsqrtH_pos]
      _ ≤ 4 * Real.sqrt H * (Real.exp (-(200 / L)) * (r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hrew : Real.exp (-(200 / L)) * (r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2))
              = (Real.exp (-(200 / L)) * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)) * r₀ := by ring
          rw [hrew]; exact mul_le_mul_of_nonneg_right hexp_ge hr0_pos.le
      _ ≤ tiltedWeight ν q j * (4 * Real.sqrt H) := by linarith only [mul_le_mul_of_nonneg_left hw_lb (by positivity : 0 ≤ 4 * Real.sqrt H)]
  -- Conclusion 5: exponential moment `(11)` bound `≤ 3 / 2`:
  have hmom : (∑ j ∈ Finset.range (A₀ + 1), tiltedPMF A₀ ν q j * Real.exp (20 * q * |(j : ℝ) - xstar|)) ≤ 3 / 2 := by
    have hsub : Finset.Icc i_lo i_hi ⊆ Finset.range (A₀ + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hj).2.trans hi_hi_le_A0))
    have hsum_eq :
        ∑ j ∈ Finset.range (A₀ + 1), tiltedPMF A₀ ν q j * Real.exp (20 * q * |(j : ℝ) - xstar|)
          = (∑ j ∈ Finset.range (A₀ + 1), tiltedWeight ν q j * Real.exp (20 * q * |(j : ℝ) - xstar|)) / tiltedZ A₀ ν q := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j ≤ A₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [tiltedPMF, hle, div_mul_eq_mul_div]
    rw [hsum_eq, div_le_iff₀ hZ_pos, ← Finset.sum_sdiff hsub, add_comm]
    -- Part A: Tail outside `[i_lo, i_hi]`: `w(j) * exp(20 q |j - xstar|)` is monotone toward `[i_lo, i_hi]`!
    have htail_mom :
        ∑ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi,
            tiltedWeight ν q j * Real.exp (20 * q * |(j : ℝ) - xstar|)
          ≤ (1 / 20 : ℝ) * tiltedZ A₀ ν q := by
      have h20qR : 20 * q * (R + 1) ≤ 25 := by
        have hq_eq : q = 1 / H := by field_simp [hH_pos.ne']; linarith only [hH_mul_q]
        have hR1 : R + 1 ≤ 11 * Real.sqrt H * Real.log L := by
          dsimp only [R]; have : (1 : ℝ) ≤ Real.sqrt H * Real.log L := by nlinarith only [hsqrtH_ge, hlogL_ge]
          linarith only [this]
        have h1 : 20 * q * (R + 1) ≤ 220 * Real.log L / Real.sqrt H := by
          rw [hq_eq]
          have hsq := Real.mul_self_sqrt hH_pos.le
          have hmul := mul_le_mul_of_nonneg_left hR1 (show 0 ≤ 20 * (1 / H) by positivity)
          have hrew : 20 * (1 / H) * (11 * Real.sqrt H * Real.log L) = 220 * Real.log L / Real.sqrt H := by
            field_simp [hH_pos.ne', hsqrtH_pos.ne']; nlinarith only [hsq]
          linarith only [hmul, hrew]
        have h2 : 220 * Real.log L / Real.sqrt H ≤ 22 := by
          rw [div_le_iff₀ hsqrtH_pos]; linarith only [hlogL_le_sqrtH_clean]
        linarith only [h1, h2]
      have hR_ge_30 : 30 ≤ R := by dsimp only [R]; nlinarith only [hsqrtH_ge, hlogL_ge]
      have hpt_out : ∀ j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi,
          tiltedWeight ν q j * Real.exp (20 * q * |(j : ℝ) - xstar|)
            ≤ r₀ * Real.exp (-48 * (Real.log L) ^ 2) := by
        intro j hj
        have hnot := (Finset.mem_sdiff.mp hj).2
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with hlt | hgt
        · -- Left tail `j < i_lo`: `k ↦ w(k) * exp(20 q (xstar - k))` is increasing on `[0, i_lo]`!
          have hmono_l : ∀ d : ℕ, d ≤ i_lo →
              tiltedWeight ν q (i_lo - d) * Real.exp (20 * q * (xstar - ((i_lo - d : ℕ) : ℝ)))
                ≤ tiltedWeight ν q i_lo * Real.exp (20 * q * (xstar - (i_lo : ℝ))) := by
            intro d hd
            induction d with
            | zero => simp
            | succ r ih =>
              refine le_trans ?_ (ih (by omega))
              set m := i_lo - (r + 1)
              have hm_succ : m + 1 = i_lo - r := by omega
              have hm_le : (m : ℝ) ≤ (i_lo : ℝ) := by exact_mod_cast (show m ≤ i_lo by omega)
              have hi_lo_le : (i_lo : ℝ) ≤ xstar - R := Nat.floor_le (by linarith only [hx_sub_R_ge1])
              have hstep : 0 ≤ Real.log (tiltedWeight ν q (m + 1)) - Real.log (tiltedWeight ν q m) - 20 * q := by
                rw [v3_log_tiltedWeight_step hν q m, hmode]
                have hlog_ge : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (xstar + 1 / 2) :=
                  Real.log_le_log (by positivity) (by push_cast; linarith only [hm_le, hi_lo_le, hR_ge_30])
                nlinarith only [hq_pos, hm_le, hi_lo_le, hR_ge_30, hlog_ge]
              have hpos1 : 0 < tiltedWeight ν q m * Real.exp (20 * q * (xstar - (m : ℝ))) :=
                mul_pos (tiltedWeight_pos hν q m) (Real.exp_pos _)
              have hpos2 : 0 < tiltedWeight ν q (m + 1) * Real.exp (20 * q * (xstar - ((m + 1 : ℕ) : ℝ))) :=
                mul_pos (tiltedWeight_pos hν q (m + 1)) (Real.exp_pos _)
              rw [← hm_succ, ← Real.exp_log hpos1, ← Real.exp_log hpos2]
              refine Real.exp_le_exp.mpr ?_
              rw [Real.log_mul (tiltedWeight_pos hν q m).ne' (Real.exp_pos _).ne',
                Real.log_mul (tiltedWeight_pos hν q (m + 1)).ne' (Real.exp_pos _).ne',
                Real.log_exp, Real.log_exp]
              push_cast; linarith only [hstep]
          have hj_le_x : (j : ℝ) ≤ xstar := by
            have h1 : (j : ℝ) ≤ (i_lo : ℝ) := by exact_mod_cast hlt.le
            have h2 : (i_lo : ℝ) ≤ xstar - R := Nat.floor_le (by linarith only [hx_sub_R_ge1])
            linarith only [h1, h2, hR_pos]
          rw [abs_of_nonpos (by linarith only [hj_le_x]), show -((j : ℝ) - xstar) = xstar - (j : ℝ) by ring]
          have hsub_eq : i_lo - (i_lo - j) = j := by omega
          have hml := hmono_l (i_lo - j) (by omega)
          rw [hsub_eq] at hml
          refine hml.trans ?_
          have hdist_lo : xstar - (i_lo : ℝ) ≤ R + 1 := by
            linarith only [Nat.lt_floor_add_one (xstar - R)]
          have he20 : Real.exp (20 * q * (xstar - (i_lo : ℝ))) ≤ Real.exp 25 :=
            Real.exp_le_exp.mpr (by nlinarith only [h20qR, hdist_lo, hq_pos])
          calc tiltedWeight ν q i_lo * Real.exp (20 * q * (xstar - (i_lo : ℝ)))
              ≤ (r₀ * Real.exp (-49 * (Real.log L) ^ 2)) * Real.exp 25 :=
                mul_le_mul htail_pt_lo he20 (Real.exp_pos _).le (by positivity)
            _ = r₀ * Real.exp (25 - 49 * (Real.log L) ^ 2) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ r₀ * Real.exp (-48 * (Real.log L) ^ 2) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hlogL_ge])) hr0_pos.le
        · -- Right tail `i_hi < j`: `k ↦ w(k) * exp(20 q (k - xstar))` is decreasing for `k ≥ i_hi`!
          have hanti_r : ∀ k : ℕ, i_hi ≤ k →
              tiltedWeight ν q k * Real.exp (20 * q * ((k : ℝ) - xstar))
                ≤ tiltedWeight ν q i_hi * Real.exp (20 * q * ((i_hi : ℝ) - xstar)) := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => exact le_rfl
            | succ m hm ih =>
              refine le_trans ?_ ih
              have hm_ge : (i_hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              have hi_hi_ge : xstar + R ≤ (i_hi : ℝ) := Nat.le_ceil _
              have hstep : Real.log (tiltedWeight ν q (m + 1)) - Real.log (tiltedWeight ν q m) + 20 * q ≤ 0 := by
                rw [v3_log_tiltedWeight_step hν q m, hmode]
                have hlog_le : Real.log (xstar + 1 / 2) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
                  Real.log_le_log (by linarith only [hx10]) (by push_cast; linarith only [hm_ge, hi_hi_ge, hR_ge_30])
                nlinarith only [hq_pos, hm_ge, hi_hi_ge, hR_ge_30, hlog_le]
              have hpos1 : 0 < tiltedWeight ν q (m + 1) * Real.exp (20 * q * (((m + 1 : ℕ) : ℝ) - xstar)) :=
                mul_pos (tiltedWeight_pos hν q (m + 1)) (Real.exp_pos _)
              have hpos2 : 0 < tiltedWeight ν q m * Real.exp (20 * q * ((m : ℝ) - xstar)) :=
                mul_pos (tiltedWeight_pos hν q m) (Real.exp_pos _)
              rw [← Real.exp_log hpos1, ← Real.exp_log hpos2]
              refine Real.exp_le_exp.mpr ?_
              rw [Real.log_mul (tiltedWeight_pos hν q (m + 1)).ne' (Real.exp_pos _).ne',
                Real.log_mul (tiltedWeight_pos hν q m).ne' (Real.exp_pos _).ne',
                Real.log_exp, Real.log_exp]
              push_cast; linarith only [hstep]
          have hj_ge_x : xstar ≤ (j : ℝ) := by
            have h1 : (i_hi : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt.le
            have h2 : xstar + R ≤ (i_hi : ℝ) := Nat.le_ceil _
            linarith only [h1, h2, hR_pos]
          rw [abs_of_nonneg (by linarith only [hj_ge_x])]
          refine (hanti_r j hgt.le).trans ?_
          have hdist_hi : (i_hi : ℝ) - xstar ≤ R + 1 := by
            linarith only [Nat.ceil_lt_add_one (show 0 ≤ xstar + R by linarith only [hx10, hR_pos])]
          have he20 : Real.exp (20 * q * ((i_hi : ℝ) - xstar)) ≤ Real.exp 25 :=
            Real.exp_le_exp.mpr (by nlinarith only [h20qR, hdist_hi, hq_pos])
          calc tiltedWeight ν q i_hi * Real.exp (20 * q * ((i_hi : ℝ) - xstar))
              ≤ (r₀ * Real.exp (-49 * (Real.log L) ^ 2)) * Real.exp 25 :=
                mul_le_mul htail_pt_hi he20 (Real.exp_pos _).le (by positivity)
            _ = r₀ * Real.exp (25 - 49 * (Real.log L) ^ 2) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ r₀ * Real.exp (-48 * (Real.log L) ^ 2) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hlogL_ge])) hr0_pos.le
      have hcard_le : (((Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi).card : ℝ) ≤ 3 * L ^ 2 := by
        have h1 : ((Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi).card ≤ A₀ + 1 :=
          (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
        have h1r : (((Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi).card : ℝ) ≤ ((A₀ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        exact h1r.trans hA0_le
      have h3L2_exp : 3 * L ^ 2 * Real.exp (-48 * (Real.log L) ^ 2) ≤ 1 / 20 := by
        have hlog3 : Real.log (3 * L ^ 2) ≤ 47 * (Real.log L) ^ 2 := by
          rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]
          have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
          push_cast; nlinarith only [h3, hlogL_ge]
        have h1 : 3 * L ^ 2 * Real.exp (-48 * (Real.log L) ^ 2) ≤ Real.exp (-(Real.log L) ^ 2) := by
          rw [← Real.exp_log (by positivity : 0 < 3 * L ^ 2), ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [hlog3])
        have h2 : Real.exp (-(Real.log L) ^ 2) ≤ Real.exp (-10) :=
          Real.exp_le_exp.mpr (by nlinarith only [hlogL_ge])
        have h3 : Real.exp (-10 : ℝ) ≤ 1 / 20 := by
          rw [Real.exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 3
          norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
        linarith only [h1, h2, h3]
      have hG2 : 2 ≤ G_int := by linarith only [hG_ge, hsqrtH_ge]
      calc _ ≤ ∑ _j ∈ (Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi, (r₀ * Real.exp (-48 * (Real.log L) ^ 2)) :=
            Finset.sum_le_sum hpt_out
        _ = (((Finset.range (A₀ + 1)) \ Finset.Icc i_lo i_hi).card : ℝ) * (r₀ * Real.exp (-48 * (Real.log L) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * L ^ 2 * Real.exp (-48 * (Real.log L) ^ 2)) * r₀ := by
            have := mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ r₀ * Real.exp (-48 * (Real.log L) ^ 2))
            linarith only [this]
        _ ≤ (1 / 20 : ℝ) * r₀ := mul_le_mul_of_nonneg_right h3L2_exp hr0_pos.le
        _ ≤ (1 / 20 : ℝ) * ((1 / 2 : ℝ) * (r₀ * G_int)) := by nlinarith only [hr0_pos, hG2]
        _ ≤ (1 / 20 : ℝ) * tiltedZ A₀ ν q := mul_le_mul_of_nonneg_left hZ_ge_half (by norm_num)
    -- Part B: Window `[i_lo, i_hi]`: split into `|j - xstar| ≤ 5 √H` (`exp(20 q |t|) ≤ 4/3`) and `5 √H < |j - xstar|`!
    have hwin_mom :
        ∑ j ∈ Finset.Icc i_lo i_hi, tiltedWeight ν q j * Real.exp (20 * q * |(j : ℝ) - xstar|)
          ≤ (29 / 20 : ℝ) * tiltedZ A₀ ν q := by
      let W_in : Finset ℕ := (Finset.Icc i_lo i_hi).filter (fun j : ℕ => |(j : ℝ) - xstar| ≤ 5 * Real.sqrt H)
      let W_out : Finset ℕ := (Finset.Icc i_lo i_hi).filter (fun j : ℕ => ¬ |(j : ℝ) - xstar| ≤ 5 * Real.sqrt H)
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc i_lo i_hi) (fun j : ℕ => |(j : ℝ) - xstar| ≤ 5 * Real.sqrt H)]
      -- Inner sum `W_in`: `exp(20 q |j - xstar|) ≤ exp(1/4) ≤ 4/3`:
      have hIn_le :
          ∑ j ∈ W_in, tiltedWeight ν q j * Real.exp (20 * q * |(j : ℝ) - xstar|)
            ≤ (4 / 3 : ℝ) * tiltedZ A₀ ν q := by
        have h43 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
          have h1 : 3 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith only [Real.add_one_le_exp (-(1 / 4 : ℝ))]
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 4 : ℝ)).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
          linarith only [h2]
        have hpt : ∀ j ∈ W_in, tiltedWeight ν q j * Real.exp (20 * q * |(j : ℝ) - xstar|)
            ≤ (4 / 3 : ℝ) * tiltedWeight ν q j := fun j hj => by
          have hbd : |(j : ℝ) - xstar| ≤ 5 * Real.sqrt H := (Finset.mem_filter.mp hj).2
          have h20 : 20 * q * |(j : ℝ) - xstar| ≤ 1 / 4 := by
            have h1 : 20 * q * |(j : ℝ) - xstar| ≤ 100 / Real.sqrt H := by
              have hq_eq : q = 1 / H := by field_simp [hH_pos.ne']; linarith only [hH_mul_q]
              have hmul := mul_le_mul_of_nonneg_left hbd (show 0 ≤ 20 * q by positivity)
              have hsq := Real.mul_self_sqrt hH_pos.le
              have hrew : 20 * (1 / H) * (5 * Real.sqrt H) = 100 / Real.sqrt H := by
                field_simp [hH_pos.ne', hsqrtH_pos.ne']; nlinarith only [hsq]
              calc 20 * q * |(j : ℝ) - xstar| ≤ 20 * q * (5 * Real.sqrt H) := hmul
                _ = 20 * (1 / H) * (5 * Real.sqrt H) := by rw [hq_eq]
                _ = 100 / Real.sqrt H := hrew
            have h2 : 100 / Real.sqrt H ≤ 1 / 4 := by rw [div_le_div_iff₀ hsqrtH_pos (by norm_num)]; linarith only [hsqrtH_ge]
            linarith only [h1, h2]
          have he : Real.exp (20 * q * |(j : ℝ) - xstar|) ≤ 4 / 3 := (Real.exp_le_exp.mpr h20).trans h43
          nlinarith only [he, tiltedWeight_pos hν q j]
        calc _ ≤ ∑ j ∈ W_in, (4 / 3 : ℝ) * tiltedWeight ν q j := Finset.sum_le_sum hpt
          _ = (4 / 3 : ℝ) * ∑ j ∈ W_in, tiltedWeight ν q j := (Finset.mul_sum _ _ _).symm
          _ ≤ (4 / 3 : ℝ) * tiltedZ A₀ ν q := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              unfold tiltedZ
              refine Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hsub)
                fun j _ _ => (tiltedWeight_pos hν q j).le
      -- Outer window `W_out`: complete square at `c_+ = xstar + 20 q / α`, `c_- = xstar - 20 q / α`!
      -- Even simpler: for EVERY `j ∈ W_out`, `|j - xstar| > 5 √H`, so `exp(-α (j - x_*)^2 / 2 + 20 q |j - x_*|)
      -- ≤ exp(-(q / 3) (j - x_*)^2) ≤ ∫_{|x - x_*| ∈ ...}` — use `gaussian_sum_approx` at `α' = 2 q / 3`?
      -- No: direct Riemann-sum integral bound! For `j > xstar + 5 √H`:
      -- `exp(-(q/3)(j - x_*)^2) ≤ ∫ x in (j - 1)..j, exp(-(q/3)(x - x_*)^2)` (decreasing integrand!),
      -- summing over `j ∈ W_out` with `j > xstar + 5 √H` gives `≤ ∫_{xstar + 5 √H - 1}^∞ exp(-(q/3)(x - x_*)^2) dx`
      -- `≤ (3 / (2 q * 4 √H)) * exp(-(q/3) * 16 H) ≤ √H * exp(-5) ≤ (1 / 100) * G_int`!!
      have hOut_le :
          ∑ j ∈ W_out, tiltedWeight ν q j * Real.exp (20 * q * |(j : ℝ) - xstar|)
            ≤ (1 / 10 : ℝ) * tiltedZ A₀ ν q := by
        -- Compare each `j ∈ W_out` with `r₀ * exp(1) * exp(-(q / 3) * (j - xstar)^2)`:
        have hpt_out2 : ∀ j ∈ W_out,
            tiltedWeight ν q j * Real.exp (20 * q * |(j : ℝ) - xstar|)
              ≤ 2 * r₀ * Real.exp (-(q / 3) * ((j : ℝ) - xstar) ^ 2) := fun j hj => by
          have hj_in : j ∈ Finset.Icc i_lo i_hi := (Finset.mem_filter.mp hj).1
          have hgt5 : 5 * Real.sqrt H < |(j : ℝ) - xstar| := lt_of_not_ge (Finset.mem_filter.mp hj).2
          have hw := (hwin_ratio j hj_in).2
          have hexp_le : 200 / L - (α / 2) * ((j : ℝ) - xstar) ^ 2 + 20 * q * |(j : ℝ) - xstar|
              ≤ 200 / L - (q / 3) * ((j : ℝ) - xstar) ^ 2 := by
            have hsq : ((j : ℝ) - xstar) ^ 2 = |(j : ℝ) - xstar| ^ 2 := (sq_abs _).symm
            have h120 : 120 ≤ |(j : ℝ) - xstar| := by linarith only [hgt5, hsqrtH_ge]
            have h20a : 20 * |(j : ℝ) - xstar| ≤ (1 / 6 : ℝ) * |(j : ℝ) - xstar| ^ 2 := by
              nlinarith only [h120, abs_nonneg ((j : ℝ) - xstar)]
            have h20 : 20 * q * |(j : ℝ) - xstar| ≤ (q / 6) * ((j : ℝ) - xstar) ^ 2 := by
              have hmul := mul_le_mul_of_nonneg_left h20a hq_pos.le
              rw [← hsq] at hmul; linarith only [hmul]
            have hα_term : (q / 2) * ((j : ℝ) - xstar) ^ 2 ≤ (α / 2) * ((j : ℝ) - xstar) ^ 2 := by
              have := mul_le_mul_of_nonneg_right hα_ge (sq_nonneg ((j : ℝ) - xstar))
              linarith only [this]
            linarith only [h20, hα_term]
          have he200 : Real.exp (200 / L) ≤ 2 := by
            have h400 : 400 / L ≤ 1 := by rw [div_le_one hL_pos]; linarith only [hL]
            linarith only [hexp_200_hi, h400]
          calc tiltedWeight ν q j * Real.exp (20 * q * |(j : ℝ) - xstar|)
              ≤ (Real.exp (200 / L) * (r₀ * Real.exp (-(α / 2) * ((j : ℝ) - xstar) ^ 2)))
                  * Real.exp (20 * q * |(j : ℝ) - xstar|) :=
                mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
            _ = r₀ * Real.exp (200 / L - (α / 2) * ((j : ℝ) - xstar) ^ 2 + 20 * q * |(j : ℝ) - xstar|) := by
                rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
            _ ≤ r₀ * Real.exp (200 / L - (q / 3) * ((j : ℝ) - xstar) ^ 2) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hr0_pos.le
            _ = Real.exp (200 / L) * r₀ * Real.exp (-(q / 3) * ((j : ℝ) - xstar) ^ 2) := by
                rw [show 200 / L - (q / 3) * ((j : ℝ) - xstar) ^ 2 = 200 / L + -(q / 3) * ((j : ℝ) - xstar) ^ 2 by ring,
                  Real.exp_add]; ring
            _ ≤ 2 * r₀ * Real.exp (-(q / 3) * ((j : ℝ) - xstar) ^ 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he200 hr0_pos.le) (Real.exp_pos _).le
        -- Split `W_out` into `W_R` (`j > xstar + 5 √H`) and `W_L` (`j < xstar - 5 √H`), bound each by `integral_Ioi_gauss_shifted_le`!
        let ψ : ℝ → ℝ := fun x => Real.exp (-(q / 3) * (x - xstar) ^ 2)
        have hψ_int : MeasureTheory.Integrable ψ MeasureTheory.volume :=
          (integrable_exp_neg_mul_sq (by positivity : 0 < q / 3)).comp_sub_right xstar
        have hR_sum :
            ∑ j ∈ W_out.filter (fun j : ℕ => xstar < (j : ℝ)), ψ (j : ℝ)
              ≤ ∫ x in Set.Ioi (xstar + 4 * Real.sqrt H), ψ x := by
          have hstep : ∀ j ∈ W_out.filter (fun j : ℕ => xstar < (j : ℝ)),
              ψ (j : ℝ) ≤ ∫ x in Set.Ioc ((j : ℝ) - 1) (j : ℝ), ψ x := fun j hj => by
            have h1 : xstar < (j : ℝ) := (Finset.mem_filter.mp hj).2
            have h2 : 5 * Real.sqrt H < |(j : ℝ) - xstar| := lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
            rw [abs_of_pos (by linarith only [h1])] at h2
            have hmono : ∀ x ∈ Set.Ioc ((j : ℝ) - 1) (j : ℝ), ψ (j : ℝ) ≤ ψ x := fun x hx => by
              dsimp only [ψ]; refine Real.exp_le_exp.mpr ?_
              have hle : (x - xstar) ^ 2 ≤ ((j : ℝ) - xstar) ^ 2 := by
                nlinarith only [hx.1, hx.2, h2, hsqrtH_ge]
              nlinarith only [hle, hq_pos]
            have hconst : ∫ _x in Set.Ioc ((j : ℝ) - 1) (j : ℝ), ψ (j : ℝ) = ψ (j : ℝ) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
                show (j : ℝ) - ((j : ℝ) - 1) = 1 by ring, one_mul]
            rw [← hconst]
            exact MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (by simp))
              hψ_int.integrableOn measurableSet_Ioc hmono
          have hdisj : Set.PairwiseDisjoint (W_out.filter (fun j : ℕ => xstar < (j : ℝ)) : Set ℕ)
              (fun j => Set.Ioc ((j : ℝ) - 1) (j : ℝ)) := by
            intro j₁ _ j₂ _ hne
            change Disjoint _ _
            rw [Set.disjoint_left]; intro x hx1 hx2
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : ((j₁ : ℝ)) ≤ (j₂ : ℝ) - 1 := by
                have : j₁ + 1 ≤ j₂ := hlt
                have hcast : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast this
                push_cast at hcast; linarith only [hcast]
              linarith only [hx1.2, hx2.1, this]
            · have : ((j₂ : ℝ)) ≤ (j₁ : ℝ) - 1 := by
                have : j₂ + 1 ≤ j₁ := hgt
                have hcast : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast this
                push_cast at hcast; linarith only [hcast]
              linarith only [hx2.2, hx1.1, this]
          have hsub_u : (⋃ j ∈ W_out.filter (fun j : ℕ => xstar < (j : ℝ)), Set.Ioc ((j : ℝ) - 1) (j : ℝ))
              ⊆ Set.Ioi (xstar + 4 * Real.sqrt H) := by
            intro x hx
            rcases Set.mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
            have h1 : xstar < (j : ℝ) := (Finset.mem_filter.mp hj).2
            have h2 : 5 * Real.sqrt H < |(j : ℝ) - xstar| := lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
            rw [abs_of_pos (by linarith only [h1])] at h2
            exact Set.mem_Ioi.mpr (by linarith only [hxj.1, h2, hsqrtH_ge])
          calc ∑ j ∈ W_out.filter (fun j : ℕ => xstar < (j : ℝ)), ψ (j : ℝ)
              ≤ ∑ j ∈ W_out.filter (fun j : ℕ => xstar < (j : ℝ)), ∫ x in Set.Ioc ((j : ℝ) - 1) (j : ℝ), ψ x :=
                Finset.sum_le_sum hstep
            _ = ∫ x in ⋃ j ∈ W_out.filter (fun j : ℕ => xstar < (j : ℝ)), Set.Ioc ((j : ℝ) - 1) (j : ℝ), ψ x :=
                (MeasureTheory.integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj
                  (fun _ _ => hψ_int.integrableOn)).symm
            _ ≤ ∫ x in Set.Ioi (xstar + 4 * Real.sqrt H), ψ x :=
                MeasureTheory.setIntegral_mono_set hψ_int.integrableOn
                  (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
                  (Filter.Eventually.of_forall hsub_u)
        have hL_sum :
            ∑ j ∈ W_out.filter (fun j : ℕ => ¬ xstar < (j : ℝ)), ψ (j : ℝ)
              ≤ ∫ x in Set.Iic (xstar - 4 * Real.sqrt H), ψ x := by
          have hstep : ∀ j ∈ W_out.filter (fun j : ℕ => ¬ xstar < (j : ℝ)),
              ψ (j : ℝ) ≤ ∫ x in Set.Ioc (j : ℝ) ((j : ℝ) + 1), ψ x := fun j hj => by
            have h1 : (j : ℝ) ≤ xstar := not_lt.mp (Finset.mem_filter.mp hj).2
            have h2 : 5 * Real.sqrt H < |(j : ℝ) - xstar| := lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
            rw [abs_of_nonpos (by linarith only [h1])] at h2
            have hmono : ∀ x ∈ Set.Ioc (j : ℝ) ((j : ℝ) + 1), ψ (j : ℝ) ≤ ψ x := fun x hx => by
              dsimp only [ψ]; refine Real.exp_le_exp.mpr ?_
              have hle : (x - xstar) ^ 2 ≤ ((j : ℝ) - xstar) ^ 2 := by
                nlinarith only [hx.1, hx.2, h2, hsqrtH_ge]
              nlinarith only [hle, hq_pos]
            have hconst : ∫ _x in Set.Ioc (j : ℝ) ((j : ℝ) + 1), ψ (j : ℝ) = ψ (j : ℝ) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
                show (j : ℝ) + 1 - (j : ℝ) = 1 by ring, one_mul]
            rw [← hconst]
            exact MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (by simp))
              hψ_int.integrableOn measurableSet_Ioc hmono
          have hdisj : Set.PairwiseDisjoint (W_out.filter (fun j : ℕ => ¬ xstar < (j : ℝ)) : Set ℕ)
              (fun j => Set.Ioc (j : ℝ) ((j : ℝ) + 1)) := by
            intro j₁ _ j₂ _ hne
            change Disjoint _ _
            rw [Set.disjoint_left]; intro x hx1 hx2
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : ((j₁ : ℝ)) + 1 ≤ (j₂ : ℝ) := by
                have : j₁ + 1 ≤ j₂ := hlt
                have hcast : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast this
                push_cast at hcast; exact hcast
              linarith only [hx1.2, hx2.1, this]
            · have : ((j₂ : ℝ)) + 1 ≤ (j₁ : ℝ) := by
                have : j₂ + 1 ≤ j₁ := hgt
                have hcast : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast this
                push_cast at hcast; exact hcast
              linarith only [hx2.2, hx1.1, this]
          have hsub_u : (⋃ j ∈ W_out.filter (fun j : ℕ => ¬ xstar < (j : ℝ)), Set.Ioc (j : ℝ) ((j : ℝ) + 1))
              ⊆ Set.Iic (xstar - 4 * Real.sqrt H) := by
            intro x hx
            rcases Set.mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
            have h1 : (j : ℝ) ≤ xstar := not_lt.mp (Finset.mem_filter.mp hj).2
            have h2 : 5 * Real.sqrt H < |(j : ℝ) - xstar| := lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
            rw [abs_of_nonpos (by linarith only [h1])] at h2
            exact Set.mem_Iic.mpr (by linarith only [hxj.2, h2, hsqrtH_ge])
          calc ∑ j ∈ W_out.filter (fun j : ℕ => ¬ xstar < (j : ℝ)), ψ (j : ℝ)
              ≤ ∑ j ∈ W_out.filter (fun j : ℕ => ¬ xstar < (j : ℝ)), ∫ x in Set.Ioc (j : ℝ) ((j : ℝ) + 1), ψ x :=
                Finset.sum_le_sum hstep
            _ = ∫ x in ⋃ j ∈ W_out.filter (fun j : ℕ => ¬ xstar < (j : ℝ)), Set.Ioc (j : ℝ) ((j : ℝ) + 1), ψ x :=
                (MeasureTheory.integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj
                  (fun _ _ => hψ_int.integrableOn)).symm
            _ ≤ ∫ x in Set.Iic (xstar - 4 * Real.sqrt H), ψ x :=
                MeasureTheory.setIntegral_mono_set hψ_int.integrableOn
                  (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
                  (Filter.Eventually.of_forall hsub_u)
        have htail_R := integral_Ioi_gauss_shifted_le (α := 2 * q / 3) (R := 4 * Real.sqrt H) (by positivity) (by positivity) xstar
        have htail_L := integral_Iic_gauss_shifted_le (α := 2 * q / 3) (R := 4 * Real.sqrt H) (by positivity) (by positivity) xstar
        have hψ_rew : (fun x : ℝ => Real.exp (-(2 * q / 3 / 2) * (x - xstar) ^ 2)) = ψ := by
          ext x; dsimp only [ψ]; congr 1; ring
        rw [hψ_rew] at htail_R htail_L
        have htail_num : (1 / (2 * q / 3 * (4 * Real.sqrt H))) * Real.exp (-(2 * q / 3 / 2) * (4 * Real.sqrt H) ^ 2)
            ≤ (1 / 100 : ℝ) * G_int := by
          have hpre : 1 / (2 * q / 3 * (4 * Real.sqrt H)) = (3 / 8 : ℝ) * Real.sqrt H := by
            have hsq := Real.mul_self_sqrt hH_pos.le
            have hq_eq : q = 1 / H := by field_simp [hH_pos.ne']; linarith only [hH_mul_q]
            rw [hq_eq]; field_simp [hH_pos.ne', hsqrtH_pos.ne']; nlinarith only [hsq]
          have hexp_eq : -(2 * q / 3 / 2) * (4 * Real.sqrt H) ^ 2 = -(16 / 3 : ℝ) := by
            rw [mul_pow, Real.sq_sqrt hH_pos.le]
            have : -(2 * q / 3 / 2) * (4 ^ 2 * H) = -(16 / 3 : ℝ) * (H * q) := by ring
            rw [this, hH_mul_q, mul_one]
          have he5 : Real.exp (-(16 / 3 : ℝ)) ≤ 1 / 50 := by
            rw [Real.exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 3) 5
            norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
          rw [hpre, hexp_eq]
          have h1 : (3 / 8 : ℝ) * Real.sqrt H * Real.exp (-(16 / 3 : ℝ)) ≤ (3 / 400 : ℝ) * Real.sqrt H := by
            have := mul_le_mul_of_nonneg_left he5 (show 0 ≤ (3 / 8 : ℝ) * Real.sqrt H by positivity)
            linarith only [this]
          nlinarith only [h1, hG_ge, hsqrtH_pos]
        have hsum_W_out : ∑ j ∈ W_out, ψ (j : ℝ) ≤ (1 / 50 : ℝ) * G_int := by
          rw [← Finset.sum_filter_add_sum_filter_not W_out (fun j : ℕ => xstar < (j : ℝ))]
          linarith only [hR_sum, hL_sum, htail_R, htail_L, htail_num]
        calc ∑ j ∈ W_out, tiltedWeight ν q j * Real.exp (20 * q * |(j : ℝ) - xstar|)
            ≤ ∑ j ∈ W_out, (2 * r₀ * ψ (j : ℝ)) := Finset.sum_le_sum hpt_out2
          _ = 2 * r₀ * ∑ j ∈ W_out, ψ (j : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * r₀ * ((1 / 50 : ℝ) * G_int) := mul_le_mul_of_nonneg_left hsum_W_out (by positivity)
          _ ≤ (1 / 10 : ℝ) * ((1 / 2 : ℝ) * (r₀ * G_int)) := by nlinarith only [hr0_pos, hG_pos]
          _ ≤ (1 / 10 : ℝ) * tiltedZ A₀ ν q := mul_le_mul_of_nonneg_left hZ_ge_half (by norm_num)
      linarith only [hIn_le, hOut_le, hZ_pos]
    linarith only [hwin_mom, htail_mom, hZ_pos]
  exact ⟨hZ_rel, hmean_close, hleft_tail, hcenter_lb, hmom⟩

end ChiGnpE2E
