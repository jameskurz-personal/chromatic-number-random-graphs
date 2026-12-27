module

public import ChiGnpE2E.V3LargeSupplyLower
public import ChiGnpE2E.V3LargeSupplyUpper
public import ChiGnpE2E.Theorem15Part1LLNAndCLT

/-!
# Large-Supply Tilt: the Three-Regime Dichotomy for `1 ≤ p log n ≤ 4` (Paper 13 v3, Section 11.4)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

In the large-supply regime `μ_a > n / (log n)^{50}`, `1 ≤ p log n ≤ 4`, with the shared deterministic
centre `z = v3ZCenter n p` and width `σ = v3Sigma n p` for `G(n, p)` and `G(n, m)`, `m = ⌊p C(n,2)⌋`:

* `v3_large_supply_cdf_gnm`, `v3_large_supply_cdf_gnp`: finite-sample, uniform-in-`k` sandwich of
  `P(χ ≤ k)` between normal distribution functions;
* `v3_large_supply_two_point`: `σ → 0` gives two-point concentration;
* `v3_large_supply_rounded_normal`: `σ → t ∈ (0, ∞)`, `z - ⌊z⌋ → u` gives `χ - ⌊z⌋ ⇒ ⌈u + t Z⌉`;
* `v3_large_supply_gaussian`: `σ → ∞` gives `(χ - z) / σ ⇒ N(0, 1)`;
* `v3_large_supply_trichotomy`: the three regimes together;
* `v3_large_supply_bounded_concentration_iff`: concentration on boundedly many integers iff `σ → 0`.

All limits are along an arbitrary filter, so they apply to any subsequence of `n`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- The normal cdf of `V3LaplaceCLT` is the library's `stdNormalCDF`. -/
theorem v3StdNormalCDF_eq (t : ℝ) : v3StdNormalCDF t = stdNormalCDF t := rfl

/-- Linearisation around the shared centre: `Pot(k) = D (k - z_n)(1 + O(1/L))` and
`√R₀(k) = σ_n D (1 + o(1))` within `L^60` of `z_n`. -/
theorem v3ls_linearise {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n : ℕ) (p : ℝ), V3LSHyp n p L₀ →
      0 < v3D n p ∧ v3L n ≤ v3D n p ∧ 0 < v3Sigma n p ∧ v3Sigma n p ≤ (v3L n) ^ 50
        ∧ (v3L n) ^ 60 + 1 ≤ v3ZCenter n p ∧
      ∀ k : ℕ, |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60 →
        |v3TiltedPot n p k - v3D n p * ((k : ℝ) - v3ZCenter n p)|
            ≤ δ * |(k : ℝ) - v3ZCenter n p| * v3D n p
        ∧ |v3LSRoot n p k - v3Sigma n p * v3D n p| ≤ δ * v3Sigma n p * v3D n p := by
  set δ₁ := min (δ / 8) (1 / 8)
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (by norm_num)
  have hδ₁8 : δ₁ ≤ δ / 8 := min_le_left _ _
  have hδ₁1 : δ₁ ≤ 1 / 8 := min_le_right _ _
  obtain ⟨X₁, hX₁, H₁⟩ := v3ls_log_pow_le_sqrt 201 1 hδ₁
  obtain ⟨X₂, H₂⟩ := v3ls_poly_le_exp (10 ^ 3) 70 (c := 1 / 2) (ε := δ₁) (by norm_num) hδ₁
  refine ⟨max (10 ^ 6) (max X₁ (max X₂ (20 / δ))), le_max_left _ _, fun n p h => ?_⟩
  have hL₀ : (10 ^ 6 : ℝ) ≤ max (10 ^ 6) (max X₁ (max X₂ (20 / δ))) := le_max_left _ _
  have hb := h.bounds hL₀
  obtain ⟨hn1, hL, hp0, hp5, hpl, hph, hμ, hμn⟩ := h.basic hL₀
  have hLge := h.L_ge
  have hLX₁ : X₁ ≤ v3L n := ((le_max_left _ _).trans (le_max_right _ _)).trans hLge
  have hLX₂ : X₂ ≤ v3L n :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hLge
  have hLδ : 20 / δ ≤ v3L n :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hLge
  have hlogs := H₁ _ hLX₁
  have hpoly := H₂ _ hLX₂
  have hLpos : 0 < v3L n := by linarith
  have hL1 : 1 ≤ v3L n := by linarith
  have hs : Real.exp (1 / 2 * v3L n) = Real.sqrt n := by rw [v3ls_sqrt_n hLpos]; congr 1; ring
  rw [hs] at hpoly
  rw [pow_one] at hlogs
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hpow : ∀ a b : ℕ, a ≤ b → (v3L n) ^ a ≤ (v3L n) ^ b :=
    fun a b hab => pow_le_pow_right₀ hL1 hab
  have hL70s : 10 ^ 3 * (v3L n) ^ 70 ≤ Real.sqrt n :=
    hpoly.trans (by nlinarith only [hδ₁1, hspos])
  have hmu := h.mu_lo
  change (n : ℝ) / (v3L n) ^ 50 < v3LSMu n p at hmu
  have hp4 : p * v3L n ≤ 4 := h.p_hi
  obtain ⟨-, -, hz1, hz2, hz0, hzk⟩ := v3ZCenter_spec_large_supply hb hp0 hp4 h.mu_lo
  have hDlo := hb.D_lo
  have hD : 0 < v3D n p := lt_of_lt_of_le (by positivity) hDlo
  have hDL : v3L n ≤ v3D n p := by
    refine le_trans ?_ hDlo
    have : v3L n * 4 ≤ v3L n * (v3L n) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hL]) hLpos.le
    linarith
  -- `ρ`
  set μ := v3LSMu n p
  set Tp := v3TProxy n p (v3ACut n p)
  have hs0 : 0 < v3S0 n p := lt_of_lt_of_le (by positivity) hb.s0_range_lo
  have hH : 0 < v3H p := lt_of_lt_of_le (by positivity) hb.H_lo
  have hTp : 0 < Tp := by simp only [Tp]; unfold v3TProxy; positivity
  have hρdef : v3RhoProxy n p = Tp / μ := rfl
  set ρ := v3RhoProxy n p
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρle : ρ ≤ δ₁ := by
    refine hb.rho_le.trans ((div_le_iff₀ hspos).mpr (le_trans ?_ hpoly))
    have := hpow 49 70 (by norm_num); have : 0 ≤ (v3L n) ^ 70 := by positivity
    linarith
  have hlog1 : Real.log (1 + ρ) ≤ ρ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ρ by linarith); linarith
  have hlog2 : ρ * (1 - δ₁) ≤ Real.log (1 + ρ) := by
    have e1 := (abs_le.mp (log_one_add_sub_abs_le (t := ρ) (by
      rw [abs_of_pos hρ]; linarith))).1
    nlinarith only [e1, hρle, hρ]
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hσD : v3Sigma n p * v3D n p = Real.sqrt μ * Real.log (1 + ρ) := by
    unfold v3Sigma; exact div_mul_cancel₀ _ hD.ne'
  have hlog0 : 0 < Real.log (1 + ρ) := Real.log_pos (by linarith)
  have hσpos : 0 < v3Sigma n p := by
    unfold v3Sigma; exact div_pos (mul_pos hsμ hlog0) hD
  have hσ0 : 0 ≤ v3Sigma n p := hσpos.le
  have hσle : v3Sigma n p ≤ (v3L n) ^ 50 := by
    have h0 : Real.sqrt n / (v3L n) ^ 25 ≤ Real.sqrt μ := by
      rw [Real.le_sqrt (by positivity) hμ.le, div_pow, sq, hs2, ← pow_mul]; exact hmu.le
    have e1 : v3Sigma n p * v3D n p ≤ Real.sqrt μ * ρ := by
      rw [hσD]; exact mul_le_mul_of_nonneg_left hlog1 hsμ.le
    have e2 : Real.sqrt μ * ρ * Real.sqrt μ = Tp := by
      rw [hρdef]
      calc Real.sqrt μ * (Tp / μ) * Real.sqrt μ = (Real.sqrt μ * Real.sqrt μ) * (Tp / μ) := by ring
        _ = Tp := by rw [Real.mul_self_sqrt hμ.le]; field_simp
    have e3 : Tp ≤ 10 ^ 4 * Real.sqrt n := by
      refine hb.TProxy_le.trans (div_le_self (by positivity) ?_)
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (by rw [Real.one_le_sqrt]; exact hL1)
    have e4 : Real.sqrt μ * ρ ≤ 10 ^ 4 * (v3L n) ^ 25 := by
      refine le_of_mul_le_mul_right ?_ hsμ
      rw [e2]
      refine e3.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [div_le_iff₀ (by positivity)] at h0; linarith
    have e5 : v3Sigma n p ≤ v3Sigma n p * v3D n p :=
      le_mul_of_one_le_right hσ0 (hL1.trans hDL)
    have e6 : 10 ^ 4 * (v3L n) ^ 25 ≤ (v3L n) ^ 50 := by
      have : (10 : ℝ) ^ 4 ≤ (v3L n) ^ 25 := by
        calc (10 : ℝ) ^ 4 ≤ v3L n := by linarith
          _ = (v3L n) ^ 1 := (pow_one _).symm
          _ ≤ _ := hpow 1 25 (by norm_num)
      calc 10 ^ 4 * (v3L n) ^ 25 ≤ (v3L n) ^ 25 * (v3L n) ^ 25 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    linarith
  refine ⟨hD, hDL, hσpos, hσle, ?_, fun k hk => ?_⟩
  · -- the centre is far from the origin
    refine le_trans ?_ hz1
    have e1 : (n : ℝ) / (v3S0 n p + 1) - 1 ≤ (v3BandLo n p : ℝ) := by
      unfold v3BandLo; linarith [Nat.lt_floor_add_one ((n : ℝ) / (v3S0 n p + 1))]
    refine le_trans ?_ e1
    have e2 : (v3L n) ^ 60 + 2 ≤ (n : ℝ) / (v3S0 n p + 1) := by
      rw [le_div_iff₀ (by linarith)]
      have f1 : v3S0 n p + 1 ≤ 3 * (v3L n) ^ 2 := by
        have := hb.s0_range_hi; have : (1 : ℝ) ≤ (v3L n) ^ 2 := one_le_pow₀ hL1; linarith
      have f2 : (v3L n) ^ 60 + 2 ≤ 3 * (v3L n) ^ 60 := by
        have : (1 : ℝ) ≤ (v3L n) ^ 60 := one_le_pow₀ hL1; linarith
      calc ((v3L n) ^ 60 + 2) * (v3S0 n p + 1) ≤ (3 * (v3L n) ^ 60) * (3 * (v3L n) ^ 2) :=
            mul_le_mul f2 f1 (by linarith) (by positivity)
        _ = 9 * (v3L n) ^ 62 := by ring
        _ ≤ 10 ^ 3 * (v3L n) ^ 70 := by
            have := hpow 62 70 (by norm_num); have : 0 ≤ (v3L n) ^ 70 := by positivity
            linarith
        _ ≤ Real.sqrt n := hL70s
        _ ≤ Real.sqrt n * Real.sqrt n := le_mul_of_one_le_right hspos.le (by
            refine le_trans ?_ hL70s
            have : (1 : ℝ) ≤ (v3L n) ^ 70 := one_le_pow₀ hL1; linarith)
        _ = n := hs2
    linarith
  · obtain ⟨hk1, hk2, hks⟩ := hzk k hk
    constructor
    · -- potential slope
      have hstep : ∀ i, v3BandLo n p ≤ i → i < v3BandHi n p →
          v3D n p - 5 * (v3L n) ^ 2 ≤ v3TiltedPot n p (i + 1) - v3TiltedPot n p i
          ∧ v3TiltedPot n p (i + 1) - v3TiltedPot n p i ≤ v3D n p + 5 * (v3L n) ^ 2 := by
        intro i hi1 hi2
        have := (v3TiltedPot_step_k_asymptotic hb h.mu_lo hi1 hi2.le).1
        exact ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩
      have hk1' : (v3BandLo n p : ℝ) ≤ k := by exact_mod_cast hk1
      have hk2' : (k : ℝ) ≤ v3BandHi n p := by exact_mod_cast hk2
      have h5 : 5 * (v3L n) ^ 2 ≤ δ * v3D n p := by
        have f1 : 20 ≤ v3L n * δ := (div_le_iff₀ hδ).mp hLδ
        have f2 := mul_le_mul_of_nonneg_left hDlo hδ.le
        have f3 : 20 * (v3L n) ^ 2 ≤ v3L n * δ * (v3L n) ^ 2 :=
          mul_le_mul_of_nonneg_right f1 (by positivity)
        nlinarith only [f2, f3]
      rcases le_total (v3ZCenter n p) (k : ℝ) with hle | hle
      · obtain ⟨g1, g2⟩ := v3Pwl_slope_bounds (v3TiltedPot n p) hstep hz1 hle hk2'
        rw [v3Pwl_nat, hz0, sub_zero] at g1 g2
        have h0 : 0 ≤ (k : ℝ) - v3ZCenter n p := by linarith
        have h6 := mul_le_mul_of_nonneg_right h5 h0
        rw [abs_of_nonneg h0]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · obtain ⟨g1, g2⟩ := v3Pwl_slope_bounds (v3TiltedPot n p) hstep hk1' hle hz2
        rw [v3Pwl_nat, hz0, zero_sub] at g1 g2
        have h0 : 0 ≤ v3ZCenter n p - (k : ℝ) := by linarith
        have h6 := mul_le_mul_of_nonneg_right h5 h0
        rw [abs_of_nonpos (by linarith : (k : ℝ) - v3ZCenter n p ≤ 0)]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · -- demand root
      have hklo := (v3Band_basic hb).1
      have hr := v3_top_pmf_ratio_v3TProxy (A₀ := v3ACut n p - 1) hb le_rfl (Nat.sub_le _ _)
        (by omega : 1 ≤ k) hks
      set θ := Real.log ((k : ℝ) * v3PiExtrap (v3ACut n p - 1) (v3q p) ((n : ℝ) / (k : ℝ))
        (v3ACut n p) / Tp)
      have hθ : |θ| ≤ δ₁ := by
        refine hr.trans ?_
        have f1 : Real.sqrt (v3L n) / Real.sqrt (401 / 100) ≤ Real.sqrt (v3H p) := by
          rw [← Real.sqrt_div' _ (by norm_num)]; exact Real.sqrt_le_sqrt hb.H_lo
        have f2 : Real.sqrt (401 / 100) ≤ 201 / 100 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have f3 : 0 < Real.sqrt (v3H p) := Real.sqrt_pos.mpr hH
        have f4 : Real.sqrt (v3L n) ≤ 201 / 100 * Real.sqrt (v3H p) := by
          rw [div_le_iff₀ (by positivity)] at f1
          nlinarith only [f1, mul_le_mul_of_nonneg_left f2 f3.le]
        rw [div_le_iff₀ f3]
        have f5 := mul_le_mul_of_nonneg_left f4 hδ₁.le
        linarith
      have hν : 0 < v3PiExtrap (v3ACut n p - 1) (v3q p) ((n : ℝ) / (k : ℝ)) (v3ACut n p) := by
        have hν0 : 0 < v3SaddleNu (v3ACut n p - 1) (v3q p) ((n : ℝ) / (k : ℝ)) := by
          unfold v3SaddleNu
          split_ifs with hc
          · exact (exists_tiltedMean_eq hc.1 (v3q p) hc.2.1 hc.2.2).choose_spec.1
          · exact one_pos
        exact div_pos (tiltedWeight_pos hν0 _ _) (tiltedZ_pos _ hν0 _)
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hexpθ : (k : ℝ) * v3PiExtrap (v3ACut n p - 1) (v3q p) ((n : ℝ) / (k : ℝ))
          (v3ACut n p) = Tp * Real.exp θ := by
        rw [Real.exp_log (by positivity)]; field_simp
      have hroot : v3LSRoot n p k = Real.sqrt μ * (ρ * Real.exp θ) := by
        unfold v3LSRoot v3TildeRhoInt
        rw [hexpθ, hρdef]
        change Real.sqrt μ * (Tp * Real.exp θ / μ) = _
        ring
      have e1 : Real.exp θ ≤ 1 + 2 * δ₁ := by
        have f1 := Real.exp_le_exp.mpr ((abs_le.mp hθ).2)
        have f2 := Real.exp_bound_div_one_sub_of_interval (x := δ₁) hδ₁.le (by linarith)
        refine f1.trans (f2.trans ?_)
        rw [div_le_iff₀ (by linarith)]; nlinarith only [hδ₁, hδ₁1]
      have e2 : 1 - δ₁ ≤ Real.exp θ := by
        linarith [Real.add_one_le_exp θ, (abs_le.mp hθ).1]
      have e3 : ρ * Real.exp θ ≤ Real.log (1 + ρ) * (1 + 4 * δ₁) := by
        have g1 : ρ * Real.exp θ ≤ ρ * (1 + 2 * δ₁) := mul_le_mul_of_nonneg_left e1 hρ.le
        have g2 : ρ * (1 - δ₁) * (1 + 4 * δ₁) ≤ Real.log (1 + ρ) * (1 + 4 * δ₁) :=
          mul_le_mul_of_nonneg_right hlog2 (by linarith)
        have g3 : 1 + 2 * δ₁ ≤ (1 - δ₁) * (1 + 4 * δ₁) := by nlinarith only [hδ₁, hδ₁1]
        have g4 := mul_le_mul_of_nonneg_left g3 hρ.le
        linarith
      have e4 : Real.log (1 + ρ) * (1 - δ₁) ≤ ρ * Real.exp θ :=
        mul_le_mul hlog1 e2 (by linarith) hρ.le
      have hfin : |ρ * Real.exp θ - Real.log (1 + ρ)| ≤ δ * Real.log (1 + ρ) := by
        refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith only [e3, e4, hδ₁8, hlog0]
      rw [hroot, mul_assoc δ, hσD, ← mul_sub, abs_mul, abs_of_pos hsμ]
      calc Real.sqrt μ * |ρ * Real.exp θ - Real.log (1 + ρ)|
          ≤ Real.sqrt μ * (δ * Real.log (1 + ρ)) := mul_le_mul_of_nonneg_left hfin hsμ.le
        _ = _ := by ring

theorem v3ls_Phi_mono {a b : ℝ} (h : a ≤ b) : stdNormalCDF a ≤ stdNormalCDF b := by
  unfold stdNormalCDF
  exact MeasureTheory.setIntegral_mono_set integrable_stdNormalPDF.integrableOn
    (Filter.Eventually.of_forall fun x => stdNormalPDF_nonneg x)
    (Filter.Eventually.of_forall fun x hx => le_trans hx h)

theorem v3ls_Phi_mem (a : ℝ) : 0 ≤ stdNormalCDF a ∧ stdNormalCDF a ≤ 1 := by
  have h1 : ∀ b, 0 ≤ stdNormalCDF b := fun b => by
    unfold stdNormalCDF
    exact MeasureTheory.integral_nonneg fun x => stdNormalPDF_nonneg x
  exact ⟨h1 a, by linarith [stdNormalCDF_symm a, h1 (-a)]⟩

theorem v3ls_Phi_lip {a b η : ℝ} (h : a ≤ b + η) (hη : 0 ≤ η) :
    stdNormalCDF a ≤ stdNormalCDF b + η := by
  have h1 := v3ls_Phi_mono h
  have h2 := (abs_le.mp (stdNormalCDF_sub_le_abs (b + η) b)).2
  rw [show b + η - b = η by ring, abs_of_nonneg hη] at h2
  linarith

/-- **From one-sided tests to a two-sided cdf sandwich.** A finite set `Z` of test levels and a
slope tolerance `δ` suffice, uniformly in the centre `c`, the width `σ` and the window `Λ`. -/
theorem v3ls_sandwich_of_tests {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (Z : Finset ℝ) (δ : ℝ), 0 < δ ∧ ∀ (P : ℕ → ℝ) (c σ Λ : ℝ), Monotone P →
      (∀ k, 0 ≤ P k ∧ P k ≤ 1) → 0 < σ → (8 / ε + 10) * (σ + 1) ≤ Λ → Λ + 1 ≤ c →
      (∀ z ∈ Z, ∀ k : ℕ, |(k : ℝ) - c| ≤ Λ →
        (k : ℝ) - c + z * σ ≤ -(ε / 4 + δ * (|(k : ℝ) - c| + |z| * σ)) →
          P k ≤ stdNormalCDF (-z) + ε / 2) →
      (∀ z ∈ Z, ∀ k : ℕ, |(k : ℝ) - c| ≤ Λ →
        ε / 4 + δ * (|(k : ℝ) - c| + |z| * σ) ≤ (k : ℝ) - c + z * σ →
          stdNormalCDF (-z) - ε / 2 ≤ P k) →
      ∀ k : ℕ, P k ≤ stdNormalCDF (((k : ℝ) - c + ε) / σ) + ε
        ∧ stdNormalCDF (((k : ℝ) - c - ε) / σ) - ε ≤ P k := by
  set K := 8 / ε + 2
  have hK10 : 10 ≤ K := by
    have : 8 ≤ 8 / ε := by rw [le_div_iff₀ hε]; linarith
    simp only [K]; linarith
  have hKε : 8 ≤ (K - 1) * ε := by
    have : 8 / ε * ε = 8 := div_mul_cancel₀ _ hε.ne'
    have : (K - 1) * ε = 8 / ε * ε + ε := by simp only [K]; ring
    linarith
  set η := ε / 8
  have hη : 0 < η := by positivity
  set δ := η / (2 * K + 4)
  have hδ : 0 < δ := by positivity
  have hδK : δ * (2 * K + 4) = η := div_mul_cancel₀ _ (by positivity)
  have hδs : δ ≤ 1 / 100 := by
    have : δ * 24 ≤ δ * (2 * K + 4) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have : η ≤ 1 / 8 := by simp only [η]; linarith
    linarith
  set g : ℕ → ℝ := fun i => -(K + 1) + i * η
  set Ng : ℕ := Nat.ceil ((2 * K + 2) / η) + 1
  refine ⟨(Finset.range Ng).image (fun i => -(g i)) ∪ {K - 1, -(K - 1)}, δ, hδ,
    fun P c σ Λ hmono hP hσ hΛ hc hup hlo => ?_⟩
  have hZg : ∀ i < Ng, -(g i) ∈ (Finset.range Ng).image (fun i => -(g i)) ∪ {K - 1, -(K - 1)} :=
    fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
  have hZ1 : K - 1 ∈ (Finset.range Ng).image (fun i => -(g i)) ∪ {K - 1, -(K - 1)} :=
    Finset.mem_union_right _ (by simp)
  have hZ2 : -(K - 1) ∈ (Finset.range Ng).image (fun i => -(g i)) ∪ {K - 1, -(K - 1)} :=
    Finset.mem_union_right _ (by simp)
  have hKΛ : (K + 8) * (σ + 1) ≤ Λ := by simp only [K]; linarith
  have hKσ : 0 < K * σ := by positivity
  have hΛ' : K * σ + 8 * σ + K + 8 ≤ Λ := by nlinarith only [hKΛ]
  have hgrid : ∀ y : ℝ, -(K + 1) ≤ y → y ≤ K + 1 → ∃ i < Ng, y ≤ g i ∧ g i ≤ y + η := by
    intro y hy1 hy2
    refine ⟨Nat.ceil ((y + (K + 1)) / η), ?_, ?_, ?_⟩
    · have : Nat.ceil ((y + (K + 1)) / η) ≤ Nat.ceil ((2 * K + 2) / η) :=
        Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hη.le)
      omega
    · have e1 := Nat.le_ceil ((y + (K + 1)) / η)
      have e2 := (div_le_iff₀ hη).mp e1
      simp only [g]; linarith
    · have e1 := (Nat.ceil_lt_add_one (show 0 ≤ (y + (K + 1)) / η from
        div_nonneg (by linarith) hη.le)).le
      have e2 := mul_le_mul_of_nonneg_right e1 hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne'] at e2
      simp only [g]; linarith
  have htail1 : stdNormalCDF (-(K - 1)) ≤ ε / 8 := by
    refine (stdNormalCDF_tail_le (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have htail2 : 1 - ε / 8 ≤ stdNormalCDF (K - 1) := by
    have := stdNormalCDF_symm (K - 1); linarith
  intro k
  constructor
  · -- upper bound
    set x := (k : ℝ) - c
    set h := (x + ε) / σ
    have hx : x + ε = h * σ := (div_mul_cancel₀ _ hσ.ne').symm
    by_cases h1 : K - 1 ≤ h
    · have := v3ls_Phi_mono h1
      linarith [(hP k).2]
    by_cases h2 : h < -K
    · -- far left: replace `k` by a point of the window
      obtain ⟨k', hk', hx1, hx2⟩ : ∃ k' : ℕ, k ≤ k' ∧ |(k' : ℝ) - c| ≤ Λ ∧ K * σ + ε ≤ c - (k' : ℝ) := by
        have hxK : K * σ + ε ≤ c - (k : ℝ) := by
          have : h * σ ≤ -K * σ := mul_le_mul_of_nonneg_right h2.le hσ.le
          simp only [x] at hx; linarith
        by_cases h3 : -Λ ≤ x
        · exact ⟨k, le_rfl, abs_le.mpr ⟨h3, by simp only [x] at *; linarith⟩, hxK⟩
        · push Not at h3
          have e1 := Nat.le_ceil (c - Λ)
          have e2 := (Nat.ceil_lt_add_one (show 0 ≤ c - Λ by linarith)).le
          refine ⟨Nat.ceil (c - Λ), ?_, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
          have : (k : ℝ) ≤ Nat.ceil (c - Λ) := by simp only [x] at h3; linarith
          exact_mod_cast this
      have ht := hup (K - 1) hZ1 k' hx1 (by
        rw [abs_of_nonpos (by linarith : (k' : ℝ) - c ≤ 0), abs_of_nonneg (by linarith : 0 ≤ K - 1)]
        set y := c - (k' : ℝ)
        have e1 : (k' : ℝ) - c = -y := by simp only [y]; ring
        rw [e1, neg_neg]
        have e2 : (K * σ + ε) * (1 - δ) ≤ y * (1 - δ) :=
          mul_le_mul_of_nonneg_right hx2 (by linarith)
        have e3 : δ * (2 * K + 4) * σ ≤ σ := by
          rw [hδK]; exact mul_le_of_le_one_left hσ.le (by simp only [η]; linarith)
        have e4 : 0 ≤ δ * σ := by positivity
        have e5 : ε * δ ≤ ε * (1 / 100) := mul_le_mul_of_nonneg_left hδs hε.le
        nlinarith only [e2, e3, e4, e5, hε])
      have := hmono hk'
      linarith [(v3ls_Phi_mem h).1]
    · push Not at h1 h2
      obtain ⟨i, hi, hg1, hg2⟩ := hgrid (h + η) (by linarith) (by simp only [η]; linarith)
      have hxabs : |x| ≤ K * σ + 1 := by
        have e1 : -K * σ ≤ h * σ := mul_le_mul_of_nonneg_right h2 hσ.le
        have e2 : h * σ ≤ (K - 1) * σ := mul_le_mul_of_nonneg_right h1.le hσ.le
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hgabs : |-(g i)| ≤ K + 1 := by
        rw [abs_neg]; refine abs_le.mpr ⟨by linarith, ?_⟩
        have : η ≤ 1 / 8 := by simp only [η]; linarith
        linarith
      have ht := hup (-(g i)) (hZg i hi) k (hxabs.trans (by linarith)) (by
        have e1 : (h + η) * σ ≤ g i * σ := mul_le_mul_of_nonneg_right hg1 hσ.le
        have e2 : |x| + |-(g i)| * σ ≤ (2 * K + 4) * σ + 1 := by
          have := mul_le_mul_of_nonneg_right hgabs hσ.le
          nlinarith only [hxabs, this, hσ]
        have e3 := mul_le_mul_of_nonneg_left e2 hδ.le
        have e4 : δ * ((2 * K + 4) * σ + 1) = η * σ + δ := by rw [← hδK]; ring
        rw [e4] at e3
        have e5 : δ ≤ ε / 8 := by
          have : δ * 1 ≤ δ * (2 * K + 4) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
          rw [hδK] at this; simp only [η] at this; linarith
        change x + -(g i) * σ ≤ -(ε / 4 + δ * (|x| + |-(g i)| * σ))
        linarith)
      rw [neg_neg] at ht
      have hl := v3ls_Phi_lip (a := g i) (b := h) (η := 2 * η) (by linarith) (by positivity)
      have : 2 * η = ε / 4 := by simp only [η]; ring
      linarith
  · -- lower bound
    set x := (k : ℝ) - c
    set h := (x - ε) / σ
    have hx : x - ε = h * σ := (div_mul_cancel₀ _ hσ.ne').symm
    by_cases h1 : h ≤ -(K - 1)
    · have := v3ls_Phi_mono h1
      linarith [(hP k).1]
    by_cases h2 : K < h
    · obtain ⟨k', hk', hx1, hx2⟩ : ∃ k' : ℕ, k' ≤ k ∧ |(k' : ℝ) - c| ≤ Λ ∧ K * σ + ε ≤ (k' : ℝ) - c := by
        have hxK : K * σ + ε ≤ (k : ℝ) - c := by
          have : K * σ ≤ h * σ := mul_le_mul_of_nonneg_right h2.le hσ.le
          simp only [x] at hx; linarith
        by_cases h3 : x ≤ Λ
        · exact ⟨k, le_rfl, abs_le.mpr ⟨by simp only [x] at *; linarith, h3⟩, hxK⟩
        · push Not at h3
          have e1 := Nat.floor_le (show 0 ≤ c + Λ by linarith)
          have e2 := (Nat.lt_floor_add_one (c + Λ)).le
          refine ⟨Nat.floor (c + Λ), ?_, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
          have : (Nat.floor (c + Λ) : ℝ) ≤ k := by simp only [x] at h3; linarith
          exact_mod_cast this
      have ht := hlo (-(K - 1)) hZ2 k' hx1 (by
        rw [abs_of_nonneg (by linarith : 0 ≤ (k' : ℝ) - c), abs_neg,
          abs_of_nonneg (by linarith : 0 ≤ K - 1)]
        set y := (k' : ℝ) - c
        have e2 : (K * σ + ε) * (1 - δ) ≤ y * (1 - δ) :=
          mul_le_mul_of_nonneg_right hx2 (by linarith)
        have e3 : δ * (2 * K + 4) * σ ≤ σ := by
          rw [hδK]; exact mul_le_of_le_one_left hσ.le (by simp only [η]; linarith)
        have e4 : 0 ≤ δ * σ := by positivity
        have e5 : ε * δ ≤ ε * (1 / 100) := mul_le_mul_of_nonneg_left hδs hε.le
        nlinarith only [e2, e3, e4, e5, hε])
      rw [neg_neg] at ht
      have := hmono hk'
      linarith [(v3ls_Phi_mem h).2]
    · push Not at h1 h2
      obtain ⟨i, hi, hg1, hg2⟩ := hgrid (h - 2 * η) (by simp only [η]; linarith) (by linarith)
      have hxabs : |x| ≤ K * σ + 1 := by
        have e1 : -(K - 1) * σ ≤ h * σ := mul_le_mul_of_nonneg_right h1.le hσ.le
        have e2 : h * σ ≤ K * σ := mul_le_mul_of_nonneg_right h2 hσ.le
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hη8 : η ≤ 1 / 8 := by simp only [η]; linarith
      have hgabs : |-(g i)| ≤ K + 1 := by
        rw [abs_neg]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have ht := hlo (-(g i)) (hZg i hi) k (hxabs.trans (by linarith)) (by
        have e1 : g i * σ ≤ (h - η) * σ := mul_le_mul_of_nonneg_right (by linarith) hσ.le
        have e2 : |x| + |-(g i)| * σ ≤ (2 * K + 4) * σ + 1 := by
          have := mul_le_mul_of_nonneg_right hgabs hσ.le
          nlinarith only [hxabs, this, hσ]
        have e3 := mul_le_mul_of_nonneg_left e2 hδ.le
        have e4 : δ * ((2 * K + 4) * σ + 1) = η * σ + δ := by rw [← hδK]; ring
        rw [e4] at e3
        have e5 : δ ≤ ε / 8 := by
          have : δ * 1 ≤ δ * (2 * K + 4) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
          rw [hδK] at this; simp only [η] at this; linarith
        change ε / 4 + δ * (|x| + |-(g i)| * σ) ≤ x + -(g i) * σ
        linarith)
      rw [neg_neg] at ht
      have hl := v3ls_Phi_lip (a := h) (b := g i) (η := 2 * η) (by linarith) (by positivity)
      have : 2 * η = ε / 4 := by simp only [η]; ring
      linarith

private theorem common_threshold {Z : Finset ℝ} {Q : ℝ → ℝ → Prop}
    (hmono : ∀ z L L', L ≤ L' → Q z L → Q z L') (h : ∀ z ∈ Z, ∃ L, Q z L) :
    ∃ L, ∀ z ∈ Z, Q z L := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L₁, h₁⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨L₂, h₂⟩ := ih fun z hz => h z (Finset.mem_insert_of_mem hz)
    refine ⟨max L₁ L₂, fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hmono _ _ _ (le_max_left _ _) h₁
    · exact hmono _ _ _ (le_max_right _ _) (h₂ z hz)

/-- Both colouring tests at a fixed level `z`, in terms of the centre and the width. -/
theorem v3ls_tests_at (z : ℝ) {δ ε₁ ε' : ℝ} (hδ : 0 < δ) (hε₁ : 0 < ε₁) (hε' : 0 < ε') :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M k : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p →
      |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60 →
      ((k : ℝ) - v3ZCenter n p + z * v3Sigma n p
          ≤ -(ε₁ + δ * (|(k : ℝ) - v3ZCenter n p| + |z| * v3Sigma n p)) →
        gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞)) ≤ stdNormalCDF (-z) + ε')
      ∧ (ε₁ + δ * (|(k : ℝ) - v3ZCenter n p| + |z| * v3Sigma n p)
          ≤ (k : ℝ) - v3ZCenter n p + z * v3Sigma n p →
        stdNormalCDF (-z) - ε' ≤ gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞))) := by
  obtain ⟨L₁, hL₁, H₁⟩ := v3ls_linearise hδ
  obtain ⟨L₂, hL₂, H₂⟩ := v3ls_lower_test (show 0 < ε₁ / 2 by positivity)
  obtain ⟨L₃, hL₃, H₃⟩ := v3ls_upper_test z hε' hε₁
  obtain ⟨L₄, hL₄, H₄⟩ := v3ls_count_clt z (show 0 < ε' / 3 by positivity)
  obtain ⟨L₅, hL₅, H₅⟩ := v3ls_no_big_indep (show 0 < ε' / 3 by positivity)
  refine ⟨max L₁ (max L₂ (max L₃ (max L₄ (max L₅ (6 / (ε₁ * ε')))))), hL₁.trans (le_max_left _ _),
    fun n M k p h hM hk => ?_⟩
  have h1 := h.mono (le_max_left L₁ _)
  have h' := h.mono (le_max_right L₁ _)
  have h2 := h'.mono (le_max_left L₂ _)
  have h'' := h'.mono (le_max_right L₂ _)
  have h3 := h''.mono (le_max_left L₃ _)
  have h3' := h''.mono (le_max_right L₃ _)
  have h4 := h3'.mono (le_max_left L₄ _)
  have h4' := h3'.mono (le_max_right L₄ _)
  have h5 := h4'.mono (le_max_left L₅ _)
  have hLε : 6 / (ε₁ * ε') ≤ v3L n := (h4'.mono (le_max_right L₅ _)).L_ge
  clear h' h'' h3' h4'
  obtain ⟨hD, hDL, hσ, -, -, hlin⟩ := H₁ n p h1
  obtain ⟨g1, g2⟩ := hlin k hk
  set x := (k : ℝ) - v3ZCenter n p
  set σ := v3Sigma n p
  set D := v3D n p
  have hzr : |z * v3LSRoot n p k - z * σ * D| ≤ |z| * (δ * σ * D) := by
    rw [mul_assoc, ← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left g2 (abs_nonneg z)
  have a1 := abs_le.mp g1
  have a2 := abs_le.mp hzr
  have hΦ : stdNormalCDF (-z) = 1 - v3StdNormalCDF z := by
    rw [v3StdNormalCDF_eq]; linarith [stdNormalCDF_symm z]
  constructor
  · intro hcond
    have b1 := mul_le_mul_of_nonneg_right hcond hD.le
    have hpot : v3TiltedPot n p k + z * v3LSRoot n p k + ε₁ / 2 * D ≤ -(ε₁ / 2 * D) := by
      linarith [a1.2, a2.2]
    have hlow := (H₂ n M k p h2 hM hk z).trans (Real.exp_le_exp.mpr hpot)
    have hsmall : Real.exp (-(ε₁ / 2 * D)) ≤ ε' / 3 := by
      have c1 : 6 / (ε₁ * ε') ≤ D := hLε.trans hDL
      have c2 : 6 ≤ D * (ε₁ * ε') := (div_le_iff₀ (by positivity)).mp c1
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      refine le_trans ?_ (by linarith [Real.add_one_le_exp (ε₁ / 2 * D)] :
        ε₁ / 2 * D ≤ Real.exp (ε₁ / 2 * D))
      rw [inv_div, div_le_iff₀ hε']; linarith
    have hclt := (abs_le.mp (H₄ n M p h4 hM).1).2
    have hbig := H₅ n M p h5 hM
    have hun : gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞))
        ≤ gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ v3LSV n p G ≤ z
              ∧ indepSetCount G (v3ACut n p + 1) = 0)
          + (gnmProb n M (fun G => z ≤ v3LSV n p G)
            + gnmProb n M (fun G => 0 < indepSetCount G (v3ACut n p + 1))) := by
      refine le_trans (gnmProb_mono n M fun G hG => ?_) ((gnmProb_union_le n M _ _).trans
        (add_le_add_right (gnmProb_union_le n M _ _) _))
      by_cases c1 : indepSetCount G (v3ACut n p + 1) = 0
      · rcases le_total (v3LSV n p G) z with c2 | c2
        · exact Or.inl ⟨hG, c2, c1⟩
        · exact Or.inr (Or.inl c2)
      · exact Or.inr (Or.inr (Nat.pos_of_ne_zero c1))
    rw [hΦ]; linarith
  · intro hcond
    have b1 := mul_le_mul_of_nonneg_right hcond hD.le
    have hpot : ε₁ * D ≤ v3TiltedPot n p k + z * v3LSRoot n p k := by
      linarith [a1.1, a2.1]
    have hup := H₃ n M k p h3 hM hk hpot
    rw [hΦ]
    exact hup.trans (gnmProb_mono n M fun G hG => hG.1)

/-- **Uniform cdf sandwich at a typical edge count.** In the large-supply regime the distribution
function of `χ(G(n, M))` is, up to a shift `ε` and an error `ε`, the normal distribution function
with the shared centre `v3ZCenter n p` and width `v3Sigma n p`, uniformly in `k`. -/
theorem v3_large_supply_cdf_gnm {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p → ∀ k : ℕ,
      gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞))
          ≤ stdNormalCDF (((k : ℝ) - v3ZCenter n p + ε) / v3Sigma n p) + ε
        ∧ stdNormalCDF (((k : ℝ) - v3ZCenter n p - ε) / v3Sigma n p) - ε
          ≤ gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞)) := by
  obtain ⟨Z, δ, hδ, HZ⟩ := v3ls_sandwich_of_tests hε hε1
  obtain ⟨L₁, H₁⟩ := common_threshold (Z := Z)
    (Q := fun z L₀ => ∀ (n M k : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p →
      |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60 →
      ((k : ℝ) - v3ZCenter n p + z * v3Sigma n p
          ≤ -(ε / 4 + δ * (|(k : ℝ) - v3ZCenter n p| + |z| * v3Sigma n p)) →
        gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞)) ≤ stdNormalCDF (-z) + ε / 2)
      ∧ (ε / 4 + δ * (|(k : ℝ) - v3ZCenter n p| + |z| * v3Sigma n p)
          ≤ (k : ℝ) - v3ZCenter n p + z * v3Sigma n p →
        stdNormalCDF (-z) - ε / 2 ≤ gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞))))
    (fun z L L' hLL h n M k p hh => h n M k p (hh.mono hLL))
    (fun z _ => by
      obtain ⟨L, -, h⟩ := v3ls_tests_at z hδ (show 0 < ε / 4 by positivity) (show 0 < ε / 2 by positivity)
      exact ⟨L, h⟩)
  obtain ⟨L₂, hL₂, H₂⟩ := v3ls_linearise one_pos
  refine ⟨max L₂ (max L₁ (2 * (8 / ε + 10))), hL₂.trans (le_max_left _ _), fun n M p h hM k => ?_⟩
  have h2 := h.mono (le_max_left L₂ _)
  have h1 := h.mono ((le_max_left L₁ _).trans (le_max_right L₂ _))
  have hLε : 2 * (8 / ε + 10) ≤ v3L n := ((le_max_right L₁ _).trans (le_max_right L₂ _)).trans h.L_ge
  obtain ⟨hD, hDL, hσ, hσL, hz, -⟩ := H₂ n p h2
  obtain ⟨hn1, hL, -⟩ := h2.basic hL₂
  have hL1 : 1 ≤ v3L n := by linarith
  have h2M := (v3ls_typ_density hL₂ h2 hM).2.2.2.1
  refine HZ (fun k => gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞))) (v3ZCenter n p)
    (v3Sigma n p) ((v3L n) ^ 60) ?_ ?_ hσ ?_ hz
    (fun z hz' k hk => (H₁ z hz' n M k p h1 hM hk).1)
    (fun z hz' k hk => (H₁ z hz' n M k p h1 hM hk).2) k
  · intro i j hij
    exact gnmProb_mono n M fun G hG => hG.trans (by exact_mod_cast hij)
  · exact fun i => ⟨gnmProb_nonneg _ _ _, gnmProb_le_one (by omega) _⟩
  · have e1 : v3Sigma n p + 1 ≤ 2 * (v3L n) ^ 50 := by
      have : (1 : ℝ) ≤ (v3L n) ^ 50 := one_le_pow₀ hL1
      linarith
    have e0 : 0 ≤ 8 / ε + 10 := by positivity
    calc (8 / ε + 10) * (v3Sigma n p + 1) ≤ (8 / ε + 10) * (2 * (v3L n) ^ 50) :=
          mul_le_mul_of_nonneg_left e1 e0
      _ = 2 * (8 / ε + 10) * (v3L n) ^ 50 := by ring
      _ ≤ v3L n * (v3L n) ^ 50 := mul_le_mul_of_nonneg_right hLε (by positivity)
      _ = (v3L n) ^ 51 := by ring
      _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)

/-- `m = ⌊p C(n,2)⌋` is a typical edge count. -/
theorem v3ls_typ_floor {n : ℕ} {p L₀ : ℝ} (hL₀ : (10 ^ 6 : ℝ) ≤ L₀) (h : V3LSHyp n p L₀) :
    V3LSTyp n (Nat.floor (p * (n.choose 2 : ℝ))) p := by
  obtain ⟨hn1, hL, hp0, hp5, hpl, hph, hμ, hμn⟩ := h.basic hL₀
  have hLpos : 0 < v3L n := by linarith
  have hN0 : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
  have hn6 : (10 : ℝ) ^ 6 ≤ n := by
    rw [← v3ls_exp_L hLpos]; linarith [Real.add_one_le_exp (v3L n)]
  have hN1 : (1 : ℝ) ≤ (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]; nlinarith only [hn6]
  have e1 := Nat.floor_le (mul_nonneg hp0.le hN0)
  have e2 := (Nat.lt_floor_add_one (p * (n.choose 2 : ℝ))).le
  have e3 : (1 : ℝ) ≤ v3L n * p * (n.choose 2 : ℝ) := by
    have : 1 ≤ v3L n * p := by rw [mul_comm]; exact h.p_lo
    nlinarith only [this, hN1]
  have e4 : 1 ≤ Real.sqrt (v3L n * p * (n.choose 2 : ℝ)) := by rw [Real.one_le_sqrt]; exact e3
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Uniform cdf sandwich in `G(n, p)`**, with the same centre and width as in `G(n, m)`. -/
theorem v3_large_supply_cdf_gnp {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n : ℕ) (p : ℝ), V3LSHyp n p L₀ → ∀ k : ℕ,
      gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞))
          ≤ stdNormalCDF (((k : ℝ) - v3ZCenter n p + ε) / v3Sigma n p) + ε
        ∧ stdNormalCDF (((k : ℝ) - v3ZCenter n p - ε) / v3Sigma n p) - ε
          ≤ gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞)) := by
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨L₁, hL₁, H₁⟩ := v3_large_supply_cdf_gnm hε2 (by linarith)
  refine ⟨max L₁ (2 / ε), hL₁.trans (le_max_left _ _), fun n p h k => ?_⟩
  have h1 := h.mono (le_max_left L₁ _)
  have hLε : 2 / ε ≤ v3L n := (le_max_right L₁ _).trans h.L_ge
  obtain ⟨hn1, hL, hp0, hp5, hpl, hph, hμ, hμn⟩ := h1.basic hL₁
  have hLpos : 0 < v3L n := by linarith
  have hp1 : p ≤ 1 := hp5.trans (by norm_num)
  have hn6 : (10 : ℝ) ^ 6 ≤ n := by
    rw [← v3ls_exp_L hLpos]; linarith [Real.add_one_le_exp (v3L n)]
  have hNpos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]; nlinarith only [hn6]
  set N : ℝ := (n.choose 2 : ℝ)
  set E : SimpleGraph (Fin n) → Prop := fun G => G.chromaticNumber ≤ (k : ℕ∞)
  set A : SimpleGraph (Fin n) → Prop := fun G => ¬ V3LSTyp n G.edgeFinset.card p
  -- atypical edge counts have probability at most `1 / L`
  have hA : gnpProb n p A ≤ ε / 2 := by
    have hT : 0 < Real.sqrt (v3L n * p * N) := Real.sqrt_pos.mpr (by positivity)
    have h0 := gnpProb_edgeCard_dev_chebyshev (n := n) hp0.le hp1 hT
    have h2 : gnpProb n p A ≤ gnpProb n p (fun G =>
        Real.sqrt (v3L n * p * N) ≤ |(G.edgeFinset.card : ℝ) - p * N|) :=
      gnpProb_mono hp0.le hp1 fun G hG => (not_le.mp hG).le
    refine h2.trans (le_trans ?_ (show 1 / v3L n ≤ ε / 2 by
      rw [div_le_div_iff₀ hLpos (by norm_num)]
      have := (div_le_iff₀ hε).mp hLε; linarith))
    refine le_trans ?_ (h0.trans ?_)
    · exact le_rfl
    · rw [Real.sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) hLpos]
      have : 0 ≤ p * (p * N) * v3L n := by positivity
      nlinarith only [this]
  -- conditioning on the edge count
  have hdec : ∀ F : SimpleGraph (Fin n) → Prop, gnpProb n p F
      = gnpProb n p (fun G => F G ∧ A G) + gnpProb n p (fun G => F G ∧ ¬ A G) := by
    intro F
    rw [gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator, ← gnpExp_add]
    congr 1; funext G
    by_cases h1 : F G <;> by_cases h2 : A G <;> simp [h1, h2]
  have hcond : ∀ F : SimpleGraph (Fin n) → Prop, ∀ β : ℝ, 0 ≤ β →
      (∀ M, V3LSTyp n M p → gnmProb n M F ≤ β) → gnpProb n p (fun G => F G ∧ ¬ A G) ≤ β := by
    intro F β hβ hF
    rw [gnpProb_eq_sum_gnmProb]
    have hterm : ∀ m ∈ Finset.range (n.choose 2 + 1),
        gnpProb n p (fun G => G.edgeFinset.card = m) * gnmProb n m (fun G => F G ∧ ¬ A G)
          ≤ gnpProb n p (fun G => G.edgeFinset.card = m) * β := by
      intro m _
      refine mul_le_mul_of_nonneg_left ?_ (gnpProb_nonneg hp0.le hp1 _)
      by_cases hm : V3LSTyp n m p
      · exact (gnmProb_mono n m fun G hG => hG.1).trans (hF m hm)
      · have : gnmProb n m (fun G => F G ∧ ¬ A G) = 0 := by
          rw [gnmProb_eq_exp_indicator]
          unfold gnmExp
          rw [Finset.sum_eq_zero, zero_div]
          intro G hG
          have hc : G.edgeFinset.card = m := (Finset.mem_filter.mp hG).2
          exact ite_eq_right fun hh => hm (by have := not_not.mp hh.2; rwa [hc] at this)
        rw [this]; exact hβ
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hone : ∑ m ∈ Finset.range (n.choose 2 + 1), gnpProb n p (fun G => G.edgeFinset.card = m)
        = 1 := by
      have h3 := gnpProb_eq_sum_gnmProb n p (fun _ => True)
      rw [gnpProb_univ] at h3
      rw [h3]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [gnmProb_univ (by have := Finset.mem_range.mp hm; omega), mul_one]
    rw [hone, one_mul]
  set u := stdNormalCDF (((k : ℝ) - v3ZCenter n p + ε / 2) / v3Sigma n p)
  set l := stdNormalCDF (((k : ℝ) - v3ZCenter n p - ε / 2) / v3Sigma n p)
  have hu := v3ls_Phi_mem (((k : ℝ) - v3ZCenter n p + ε / 2) / v3Sigma n p)
  have hl := v3ls_Phi_mem (((k : ℝ) - v3ZCenter n p - ε / 2) / v3Sigma n p)
  have hσ : 0 ≤ v3Sigma n p := by
    unfold v3Sigma
    have hb := h1.bounds hL₁
    have hs0 : 0 < v3S0 n p := lt_of_lt_of_le (by positivity) hb.s0_range_lo
    have hD : 0 ≤ v3D n p := le_trans (by positivity) hb.D_lo
    have hρ : 0 ≤ v3RhoProxy n p := by
      unfold v3RhoProxy v3TProxy
      have : 0 ≤ v3Mu n p (v3ACut n p) := v3Mu_nonneg _ _ hp1
      positivity
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))) hD
  have hu' : u ≤ stdNormalCDF (((k : ℝ) - v3ZCenter n p + ε) / v3Sigma n p) :=
    v3ls_Phi_mono (div_le_div_of_nonneg_right (by linarith) hσ)
  have hl' : stdNormalCDF (((k : ℝ) - v3ZCenter n p - ε) / v3Sigma n p) ≤ l :=
    v3ls_Phi_mono (div_le_div_of_nonneg_right (by linarith) hσ)
  constructor
  · have e1 := hcond E (u + ε / 2) (by linarith [hu.1]) fun M hM => (H₁ n M p h1 hM k).1
    have e2 : gnpProb n p (fun G => E G ∧ A G) ≤ gnpProb n p A :=
      gnpProb_mono hp0.le hp1 fun G hG => hG.2
    rw [hdec E]; linarith
  · have e1 := hcond (fun G => ¬ E G) (1 - l + ε / 2) (by linarith [hl.2]) fun M hM => by
      have e3 := (H₁ n M p h1 hM k).2
      have h2M := (v3ls_typ_density hL₁ h1 hM).2.2.2.1
      have e4 : gnmProb n M E + gnmProb n M (fun G => ¬ E G) = 1 := by
        rw [← gnmProb_univ (n := n) (m := M) (by omega)]
        unfold gnmProb
        rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]
        simp
      change gnmProb n M (fun G => ¬ E G) ≤ _
      linarith
    have e2 : gnpProb n p (fun G => ¬ E G ∧ A G) ≤ gnpProb n p A :=
      gnpProb_mono hp0.le hp1 fun G hG => hG.2
    have e5 := hdec (fun G => ¬ E G)
    have e6 := gnpProb_compl (n := n) p E
    rw [e6] at e5
    linarith

/-- The edge count `m = ⌊p C(n, 2)⌋` of the uniform model. -/
noncomputable def v3LSm (n : ℕ) (p : ℝ) : ℕ := Nat.floor (p * (n.choose 2 : ℝ))

theorem v3Sigma_pos {n : ℕ} {p L₀ : ℝ} (hL₀ : (10 ^ 6 : ℝ) ≤ L₀) (h : V3LSHyp n p L₀) :
    0 < v3Sigma n p := by
  have hb := h.bounds hL₀
  obtain ⟨hn1, hL, hp0, hp5, hpl, hph, hμ, hμn⟩ := h.basic hL₀
  have hLpos : 0 < v3L n := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs0 : 0 < v3S0 n p := lt_of_lt_of_le (by positivity) hb.s0_range_lo
  have hH : 0 < v3H p := lt_of_lt_of_le (by positivity) hb.H_lo
  have hD : 0 < v3D n p := lt_of_lt_of_le (by positivity) hb.D_lo
  have hμ' : 0 < v3Mu n p (v3ACut n p) := hμ
  have hρ : 0 < v3RhoProxy n p := by unfold v3RhoProxy v3TProxy; positivity
  unfold v3Sigma
  exact div_pos (mul_pos (Real.sqrt_pos.mpr hμ') (Real.log_pos (by linarith))) hD

theorem v3ls_chromatic_le_iff {n k : ℕ} (G : SimpleGraph (Fin n)) :
    G.chromaticNumber ≤ (k : ℕ∞) ↔ G.chromaticNumber.toNat ≤ k := by
  have hne : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨n, by
      simpa using SimpleGraph.colorable_of_fintype G⟩
  conv_lhs => rw [← ENat.natCast_toNat hne]
  exact Nat.cast_le

section Limits

variable {ι : Type*} {ℓ : Filter ι}

/-- Sandwiched distribution functions converge along any lattice sequence `k` with
`(k - z) / σ → h`, `σ` bounded below. -/
theorem v3ls_tendsto_of_sandwich {F : ι → ℕ → ℝ} {z σ : ι → ℝ} {k : ι → ℕ} {h : ℝ}
    (hF : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ i in ℓ, ∀ k : ℕ,
      F i k ≤ stdNormalCDF (((k : ℝ) - z i + ε) / σ i) + ε
        ∧ stdNormalCDF (((k : ℝ) - z i - ε) / σ i) - ε ≤ F i k)
    {s : ℝ} (hs : 0 < s) (hσ : ∀ᶠ i in ℓ, s ≤ σ i)
    (hk : Tendsto (fun i => ((k i : ℝ) - z i) / σ i) ℓ (nhds h)) :
    Tendsto (fun i => F i (k i)) ℓ (nhds (stdNormalCDF h)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  set ε := min 1 (min (η / 4) (s * (η / 4)))
  have hε : 0 < ε := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ s * (η / 4) := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [hF ε hε hε1, hσ, (Metric.tendsto_nhds.mp hk) (η / 4) (by positivity)]
    with i h1 h2 h3
  obtain ⟨g1, g2⟩ := h1 (k i)
  rw [Real.dist_eq] at h3 ⊢
  have hσpos : 0 < σ i := hs.trans_le h2
  have hεσ : ε / σ i ≤ η / 4 := by
    rw [div_le_iff₀ hσpos]
    refine hε3.trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  obtain ⟨h4, h5⟩ := abs_lt.mp h3
  have e1 := v3ls_Phi_lip (a := ((k i : ℝ) - z i + ε) / σ i) (b := h) (η := η / 2)
    (by rw [add_div]; linarith) (by positivity)
  have e2 := v3ls_Phi_lip (a := h) (b := ((k i : ℝ) - z i - ε) / σ i) (η := η / 2)
    (by rw [sub_div]; linarith) (by positivity)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- When `σ → 0`, a sandwiched distribution function jumps from `o(1)` to `1 - o(1)` between
`k - 1` and `k + 1`, where `k` is the integer nearest to the centre. -/
theorem v3ls_two_point_of_sandwich {F : ι → ℕ → ℝ} {z σ : ι → ℝ}
    (hF : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ i in ℓ, ∀ k : ℕ,
      F i k ≤ stdNormalCDF (((k : ℝ) - z i + ε) / σ i) + ε
        ∧ stdNormalCDF (((k : ℝ) - z i - ε) / σ i) - ε ≤ F i k)
    (hF01 : ∀ᶠ i in ℓ, ∀ k, 0 ≤ F i k ∧ F i k ≤ 1)
    (hσ0 : ∀ᶠ i in ℓ, 0 < σ i) (hσ : Tendsto σ ℓ (nhds 0)) (hz : ∀ᶠ i in ℓ, 2 ≤ z i) :
    Tendsto (fun i => F i (Nat.floor (z i + 1 / 2) + 1)) ℓ (nhds 1)
      ∧ Tendsto (fun i => F i (Nat.floor (z i + 1 / 2) - 1)) ℓ (nhds 0) := by
  have key : ∀ η : ℝ, 0 < η → ∀ᶠ i in ℓ,
      1 - η < F i (Nat.floor (z i + 1 / 2) + 1) ∧ F i (Nat.floor (z i + 1 / 2) - 1) < η := by
    intro η hη
    set ε := min (1 / 4) (η / 4)
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε ≤ 1 / 4 := min_le_left _ _
    have hε2 : ε ≤ η / 4 := min_le_right _ _
    set R := 1 + 4 / η
    have hR : 1 ≤ R := by
      have : 0 ≤ 4 / η := by positivity
      simp only [R]; linarith
    have hRη : 1 / R ≤ η / 4 := by
      rw [div_le_iff₀ (by linarith)]
      have : η / 4 * (4 / η) = 1 := by field_simp
      simp only [R]; nlinarith only [this, hη]
    have hσR : ∀ᶠ i in ℓ, σ i < 1 / (4 * R) := hσ.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hF ε hε (by linarith), hσ0, hσR, hz] with i h1 h2 h3 h4
    set k := Nat.floor (z i + 1 / 2)
    have k1 : (k : ℝ) ≤ z i + 1 / 2 := Nat.floor_le (by linarith)
    have k2 : z i + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have k3 : 1 ≤ k := by
      have : (1 : ℝ) < (k : ℝ) + 1 := by linarith
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have hσR' : R * σ i ≤ 1 / 4 := by
      have := (lt_div_iff₀ (by positivity)).mp h3; linarith
    constructor
    · have g := (h1 (k + 1)).2
      have e1 : R ≤ (((k + 1 : ℕ) : ℝ) - z i - ε) / σ i := by
        rw [le_div_iff₀ h2]; push_cast; linarith
      have e2 := v3ls_Phi_mono e1
      have e3 := stdNormalCDF_tail_le hR
      have e4 := stdNormalCDF_symm R
      linarith
    · have g := (h1 (k - 1)).1
      have e1 : (((k - 1 : ℕ) : ℝ) - z i + ε) / σ i ≤ -R := by
        rw [div_le_iff₀ h2, Nat.cast_sub k3]; push_cast; linarith
      have e2 := v3ls_Phi_mono e1
      have e3 := stdNormalCDF_tail_le hR
      linarith
  constructor
  · rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [key η hη, hF01] with i h1 h2
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [h1.1], by linarith [(h2 (Nat.floor (z i + 1 / 2) + 1)).2]⟩
  · rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [key η hη, hF01] with i h1 h2
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [(h2 (Nat.floor (z i + 1 / 2) - 1)).1], by linarith [h1.2]⟩

/-- The large-supply hypotheses along an arbitrary filter (in particular along any subsequence of
`n`, or along the large-supply part of a subsequence). -/
structure V3LargeSupplyAlong (ℓ : Filter ι) (n : ι → ℕ) (p : ι → ℝ) : Prop where
  n_top : Tendsto n ℓ atTop
  p_lo : ∀ᶠ i in ℓ, 1 ≤ p i * Real.log (n i)
  p_hi : ∀ᶠ i in ℓ, p i * Real.log (n i) ≤ 4
  supply : ∀ᶠ i in ℓ, (n i : ℝ) / (Real.log (n i)) ^ 50 < v3Mu (n i) (p i) (v3ACut (n i) (p i))

theorem V3LargeSupplyAlong.eventually_hyp {n : ι → ℕ} {p : ι → ℝ}
    (h : V3LargeSupplyAlong ℓ n p) (L₀ : ℝ) : ∀ᶠ i in ℓ, V3LSHyp (n i) (p i) L₀ := by
  have h1 : Tendsto (fun i => Real.log (n i : ℝ)) ℓ atTop := tendsto_log_nat_atTop.comp h.n_top
  filter_upwards [h1.eventually_ge_atTop L₀, h.p_lo, h.p_hi, h.supply] with i h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem v3ls_sandwich_along {n : ι → ℕ} {p : ι → ℝ} (h : V3LargeSupplyAlong ℓ n p) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ i in ℓ,
      (∀ k : ℕ, gnpProb (n i) (p i) (fun G => G.chromaticNumber ≤ (k : ℕ∞))
          ≤ stdNormalCDF (((k : ℝ) - v3ZCenter (n i) (p i) + ε) / v3Sigma (n i) (p i)) + ε
        ∧ stdNormalCDF (((k : ℝ) - v3ZCenter (n i) (p i) - ε) / v3Sigma (n i) (p i)) - ε
          ≤ gnpProb (n i) (p i) (fun G => G.chromaticNumber ≤ (k : ℕ∞)))
      ∧ (∀ k : ℕ, gnmProb (n i) (v3LSm (n i) (p i)) (fun G => G.chromaticNumber ≤ (k : ℕ∞))
          ≤ stdNormalCDF (((k : ℝ) - v3ZCenter (n i) (p i) + ε) / v3Sigma (n i) (p i)) + ε
        ∧ stdNormalCDF (((k : ℝ) - v3ZCenter (n i) (p i) - ε) / v3Sigma (n i) (p i)) - ε
          ≤ gnmProb (n i) (v3LSm (n i) (p i)) (fun G => G.chromaticNumber ≤ (k : ℕ∞))) := by
  intro ε hε hε1
  obtain ⟨L₁, hL₁, H₁⟩ := v3_large_supply_cdf_gnp hε hε1
  obtain ⟨L₂, hL₂, H₂⟩ := v3_large_supply_cdf_gnm hε hε1
  filter_upwards [h.eventually_hyp L₁, h.eventually_hyp L₂] with i h1 h2
  exact ⟨H₁ _ _ h1, H₂ _ _ _ h2 (v3ls_typ_floor hL₂ h2)⟩

/-- Basic positivity and probability bounds, eventually along `ℓ`. -/
theorem v3ls_eventually_basic {n : ι → ℕ} {p : ι → ℝ} (h : V3LargeSupplyAlong ℓ n p) :
    ∀ᶠ i in ℓ, 0 < v3Sigma (n i) (p i) ∧ 0 ≤ p i ∧ p i ≤ 1
      ∧ v3LSm (n i) (p i) ≤ (n i).choose 2 := by
  filter_upwards [h.eventually_hyp (10 ^ 6)] with i h1
  obtain ⟨hn1, hL, hp0, hp5, -⟩ := h1.basic le_rfl
  have hp1 : p i ≤ 1 := hp5.trans (by norm_num)
  refine ⟨v3Sigma_pos le_rfl h1, hp0.le, hp1, ?_⟩
  refine Nat.floor_le_of_le ?_
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hp1

theorem v3ls_center_tendsto {n : ι → ℕ} {p : ι → ℝ} (h : V3LargeSupplyAlong ℓ n p) :
    Tendsto (fun i => v3ZCenter (n i) (p i)) ℓ atTop ∧
      Tendsto (fun i => v3ZCenter (n i) (p i) - v3L (n i) * v3Sigma (n i) (p i)) ℓ atTop := by
  obtain ⟨L₁, hL₁, H₁⟩ := v3ls_linearise one_pos
  have hL : Tendsto (fun i => v3L (n i)) ℓ atTop := tendsto_log_nat_atTop.comp h.n_top
  have hkey : ∀ᶠ i in ℓ, v3L (n i) ≤ v3ZCenter (n i) (p i) - v3L (n i) * v3Sigma (n i) (p i) := by
    filter_upwards [h.eventually_hyp L₁] with i h1
    obtain ⟨-, -, hσ, hσL, hz, -⟩ := H₁ _ _ h1
    have hL6 : (10 : ℝ) ^ 6 ≤ v3L (n i) := hL₁.trans h1.L_ge
    have hL1 : 1 ≤ v3L (n i) := by linarith
    have e1 : v3L (n i) * v3Sigma (n i) (p i) ≤ (v3L (n i)) ^ 51 := by
      calc _ ≤ v3L (n i) * (v3L (n i)) ^ 50 := mul_le_mul_of_nonneg_left hσL (by linarith)
        _ = _ := by ring
    have e2 : 2 * (v3L (n i)) ^ 51 ≤ (v3L (n i)) ^ 60 := by
      calc 2 * (v3L (n i)) ^ 51 ≤ v3L (n i) * (v3L (n i)) ^ 51 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (v3L (n i)) ^ 52 := by ring
        _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)
    have e3 : v3L (n i) ≤ (v3L (n i)) ^ 51 := by
      calc v3L (n i) = (v3L (n i)) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)
    linarith
  have h2 := tendsto_atTop_mono' ℓ hkey hL
  refine ⟨tendsto_atTop_mono' ℓ ?_ h2, h2⟩
  filter_upwards [h.eventually_hyp (10 ^ 6)] with i h1
  have hσ := v3Sigma_pos le_rfl h1
  have : 0 ≤ v3L (n i) := le_trans (by norm_num) h1.L_ge
  nlinarith [mul_nonneg this hσ.le]

end Limits

private theorem two_point_indicator {n k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n)) :
    (if G.chromaticNumber = (k : ℕ∞) ∨ G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) then (1 : ℝ) else 0)
      + (if G.chromaticNumber ≤ ((k - 1 : ℕ) : ℕ∞) then (1 : ℝ) else 0)
      = if G.chromaticNumber ≤ ((k + 1 : ℕ) : ℕ∞) then (1 : ℝ) else 0 := by
  have hne : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨n, by
      simpa using SimpleGraph.colorable_of_fintype G⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hm]
  simp only [Nat.cast_inj, Nat.cast_le]
  by_cases h1 : m ≤ k - 1
  · have h2 : ¬ (m = k ∨ m = k + 1) := by omega
    have h3 : m ≤ k + 1 := by omega
    simp [h1, h2, h3]
  · by_cases h2 : m = k ∨ m = k + 1
    · have h3 : m ≤ k + 1 := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ m ≤ k + 1 := by omega
      simp [h1, h2, h3]

theorem v3ls_gnp_two_point {n k : ℕ} {p : ℝ} (hk : 1 ≤ k) :
    gnpProb n p (fun G => G.chromaticNumber = (k : ℕ∞) ∨ G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞))
      = gnpProb n p (fun G => G.chromaticNumber ≤ ((k + 1 : ℕ) : ℕ∞))
        - gnpProb n p (fun G => G.chromaticNumber ≤ ((k - 1 : ℕ) : ℕ∞)) := by
  rw [eq_sub_iff_add_eq, gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator,
    gnpProb_eq_exp_indicator, ← gnpExp_add]
  congr 1; funext G
  convert two_point_indicator hk G

theorem v3ls_gnm_two_point {n m k : ℕ} (hk : 1 ≤ k) :
    gnmProb n m (fun G => G.chromaticNumber = (k : ℕ∞) ∨ G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞))
      = gnmProb n m (fun G => G.chromaticNumber ≤ ((k + 1 : ℕ) : ℕ∞))
        - gnmProb n m (fun G => G.chromaticNumber ≤ ((k - 1 : ℕ) : ℕ∞)) := by
  rw [eq_sub_iff_add_eq, gnmProb_eq_exp_indicator, gnmProb_eq_exp_indicator,
    gnmProb_eq_exp_indicator]
  unfold gnmExp
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun G _ => ?_
  convert two_point_indicator hk G

/-- Law of the rounded normal variable: `P(⌈u + t Z⌉ ≤ j) = Φ((j - u) / t)`. -/
theorem v3ls_rounded_normal {t : ℝ} (ht : 0 < t) (u : ℝ) (j : ℤ) :
    ∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ j}, stdNormalPDF x = stdNormalCDF (((j : ℝ) - u) / t) := by
  unfold stdNormalCDF
  have : {x : ℝ | ⌈u + t * x⌉ ≤ j} = Set.Iic (((j : ℝ) - u) / t) := by
    ext x
    rw [Set.mem_ofPred_eq, Int.ceil_le, Set.mem_Iic, le_div_iff₀ ht]
    constructor <;> intro h <;> linarith
  rw [this]

section Regimes

variable {ι : Type*} {ℓ : Filter ι} {n : ι → ℕ} {p : ι → ℝ}

/-- **Regime 1 (`σ → 0`): two-point concentration**, at the same integers in both models. -/
theorem v3_large_supply_two_point (h : V3LargeSupplyAlong ℓ n p)
    (hσ : Tendsto (fun i => v3Sigma (n i) (p i)) ℓ (nhds 0)) :
    ∃ k : ι → ℕ,
      Tendsto (fun i => gnpProb (n i) (p i) (fun G =>
        G.chromaticNumber = (k i : ℕ∞) ∨ G.chromaticNumber = ((k i + 1 : ℕ) : ℕ∞))) ℓ (nhds 1)
      ∧ Tendsto (fun i => gnmProb (n i) (v3LSm (n i) (p i)) (fun G =>
        G.chromaticNumber = (k i : ℕ∞) ∨ G.chromaticNumber = ((k i + 1 : ℕ) : ℕ∞))) ℓ (nhds 1) := by
  have hs := v3ls_sandwich_along h
  have hb := v3ls_eventually_basic h
  have hz : ∀ᶠ i in ℓ, 2 ≤ v3ZCenter (n i) (p i) := (v3ls_center_tendsto h).1.eventually_ge_atTop 2
  have hk1 : ∀ᶠ i in ℓ, 1 ≤ Nat.floor (v3ZCenter (n i) (p i) + 1 / 2) := by
    filter_upwards [hz] with i hi
    exact Nat.one_le_floor_iff _ |>.mpr (by linarith)
  refine ⟨fun i => Nat.floor (v3ZCenter (n i) (p i) + 1 / 2), ?_, ?_⟩
  · obtain ⟨g1, g2⟩ := v3ls_two_point_of_sandwich
      (F := fun i k => gnpProb (n i) (p i) (fun G => G.chromaticNumber ≤ (k : ℕ∞)))
      (fun ε hε hε1 => (hs ε hε hε1).mono fun i hi => hi.1)
      (hb.mono fun i hi k => ⟨gnpProb_nonneg hi.2.1 hi.2.2.1 _, gnpProb_le_one hi.2.1 hi.2.2.1 _⟩)
      (hb.mono fun i hi => hi.1) hσ hz
    have g3 := g1.sub g2
    rw [sub_zero] at g3
    refine g3.congr' ?_
    filter_upwards [hk1] with i hi
    exact (v3ls_gnp_two_point hi).symm
  · obtain ⟨g1, g2⟩ := v3ls_two_point_of_sandwich
      (F := fun i k => gnmProb (n i) (v3LSm (n i) (p i)) (fun G => G.chromaticNumber ≤ (k : ℕ∞)))
      (fun ε hε hε1 => (hs ε hε hε1).mono fun i hi => hi.2)
      (hb.mono fun i hi k => ⟨gnmProb_nonneg _ _ _, gnmProb_le_one hi.2.2.2 _⟩)
      (hb.mono fun i hi => hi.1) hσ hz
    have g3 := g1.sub g2
    rw [sub_zero] at g3
    refine g3.congr' ?_
    filter_upwards [hk1] with i hi
    exact (v3ls_gnm_two_point hi).symm

/-- **Regime 2 (`σ → t ∈ (0, ∞)`): rounded normal limit.** If also `z_n - ⌊z_n⌋ → u`, then
`χ - ⌊z_n⌋ ⇒ ⌈u + t Z⌉`, in both models with the same centre. -/
theorem v3_large_supply_rounded_normal (h : V3LargeSupplyAlong ℓ n p) {t u : ℝ} (ht : 0 < t)
    (hσ : Tendsto (fun i => v3Sigma (n i) (p i)) ℓ (nhds t))
    (hu : Tendsto (fun i => v3ZCenter (n i) (p i) - (⌊v3ZCenter (n i) (p i)⌋ : ℝ)) ℓ (nhds u))
    (j : ℤ) :
    Tendsto (fun i => gnpProb (n i) (p i) (fun G =>
        (G.chromaticNumber.toNat : ℤ) - ⌊v3ZCenter (n i) (p i)⌋ ≤ j)) ℓ
      (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ j}, stdNormalPDF x))
    ∧ Tendsto (fun i => gnmProb (n i) (v3LSm (n i) (p i)) (fun G =>
        (G.chromaticNumber.toNat : ℤ) - ⌊v3ZCenter (n i) (p i)⌋ ≤ j)) ℓ
      (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ j}, stdNormalPDF x)) := by
  rw [v3ls_rounded_normal ht]
  have hs := v3ls_sandwich_along h
  set z : ι → ℝ := fun i => v3ZCenter (n i) (p i)
  set σ : ι → ℝ := fun i => v3Sigma (n i) (p i)
  set k : ι → ℕ := fun i => (⌊z i⌋ + j).toNat
  have hz : ∀ᶠ i in ℓ, 0 ≤ ⌊z i⌋ + j := by
    filter_upwards [(v3ls_center_tendsto h).1.eventually_ge_atTop (1 - (j : ℝ))] with i hi
    have : (-j : ℤ) ≤ ⌊z i⌋ := Int.le_floor.mpr (by push_cast; change _ ≤ v3ZCenter (n i) (p i); linarith)
    linarith
  have hσt : ∀ᶠ i in ℓ, t / 2 ≤ σ i := (hσ.eventually (lt_mem_nhds (by linarith : t / 2 < t))).mono
    fun i hi => hi.le
  have hkz : Tendsto (fun i => ((k i : ℝ) - z i) / σ i) ℓ (nhds (((j : ℝ) - u) / t)) := by
    refine ((tendsto_const_nhds.sub hu).div hσ ht.ne').congr' ?_
    filter_upwards [hz] with i hi
    have : (k i : ℝ) = (⌊z i⌋ : ℝ) + j := by
      have h1 : ((k i : ℕ) : ℤ) = ⌊z i⌋ + j := Int.toNat_of_nonneg hi
      exact_mod_cast h1
    simp only [Pi.div_apply]
    rw [this]; congr 1; simp only [z]; ring
  have hev : ∀ᶠ i in ℓ, ∀ G : SimpleGraph (Fin (n i)),
      (G.chromaticNumber ≤ (k i : ℕ∞) ↔ (G.chromaticNumber.toNat : ℤ) - ⌊z i⌋ ≤ j) := by
    filter_upwards [hz] with i hi G
    rw [v3ls_chromatic_le_iff]
    have h1 : ((k i : ℕ) : ℤ) = ⌊z i⌋ + j := Int.toNat_of_nonneg hi
    omega
  constructor
  · refine (v3ls_tendsto_of_sandwich
      (F := fun i k => gnpProb (n i) (p i) (fun G => G.chromaticNumber ≤ (k : ℕ∞)))
      (fun ε hε hε1 => (hs ε hε hε1).mono fun i hi => hi.1) (half_pos ht) hσt hkz).congr' ?_
    filter_upwards [hev] with i hi
    exact congrArg (gnpProb (n i) (p i)) (funext fun G => propext (hi G))
  · refine (v3ls_tendsto_of_sandwich
      (F := fun i k => gnmProb (n i) (v3LSm (n i) (p i)) (fun G => G.chromaticNumber ≤ (k : ℕ∞)))
      (fun ε hε hε1 => (hs ε hε hε1).mono fun i hi => hi.2) (half_pos ht) hσt hkz).congr' ?_
    filter_upwards [hev] with i hi
    exact congrArg (gnmProb (n i) (v3LSm (n i) (p i))) (funext fun G => propext (hi G))

/-- **Regime 3 (`σ → ∞`): Gaussian limit** `(χ - z_n) / σ_n ⇒ N(0, 1)`, in both models with the
same centre. -/
theorem v3_large_supply_gaussian (h : V3LargeSupplyAlong ℓ n p)
    (hσ : Tendsto (fun i => v3Sigma (n i) (p i)) ℓ atTop) (x : ℝ) :
    Tendsto (fun i => gnpProb (n i) (p i) (fun G =>
        ((G.chromaticNumber.toNat : ℝ) - v3ZCenter (n i) (p i)) / v3Sigma (n i) (p i) ≤ x)) ℓ
      (nhds (stdNormalCDF x))
    ∧ Tendsto (fun i => gnmProb (n i) (v3LSm (n i) (p i)) (fun G =>
        ((G.chromaticNumber.toNat : ℝ) - v3ZCenter (n i) (p i)) / v3Sigma (n i) (p i) ≤ x)) ℓ
      (nhds (stdNormalCDF x)) := by
  have hs := v3ls_sandwich_along h
  set z : ι → ℝ := fun i => v3ZCenter (n i) (p i)
  set σ : ι → ℝ := fun i => v3Sigma (n i) (p i)
  set k : ι → ℕ := fun i => Nat.floor (z i + x * σ i)
  have hσ1 : ∀ᶠ i in ℓ, 1 ≤ σ i := hσ.eventually_ge_atTop 1
  have hL : Tendsto (fun i => v3L (n i)) ℓ atTop := tendsto_log_nat_atTop.comp h.n_top
  have hz : ∀ᶠ i in ℓ, 0 ≤ z i + x * σ i := by
    filter_upwards [(v3ls_center_tendsto h).2.eventually_ge_atTop 0, hL.eventually_ge_atTop |x|, hσ1]
      with i h1 h2 h3
    have e1 : -(v3L (n i)) * σ i ≤ x * σ i :=
      mul_le_mul_of_nonneg_right (by linarith [neg_abs_le x]) (by linarith)
    change 0 ≤ z i - v3L (n i) * σ i at h1
    linarith
  have hkz : Tendsto (fun i => ((k i : ℝ) - z i) / σ i) ℓ (nhds x) := by
    have h0 : Tendsto (fun i => x - (σ i)⁻¹) ℓ (nhds x) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hσ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
    · filter_upwards [hσ1] with i h1
      have hpos : 0 < σ i := by linarith
      rw [le_div_iff₀ hpos, sub_mul, inv_mul_cancel₀ hpos.ne']
      linarith [Nat.lt_floor_add_one (z i + x * σ i)]
    · filter_upwards [hσ1, hz] with i h1 h2
      have hpos : 0 < σ i := by linarith
      rw [div_le_iff₀ hpos]
      linarith [Nat.floor_le h2]
  have hev : ∀ᶠ i in ℓ, ∀ G : SimpleGraph (Fin (n i)),
      (G.chromaticNumber ≤ (k i : ℕ∞) ↔ ((G.chromaticNumber.toNat : ℝ) - z i) / σ i ≤ x) := by
    filter_upwards [hz, hσ1] with i hi h1 G
    have hpos : 0 < σ i := by linarith
    rw [v3ls_chromatic_le_iff, div_le_iff₀ hpos, sub_le_iff_le_add', Nat.le_floor_iff hi]
  constructor
  · refine (v3ls_tendsto_of_sandwich
      (F := fun i k => gnpProb (n i) (p i) (fun G => G.chromaticNumber ≤ (k : ℕ∞)))
      (fun ε hε hε1 => (hs ε hε hε1).mono fun i hi => hi.1) one_pos hσ1 hkz).congr' ?_
    filter_upwards [hev] with i hi
    exact congrArg (gnpProb (n i) (p i)) (funext fun G => propext (hi G))
  · refine (v3ls_tendsto_of_sandwich
      (F := fun i k => gnmProb (n i) (v3LSm (n i) (p i)) (fun G => G.chromaticNumber ≤ (k : ℕ∞)))
      (fun ε hε hε1 => (hs ε hε hε1).mono fun i hi => hi.2) one_pos hσ1 hkz).congr' ?_
    filter_upwards [hev] with i hi
    exact congrArg (gnmProb (n i) (v3LSm (n i) (p i))) (funext fun G => propext (hi G))

/-! ### Bounded concentration holds only when `σ → 0` -/

private theorem density_gap {R α : ℝ} (h1 : -R ≤ α) (h2 : α + 1 ≤ R) :
    stdNormalPDF R ≤ stdNormalCDF (α + 1) - stdNormalCDF α := by
  have hR : 0 ≤ R := by linarith
  have e1 : stdNormalCDF (α + 1) - stdNormalCDF α = ∫ x in Set.Ioc α (α + 1), stdNormalPDF x := by
    unfold stdNormalCDF
    rw [← Set.Iic_union_Ioc_eq_Iic (show α ≤ α + 1 by linarith),
      MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn]
    ring
  rw [e1]
  have e2 : ∫ _x in Set.Ioc α (α + 1), stdNormalPDF R = stdNormalPDF R := by
    rw [MeasureTheory.setIntegral_const]; simp
  rw [← e2]
  refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (by simp))
    integrable_stdNormalPDF.integrableOn measurableSet_Ioc fun x hx => ?_
  unfold stdNormalPDF
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have : x ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
  linarith

/-- If the width is at least `s`, every set of `B` integers misses an interval of probability at
least `κ(s, B) > 0`. -/
theorem v3ls_spread (B : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ κ ε : ℝ, 0 < κ ∧ 0 < ε ∧ ε ≤ 1 ∧ ∀ (F : ℕ → ℝ) (z σ : ℝ), 1 ≤ z → s ≤ σ →
      (∀ k : ℕ, F k ≤ stdNormalCDF (((k : ℝ) - z + ε) / σ) + ε
        ∧ stdNormalCDF (((k : ℝ) - z - ε) / σ) - ε ≤ F k) →
      ∀ S : Finset ℕ, S.card ≤ B → ∃ a b : ℕ, a ≤ b ∧ Disjoint S (Finset.Ioc a b)
        ∧ κ ≤ F b - F a := by
  set R := (B : ℝ) + (5 * B + 1) / s + 1
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hφ : 0 < stdNormalPDF R := by unfold stdNormalPDF; positivity
  refine ⟨stdNormalPDF R / 2, min 1 (stdNormalPDF R / 4), by positivity,
    lt_min one_pos (by positivity), min_le_left _ _, fun F z σ hz hσ hF S hS => ?_⟩
  set ε := min 1 (stdNormalPDF R / 4)
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ stdNormalPDF R / 4 := min_le_right _ _
  have hσpos : 0 < σ := hs.trans_le hσ
  set w := Nat.ceil σ + 2
  have hw1 : σ + 2 ≤ (w : ℝ) := by simp only [w]; push_cast; linarith [Nat.le_ceil σ]
  have hw2 : (w : ℝ) ≤ σ + 5 := by
    simp only [w]; push_cast; linarith [Nat.ceil_lt_add_one hσpos.le]
  set a : ℕ → ℕ := fun m => Nat.floor z + m * w
  have hz0 : (Nat.floor z : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hz1 : z < (Nat.floor z : ℝ) + 1 := Nat.lt_floor_add_one z
  -- some interval is missed
  obtain ⟨m, hm, hdis⟩ : ∃ m ∈ Finset.range (B + 1), Disjoint S (Finset.Ioc (a m) (a (m + 1))) := by
    by_contra hcon
    push Not at hcon
    have hch : ∀ m ∈ Finset.range (B + 1), ∃ x, x ∈ S ∧ x ∈ Finset.Ioc (a m) (a (m + 1)) :=
      fun m hm => Finset.not_disjoint_iff.mp (hcon m hm)
    choose! f hf1 hf2 using hch
    have hinj : Set.InjOn f (Finset.range (B + 1) : Set ℕ) := by
      intro x hx y hy hxy
      by_contra hne
      have hx' := Finset.mem_Ioc.mp (hf2 x (Finset.mem_coe.mp hx))
      have hy' := Finset.mem_Ioc.mp (hf2 y (Finset.mem_coe.mp hy))
      rw [hxy] at hx'
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : a (x + 1) ≤ a y := Nat.add_le_add_left (Nat.mul_le_mul_right w hlt) _
        omega
      · have : a (y + 1) ≤ a x := Nat.add_le_add_left (Nat.mul_le_mul_right w hlt) _
        omega
    have := Finset.card_le_card_of_injOn f (fun m hm => hf1 m hm) hinj
    rw [Finset.card_range] at this
    omega
  have hmB : (m : ℝ) ≤ B := by
    have := Finset.mem_range.mp hm
    exact_mod_cast (by omega : m ≤ B)
  refine ⟨a m, a (m + 1), Nat.add_le_add_left (Nat.mul_le_mul_right w (Nat.le_succ m)) _, hdis, ?_⟩
  set α := ((a m : ℝ) - z + ε) / σ
  have ham : (a m : ℝ) = (Nat.floor z : ℝ) + m * w := by simp only [a]; push_cast; ring
  have ham1 : (a (m + 1) : ℝ) = (a m : ℝ) + w := by simp only [a]; push_cast; ring
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hmw : (0 : ℝ) ≤ m * w := mul_nonneg hm0 hw0
  have g1 := (hF (a m)).1
  have g2 := (hF (a (m + 1))).2
  have hαβ : α + 1 ≤ ((a (m + 1) : ℝ) - z - ε) / σ := by
    rw [le_div_iff₀ hσpos, add_mul, div_mul_cancel₀ _ hσpos.ne', ham1]; linarith
  have h5s : (5 * (B : ℝ) + 1) / σ ≤ (5 * B + 1) / s :=
    div_le_div_of_nonneg_left (by positivity) hs hσ
  have h1s : 1 / σ ≤ (5 * (B : ℝ) + 1) / σ := div_le_div_of_nonneg_right (by linarith) hσpos.le
  have hα1 : -R ≤ α := by
    have e1 : -(1 / σ) ≤ α := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by rw [ham]; linarith) hσpos.le
    have e2 : 1 / σ ≤ R := by simp only [R]; linarith
    linarith
  have hα2 : α + 1 ≤ R := by
    have e1 : α ≤ (B * (σ + 5) + 1) / σ := by
      refine div_le_div_of_nonneg_right ?_ hσpos.le
      have : (m : ℝ) * w ≤ B * (σ + 5) := mul_le_mul hmB hw2 hw0 hB
      rw [ham]; linarith
    have e2 : (B * (σ + 5) + 1) / σ = B + (5 * B + 1) / σ := by field_simp; ring
    simp only [R]; linarith
  have h1 := density_gap hα1 hα2
  have h2 := v3ls_Phi_mono hαβ
  linarith

private theorem miss_indicator {n a b : ℕ} {S : Finset ℕ}
    (hd : Disjoint S (Finset.Ioc a b)) (G : SimpleGraph (Fin n)) :
    (if G.chromaticNumber.toNat ∈ S then (1 : ℝ) else 0)
      + (if G.chromaticNumber ≤ (b : ℕ∞) then (1 : ℝ) else 0)
      ≤ 1 + (if G.chromaticNumber ≤ (a : ℕ∞) then (1 : ℝ) else 0) := by
  simp only [v3ls_chromatic_le_iff]
  by_cases h1 : G.chromaticNumber.toNat ∈ S
  · by_cases h2 : G.chromaticNumber.toNat ≤ b
    · have h3 : G.chromaticNumber.toNat ≤ a := by
        by_contra h
        exact Finset.disjoint_left.mp hd h1 (Finset.mem_Ioc.mpr ⟨not_le.mp h, h2⟩)
      simp [h1, h2, h3]
    · simp only [h1, h2, ite_true, ite_false]; split_ifs <;> norm_num
  · by_cases h2 : G.chromaticNumber.toNat ≤ b
    · simp only [h1, h2, ite_true, ite_false]; split_ifs <;> norm_num
    · simp only [h1, h2, ite_false]; split_ifs <;> norm_num

private theorem gnp_miss {n a b : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset ℕ} (hd : Disjoint S (Finset.Ioc a b)) :
    gnpProb n p (fun G => G.chromaticNumber.toNat ∈ S)
      + gnpProb n p (fun G => G.chromaticNumber ≤ (b : ℕ∞))
      ≤ 1 + gnpProb n p (fun G => G.chromaticNumber ≤ (a : ℕ∞)) := by
  rw [gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator, ← gnpExp_add]
  calc _ ≤ gnpExp n p (fun G => (fun _ => (1 : ℝ)) G
          + (if G.chromaticNumber ≤ (a : ℕ∞) then (1 : ℝ) else 0)) :=
        gnpExp_mono hp0 hp1 fun G => by convert miss_indicator hd G
    _ = _ := by rw [gnpExp_add, gnpExp_const]; congr!

private theorem gnm_miss {n m a b : ℕ} (hm : m ≤ n.choose 2)
    {S : Finset ℕ} (hd : Disjoint S (Finset.Ioc a b)) :
    gnmProb n m (fun G => G.chromaticNumber.toNat ∈ S)
      + gnmProb n m (fun G => G.chromaticNumber ≤ (b : ℕ∞))
      ≤ 1 + gnmProb n m (fun G => G.chromaticNumber ≤ (a : ℕ∞)) := by
  have h1 : (∑ _G ∈ graphsWithEdges n m, (1 : ℝ)) / ((n.choose 2).choose m : ℝ) = 1 := by
    have h2 := gnmProb_univ (n := n) hm
    rw [gnmProb_eq_exp_indicator] at h2
    simpa [gnmExp] using h2
  rw [gnmProb_eq_exp_indicator, gnmProb_eq_exp_indicator, gnmProb_eq_exp_indicator]
  unfold gnmExp
  refine le_trans ?_ (le_of_eq (congrArg (· + _) h1))
  simp only
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun G _ => by convert miss_indicator hd G) (Nat.cast_nonneg _)

/-- **Concentration on boundedly many integers holds if and only if `σ → 0`**, in both models.
The integer sets `S i` are arbitrary (not necessarily intervals). -/
theorem v3_large_supply_bounded_concentration_iff (h : V3LargeSupplyAlong ℓ n p) :
    (Tendsto (fun i => v3Sigma (n i) (p i)) ℓ (nhds 0) ↔
      ∃ (B : ℕ) (S : ι → Finset ℕ), (∀ i, (S i).card ≤ B) ∧
        Tendsto (fun i => gnpProb (n i) (p i) (fun G => G.chromaticNumber.toNat ∈ S i)) ℓ (nhds 1))
    ∧ (Tendsto (fun i => v3Sigma (n i) (p i)) ℓ (nhds 0) ↔
      ∃ (B : ℕ) (S : ι → Finset ℕ), (∀ i, (S i).card ≤ B) ∧
        Tendsto (fun i => gnmProb (n i) (v3LSm (n i) (p i))
          (fun G => G.chromaticNumber.toNat ∈ S i)) ℓ (nhds 1)) := by
  have hs := v3ls_sandwich_along h
  have hb := v3ls_eventually_basic h
  have hz : ∀ᶠ i in ℓ, 1 ≤ v3ZCenter (n i) (p i) := (v3ls_center_tendsto h).1.eventually_ge_atTop 1
  have hmem : ∀ {N : ℕ} (k : ℕ) (G : SimpleGraph (Fin N)),
      (G.chromaticNumber = (k : ℕ∞) ∨ G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)) →
        G.chromaticNumber.toNat ∈ ({k, k + 1} : Finset ℕ) := by
    rintro N k G (hG | hG) <;> rw [hG] <;> simp
  constructor
  · constructor
    · intro hσ
      obtain ⟨k, hk, -⟩ := v3_large_supply_two_point h hσ
      refine ⟨2, fun i => {k i, k i + 1}, fun i => Finset.card_le_two, ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hk tendsto_const_nhds ?_ ?_
      · exact hb.mono fun i hi => gnpProb_mono hi.2.1 hi.2.2.1 fun G hG => hmem (k i) G hG
      · exact hb.mono fun i hi => gnpProb_le_one hi.2.1 hi.2.2.1 _
    · rintro ⟨B, S, hS, hlim⟩
      rw [Metric.tendsto_nhds]
      intro s hs0
      obtain ⟨κ, ε, hκ, hε, hε1, H⟩ := v3ls_spread B hs0
      filter_upwards [hs ε hε hε1, hb, hz, hlim.eventually (lt_mem_nhds (by linarith : 1 - κ < 1))]
        with i h1 h2 h3 h4
      rw [Real.dist_eq, sub_zero, abs_of_pos h2.1]
      by_contra hge
      obtain ⟨a, b, -, hd, hgap⟩ := H _ _ _ h3 (not_lt.mp hge) h1.1 (S i) (hS i)
      have := gnp_miss (n := n i) h2.2.1 h2.2.2.1 hd
      linarith
  · constructor
    · intro hσ
      obtain ⟨k, -, hk⟩ := v3_large_supply_two_point h hσ
      refine ⟨2, fun i => {k i, k i + 1}, fun i => Finset.card_le_two, ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hk tendsto_const_nhds ?_ ?_
      · exact hb.mono fun i hi => gnmProb_mono _ _ fun G hG => hmem (k i) G hG
      · exact hb.mono fun i hi => gnmProb_le_one hi.2.2.2 _
    · rintro ⟨B, S, hS, hlim⟩
      rw [Metric.tendsto_nhds]
      intro s hs0
      obtain ⟨κ, ε, hκ, hε, hε1, H⟩ := v3ls_spread B hs0
      filter_upwards [hs ε hε hε1, hb, hz, hlim.eventually (lt_mem_nhds (by linarith : 1 - κ < 1))]
        with i h1 h2 h3 h4
      rw [Real.dist_eq, sub_zero, abs_of_pos h2.1]
      by_contra hge
      obtain ⟨a, b, -, hd, hgap⟩ := H _ _ _ h3 (not_lt.mp hge) h1.2 (S i) (hS i)
      have := gnm_miss (n := n i) h2.2.2.2 hd
      linarith

/-- **Large-supply dichotomy (Section 11.4): all three regimes, both models, one centre.**
Let `1 ≤ p log n ≤ 4` and `μ_a > n / (log n)^50` along a filter `ℓ` with `n → ∞` (any sequence or
subsequence).  With the deterministic centre `z = v3ZCenter n p` and width `σ = v3Sigma n p`, the
same for `G(n, p)` and for `G(n, m)`, `m = ⌊p C(n, 2)⌋`:
* if `σ → 0`, then `χ ∈ {k, k + 1}` with probability tending to one;
* if `σ → t ∈ (0, ∞)` and `z - ⌊z⌋ → u`, then `χ - ⌊z⌋ ⇒ ⌈u + t Z⌉`;
* if `σ → ∞`, then `(χ - z) / σ ⇒ N(0, 1)`. -/
theorem v3_large_supply_trichotomy (h : V3LargeSupplyAlong ℓ n p) :
    (Tendsto (fun i => v3Sigma (n i) (p i)) ℓ (nhds 0) → ∃ k : ι → ℕ,
      Tendsto (fun i => gnpProb (n i) (p i) (fun G =>
        G.chromaticNumber = (k i : ℕ∞) ∨ G.chromaticNumber = ((k i + 1 : ℕ) : ℕ∞))) ℓ (nhds 1)
      ∧ Tendsto (fun i => gnmProb (n i) (v3LSm (n i) (p i)) (fun G =>
        G.chromaticNumber = (k i : ℕ∞) ∨ G.chromaticNumber = ((k i + 1 : ℕ) : ℕ∞))) ℓ (nhds 1))
    ∧ (∀ t u : ℝ, 0 < t → Tendsto (fun i => v3Sigma (n i) (p i)) ℓ (nhds t) →
        Tendsto (fun i => v3ZCenter (n i) (p i) - (⌊v3ZCenter (n i) (p i)⌋ : ℝ)) ℓ (nhds u) →
        ∀ j : ℤ,
          Tendsto (fun i => gnpProb (n i) (p i) (fun G =>
              (G.chromaticNumber.toNat : ℤ) - ⌊v3ZCenter (n i) (p i)⌋ ≤ j)) ℓ
            (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ j}, stdNormalPDF x))
          ∧ Tendsto (fun i => gnmProb (n i) (v3LSm (n i) (p i)) (fun G =>
              (G.chromaticNumber.toNat : ℤ) - ⌊v3ZCenter (n i) (p i)⌋ ≤ j)) ℓ
            (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ j}, stdNormalPDF x)))
    ∧ (Tendsto (fun i => v3Sigma (n i) (p i)) ℓ atTop → ∀ x : ℝ,
        Tendsto (fun i => gnpProb (n i) (p i) (fun G =>
            ((G.chromaticNumber.toNat : ℝ) - v3ZCenter (n i) (p i)) / v3Sigma (n i) (p i) ≤ x)) ℓ
          (nhds (stdNormalCDF x))
        ∧ Tendsto (fun i => gnmProb (n i) (v3LSm (n i) (p i)) (fun G =>
            ((G.chromaticNumber.toNat : ℝ) - v3ZCenter (n i) (p i)) / v3Sigma (n i) (p i) ≤ x)) ℓ
          (nhds (stdNormalCDF x))) :=
  ⟨v3_large_supply_two_point h, fun _ _ ht hσ hu j => v3_large_supply_rounded_normal h ht hσ hu j,
    v3_large_supply_gaussian h⟩

end Regimes

end ChiGnpE2E
