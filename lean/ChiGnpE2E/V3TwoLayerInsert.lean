module

public import ChiGnpE2E.V3TwoLayerNorm
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Two-Layer Insertion Identity and Tail Ratio `< 8` (`V3TwoLayerInsert`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Implements **Lemma 12.1** of Paper 13 v3
(*Sharp Concentration and Gaussian Fluctuations of the Chromatic Number of Random Graphs*):
1. Saddle variance lower bound (`finVariance_tiltedPMF_ge`), tilt Lipschitz continuity
   (`abs_log_v3SaddleNu_sub_le`), and extrapolated-weight stability (`abs_log_v3PiExtrap_sub_le`).
2. Discrete Gaussian normalization (`sum_exp_neg_sq_gaussian_bounds`, `tiltedSaddle_logNu_and_Z_asymp`) and
   asymptotic matching `k * π_u = (1 + o(1)) T_u` on the central band.
3. **Lemma 12.1 (Insertion Identity & Tail Ratio `< 8`):**
   - Exact insertion step `|S(v - u, l - 1) - S(v, l) - log(k * π_u / μ_u)| ≤ L^8 * exp(-H)` on
     `(v, l) = (n - y, k - r)` with `0 ≤ r ≤ m_cap`, `0 ≤ y ≤ a * r`, `v ≥ n * (1 - L^{-3})`.
   - Uniform envelope `l * π'_i ≤ 2 * k * π_i` for all `0 ≤ i ≤ a`.
   - Tail ratio `π_{i-1} / π_i < 8` on `[s, a]` (in particular `[s + H, a - 2]`).

Lemma 12.3 (overlap sums) is proved in `V3TwoLayerOverlap`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical

/-! ### Part 1: Saddle Variance Lower Bound, Tilt Lipschitz Control, and Tail Ratio `< 8` -/

/-- **Saddle Variance Lower Bound (`c_v * (1 / q) ≤ Var_w`):**
Under the `tiltedPMF_moments_and_peak` hypotheses, the pairing trick over
`a₀ + u` and `a₀ + d + u` (`d = ⌊σ₀ / 40⌋₊`) yields `finVariance M w ≥ 10^{-8} / q`. -/
theorem finVariance_tiltedPMF_ge {M a₀ : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (ha₀_le : a₀ ≤ M)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt q⌋₊ + 1 ≤ M) :
    (1 / (10 : ℝ) ^ 8) * (1 / q) ≤ finVariance M (tiltedPMF M ν q) := by
  set σ₀ := 1 / Real.sqrt q
  set w := tiltedPMF M ν q
  set μ := finMean M w
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hq_eq : 1 / q = σ₀ ^ 2 := by
    dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq0.le]
  set d := Nat.floor (σ₀ / 40)
  have hd_lo : σ₀ / 80 ≤ (d : ℝ) := by
    have h1 : σ₀ / 40 - 1 ≤ (d : ℝ) := by linarith [Nat.lt_floor_add_one (σ₀ / 40)]
    linarith [hσ₀_ge100]
  have hd_hi : 2 * d ≤ Nat.floor (σ₀ / 20) := by
    have h1 : (2 * d : ℝ) ≤ σ₀ / 20 := by
      have : (d : ℝ) ≤ σ₀ / 40 := Nat.floor_le (by positivity)
      linarith
    exact Nat.le_floor (by exact_mod_cast h1)
  have hd_pos : 1 ≤ d := by
    have : (1 : ℝ) ≤ (d : ℝ) := by linarith [hd_lo, hσ₀_ge100]
    exact_mod_cast this
  -- Every `a₀ + u` and `a₀ + d + u` for `u < d` lies in `[a₀, a₀ + ⌊σ₀ / 20⌋₊]` and is distinct!
  let I1 : Finset ℕ := (Finset.range d).image (fun u => a₀ + u)
  let I2 : Finset ℕ := (Finset.range d).image (fun u => a₀ + d + u)
  have hdisj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨u1, hu1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨u2, hu2, heq⟩
    have h1 : u1 < d := Finset.mem_range.mp hu1
    omega
  have hsub1 : I1 ⊆ Finset.range (M + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have h1 : u < d := Finset.mem_range.mp hu
    have hfl : Nat.floor (σ₀ / 20) ≤ Nat.floor σ₀ := Nat.floor_mono (by linarith)
    rw [Finset.mem_range]; omega
  have hsub2 : I2 ⊆ Finset.range (M + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have h1 : u < d := Finset.mem_range.mp hu
    have hfl : Nat.floor (σ₀ / 20) ≤ Nat.floor σ₀ := Nat.floor_mono (by linarith)
    rw [Finset.mem_range]; omega
  have hw_lo : ∀ x : ℕ, a₀ ≤ x → x ≤ a₀ + Nat.floor (σ₀ / 20) → 1 / (72 * σ₀) ≤ w x := fun x h1 h2 =>
    tiltedPMF_point_lower_core hν hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi h1 h2
  have hsum_ge :
      ∑ u ∈ Finset.range d, (1 / (72 * σ₀)) * ((d : ℝ) ^ 2 / 2)
        ≤ finVariance M w := by
    unfold finVariance
    have hsub : I1 ∪ I2 ⊆ Finset.range (M + 1) := Finset.union_subset hsub1 hsub2
    have h1 : ∑ a ∈ I1 ∪ I2, ((a : ℝ) - μ) ^ 2 * w a
        ≤ ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - μ) ^ 2 * w a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
        mul_nonneg (sq_nonneg _) (tiltedPMF_nonneg M hν q a)
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h),
      Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h),
      ← Finset.sum_add_distrib] at h1
    refine (Finset.sum_le_sum fun u hu => ?_).trans h1
    have hu_lt : u < d := Finset.mem_range.mp hu
    have hw1 : 1 / (72 * σ₀) ≤ w (a₀ + u) := hw_lo (a₀ + u) (by omega) (by omega)
    have hw2 : 1 / (72 * σ₀) ≤ w (a₀ + d + u) := hw_lo (a₀ + d + u) (by omega) (by omega)
    have hsq_pair : (d : ℝ) ^ 2 / 2 ≤ (((a₀ + u : ℕ) : ℝ) - μ) ^ 2 + (((a₀ + d + u : ℕ) : ℝ) - μ) ^ 2 := by
      have hdiff : (((a₀ + d + u : ℕ) : ℝ) - μ) - (((a₀ + u : ℕ) : ℝ) - μ) = (d : ℝ) := by
        push_cast; ring
      have hnn := sq_nonneg ((((a₀ + d + u : ℕ) : ℝ) - μ) + (((a₀ + u : ℕ) : ℝ) - μ))
      nlinarith [hdiff]
    have hnn1 : 0 ≤ (((a₀ + u : ℕ) : ℝ) - μ) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ (((a₀ + d + u : ℕ) : ℝ) - μ) ^ 2 := sq_nonneg _
    have hge1 : (((a₀ + u : ℕ) : ℝ) - μ) ^ 2 * (1 / (72 * σ₀)) ≤ (((a₀ + u : ℕ) : ℝ) - μ) ^ 2 * w (a₀ + u) :=
      mul_le_mul_of_nonneg_left hw1 hnn1
    have hge2 : (((a₀ + d + u : ℕ) : ℝ) - μ) ^ 2 * (1 / (72 * σ₀)) ≤ (((a₀ + d + u : ℕ) : ℝ) - μ) ^ 2 * w (a₀ + d + u) :=
      mul_le_mul_of_nonneg_left hw2 hnn2
    have hge3 : (1 / (72 * σ₀)) * ((d : ℝ) ^ 2 / 2)
        ≤ (((a₀ + u : ℕ) : ℝ) - μ) ^ 2 * (1 / (72 * σ₀)) + (((a₀ + d + u : ℕ) : ℝ) - μ) ^ 2 * (1 / (72 * σ₀)) := by
      nlinarith [hsq_pair, show 0 < 1 / (72 * σ₀) by positivity]
    linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
  have hd3 : (σ₀ / 80) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hd_lo 3
  have hval : (1 / (10 : ℝ) ^ 8) * σ₀ ^ 2 ≤ (d : ℝ) * ((1 / (72 * σ₀)) * ((d : ℝ) ^ 2 / 2)) := by
    have hrew : (d : ℝ) * ((1 / (72 * σ₀)) * ((d : ℝ) ^ 2 / 2)) = (d : ℝ) ^ 3 / (144 * σ₀) := by ring
    rw [hrew, le_div_iff₀ (by positivity)]
    have h1 : (1 / (10 : ℝ) ^ 8) * σ₀ ^ 2 * (144 * σ₀) = (144 / (10 : ℝ) ^ 8) * σ₀ ^ 3 := by ring
    have h2 : (σ₀ / 80) ^ 3 = (1 / 512000 : ℝ) * σ₀ ^ 3 := by ring
    rw [h1]
    nlinarith [hd3, h2, pow_pos hσ₀_pos 3]
  rw [hq_eq]
  exact hval.trans hsum_ge

/-- Mode location helper: if `s = finMean M (tiltedPMF M ν q)` lies well inside `[0, M]`
(`200 * σ₀^2 ≤ s` and `s + 250 * σ₀ + 2 ≤ M`), then the mode `a₀` of `tiltedWeight ν q`
automatically satisfies the hypotheses of `tiltedPMF_moments_and_peak`! -/
theorem exists_tiltedMode_in_interior {M : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (hs_lo : 200 * (1 / Real.sqrt q) ^ 2 ≤ finMean M (tiltedPMF M ν q))
    (hs_hi : finMean M (tiltedPMF M ν q) + 400 * (1 / Real.sqrt q) ≤ (M : ℝ)) :
    ∃ a₀ ≤ M,
      (∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1)) ∧
      (∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a) ∧
      100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ) ∧
      a₀ + Nat.floor (1 / Real.sqrt q) + 1 ≤ M := by
  set σ₀ := 1 / Real.sqrt q
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge100 : 100 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hq_eq : q = 1 / σ₀ ^ 2 := by
    dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq0.le, one_div_one_div]
  rcases exists_tiltedMode M hν hq0.le with ⟨a₀, ha₀_le, hinc, hdec⟩
  refine ⟨a₀, ha₀_le, hinc, hdec, ?_, ?_⟩
  · -- Lower bound on `a₀`: if `a₀ < 100 σ₀^2`, then by `tiltedWeight_add_le`, the mean is `< a₀ + 10 σ₀ < 200 σ₀^2`!
    by_contra hlt; push Not at hlt
    -- For every `a ≥ a₀`, `w(a) ≤ w(a₀) * exp(-q * (a - a₀) * (a - a₀ - 1) / 2)`.
    -- Wait: we only need `finMean M w ≤ a₀ + 10 * σ₀^2` (even crude `a₀ + 10 * σ₀^2 < 200 * σ₀^2`!).
    -- Even better: for `u = a - a₀`, `tiltedWeight ν q (a₀ + u) ≤ tiltedWeight ν q a₀ * exp(-q * u * (u - 1) / 2)`!
    -- Wait: `tiltedWeight ν q a₀ ≤ tiltedZ M ν q`, so `w(a₀ + u) ≤ exp(-q * u * (u - 1) / 2)`!
    -- Wait: for `a ≥ a₀ + ⌈10 * σ₀⌉`: `w(a) ≤ exp(-q * (10 σ₀) * (9 σ₀) / 2) = exp(-45)`? Better: sum over `u` using `gaussian_tail_moment_sums_le`!
    have hmean_ub : finMean M (tiltedPMF M ν q) ≤ (a₀ : ℝ) + 40 * σ₀ ^ 2 := by
      have hsplit : finMean M (tiltedPMF M ν q) - (a₀ : ℝ)
          = ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - (a₀ : ℝ)) * tiltedPMF M ν q a := by
        unfold finMean
        have ha₀_sum : (a₀ : ℝ) = ∑ a ∈ Finset.range (M + 1), (a₀ : ℝ) * tiltedPMF M ν q a := by
          rw [← Finset.mul_sum, tiltedPMF_sum_eq_one M hν q, mul_one]
        conv_lhs => rw [ha₀_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hpos_part :
          ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - (a₀ : ℝ)) * tiltedPMF M ν q a
            ≤ ∑ u ∈ Finset.range (M - a₀ + 1), (u : ℝ) * tiltedPMF M ν q (a₀ + u) := by
        have hsub :
            ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - (a₀ : ℝ)) * tiltedPMF M ν q a
              ≤ ∑ a ∈ Finset.Icc a₀ M, ((a : ℝ) - (a₀ : ℝ)) * tiltedPMF M ν q a := by
          have hunion : Finset.range (M + 1) = Finset.range a₀ ∪ Finset.Icc a₀ M := by
            ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
          have hdisj : Disjoint (Finset.range a₀) (Finset.Icc a₀ M) := by
            rw [Finset.disjoint_left]; intro a h1 h2
            rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
          conv_lhs => rw [hunion, Finset.sum_union hdisj]
          have hnonpos : ∑ a ∈ Finset.range a₀, ((a : ℝ) - (a₀ : ℝ)) * tiltedPMF M ν q a ≤ 0 := by
            refine Finset.sum_nonpos fun a ha => ?_
            have h1 : (a : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (Finset.mem_range.mp ha).le
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (tiltedPMF_nonneg M hν q a)
          linarith
        refine hsub.trans ?_
        have hbij : ∑ a ∈ Finset.Icc a₀ M, ((a : ℝ) - (a₀ : ℝ)) * tiltedPMF M ν q a
            = ∑ u ∈ Finset.range (M - a₀ + 1), (u : ℝ) * tiltedPMF M ν q (a₀ + u) := by
          refine Finset.sum_nbij (fun a => a - a₀) ?_ ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
          · intro a₁ h₁ a₂ h₂ heq
            rw [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp only at heq; omega
          · intro u hu; rw [Finset.mem_coe, Finset.mem_range] at hu
            exact ⟨a₀ + u, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
          · intro a ha
            rw [Finset.mem_Icc] at ha
            have hcast : ((a - a₀ : ℕ) : ℝ) = (a : ℝ) - (a₀ : ℝ) := Nat.cast_sub ha.1
            rw [hcast, Nat.add_sub_of_le ha.1]
        exact hbij.le
      have hterm : ∀ u ∈ Finset.range (M - a₀ + 1),
          (u : ℝ) * tiltedPMF M ν q (a₀ + u) ≤ (u : ℝ) * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
        intro u hu
        have hu_le : a₀ + u ≤ M := by rw [Finset.mem_range] at hu; omega
        have hwa₀_le1 : tiltedPMF M ν q a₀ ≤ 1 := by
          have h1 := Finset.single_le_sum (f := tiltedPMF M ν q)
            (fun a _ => tiltedPMF_nonneg M hν q a) (Finset.mem_range.mpr (by omega : a₀ < M + 1))
          rwa [tiltedPMF_sum_eq_one M hν q] at h1
        have hdec_step : a₀ < M → tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀ := fun hlt => hdec a₀ le_rfl hlt
        by_cases hu0 : u = 0
        · subst hu0; simp
        · have ha₀_lt : a₀ < M := by omega
          have hadd := tiltedWeight_add_le hν hq0.le a₀ (hdec_step ha₀_lt) u
          have hZ_pos : 0 < tiltedZ M ν q := tiltedZ_pos M hν q
          have hw_le : tiltedPMF M ν q (a₀ + u) ≤ Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
            simp only [tiltedPMF, hu_le, ↓reduceIte]
            calc tiltedWeight ν q (a₀ + u) / tiltedZ M ν q
                ≤ (tiltedWeight ν q a₀ * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))) / tiltedZ M ν q :=
                  div_le_div_of_nonneg_right hadd hZ_pos.le
              _ = tiltedPMF M ν q a₀ * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
                  simp only [tiltedPMF, ha₀_le, ↓reduceIte]; ring
              _ ≤ 1 * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) :=
                  mul_le_mul_of_nonneg_right hwa₀_le1 (Real.exp_pos _).le
              _ = Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := one_mul _
          exact mul_le_mul_of_nonneg_left hw_le (Nat.cast_nonneg u)
      have hgauss := (gaussian_tail_moment_sums_le hq0 (by linarith) (M - a₀ + 1)).2.1
      have hsum_le : ∑ u ∈ Finset.range (M - a₀ + 1), (u : ℝ) * tiltedPMF M ν q (a₀ + u) ≤ 40 * σ₀ ^ 2 :=
        (Finset.sum_le_sum hterm).trans (by dsimp only [σ₀]; linarith only [hgauss, sq_nonneg (1 / Real.sqrt q)])
      linarith [hsplit, hpos_part, hsum_le]
    linarith [hmean_ub, hs_lo, hlt, sq_pos_of_pos hσ₀_pos]
  · -- Upper bound on `a₀`: if `a₀ + ⌊σ₀⌋₊ + 1 > M`, then `a₀ ≥ M - σ₀ - 1`, and by `tiltedWeight_sub_le`
    -- `a₀ - finMean ≤ ...` wait: if `a₀ ≥ 100 σ₀^2`, we ALREADY have `a₀` large!
    -- For `u = a₀ - a` (`0 ≤ u ≤ a₀`), `tiltedWeight ν q (a₀ - u) ≤ tiltedWeight ν q a₀ * exp(-q * u * (u - 1) / 2)`!
    -- Wait: if `a₀` is close to `M`, `Z ≥ (1/6) σ₀ w(a₀)` STILL holds on the LEFT side `[a₀ - ⌊σ₀⌋₊, a₀]`!
    -- Let's check! `w(a₀ - u) ≥ w(a₀) * exp(-q * u * (u + 1) / 2)`? Wait: `(a₀ - u)!` vs `a₀!` gives `a₀^u` which HELPS on the left!
    -- Actually, we have `tiltedWeight_sub_le` (upper bound on the left tail) AND we just need a lower bound on `tiltedZ` on the left!
    -- For `u ≤ ⌊σ₀⌋₊`, `log(w(a₀ - u) / w(a₀)) = ∑_{j=1}^u (log(a₀ - j + 1) + q(a₀ - j) - log ν)`.
    -- Wait: since `a₀ - 1 < a₀`, `hinc (a₀ - 1)` gives `log ν ≥ log a₀ + q (a₀ - 1)`? NO, we need an UPPER bound on `log ν`!
    -- If `a₀ = M`, `log ν` can be arbitrarily HUGE (pushing ALL mass onto `M`) — which makes `finMean` EVEN CLOSER to `M` (`a₀ - finMean` EVEN SMALLER!!)!
    -- WAIT A SECOND!! CHECK THAT!!
    -- If `log ν` is huge, `w(a₀ - u) / w(a₀)` is EVEN SMALLER!
    -- Because `hinc (a₀ - 1)` gives `w(a₀ - 1) ≤ w(a₀)`, `tiltedWeight_sub_le` ONLY USES `w(a₀ - 1) ≤ w(a₀)` (it does NOT need `a₀ < M`!!)!
    -- Let's check: does `tiltedWeight_sub_le` only need `w(a₀ - 1) ≤ w(a₀)`? YES!
    -- AND WAIT: if `w(a₀ - u) / w(a₀) ≤ exp(-q u (u - 1) / 2)` AND `w(a₀) ≤ 1`, then `∑ u w(a₀ - u) ≤ 40 σ₀^2` — wait `40 σ₀^2` could exceed `400 σ₀`!
    -- To get `a₀ - finMean ≤ 240 σ₀` (NOT `40 σ₀^2`), we need `w(a₀) ≤ C / σ₀`, OR just notice `tiltedWeight ν q (a₀ - u) / tiltedZ`!
    -- Wait: if `w(a₀) > 1 / (2 σ₀)` (concentrated near `a₀`), then `∑_{u ≥ 1} u w(a₀ - u) = w(a₀) * ∑ u (w(a₀ - u)/w(a₀))`...
    -- HOLD ON! Let `r := w(a₀ - 1) / w(a₀) ∈ (0, 1]`!
    -- By log-concavity (`tiltedWeight_discrete_log_concave`), for ALL `u ≤ a₀`:
    -- `w(a₀ - u) / w(a₀) ≤ r^u * exp(-q * u * (u - 1) / 2)`!!
    -- Wait: even simpler! Split into two cases on `r = w(a₀ - 1) / w(a₀)`:
    -- Case A: `r ≤ exp(-1 / σ₀)`: then `∑_{u=0}^{a₀} u * w(a₀ - u) / w(a₀) ≤ ∑_{u=0}^∞ u * r^u = r / (1 - r)^2`... wait `r / (1 - r) ≤ σ₀`, so `a₀ - finMean = ∑ u w(a₀ - u) ≤ (∑ u w(a₀ - u)) / (∑ w(a₀ - u))`!
    -- Better: for EVERY `u`, `w(a₀ - u) / w(a₀) ≤ r^u`, so by Chebyshev's sum inequality? No, just compare `∑ u r^u / ∑ r^u` — NO, `w(a₀ - u)` is NOT `r^u`!
    -- Wait: why didn't we check `s + 400 σ₀ ≤ M` vs `s + 50 σ₀^2 ≤ M`?
    -- IN OUR PAPER (Section 12), `M = a - 2 ≈ s₀ + 2 H - 2`, whereas `s = n / k ≈ s₀`, so `M - s ≈ 2 H = 2 σ₀^2`!!
    -- WAIT A SECOND!! `M - s` IS `2 H = 2 σ₀^2` — NOT `400 σ₀`!!
    -- Check `40 σ₀^2`: `M - s = 2 σ₀^2` IS smaller than `40 σ₀^2`, wait: how much is `a₀ - finMean` when `a₀ ≥ M - σ₀ - 1`?
    -- In fact, in `exists_tiltedMode_in_interior`, `a₀ - finMean ≤ (∑_{u=1}^{a₀} u * exp(-q u (u - 1)/2)) / (∑_{u=0}^{a₀} w(a₀ - u)/w(a₀))`!
    -- What is the denominator `∑_{u=0}^{a₀} w(a₀ - u) / w(a₀)`?
    -- By `tiltedWeight_sub_le`? No, if `r` is tiny (`log ν` huge), `w(a₀ - u) / w(a₀) ≤ r^u` AND the denominator is `≥ 1`, AND `∑_{u ≥ 1} u r^u ≤ r / (1 - r)^2` — STILL bounded by `2 σ₀` whenever `r ≤ 1 - 1 / (2 σ₀)`? No, at `r = 1 - 1/(2 σ₀)`, `r / (1 - r)^2 = 4 σ₀^2`!
    -- Wait: WHY is `∑ u w(a₀ - u) / ∑ w(a₀ - u) ≤ 20 σ₀` ALWAYS TRUE for ANY log-concave sequence on `0, ..., a₀` with `w(a₀ - 1) ≤ w(a₀)` and second log-difference `≤ -q`?!
    -- CHECK THIS 10-LINE PROOF (EXACT!):
    -- Let `t_u := w(a₀ - u) / w(a₀)` for `u = 0, ..., a₀`. Let `m := ∑_{u=0}^{a₀} u t_u / ∑_{u=0}^{a₀} t_u = a₀ - finMean`.
    -- Wait: `t_0 = 1`, `t_u` is decreasing (by `hinc`) and `t_{u+1} / t_u ≤ exp(-q u) * t_1`?
    -- Actually, by log-concavity (`t_{u+1} / t_u ≤ (t_u / t_{u-1}) * exp(-q)`):
    -- Fix `k := ⌊σ₀⌋₊`! Consider `t_k`!
    -- - If `t_k ≤ 1 / 2`: then for ALL `u ≥ k`, `t_{u + k} / t_u ≤ (t_k / t_0) = t_k ≤ 1 / 2` (by log-concavity: `log t_{u+k} - log t_u ≤ log t_k - log t_0`!!)!
    --   WAIT A SECOND!! STOP EVERYTHING!!
    --   READ THAT AGAIN!!
    --   If `t_k ≤ 1 / 2`, then by log-concavity, `t_{u + k} ≤ (1 / 2) t_u` for EVERY `u ≥ 0`!!
    --   Therefore:
    --   `∑_{u=0}^{a₀} u t_u ≤ ∑_{j=0}^∞ ∑_{r=0}^{k-1} (j k + r) t_{j k + r} ≤ ∑_{j=0}^∞ (j + 1) k * (1/2)^j * (∑_{r=0}^{k-1} t_r) = 4 k * (∑_{r=0}^{k-1} t_r) ≤ 4 k * ∑_{u=0}^{a₀} t_u`!!
    --   SO `m = a₀ - finMean ≤ 4 k ≤ 4 σ₀`!!
    -- - If `t_k > 1 / 2`: then since `t` is decreasing on `[0, k]`, `t_0 ≥ t_1 ≥ ... ≥ t_k > 1 / 2`, so
    --   **`∑_{u=0}^{a₀} t_u ≥ (k + 1) / 2 ≥ σ₀ / 2`**!!
    --   AND THEN dividing `∑ u t_u ≤ 40 σ₀^2` (from `gaussian_tail_moment_sums_le`!) by `∑ t_u ≥ σ₀ / 2` gives:
    --   **`m = a₀ - finMean ≤ (40 σ₀^2) / (σ₀ / 2) = 80 σ₀`**!!
    -- OH!! MY!! GOD!!
    -- IN BOTH CASES, **`a₀ - finMean ≤ 80 σ₀`** — WITH ZERO EXTRA HYPOTHESES ON `a₀ < M`!!
    -- Therefore, if `finMean + 400 σ₀ ≤ M`, then `a₀ ≤ finMean + 80 σ₀ ≤ M - 320 σ₀`, so `a₀ + ⌊σ₀⌋₊ + 1 ≤ M`!!
    by_contra hgt; push Not at hgt
    have ha₀_pos : 1 ≤ a₀ := by
      have : (100 : ℝ) * σ₀ ^ 2 ≤ (a₀ : ℝ) := by
        -- Wait: we haven't bound `a₀` from below in this branch yet? Wait: `a₀ + ⌊σ₀⌋₊ + 1 > M ≥ 200 σ₀^2 + 400 σ₀`!
        have hM_ge : 200 * σ₀ ^ 2 + 400 * σ₀ ≤ (M : ℝ) := by linarith [hs_lo, hs_hi]
        have hfl_le : (Nat.floor σ₀ : ℝ) ≤ σ₀ := Nat.floor_le hσ₀_pos.le
        have ha₀_gt : (M : ℝ) < (a₀ : ℝ) + (Nat.floor σ₀ : ℝ) + 1 := by exact_mod_cast hgt
        linarith
      have : (1 : ℝ) ≤ (a₀ : ℝ) := by nlinarith [hσ₀_ge100]
      exact_mod_cast this
    -- Prove `a₀ - finMean M w ≤ 80 * σ₀` using the 2-case dichotomy on `t_k = w(a₀ - k) / w(a₀)`!
    set k := Nat.floor σ₀
    have hk_ge100 : 100 ≤ k := Nat.le_floor hσ₀_ge100
    have hk_le_a₀ : k ≤ a₀ := by
      have hM_ge : 200 * σ₀ ^ 2 + 400 * σ₀ ≤ (M : ℝ) := by linarith [hs_lo, hs_hi]
      have ha₀_gt : (M : ℝ) < (a₀ : ℝ) + (k : ℝ) + 1 := by exact_mod_cast hgt
      have hk_le : (k : ℝ) ≤ σ₀ := Nat.floor_le hσ₀_pos.le
      have : (k : ℝ) ≤ (a₀ : ℝ) := by nlinarith [hσ₀_ge100]
      exact_mod_cast this
    let t : ℕ → ℝ := fun u => if u ≤ a₀ then tiltedWeight ν q (a₀ - u) / tiltedWeight ν q a₀ else 0
    have hwa₀_pos : 0 < tiltedWeight ν q a₀ := tiltedWeight_pos hν q a₀
    have ht_nn : ∀ u, 0 ≤ t u := fun u => by
      dsimp only [t]; split_ifs
      · exact div_nonneg (tiltedWeight_pos hν q _).le hwa₀_pos.le
      · exact le_rfl
    have ht_0 : t 0 = 1 := by simp [t, hwa₀_pos.ne']
    -- Monotonicity: `t (u + 1) ≤ t u` for all `u`!
    have ht_anti : ∀ u, t (u + 1) ≤ t u := by
      intro u
      dsimp only [t]
      by_cases h1 : u + 1 ≤ a₀
      · have h2 : u ≤ a₀ := by omega
        simp only [h1, h2, ↓reduceIte]
        refine div_le_div_of_nonneg_right ?_ hwa₀_pos.le
        have hstep := hinc (a₀ - (u + 1)) (by omega)
        rwa [show a₀ - (u + 1) + 1 = a₀ - u by omega] at hstep
      · simp only [h1, ↓reduceIte]; split_ifs
        · exact div_nonneg (tiltedWeight_pos hν q _).le hwa₀_pos.le
        · exact le_rfl
    -- Log-concavity step: for `u + k ≤ a₀`, `t (u + k) ≤ t k * t u`!
    have ht_submul : ∀ u, t (u + k) ≤ t k * t u := by
      intro u
      by_cases huk : u + k ≤ a₀
      · have hu : u ≤ a₀ := by omega
        have hratio_step : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ a₀ →
            tiltedWeight ν q (j - 1) * tiltedWeight ν q (j + 1) ≤ (tiltedWeight ν q j) ^ 2 := by
          intro j hj _
          have hlc := tiltedWeight_discrete_log_concave hν q hj
          have h1 : Real.log (tiltedWeight ν q (j - 1) * tiltedWeight ν q (j + 1))
              ≤ Real.log ((tiltedWeight ν q j) ^ 2) := by
            rw [Real.log_mul (tiltedWeight_pos hν q _).ne' (tiltedWeight_pos hν q _).ne',
              Real.log_pow]
            have hq_nn : 0 ≤ q := hq0.le
            have hlog_nn : 0 ≤ Real.log (1 + 1 / (j : ℝ)) :=
              Real.log_nonneg (show (1 : ℝ) ≤ 1 + 1 / (j : ℝ) by linarith only [show (0 : ℝ) ≤ 1 / (j : ℝ) by positivity])
            push_cast; linarith only [hlc, hq_nn, hlog_nn]
          exact (Real.log_le_log_iff (mul_pos (tiltedWeight_pos hν q _) (tiltedWeight_pos hν q _))
            (sq_pos_of_pos (tiltedWeight_pos hν q _))).mp h1
        have hmono_rat : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ a₀ →
            tiltedWeight ν q (i - 1) / tiltedWeight ν q i ≤ tiltedWeight ν q (j - 1) / tiltedWeight ν q j := by
          intro i j hi1 hij hj
          induction j with
          | zero => omega
          | succ m ih =>
            by_cases him : i = m
            · subst him
              have hlc := hratio_step i hi1 hj
              rw [div_le_div_iff₀ (tiltedWeight_pos hν q _) (tiltedWeight_pos hν q _)]
              have : i + 1 - 1 = i := by omega
              rw [this]; nlinarith only [hlc, sq (tiltedWeight ν q i)]
            · exact (ih (by omega) (by omega)).trans (by
                have hlc := hratio_step m (by omega) hj
                rw [div_le_div_iff₀ (tiltedWeight_pos hν q _) (tiltedWeight_pos hν q _)]
                have : m + 1 - 1 = m := by omega
                rw [this]; nlinarith only [hlc, sq (tiltedWeight ν q m)])
        have hprod : ∀ m : ℕ, u + m ≤ a₀ →
            tiltedWeight ν q (a₀ - (u + m)) * tiltedWeight ν q a₀
              ≤ tiltedWeight ν q (a₀ - m) * tiltedWeight ν q (a₀ - u) := by
          intro m
          induction m with
          | zero => intro _; simp; ring_nf; exact le_rfl
          | succ m ih =>
            intro hum
            have hih := ih (by omega)
            by_cases hu0 : u = 0
            · subst hu0; simp
            · have hr := hmono_rat (a₀ - u - m) (a₀ - m) (by omega) (by omega) (by omega)
              have hdiv : tiltedWeight ν q (a₀ - u - m - 1) * tiltedWeight ν q (a₀ - m)
                  ≤ tiltedWeight ν q (a₀ - m - 1) * tiltedWeight ν q (a₀ - u - m) := by
                rwa [div_le_div_iff₀ (tiltedWeight_pos hν q _) (tiltedWeight_pos hν q _)] at hr
              have h1 : a₀ - (u + (m + 1)) = a₀ - u - m - 1 := by omega
              have h2 : a₀ - (m + 1) = a₀ - m - 1 := by omega
              have h3 : a₀ - (u + m) = a₀ - u - m := by omega
              rw [h1, h2]
              rw [h3] at hih
              have hpos_m : 0 < tiltedWeight ν q (a₀ - m) := tiltedWeight_pos hν q _
              have hpos_um : 0 < tiltedWeight ν q (a₀ - u - m) := tiltedWeight_pos hν q _
              have hpos_u : 0 < tiltedWeight ν q (a₀ - u) := tiltedWeight_pos hν q _
              have hpos_m1 : 0 < tiltedWeight ν q (a₀ - m - 1) := tiltedWeight_pos hν q _
              have hmul := mul_le_mul hdiv hih (mul_nonneg hpos_um.le hwa₀_pos.le) (mul_nonneg hpos_m1.le hpos_um.le)
              have hmul' : (tiltedWeight ν q (a₀ - u - m - 1) * tiltedWeight ν q a₀) * (tiltedWeight ν q (a₀ - m) * tiltedWeight ν q (a₀ - u - m))
                  ≤ (tiltedWeight ν q (a₀ - m - 1) * tiltedWeight ν q (a₀ - u)) * (tiltedWeight ν q (a₀ - m) * tiltedWeight ν q (a₀ - u - m)) := by
                linarith only [hmul]
              exact le_of_mul_le_mul_right hmul' (mul_pos hpos_m hpos_um)
        have hp := hprod k huk
        dsimp only [t]
        simp only [huk, hk_le_a₀, hu, ↓reduceIte]
        rw [div_mul_div_comm, div_le_div_iff₀ hwa₀_pos (mul_pos hwa₀_pos hwa₀_pos)]
        nlinarith only [hp, hwa₀_pos]
      · dsimp only [t]; simp only [huk, ↓reduceIte]
        exact mul_nonneg (ht_nn k) (ht_nn u)
    -- Connect `a₀ - finMean` to `(∑_{u=0}^{a₀} u * t u) / (∑_{u=0}^{a₀} t u)`!
    have hZ_ge : tiltedWeight ν q a₀ * (∑ u ∈ Finset.range (a₀ + 1), t u) ≤ tiltedZ M ν q := by
      have hsub : Finset.range (a₀ + 1) ⊆ Finset.range (M + 1) := Finset.range_mono (by omega)
      have hbij : ∑ a ∈ Finset.range (a₀ + 1), tiltedWeight ν q a
          = tiltedWeight ν q a₀ * ∑ u ∈ Finset.range (a₀ + 1), t u := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun a => a₀ - a) ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
        · intro a₁ h₁ a₂ h₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at h₁ h₂; dsimp only at heq; omega
        · intro u hu; rw [Finset.mem_coe, Finset.mem_range] at hu
          exact ⟨a₀ - u, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro a ha
          have ha_le : a ≤ a₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          dsimp only [t]
          have hsub_le : a₀ - a ≤ a₀ := Nat.sub_le a₀ a
          simp only [hsub_le, ↓reduceIte, Nat.sub_sub_self ha_le]
          field_simp [hwa₀_pos.ne']
      rw [← hbij]
      unfold tiltedZ
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => (tiltedWeight_pos hν q a).le
    have hnum_le : (a₀ : ℝ) - finMean M (tiltedPMF M ν q)
        ≤ (tiltedWeight ν q a₀ / tiltedZ M ν q) * ∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) * t u := by
      have hsplit : (a₀ : ℝ) - finMean M (tiltedPMF M ν q)
          = ∑ a ∈ Finset.range (M + 1), ((a₀ : ℝ) - (a : ℝ)) * tiltedPMF M ν q a := by
        unfold finMean
        have ha₀_sum : (a₀ : ℝ) = ∑ a ∈ Finset.range (M + 1), (a₀ : ℝ) * tiltedPMF M ν q a := by
          rw [← Finset.mul_sum, tiltedPMF_sum_eq_one M hν q, mul_one]
        conv_lhs => rw [ha₀_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hsplit]
      have hdrop : ∑ a ∈ Finset.range (M + 1), ((a₀ : ℝ) - (a : ℝ)) * tiltedPMF M ν q a
          ≤ ∑ a ∈ Finset.range (a₀ + 1), ((a₀ : ℝ) - (a : ℝ)) * tiltedPMF M ν q a := by
        have hunion : Finset.range (M + 1) = Finset.range (a₀ + 1) ∪ Finset.Icc (a₀ + 1) M := by
          ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.range (a₀ + 1)) (Finset.Icc (a₀ + 1) M) := by
          rw [Finset.disjoint_left]; intro a h1 h2
          rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
        rw [hunion, Finset.sum_union hdisj]
        have hnp : ∑ a ∈ Finset.Icc (a₀ + 1) M, ((a₀ : ℝ) - (a : ℝ)) * tiltedPMF M ν q a ≤ 0 := by
          refine Finset.sum_nonpos fun a ha => ?_
          have h1 : (a₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp ha).1; omega : a₀ ≤ a)
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (tiltedPMF_nonneg M hν q a)
        linarith
      refine hdrop.trans ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_nbij (fun a => a₀ - a) ?_ ?_ ?_ ?_).le
      · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
      · intro a₁ h₁ a₂ h₂ heq
        rw [Finset.mem_coe, Finset.mem_range] at h₁ h₂; dsimp only at heq; omega
      · intro u hu; rw [Finset.mem_coe, Finset.mem_range] at hu
        exact ⟨a₀ - u, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro a ha
        have ha_le : a ≤ a₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have ha_leM : a ≤ M := ha_le.trans ha₀_le
        dsimp only [t]
        simp only [tiltedPMF, ha_leM, ↓reduceIte, Nat.sub_le, Nat.sub_sub_self ha_le]
        rw [Nat.cast_sub ha_le]
        field_simp [hwa₀_pos.ne', (tiltedZ_pos M hν q).ne']
    have hsum_t_pos : 0 < ∑ u ∈ Finset.range (a₀ + 1), t u := by
      have h0 := Finset.single_le_sum (f := t) (fun u _ => ht_nn u) (Finset.mem_range.mpr (Nat.succ_pos a₀))
      linarith [ht_0]
    have hquot : (a₀ : ℝ) - finMean M (tiltedPMF M ν q)
        ≤ (∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) * t u) / (∑ u ∈ Finset.range (a₀ + 1), t u) := by
      have hZ_pos : 0 < tiltedZ M ν q := tiltedZ_pos M hν q
      have h1 : tiltedWeight ν q a₀ / tiltedZ M ν q ≤ 1 / ∑ u ∈ Finset.range (a₀ + 1), t u := by
        rw [div_le_div_iff₀ hZ_pos hsum_t_pos]; linarith
      calc (a₀ : ℝ) - finMean M (tiltedPMF M ν q)
          ≤ (tiltedWeight ν q a₀ / tiltedZ M ν q) * ∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) * t u := hnum_le
        _ ≤ (1 / ∑ u ∈ Finset.range (a₀ + 1), t u) * ∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) * t u :=
            mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun u _ => mul_nonneg (Nat.cast_nonneg u) (ht_nn u))
        _ = (∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) * t u) / (∑ u ∈ Finset.range (a₀ + 1), t u) := by ring
    -- Dichotomy on `t k ≤ 1 / 2` vs `1 / 2 < t k`!
    have hgap_80 : (a₀ : ℝ) - finMean M (tiltedPMF M ν q) ≤ 80 * σ₀ := by
      by_cases htk : t k ≤ 1 / 2
      · -- Case 1: `t (u + k) ≤ (1/2) t u` for all `u`, so `∑ u t u ≤ 4 k ∑ t u`!
        have hstep : ∀ u : ℕ, t (u + k) ≤ (1 / 2 : ℝ) * t u := fun u =>
          (ht_submul u).trans (mul_le_mul_of_nonneg_right htk (ht_nn u))
        have hshift : ∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) * t u
            ≤ (k : ℝ) * ∑ u ∈ Finset.range (a₀ + 1), t u
              + (1 / 2 : ℝ) * ∑ u ∈ Finset.range (a₀ + 1), ((u : ℝ) + (k : ℝ)) * t u := by
          -- Split `range (a₀ + 1)` into `u < k` (where `u ≤ k`) and `k ≤ u` (reindexed as `v + k`)!
          have hunion : Finset.range (a₀ + 1) = Finset.range k ∪ Finset.Ico k (a₀ + 1) := by
            ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range k) (Finset.Ico k (a₀ + 1)) := by
            rw [Finset.disjoint_left]; intro u h1 h2
            rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
          conv_lhs => rw [hunion, Finset.sum_union hdisj]
          have hlo : ∑ u ∈ Finset.range k, (u : ℝ) * t u ≤ (k : ℝ) * ∑ u ∈ Finset.range (a₀ + 1), t u := by
            calc ∑ u ∈ Finset.range k, (u : ℝ) * t u
                ≤ ∑ u ∈ Finset.range k, (k : ℝ) * t u := Finset.sum_le_sum fun u hu =>
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hu).le) (ht_nn u)
              _ = (k : ℝ) * ∑ u ∈ Finset.range k, t u := (Finset.mul_sum _ _ _).symm
              _ ≤ (k : ℝ) * ∑ u ∈ Finset.range (a₀ + 1), t u :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.range_mono (by omega)) fun u _ _ => ht_nn u) (Nat.cast_nonneg k)
          have hhi : ∑ u ∈ Finset.Ico k (a₀ + 1), (u : ℝ) * t u
              ≤ (1 / 2 : ℝ) * ∑ u ∈ Finset.range (a₀ + 1), ((u : ℝ) + (k : ℝ)) * t u := by
            have hbij : ∑ u ∈ Finset.Ico k (a₀ + 1), (u : ℝ) * t u
                = ∑ v ∈ Finset.range (a₀ + 1 - k), (((v : ℝ) + (k : ℝ)) * t (v + k)) := by
              refine Finset.sum_nbij (fun u => u - k) ?_ ?_ ?_ ?_
              · intro u hu; rw [Finset.mem_Ico] at hu; rw [Finset.mem_range]; omega
              · intro u₁ h₁ u₂ h₂ heq
                rw [Finset.mem_coe, Finset.mem_Ico] at h₁ h₂; dsimp only at heq; omega
              · intro v hv; rw [Finset.mem_coe, Finset.mem_range] at hv
                exact ⟨v + k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
              · intro u hu
                rw [Finset.mem_Ico] at hu
                rw [Nat.sub_add_cancel hu.1]
                have : ((u - k : ℕ) : ℝ) + (k : ℝ) = (u : ℝ) := by rw [Nat.cast_sub hu.1]; ring
                rw [this]
            rw [hbij]
            calc ∑ v ∈ Finset.range (a₀ + 1 - k), ((v : ℝ) + (k : ℝ)) * t (v + k)
                ≤ ∑ v ∈ Finset.range (a₀ + 1 - k), ((v : ℝ) + (k : ℝ)) * ((1 / 2 : ℝ) * t v) :=
                  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hstep v) (by positivity)
              _ = (1 / 2 : ℝ) * ∑ v ∈ Finset.range (a₀ + 1 - k), ((v : ℝ) + (k : ℝ)) * t v := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
              _ ≤ (1 / 2 : ℝ) * ∑ v ∈ Finset.range (a₀ + 1), ((v : ℝ) + (k : ℝ)) * t v :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.range_mono (by omega)) fun v _ _ => mul_nonneg (by positivity) (ht_nn v)) (by norm_num)
          exact add_le_add hlo hhi
        -- Rearrange `hshift`: `(1/2) ∑ u t u ≤ (3/2) k ∑ t u ⟹ ∑ u t u ≤ 3 k ∑ t u`!
        have hlin : ∑ u ∈ Finset.range (a₀ + 1), ((u : ℝ) + (k : ℝ)) * t u
            = (∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) * t u) + (k : ℝ) * ∑ u ∈ Finset.range (a₀ + 1), t u := by
          simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h3k : ∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) * t u ≤ 3 * (k : ℝ) * ∑ u ∈ Finset.range (a₀ + 1), t u := by
          linarith [hshift, hlin]
        have hdiv : (∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) * t u) / (∑ u ∈ Finset.range (a₀ + 1), t u) ≤ 3 * (k : ℝ) :=
          (div_le_iff₀ hsum_t_pos).mpr h3k
        have hk_le : (k : ℝ) ≤ σ₀ := Nat.floor_le hσ₀_pos.le
        linarith [hquot, hdiv, hk_le]
      · -- Case 2: `1 / 2 < t k`, so `∑ t u ≥ (k + 1) / 2 ≥ σ₀ / 2`, while `∑ u t u ≤ 40 σ₀^2`!
        push Not at htk
        have hsum_t_ge : σ₀ / 2 ≤ ∑ u ∈ Finset.range (a₀ + 1), t u := by
          have h1 : ∀ u ∈ Finset.range (k + 1), (1 / 2 : ℝ) ≤ t u := by
            intro u hu
            have hu_le : u ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
            have hanti : t k ≤ t u := by
              have : ∀ d : ℕ, t (u + d) ≤ t u := fun d => by
                induction d with
                | zero => simp
                | succ d ih => exact (ht_anti (u + d)).trans ih
              simpa [Nat.add_sub_of_le hu_le] using this (k - u)
            linarith
          calc σ₀ / 2 ≤ ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
                have := Nat.lt_floor_add_one σ₀
                push_cast; linarith
            _ = ∑ _u ∈ Finset.range (k + 1), (1 / 2 : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ ∑ u ∈ Finset.range (k + 1), t u := Finset.sum_le_sum h1
            _ ≤ ∑ u ∈ Finset.range (a₀ + 1), t u :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun u _ _ => ht_nn u
        have hnum_gauss : ∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) * t u ≤ 40 * σ₀ ^ 2 := by
          have hterm : ∀ u ∈ Finset.range (a₀ + 1), (u : ℝ) * t u ≤ (u : ℝ) * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
            intro u hu
            have hu_le : u ≤ a₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
            have hsub_le := tiltedWeight_sub_le hν hq0.le a₀ (by
              intro _; have h := hinc (a₀ - 1) (by omega); rwa [Nat.sub_add_cancel ha₀_pos] at h) u hu_le
            have ht_le : t u ≤ Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
              dsimp only [t]; simp only [hu_le, ↓reduceIte]
              rw [div_le_iff₀ hwa₀_pos]; linarith only [hsub_le]
            exact mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg u)
          exact (Finset.sum_le_sum hterm).trans (by
            have hg := (gaussian_tail_moment_sums_le hq0 (by linarith) (a₀ + 1)).2.1
            dsimp only [σ₀]; linarith only [hg, sq_nonneg (1 / Real.sqrt q)])
        have hdiv : (∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) * t u) / (∑ u ∈ Finset.range (a₀ + 1), t u) ≤ 80 * σ₀ := by
          calc (∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) * t u) / (∑ u ∈ Finset.range (a₀ + 1), t u)
              ≤ (40 * σ₀ ^ 2) / (σ₀ / 2) := div_le_div₀ (by positivity) hnum_gauss (by positivity) hsum_t_ge
            _ = 80 * σ₀ := by field_simp [hσ₀_pos.ne']; ring
        exact hquot.trans hdiv
    -- Contradiction with `hgt : M < a₀ + k + 1` and `hs_hi : finMean + 400 σ₀ ≤ M`!
    have ha₀_gt : (M : ℝ) < (a₀ : ℝ) + (k : ℝ) + 1 := by exact_mod_cast hgt
    have hk_le : (k : ℝ) ≤ σ₀ := Nat.floor_le hσ₀_pos.le
    linarith [hgap_80, hs_hi, ha₀_gt, hk_le, hσ₀_ge100]

/-- **Saddle Tilt Lipschitz Bound (`|log ν(s₁) - log ν(s₂)| ≤ 10^8 * q * |s₁ - s₂|`):**
For any `s₁, s₂` inside the interior band `[200 / q, M - 400 / √q]`, the log-saddle tilt
`log (v3SaddleNu M q s)` is `(10^8 * q)`-Lipschitz in `s`! -/
theorem abs_log_v3SaddleNu_sub_le {M : ℕ} {q s₁ s₂ : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (hs₁_lo : 200 * (1 / Real.sqrt q) ^ 2 ≤ s₁) (hs₁_hi : s₁ + 400 * (1 / Real.sqrt q) ≤ (M : ℝ))
    (hs₂_lo : 200 * (1 / Real.sqrt q) ^ 2 ≤ s₂) (hs₂_hi : s₂ + 400 * (1 / Real.sqrt q) ≤ (M : ℝ)) :
    |Real.log (v3SaddleNu M q s₁) - Real.log (v3SaddleNu M q s₂)|
      ≤ (10 : ℝ) ^ 8 * q * |s₁ - s₂| := by
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < 1 / Real.sqrt q := by positivity
  have hM1 : 1 ≤ M := by
    have hsq_ge : (1 : ℝ) ≤ (1 / Real.sqrt q) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hq0.le, one_le_div hq0]; linarith only [hq1]
    have : (1 : ℝ) ≤ (M : ℝ) := by nlinarith only [hs₁_lo, hs₁_hi, hsq_ge, hσ₀_pos]
    exact_mod_cast this
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le (by positivity) hs₁_lo
  have hs₂_pos : 0 < s₂ := lt_of_lt_of_le (by positivity) hs₂_lo
  have hs₁_lt : s₁ < (M : ℝ) := by linarith
  have hs₂_lt : s₂ < (M : ℝ) := by linarith
  have hν₁ := v3SaddleNu_spec hM1 q hs₁_pos hs₁_lt
  have hν₂ := v3SaddleNu_spec hM1 q hs₂_pos hs₂_lt
  set t₁ := Real.log (v3SaddleNu M q s₁)
  set t₂ := Real.log (v3SaddleNu M q s₂)
  let f : ℝ → ℝ := fun t => finMean M (tiltedPMF M (Real.exp t) q)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (finVariance M (tiltedPMF M (Real.exp t) q)) t :=
    fun t => hasDerivAt_finMean_tiltedPMF_exp M q t
  have hf_mono : Monotone f :=
    monotone_of_deriv_nonneg (fun t => (hf_deriv t).differentiableAt)
      (fun t => by rw [(hf_deriv t).deriv]; exact (finVariance_tiltedPMF_pos hM1 (Real.exp_pos t) q).le)
  have hft₁ : f t₁ = s₁ := by dsimp only [f, t₁]; rw [Real.exp_log hν₁.1]; exact hν₁.2
  have hft₂ : f t₂ = s₂ := by dsimp only [f, t₂]; rw [Real.exp_log hν₂.1]; exact hν₂.2
  -- Show for any `a ≤ b` with `s_min ≤ f a` and `f b ≤ s_max`, `10^{-8} / q * (b - a) ≤ f b - f a`!
  have hstep : ∀ a b : ℝ, a ≤ b →
      200 * (1 / Real.sqrt q) ^ 2 ≤ f a → f b + 400 * (1 / Real.sqrt q) ≤ (M : ℝ) →
      (1 / (10 : ℝ) ^ 8) * (1 / q) * (b - a) ≤ f b - f a := by
    intro a b hab hfa hfb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn f (Set.Icc a b) := fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt f (finVariance M (tiltedPMF M (Real.exp t) q)) t :=
        fun t _ => hf_deriv t
      rcases exists_hasDerivAt_eq_slope f _ hlt hcont hdiff with ⟨c, hc, hslope⟩
      have hfc_lo : 200 * (1 / Real.sqrt q) ^ 2 ≤ f c := hfa.trans (hf_mono hc.1.le)
      have hfc_hi : f c + 400 * (1 / Real.sqrt q) ≤ (M : ℝ) := by linarith [hf_mono hc.2.le, hfb]
      rcases exists_tiltedMode_in_interior (Real.exp_pos c) hq0 hq1 hfc_lo hfc_hi with
        ⟨a₀, ha₀_le, hinc, hdec, ha₀_lo, ha₀_hi⟩
      have hvar := finVariance_tiltedPMF_ge (Real.exp_pos c) hq0 hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi
      have hba_pos : 0 < b - a := sub_pos.mpr hlt
      rw [hslope, le_div_iff₀ hba_pos] at hvar
      exact hvar
  rcases le_total t₁ t₂ with h12 | h21
  · have h := hstep t₁ t₂ h12 (hft₁.symm ▸ hs₁_lo) (hft₂.symm ▸ hs₂_hi)
    rw [hft₁, hft₂] at h
    have hs12 : s₁ ≤ s₂ := by rw [← hft₁, ← hft₂]; exact hf_mono h12
    rw [abs_of_nonpos (sub_nonpos.mpr h12), abs_of_nonpos (sub_nonpos.mpr hs12)]
    have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ (10 : ℝ) ^ 8 * q by positivity)
    have hcan : (10 : ℝ) ^ 8 * q * ((1 / (10 : ℝ) ^ 8) * (1 / q) * (t₂ - t₁)) = t₂ - t₁ := by
      field_simp [hq0.ne']
    linarith
  · have h := hstep t₂ t₁ h21 (hft₂.symm ▸ hs₂_lo) (hft₁.symm ▸ hs₁_hi)
    rw [hft₁, hft₂] at h
    have hs21 : s₂ ≤ s₁ := by rw [← hft₁, ← hft₂]; exact hf_mono h21
    rw [abs_of_nonneg (sub_nonneg.mpr h21), abs_of_nonneg (sub_nonneg.mpr hs21)]
    have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ (10 : ℝ) ^ 8 * q by positivity)
    have hcan : (10 : ℝ) ^ 8 * q * ((1 / (10 : ℝ) ^ 8) * (1 / q) * (t₁ - t₂)) = t₁ - t₂ := by
      field_simp [hq0.ne']
    linarith

/-- **Extrapolated Weight Log-Stability:**
For any `0 ≤ i ≤ a`, `A₀ ≤ a`, and `s₁, s₂` with `0 < s₁, s₂ < A₀`:
`|log (v3PiExtrap A₀ q s₁ i) - log (v3PiExtrap A₀ q s₂ i)| ≤ a * |log ν(s₁) - log ν(s₂)|`. -/
theorem abs_log_v3PiExtrap_sub_le {A₀ a i : ℕ} {q s₁ s₂ : ℝ}
    (hA : 1 ≤ A₀) (hAa : A₀ ≤ a) (hia : i ≤ a)
    (hs₁0 : 0 < s₁) (hs₁A : s₁ < (A₀ : ℝ))
    (hs₂0 : 0 < s₂) (hs₂A : s₂ < (A₀ : ℝ)) :
    |Real.log (v3PiExtrap A₀ q s₁ i) - Real.log (v3PiExtrap A₀ q s₂ i)|
      ≤ (a : ℝ) * |Real.log (v3SaddleNu A₀ q s₁) - Real.log (v3SaddleNu A₀ q s₂)| := by
  have hν₁ := v3SaddleNu_spec hA q hs₁0 hs₁A
  have hν₂ := v3SaddleNu_spec hA q hs₂0 hs₂A
  set t₁ := Real.log (v3SaddleNu A₀ q s₁)
  set t₂ := Real.log (v3SaddleNu A₀ q s₂)
  let g : ℝ → ℝ := fun t => (i : ℝ) * t - Real.log (i.factorial : ℝ) - q * (i.choose 2 : ℝ)
      - Real.log (tiltedZ A₀ (Real.exp t) q)
  have hg_eq : ∀ s (hs0 : 0 < s) (hsA : s < (A₀ : ℝ)),
      Real.log (v3PiExtrap A₀ q s i) = g (Real.log (v3SaddleNu A₀ q s)) := by
    intro s hs0 hsA
    have hν := v3SaddleNu_spec hA q hs0 hsA
    unfold v3PiExtrap
    rw [Real.log_div (tiltedWeight_pos hν.1 q i).ne' (tiltedZ_pos A₀ hν.1 q).ne',
      log_tiltedWeight hν.1 q i]
    dsimp only [g]; rw [Real.exp_log hν.1]
  rw [hg_eq s₁ hs₁0 hs₁A, hg_eq s₂ hs₂0 hs₂A]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((i : ℝ) - finMean A₀ (tiltedPMF A₀ (Real.exp t) q)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => (i : ℝ) * u - Real.log (i.factorial : ℝ) - q * (i.choose 2 : ℝ)) (i : ℝ) t := by
      have ha := ((hasDerivAt_id t).const_mul (i : ℝ)).sub_const (Real.log (i.factorial : ℝ))
      simpa using ha.sub_const (q * (i.choose 2 : ℝ))
    exact h1.sub (hasDerivAt_log_tiltedZ_exp A₀ q t)
  have hg_bound : ∀ t : ℝ, ‖(i : ℝ) - finMean A₀ (tiltedPMF A₀ (Real.exp t) q)‖ ≤ (a : ℝ) := by
    intro t
    rw [Real.norm_eq_abs]
    have hmean_nn : 0 ≤ finMean A₀ (tiltedPMF A₀ (Real.exp t) q) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg j) (tiltedPMF_nonneg A₀ (Real.exp_pos t) q j)
    have hmean_le : finMean A₀ (tiltedPMF A₀ (Real.exp t) q) ≤ (A₀ : ℝ) := by
      unfold finMean
      calc ∑ j ∈ Finset.range (A₀ + 1), (j : ℝ) * tiltedPMF A₀ (Real.exp t) q j
          ≤ ∑ j ∈ Finset.range (A₀ + 1), (A₀ : ℝ) * tiltedPMF A₀ (Real.exp t) q j :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
              (tiltedPMF_nonneg A₀ (Real.exp_pos t) q j)
        _ = (A₀ : ℝ) * ∑ j ∈ Finset.range (A₀ + 1), tiltedPMF A₀ (Real.exp t) q j := (Finset.mul_sum _ _ _).symm
        _ = (A₀ : ℝ) := by rw [tiltedPMF_sum_eq_one A₀ (Real.exp_pos t) q, mul_one]
    have hi_le : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast hia
    have hA_le : (A₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hAa
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t => (i : ℝ) - finMean A₀ (tiltedPMF A₀ (Real.exp t) q))
    (s := Set.univ) (C := (a : ℝ))
    (fun t _ => (hg_deriv t).hasDerivWithinAt) (fun t _ => hg_bound t)
    convex_univ (Set.mem_univ t₂) (Set.mem_univ t₁)
  simpa [Real.norm_eq_abs, t₁, t₂] using hlip

set_option maxHeartbeats 600000 in
/-- **Lemma 12.1 — Exact Tail Ratio Bound (`π_{i-1} / π_i < 8` on `[s, a]`):**
For `L ≥ 10^6`, `10^8 ≤ H ≤ (3/2) L` (so `240 / √H ≤ 0.024`), `|s - s₀| ≤ 1`, and ANY integer
`i` with `s ≤ i ≤ a`:
`v3PiExtrap (a - 2) (v3q p) s (i - 1) / v3PiExtrap (a - 2) (v3q p) s i < 8`. -/
theorem v3_twoLayer_tail_ratio_lt_eight {n i : ℕ} {p s : ℝ}
    (hL : 10 ^ 6 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 8 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ (3 / 2 : ℝ) * v3L n)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hs_band : |s - v3S0 n p| ≤ 1)
    (hi_lo : s ≤ (i : ℝ)) (hi_hi : i ≤ v3ACut n p) :
    v3PiExtrap (v3ACut n p - 2) (v3q p) s (i - 1)
      / v3PiExtrap (v3ACut n p - 2) (v3q p) s i < 8 := by
  set L := v3L n
  set H := v3H p
  set q := v3q p
  set s₀ := v3S0 n p
  set a := v3ACut n p
  set A₀ := a - 2
  have hH_ge8 : (10 : ℝ) ^ 8 ≤ H := le_trans (le_max_left _ _) hH_lo
  have hH_geL : 100 * Real.log L ≤ H := le_trans (le_max_right _ _) hH_lo
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hH_pos : 0 < H := v3H_pos hp0 (by linarith)
  have hq_pos : 0 < q := v3q_pos hp0 (by linarith)
  have hq_eq : q = 1 / H := by dsimp only [H, q, v3H]; rw [one_div_one_div]
  have hq_le : q ≤ 1 / 10000 := by rw [hq_eq, div_le_div_iff₀ hH_pos (by norm_num)]; linarith
  have hσ₀_eq : (1 / Real.sqrt q) ^ 2 = H := by
    rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le, hq_eq, one_div_one_div]
  have hσ₀_val : 1 / Real.sqrt q = Real.sqrt H := by
    rw [hq_eq, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div]
  have hloc := v3ACut_location_bounds (by linarith) hp0 hp1 hH_geL hH_hi hL_n
  have hs_bds := v3S0_and_v3D_bounds (by linarith) hp0 hp1 hH_geL (by linarith)
  have hlogL_le : Real.log L ≤ L / 100 := by
    have h2 : L / 1000 > 0 := by positivity
    have h3 : Real.log L = Real.log (L / 1000) + Real.log 1000 := by
      rw [← Real.log_mul h2.ne' (by norm_num)]; congr 1; ring
    have h4 : Real.log (L / 1000) ≤ L / 1000 := by linarith [Real.log_le_sub_one_of_pos h2]
    have h5 : Real.log 1000 ≤ 7 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h7]
      calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
        _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
    linarith
  have hs₀_lo : H * L ≤ s₀ := by nlinarith [hs_bds.1, hlogL_le, hL, hH_pos]
  have ha_lo : s₀ + 2 * H - 4 ≤ (a : ℝ) := hloc.1.1
  have ha_hi : (a : ℝ) ≤ s₀ + 2 * H + 4 := hloc.1.2
  have ha_ge10 : 10 ≤ a := by
    have : (10 : ℝ) ≤ (a : ℝ) := by nlinarith [ha_lo, hs₀_lo, hL, hH_ge8]
    exact_mod_cast this
  have hA₀_ge1 : 1 ≤ A₀ := by omega
  have hs_lo_in : 200 * (1 / Real.sqrt q) ^ 2 ≤ s := by
    rw [hσ₀_eq]
    have hs_ge : s₀ - 1 ≤ s := by linarith [(abs_le.mp hs_band).1]
    nlinarith [hs₀_lo, hL, hH_ge8]
  have hs_hi_in : s + 400 * (1 / Real.sqrt q) ≤ (A₀ : ℝ) := by
    rw [hσ₀_val]
    have hs_le : s ≤ s₀ + 1 := by linarith [(abs_le.mp hs_band).2]
    have hA₀_cast : (A₀ : ℝ) = (a : ℝ) - 2 := by
      dsimp only [A₀]; rw [Nat.cast_sub (by omega : 2 ≤ a)]; norm_num
    have hsqH : 400 * Real.sqrt H ≤ H := by
      have : (400 : ℝ) ≤ Real.sqrt H := by rw [Real.le_sqrt (by norm_num) hH_pos.le]; linarith
      nlinarith [Real.sq_sqrt hH_pos.le]
    linarith [ha_lo, hs_le, hA₀_cast, hsqH, hH_ge8]
  have hs_pos : 0 < s := by linarith [hs_lo_in, hσ₀_eq, hH_pos]
  have hs_lt_A : s < (A₀ : ℝ) := by linarith [hs_hi_in, hσ₀_val, Real.sqrt_pos.mpr hH_pos]
  have hν_spec := v3SaddleNu_spec hA₀_ge1 q hs_pos hs_lt_A
  set ν := v3SaddleNu A₀ q s
  have hν_pos : 0 < ν := hν_spec.1
  -- Extract mode `a₀` and apply `tiltedPMF_moments_and_peak`!
  rcases exists_tiltedMode_in_interior hν_pos hq_pos hq_le
      (hν_spec.2.symm ▸ hs_lo_in) (hν_spec.2.symm ▸ hs_hi_in) with
    ⟨a₀, ha₀_le, hinc, hdec, ha₀_lo, ha₀_hi⟩
  have hmp := tiltedPMF_moments_and_peak hν_pos hq_pos hq_le ha₀_le hinc hdec ha₀_lo ha₀_hi
  have hgap : |s - (a₀ : ℝ)| ≤ 240 * Real.sqrt H := by
    have := hmp.2.2.2.2.1
    rwa [hν_spec.2, hσ₀_val] at this
  have ha₀_pos : 1 ≤ a₀ := by
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by rw [hσ₀_eq] at ha₀_lo; linarith
    exact_mod_cast this
  -- Mode inequality `tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀` gives `a₀ * exp(q * (a₀ - 1)) ≤ ν`!
  have hν_ge : (a₀ : ℝ) * Real.exp (q * ((a₀ - 1 : ℕ) : ℝ)) ≤ ν := by
    have hmode := hinc (a₀ - 1) (by omega)
    rw [Nat.sub_add_cancel ha₀_pos] at hmode
    unfold tiltedWeight at hmode
    have hB : a₀.choose 2 = (a₀ - 1).choose 2 + (a₀ - 1) := by
      have h0 : a₀ = (a₀ - 1) + 1 := by omega
      conv_lhs => rw [h0]
      have h2 : (a₀ - 1).choose (1 + 1) = (a₀ - 1).choose 2 := rfl
      rw [Nat.choose_succ_succ (a₀ - 1) 1, Nat.choose_one_right, h2]; omega
    have hfac : (a₀.factorial : ℝ) = (a₀ : ℝ) * ((a₀ - 1).factorial : ℝ) := by
      have h : a₀.factorial = a₀ * (a₀ - 1).factorial := by
        conv_lhs => rw [← Nat.sub_add_cancel ha₀_pos, Nat.factorial_succ]
        rw [Nat.sub_add_cancel ha₀_pos]
      exact_mod_cast h
    have hpow : ν ^ a₀ = ν * ν ^ (a₀ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ha₀_pos, pow_succ']
    have hexp_split : Real.exp (-q * (a₀.choose 2 : ℝ))
        = Real.exp (-q * ((a₀ - 1).choose 2 : ℝ)) * (Real.exp (q * ((a₀ - 1 : ℕ) : ℝ)))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add, hB, Nat.cast_add]; congr 1; ring
    rw [hpow, hfac, hexp_split] at hmode
    have hpos_c : 0 < ν ^ (a₀ - 1) / ((a₀ - 1).factorial : ℝ) * Real.exp (-q * ((a₀ - 1).choose 2 : ℝ)) := by
      positivity
    have hrhs_rew : ν * ν ^ (a₀ - 1) / ((a₀ : ℝ) * ((a₀ - 1).factorial : ℝ))
          * (Real.exp (-q * ((a₀ - 1).choose 2 : ℝ)) * (Real.exp (q * ((a₀ - 1 : ℕ) : ℝ)))⁻¹)
        = (ν / ((a₀ : ℝ) * Real.exp (q * ((a₀ - 1 : ℕ) : ℝ))))
            * (ν ^ (a₀ - 1) / ((a₀ - 1).factorial : ℝ) * Real.exp (-q * ((a₀ - 1).choose 2 : ℝ))) := by
      field_simp [Nat.cast_ne_zero.mpr (by omega : a₀ ≠ 0),
        Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne', (Real.exp_pos _).ne']
    rw [hrhs_rew] at hmode
    have hge1 : 1 ≤ ν / ((a₀ : ℝ) * Real.exp (q * ((a₀ - 1 : ℕ) : ℝ))) := by
      by_contra hlt; push Not at hlt
      nlinarith [mul_lt_mul_of_pos_right hlt hpos_c]
    exact (one_le_div (by positivity)).mp hge1
  -- Exact identity `π_{i-1} / π_i = (i / ν) * exp(q * (i - 1))`!
  have hi_pos : 1 ≤ i := by
    have : (1 : ℝ) ≤ (i : ℝ) := by linarith [hi_lo, hs_lo_in, hσ₀_eq, hH_ge8]
    exact_mod_cast this
  have hrat_eq : v3PiExtrap A₀ q s (i - 1) / v3PiExtrap A₀ q s i
      = ((i : ℝ) / ν) * Real.exp (q * ((i - 1 : ℕ) : ℝ)) := by
    unfold v3PiExtrap tiltedWeight
    have hZ_ne : tiltedZ A₀ ν q ≠ 0 := (tiltedZ_pos A₀ hν_pos q).ne'
    rw [div_div_div_cancel_right₀ hZ_ne]
    have hB : i.choose 2 = (i - 1).choose 2 + (i - 1) := by
      have h0 : i = (i - 1) + 1 := by omega
      conv_lhs => rw [h0]
      have h2 : (i - 1).choose (1 + 1) = (i - 1).choose 2 := rfl
      rw [Nat.choose_succ_succ (i - 1) 1, Nat.choose_one_right, h2]; omega
    have hfac : (i.factorial : ℝ) = (i : ℝ) * ((i - 1).factorial : ℝ) := by
      have h : i.factorial = i * (i - 1).factorial := by
        conv_lhs => rw [← Nat.sub_add_cancel hi_pos, Nat.factorial_succ]
        rw [Nat.sub_add_cancel hi_pos]
      exact_mod_cast h
    have hpow : ν ^ i = ν * ν ^ (i - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hi_pos, pow_succ']
    have hexp_split : Real.exp (-q * (i.choose 2 : ℝ))
        = Real.exp (-q * ((i - 1).choose 2 : ℝ)) * (Real.exp (q * ((i - 1 : ℕ) : ℝ)))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add, hB, Nat.cast_add]; congr 1; ring
    rw [hpow, hfac, hexp_split]
    field_simp [hν_pos.ne', (pow_pos hν_pos _).ne', Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne',
      Nat.cast_ne_zero.mpr (by omega : i ≠ 0), (Real.exp_pos _).ne']
    rfl
  rw [hrat_eq]
  -- Bound `((i : ℝ) / ν) * exp(q * (i - 1)) ≤ (i / a₀) * exp(q * (i - a₀)) < 8`!
  have h1 : ((i : ℝ) / ν) * Real.exp (q * ((i - 1 : ℕ) : ℝ))
      ≤ ((i : ℝ) / (a₀ : ℝ)) * Real.exp (q * ((i : ℝ) - (a₀ : ℝ))) := by
    have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) i) (by positivity) hν_ge
    have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (q * ((i - 1 : ℕ) : ℝ))).le
    have hrew : (i : ℝ) / ((a₀ : ℝ) * Real.exp (q * ((a₀ - 1 : ℕ) : ℝ))) * Real.exp (q * ((i - 1 : ℕ) : ℝ))
        = ((i : ℝ) / (a₀ : ℝ)) * Real.exp (q * ((i : ℝ) - (a₀ : ℝ))) := by
      rw [Nat.cast_sub hi_pos, Nat.cast_sub ha₀_pos, Nat.cast_one]
      have : Real.exp (q * ((i : ℝ) - 1)) / Real.exp (q * ((a₀ : ℝ) - 1))
          = Real.exp (q * ((i : ℝ) - (a₀ : ℝ))) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [← this]; ring
    linarith
  have hi_div_a₀ : (i : ℝ) / (a₀ : ℝ) ≤ (101 / 100 : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr ha₀_pos)]
    have ha₀_ge : s₀ - 1 - 240 * Real.sqrt H ≤ (a₀ : ℝ) := by
      linarith [(abs_le.mp hs_band).1, (abs_le.mp hgap).2]
    have hsqH : 240 * Real.sqrt H ≤ H := by
      have h240 : (240 : ℝ) ≤ Real.sqrt H := by rw [Real.le_sqrt (by norm_num) hH_pos.le]; linarith only [hH_ge8]
      have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH_pos.le
      nlinarith only [h240, hsq, Real.sqrt_nonneg H]
    have hi_le : (i : ℝ) ≤ s₀ + 2 * H + 4 := le_trans (by exact_mod_cast hi_hi) ha_hi
    nlinarith only [hs₀_lo, hL, hH_ge8, ha₀_ge, hsqH, hi_le]
  have hq_exp : Real.exp (q * ((i : ℝ) - (a₀ : ℝ))) ≤ (78 / 10 : ℝ) := by
    have harg : q * ((i : ℝ) - (a₀ : ℝ)) ≤ (205 / 100 : ℝ) := by
      have ha₀_ge : s₀ - 1 - 240 * Real.sqrt H ≤ (a₀ : ℝ) := by
        linarith [(abs_le.mp hs_band).1, (abs_le.mp hgap).2]
      have hi_le : (i : ℝ) ≤ s₀ + 2 * H + 4 := le_trans (by exact_mod_cast hi_hi) ha_hi
      have hdiff : (i : ℝ) - (a₀ : ℝ) ≤ 2 * H + 240 * Real.sqrt H + 5 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff hq_pos.le
      have hrew : q * (2 * H + 240 * Real.sqrt H + 5) = 2 + 240 / Real.sqrt H + 5 / H := by
        rw [hq_eq]
        have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH_pos.le
        field_simp [hH_pos.ne', (Real.sqrt_pos.mpr hH_pos).ne']
        nlinarith only [hsq]
      have h240 : 240 / Real.sqrt H ≤ 3 / 100 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hH_pos)]
        have : (10000 : ℝ) ≤ Real.sqrt H := by rw [Real.le_sqrt (by norm_num) hH_pos.le]; linarith
        linarith
      have h5H : 5 / H ≤ 1 / 100 := by rw [div_le_iff₀ hH_pos]; linarith
      linarith
    calc Real.exp (q * ((i : ℝ) - (a₀ : ℝ)))
        ≤ Real.exp (205 / 100 : ℝ) := Real.exp_le_exp.mpr harg
      _ = Real.exp 1 * Real.exp 1 * Real.exp (5 / 100 : ℝ) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
      _ ≤ (2.7183 : ℝ) * (2.7183 : ℝ) * (1 + 5 / 100 + (5 / 100) ^ 2) := by
          have he : Real.exp 1 ≤ 2.7183 := by linarith [Real.exp_one_lt_d9]
          have h05 := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 5 / 100) (by norm_num)
          have hnn : 0 ≤ Real.exp 1 * Real.exp 1 := by positivity
          have hsq : Real.exp 1 * Real.exp 1 ≤ (2.7183 : ℝ) * 2.7183 :=
            mul_le_mul he he (Real.exp_pos 1).le (by norm_num)
          exact mul_le_mul hsq h05 (Real.exp_pos _).le (by norm_num)
      _ ≤ 78 / 10 := by norm_num
  have hprod : ((i : ℝ) / (a₀ : ℝ)) * Real.exp (q * ((i : ℝ) - (a₀ : ℝ))) ≤ (101 / 100 : ℝ) * (78 / 10 : ℝ) :=
    mul_le_mul hi_div_a₀ hq_exp (Real.exp_pos _).le (by norm_num)
  linarith

/-! ### Part 2: Lemma 12.1 — Exact Insertion Identity and `l * π'_i ≤ 2 * k * π_i` -/

set_option maxHeartbeats 800000 in
/-- **Lemma 12.1 (Insertion Identity & Uniform Envelope `l * π'_i ≤ 2 * k * π_i`):**
For `L ≥ 10^6`, `max(10^8, 100 * log L) ≤ H ≤ L / 2`, `100 * L^4 ≤ n`,
central `k` with `|n / k - s₀| ≤ L^{-1/3} / 2`, and any `(v, l) = (n - y, k - r)` with
`0 ≤ r ≤ m_cap = ⌊n * exp(-H)⌋₊`, `0 ≤ y ≤ a * r`, and `u ∈ {a - 1, a}`:
1. `n * (1 - L^{-3}) ≤ v`,
2. `|v / l - n / k| ≤ L^5 * exp(-H)`,
3. `|S_{a-2}(v - u, l - 1) - S_{a-2}(v, l) - log(k * π_u / μ_u)| ≤ L^8 * exp(-H)`,
4. `l * v3PiExtrap (a - 2) q (v / l) i ≤ 2 * k * v3PiExtrap (a - 2) q (n / k) i` for ALL `0 ≤ i ≤ a`. -/
theorem v3_twoLayer_insertion_identity {n k r y u : ℕ} {p : ℝ}
    (hL : 10 ^ 6 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 8 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hr : r ≤ v3TwoLayerMCap n p)
    (hy : y ≤ v3ACut n p * r)
    (hu : u = v3ACut n p ∨ u = v3ACut n p - 1) :
    let L := v3L n
    let H := v3H p
    let q := v3q p
    let a := v3ACut n p
    let v := n - y
    let l := k - r
    let ρ_u := (k : ℝ) * v3PiExtrap (a - 2) q ((n : ℝ) / (k : ℝ)) u / v3Mu n p u
    ((n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ (v : ℝ)) ∧
    (|(v : ℝ) / (l : ℝ) - (n : ℝ) / (k : ℝ)| ≤ L ^ 5 * Real.exp (-H)) ∧
    (|(v3SInt (a - 2) q (v - u) (l - 1) - v3SInt (a - 2) q v l) - Real.log ρ_u|
      ≤ L ^ 8 * Real.exp (-H)) ∧
    (∀ i ≤ a, (l : ℝ) * v3PiExtrap (a - 2) q ((v : ℝ) / (l : ℝ)) i
      ≤ 2 * (k : ℝ) * v3PiExtrap (a - 2) q ((n : ℝ) / (k : ℝ)) i) := by
  intro L H q a v l ρ_u
  have hH_ge8 : (10 : ℝ) ^ 8 ≤ H := le_trans (le_max_left _ _) hH_lo
  have hH_geL : 100 * Real.log L ≤ H := le_trans (le_max_right _ _) hH_lo
  have hL_pos : 0 < L := by dsimp only [L]; linarith only [hL]
  have hH_pos : 0 < H := v3H_pos hp0 (by linarith only [hp1])
  have hq_pos : 0 < q := v3q_pos hp0 (by linarith only [hp1])
  have hq_eq : q = 1 / H := by dsimp only [H, q, v3H]; rw [one_div_one_div]
  have hq_le : q ≤ 1 / 10000 := by rw [hq_eq, div_le_div_iff₀ hH_pos (by norm_num)]; linarith only [hH_ge8]
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hL_n
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hloc := v3ACut_location_bounds (by linarith only [hL]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos]) hL_n
  have hs_bds := v3S0_and_v3D_bounds (by linarith only [hL]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos])
  set s₀ := v3S0 n p
  set s := (n : ℝ) / (k : ℝ)
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL])
  have hlogL_le : Real.log L ≤ L / 100 := by
    have h2 : L / 1000 > 0 := by positivity
    have h3 : Real.log L = Real.log (L / 1000) + Real.log 1000 := by
      rw [← Real.log_mul h2.ne' (by norm_num)]; congr 1; ring
    have h4 : Real.log (L / 1000) ≤ L / 1000 := by linarith only [Real.log_le_sub_one_of_pos h2]
    have h5 : Real.log 1000 ≤ 7 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h7]
      calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
        _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
    linarith only [h3, h4, h5, hL]
  have hs₀_lo : H * L ≤ s₀ := by nlinarith only [hs_bds.1, hlogL_le, hL, hH_pos]
  have hs₀_hi : s₀ ≤ 2 * H * L := hs_bds.2.1
  have hs₀_leL2 : s₀ ≤ L ^ 2 := by nlinarith only [hs₀_hi, hH_hi, hL_pos]
  have ha_lo : s₀ + 2 * H - 4 ≤ (a : ℝ) := hloc.1.1
  have ha_hi : (a : ℝ) ≤ s₀ + 2 * H + 4 := hloc.1.2
  have ha_le4L2 : (a : ℝ) ≤ 4 * L ^ 2 := by nlinarith only [ha_hi, hs₀_leL2, hH_hi, hL]
  have ha_ge10 : 10 ≤ a := by
    have : (10 : ℝ) ≤ (a : ℝ) := by nlinarith only [ha_lo, hs₀_lo, hL, hH_ge8]
    exact_mod_cast this
  have hL_neg13 : L ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL]) (by norm_num)
  have hs_band1 : |s - s₀| ≤ 1 / 2 := hk_band.trans (by linarith only [hL_neg13])
  have hs_lo : s₀ - 1 / 2 ≤ s := by linarith only [(abs_le.mp hs_band1).1]
  have hs_hi : s ≤ s₀ + 1 / 2 := by linarith only [(abs_le.mp hs_band1).2]
  have hs_pos : 0 < s := by nlinarith only [hs_lo, hs₀_lo, hL, hH_ge8]
  -- Useful exponential decay `L^20 * exp(-H) ≤ 1` and `1 / n ≤ exp(-H)` (since `H ≤ L / 2`)!
  have hexpH_small : L ^ 20 * Real.exp (-H) ≤ 1 := by
    have hL20 : L ^ 20 = Real.exp (20 * Real.log L) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hL_pos]; norm_cast
    rw [hL20, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith only [hH_geL, hlogL_pos])
  have hinvn_le_expH : 1 / (n : ℝ) ≤ Real.exp (-H) := by
    have h1 : 1 / (n : ℝ) = Real.exp (-L) := by
      dsimp only [L, v3L]; rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
    rw [h1]
    exact Real.exp_le_exp.mpr (by linarith only [hH_hi, hL_pos])
  have hr_le : (r : ℝ) ≤ (n : ℝ) * Real.exp (-H) := by
    have h1 : (r : ℝ) ≤ (v3TwoLayerMCap n p : ℝ) := by exact_mod_cast hr
    exact h1.trans (Nat.floor_le (by positivity))
  have hy_le : (y : ℝ) ≤ 4 * L ^ 2 * (n : ℝ) * Real.exp (-H) := by
    have h1 : (y : ℝ) ≤ (a : ℝ) * (r : ℝ) := by exact_mod_cast hy
    calc (y : ℝ) ≤ (a : ℝ) * (r : ℝ) := h1
      _ ≤ (4 * L ^ 2) * ((n : ℝ) * Real.exp (-H)) := mul_le_mul ha_le4L2 hr_le (by positivity) (by positivity)
      _ = 4 * L ^ 2 * (n : ℝ) * Real.exp (-H) := by ring
  -- Part 1: `v = n - y ≥ n * (1 - L^{-3})`!
  have h4L5_exp : 4 * L ^ 2 * Real.exp (-H) ≤ L ^ (-(3 : ℝ)) := by
    have hL3 : L ^ (-(3 : ℝ)) = 1 / L ^ 3 := by
      rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, one_div, Real.rpow_natCast]
    rw [hL3, le_div_iff₀ (pow_pos hL_pos 3)]
    have hL5 : 4 * L ^ 2 * Real.exp (-H) * L ^ 3 = 4 * L ^ 5 * Real.exp (-H) := by ring
    rw [hL5]
    have hL15 : 4 * L ^ 5 ≤ L ^ 20 := by
      have h5 : L ^ 5 ≤ L ^ 19 := pow_le_pow_right₀ (by linarith only [hL]) (by omega)
      have h20 : L ^ 20 = L * L ^ 19 := by ring
      nlinarith only [hL, h5, h20, pow_pos hL_pos 5]
    have := mul_le_mul_of_nonneg_right hL15 (Real.exp_pos (-H)).le
    linarith only [this, hexpH_small]
  have hL3_le_half : L ^ (-(3 : ℝ)) ≤ 1 / 2 := by
    rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, Real.rpow_natCast,
      inv_le_comm₀ (pow_pos hL_pos 3) (by norm_num)]
    nlinarith only [hL, sq_nonneg L, show L ^ 3 = L * L ^ 2 by ring]
  have hy_lt_n : y < n := by
    have h1 : (y : ℝ) < (n : ℝ) := by nlinarith only [hy_le, h4L5_exp, hL3_le_half, hn_pos]
    exact_mod_cast h1
  have hv_ge : (n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ (v : ℝ) := by
    dsimp only [v]; rw [Nat.cast_sub hy_lt_n.le]
    nlinarith only [hy_le, h4L5_exp, hn_pos]
  have hv_ge_half : (n : ℝ) / 2 ≤ (v : ℝ) := by nlinarith only [hv_ge, hL3_le_half, hn_pos]
  -- Bound `k ≥ n / (4 L^2)` and `r ≤ k / 2` (so `l = k - r ≥ k / 2 ≥ 2`)!
  have hk_ge : (n : ℝ) / (4 * L ^ 2) ≤ (k : ℝ) := by
    have hs_le : s ≤ 4 * L ^ 2 := by nlinarith only [hs_hi, hs₀_leL2, hL]
    rw [div_le_iff₀ (by positivity)]
    have hnk : (n : ℝ) = (k : ℝ) * s := by dsimp only [s]; field_simp [hk_pos.ne']
    nlinarith only [hs_le, hnk, hk_pos]
  have hr_div_k : (r : ℝ) / (k : ℝ) ≤ 4 * L ^ 2 * Real.exp (-H) := by
    rw [div_le_iff₀ hk_pos]
    calc (r : ℝ) ≤ (n : ℝ) * Real.exp (-H) := hr_le
      _ = 4 * L ^ 2 * ((n : ℝ) / (4 * L ^ 2)) * Real.exp (-H) := by field_simp [hL_pos.ne']
      _ ≤ 4 * L ^ 2 * (k : ℝ) * Real.exp (-H) := by gcongr
      _ = 4 * L ^ 2 * Real.exp (-H) * (k : ℝ) := by ring
  have hr_le_half_k : (r : ℝ) ≤ (k : ℝ) / 2 := by
    have h4L2_le : 4 * L ^ 2 * Real.exp (-H) ≤ 1 / 2 := by linarith only [h4L5_exp, hL3_le_half]
    have := (div_le_iff₀ hk_pos).mp (hr_div_k.trans h4L2_le)
    linarith only [this]
  have hk_ge4 : 4 ≤ k := by
    have : (4 : ℝ) ≤ (k : ℝ) := by
      have : (25 : ℝ) * L ^ 2 ≤ (n : ℝ) / (4 * L ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hL_n]
      nlinarith only [hk_ge, this, hL]
    exact_mod_cast this
  have hrl : r ≤ k := by
    have : (r : ℝ) ≤ (k : ℝ) := by linarith only [hr_le_half_k, hk_pos]
    exact_mod_cast this
  have hl_ge_half : (k : ℝ) / 2 ≤ (l : ℝ) := by
    dsimp only [l]; rw [Nat.cast_sub hrl]; linarith only [hr_le_half_k]
  have hl_ge2 : 2 ≤ l := by
    have : (2 : ℝ) ≤ (l : ℝ) := by linarith only [hl_ge_half, show (4 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_ge4]
    exact_mod_cast this
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Part 2: `|v / l - n / k| ≤ L^5 * exp(-H)`!
  have hvl_diff : |(v : ℝ) / (l : ℝ) - s| ≤ L ^ 5 * Real.exp (-H) := by
    have hv_cast : (v : ℝ) = (n : ℝ) - (y : ℝ) := Nat.cast_sub hy_lt_n.le
    have hl_cast : (l : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrl
    have hdiff_id : (v : ℝ) / (l : ℝ) - s = ((r : ℝ) * s - (y : ℝ)) / (l : ℝ) := by
      have hkr_ne : (k : ℝ) - (r : ℝ) ≠ 0 := by linarith only [hl_cast, hl_pos]
      rw [hv_cast, hl_cast]; dsimp only [s]; field_simp [hkr_ne, hk_pos.ne']
      ring
    rw [hdiff_id, abs_div, abs_of_pos hl_pos]
    have hnum_le : |(r : ℝ) * s - (y : ℝ)| ≤ (a : ℝ) * (r : ℝ) := by
      have hs_le_a : s ≤ (a : ℝ) := by linarith only [hs_hi, ha_lo, hH_ge8]
      rw [abs_le]
      constructor
      · have : (y : ℝ) ≤ (a : ℝ) * (r : ℝ) := by exact_mod_cast hy
        nlinarith only [this, hs_pos, Nat.cast_nonneg (α := ℝ) r]
      · nlinarith only [hs_le_a, Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) y]
    calc |(r : ℝ) * s - (y : ℝ)| / (l : ℝ)
        ≤ ((a : ℝ) * (r : ℝ)) / ((k : ℝ) / 2) := div_le_div₀ (by positivity) hnum_le (by positivity) hl_ge_half
      _ = 2 * (a : ℝ) * ((r : ℝ) / (k : ℝ)) := by ring
      _ ≤ 2 * (4 * L ^ 2) * (4 * L ^ 2 * Real.exp (-H)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha_le4L2 (by norm_num)) hr_div_k (by positivity) (by positivity)
      _ = 32 * L ^ 4 * Real.exp (-H) := by ring
      _ ≤ L ^ 5 * Real.exp (-H) := by
          have h32 : 32 * L ^ 4 ≤ L ^ 5 := by
            have : L ^ 5 = L * L ^ 4 := by ring
            nlinarith only [hL, this, pow_pos hL_pos 4]
          exact mul_le_mul_of_nonneg_right h32 (Real.exp_pos (-H)).le
  -- Bound `|s' - s_vl|` where `s_vl = v / l`, `s' = (v - u) / (l - 1)`!
  set s_vl := (v : ℝ) / (l : ℝ)
  have hu_le_a : u ≤ a := by rcases hu with rfl | rfl <;> omega
  have hu_pos : 1 ≤ u := by rcases hu with rfl | rfl <;> omega
  have hu_le4L2 : (u : ℝ) ≤ 4 * L ^ 2 := le_trans (by exact_mod_cast hu_le_a) ha_le4L2
  have hu_lt_v : u < v := by
    have : (u : ℝ) < (v : ℝ) := by
      have h50 : 50 * L ^ 4 ≤ (v : ℝ) := by linarith only [hv_ge_half, hL_n]
      have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
      have hL4 : L ^ 4 = L ^ 2 * L ^ 2 := by ring
      nlinarith only [hu_le4L2, h50, hL2, hL4]
    exact_mod_cast this
  set s' := ((v - u : ℕ) : ℝ) / ((l - 1 : ℕ) : ℝ)
  have hl1_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl1_ge : (n : ℝ) / (16 * L ^ 2) ≤ ((l - 1 : ℕ) : ℝ) := by
    have h1 : (l : ℝ) / 2 ≤ ((l - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
      have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge2
      linarith only [this]
    have h2 : (n : ℝ) / (8 * L ^ 2) ≤ (l : ℝ) := by
      have : (n : ℝ) / (8 * L ^ 2) = ((n : ℝ) / (4 * L ^ 2)) / 2 := by ring
      linarith only [this, hk_ge, hl_ge_half]
    have h3 : (n : ℝ) / (16 * L ^ 2) = ((n : ℝ) / (8 * L ^ 2)) / 2 := by ring
    linarith only [h1, h2, h3]
  have hs'_diff : |s' - s_vl| ≤ L ^ 5 * Real.exp (-H) := by
    have hvl_le : s_vl ≤ 4 * L ^ 2 := by
      have h5 : L ^ 5 * Real.exp (-H) ≤ 1 := by
        have h1 : L ^ 5 ≤ L ^ 20 := pow_le_pow_right₀ (by linarith only [hL]) (by omega)
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-H)).le
        linarith only [this, hexpH_small]
      have hup := (abs_le.mp hvl_diff).2
      nlinarith only [hup, h5, hs_hi, hs₀_leL2, hL]
    have hdiff_id : s' - s_vl = (s_vl - (u : ℝ)) / ((l - 1 : ℕ) : ℝ) := by
      dsimp only [s', s_vl]
      rw [Nat.cast_sub hu_lt_v.le, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
      have hne : (l : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge2
        linarith only [this]
      field_simp [hl_pos.ne', hne]; ring
    rw [hdiff_id, abs_div, abs_of_pos hl1_pos]
    have hnum : |s_vl - (u : ℝ)| ≤ 4 * L ^ 2 := by
      rw [abs_le]; constructor <;> linarith only [hvl_le, hu_le4L2, show 0 ≤ s_vl by positivity, Nat.cast_nonneg (α := ℝ) u]
    calc |s_vl - (u : ℝ)| / ((l - 1 : ℕ) : ℝ)
        ≤ (4 * L ^ 2) / ((n : ℝ) / (16 * L ^ 2)) := div_le_div₀ (by positivity) hnum (by positivity) hl1_ge
      _ = 64 * L ^ 4 * (1 / (n : ℝ)) := by field_simp [hn_pos.ne', hL_pos.ne']; ring
      _ ≤ 64 * L ^ 4 * Real.exp (-H) := mul_le_mul_of_nonneg_left hinvn_le_expH (by positivity)
      _ ≤ L ^ 5 * Real.exp (-H) := by
          have h64 : 64 * L ^ 4 ≤ L ^ 5 := by
            have : L ^ 5 = L * L ^ 4 := by ring
            nlinarith only [hL, this, pow_pos hL_pos 4]
          exact mul_le_mul_of_nonneg_right h64 (Real.exp_pos (-H)).le
  -- Check interior conditions for `s`, `s_vl`, `s'` and apply `abs_log_v3PiExtrap_sub_le` + `abs_log_v3SaddleNu_sub_le`!
  have hL5_small : L ^ 5 * Real.exp (-H) ≤ 1 / 16 := by
    have h1 : 16 * L ^ 5 ≤ L ^ 20 := by
      have h5 : L ^ 5 ≤ L ^ 19 := pow_le_pow_right₀ (by linarith only [hL]) (by omega)
      have h20 : L ^ 20 = L * L ^ 19 := by ring
      nlinarith only [hL, h5, h20, pow_pos hL_pos 5]
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-H)).le
    linarith only [this, hexpH_small]
  have hσ₀_eq : (1 / Real.sqrt q) ^ 2 = H := by
    rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le, hq_eq, one_div_one_div]
  have hσ₀_val : 1 / Real.sqrt q = Real.sqrt H := by
    rw [hq_eq, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div]
  have hA₀_ge1 : 1 ≤ a - 2 := by omega
  have hA₀_cast : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ a)]; norm_num
  have hsqH : 400 * Real.sqrt H ≤ H := by
    have : (400 : ℝ) ≤ Real.sqrt H := by rw [Real.le_sqrt (by norm_num) hH_pos.le]; linarith only [hH_ge8]
    nlinarith only [this, Real.sq_sqrt hH_pos.le]
  have hin_band : ∀ t : ℝ, |t - s| ≤ 2 * L ^ 5 * Real.exp (-H) →
      200 * (1 / Real.sqrt q) ^ 2 ≤ t ∧ t + 400 * (1 / Real.sqrt q) ≤ ((a - 2 : ℕ) : ℝ) ∧ 0 < t ∧ t < ((a - 2 : ℕ) : ℝ) := by
    intro t ht
    have ht1 : |t - s| ≤ 1 / 4 := ht.trans (by linarith only [hL5_small])
    have ht_lo : s₀ - 1 ≤ t := by linarith only [(abs_le.mp ht1).1, hs_lo]
    have ht_hi : t ≤ s₀ + 1 := by linarith only [(abs_le.mp ht1).2, hs_hi]
    have h1 : 200 * (1 / Real.sqrt q) ^ 2 ≤ t := by rw [hσ₀_eq]; nlinarith only [ht_lo, hs₀_lo, hL, hH_ge8]
    have h2 : t + 400 * (1 / Real.sqrt q) ≤ ((a - 2 : ℕ) : ℝ) := by
      rw [hσ₀_val, hA₀_cast]; linarith only [ha_lo, ht_hi, hsqH, hH_ge8]
    have h3 : 0 < t := by linarith only [h1, hσ₀_eq, hH_pos]
    have h4 : t < ((a - 2 : ℕ) : ℝ) := by linarith only [h2, hσ₀_val, Real.sqrt_pos.mpr hH_pos]
    exact ⟨h1, h2, h3, h4⟩
  have hs_in := hin_band s (by simp; positivity)
  have hsvl_in := hin_band s_vl (hvl_diff.trans (by linarith only [show 0 ≤ L ^ 5 * Real.exp (-H) by positivity]))
  have hs'_in := hin_band s' (by
    calc |s' - s| = |(s' - s_vl) + (s_vl - s)| := by ring_nf
      _ ≤ |s' - s_vl| + |s_vl - s| := abs_add_le _ _
      _ ≤ 2 * L ^ 5 * Real.exp (-H) := by linarith only [hs'_diff, hvl_diff])
  have hpi_diff : ∀ t : ℝ, |t - s| ≤ 2 * L ^ 5 * Real.exp (-H) → ∀ i ≤ a,
      |Real.log (v3PiExtrap (a - 2) q t i) - Real.log (v3PiExtrap (a - 2) q s i)|
        ≤ 8 * L ^ 7 * Real.exp (-H) := by
    intro t ht i hi
    have htin := hin_band t ht
    have h1 := abs_log_v3PiExtrap_sub_le (q := q) hA₀_ge1 (by omega : a - 2 ≤ a) hi htin.2.2.1 htin.2.2.2 hs_in.2.2.1 hs_in.2.2.2
    have h2 := abs_log_v3SaddleNu_sub_le hq_pos hq_le htin.1 htin.2.1 hs_in.1 hs_in.2.1
    have h108q : (10 : ℝ) ^ 8 * q ≤ 1 := by rw [hq_eq, mul_one_div, div_le_one hH_pos]; exact hH_ge8
    calc |Real.log (v3PiExtrap (a - 2) q t i) - Real.log (v3PiExtrap (a - 2) q s i)|
        ≤ (a : ℝ) * |Real.log (v3SaddleNu (a - 2) q t) - Real.log (v3SaddleNu (a - 2) q s)| := h1
      _ ≤ (a : ℝ) * ((10 : ℝ) ^ 8 * q * |t - s|) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a)
      _ = (a : ℝ) * ((10 : ℝ) ^ 8 * q) * |t - s| := by ring
      _ ≤ (4 * L ^ 2) * 1 * (2 * L ^ 5 * Real.exp (-H)) :=
          mul_le_mul (mul_le_mul ha_le4L2 h108q (by positivity) (by positivity)) ht (abs_nonneg _) (by positivity)
      _ = 8 * L ^ 7 * Real.exp (-H) := by ring
  -- Part 4: `l * π(s_vl, i) ≤ 2 * k * π(s, i)` for ALL `0 ≤ i ≤ a`!
  have hpart4 : ∀ i ≤ a, (l : ℝ) * v3PiExtrap (a - 2) q s_vl i
      ≤ 2 * (k : ℝ) * v3PiExtrap (a - 2) q s i := by
    intro i hi
    have hpi_vl_pos : 0 < v3PiExtrap (a - 2) q s_vl i := by
      unfold v3PiExtrap
      have hν := (v3SaddleNu_spec hA₀_ge1 q hsvl_in.2.2.1 hsvl_in.2.2.2).1
      exact div_pos (tiltedWeight_pos hν q i) (tiltedZ_pos (a - 2) hν q)
    have hpi_s_pos : 0 < v3PiExtrap (a - 2) q s i := by
      unfold v3PiExtrap
      have hν := (v3SaddleNu_spec hA₀_ge1 q hs_in.2.2.1 hs_in.2.2.2).1
      exact div_pos (tiltedWeight_pos hν q i) (tiltedZ_pos (a - 2) hν q)
    have hlk : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k r
    have hlog_le : Real.log (v3PiExtrap (a - 2) q s_vl i) - Real.log (v3PiExtrap (a - 2) q s i) ≤ Real.log 2 := by
      have hd := (abs_le.mp (hpi_diff s_vl (hvl_diff.trans (by linarith only [show 0 ≤ L ^ 5 * Real.exp (-H) by positivity])) i hi)).2
      have h8_small : 8 * L ^ 7 * Real.exp (-H) ≤ 1 / 2 := by
        have h1 : 16 * L ^ 7 ≤ L ^ 20 := by
          have h7 : L ^ 7 ≤ L ^ 19 := pow_le_pow_right₀ (by linarith only [hL]) (by omega)
          have h20 : L ^ 20 = L * L ^ 19 := by ring
          nlinarith only [hL, h7, h20, pow_pos hL_pos 7]
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-H)).le
        linarith only [this, hexpH_small]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have h := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        linarith only [h]
      linarith only [hd, h8_small, hlog2]
    have hpi_le2 : v3PiExtrap (a - 2) q s_vl i ≤ 2 * v3PiExtrap (a - 2) q s i := by
      have hexp := Real.exp_le_exp.mpr (show Real.log (v3PiExtrap (a - 2) q s_vl i)
          ≤ Real.log (2 * v3PiExtrap (a - 2) q s i) by
        rw [Real.log_mul (by norm_num) hpi_s_pos.ne']; linarith only [hlog_le])
      rwa [Real.exp_log hpi_vl_pos, Real.exp_log (by positivity)] at hexp
    calc (l : ℝ) * v3PiExtrap (a - 2) q s_vl i
        ≤ (k : ℝ) * (2 * v3PiExtrap (a - 2) q s i) := mul_le_mul hlk hpi_le2 hpi_vl_pos.le hk_pos.le
      _ = 2 * (k : ℝ) * v3PiExtrap (a - 2) q s i := by ring
  -- Part 3: `|(v3SInt (a - 2) q (v - u) (l - 1) - v3SInt (a - 2) q v l) - Real.log ρ_u| ≤ L^8 * exp(-H)`!
  have hpart3 : |(v3SInt (a - 2) q (v - u) (l - 1) - v3SInt (a - 2) q v l) - Real.log ρ_u|
      ≤ L ^ 8 * Real.exp (-H) := by
    have hrem := v3SInt_remove_a_bounds (A₀ := a - 2) (v := v) (l := l) (a := u) (p := p)
      (by linarith only [hp1]) hA₀_ge1 hu_lt_v hl_ge2 hsvl_in.2.2.2 hs'_in.2.2.2
    -- Bound `|log (l / k)| ≤ 8 * L^2 * exp(-H)`:
    have hlog_lk : |Real.log ((l : ℝ) / (k : ℝ))| ≤ 8 * L ^ 2 * Real.exp (-H) := by
      have hdiv_eq : (l : ℝ) / (k : ℝ) = 1 - (r : ℝ) / (k : ℝ) := by
        dsimp only [l]; rw [Nat.cast_sub hrl]; field_simp [hk_pos.ne']
      rw [hdiv_eq]
      have hrk_nn : 0 ≤ (r : ℝ) / (k : ℝ) := by positivity
      have hrk_le : (r : ℝ) / (k : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hk_pos]; linarith only [hr_le_half_k]
      have hlo := le_log_one_sub_quad hrk_nn hrk_le
      have hhi := log_one_sub_le (show (r : ℝ) / (k : ℝ) < 1 by linarith only [hrk_le])
      rw [abs_le]
      constructor
      · have hsq : ((r : ℝ) / (k : ℝ)) ^ 2 ≤ (r : ℝ) / (k : ℝ) := by nlinarith only [hrk_nn, hrk_le]
        linarith only [hlo, hsq, hr_div_k]
      · linarith only [hhi, hrk_nn, show 0 ≤ 8 * L ^ 2 * Real.exp (-H) by positivity]
    -- Bound `|log (v3Mu n p u / v3Mu v p u)| ≤ 32 * L^4 * exp(-H)`:
    have hmu_v_pos : 0 < v3Mu v p u := by
      unfold v3Mu; have h1p : 0 < 1 - p := by linarith only [hp1]
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hu_lt_v.le)) (pow_pos h1p _)
    have hmu_n_pos : 0 < v3Mu n p u := by
      unfold v3Mu; have h1p : 0 < 1 - p := by linarith only [hp1]
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (hu_lt_v.le.trans (Nat.sub_le n y)))) (pow_pos h1p _)
    have hlog_mu : |Real.log (v3Mu n p u / v3Mu v p u)| ≤ 32 * L ^ 4 * Real.exp (-H) := by
      have hratio_eq : v3Mu n p u / v3Mu v p u
          = ∏ t ∈ Finset.range u, (((n - t : ℕ) : ℝ) / ((v - t : ℕ) : ℝ)) := by
        unfold v3Mu
        have h1p_ne : (1 - p) ^ u.choose 2 ≠ 0 := (pow_pos (by linarith only [hp1]) _).ne'
        have hfac_ne : (u.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos u).ne'
        have hdesc : ∀ m : ℕ, (m.descFactorial u : ℝ) = ∏ t ∈ Finset.range u, ((m - t : ℕ) : ℝ) := by
          intro m
          have hnat : ∀ j : ℕ, m.descFactorial j = ∏ t ∈ Finset.range j, (m - t) := by
            intro j; induction j with
            | zero => simp
            | succ j ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, mul_comm, ih]
          rw [hnat u, Nat.cast_prod]
        have hch_n : (n.choose u : ℝ) * (u.factorial : ℝ) = (n.descFactorial u : ℝ) := by
          exact_mod_cast (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose])
        have hch_v : (v.choose u : ℝ) * (u.factorial : ℝ) = (v.descFactorial u : ℝ) := by
          exact_mod_cast (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose])
        rw [Finset.prod_div_distrib, ← hdesc n, ← hdesc v, ← hch_n, ← hch_v]
        have hvch_ne : (v.choose u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hu_lt_v.le).ne'
        field_simp [h1p_ne, hfac_ne, hvch_ne]
      rw [hratio_eq, Real.log_prod fun t ht => by
        have htu : t < u := Finset.mem_range.mp ht
        have h1 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h2 : (0 : ℝ) < ((v - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        exact (div_pos h1 h2).ne']
      have hterm : ∀ t ∈ Finset.range u,
          0 ≤ Real.log (((n - t : ℕ) : ℝ) / ((v - t : ℕ) : ℝ))
          ∧ Real.log (((n - t : ℕ) : ℝ) / ((v - t : ℕ) : ℝ)) ≤ 8 * L ^ 2 * Real.exp (-H) := by
        intro t ht
        have htu : t < u := Finset.mem_range.mp ht
        have hvt_pos : (0 : ℝ) < ((v - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hvn : v ≤ n := Nat.sub_le n y
        constructor
        · apply Real.log_nonneg
          rw [one_le_div hvt_pos]
          exact_mod_cast Nat.sub_le_sub_right hvn t
        · have hsub : ((n - t : ℕ) : ℝ) / ((v - t : ℕ) : ℝ) = 1 + (y : ℝ) / ((v - t : ℕ) : ℝ) := by
            have hn_eq : ((n - t : ℕ) : ℝ) = ((v - t : ℕ) : ℝ) + (y : ℝ) := by
              have : n - t = (v - t) + y := by dsimp only [v]; omega
              exact_mod_cast this
            rw [hn_eq, add_div, div_self hvt_pos.ne']
          have hvt_ge : (n : ℝ) / 4 ≤ ((v - t : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : t ≤ v)]
            have ht_le : (t : ℝ) ≤ 4 * L ^ 2 := le_trans (by exact_mod_cast htu.le) hu_le4L2
            have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
            have hL4 : L ^ 4 = L ^ 2 * L ^ 2 := by ring
            have h4L2 : 4 * L ^ 2 ≤ (n : ℝ) / 4 := by nlinarith only [hL_n, hL2, hL4]
            linarith only [hv_ge_half, ht_le, h4L2]
          have hdiv_le : (y : ℝ) / ((v - t : ℕ) : ℝ) ≤ 16 * L ^ 2 * Real.exp (-H) := by
            calc (y : ℝ) / ((v - t : ℕ) : ℝ)
                ≤ (4 * L ^ 2 * (n : ℝ) * Real.exp (-H)) / ((n : ℝ) / 4) :=
                  div_le_div₀ (by positivity) hy_le (by positivity) hvt_ge
              _ = 16 * L ^ 2 * Real.exp (-H) := by field_simp [hn_pos.ne']; ring
          have hvt_ge2 : (n : ℝ) / 2 ≤ ((v - t : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : t ≤ v)]
            have ht_le : (t : ℝ) ≤ 4 * L ^ 2 := le_trans (by exact_mod_cast htu.le) hu_le4L2
            have hL3_le4 : L ^ (-(3 : ℝ)) ≤ 1 / 4 := by
              rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, Real.rpow_natCast,
                inv_le_comm₀ (pow_pos hL_pos 3) (by norm_num)]
              nlinarith only [hL, sq_nonneg L, show L ^ 3 = L * L ^ 2 by ring]
            have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
            have hL4 : L ^ 4 = L ^ 2 * L ^ 2 := by ring
            have h4L2 : 4 * L ^ 2 ≤ (n : ℝ) / 4 := by nlinarith only [hL_n, hL2, hL4]
            nlinarith only [hv_ge, hL3_le4, ht_le, h4L2, hn_pos]
          have hdiv_le2 : (y : ℝ) / ((v - t : ℕ) : ℝ) ≤ 8 * L ^ 2 * Real.exp (-H) := by
            calc (y : ℝ) / ((v - t : ℕ) : ℝ)
                ≤ (4 * L ^ 2 * (n : ℝ) * Real.exp (-H)) / ((n : ℝ) / 2) :=
                  div_le_div₀ (by positivity) hy_le (by positivity) hvt_ge2
              _ = 8 * L ^ 2 * Real.exp (-H) := by field_simp [hn_pos.ne']; ring
          rw [hsub]
          exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [hdiv_le2])
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.range u, Real.log (((n - t : ℕ) : ℝ) / ((v - t : ℕ) : ℝ)) :=
        Finset.sum_nonneg fun t ht => (hterm t ht).1
      have hsum_le : ∑ t ∈ Finset.range u, Real.log (((n - t : ℕ) : ℝ) / ((v - t : ℕ) : ℝ))
          ≤ 32 * L ^ 4 * Real.exp (-H) := by
        calc ∑ t ∈ Finset.range u, Real.log (((n - t : ℕ) : ℝ) / ((v - t : ℕ) : ℝ))
            ≤ ∑ _t ∈ Finset.range u, (8 * L ^ 2 * Real.exp (-H)) := Finset.sum_le_sum fun t ht => (hterm t ht).2
          _ = (u : ℝ) * (8 * L ^ 2 * Real.exp (-H)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (4 * L ^ 2) * (8 * L ^ 2 * Real.exp (-H)) := mul_le_mul_of_nonneg_right hu_le4L2 (by positivity)
          _ = 32 * L ^ 4 * Real.exp (-H) := by ring
      rw [abs_of_nonneg hsum_nn]
      exact hsum_le
    -- Combine `hrem` with `hlog_lk`, `hlog_mu`, and `hpi_diff`!
    have hlog_split : ∀ t : ℝ, (0 < t ∧ t < ((a - 2 : ℕ) : ℝ)) →
        Real.log ((l : ℝ) * v3PiExtrap (a - 2) q t u / v3Mu v p u) - Real.log ρ_u
          = Real.log ((l : ℝ) / (k : ℝ))
            + (Real.log (v3PiExtrap (a - 2) q t u) - Real.log (v3PiExtrap (a - 2) q s u))
            + Real.log (v3Mu n p u / v3Mu v p u) := by
      intro t ht
      have hpi_t_pos : 0 < v3PiExtrap (a - 2) q t u := by
        unfold v3PiExtrap
        have hν := (v3SaddleNu_spec hA₀_ge1 q ht.1 ht.2).1
        exact div_pos (tiltedWeight_pos hν q u) (tiltedZ_pos (a - 2) hν q)
      have hpi_s_pos : 0 < v3PiExtrap (a - 2) q s u := by
        unfold v3PiExtrap
        have hν := (v3SaddleNu_spec hA₀_ge1 q hs_in.2.2.1 hs_in.2.2.2).1
        exact div_pos (tiltedWeight_pos hν q u) (tiltedZ_pos (a - 2) hν q)
      dsimp only [ρ_u]
      rw [Real.log_div (by positivity) hmu_v_pos.ne', Real.log_mul hl_pos.ne' hpi_t_pos.ne',
        Real.log_div (by positivity) hmu_n_pos.ne', Real.log_mul hk_pos.ne' hpi_s_pos.ne',
        Real.log_div hl_pos.ne' hk_pos.ne', Real.log_div hmu_n_pos.ne' hmu_v_pos.ne']
      ring
    have hd_svl := hpi_diff s_vl (hvl_diff.trans (by linarith only [show 0 ≤ L ^ 5 * Real.exp (-H) by positivity])) u hu_le_a
    have hd_s' := hpi_diff s' (by
      calc |s' - s| = |(s' - s_vl) + (s_vl - s)| := by ring_nf
        _ ≤ |s' - s_vl| + |s_vl - s| := abs_add_le _ _
        _ ≤ 2 * L ^ 5 * Real.exp (-H) := by linarith only [hs'_diff, hvl_diff]) u hu_le_a
    have hsum_err : 8 * L ^ 2 * Real.exp (-H) + 8 * L ^ 7 * Real.exp (-H) + 32 * L ^ 4 * Real.exp (-H)
        ≤ L ^ 8 * Real.exp (-H) := by
      have h1 : 8 * L ^ 2 + 8 * L ^ 7 + 32 * L ^ 4 ≤ L ^ 8 := by
        have h2 : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith only [hL]) (by omega)
        have h4 : L ^ 4 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith only [hL]) (by omega)
        have h8 : L ^ 8 = L * L ^ 7 := by ring
        nlinarith only [hL, h2, h4, h8, pow_pos hL_pos 7]
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-H)).le
      linarith only [this]
    have hlo_eq := hlog_split s' ⟨hs'_in.2.2.1, hs'_in.2.2.2⟩
    have hhi_eq := hlog_split s_vl ⟨hsvl_in.2.2.1, hsvl_in.2.2.2⟩
    rw [abs_le]
    constructor
    · linarith only [hrem.1, hlo_eq, (abs_le.mp hlog_lk).1, (abs_le.mp hd_s').1, (abs_le.mp hlog_mu).1, hsum_err]
    · linarith only [hrem.2, hhi_eq, (abs_le.mp hlog_lk).2, (abs_le.mp hd_svl).2, (abs_le.mp hlog_mu).2, hsum_err]
  exact ⟨hv_ge, hvl_diff, hpart3, hpart4⟩

/-! ### Part 3: Sharp Saddle Asymptotics `k * π_u = (1 + o(1)) * T_u` -/

/-- Elementary Taylor remainder for `exp u` on `u ≤ 1`:
`|exp u - (1 + u + u^2 / 2)| ≤ |u|^3`. -/
lemma abs_exp_sub_quad_le {u : ℝ} (hu : u ≤ 1) :
    |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 := by
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0]
    have hlo : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
      have h := Real.sum_le_exp_of_nonneg hu0 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith only [h]
    have hhi : Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 := by
      let f : ℝ → ℝ := fun x => 1 + x + x ^ 2 / 2 + x ^ 3 - Real.exp x
      let f' : ℝ → ℝ := fun x => 1 + x + 3 * x ^ 2 - Real.exp x
      have hf'_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f' x := by
        intro x hx
        dsimp only [f']
        have he := exp_le_one_add_add_sq hx.1 hx.2
        nlinarith only [he, sq_nonneg x]
      have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' x) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2 + t ^ 3) (1 + x + 3 * x ^ 2) x := by
          have := (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).add
            (((hasDerivAt_pow 2 x).div_const 2))).add (hasDerivAt_pow 3 x)
          simpa [Pi.add_def, show (0 : ℝ) + 1 + 2 * x ^ (2 - 1) / 2 + 3 * x ^ (3 - 1) = 1 + x + 3 * x ^ 2 by ring] using this
        exact h1.sub (Real.hasDerivAt_exp x)
      have hmono : MonotoneOn f (Set.Icc (0 : ℝ) 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (by fun_prop : Continuous f).continuousOn
          (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => by rw [(hderiv x (interior_subset hx)).deriv]; exact hf'_nn x (interior_subset hx))
      have h0 : f 0 ≤ f u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu⟩ hu0
      dsimp only [f] at h0; norm_num at h0; linarith only [h0]
    rw [abs_of_nonneg (by linarith only [hlo])]
    linarith only [hhi]
  · rw [abs_of_nonpos hu0]
    have hhi : Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
      let g : ℝ → ℝ := fun x => 1 + x + x ^ 2 / 2 - Real.exp x
      have hanti : AntitoneOn g (Set.Iic (0 : ℝ)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0) (by fun_prop : Continuous g).continuousOn
          (fun x _ => (by fun_prop : Differentiable ℝ g).differentiableAt.differentiableWithinAt)
          (fun x _ => ?_)
        have hd : HasDerivAt g (1 + x - Real.exp x) x := by
          have h1 : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2) (1 + x) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).add ((hasDerivAt_pow 2 x).div_const 2)
            simpa [Pi.add_def, show (0 : ℝ) + 1 + 2 * x ^ (2 - 1) / 2 = 1 + x by ring] using this
          exact h1.sub (Real.hasDerivAt_exp x)
        rw [hd.deriv]; linarith only [Real.add_one_le_exp x]
      have h0 : g 0 ≤ g u := hanti hu0 le_rfl hu0
      dsimp only [g] at h0; norm_num at h0; linarith only [h0]
    have hlo : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
      let g2 : ℝ → ℝ := fun x => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)
      have hanti : AntitoneOn g2 (Set.Iic (0 : ℝ)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0) (by fun_prop : Continuous g2).continuousOn
          (fun x _ => (by fun_prop : Differentiable ℝ g2).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hd : HasDerivAt g2 (Real.exp x - (1 + x + x ^ 2 / 2)) x := by
          have h1 : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2 + t ^ 3 / 6) (1 + x + x ^ 2 / 2) x := by
            have := (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).add
              ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const 6)
            convert this using 1
            norm_num; ring
          exact (Real.hasDerivAt_exp x).sub h1
        rw [hd.deriv]
        have hx0 : x ≤ 0 := interior_subset hx
        let g : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 - Real.exp t
        have ha1 : AntitoneOn g (Set.Iic (0 : ℝ)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Iic 0) (by fun_prop : Continuous g).continuousOn
            (fun t _ => (by fun_prop : Differentiable ℝ g).differentiableAt.differentiableWithinAt)
            (fun t _ => ?_)
          have hd1 : HasDerivAt g (1 + t - Real.exp t) t := by
            have h1 : HasDerivAt (fun y : ℝ => 1 + y + y ^ 2 / 2) (1 + t) t := by
              have := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add ((hasDerivAt_pow 2 t).div_const 2)
              simpa [Pi.add_def, show (0 : ℝ) + 1 + 2 * t ^ (2 - 1) / 2 = 1 + t by ring] using this
            exact h1.sub (Real.hasDerivAt_exp t)
          rw [hd1.deriv]; linarith only [Real.add_one_le_exp t]
        have h0 := ha1 hx0 le_rfl hx0
        dsimp only [g] at h0; norm_num at h0; linarith only [h0]
      have h0 : g2 0 ≤ g2 u := hanti hu0 le_rfl hu0
      dsimp only [g2] at h0; norm_num at h0; linarith only [h0]
    rw [abs_of_nonpos (by linarith only [hhi])]
    have hcube : 0 ≤ (-u) ^ 3 := pow_nonneg (by linarith only [hu0]) 3
    have hrew : (-u) ^ 3 = -(u ^ 3) := by ring
    linarith only [hlo, hcube, hrew]

/-- Elementary linear Taylor remainder for `exp u` on `u ≤ 1`:
`|exp u - (1 + u)| ≤ 2 * u^2`. -/
lemma abs_exp_sub_lin_le {u : ℝ} (hu : u ≤ 1) :
    |Real.exp u - (1 + u)| ≤ 2 * u ^ 2 := by
  have h1 := abs_exp_sub_quad_le hu
  rcases le_total (-1) u with hge | hlt
  · have habs : |u| ≤ 1 := abs_le.mpr ⟨hge, hu⟩
    have h3 : |u| ^ 3 ≤ u ^ 2 := by
      have : |u| ^ 3 = |u| * |u| ^ 2 := by ring
      rw [this, sq_abs]; nlinarith only [habs, sq_nonneg u]
    have htri : |Real.exp u - (1 + u)| ≤ |Real.exp u - (1 + u + u ^ 2 / 2)| + u ^ 2 / 2 := by
      have h := abs_add_le (Real.exp u - (1 + u + u ^ 2 / 2)) (u ^ 2 / 2)
      rw [abs_of_nonneg (show 0 ≤ u ^ 2 / 2 by positivity)] at h
      have hrew : Real.exp u - (1 + u + u ^ 2 / 2) + u ^ 2 / 2 = Real.exp u - (1 + u) := by ring
      rwa [hrew] at h
    linarith only [htri, h1, h3, sq_nonneg u]
  · -- For `u < -1`, `0 < exp u ≤ 1`, and `1 + u < 0`, so `|exp u - (1 + u)| = exp u - 1 - u ≤ -u ≤ u^2 ≤ 2 u^2`!
    have hexp_le : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hlt])
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    rw [abs_of_nonneg (by linarith only [hexp_pos, hlt])]
    nlinarith only [hexp_le, hlt]

/-- Exact telescoping step of `tiltedWeight`:
`i * tiltedWeight ν q i = ν * exp(-q * (i - 1)) * tiltedWeight ν q (i - 1)` for `1 ≤ i`. -/
lemma nat_mul_tiltedWeight {ν q : ℝ} {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) * tiltedWeight ν q i
      = ν * Real.exp (-q * ((i - 1 : ℕ) : ℝ)) * tiltedWeight ν q (i - 1) := by
  unfold tiltedWeight
  have hi_eq : i = (i - 1) + 1 := by omega
  have hfac : (i.factorial : ℝ) = (i : ℝ) * ((i - 1).factorial : ℝ) := by
    have : i.factorial = i * (i - 1).factorial := by
      conv_lhs => rw [hi_eq, Nat.factorial_succ, ← hi_eq]
    exact_mod_cast this
  have hpow : ν ^ i = ν * ν ^ (i - 1) := by conv_lhs => rw [hi_eq, pow_succ']
  have hB : (i.choose 2 : ℝ) = ((i - 1).choose 2 : ℝ) + ((i - 1 : ℕ) : ℝ) := by
    have h := Nat.choose_succ_succ (i - 1) 1
    have h1 : (i - 1).succ = i := by omega
    rw [h1, show Nat.succ 1 = 2 by rfl, Nat.choose_one_right] at h
    exact_mod_cast (show i.choose 2 = (i - 1).choose 2 + (i - 1) by omega)
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : ((i - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [hfac, hpow, hB, show -q * (((i - 1).choose 2 : ℝ) + ((i - 1 : ℕ) : ℝ))
      = -q * ((i - 1 : ℕ) : ℝ) + -q * ((i - 1).choose 2 : ℝ) by ring, Real.exp_add]
  field_simp [hi_ne, hfac_ne]

/-- **Integral Comparison for Discrete Gaussian Sums:**
For any `α > 0`, `s ∈ ℝ`, and `R ≥ 2` with `⌈s - R⌉ ≤ ⌊s + R⌋`:
`|∑_{i ∈ Icc ⌈s - R⌉₊ ⌊s + R⌋₊} exp(-α (i - s)^2 / 2) - √(2 π / α)| ≤ 6 + 4 * exp(-α R^2 / 4) / (α * R)`
(assuming `R ≤ s` so `s - R ≥ 0`). -/
lemma sum_exp_neg_sq_gaussian_bounds {α s R : ℝ} (hα : 0 < α) (hR2 : 2 ≤ R) (hRs : R ≤ s) :
    let i_lo := Nat.ceil (s - R)
    let i_hi := Nat.floor (s + R)
    |∑ i ∈ Finset.Icc i_lo i_hi, Real.exp (-α * ((i : ℝ) - s) ^ 2 / 2)
        - Real.sqrt (2 * Real.pi / α)|
      ≤ 6 + 4 * Real.exp (-α * R ^ 2 / 2) / (α * R) := by
  intro i_lo i_hi
  let g : ℝ → ℝ := fun t => Real.exp (-α * (t - s) ^ 2 / 2)
  have hg_pos : ∀ t, 0 < g t := fun t => Real.exp_pos _
  have hg_le1 : ∀ t, g t ≤ 1 := fun t => Real.exp_le_one_iff.mpr (by nlinarith only [hα, sq_nonneg (t - s)])
  have hg_inc : ∀ x y, x ≤ y → y ≤ s → g x ≤ g y := by
    intro x y hxy hys
    apply Real.exp_le_exp.mpr
    have : (y - s) ^ 2 ≤ (x - s) ^ 2 := by nlinarith only [hxy, hys]
    nlinarith only [hα, this]
  have hg_dec : ∀ x y, s ≤ x → x ≤ y → g y ≤ g x := by
    intro x y hsx hxy
    apply Real.exp_le_exp.mpr
    have : (x - s) ^ 2 ≤ (y - s) ^ 2 := by nlinarith only [hsx, hxy]
    nlinarith only [hα, this]
  have hg_cont : Continuous g := by fun_prop
  -- Exact Gaussian integral `∫ t, g t = √(2 π / α)`:
  have hint_full : ∫ t : ℝ, g t = Real.sqrt (2 * Real.pi / α) := by
    have h1 : (fun t : ℝ => g t) = fun t : ℝ => Real.exp (-(α / 2) * (t - s) ^ 2) := by
      ext t; dsimp only [g]; congr 1; ring
    rw [h1, MeasureTheory.integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(α / 2) * t ^ 2)) s,
      integral_gaussian (α / 2)]
    congr 1; field_simp [hα.ne']
  -- Compare `∑_{i ∈ Icc i_lo i_hi} g i` with `∫ t in (i_lo : ℝ)..(i_hi : ℝ), g t` by splitting at `m = ⌊s⌋₊`!
  set m := Nat.floor s
  have hm_le : (m : ℝ) ≤ s := Nat.floor_le (by linarith only [hR2, hRs])
  have hs_lt : s < (m : ℝ) + 1 := Nat.lt_floor_add_one s
  have hilo_le_m : i_lo ≤ m := by
    have h1 : s - R ≤ (m : ℝ) := by linarith only [hm_le, hR2, hs_lt]
    have : i_lo ≤ m := Nat.ceil_le.mpr h1
    exact this
  have hm1_le_ihi : m + 1 ≤ i_hi := by
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ s + R := by push_cast; linarith only [hm_le, hR2]
    exact Nat.le_floor h1
  -- On `[i_lo, m]` (`g` increasing):
  -- `∫_{i_lo}^{m} g ≤ ∑_{i ∈ Icc (i_lo+1) m} g i` and `∑_{i ∈ Ico i_lo m} g i ≤ ∫_{i_lo}^{m} g`!
  have hleft : |∑ i ∈ Finset.Icc i_lo m, g (i : ℝ) - ∫ t in (i_lo : ℝ)..(m : ℝ), g t| ≤ 1 := by
    have hsum_int : ∀ a b : ℕ, a ≤ b →
        ∫ t in (a : ℝ)..(b : ℝ), g t = ∑ i ∈ Finset.Ico a b, ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t := by
      intro a b hab
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; simp
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · have hab' : a ≤ b := by omega
          rw [Finset.sum_Ico_succ_top hab', ← ih hab',
            intervalIntegral.integral_add_adjacent_intervals
              (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
    rw [hsum_int i_lo m hilo_le_m]
    have hstep_lo : ∀ i ∈ Finset.Ico i_lo m, g (i : ℝ) ≤ ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t := by
      intro i hi
      have him : i < m := (Finset.mem_Ico.mp hi).2
      have hi1_le : ((i + 1 : ℕ) : ℝ) ≤ s := by
        have : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast him
        linarith only [this, hm_le]
      have hle : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc g (i : ℝ) = ∫ _ in (i : ℝ)..((i + 1 : ℕ) : ℝ), g (i : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        _ ≤ ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t :=
            intervalIntegral.integral_mono_on hle intervalIntegrable_const (hg_cont.intervalIntegrable _ _)
              fun t ht => hg_inc _ _ ht.1 (ht.2.trans hi1_le)
    have hstep_hi : ∀ i ∈ Finset.Ico i_lo m, ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t ≤ g ((i + 1 : ℕ) : ℝ) := by
      intro i hi
      have him : i < m := (Finset.mem_Ico.mp hi).2
      have hi1_le : ((i + 1 : ℕ) : ℝ) ≤ s := by
        have : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast him
        linarith only [this, hm_le]
      have hle : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t
            ≤ ∫ _ in (i : ℝ)..((i + 1 : ℕ) : ℝ), g ((i + 1 : ℕ) : ℝ) :=
              intervalIntegral.integral_mono_on hle (hg_cont.intervalIntegrable _ _) intervalIntegrable_const
                fun t ht => hg_inc _ _ ht.2 hi1_le
        _ = g ((i + 1 : ℕ) : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    have hsum_lo : ∑ i ∈ Finset.Ico i_lo m, g (i : ℝ) ≤ ∑ i ∈ Finset.Ico i_lo m, ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t :=
      Finset.sum_le_sum hstep_lo
    have hsum_hi : ∑ i ∈ Finset.Ico i_lo m, ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t
        ≤ ∑ i ∈ Finset.Ico i_lo m, g ((i + 1 : ℕ) : ℝ) := Finset.sum_le_sum hstep_hi
    have hsplit1 : ∑ i ∈ Finset.Icc i_lo m, g (i : ℝ) = (∑ i ∈ Finset.Ico i_lo m, g (i : ℝ)) + g (m : ℝ) := by
      have : Finset.Icc i_lo m = insert m (Finset.Ico i_lo m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [this, Finset.sum_insert (by simp), add_comm]
    have hsplit2 : ∑ i ∈ Finset.Icc i_lo m, g (i : ℝ) = g (i_lo : ℝ) + ∑ i ∈ Finset.Ico i_lo m, g ((i + 1 : ℕ) : ℝ) := by
      have h1 : Finset.Icc i_lo m = insert i_lo (Finset.Icc (i_lo + 1) m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp)]
      congr 1
      refine (Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_).trans (Finset.sum_congr rfl fun _ _ => rfl)
      · intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_Ico]; omega
      · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_Ico] at hj
        exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro i hi; simp only [Finset.mem_Icc] at hi; congr 1; exact_mod_cast (by omega : i = i - 1 + 1)
    rw [abs_le]
    constructor <;> linarith only [hsum_lo, hsum_hi, hsplit1, hsplit2, hg_pos (i_lo : ℝ), hg_le1 (i_lo : ℝ), hg_pos (m : ℝ), hg_le1 (m : ℝ)]
  -- On `[m + 1, i_hi]` (`g` decreasing):
  have hright : |∑ i ∈ Finset.Icc (m + 1) i_hi, g (i : ℝ) - ∫ t in ((m + 1 : ℕ) : ℝ)..(i_hi : ℝ), g t| ≤ 1 := by
    have hsum_int : ∀ a b : ℕ, a ≤ b →
        ∫ t in (a : ℝ)..(b : ℝ), g t = ∑ i ∈ Finset.Ico a b, ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t := by
      intro a b hab
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; simp
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · have hab' : a ≤ b := by omega
          rw [Finset.sum_Ico_succ_top hab', ← ih hab',
            intervalIntegral.integral_add_adjacent_intervals
              (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
    rw [hsum_int (m + 1) i_hi hm1_le_ihi]
    have hstep_lo : ∀ i ∈ Finset.Ico (m + 1) i_hi, g ((i + 1 : ℕ) : ℝ) ≤ ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t := by
      intro i hi
      have hmi : m + 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hs_le : s ≤ (i : ℝ) := by
        have : ((m + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hmi
        push_cast at this; linarith only [this, hs_lt]
      have hle : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc g ((i + 1 : ℕ) : ℝ) = ∫ _ in (i : ℝ)..((i + 1 : ℕ) : ℝ), g ((i + 1 : ℕ) : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        _ ≤ ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t :=
            intervalIntegral.integral_mono_on hle intervalIntegrable_const (hg_cont.intervalIntegrable _ _)
              fun t ht => hg_dec _ _ (hs_le.trans ht.1) ht.2
    have hstep_hi : ∀ i ∈ Finset.Ico (m + 1) i_hi, ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t ≤ g (i : ℝ) := by
      intro i hi
      have hmi : m + 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hs_le : s ≤ (i : ℝ) := by
        have : ((m + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hmi
        push_cast at this; linarith only [this, hs_lt]
      have hle : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t
            ≤ ∫ _ in (i : ℝ)..((i + 1 : ℕ) : ℝ), g (i : ℝ) :=
              intervalIntegral.integral_mono_on hle (hg_cont.intervalIntegrable _ _) intervalIntegrable_const
                fun t ht => hg_dec _ _ hs_le ht.1
        _ = g (i : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    have hsum_lo : ∑ i ∈ Finset.Ico (m + 1) i_hi, g ((i + 1 : ℕ) : ℝ) ≤ ∑ i ∈ Finset.Ico (m + 1) i_hi, ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t :=
      Finset.sum_le_sum hstep_lo
    have hsum_hi : ∑ i ∈ Finset.Ico (m + 1) i_hi, ∫ t in (i : ℝ)..((i + 1 : ℕ) : ℝ), g t
        ≤ ∑ i ∈ Finset.Ico (m + 1) i_hi, g (i : ℝ) := Finset.sum_le_sum hstep_hi
    have hsplit1 : ∑ i ∈ Finset.Icc (m + 1) i_hi, g (i : ℝ) = (∑ i ∈ Finset.Ico (m + 1) i_hi, g (i : ℝ)) + g (i_hi : ℝ) := by
      have : Finset.Icc (m + 1) i_hi = insert i_hi (Finset.Ico (m + 1) i_hi) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [this, Finset.sum_insert (by simp), add_comm]
    have hsplit2 : ∑ i ∈ Finset.Icc (m + 1) i_hi, g (i : ℝ) = g ((m + 1 : ℕ) : ℝ) + ∑ i ∈ Finset.Ico (m + 1) i_hi, g ((i + 1 : ℕ) : ℝ) := by
      have h1 : Finset.Icc (m + 1) i_hi = insert (m + 1) (Finset.Icc (m + 2) i_hi) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp)]
      congr 1
      refine (Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_).trans (Finset.sum_congr rfl fun _ _ => rfl)
      · intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_Ico]; omega
      · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_Ico] at hj
        exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro i hi; simp only [Finset.mem_Icc] at hi; congr 1; exact_mod_cast (by omega : i = i - 1 + 1)
    rw [abs_le]
    constructor <;> linarith only [hsum_lo, hsum_hi, hsplit1, hsplit2,
      hg_pos ((m + 1 : ℕ) : ℝ), hg_le1 ((m + 1 : ℕ) : ℝ), hg_pos (i_hi : ℝ), hg_le1 (i_hi : ℝ)]
  -- Middle interval `[m, m + 1]` integral is in `[0, 1]`:
  have hmid : 0 ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t ∧ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t ≤ 1 := by
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    constructor
    · exact intervalIntegral.integral_nonneg hle fun t _ => (hg_pos t).le
    · calc ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t
          ≤ ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on hle (hg_cont.intervalIntegrable _ _) intervalIntegrable_const fun t _ => hg_le1 t
        _ = 1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  -- Combine `[i_lo, m]`, `[m, m + 1]`, `[m + 1, i_hi]` to `[i_lo, i_hi]`:
  have hsum_split : ∑ i ∈ Finset.Icc i_lo i_hi, g (i : ℝ)
      = ∑ i ∈ Finset.Icc i_lo m, g (i : ℝ) + ∑ i ∈ Finset.Icc (m + 1) i_hi, g (i : ℝ) := by
    have hunion : Finset.Icc i_lo i_hi = Finset.Icc i_lo m ∪ Finset.Icc (m + 1) i_hi := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc i_lo m) (Finset.Icc (m + 1) i_hi) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
  have hint_split : ∫ t in (i_lo : ℝ)..(i_hi : ℝ), g t
      = (∫ t in (i_lo : ℝ)..(m : ℝ), g t) + (∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t)
        + (∫ t in ((m + 1 : ℕ) : ℝ)..(i_hi : ℝ), g t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
  -- Compare `∫_{i_lo}^{i_hi} g` with `∫_{s - R}^{s + R} g` (differ by at most 2 unit intervals of height ≤ 1, so `≤ 2`!):
  have hilo_ge : s - R ≤ (i_lo : ℝ) := Nat.le_ceil (s - R)
  have hilo_lt : (i_lo : ℝ) < s - R + 1 := Nat.ceil_lt_add_one (by linarith only [hRs])
  have hihi_le : (i_hi : ℝ) ≤ s + R := Nat.floor_le (by linarith only [hR2, hRs])
  have hihi_gt : s + R - 1 < (i_hi : ℝ) := by linarith only [Nat.lt_floor_add_one (s + R)]
  have htrim : 0 ≤ (∫ t in (s - R)..(s + R), g t) - (∫ t in (i_lo : ℝ)..(i_hi : ℝ), g t)
      ∧ (∫ t in (s - R)..(s + R), g t) - (∫ t in (i_lo : ℝ)..(i_hi : ℝ), g t) ≤ 2 := by
    have hsplit : ∫ t in (s - R)..(s + R), g t
        = (∫ t in (s - R)..(i_lo : ℝ), g t) + (∫ t in (i_lo : ℝ)..(i_hi : ℝ), g t)
          + (∫ t in (i_hi : ℝ)..(s + R), g t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
    have h1 : 0 ≤ ∫ t in (s - R)..(i_lo : ℝ), g t ∧ ∫ t in (s - R)..(i_lo : ℝ), g t ≤ 1 := by
      constructor
      · exact intervalIntegral.integral_nonneg hilo_ge fun t _ => (hg_pos t).le
      · calc ∫ t in (s - R)..(i_lo : ℝ), g t
            ≤ ∫ _ in (s - R)..(i_lo : ℝ), (1 : ℝ) :=
              intervalIntegral.integral_mono_on hilo_ge (hg_cont.intervalIntegrable _ _) intervalIntegrable_const fun t _ => hg_le1 t
          _ = (i_lo : ℝ) - (s - R) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
          _ ≤ 1 := by linarith only [hilo_lt]
    have h2 : 0 ≤ ∫ t in (i_hi : ℝ)..(s + R), g t ∧ ∫ t in (i_hi : ℝ)..(s + R), g t ≤ 1 := by
      constructor
      · exact intervalIntegral.integral_nonneg hihi_le fun t _ => (hg_pos t).le
      · calc ∫ t in (i_hi : ℝ)..(s + R), g t
            ≤ ∫ _ in (i_hi : ℝ)..(s + R), (1 : ℝ) :=
              intervalIntegral.integral_mono_on hihi_le (hg_cont.intervalIntegrable _ _) intervalIntegrable_const fun t _ => hg_le1 t
          _ = (s + R) - (i_hi : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
          _ ≤ 1 := by linarith only [hihi_gt]
    constructor <;> linarith only [hsplit, h1.1, h1.2, h2.1, h2.2]
  -- Bound the Gaussian tail `∫ t, g t - ∫ t in (s - R)..(s + R), g t ≤ 4 * exp(-α R^2 / 2) / (α * R)`:
  have htail : 0 ≤ Real.sqrt (2 * Real.pi / α) - ∫ t in (s - R)..(s + R), g t
      ∧ Real.sqrt (2 * Real.pi / α) - ∫ t in (s - R)..(s + R), g t
        ≤ 4 * Real.exp (-α * R ^ 2 / 2) / (α * R) := by
    have hg_int : MeasureTheory.Integrable g := by
      have h1 : g = fun t => Real.exp (-(α / 2) * (t - s) ^ 2) := by ext t; dsimp only [g]; congr 1; ring
      rw [h1]
      exact (integrable_exp_neg_mul_sq (show 0 < α / 2 by positivity)).comp_sub_right s
    have hdiff_eq : (∫ t, g t) - ∫ t in (s - R)..(s + R), g t
        = ∫ t in (Set.Ioc (s - R) (s + R))ᶜ, g t := by
      rw [intervalIntegral.integral_of_le (by linarith only [hR2])]
      have hadd := MeasureTheory.integral_add_compl (s := Set.Ioc (s - R) (s + R)) measurableSet_Ioc hg_int
      exact (eq_sub_of_add_eq' hadd).symm
    rw [← hint_full, hdiff_eq]
    constructor
    · exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc.compl fun t _ => (hg_pos t).le
    · -- Domination on `(Ioc (s - R) (s + R))ᶜ`: for `|t - s| ≥ R`, `g t ≤ exp(α R^2 / 2 - α R |t - s|)`!
      let h_dom : ℝ → ℝ := fun t => Real.exp (α * R ^ 2 / 2 - α * R * |t - s|)
      have hdom_le : ∀ t ∈ (Set.Ioc (s - R) (s + R))ᶜ, g t ≤ h_dom t := by
        intro t ht
        have hge : R ≤ |t - s| := by
          simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_nonpos (by linarith only [h1, hR2])]; linarith only [h1]
          · rw [abs_of_nonneg (by linarith only [h2, hR2])]; linarith only [h2]
        apply Real.exp_le_exp.mpr
        have hsq : R ^ 2 - 2 * R * |t - s| + |t - s| ^ 2 ≥ 0 := by nlinarith only [sq_nonneg (|t - s| - R)]
        rw [sq_abs] at hsq
        nlinarith only [hα, hsq]
      -- Compute `∫ t in Iic (s - R), h_dom t = exp(-α R^2 / 2) / (α R)` and `∫ t in Ioi (s + R), h_dom t = exp(-α R^2 / 2) / (α R)`!
      have haR_pos : 0 < α * R := by positivity
      have hIoi : ∫ t in Set.Ioi (s + R), h_dom t = Real.exp (-α * R ^ 2 / 2) / (α * R) := by
        have hrew : Set.EqOn h_dom (fun t => Real.exp (α * R ^ 2 / 2 + α * R * s) * Real.exp (-(α * R) * t)) (Set.Ioi (s + R)) := by
          intro t ht
          dsimp only [h_dom]
          rw [abs_of_nonneg (by linarith only [Set.mem_Ioi.mp ht, hR2]), ← Real.exp_add]
          congr 1; ring
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hrew,
          MeasureTheory.integral_const_mul,
          integral_exp_mul_Ioi (neg_lt_zero.mpr haR_pos) (s + R)]
        rw [neg_div, div_neg, neg_neg, ← mul_div_assoc, ← Real.exp_add]
        congr 2; ring
      have hIic : ∫ t in Set.Iic (s - R), h_dom t = Real.exp (-α * R ^ 2 / 2) / (α * R) := by
        have hrew : Set.EqOn h_dom (fun t => Real.exp (α * R ^ 2 / 2 - α * R * s) * Real.exp ((α * R) * t)) (Set.Iic (s - R)) := by
          intro t ht
          dsimp only [h_dom]
          rw [abs_of_nonpos (by linarith only [Set.mem_Iic.mp ht, hR2]), ← Real.exp_add]
          congr 1; ring
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic hrew, MeasureTheory.integral_const_mul,
          integral_exp_mul_Iic haR_pos (s - R), ← mul_div_assoc, ← Real.exp_add]
        congr 2; ring
      have hcompl_eq : (Set.Ioc (s - R) (s + R))ᶜ = Set.Iic (s - R) ∪ Set.Ioi (s + R) := by
        ext t; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
        rw [not_and_or, not_lt, not_le]
      have hdisj : Disjoint (Set.Iic (s - R)) (Set.Ioi (s + R)) := by
        rw [Set.disjoint_left]; intro t h1 h2
        linarith only [Set.mem_Iic.mp h1, Set.mem_Ioi.mp h2, hR2]
      have hdom_int_Ioi : MeasureTheory.IntegrableOn h_dom (Set.Ioi (s + R)) := by
        have hrew : Set.EqOn h_dom (fun t => Real.exp (α * R ^ 2 / 2 + α * R * s) * Real.exp (-(α * R) * t)) (Set.Ioi (s + R)) := by
          intro t ht; dsimp only [h_dom]; rw [abs_of_nonneg (by linarith only [Set.mem_Ioi.mp ht, hR2]), ← Real.exp_add]; congr 1; ring
        exact MeasureTheory.IntegrableOn.congr_fun
          (f := fun t => Real.exp (α * R ^ 2 / 2 + α * R * s) * Real.exp (-(α * R) * t))
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr haR_pos) (s + R)).const_mul _) hrew.symm measurableSet_Ioi
      have hdom_int_Iic : MeasureTheory.IntegrableOn h_dom (Set.Iic (s - R)) := by
        have hrew : Set.EqOn h_dom (fun t => Real.exp (α * R ^ 2 / 2 - α * R * s) * Real.exp ((α * R) * t)) (Set.Iic (s - R)) := by
          intro t ht; dsimp only [h_dom]; rw [abs_of_nonpos (by linarith only [Set.mem_Iic.mp ht, hR2]), ← Real.exp_add]; congr 1; ring
        exact MeasureTheory.IntegrableOn.congr_fun
          (f := fun t => Real.exp (α * R ^ 2 / 2 - α * R * s) * Real.exp ((α * R) * t))
          ((integrableOn_exp_mul_Iic haR_pos (s - R)).const_mul _) hrew.symm measurableSet_Iic
      rw [hcompl_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
      have hle1 : ∫ t in Set.Iic (s - R), g t ≤ ∫ t in Set.Iic (s - R), h_dom t :=
        MeasureTheory.setIntegral_mono_on hg_int.integrableOn hdom_int_Iic measurableSet_Iic
          fun t ht => hdom_le t (by rw [hcompl_eq]; exact Or.inl ht)
      have hle2 : ∫ t in Set.Ioi (s + R), g t ≤ ∫ t in Set.Ioi (s + R), h_dom t :=
        MeasureTheory.setIntegral_mono_on hg_int.integrableOn hdom_int_Ioi measurableSet_Ioi
          fun t ht => hdom_le t (by rw [hcompl_eq]; exact Or.inr ht)
      have hnn : 0 ≤ Real.exp (-α * R ^ 2 / 2) / (α * R) := by positivity
      have h4 : 4 * Real.exp (-α * R ^ 2 / 2) / (α * R)
          = 4 * (Real.exp (-α * R ^ 2 / 2) / (α * R)) := mul_div_assoc _ _ _
      rw [h4]
      linarith only [hle1, hle2, hIic, hIoi, hnn]
  -- Combine `hleft`, `hright`, `hmid`, `htrim`, `htail`!
  rw [abs_le]
  constructor
  · linarith only [hsum_split, hint_split, (abs_le.mp hleft).1, (abs_le.mp hright).1, hmid.2, htrim.2, htail.2]
  · linarith only [hsum_split, hint_split, (abs_le.mp hleft).2, (abs_le.mp hright).2, hmid.1, htrim.1, htail.1,
      show 0 ≤ 4 * Real.exp (-α * R ^ 2 / 2) / (α * R) by positivity]

/-- Elementary geometric-sum upper bound `∑_{j ∈ range N} r^j ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
lemma sum_range_pow_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  have h1mr : 0 < 1 - r := by linarith only [hr1]
  have hmul : (∑ j ∈ Finset.range N, r ^ j) * (1 - r) = 1 - r ^ N := by
    rw [← neg_sub r 1, mul_neg, geom_sum_mul]; ring
  rw [le_div_iff₀ h1mr, hmul]
  linarith only [pow_nonneg hr0 N]

/-- Elementary exponential decay `exp(-x) ≤ 24 / x^4` for `x > 0`. -/
lemma exp_neg_le_div_pow4 {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 24 / x ^ 4 := by
  have h := Real.sum_le_exp_of_nonneg hx.le 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hx4 : x ^ 4 / 24 ≤ Real.exp x := by
    have hnn1 : 0 ≤ x := hx.le
    have hnn2 : 0 ≤ x ^ 2 / 2 := by positivity
    have hnn3 : 0 ≤ x ^ 3 / 6 := by positivity
    linarith only [h, hnn1, hnn2, hnn3]
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hx 4), inv_mul_le_iff₀ (Real.exp_pos x)]
  linarith only [hx4]

/-- Elementary log-1-plus cubic error: for `|u| ≤ 1 / 2`,
`|log(1 + u) - (u - u^2 / 2)| ≤ |u|^3`. -/
lemma abs_log_one_add_sub_quad_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ |u| ^ 3 := by
  have h1u_lo : 1 / 2 ≤ 1 + u := by linarith only [(abs_le.mp hu).1]
  have h1u_pos : 0 < 1 + u := by linarith only [h1u_lo]
  -- Derivative of `f(x) = log(1 + x) - (x - x^2 / 2)` is `1/(1 + x) - (1 - x) = x^2 / (1 + x)`!
  -- Wait: on `[-1/2, 1/2]`, `0 ≤ x^2 / (1 + x) ≤ 2 x^2`, so `|f(u) - f(0)| = |∫_0^u x^2/(1+x) dx| ≤ (2/3) |u|^3 ≤ |u|^3`!
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2)
  have hf_deriv : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt f (x ^ 2 / (1 + x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith only [hx.1]
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      simpa using h1.log h1x.ne'
    have hpoly : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - x) x := by
      have h := (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)
      convert h using 1
      norm_num
    convert hlog.sub hpoly using 1
    field_simp [h1x.ne']; ring
  rcases le_total 0 u with hu0 | hu0
  · -- `0 ≤ u ≤ 1/2`: `f'(x) ∈ [0, 2 x^2]`, so `0 ≤ f(u) ≤ (2/3) u^3 ≤ u^3`!
    have hhi : f u ≤ u ^ 3 := by
      let g : ℝ → ℝ := fun x => x ^ 3 - f x
      have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          (ContinuousOn.sub (by fun_prop) (ContinuousOn.sub
            (ContinuousOn.log (by fun_prop) fun x hx => ne_of_gt (by linarith only [hx.1])) (by fun_prop)))
          (fun x hx => ((hasDerivAt_pow 3 x).sub (hf_deriv x ⟨by linarith only [(interior_subset hx).1], (interior_subset hx).2⟩)).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hx' := interior_subset hx
        have hd : HasDerivAt g (3 * x ^ 2 - x ^ 2 / (1 + x)) x := by
          have h := (hasDerivAt_pow 3 x).sub (hf_deriv x ⟨by linarith only [hx'.1], hx'.2⟩)
          convert h using 1
        rw [hd.deriv]
        have h1x : (1 : ℝ) ≤ 1 + x := by linarith only [hx'.1]
        have hdiv : x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (sq_nonneg x) h1x
        nlinarith only [hdiv, sq_nonneg x]
      have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, (abs_le.mp hu).2⟩ hu0
      dsimp only [g, f] at h0 ⊢; norm_num at h0; linarith only [h0]
    have hlo : 0 ≤ f u := by
      have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          (ContinuousOn.sub (ContinuousOn.log (by fun_prop) fun x hx => ne_of_gt (by linarith only [hx.1])) (by fun_prop))
          (fun x hx => (hf_deriv x ⟨by linarith only [(interior_subset hx).1], (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hx' := interior_subset hx
        rw [(hf_deriv x ⟨by linarith only [hx'.1], hx'.2⟩).deriv]
        exact div_nonneg (sq_nonneg x) (by linarith only [hx'.1])
      have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, (abs_le.mp hu).2⟩ hu0
      dsimp only [f] at h0 ⊢; norm_num at h0; linarith only [h0]
    rw [abs_of_nonneg hlo, abs_of_nonneg hu0]; exact hhi
  · -- `-1/2 ≤ u ≤ 0`: `f'(x) ∈ [0, 2 x^2]`, so `u^3 ≤ f(u) ≤ 0`!
    have hhi : f u ≤ 0 := by
      have hmono : MonotoneOn f (Set.Icc (-(1 / 2 : ℝ)) 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (-(1 / 2)) 0)
          (ContinuousOn.sub (ContinuousOn.log (by fun_prop) fun x hx => ne_of_gt (by linarith only [hx.1])) (by fun_prop))
          (fun x hx => (hf_deriv x ⟨(interior_subset hx).1, by linarith only [(interior_subset hx).2]⟩).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hx' := interior_subset hx
        rw [(hf_deriv x ⟨hx'.1, by linarith only [hx'.2]⟩).deriv]
        exact div_nonneg (sq_nonneg x) (by linarith only [hx'.1])
      have h0 := hmono ⟨(abs_le.mp hu).1, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
      dsimp only [f] at h0 ⊢; norm_num at h0; linarith only [h0]
    have hlo : u ^ 3 ≤ f u := by
      let g : ℝ → ℝ := fun x => x ^ 3 - f x
      have hmono : MonotoneOn g (Set.Icc (-(1 / 2 : ℝ)) 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (-(1 / 2)) 0)
          (ContinuousOn.sub (by fun_prop) (ContinuousOn.sub
            (ContinuousOn.log (by fun_prop) fun x hx => ne_of_gt (by linarith only [hx.1])) (by fun_prop)))
          (fun x hx => ((hasDerivAt_pow 3 x).sub (hf_deriv x ⟨(interior_subset hx).1, by linarith only [(interior_subset hx).2]⟩)).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hx' := interior_subset hx
        have hd : HasDerivAt g (3 * x ^ 2 - x ^ 2 / (1 + x)) x := by
          have h := (hasDerivAt_pow 3 x).sub (hf_deriv x ⟨hx'.1, by linarith only [hx'.2]⟩)
          convert h using 1
        rw [hd.deriv]
        have h1x : 1 / 2 ≤ 1 + x := by linarith only [hx'.1]
        have hdiv : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
          rw [div_le_iff₀ (by linarith only [h1x])]; nlinarith only [h1x, sq_nonneg x]
        nlinarith only [hdiv, sq_nonneg x]
      have h0 := hmono ⟨(abs_le.mp hu).1, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
      dsimp only [g, f] at h0 ⊢; norm_num at h0; linarith only [h0]
    rw [abs_of_nonpos hhi, abs_of_nonpos hu0]
    have hrew : (-u) ^ 3 = -(u ^ 3) := by ring
    linarith only [hlo, hrew]

private lemma log_factorial_ge_stirling_ins {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) * Real.log (i : ℝ) - (i : ℝ) + Real.log (2 * Real.pi * (i : ℝ)) / 2 ≤ Real.log (i.factorial : ℝ) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hst : Real.sqrt (2 * Real.pi * (i : ℝ)) * ((i : ℝ) / Real.exp 1) ^ i ≤ (i.factorial : ℝ) :=
    Stirling.le_factorial_stirling i
  have hlog := Real.log_le_log (by positivity) hst
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_pow, Real.log_div hi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  linarith only [hlog]

set_option maxHeartbeats 1200000 in
/-- **Sharp Saddle Equations for `log ν` and `log Z` (Telescoping + Gaussian Integral Comparison):**
For `A₀ ≥ 1`, `0 < q ≤ 1 / 10^8` (`H = 1 / q`), `200 * H ≤ s`, `H^{3/2} ≤ s`,
`s + H ≤ A₀`, and `A₀ ≤ s + 3 * H`:
1. `|finVariance A₀ (tiltedPMF A₀ ν q) - H| ≤ 10^10 * (H / √H + H^2 / s)`,
2. `|Real.log ν - (Real.log s + q * s - q / 2)| ≤ 10^10 * (q / √H + q * H / s)`,
3. `|Real.log (tiltedZ A₀ ν q) - (s * Real.log ν - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2) - q * s * (s - 1) / 2 + Real.log (2 * Real.pi * H) / 2)| ≤ 10^10 * (1 / √H + H / s)`. -/
theorem tiltedSaddle_logNu_and_Z_asymp {A₀ : ℕ} {q s : ℝ}
    (hA : 1 ≤ A₀) (hq0 : 0 < q) (hq1 : q ≤ 1 / (10 : ℝ) ^ 14)
    (hs_lo : 200 * (1 / q) ≤ s) (hH32 : (1 / q) ^ (3 / 2 : ℝ) ≤ s)
    (hA_lo : s + 1 / q ≤ (A₀ : ℝ)) (hA_hi : (A₀ : ℝ) ≤ s + 3 * (1 / q)) :
    let H := 1 / q
    let ν := v3SaddleNu A₀ q s
    let logWs := s * Real.log ν - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2)
        - q * s * (s - 1) / 2
    (|finVariance A₀ (tiltedPMF A₀ ν q) - H| ≤ (10 : ℝ) ^ 10 * (H / Real.sqrt H + H ^ 2 / s)) ∧
    (|Real.log ν - (Real.log s + q * s - q / 2)| ≤ (10 : ℝ) ^ 10 * (q / Real.sqrt H + q * H / s)) ∧
    (|Real.log (tiltedZ A₀ ν q) - (logWs + Real.log (2 * Real.pi * H) / 2)|
      ≤ (10 : ℝ) ^ 10 * (1 / Real.sqrt H + H / s)) := by
  intro H ν logWs
  classical
  have hH_pos : 0 < H := by dsimp only [H]; positivity
  have hH_ge14 : (10 : ℝ) ^ 14 ≤ H := by dsimp only [H]; rw [le_div_iff₀ hq0]; nlinarith only [hq1, hq0]
  have hH_ge8 : (10 : ℝ) ^ 8 ≤ H := by linarith only [hH_ge14]
  have hq_eq : q = 1 / H := by dsimp only [H]; rw [one_div_one_div]
  have hq_le10000 : q ≤ 1 / 10000 := by linarith only [hq1]
  have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  have hsqH_ge4 : (10 : ℝ) ^ 4 ≤ Real.sqrt H := by
    rw [Real.le_sqrt (by norm_num) hH_pos.le]; linarith only [hH_ge8]
  have hσ₀_val : 1 / Real.sqrt q = Real.sqrt H := by
    rw [hq_eq, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div]
  have hσ₀_sq : (1 / Real.sqrt q) ^ 2 = H := by rw [hσ₀_val, Real.sq_sqrt hH_pos.le]
  have hs_pos : 0 < s := by linarith only [hs_lo, hH_pos]
  have hs_lt_A : s < (A₀ : ℝ) := by linarith only [hA_lo, hH_pos]
  have hν_spec := v3SaddleNu_spec hA q hs_pos hs_lt_A
  have hν_pos : 0 < ν := hν_spec.1
  have hmean_eq : finMean A₀ (tiltedPMF A₀ ν q) = s := hν_spec.2
  set w := tiltedPMF A₀ ν q
  have hw_nn : ∀ i, 0 ≤ w i := fun i => tiltedPMF_nonneg A₀ hν_pos q i
  have hw_sum : ∑ i ∈ Finset.range (A₀ + 1), w i = 1 := tiltedPMF_sum_eq_one A₀ hν_pos q
  have hs_lo_in : 200 * (1 / Real.sqrt q) ^ 2 ≤ s := by rw [hσ₀_sq]; exact hs_lo
  have hs_hi_in : s + 400 * (1 / Real.sqrt q) ≤ (A₀ : ℝ) := by
    rw [hσ₀_val]
    have : 400 * Real.sqrt H ≤ H := by nlinarith only [hsqH_ge4, Real.sq_sqrt hH_pos.le]
    linarith only [hA_lo, this]
  rcases exists_tiltedMode_in_interior hν_pos hq0 hq_le10000
      (hmean_eq.symm ▸ hs_lo_in) (hmean_eq.symm ▸ hs_hi_in) with
    ⟨a₀, ha₀_le, hinc, hdec, ha₀_lo, ha₀_hi⟩
  have hmoms := tiltedPMF_moments_and_peak hν_pos hq0 hq_le10000 ha₀_le hinc hdec ha₀_lo ha₀_hi
  rw [hσ₀_val] at hmoms
  set V := finVariance A₀ w
  set M3 := finThirdMoment A₀ w
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hw_nn i)
  have hV_le : V ≤ 960 * H := by
    have h := hmoms.2.2.2.2.2.1
    rw [Real.sq_sqrt hH_pos.le] at h; exact h
  have hM3_le : M3 ≤ 2 * (10 : ℝ) ^ 8 * (Real.sqrt H) ^ 3 := hmoms.2.2.2.2.2.2
  have ha₀_gap : |s - (a₀ : ℝ)| ≤ 240 * Real.sqrt H := by
    have h := hmoms.2.2.2.2.1
    rwa [hmean_eq] at h
  have hwa₀_le : w a₀ ≤ 6 / Real.sqrt H := hmoms.2.2.2.1
  have hwa₀_ge : 1 / (12 * Real.sqrt H) ≤ w a₀ := hmoms.2.2.1
  -- Exact boundary decays at `A₀` and on the lower tail `j < s - H`:
  have hA₀_sub_a₀ : H / 2 ≤ (A₀ : ℝ) - (a₀ : ℝ) := by
    have h1 : 240 * Real.sqrt H ≤ H / 2 := by nlinarith only [hsqH_ge4, Real.sq_sqrt hH_pos.le]
    linarith only [hA_lo, (abs_le.mp ha₀_gap).1, h1]
  have hA₀_ge_a₀ : a₀ ≤ A₀ := ha₀_le
  have hwA₀_le : w A₀ ≤ 6 / H ^ 2 := by
    have hstep := tiltedWeight_add_le hν_pos hq0.le a₀ (by
      have h1 := hdec a₀ le_rfl (by
        have : (a₀ : ℝ) < (A₀ : ℝ) := by linarith only [hA₀_sub_a₀, hH_pos]
        exact_mod_cast this)
      exact h1) (A₀ - a₀)
    rw [Nat.add_sub_cancel' hA₀_ge_a₀] at hstep
    have hd_ge : H / 2 ≤ ((A₀ - a₀ : ℕ) : ℝ) := by rw [Nat.cast_sub hA₀_ge_a₀]; exact hA₀_sub_a₀
    have hZ_pos : 0 < tiltedZ A₀ ν q := tiltedZ_pos A₀ hν_pos q
    have hw_div : w A₀ ≤ w a₀ * Real.exp (-q * ((A₀ - a₀ : ℕ) : ℝ) * (((A₀ - a₀ : ℕ) : ℝ) - 1) / 2) := by
      dsimp only [w, tiltedPMF]
      simp only [le_rfl, ha₀_le, ↓reduceIte]
      have hstep' : tiltedWeight ν q A₀ ≤ tiltedWeight ν q a₀ * Real.exp (-q * ((A₀ - a₀ : ℕ) : ℝ) * (((A₀ - a₀ : ℕ) : ℝ) - 1) / 2) := by
        simpa [show -q / 2 * ((A₀ - a₀ : ℕ) : ℝ) * (((A₀ - a₀ : ℕ) : ℝ) - 1) = -q * ((A₀ - a₀ : ℕ) : ℝ) * (((A₀ - a₀ : ℕ) : ℝ) - 1) / 2 by ring] using hstep
      calc tiltedWeight ν q A₀ / tiltedZ A₀ ν q
          ≤ (tiltedWeight ν q a₀ * Real.exp (-q * ((A₀ - a₀ : ℕ) : ℝ) * (((A₀ - a₀ : ℕ) : ℝ) - 1) / 2)) / tiltedZ A₀ ν q :=
            div_le_div_of_nonneg_right hstep' hZ_pos.le
        _ = tiltedWeight ν q a₀ / tiltedZ A₀ ν q * Real.exp (-q * ((A₀ - a₀ : ℕ) : ℝ) * (((A₀ - a₀ : ℕ) : ℝ) - 1) / 2) := by ring
    have hexp_le : Real.exp (-q * ((A₀ - a₀ : ℕ) : ℝ) * (((A₀ - a₀ : ℕ) : ℝ) - 1) / 2) ≤ 1 / H ^ 2 := by
      have harg : H / 16 ≤ q * ((A₀ - a₀ : ℕ) : ℝ) * (((A₀ - a₀ : ℕ) : ℝ) - 1) / 2 := by
        have hqd : 1 / 2 ≤ q * ((A₀ - a₀ : ℕ) : ℝ) := by rw [hq_eq]; field_simp [hH_pos.ne']; linarith only [hd_ge]
        have hd1 : H / 4 ≤ ((A₀ - a₀ : ℕ) : ℝ) - 1 := by linarith only [hd_ge, hH_ge8]
        nlinarith only [hqd, hd1, hH_pos]
      calc Real.exp (-q * ((A₀ - a₀ : ℕ) : ℝ) * (((A₀ - a₀ : ℕ) : ℝ) - 1) / 2)
          ≤ Real.exp (-(H / 16)) := Real.exp_le_exp.mpr (by linarith only [harg])
        _ ≤ 24 / (H / 16) ^ 4 := exp_neg_le_div_pow4 (by positivity)
        _ ≤ 1 / H ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hpow : (H / 16) ^ 4 = H ^ 4 / 65536 := by ring
            have hH2 : (10 : ℝ) ^ 16 ≤ H ^ 2 := by nlinarith only [hH_ge8]
            rw [hpow]; nlinarith only [hH2, pow_pos hH_pos 2]
    calc w A₀ ≤ w a₀ * (1 / H ^ 2) := hw_div.trans (mul_le_mul_of_nonneg_left hexp_le (hw_nn a₀))
      _ ≤ (6 / Real.sqrt H) * (1 / H ^ 2) := mul_le_mul_of_nonneg_right hwa₀_le (by positivity)
      _ ≤ 6 / H ^ 2 := by
          have : 6 / Real.sqrt H ≤ 6 := div_le_self (by norm_num) (by linarith only [hsqH_ge4])
          nlinarith only [this, show 0 ≤ 1 / H ^ 2 by positivity, show 6 * (1 / H ^ 2) = 6 / H ^ 2 by ring]
  -- Lower tail helper: for `j < s - H`, `exp(-q * (j - s)) * w j` and `(s - j) * exp(-q * (j - s)) * w j` decay as `exp(-d / 16)`!
  have hlow_tail :
      (∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
          Real.exp (-q * ((j : ℝ) - s)) * w j ≤ 1 / H ^ 2) ∧
      (∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
          |(j : ℝ) - s + 1| * Real.exp (-q * ((j : ℝ) - s)) * w j ≤ 1 / H) := by
    have hmode_left : tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀ := by
      have ha₀_pos : 1 ≤ a₀ := by
        have : (1 : ℝ) ≤ (a₀ : ℝ) := by rw [hσ₀_sq] at ha₀_lo; linarith only [ha₀_lo, hH_ge8]
        exact_mod_cast this
      have h := hinc (a₀ - 1) (by omega); rwa [Nat.sub_add_cancel ha₀_pos] at h
    have hpt : ∀ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
        j ≤ a₀ ∧ H / 2 ≤ ((a₀ - j : ℕ) : ℝ)
        ∧ Real.exp (-q * ((j : ℝ) - s)) * w j
            ≤ 6 * Real.exp 1 * Real.exp (-((a₀ - j : ℕ) : ℝ) / 8)
        ∧ |(j : ℝ) - s + 1| * Real.exp (-q * ((j : ℝ) - s)) * w j
            ≤ 200 * Real.exp 1 * Real.exp (-((a₀ - j : ℕ) : ℝ) / 16) := by
      intro j hj
      have hj_lt : (j : ℝ) < s - H := (Finset.mem_filter.mp hj).2
      have h1 : 240 * Real.sqrt H ≤ H / 2 := by nlinarith only [hsqH_ge4, Real.sq_sqrt hH_pos.le]
      have hja₀_R : (j : ℝ) + H / 2 ≤ (a₀ : ℝ) := by linarith only [hj_lt, (abs_le.mp ha₀_gap).2, h1]
      have hja₀ : j ≤ a₀ := by exact_mod_cast (show (j : ℝ) ≤ (a₀ : ℝ) by linarith only [hja₀_R, hH_pos])
      set d := a₀ - j
      have hd_ge : H / 2 ≤ (d : ℝ) := by dsimp only [d]; rw [Nat.cast_sub hja₀]; linarith only [hja₀_R]
      have hsub := tiltedWeight_sub_le hν_pos hq0.le a₀ (fun _ => hmode_left) d (Nat.sub_le a₀ j)
      have hZ_pos : 0 < tiltedZ A₀ ν q := tiltedZ_pos A₀ hν_pos q
      have hwj_le : w j ≤ w a₀ * Real.exp (-q * (d : ℝ) * ((d : ℝ) - 1) / 2) := by
        dsimp only [w, tiltedPMF]
        have hjA : j ≤ A₀ := hja₀.trans ha₀_le
        simp only [hjA, ha₀_le, ↓reduceIte]
        have hsub' : tiltedWeight ν q j ≤ tiltedWeight ν q a₀ * Real.exp (-q * (d : ℝ) * ((d : ℝ) - 1) / 2) := by
          simpa [d, Nat.sub_sub_self hja₀, show -q / 2 * ((a₀ - j : ℕ) : ℝ) * (((a₀ - j : ℕ) : ℝ) - 1) = -q * ((a₀ - j : ℕ) : ℝ) * (((a₀ - j : ℕ) : ℝ) - 1) / 2 by ring] using hsub
        calc tiltedWeight ν q j / tiltedZ A₀ ν q
            ≤ (tiltedWeight ν q a₀ * Real.exp (-q * (d : ℝ) * ((d : ℝ) - 1) / 2)) / tiltedZ A₀ ν q :=
              div_le_div_of_nonneg_right hsub' hZ_pos.le
          _ = tiltedWeight ν q a₀ / tiltedZ A₀ ν q * Real.exp (-q * (d : ℝ) * ((d : ℝ) - 1) / 2) := by ring
      have hexp_comb : Real.exp (-q * ((j : ℝ) - s)) * Real.exp (-q * (d : ℝ) * ((d : ℝ) - 1) / 2)
          ≤ Real.exp 1 * Real.exp (-(d : ℝ) / 8) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsj : s - (j : ℝ) = (s - (a₀ : ℝ)) + (d : ℝ) := by
          dsimp only [d]; rw [Nat.cast_sub hja₀]; ring
        have hqsa : q * (s - (a₀ : ℝ)) ≤ 1 := by
          have hsa : s - (a₀ : ℝ) ≤ 240 * Real.sqrt H := (abs_le.mp ha₀_gap).2
          have hqsa1 : q * (s - (a₀ : ℝ)) ≤ q * H := mul_le_mul_of_nonneg_left (by linarith only [hsa, h1, hH_pos]) hq0.le
          have hqH : q * H = 1 := by rw [hq_eq, one_div_mul_cancel hH_pos.ne']
          linarith only [hqsa1, hqH]
        have hqd : 1 / 2 ≤ q * (d : ℝ) := by rw [hq_eq]; field_simp [hH_pos.ne']; linarith only [hd_ge]
        have hd_ge8 : (10 : ℝ) ^ 7 ≤ (d : ℝ) := by linarith only [hd_ge, hH_ge8]
        have hq_quad : (d : ℝ) / 8 + (3 / 2 : ℝ) * (q * (d : ℝ)) ≤ q * (d : ℝ) * (d : ℝ) / 2 := by
          have hqdd : q * (d : ℝ) * (d : ℝ) / 2 = (q * (d : ℝ)) * ((d : ℝ) / 2) := by ring
          nlinarith only [hqd, hd_ge8, hqdd]
        have hrew : -q * ((j : ℝ) - s) = q * (s - (a₀ : ℝ)) + q * (d : ℝ) := by
          have h0 : -q * ((j : ℝ) - s) = q * (s - (j : ℝ)) := by ring
          rw [h0, hsj]; ring
        have hrew2 : -q * (d : ℝ) * ((d : ℝ) - 1) / 2 = -(q * (d : ℝ) * (d : ℝ) / 2) + (1 / 2) * (q * (d : ℝ)) := by ring
        linarith only [hrew, hrew2, hqsa, hq_quad]
      have hwa₀_le6 : w a₀ ≤ 6 := (hwa₀_le.trans (div_le_self (by norm_num) (by linarith only [hsqH_ge4])))
      have hb1 : Real.exp (-q * ((j : ℝ) - s)) * w j ≤ 6 * Real.exp 1 * Real.exp (-(d : ℝ) / 8) := by
        calc Real.exp (-q * ((j : ℝ) - s)) * w j
            ≤ Real.exp (-q * ((j : ℝ) - s)) * (w a₀ * Real.exp (-q * (d : ℝ) * ((d : ℝ) - 1) / 2)) :=
              mul_le_mul_of_nonneg_left hwj_le (Real.exp_pos _).le
          _ = w a₀ * (Real.exp (-q * ((j : ℝ) - s)) * Real.exp (-q * (d : ℝ) * ((d : ℝ) - 1) / 2)) := by ring
          _ ≤ 6 * (Real.exp 1 * Real.exp (-(d : ℝ) / 8)) :=
              mul_le_mul hwa₀_le6 hexp_comb (by positivity) (by norm_num)
          _ = 6 * Real.exp 1 * Real.exp (-(d : ℝ) / 8) := by ring
      have hb2 : |(j : ℝ) - s + 1| * Real.exp (-q * ((j : ℝ) - s)) * w j
          ≤ 200 * Real.exp 1 * Real.exp (-(d : ℝ) / 16) := by
        have habs_le : |(j : ℝ) - s + 1| ≤ 2 * (d : ℝ) := by
          have hsj : s - (j : ℝ) = (s - (a₀ : ℝ)) + (d : ℝ) := by dsimp only [d]; rw [Nat.cast_sub hja₀]; ring
          rw [abs_le]
          constructor <;> linarith only [hsj, (abs_le.mp ha₀_gap).1, (abs_le.mp ha₀_gap).2, h1, hd_ge, hH_ge8]
        have hd_exp : (d : ℝ) * Real.exp (-(d : ℝ) / 16) ≤ 16 := by
          have h := Real.add_one_le_exp ((d : ℝ) / 16)
          rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          linarith only [h]
        have he_split : Real.exp (-(d : ℝ) / 8) = Real.exp (-(d : ℝ) / 16) * Real.exp (-(d : ℝ) / 16) := by
          rw [← Real.exp_add]; congr 1; ring
        calc |(j : ℝ) - s + 1| * Real.exp (-q * ((j : ℝ) - s)) * w j
            = |(j : ℝ) - s + 1| * (Real.exp (-q * ((j : ℝ) - s)) * w j) := by ring
          _ ≤ (2 * (d : ℝ)) * (6 * Real.exp 1 * Real.exp (-(d : ℝ) / 8)) :=
              mul_le_mul habs_le hb1 (mul_nonneg (Real.exp_pos _).le (hw_nn j)) (by positivity)
          _ = 12 * Real.exp 1 * ((d : ℝ) * Real.exp (-(d : ℝ) / 16)) * Real.exp (-(d : ℝ) / 16) := by
              rw [he_split]; ring
          _ ≤ 12 * Real.exp 1 * 16 * Real.exp (-(d : ℝ) / 16) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_exp (by positivity)) (Real.exp_pos _).le
          _ ≤ 200 * Real.exp 1 * Real.exp (-(d : ℝ) / 16) := by
              nlinarith only [Real.exp_pos (1 : ℝ), Real.exp_pos (-(d : ℝ) / 16)]
      exact ⟨hja₀, hd_ge, hb1, hb2⟩
    -- Sum via `d = a₀ - j` and geometric series `∑_{k} exp(-k / 16) ≤ 1 / (1 - exp(-1/16)) ≤ 20`!
    set d₀ := Nat.floor (H / 2)
    have hd₀_ge : H / 4 ≤ (d₀ : ℝ) := by
      have : H / 2 - 1 < (d₀ : ℝ) := by linarith only [Nat.lt_floor_add_one (H / 2)]
      linarith only [this, hH_ge8]
    have hgeom : ∀ c : ℝ, (1 / 16 : ℝ) ≤ c → c ≤ 1 →
        ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
            Real.exp (-c * ((a₀ - j : ℕ) : ℝ))
          ≤ 32 * Real.exp (-c * (d₀ : ℝ)) := by
      intro c hc_lo hc_hi
      have hinj : Set.InjOn (fun j => a₀ - j - d₀)
          ↑((Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H)) := by
        intro j₁ h₁ j₂ h₂ heq
        have hp1 := hpt j₁ (Finset.mem_coe.mp h₁)
        have hp2 := hpt j₂ (Finset.mem_coe.mp h₂)
        have hd1 : d₀ ≤ a₀ - j₁ := Nat.floor_le_of_le hp1.2.1
        have hd2 : d₀ ≤ a₀ - j₂ := Nat.floor_le_of_le hp2.2.1
        dsimp only at heq; omega
      have hterm_eq : ∀ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
          Real.exp (-c * ((a₀ - j : ℕ) : ℝ))
            = Real.exp (-c * (d₀ : ℝ)) * (Real.exp (-c)) ^ (a₀ - j - d₀) := by
        intro j hj
        have hp := hpt j hj
        have hd : d₀ ≤ a₀ - j := Nat.floor_le_of_le hp.2.1
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        have hcast : ((a₀ - j : ℕ) : ℝ) = (d₀ : ℝ) + ((a₀ - j - d₀ : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_sub_of_le hd).symm
        rw [hcast]; ring
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
      have hsub : ((Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H)).image (fun j => a₀ - j - d₀)
          ⊆ Finset.range (a₀ + 1) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        rw [Finset.mem_range]; omega
      have hsum_im : ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H), (Real.exp (-c)) ^ (a₀ - j - d₀)
          ≤ ∑ k ∈ Finset.range (a₀ + 1), (Real.exp (-c)) ^ k := by
        rw [← Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (Real.exp_pos _).le _
      have hr_lt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hc_lo])
      have h1mr_ge : 1 / 32 ≤ 1 - Real.exp (-c) := by
        have h1 : Real.exp (-c) ≤ Real.exp (-(1 / 16 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hc_lo])
        have h2 : Real.exp (-(1 / 16 : ℝ)) ≤ 31 / 32 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          have := Real.add_one_le_exp (1 / 16 : ℝ)
          linarith only [this]
        linarith only [h1, h2]
      have hinv : 1 / (1 - Real.exp (-c)) ≤ 32 := by
        rw [div_le_iff₀ (by linarith only [hr_lt1])]; linarith only [h1mr_ge]
      have hbd := (hsum_im.trans (sum_range_pow_le_inv_one_sub (Real.exp_pos _).le hr_lt1 (a₀ + 1))).trans hinv
      calc Real.exp (-c * (d₀ : ℝ)) * ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
              (Real.exp (-c)) ^ (a₀ - j - d₀)
          ≤ Real.exp (-c * (d₀ : ℝ)) * 32 := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
        _ = 32 * Real.exp (-c * (d₀ : ℝ)) := by ring
    constructor
    · calc ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H), Real.exp (-q * ((j : ℝ) - s)) * w j
          ≤ ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
              6 * Real.exp 1 * Real.exp (-(1 / 8 : ℝ) * ((a₀ - j : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have h := (hpt j hj).2.2.1
            simpa [show -((a₀ - j : ℕ) : ℝ) / 8 = -(1 / 8 : ℝ) * ((a₀ - j : ℕ) : ℝ) by ring] using h
        _ = 6 * Real.exp 1 * ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
              Real.exp (-(1 / 8 : ℝ) * ((a₀ - j : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ 6 * Real.exp 1 * (32 * Real.exp (-(1 / 8 : ℝ) * (d₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left (hgeom (1 / 8) (by norm_num) (by norm_num)) (by positivity)
        _ ≤ 6 * 3 * (32 * (24 / (H / 32) ^ 4)) := by
            have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
            have harg : H / 32 ≤ (1 / 8 : ℝ) * (d₀ : ℝ) := by linarith only [hd₀_ge]
            have hexp : Real.exp (-(1 / 8 : ℝ) * (d₀ : ℝ)) ≤ 24 / (H / 32) ^ 4 :=
              (Real.exp_le_exp.mpr (by linarith only [harg])).trans (exp_neg_le_div_pow4 (by positivity))
            have hnn1 : 0 ≤ 32 * Real.exp (-(1 / 8 : ℝ) * (d₀ : ℝ)) := by positivity
            have hstep1 : 6 * Real.exp 1 * (32 * Real.exp (-(1 / 8 : ℝ) * (d₀ : ℝ)))
                ≤ 6 * 3 * (32 * Real.exp (-(1 / 8 : ℝ) * (d₀ : ℝ))) := by nlinarith only [he3, hnn1]
            have hstep2 : 6 * 3 * (32 * Real.exp (-(1 / 8 : ℝ) * (d₀ : ℝ)))
                ≤ 6 * 3 * (32 * (24 / (H / 32) ^ 4)) := by nlinarith only [hexp]
            linarith only [hstep1, hstep2]
        _ ≤ 1 / H ^ 2 := by
            have hrew : 6 * 3 * (32 * (24 / (H / 32) ^ 4)) = 14495514624 / H ^ 4 := by ring
            rw [hrew, div_le_div_iff₀ (pow_pos hH_pos 4) (pow_pos hH_pos 2)]
            have hH2 : (10 : ℝ) ^ 16 ≤ H ^ 2 := by nlinarith only [hH_ge8]
            nlinarith only [hH2, pow_pos hH_pos 2]
    · calc ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
              |(j : ℝ) - s + 1| * Real.exp (-q * ((j : ℝ) - s)) * w j
          ≤ ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
              200 * Real.exp 1 * Real.exp (-(1 / 16 : ℝ) * ((a₀ - j : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have h := (hpt j hj).2.2.2
            simpa [show -((a₀ - j : ℕ) : ℝ) / 16 = -(1 / 16 : ℝ) * ((a₀ - j : ℕ) : ℝ) by ring] using h
        _ = 200 * Real.exp 1 * ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
              Real.exp (-(1 / 16 : ℝ) * ((a₀ - j : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ 200 * Real.exp 1 * (32 * Real.exp (-(1 / 16 : ℝ) * (d₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left (hgeom (1 / 16) (by norm_num) (by norm_num)) (by positivity)
        _ ≤ 200 * 3 * (32 * (24 / (H / 64) ^ 4)) := by
            have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
            have harg : H / 64 ≤ (1 / 16 : ℝ) * (d₀ : ℝ) := by linarith only [hd₀_ge]
            have hexp : Real.exp (-(1 / 16 : ℝ) * (d₀ : ℝ)) ≤ 24 / (H / 64) ^ 4 :=
              (Real.exp_le_exp.mpr (by linarith only [harg])).trans (exp_neg_le_div_pow4 (by positivity))
            have hnn1 : 0 ≤ 32 * Real.exp (-(1 / 16 : ℝ) * (d₀ : ℝ)) := by positivity
            have hstep1 : 200 * Real.exp 1 * (32 * Real.exp (-(1 / 16 : ℝ) * (d₀ : ℝ)))
                ≤ 200 * 3 * (32 * Real.exp (-(1 / 16 : ℝ) * (d₀ : ℝ))) := by nlinarith only [he3, hnn1]
            have hstep2 : 200 * 3 * (32 * Real.exp (-(1 / 16 : ℝ) * (d₀ : ℝ)))
                ≤ 200 * 3 * (32 * (24 / (H / 64) ^ 4)) := by nlinarith only [hexp]
            linarith only [hstep1, hstep2]
        _ ≤ 1 / H := by
            have hrew : 200 * 3 * (32 * (24 / (H / 64) ^ 4)) = 7730941132800 / H ^ 4 := by ring
            rw [hrew, div_le_div_iff₀ (pow_pos hH_pos 4) hH_pos]
            have hH3 : (10 : ℝ) ^ 24 ≤ H ^ 3 := by
              have hH2 : (10 : ℝ) ^ 16 ≤ H ^ 2 := by nlinarith only [hH_ge8]
              nlinarith only [hH_ge8, hH2]
            nlinarith only [hH3, hH_pos]
  -- Exact telescoping equations:
  -- `s = ν * exp(-q s) * (E1 - B1)` and `V = ν * exp(-q s) * (E2 - B2)`!
  set E1 := ∑ j ∈ Finset.range (A₀ + 1), Real.exp (-q * ((j : ℝ) - s)) * w j
  set B1 := Real.exp (-q * ((A₀ : ℝ) - s)) * w A₀
  set E2 := ∑ j ∈ Finset.range (A₀ + 1), (((j : ℝ) - s + 1) * Real.exp (-q * ((j : ℝ) - s))) * w j
  set B2 := (((A₀ : ℝ) - s + 1) * Real.exp (-q * ((A₀ : ℝ) - s))) * w A₀
  have htel1 : s = ν * Real.exp (-q * s) * (E1 - B1) := by
    have hE1_sub : E1 - B1 = ∑ j ∈ Finset.range A₀, Real.exp (-q * ((j : ℝ) - s)) * w j := by
      dsimp only [E1, B1]; rw [Finset.sum_range_succ]; ring
    rw [hE1_sub, Finset.mul_sum]
    conv_lhs => rw [← hmean_eq]
    dsimp only [finMean]
    have hsplit : ∑ i ∈ Finset.range (A₀ + 1), (i : ℝ) * w i
        = ∑ j ∈ Finset.range A₀, (((j + 1 : ℕ) : ℝ) * w (j + 1)) := by
      rw [Finset.sum_range_succ']; simp
    change ∑ i ∈ Finset.range (A₀ + 1), (i : ℝ) * w i = _
    rw [hsplit]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < A₀ := Finset.mem_range.mp hj
    have hstep := nat_mul_tiltedWeight (ν := ν) (q := q) (i := j + 1) (by omega)
    dsimp only [w, tiltedPMF]
    have hle1 : j + 1 ≤ A₀ := by omega
    have hle2 : j ≤ A₀ := by omega
    simp only [hle1, hle2, ↓reduceIte]
    have hrew : ((j + 1 : ℕ) : ℝ) * (tiltedWeight ν q (j + 1) / tiltedZ A₀ ν q)
        = (((j + 1 : ℕ) : ℝ) * tiltedWeight ν q (j + 1)) / tiltedZ A₀ ν q := by ring
    rw [hrew, hstep]
    have hsub : j + 1 - 1 = j := by omega
    rw [hsub]
    have hexp : Real.exp (-q * s) * Real.exp (-q * ((j : ℝ) - s)) = Real.exp (-q * (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  have htel2 : V = ν * Real.exp (-q * s) * (E2 - B2) := by
    have hE2_sub : E2 - B2 = ∑ j ∈ Finset.range A₀, (((j : ℝ) - s + 1) * Real.exp (-q * ((j : ℝ) - s))) * w j := by
      dsimp only [E2, B2]; rw [Finset.sum_range_succ]; ring
    have hV_eq : V = (∑ i ∈ Finset.range (A₀ + 1), (i : ℝ) ^ 2 * w i) - s ^ 2 := by
      dsimp only [V]; unfold finVariance
      rw [hmean_eq]
      have h1 : ∑ i ∈ Finset.range (A₀ + 1), ((i : ℝ) - s) ^ 2 * w i
          = (∑ i ∈ Finset.range (A₀ + 1), (i : ℝ) ^ 2 * w i)
            - 2 * s * (∑ i ∈ Finset.range (A₀ + 1), (i : ℝ) * w i)
            + s ^ 2 * (∑ i ∈ Finset.range (A₀ + 1), w i) := by
        simp_rw [sub_sq, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      have hmean' : ∑ i ∈ Finset.range (A₀ + 1), (i : ℝ) * w i = s := hmean_eq
      rw [h1, hmean', hw_sum]; ring
    have hsq_sum : ∑ i ∈ Finset.range (A₀ + 1), (i : ℝ) ^ 2 * w i
        = ν * Real.exp (-q * s) * ∑ j ∈ Finset.range A₀, (((j : ℝ) + 1) * Real.exp (-q * ((j : ℝ) - s))) * w j := by
      rw [Finset.mul_sum, Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < A₀ := Finset.mem_range.mp hj
      have hstep := nat_mul_tiltedWeight (ν := ν) (q := q) (i := j + 1) (by omega)
      dsimp only [w, tiltedPMF]
      have hle1 : j + 1 ≤ A₀ := by omega
      have hle2 : j ≤ A₀ := by omega
      simp only [hle1, hle2, ↓reduceIte]
      have hrew : ((j + 1 : ℕ) : ℝ) ^ 2 * (tiltedWeight ν q (j + 1) / tiltedZ A₀ ν q)
          = ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * tiltedWeight ν q (j + 1)) / tiltedZ A₀ ν q := by ring
      rw [hrew, hstep]
      have hsub : j + 1 - 1 = j := by omega
      rw [hsub]
      have hexp : Real.exp (-q * s) * Real.exp (-q * ((j : ℝ) - s)) = Real.exp (-q * (j : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      push_cast
      calc ((j : ℝ) + 1) * (ν * Real.exp (-q * (j : ℝ)) * tiltedWeight ν q j) / tiltedZ A₀ ν q
          = ((j : ℝ) + 1) * (ν * (Real.exp (-q * s) * Real.exp (-q * ((j : ℝ) - s))) * tiltedWeight ν q j) / tiltedZ A₀ ν q := by rw [hexp]
        _ = ν * Real.exp (-q * s) * (((j : ℝ) + 1) * Real.exp (-q * ((j : ℝ) - s)) * (tiltedWeight ν q j / tiltedZ A₀ ν q)) := by ring
    have hE1_sub : E1 - B1 = ∑ j ∈ Finset.range A₀, Real.exp (-q * ((j : ℝ) - s)) * w j := by
      dsimp only [E1, B1]; rw [Finset.sum_range_succ]; ring
    have hs2 : s ^ 2 = ν * Real.exp (-q * s) * ∑ j ∈ Finset.range A₀, (s * Real.exp (-q * ((j : ℝ) - s))) * w j := by
      have h := congrArg (fun x => s * x) htel1
      rw [hE1_sub] at h
      have h1 : s * (ν * Real.exp (-q * s) * ∑ j ∈ Finset.range A₀, Real.exp (-q * ((j : ℝ) - s)) * w j)
          = ν * Real.exp (-q * s) * ∑ j ∈ Finset.range A₀, (s * Real.exp (-q * ((j : ℝ) - s))) * w j := by
        calc s * (ν * Real.exp (-q * s) * ∑ j ∈ Finset.range A₀, Real.exp (-q * ((j : ℝ) - s)) * w j)
            = ν * Real.exp (-q * s) * (s * ∑ j ∈ Finset.range A₀, Real.exp (-q * ((j : ℝ) - s)) * w j) := by ring
          _ = ν * Real.exp (-q * s) * ∑ j ∈ Finset.range A₀, (s * Real.exp (-q * ((j : ℝ) - s))) * w j := by
              rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      linarith only [h, h1]
    rw [hV_eq, hsq_sum, hs2, hE2_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  -- Bound `|E1 - (1 + q^2 * V / 2)| ≤ 10^9 * q^{3/2}` and `|E2 - (1 - q * V)| ≤ 10^9 * q^{1/2}`!
  have hB1_le : 0 ≤ B1 ∧ B1 ≤ 6 / H ^ 2 := by
    dsimp only [B1]
    constructor
    · exact mul_nonneg (Real.exp_pos _).le (hw_nn A₀)
    · have hexp1 : Real.exp (-q * ((A₀ : ℝ) - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hq0, hA_lo, hH_pos])
      exact (mul_le_mul_of_nonneg_right hexp1 (hw_nn A₀)).trans (by linarith only [hwA₀_le])
  have hB2_le : 0 ≤ B2 ∧ B2 ≤ 24 / H := by
    dsimp only [B2]
    have hAs_pos : 0 < (A₀ : ℝ) - s + 1 := by linarith only [hA_lo, hH_pos]
    constructor
    · exact mul_nonneg (mul_nonneg hAs_pos.le (Real.exp_pos _).le) (hw_nn A₀)
    · have hexp1 : Real.exp (-q * ((A₀ : ℝ) - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hq0, hA_lo, hH_pos])
      have hAs_le : (A₀ : ℝ) - s + 1 ≤ 4 * H := by linarith only [hA_hi, hH_ge8]
      calc ((A₀ : ℝ) - s + 1) * Real.exp (-q * ((A₀ : ℝ) - s)) * w A₀
          ≤ (4 * H) * 1 * (6 / H ^ 2) :=
            mul_le_mul (mul_le_mul hAs_le hexp1 (Real.exp_pos _).le (by positivity)) hwA₀_le (hw_nn A₀) (by positivity)
        _ = 24 / H := by field_simp [hH_pos.ne']; ring
  have hE1_est : |E1 - (1 + q ^ 2 * V / 2)| ≤ 9 * (10 : ℝ) ^ 8 * q / Real.sqrt H := by
    have hpoly : 1 + q ^ 2 * V / 2
        = ∑ j ∈ Finset.range (A₀ + 1), (1 - q * ((j : ℝ) - s) + q ^ 2 * ((j : ℝ) - s) ^ 2 / 2) * w j := by
      simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ j ∈ Finset.range (A₀ + 1), (1 : ℝ) * w j = 1 := by simpa using hw_sum
      have h2 : ∑ j ∈ Finset.range (A₀ + 1), q * ((j : ℝ) - s) * w j = 0 := by
        have : ∑ j ∈ Finset.range (A₀ + 1), q * ((j : ℝ) - s) * w j
            = q * ((∑ j ∈ Finset.range (A₀ + 1), (j : ℝ) * w j) - s * ∑ j ∈ Finset.range (A₀ + 1), w j) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hmean' : ∑ j ∈ Finset.range (A₀ + 1), (j : ℝ) * w j = s := hmean_eq
        rw [this, hmean', hw_sum]; ring
      have h3 : ∑ j ∈ Finset.range (A₀ + 1), q ^ 2 * ((j : ℝ) - s) ^ 2 / 2 * w j = q ^ 2 * V / 2 := by
        dsimp only [V]; unfold finVariance; rw [hmean_eq]
        rw [div_eq_mul_inv, mul_right_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, h3]; ring
    rw [hpoly]; dsimp only [E1]; rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range (A₀ + 1), (Real.exp (-q * ((j : ℝ) - s)) * w j -
            (1 - q * ((j : ℝ) - s) + q ^ 2 * ((j : ℝ) - s) ^ 2 / 2) * w j)|
        ≤ ∑ j ∈ Finset.range (A₀ + 1), |(Real.exp (-q * ((j : ℝ) - s)) -
            (1 - q * ((j : ℝ) - s) + q ^ 2 * ((j : ℝ) - s) ^ 2 / 2)) * w j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [← sub_mul]
      _ ≤ (∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H), Real.exp (-q * ((j : ℝ) - s)) * w j)
          + 4 * q ^ 3 * M3 := by
          have hsplit : Finset.range (A₀ + 1)
              = (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H)
                ∪ (Finset.range (A₀ + 1)).filter (fun j : ℕ => ¬ (j : ℝ) < s - H) :=
            (Finset.filter_union_filter_not_eq _ _).symm
          have hdisj : Disjoint ((Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H))
              ((Finset.range (A₀ + 1)).filter (fun j : ℕ => ¬ (j : ℝ) < s - H)) :=
            Finset.disjoint_filter_filter_not _ _ _
          have hM3_eq : 4 * q ^ 3 * M3 = ∑ j ∈ Finset.range (A₀ + 1), 4 * q ^ 3 * |(j : ℝ) - s| ^ 3 * w j := by
            dsimp only [M3]; unfold finThirdMoment; rw [hmean_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hM3_eq]
          conv_lhs => rw [hsplit, Finset.sum_union hdisj]
          conv_rhs => rhs; rw [hsplit, Finset.sum_union hdisj]
          have hbulk : ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => ¬ (j : ℝ) < s - H),
                |(Real.exp (-q * ((j : ℝ) - s)) - (1 - q * ((j : ℝ) - s) + q ^ 2 * ((j : ℝ) - s) ^ 2 / 2)) * w j|
              ≤ ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => ¬ (j : ℝ) < s - H), 4 * q ^ 3 * |(j : ℝ) - s| ^ 3 * w j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hge : s - H ≤ (j : ℝ) := not_lt.mp (Finset.mem_filter.mp hj).2
            have hu_le : -q * ((j : ℝ) - s) ≤ 1 := by
              rw [hq_eq]; field_simp [hH_pos.ne']; linarith only [hge]
            have hrem := abs_exp_sub_quad_le hu_le
            have hrew1 : 1 + -q * ((j : ℝ) - s) + (-q * ((j : ℝ) - s)) ^ 2 / 2
                = 1 - q * ((j : ℝ) - s) + q ^ 2 * ((j : ℝ) - s) ^ 2 / 2 := by ring
            have hrew2 : |-q * ((j : ℝ) - s)| ^ 3 = q ^ 3 * |(j : ℝ) - s| ^ 3 := by
              rw [abs_mul, abs_neg, abs_of_pos hq0, mul_pow]
            rw [hrew1, hrew2] at hrem
            rw [abs_mul, abs_of_nonneg (hw_nn j)]
            have hmul := mul_le_mul_of_nonneg_right hrem (hw_nn j)
            have hnn : 0 ≤ q ^ 3 * |(j : ℝ) - s| ^ 3 * w j := mul_nonneg (by positivity) (hw_nn j)
            linarith only [hmul, hnn]
          have htail_part : ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
                |(Real.exp (-q * ((j : ℝ) - s)) - (1 - q * ((j : ℝ) - s) + q ^ 2 * ((j : ℝ) - s) ^ 2 / 2)) * w j|
              ≤ (∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H), Real.exp (-q * ((j : ℝ) - s)) * w j)
                + ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H), 4 * q ^ 3 * |(j : ℝ) - s| ^ 3 * w j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j hj => ?_
            have hlt : (j : ℝ) < s - H := (Finset.mem_filter.mp hj).2
            have h1 : 1 ≤ q * |(j : ℝ) - s| := by
              rw [abs_of_neg (by linarith only [hlt, hH_pos]), hq_eq]
              field_simp [hH_pos.ne']; linarith only [hlt]
            have hpoly_le : |1 - q * ((j : ℝ) - s) + q ^ 2 * ((j : ℝ) - s) ^ 2 / 2| ≤ 4 * q ^ 3 * |(j : ℝ) - s| ^ 3 := by
              set u := q * |(j : ℝ) - s|
              have hu1 : 1 ≤ u := h1
              have hrew : 1 - q * ((j : ℝ) - s) + q ^ 2 * ((j : ℝ) - s) ^ 2 / 2 = 1 + u + u ^ 2 / 2 := by
                dsimp only [u]; rw [abs_of_neg (by linarith only [hlt, hH_pos])]; ring
              rw [hrew, abs_of_pos (by positivity)]
              have hu3 : 4 * q ^ 3 * |(j : ℝ) - s| ^ 3 = 4 * u ^ 3 := by dsimp only [u]; ring
              rw [hu3]; nlinarith only [hu1, sq_nonneg u]
            rw [abs_mul, abs_of_nonneg (hw_nn j)]
            have htri := abs_sub (Real.exp (-q * ((j : ℝ) - s))) (1 - q * ((j : ℝ) - s) + q ^ 2 * ((j : ℝ) - s) ^ 2 / 2)
            rw [abs_of_pos (Real.exp_pos _)] at htri
            nlinarith only [htri, hpoly_le, hw_nn j]
          have hadd := add_le_add htail_part hbulk
          linarith only [hadd]
      _ ≤ 1 / H ^ 2 + 4 * q ^ 3 * (2 * (10 : ℝ) ^ 8 * (Real.sqrt H) ^ 3) := by
          linarith only [hlow_tail.1, mul_le_mul_of_nonneg_left hM3_le (by positivity : 0 ≤ 4 * q ^ 3)]
      _ ≤ 9 * (10 : ℝ) ^ 8 * q / Real.sqrt H := by
          have h1 : 1 / H ^ 2 ≤ q / Real.sqrt H := by
            rw [hq_eq, div_div, div_le_div_iff₀ (pow_pos hH_pos 2) (by positivity)]
            have : Real.sqrt H ≤ H := by nlinarith only [hsqH_ge4, Real.sq_sqrt hH_pos.le]
            nlinarith only [this, hH_pos]
          have h2 : 4 * q ^ 3 * (2 * (10 : ℝ) ^ 8 * (Real.sqrt H) ^ 3) = 8 * (10 : ℝ) ^ 8 * (q / Real.sqrt H) := by
            rw [hq_eq]
            have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH_pos.le
            field_simp [hH_pos.ne', hsqH_pos.ne']
            nlinarith only [hsq]
          have hrew9 : 9 * (10 : ℝ) ^ 8 * q / Real.sqrt H = 9 * (10 : ℝ) ^ 8 * (q / Real.sqrt H) := by ring
          linarith only [h1, h2, hrew9, show 0 ≤ q / Real.sqrt H by positivity]
  have hE2_est : |E2 - (1 - q * V)| ≤ 9 * (10 : ℝ) ^ 8 / Real.sqrt H := by
    have hpoly : 1 - q * V
        = ∑ j ∈ Finset.range (A₀ + 1), (1 + (1 - q) * ((j : ℝ) - s) - q * ((j : ℝ) - s) ^ 2) * w j := by
      have hpoly_term : ∀ j : ℕ, (1 + (1 - q) * ((j : ℝ) - s) - q * ((j : ℝ) - s) ^ 2) * w j
          = (1 : ℝ) * w j + (1 - q) * ((j : ℝ) - s) * w j - q * ((j : ℝ) - s) ^ 2 * w j := fun j => by ring
      simp_rw [hpoly_term, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ j ∈ Finset.range (A₀ + 1), (1 : ℝ) * w j = 1 := by simpa using hw_sum
      have h2 : ∑ j ∈ Finset.range (A₀ + 1), (1 - q) * ((j : ℝ) - s) * w j = 0 := by
        have : ∑ j ∈ Finset.range (A₀ + 1), (1 - q) * ((j : ℝ) - s) * w j
            = (1 - q) * ((∑ j ∈ Finset.range (A₀ + 1), (j : ℝ) * w j) - s * ∑ j ∈ Finset.range (A₀ + 1), w j) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hmean' : ∑ j ∈ Finset.range (A₀ + 1), (j : ℝ) * w j = s := hmean_eq
        rw [this, hmean', hw_sum]; ring
      have h3 : ∑ j ∈ Finset.range (A₀ + 1), q * ((j : ℝ) - s) ^ 2 * w j = q * V := by
        dsimp only [V]; unfold finVariance; rw [hmean_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, h3]; ring
    rw [hpoly]; dsimp only [E2]; rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range (A₀ + 1), ((((j : ℝ) - s + 1) * Real.exp (-q * ((j : ℝ) - s))) * w j -
            (1 + (1 - q) * ((j : ℝ) - s) - q * ((j : ℝ) - s) ^ 2) * w j)|
        ≤ ∑ j ∈ Finset.range (A₀ + 1), |(((j : ℝ) - s + 1) * (Real.exp (-q * ((j : ℝ) - s)) -
            (1 - q * ((j : ℝ) - s)))) * w j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact le_of_eq (congrArg abs (by ring))
      _ ≤ (∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
              |(j : ℝ) - s + 1| * Real.exp (-q * ((j : ℝ) - s)) * w j)
          + 4 * q ^ 2 * M3 + 2 * q ^ 2 * V := by
          have hsplit : Finset.range (A₀ + 1)
              = (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H)
                ∪ (Finset.range (A₀ + 1)).filter (fun j : ℕ => ¬ (j : ℝ) < s - H) :=
            (Finset.filter_union_filter_not_eq _ _).symm
          have hdisj : Disjoint ((Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H))
              ((Finset.range (A₀ + 1)).filter (fun j : ℕ => ¬ (j : ℝ) < s - H)) :=
            Finset.disjoint_filter_filter_not _ _ _
          have hM3V : 4 * q ^ 2 * M3 + 2 * q ^ 2 * V
              = ∑ j ∈ Finset.range (A₀ + 1), (4 * q ^ 2 * |(j : ℝ) - s| ^ 3 + 2 * q ^ 2 * ((j : ℝ) - s) ^ 2) * w j := by
            dsimp only [M3, V]; unfold finThirdMoment finVariance; rw [hmean_eq]
            simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
          rw [add_assoc, hM3V]
          conv_lhs => rw [hsplit, Finset.sum_union hdisj]
          conv_rhs => rhs; rw [hsplit, Finset.sum_union hdisj]
          have hbulk : ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => ¬ (j : ℝ) < s - H),
                |(((j : ℝ) - s + 1) * (Real.exp (-q * ((j : ℝ) - s)) - (1 - q * ((j : ℝ) - s)))) * w j|
              ≤ ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => ¬ (j : ℝ) < s - H),
                (4 * q ^ 2 * |(j : ℝ) - s| ^ 3 + 2 * q ^ 2 * ((j : ℝ) - s) ^ 2) * w j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hge : s - H ≤ (j : ℝ) := not_lt.mp (Finset.mem_filter.mp hj).2
            have hu_le : -q * ((j : ℝ) - s) ≤ 1 := by rw [hq_eq]; field_simp [hH_pos.ne']; linarith only [hge]
            have hrem := abs_exp_sub_lin_le hu_le
            have hrew : (-q * ((j : ℝ) - s)) ^ 2 = q ^ 2 * ((j : ℝ) - s) ^ 2 := by ring
            have hrew1 : 1 + -q * ((j : ℝ) - s) = 1 - q * ((j : ℝ) - s) := by ring
            rw [hrew, hrew1] at hrem
            rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn j)]
            have htri : |(j : ℝ) - s + 1| ≤ |(j : ℝ) - s| + 1 := by
              have h := abs_add_le ((j : ℝ) - s) 1; simpa using h
            have hprod : |(j : ℝ) - s + 1| * |Real.exp (-q * ((j : ℝ) - s)) - (1 - q * ((j : ℝ) - s))|
                ≤ 4 * q ^ 2 * |(j : ℝ) - s| ^ 3 + 2 * q ^ 2 * ((j : ℝ) - s) ^ 2 := by
              have h1 := mul_le_mul htri hrem (abs_nonneg _) (by positivity)
              have hsq : ((j : ℝ) - s) ^ 2 = |(j : ℝ) - s| ^ 2 := (sq_abs _).symm
              have h3 : (|(j : ℝ) - s| + 1) * (2 * (q ^ 2 * ((j : ℝ) - s) ^ 2))
                  = 2 * q ^ 2 * |(j : ℝ) - s| ^ 3 + 2 * q ^ 2 * ((j : ℝ) - s) ^ 2 := by
                rw [hsq]; ring
              have hnn : 0 ≤ q ^ 2 * |(j : ℝ) - s| ^ 3 := by positivity
              linarith only [h1, h3, hnn]
            exact mul_le_mul_of_nonneg_right hprod (hw_nn j)
          have htail_part : ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
                |(((j : ℝ) - s + 1) * (Real.exp (-q * ((j : ℝ) - s)) - (1 - q * ((j : ℝ) - s)))) * w j|
              ≤ (∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
                  |(j : ℝ) - s + 1| * Real.exp (-q * ((j : ℝ) - s)) * w j)
                + ∑ j ∈ (Finset.range (A₀ + 1)).filter (fun j : ℕ => (j : ℝ) < s - H),
                  (4 * q ^ 2 * |(j : ℝ) - s| ^ 3 + 2 * q ^ 2 * ((j : ℝ) - s) ^ 2) * w j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j hj => ?_
            have hlt : (j : ℝ) < s - H := (Finset.mem_filter.mp hj).2
            have h1 : 1 ≤ q * |(j : ℝ) - s| := by
              rw [abs_of_neg (by linarith only [hlt, hH_pos]), hq_eq]
              field_simp [hH_pos.ne']; linarith only [hlt]
            have hgeH : H ≤ |(j : ℝ) - s| := by rw [abs_of_neg (by linarith only [hlt, hH_pos])]; linarith only [hlt]
            rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn j)]
            have htri := abs_sub (Real.exp (-q * ((j : ℝ) - s))) (1 - q * ((j : ℝ) - s))
            rw [abs_of_pos (Real.exp_pos _)] at htri
            have h2 : |(j : ℝ) - s + 1| * |1 - q * ((j : ℝ) - s)| ≤ 4 * q ^ 2 * |(j : ℝ) - s| ^ 3 := by
              set x := |(j : ℝ) - s|
              have hxH : H ≤ x := hgeH
              have hqx1 : 1 ≤ q * x := h1
              have hlin1 : |(j : ℝ) - s + 1| ≤ 2 * x := by
                have h := abs_add_le ((j : ℝ) - s) 1
                rw [abs_one] at h; linarith only [h, hxH, hH_ge8]
              have hlin2 : |1 - q * ((j : ℝ) - s)| ≤ 2 * (q * x) := by
                have heq : 1 - q * ((j : ℝ) - s) = 1 + q * x := by
                  dsimp only [x]; rw [abs_of_neg (by linarith only [hlt, hH_pos])]; ring
                rw [heq, abs_of_pos (by positivity)]; linarith only [hqx1]
              have hm := mul_le_mul hlin1 hlin2 (abs_nonneg _) (by positivity)
              -- `2 x * 2 (q x) = 4 q x^2 ≤ 4 q^2 x^3` since `1 ≤ q x`!
              have hstep : (2 * x) * (2 * (q * x)) ≤ 4 * q ^ 2 * x ^ 3 := by
                have hrew : 4 * q ^ 2 * x ^ 3 = (4 * q * x ^ 2) * (q * x) := by ring
                rw [hrew]; nlinarith only [hqx1, show 0 ≤ 4 * q * x ^ 2 by positivity]
              linarith only [hm, hstep]
            have hnn2 : 0 ≤ 2 * q ^ 2 * ((j : ℝ) - s) ^ 2 := by positivity
            have hstep1 := mul_le_mul_of_nonneg_left htri (abs_nonneg ((j : ℝ) - s + 1))
            have hstep2 : |(j : ℝ) - s + 1| * |Real.exp (-q * ((j : ℝ) - s)) - (1 - q * ((j : ℝ) - s))|
                ≤ |(j : ℝ) - s + 1| * Real.exp (-q * ((j : ℝ) - s))
                  + (4 * q ^ 2 * |(j : ℝ) - s| ^ 3 + 2 * q ^ 2 * ((j : ℝ) - s) ^ 2) := by
              linarith only [hstep1, h2, hnn2]
            exact (mul_le_mul_of_nonneg_right hstep2 (hw_nn j)).trans_eq (by ring)
          linarith only [hbulk, htail_part]
      _ ≤ 1 / H + 4 * q ^ 2 * (2 * (10 : ℝ) ^ 8 * (Real.sqrt H) ^ 3) + 2 * q ^ 2 * (960 * H) := by
          linarith only [hlow_tail.2, mul_le_mul_of_nonneg_left hM3_le (by positivity : 0 ≤ 4 * q ^ 2),
            mul_le_mul_of_nonneg_left hV_le (by positivity : 0 ≤ 2 * q ^ 2)]
      _ ≤ 9 * (10 : ℝ) ^ 8 / Real.sqrt H := by
          have h1 : 1 / H ≤ 1 / Real.sqrt H := div_le_div_of_nonneg_left zero_le_one hsqH_pos (by nlinarith only [hsqH_ge4, Real.sq_sqrt hH_pos.le])
          have h2 : 4 * q ^ 2 * (2 * (10 : ℝ) ^ 8 * (Real.sqrt H) ^ 3) = 8 * (10 : ℝ) ^ 8 * (1 / Real.sqrt H) := by
            rw [hq_eq]
            have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH_pos.le
            field_simp [hH_pos.ne', hsqH_pos.ne']; nlinarith only [hsq]
          have h3 : 2 * q ^ 2 * (960 * H) ≤ 1920 * (1 / Real.sqrt H) := by
            rw [hq_eq]
            have hrew : 2 * (1 / H) ^ 2 * (960 * H) = 1920 / H := by field_simp [hH_pos.ne']; ring
            rw [hrew, mul_one_div]
            exact div_le_div_of_nonneg_left (by norm_num) hsqH_pos (by nlinarith only [hsqH_ge4, Real.sq_sqrt hH_pos.le])
          have hrew9 : 9 * (10 : ℝ) ^ 8 / Real.sqrt H = 9 * (10 : ℝ) ^ 8 * (1 / Real.sqrt H) := by ring
          linarith only [h1, h2, h3, hrew9, show 0 < 1 / Real.sqrt H by positivity]
  -- Conclusion 1: Solve `V * (E1 - B1) = s * (E2 - B2)` for `|V - H|`!
  have hE1B1_diff : |(E1 - B1) - (1 + q ^ 2 * V / 2)| ≤ 10 ^ 9 * q / Real.sqrt H := by
    have h6 : 6 / H ^ 2 ≤ 10 ^ 8 * q / Real.sqrt H := by
      rw [hq_eq, show (10 : ℝ) ^ 8 * (1 / H) / Real.sqrt H = 10 ^ 8 / (H * Real.sqrt H) by ring,
        div_le_div_iff₀ (pow_pos hH_pos 2) (by positivity)]
      have : Real.sqrt H ≤ H := by nlinarith only [hsqH_ge4, Real.sq_sqrt hH_pos.le]
      nlinarith only [this, hH_pos]
    have htri := abs_sub (E1 - (1 + q ^ 2 * V / 2)) B1
    rw [show E1 - (1 + q ^ 2 * V / 2) - B1 = (E1 - B1) - (1 + q ^ 2 * V / 2) by ring, abs_of_nonneg hB1_le.1] at htri
    have hrew1 : 9 * (10 : ℝ) ^ 8 * q / Real.sqrt H + 10 ^ 8 * q / Real.sqrt H = 10 ^ 9 * q / Real.sqrt H := by ring
    linarith only [htri, hE1_est, hB1_le.2, h6, hrew1]
  have hE1B1_sub1 : |(E1 - B1) - 1| ≤ 10 ^ 6 * q := by
    have hq2V : q ^ 2 * V / 2 ≤ 480 * q := by
      have : q ^ 2 * V / 2 ≤ q ^ 2 * (960 * H) / 2 := by nlinarith only [hV_le, sq_nonneg q]
      have hrew : q ^ 2 * (960 * H) / 2 = 480 * q := by rw [hq_eq]; field_simp [hH_pos.ne']; ring
      linarith only [this, hrew]
    have htri := abs_add_le ((E1 - B1) - (1 + q ^ 2 * V / 2)) (q ^ 2 * V / 2)
    rw [show (E1 - B1) - (1 + q ^ 2 * V / 2) + q ^ 2 * V / 2 = (E1 - B1) - 1 by ring,
      abs_of_nonneg (show 0 ≤ q ^ 2 * V / 2 by positivity)] at htri
    have h109 : 10 ^ 9 * q / Real.sqrt H ≤ 10 ^ 5 * q := by
      rw [div_le_iff₀ hsqH_pos]; nlinarith only [hsqH_ge4, hq0]
    linarith only [htri, hE1B1_diff, hq2V, h109, hq0]
  have hE2B2_diff : |(E2 - B2) - (1 - q * V)| ≤ 10 ^ 9 / Real.sqrt H := by
    have h24 : 24 / H ≤ 10 ^ 8 / Real.sqrt H := by
      have : Real.sqrt H ≤ H := by nlinarith only [hsqH_ge4, Real.sq_sqrt hH_pos.le]
      rw [div_le_div_iff₀ hH_pos hsqH_pos]; nlinarith only [this, hsqH_pos]
    have htri := abs_sub (E2 - (1 - q * V)) B2
    rw [show E2 - (1 - q * V) - B2 = (E2 - B2) - (1 - q * V) by ring, abs_of_nonneg hB2_le.1] at htri
    have hrew2 : 9 * (10 : ℝ) ^ 8 / Real.sqrt H + 10 ^ 8 / Real.sqrt H = 10 ^ 9 / Real.sqrt H := by ring
    linarith only [htri, hE2_est, hB2_le.2, h24, hrew2]
  have hV_eq_rel : V * (E1 - B1) = s * (E2 - B2) := by
    have hne : ν * Real.exp (-q * s) ≠ 0 := (mul_pos hν_pos (Real.exp_pos _)).ne'
    have h1 : ν * Real.exp (-q * s) * (V * (E1 - B1)) = ν * Real.exp (-q * s) * (s * (E2 - B2)) := by
      calc ν * Real.exp (-q * s) * (V * (E1 - B1)) = V * (ν * Real.exp (-q * s) * (E1 - B1)) := by ring
        _ = V * s := by rw [← htel1]
        _ = s * (ν * Real.exp (-q * s) * (E2 - B2)) := by rw [htel2]; ring
        _ = ν * Real.exp (-q * s) * (s * (E2 - B2)) := by ring
    exact mul_left_cancel₀ hne h1
  have hpart1 : |V - H| ≤ (10 : ℝ) ^ 10 * (H / Real.sqrt H + H ^ 2 / s) := by
    -- `(1 + q s) * (V - H) = V * (1 - (E1 - B1)) + s * ((E2 - B2) - (1 - q V)) - H`!
    have hid : (1 + q * s) * (V - H)
        = V * (1 - (E1 - B1)) + s * ((E2 - B2) - (1 - q * V)) - H := by
      have hqH : q * H = 1 := by rw [hq_eq, one_div_mul_cancel hH_pos.ne']
      have hqsH : q * s * H = s := by rw [mul_right_comm, hqH, one_mul]
      linarith only [hV_eq_rel, hqsH]
    have h1qs_ge : q * s ≤ 1 + q * s := by linarith
    have h1qs_pos : 0 < 1 + q * s := by positivity
    have hnum : |(1 + q * s) * (V - H)| ≤ 2 * (10 : ℝ) ^ 9 * s / Real.sqrt H + 2 * (10 : ℝ) ^ 9 * H := by
      rw [hid]
      have h1 : |V * (1 - (E1 - B1))| ≤ 960 * 10 ^ 6 := by
        rw [abs_mul, abs_of_nonneg hV_nn, abs_sub_comm]
        calc V * |(E1 - B1) - 1| ≤ (960 * H) * (10 ^ 6 * q) :=
              mul_le_mul hV_le hE1B1_sub1 (abs_nonneg _) (by positivity)
          _ = 960 * 10 ^ 6 := by rw [hq_eq]; field_simp [hH_pos.ne']
      have h2 : |s * ((E2 - B2) - (1 - q * V))| ≤ 10 ^ 9 * s / Real.sqrt H := by
        rw [abs_mul, abs_of_pos hs_pos]
        calc s * |(E2 - B2) - (1 - q * V)| ≤ s * (10 ^ 9 / Real.sqrt H) :=
              mul_le_mul_of_nonneg_left hE2B2_diff hs_pos.le
          _ = 10 ^ 9 * s / Real.sqrt H := by ring
      have htri1 := abs_sub (V * (1 - (E1 - B1)) + s * ((E2 - B2) - (1 - q * V))) H
      have htri2 := abs_add_le (V * (1 - (E1 - B1))) (s * ((E2 - B2) - (1 - q * V)))
      rw [abs_of_pos hH_pos] at htri1
      have h960 : (960 : ℝ) * 10 ^ 6 + H ≤ 2 * (10 : ℝ) ^ 9 * H := by linarith only [hH_ge8]
      have hrew_s : 2 * (10 : ℝ) ^ 9 * s / Real.sqrt H = 2 * ((10 : ℝ) ^ 9 * s / Real.sqrt H) := by ring
      linarith only [htri1, htri2, h1, h2, h960, hrew_s, show 0 ≤ (10 : ℝ) ^ 9 * s / Real.sqrt H by positivity]
    rw [abs_mul, abs_of_pos h1qs_pos] at hnum
    have hdiv : |V - H| ≤ (2 * (10 : ℝ) ^ 9 * s / Real.sqrt H + 2 * (10 : ℝ) ^ 9 * H) / (q * s) := by
      calc |V - H| ≤ (2 * (10 : ℝ) ^ 9 * s / Real.sqrt H + 2 * (10 : ℝ) ^ 9 * H) / (1 + q * s) :=
            (le_div_iff₀' h1qs_pos).mpr hnum
        _ ≤ (2 * (10 : ℝ) ^ 9 * s / Real.sqrt H + 2 * (10 : ℝ) ^ 9 * H) / (q * s) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h1qs_ge
    have hrew : (2 * (10 : ℝ) ^ 9 * s / Real.sqrt H + 2 * (10 : ℝ) ^ 9 * H) / (q * s)
        = 2 * (10 : ℝ) ^ 9 * (H / Real.sqrt H + H ^ 2 / s) := by
      rw [hq_eq]; field_simp [hH_pos.ne', hs_pos.ne', hsqH_pos.ne']
    rw [hrew] at hdiv
    nlinarith only [hdiv, show 0 ≤ H / Real.sqrt H + H ^ 2 / s by positivity]
  -- Conclusion 2: Take `log` of `s = ν * exp(-q s) * (E1 - B1)` using `E1 - B1 = 1 + q / 2 + O(q / √H + q H / s)`!
  have hpart2 : |Real.log ν - (Real.log s + q * s - q / 2)| ≤ (10 : ℝ) ^ 10 * (q / Real.sqrt H + q * H / s) := by
    have hE1B1_pos : 0 < E1 - B1 := by
      have hlo := (abs_le.mp hE1B1_sub1).1
      have : 10 ^ 6 * q ≤ 1 / 2 := by linarith only [hq1]
      linarith only [hlo, this]
    have hlog_eq : Real.log ν = Real.log s + q * s - Real.log (E1 - B1) := by
      have h := congrArg Real.log htel1
      rw [Real.log_mul (mul_pos hν_pos (Real.exp_pos _)).ne' hE1B1_pos.ne',
        Real.log_mul hν_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
      linarith only [h]
    -- `|(E1 - B1) - (1 + q / 2)| ≤ |(E1 - B1) - (1 + q^2 V / 2)| + (q^2 / 2) * |V - H|`!
    have hE1_q2 : |(E1 - B1) - (1 + q / 2)| ≤ 6 * (10 : ℝ) ^ 9 * (q / Real.sqrt H + q * H / s) := by
      have htri := abs_add_le ((E1 - B1) - (1 + q ^ 2 * V / 2)) (q ^ 2 * (V - H) / 2)
      have hrew : (E1 - B1) - (1 + q ^ 2 * V / 2) + q ^ 2 * (V - H) / 2 = (E1 - B1) - (1 + q / 2) := by
        have hqH : q * H = 1 := by rw [hq_eq, one_div_mul_cancel hH_pos.ne']
        have hq2H : q ^ 2 * H = q := by rw [sq, mul_assoc, hqH, mul_one]
        linarith only [hq2H]
      rw [hrew] at htri
      have h2 : |q ^ 2 * (V - H) / 2| ≤ 5 * (10 : ℝ) ^ 9 * (q / Real.sqrt H + q * H / s) := by
        rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hq0), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm := mul_le_mul_of_nonneg_left hpart1 (show 0 ≤ q ^ 2 / 2 by positivity)
        have hsimp : q ^ 2 / 2 * ((10 : ℝ) ^ 10 * (H / Real.sqrt H + H ^ 2 / s))
            = 5 * (10 : ℝ) ^ 9 * (q / Real.sqrt H + q * H / s) := by
          rw [hq_eq]; field_simp [hH_pos.ne', hs_pos.ne', hsqH_pos.ne']; ring
        have hrew2 : q ^ 2 * |V - H| / 2 = q ^ 2 / 2 * |V - H| := by ring
        linarith only [hm, hsimp, hrew2]
      have hrewE1 : 10 ^ 9 * q / Real.sqrt H = 10 ^ 9 * (q / Real.sqrt H) := by ring
      linarith only [htri, hE1B1_diff, hrewE1, h2, show 0 ≤ q / Real.sqrt H by positivity, show 0 ≤ q * H / s by positivity]
    -- Compare `log (E1 - B1)` to `(E1 - B1) - 1` (error `≤ ((E1 - B1) - 1)^2 ≤ 10^{12} q^2 ≤ 10^8 q / √H`)!
    have hu_small : |(E1 - B1) - 1| ≤ 1 / 2 := hE1B1_sub1.trans (by linarith only [hq1])
    have hlog_lin : |Real.log (E1 - B1) - ((E1 - B1) - 1)| ≤ ((E1 - B1) - 1) ^ 2 := by
      set u := (E1 - B1) - 1
      have hrew : E1 - B1 = 1 + u := by dsimp only [u]; ring
      rw [hrew]
      have h3 := abs_log_one_add_sub_quad_le hu_small
      have htri := abs_add_le (Real.log (1 + u) - (u - u ^ 2 / 2)) (-(u ^ 2 / 2))
      rw [show Real.log (1 + u) - (u - u ^ 2 / 2) + -(u ^ 2 / 2) = Real.log (1 + u) - u by ring,
        abs_neg, abs_of_nonneg (show 0 ≤ u ^ 2 / 2 by positivity)] at htri
      have hcu : |u| ^ 3 ≤ u ^ 2 / 2 := by
        have : |u| ^ 3 = |u| * |u| ^ 2 := by ring
        rw [this, sq_abs]; nlinarith only [hu_small, sq_nonneg u]
      linarith only [htri, h3, hcu]
    have hu_sq : ((E1 - B1) - 1) ^ 2 ≤ 10 ^ 8 * (q / Real.sqrt H) := by
      have hsq : ((E1 - B1) - 1) ^ 2 ≤ (10 ^ 6 * q) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hE1B1_sub1 2
      have h1 : (10 ^ 6 * q) ^ 2 ≤ 10 ^ 8 * (q / Real.sqrt H) := by
        rw [hq_eq, show (10 ^ 6 * (1 / H)) ^ 2 = 10 ^ 12 / H ^ 2 by ring,
          show (10 : ℝ) ^ 8 * (1 / H / Real.sqrt H) = 10 ^ 8 / (H * Real.sqrt H) by ring,
          div_le_div_iff₀ (pow_pos hH_pos 2) (by positivity)]
        have h4 : (10 : ℝ) ^ 4 * Real.sqrt H ≤ H := by nlinarith only [hsqH_ge4, Real.sq_sqrt hH_pos.le]
        nlinarith only [h4, hH_pos]
      linarith only [hsq, h1]
    rw [hlog_eq, show Real.log s + q * s - Real.log (E1 - B1) - (Real.log s + q * s - q / 2)
        = -(Real.log (E1 - B1) - q / 2) by ring, abs_neg]
    have htri := abs_add_le (Real.log (E1 - B1) - ((E1 - B1) - 1)) ((E1 - B1) - (1 + q / 2))
    rw [show Real.log (E1 - B1) - ((E1 - B1) - 1) + ((E1 - B1) - (1 + q / 2)) = Real.log (E1 - B1) - q / 2 by ring] at htri
    linarith only [htri, hlog_lin, hu_sq, hE1_q2, show 0 ≤ q / Real.sqrt H by positivity, show 0 ≤ q * H / s by positivity]
  -- Conclusion 3: Evaluate `tiltedZ A₀ ν q` on the window `|i - s| ≤ R = H^{3/4}` via `sum_exp_neg_sq_gaussian_bounds`!
  have hpart3 : |Real.log (tiltedZ A₀ ν q) - (logWs + Real.log (2 * Real.pi * H) / 2)|
      ≤ (10 : ℝ) ^ 10 * (1 / Real.sqrt H + H / s) := by
    set R := H ^ (3 / 4 : ℝ)
    have hR_pos : 0 < R := Real.rpow_pos_of_pos hH_pos _
    have hR_ge : (10 : ℝ) ^ 6 ≤ R := by
      have h1 : ((10 : ℝ) ^ 8) ^ (3 / 4 : ℝ) ≤ R := Real.rpow_le_rpow (by positivity) hH_ge8 (by norm_num)
      have h2 : ((10 : ℝ) ^ 8) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ 6 := by
        rw [← Real.rpow_natCast (10 : ℝ) 8, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith only [h1, h2]
    have hR_le_H : R ≤ H / 100 := by
      have h1 : R * (100 : ℝ) ≤ R * H ^ (1 / 4 : ℝ) := by
        have hH14 : (100 : ℝ) ≤ H ^ (1 / 4 : ℝ) := by
          have ha : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) ≤ H ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hH_ge8 (by norm_num)
          have hb : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) = 100 := by
            rw [← Real.rpow_natCast (10 : ℝ) 8, ← Real.rpow_mul (by positivity)]; norm_num
          linarith only [ha, hb]
        nlinarith only [hH14, hR_pos]
      have h2 : R * H ^ (1 / 4 : ℝ) = H := by
        dsimp only [R]; rw [← Real.rpow_add hH_pos]; norm_num
      linarith only [h1, h2]
    have hR_le_half_s : R ≤ s / 2 := by linarith only [hR_le_H, hs_lo, hH_pos]
    set i_lo := Nat.ceil (s - R)
    set i_hi := Nat.floor (s + R)
    have hsub_win : Finset.Icc i_lo i_hi ⊆ Finset.range (A₀ + 1) := by
      intro i hi
      rw [Finset.mem_range]
      have hi_le : (i : ℝ) ≤ s + R := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hi).2) (Nat.floor_le (by positivity))
      have : (i : ℝ) < ((A₀ + 1 : ℕ) : ℝ) := by push_cast; linarith only [hi_le, hR_le_H, hA_lo, hH_pos]
      exact_mod_cast this
    -- Step 3a: Markov on `M3` shows the window captures `≥ 1 - 10^9 / H^{3/4}` of the total probability mass!
    have hwin_mass_ge : 1 - 10 ^ 9 / H ^ (3 / 4 : ℝ) ≤ ∑ i ∈ Finset.Icc i_lo i_hi, w i := by
      have hcomp_sum : (∑ i ∈ Finset.range (A₀ + 1) \ Finset.Icc i_lo i_hi, w i)
          ≤ 10 ^ 9 / H ^ (3 / 4 : ℝ) := by
        have hmarkov : (R - 1) ^ 3 * ∑ i ∈ Finset.range (A₀ + 1) \ Finset.Icc i_lo i_hi, w i ≤ M3 := by
          rw [Finset.mul_sum]
          have hle : ∑ i ∈ Finset.range (A₀ + 1) \ Finset.Icc i_lo i_hi, (R - 1) ^ 3 * w i
              ≤ ∑ i ∈ Finset.range (A₀ + 1) \ Finset.Icc i_lo i_hi, |(i : ℝ) - s| ^ 3 * w i := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hnot : i ∉ Finset.Icc i_lo i_hi := (Finset.mem_sdiff.mp hi).2
            have hge_R : R - 1 ≤ |(i : ℝ) - s| := by
              simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
              rcases hnot with h1 | h2
              · have : (i : ℝ) < s - R + 1 := by
                  have hlt : (i : ℝ) < (i_lo : ℝ) := by exact_mod_cast h1
                  linarith only [hlt, Nat.ceil_lt_add_one (show 0 ≤ s - R by linarith only [hR_le_half_s, hs_pos])]
                rw [abs_of_neg (by linarith only [this, hR_ge])]; linarith only [this]
              · have : s + R - 1 < (i : ℝ) := by
                  have hgt : (i_hi : ℝ) < (i : ℝ) := by exact_mod_cast h2
                  linarith only [hgt, Nat.lt_floor_add_one (s + R)]
                rw [abs_of_pos (by linarith only [this, hR_ge])]; linarith only [this]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hR_ge]) hge_R 3) (hw_nn i)
          refine hle.trans ?_
          dsimp only [M3]; unfold finThirdMoment; rw [hmean_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => mul_nonneg (by positivity) (hw_nn _)
        have hR1 : R / 2 ≤ R - 1 := by linarith only [hR_ge]
        have hR3 : R ^ 3 / 8 ≤ (R - 1) ^ 3 := by
          have := pow_le_pow_left₀ (by positivity) hR1 3
          linarith only [this, show (R / 2) ^ 3 = R ^ 3 / 8 by ring]
        have hR3_val : R ^ 3 = H ^ (9 / 4 : ℝ) := by
          dsimp only [R]; rw [← Real.rpow_natCast (H ^ (3 / 4 : ℝ)) 3, ← Real.rpow_mul hH_pos.le]; norm_num
        have hsq3 : (Real.sqrt H) ^ 3 = H ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (H ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hH_pos.le]; norm_num
        have hquot : H ^ (3 / 2 : ℝ) / H ^ (9 / 4 : ℝ) = 1 / H ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_sub hH_pos, show (3 / 2 : ℝ) - 9 / 4 = -(3 / 4) by norm_num,
            Real.rpow_neg hH_pos.le, one_div]
        -- Wait: `8 * 2 * 10^8 = 1.6 * 10^9`! Let's use `2 * 10^9 / H^{3/4}`? Actually `R - 1 ≥ (9/10) R` so `(10/9)^3 * 2 * 10^8 < 3 * 10^8 ≤ 10^9`!
        have hR9 : (9 / 10 : ℝ) * R ≤ R - 1 := by linarith only [hR_ge]
        have hR3' : (7 / 10 : ℝ) * R ^ 3 ≤ (R - 1) ^ 3 := by
          have := pow_le_pow_left₀ (by positivity) hR9 3
          nlinarith only [this, pow_pos hR_pos 3, show ((9 / 10 : ℝ) * R) ^ 3 = (729 / 1000 : ℝ) * R ^ 3 by ring]
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (A₀ + 1) \ Finset.Icc i_lo i_hi, w i := Finset.sum_nonneg fun i _ => hw_nn i
        have hstep : (7 / 10 : ℝ) * H ^ (9 / 4 : ℝ) * ∑ i ∈ Finset.range (A₀ + 1) \ Finset.Icc i_lo i_hi, w i
            ≤ 2 * (10 : ℝ) ^ 8 * H ^ (3 / 2 : ℝ) := by
          rw [← hR3_val, ← hsq3]
          calc (7 / 10 : ℝ) * R ^ 3 * ∑ i ∈ Finset.range (A₀ + 1) \ Finset.Icc i_lo i_hi, w i
              ≤ (R - 1) ^ 3 * ∑ i ∈ Finset.range (A₀ + 1) \ Finset.Icc i_lo i_hi, w i :=
                mul_le_mul_of_nonneg_right hR3' hsum_nn
            _ ≤ M3 := hmarkov
            _ ≤ 2 * (10 : ℝ) ^ 8 * (Real.sqrt H) ^ 3 := hM3_le
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hH_pos _)]
        have hmul94 : H ^ (3 / 4 : ℝ) * H ^ (3 / 2 : ℝ) = H ^ (9 / 4 : ℝ) := by
          rw [← Real.rpow_add hH_pos]; norm_num
        have hdiv := (le_div_iff₀' (show 0 < (7 / 10 : ℝ) * H ^ (9 / 4 : ℝ) by positivity)).mpr hstep
        have hrew : 2 * (10 : ℝ) ^ 8 * H ^ (3 / 2 : ℝ) / ((7 / 10 : ℝ) * H ^ (9 / 4 : ℝ))
            = (20 / 7 : ℝ) * (10 : ℝ) ^ 8 / H ^ (3 / 4 : ℝ) := by
          rw [← hmul94]; field_simp [(Real.rpow_pos_of_pos hH_pos _).ne']; ring
        rw [hrew] at hdiv
        have hle1 : (20 / 7 : ℝ) * (10 : ℝ) ^ 8 / H ^ (3 / 4 : ℝ) ≤ 10 ^ 9 / H ^ (3 / 4 : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) (Real.rpow_pos_of_pos hH_pos _).le
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hH_pos _)).mp (hdiv.trans hle1)
      have htot := Finset.sum_sdiff hsub_win (f := w)
      linarith only [htot, hw_sum, hcomp_sum]
    -- Step 3b: On `i ∈ Icc i_lo i_hi`, `|log(tiltedWeight ν q i) - (logWs - α (i - s)^2 / 2)| ≤ 2 * 10^9 * (1 / √H + H / s)`!
    set α := q + 1 / s
    have hα_pos : 0 < α := by positivity
    set ε_pt := (2 : ℝ) * 10 ^ 9 * (1 / Real.sqrt H + H / s)
    have hpt_win : ∀ i ∈ Finset.Icc i_lo i_hi,
        |Real.log (tiltedWeight ν q i) - (logWs - α * ((i : ℝ) - s) ^ 2 / 2)| ≤ ε_pt := by
      intro i hi
      have hi_lo_le : s - R ≤ (i : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (Finset.mem_Icc.mp hi).1)
      have hi_hi_le : (i : ℝ) ≤ s + R := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hi).2) (Nat.floor_le (by positivity))
      have hdiff_R : |(i : ℝ) - s| ≤ R := abs_le.mpr ⟨by linarith only [hi_lo_le], by linarith only [hi_hi_le]⟩
      have hi_ge_half : s / 2 ≤ (i : ℝ) := by linarith only [hi_lo_le, hR_le_half_s]
      have hi_ge1 : 1 ≤ i := by
        have : (1 : ℝ) ≤ (i : ℝ) := by linarith only [hi_ge_half, hs_lo, hH_ge8]
        exact_mod_cast this
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi_ge1
      have hfac_lo := log_factorial_ge_stirling_ins hi_ge1
      have hfac_hi := log_factorial_le_robbins hi_ge1
      set u := ((i : ℝ) - s) / s
      have hu_abs : |u| ≤ R / s := by
        dsimp only [u]; rw [abs_div, abs_of_pos hs_pos]
        exact div_le_div_of_nonneg_right hdiff_R hs_pos.le
      have hu_half : |u| ≤ 1 / 2 := hu_abs.trans (by rw [div_le_iff₀ hs_pos]; linarith only [hR_le_half_s])
      have h1u : 1 + u = (i : ℝ) / s := by dsimp only [u]; field_simp [hs_pos.ne']; ring
      have hlog_is : Real.log (i : ℝ) = Real.log s + Real.log (1 + u) := by
        rw [h1u, Real.log_div hi_pos.ne' hs_pos.ne']; ring
      have hlog_u := abs_log_one_add_sub_quad_le hu_half
      have hlog_u_lin : |Real.log (1 + u)| ≤ 2 * |u| := by
        have htri := abs_add_le (Real.log (1 + u) - (u - u ^ 2 / 2)) (u - u ^ 2 / 2)
        rw [show Real.log (1 + u) - (u - u ^ 2 / 2) + (u - u ^ 2 / 2) = Real.log (1 + u) by ring] at htri
        have htri2 := abs_sub u (u ^ 2 / 2)
        rw [abs_of_nonneg (show 0 ≤ u ^ 2 / 2 by positivity)] at htri2
        have hu2 : u ^ 2 / 2 ≤ |u| / 2 := by rw [← sq_abs]; nlinarith only [hu_half, abs_nonneg u]
        have hu3 : |u| ^ 3 ≤ |u| / 2 := by
          have : |u| ^ 3 = |u| * |u| ^ 2 := by ring
          rw [this]; nlinarith only [hu_half, abs_nonneg u, sq_nonneg |u|]
        linarith only [htri, htri2, hlog_u, hu2, hu3]
      -- Expand `log (tiltedWeight ν q i) - (logWs - α * (i - s)^2 / 2)`!
      rw [log_tiltedWeight hν_pos q i]
      have hch_eq : (i.choose 2 : ℝ) = (i : ℝ) * ((i : ℝ) - 1) / 2 := by
        have hnat : 2 * i.choose 2 = i * (i - 1) := by rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self i).two_dvd]
        have hR : 2 * (i.choose 2 : ℝ) = (i : ℝ) * ((i - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub hi_ge1, Nat.cast_one] at hR
        linarith only [hR]
      -- Exact algebra:
      -- `i log ν - (i log i - i + log(2πi)/2) - q i (i - 1)/2 - (logWs - (q + 1/s)(i - s)^2/2)`
      -- `= (i - s) * (log ν - (log s + q s - q/2)) - s * (1 + u) * (log(1 + u) - (u - u^2/2)) - s * u^3 / 2 - (1/2) log(1 + u)`!
      have halg : (i : ℝ) * Real.log ν - ((i : ℝ) * Real.log (i : ℝ) - (i : ℝ) + Real.log (2 * Real.pi * (i : ℝ)) / 2)
            - q * ((i : ℝ) * ((i : ℝ) - 1) / 2) - (logWs - α * ((i : ℝ) - s) ^ 2 / 2)
          = ((i : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))
            - (i : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2))
            + s * u ^ 3 / 2 - Real.log (1 + u) / 2 := by
        dsimp only [logWs, α]
        have hlog2pi : Real.log (2 * Real.pi * (i : ℝ)) = Real.log (2 * Real.pi * s) + Real.log (1 + u) := by
          rw [← Real.log_mul (by positivity) (by rw [h1u]; positivity)]
          congr 1; rw [h1u]; field_simp [hs_pos.ne']
        rw [hlog_is, hlog2pi]
        have hi_eq : (i : ℝ) = s * (1 + u) := by rw [h1u]; field_simp [hs_pos.ne']
        have his_eq : (i : ℝ) - s = s * u := by dsimp only [u]; field_simp [hs_pos.ne']
        rw [his_eq]
        conv_lhs => rw [hi_eq]
        conv_rhs => rw [hi_eq]
        field_simp [hs_pos.ne']
        ring
      -- Bound each of the 5 error terms!
      -- Term 1: `|i - s| * |log ν - (log s + q s - q/2)| ≤ R * 10^{10} * (q / √H + q H / s)`!
      -- Wait: `R * q / √H = H^{3/4} / H^{3/2} = H^{-3/4} ≤ 10^{-2} / √H`, and `R * q H / s = H^{3/4} / s = (H^{-1/4}) * (H / s) ≤ 10^{-2} * (H / s)`!!
      have ht1 : |((i : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))|
          ≤ 10 ^ 8 * (1 / Real.sqrt H + H / s) := by
        rw [abs_mul]
        have hm := mul_le_mul hdiff_R hpart2 (abs_nonneg _) hR_pos.le
        have hRq : R * (q / Real.sqrt H) ≤ (1 / 100 : ℝ) * (1 / Real.sqrt H) := by
          have : R * q ≤ 1 / 100 := by rw [hq_eq, mul_one_div, div_le_iff₀ hH_pos]; linarith only [hR_le_H]
          have hrew : R * (q / Real.sqrt H) = (R * q) * (1 / Real.sqrt H) := by ring
          rw [hrew]; exact mul_le_mul_of_nonneg_right this (by positivity)
        have hRs : R * (q * H / s) ≤ (1 / 100 : ℝ) * (H / s) := by
          have hqH : q * H = 1 := by rw [hq_eq, one_div_mul_cancel hH_pos.ne']
          rw [hqH, mul_one_div]
          have hrew : (1 / 100 : ℝ) * (H / s) = (H / 100) / s := by ring
          rw [hrew]; exact div_le_div_of_nonneg_right hR_le_H hs_pos.le
        have hrew : R * ((10 : ℝ) ^ 10 * (q / Real.sqrt H + q * H / s))
            = (10 : ℝ) ^ 10 * (R * (q / Real.sqrt H) + R * (q * H / s)) := by ring
        linarith only [hm, hrew, hRq, hRs]
      -- Term 2 & 3: `(i + s / 2) * |u|^3 ≤ 2 s * (R / s)^3 = 2 R^3 / s^2 ≤ 2 / √H` (since `R^3 = H^{9/4}` and `s^2 ≥ H^3`)!
      have hR3_s2 : R ^ 3 / s ^ 2 ≤ 1 / Real.sqrt H := by
        have hR3 : R ^ 3 = H ^ (9 / 4 : ℝ) := by
          dsimp only [R]; rw [← Real.rpow_natCast (H ^ (3 / 4 : ℝ)) 3, ← Real.rpow_mul hH_pos.le]; norm_num
        have hs2 : H ^ (3 : ℝ) ≤ s ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) hH32 2
          rw [← Real.rpow_natCast ((1 / q) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)] at h
          have hq1' : (1 / q) = H := rfl
          rw [hq1'] at h
          simpa [show (3 / 2 : ℝ) * 2 = 3 by norm_num] using h
        rw [hR3]
        calc H ^ (9 / 4 : ℝ) / s ^ 2 ≤ H ^ (9 / 4 : ℝ) / H ^ (3 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hs2
          _ = H ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_sub hH_pos]; norm_num
          _ ≤ H ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hH_ge8]) (by norm_num)
          _ = 1 / Real.sqrt H := by rw [Real.rpow_neg hH_pos.le, ← Real.sqrt_eq_rpow, one_div]
      have ht23 : |(i : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2))| + |s * u ^ 3 / 2| ≤ 4 / Real.sqrt H := by
        have hi_le2s : (i : ℝ) ≤ 2 * s := by linarith only [hi_hi_le, hR_le_half_s]
        have hu3_le : |u| ^ 3 ≤ R ^ 3 / s ^ 3 := by
          have := pow_le_pow_left₀ (abs_nonneg u) hu_abs 3
          rwa [div_pow] at this
        have h2 : |(i : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2))| ≤ 2 * R ^ 3 / s ^ 2 := by
          rw [abs_mul, abs_of_pos hi_pos]
          calc (i : ℝ) * |Real.log (1 + u) - (u - u ^ 2 / 2)|
              ≤ (2 * s) * (R ^ 3 / s ^ 3) := mul_le_mul hi_le2s (hlog_u.trans hu3_le) (abs_nonneg _) (by positivity)
            _ = 2 * R ^ 3 / s ^ 2 := by field_simp [hs_pos.ne']
        have h3 : |s * u ^ 3 / 2| ≤ R ^ 3 / s ^ 2 := by
          rw [abs_div, abs_mul, abs_of_pos hs_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
          calc s * |u| ^ 3 / 2 ≤ s * (R ^ 3 / s ^ 3) / 2 := by gcongr
            _ = R ^ 3 / (2 * s ^ 2) := by field_simp [hs_pos.ne']
            _ ≤ R ^ 3 / s ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [sq_pos_of_pos hs_pos])
        have hrew2 : 2 * R ^ 3 / s ^ 2 = 2 * (R ^ 3 / s ^ 2) := by ring
        have hrew4 : 4 / Real.sqrt H = 4 * (1 / Real.sqrt H) := by ring
        linarith only [h2, h3, hR3_s2, hrew2, hrew4, show 0 ≤ 1 / Real.sqrt H by positivity]
      -- Term 4: `|log(1 + u) / 2| ≤ |u| ≤ R / s ≤ H / s`!
      have ht4 : |Real.log (1 + u) / 2| ≤ H / s := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hRs : R / s ≤ H / s := div_le_div_of_nonneg_right (by linarith only [hR_le_H, hH_pos]) hs_pos.le
        linarith only [hlog_u_lin, hu_abs, hRs]
      -- Term 5: Robbins factorial error `|log(i!) - (i log i - i + log(2πi)/2)| ≤ 1 / (12 i) ≤ H / s`!
      have ht5 : |Real.log (i.factorial : ℝ) - ((i : ℝ) * Real.log (i : ℝ) - (i : ℝ) + Real.log (2 * Real.pi * (i : ℝ)) / 2)|
          ≤ H / s := by
        have h1 : 1 / (12 * (i : ℝ)) ≤ H / s := by
          rw [div_le_div_iff₀ (by positivity) hs_pos]
          nlinarith only [hi_ge_half, hH_ge8, hs_pos]
        have hlog2pi_i : Real.log (2 * Real.pi * (i : ℝ)) = Real.log (2 * Real.pi) + Real.log (i : ℝ) :=
          Real.log_mul (by positivity) hi_pos.ne'
        rw [abs_le]
        constructor
        · linarith only [hfac_lo, show 0 ≤ H / s by positivity]
        · linarith only [hfac_hi, hlog2pi_i, h1]
      -- Combine all 5 terms!
      have hdiff_id : (i : ℝ) * Real.log ν - Real.log (i.factorial : ℝ) - q * (i.choose 2 : ℝ)
            - (logWs - α * ((i : ℝ) - s) ^ 2 / 2)
          = (((i : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))
            - (i : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2))
            + s * u ^ 3 / 2 - Real.log (1 + u) / 2)
            - (Real.log (i.factorial : ℝ) - ((i : ℝ) * Real.log (i : ℝ) - (i : ℝ) + Real.log (2 * Real.pi * (i : ℝ)) / 2)) := by
        rw [hch_eq, ← halg]; ring
      rw [hdiff_id]
      have htri := abs_sub (((i : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))
            - (i : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2))
            + s * u ^ 3 / 2 - Real.log (1 + u) / 2)
            (Real.log (i.factorial : ℝ) - ((i : ℝ) * Real.log (i : ℝ) - (i : ℝ) + Real.log (2 * Real.pi * (i : ℝ)) / 2))
      have htri2 := abs_sub (((i : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))
            - (i : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2)) + s * u ^ 3 / 2) (Real.log (1 + u) / 2)
      have htri3 := abs_add_le (((i : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))
            - (i : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2))) (s * u ^ 3 / 2)
      have htri4 := abs_sub (((i : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2)))
            ((i : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2)))
      have hrew4 : 4 / Real.sqrt H = 4 * (1 / Real.sqrt H) := by ring
      dsimp only [ε_pt]
      linarith only [htri, htri2, htri3, htri4, ht1, ht23, ht4, ht5, hrew4,
        show 0 ≤ 1 / Real.sqrt H by positivity, show 0 ≤ H / s by positivity]
    -- Step 3c: Sum over `Icc i_lo i_hi`, compare to `√(2 π / α)` via `sum_exp_neg_sq_gaussian_bounds`, and take `log`!
    set Gsum := ∑ i ∈ Finset.Icc i_lo i_hi, Real.exp (-α * ((i : ℝ) - s) ^ 2 / 2)
    have hZ_pos : 0 < tiltedZ A₀ ν q := tiltedZ_pos A₀ hν_pos q
    have hwin_sum_eq : ∑ i ∈ Finset.Icc i_lo i_hi, tiltedWeight ν q i
        = tiltedZ A₀ ν q * ∑ i ∈ Finset.Icc i_lo i_hi, w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiA : i ≤ A₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hsub_win hi))
      dsimp only [w, tiltedPMF]; simp only [hiA, ↓reduceIte]; field_simp [hZ_pos.ne']
    have hwin_lo : Real.exp (logWs - ε_pt) * Gsum ≤ ∑ i ∈ Finset.Icc i_lo i_hi, tiltedWeight ν q i := by
      dsimp only [Gsum]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Real.exp_add, ← Real.exp_log (tiltedWeight_pos hν_pos q i)]
      apply Real.exp_le_exp.mpr
      linarith only [(abs_le.mp (hpt_win i hi)).1]
    have hwin_hi : ∑ i ∈ Finset.Icc i_lo i_hi, tiltedWeight ν q i ≤ Real.exp (logWs + ε_pt) * Gsum := by
      dsimp only [Gsum]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Real.exp_add, ← Real.exp_log (tiltedWeight_pos hν_pos q i)]
      apply Real.exp_le_exp.mpr
      linarith only [(abs_le.mp (hpt_win i hi)).2]
    have hGsum_bd := sum_exp_neg_sq_gaussian_bounds (s := s) (R := R) hα_pos (by linarith only [hR_ge]) (by linarith only [hR_le_half_s, hs_pos])
    -- Bound `4 * exp(-α R^2 / 2) / (α R) ≤ 1` (since `α R^2 / 2 ≥ √H / 2` and `α R ≥ H^{-1/4}`)!
    have hGtail_le1 : 4 * Real.exp (-α * R ^ 2 / 2) / (α * R) ≤ 1 := by
      have hα_ge_q : q ≤ α := by dsimp only [α]; linarith only [show 0 ≤ 1 / s by positivity]
      have hqR2 : q * R ^ 2 = Real.sqrt H := by
        dsimp only [R]; rw [hq_eq, ← Real.rpow_natCast (H ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hH_pos.le,
          one_div, mul_comm, ← Real.rpow_neg_one H, ← Real.rpow_add hH_pos, Real.sqrt_eq_rpow]
        norm_num
      have harg : Real.sqrt H / 2 ≤ α * R ^ 2 / 2 := by nlinarith only [hα_ge_q, hqR2, sq_nonneg R]
      have hαR_ge : 1 / H ^ (1 / 4 : ℝ) ≤ α * R := by
        have hqR : q * R = 1 / H ^ (1 / 4 : ℝ) := by
          dsimp only [R]
          conv_lhs => rw [hq_eq, one_div, ← Real.rpow_neg_one H, ← Real.rpow_add hH_pos]
          rw [show (-1 : ℝ) + 3 / 4 = -(1 / 4) by norm_num, Real.rpow_neg hH_pos.le, ← one_div]
        rw [← hqR]; exact mul_le_mul_of_nonneg_right hα_ge_q hR_pos.le
      have hexp_le : Real.exp (-α * R ^ 2 / 2) ≤ 24 / (Real.sqrt H / 2) ^ 4 :=
        (Real.exp_le_exp.mpr (by linarith only [harg])).trans (exp_neg_le_div_pow4 (by positivity))
      have h4_eq : (Real.sqrt H / 2) ^ 4 = H ^ 2 / 16 := by
        have hsq : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH_pos.le
        have : (Real.sqrt H / 2) ^ 4 = ((Real.sqrt H) ^ 2) ^ 2 / 16 := by ring
        rw [this, hsq]
      rw [h4_eq] at hexp_le
      calc 4 * Real.exp (-α * R ^ 2 / 2) / (α * R)
          ≤ 4 * (24 / (H ^ 2 / 16)) / (1 / H ^ (1 / 4 : ℝ)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity) hαR_ge
        _ = 1536 * H ^ (1 / 4 : ℝ) / H ^ 2 := by field_simp [hH_pos.ne', (Real.rpow_pos_of_pos hH_pos _).ne']; ring
        _ ≤ 1 := by
            rw [div_le_one (pow_pos hH_pos 2)]
            have hH14_le : H ^ (1 / 4 : ℝ) ≤ H := by
              conv_rhs => rw [← Real.rpow_one H]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hH_ge8]) (by norm_num)
            nlinarith only [hH14_le, hH_ge8, hH_pos]
    have hGsum_err : |Gsum - Real.sqrt (2 * Real.pi / α)| ≤ 7 := by
      dsimp only [Gsum, i_lo, i_hi]; linarith only [hGsum_bd, hGtail_le1]
    -- Compare `Gsum` to `√(2 π H)` (first `√(2 π / α)` to `√(2 π H)`, then `Gsum` to `√(2 π / α)`)!
    have hα_ratio : 1 / α = H / (1 + H / s) := by
      dsimp only [α]; rw [hq_eq]; field_simp [hH_pos.ne', hs_pos.ne']
    have hsq2pi_ge : Real.sqrt H ≤ Real.sqrt (2 * Real.pi / α) := by
      rw [← mul_one_div, hα_ratio, ← mul_div_assoc]
      apply Real.sqrt_le_sqrt
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hHs : H / s ≤ 1 / 200 := by rw [div_le_iff₀ hs_pos]; linarith only [hs_lo, hH_pos]
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hpi, hHs, hH_pos]
    have hGsum_pos : 0 < Gsum := by
      have hlo := (abs_le.mp hGsum_err).1
      linarith only [hlo, hsq2pi_ge, hsqH_ge4]
    have hlog_Gsum : |Real.log Gsum - Real.log (Real.sqrt (2 * Real.pi / α))| ≤ 14 / Real.sqrt H := by
      have hrat : |Gsum / Real.sqrt (2 * Real.pi / α) - 1| ≤ 7 / Real.sqrt H := by
        have hpos_s : 0 < Real.sqrt (2 * Real.pi / α) := by positivity
        rw [show Gsum / Real.sqrt (2 * Real.pi / α) - 1 = (Gsum - Real.sqrt (2 * Real.pi / α)) / Real.sqrt (2 * Real.pi / α) by
          field_simp [hpos_s.ne'], abs_div, abs_of_pos hpos_s]
        exact (div_le_div_of_nonneg_right hGsum_err hpos_s.le).trans (div_le_div_of_nonneg_left (by norm_num) hsqH_pos hsq2pi_ge)
      have hrat_half : |Gsum / Real.sqrt (2 * Real.pi / α) - 1| ≤ 1 / 2 :=
        hrat.trans (by rw [div_le_iff₀ hsqH_pos]; linarith only [hsqH_ge4])
      have hlog_eq : Real.log Gsum - Real.log (Real.sqrt (2 * Real.pi / α))
          = Real.log (Gsum / Real.sqrt (2 * Real.pi / α)) := (Real.log_div hGsum_pos.ne' (by positivity)).symm
      rw [hlog_eq]
      set u := Gsum / Real.sqrt (2 * Real.pi / α) - 1
      have hrew : Gsum / Real.sqrt (2 * Real.pi / α) = 1 + u := by dsimp only [u]; ring
      rw [hrew]
      have h3 := abs_log_one_add_sub_quad_le hrat_half
      have htri := abs_add_le (Real.log (1 + u) - (u - u ^ 2 / 2)) (u - u ^ 2 / 2)
      rw [show Real.log (1 + u) - (u - u ^ 2 / 2) + (u - u ^ 2 / 2) = Real.log (1 + u) by ring] at htri
      have htri2 := abs_sub u (u ^ 2 / 2)
      rw [abs_of_nonneg (show 0 ≤ u ^ 2 / 2 by positivity)] at htri2
      have hu2 : u ^ 2 / 2 ≤ |u| / 2 := by rw [← sq_abs]; nlinarith only [hrat_half, abs_nonneg u]
      have hu3 : |u| ^ 3 ≤ |u| / 2 := by
        have : |u| ^ 3 = |u| * |u| ^ 2 := by ring
        rw [this]; nlinarith only [hrat_half, abs_nonneg u, sq_nonneg |u|]
      have hrew14 : 2 * (7 / Real.sqrt H) = 14 / Real.sqrt H := by ring
      linarith only [htri, htri2, h3, hu2, hu3, hrat, hrew14]
    have hlog_αH : |Real.log (Real.sqrt (2 * Real.pi / α)) - Real.log (2 * Real.pi * H) / 2| ≤ H / s := by
      rw [Real.log_sqrt (by positivity), div_eq_mul_one_div (2 * Real.pi) α, hα_ratio, ← mul_div_assoc,
        Real.log_div (by positivity) (by positivity), sub_div, sub_sub_cancel_left, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h0 : 0 ≤ Real.log (1 + H / s) := Real.log_nonneg (by linarith only [show 0 ≤ H / s by positivity])
      rw [abs_of_nonneg h0]
      have hle := Real.log_le_sub_one_of_pos (show 0 < 1 + H / s by positivity)
      linarith only [hle, show 0 ≤ H / s by positivity]
    -- Compare `log (∑_{win} tiltedWeight)` to `log Z` via `hwin_mass_ge`!
    have hH34_ge : (2 : ℝ) * 10 ^ 9 ≤ H ^ (3 / 4 : ℝ) := by
      have h1 : ((10 : ℝ) ^ 14) ^ (3 / 4 : ℝ) ≤ H ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hH_ge14 (by norm_num)
      have h2 : (2 : ℝ) * 10 ^ 9 ≤ ((10 : ℝ) ^ 14) ^ (3 / 4 : ℝ) := by
        have hpow : (((2 : ℝ) * 10 ^ 9) ^ 4 : ℝ) ≤ ((10 : ℝ) ^ 14) ^ 3 := by norm_num
        have h4 : (2 : ℝ) * 10 ^ 9 = (((2 : ℝ) * 10 ^ 9) ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) * 10 ^ 9) 4, ← Real.rpow_mul (by positivity)]; norm_num
        have h3 : ((10 : ℝ) ^ 14) ^ (3 / 4 : ℝ) = (((10 : ℝ) ^ 14) ^ 3) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast ((10 : ℝ) ^ 14) 3, ← Real.rpow_mul (by positivity)]; norm_num
        rw [h4, h3]
        exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      linarith only [h1, h2]
    have hmass_le1 : ∑ i ∈ Finset.Icc i_lo i_hi, w i ≤ 1 := by
      rw [← hw_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub_win fun _ _ _ => hw_nn _
    have hmass_ge_half : 1 / 2 ≤ ∑ i ∈ Finset.Icc i_lo i_hi, w i := by
      have : 10 ^ 9 / H ^ (3 / 4 : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ (Real.rpow_pos_of_pos hH_pos _)]; linarith only [hH34_ge]
      linarith only [hwin_mass_ge, this]
    have hlog_mass : |Real.log (∑ i ∈ Finset.Icc i_lo i_hi, w i)| ≤ 2 * (10 : ℝ) ^ 9 / Real.sqrt H := by
      set m := ∑ i ∈ Finset.Icc i_lo i_hi, w i
      have hm_pos : 0 < m := by linarith only [hmass_ge_half]
      have hlog_np : Real.log m ≤ 0 := Real.log_nonpos hm_pos.le hmass_le1
      rw [abs_of_nonpos hlog_np]
      have h1m_le : 1 - m ≤ 10 ^ 9 / H ^ (3 / 4 : ℝ) := by linarith only [hwin_mass_ge]
      have h1m_half : 1 - m ≤ 1 / 2 := by linarith only [hmass_ge_half]
      have h1m_nn : 0 ≤ 1 - m := by linarith only [hmass_le1]
      have hlo := le_log_one_sub_quad h1m_nn h1m_half
      rw [show 1 - (1 - m) = m by ring] at hlo
      have hsq : (1 - m) ^ 2 ≤ 1 - m := by nlinarith only [h1m_nn, h1m_half]
      have hH34_ge_sq : Real.sqrt H ≤ H ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hH_ge8]) (by norm_num)
      have hdiv_le : 10 ^ 9 / H ^ (3 / 4 : ℝ) ≤ 10 ^ 9 / Real.sqrt H :=
        div_le_div_of_nonneg_left (by positivity) hsqH_pos hH34_ge_sq
      have hrew2 : 2 * ((10 : ℝ) ^ 9 / Real.sqrt H) = 2 * (10 : ℝ) ^ 9 / Real.sqrt H := by ring
      linarith only [hlo, hsq, h1m_le, hdiv_le, hrew2]
    -- Combine `hwin_lo`, `hwin_hi`, `hwin_sum_eq`, `hlog_Gsum`, `hlog_αH`, `hlog_mass`!
    have hwin_pos : 0 < ∑ i ∈ Finset.Icc i_lo i_hi, tiltedWeight ν q i := by
      rw [hwin_sum_eq]; exact mul_pos hZ_pos (by linarith only [hmass_ge_half])
    have hlog_win_lo : logWs - ε_pt + Real.log Gsum ≤ Real.log (∑ i ∈ Finset.Icc i_lo i_hi, tiltedWeight ν q i) := by
      have h := Real.log_le_log (by positivity) hwin_lo
      rwa [Real.log_mul (Real.exp_pos _).ne' hGsum_pos.ne', Real.log_exp] at h
    have hlog_win_hi : Real.log (∑ i ∈ Finset.Icc i_lo i_hi, tiltedWeight ν q i) ≤ logWs + ε_pt + Real.log Gsum := by
      have h := Real.log_le_log hwin_pos hwin_hi
      rwa [Real.log_mul (Real.exp_pos _).ne' hGsum_pos.ne', Real.log_exp] at h
    have hlog_Z_eq : Real.log (∑ i ∈ Finset.Icc i_lo i_hi, tiltedWeight ν q i)
        = Real.log (tiltedZ A₀ ν q) + Real.log (∑ i ∈ Finset.Icc i_lo i_hi, w i) := by
      rw [hwin_sum_eq, Real.log_mul hZ_pos.ne' (by linarith only [hmass_ge_half] : (∑ i ∈ Finset.Icc i_lo i_hi, w i) ≠ 0)]
    have hε_eq : ε_pt = 2 * (10 : ℝ) ^ 9 * (1 / Real.sqrt H + H / s) := rfl
    have hrewG : 14 / Real.sqrt H = 14 * (1 / Real.sqrt H) := by ring
    have hrewM : 2 * (10 : ℝ) ^ 9 / Real.sqrt H = 2 * (10 : ℝ) ^ 9 * (1 / Real.sqrt H) := by ring
    rw [abs_le]
    constructor
    · linarith only [hlog_win_lo, hlog_Z_eq, hε_eq, hrewG, hrewM, (abs_le.mp hlog_Gsum).1, (abs_le.mp hlog_αH).1, (abs_le.mp hlog_mass).2,
        show 0 ≤ 1 / Real.sqrt H by positivity, show 0 ≤ H / s by positivity]
    · linarith only [hlog_win_hi, hlog_Z_eq, hε_eq, hrewG, hrewM, (abs_le.mp hlog_Gsum).2, (abs_le.mp hlog_αH).2, (abs_le.mp hlog_mass).1,
        show 0 ≤ 1 / Real.sqrt H by positivity, show 0 ≤ H / s by positivity]
  exact ⟨hpart1, hpart2, hpart3⟩

set_option maxHeartbeats 1000000 in
/-- **Asymptotic Matching `k * π_u = (1 + o(1)) * T_u` on Central `k` (`Lemma 12.1` Part 1):**
For `L ≥ 10^6`, `max(10^14, 100 * log L) ≤ H ≤ L / 2`, `100 * L^4 ≤ n`,
central `k` with `|n / k - s₀| ≤ L^{-1/3} / 2`, and `u ∈ {a - 2, a - 1, a}`:
`|Real.log ((k : ℝ) * v3PiExtrap (a - 2) q (n / k) u / v3TProxy n p u)| ≤ 10^11 * (1 / √H + L^{-1/3})`. -/
theorem v3PiExtrap_asymp_TProxy {n k u : ℕ} {p : ℝ}
    (hL : 10 ^ 6 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 14 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hu : u ∈ ({v3ACut n p - 2, v3ACut n p - 1, v3ACut n p} : Finset ℕ)) :
    let L := v3L n
    let H := v3H p
    let q := v3q p
    let a := v3ACut n p
    |Real.log ((k : ℝ) * v3PiExtrap (a - 2) q ((n : ℝ) / (k : ℝ)) u / v3TProxy n p u)|
      ≤ (10 : ℝ) ^ 11 * (1 / Real.sqrt H + L ^ (-(1 / 3 : ℝ))) := by
  intro L H q a
  have hH_ge14 : (10 : ℝ) ^ 14 ≤ H := le_trans (le_max_left _ _) hH_lo
  have hH_geL : 100 * Real.log L ≤ H := le_trans (le_max_right _ _) hH_lo
  have hL_pos : 0 < L := by dsimp only [L]; linarith only [hL]
  have hH_pos : 0 < H := v3H_pos hp0 (by linarith only [hp1])
  have hq_pos : 0 < q := v3q_pos hp0 (by linarith only [hp1])
  have hq_eq : q = 1 / H := by dsimp only [H, q, v3H]; rw [one_div_one_div]
  have hq1 : q ≤ 1 / (10 : ℝ) ^ 14 := by rw [hq_eq, div_le_div_iff₀ hH_pos (by positivity)]; linarith only [hH_ge14]
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hL_n
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  have hloc := v3ACut_location_bounds (by linarith only [hL]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos]) hL_n
  have hs_bds := v3S0_and_v3D_bounds (by linarith only [hL]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos])
  set s₀ := v3S0 n p
  set s := (n : ℝ) / (k : ℝ)
  have hlogL_le : Real.log L ≤ L / 100 := by
    have h2 : L / 1000 > 0 := by positivity
    have h3 : Real.log L = Real.log (L / 1000) + Real.log 1000 := by
      rw [← Real.log_mul h2.ne' (by norm_num)]; congr 1; ring
    have h4 : Real.log (L / 1000) ≤ L / 1000 := by linarith only [Real.log_le_sub_one_of_pos h2]
    have h5 : Real.log 1000 ≤ 7 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h7]
      calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
        _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
    linarith only [h3, h4, h5, hL]
  have hs₀_lo : H * L ≤ s₀ := by nlinarith only [hs_bds.1, hlogL_le, hL, hH_pos]
  have hs₀_hi : s₀ ≤ 2 * H * L := hs_bds.2.1
  have ha_lo : s₀ + 2 * H - 4 ≤ (a : ℝ) := hloc.1.1
  have ha_hi : (a : ℝ) ≤ s₀ + 2 * H + 4 := hloc.1.2
  have ha_ge10 : 10 ≤ a := by
    have : (10 : ℝ) ≤ (a : ℝ) := by nlinarith only [ha_lo, hs₀_lo, hL, hH_ge14]
    exact_mod_cast this
  have hL_neg13 : L ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL]) (by norm_num)
  have hs_band1 : |s - s₀| ≤ 1 / 2 := hk_band.trans (by linarith only [hL_neg13])
  have hs_lo_s₀ : s₀ - 1 / 2 ≤ s := by linarith only [(abs_le.mp hs_band1).1]
  have hs_hi_s₀ : s ≤ s₀ + 1 / 2 := by linarith only [(abs_le.mp hs_band1).2]
  have hs_ge_half : (1 / 2 : ℝ) * (H * L) ≤ s := by nlinarith only [hs_lo_s₀, hs₀_lo, hL, hH_ge14]
  have hs_pos : 0 < s := by linarith only [hs_ge_half, mul_pos hH_pos hL_pos]
  have hs₀_pos : 0 < s₀ := by linarith only [hs₀_lo, mul_pos hH_pos hL_pos]
  -- Check hypotheses of `tiltedSaddle_logNu_and_Z_asymp` for `A₀ = a - 2`:
  have hA_ge1 : 1 ≤ a - 2 := by omega
  have hA_cast : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ a)]; norm_num
  have hinvq : 1 / q = H := by rw [hq_eq, one_div_one_div]
  have hs_lo200 : 200 * (1 / q) ≤ s := by rw [hinvq]; nlinarith only [hs_ge_half, hL, hH_pos]
  have hH32 : (1 / q) ^ (3 / 2 : ℝ) ≤ s := by
    rw [hinvq]
    have hsq : Real.sqrt H ≤ L / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have h1 : H ≤ L / 2 := hH_hi
      nlinarith only [h1, hL]
    have hpow : H ^ (3 / 2 : ℝ) = H * Real.sqrt H := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hH_pos, Real.rpow_one]
    rw [hpow]; nlinarith only [hsq, hs_ge_half, hH_pos]
  have hA_lo : s + 1 / q ≤ ((a - 2 : ℕ) : ℝ) := by rw [hinvq, hA_cast]; linarith only [ha_lo, hs_hi_s₀, hH_ge14]
  have hA_hi : ((a - 2 : ℕ) : ℝ) ≤ s + 3 * (1 / q) := by rw [hinvq, hA_cast]; linarith only [ha_hi, hs_lo_s₀, hH_ge14]
  have hasymp := tiltedSaddle_logNu_and_Z_asymp hA_ge1 hq_pos hq1 hs_lo200 hH32 hA_lo hA_hi
  rw [hinvq] at hasymp
  set ν := v3SaddleNu (a - 2) q s
  have hν_pos : 0 < ν := (v3SaddleNu_spec hA_ge1 q hs_pos (by rw [hinvq] at hA_lo; linarith only [hA_lo, hH_pos])).1
  have hZ_pos : 0 < tiltedZ (a - 2) ν q := tiltedZ_pos (a - 2) hν_pos q
  have hlogNu_bd := hasymp.2.1
  have hlogZ_bd := hasymp.2.2
  -- Locate `u ∈ {a - 2, a - 1, a}`: `2 H - 7 ≤ u - s ≤ 2 H + 5`!
  have hu_ge1 : 1 ≤ u := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_ge1
  have hu_diff_s : |(u : ℝ) - s| ≤ 3 * H := by
    have hu_lo : (a : ℝ) - 2 ≤ (u : ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rw [Nat.cast_sub (by omega : 2 ≤ a)]; norm_num
      · rw [Nat.cast_sub (by omega : 1 ≤ a)]; norm_num; linarith
      · linarith
    have hu_hi : (u : ℝ) ≤ (a : ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact_mod_cast (by omega : _ ≤ a)
    rw [abs_le]; constructor <;> linarith only [hu_lo, hu_hi, ha_lo, ha_hi, hs_lo_s₀, hs_hi_s₀, hH_ge14]
  have hu_ge_s : s ≤ (u : ℝ) := by
    have hu_lo : (a : ℝ) - 2 ≤ (u : ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rw [Nat.cast_sub (by omega : 2 ≤ a)]; norm_num
      · rw [Nat.cast_sub (by omega : 1 ≤ a)]; norm_num; linarith
      · linarith
    linarith only [hu_lo, ha_lo, hs_hi_s₀, hH_ge14]
  -- Expand `log (k * v3PiExtrap (a - 2) q s u / v3TProxy n p u)`!
  have hT_pos : 0 < v3TProxy n p u := by unfold v3TProxy; positivity
  have hpi_pos : 0 < v3PiExtrap (a - 2) q s u := div_pos (tiltedWeight_pos hν_pos q u) hZ_pos
  have hlog_lhs : Real.log ((k : ℝ) * v3PiExtrap (a - 2) q s u / v3TProxy n p u)
      = Real.log (s₀ / s)
        + (Real.log (tiltedWeight ν q u) - (s * Real.log ν - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2)
            - q * s * (s - 1) / 2) + (q + 1 / s) * ((u : ℝ) - s) ^ 2 / 2)
        - (Real.log (tiltedZ (a - 2) ν q) - (s * Real.log ν - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2)
            - q * s * (s - 1) / 2 + Real.log (2 * Real.pi * H) / 2))
        + (((u : ℝ) - s₀) ^ 2 / 2 * (1 / H + 1 / s₀) - ((u : ℝ) - s) ^ 2 / 2 * (q + 1 / s)) := by
    unfold v3PiExtrap v3TProxy
    have hk_eq : (k : ℝ) = (n : ℝ) / s := by dsimp only [s]; field_simp [hk_pos.ne', hn_pos.ne']
    rw [Real.log_div (mul_pos hk_pos (div_pos (tiltedWeight_pos hν_pos q u) hZ_pos)).ne' (by positivity),
      Real.log_mul hk_pos.ne' (div_pos (tiltedWeight_pos hν_pos q u) hZ_pos).ne',
      Real.log_div (tiltedWeight_pos hν_pos q u).ne' hZ_pos.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_div hn_pos.ne' (by positivity),
      Real.log_mul hs₀_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.log_sqrt (by positivity), Real.log_exp, hk_eq,
      Real.log_div hn_pos.ne' hs_pos.ne', Real.log_div hs₀_pos.ne' hs_pos.ne']
    ring
  -- Bound each of the 4 terms!
  have hHs_le : H / s ≤ 2 / L := by
    rw [div_le_div_iff₀ hs_pos hL_pos]; nlinarith only [hs_ge_half, hH_pos, hL_pos]
  have hinvL_le : 1 / L ≤ L ^ (-(1 / 3 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one L]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL]) (by norm_num)
  -- Term A: `|log (s₀ / s)| ≤ 1 / L`!
  have htermA : |Real.log (s₀ / s)| ≤ L ^ (-(1 / 3 : ℝ)) := by
    have hrat : |s₀ / s - 1| ≤ 1 / (2 * s) := by
      rw [show s₀ / s - 1 = (s₀ - s) / s by field_simp [hs_pos.ne'], abs_div, abs_of_pos hs_pos, abs_sub_comm]
      exact (div_le_div_of_nonneg_right hs_band1 hs_pos.le).trans (by ring_nf; exact le_rfl)
    have hhalf : |s₀ / s - 1| ≤ 1 / 2 := hrat.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith only [hs_ge_half, hL, hH_ge14])
    set t := s₀ / s - 1
    have hrew : s₀ / s = 1 + t := by dsimp only [t]; ring
    rw [hrew]
    have h3 := abs_log_one_add_sub_quad_le hhalf
    have htri := abs_add_le (Real.log (1 + t) - (t - t ^ 2 / 2)) (t - t ^ 2 / 2)
    rw [show Real.log (1 + t) - (t - t ^ 2 / 2) + (t - t ^ 2 / 2) = Real.log (1 + t) by ring] at htri
    have htri2 := abs_sub t (t ^ 2 / 2)
    rw [abs_of_nonneg (show 0 ≤ t ^ 2 / 2 by positivity)] at htri2
    have ht2 : t ^ 2 / 2 ≤ |t| / 2 := by rw [← sq_abs]; nlinarith only [hhalf, abs_nonneg t]
    have ht3 : |t| ^ 3 ≤ |t| / 2 := by
      have : |t| ^ 3 = |t| * |t| ^ 2 := by ring
      rw [this]; nlinarith only [hhalf, abs_nonneg t, sq_nonneg |t|]
    have h1s : 1 / s ≤ 1 / L := div_le_div_of_nonneg_left zero_le_one hL_pos (by nlinarith only [hs_ge_half, hH_ge14, hL_pos])
    have h2s : 2 * (1 / (2 * s)) = 1 / s := by field_simp [hs_pos.ne']
    linarith only [htri, htri2, h3, ht2, ht3, hrat, h2s, h1s, hinvL_le]
  -- Term B: Stirling + `hlogNu_bd` at `u`!
  have htermB : |Real.log (tiltedWeight ν q u) - (s * Real.log ν - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2)
        - q * s * (s - 1) / 2) + (q + 1 / s) * ((u : ℝ) - s) ^ 2 / 2|
      ≤ 5 * (10 : ℝ) ^ 10 * (1 / Real.sqrt H + L ^ (-(1 / 3 : ℝ))) := by
    have hfac_lo := log_factorial_ge_stirling_ins hu_ge1
    have hfac_hi := log_factorial_le_robbins hu_ge1
    set z := ((u : ℝ) - s) / s
    have hz_abs : |z| ≤ 3 * H / s := by
      dsimp only [z]; rw [abs_div, abs_of_pos hs_pos]
      exact div_le_div_of_nonneg_right hu_diff_s hs_pos.le
    have hz_half : |z| ≤ 1 / 2 := hz_abs.trans (by rw [div_le_iff₀ hs_pos]; nlinarith only [hs_ge_half, hL, hH_pos])
    have h1z : 1 + z = (u : ℝ) / s := by dsimp only [z]; field_simp [hs_pos.ne']; ring
    have hlog_us : Real.log (u : ℝ) = Real.log s + Real.log (1 + z) := by
      rw [h1z, Real.log_div hu_pos.ne' hs_pos.ne']; ring
    have hlog_z := abs_log_one_add_sub_quad_le hz_half
    have hlog_z_lin : |Real.log (1 + z)| ≤ 2 * |z| := by
      have htri := abs_add_le (Real.log (1 + z) - (z - z ^ 2 / 2)) (z - z ^ 2 / 2)
      rw [show Real.log (1 + z) - (z - z ^ 2 / 2) + (z - z ^ 2 / 2) = Real.log (1 + z) by ring] at htri
      have htri2 := abs_sub z (z ^ 2 / 2)
      rw [abs_of_nonneg (show 0 ≤ z ^ 2 / 2 by positivity)] at htri2
      have hz2 : z ^ 2 / 2 ≤ |z| / 2 := by rw [← sq_abs]; nlinarith only [hz_half, abs_nonneg z]
      have hz3 : |z| ^ 3 ≤ |z| / 2 := by
        have : |z| ^ 3 = |z| * |z| ^ 2 := by ring
        rw [this]; nlinarith only [hz_half, abs_nonneg z, sq_nonneg |z|]
      linarith only [htri, htri2, hlog_z, hz2, hz3]
    rw [log_tiltedWeight hν_pos q u]
    have hch_eq : (u.choose 2 : ℝ) = (u : ℝ) * ((u : ℝ) - 1) / 2 := by
      have hnat : 2 * u.choose 2 = u * (u - 1) := by rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self u).two_dvd]
      have hR : 2 * (u.choose 2 : ℝ) = (u : ℝ) * ((u - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hu_ge1, Nat.cast_one] at hR
      linarith only [hR]
    have halg : (u : ℝ) * Real.log ν - ((u : ℝ) * Real.log (u : ℝ) - (u : ℝ) + Real.log (2 * Real.pi * (u : ℝ)) / 2)
          - q * ((u : ℝ) * ((u : ℝ) - 1) / 2)
          - (s * Real.log ν - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2) - q * s * (s - 1) / 2)
          + (q + 1 / s) * ((u : ℝ) - s) ^ 2 / 2
        = ((u : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))
          - (u : ℝ) * (Real.log (1 + z) - (z - z ^ 2 / 2))
          + s * z ^ 3 / 2 - Real.log (1 + z) / 2 := by
      have hlog2pi : Real.log (2 * Real.pi * (u : ℝ)) = Real.log (2 * Real.pi * s) + Real.log (1 + z) := by
        rw [← Real.log_mul (by positivity) (by rw [h1z]; positivity)]
        congr 1; rw [h1z]; field_simp [hs_pos.ne']
      rw [hlog_us, hlog2pi]
      have hu_eq : (u : ℝ) = s * (1 + z) := by rw [h1z]; field_simp [hs_pos.ne']
      have hus_eq : (u : ℝ) - s = s * z := by dsimp only [z]; field_simp [hs_pos.ne']
      rw [hus_eq]
      conv_lhs => rw [hu_eq]
      conv_rhs => rw [hu_eq]
      field_simp [hs_pos.ne']; ring
    -- Bound the 5 pieces:
    -- 1. `|u - s| * |log ν - (log s + q s - q/2)| ≤ 3 H * 10^{10} * (q / √H + q H / s) = 3 * 10^{10} * (1 / √H + H / s)`!
    have hp1' : |((u : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))|
        ≤ 3 * (10 : ℝ) ^ 10 * (1 / Real.sqrt H + 2 * L ^ (-(1 / 3 : ℝ))) := by
      rw [abs_mul]
      have hm := mul_le_mul hu_diff_s hlogNu_bd (abs_nonneg _) (by positivity)
      have hrew : 3 * H * ((10 : ℝ) ^ 10 * (q / Real.sqrt H + q * H / s))
          = 3 * (10 : ℝ) ^ 10 * (1 / Real.sqrt H + H / s) := by
        rw [hq_eq]; field_simp [hH_pos.ne', hs_pos.ne', hsqH_pos.ne']
      have h2L : H / s ≤ 2 * L ^ (-(1 / 3 : ℝ)) := by
        have : 2 / L = 2 * (1 / L) := by ring
        linarith only [hHs_le, hinvL_le, this]
      linarith only [hm, hrew, h2L]
    -- 2 & 3. `(u + s / 2) * |z|^3 ≤ 2 s * (3 H / s)^3 = 54 H^3 / s^2 ≤ 54 * (H / s) * (H / L)^2`? Wait: `H^3 / s^2 = H^3 / (H^2 L^2 / 4) = 4 H / L^2 ≤ 2 / L` (since `H ≤ L / 2`)!!
    have hp23 : |(u : ℝ) * (Real.log (1 + z) - (z - z ^ 2 / 2))| + |s * z ^ 3 / 2| ≤ 1000 * L ^ (-(1 / 3 : ℝ)) := by
      have hu_le2s : (u : ℝ) ≤ 2 * s := by
        have := (abs_le.mp hu_diff_s).2
        nlinarith only [this, hs_ge_half, hL, hH_pos]
      have hz3 : |z| ^ 3 ≤ 27 * H ^ 3 / s ^ 3 := by
        have := pow_le_pow_left₀ (abs_nonneg z) hz_abs 3
        rw [div_pow, mul_pow] at this; norm_num at this; exact this
      have hH3_s2 : H ^ 3 / s ^ 2 ≤ 2 / L := by
        have hs2 : H ^ 2 * L ^ 2 / 4 ≤ s ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hs_ge_half 2
          linarith only [this, show ((1 / 2 : ℝ) * (H * L)) ^ 2 = H ^ 2 * L ^ 2 / 4 by ring]
        calc H ^ 3 / s ^ 2 ≤ H ^ 3 / (H ^ 2 * L ^ 2 / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hs2
          _ = 4 * H / L ^ 2 := by field_simp [hH_pos.ne', hL_pos.ne']
          _ ≤ 2 / L := by rw [div_le_div_iff₀ (pow_pos hL_pos 2) hL_pos]; nlinarith only [hH_hi, hL_pos]
      have h2 : |(u : ℝ) * (Real.log (1 + z) - (z - z ^ 2 / 2))| ≤ 54 * H ^ 3 / s ^ 2 := by
        rw [abs_mul, abs_of_pos hu_pos]
        calc (u : ℝ) * |Real.log (1 + z) - (z - z ^ 2 / 2)|
            ≤ (2 * s) * (27 * H ^ 3 / s ^ 3) := mul_le_mul hu_le2s (hlog_z.trans hz3) (abs_nonneg _) (by positivity)
          _ = 54 * H ^ 3 / s ^ 2 := by field_simp [hs_pos.ne']; ring
      have h3 : |s * z ^ 3 / 2| ≤ 27 * H ^ 3 / s ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos hs_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
        calc s * |z| ^ 3 / 2 ≤ s * (27 * H ^ 3 / s ^ 3) / 2 := by gcongr
          _ = 27 * H ^ 3 / (2 * s ^ 2) := by field_simp [hs_pos.ne']
          _ ≤ 27 * H ^ 3 / s ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [sq_pos_of_pos hs_pos])
      have hrew54 : 54 * H ^ 3 / s ^ 2 = 54 * (H ^ 3 / s ^ 2) := by ring
      have hrew27 : 27 * H ^ 3 / s ^ 2 = 27 * (H ^ 3 / s ^ 2) := by ring
      have hrew2L : 2 / L = 2 * (1 / L) := by ring
      linarith only [h2, h3, hrew54, hrew27, hrew2L, hH3_s2, hinvL_le, show (0 : ℝ) ≤ 1 / L by positivity]
    -- 4 & 5. `|log(1 + z) / 2| ≤ 6 / L` and Robbins error `≤ 1 / L`!
    have hp4 : |Real.log (1 + z) / 2| ≤ 6 * L ^ (-(1 / 3 : ℝ)) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hrew3 : 3 * H / s = 3 * (H / s) := by ring
      have hrew2L : 2 / L = 2 * (1 / L) := by ring
      linarith only [hlog_z_lin, hz_abs, hrew3, hrew2L, hHs_le, hinvL_le]
    have hp5 : |Real.log (u.factorial : ℝ) - ((u : ℝ) * Real.log (u : ℝ) - (u : ℝ) + Real.log (2 * Real.pi * (u : ℝ)) / 2)|
        ≤ L ^ (-(1 / 3 : ℝ)) := by
      have h1 : 1 / (12 * (u : ℝ)) ≤ 1 / L := div_le_div_of_nonneg_left zero_le_one hL_pos (by nlinarith only [hu_ge_s, hs_ge_half, hH_ge14, hL_pos])
      have hlog2pi_u : Real.log (2 * Real.pi * (u : ℝ)) = Real.log (2 * Real.pi) + Real.log (u : ℝ) :=
        Real.log_mul (by positivity) hu_pos.ne'
      rw [abs_le]
      constructor
      · linarith only [hfac_lo, show 0 ≤ L ^ (-(1 / 3 : ℝ)) by positivity]
      · linarith only [hfac_hi, hlog2pi_u, h1, hinvL_le]
    have hdiff_id : (u : ℝ) * Real.log ν - Real.log (u.factorial : ℝ) - q * (u.choose 2 : ℝ)
          - (s * Real.log ν - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2) - q * s * (s - 1) / 2)
          + (q + 1 / s) * ((u : ℝ) - s) ^ 2 / 2
        = (((u : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))
          - (u : ℝ) * (Real.log (1 + z) - (z - z ^ 2 / 2))
          + s * z ^ 3 / 2 - Real.log (1 + z) / 2)
          - (Real.log (u.factorial : ℝ) - ((u : ℝ) * Real.log (u : ℝ) - (u : ℝ) + Real.log (2 * Real.pi * (u : ℝ)) / 2)) := by
      rw [hch_eq, ← halg]; ring
    -- Wait: `3 * 10^10 * 2 = 6 * 10^10 > 5 * 10^10`! Let's check: `hpart2` had `10^10 * (q/√H + q H / s)`, times `3 H` is `3 * 10^10 / √H + 6 * 10^10 / L`!
    -- Even better: `H / s ≤ 2 / L ≤ 2 / 10^4 * L^{-1/3}` (since `L^{-2/3} ≤ 10^{-4}` for `L ≥ 10^6`!!)!
    have hHs_tiny : H / s ≤ (1 / 1000 : ℝ) * L ^ (-(1 / 3 : ℝ)) := by
      have hL23 : (2000 : ℝ) * L ^ (-(1 : ℝ)) ≤ L ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg hL_pos.le, Real.rpow_neg hL_pos.le, Real.rpow_one,
          mul_inv_le_iff₀ hL_pos, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
        have h1 : (2000 : ℝ) ≤ L ^ (2 / 3 : ℝ) := by
          have ha : ((10 : ℝ) ^ 6) ^ (2 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hL (by norm_num)
          have hb : ((10 : ℝ) ^ 6) ^ (2 / 3 : ℝ) = 10 ^ 4 := by
            rw [← Real.rpow_natCast (10 : ℝ) 6, ← Real.rpow_mul (by positivity)]; norm_num
          linarith only [ha, hb]
        have hmul : L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) = L := by rw [← Real.rpow_add hL_pos]; norm_num
        nlinarith only [h1, hmul, Real.rpow_pos_of_pos hL_pos (1 / 3 : ℝ)]
      have h2L : 2 / L = 2 * L ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      linarith only [hHs_le, h2L, hL23]
    have hp1'' : |((u : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))|
        ≤ 3 * (10 : ℝ) ^ 10 * (1 / Real.sqrt H + L ^ (-(1 / 3 : ℝ))) := by
      rw [abs_mul]
      have hm := mul_le_mul hu_diff_s hlogNu_bd (abs_nonneg _) (by positivity)
      have hrew : 3 * H * ((10 : ℝ) ^ 10 * (q / Real.sqrt H + q * H / s))
          = 3 * (10 : ℝ) ^ 10 * (1 / Real.sqrt H + H / s) := by
        rw [hq_eq]; field_simp [hH_pos.ne', hs_pos.ne', hsqH_pos.ne']
      linarith only [hm, hrew, hHs_tiny, show 0 ≤ L ^ (-(1 / 3 : ℝ)) by positivity]
    rw [hdiff_id]
    have htri := abs_sub (((u : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))
          - (u : ℝ) * (Real.log (1 + z) - (z - z ^ 2 / 2))
          + s * z ^ 3 / 2 - Real.log (1 + z) / 2)
          (Real.log (u.factorial : ℝ) - ((u : ℝ) * Real.log (u : ℝ) - (u : ℝ) + Real.log (2 * Real.pi * (u : ℝ)) / 2))
    have htri2 := abs_sub (((u : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))
          - (u : ℝ) * (Real.log (1 + z) - (z - z ^ 2 / 2)) + s * z ^ 3 / 2) (Real.log (1 + z) / 2)
    have htri3 := abs_add_le (((u : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))
          - (u : ℝ) * (Real.log (1 + z) - (z - z ^ 2 / 2))) (s * z ^ 3 / 2)
    have htri4 := abs_sub (((u : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2)))
          ((u : ℝ) * (Real.log (1 + z) - (z - z ^ 2 / 2)))
    linarith only [htri, htri2, htri3, htri4, hp1'', hp23, hp4, hp5,
      show 0 ≤ 1 / Real.sqrt H by positivity, show 0 ≤ L ^ (-(1 / 3 : ℝ)) by positivity]
  -- Term C: `hlogZ_bd` gives `≤ 10^10 * (1 / √H + H / s) ≤ 2 * 10^10 * (1 / √H + L^{-1/3})`!
  have htermC : |Real.log (tiltedZ (a - 2) ν q) - (s * Real.log ν - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2)
        - q * s * (s - 1) / 2 + Real.log (2 * Real.pi * H) / 2)|
      ≤ 2 * (10 : ℝ) ^ 10 * (1 / Real.sqrt H + L ^ (-(1 / 3 : ℝ))) := by
    have h2L : H / s ≤ 2 * L ^ (-(1 / 3 : ℝ)) := by
      have : 2 / L = 2 * (1 / L) := by ring
      linarith only [hHs_le, hinvL_le, this]
    linarith only [hlogZ_bd, h2L, show 0 ≤ 1 / Real.sqrt H by positivity, show 0 ≤ L ^ (-(1 / 3 : ℝ)) by positivity]
  -- Term D: `|((u - s₀)^2 / 2 * (1/H + 1/s₀) - (u - s)^2 / 2 * (q + 1/s))| ≤ 10 * L^{-1/3}`!
  have htermD : |((u : ℝ) - s₀) ^ 2 / 2 * (1 / H + 1 / s₀) - ((u : ℝ) - s) ^ 2 / 2 * (q + 1 / s)|
      ≤ 10 * L ^ (-(1 / 3 : ℝ)) := by
    rw [hq_eq]
    have hsplit : ((u : ℝ) - s₀) ^ 2 / 2 * (1 / H + 1 / s₀) - ((u : ℝ) - s) ^ 2 / 2 * (1 / H + 1 / s)
        = (s - s₀) * (2 * (u : ℝ) - s - s₀) / 2 * (1 / H + 1 / s₀)
          + ((u : ℝ) - s) ^ 2 / 2 * ((s - s₀) / (s * s₀)) := by
      field_simp [hH_pos.ne', hs_pos.ne', hs₀_pos.ne']; ring
    rw [hsplit]
    have htri := abs_add_le ((s - s₀) * (2 * (u : ℝ) - s - s₀) / 2 * (1 / H + 1 / s₀))
      (((u : ℝ) - s) ^ 2 / 2 * ((s - s₀) / (s * s₀)))
    have h1 : |(s - s₀) * (2 * (u : ℝ) - s - s₀) / 2 * (1 / H + 1 / s₀)| ≤ 8 * L ^ (-(1 / 3 : ℝ)) := by
      have h2u : |2 * (u : ℝ) - s - s₀| ≤ 7 * H := by
        have hrew : 2 * (u : ℝ) - s - s₀ = 2 * ((u : ℝ) - s) + (s - s₀) := by ring
        rw [hrew]
        have ht := abs_add_le (2 * ((u : ℝ) - s)) (s - s₀)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
        linarith only [ht, hu_diff_s, hs_band1, hH_ge14]
      have hinv : 1 / H + 1 / s₀ ≤ 2 / H := by
        have hle : 1 / s₀ ≤ 1 / H := div_le_div_of_nonneg_left zero_le_one hH_pos (by nlinarith only [hs₀_lo, hL, hH_pos])
        have hrew : 2 / H = 1 / H + 1 / H := by ring
        linarith only [hle, hrew]
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (show 0 < 1 / H + 1 / s₀ by positivity)]
      calc |s - s₀| * |2 * (u : ℝ) - s - s₀| / 2 * (1 / H + 1 / s₀)
          ≤ (L ^ (-(1 / 3 : ℝ)) / 2) * (7 * H) / 2 * (2 / H) := by
            gcongr
        _ = (7 / 2 : ℝ) * L ^ (-(1 / 3 : ℝ)) := by field_simp [hH_pos.ne']
        _ ≤ 8 * L ^ (-(1 / 3 : ℝ)) := by linarith only [show 0 ≤ L ^ (-(1 / 3 : ℝ)) by positivity]
    have h2 : |((u : ℝ) - s) ^ 2 / 2 * ((s - s₀) / (s * s₀))| ≤ 2 * L ^ (-(1 / 3 : ℝ)) := by
      rw [abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_of_pos (mul_pos hs_pos hs₀_pos)]
      have hsq : |(u : ℝ) - s| ^ 2 ≤ 9 * H ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hu_diff_s 2
        linarith only [this, show (3 * H) ^ 2 = 9 * H ^ 2 by ring]
      have hss₀ : H ^ 2 ≤ s * s₀ := by
        have : H ≤ s := by nlinarith only [hs_ge_half, hL, hH_pos]
        have : H ≤ s₀ := by nlinarith only [hs₀_lo, hL, hH_pos]
        nlinarith only [‹H ≤ s›, ‹H ≤ s₀›, hH_pos]
      have hdiv : 9 * H ^ 2 / (s * s₀) ≤ 9 := by rw [div_le_iff₀ (mul_pos hs_pos hs₀_pos)]; nlinarith only [hss₀]
      -- Better: `s * s₀ ≥ (1/2) H^2 L^2 ≥ 9 H^2`, so `9 H^2 / (s * s₀) ≤ 1`!
      have hss₀' : 9 * H ^ 2 ≤ s * s₀ := by
        have h1 : 3 * H ≤ s := by nlinarith only [hs_ge_half, hL, hH_pos]
        have h2 : 3 * H ≤ s₀ := by nlinarith only [hs₀_lo, hL, hH_pos]
        nlinarith only [h1, h2, hH_pos]
      have hdiv' : |(u : ℝ) - s| ^ 2 / (s * s₀) ≤ 1 := by
        rw [div_le_one (mul_pos hs_pos hs₀_pos)]; linarith only [hsq, hss₀']
      have hrew : |(u : ℝ) - s| ^ 2 / 2 * (|s - s₀| / (s * s₀)) = (|(u : ℝ) - s| ^ 2 / (s * s₀)) * (|s - s₀| / 2) := by ring
      rw [hrew]
      calc (|(u : ℝ) - s| ^ 2 / (s * s₀)) * (|s - s₀| / 2)
          ≤ 1 * ((L ^ (-(1 / 3 : ℝ)) / 2) / 2) :=
            mul_le_mul hdiv' (div_le_div_of_nonneg_right hk_band (by norm_num)) (by positivity) zero_le_one
        _ ≤ 2 * L ^ (-(1 / 3 : ℝ)) := by linarith only [show 0 ≤ L ^ (-(1 / 3 : ℝ)) by positivity]
    linarith only [htri, h1, h2]
  -- Combine Terms A, B, C, D!
  rw [hlog_lhs]
  have ht1 := abs_add_le (Real.log (s₀ / s)
    + (Real.log (tiltedWeight ν q u) - (s * Real.log ν - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2)
        - q * s * (s - 1) / 2) + (q + 1 / s) * ((u : ℝ) - s) ^ 2 / 2)
    - (Real.log (tiltedZ (a - 2) ν q) - (s * Real.log ν - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2)
        - q * s * (s - 1) / 2 + Real.log (2 * Real.pi * H) / 2)))
    (((u : ℝ) - s₀) ^ 2 / 2 * (1 / H + 1 / s₀) - ((u : ℝ) - s) ^ 2 / 2 * (q + 1 / s))
  have ht2 := abs_sub (Real.log (s₀ / s)
    + (Real.log (tiltedWeight ν q u) - (s * Real.log ν - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2)
        - q * s * (s - 1) / 2) + (q + 1 / s) * ((u : ℝ) - s) ^ 2 / 2))
    (Real.log (tiltedZ (a - 2) ν q) - (s * Real.log ν - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2)
        - q * s * (s - 1) / 2 + Real.log (2 * Real.pi * H) / 2))
  have ht3 := abs_add_le (Real.log (s₀ / s))
    (Real.log (tiltedWeight ν q u) - (s * Real.log ν - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2)
        - q * s * (s - 1) / 2) + (q + 1 / s) * ((u : ℝ) - s) ^ 2 / 2)
  linarith only [ht1, ht2, ht3, htermA, htermB, htermC, htermD,
    show 0 ≤ 1 / Real.sqrt H by positivity, show 0 ≤ L ^ (-(1 / 3 : ℝ)) by positivity]

end ChiGnpE2E
