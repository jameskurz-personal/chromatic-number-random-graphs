module

public import ChiGnpE2E.V3Saddle
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Large-Supply Saddle Asymptotics, Shared Fixed-Edge Center, and Rounded Histogram (`V3LargeSupplySaddle`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Implements the saddle, parameter-asymptotic, shared fixed-edge center, and rounded-histogram
first-moment machinery for the large-supply regime (`1 ≤ p log n ≤ 4`, `v3Mu n p (v3ACut n p) > n / L^{50}`)
of Paper 13 v3 (Section 11.4 / `139B` §13):
1. Elementary midpoint-rule Gaussian sum approximation (`midpoint_rule_error`, `gaussian_sum_approx`,
   `gaussian_first_moment_approx`) with zero Poisson summation or Fourier series.
2. Large-supply parameter asymptotics (`v3q`, `v3H`, `v3S0`, `v3D`, `v3ACut`, `v3Mu`, `v3TProxy`,
   `v3RProxy`, `v3RhoProxy`, `v3Sigma`).
3. Tilted PMF Gaussian approximation via the exact log-ratio telescoping identity
   `log(w(j) / w(j - 1)) = log ν - q (j - 1) - log j`.
4. Large-supply potential `v3LargePot`, shared deterministic fixed-edge center `v3LargeCenter`,
   and rounded histogram first-moment lower bound via `V3Saddle.exists_v3_rounded_histogram`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical

/-! ### Part 1: Elementary Midpoint-Rule Gaussian Sum & Factorial Bounds -/

/-- Elementary lower Stirling bound: for all `k : ℕ`, `((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ)`. -/
theorem pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_natCast_mul, mul_one]
  rw [hexp] at h
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have he_pos : (0 : ℝ) < (Real.exp 1) ^ k := pow_pos (Real.exp_pos 1) k
  rw [div_pow, div_le_iff₀ he_pos]
  have h1 := (div_le_iff₀ hfac).mp h
  linarith

/-- Elementary upper Stirling bound: for all `b ≥ 1`,
`(b.factorial : ℝ) ≤ Real.exp 1 * (b : ℝ) * ((b : ℝ) / Real.exp 1) ^ b`. -/
theorem v3_factorial_le_stirling :
    ∀ {b : ℕ}, 1 ≤ b → (b.factorial : ℝ) ≤ Real.exp 1 * (b : ℝ) * ((b : ℝ) / Real.exp 1) ^ b := by
  intro b hb
  induction b with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
      rw [mul_one_div_cancel (Real.exp_pos 1).ne']
    | succ k =>
      have hprev := ih (by omega)
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hexp_step : Real.exp 1 ≤ (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 2) := by
        have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) by positivity)
        have hsub : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -(1 / ((k + 2 : ℕ) : ℝ)) := by
          push_cast; field_simp [hk2pos.ne']; ring
        rw [hsub, Real.log_div hkpos.ne' hk2pos.ne'] at hlog
        have hlog_inv : 1 / ((k + 2 : ℕ) : ℝ) ≤ Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div hk2pos.ne' hkpos.ne']; linarith
        have hmul : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlog_inv hk2pos.le
          rwa [mul_one_div_cancel hk2pos.ne'] at this
        have hpow_eq : Real.exp (((k + 2 : ℕ) : ℝ) * Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)))
            = (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 2) := by
          rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
        rw [← hpow_eq]; exact Real.exp_le_exp.mpr hmul
      have hpow_step : ((k + 1 : ℕ) : ℝ) ^ (k + 2) * Real.exp 1 ≤ ((k + 2 : ℕ) : ℝ) ^ (k + 2) := by
        have hmul := mul_le_mul_of_nonneg_left hexp_step (pow_nonneg hkpos.le (k + 2))
        rwa [div_pow, mul_div_cancel₀ _ (pow_ne_zero (k + 2) hkpos.ne')] at hmul
      rw [Nat.factorial_succ, Nat.cast_mul]
      calc
        ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)
            ≤ ((k + 2 : ℕ) : ℝ) * (Real.exp 1 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left hprev hk2pos.le
        _ = Real.exp 1 * ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (k + 2) * Real.exp 1 / (Real.exp 1) ^ (k + 2)) := by
              rw [div_pow, pow_succ ((k + 1 : ℕ) : ℝ) (k + 1), pow_succ (Real.exp 1) (k + 1)]
              field_simp [he_pos.ne']
        _ ≤ Real.exp 1 * ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) ^ (k + 2) / (Real.exp 1) ^ (k + 2)) := by gcongr
        _ = Real.exp 1 * ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) / Real.exp 1) ^ (k + 2) := by rw [div_pow]

/-- **Elementary Midpoint Rule Error Bound:**
If `φ` has continuous derivative `φ'` and `φ'` has continuous derivative `φ''` with `|φ''(x)| ≤ M₂`
on `[c - 1/2, c + 1/2]`, then `|(∫ x in (c - 1/2)..(c + 1/2), φ x) - φ c| ≤ M₂ / 24`. -/
theorem midpoint_rule_error (φ φ' φ'' : ℝ → ℝ) (c M₂ : ℝ) (_hM₂ : 0 ≤ M₂)
    (h1 : ∀ x ∈ Set.Icc (c - 1 / 2) (c + 1 / 2), HasDerivAt φ (φ' x) x)
    (h2 : ∀ x ∈ Set.Icc (c - 1 / 2) (c + 1 / 2), HasDerivAt φ' (φ'' x) x)
    (hcont_φ : ContinuousOn φ (Set.Icc (c - 1 / 2) (c + 1 / 2)))
    (hcont_φ' : ContinuousOn φ' (Set.Icc (c - 1 / 2) (c + 1 / 2)))
    (hcont_φ'' : ContinuousOn φ'' (Set.Icc (c - 1 / 2) (c + 1 / 2)))
    (hbd : ∀ x ∈ Set.Icc (c - 1 / 2) (c + 1 / 2), |φ'' x| ≤ M₂) :
    |(∫ x in (c - 1 / 2)..(c + 1 / 2), φ x) - φ c| ≤ M₂ / 24 := by
  -- Fold the symmetric interval `[c - 1/2, c + 1/2]` onto `[0, 1/2]`:
  have hfold : (∫ x in (c - 1 / 2)..(c + 1 / 2), φ x) - φ c
      = ∫ u in (0 : ℝ)..(1 / 2), (φ (c + u) + φ (c - u) - 2 * φ c) := by
    have hsub1 : Set.Icc (c - 1 / 2) c ⊆ Set.Icc (c - 1 / 2) (c + 1 / 2) :=
      fun x hx => ⟨hx.1, hx.2.trans (by linarith)⟩
    have hsub2 : Set.Icc c (c + 1 / 2) ⊆ Set.Icc (c - 1 / 2) (c + 1 / 2) :=
      fun x hx => ⟨(by linarith : c - 1 / 2 ≤ c).trans hx.1, hx.2⟩
    have hint1 : IntervalIntegrable φ volume (c - 1 / 2) c :=
      (hcont_φ.mono hsub1).intervalIntegrable_of_Icc (by linarith)
    have hint2 : IntervalIntegrable φ volume c (c + 1 / 2) :=
      (hcont_φ.mono hsub2).intervalIntegrable_of_Icc (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hright : ∫ x in c..(c + 1 / 2), φ x = ∫ u in (0 : ℝ)..(1 / 2), φ (c + u) := by
      have h := intervalIntegral.integral_comp_add_left φ c (a := (0 : ℝ)) (b := 1 / 2)
      simp only [add_zero] at h; exact h.symm
    have hleft : ∫ x in (c - 1 / 2)..c, φ x = ∫ u in (0 : ℝ)..(1 / 2), φ (c - u) := by
      have h := intervalIntegral.integral_comp_sub_left φ c (a := (0 : ℝ)) (b := 1 / 2)
      simp only [sub_zero] at h; exact h.symm
    rw [hright, hleft]
    have hci1 : IntervalIntegrable (fun u : ℝ => φ (c + u)) volume 0 (1 / 2) := by
      refine (hcont_φ.comp (by fun_prop : Continuous fun u : ℝ => c + u).continuousOn fun u hu => ?_).intervalIntegrable_of_Icc (by norm_num)
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hci2 : IntervalIntegrable (fun u : ℝ => φ (c - u)) volume 0 (1 / 2) := by
      refine (hcont_φ.comp (by fun_prop : Continuous fun u : ℝ => c - u).continuousOn fun u hu => ?_).intervalIntegrable_of_Icc (by norm_num)
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hc2 : ∫ _u in (0 : ℝ)..(1 / 2), (2 * φ c) = φ c := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc
      (∫ u in (0 : ℝ)..(1 / 2), φ (c - u)) + (∫ u in (0 : ℝ)..(1 / 2), φ (c + u)) - φ c
          = (∫ u in (0 : ℝ)..(1 / 2), φ (c + u)) + (∫ u in (0 : ℝ)..(1 / 2), φ (c - u)) - ∫ _u in (0 : ℝ)..(1 / 2), (2 * φ c) := by
            rw [hc2]; ring
      _ = ∫ u in (0 : ℝ)..(1 / 2), (φ (c + u) + φ (c - u) - 2 * φ c) := by
            rw [← intervalIntegral.integral_add hci1 hci2,
              ← intervalIntegral.integral_sub (hci1.add hci2) intervalIntegrable_const]
  -- Pointwise symmetric second-difference bound `|φ(c + u) + φ(c - u) - 2 φ(c)| ≤ M₂ * u^2` for `u ∈ [0, 1/2]`:
  have hsymm : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), |φ (c + u) + φ (c - u) - 2 * φ c| ≤ M₂ * u ^ 2 := by
    intro u hu
    have hstep1 : φ (c + u) - φ c = ∫ t in (0 : ℝ)..u, φ' (c + t) := by
      have hderiv : ∀ t ∈ Set.uIcc 0 u, HasDerivAt (fun s => φ (c + s)) (φ' (c + t)) t := by
        intro t ht
        rw [Set.uIcc_of_le hu.1] at ht
        have hd := h1 (c + t) ⟨by linarith [ht.1], by linarith [ht.2, hu.2]⟩
        have hlin : HasDerivAt (fun s : ℝ => c + s) 1 t := by simpa using (hasDerivAt_id t).const_add c
        have hcomp : HasDerivAt (fun s => φ (c + s)) (φ' (c + t) * 1) t := hd.comp t hlin
        rwa [mul_one] at hcomp
      have hint : IntervalIntegrable (fun t => φ' (c + t)) volume 0 u :=
        (hcont_φ'.comp (by fun_prop : Continuous fun t : ℝ => c + t).continuousOn fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2, hu.2]⟩).intervalIntegrable_of_Icc hu.1
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
    have hstep2 : φ c - φ (c - u) = ∫ t in (0 : ℝ)..u, φ' (c - t) := by
      have hderiv : ∀ t ∈ Set.uIcc 0 u, HasDerivAt (fun s => -(φ (c - s))) (φ' (c - t)) t := by
        intro t ht
        rw [Set.uIcc_of_le hu.1] at ht
        have hd := h1 (c - t) ⟨by linarith [ht.2, hu.2], by linarith [ht.1]⟩
        have hlin : HasDerivAt (fun s : ℝ => c - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub c
        have hcomp : HasDerivAt (fun s => -(φ (c - s))) (-(φ' (c - t) * (-1))) t := (hd.comp t hlin).neg
        simpa using hcomp
      have hint : IntervalIntegrable (fun t => φ' (c - t)) volume 0 u :=
        (hcont_φ'.comp (by fun_prop : Continuous fun t : ℝ => c - t).continuousOn fun t ht =>
          ⟨by linarith [ht.2, hu.2], by linarith [ht.1]⟩).intervalIntegrable_of_Icc hu.1
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simp only [sub_zero, sub_neg_eq_add] at heq
      linarith
    have hint_a : IntervalIntegrable (fun t => φ' (c + t)) volume 0 u :=
      (hcont_φ'.comp (by fun_prop : Continuous fun t : ℝ => c + t).continuousOn fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2, hu.2]⟩).intervalIntegrable_of_Icc hu.1
    have hint_b : IntervalIntegrable (fun t => φ' (c - t)) volume 0 u :=
      (hcont_φ'.comp (by fun_prop : Continuous fun t : ℝ => c - t).continuousOn fun t ht =>
        ⟨by linarith [ht.2, hu.2], by linarith [ht.1]⟩).intervalIntegrable_of_Icc hu.1
    have hdiff_eq : φ (c + u) + φ (c - u) - 2 * φ c = ∫ t in (0 : ℝ)..u, (φ' (c + t) - φ' (c - t)) := by
      rw [intervalIntegral.integral_sub hint_a hint_b, ← hstep1, ← hstep2]; ring
    rw [hdiff_eq]
    have hbd_t : ∀ t ∈ Set.Ioc 0 u, ‖φ' (c + t) - φ' (c - t)‖ ≤ 2 * M₂ * t := by
      intro t ht
      have ht_le : t ≤ 1 / 2 := ht.2.trans hu.2
      have hftc : ∫ x in (c - t)..(c + t), φ'' x = φ' (c + t) - φ' (c - t) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ?_
        · rw [Set.uIcc_of_le (by linarith [ht.1])] at hx
          exact h2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · exact (hcont_φ''.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).intervalIntegrable_of_Icc
            (by linarith [ht.1])
      rw [← hftc]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := c - t) (b := c + t)
        (f := φ'') (C := M₂) fun x hx => by
          rw [Set.uIoc_of_le (by linarith [ht.1])] at hx
          rw [Real.norm_eq_abs]
          exact hbd x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have habs : |(c + t) - (c - t)| = 2 * t := by
        rw [show (c + t) - (c - t) = 2 * t by ring, abs_of_pos (by linarith [ht.1])]
      rw [habs] at hnorm; linarith
    have hnorm_u := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun t => φ' (c + t) - φ' (c - t)) (g := fun t => 2 * M₂ * t) hu.1
      (Filter.Eventually.of_forall hbd_t)
      ((by fun_prop : Continuous fun t : ℝ => 2 * M₂ * t).intervalIntegrable 0 u)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_id] at hnorm_u
    linarith [hnorm_u]
  rw [hfold]
  have hnorm_fin := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun u => φ (c + u) + φ (c - u) - 2 * φ c) (g := fun u => M₂ * u ^ 2) (by norm_num)
    (Filter.Eventually.of_forall fun u hu => by
      rw [Real.norm_eq_abs]; exact hsymm u ⟨hu.1.le, hu.2⟩)
    ((by fun_prop : Continuous fun u : ℝ => M₂ * u ^ 2).intervalIntegrable 0 (1 / 2))
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow] at hnorm_fin
  norm_num at hnorm_fin
  linarith

/-- **Midpoint-Rule Sum-to-Integral Bound Over Any Integer Range `[A, B]`:**
If `φ` is `C²` on `[A - 1/2, B + 1/2]` with `|φ''(x)| ≤ M₂`, then
`|(∑ j ∈ Finset.Icc A B, φ (j : ℝ)) - ∫ x in ((A : ℝ) - 1/2)..((B : ℝ) + 1/2), φ x|
  ≤ ((B - A + 1 : ℕ) : ℝ) * (M₂ / 24)`. -/
theorem midpoint_rule_sum_Icc (φ φ' φ'' : ℝ → ℝ) (A B : ℕ) (hAB : A ≤ B) (M₂ : ℝ) (hM₂ : 0 ≤ M₂)
    (h1 : ∀ x ∈ Set.Icc ((A : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2), HasDerivAt φ (φ' x) x)
    (h2 : ∀ x ∈ Set.Icc ((A : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2), HasDerivAt φ' (φ'' x) x)
    (hcont_φ : ContinuousOn φ (Set.Icc ((A : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2)))
    (hcont_φ' : ContinuousOn φ' (Set.Icc ((A : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2)))
    (hcont_φ'' : ContinuousOn φ'' (Set.Icc ((A : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2)))
    (hbd : ∀ x ∈ Set.Icc ((A : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2), |φ'' x| ≤ M₂) :
    |(∑ j ∈ Finset.Icc A B, φ (j : ℝ)) - ∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), φ x|
      ≤ ((Finset.Icc A B).card : ℝ) * (M₂ / 24) := by
  have hint_split :
      ∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), φ x
        = ∑ j ∈ Finset.Icc A B, ∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), φ x := by
    induction B, hAB using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIcc : Finset.Icc A (m + 1) = insert (m + 1) (Finset.Icc A m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc A m := by simp
      rw [hIcc, Finset.sum_insert hnot]
      conv_rhs => rw [add_comm]
      have hsub_m : Set.Icc ((A : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)
          ⊆ Set.Icc ((A : ℝ) - 1 / 2) (((m + 1 : ℕ) : ℝ) + 1 / 2) := fun x hx =>
        ⟨hx.1, hx.2.trans (by push_cast; linarith)⟩
      have hih := ih (fun x hx => h1 x (hsub_m hx)) (fun x hx => h2 x (hsub_m hx))
        (hcont_φ.mono hsub_m) (hcont_φ'.mono hsub_m) (hcont_φ''.mono hsub_m)
        (fun x hx => hbd x (hsub_m hx))
      rw [← hih]
      have hmid_eq : (m : ℝ) + 1 / 2 = ((m + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; ring
      have hAm_r : (A : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hi1 : IntervalIntegrable φ volume ((A : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) :=
        (hcont_φ.mono hsub_m).intervalIntegrable_of_Icc (by linarith)
      have hsub_step : Set.Icc (((m + 1 : ℕ) : ℝ) - 1 / 2) (((m + 1 : ℕ) : ℝ) + 1 / 2)
          ⊆ Set.Icc ((A : ℝ) - 1 / 2) (((m + 1 : ℕ) : ℝ) + 1 / 2) := fun x hx =>
        ⟨by push_cast at hx ⊢; linarith [hx.1], hx.2⟩
      have hi2 : IntervalIntegrable φ volume (((m + 1 : ℕ) : ℝ) - 1 / 2) (((m + 1 : ℕ) : ℝ) + 1 / 2) :=
        (hcont_φ.mono hsub_step).intervalIntegrable_of_Icc (by linarith)
      rw [hmid_eq] at hi1 ⊢
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  rw [hint_split, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ j ∈ Finset.Icc A B, |φ (j : ℝ) - ∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), φ x|
        ≤ ∑ _j ∈ Finset.Icc A B, (M₂ / 24) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hAj : (A : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          have hjB : (j : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
          have hsub : Set.Icc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)
              ⊆ Set.Icc ((A : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [abs_sub_comm]
          exact midpoint_rule_error φ φ' φ'' (j : ℝ) M₂ hM₂
            (fun x hx => h1 x (hsub hx)) (fun x hx => h2 x (hsub hx))
            (hcont_φ.mono hsub) (hcont_φ'.mono hsub) (hcont_φ''.mono hsub)
            (fun x hx => hbd x (hsub hx))
    _ = ((Finset.Icc A B).card : ℝ) * (M₂ / 24) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Gaussian Second-Derivative Bound:**
For `α > 0`, `g(x) = exp(-α (x - c)² / 2)` satisfies `|g''(x)| ≤ α` everywhere on `ℝ`! -/
theorem gauss_second_deriv_le {α : ℝ} (hα : 0 < α) (c x : ℝ) :
    |((α * (x - c)) ^ 2 - α) * Real.exp (-(α / 2) * (x - c) ^ 2)| ≤ α := by
  set u := α * (x - c) ^ 2
  have hu : 0 ≤ u := by positivity
  have heq : ((α * (x - c)) ^ 2 - α) * Real.exp (-(α / 2) * (x - c) ^ 2)
      = α * ((u - 1) * Real.exp (-u / 2)) := by dsimp only [u]; ring_nf
  rw [heq, abs_mul, abs_of_pos hα]
  have hbound : |(u - 1) * Real.exp (-u / 2)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rcases le_or_gt 1 u with h1 | h1
    · rw [abs_of_nonneg (by linarith)]
      have he : 1 + u / 2 + (u / 2) ^ 2 / 2 ≤ Real.exp (u / 2) := by
        have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u / 2) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have hle_e : u - 1 ≤ Real.exp (u / 2) := by nlinarith [sq_nonneg (u - 2)]
      have hmul := mul_le_mul_of_nonneg_right hle_e (Real.exp_pos (-u / 2)).le
      rw [← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero] at hmul
      exact hmul
    · rw [abs_of_neg (by linarith)]
      have he1 : Real.exp (-u / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [Real.exp_pos (-u / 2)]
  nlinarith

/-- **Gaussian First-Moment Second-Derivative Bound:**
For `α > 0`, `h(x) = (x - c) * exp(-α (x - c)² / 2)` satisfies
`|h''(x)| ≤ 8 * √α` everywhere on `ℝ`! -/
theorem gauss_x_second_deriv_le {α : ℝ} (hα : 0 < α) (c x : ℝ) :
    |(α ^ 2 * (x - c) ^ 3 - 3 * α * (x - c)) * Real.exp (-(α / 2) * (x - c) ^ 2)|
      ≤ 8 * Real.sqrt α := by
  set t := Real.sqrt α * |x - c|
  have ht : 0 ≤ t := by positivity
  have ht2 : t ^ 2 = α * (x - c) ^ 2 := by
    dsimp only [t]; rw [mul_pow, Real.sq_sqrt hα.le, sq_abs]
  have h1 : |α ^ 2 * (x - c) ^ 3 - 3 * α * (x - c)| ≤ Real.sqrt α * (t ^ 3 + 3 * t) := by
    have hrew : α ^ 2 * (x - c) ^ 3 - 3 * α * (x - c)
        = (α * (x - c) ^ 2 - 3) * (α * (x - c)) := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos hα]
    have htri : |α * (x - c) ^ 2 - 3| ≤ t ^ 2 + 3 := by
      rw [← ht2]; exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg t), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)])
    have hsqrt_t : α * |x - c| = Real.sqrt α * t := by
      dsimp only [t]; rw [← mul_assoc, Real.mul_self_sqrt hα.le]
    rw [hsqrt_t]
    have hmul := mul_le_mul_of_nonneg_right htri (mul_nonneg (Real.sqrt_nonneg α) ht)
    linarith [show (t ^ 2 + 3) * (Real.sqrt α * t) = Real.sqrt α * (t ^ 3 + 3 * t) by ring]
  have hexp_bd : (t ^ 3 + 3 * t) * Real.exp (-(t ^ 2 / 2)) ≤ 8 := by
    have he : 1 + t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have hpoly : t ^ 3 + 3 * t ≤ 8 * (1 + t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2) := by
      have hsq1 : 0 ≤ (t ^ 2 - 2 * t + 2) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
      nlinarith
    have hle_e : t ^ 3 + 3 * t ≤ 8 * Real.exp (t ^ 2 / 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle_e (Real.exp_pos (-(t ^ 2 / 2))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_eq : Real.exp (-(α / 2) * (x - c) ^ 2) = Real.exp (-(t ^ 2 / 2)) := by
    congr 1; rw [ht2]; ring
  rw [hexp_eq]
  calc
    |α ^ 2 * (x - c) ^ 3 - 3 * α * (x - c)| * Real.exp (-(t ^ 2 / 2))
        ≤ (Real.sqrt α * (t ^ 3 + 3 * t)) * Real.exp (-(t ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.sqrt α * ((t ^ 3 + 3 * t) * Real.exp (-(t ^ 2 / 2))) := by ring
    _ ≤ Real.sqrt α * 8 := mul_le_mul_of_nonneg_left hexp_bd (Real.sqrt_nonneg α)
    _ = 8 * Real.sqrt α := by ring

/-- Exact Gaussian integral `∫ x : ℝ, exp(-(α / 2) * (x - c)²) = √(2π / α)` for `α > 0`. -/
theorem integral_gauss_shifted {α : ℝ} (hα : 0 < α) (c : ℝ) :
    ∫ x : ℝ, Real.exp (-(α / 2) * (x - c) ^ 2) = Real.sqrt (2 * Real.pi / α) := by
  have h1 := integral_sub_right_eq_self (μ := volume) (fun y : ℝ => Real.exp (-(α / 2) * y ^ 2)) c
  have h2 := integral_gaussian (α / 2)
  rw [h1, h2]
  congr 1; field_simp [hα.ne']

/-- Gaussian tail integral bound: for `α > 0` and `R > 0`,
`∫ x in Set.Ioi (c + R), exp(-(α / 2) * (x - c)²) ≤ (1 / (α * R)) * exp(-(α / 2) * R²)`. -/
theorem integral_Ioi_gauss_shifted_le {α R : ℝ} (hα : 0 < α) (hR : 0 < R) (c : ℝ) :
    ∫ x in Set.Ioi (c + R), Real.exp (-(α / 2) * (x - c) ^ 2)
      ≤ (1 / (α * R)) * Real.exp (-(α / 2) * R ^ 2) := by
  have hderiv_all : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -(1 / (α * R)) * Real.exp (-(α / 2) * (y - c) ^ 2))
      (((x - c) / R) * Real.exp (-(α / 2) * (x - c) ^ 2)) x := fun x => by
    have hsub : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hsq : HasDerivAt (fun y : ℝ => -(α / 2) * (y - c) ^ 2) (-(α * (x - c))) x := by
      convert (hsub.pow 2).const_mul (-(α / 2)) using 1; ring
    convert hsq.exp.const_mul (-(1 / (α * R))) using 1
    field_simp [hα.ne', hR.ne']
  have htend : Tendsto (fun y : ℝ => -(1 / (α * R)) * Real.exp (-(α / 2) * (y - c) ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun y : ℝ => -(α / 2) * (y - c) ^ 2) atTop atBot := by
      have h1 : Tendsto (fun y : ℝ => y - c) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun y : ℝ => (y - c) ^ 2) atTop atTop := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
      have h3 : Tendsto (fun y : ℝ => (α / 2) * (y - c) ^ 2) atTop atTop := h2.const_mul_atTop (by positivity)
      exact (tendsto_neg_atTop_atBot.comp h3).congr fun y => by simp only [Function.comp_apply]; ring
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(1 / (α * R)))
  have hdom : IntegrableOn (fun x : ℝ => ((x - c) / R) * Real.exp (-(α / 2) * (x - c) ^ 2)) (Set.Ioi (c + R)) := by
    have hmaj : Integrable (fun x : ℝ => (1 / (R * Real.sqrt (α / 2))) * Real.exp (-(α / 4) * (x - c) ^ 2)) volume :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < α / 4)).comp_sub_right c).const_mul _
    refine hmaj.integrableOn.mono' ((by fun_prop : Continuous fun x : ℝ => ((x - c) / R) * Real.exp (-(α / 2) * (x - c) ^ 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxc : 0 ≤ x - c := by linarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg hxc hR.le) (Real.exp_pos _).le)]
    set s := Real.sqrt (α / 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = α / 2 := Real.sq_sqrt (by positivity)
    have ht_le : s * (x - c) ≤ Real.exp ((α / 4) * (x - c) ^ 2) := by
      have h1 : s * (x - c) ≤ 1 + (s * (x - c)) ^ 2 / 2 := by nlinarith only [sq_nonneg (s * (x - c) - 1)]
      have h2 : (s * (x - c)) ^ 2 / 2 = (α / 4) * (x - c) ^ 2 := by rw [mul_pow, hs_sq]; ring
      rw [h2] at h1
      exact h1.trans (by linarith only [Real.add_one_le_exp ((α / 4) * (x - c) ^ 2)])
    have hdiv_le : (x - c) / R ≤ (1 / (R * s)) * Real.exp ((α / 4) * (x - c) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left ht_le (show 0 ≤ 1 / (R * s) by positivity)
      have h2 : (1 / (R * s)) * (s * (x - c)) = (x - c) / R := by field_simp [hR.ne', hs_pos.ne']
      linarith only [h1, h2]
    calc ((x - c) / R) * Real.exp (-(α / 2) * (x - c) ^ 2)
        ≤ ((1 / (R * s)) * Real.exp ((α / 4) * (x - c) ^ 2)) * Real.exp (-(α / 2) * (x - c) ^ 2) :=
          mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le
      _ = (1 / (R * s)) * Real.exp (-(α / 4) * (x - c) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_g : IntegrableOn (fun x : ℝ => Real.exp (-(α / 2) * (x - c) ^ 2)) (Set.Ioi (c + R)) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < α / 2)).comp_sub_right c).integrableOn
  have hle : ∫ x in Set.Ioi (c + R), Real.exp (-(α / 2) * (x - c) ^ 2)
      ≤ ∫ x in Set.Ioi (c + R), ((x - c) / R) * Real.exp (-(α / 2) * (x - c) ^ 2) := by
    refine setIntegral_mono_on hint_g hdom measurableSet_Ioi fun x hx => ?_
    have hx' : 1 ≤ (x - c) / R := (one_le_div hR).mpr (by linarith [Set.mem_Ioi.mp hx])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hx' (Real.exp_pos _).le
  have hval : ∫ x in Set.Ioi (c + R), ((x - c) / R) * Real.exp (-(α / 2) * (x - c) ^ 2)
      = (1 / (α * R)) * Real.exp (-(α / 2) * R ^ 2) := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv_all x) hdom htend
    simp only [add_sub_cancel_left] at hftc
    linarith [hftc]
  linarith

/-- Symmetric Gaussian left-tail integral bound: for `α > 0` and `R > 0`,
`∫ x in Set.Iic (c - R), exp(-(α / 2) * (x - c)²) ≤ (1 / (α * R)) * exp(-(α / 2) * R²)`. -/
theorem integral_Iic_gauss_shifted_le {α R : ℝ} (hα : 0 < α) (hR : 0 < R) (c : ℝ) :
    ∫ x in Set.Iic (c - R), Real.exp (-(α / 2) * (x - c) ^ 2)
      ≤ (1 / (α * R)) * Real.exp (-(α / 2) * R ^ 2) := by
  have heq : ∫ x in Set.Iic (c - R), Real.exp (-(α / 2) * (x - c) ^ 2)
      = ∫ x in Set.Ioi (c + R), Real.exp (-(α / 2) * (x - c) ^ 2) := by
    rw [← integral_indicator measurableSet_Iic,
      ← integral_sub_left_eq_self (μ := volume)
        (fun x : ℝ => (Set.Iic (c - R)).indicator (fun y => Real.exp (-(α / 2) * (y - c) ^ 2)) x) (2 * c)]
    have hfn : (fun x : ℝ => (Set.Iic (c - R)).indicator (fun y => Real.exp (-(α / 2) * (y - c) ^ 2)) (2 * c - x))
        = (Set.Ici (c + R)).indicator (fun x => Real.exp (-(α / 2) * (x - c) ^ 2)) := by
      ext x
      by_cases hx : c + R ≤ x
      · have h1 : 2 * c - x ∈ Set.Iic (c - R) := by simp only [Set.mem_Iic]; linarith
        have h2 : x ∈ Set.Ici (c + R) := hx
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        congr 1; ring
      · have h1 : 2 * c - x ∉ Set.Iic (c - R) := by simp only [Set.mem_Iic]; linarith
        have h2 : x ∉ Set.Ici (c + R) := hx
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hfn, integral_indicator measurableSet_Ici, MeasureTheory.integral_Ici_eq_integral_Ioi]
  rw [heq]
  exact integral_Ioi_gauss_shifted_le hα hR c

/-- **Gaussian Sum Approximation Over `[A, B]` Around Center `c` (`c - R ≥ A - 1/2`, `c + R ≤ B + 1/2`):**
`|(∑ j ∈ Finset.Icc A B, exp(-(α / 2) * (j - c)²)) - √(2π / α)|
  ≤ ((Finset.Icc A B).card : ℝ) * (α / 24) + (2 / (α * R)) * exp(-(α / 2) * R²)`. -/
theorem gaussian_sum_approx {α R : ℝ} (hα : 0 < α) (hR : 0 < R) (c : ℝ) (A B : ℕ) (hAB : A ≤ B)
    (hA : (A : ℝ) - 1 / 2 ≤ c - R) (hB : c + R ≤ (B : ℝ) + 1 / 2) :
    |(∑ j ∈ Finset.Icc A B, Real.exp (-(α / 2) * ((j : ℝ) - c) ^ 2)) - Real.sqrt (2 * Real.pi / α)|
      ≤ ((Finset.Icc A B).card : ℝ) * (α / 24) + (2 / (α * R)) * Real.exp (-(α / 2) * R ^ 2) := by
  let φ : ℝ → ℝ := fun x => Real.exp (-(α / 2) * (x - c) ^ 2)
  let φ' : ℝ → ℝ := fun x => -(α * (x - c)) * Real.exp (-(α / 2) * (x - c) ^ 2)
  let φ'' : ℝ → ℝ := fun x => ((α * (x - c)) ^ 2 - α) * Real.exp (-(α / 2) * (x - c) ^ 2)
  have h1 : ∀ x : ℝ, HasDerivAt φ (φ' x) x := fun x => by
    have hsub : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hs : HasDerivAt (fun y : ℝ => -(α / 2) * (y - c) ^ 2) (-(α * (x - c))) x := by
      convert (hsub.pow 2).const_mul (-(α / 2)) using 1; ring
    convert hs.exp using 1; ring
  have h2 : ∀ x : ℝ, HasDerivAt φ' (φ'' x) x := fun x => by
    have hsub : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hlin : HasDerivAt (fun y : ℝ => -(α * (y - c))) (-α) x := by
      convert (hsub.const_mul α).neg using 1; ring
    convert hlin.mul (h1 x) using 1; dsimp only [φ, φ', φ'']; ring
  have hmid := midpoint_rule_sum_Icc φ φ' φ'' A B hAB α hα.le
    (fun x _ => h1 x) (fun x _ => h2 x)
    (by unfold φ; fun_prop) (by unfold φ'; fun_prop) (by unfold φ''; fun_prop)
    (fun x _ => gauss_second_deriv_le hα c x)
  -- Compare `∫_{A - 1/2}^{B + 1/2} φ` with `∫_ℝ φ = √(2π / α)`:
  have hint_φ : Integrable φ volume := (integrable_exp_neg_mul_sq (by positivity : 0 < α / 2)).comp_sub_right c
  have hAB_r : (A : ℝ) - 1 / 2 ≤ (B : ℝ) + 1 / 2 := by linarith
  have hIoc_eq : ∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), φ x
      = ∫ x in Set.Ioc ((A : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2), φ x :=
    intervalIntegral.integral_of_le hAB_r
  have htot_split : ∫ x : ℝ, φ x
      = (∫ x in Set.Iic ((A : ℝ) - 1 / 2), φ x)
        + (∫ x in Set.Ioc ((A : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2), φ x)
        + (∫ x in Set.Ioi ((B : ℝ) + 1 / 2), φ x) := by
    have h12 : (∫ x in Set.Iic ((A : ℝ) - 1 / 2), φ x)
        + (∫ x in Set.Ioc ((A : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2), φ x)
        = ∫ x in Set.Iic ((B : ℝ) + 1 / 2), φ x := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint_φ.integrableOn hint_φ.integrableOn, Set.Iic_union_Ioc_eq_Iic hAB_r]
    rw [h12, ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_φ.integrableOn hint_φ.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hleft_tail : ∫ x in Set.Iic ((A : ℝ) - 1 / 2), φ x ≤ (1 / (α * R)) * Real.exp (-(α / 2) * R ^ 2) :=
    (setIntegral_mono_set hint_φ.integrableOn (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ (hx : _ ≤ (A : ℝ) - 1 / 2) => hx.trans hA)).trans (integral_Iic_gauss_shifted_le hα hR c)
  have hright_tail : ∫ x in Set.Ioi ((B : ℝ) + 1 / 2), φ x ≤ (1 / (α * R)) * Real.exp (-(α / 2) * R ^ 2) :=
    (setIntegral_mono_set hint_φ.integrableOn (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ (hx : (B : ℝ) + 1 / 2 < _) => lt_of_le_of_lt hB hx)).trans (integral_Ioi_gauss_shifted_le hα hR c)
  have hnn_l : 0 ≤ ∫ x in Set.Iic ((A : ℝ) - 1 / 2), φ x := setIntegral_nonneg measurableSet_Iic fun _ _ => (Real.exp_pos _).le
  have hnn_r : 0 ≤ ∫ x in Set.Ioi ((B : ℝ) + 1 / 2), φ x := setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  have htail_diff : |(∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), φ x) - Real.sqrt (2 * Real.pi / α)|
      ≤ (2 / (α * R)) * Real.exp (-(α / 2) * R ^ 2) := by
    rw [hIoc_eq, ← integral_gauss_shifted hα c, htot_split]
    have h2eq : (2 / (α * R)) * Real.exp (-(α / 2) * R ^ 2)
        = (1 / (α * R)) * Real.exp (-(α / 2) * R ^ 2) + (1 / (α * R)) * Real.exp (-(α / 2) * R ^ 2) := by ring
    rw [abs_le]; constructor <;> linarith
  have htri : |(∑ j ∈ Finset.Icc A B, φ (j : ℝ)) - Real.sqrt (2 * Real.pi / α)|
      ≤ |(∑ j ∈ Finset.Icc A B, φ (j : ℝ)) - ∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), φ x|
        + |(∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), φ x) - Real.sqrt (2 * Real.pi / α)| := by
    have h := abs_add_le ((∑ j ∈ Finset.Icc A B, φ (j : ℝ)) - ∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), φ x)
      ((∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), φ x) - Real.sqrt (2 * Real.pi / α))
    have heq : ((∑ j ∈ Finset.Icc A B, φ (j : ℝ)) - ∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), φ x)
        + ((∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), φ x) - Real.sqrt (2 * Real.pi / α))
        = (∑ j ∈ Finset.Icc A B, φ (j : ℝ)) - Real.sqrt (2 * Real.pi / α) := by ring
    rwa [heq] at h
  linarith

/-- **Gaussian First-Moment Sum Approximation Over `[A, B]` Around `c`:**
`|∑ j ∈ Finset.Icc A B, (j - c) * exp(-(α / 2) * (j - c)²)|
  ≤ ((Finset.Icc A B).card : ℝ) * (Real.sqrt α / 3) + (2 / α) * exp(-(α / 2) * R²)`
whenever `A - 1/2 ≤ c - R` and `c + R ≤ B + 1/2`. -/
theorem gaussian_first_moment_approx {α R : ℝ} (hα : 0 < α) (hR : 0 < R) (c : ℝ) (A B : ℕ) (hAB : A ≤ B)
    (hA : (A : ℝ) - 1 / 2 ≤ c - R) (hB : c + R ≤ (B : ℝ) + 1 / 2) :
    |∑ j ∈ Finset.Icc A B, ((j : ℝ) - c) * Real.exp (-(α / 2) * ((j : ℝ) - c) ^ 2)|
      ≤ ((Finset.Icc A B).card : ℝ) * (Real.sqrt α / 3) + (2 / α) * Real.exp (-(α / 2) * R ^ 2) := by
  let ψ : ℝ → ℝ := fun x => (x - c) * Real.exp (-(α / 2) * (x - c) ^ 2)
  let ψ' : ℝ → ℝ := fun x => (1 - α * (x - c) ^ 2) * Real.exp (-(α / 2) * (x - c) ^ 2)
  let ψ'' : ℝ → ℝ := fun x => (α ^ 2 * (x - c) ^ 3 - 3 * α * (x - c)) * Real.exp (-(α / 2) * (x - c) ^ 2)
  have h1 : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x => by
    have hlin : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(α / 2) * (y - c) ^ 2))
        (-(α * (x - c)) * Real.exp (-(α / 2) * (x - c) ^ 2)) x := by
      have hs : HasDerivAt (fun y : ℝ => -(α / 2) * (y - c) ^ 2) (-(α * (x - c))) x := by
        convert (hlin.pow 2).const_mul (-(α / 2)) using 1; ring
      convert hs.exp using 1; ring
    convert hlin.mul hexp using 1; dsimp only [ψ']; ring
  have h2 : ∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x := fun x => by
    have hlin : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hpoly : HasDerivAt (fun y : ℝ => 1 - α * (y - c) ^ 2) (-(2 * α * (x - c))) x := by
      convert ((hlin.pow 2).const_mul α).const_sub 1 using 1; ring
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(α / 2) * (y - c) ^ 2))
        (-(α * (x - c)) * Real.exp (-(α / 2) * (x - c) ^ 2)) x := by
      have hs : HasDerivAt (fun y : ℝ => -(α / 2) * (y - c) ^ 2) (-(α * (x - c))) x := by
        convert (hlin.pow 2).const_mul (-(α / 2)) using 1; ring
      convert hs.exp using 1; ring
    convert hpoly.mul hexp using 1; dsimp only [ψ'']; ring
  have hmid := midpoint_rule_sum_Icc ψ ψ' ψ'' A B hAB (8 * Real.sqrt α) (by positivity)
    (fun x _ => h1 x) (fun x _ => h2 x)
    (by unfold ψ; fun_prop) (by unfold ψ'; fun_prop) (by unfold ψ''; fun_prop)
    (fun x _ => gauss_x_second_deriv_le hα c x)
  -- Exact antiderivative of `ψ(x)` is `-(1 / α) * exp(-(α / 2) * (x - c)²)`:
  have hanti : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -(1 / α) * Real.exp (-(α / 2) * (y - c) ^ 2)) (ψ x) x := fun x => by
    have hsub : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hs : HasDerivAt (fun y : ℝ => -(α / 2) * (y - c) ^ 2) (-(α * (x - c))) x := by
      convert (hsub.pow 2).const_mul (-(α / 2)) using 1; ring
    convert hs.exp.const_mul (-(1 / α)) using 1; dsimp only [ψ]; field_simp [hα.ne']
  have hint_val : ∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), ψ x
      = (1 / α) * (Real.exp (-(α / 2) * ((A : ℝ) - 1 / 2 - c) ^ 2)
          - Real.exp (-(α / 2) * ((B : ℝ) + 1 / 2 - c) ^ 2)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (A : ℝ) - 1 / 2) (b := (B : ℝ) + 1 / 2)
      (fun x _ => hanti x)
      ((by unfold ψ; fun_prop : Continuous ψ).intervalIntegrable ((A : ℝ) - 1 / 2) ((B : ℝ) + 1 / 2))
    rw [hftc]; ring
  have hint_bd : |∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), ψ x|
      ≤ (2 / α) * Real.exp (-(α / 2) * R ^ 2) := by
    rw [hint_val, abs_mul, abs_of_pos (one_div_pos.mpr hα)]
    have hsqA : R ^ 2 ≤ ((A : ℝ) - 1 / 2 - c) ^ 2 := by nlinarith [hA, hR]
    have hsqB : R ^ 2 ≤ ((B : ℝ) + 1 / 2 - c) ^ 2 := by nlinarith [hB, hR]
    have heA : Real.exp (-(α / 2) * ((A : ℝ) - 1 / 2 - c) ^ 2) ≤ Real.exp (-(α / 2) * R ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have heB : Real.exp (-(α / 2) * ((B : ℝ) + 1 / 2 - c) ^ 2) ≤ Real.exp (-(α / 2) * R ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have habs_sub : |Real.exp (-(α / 2) * ((A : ℝ) - 1 / 2 - c) ^ 2) - Real.exp (-(α / 2) * ((B : ℝ) + 1 / 2 - c) ^ 2)|
        ≤ 2 * Real.exp (-(α / 2) * R ^ 2) := by
      rw [abs_le]; constructor <;> linarith [Real.exp_pos (-(α / 2) * ((A : ℝ) - 1 / 2 - c) ^ 2),
        Real.exp_pos (-(α / 2) * ((B : ℝ) + 1 / 2 - c) ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left habs_sub (one_div_pos.mpr hα).le
    linarith [show (1 / α) * (2 * Real.exp (-(α / 2) * R ^ 2)) = (2 / α) * Real.exp (-(α / 2) * R ^ 2) by ring]
  have htri : |∑ j ∈ Finset.Icc A B, ψ (j : ℝ)|
      ≤ |(∑ j ∈ Finset.Icc A B, ψ (j : ℝ)) - ∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), ψ x|
        + |∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), ψ x| := by
    have h := abs_add_le ((∑ j ∈ Finset.Icc A B, ψ (j : ℝ)) - ∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), ψ x)
      (∫ x in ((A : ℝ) - 1 / 2)..((B : ℝ) + 1 / 2), ψ x)
    rwa [sub_add_cancel] at h
  have h824 : 8 * Real.sqrt α / 24 = Real.sqrt α / 3 := by ring
  rw [h824] at hmid
  linarith

/-! ### Part 2: Large-Supply Parameter Asymptotics (`1 ≤ p log n ≤ 4`, `μ_a > n / L^{50}`) -/

/-- Elementary log bound: `Real.log x ≤ 2 * Real.sqrt x` for all `x > 0` (`log(√x) ≤ √x - 1`). -/
theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; norm_num
  linarith

/-- For `x ≥ 10 ^ 6`, `Real.log x ≤ x / 500` (since `2 √x ≤ x / 500` when `√x ≥ 1000`). -/
theorem log_le_div_500 {x : ℝ} (hx : (10 ^ 6 : ℝ) ≤ x) : Real.log x ≤ x / 500 := by
  have hx0 : 0 < x := by linarith
  have h1 := log_le_two_sqrt hx0
  have hsq : (1000 : ℝ) ≤ Real.sqrt x := by
    rw [show (1000 : ℝ) = Real.sqrt (10 ^ 6) by rw [show (10 ^ 6 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  nlinarith

/-- Bundled large-supply parameter inequalities for `1 ≤ p * L ≤ 4`, `μ_a > n / L^{50}`, and `L ≥ 10^6`. -/
structure V3LargeSupplyBounds (n : ℕ) (p : ℝ) : Prop where
  L_ge : (10 ^ 6 : ℝ) ≤ v3L n
  q_lo : 1 / v3L n ≤ v3q p
  q_hi : v3q p ≤ (401 / 100 : ℝ) / v3L n
  H_lo : v3L n / (401 / 100 : ℝ) ≤ v3H p
  H_hi : v3H p ≤ v3L n
  s0_lo : 2 * v3H p * (v3L n - 2 * Real.log (v3L n) - 2) ≤ v3S0 n p
  s0_hi : v3S0 n p ≤ 2 * v3H p * (v3L n - 2 * Real.log (v3L n) + 2)
  s0_range_lo : (v3L n) ^ 2 / 3 ≤ v3S0 n p
  s0_range_hi : v3S0 n p ≤ 2 * (v3L n) ^ 2
  D_eq : v3D n p = (v3S0 n p) ^ 2 / (2 * v3H p)
  D_lo : (v3L n) ^ 3 / 4 ≤ v3D n p
  D_hi : v3D n p ≤ 2 * (v3L n) ^ 3
  a_lo : v3S0 n p + 2 * v3H p - 3 ≤ (v3ACut n p : ℝ)
  a_hi : (v3ACut n p : ℝ) ≤ v3S0 n p + 2 * v3H p + 4
  a_nat_lo : 1000 ≤ v3ACut n p
  a_nat_hi : (v3ACut n p : ℝ) ≤ (21 / 10 : ℝ) * (v3L n) ^ 2
  mu_hi : v3Mu n p (v3ACut n p) ≤ 10 * (n : ℝ) / ((v3ACut n p : ℝ) * Real.log (v3L n))
  exp_neg_qa_le : Real.exp (-(v3q p) * (v3ACut n p : ℝ)) ≤ 20 * (v3ACut n p : ℝ) * (v3L n) ^ 50 / (n : ℝ) ^ 2
  TProxy_le : v3TProxy n p (v3ACut n p) ≤ 10 ^ 4 * Real.sqrt (n : ℝ) / ((v3L n) ^ 2 * Real.sqrt (v3L n))
  RProxy_le : v3RProxy n p (v3ACut n p) ≤ (v3L n) ^ 47
  rho_le : v3RhoProxy n p ≤ (v3L n) ^ 49 / Real.sqrt (n : ℝ)

set_option maxHeartbeats 800000 in
/-- **Master Parameter Derivation Lemma for the Large-Supply Regime:**
Every `(n, p)` with `10^6 ≤ v3L n`, `1 ≤ p * v3L n ≤ 4`, and `n / L^{50} < v3Mu n p (v3ACut n p)`
satisfies `V3LargeSupplyBounds n p`! -/
theorem v3LargeSupplyBounds_of_hyp {n : ℕ} {p : ℝ}
    (hL : (10 ^ 6 : ℝ) ≤ v3L n)
    (hp_lo : 1 ≤ p * v3L n) (hp_hi : p * v3L n ≤ 4)
    (hmu_lo : (n : ℝ) / (v3L n) ^ 50 < v3Mu n p (v3ACut n p)) :
    V3LargeSupplyBounds n p := by
  set L := v3L n
  set q := v3q p
  set H := v3H p
  set s₀ := v3S0 n p
  set D := v3D n p
  set a := v3ACut n p
  set μ := v3Mu n p a
  have hL_pos : 0 < L := by linarith
  have hlogL_le : Real.log L ≤ L / 500 := log_le_div_500 hL
  have hlogL_ge : 10 ≤ Real.log L := by
    have h1 : Real.exp 10 ≤ (10 ^ 6 : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h10]
      have := pow_le_pow_left₀ (Real.exp_pos 1).le he3 10
      norm_num at this ⊢; linarith
    have h2 : (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
    rw [h2]; exact Real.log_le_log (Real.exp_pos 10) (h1.trans hL)
  have hlogL_pos : 0 < Real.log L := by linarith
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    subst hn0; simp [L, v3L] at hL; linarith
  have hn_exp : (n : ℝ) = Real.exp L := (Real.exp_log hn_pos_r).symm
  have hn_ge2 : 2 ≤ n := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by
      rw [hn_exp]; have := Real.add_one_le_exp L; linarith
    exact_mod_cast h2
  have hp_pos : 0 < p := by nlinarith
  have hp_le_4L : p ≤ 4 / L := (le_div_iff₀ hL_pos).mpr hp_hi
  have hp_ge_1L : 1 / L ≤ p := (div_le_iff₀ hL_pos).mpr (by linarith)
  have hp_le_half : p ≤ 1 / 2 := hp_le_4L.trans (by rw [div_le_iff₀ hL_pos]; linarith)
  have hp_lt1 : p < 1 := by linarith
  have hq_pos : 0 < q := v3q_pos hp_pos hp_lt1
  have hq_lo : 1 / L ≤ q := hp_ge_1L.trans (v3q_ge_p hp_lt1)
  have hq_hi : q ≤ (401 / 100 : ℝ) / L := by
    have h1 : q ≤ p + p ^ 2 := v3q_le_p_add_sq hp_pos.le hp_le_half
    have h2 : p ^ 2 ≤ (4 / L) ^ 2 := pow_le_pow_left₀ hp_pos.le hp_le_4L 2
    have h3 : (4 / L) ^ 2 ≤ (1 / 100 : ℝ) / L := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hL_pos) hL_pos]; nlinarith only [hL]
    have h4 : 4 / L + (1 / 100 : ℝ) / L = (401 / 100 : ℝ) / L := by ring
    linarith only [h1, h2, h3, h4, hp_le_4L]
  have hH_pos : 0 < H := v3H_pos hp_pos hp_lt1
  have hH_lo : L / (401 / 100 : ℝ) ≤ H := by
    dsimp only [H, v3H]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 401 / 100) hq_pos]
    have hmul := (le_div_iff₀ hL_pos).mp hq_hi
    linarith only [hmul]
  have hH_hi : H ≤ L := by
    dsimp only [H, v3H]
    rw [div_le_iff₀ hq_pos]
    have hmul := (div_le_iff₀ hL_pos).mp hq_lo
    linarith only [hmul]
  have hH_mul_q : H * q = 1 := by dsimp only [H, v3H]; exact one_div_mul_cancel hq_pos.ne'
  -- Bounds on `s₀`:
  have hs0_spec := v3S0_spec hn_ge2 hp_pos hp_lt1
  have hs0_pos : 0 < s₀ := hs0_spec.1
  have hs0_eq : s₀ = 2 * H * Real.log ((n : ℝ) / s₀) := hs0_spec.2.2
  have hs0_ge_HL : H * L ≤ s₀ := by
    by_contra hlt; push Not at hlt
    have hdiv : (n : ℝ) / (H * L) < (n : ℝ) / s₀ := div_lt_div_of_pos_left hn_pos_r hs0_pos hlt
    have hlog : Real.log ((n : ℝ) / (H * L)) < Real.log ((n : ℝ) / s₀) :=
      Real.log_lt_log (div_pos hn_pos_r (mul_pos hH_pos hL_pos)) hdiv
    have hlog_HL : Real.log ((n : ℝ) / (H * L)) = L - Real.log H - Real.log L := by
      rw [Real.log_div hn_pos_r.ne' (mul_pos hH_pos hL_pos).ne', Real.log_mul hH_pos.ne' hL_pos.ne']
      change L - (Real.log H + Real.log L) = L - Real.log H - Real.log L; ring
    have hlogH : Real.log H ≤ Real.log L := Real.log_le_log hH_pos hH_hi
    have hge_half : L / 2 ≤ Real.log ((n : ℝ) / (H * L)) := by rw [hlog_HL]; linarith only [hlogH, hlogL_le, hL]
    nlinarith only [hs0_eq, hlog, hge_half, hH_pos, hlt]
  have hs0_le_2HL : s₀ ≤ 2 * H * L := by
    have hs0_ge1 : 1 ≤ s₀ := by nlinarith only [hs0_ge_HL, hH_lo, hL]
    have hdiv : (n : ℝ) / s₀ ≤ (n : ℝ) := div_le_self hn_pos_r.le hs0_ge1
    have hlog : Real.log ((n : ℝ) / s₀) ≤ L := Real.log_le_log (div_pos hn_pos_r hs0_pos) hdiv
    nlinarith only [hs0_eq, hlog, hH_pos]
  have hlogs0_lo : 2 * Real.log L - 2 ≤ Real.log s₀ := by
    have h1 : L ^ 2 / (401 / 100 : ℝ) ≤ s₀ := by
      have hmul := mul_le_mul_of_nonneg_right hH_lo hL_pos.le
      have hrew : L / (401 / 100 : ℝ) * L = L ^ 2 / (401 / 100 : ℝ) := by ring
      linarith only [hmul, hrew, hs0_ge_HL]
    have h2 : Real.log (L ^ 2 / (401 / 100 : ℝ)) ≤ Real.log s₀ := Real.log_le_log (by positivity) h1
    rw [Real.log_div (pow_ne_zero 2 hL_pos.ne') (by norm_num), Real.log_pow] at h2
    have hlog401 : Real.log (401 / 100 : ℝ) ≤ 2 := by
      have : (401 / 100 : ℝ) ≤ Real.exp 2 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
      calc Real.log (401 / 100 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
        _ = 2 := Real.log_exp 2
    push_cast at h2; linarith only [h2, hlog401]
  have hlogs0_hi : Real.log s₀ ≤ 2 * Real.log L + 2 := by
    have h1 : s₀ ≤ 2 * L ^ 2 := by nlinarith only [hs0_le_2HL, hH_hi, hL_pos]
    have h2 : Real.log s₀ ≤ Real.log (2 * L ^ 2) := Real.log_le_log hs0_pos h1
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow] at h2
    have hlog2 : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast at h2; linarith only [h2, hlog2]
  have hlog_n_eq_L : Real.log (n : ℝ) = L := rfl
  have hs0_lo : 2 * H * (L - 2 * Real.log L - 2) ≤ s₀ := by
    rw [hs0_eq, Real.log_div hn_pos_r.ne' hs0_pos.ne', hlog_n_eq_L]; nlinarith only [hH_pos, hlogs0_hi]
  have hs0_hi : s₀ ≤ 2 * H * (L - 2 * Real.log L + 2) := by
    rw [hs0_eq, Real.log_div hn_pos_r.ne' hs0_pos.ne', hlog_n_eq_L]; nlinarith only [hH_pos, hlogs0_lo]
  have hs0_range_lo : L ^ 2 / 3 ≤ s₀ := by
    have h1 : (99 / 100 : ℝ) * L ≤ L - 2 * Real.log L - 2 := by linarith only [hlogL_le, hL]
    have h2 : 2 * (L / (401 / 100 : ℝ)) * ((99 / 100 : ℝ) * L) ≤ 2 * H * (L - 2 * Real.log L - 2) := by
      nlinarith only [hH_lo, h1, hL_pos]
    have h3 : L ^ 2 / 3 ≤ 2 * (L / (401 / 100 : ℝ)) * ((99 / 100 : ℝ) * L) := by
      have : 2 * (L / (401 / 100 : ℝ)) * ((99 / 100 : ℝ) * L) - L ^ 2 / 3
          = (198 / 401 - 1 / 3 : ℝ) * L ^ 2 := by ring
      nlinarith only [this, sq_nonneg L]
    linarith only [hs0_lo, h2, h3]
  have hs0_range_hi : s₀ ≤ 2 * L ^ 2 := by nlinarith only [hs0_le_2HL, hH_hi, hL_pos]
  -- Bounds on `D`:
  have hD_eq : D = s₀ ^ 2 / (2 * H) := by
    dsimp only [D, v3D]
    have hlog_eq : Real.log ((n : ℝ) / s₀) = s₀ / (2 * H) := by
      rw [eq_div_iff (by positivity : 2 * H ≠ 0)]; linarith only [hs0_eq]
    rw [hlog_eq]; ring
  have hD_lo : L ^ 3 / 4 ≤ D := by
    rw [hD_eq, le_div_iff₀ (by positivity)]
    have h1 : (99 / 100 : ℝ) * L ≤ L - 2 * Real.log L - 2 := by linarith only [hlogL_le, hL]
    have h2 : (198 / 100 : ℝ) * H * L ≤ s₀ := by nlinarith only [hs0_lo, h1, hH_pos]
    have h3 : ((198 / 100 : ℝ) * H * L) ^ 2 ≤ s₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have h4 : ((198 / 100 : ℝ) * H * L) ^ 2 = (39204 / 10000 : ℝ) * H ^ 2 * L ^ 2 := by ring
    have h5 : L ^ 3 / 4 * (2 * H) ≤ (39204 / 10000 : ℝ) * H ^ 2 * L ^ 2 := by
      have hH2 : (L / (401 / 100 : ℝ)) * (H * L ^ 2) ≤ H * (H * L ^ 2) :=
        mul_le_mul_of_nonneg_right hH_lo (mul_nonneg hH_pos.le (sq_nonneg L))
      have hrew1 : (L / (401 / 100 : ℝ)) * (H * L ^ 2) = (100 / 401 : ℝ) * (H * L ^ 3) := by ring
      have hrew2 : H * (H * L ^ 2) = H ^ 2 * L ^ 2 := by ring
      have hrew3 : L ^ 3 / 4 * (2 * H) = (1 / 2 : ℝ) * (H * L ^ 3) := by ring
      have hHL3 : 0 ≤ H * L ^ 3 := by positivity
      linarith only [hH2, hrew1, hrew2, hrew3, hHL3]
    linarith only [h3, h4, h5]
  have hD_hi : D ≤ 2 * L ^ 3 := by
    dsimp only [D, v3D]
    have hlog : Real.log ((n : ℝ) / s₀) ≤ L := by
      rw [Real.log_div hn_pos_r.ne' hs0_pos.ne', hlog_n_eq_L]
      linarith only [show 0 ≤ Real.log s₀ from Real.log_nonneg (by nlinarith only [hs0_range_lo, hL])]
    nlinarith only [hs0_range_hi, hlog, hs0_pos, hL_pos]
  -- Bounds on `a = v3ACut n p` and `μ = v3Mu n p a`:
  have hL50_lt_n : (L ^ 50 : ℝ) < (n : ℝ) := by
    have h1 : 50 * Real.log L < L := by linarith only [hlogL_le, hL]
    have h2 : Real.exp (((50 : ℕ) : ℝ) * Real.log L) < Real.exp L := by
      push_cast; exact Real.exp_lt_exp.mpr h1
    rw [Real.exp_natCast_mul, Real.exp_log hL_pos, ← hn_exp] at h2
    exact h2
  have hmu_gt1 : 1 < μ := lt_trans ((one_lt_div (pow_pos hL_pos 50)).mpr hL50_lt_n) hmu_lo
  have hmu_pos : 0 < μ := by linarith only [hmu_gt1]
  have ha_le_n : a ≤ n := by
    dsimp only [a, v3ACut]
    refine Finset.sup_le fun j hj => ?_
    have hmem := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    dsimp only [id]; omega
  have ha_pos_nat : 1 ≤ a := by
    by_contra h0; push Not at h0
    have ha0 : a = 0 := by omega
    have hmu0 : μ = 1 := by dsimp only [μ, v3Mu]; rw [ha0]; simp
    linarith only [hmu_gt1, hmu0]
  have ha_pos_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos_nat
  -- Upper bound on `q * (a - 1) / 2` from `1 < μ_a ≤ (e * n / a)^a * exp(-q * a(a-1)/2)`:
  have hchoose_le : ∀ m : ℕ, 1 ≤ m → (n.choose m : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := fun m hm => by
    have h1 : n.choose m * m.factorial ≤ n ^ m := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n m
    have h1r : (n.choose m : ℝ) * (m.factorial : ℝ) ≤ (n : ℝ) ^ m := by exact_mod_cast h1
    have hfac := pow_div_exp_le_factorial m
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hpow_pos : (0 : ℝ) < ((m : ℝ) / Real.exp 1) ^ m := pow_pos (div_pos hm_pos (Real.exp_pos 1)) m
    have hmul : (n.choose m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m ≤ (n : ℝ) ^ m :=
      (mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)).trans h1r
    calc (n.choose m : ℝ)
        ≤ (n : ℝ) ^ m / ((m : ℝ) / Real.exp 1) ^ m := (le_div_iff₀ hpow_pos).mpr hmul
      _ = (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by rw [← div_pow]; congr 1; field_simp [(Real.exp_pos 1).ne', hm_pos.ne']
  have hqa_upper : q * ((a : ℝ) - 1) / 2 ≤ Real.log ((n : ℝ) / (a : ℝ)) + 1 := by
    have hmu_ub : μ ≤ (Real.exp 1 * (n : ℝ) / (a : ℝ)) ^ a * Real.exp (-q * (a.choose 2 : ℝ)) := by
      dsimp only [μ, v3Mu]
      have h1p : (1 - p) ^ (a.choose 2) = Real.exp (-q * (a.choose 2 : ℝ)) := by
        dsimp only [q, v3q]; rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log (by linarith only [hp_lt1])]
      rw [h1p]
      exact mul_le_mul_of_nonneg_right (hchoose_le a ha_pos_nat) (Real.exp_pos _).le
    have hlog_pos : 0 < Real.log μ := Real.log_pos hmu_gt1
    have hlog_ub : Real.log μ ≤ (a : ℝ) * (1 + Real.log ((n : ℝ) / (a : ℝ))) - q * (a.choose 2 : ℝ) := by
      have h1 := Real.log_le_log hmu_pos hmu_ub
      rw [Real.log_mul (pow_ne_zero a (by positivity)) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
        show Real.exp 1 * (n : ℝ) / (a : ℝ) = Real.exp 1 * ((n : ℝ) / (a : ℝ)) by ring,
        Real.log_mul (Real.exp_pos 1).ne' (div_pos hn_pos_r ha_pos_r).ne', Real.log_exp] at h1
      linarith only [h1]
    have hch2 : (a.choose 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
      have hnat := Nat.two_mul_choose_two a
      have hcast : 2 * (a.choose 2 : ℝ) = (a : ℝ) * ((a - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub ha_pos_nat, Nat.cast_one] at hcast; linarith only [hcast]
    rw [hch2] at hlog_ub
    have hmul : (a : ℝ) * (q * ((a : ℝ) - 1) / 2) ≤ (a : ℝ) * (Real.log ((n : ℝ) / (a : ℝ)) + 1) := by
      linarith only [hlog_pos, hlog_ub]
    exact le_of_mul_le_mul_left hmul ha_pos_r
  -- Consequently `a < n` (in fact `a ≤ 2.1 * L^2`), so `v3Mu n p (a + 1) < 1 / log L`!
  have ha_le_21L2 : (a : ℝ) ≤ (21 / 10 : ℝ) * L ^ 2 := by
    have hlog_le : Real.log ((n : ℝ) / (a : ℝ)) ≤ L := by
      rw [Real.log_div hn_pos_r.ne' ha_pos_r.ne', hlog_n_eq_L]
      linarith only [Real.log_nonneg (show (1 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha_pos_nat)]
    have h1 : (a : ℝ) - 1 ≤ 2 * H * (L + 1) := by
      have h2 := mul_le_mul_of_nonneg_left hqa_upper (show 0 ≤ 2 * H by positivity)
      have h3 : 2 * H * (q * ((a : ℝ) - 1) / 2) = (a : ℝ) - 1 := by
        calc 2 * H * (q * ((a : ℝ) - 1) / 2) = (H * q) * ((a : ℝ) - 1) := by ring
          _ = (a : ℝ) - 1 := by rw [hH_mul_q, one_mul]
      nlinarith only [h2, h3, hlog_le, hH_pos]
    nlinarith only [h1, hH_hi, hL]
  have ha_lt_n : a < n := by
    have h1 : (a : ℝ) < (n : ℝ) := by
      have h2 : (21 / 10 : ℝ) * L ^ 2 < L ^ 50 := by
        have hL2 : (10 ^ 12 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
        have hL48 : (10 : ℝ) ≤ L ^ 48 := le_trans (by linarith only [hL])
          (pow_le_pow_right₀ (show (1 : ℝ) ≤ L by linarith only [hL]) (show 1 ≤ 48 by norm_num) |> fun h => by simpa only [pow_one] using h)
        have hsplit : L ^ 50 = L ^ 2 * L ^ 48 := by ring
        nlinarith only [hL2, hL48, hsplit]
      linarith only [ha_le_21L2, h2, hL50_lt_n]
    exact_mod_cast h1
  have hmu_succ_lt : v3Mu n p (a + 1) < 1 / Real.log L := by
    by_contra hge; push Not at hge
    have hmem : a + 1 ∈ (Finset.range (n + 1)).filter (fun j => 1 / Real.log L ≤ v3Mu n p j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
    have hle := Finset.le_sup (f := id) hmem
    change a + 1 ≤ a at hle
    omega
  -- Exact ratio `v3Mu n p (a + 1) = μ * ((n - a) / (a + 1)) * exp(-q * a)`:
  have hmu_ratio : v3Mu n p (a + 1) = μ * (((n - a : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * Real.exp (-q * (a : ℝ)) := by
    dsimp only [μ, v3Mu]
    have hch_step : (n.choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) = (n.choose a : ℝ) * ((n - a : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n a
    have hch2_step : (a + 1).choose 2 = a.choose 2 + a := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have hexp_eq : (1 - p) ^ a = Real.exp (-q * (a : ℝ)) := by
      dsimp only [q, v3q]; rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log (by linarith only [hp_lt1])]
    rw [hch2_step, pow_add, hexp_eq]
    have ha1_ne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hch_div : (n.choose (a + 1) : ℝ) = (n.choose a : ℝ) * (((n - a : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
      field_simp [ha1_ne]; linarith only [hch_step]
    rw [hch_div]; ring
  -- Lower bound `exp(-q * a) ≥ exp(-2 - q) * (a / n)^2` from `hqa_upper`:
  have hexp_qa_lo : Real.exp (-2 - q) * ((a : ℝ) / (n : ℝ)) ^ 2 ≤ Real.exp (-q * (a : ℝ)) := by
    have h1 : q * (a : ℝ) ≤ 2 * Real.log ((n : ℝ) / (a : ℝ)) + 2 + q := by linarith only [hqa_upper]
    have h2 : Real.exp (-(2 * Real.log ((n : ℝ) / (a : ℝ)) + 2 + q)) ≤ Real.exp (-q * (a : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [h1])
    have h3 : Real.exp (-(2 * Real.log ((n : ℝ) / (a : ℝ)) + 2 + q))
        = Real.exp (-2 - q) * ((a : ℝ) / (n : ℝ)) ^ 2 := by
      rw [show -(2 * Real.log ((n : ℝ) / (a : ℝ)) + 2 + q) = (-2 - q) + 2 * Real.log ((a : ℝ) / (n : ℝ)) by
        rw [Real.log_div ha_pos_r.ne' hn_pos_r.ne', Real.log_div hn_pos_r.ne' ha_pos_r.ne']; ring,
        Real.exp_add, show (2 : ℝ) * Real.log ((a : ℝ) / (n : ℝ)) = ((2 : ℕ) : ℝ) * Real.log ((a : ℝ) / (n : ℝ)) by norm_num,
        Real.exp_natCast_mul, Real.exp_log (div_pos ha_pos_r hn_pos_r)]
    rwa [h3] at h2
  -- Also upper bound `exp(-q * a) ≤ 20 * a * L^{50} / n^2` from `μ_{a+1} < 1` and `μ_a > n / L^{50}`:
  have hna_ge_half : (n : ℝ) / 2 ≤ ((n - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub ha_le_n]
    have hL50 : (42 / 10 : ℝ) * L ^ 2 < L ^ 50 := by
      have hL2 : (10 ^ 12 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
      have hL48 : (10 : ℝ) ≤ L ^ 48 := le_trans (by linarith only [hL])
        (pow_le_pow_right₀ (show (1 : ℝ) ≤ L by linarith only [hL]) (show 1 ≤ 48 by norm_num) |> fun h => by simpa only [pow_one] using h)
      have hsplit : L ^ 50 = L ^ 2 * L ^ 48 := by ring
      nlinarith only [hL2, hL48, hsplit]
    linarith only [ha_le_21L2, hL50, hL50_lt_n]
  have hexp_neg_qa_le : Real.exp (-q * (a : ℝ)) ≤ 20 * (a : ℝ) * L ^ 50 / (n : ℝ) ^ 2 := by
    have hmu1 : v3Mu n p (a + 1) < 1 := hmu_succ_lt.trans ((div_lt_one hlogL_pos).mpr (by linarith only [hlogL_ge]))
    rw [hmu_ratio] at hmu1
    have hrat_ge : (n : ℝ) / (4 * (a : ℝ)) ≤ ((n - a : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) := by
      have ha1_le : ((a + 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
        have : a + 1 ≤ 2 * a := by omega
        exact_mod_cast this
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hna_ge_half, ha1_le, hn_pos_r, ha_pos_r]
    have hprod_ge : ((n : ℝ) / L ^ 50) * ((n : ℝ) / (4 * (a : ℝ))) * Real.exp (-q * (a : ℝ)) < 1 := by
      have h1 : ((n : ℝ) / L ^ 50) * ((n : ℝ) / (4 * (a : ℝ))) ≤ μ * (((n - a : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) :=
        mul_le_mul hmu_lo.le hrat_ge (by positivity) hmu_pos.le
      nlinarith only [h1, hmu1, Real.exp_pos (-q * (a : ℝ))]
    rw [le_div_iff₀ (sq_pos_of_pos hn_pos_r)]
    have hrew : ((n : ℝ) / L ^ 50) * ((n : ℝ) / (4 * (a : ℝ))) * Real.exp (-q * (a : ℝ))
        = (Real.exp (-q * (a : ℝ)) * (n : ℝ) ^ 2) / (4 * (a : ℝ) * L ^ 50) := by ring
    rw [hrew, div_lt_one (by positivity)] at hprod_ge
    linarith only [hprod_ge, show 0 < (a : ℝ) * L ^ 50 by positivity]
  -- Lower bound `a ≥ 1000` (and `s₀ + 2 H - 3 ≤ a ≤ s₀ + 2 H + 4`):
  have ha_ge_s0 : s₀ + 2 * H - 3 ≤ (a : ℝ) := by
    have hmu_lt1 : v3Mu n p (a + 1) < 1 := hmu_succ_lt.trans ((div_lt_one hlogL_pos).mpr (by linarith only [hlogL_ge]))
    have hna1 : a + 1 ≤ n := by omega
    have hch_lb : (((n - (a + 1) : ℕ) : ℝ) ^ (a + 1)) / ((a + 1).factorial : ℝ) ≤ (n.choose (a + 1) : ℝ) := by
      have hdesc_all : ∀ m : ℕ, (n - m) ^ m ≤ n.descFactorial m := fun m => by
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Nat.descFactorial_succ, pow_succ, mul_comm (n - k)]
          exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) k).trans ih) (by omega)
      have hcast : (((n - (a + 1) : ℕ) : ℝ) ^ (a + 1)) ≤ (n.descFactorial (a + 1) : ℝ) := by
        exact_mod_cast hdesc_all (a + 1)
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (a + 1)))]
      have hcf : (n.choose (a + 1) : ℝ) * ((a + 1).factorial : ℝ) = (n.descFactorial (a + 1) : ℝ) := by
        have hnat : n.choose (a + 1) * (a + 1).factorial = n.descFactorial (a + 1) := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact_mod_cast hnat
      linarith only [hcast, hcf]
    have hfac_ub := v3_factorial_le_stirling (b := a + 1) (by omega)
    have h1p : (1 - p) ^ ((a + 1).choose 2) = Real.exp (-q * (((a + 1).choose 2 : ℕ) : ℝ)) := by
      dsimp only [q, v3q]; rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log (by linarith only [hp_lt1])]
    have hch2_a1 : (((a + 1).choose 2 : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) * (a : ℝ) / 2 := by
      have hnat := Nat.two_mul_choose_two (a + 1)
      have hcast : 2 * (((a + 1).choose 2 : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) * (a : ℝ) := by exact_mod_cast hnat
      linarith only [hcast]
    have hn_sub_pos : (0 : ℝ) < ((n - (a + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hna1]; push_cast
      have hL50 : (42 / 10 : ℝ) * L ^ 2 < L ^ 50 := by
        have hL2 : (10 ^ 12 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
        have hL48 : (10 : ℝ) ≤ L ^ 48 := le_trans (by linarith only [hL])
          (pow_le_pow_right₀ (show (1 : ℝ) ≤ L by linarith only [hL]) (show 1 ≤ 48 by norm_num) |> fun h => by simpa only [pow_one] using h)
        have hsplit : L ^ 50 = L ^ 2 * L ^ 48 := by ring
        nlinarith only [hL2, hL48, hsplit]
      have hL2_big : (1 : ℝ) < L ^ 2 := by nlinarith only [hL]
      linarith only [ha_le_21L2, hL50, hL50_lt_n, hL2_big]
    have hlb_mu : (((n - (a + 1) : ℕ) : ℝ) ^ (a + 1))
        / (Real.exp 1 * ((a + 1 : ℕ) : ℝ) * (((a + 1 : ℕ) : ℝ) / Real.exp 1) ^ (a + 1))
        * Real.exp (-q * (((a + 1 : ℕ) : ℝ) * (a : ℝ) / 2)) < 1 := by
      have h1 : (((n - (a + 1) : ℕ) : ℝ) ^ (a + 1))
            / (Real.exp 1 * ((a + 1 : ℕ) : ℝ) * (((a + 1 : ℕ) : ℝ) / Real.exp 1) ^ (a + 1))
          ≤ (n.choose (a + 1) : ℝ) :=
        (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac_ub).trans hch_lb
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-q * (((a + 1 : ℕ) : ℝ) * (a : ℝ) / 2))).le
      dsimp only [v3Mu] at hmu_lt1
      rw [h1p, hch2_a1] at hmu_lt1
      linarith only [h2, hmu_lt1]
    have hlog_neg := Real.log_neg (by positivity) hlb_mu
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_div (pow_ne_zero _ hn_sub_pos.ne') (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_pow, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_exp] at hlog_neg
    have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
    have hqa_lo : Real.log ((n - (a + 1) : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) + 1
        - (1 + Real.log ((a + 1 : ℕ) : ℝ)) / ((a + 1 : ℕ) : ℝ) < q * (a : ℝ) / 2 := by
      have h1 : ((a + 1 : ℕ) : ℝ) * (Real.log ((n - (a + 1) : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) + 1 - q * (a : ℝ) / 2)
          < 1 + Real.log ((a + 1 : ℕ) : ℝ) := by linarith only [hlog_neg]
      have h2 : Real.log ((n - (a + 1) : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) + 1 - q * (a : ℝ) / 2
          < (1 + Real.log ((a + 1 : ℕ) : ℝ)) / ((a + 1 : ℕ) : ℝ) :=
        (lt_div_iff₀' ha1_pos).mpr h1
      linarith only [h2]
    -- First deduce `a ≥ s₀` (hence `a ≥ L^2 / 3 ≥ 1000`):
    have hlog_n_sub : L - 1 / (50 * L) ≤ Real.log ((n - (a + 1) : ℕ) : ℝ) := by
      have hratio : 1 - 1 / (100 * L) ≤ ((n - (a + 1) : ℕ) : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub hna1, sub_div, div_self hn_pos_r.ne']
        have h1 : ((a + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (100 * L) := by
          rw [div_le_div_iff₀ hn_pos_r (by positivity)]
          have : 100 * L * ((a + 1 : ℕ) : ℝ) ≤ L ^ 50 := by
            push_cast
            have hL47 : (1000 : ℝ) ≤ L ^ 47 := le_trans (by linarith only [hL])
              (pow_le_pow_right₀ (show (1 : ℝ) ≤ L by linarith only [hL]) (show 1 ≤ 47 by norm_num) |> fun h => by simpa only [pow_one] using h)
            have hsplit : L ^ 50 = L ^ 3 * L ^ 47 := by ring
            have hL2 : (10 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
            have h3 : (a : ℝ) + 1 ≤ 3 * L ^ 2 := by linarith only [ha_le_21L2, hL2]
            have h4 : 100 * L * ((a : ℝ) + 1) ≤ 300 * L ^ 3 := by nlinarith only [h3, hL_pos]
            have hL3_pos : 0 < L ^ 3 := pow_pos hL_pos 3
            nlinarith only [h4, hL47, hsplit, hL3_pos]
          linarith only [this, hL50_lt_n]
        linarith only [h1]
      have hlog1 : Real.log (1 - 1 / (100 * L)) ≥ -(1 / (50 * L)) := by
        have hle := le_log_one_sub_quad (show (0 : ℝ) ≤ 1 / (100 * L) by positivity)
          (show 1 / (100 * L) ≤ 1 / 2 by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hL])
        have hsq : (1 / (100 * L)) ^ 2 ≤ 1 / (100 * L) := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hL]
        linarith only [hle, hsq, show (1 / (100 * L)) + (1 / (100 * L)) = 1 / (50 * L) by ring]
      have hlog_div : Real.log (((n - (a + 1) : ℕ) : ℝ) / (n : ℝ)) = Real.log ((n - (a + 1) : ℕ) : ℝ) - L := by
        rw [Real.log_div hn_sub_pos.ne' hn_pos_r.ne', hlog_n_eq_L]
      have hlog_mono := Real.log_le_log (by rw [sub_pos]; rw [div_lt_one (by positivity)]; linarith only [hL]) hratio
      linarith only [hlog1, hlog_div, hlog_mono]
    have hlog_a1_le : Real.log ((a + 1 : ℕ) : ℝ) ≤ 2 * Real.log L + 2 := by
      have h1 : ((a + 1 : ℕ) : ℝ) ≤ 3 * L ^ 2 := by
        push_cast; have hL2 : (10 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
        linarith only [ha_le_21L2, hL2]
      have h2 := Real.log_le_log ha1_pos h1
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow] at h2
      have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      norm_num at h2 ⊢; linarith only [h2, hlog3]
    have ha_ge_1000 : (1000 : ℝ) ≤ (a : ℝ) := by
      by_contra hlt; push Not at hlt
      have hlog_small : Real.log ((a + 1 : ℕ) : ℝ) ≤ 10 := by
        have h1 : ((a + 1 : ℕ) : ℝ) ≤ 1001 := by push_cast; linarith only [hlt]
        have h2 : (1001 : ℝ) ≤ Real.exp 10 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 6
          norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
        calc Real.log ((a + 1 : ℕ) : ℝ) ≤ Real.log (Real.exp 10) := Real.log_le_log ha1_pos (h1.trans h2)
          _ = 10 := Real.log_exp 10
      have hdiv_le : (1 + Real.log ((a + 1 : ℕ) : ℝ)) / ((a + 1 : ℕ) : ℝ) ≤ 11 := by
        rw [div_le_iff₀ ha1_pos]; have h1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ a + 1 by omega)
        nlinarith only [hlog_small, h1]
      have hqa_big : L / 2 ≤ q * (a : ℝ) / 2 := by
        have h1 : 1 / (50 * L) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hL]
        linarith only [hqa_lo, hlog_n_sub, hlog_small, hdiv_le, h1, hL]
      have hqa_small : q * (a : ℝ) / 2 ≤ ((401 / 100 : ℝ) / L) * 1000 / 2 := by
        nlinarith only [hq_hi, hlt, hq_pos, ha_pos_r]
      have h1 : ((401 / 100 : ℝ) / L) * 1000 / 2 < L / 2 := by
        rw [div_mul_eq_mul_div, div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hL]
      linarith only [hqa_big, hqa_small, h1]
    have hq_s0 : q * s₀ / 2 = L - Real.log s₀ := by
      have h1 := hs0_eq
      rw [Real.log_div hn_pos_r.ne' hs0_pos.ne', hlog_n_eq_L] at h1
      have h2 := congrArg (fun x => q * x / 2) h1
      have h3 : q * (2 * H * (L - Real.log s₀)) / 2 = (H * q) * (L - Real.log s₀) := by ring
      rw [h3, hH_mul_q, one_mul] at h2
      exact h2
    have herr_a1 : (1 + Real.log ((a + 1 : ℕ) : ℝ)) / ((a + 1 : ℕ) : ℝ) ≤ 1 / (50 * L) := by
      have hdiv_le1 : (1 + Real.log ((a + 1 : ℕ) : ℝ)) / ((a + 1 : ℕ) : ℝ) ≤ 1 := by
        have h2 := log_le_two_sqrt ha1_pos
        have hs10 : 30 ≤ Real.sqrt ((a + 1 : ℕ) : ℝ) := by
          rw [show (30 : ℝ) = Real.sqrt 900 by rw [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by push_cast; linarith only [ha_ge_1000])
        rw [div_le_one ha1_pos]
        have hsq := Real.sq_sqrt ha1_pos.le
        nlinarith only [h2, hs10, hsq]
      have hqa_ge : (98 / 100 : ℝ) * L ≤ q * (a : ℝ) / 2 := by
        have h1 : 1 / (50 * L) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hL]
        linarith only [hqa_lo, hlog_n_sub, hlog_a1_le, hdiv_le1, hlogL_le, h1, hL]
      have ha_ge_L2 : L ^ 2 / 3 ≤ (a : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hqa_ge (show 0 ≤ 2 * H by positivity)
        have h2 : 2 * H * (q * (a : ℝ) / 2) = (a : ℝ) := by
          calc _ = (H * q) * (a : ℝ) := by ring
            _ = (a : ℝ) := by rw [hH_mul_q, one_mul]
        rw [h2] at h1
        have h3 : 2 * (L / (401 / 100 : ℝ)) * ((98 / 100 : ℝ) * L) ≤ 2 * H * ((98 / 100 : ℝ) * L) := by
          nlinarith only [hH_lo, hL_pos]
        have h4 : L ^ 2 / 3 ≤ 2 * (L / (401 / 100 : ℝ)) * ((98 / 100 : ℝ) * L) := by
          have : 2 * (L / (401 / 100 : ℝ)) * ((98 / 100 : ℝ) * L) - L ^ 2 / 3
              = (196 / 401 - 1 / 3 : ℝ) * L ^ 2 := by ring
          nlinarith only [this, sq_nonneg L]
        linarith only [h1, h3, h4]
      rw [div_le_div_iff₀ ha1_pos (by positivity)]
      have h50 : 50 * L * (1 + (2 * Real.log L + 2)) ≤ L ^ 2 / 3 := by
        have : 1 + (2 * Real.log L + 2) ≤ L / 200 := by linarith only [hlogL_le, hL]
        nlinarith only [this, hL_pos]
      have hlog_cast : Real.log ((a : ℝ) + 1) ≤ 2 * Real.log L + 2 := by simpa using hlog_a1_le
      push_cast; nlinarith only [h50, ha_ge_L2, hlog_cast, hL_pos]
    have hsub_q : 1 - Real.log (((a + 1 : ℕ) : ℝ) / s₀) - 1 / (25 * L) < q * ((a : ℝ) - s₀) / 2 := by
      rw [Real.log_div ha1_pos.ne' hs0_pos.ne']
      have h25 : 1 / (50 * L) + 1 / (50 * L) = 1 / (25 * L) := by ring
      linarith only [hqa_lo, hq_s0, hlog_n_sub, herr_a1, h25]
    have hlog_ratio_le : Real.log (((a + 1 : ℕ) : ℝ) / s₀) ≤ ((a : ℝ) + 1 - s₀) / s₀ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha1_pos hs0_pos)
      have h2 : ((a + 1 : ℕ) : ℝ) / s₀ - 1 = ((a : ℝ) + 1 - s₀) / s₀ := by push_cast; field_simp [hs0_pos.ne']
      linarith only [h1, h2]
    have hmul_2H : 2 * H * (1 - ((a : ℝ) + 1 - s₀) / s₀ - 1 / (25 * L)) < (a : ℝ) - s₀ := by
      have hlt_in : 1 - ((a : ℝ) + 1 - s₀) / s₀ - 1 / (25 * L) < q * ((a : ℝ) - s₀) / 2 :=
        lt_of_le_of_lt (by linarith only [hlog_ratio_le]) hsub_q
      have h1 := mul_lt_mul_of_pos_left hlt_in (by positivity : 0 < 2 * H)
      have h2 : 2 * H * (q * ((a : ℝ) - s₀) / 2) = (a : ℝ) - s₀ := by
        calc _ = (H * q) * ((a : ℝ) - s₀) := by ring
          _ = (a : ℝ) - s₀ := by rw [hH_mul_q, one_mul]
      linarith only [h1, h2]
    have ha_le_s0_2H : (a : ℝ) ≤ s₀ + 2 * H + 4 := by
      by_contra hgt; push Not at hgt
      have hlog_pos_as : 0 ≤ Real.log ((a : ℝ) / s₀) := Real.log_nonneg ((one_le_div hs0_pos).mpr (by linarith only [hgt, hH_pos]))
      have h1 : q * ((a : ℝ) - 1 - s₀) / 2 ≤ 1 := by
        have hrew : Real.log ((n : ℝ) / (a : ℝ)) = L - Real.log (a : ℝ) := by
          rw [Real.log_div hn_pos_r.ne' ha_pos_r.ne', hlog_n_eq_L]
        have hlog_as : Real.log ((a : ℝ) / s₀) = Real.log (a : ℝ) - Real.log s₀ := Real.log_div ha_pos_r.ne' hs0_pos.ne'
        linarith only [hqa_upper, hq_s0, hrew, hlog_as, hlog_pos_as]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * H by positivity)
      have h3 : 2 * H * (q * ((a : ℝ) - 1 - s₀) / 2) = (a : ℝ) - 1 - s₀ := by
        calc _ = (H * q) * ((a : ℝ) - 1 - s₀) := by ring
          _ = (a : ℝ) - 1 - s₀ := by rw [hH_mul_q, one_mul]
      linarith only [h2, h3, hgt]
    have h2H_s0 : 2 * H * ((2 * H + 5) / s₀) ≤ (5 / 2 : ℝ) := by
      have h1 : 2 * H * (2 * H + 5) / s₀ ≤ (5 / 2 : ℝ) := by
        rw [div_le_iff₀ hs0_pos]
        have hs0_ge_198 : (198 / 100 : ℝ) * H * L ≤ s₀ := by
          have h1' : (99 / 100 : ℝ) * L ≤ L - 2 * Real.log L - 2 := by linarith only [hlogL_le, hL]
          nlinarith only [hs0_lo, h1', hH_pos]
        have hmul_25 : 2 * H * (2 * H + 5) ≤ (5 / 2 : ℝ) * ((198 / 100 : ℝ) * H * L) := by
          have : 2 * H + 5 ≤ (2475 / 1000 : ℝ) * L := by linarith only [hH_hi, hL]
          nlinarith only [this, hH_pos]
        linarith only [hs0_ge_198, hmul_25]
      linarith only [h1, show 2 * H * ((2 * H + 5) / s₀) = 2 * H * (2 * H + 5) / s₀ by ring]
    have h4HL : 2 * H * (1 / (25 * L)) ≤ (1 / 10 : ℝ) := by
      rw [show 2 * H * (1 / (25 * L)) = 2 * H / (25 * L) by ring, div_le_iff₀ (by positivity)]
      linarith only [hH_hi, hL]
    have h2H_sub : 2 * H * (((a : ℝ) + 1 - s₀) / s₀) ≤ (5 / 2 : ℝ) := by
      have h1 : ((a : ℝ) + 1 - s₀) / s₀ ≤ (2 * H + 5) / s₀ :=
        div_le_div_of_nonneg_right (by linarith only [ha_le_s0_2H]) hs0_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * H by positivity)
      linarith only [h2, h2H_s0]
    have hrew_hmul : 2 * H * (1 - ((a : ℝ) + 1 - s₀) / s₀ - 1 / (25 * L))
        = 2 * H - 2 * H * (((a : ℝ) + 1 - s₀) / s₀) - 2 * H * (1 / (25 * L)) := by ring
    linarith only [hmul_2H, hrew_hmul, h2H_sub, h4HL]
  have ha_hi : (a : ℝ) ≤ s₀ + 2 * H + 4 := by
    by_contra hgt; push Not at hgt
    have hlog_pos_as : 0 ≤ Real.log ((a : ℝ) / s₀) := Real.log_nonneg ((one_le_div hs0_pos).mpr (by linarith only [hgt, hH_pos]))
    have hq_s0 : q * s₀ / 2 = L - Real.log s₀ := by
      have h1 := hs0_eq; rw [Real.log_div hn_pos_r.ne' hs0_pos.ne', hlog_n_eq_L] at h1
      have h2 := congrArg (fun x => q * x / 2) h1
      have h3 : q * (2 * H * (L - Real.log s₀)) / 2 = (H * q) * (L - Real.log s₀) := by ring
      rw [h3, hH_mul_q, one_mul] at h2; exact h2
    have h1 : q * ((a : ℝ) - 1 - s₀) / 2 ≤ 1 := by
      have hrew : Real.log ((n : ℝ) / (a : ℝ)) = L - Real.log (a : ℝ) := by
        rw [Real.log_div hn_pos_r.ne' ha_pos_r.ne', hlog_n_eq_L]
      have hlog_as : Real.log ((a : ℝ) / s₀) = Real.log (a : ℝ) - Real.log s₀ := Real.log_div ha_pos_r.ne' hs0_pos.ne'
      linarith only [hqa_upper, hq_s0, hrew, hlog_as, hlog_pos_as]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * H by positivity)
    have h3 : 2 * H * (q * ((a : ℝ) - 1 - s₀) / 2) = (a : ℝ) - 1 - s₀ := by
      calc _ = (H * q) * ((a : ℝ) - 1 - s₀) := by ring
        _ = (a : ℝ) - 1 - s₀ := by rw [hH_mul_q, one_mul]
    linarith only [h2, h3, hgt]
  have ha_nat_lo : 1000 ≤ a := by
    have : (1000 : ℝ) ≤ (a : ℝ) := by nlinarith only [ha_ge_s0, hs0_range_lo, hH_pos, hL]
    exact_mod_cast this
  -- Upper bound `μ ≤ 10 * n / (a * log L)`:
  have hmu_hi : μ ≤ 10 * (n : ℝ) / ((a : ℝ) * Real.log L) := by
    rw [hmu_ratio] at hmu_succ_lt
    have hcoef : (a : ℝ) / (10 * (n : ℝ)) ≤ (((n - a : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * Real.exp (-q * (a : ℝ)) := by
      have h1 : ((99 / 100 : ℝ) * (n : ℝ)) / ((101 / 100 : ℝ) * (a : ℝ)) ≤ ((n - a : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) := by
        have hna99 : (99 / 100 : ℝ) * (n : ℝ) ≤ ((n - a : ℕ) : ℝ) := by
          rw [Nat.cast_sub ha_le_n]
          have hL50 : 210 * L ^ 2 < L ^ 50 := by
            have hL2 : (10 ^ 12 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
            have hL48 : (1000 : ℝ) ≤ L ^ 48 := le_trans (by linarith only [hL])
              (pow_le_pow_right₀ (show (1 : ℝ) ≤ L by linarith only [hL]) (show 1 ≤ 48 by norm_num) |> fun h => by simpa only [pow_one] using h)
            have hsplit : L ^ 50 = L ^ 2 * L ^ 48 := by ring
            nlinarith only [hL2, hL48, hsplit]
          linarith only [ha_le_21L2, hL50, hL50_lt_n]
        have ha101 : ((a + 1 : ℕ) : ℝ) ≤ (101 / 100 : ℝ) * (a : ℝ) := by
          push_cast; linarith only [show (1000 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha_nat_lo]
        exact div_le_div₀ (by positivity) hna99 (by positivity) ha101
      have he_lo : (1 / 8 : ℝ) ≤ Real.exp (-2 - q) := by
        have hq01 : q ≤ (1 / 100 : ℝ) := hq_hi.trans (by rw [div_le_iff₀ hL_pos]; linarith only [hL])
        have he201 : Real.exp (201 / 100 : ℝ) ≤ 8 := by
          have he272 : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
          have h1 : Real.exp (201 / 100 : ℝ) = (Real.exp 1) ^ 2 * Real.exp (1 / 100 : ℝ) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; norm_num
          have h01 : Real.exp (1 / 100 : ℝ) ≤ (102 / 100 : ℝ) := by
            have hl := Real.add_one_le_exp (-(1 / 100) : ℝ)
            have hm := mul_le_mul_of_nonneg_left hl (Real.exp_pos (1 / 100 : ℝ)).le
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm; linarith only [hm]
          rw [h1]
          have hsq : (Real.exp 1) ^ 2 ≤ (272 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he272 2
          nlinarith only [hsq, h01, Real.exp_pos (1 / 100 : ℝ), sq_nonneg (Real.exp 1)]
        have hle := Real.exp_le_exp.mpr (show -(201 / 100 : ℝ) ≤ -2 - q by linarith only [hq01])
        have hinv : (1 / 8 : ℝ) ≤ Real.exp (-(201 / 100 : ℝ)) := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) he201
        linarith only [hle, hinv]
      calc (a : ℝ) / (10 * (n : ℝ))
          ≤ ((99 / 100 : ℝ) * (n : ℝ)) / ((101 / 100 : ℝ) * (a : ℝ)) * ((1 / 8 : ℝ) * ((a : ℝ) / (n : ℝ)) ^ 2) := by
            have heq : ((99 / 100 : ℝ) * (n : ℝ)) / ((101 / 100 : ℝ) * (a : ℝ)) * ((1 / 8 : ℝ) * ((a : ℝ) / (n : ℝ)) ^ 2)
                = (99 / 808 : ℝ) * ((a : ℝ) / (n : ℝ)) := by field_simp [ha_pos_r.ne', hn_pos_r.ne']; ring
            rw [heq]
            have : (a : ℝ) / (10 * (n : ℝ)) = (1 / 10 : ℝ) * ((a : ℝ) / (n : ℝ)) := by ring
            rw [this]; nlinarith only [div_pos ha_pos_r hn_pos_r]
        _ ≤ (((n - a : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * (Real.exp (-2 - q) * ((a : ℝ) / (n : ℝ)) ^ 2) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right he_lo (sq_nonneg _)) (by positivity) (by positivity)
        _ ≤ (((n - a : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * Real.exp (-q * (a : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_qa_lo (by positivity)
    have hmul : μ * ((a : ℝ) / (10 * (n : ℝ))) < 1 / Real.log L := by
      have h1 := mul_le_mul_of_nonneg_left hcoef hmu_pos.le
      linarith only [h1, hmu_succ_lt]
    rw [le_div_iff₀ (mul_pos ha_pos_r hlogL_pos)]
    have h2 := (lt_div_iff₀ hlogL_pos).mp hmul
    have h3 : μ * ((a : ℝ) / (10 * (n : ℝ))) * Real.log L = (μ * ((a : ℝ) * Real.log L)) / (10 * (n : ℝ)) := by ring
    rw [h3, div_lt_one (by positivity)] at h2
    linarith only [h2]
  -- Bounds on `v3TProxy n p a`, `v3RProxy n p a`, and `v3RhoProxy n p`:
  have hH_ge_sharp : L / 4 - 1 ≤ H := by
    have hq_sharp : q ≤ 4 / L + 16 / L ^ 2 := by
      have h1 : q ≤ p + p ^ 2 := v3q_le_p_add_sq hp_pos.le hp_le_half
      have h2 : p ^ 2 ≤ (4 / L) ^ 2 := pow_le_pow_left₀ hp_pos.le hp_le_4L 2
      rw [div_pow] at h2; norm_num at h2; linarith only [h1, h2, hp_le_4L]
    dsimp only [H, v3H]
    rw [le_div_iff₀ hq_pos]
    have hmul : (L / 4 - 1) * q ≤ (L / 4 - 1) * (4 / L + 16 / L ^ 2) :=
      mul_le_mul_of_nonneg_left hq_sharp (by linarith only [hL])
    have hcalc : (L / 4 - 1) * (4 / L + 16 / L ^ 2) = 1 - 16 / L ^ 2 := by field_simp [hL_pos.ne']; ring
    linarith only [hmul, hcalc, show (0 : ℝ) ≤ 16 / L ^ 2 by positivity]
  have hTProxy_le : v3TProxy n p a ≤ 10 ^ 4 * Real.sqrt (n : ℝ) / (L ^ 2 * Real.sqrt L) := by
    unfold v3TProxy
    have hexp_ge : L / 2 - 8 ≤ ((a : ℝ) - s₀) ^ 2 / 2 * (1 / H + 1 / s₀) := by
      have h1 : 2 * H - 3 ≤ (a : ℝ) - s₀ := by linarith only [ha_ge_s0]
      have h2H3 : 0 ≤ 2 * H - 3 := by linarith only [hH_lo, hL]
      have h2 : (2 * H - 3) ^ 2 ≤ ((a : ℝ) - s₀) ^ 2 := by nlinarith only [h1, h2H3]
      have h3 : (2 * H - 3) ^ 2 / (2 * H) = 2 * H - 6 + 9 / (2 * H) := by field_simp [hH_pos.ne']; ring
      have h4 : (2 * H - 3) ^ 2 / (2 * H) ≤ ((a : ℝ) - s₀) ^ 2 / 2 * (1 / H) := by
        rw [show ((a : ℝ) - s₀) ^ 2 / 2 * (1 / H) = ((a : ℝ) - s₀) ^ 2 / (2 * H) by ring]
        exact div_le_div_of_nonneg_right h2 (by positivity)
      have h5 : 0 ≤ ((a : ℝ) - s₀) ^ 2 / 2 * (1 / s₀) := by positivity
      have h6 : 0 ≤ 9 / (2 * H) := by positivity
      linarith only [h3, h4, h5, h6, hH_ge_sharp]
    have hexp_le : Real.exp (-((a : ℝ) - s₀) ^ 2 / 2 * (1 / H + 1 / s₀)) ≤ 3000 / Real.sqrt (n : ℝ) := by
      have hneg : -((a : ℝ) - s₀) ^ 2 / 2 * (1 / H + 1 / s₀) ≤ 8 - L / 2 := by linarith only [hexp_ge]
      have he1 := Real.exp_le_exp.mpr hneg
      have hsplit : Real.exp (8 - L / 2) = Real.exp 8 / Real.sqrt (n : ℝ) := by
        rw [Real.exp_sub, show Real.exp (L / 2) = Real.sqrt (n : ℝ) by
          rw [hn_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring]
      have he8 : Real.exp 8 ≤ 3000 := by
        have he272 : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
        have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h8]
        have := pow_le_pow_left₀ (Real.exp_pos 1).le he272 8
        norm_num at this ⊢; linarith
      rw [hsplit] at he1
      exact he1.trans (div_le_div_of_nonneg_right he8 (Real.sqrt_nonneg _))
    have hpre_le : (n : ℝ) / (s₀ * Real.sqrt (2 * Real.pi * H)) ≤ 3 * (n : ℝ) / (L ^ 2 * Real.sqrt L) := by
      have h2piH : L ≤ 2 * Real.pi * H := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        nlinarith only [hpi3, hH_lo, hL_pos]
      have hsqrt_ge : Real.sqrt L ≤ Real.sqrt (2 * Real.pi * H) := Real.sqrt_le_sqrt h2piH
      have hden_ge : (L ^ 2 / 3) * Real.sqrt L ≤ s₀ * Real.sqrt (2 * Real.pi * H) :=
        mul_le_mul hs0_range_lo hsqrt_ge (Real.sqrt_nonneg _) hs0_pos.le
      calc (n : ℝ) / (s₀ * Real.sqrt (2 * Real.pi * H))
          ≤ (n : ℝ) / ((L ^ 2 / 3) * Real.sqrt L) := div_le_div_of_nonneg_left hn_pos_r.le (by positivity) hden_ge
        _ = 3 * (n : ℝ) / (L ^ 2 * Real.sqrt L) := by ring
    have hmul := mul_le_mul hpre_le hexp_le (Real.exp_pos _).le (by positivity)
    have hrew : 3 * (n : ℝ) / (L ^ 2 * Real.sqrt L) * (3000 / Real.sqrt (n : ℝ))
        = 9000 * Real.sqrt (n : ℝ) / (L ^ 2 * Real.sqrt L) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos_r.le
      have hne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos_r).ne'
      field_simp [hne, hL_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne']
      nlinarith only [hsq]
    rw [hrew] at hmul
    refine hmul.trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith only [Real.sqrt_nonneg (n : ℝ)]
  have hTProxy_nn : 0 ≤ v3TProxy n p a := by unfold v3TProxy; positivity
  have hRProxy_le : v3RProxy n p a ≤ L ^ 47 := by
    unfold v3RProxy
    have hT2 : (v3TProxy n p a) ^ 2 ≤ (10 ^ 4 * Real.sqrt (n : ℝ) / (L ^ 2 * Real.sqrt L)) ^ 2 :=
      pow_le_pow_left₀ hTProxy_nn hTProxy_le 2
    have hT2_eq : (10 ^ 4 * Real.sqrt (n : ℝ) / (L ^ 2 * Real.sqrt L)) ^ 2 = 10 ^ 8 * (n : ℝ) / L ^ 5 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos_r.le, Real.sq_sqrt hL_pos.le]; ring
    rw [hT2_eq] at hT2
    calc (v3TProxy n p a) ^ 2 / μ
        ≤ (10 ^ 8 * (n : ℝ) / L ^ 5) / ((n : ℝ) / L ^ 50) :=
          div_le_div₀ (by positivity) hT2 (by positivity) hmu_lo.le
      _ = 10 ^ 8 * L ^ 45 := by field_simp [hn_pos_r.ne', hL_pos.ne']
      _ ≤ L ^ 47 := by
          have : (10 ^ 8 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
          have hmul := mul_le_mul_of_nonneg_right this (pow_nonneg hL_pos.le 45)
          linarith only [hmul, show L ^ 2 * L ^ 45 = L ^ 47 by ring]
  have hrho_le : v3RhoProxy n p ≤ L ^ 49 / Real.sqrt (n : ℝ) := by
    unfold v3RhoProxy
    calc v3TProxy n p a / μ
        ≤ (10 ^ 4 * Real.sqrt (n : ℝ) / (L ^ 2 * Real.sqrt L)) / ((n : ℝ) / L ^ 50) :=
          div_le_div₀ (by positivity) hTProxy_le (by positivity) hmu_lo.le
      _ = (10 ^ 4 * L ^ 48 / Real.sqrt L) / Real.sqrt (n : ℝ) := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos_r.le
          have hne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos_r).ne'
          field_simp [hn_pos_r.ne', hne, hL_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne']
          nlinarith only [hsq]
      _ ≤ L ^ 49 / Real.sqrt (n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have h1 : (10 ^ 4 : ℝ) ≤ L := by linarith only [hL]
          have h2 : (1 : ℝ) ≤ Real.sqrt L := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hL])
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hL_pos)]
          have h3 : 10 ^ 4 * L ^ 48 ≤ L ^ 49 := by
            have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hL_pos.le 48)
            linarith only [this, show L * L ^ 48 = L ^ 49 by ring]
          nlinarith only [h3, h2, pow_pos hL_pos 49]
  exact ⟨hL, hq_lo, hq_hi, hH_lo, hH_hi, hs0_lo, hs0_hi, hs0_range_lo, hs0_range_hi,
    hD_eq, hD_lo, hD_hi, ha_ge_s0, ha_hi, ha_nat_lo, ha_le_21L2, hmu_hi, hexp_neg_qa_le,
    hTProxy_le, hRProxy_le, hrho_le⟩

end ChiGnpE2E