module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Quantitative Uniform One-Sided Laplace-to-Normal CDF Inversion (`V3LaplaceCLT`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Self-contained, measure-theory-free finite-mesh proof of `139B` §13.1 eq. (19) (Section 11.4):
if a finite probability distribution `(w, V)` has one-sided Laplace transform `∑ w(x) exp(-y V(x))`
close to `exp(y² / 2)` at finitely many points `y ∈ S ⊂ [0, ∞)`, then its CDF `P_w(V ≤ z)` and
upper tail `P_w(V ≥ z)` are uniformly within `ε` of `Φ(z)` and `1 - Φ(z)`, where
`Φ(z) = ∫ x in Set.Iic z, (1 / √(2π)) exp(-x² / 2)` (definitionally equal to `stdNormalCDF z`).

Proof pipeline (zero Prokhorov / Lévy / vague convergence machinery):
1. Single exponential tilt `wTilde(x) ∝ w(x) exp(-V(x))` yields two-sided MGF control on `[-1, 1]`
   around `N(-1, 1)` and uniform `E_{wTilde}[exp(|V|/2)] ≤ 5`.
2. Finite differences `((exp(h x) - 1) / h)^k` on `[-1, 1]` give quantitative convergence of all
   moments `E_{wTilde}[V^k]` to `E_{N(-1,1)}[Z^k]`.
3. Elementary Taylor step-propagation (`|δ| ≤ 1/8`) propagates characteristic-function convergence
   `E_{wTilde}[exp(i t V)] → exp(-i t - t²/2)` to all `t ∈ [-T, T]`.
4. Exact Gaussian Fourier smoothing (`fourierIntegral_gaussian`) yields uniform interval probability
   bounds `P_{wTilde}(V ∈ [a, b]) ≈ ∫_a^b φ(x + 1) dx`.
5. Direct finite-mesh Riemann-bin inversion on `[-C, z]` and `[z, C]` removes the `exp(-V)` tilt
   and controls both tails (`V < -C` by Markov on `exp(-V)`, `V > C` by total mass `1`).
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical

/-! ### Part 1: Standard Normal & Shifted `N(-1, 1)` Exact Integrals -/

/-- Standard normal PDF `φ(x) = (1 / √(2π)) exp(-x² / 2)` (definitionally `stdNormalPDF`). -/
noncomputable def v3StdNormalPDF (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2)

/-- Standard normal CDF `Φ(t) = ∫_{-∞}^t φ(x) dx` (definitionally `stdNormalCDF`). -/
noncomputable def v3StdNormalCDF (t : ℝ) : ℝ :=
  ∫ x in Set.Iic t, v3StdNormalPDF x

/-- Shifted normal PDF `φ(x + 1)` of `N(-1, 1)`. -/
noncomputable def v3NormalNeg1PDF (x : ℝ) : ℝ :=
  v3StdNormalPDF (x + 1)

theorem v3StdNormalPDF_nonneg (x : ℝ) : 0 ≤ v3StdNormalPDF x := by
  unfold v3StdNormalPDF; positivity

theorem v3NormalNeg1PDF_nonneg (x : ℝ) : 0 ≤ v3NormalNeg1PDF x :=
  v3StdNormalPDF_nonneg (x + 1)

theorem v3StdNormalPDF_le_one (x : ℝ) : v3StdNormalPDF x ≤ 1 := by
  unfold v3StdNormalPDF
  have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ hpi (by positivity)
  have h2 : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  nlinarith [Real.exp_pos (-(x ^ 2) / 2)]

theorem v3NormalNeg1PDF_le_one (x : ℝ) : v3NormalNeg1PDF x ≤ 1 :=
  v3StdNormalPDF_le_one (x + 1)

theorem integrable_v3StdNormalPDF : Integrable v3StdNormalPDF := by
  have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
  have heq : v3StdNormalPDF = fun x : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; unfold v3StdNormalPDF; congr 2; ring
  rw [heq]
  exact h.const_mul _

theorem integral_v3StdNormalPDF_eq_one : ∫ x : ℝ, v3StdNormalPDF x = 1 := by
  have heq : v3StdNormalPDF = fun x : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; unfold v3StdNormalPDF; congr 2; ring
  rw [heq, integral_const_mul, integral_gaussian]
  have hrw : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hrw, one_div, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

theorem integrable_v3NormalNeg1PDF : Integrable v3NormalNeg1PDF :=
  integrable_v3StdNormalPDF.comp_add_right 1

theorem integral_v3NormalNeg1PDF_eq_one : ∫ x : ℝ, v3NormalNeg1PDF x = 1 := by
  unfold v3NormalNeg1PDF
  rw [integral_add_right_eq_self v3StdNormalPDF 1, integral_v3StdNormalPDF_eq_one]

/-- Exact Gaussian tail bound: for `R > 0`, `∫ x in Set.Ioi R, v3StdNormalPDF x ≤ 1 / R`. -/
theorem integral_Ioi_v3StdNormalPDF_le {R : ℝ} (hR : 0 < R) :
    ∫ x in Set.Ioi R, v3StdNormalPDF x ≤ 1 / R := by
  have hdom : IntegrableOn (fun x : ℝ => (x / R) * Real.exp (-(x ^ 2) / 2)) (Set.Ioi R) := by
    have h1 : Integrable (fun x : ℝ => (1 / R) * (x * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) := by
      have hg : Integrable (fun x : ℝ => x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
        have hpos : (0 : ℝ) < 1 / 4 := by norm_num
        refine ((integrable_exp_neg_mul_sq hpos).const_mul (4 : ℝ)).mono' (by fun_prop)
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hle : |x| ≤ 4 * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
          have hx : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
          have he := Real.add_one_le_exp ((1 / 4 : ℝ) * x ^ 2)
          nlinarith
        have hprod : Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
            = Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        calc
          |x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
              ≤ 4 * Real.exp ((1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
                mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
          _ = 4 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by rw [mul_assoc, hprod]
      exact hg.const_mul _
    refine (h1.integrableOn).congr_fun (fun x _ => by ring_nf) measurableSet_Ioi
  have hle : ∫ x in Set.Ioi R, v3StdNormalPDF x
      ≤ ∫ x in Set.Ioi R, (x / R) * Real.exp (-(x ^ 2) / 2) := by
    refine setIntegral_mono_on integrable_v3StdNormalPDF.integrableOn hdom measurableSet_Ioi fun x hx => ?_
    have hxR : R < x := hx
    have h1 : (1 : ℝ) ≤ x / R := (one_le_div hR).mpr hxR.le
    have hpi : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
      have : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [Real.pi_gt_three]
      exact div_le_one_of_le₀ this (by positivity)
    unfold v3StdNormalPDF
    nlinarith [Real.exp_pos (-(x ^ 2) / 2)]
  -- Exact antiderivative of `(x / R) * exp(-x² / 2)` is `-(1 / R) * exp(-x² / 2)`:
  have hval : ∫ x in Set.Ioi R, (x / R) * Real.exp (-(x ^ 2) / 2)
      = (1 / R) * Real.exp (-(R ^ 2) / 2) := by
    have hderiv : ∀ x ∈ Set.Ici R,
        HasDerivAt (fun y : ℝ => -(1 / R) * Real.exp (-(y ^ 2) / 2))
          ((x / R) * Real.exp (-(x ^ 2) / 2)) x := fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
        have h := ((hasDerivAt_pow 2 x).neg).div_const 2
        convert h using 1; ring
      have h2 := h1.exp.const_mul (-(1 / R))
      convert h2 using 1; ring
    have htend : Tendsto (fun y : ℝ => -(1 / R) * Real.exp (-(y ^ 2) / 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun y : ℝ => -(y ^ 2) / 2) atTop atBot := by
        have h1 : Tendsto (fun y : ℝ => y ^ 2 / 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
        have h2 := tendsto_neg_atTop_atBot.comp h1
        exact h2.congr fun y => by simp [neg_div]
      simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(1 / R))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hdom htend
    linarith [hftc]
  have hexp : Real.exp (-(R ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc
    ∫ x in Set.Ioi R, v3StdNormalPDF x ≤ (1 / R) * Real.exp (-(R ^ 2) / 2) := hval ▸ hle
    _ ≤ (1 / R) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 1 / R := mul_one _

/-- Reflection of an `Iic` integral into an `Ici` integral:
`∫ x in Set.Iic (-a), f x = ∫ x in Set.Ici a, f (-x)`. -/
theorem integral_Iic_neg_eq_Ici (f : ℝ → ℝ) (a : ℝ) :
    ∫ x in Set.Iic (-a), f x = ∫ x in Set.Ici a, f (-x) := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, integral_comp_neg_Ioi]

/-- Symmetric left-tail bound: for `R > 0`, `∫ x in Set.Iic (-R), v3StdNormalPDF x ≤ 1 / R`. -/
theorem v3StdNormalCDF_neg_le {R : ℝ} (hR : 0 < R) :
    v3StdNormalCDF (-R) ≤ 1 / R := by
  unfold v3StdNormalCDF
  have hsymm : ∫ x in Set.Iic (-R), v3StdNormalPDF x = ∫ x in Set.Ici R, v3StdNormalPDF x := by
    rw [integral_Iic_neg_eq_Ici]
    refine setIntegral_congr_fun measurableSet_Ici fun x _ => ?_
    unfold v3StdNormalPDF; congr 2; ring
  rw [hsymm, integral_Ici_eq_integral_Ioi]
  exact integral_Ioi_v3StdNormalPDF_le hR

theorem v3StdNormalCDF_add_Ioi (t : ℝ) :
    v3StdNormalCDF t + ∫ x in Set.Ioi t, v3StdNormalPDF x = 1 := by
  unfold v3StdNormalCDF
  rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    integrable_v3StdNormalPDF.integrableOn integrable_v3StdNormalPDF.integrableOn,
    Set.Iic_union_Ioi, setIntegral_univ, integral_v3StdNormalPDF_eq_one]

/-- Exact MGF of `N(-1, 1)`: `∫ exp(a x) φ(x + 1) dx = exp(-a + a² / 2)`. -/
theorem integrable_exp_mul_v3NormalNeg1PDF (a : ℝ) :
    Integrable (fun x : ℝ => Real.exp (a * x) * v3NormalNeg1PDF x) := by
  have heq : (fun x : ℝ => Real.exp (a * x) * v3NormalNeg1PDF x)
      = fun x => Real.exp (-a + a ^ 2 / 2) * v3StdNormalPDF (x + (1 - a)) := by
    ext x; unfold v3NormalNeg1PDF v3StdNormalPDF
    rw [mul_left_comm, ← Real.exp_add, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [heq]
  exact (integrable_v3StdNormalPDF.comp_add_right (1 - a)).const_mul _

theorem integral_exp_mul_v3NormalNeg1PDF (a : ℝ) :
    ∫ x : ℝ, Real.exp (a * x) * v3NormalNeg1PDF x = Real.exp (-a + a ^ 2 / 2) := by
  have heq : (fun x : ℝ => Real.exp (a * x) * v3NormalNeg1PDF x)
      = fun x => Real.exp (-a + a ^ 2 / 2) * v3StdNormalPDF (x + (1 - a)) := by
    ext x; unfold v3NormalNeg1PDF v3StdNormalPDF
    rw [mul_left_comm, ← Real.exp_add, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [heq, integral_const_mul, integral_add_right_eq_self v3StdNormalPDF (1 - a),
    integral_v3StdNormalPDF_eq_one, mul_one]

theorem integrable_exp_abs_half_v3NormalNeg1PDF :
    Integrable (fun x : ℝ => Real.exp (|x| / 2) * v3NormalNeg1PDF x) := by
  have hdom : Integrable (fun x : ℝ => Real.exp ((1 / 2 : ℝ) * x) * v3NormalNeg1PDF x
      + Real.exp (-(1 / 2 : ℝ) * x) * v3NormalNeg1PDF x) :=
    (integrable_exp_mul_v3NormalNeg1PDF (1 / 2)).add (integrable_exp_mul_v3NormalNeg1PDF (-(1 / 2)))
  refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold v3NormalNeg1PDF v3StdNormalPDF; fun_prop))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (v3NormalNeg1PDF_nonneg x))]
  have hle : Real.exp (|x| / 2) ≤ Real.exp ((1 / 2 : ℝ) * x) + Real.exp (-(1 / 2 : ℝ) * x) := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      have : Real.exp (x / 2) = Real.exp ((1 / 2 : ℝ) * x) := by congr 1; ring
      linarith [Real.exp_pos (-(1 / 2 : ℝ) * x)]
    · rw [abs_of_neg hx]
      have : Real.exp (-x / 2) = Real.exp (-(1 / 2 : ℝ) * x) := by congr 1; ring
      linarith [Real.exp_pos ((1 / 2 : ℝ) * x)]
  nlinarith [v3NormalNeg1PDF_nonneg x]

theorem integral_exp_abs_half_v3NormalNeg1PDF_le :
    ∫ x : ℝ, Real.exp (|x| / 2) * v3NormalNeg1PDF x ≤ 5 := by
  have hle : ∀ x : ℝ, Real.exp (|x| / 2) * v3NormalNeg1PDF x
      ≤ Real.exp ((1 / 2 : ℝ) * x) * v3NormalNeg1PDF x
        + Real.exp (-(1 / 2 : ℝ) * x) * v3NormalNeg1PDF x := fun x => by
    have h1 : Real.exp (|x| / 2) ≤ Real.exp ((1 / 2 : ℝ) * x) + Real.exp (-(1 / 2 : ℝ) * x) := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        have : Real.exp (x / 2) = Real.exp ((1 / 2 : ℝ) * x) := by congr 1; ring
        linarith [Real.exp_pos (-(1 / 2 : ℝ) * x)]
      · rw [abs_of_neg hx]
        have : Real.exp (-x / 2) = Real.exp (-(1 / 2 : ℝ) * x) := by congr 1; ring
        linarith [Real.exp_pos ((1 / 2 : ℝ) * x)]
    nlinarith [v3NormalNeg1PDF_nonneg x]
  have hint : ∫ x : ℝ, Real.exp (|x| / 2) * v3NormalNeg1PDF x
      ≤ ∫ x : ℝ, (Real.exp ((1 / 2 : ℝ) * x) * v3NormalNeg1PDF x
          + Real.exp (-(1 / 2 : ℝ) * x) * v3NormalNeg1PDF x) :=
    integral_mono integrable_exp_abs_half_v3NormalNeg1PDF
      ((integrable_exp_mul_v3NormalNeg1PDF _).add (integrable_exp_mul_v3NormalNeg1PDF _)) hle
  rw [integral_add (integrable_exp_mul_v3NormalNeg1PDF _) (integrable_exp_mul_v3NormalNeg1PDF _),
    integral_exp_mul_v3NormalNeg1PDF, integral_exp_mul_v3NormalNeg1PDF] at hint
  have h1 : Real.exp (-(1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num)
  have h2 : Real.exp (-(-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) ^ 2 / 2) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by norm_num)
  have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  linarith

/-- Elementary inequality `|x|^k / k! ≤ 2^k * exp(|x| / 2)` for all `k : ℕ, x : ℝ`. -/
theorem abs_pow_div_factorial_le_exp_half (k : ℕ) (x : ℝ) :
    |x| ^ k / (k.factorial : ℝ) ≤ (2 : ℝ) ^ k * Real.exp (|x| / 2) := by
  have h := Real.pow_div_factorial_le_exp (|x| / 2) (by positivity) k
  rw [div_pow, div_div, mul_comm ((2 : ℝ) ^ k)] at h
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul := mul_le_mul_of_nonneg_left h h2k.le
  have hlhs : (2 : ℝ) ^ k * (|x| ^ k / ((k.factorial : ℝ) * (2 : ℝ) ^ k))
      = |x| ^ k / (k.factorial : ℝ) := by
    field_simp [h2k.ne', (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
  linarith

theorem integrable_pow_cexp_v3NormalNeg1PDF (k : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ => ((x : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) * (v3NormalNeg1PDF x : ℂ)) := by
  have hdom : Integrable (fun x : ℝ => ((k.factorial : ℝ) * (2 : ℝ) ^ k) * (Real.exp (|x| / 2) * v3NormalNeg1PDF x)) :=
    integrable_exp_abs_half_v3NormalNeg1PDF.const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold v3NormalNeg1PDF v3StdNormalPDF; fun_prop))
    (Filter.Eventually.of_forall fun x => ?_)
  have hcexp : ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
    have hrew : Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (v3NormalNeg1PDF_nonneg x), hcexp, mul_one]
  have hpow : |x| ^ k ≤ (k.factorial : ℝ) * (2 : ℝ) ^ k * Real.exp (|x| / 2) := by
    have h := abs_pow_div_factorial_le_exp_half k x
    have hf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have := (div_le_iff₀ hf).mp h
    linarith
  nlinarith [v3NormalNeg1PDF_nonneg x]

theorem integrable_pow_v3NormalNeg1PDF (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * v3NormalNeg1PDF x) := by
  have hdom : Integrable (fun x : ℝ => ((k.factorial : ℝ) * (2 : ℝ) ^ k) * (Real.exp (|x| / 2) * v3NormalNeg1PDF x)) :=
    integrable_exp_abs_half_v3NormalNeg1PDF.const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold v3NormalNeg1PDF v3StdNormalPDF; fun_prop))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (v3NormalNeg1PDF_nonneg x)]
  have hpow : |x| ^ k ≤ (k.factorial : ℝ) * (2 : ℝ) ^ k * Real.exp (|x| / 2) := by
    have h := abs_pow_div_factorial_le_exp_half k x
    have hf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have := (div_le_iff₀ hf).mp h
    linarith
  nlinarith [v3NormalNeg1PDF_nonneg x]

/-- Exact characteristic function of `N(-1, 1)` via `fourierIntegral_gaussian`. -/
theorem integral_cexp_v3NormalNeg1PDF (t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (v3NormalNeg1PDF x : ℂ)
      = Complex.exp (-Complex.I * (t : ℂ) - ((t : ℂ) ^ 2) / 2) := by
  have hshift :
      (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (v3NormalNeg1PDF x : ℂ))
        = ∫ u : ℝ, Complex.exp (Complex.I * (t : ℂ) * ((u : ℂ) - 1)) * (v3StdNormalPDF u : ℂ) := by
    have h := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ => Complex.exp (Complex.I * (t : ℂ) * ((u : ℂ) - 1)) * (v3StdNormalPDF u : ℂ)) 1
    rw [← h]
    congr 1; ext x; unfold v3NormalNeg1PDF; push_cast; ring_nf
  rw [hshift]
  have hrew : (fun u : ℝ => Complex.exp (Complex.I * (t : ℂ) * ((u : ℂ) - 1)) * (v3StdNormalPDF u : ℂ))
      = fun u : ℝ => (Complex.exp (-Complex.I * (t : ℂ)) * ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ))
          * (Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2)) := by
    ext u
    unfold v3StdNormalPDF
    push_cast
    rw [show Complex.I * (t : ℂ) * ((u : ℂ) - 1) = -Complex.I * (t : ℂ) + Complex.I * (t : ℂ) * (u : ℂ) by ring,
      Complex.exp_add, show -((u : ℂ) ^ 2) / 2 = -(1 / 2 : ℂ) * (u : ℂ) ^ 2 by ring]
    ring
  rw [hrew, integral_const_mul, fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) (t : ℂ)]
  have hcpow : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
    have h2pi : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h2pi, hhalf, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  rw [hcpow]
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show -((t : ℂ) ^ 2) / (4 * (1 / 2 : ℂ)) = -((t : ℂ) ^ 2) / 2 by ring]
  rw [show -Complex.I * (t : ℂ) - (t : ℂ) ^ 2 / 2 = -Complex.I * (t : ℂ) + -((t : ℂ) ^ 2) / 2 by ring,
    Complex.exp_add]
  push_cast
  field_simp [hsqrt_ne]

/-! ### Part 2: Finite-Difference Moment Bounds on `[0, 1]` -/

/-- Elementary bound `|exp(u) - 1 - u| ≤ u² * exp(|u|)` for all `u : ℝ`. -/
private theorem abs_exp_sub_one_sub_le (u : ℝ) :
    |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.exp t - 1 - t ≤ t ^ 2 * Real.exp t := by
    intro t ht
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun y => Real.exp y - 1 - y) (Real.exp s - 1) s := fun s _ =>
      ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)
    have hderiv2 : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun y => y ^ 2 * Real.exp t) (2 * s * Real.exp t) s := fun s _ => by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      exact hsq.mul_const _
    have hf : ∀ s ∈ Set.Icc (0 : ℝ) t,
        Real.exp s - 1 ≤ 2 * s * Real.exp t := fun s hs => by
      have hle : Real.exp s - 1 ≤ s * Real.exp s := by
        have hneg := Real.add_one_le_exp (-s)
        have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos s).le
        rw [← Real.exp_add] at hmul
        simp only [neg_add_cancel, Real.exp_zero] at hmul
        nlinarith
      have hexp : Real.exp s ≤ Real.exp t := Real.exp_le_exp.mpr hs.2
      nlinarith [hs.1, Real.exp_pos t]
    let g : ℝ → ℝ := fun y => y ^ 2 * Real.exp t - (Real.exp y - 1 - y)
    have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun y hy => ((hderiv2 y hy).sub (hderiv y hy)).continuousAt.continuousWithinAt)
        (fun y hy => ((hderiv2 y (interior_subset hy)).sub (hderiv y (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      have hy' := interior_subset hy
      have hdg : HasDerivAt g (2 * y * Real.exp t - (Real.exp y - 1)) y :=
        (hderiv2 y hy').sub (hderiv y hy')
      rw [hdg.deriv]
      linarith [hf y hy']
    have h0 := hg_mono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    dsimp only [g] at h0
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, Real.exp_zero, sub_self] at h0
    linarith
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (by linarith [Real.add_one_le_exp u])]
    exact h1 u hu
  · rw [abs_of_neg hu]
    have hge0 : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
    rw [abs_of_nonneg hge0]
    have hneg : 0 ≤ -u := by linarith
    have h2 : Real.exp u - 1 - u ≤ u ^ 2 / 2 := by
      let f : ℝ → ℝ := fun s => s ^ 2 / 2 - (Real.exp (-s) - 1 + s)
      have hf_deriv : ∀ s : ℝ, HasDerivAt f (s + Real.exp (-s) - 1) s := fun s => by
        have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) s s := by
          have := (hasDerivAt_pow 2 s).div_const 2
          convert this using 1; ring
        have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-s)) s := by
          have := (hasDerivAt_neg s).exp
          convert this using 1; ring
        have hsub : HasDerivAt (fun y : ℝ => Real.exp (-y) - 1 + y) (-Real.exp (-s) + 1) s :=
          (hexp.sub_const 1).add (hasDerivAt_id s)
        have hf' : HasDerivAt f (s - (-Real.exp (-s) + 1)) s := hsq.sub hsub
        convert hf' using 1; ring
      have hf_mono : MonotoneOn f (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ => (hf_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt) ?_
        intro s _
        rw [(hf_deriv s).deriv]
        linarith [Real.add_one_le_exp (-s)]
      have h0 := hf_mono (le_refl 0) hneg hneg
      dsimp only [f] at h0
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, sub_self,
        add_zero, neg_neg] at h0
      linarith
    have hge1 : (1 : ℝ) ≤ Real.exp (-u) := Real.one_le_exp hneg
    nlinarith [sq_nonneg u]

/-- Finite-difference power error bound:
for `k : ℕ`, `h > 0` with `k * h ≤ 1 / 4`, and any `x : ℝ`,
`|((exp(h x) - 1) / h)^k - x^k| ≤ h * C_fd(k) * exp(|x| / 2)`. -/
theorem finite_diff_pow_err (k : ℕ) {h : ℝ} (hh0 : 0 < h) (hkh : (k : ℝ) * h ≤ 1 / 4) (x : ℝ) :
    |((Real.exp (h * x) - 1) / h) ^ k - x ^ k|
      ≤ h * ((k : ℝ) * ((k + 1).factorial : ℝ) * (4 : ℝ) ^ (k + 1)) * Real.exp (|x| / 2) := by
  set a := (Real.exp (h * x) - 1) / h
  have hab : |a - x| ≤ h * |x| ^ 2 * Real.exp (h * |x|) := by
    have hrew : a - x = (Real.exp (h * x) - 1 - h * x) / h := by
      dsimp only [a]; field_simp [hh0.ne']
    rw [hrew, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    have hbd := abs_exp_sub_one_sub_le (h * x)
    rw [abs_mul, abs_of_pos hh0] at hbd
    have hsq : (h * x) ^ 2 * Real.exp (h * |x|) = h * |x| ^ 2 * Real.exp (h * |x|) * h := by
      rw [mul_pow, sq_abs]; ring
    linarith [hbd, hsq]
  have ha_le : |a| ≤ |x| * Real.exp (h * |x|) := by
    have hrew : |a| = |Real.exp (h * x) - 1| / h := by dsimp only [a]; rw [abs_div, abs_of_pos hh0]
    rw [hrew, div_le_iff₀ hh0]
    have h1 : |Real.exp (h * x) - 1| ≤ |h * x| * Real.exp |h * x| := by
      rcases le_or_gt 0 (h * x) with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (by linarith [Real.add_one_le_exp (h * x)])]
        have h3 := Real.add_one_le_exp (-(h * x))
        have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (h * x)).le
        rw [← Real.exp_add] at hmul; simp only [neg_add_cancel, Real.exp_zero] at hmul
        nlinarith
      · rw [abs_of_neg hneg, abs_of_neg (by linarith [Real.exp_lt_one_iff.mpr hneg])]
        have h3 := Real.add_one_le_exp (h * x)
        have h4 : (1 : ℝ) ≤ Real.exp (-(h * x)) := Real.one_le_exp (by linarith)
        nlinarith
    rw [abs_mul, abs_of_pos hh0] at h1
    linarith
  have hx_le : |x| ≤ |x| * Real.exp (h * |x|) := by
    have : (1 : ℝ) ≤ Real.exp (h * |x|) := Real.one_le_exp (by positivity)
    nlinarith [abs_nonneg x]
  have htel : |a ^ k - x ^ k| ≤ (k : ℝ) * |a - x| * (|x| * Real.exp (h * |x|)) ^ (k - 1) := by
    cases k with
    | zero => simp
    | succ m =>
      have hgeom : a ^ (m + 1) - x ^ (m + 1)
          = (a - x) * ∑ j ∈ Finset.range (m + 1), a ^ j * x ^ (m - j) := by
        rw [mul_comm]; exact (geom_sum₂_mul a x (m + 1)).symm
      rw [hgeom, abs_mul]
      have hsum : |∑ j ∈ Finset.range (m + 1), a ^ j * x ^ (m - j)|
          ≤ ((m + 1 : ℕ) : ℝ) * (|x| * Real.exp (h * |x|)) ^ m := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ j ∈ Finset.range (m + 1), |a ^ j * x ^ (m - j)|
              ≤ ∑ _j ∈ Finset.range (m + 1), (|x| * Real.exp (h * |x|)) ^ m := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                rw [abs_mul, abs_pow, abs_pow]
                calc
                  |a| ^ j * |x| ^ (m - j)
                      ≤ (|x| * Real.exp (h * |x|)) ^ j * (|x| * Real.exp (h * |x|)) ^ (m - j) :=
                        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha_le j)
                          (pow_le_pow_left₀ (abs_nonneg _) hx_le (m - j)) (by positivity) (by positivity)
                  _ = (|x| * Real.exp (h * |x|)) ^ m := by rw [← pow_add, Nat.add_sub_cancel' hjm]
          _ = ((m + 1 : ℕ) : ℝ) * (|x| * Real.exp (h * |x|)) ^ m := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum (abs_nonneg (a - x))
      simp only [Nat.add_sub_cancel]
      linarith
  cases k with
  | zero => simp
  | succ m =>
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm1] at htel
    have hpow_combine :
        |a - x| * (|x| * Real.exp (h * |x|)) ^ m
          ≤ h * |x| ^ (m + 2) * Real.exp (((m + 1 : ℕ) : ℝ) * h * |x|) := by
      have h1 := mul_le_mul_of_nonneg_right hab (by positivity : 0 ≤ (|x| * Real.exp (h * |x|)) ^ m)
      have h2 : h * |x| ^ 2 * Real.exp (h * |x|) * (|x| * Real.exp (h * |x|)) ^ m
          = h * |x| ^ (m + 2) * Real.exp (((m + 1 : ℕ) : ℝ) * h * |x|) := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        have he : Real.exp (h * |x|) * Real.exp ((m : ℝ) * (h * |x|))
            = Real.exp (((m + 1 : ℕ) : ℝ) * h * |x|) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc
          h * |x| ^ 2 * Real.exp (h * |x|) * (|x| ^ m * Real.exp ((m : ℝ) * (h * |x|)))
              = h * (|x| ^ 2 * |x| ^ m) * (Real.exp (h * |x|) * Real.exp ((m : ℝ) * (h * |x|))) := by ring
          _ = h * |x| ^ (m + 2) * Real.exp (((m + 1 : ℕ) : ℝ) * h * |x|) := by
                rw [← pow_add, add_comm 2 m, he]
      linarith
    have hpow_fac : |x| ^ (m + 2) ≤ ((m + 2).factorial : ℝ) * (4 : ℝ) ^ (m + 2) * Real.exp (|x| / 4) := by
      have h4 := Real.pow_div_factorial_le_exp (|x| / 4) (by positivity) (m + 2)
      rw [div_pow, div_div, mul_comm ((4 : ℝ) ^ (m + 2))] at h4
      have hden : (0 : ℝ) < ((m + 2).factorial : ℝ) * (4 : ℝ) ^ (m + 2) := by positivity
      have := (div_le_iff₀ hden).mp h4
      linarith
    have hexp_le : Real.exp (((m + 1 : ℕ) : ℝ) * h * |x|) ≤ Real.exp (|x| / 4) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hkh (abs_nonneg x)
      linarith
    have hexp_prod : Real.exp (|x| / 4) * Real.exp (|x| / 4) = Real.exp (|x| / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hstep : |a - x| * (|x| * Real.exp (h * |x|)) ^ m
        ≤ h * (((m + 2).factorial : ℝ) * (4 : ℝ) ^ (m + 2)) * Real.exp (|x| / 2) := by
      calc
        |a - x| * (|x| * Real.exp (h * |x|)) ^ m
            ≤ h * |x| ^ (m + 2) * Real.exp (((m + 1 : ℕ) : ℝ) * h * |x|) := hpow_combine
        _ ≤ h * (((m + 2).factorial : ℝ) * (4 : ℝ) ^ (m + 2) * Real.exp (|x| / 4)) * Real.exp (|x| / 4) := by
              gcongr
        _ = h * (((m + 2).factorial : ℝ) * (4 : ℝ) ^ (m + 2)) * (Real.exp (|x| / 4) * Real.exp (|x| / 4)) := by ring
        _ = h * (((m + 2).factorial : ℝ) * (4 : ℝ) ^ (m + 2)) * Real.exp (|x| / 2) := by rw [hexp_prod]
    have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (α := ℝ) (m + 1))
    linarith

/-- Elementary helper: a finite sum of integrable functions is integrable. -/
private theorem v3_integrable_finset_sum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Elementary helper: Bochner integral commutes with a finite sum of integrable functions. -/
private theorem v3_integral_finset_sum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (v3_integrable_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Binomial expansion of the finite difference `((exp(h x) - 1) / h)^k`. -/
theorem finite_diff_pow_expand (k : ℕ) {h : ℝ} (_hh : h ≠ 0) (x : ℝ) :
    ((Real.exp (h * x) - 1) / h) ^ k
      = ∑ j ∈ Finset.range (k + 1),
          (((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) / h ^ k) * Real.exp (((j : ℝ) * h) * x) := by
  rw [div_pow, sub_eq_add_neg, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Real.exp_natCast_mul]
  have hrew : (j : ℝ) * (h * x) = ((j : ℝ) * h) * x := by ring
  rw [hrew]
  ring

/-- Uniform moment approximation for all `k ≤ K` from MGF proximity at finitely many points
`s ∈ S ⊂ [0, 1/4]`. -/
theorem moments_uniform_of_mgf (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℝ) (η : ℝ), (∀ s ∈ S, 0 ≤ s ∧ s ≤ 1 / 4) ∧ 0 < η ∧
      ∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ), (∀ x, 0 ≤ w x) →
        ∀ (V : Ω → ℝ), (∑ x : Ω, w x * Real.exp (|V x| / 2) ≤ 5) →
        (∀ s ∈ S, |(∑ x : Ω, w x * Real.exp (s * V x)) - Real.exp (-s + s ^ 2 / 2)| ≤ η) →
        ∀ k ≤ K, |(∑ x : Ω, w x * (V x) ^ k) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u| ≤ ε := by
  set CK : ℝ := (K : ℝ) * ((K + 1).factorial : ℝ) * (4 : ℝ) ^ (K + 1) + 1
  have hCK : 0 < CK := by positivity
  set h : ℝ := min (1 / (4 * ((K : ℝ) + 1))) (ε / (30 * CK))
  have hh0 : 0 < h := lt_min (by positivity) (by positivity)
  have hKh : (K : ℝ) * h ≤ 1 / 4 := by
    have h1 : h ≤ 1 / (4 * ((K : ℝ) + 1)) := min_le_left _ _
    have h2 : (K : ℝ) * (1 / (4 * ((K : ℝ) + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)).trans h2
  have hh_eps : 10 * h * CK ≤ ε / 3 := by
    have h1 : h ≤ ε / (30 * CK) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 10 * CK by positivity)
    have h3 : 10 * CK * (ε / (30 * CK)) = ε / 3 := by field_simp [hCK.ne']; ring
    linarith
  set B : ℝ := ((2 : ℝ) ^ K / (min h 1) ^ K) + 1
  have hB : 0 < B := by positivity
  set η : ℝ := ε / (3 * B)
  have hη : 0 < η := by positivity
  let S : Finset ℝ := (Finset.range (K + 1)).image (fun j : ℕ => (j : ℝ) * h)
  refine ⟨S, η, ?_, hη, fun {Ω} _ w hw V hEhalf hmgf k hk => ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine ⟨by positivity, ?_⟩
    have hjR : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK
    exact (mul_le_mul_of_nonneg_right hjR hh0.le).trans hKh
  · have hkh : (k : ℝ) * h ≤ 1 / 4 := by
      have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
      exact (mul_le_mul_of_nonneg_right hkR hh0.le).trans hKh
    have hCk_le : (k : ℝ) * ((k + 1).factorial : ℝ) * (4 : ℝ) ^ (k + 1) ≤ CK := by
      have h1 : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
      have h2 : ((k + 1).factorial : ℝ) ≤ ((K + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have h3 : (4 : ℝ) ^ (k + 1) ≤ (4 : ℝ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : (k : ℝ) * ((k + 1).factorial : ℝ) * (4 : ℝ) ^ (k + 1)
          ≤ (K : ℝ) * ((K + 1).factorial : ℝ) * (4 : ℝ) ^ (K + 1) := by gcongr
      dsimp only [CK]; linarith
    let g : ℝ → ℝ := fun u => ((Real.exp (h * u) - 1) / h) ^ k
    have hdiff_w : |(∑ x : Ω, w x * g (V x)) - (∑ x : Ω, w x * (V x) ^ k)| ≤ 5 * h * CK := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ x : Ω, |w x * g (V x) - w x * (V x) ^ k|
            = ∑ x : Ω, w x * |g (V x) - (V x) ^ k| := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg (hw x)]
        _ ≤ ∑ x : Ω, w x * (h * CK * Real.exp (|V x| / 2)) := by
              refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
              exact (finite_diff_pow_err k hh0 hkh (V x)).trans (by gcongr)
        _ = (h * CK) * ∑ x : Ω, w x * Real.exp (|V x| / 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ (h * CK) * 5 := mul_le_mul_of_nonneg_left hEhalf (by positivity)
        _ = 5 * h * CK := by ring
    have hg_int : Integrable (fun u : ℝ => g u * v3NormalNeg1PDF u) := by
      have heq : (fun u : ℝ => g u * v3NormalNeg1PDF u)
          = fun u => ∑ j ∈ Finset.range (k + 1),
              (((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) / h ^ k)
                * (Real.exp (((j : ℝ) * h) * u) * v3NormalNeg1PDF u) := by
        ext u; dsimp only [g]; rw [finite_diff_pow_expand k hh0.ne' u, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      exact v3_integrable_finset_sum _ fun j _ => (integrable_exp_mul_v3NormalNeg1PDF _).const_mul _
    have hdiff_N : |(∫ u : ℝ, g u * v3NormalNeg1PDF u) - (∫ u : ℝ, u ^ k * v3NormalNeg1PDF u)| ≤ 5 * h * CK := by
      rw [← integral_sub hg_int (integrable_pow_v3NormalNeg1PDF k)]
      refine abs_integral_le_integral_abs.trans ?_
      have hpt : ∀ u : ℝ, |g u * v3NormalNeg1PDF u - u ^ k * v3NormalNeg1PDF u|
          ≤ (h * CK) * (Real.exp (|u| / 2) * v3NormalNeg1PDF u) := fun u => by
        rw [← sub_mul, abs_mul, abs_of_nonneg (v3NormalNeg1PDF_nonneg u)]
        have h1 : |g u - u ^ k| ≤ h * CK * Real.exp (|u| / 2) :=
          (finite_diff_pow_err k hh0 hkh u).trans (by gcongr)
        nlinarith [v3NormalNeg1PDF_nonneg u]
      calc
        ∫ u : ℝ, |g u * v3NormalNeg1PDF u - u ^ k * v3NormalNeg1PDF u|
            ≤ ∫ u : ℝ, (h * CK) * (Real.exp (|u| / 2) * v3NormalNeg1PDF u) :=
              integral_mono (hg_int.sub (integrable_pow_v3NormalNeg1PDF k)).abs
                (integrable_exp_abs_half_v3NormalNeg1PDF.const_mul _) hpt
        _ = (h * CK) * ∫ u : ℝ, Real.exp (|u| / 2) * v3NormalNeg1PDF u := integral_const_mul _ _
        _ ≤ (h * CK) * 5 := mul_le_mul_of_nonneg_left integral_exp_abs_half_v3NormalNeg1PDF_le (by positivity)
        _ = 5 * h * CK := by ring
    have hdiff_g : |(∑ x : Ω, w x * g (V x)) - (∫ u : ℝ, g u * v3NormalNeg1PDF u)| ≤ ε / 3 := by
      have hsum_w : ∑ x : Ω, w x * g (V x)
          = ∑ j ∈ Finset.range (k + 1),
              (((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) / h ^ k)
                * (∑ x : Ω, w x * Real.exp (((j : ℝ) * h) * V x)) := by
        calc
          ∑ x : Ω, w x * g (V x)
              = ∑ x : Ω, ∑ j ∈ Finset.range (k + 1),
                  w x * ((((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) / h ^ k) * Real.exp (((j : ℝ) * h) * V x)) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                dsimp only [g]; rw [finite_diff_pow_expand k hh0.ne', Finset.mul_sum]
          _ = ∑ j ∈ Finset.range (k + 1), ∑ x : Ω,
                  w x * ((((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) / h ^ k) * Real.exp (((j : ℝ) * h) * V x)) :=
                Finset.sum_comm
          _ = ∑ j ∈ Finset.range (k + 1),
                  (((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) / h ^ k)
                    * (∑ x : Ω, w x * Real.exp (((j : ℝ) * h) * V x)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      have hsum_N : ∫ u : ℝ, g u * v3NormalNeg1PDF u
          = ∑ j ∈ Finset.range (k + 1),
              (((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) / h ^ k)
                * Real.exp (-((j : ℝ) * h) + ((j : ℝ) * h) ^ 2 / 2) := by
        have heq : (fun u : ℝ => g u * v3NormalNeg1PDF u)
            = fun u => ∑ j ∈ Finset.range (k + 1),
                (((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) / h ^ k)
                  * (Real.exp (((j : ℝ) * h) * u) * v3NormalNeg1PDF u) := by
          ext u; dsimp only [g]; rw [finite_diff_pow_expand k hh0.ne' u, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [heq, v3_integral_finset_sum _ fun j _ => (integrable_exp_mul_v3NormalNeg1PDF _).const_mul _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_exp_mul_v3NormalNeg1PDF]
      rw [hsum_w, hsum_N, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum_ch : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) = (2 : ℝ) ^ k := by
        exact_mod_cast Nat.sum_range_choose k
      have hdiv_le_B : (2 : ℝ) ^ k / h ^ k ≤ B := by
        have hm0 : 0 < min h 1 := lt_min hh0 (by norm_num)
        have hm1 : min h 1 ≤ 1 := min_le_right _ _
        have hmh : min h 1 ≤ h := min_le_left _ _
        have hpow_den : (min h 1) ^ K ≤ h ^ k := by
          calc (min h 1) ^ K ≤ (min h 1) ^ k := pow_le_pow_of_le_one hm0.le hm1 hk
            _ ≤ h ^ k := pow_le_pow_left₀ hm0.le hmh k
        have hpow_num : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hk
        have hfr : (2 : ℝ) ^ k / h ^ k ≤ (2 : ℝ) ^ K / (min h 1) ^ K :=
          div_le_div₀ (by positivity) hpow_num (by positivity) hpow_den
        dsimp only [B]; linarith
      calc
        ∑ j ∈ Finset.range (k + 1),
            |(((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) / h ^ k)
                * (∑ x : Ω, w x * Real.exp (((j : ℝ) * h) * V x))
              - (((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) / h ^ k)
                * Real.exp (-((j : ℝ) * h) + ((j : ℝ) * h) ^ 2 / 2)|
            ≤ ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) / h ^ k) * η := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hmem : (j : ℝ) * h ∈ S :=
                Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), rfl⟩
              rw [← mul_sub, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos hh0 k)]
              exact mul_le_mul_of_nonneg_left (hmgf _ hmem) (by positivity)
        _ = ((2 : ℝ) ^ k / h ^ k) * η := by
              rw [← Finset.sum_mul, ← Finset.sum_div, hsum_ch]
        _ ≤ B * η := mul_le_mul_of_nonneg_right hdiv_le_B hη.le
        _ = ε / 3 := by dsimp only [η]; field_simp [hB.ne']
    have htri : |(∑ x : Ω, w x * (V x) ^ k) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u|
        ≤ |(∑ x : Ω, w x * g (V x)) - (∑ x : Ω, w x * (V x) ^ k)|
          + |(∑ x : Ω, w x * g (V x)) - (∫ u : ℝ, g u * v3NormalNeg1PDF u)|
          + |(∫ u : ℝ, g u * v3NormalNeg1PDF u) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u| := by
      have h1 := abs_add_le ((∑ x : Ω, w x * (V x) ^ k) - (∑ x : Ω, w x * g (V x)))
        ((∑ x : Ω, w x * g (V x)) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u)
      have h2 := abs_add_le ((∑ x : Ω, w x * g (V x)) - (∫ u : ℝ, g u * v3NormalNeg1PDF u))
        ((∫ u : ℝ, g u * v3NormalNeg1PDF u) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u)
      have heq1 : (∑ x : Ω, w x * (V x) ^ k) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u
          = ((∑ x : Ω, w x * (V x) ^ k) - (∑ x : Ω, w x * g (V x)))
            + ((∑ x : Ω, w x * g (V x)) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u) := by ring
      have heq2 : (∑ x : Ω, w x * g (V x)) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u
          = ((∑ x : Ω, w x * g (V x)) - (∫ u : ℝ, g u * v3NormalNeg1PDF u))
            + ((∫ u : ℝ, g u * v3NormalNeg1PDF u) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u) := by ring
      calc
        |(∑ x : Ω, w x * (V x) ^ k) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u|
            ≤ |(∑ x : Ω, w x * (V x) ^ k) - (∑ x : Ω, w x * g (V x))|
              + |(∑ x : Ω, w x * g (V x)) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u| := by
                rw [heq1]; exact h1
        _ ≤ |(∑ x : Ω, w x * (V x) ^ k) - (∑ x : Ω, w x * g (V x))|
              + (|(∑ x : Ω, w x * g (V x)) - (∫ u : ℝ, g u * v3NormalNeg1PDF u)|
                  + |(∫ u : ℝ, g u * v3NormalNeg1PDF u) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u|) := by
                rw [heq2]; linarith
        _ = |(∑ x : Ω, w x * g (V x)) - (∑ x : Ω, w x * (V x) ^ k)|
              + |(∑ x : Ω, w x * g (V x)) - (∫ u : ℝ, g u * v3NormalNeg1PDF u)|
              + |(∫ u : ℝ, g u * v3NormalNeg1PDF u) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u| := by
                rw [abs_sub_comm (∑ x : Ω, w x * (V x) ^ k) (∑ x : Ω, w x * g (V x))]; ring
    linarith [htri, hdiff_w, hdiff_g, hdiff_N, hh_eps]

/-! ### Part 3: Complex Exponential Taylor Step-Propagation (`|δ| ≤ 1/8`) -/

/-- Exact elementary complex Taylor remainder for `exp(i u)`:
`‖exp(i u) - ∑_{j < J} (i u)^j / j!‖ ≤ |u|^J / J!` for all `J : ℕ, u : ℝ`. -/
theorem norm_cexp_I_mul_sub_taylor_le :
    ∀ (J : ℕ) (u : ℝ),
      ‖Complex.exp (Complex.I * (u : ℂ))
        - ∑ j ∈ Finset.range J, (Complex.I * (u : ℂ)) ^ j / (j.factorial : ℂ)‖
        ≤ |u| ^ J / (J.factorial : ℝ) := by
  intro J
  induction J with
  | zero =>
    intro u
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    have hrew : Complex.I * (u : ℂ) = (u : ℂ) * Complex.I := by ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  | succ J ih =>
    intro u
    let R : ℕ → ℝ → ℂ := fun m s =>
      Complex.exp (Complex.I * (s : ℂ))
        - ∑ j ∈ Finset.range m, (Complex.I * (s : ℂ)) ^ j / (j.factorial : ℂ)
    have hderiv : ∀ s : ℝ, HasDerivAt (R (J + 1)) (Complex.I * R J s) s := by
      intro s
      have hexp : HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
        have h1 : HasDerivAt (fun y : ℝ => Complex.I * (y : ℂ)) (Complex.I * 1) s :=
          (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
        convert h1.cexp using 1; ring
      have hsum : HasDerivAt
          (fun y : ℝ => ∑ j ∈ Finset.range (J + 1), (Complex.I * (y : ℂ)) ^ j / (j.factorial : ℂ))
          (Complex.I * ∑ j ∈ Finset.range J, (Complex.I * (s : ℂ)) ^ j / (j.factorial : ℂ)) s := by
        have hsum_eq : (fun y : ℝ => ∑ j ∈ Finset.range (J + 1), (Complex.I * (y : ℂ)) ^ j / (j.factorial : ℂ))
            = fun (y : ℝ) => (∑ j ∈ Finset.range J, (Complex.I * (y : ℂ)) ^ (j + 1) / ((j + 1).factorial : ℂ)) + 1 := by
          ext y; rw [Finset.sum_range_succ']; simp
        rw [hsum_eq]
        have h0 : HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 s := hasDerivAt_const s 1
        have htail : HasDerivAt
            (fun y : ℝ => ∑ j ∈ Finset.range J, (Complex.I * (y : ℂ)) ^ (j + 1) / ((j + 1).factorial : ℂ))
            (∑ j ∈ Finset.range J, Complex.I * ((Complex.I * (s : ℂ)) ^ j / (j.factorial : ℂ))) s := by
          refine HasDerivAt.fun_sum fun j _ => ?_
          have hlin : HasDerivAt (fun y : ℝ => Complex.I * (y : ℂ)) Complex.I s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
          have hpow := hlin.pow (j + 1)
          have hdiv := hpow.div_const (((j + 1).factorial : ℂ))
          convert hdiv using 1
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hne1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          have hne2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          push_cast; field_simp [hne1, hne2]
        convert htail.add h0 using 1
        rw [add_zero, Finset.mul_sum]
      convert hexp.sub hsum using 1; ring
    have hR0 : R (J + 1) 0 = 0 := by
      dsimp only [R]
      rw [Finset.sum_range_succ']
      simp
    have hftc : ∫ s in (0 : ℝ)..u, Complex.I * R J s = R (J + 1) u := by
      have hcont : Continuous (fun s : ℝ => Complex.I * R J s) := by
        dsimp only [R]; fun_prop
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
        (hcont.intervalIntegrable 0 u)
      rw [hR0, sub_zero] at h
      exact h
    change ‖R (J + 1) u‖ ≤ |u| ^ (J + 1) / ((J + 1).factorial : ℝ)
    rw [← hftc]
    rcases le_or_gt 0 u with hu | hu
    · have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun s : ℝ => Complex.I * R J s) (g := fun s : ℝ => s ^ J / (J.factorial : ℝ)) hu
        (Filter.Eventually.of_forall fun s hs => by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact (ih s).trans (by rw [abs_of_nonneg (le_of_lt hs.1)]))
        ((by fun_prop : Continuous fun s : ℝ => s ^ J / (J.factorial : ℝ)).intervalIntegrable 0 u)
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero J), sub_zero,
        div_div] at hbd
      rw [abs_of_nonneg hu, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact hbd
    · rw [intervalIntegral.integral_symm, norm_neg]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun s : ℝ => Complex.I * R J s) (g := fun s : ℝ => (-s) ^ J / (J.factorial : ℝ)) hu.le
        (Filter.Eventually.of_forall fun s hs => by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact (ih s).trans (by rw [abs_of_nonpos hs.2]))
        ((by fun_prop : Continuous fun s : ℝ => (-s) ^ J / (J.factorial : ℝ)).intervalIntegrable u 0)
      rw [intervalIntegral.integral_div] at hbd
      have hsub : ∫ s in u..(0 : ℝ), (-s) ^ J = (-u) ^ (J + 1) / ((J : ℝ) + 1) := by
        have h := intervalIntegral.integral_comp_neg (fun y : ℝ => y ^ J) (a := u) (b := 0)
        simp only [neg_zero] at h
        rw [h, integral_pow, zero_pow (Nat.succ_ne_zero J), sub_zero]
      rw [hsub, div_div] at hbd
      rw [abs_of_neg hu, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact hbd

/-- Pointwise remainder bound for `x^k * exp(i (t + δ) x)` with `|δ| ≤ 1/8`. -/
theorem norm_pow_cexp_shift_rem (k J : ℕ) (t : ℝ) {δ : ℝ} (hδ : |δ| ≤ 1 / 8) (x : ℝ) :
    ‖(x : ℂ) ^ k * Complex.exp (Complex.I * ((t + δ : ℝ) : ℂ) * (x : ℂ))
      - ∑ j ∈ Finset.range J, ((Complex.I * (δ : ℂ)) ^ j / (j.factorial : ℂ))
          * ((x : ℂ) ^ (k + j) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))‖
      ≤ (k.factorial : ℝ) * (4 : ℝ) ^ k * (1 / 2 : ℝ) ^ J * Real.exp (|x| / 2) := by
  have hfac :
      (x : ℂ) ^ k * Complex.exp (Complex.I * ((t + δ : ℝ) : ℂ) * (x : ℂ))
        - ∑ j ∈ Finset.range J, ((Complex.I * (δ : ℂ)) ^ j / (j.factorial : ℂ))
            * ((x : ℂ) ^ (k + j) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
        = ((x : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
            * (Complex.exp (Complex.I * ((δ * x : ℝ) : ℂ))
                - ∑ j ∈ Finset.range J, (Complex.I * ((δ * x : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · push_cast
      rw [show Complex.I * ((t : ℂ) + (δ : ℂ)) * (x : ℂ)
            = Complex.I * (t : ℂ) * (x : ℂ) + Complex.I * ((δ : ℂ) * (x : ℂ)) by ring,
        Complex.exp_add]
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [show Complex.I * ((δ : ℂ) * (x : ℂ)) = (Complex.I * (δ : ℂ)) * (x : ℂ) by ring,
        mul_pow, pow_add]
      ring
  rw [hfac, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hcexp : ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
    have hrew : Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  rw [hcexp, mul_one]
  have hrem := norm_cexp_I_mul_sub_taylor_le J (δ * x)
  rw [abs_mul, mul_pow] at hrem
  have hstep1 : |x| ^ k * (|δ| ^ J * |x| ^ J / (J.factorial : ℝ))
      ≤ (k.factorial : ℝ) * (4 : ℝ) ^ k * (1 / 2 : ℝ) ^ J * Real.exp (|x| / 2) := by
    have hchoose : ((k + J).choose J : ℝ) ≤ (2 : ℝ) ^ (k + J) := by
      have hnat : (k + J).choose J ≤ 2 ^ (k + J) := by
        have hsum := Nat.sum_range_choose (k + J)
        calc (k + J).choose J ≤ ∑ j ∈ Finset.range (k + J + 1), (k + J).choose j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          _ = 2 ^ (k + J) := hsum
      exact_mod_cast hnat
    have hid : ((k + J).factorial : ℝ) = ((k + J).choose J : ℝ) * (J.factorial : ℝ) * (k.factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show J ≤ k + J by omega)
      have hsub : k + J - J = k := by omega
      rw [hsub] at h
      exact_mod_cast h.symm
    have hpow_fac := abs_pow_div_factorial_le_exp_half (k + J) x
    have hδ_pow : |δ| ^ J ≤ (1 / 8 : ℝ) ^ J := pow_le_pow_left₀ (abs_nonneg _) hδ J
    have hrew : |x| ^ k * (|δ| ^ J * |x| ^ J / (J.factorial : ℝ))
        = (k.factorial : ℝ) * |δ| ^ J * ((k + J).choose J : ℝ) * (|x| ^ (k + J) / ((k + J).factorial : ℝ)) := by
      rw [pow_add, hid]
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfj : (J.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero J)
      have hch : ((k + J).choose J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      field_simp [hfk, hfj, hch]
    rw [hrew]
    calc
      (k.factorial : ℝ) * |δ| ^ J * ((k + J).choose J : ℝ) * (|x| ^ (k + J) / ((k + J).factorial : ℝ))
          ≤ (k.factorial : ℝ) * (1 / 8 : ℝ) ^ J * (2 : ℝ) ^ (k + J) * ((2 : ℝ) ^ (k + J) * Real.exp (|x| / 2)) := by
            gcongr
      _ = (k.factorial : ℝ) * (4 : ℝ) ^ k * (1 / 2 : ℝ) ^ J * Real.exp (|x| / 2) := by
            have h2kj : (2 : ℝ) ^ (k + J) = (2 : ℝ) ^ k * (2 : ℝ) ^ J := pow_add 2 k J
            rw [h2kj]
            have h4 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
            have h12 : (1 / 8 : ℝ) ^ J * (2 : ℝ) ^ J * (2 : ℝ) ^ J = (1 / 2 : ℝ) ^ J := by
              rw [← mul_pow, ← mul_pow]; norm_num
            calc
              (k.factorial : ℝ) * (1 / 8 : ℝ) ^ J * ((2 : ℝ) ^ k * (2 : ℝ) ^ J)
                  * ((2 : ℝ) ^ k * (2 : ℝ) ^ J * Real.exp (|x| / 2))
                  = (k.factorial : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ k)
                      * ((1 / 8 : ℝ) ^ J * (2 : ℝ) ^ J * (2 : ℝ) ^ J) * Real.exp (|x| / 2) := by ring
              _ = (k.factorial : ℝ) * (4 : ℝ) ^ k * (1 / 2 : ℝ) ^ J * Real.exp (|x| / 2) := by rw [h4, h12]
  exact (mul_le_mul_of_nonneg_left hrem (by positivity)).trans hstep1

/-- Single uniform step of moment-weighted characteristic function propagation (`t ↦ t + δ`, `|δ| ≤ 1/8`). -/
theorem charFn_moment_step_prop (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K' : ℕ) (η : ℝ), 0 < η ∧
      ∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ), (∀ x, 0 ≤ w x) →
        ∀ (V : Ω → ℝ), (∑ x : Ω, w x * Real.exp (|V x| / 2) ≤ 5) →
        ∀ (t δ : ℝ), |δ| ≤ 1 / 8 →
          (∀ k ≤ K',
            ‖(∑ x : Ω, (w x : ℂ) * ((V x : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (V x : ℂ))))
              - ∫ u : ℝ, ((u : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) * (v3NormalNeg1PDF u : ℂ)‖ ≤ η) →
          ∀ k ≤ K,
            ‖(∑ x : Ω, (w x : ℂ) * ((V x : ℂ) ^ k * Complex.exp (Complex.I * ((t + δ : ℝ) : ℂ) * (V x : ℂ))))
              - ∫ u : ℝ, ((u : ℂ) ^ k * Complex.exp (Complex.I * ((t + δ : ℝ) : ℂ) * (u : ℂ))) * (v3NormalNeg1PDF u : ℂ)‖ ≤ ε := by
  set M_K : ℝ := (K.factorial : ℝ) * (4 : ℝ) ^ K
  have hMK : 0 < M_K := by positivity
  have hexJ : ∃ J : ℕ, 10 * M_K * (1 / 2 : ℝ) ^ J ≤ ε / 2 := by
    have htend : Tendsto (fun J : ℕ => 10 * M_K * (1 / 2 : ℝ) ^ J) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (10 * M_K)
    rcases (htend.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists with ⟨J, hJ⟩
    exact ⟨J, hJ⟩
  rcases hexJ with ⟨J, hJ⟩
  refine ⟨K + J, ε / (4 * (J + 1 : ℝ)), by positivity, fun {Ω} _ w hw V hEhalf t δ hδ hprev k hk => ?_⟩
  let f_w : ℕ → ℝ → ℂ := fun m s =>
    ∑ x : Ω, (w x : ℂ) * ((V x : ℂ) ^ m * Complex.exp (Complex.I * (s : ℂ) * (V x : ℂ)))
  let f_N : ℕ → ℝ → ℂ := fun m s =>
    ∫ u : ℝ, ((u : ℂ) ^ m * Complex.exp (Complex.I * (s : ℂ) * (u : ℂ))) * (v3NormalNeg1PDF u : ℂ)
  let c : ℕ → ℂ := fun j => (Complex.I * (δ : ℂ)) ^ j / (j.factorial : ℂ)
  have herr_w : ‖f_w k (t + δ) - ∑ j ∈ Finset.range J, c j * f_w (k + j) t‖
      ≤ 5 * M_K * (1 / 2 : ℝ) ^ J := by
    have hrew : f_w k (t + δ) - ∑ j ∈ Finset.range J, c j * f_w (k + j) t
        = ∑ x : Ω, (w x : ℂ) * (((V x : ℂ) ^ k * Complex.exp (Complex.I * ((t + δ : ℝ) : ℂ) * (V x : ℂ)))
            - ∑ j ∈ Finset.range J, c j * ((V x : ℂ) ^ (k + j) * Complex.exp (Complex.I * (t : ℂ) * (V x : ℂ)))) := by
      dsimp only [f_w]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ x : Ω, ‖(w x : ℂ) * _‖
          ≤ ∑ x : Ω, w x * ((k.factorial : ℝ) * (4 : ℝ) ^ k * (1 / 2 : ℝ) ^ J * Real.exp (|V x| / 2)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x)]
            exact mul_le_mul_of_nonneg_left (norm_pow_cexp_shift_rem k J t hδ (V x)) (hw x)
      _ ≤ ∑ x : Ω, w x * (M_K * (1 / 2 : ℝ) ^ J * Real.exp (|V x| / 2)) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
            have hfk : (k.factorial : ℝ) ≤ (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hk
            have h4k : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hk
            have hmk : (k.factorial : ℝ) * (4 : ℝ) ^ k ≤ M_K :=
              mul_le_mul hfk h4k (by positivity) (by positivity)
            gcongr
      _ = (M_K * (1 / 2 : ℝ) ^ J) * ∑ x : Ω, w x * Real.exp (|V x| / 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ (M_K * (1 / 2 : ℝ) ^ J) * 5 := mul_le_mul_of_nonneg_left hEhalf (by positivity)
      _ = 5 * M_K * (1 / 2 : ℝ) ^ J := by ring
  have herr_N : ‖f_N k (t + δ) - ∑ j ∈ Finset.range J, c j * f_N (k + j) t‖
      ≤ 5 * M_K * (1 / 2 : ℝ) ^ J := by
    have hsum_int : ∑ j ∈ Finset.range J, c j * f_N (k + j) t
        = ∫ u : ℝ, (∑ j ∈ Finset.range J, c j * ((u : ℂ) ^ (k + j) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))))
            * (v3NormalNeg1PDF u : ℂ) := by
      have h1 : ∀ j ∈ Finset.range J,
          c j * f_N (k + j) t
            = ∫ u : ℝ, (c j * ((u : ℂ) ^ (k + j) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))))
                * (v3NormalNeg1PDF u : ℂ) := fun j _ => by
        dsimp only [f_N]
        rw [← integral_const_mul]
        congr 1; ext u; ring
      rw [Finset.sum_congr rfl h1, ← v3_integral_finset_sum]
      · congr 1; ext u; rw [Finset.sum_mul]
      · intro j _
        have h := (integrable_pow_cexp_v3NormalNeg1PDF (k + j) t).const_mul (c j)
        convert h using 1; ext u; ring
    have hint1 := integrable_pow_cexp_v3NormalNeg1PDF k (t + δ)
    have hint2 : Integrable (fun u : ℝ =>
        (∑ j ∈ Finset.range J, c j * ((u : ℂ) ^ (k + j) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))))
          * (v3NormalNeg1PDF u : ℂ)) := by
      have heq : (fun u : ℝ => (∑ j ∈ Finset.range J, c j * ((u : ℂ) ^ (k + j) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))))
          * (v3NormalNeg1PDF u : ℂ))
          = fun u : ℝ => ∑ j ∈ Finset.range J, c j * (((u : ℂ) ^ (k + j) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) * (v3NormalNeg1PDF u : ℂ)) := by
        ext u; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      exact v3_integrable_finset_sum _ fun j _ => (integrable_pow_cexp_v3NormalNeg1PDF (k + j) t).const_mul _
    rw [hsum_int, ← integral_sub hint1 hint2]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ u : ℝ,
        ‖((u : ℂ) ^ k * Complex.exp (Complex.I * ((t + δ : ℝ) : ℂ) * (u : ℂ))) * (v3NormalNeg1PDF u : ℂ)
          - (∑ j ∈ Finset.range J, c j * ((u : ℂ) ^ (k + j) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))))
              * (v3NormalNeg1PDF u : ℂ)‖
          ≤ (M_K * (1 / 2 : ℝ) ^ J) * (Real.exp (|u| / 2) * v3NormalNeg1PDF u) := fun u => by
      rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (v3NormalNeg1PDF_nonneg u)]
      have hrem := norm_pow_cexp_shift_rem k J t hδ u
      have hfk : (k.factorial : ℝ) ≤ (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hk
      have h4k : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hk
      have hmk : (k.factorial : ℝ) * (4 : ℝ) ^ k ≤ M_K :=
        mul_le_mul hfk h4k (by positivity) (by positivity)
      have h1 : ‖_‖ ≤ M_K * (1 / 2 : ℝ) ^ J * Real.exp (|u| / 2) := hrem.trans (by gcongr)
      nlinarith [v3NormalNeg1PDF_nonneg u]
    calc
      ∫ u : ℝ, ‖_‖
          ≤ ∫ u : ℝ, (M_K * (1 / 2 : ℝ) ^ J) * (Real.exp (|u| / 2) * v3NormalNeg1PDF u) :=
            integral_mono (hint1.sub hint2).norm (integrable_exp_abs_half_v3NormalNeg1PDF.const_mul _) hpt
      _ = (M_K * (1 / 2 : ℝ) ^ J) * ∫ u : ℝ, Real.exp (|u| / 2) * v3NormalNeg1PDF u := integral_const_mul _ _
      _ ≤ (M_K * (1 / 2 : ℝ) ^ J) * 5 := mul_le_mul_of_nonneg_left integral_exp_abs_half_v3NormalNeg1PDF_le (by positivity)
      _ = 5 * M_K * (1 / 2 : ℝ) ^ J := by ring
  have hsum_diff : ‖(∑ j ∈ Finset.range J, c j * f_w (k + j) t) - (∑ j ∈ Finset.range J, c j * f_N (k + j) t)‖
      ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.range J, ‖c j * f_w (k + j) t - c j * f_N (k + j) t‖
          ≤ ∑ j ∈ Finset.range J, 1 * (ε / (4 * (J + 1 : ℝ))) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjl : j < J := Finset.mem_range.mp hj
            rw [← mul_sub, norm_mul]
            have hc_le : ‖c j‖ ≤ 1 := by
              dsimp only [c]
              rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, Complex.norm_natCast]
              have h1 : |δ| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith)
              have h2 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
              exact div_le_one_of_le₀ (h1.trans h2) (by positivity)
            exact mul_le_mul hc_le (hprev (k + j) (by omega)) (norm_nonneg _) (by norm_num)
      _ = (J : ℝ) * (ε / (4 * (J + 1 : ℝ))) := by simp
      _ ≤ ε / 2 := by
            have hJ1 : (J : ℝ) ≤ (J + 1 : ℝ) := by linarith
            have hpos : (0 : ℝ) < (J + 1 : ℝ) := by positivity
            have h1 : (J : ℝ) * (ε / (4 * (J + 1 : ℝ))) ≤ (J + 1 : ℝ) * (ε / (4 * (J + 1 : ℝ))) :=
              mul_le_mul_of_nonneg_right hJ1 (by positivity)
            have h2 : (J + 1 : ℝ) * (ε / (4 * (J + 1 : ℝ))) = ε / 4 := by field_simp [hpos.ne']
            linarith
  have htri : ‖f_w k (t + δ) - f_N k (t + δ)‖
      ≤ ‖f_w k (t + δ) - ∑ j ∈ Finset.range J, c j * f_w (k + j) t‖
        + ‖(∑ j ∈ Finset.range J, c j * f_w (k + j) t) - (∑ j ∈ Finset.range J, c j * f_N (k + j) t)‖
        + ‖f_N k (t + δ) - ∑ j ∈ Finset.range J, c j * f_N (k + j) t‖ := by
    have h1 := norm_add_le (f_w k (t + δ) - ∑ j ∈ Finset.range J, c j * f_w (k + j) t)
      ((∑ j ∈ Finset.range J, c j * f_w (k + j) t) - f_N k (t + δ))
    have h2 := norm_add_le ((∑ j ∈ Finset.range J, c j * f_w (k + j) t) - (∑ j ∈ Finset.range J, c j * f_N (k + j) t))
      ((∑ j ∈ Finset.range J, c j * f_N (k + j) t) - f_N k (t + δ))
    have heq1 : f_w k (t + δ) - f_N k (t + δ)
        = (f_w k (t + δ) - ∑ j ∈ Finset.range J, c j * f_w (k + j) t)
          + ((∑ j ∈ Finset.range J, c j * f_w (k + j) t) - f_N k (t + δ)) := by abel
    have heq2 : (∑ j ∈ Finset.range J, c j * f_w (k + j) t) - f_N k (t + δ)
        = ((∑ j ∈ Finset.range J, c j * f_w (k + j) t) - (∑ j ∈ Finset.range J, c j * f_N (k + j) t))
          + ((∑ j ∈ Finset.range J, c j * f_N (k + j) t) - f_N k (t + δ)) := by abel
    calc
      ‖f_w k (t + δ) - f_N k (t + δ)‖
          ≤ ‖f_w k (t + δ) - ∑ j ∈ Finset.range J, c j * f_w (k + j) t‖
            + ‖(∑ j ∈ Finset.range J, c j * f_w (k + j) t) - f_N k (t + δ)‖ := by rw [heq1]; exact h1
      _ ≤ ‖f_w k (t + δ) - ∑ j ∈ Finset.range J, c j * f_w (k + j) t‖
            + (‖(∑ j ∈ Finset.range J, c j * f_w (k + j) t) - (∑ j ∈ Finset.range J, c j * f_N (k + j) t)‖
                + ‖(∑ j ∈ Finset.range J, c j * f_N (k + j) t) - f_N k (t + δ)‖) := by rw [heq2]; linarith
      _ = ‖f_w k (t + δ) - ∑ j ∈ Finset.range J, c j * f_w (k + j) t‖
            + ‖(∑ j ∈ Finset.range J, c j * f_w (k + j) t) - (∑ j ∈ Finset.range J, c j * f_N (k + j) t)‖
            + ‖f_N k (t + δ) - ∑ j ∈ Finset.range J, c j * f_N (k + j) t‖ := by
              rw [norm_sub_rev (∑ j ∈ Finset.range J, c j * f_N (k + j) t) (f_N k (t + δ))]; ring
  linarith [htri, herr_w, herr_N, hsum_diff, hJ]

/-- Induction over `m` steps of size `≤ 1/8`: uniform characteristic function control on `[-m/8, m/8]`
from finitely many moments `k ≤ K'` at `t = 0`. -/
theorem charFn_uniform_of_moments (m : ℕ) :
    ∀ (K : ℕ) {ε : ℝ}, 0 < ε →
      ∃ (K' : ℕ) (η : ℝ), 0 < η ∧
        ∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ), (∀ x, 0 ≤ w x) →
          ∀ (V : Ω → ℝ), (∑ x : Ω, w x * Real.exp (|V x| / 2) ≤ 5) →
          (∀ k ≤ K', |(∑ x : Ω, w x * (V x) ^ k) - ∫ u : ℝ, u ^ k * v3NormalNeg1PDF u| ≤ η) →
          ∀ t : ℝ, |t| ≤ (m : ℝ) / 8 → ∀ k ≤ K,
            ‖(∑ x : Ω, (w x : ℂ) * ((V x : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (V x : ℂ))))
              - ∫ u : ℝ, ((u : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) * (v3NormalNeg1PDF u : ℂ)‖ ≤ ε := by
  induction m with
  | zero =>
    intro K ε hε
    refine ⟨K, ε, hε, fun {Ω} _ w _ V _ hmom t ht k hk => ?_⟩
    have ht0 : t = 0 := abs_nonpos_iff.mp (by simpa using ht)
    subst ht0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have h1 : (∑ x : Ω, (w x : ℂ) * (V x : ℂ) ^ k) = (((∑ x : Ω, w x * (V x) ^ k : ℝ) : ℂ)) := by
      push_cast; rfl
    have h2 : (∫ u : ℝ, (u : ℂ) ^ k * (v3NormalNeg1PDF u : ℂ))
        = ((∫ u : ℝ, u ^ k * v3NormalNeg1PDF u : ℝ) : ℂ) := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm (integrable_pow_v3NormalNeg1PDF k)
      simpa using hcomm
    rw [h1, h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hmom k hk
  | succ m ih =>
    intro K ε hε
    obtain ⟨K₁, η₁, hη₁, hstep⟩ := charFn_moment_step_prop K hε
    obtain ⟨K₂, η₂, hη₂, hprev⟩ := ih K₁ hη₁
    refine ⟨K₂, η₂, hη₂, fun {Ω} _ w hw V hEhalf hmom t ht k hk => ?_⟩
    -- Write `t = t₀ + δ` with `|t₀| ≤ m / 8` and `|δ| ≤ 1 / 8`:
    set t₀ : ℝ := max (-((m : ℝ) / 8)) (min ((m : ℝ) / 8) t)
    set δ : ℝ := t - t₀
    have ht₀_abs : |t₀| ≤ (m : ℝ) / 8 := by
      refine abs_le.mpr ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hδ_abs : |δ| ≤ 1 / 8 := by
      have hm1 : ((m + 1 : ℕ) : ℝ) / 8 = (m : ℝ) / 8 + 1 / 8 := by push_cast; ring
      rw [hm1] at ht
      rcases abs_le.mp ht with ⟨htlo, hthi⟩
      dsimp only [δ, t₀]
      rcases le_total t (-((m : ℝ) / 8)) with h1 | h1
      · have hmin : min ((m : ℝ) / 8) t = t := min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) m])
        have hmax : max (-((m : ℝ) / 8)) t = -((m : ℝ) / 8) := max_eq_left h1
        rw [hmin, hmax]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rcases le_total t ((m : ℝ) / 8) with h2 | h2
        · have hmin : min ((m : ℝ) / 8) t = t := min_eq_right h2
          have hmax : max (-((m : ℝ) / 8)) t = t := max_eq_right h1
          rw [hmin, hmax, sub_self, abs_zero]; norm_num
        · have hmin : min ((m : ℝ) / 8) t = (m : ℝ) / 8 := min_eq_left h2
          have hmax : max (-((m : ℝ) / 8)) ((m : ℝ) / 8) = (m : ℝ) / 8 :=
            max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) m])
          rw [hmin, hmax]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ht_eq : t₀ + δ = t := by dsimp only [δ]; ring
    rw [← ht_eq]
    exact hstep w hw V hEhalf t₀ δ hδ_abs (hprev w hw V hEhalf hmom t₀ ht₀_abs) k hk

/-- Uniform characteristic function proximity on `[-T, T]` from MGF proximity on a finite set `S ⊂ [0, 1/4]`. -/
theorem charFn_uniform_of_mgf {T ε : ℝ} (_hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ (S : Finset ℝ) (η : ℝ), (∀ s ∈ S, 0 ≤ s ∧ s ≤ 1 / 4) ∧ 0 < η ∧
      ∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ), (∀ x, 0 ≤ w x) →
        ∀ (V : Ω → ℝ), (∑ x : Ω, w x * Real.exp (|V x| / 2) ≤ 5) →
        (∀ s ∈ S, |(∑ x : Ω, w x * Real.exp (s * V x)) - Real.exp (-s + s ^ 2 / 2)| ≤ η) →
        ∀ t : ℝ, |t| ≤ T →
          ‖(∑ x : Ω, (w x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (V x : ℂ)))
            - Complex.exp (-Complex.I * (t : ℂ) - ((t : ℂ) ^ 2) / 2)‖ ≤ ε := by
  set m : ℕ := Nat.ceil (8 * T)
  obtain ⟨K', η₁, hη₁, hcf⟩ := charFn_uniform_of_moments m 0 hε
  obtain ⟨S, η, hS, hη, hmom⟩ := moments_uniform_of_mgf K' hη₁
  refine ⟨S, η, hS, hη, fun {Ω} _ w hw V hEhalf hmgf t ht => ?_⟩
  have htm : |t| ≤ (m : ℝ) / 8 := by
    have h1 : 8 * T ≤ (m : ℝ) := Nat.le_ceil (8 * T)
    linarith
  have h0 := hcf w hw V hEhalf (hmom w hw V hEhalf hmgf) t htm 0 le_rfl
  simp only [pow_zero, one_mul] at h0
  rwa [integral_cexp_v3NormalNeg1PDF t] at h0

/-! ### Part 4: Gaussian Fourier Smoothing & Interval Probability Inversion for `wTilde` -/

/-- Gaussian-smoothed indicator of `[a, b]` with bandwidth `σ > 0`:
`ψ_{a, b, σ}(v) = ∫_{u ∈ [a, b]} (1 / (√(2π) σ)) exp(-(u - v)² / (2 σ²)) du`. -/
noncomputable def v3GaussSmooth (a b σ v : ℝ) : ℝ :=
  ∫ u in Set.Ioc a b, (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2))

theorem v3GaussSmooth_nonneg (a b : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    0 ≤ v3GaussSmooth a b σ v :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity

theorem v3GaussSmooth_le_one (a b : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    v3GaussSmooth a b σ v ≤ 1 := by
  unfold v3GaussSmooth
  have hint : Integrable (fun u : ℝ => (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2))) := by
    have h1 := integrable_v3StdNormalPDF.comp_sub_right v
    have h2 : Integrable (fun u : ℝ => (1 / σ) * v3StdNormalPDF ((u - v) / σ)) := by
      have h3 := (integrable_v3StdNormalPDF.comp_div hσ.ne').comp_sub_right v
      exact h3.const_mul (1 / σ)
    refine h2.congr (Filter.Eventually.of_forall fun u => ?_)
    dsimp only; unfold v3StdNormalPDF; rw [div_pow]; field_simp [hσ.ne']
  have hle : ∫ u in Set.Ioc a b, (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2))
      ≤ ∫ u : ℝ, (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2)) :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => by positivity)
  have htot : ∫ u : ℝ, (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2)) = 1 := by
    have hrew : (fun u : ℝ => (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2)))
        = fun u => (1 / σ) * v3StdNormalPDF ((u - v) / σ) := by
      ext u; unfold v3StdNormalPDF; rw [div_pow]; field_simp [hσ.ne']
    rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun y => v3StdNormalPDF (y / σ)) v,
      Measure.integral_comp_div (fun y => v3StdNormalPDF y) σ, abs_of_pos hσ,
      integral_v3StdNormalPDF_eq_one, smul_eq_mul, mul_one, one_div, inv_mul_cancel₀ hσ.ne']
  linarith

/-- Exact Fourier kernel representation of the Gaussian density via `fourierIntegral_gaussian`. -/
theorem gauss_kernel_fourier_eq {σ : ℝ} (hσ : 0 < σ) (u v : ℝ) :
    ((1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2)) : ℂ)
      = ((1 / (2 * Real.pi : ℝ) : ℝ) : ℂ)
          * ∫ t : ℝ, Complex.exp (Complex.I * ((v - u : ℝ) : ℂ) * (t : ℂ))
              * Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
  have hb : 0 < ((σ ^ 2 / 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  rw [fourierIntegral_gaussian hb ((v - u : ℝ) : ℂ)]
  have hcpow : ((Real.pi : ℂ) / ((σ ^ 2 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
      = ((Real.sqrt (2 * Real.pi) / σ : ℝ) : ℂ) := by
    have harg : (Real.pi : ℂ) / ((σ ^ 2 / 2 : ℝ) : ℂ) = ((2 * Real.pi / σ ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hσ.ne']
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, hhalf, ← Complex.ofReal_cpow (by positivity)]
    have hsqrt : Real.sqrt (2 * Real.pi / σ ^ 2) = Real.sqrt (2 * Real.pi) / σ := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
    rw [← Real.sqrt_eq_rpow, hsqrt]
  rw [hcpow]
  have hexp : Complex.exp (-((v - u : ℝ) : ℂ) ^ 2 / (4 * ((σ ^ 2 / 2 : ℝ) : ℂ)))
      = (Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2)) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [hσ.ne']; ring
  rw [hexp]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
  push_cast
  field_simp [hpi_ne, hσ_ne, hsqrt_ne]
  rw [hsq]

/-- Exact Fourier representation of `v3GaussSmooth a b σ v` via Fubini on `Set.Ioc a b × ℝ`. -/
theorem v3GaussSmooth_fourier_eq {a b σ : ℝ} (_hab : a ≤ b) (hσ : 0 < σ) (v : ℝ) :
    (v3GaussSmooth a b σ v : ℂ)
      = ((1 / (2 * Real.pi : ℝ) : ℝ) : ℂ)
          * ∫ t : ℝ, (Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)
              * (∫ u in Set.Ioc a b, Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))))
              * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)) := by
  unfold v3GaussSmooth
  have hint_g : IntegrableOn (fun u : ℝ => (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2))) (Set.Ioc a b) :=
    (by fun_prop : Continuous fun u : ℝ => _).integrableOn_Ioc
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint_g
  rw [show ((∫ u in Set.Ioc a b, (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2)) : ℝ) : ℂ)
      = ∫ u in Set.Ioc a b, (((1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2)) : ℝ) : ℂ) from hcomm.symm]
  have hcongr : (fun u : ℝ => (((1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2)) : ℝ) : ℂ))
      = fun u => ((1 / (2 * Real.pi : ℝ) : ℝ) : ℂ)
          * ∫ t : ℝ, Complex.exp (Complex.I * ((v - u : ℝ) : ℂ) * (t : ℂ))
              * Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
    ext u; rw [← gauss_kernel_fourier_eq hσ u v]; push_cast; rfl
  rw [hcongr, integral_const_mul]
  congr 1
  -- Swap `∫ u in Set.Ioc a b` and `∫ t : ℝ`:
  let F : ℝ → ℝ → ℂ := fun u t =>
    Complex.exp (Complex.I * ((v - u : ℝ) : ℂ) * (t : ℂ))
      * Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioc a b)).prod volume) := by
    have hdom : Integrable (Function.uncurry fun (_ : ℝ) (t : ℝ) => Real.exp (-(σ ^ 2 / 2) * t ^ 2))
        ((volume.restrict (Set.Ioc a b)).prod volume) := by
      have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc a b) :=
        integrableOn_const (by simp)
      have h2 : Integrable (fun t : ℝ => Real.exp (-(σ ^ 2 / 2) * t ^ 2)) :=
        integrable_exp_neg_mul_sq (by positivity)
      have h3 := h1.mul_prod h2
      exact h3.congr (Filter.Eventually.of_forall fun p => by simp [Function.uncurry])
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul]
    have h1 : ‖Complex.exp (Complex.I * ((v - p.1 : ℝ) : ℂ) * (p.2 : ℂ))‖ = 1 := by
      have hrew : Complex.I * ((v - p.1 : ℝ) : ℂ) * (p.2 : ℂ) = (((v - p.1) * p.2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (p.2 : ℂ) ^ 2)‖
        = Real.exp (-(σ ^ 2 / 2) * p.2 ^ 2) := by
      rw [show -((σ ^ 2 / 2 : ℝ) : ℂ) * (p.2 : ℂ) ^ 2 = ((-(σ ^ 2 / 2) * p.2 ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h1, one_mul, h2]
  rw [MeasureTheory.integral_integral_swap hF_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [F]
  have hpull : (fun u : ℝ => Complex.exp (Complex.I * ((v - u : ℝ) : ℂ) * (t : ℂ))
        * Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2))
      = fun (u : ℝ) => (Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)
          * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)))
          * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) := by
    ext u
    have hadd : Complex.I * ((v - u : ℝ) : ℂ) * (t : ℂ)
        = Complex.I * (t : ℂ) * (v : ℂ) + -Complex.I * (t : ℂ) * (u : ℂ) := by push_cast; ring
    rw [hadd, Complex.exp_add]; ring
  rw [hpull, integral_const_mul]
  ring

/-- Uniform Gaussian-smoothed expectation comparison from characteristic function proximity on `[-T, T]`. -/
theorem gaussSmooth_approx_of_mgf {a b σ ε : ℝ} (hab : a ≤ b) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ (S : Finset ℝ) (η : ℝ), (∀ s ∈ S, 0 ≤ s ∧ s ≤ 1 / 4) ∧ 0 < η ∧
      ∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ), (∀ x, 0 ≤ w x) → (∑ x : Ω, w x = 1) →
        ∀ (V : Ω → ℝ), (∑ x : Ω, w x * Real.exp (|V x| / 2) ≤ 5) →
        (∀ s ∈ S, |(∑ x : Ω, w x * Real.exp (s * V x)) - Real.exp (-s + s ^ 2 / 2)| ≤ η) →
        |(∑ x : Ω, w x * v3GaussSmooth a b σ (V x))
          - ∫ u : ℝ, v3GaussSmooth a b σ u * v3NormalNeg1PDF u| ≤ ε := by
  set L : ℝ := b - a + 1
  have hL : 0 < L := by linarith
  -- Choose `T ≥ 1` so the Gaussian tail in `t` contributes `≤ ε / 2`:
  set T : ℝ := max 1 (4 * L / (σ ^ 2 * ε))
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  -- Choose `ε₁ > 0` so the main range `|t| ≤ T` contributes `≤ ε / 2`:
  set ε₁ : ℝ := (ε * σ) / (4 * L)
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨S, η, hS, hη, hcf⟩ := charFn_uniform_of_mgf hT_pos.le hε₁
  refine ⟨S, η, hS, hη, fun {Ω} _ w hw hw1 V hEhalf hmgf => ?_⟩
  let g_hat : ℝ → ℂ := fun t =>
    Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)
      * (∫ u in Set.Ioc a b, Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)))
  let φ_w : ℝ → ℂ := fun t => ∑ x : Ω, (w x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (V x : ℂ))
  let φ_N : ℝ → ℂ := fun t => Complex.exp (-Complex.I * (t : ℂ) - ((t : ℂ) ^ 2) / 2)
  have hg_norm : ∀ t : ℝ, ‖g_hat t‖ ≤ (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := fun t => by
    dsimp only [g_hat]
    rw [norm_mul]
    have h1 : ‖Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)‖ = Real.exp (-(σ ^ 2 / 2) * t ^ 2) := by
      rw [show -((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 = ((-(σ ^ 2 / 2) * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 : ‖∫ u in Set.Ioc a b, Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))‖ ≤ b - a := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have h1u : ∀ u : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))‖ = 1 := fun u => by
        have hrew : -Complex.I * (t : ℂ) * (u : ℂ) = ((-(t * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      simp_rw [h1u, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hab]
      exact le_rfl
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hφw_norm : ∀ t : ℝ, ‖φ_w t‖ ≤ 1 := fun t => by
    dsimp only [φ_w]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ x : Ω, ‖(w x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (V x : ℂ))‖
          = ∑ x : Ω, w x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hrew : Complex.I * (t : ℂ) * (V x : ℂ) = ((t * V x : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x), hrew,
              Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ 1 := le_of_eq hw1
  have hφN_norm : ∀ t : ℝ, ‖φ_N t‖ ≤ 1 := fun t => by
    dsimp only [φ_N]
    rw [Complex.norm_exp]
    have hre : (-Complex.I * (t : ℂ) - ((t : ℂ) ^ 2) / 2).re = -(t ^ 2) / 2 := by
      rw [Complex.sub_re, Complex.div_ofNat_re, sq, Complex.mul_re]
      simp [sq]; ring
    rw [hre]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  -- Express both expectations via `g_hat`:
  have hEw : ((∑ x : Ω, w x * v3GaussSmooth a b σ (V x) : ℝ) : ℂ)
      = ((1 / (2 * Real.pi : ℝ) : ℝ) : ℂ) * ∫ t : ℝ, g_hat t * φ_w t := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, v3GaussSmooth_fourier_eq hab hσ]
    have hpull : ∑ x : Ω, (w x : ℂ) * (((1 / (2 * Real.pi : ℝ) : ℝ) : ℂ)
          * ∫ t : ℝ, g_hat t * Complex.exp (Complex.I * (t : ℂ) * (V x : ℂ)))
        = ((1 / (2 * Real.pi : ℝ) : ℝ) : ℂ)
          * ∑ x : Ω, ∫ t : ℝ, g_hat t * ((w x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (V x : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, mul_comm (w x : ℂ), mul_assoc, ← integral_const_mul]
      congr 1; congr 1; ext t; ring
    rw [hpull]
    congr 1
    rw [← v3_integral_finset_sum]
    · congr 1; ext t; dsimp only [φ_w]; rw [Finset.mul_sum]
    · intro x _
      have hdom : Integrable (fun t : ℝ => ((b - a) * w x) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) :=
        (integrable_exp_neg_mul_sq (by positivity)).const_mul _
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · dsimp only [g_hat]
        have hcont : Continuous (fun t : ℝ => ∫ u in Set.Ioc a b, Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) := by
          refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) (by fun_prop) (fun t => Filter.Eventually.of_forall fun u => ?_)
            (integrableOn_const (by simp)) (Filter.Eventually.of_forall fun u => by fun_prop)
          have hrew : -Complex.I * (t : ℂ) * (u : ℂ) = ((-(t * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        exact (Continuous.mul (by fun_prop) hcont).aestronglyMeasurable.mul (by fun_prop)
      · rw [norm_mul (g_hat t), norm_mul (w x : ℂ), Complex.norm_real, Real.norm_of_nonneg (hw x)]
        have hrew : Complex.I * (t : ℂ) * (V x : ℂ) = ((t * V x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I, mul_one]
        have h1 := hg_norm t
        nlinarith [hw x, Real.exp_pos (-(σ ^ 2 / 2) * t ^ 2)]
  have hEN : ((∫ u : ℝ, v3GaussSmooth a b σ u * v3NormalNeg1PDF u : ℝ) : ℂ)
      = ((1 / (2 * Real.pi : ℝ) : ℝ) : ℂ) * ∫ t : ℝ, g_hat t * φ_N t := by
    have hint_gN : Integrable (fun u : ℝ => v3GaussSmooth a b σ u * v3NormalNeg1PDF u) := by
      refine integrable_v3NormalNeg1PDF.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
      · have hcont : Continuous (fun u : ℝ => v3GaussSmooth a b σ u) := by
          unfold v3GaussSmooth
          refine continuous_of_dominated (bound := fun _ => 1 / (Real.sqrt (2 * Real.pi) * σ))
            (fun _ => (by fun_prop : Continuous fun x : ℝ => _).aestronglyMeasurable)
            (fun u => Filter.Eventually.of_forall fun x => ?_)
            (integrableOn_const (by simp))
            (Filter.Eventually.of_forall fun x => by fun_prop)
          rw [Real.norm_of_nonneg (by positivity)]
          have hexp : Real.exp (-((x - u) ^ 2) / (2 * σ ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          nlinarith [show 0 ≤ 1 / (Real.sqrt (2 * Real.pi) * σ) by positivity]
        exact (hcont.mul (by unfold v3NormalNeg1PDF v3StdNormalPDF; fun_prop)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (v3GaussSmooth_nonneg a b hσ u) (v3NormalNeg1PDF_nonneg u))]
        have h1 := v3GaussSmooth_le_one a b hσ u
        nlinarith [v3NormalNeg1PDF_nonneg u]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_gN
    rw [show ((∫ u : ℝ, v3GaussSmooth a b σ u * v3NormalNeg1PDF u : ℝ) : ℂ)
        = ∫ u : ℝ, ((v3GaussSmooth a b σ u * v3NormalNeg1PDF u : ℝ) : ℂ) from hcomm.symm]
    have hrew : (fun u : ℝ => ((v3GaussSmooth a b σ u * v3NormalNeg1PDF u : ℝ) : ℂ))
        = fun (u : ℝ) => ((1 / (2 * Real.pi : ℝ) : ℝ) : ℂ)
            * ∫ t : ℝ, g_hat t * (Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * (v3NormalNeg1PDF u : ℂ)) := by
      ext u
      rw [Complex.ofReal_mul, v3GaussSmooth_fourier_eq hab hσ u, mul_assoc, ← integral_mul_const]
      congr 1; congr 1; ext t; ring
    rw [hrew, integral_const_mul]
    congr 1
    -- Swap `∫ u : ℝ` and `∫ t : ℝ` via Fubini:
    let H : ℝ → ℝ → ℂ := fun u t =>
      g_hat t * (Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * (v3NormalNeg1PDF u : ℂ))
    have hcont_ghat : Continuous g_hat := by
      dsimp only [g_hat]
      refine Continuous.mul (by fun_prop) ?_
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) (by fun_prop) (fun t => Filter.Eventually.of_forall fun u => ?_)
        (integrableOn_const (by simp)) (Filter.Eventually.of_forall fun u => by fun_prop)
      have hrew : -Complex.I * (t : ℂ) * (u : ℂ) = ((-(t * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
      have hdom : Integrable (Function.uncurry fun (u : ℝ) (t : ℝ) =>
          v3NormalNeg1PDF u * ((b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2))) (volume.prod volume) :=
        integrable_v3NormalNeg1PDF.mul_prod ((integrable_exp_neg_mul_sq (by positivity)).const_mul (b - a))
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
      · exact (hcont_ghat.comp continuous_snd).aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (by unfold v3NormalNeg1PDF v3StdNormalPDF; fun_prop))
      · dsimp only [Function.uncurry, H]
        rw [norm_mul (g_hat p.2), norm_mul (Complex.exp (Complex.I * (p.2 : ℂ) * (p.1 : ℂ))),
          Complex.norm_real, Real.norm_of_nonneg (v3NormalNeg1PDF_nonneg p.1)]
        have hrew : Complex.I * (p.2 : ℂ) * (p.1 : ℂ) = ((p.2 * p.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm (v3NormalNeg1PDF p.1)]
        exact mul_le_mul_of_nonneg_right (hg_norm p.2) (v3NormalNeg1PDF_nonneg p.1)
    rw [MeasureTheory.integral_integral_swap hH_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [H]
    rw [integral_const_mul, integral_cexp_v3NormalNeg1PDF t]
  -- Now take norm of the difference:
  have hcont_ghat : Continuous g_hat := by
    dsimp only [g_hat]
    refine Continuous.mul (by fun_prop) ?_
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) (by fun_prop) (fun t => Filter.Eventually.of_forall fun u => ?_)
      (integrableOn_const (by simp)) (Filter.Eventually.of_forall fun u => by fun_prop)
    have hrew : -Complex.I * (t : ℂ) * (u : ℂ) = ((-(t * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  have hint_w : Integrable (fun t : ℝ => g_hat t * φ_w t) := by
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < σ ^ 2 / 2)).const_mul (b - a)).mono'
      (hcont_ghat.mul (by dsimp only [φ_w]; fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    calc ‖g_hat t‖ * ‖φ_w t‖ ≤ ((b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) * 1 :=
          mul_le_mul (hg_norm t) (hφw_norm t) (norm_nonneg _) (by positivity)
      _ = (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := mul_one _
  have hint_N : Integrable (fun t : ℝ => g_hat t * φ_N t) := by
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < σ ^ 2 / 2)).const_mul (b - a)).mono'
      (hcont_ghat.mul (by dsimp only [φ_N]; fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    calc ‖g_hat t‖ * ‖φ_N t‖ ≤ ((b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) * 1 :=
          mul_le_mul (hg_norm t) (hφN_norm t) (norm_nonneg _) (by positivity)
      _ = (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := mul_one _
  have habs_eq : |(∑ x : Ω, w x * v3GaussSmooth a b σ (V x))
        - ∫ u : ℝ, v3GaussSmooth a b σ u * v3NormalNeg1PDF u|
      ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, ((b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) * ‖φ_w t - φ_N t‖ := by
    have hnorm_eq : |(∑ x : Ω, w x * v3GaussSmooth a b σ (V x))
          - ∫ u : ℝ, v3GaussSmooth a b σ u * v3NormalNeg1PDF u|
        = ‖((∑ x : Ω, w x * v3GaussSmooth a b σ (V x) : ℝ) : ℂ)
            - ((∫ u : ℝ, v3GaussSmooth a b σ u * v3NormalNeg1PDF u : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hEw, hEN, ← mul_sub, ← integral_sub hint_w hint_N, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
    have hdom2 : Integrable (fun t : ℝ => ((b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) * ‖φ_w t - φ_N t‖) := by
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < σ ^ 2 / 2)).const_mul (2 * (b - a))).mono'
        (by
          have hc1 : Continuous (fun t : ℝ => (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) := by fun_prop
          have hc2 : Continuous (fun t : ℝ => ‖φ_w t - φ_N t‖) := by
            dsimp only [φ_w, φ_N]; fun_prop
          exact (hc1.mul hc2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
      have h2 : ‖φ_w t - φ_N t‖ ≤ 2 := by
        calc ‖φ_w t - φ_N t‖ ≤ ‖φ_w t‖ + ‖φ_N t‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hφw_norm t) (hφN_norm t)
          _ = 2 := by norm_num
      have hba : 0 ≤ b - a := by linarith
      have hexp_nn : 0 ≤ (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := by positivity
      calc
        (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) * ‖φ_w t - φ_N t‖
            ≤ (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) * 2 :=
              mul_le_mul_of_nonneg_left h2 hexp_nn
        _ = 2 * (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := by ring
    refine integral_mono (hint_w.sub hint_N).norm hdom2 fun t => ?_
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hg_norm t) (norm_nonneg _)
  -- Pointwise bound on `((b - a) * exp(-(σ^2/2) t^2)) * ‖φ_w t - φ_N t‖`:
  -- `≤ ε₁ * (b - a) * exp(-(σ^2/2) t^2) + 2 * (b - a) * (|t| / T) * exp(-(σ^2/2) t^2)`!
  -- Wait: that avoids splitting sets completely!!
  have hpt_split : ∀ t : ℝ,
      ((b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) * ‖φ_w t - φ_N t‖
        ≤ (ε₁ * (b - a)) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)
          + (2 * (b - a) / T) * (|t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) := fun t => by
    have hba : 0 ≤ b - a := by linarith
    have hexp : 0 < Real.exp (-(σ ^ 2 / 2) * t ^ 2) := Real.exp_pos _
    by_cases ht : |t| ≤ T
    · have hcf_t := hcf w hw V hEhalf hmgf t ht
      have hnn : 0 ≤ (2 * (b - a) / T) * (|t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) := by positivity
      have h1 : ((b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) * ‖φ_w t - φ_N t‖
          ≤ ((b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) * ε₁ :=
        mul_le_mul_of_nonneg_left hcf_t (by positivity)
      linarith
    · push Not at ht
      have h2 : ‖φ_w t - φ_N t‖ ≤ 2 := by
        calc ‖φ_w t - φ_N t‖ ≤ ‖φ_w t‖ + ‖φ_N t‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hφw_norm t) (hφN_norm t)
          _ = 2 := by norm_num
      have h1 : (1 : ℝ) ≤ |t| / T := (one_le_div hT_pos).mpr ht.le
      have hnn : 0 ≤ (ε₁ * (b - a)) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := by positivity
      have h3 : ((b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) * ‖φ_w t - φ_N t‖
          ≤ 2 * (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := by nlinarith
      have h4 : 2 * (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)
          ≤ (2 * (b - a) / T) * (|t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) by positivity)
        have hrew : 2 * (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) * (|t| / T)
            = (2 * (b - a) / T) * (|t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) := by ring
        linarith
      linarith
  -- Compute the two elementary Gaussian integrals:
  -- 1. `∫ exp(-(σ²/2) t²) dt = √(2π) / σ`
  have hint_g1 : ∫ t : ℝ, Real.exp (-(σ ^ 2 / 2) * t ^ 2) = Real.sqrt (2 * Real.pi) / σ := by
    rw [integral_gaussian]
    have h1 : Real.pi / (σ ^ 2 / 2) = 2 * Real.pi / σ ^ 2 := by ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
  -- 2. `∫ |t| * exp(-(σ²/2) t²) dt = 2 / σ²`
  have hint_abs_integrable : Integrable (fun t : ℝ => |t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) := by
    have hpos : 0 < σ ^ 2 / 4 := by positivity
    refine ((integrable_exp_neg_mul_sq hpos).const_mul (2 / σ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hu : (σ / 2) * |t| ≤ Real.exp ((σ ^ 2 / 4) * t ^ 2) := by
      have hsq : (σ / 2) * |t| ≤ 1 + ((σ / 2) * |t|) ^ 2 := by
        nlinarith [sq_nonneg ((σ / 2) * |t| - 1)]
      have h1 : ((σ / 2) * |t|) ^ 2 = (σ ^ 2 / 4) * t ^ 2 := by rw [mul_pow, sq_abs]; ring
      rw [h1] at hsq
      exact hsq.trans (by linarith [Real.add_one_le_exp ((σ ^ 2 / 4) * t ^ 2)])
    have ht_le : |t| ≤ (2 / σ) * Real.exp ((σ ^ 2 / 4) * t ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 / σ by positivity)
      have hlhs : (2 / σ) * ((σ / 2) * |t|) = |t| := by field_simp [hσ.ne']
      linarith
    have hprod : Real.exp ((σ ^ 2 / 4) * t ^ 2) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)
        = Real.exp (-(σ ^ 2 / 4) * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    calc
      |t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2)
          ≤ ((2 / σ) * Real.exp ((σ ^ 2 / 4) * t ^ 2)) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) :=
            mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
      _ = (2 / σ) * Real.exp (-(σ ^ 2 / 4) * t ^ 2) := by rw [mul_assoc, hprod]
  have hint_abs_val : ∫ t : ℝ, |t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2) = 2 / σ ^ 2 := by
    have hIoi : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(σ ^ 2 / 2) * t ^ 2) = 1 / σ ^ 2 := by
      have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivAt (fun y : ℝ => -(1 / σ ^ 2) * Real.exp (-(σ ^ 2 / 2) * y ^ 2))
            (t * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) t := fun t _ => by
        have h1 : HasDerivAt (fun y : ℝ => -(σ ^ 2 / 2) * y ^ 2) (-(σ ^ 2) * t) t := by
          have h := (hasDerivAt_pow 2 t).const_mul (-(σ ^ 2 / 2))
          convert h using 1; ring
        have h2 := h1.exp.const_mul (-(1 / σ ^ 2))
        convert h2 using 1; field_simp [hσ.ne']
      have htend : Tendsto (fun y : ℝ => -(1 / σ ^ 2) * Real.exp (-(σ ^ 2 / 2) * y ^ 2)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun y : ℝ => -(σ ^ 2 / 2) * y ^ 2) atTop atBot := by
          have h1 : Tendsto (fun y : ℝ => (σ ^ 2 / 2) * y ^ 2) atTop atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity)
          exact (tendsto_neg_atTop_atBot.comp h1).congr fun y => by simp [neg_mul]
        have hmul := (Real.tendsto_exp_atBot.comp hsq).const_mul (-(1 / σ ^ 2))
        rw [mul_zero] at hmul
        exact hmul
      have hdom : IntegrableOn (fun t : ℝ => t * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) (Set.Ioi 0) :=
        hint_abs_integrable.integrableOn.congr_fun (fun t ht => by dsimp only; rw [abs_of_pos ht]) measurableSet_Ioi
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hdom htend
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero, mul_one] at hftc
      linarith
    have hsplit : ∫ t : ℝ, |t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2)
        = (∫ t in Set.Iic (0 : ℝ), |t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2))
          + (∫ t in Set.Ioi (0 : ℝ), |t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_abs_integrable.integrableOn hint_abs_integrable.integrableOn,
        Set.Iic_union_Ioi, setIntegral_univ]
    have hpos_eq : ∫ t in Set.Ioi (0 : ℝ), |t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2) = 1 / σ ^ 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [abs_of_pos ht]), hIoi]
    have hneg_eq : ∫ t in Set.Iic (0 : ℝ), |t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2) = 1 / σ ^ 2 := by
      rw [show (0 : ℝ) = -(0 : ℝ) by ring, integral_Iic_neg_eq_Ici, integral_Ici_eq_integral_Ioi]
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), |-t| * Real.exp (-(σ ^ 2 / 2) * (-t) ^ 2)
          = ∫ t in Set.Ioi (0 : ℝ), |t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp
      rw [hcongr, hpos_eq]
    rw [hsplit, hneg_eq, hpos_eq]; ring
  have hdom2 : Integrable (fun t : ℝ => ((b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) * ‖φ_w t - φ_N t‖) := by
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < σ ^ 2 / 2)).const_mul (2 * (b - a))).mono'
      (by
        have hc1 : Continuous (fun t : ℝ => (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) := by fun_prop
        have hc2 : Continuous (fun t : ℝ => ‖φ_w t - φ_N t‖) := by dsimp only [φ_w, φ_N]; fun_prop
        exact (hc1.mul hc2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
    have h2 : ‖φ_w t - φ_N t‖ ≤ 2 := by
      calc ‖φ_w t - φ_N t‖ ≤ ‖φ_w t‖ + ‖φ_N t‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hφw_norm t) (hφN_norm t)
        _ = 2 := by norm_num
    have hba : 0 ≤ b - a := by linarith
    have hexp_nn : 0 ≤ (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := by positivity
    calc
      (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) * ‖φ_w t - φ_N t‖
          ≤ (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left h2 hexp_nn
      _ = 2 * (b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := by ring
  have hrhs_int : Integrable (fun t : ℝ =>
      (ε₁ * (b - a)) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)
        + (2 * (b - a) / T) * (|t| * Real.exp (-(σ ^ 2 / 2) * t ^ 2))) :=
    ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).add (hint_abs_integrable.const_mul _)
  have hint_bd := integral_mono hdom2 hrhs_int hpt_split
  rw [integral_add ((integrable_exp_neg_mul_sq (by positivity)).const_mul _) (hint_abs_integrable.const_mul _),
    integral_const_mul, integral_const_mul, hint_g1, hint_abs_val] at hint_bd
  -- Final arithmetic: `(1 / (2 π)) * (ε₁ (b - a) √(2π)/σ + (2 (b - a) / T) * (2 / σ²)) ≤ ε`:
  have hpi1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.pi_gt_three]
  have h2pi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hba_le : b - a ≤ L := by dsimp only [L]; linarith
  have hterm1 : (1 / (2 * Real.pi)) * ((ε₁ * (b - a)) * (Real.sqrt (2 * Real.pi) / σ)) ≤ ε / 2 := by
    have h1 : Real.sqrt (2 * Real.pi) / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hsq : Real.sqrt (2 * Real.pi) ≤ 2 * Real.pi := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity), hpi1]
      exact hsq
    have h2 : (1 / (2 * Real.pi)) * ((ε₁ * (b - a)) * (Real.sqrt (2 * Real.pi) / σ))
        = (Real.sqrt (2 * Real.pi) / (2 * Real.pi)) * (ε₁ * (b - a) / σ) := by ring
    rw [h2]
    have h3 : ε₁ * (b - a) / σ ≤ ε / 4 := by
      have hmul : ε₁ * (b - a) ≤ ε₁ * L := mul_le_mul_of_nonneg_left hba_le hε₁.le
      have hdiv := div_le_div_of_nonneg_right hmul hσ.le
      have heq : ε₁ * L / σ = ε / 4 := by dsimp only [ε₁]; field_simp [hL.ne', hσ.ne']
      linarith
    have hnn : 0 ≤ ε₁ * (b - a) / σ := by
      have : 0 ≤ b - a := by linarith
      positivity
    nlinarith
  have hterm2 : (1 / (2 * Real.pi)) * ((2 * (b - a) / T) * (2 / σ ^ 2)) ≤ ε / 2 := by
    have hTge : 4 * L / (σ ^ 2 * ε) ≤ T := le_max_right _ _
    have h1 : 1 / (2 * Real.pi) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
    have h2 : (2 * (b - a) / T) * (2 / σ ^ 2) ≤ 4 * L / (T * σ ^ 2) := by
      have heq : (2 * (b - a) / T) * (2 / σ ^ 2) = 4 * (b - a) / (T * σ ^ 2) := by ring
      rw [heq]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h3 : 4 * L / (T * σ ^ 2) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have h4 := (div_le_iff₀ (by positivity : 0 < σ ^ 2 * ε)).mp hTge
      linarith
    have hnn : 0 ≤ (2 * (b - a) / T) * (2 / σ ^ 2) := by
      have : 0 ≤ b - a := by linarith
      positivity
    nlinarith
  have hcomb : (1 / (2 * Real.pi)) * ∫ t : ℝ, ((b - a) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) * ‖φ_w t - φ_N t‖
      ≤ (1 / (2 * Real.pi)) * ((ε₁ * (b - a)) * (Real.sqrt (2 * Real.pi) / σ))
        + (1 / (2 * Real.pi)) * ((2 * (b - a) / T) * (2 / σ ^ 2)) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hint_bd (by positivity)
  linarith

/-- Pointwise lower bound on `v3GaussSmooth (a - δ) (b + δ) σ v` when `v ∈ [a, b]`. -/
theorem v3GaussSmooth_ge_of_mem {a b δ σ v : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hlo : a ≤ v) (hhi : v ≤ b) :
    1 - 2 * (σ / δ) ≤ v3GaussSmooth (a - δ) (b + δ) σ v := by
  unfold v3GaussSmooth
  have hsub : Set.Ioc (v - δ) (v + δ) ⊆ Set.Ioc (a - δ) (b + δ) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hint_g : Integrable (fun u : ℝ => (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2))) := by
    have h2 : Integrable (fun u : ℝ => (1 / σ) * v3StdNormalPDF ((u - v) / σ)) :=
      ((integrable_v3StdNormalPDF.comp_div hσ.ne').comp_sub_right v).const_mul (1 / σ)
    refine h2.congr (Filter.Eventually.of_forall fun u => ?_)
    dsimp only; unfold v3StdNormalPDF; rw [div_pow]; field_simp [hσ.ne']
  have hmono : ∫ u in Set.Ioc (v - δ) (v + δ), (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2))
      ≤ ∫ u in Set.Ioc (a - δ) (b + δ), (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2)) :=
    setIntegral_mono_set hint_g.integrableOn (Filter.Eventually.of_forall fun _ => by positivity)
      (Filter.Eventually.of_forall hsub)
  -- Change of variables `y = (u - v) / σ` maps `Set.Ioc (v - δ) (v + δ)` to `Set.Ioc (-δ/σ) (δ/σ)`:
  have hchg : ∫ u in Set.Ioc (v - δ) (v + δ), (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2))
      = ∫ y in Set.Ioc (-(δ / σ)) (δ / σ), v3StdNormalPDF y := by
    have hrew : (fun u : ℝ => (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2)))
        = fun u => (1 / σ) * v3StdNormalPDF ((u - v) / σ) := by
      ext u; unfold v3StdNormalPDF; rw [div_pow]; field_simp [hσ.ne']
    have hδσ : 0 < δ / σ := by positivity
    rw [hrew, integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : v - δ ≤ v + δ),
      ← intervalIntegral.integral_of_le (by linarith : -(δ / σ) ≤ δ / σ)]
    have hcomp := intervalIntegral.integral_comp_sub_right (fun y => v3StdNormalPDF (y / σ)) v (a := v - δ) (b := v + δ)
    simp only [sub_sub_cancel_left, add_sub_cancel_left] at hcomp
    rw [hcomp]
    have hdiv := intervalIntegral.integral_comp_div (f := v3StdNormalPDF) (a := -δ) (b := δ) hσ.ne'
    rw [hdiv, smul_eq_mul, neg_div]
    field_simp [hσ.ne']
  -- Split `∫ ℝ = ∫ Iic (-R) + ∫ Ioc (-R) R + ∫ Ioi R`:
  set R : ℝ := δ / σ
  have hR : 0 < R := by positivity
  have htot : ∫ y : ℝ, v3StdNormalPDF y
      = v3StdNormalCDF (-R) + (∫ y in Set.Ioc (-R) R, v3StdNormalPDF y)
        + ∫ y in Set.Ioi R, v3StdNormalPDF y := by
    have h1 : v3StdNormalCDF (-R) + ∫ y in Set.Ioc (-R) R, v3StdNormalPDF y = v3StdNormalCDF R := by
      unfold v3StdNormalCDF
      rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        integrable_v3StdNormalPDF.integrableOn integrable_v3StdNormalPDF.integrableOn,
        Set.Iic_union_Ioc_eq_Iic (by linarith)]
    rw [h1, v3StdNormalCDF_add_Ioi R, integral_v3StdNormalPDF_eq_one]
  have h1 := v3StdNormalCDF_neg_le hR
  have h2 := integral_Ioi_v3StdNormalPDF_le hR
  have hRinv : 1 / R = σ / δ := by dsimp only [R]; field_simp [hσ.ne', hδ.ne']
  rw [integral_v3StdNormalPDF_eq_one] at htot
  rw [hRinv] at h1 h2
  linarith

/-- Pointwise upper bound on `v3GaussSmooth c d σ v` when `v` has distance `≥ δ` from `[c, d]`. -/
theorem v3GaussSmooth_le_of_far {c d δ σ v : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hfar : v ≤ c - δ ∨ d + δ ≤ v) :
    v3GaussSmooth c d σ v ≤ 1 / (δ / σ) := by
  unfold v3GaussSmooth
  have hrew : (fun u : ℝ => (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((u - v) ^ 2) / (2 * σ ^ 2)))
      = fun u => (1 / σ) * v3StdNormalPDF ((u - v) / σ) := by
    ext u; unfold v3StdNormalPDF; rw [div_pow]; field_simp [hσ.ne']
  rw [hrew, integral_const_mul]
  by_cases hcd : c ≤ d
  · rw [← intervalIntegral.integral_of_le hcd]
    have hcomp := intervalIntegral.integral_comp_sub_right (fun y => v3StdNormalPDF (y / σ)) v (a := c) (b := d)
    rw [hcomp]
    have hdiv := intervalIntegral.integral_comp_div (f := v3StdNormalPDF) (a := c - v) (b := d - v) hσ.ne'
    rw [hdiv, smul_eq_mul, ← mul_assoc, one_div, inv_mul_cancel₀ hσ.ne', one_mul,
      intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) hσ.le)]
    rcases hfar with hle | hge
    · have hsub : Set.Ioc ((c - v) / σ) ((d - v) / σ) ⊆ Set.Ioi (δ / σ) := fun y hy =>
        lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hσ.le) hy.1
      exact (setIntegral_mono_set integrable_v3StdNormalPDF.integrableOn
        (Filter.Eventually.of_forall fun _ => v3StdNormalPDF_nonneg _) (Filter.Eventually.of_forall hsub)).trans
        (integral_Ioi_v3StdNormalPDF_le (by positivity))
    · have hsub : Set.Ioc ((c - v) / σ) ((d - v) / σ) ⊆ Set.Iic (-(δ / σ)) := fun y hy =>
        le_trans hy.2 (by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (by linarith) hσ.le)
      exact (setIntegral_mono_set integrable_v3StdNormalPDF.integrableOn
        (Filter.Eventually.of_forall fun _ => v3StdNormalPDF_nonneg _) (Filter.Eventually.of_forall hsub)).trans
        (v3StdNormalCDF_neg_le (by positivity))
  · push Not at hcd
    rw [Set.Ioc_eq_empty_of_le hcd.le, setIntegral_empty, mul_zero]
    positivity

/-- Normal integral of `v3GaussSmooth c d σ` differs from `∫_{Ioc c d} v3NormalNeg1PDF` by `≤ 4 δ + 2 σ / δ`. -/
theorem abs_integral_v3GaussSmooth_sub_Ioc_le {c d δ σ : ℝ} (_hcd : c ≤ d) (hδ : 0 < δ) (hσ : 0 < σ) :
    |(∫ u : ℝ, v3GaussSmooth c d σ u * v3NormalNeg1PDF u) - ∫ u in Set.Ioc c d, v3NormalNeg1PDF u|
      ≤ 4 * δ + 2 * (σ / δ) := by
  have hint_g : Integrable (fun u : ℝ => v3GaussSmooth c d σ u * v3NormalNeg1PDF u) := by
    refine integrable_v3NormalNeg1PDF.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
    · have hcont : Continuous (fun u : ℝ => v3GaussSmooth c d σ u) := by
        unfold v3GaussSmooth
        refine continuous_of_dominated (bound := fun _ => 1 / (Real.sqrt (2 * Real.pi) * σ))
          (fun _ => (by fun_prop : Continuous fun x : ℝ => _).aestronglyMeasurable)
          (fun u => Filter.Eventually.of_forall fun x => ?_)
          (integrableOn_const (by simp))
          (Filter.Eventually.of_forall fun x => by fun_prop)
        rw [Real.norm_of_nonneg (by positivity)]
        have hexp : Real.exp (-((x - u) ^ 2) / (2 * σ ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        nlinarith [show 0 ≤ 1 / (Real.sqrt (2 * Real.pi) * σ) by positivity]
      exact (hcont.mul (by unfold v3NormalNeg1PDF v3StdNormalPDF; fun_prop)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (v3GaussSmooth_nonneg c d hσ u) (v3NormalNeg1PDF_nonneg u))]
      have h1 := v3GaussSmooth_le_one c d hσ u
      nlinarith [v3NormalNeg1PDF_nonneg u]
  have hind_int : Integrable (Set.indicator (Set.Ioc c d) v3NormalNeg1PDF) :=
    integrable_v3NormalNeg1PDF.indicator measurableSet_Ioc
  rw [← integral_indicator measurableSet_Ioc, ← integral_sub hint_g hind_int]
  refine abs_integral_le_integral_abs.trans ?_
  -- Pointwise bound by `2 (σ/δ) * v3NormalNeg1PDF u + 1_{u ∈ Ioc (c-δ) (c+δ)} + 1_{u ∈ Ioc (d-δ) (d+δ)}`:
  let S₁ := Set.Ioc (c - δ) (c + δ)
  let S₂ := Set.Ioc (d - δ) (d + δ)
  have hpt : ∀ u : ℝ,
      |v3GaussSmooth c d σ u * v3NormalNeg1PDF u - Set.indicator (Set.Ioc c d) v3NormalNeg1PDF u|
        ≤ (2 * (σ / δ)) * v3NormalNeg1PDF u
          + S₁.indicator (fun _ => (1 : ℝ)) u
          + S₂.indicator (fun _ => (1 : ℝ)) u := fun u => by
    have hnn_p : 0 ≤ v3NormalNeg1PDF u := v3NormalNeg1PDF_nonneg u
    have hle1_p : v3NormalNeg1PDF u ≤ 1 := v3NormalNeg1PDF_le_one u
    have hnn_g : 0 ≤ v3GaussSmooth c d σ u := v3GaussSmooth_nonneg c d hσ u
    have hle1_g : v3GaussSmooth c d σ u ≤ 1 := v3GaussSmooth_le_one c d hσ u
    have hi1 : 0 ≤ S₁.indicator (fun _ => (1 : ℝ)) u := Set.indicator_nonneg (fun _ _ => by norm_num) u
    have hi2 : 0 ≤ S₂.indicator (fun _ => (1 : ℝ)) u := Set.indicator_nonneg (fun _ _ => by norm_num) u
    by_cases h1 : u ≤ c - δ
    · have hnot : u ∉ Set.Ioc c d := fun hu => by linarith [hu.1]
      rw [Set.indicator_of_notMem hnot, sub_zero, abs_of_nonneg (mul_nonneg hnn_g hnn_p)]
      have hfar := v3GaussSmooth_le_of_far (c := c) (d := d) hδ hσ (Or.inl h1)
      have hinv : 1 / (δ / σ) = σ / δ := by field_simp [hδ.ne', hσ.ne']
      rw [hinv] at hfar
      nlinarith
    · by_cases h2 : d + δ ≤ u
      · have hnot : u ∉ Set.Ioc c d := fun hu => by linarith [hu.2]
        rw [Set.indicator_of_notMem hnot, sub_zero, abs_of_nonneg (mul_nonneg hnn_g hnn_p)]
        have hfar := v3GaussSmooth_le_of_far (c := c) (d := d) hδ hσ (Or.inr h2)
        have hinv : 1 / (δ / σ) = σ / δ := by field_simp [hδ.ne', hσ.ne']
        rw [hinv] at hfar
        nlinarith
      · by_cases h3 : u ≤ c + δ
        · have hmem : u ∈ S₁ := ⟨by linarith, h3⟩
          rw [Set.indicator_of_mem hmem]
          have hbd : |v3GaussSmooth c d σ u * v3NormalNeg1PDF u - Set.indicator (Set.Ioc c d) v3NormalNeg1PDF u| ≤ 1 := by
            by_cases hm : u ∈ Set.Ioc c d
            · rw [Set.indicator_of_mem hm, abs_le]; constructor <;> nlinarith
            · rw [Set.indicator_of_notMem hm, sub_zero, abs_of_nonneg (mul_nonneg hnn_g hnn_p)]; nlinarith
          have hnn : 0 ≤ (2 * (σ / δ)) * v3NormalNeg1PDF u := by positivity
          linarith
        · by_cases h4 : d - δ < u
          · have hmem : u ∈ S₂ := ⟨h4, by linarith⟩
            rw [Set.indicator_of_mem hmem]
            have hbd : |v3GaussSmooth c d σ u * v3NormalNeg1PDF u - Set.indicator (Set.Ioc c d) v3NormalNeg1PDF u| ≤ 1 := by
              by_cases hm : u ∈ Set.Ioc c d
              · rw [Set.indicator_of_mem hm, abs_le]; constructor <;> nlinarith
              · rw [Set.indicator_of_notMem hm, sub_zero, abs_of_nonneg (mul_nonneg hnn_g hnn_p)]; nlinarith
            have hnn : 0 ≤ (2 * (σ / δ)) * v3NormalNeg1PDF u := by positivity
            linarith
          · -- Strictly inside `[c + δ, d - δ]`:
            have hmem : u ∈ Set.Ioc c d := ⟨by linarith, by linarith⟩
            rw [Set.indicator_of_mem hmem]
            have hge := v3GaussSmooth_ge_of_mem (a := c + δ) (b := d - δ) hδ hσ (by linarith) (by linarith)
            simp only [add_sub_cancel_right, sub_add_cancel] at hge
            rw [abs_le]
            constructor <;> nlinarith
  have hi1_int : Integrable (S₁.indicator (fun _ : ℝ => (1 : ℝ))) :=
    (integrableOn_const (by dsimp only [S₁]; simp : volume S₁ ≠ ⊤)).integrable_indicator measurableSet_Ioc
  have hi2_int : Integrable (S₂.indicator (fun _ : ℝ => (1 : ℝ))) :=
    (integrableOn_const (by dsimp only [S₂]; simp : volume S₂ ≠ ⊤)).integrable_indicator measurableSet_Ioc
  have hrhs_int : Integrable (fun u : ℝ =>
      (2 * (σ / δ)) * v3NormalNeg1PDF u + S₁.indicator (fun _ => (1 : ℝ)) u + S₂.indicator (fun _ => (1 : ℝ)) u) :=
    ((integrable_v3NormalNeg1PDF.const_mul _).add hi1_int).add hi2_int
  calc
    ∫ u : ℝ, |v3GaussSmooth c d σ u * v3NormalNeg1PDF u - Set.indicator (Set.Ioc c d) v3NormalNeg1PDF u|
        ≤ ∫ u : ℝ, ((2 * (σ / δ)) * v3NormalNeg1PDF u
            + S₁.indicator (fun _ => (1 : ℝ)) u + S₂.indicator (fun _ => (1 : ℝ)) u) :=
          integral_mono (hint_g.sub hind_int).abs hrhs_int hpt
    _ = (2 * (σ / δ)) * (∫ u : ℝ, v3NormalNeg1PDF u)
          + (∫ u : ℝ, S₁.indicator (fun _ => (1 : ℝ)) u)
          + (∫ u : ℝ, S₂.indicator (fun _ => (1 : ℝ)) u) := by
          have hint_a : Integrable (fun u : ℝ => (2 * (σ / δ)) * v3NormalNeg1PDF u) :=
            integrable_v3NormalNeg1PDF.const_mul _
          have hint_ab : Integrable (fun u : ℝ => (2 * (σ / δ)) * v3NormalNeg1PDF u + S₁.indicator (fun _ => (1 : ℝ)) u) :=
            hint_a.add hi1_int
          rw [integral_add hint_ab hi2_int, integral_add hint_a hi1_int, integral_const_mul]
    _ = 2 * (σ / δ) + 2 * δ + 2 * δ := by
          rw [integral_v3NormalNeg1PDF_eq_one, mul_one,
            integral_indicator_const _ measurableSet_Ioc, integral_indicator_const _ measurableSet_Ioc,
            smul_eq_mul, smul_eq_mul, mul_one, mul_one,
            Real.volume_real_Ioc_of_le (by linarith), Real.volume_real_Ioc_of_le (by linarith)]
          ring
    _ = 4 * δ + 2 * (σ / δ) := by ring

/-- **Uniform Interval Probability Approximation under `wTilde`:**
For any `a < b` and `ε > 0`, finitely many MGF points `S ⊂ [0, 1/4]` and tolerance `η > 0`
control BOTH `P_{wTilde}(a ≤ V < b)` and `P_{wTilde}(a ≤ V ≤ b)` within `ε` of `∫_{Ioc a b} φ(x + 1) dx`. -/
theorem interval_prob_approx_of_mgf {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∃ (S : Finset ℝ) (η : ℝ), (∀ s ∈ S, 0 ≤ s ∧ s ≤ 1 / 4) ∧ 0 < η ∧
      ∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ), (∀ x, 0 ≤ w x) → (∑ x : Ω, w x = 1) →
        ∀ (V : Ω → ℝ), (∑ x : Ω, w x * Real.exp (|V x| / 2) ≤ 5) →
        (∀ s ∈ S, |(∑ x : Ω, w x * Real.exp (s * V x)) - Real.exp (-s + s ^ 2 / 2)| ≤ η) →
        |(∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x < b), w x)
            - ∫ u in Set.Ioc a b, v3NormalNeg1PDF u| ≤ ε
        ∧ |(∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x ≤ b), w x)
            - ∫ u in Set.Ioc a b, v3NormalNeg1PDF u| ≤ ε := by
  set δ : ℝ := min ((b - a) / 4) (min 1 (ε / 32))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  have hδ_ab : 2 * δ ≤ (b - a) / 2 := by have := min_le_left ((b - a) / 4) (min 1 (ε / 32)); linarith
  have hδ_eps : δ ≤ ε / 32 := (min_le_right _ _).trans (min_le_right _ _)
  set σ : ℝ := δ * min (1 / 4) (ε / 32)
  have hσ : 0 < σ := by positivity
  have hσδ_le : σ / δ ≤ min (1 / 4) (ε / 32) := by
    dsimp only [σ]; rw [mul_div_cancel_left₀ _ hδ.ne']
  have hσδ_14 : σ / δ ≤ 1 / 4 := hσδ_le.trans (min_le_left _ _)
  have hσδ_eps : σ / δ ≤ ε / 32 := hσδ_le.trans (min_le_right _ _)
  have hε0 : 0 < ε / 8 := by positivity
  obtain ⟨S₁, η₁, hS₁, hη₁, hG₁⟩ := gaussSmooth_approx_of_mgf (a := a - δ) (b := b + δ) (by linarith) hσ hε0
  obtain ⟨S₂, η₂, hS₂, hη₂, hG₂⟩ := gaussSmooth_approx_of_mgf (a := a + δ) (b := b - δ) (by linarith) hσ hε0
  refine ⟨S₁ ∪ S₂, min η₁ η₂, ?_, lt_min hη₁ hη₂, fun {Ω} _ w hw hw1 V hEhalf hmgf => ?_⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact hS₁ s h
    · exact hS₂ s h
  · have hmgf₁ : ∀ s ∈ S₁, |(∑ x : Ω, w x * Real.exp (s * V x)) - Real.exp (-s + s ^ 2 / 2)| ≤ η₁ :=
      fun s hs => (hmgf s (Finset.mem_union_left S₂ hs)).trans (min_le_left _ _)
    have hmgf₂ : ∀ s ∈ S₂, |(∑ x : Ω, w x * Real.exp (s * V x)) - Real.exp (-s + s ^ 2 / 2)| ≤ η₂ :=
      fun s hs => (hmgf s (Finset.mem_union_right S₁ hs)).trans (min_le_right _ _)
    have hg1 := hG₁ w hw hw1 V hEhalf hmgf₁
    have hg2 := hG₂ w hw hw1 V hEhalf hmgf₂
    have hN1 := abs_integral_v3GaussSmooth_sub_Ioc_le (c := a - δ) (d := b + δ) (by linarith) hδ hσ
    have hN2 := abs_integral_v3GaussSmooth_sub_Ioc_le (c := a + δ) (d := b - δ) (by linarith) hδ hσ
    -- Compare `∫_{Ioc (a±δ) (b∓δ)} v3NormalNeg1PDF` with `∫_{Ioc a b} v3NormalNeg1PDF`:
    have hIoc_diff : ∀ (c d : ℝ), c ≤ d →
        ∫ u in Set.Ioc c d, v3NormalNeg1PDF u ≤ d - c := fun c d hcd => by
      have h1 : ∫ u in Set.Ioc c d, v3NormalNeg1PDF u ≤ ∫ _u in Set.Ioc c d, (1 : ℝ) :=
        setIntegral_mono_on integrable_v3NormalNeg1PDF.integrableOn (integrableOn_const (by simp))
          measurableSet_Ioc fun u _ => v3NormalNeg1PDF_le_one u
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hcd] at h1
      exact h1
    have hIoc_outer :
        (∫ u in Set.Ioc (a - δ) (b + δ), v3NormalNeg1PDF u) - (∫ u in Set.Ioc a b, v3NormalNeg1PDF u) ≤ 2 * δ := by
      have h1 : Set.Ioc (a - δ) (b + δ) = Set.Ioc (a - δ) a ∪ Set.Ioc a b ∪ Set.Ioc b (b + δ) := by
        ext u; simp only [Set.mem_Ioc, Set.mem_union]; constructor
        · intro ⟨hlo, hhi⟩
          by_cases ha : u ≤ a
          · exact Or.inl (Or.inl ⟨hlo, ha⟩)
          · by_cases hb : u ≤ b
            · exact Or.inl (Or.inr ⟨by linarith, hb⟩)
            · exact Or.inr ⟨by linarith, hhi⟩
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
      rw [h1,
        setIntegral_union (by rw [Set.disjoint_left]; intro u hu1 hu2; rcases hu1 with h | h <;> linarith [h.2, hu2.1])
          measurableSet_Ioc (integrable_v3NormalNeg1PDF.integrableOn) (integrable_v3NormalNeg1PDF.integrableOn),
        setIntegral_union (by rw [Set.disjoint_left]; intro u hu1 hu2; linarith [hu1.2, hu2.1])
          measurableSet_Ioc (integrable_v3NormalNeg1PDF.integrableOn) (integrable_v3NormalNeg1PDF.integrableOn)]
      have hl := hIoc_diff (a - δ) a (by linarith)
      have hr := hIoc_diff b (b + δ) (by linarith)
      linarith
    have hIoc_inner :
        (∫ u in Set.Ioc a b, v3NormalNeg1PDF u) - (∫ u in Set.Ioc (a + δ) (b - δ), v3NormalNeg1PDF u) ≤ 2 * δ := by
      have h1 : Set.Ioc a b = Set.Ioc a (a + δ) ∪ Set.Ioc (a + δ) (b - δ) ∪ Set.Ioc (b - δ) b := by
        ext u; simp only [Set.mem_Ioc, Set.mem_union]; constructor
        · intro ⟨hlo, hhi⟩
          by_cases ha : u ≤ a + δ
          · exact Or.inl (Or.inl ⟨hlo, ha⟩)
          · by_cases hb : u ≤ b - δ
            · exact Or.inl (Or.inr ⟨by linarith, hb⟩)
            · exact Or.inr ⟨by linarith, hhi⟩
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
      rw [h1,
        setIntegral_union (by rw [Set.disjoint_left]; intro u hu1 hu2; rcases hu1 with h | h <;> linarith [h.2, hu2.1])
          measurableSet_Ioc (integrable_v3NormalNeg1PDF.integrableOn) (integrable_v3NormalNeg1PDF.integrableOn),
        setIntegral_union (by rw [Set.disjoint_left]; intro u hu1 hu2; linarith [hu1.2, hu2.1])
          measurableSet_Ioc (integrable_v3NormalNeg1PDF.integrableOn) (integrable_v3NormalNeg1PDF.integrableOn)]
      have hl := hIoc_diff a (a + δ) (by linarith)
      have hr := hIoc_diff (b - δ) b (by linarith)
      linarith
    -- Upper bound on `P_w(a ≤ V ≤ b)` via `v3GaussSmooth (a - δ) (b + δ) σ`:
    have hupper_closed :
        (1 - 2 * (σ / δ)) * (∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x ≤ b), w x)
          ≤ ∑ x : Ω, w x * v3GaussSmooth (a - δ) (b + δ) σ (V x) := by
      rw [Finset.mul_sum]
      calc
        ∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x ≤ b), (1 - 2 * (σ / δ)) * w x
            ≤ ∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x ≤ b), w x * v3GaussSmooth (a - δ) (b + δ) σ (V x) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hmem := (Finset.mem_filter.mp hx).2
              have hge := v3GaussSmooth_ge_of_mem hδ hσ hmem.1 hmem.2
              nlinarith [hw x]
        _ ≤ ∑ x : Ω, w x * v3GaussSmooth (a - δ) (b + δ) σ (V x) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun x _ _ => mul_nonneg (hw x) (v3GaussSmooth_nonneg _ _ hσ _)
    have hPclosed_le1 : ∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x ≤ b), w x ≤ 1 := by
      calc ∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x ≤ b), w x
          ≤ ∑ x : Ω, w x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hw x
        _ = 1 := hw1
    have hupper_final :
        ∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x ≤ b), w x
          ≤ (∫ u in Set.Ioc a b, v3NormalNeg1PDF u) + ε := by
      have h1 : (∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x ≤ b), w x)
          ≤ (∑ x : Ω, w x * v3GaussSmooth (a - δ) (b + δ) σ (V x)) + 2 * (σ / δ) := by
        nlinarith [hupper_closed, hPclosed_le1, show 0 ≤ σ / δ by positivity]
      linarith [(abs_le.mp hg1).2, (abs_le.mp hN1).2, hIoc_outer, h1]
    -- Lower bound on `P_w(a ≤ V < b)` via `v3GaussSmooth (a + δ) (b - δ) σ`:
    have hlower_open :
        ∑ x : Ω, w x * v3GaussSmooth (a + δ) (b - δ) σ (V x)
          ≤ (∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x < b), w x) + σ / δ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => a ≤ V x ∧ V x < b)]
      have hp1 : ∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x < b), w x * v3GaussSmooth (a + δ) (b - δ) σ (V x)
          ≤ ∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x < b), w x :=
        Finset.sum_le_sum fun x _ => by
          have hle1 := v3GaussSmooth_le_one (a + δ) (b - δ) hσ (V x)
          nlinarith [hw x]
      have hp2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ (a ≤ V x ∧ V x < b)), w x * v3GaussSmooth (a + δ) (b - δ) σ (V x)
          ≤ σ / δ := by
        calc
          ∑ x ∈ Finset.univ.filter (fun x => ¬ (a ≤ V x ∧ V x < b)), w x * v3GaussSmooth (a + δ) (b - δ) σ (V x)
              ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬ (a ≤ V x ∧ V x < b)), w x * (σ / δ) := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hnot := (Finset.mem_filter.mp hx).2
                have hfar : V x ≤ (a + δ) - δ ∨ (b - δ) + δ ≤ V x := by
                  by_cases hlo : a ≤ V x
                  · right; have : ¬ (V x < b) := fun hlt => hnot ⟨hlo, hlt⟩; linarith
                  · left; linarith
                have hle := v3GaussSmooth_le_of_far hδ hσ hfar
                have hinv : 1 / (δ / σ) = σ / δ := by field_simp [hδ.ne', hσ.ne']
                rw [hinv] at hle
                exact mul_le_mul_of_nonneg_left hle (hw x)
          _ ≤ ∑ x : Ω, w x * (σ / δ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
                  mul_nonneg (hw x) (by positivity)
          _ = (∑ x : Ω, w x) * (σ / δ) := (Finset.sum_mul _ _ _).symm
          _ = σ / δ := by rw [hw1, one_mul]
      linarith
    have hlower_final :
        (∫ u in Set.Ioc a b, v3NormalNeg1PDF u) - ε
          ≤ ∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x < b), w x := by
      linarith [(abs_le.mp hg2).1, (abs_le.mp hN2).1, hIoc_inner, hlower_open]
    have hopen_le_closed :
        ∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x < b), w x
          ≤ ∑ x ∈ Finset.univ.filter (fun x => a ≤ V x ∧ V x ≤ b), w x :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => by
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1, hx.2.2.le⟩)
        fun x _ _ => hw x
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ### Part 5: Finite-Mesh Tilt Removal & Main Uniform Laplace-to-Normal CDF Theorem (`139B` Eq. (19)) -/

/-- Exact identity relating the `N(-1, 1)` density to the `N(0, 1)` density via `exp(x + 1/2)`:
`exp(1/2) * exp(x) * v3NormalNeg1PDF x = v3StdNormalPDF x`. -/
theorem exp_half_mul_exp_mul_v3NormalNeg1PDF (x : ℝ) :
    Real.exp (1 / 2) * Real.exp x * v3NormalNeg1PDF x = v3StdNormalPDF x := by
  unfold v3NormalNeg1PDF v3StdNormalPDF
  rw [mul_left_comm (Real.exp (1 / 2) * Real.exp x), ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

set_option maxHeartbeats 600000 in
/-- **Finite-Mesh Tilt-Removal Lemma for a Compact Half-Open Interval `[L, R)`:**
For any `-C ≤ L < R ≤ C` and `ε > 0`, finitely many one-sided Laplace evaluation points
`S ⊂ [1/2, 3/2]` and tolerance `η > 0` ensure `|P_w(L ≤ V < R) - ∫_{Ioc L R} v3StdNormalPDF| ≤ ε`. -/
theorem finite_mesh_interval_approx_of_laplace.{u_univ} {L R ε : ℝ} (hLR : L < R) (hε : 0 < ε) :
    ∃ (S : Finset ℝ) (η : ℝ), (∀ y ∈ S, 0 ≤ y ∧ y ≤ 2) ∧ 0 < η ∧
      ∀ {Ω : Type u_univ} [Fintype Ω] (w : Ω → ℝ), (∀ x, 0 ≤ w x) → (∑ x : Ω, w x = 1) →
        ∀ (V : Ω → ℝ),
        (∀ y ∈ S, |(∑ x : Ω, w x * Real.exp (-y * V x)) - Real.exp (y ^ 2 / 2)| ≤ η) →
        |(∑ x ∈ Finset.univ.filter (fun x => L ≤ V x ∧ V x < R), w x)
          - ∫ u in Set.Ioc L R, v3StdNormalPDF u| ≤ ε := by
  set C : ℝ := max (|L|) (|R|) + 1
  have hC : 1 ≤ C := by dsimp only [C]; linarith [le_max_left |L| |R|, abs_nonneg L]
  have hL_abs : |L| ≤ C := by dsimp only [C]; linarith [le_max_left |L| |R|]
  have hR_abs : |R| ≤ C := by dsimp only [C]; linarith [le_max_right |L| |R|]
  -- Choose mesh count `N ≥ 1` so bin width `h = (R - L) / N` satisfies `h ≤ min (1/2) (ε / 16)`:
  set N : ℕ := max 1 (Nat.ceil ((R - L) / min (1 / 2) (ε / 16)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  set h : ℝ := (R - L) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hN_pos
  have hh_le : h ≤ min (1 / 2) (ε / 16) := by
    have hN_ge : (R - L) / min (1 / 2) (ε / 16) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    dsimp only [h]
    have hm : 0 < min (1 / 2) (ε / 16) := lt_min (by norm_num) (by positivity)
    rw [div_le_iff₀ hN_pos]
    have hmul := (div_le_iff₀ hm).mp hN_ge
    linarith
  have hh_12 : h ≤ 1 / 2 := hh_le.trans (min_le_left _ _)
  have hh_eps : h ≤ ε / 16 := hh_le.trans (min_le_right _ _)
  -- Error per bin under `wTilde`:
  set ε_bin : ℝ := ε / (8 * (N : ℝ) * Real.exp (C + 2))
  have hε_bin : 0 < ε_bin := by positivity
  -- Apply `interval_prob_approx_of_mgf` to each bin `r ∈ Finset.range N`:
  have hbins : ∀ r : ℕ, ∃ (Sr : Finset ℝ) (ηr : ℝ),
      (∀ s ∈ Sr, 0 ≤ s ∧ s ≤ 1 / 4) ∧ 0 < ηr ∧
      ∀ {Ω : Type u_univ} [Fintype Ω] (wTilde : Ω → ℝ), (∀ x, 0 ≤ wTilde x) → (∑ x : Ω, wTilde x = 1) →
        ∀ (V : Ω → ℝ), (∑ x : Ω, wTilde x * Real.exp (|V x| / 2) ≤ 5) →
        (∀ s ∈ Sr, |(∑ x : Ω, wTilde x * Real.exp (s * V x)) - Real.exp (-s + s ^ 2 / 2)| ≤ ηr) →
        |(∑ x ∈ Finset.univ.filter (fun x => L + (r : ℝ) * h ≤ V x ∧ V x < L + ((r + 1 : ℕ) : ℝ) * h), wTilde x)
            - ∫ u in Set.Ioc (L + (r : ℝ) * h) (L + ((r + 1 : ℕ) : ℝ) * h), v3NormalNeg1PDF u| ≤ ε_bin := by
    intro r
    have hlt : L + (r : ℝ) * h < L + ((r + 1 : ℕ) : ℝ) * h := by push_cast; linarith
    obtain ⟨Sr, ηr, hSr, hηr, hspec⟩ := interval_prob_approx_of_mgf hlt hε_bin
    exact ⟨Sr, ηr, hSr, hηr, fun {Ω} _ wTilde hwTilde hwTilde1 V hE hmgf => (hspec wTilde hwTilde hwTilde1 V hE hmgf).1⟩
  choose Sr ηr hSr_bd hηr_pos hSr_spec using hbins
  -- Collect finite set `S_s` of tilted MGF points `s ∈ [0, 1/4]` and min tolerance `η_s`:
  let S_s : Finset ℝ := (Finset.range N).biUnion Sr
  have hN_ne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))⟩
  set η_s : ℝ := (Finset.range N).inf' hN_ne ηr
  have hη_s_pos : 0 < η_s := by
    rw [Finset.lt_inf'_iff]; intro r _; exact hηr_pos r
  -- Convert `s ∈ S_s` into original Laplace points `y = 1 - s ∈ [3/4, 1]`, plus `{1/2, 1, 3/2}`:
  let S_y : Finset ℝ := (S_s.image (fun s => 1 - s)) ∪ {1 / 2, 1, 3 / 2}
  -- Choose `η > 0` small enough so:
  -- (a) `|Z₁ - exp(1/2)| ≤ η` keeps `Z₁ ∈ [exp(1/2)/2, 2 exp(1/2)]`, `|Z₁ / exp(1/2) - 1| ≤ ε / 16`,
  -- (b) `E_{wTilde}[exp(|V|/2)] ≤ 5`,
  -- (c) `|M_{wTilde}(s) - exp(-s + s²/2)| ≤ η_s` for all `s ∈ S_s`!
  set η : ℝ := min (1 / 100) (min (ε / 64) (η_s / 10))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨S_y, η, ?_, hη_pos, fun {Ω} _ w hw hw1 V hlap => ?_⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨s, hs, rfl⟩
      rcases Finset.mem_biUnion.mp hs with ⟨r, _, hsr⟩
      have hb := hSr_bd r s hsr
      exact ⟨by linarith, by linarith⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl <;> constructor <;> norm_num
  · set Z₁ : ℝ := ∑ x : Ω, w x * Real.exp (-V x)
    have hZ₁_close : |Z₁ - Real.exp (1 / 2)| ≤ η := by
      have h1 := hlap 1 (Finset.mem_union_right _ (by simp))
      simpa [Z₁] using h1
    have he12_lo : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
    have he12_hi : Real.exp (1 / 2) ≤ 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hη_100 : η ≤ 1 / 100 := min_le_left _ _
    have hη_eps : η ≤ ε / 64 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_s : η ≤ η_s / 10 := (min_le_right _ _).trans (min_le_right _ _)
    have hZ₁_ge : (1 / 2 : ℝ) ≤ Z₁ := by linarith [(abs_le.mp hZ₁_close).1]
    have hZ₁_pos : 0 < Z₁ := by linarith
    have hZ₁_le : Z₁ ≤ 3 := by linarith [(abs_le.mp hZ₁_close).2]
    let wTilde : Ω → ℝ := fun x => w x * Real.exp (-V x) / Z₁
    have hwTilde_nn : ∀ x, 0 ≤ wTilde x := fun x => by dsimp only [wTilde]; exact div_nonneg (mul_nonneg (hw x) (Real.exp_pos _).le) hZ₁_pos.le
    have hwTilde_sum1 : ∑ x : Ω, wTilde x = 1 := by
      dsimp only [wTilde]; rw [← Finset.sum_div]; exact div_self hZ₁_pos.ne'
    -- Verify `E_{wTilde}[exp(|V|/2)] ≤ 5` from `y = 1/2` and `y = 3/2`:
    have hEhalf : ∑ x : Ω, wTilde x * Real.exp (|V x| / 2) ≤ 5 := by
      have hpt : ∀ x : Ω, wTilde x * Real.exp (|V x| / 2)
          ≤ (w x * Real.exp (-(1 / 2 : ℝ) * V x) + w x * Real.exp (-(3 / 2 : ℝ) * V x)) / Z₁ := fun x => by
        dsimp only [wTilde]
        have h1 : Real.exp (|V x| / 2) ≤ Real.exp (V x / 2) + Real.exp (-V x / 2) := by
          rcases le_or_gt 0 (V x) with hv | hv
          · rw [abs_of_nonneg hv]; linarith [Real.exp_pos (-V x / 2)]
          · rw [abs_of_neg hv]; linarith [Real.exp_pos (V x / 2)]
        have he1 : Real.exp (-V x) * Real.exp (V x / 2) = Real.exp (-(1 / 2 : ℝ) * V x) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (-V x) * Real.exp (-V x / 2) = Real.exp (-(3 / 2 : ℝ) * V x) := by
          rw [← Real.exp_add]; congr 1; ring
        have hmul : w x * Real.exp (-V x) * Real.exp (|V x| / 2)
            ≤ w x * Real.exp (-(1 / 2 : ℝ) * V x) + w x * Real.exp (-(3 / 2 : ℝ) * V x) := by
          have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hw x) (Real.exp_pos (-V x)).le)
          have hdist : w x * Real.exp (-V x) * (Real.exp (V x / 2) + Real.exp (-V x / 2))
              = w x * (Real.exp (-V x) * Real.exp (V x / 2))
                + w x * (Real.exp (-V x) * Real.exp (-V x / 2)) := by ring
          rw [hdist, he1, he2] at hm
          exact hm
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hmul hZ₁_pos.le
      have hsum : ∑ x : Ω, wTilde x * Real.exp (|V x| / 2)
          ≤ ((∑ x : Ω, w x * Real.exp (-(1 / 2 : ℝ) * V x)) + (∑ x : Ω, w x * Real.exp (-(3 / 2 : ℝ) * V x))) / Z₁ := by
        calc
          ∑ x : Ω, wTilde x * Real.exp (|V x| / 2)
              ≤ ∑ x : Ω, (w x * Real.exp (-(1 / 2 : ℝ) * V x) + w x * Real.exp (-(3 / 2 : ℝ) * V x)) / Z₁ :=
                Finset.sum_le_sum fun x _ => hpt x
          _ = ((∑ x : Ω, w x * Real.exp (-(1 / 2 : ℝ) * V x)) + (∑ x : Ω, w x * Real.exp (-(3 / 2 : ℝ) * V x))) / Z₁ := by
                rw [← Finset.sum_div, Finset.sum_add_distrib]
      have h12 := (abs_le.mp (hlap (1 / 2) (Finset.mem_union_right _ (by simp)))).2
      have h32 := (abs_le.mp (hlap (3 / 2) (Finset.mem_union_right _ (by simp)))).2
      have hexp1 : Real.exp ((1 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by norm_num)
      have hexp2 : Real.exp ((3 / 2 : ℝ) ^ 2 / 2) ≤ 4 := by
        have hsplit : Real.exp ((3 / 2 : ℝ) ^ 2 / 2) = Real.exp 1 * Real.exp (1 / 8) := by
          rw [← Real.exp_add]; congr 1; norm_num
        have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have he18 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
          have hlo : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
          have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_pos (1 / 8 : ℝ)).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
          linarith
        rw [hsplit]
        nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (1 / 8 : ℝ)]
      have hnum : (∑ x : Ω, w x * Real.exp (-(1 / 2 : ℝ) * V x))
          + (∑ x : Ω, w x * Real.exp (-(3 / 2 : ℝ) * V x)) ≤ 5 * Z₁ := by
        have hZ1_ge_099 : (99 / 100 : ℝ) ≤ Z₁ := by linarith [(abs_le.mp hZ₁_close).1, he12_lo]
        -- Even sharper: `exp(1/8) + exp(9/8) ≤ 1.14 + 3.09 = 4.23`, while `5 * Z₁ ≥ 5 * 1.63 = 8.15`!
        have he12_ge15 : (15 / 10 : ℝ) ≤ Real.exp (1 / 2) := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 3
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hZ1_ge14 : (14 / 10 : ℝ) ≤ Z₁ := by linarith [(abs_le.mp hZ₁_close).1, he12_ge15]
        linarith
      exact hsum.trans ((div_le_iff₀ hZ₁_pos).mpr hnum)
    -- Verify tilted MGF proximity `|M_{wTilde}(s) - exp(-s + s²/2)| ≤ η_s` for all `s ∈ S_s`:
    have hmgf_wTilde : ∀ s ∈ S_s,
        |(∑ x : Ω, wTilde x * Real.exp (s * V x)) - Real.exp (-s + s ^ 2 / 2)| ≤ η_s := by
      intro s hs
      have hy_mem : 1 - s ∈ S_y := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
      have hlap_y := hlap (1 - s) hy_mem
      have hsum_eq : ∑ x : Ω, wTilde x * Real.exp (s * V x)
          = (∑ x : Ω, w x * Real.exp (-(1 - s) * V x)) / Z₁ := by
        dsimp only [wTilde]; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
        congr 3; ring
      rw [hsum_eq]
      have hratio_eq : Real.exp (-s + s ^ 2 / 2) = Real.exp ((1 - s) ^ 2 / 2) / Real.exp (1 / 2) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [hratio_eq]
      set A := ∑ x : Ω, w x * Real.exp (-(1 - s) * V x)
      set A₀ := Real.exp ((1 - s) ^ 2 / 2)
      set B₀ := Real.exp (1 / 2)
      have hA₀_le : A₀ ≤ 2 := by
        rcases Finset.mem_biUnion.mp hs with ⟨r, _, hsr⟩
        have hb := hSr_bd r s hsr
        have h1 : (1 - s) ^ 2 / 2 ≤ 1 / 2 := by nlinarith
        exact (Real.exp_le_exp.mpr h1).trans he12_hi
      have hdiff_id : A / Z₁ - A₀ / B₀ = ((A - A₀) * B₀ + A₀ * (B₀ - Z₁)) / (Z₁ * B₀) := by
        have hB₀_ne : B₀ ≠ 0 := (Real.exp_pos (1 / 2 : ℝ)).ne'
        field_simp [hZ₁_pos.ne', hB₀_ne]; ring
      rw [hdiff_id, abs_div, abs_of_pos (mul_pos hZ₁_pos (Real.exp_pos _))]
      have hnum_le : |(A - A₀) * B₀ + A₀ * (B₀ - Z₁)| ≤ 4 * η := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_sub_comm B₀ Z₁]
        have h1 : |A - A₀| * B₀ ≤ η * 2 := mul_le_mul hlap_y he12_hi (Real.exp_pos _).le hη_pos.le
        have h2 : A₀ * |Z₁ - B₀| ≤ 2 * η := mul_le_mul hA₀_le hZ₁_close (abs_nonneg _) (by norm_num)
        linarith
      have hden_ge : (1 / 2 : ℝ) ≤ Z₁ * B₀ := by nlinarith
      calc
        |(A - A₀) * B₀ + A₀ * (B₀ - Z₁)| / (Z₁ * B₀)
            ≤ (4 * η) / (1 / 2) := div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
        _ = 8 * η := by ring
        _ ≤ η_s := by linarith
    -- Now decompose `P_w(L ≤ V < R)` into the `N` disjoint bins `[u_r, v_r)`!
    let u : ℕ → ℝ := fun r => L + (r : ℝ) * h
    have hu0 : u 0 = L := by simp [u]
    have huN : u N = R := by dsimp only [u, h]; field_simp [hN_pos.ne']; ring
    have hu_succ : ∀ r : ℕ, u (r + 1) = u r + h := fun r => by dsimp only [u]; push_cast; ring
    have hbin_partition :
        ∑ x ∈ Finset.univ.filter (fun x => L ≤ V x ∧ V x < R), w x
          = ∑ r ∈ Finset.range N,
              ∑ x ∈ Finset.univ.filter (fun x => u r ≤ V x ∧ V x < u (r + 1)), w x := by
      -- Induction on `m ≤ N` for `L ≤ V x < u m`:
      suffices hgen : ∀ m : ℕ,
          ∑ x ∈ Finset.univ.filter (fun x => L ≤ V x ∧ V x < u m), w x
            = ∑ r ∈ Finset.range m,
                ∑ x ∈ Finset.univ.filter (fun x => u r ≤ V x ∧ V x < u (r + 1)), w x by
        simpa only [huN] using hgen N
      intro m
      induction m with
      | zero =>
        rw [hu0, Finset.range_zero, Finset.sum_empty]
        refine Finset.sum_eq_zero fun x hx => ?_
        have h := (Finset.mem_filter.mp hx).2; linarith
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hunion :
            Finset.univ.filter (fun x => L ≤ V x ∧ V x < u (m + 1))
              = Finset.univ.filter (fun x => L ≤ V x ∧ V x < u m)
                ∪ Finset.univ.filter (fun x => u m ≤ V x ∧ V x < u (m + 1)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          have hLu : L ≤ u m := by dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) m, hh_pos]
          have hum : u m < u (m + 1) := by rw [hu_succ]; linarith
          constructor
          · intro ⟨hlo, hhi⟩
            by_cases hlt : V x < u m
            · exact Or.inl ⟨hlo, hlt⟩
            · exact Or.inr ⟨by linarith, hhi⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
        have hdisj : Disjoint (Finset.univ.filter (fun x => L ≤ V x ∧ V x < u m))
            (Finset.univ.filter (fun x => u m ≤ V x ∧ V x < u (m + 1))) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          linarith [(Finset.mem_filter.mp hx1).2.2, (Finset.mem_filter.mp hx2).2.1]
        rw [hunion, Finset.sum_union hdisj]
    have hint_partition :
        ∫ x in Set.Ioc L R, v3StdNormalPDF x
          = ∑ r ∈ Finset.range N, ∫ x in Set.Ioc (u r) (u (r + 1)), v3StdNormalPDF x := by
      suffices hgen : ∀ m : ℕ,
          ∫ x in Set.Ioc L (u m), v3StdNormalPDF x
            = ∑ r ∈ Finset.range m, ∫ x in Set.Ioc (u r) (u (r + 1)), v3StdNormalPDF x by
        simpa only [huN] using hgen N
      intro m
      induction m with
      | zero => rw [hu0, Set.Ioc_self, setIntegral_empty, Finset.range_zero, Finset.sum_empty]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hLu : L ≤ u m := by dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) m, hh_pos]
        have hum : u m ≤ u (m + 1) := by rw [hu_succ]; linarith
        rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          integrable_v3StdNormalPDF.integrableOn integrable_v3StdNormalPDF.integrableOn,
          Set.Ioc_union_Ioc_eq_Ioc hLu hum]
    -- Compare each bin `r < N`:
    have hbin_cmp : ∀ r ∈ Finset.range N,
        let Pw_r := ∑ x ∈ Finset.univ.filter (fun x => u r ≤ V x ∧ V x < u (r + 1)), w x
        let PN_r := ∫ x in Set.Ioc (u r) (u (r + 1)), v3StdNormalPDF x
        |Pw_r - PN_r| ≤ (ε / 4) * PN_r + ε / (2 * (N : ℝ)) := by
      intro r hr
      have hrN : r < N := Finset.mem_range.mp hr
      set Pw_r := ∑ x ∈ Finset.univ.filter (fun x => u r ≤ V x ∧ V x < u (r + 1)), w x
      set PwTilde_r := ∑ x ∈ Finset.univ.filter (fun x => u r ≤ V x ∧ V x < u (r + 1)), wTilde x
      set PN_r := ∫ x in Set.Ioc (u r) (u (r + 1)), v3StdNormalPDF x
      set PNTilde_r := ∫ x in Set.Ioc (u r) (u (r + 1)), v3NormalNeg1PDF x
      -- Bounds `Z₁ * exp(u r) * PwTilde_r ≤ Pw_r ≤ Z₁ * exp(u (r+1)) * PwTilde_r`:
      have hPw_lo : Z₁ * Real.exp (u r) * PwTilde_r ≤ Pw_r := by
        dsimp only [PwTilde_r, Pw_r, wTilde]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        have hmem := (Finset.mem_filter.mp hx).2
        have hrew : Z₁ * Real.exp (u r) * (w x * Real.exp (-V x) / Z₁)
            = w x * Real.exp (u r - V x) := by
          calc
            Z₁ * Real.exp (u r) * (w x * Real.exp (-V x) / Z₁)
                = (Z₁ / Z₁) * (w x * (Real.exp (u r) * Real.exp (-V x))) := by ring
            _ = w x * Real.exp (u r - V x) := by
                  rw [div_self hZ₁_pos.ne', one_mul, ← Real.exp_add, sub_eq_add_neg]
        rw [hrew]
        have hexp : Real.exp (u r - V x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hmem.1])
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (hw x)
      have hPw_hi : Pw_r ≤ Z₁ * Real.exp (u (r + 1)) * PwTilde_r := by
        dsimp only [PwTilde_r, Pw_r, wTilde]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        have hmem := (Finset.mem_filter.mp hx).2
        have hrew : Z₁ * Real.exp (u (r + 1)) * (w x * Real.exp (-V x) / Z₁)
            = w x * Real.exp (u (r + 1) - V x) := by
          calc
            Z₁ * Real.exp (u (r + 1)) * (w x * Real.exp (-V x) / Z₁)
                = (Z₁ / Z₁) * (w x * (Real.exp (u (r + 1)) * Real.exp (-V x))) := by ring
            _ = w x * Real.exp (u (r + 1) - V x) := by
                  rw [div_self hZ₁_pos.ne', one_mul, ← Real.exp_add, sub_eq_add_neg]
        rw [hrew]
        have hexp : (1 : ℝ) ≤ Real.exp (u (r + 1) - V x) := Real.one_le_exp (by linarith [hmem.2])
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (hw x)
      -- Bounds `exp(-h) * PN_r ≤ exp(1/2) * exp(u r) * PNTilde_r` and `exp(1/2) * exp(u (r+1)) * PNTilde_r ≤ exp(h) * PN_r`:
      have hPN_lo : Real.exp (-h) * PN_r ≤ Real.exp (1 / 2) * Real.exp (u r) * PNTilde_r := by
        dsimp only [PN_r, PNTilde_r]
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_mono_on (integrable_v3StdNormalPDF.const_mul _).integrableOn
          (integrable_v3NormalNeg1PDF.const_mul _).integrableOn measurableSet_Ioc fun x hx => ?_
        rw [← exp_half_mul_exp_mul_v3NormalNeg1PDF x]
        have h1 : Real.exp (-h) * Real.exp x ≤ Real.exp (u r) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; rw [hu_succ] at hx; linarith [hx.2]
        have h2 : Real.exp (-h) * (Real.exp (1 / 2) * Real.exp x * v3NormalNeg1PDF x)
            = Real.exp (1 / 2) * (Real.exp (-h) * Real.exp x) * v3NormalNeg1PDF x := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
          (v3NormalNeg1PDF_nonneg x)
      have hPN_hi : Real.exp (1 / 2) * Real.exp (u (r + 1)) * PNTilde_r ≤ Real.exp h * PN_r := by
        dsimp only [PN_r, PNTilde_r]
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_mono_on (integrable_v3NormalNeg1PDF.const_mul _).integrableOn
          (integrable_v3StdNormalPDF.const_mul _).integrableOn measurableSet_Ioc fun x hx => ?_
        rw [← exp_half_mul_exp_mul_v3NormalNeg1PDF x]
        have h1 : Real.exp (u (r + 1)) ≤ Real.exp h * Real.exp x := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; rw [hu_succ]; linarith [hx.1]
        have h2 : Real.exp h * (Real.exp (1 / 2) * Real.exp x * v3NormalNeg1PDF x)
            = Real.exp (1 / 2) * (Real.exp h * Real.exp x) * v3NormalNeg1PDF x := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
          (v3NormalNeg1PDF_nonneg x)
      -- Bin proximity from `hSr_spec r`:
      have hbin_err : |PwTilde_r - PNTilde_r| ≤ ε_bin := by
        refine hSr_spec r wTilde hwTilde_nn hwTilde_sum1 V hEhalf fun s hs => ?_
        have hmem_Ss : s ∈ S_s := Finset.mem_biUnion.mpr ⟨r, hr, hs⟩
        have hinf : η_s ≤ ηr r := Finset.inf'_le ηr hr
        exact (hmgf_wTilde s hmem_Ss).trans hinf
      -- Bounds `u r, u (r+1) ≤ C` so `Z₁ * exp(u (r+1)) * ε_bin ≤ ε / (2 N)`:
      have hu_le_C : u (r + 1) ≤ C := by
        have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show r + 1 ≤ N by omega)
        have hleR : u (r + 1) ≤ R := by
          have : L + ((r + 1 : ℕ) : ℝ) * h ≤ L + (N : ℝ) * h := by nlinarith
          linarith [this, huN]
        linarith [(abs_le.mp hR_abs).2]
      have hu_r_le_C : u r ≤ C := by rw [hu_succ] at hu_le_C; linarith
      have herr_bin_scale : Z₁ * Real.exp (u (r + 1)) * ε_bin ≤ ε / (2 * (N : ℝ)) := by
        have h1 : Z₁ * Real.exp (u (r + 1)) ≤ 3 * Real.exp C :=
          mul_le_mul hZ₁_le (Real.exp_le_exp.mpr hu_le_C) (Real.exp_pos _).le (by norm_num)
        have h2 : 3 * Real.exp C ≤ 4 * Real.exp (C + 2) := by
          have : Real.exp C ≤ Real.exp (C + 2) := Real.exp_le_exp.mpr (by linarith)
          linarith [Real.exp_pos (C + 2)]
        have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hε_bin.le
        have h4 : 4 * Real.exp (C + 2) * ε_bin = ε / (2 * (N : ℝ)) := by
          dsimp only [ε_bin]; field_simp [hN_pos.ne', (Real.exp_pos (C + 2)).ne']; ring
        linarith
      have herr_bin_scale_lo : Z₁ * Real.exp (u r) * ε_bin ≤ ε / (2 * (N : ℝ)) := by
        have hle : Real.exp (u r) ≤ Real.exp (u (r + 1)) := Real.exp_le_exp.mpr (by rw [hu_succ]; linarith)
        have : Z₁ * Real.exp (u r) * ε_bin ≤ Z₁ * Real.exp (u (r + 1)) * ε_bin := by gcongr
        linarith
      -- Ratio `Z₁ / exp(1/2)` is within `η ≤ ε / 64` of `1`:
      have hZ_ratio_hi : Z₁ / Real.exp (1 / 2) ≤ 1 + ε / 64 := by
        rw [div_le_iff₀ (Real.exp_pos _)]
        have h1 := (abs_le.mp hZ₁_close).2
        nlinarith only [h1, he12_lo, hη_eps, hε]
      have hZ_ratio_lo : 1 - ε / 64 ≤ Z₁ / Real.exp (1 / 2) := by
        rw [le_div_iff₀ (Real.exp_pos _)]
        have h1 := (abs_le.mp hZ₁_close).1
        nlinarith only [h1, he12_lo, hη_eps, hε]
      -- Exponential width bounds: `exp h ≤ 1 + 2 h ≤ 1 + ε / 8` and `exp (-h) ≥ 1 - h ≥ 1 - ε / 16`:
      have hexp_h_hi : Real.exp h ≤ 1 + 2 * h := by
        have h1 := Real.add_one_le_exp (-h)
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos h).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        nlinarith only [hmul, Real.exp_pos h, hh_12, hh_pos]
      have hexp_h_lo : 1 - h ≤ Real.exp (-h) := by linarith only [Real.add_one_le_exp (-h)]
      have hPN_nn : 0 ≤ PN_r := setIntegral_nonneg measurableSet_Ioc fun _ _ => v3StdNormalPDF_nonneg _
      have hPNTilde_nn : 0 ≤ PNTilde_r := setIntegral_nonneg measurableSet_Ioc fun _ _ => v3NormalNeg1PDF_nonneg _
      -- Upper bound on `Pw_r - PN_r`:
      have hhi_step : Pw_r ≤ (1 + ε / 4) * PN_r + ε / (2 * (N : ℝ)) := by
        have h1 : Pw_r ≤ Z₁ * Real.exp (u (r + 1)) * PNTilde_r + Z₁ * Real.exp (u (r + 1)) * ε_bin := by
          have := mul_le_mul_of_nonneg_left (abs_le.mp hbin_err).2 (mul_nonneg hZ₁_pos.le (Real.exp_pos (u (r + 1))).le)
          linarith only [hPw_hi, this]
        have h2 : Z₁ * Real.exp (u (r + 1)) * PNTilde_r
            = (Z₁ / Real.exp (1 / 2)) * (Real.exp (1 / 2) * Real.exp (u (r + 1)) * PNTilde_r) := by
          field_simp [(Real.exp_pos (1 / 2 : ℝ)).ne']
        have h3 : Z₁ * Real.exp (u (r + 1)) * PNTilde_r ≤ (1 + ε / 64) * (Real.exp h * PN_r) := by
          rw [h2]
          exact mul_le_mul hZ_ratio_hi hPN_hi (by positivity) (by positivity)
        have h4 : (1 + ε / 64) * Real.exp h ≤ 1 + ε / 4 := by
          have h5 : Real.exp h ≤ 1 + 2 * h := hexp_h_hi
          have h6 : 2 * h ≤ 1 := by linarith only [hh_12]
          have h7 : 2 * h ≤ ε / 8 := by linarith only [hh_eps]
          nlinarith only [h5, h6, h7, hε]
        nlinarith only [h1, h3, h4, herr_bin_scale, hPN_nn]
      -- Lower bound on `Pw_r - PN_r`:
      have hlo_step : (1 - ε / 4) * PN_r - ε / (2 * (N : ℝ)) ≤ Pw_r := by
        have h1 : Z₁ * Real.exp (u r) * PNTilde_r - Z₁ * Real.exp (u r) * ε_bin ≤ Pw_r := by
          have := mul_le_mul_of_nonneg_left (abs_le.mp hbin_err).1 (mul_nonneg hZ₁_pos.le (Real.exp_pos (u r)).le)
          linarith only [hPw_lo, this]
        have h2 : Z₁ * Real.exp (u r) * PNTilde_r
            = (Z₁ / Real.exp (1 / 2)) * (Real.exp (1 / 2) * Real.exp (u r) * PNTilde_r) := by
          field_simp [(Real.exp_pos (1 / 2 : ℝ)).ne']
        have hZ_nn : 0 ≤ Z₁ / Real.exp (1 / 2) := by positivity
        have h3 : (Z₁ / Real.exp (1 / 2)) * (Real.exp (-h) * PN_r) ≤ Z₁ * Real.exp (u r) * PNTilde_r := by
          rw [h2]; exact mul_le_mul_of_nonneg_left hPN_lo hZ_nn
        have h4 : 1 - ε / 4 ≤ (Z₁ / Real.exp (1 / 2)) * Real.exp (-h) := by
          have h5 : (1 - ε / 64) * (1 - h) ≤ (Z₁ / Real.exp (1 / 2)) * Real.exp (-h) := by
            by_cases hε64 : ε ≤ 64
            · exact mul_le_mul hZ_ratio_lo hexp_h_lo (by linarith only [hh_12]) (by positivity)
            · have hneg1 : 1 - ε / 64 ≤ 0 := by linarith only [hε64]
              have hneg2 : (1 - ε / 64) * (1 - h) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg1 (by linarith only [hh_12])
              exact hneg2.trans (by positivity)
          nlinarith only [h5, hh_12, hh_eps, hε, hh_pos]
        nlinarith only [h1, h3, h4, herr_bin_scale_lo, hPN_nn]
      exact abs_le.mpr ⟨by linarith only [hlo_step], by linarith only [hhi_step]⟩
    -- Sum `hbin_cmp` over `r ∈ Finset.range N`:
    rw [hbin_partition, hint_partition, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_le :
        ∑ r ∈ Finset.range N,
            |(∑ x ∈ Finset.univ.filter (fun x => u r ≤ V x ∧ V x < u (r + 1)), w x)
              - ∫ x in Set.Ioc (u r) (u (r + 1)), v3StdNormalPDF x|
          ≤ (ε / 4) * (∫ x in Set.Ioc L R, v3StdNormalPDF x) + ε / 2 := by
      calc
        _ ≤ ∑ r ∈ Finset.range N,
              ((ε / 4) * (∫ x in Set.Ioc (u r) (u (r + 1)), v3StdNormalPDF x) + ε / (2 * (N : ℝ))) :=
            Finset.sum_le_sum hbin_cmp
        _ = (ε / 4) * (∑ r ∈ Finset.range N, ∫ x in Set.Ioc (u r) (u (r + 1)), v3StdNormalPDF x)
              + (N : ℝ) * (ε / (2 * (N : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (ε / 4) * (∫ x in Set.Ioc L R, v3StdNormalPDF x) + ε / 2 := by
            rw [← hint_partition]; field_simp [hN_pos.ne']
    have hIoc_le1 : ∫ x in Set.Ioc L R, v3StdNormalPDF x ≤ 1 := by
      rw [← integral_v3StdNormalPDF_eq_one]
      exact setIntegral_le_integral integrable_v3StdNormalPDF (Filter.Eventually.of_forall v3StdNormalPDF_nonneg)
    nlinarith

/-- **Uniform Finite-Sample One-Sided Laplace-to-Normal CDF Theorem (`139B` §13.1, Eq. (19)):**
For any `z : ℝ` and `ε > 0`, there exist a finite set `S : Finset ℝ` of evaluation points in `[0, 2]`
and a tolerance `η > 0` such that for EVERY finite probability distribution `(w, V)` satisfying
`∀ y ∈ S, |∑ x, w x * exp(-y * V x) - exp(y² / 2)| ≤ η`, we have BOTH:
- `|∑ x with V x ≤ z, w x - v3StdNormalCDF z| ≤ ε`
- `|∑ x with z ≤ V x, w x - (1 - v3StdNormalCDF z)| ≤ ε`. -/
theorem laplace_one_sided_uniform_cdf_approx (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℝ) (η : ℝ), (∀ y ∈ S, 0 ≤ y ∧ y ≤ 2) ∧ 0 < η ∧
      ∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ), (∀ x, 0 ≤ w x) → (∑ x : Ω, w x = 1) →
        ∀ (V : Ω → ℝ),
        (∀ y ∈ S, |(∑ x : Ω, w x * Real.exp (-y * V x)) - Real.exp (y ^ 2 / 2)| ≤ η) →
        |(∑ x ∈ Finset.univ.filter (fun x => V x ≤ z), w x) - v3StdNormalCDF z| ≤ ε
        ∧ |(∑ x ∈ Finset.univ.filter (fun x => z ≤ V x), w x) - (1 - v3StdNormalCDF z)| ≤ ε := by
  set C : ℝ := max (|z| + 2) (32 / ε)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < 32 / ε) (le_max_right _ _)
  have hCz : |z| + 2 ≤ C := le_max_left _ _
  have hC_eps : 1 / C ≤ ε / 32 := by
    have h1 : 32 / ε ≤ C := le_max_right _ _
    rw [one_div_le hC_pos (by positivity)]
    linarith [(div_le_iff₀ hε).mp h1]
  set δ : ℝ := min (1 / 2) (ε / 16)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_12 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 16 := min_le_right _ _
  -- Apply `finite_mesh_interval_approx_of_laplace` to `[-C, z)` and `[-C, z + δ)`:
  have hC_lt_z : -C < z := by linarith [(abs_le.mp (show |z| ≤ C - 2 by linarith)).1]
  have hε8 : 0 < ε / 8 := by positivity
  obtain ⟨S₁, η₁, hS₁, hη₁, hM₁⟩ := finite_mesh_interval_approx_of_laplace (L := -C) (R := z) hC_lt_z hε8
  obtain ⟨S₂, η₂, hS₂, hη₂, hM₂⟩ := finite_mesh_interval_approx_of_laplace (L := -C) (R := z + δ) (by linarith) hε8
  let S : Finset ℝ := S₁ ∪ S₂ ∪ {1}
  set η : ℝ := min 1 (min η₁ η₂)
  refine ⟨S, η, ?_, lt_min (by norm_num) (lt_min hη₁ hη₂), fun {Ω} _ w hw hw1 V hlap => ?_⟩
  · intro y hy
    simp only [S, Finset.mem_union, Finset.mem_singleton] at hy
    rcases hy with (h | h) | rfl
    · exact hS₁ y h
    · exact hS₂ y h
    · constructor <;> norm_num
  · have h1 := hM₁ w hw hw1 V fun y hy => (hlap y (by simp [S, hy])).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := hM₂ w hw hw1 V fun y hy => (hlap y (by simp [S, hy])).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    -- Left tail `P_w(V < -C) ≤ exp(-C) * E_w[exp(-V)] ≤ 3 * exp(-C) ≤ 3 / C ≤ 3 ε / 32`:
    have hleft_tail : ∑ x ∈ Finset.univ.filter (fun x => V x < -C), w x ≤ 3 / C := by
      have hZ1 := (abs_le.mp (hlap 1 (by simp [S]))).2
      have hZ1_le : ∑ x : Ω, w x * Real.exp (-V x) ≤ 3 := by
        have he12 : Real.exp ((1 : ℝ) ^ 2 / 2) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
          have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hη1 : η ≤ 1 := min_le_left _ _
        have hle1 : ∑ x : Ω, w x * Real.exp (-1 * V x) ≤ Real.exp ((1 : ℝ) ^ 2 / 2) + η := by linarith [hZ1]
        simpa using hle1.trans (by linarith)
      have hmarkov : Real.exp C * (∑ x ∈ Finset.univ.filter (fun x => V x < -C), w x)
          ≤ ∑ x : Ω, w x * Real.exp (-V x) := by
        rw [Finset.mul_sum]
        calc
          ∑ x ∈ Finset.univ.filter (fun x => V x < -C), Real.exp C * w x
              ≤ ∑ x ∈ Finset.univ.filter (fun x => V x < -C), w x * Real.exp (-V x) := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hlt : V x < -C := (Finset.mem_filter.mp hx).2
                have hexp : Real.exp C ≤ Real.exp (-V x) := Real.exp_le_exp.mpr (by linarith)
                nlinarith [hw x]
          _ ≤ ∑ x : Ω, w x * Real.exp (-V x) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun x _ _ => mul_nonneg (hw x) (Real.exp_pos _).le
      have hC_le_exp : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
      have hnn : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x => V x < -C), w x := Finset.sum_nonneg fun x _ => hw x
      have hmul : C * (∑ x ∈ Finset.univ.filter (fun x => V x < -C), w x) ≤ 3 := by nlinarith
      exact (le_div_iff₀ hC_pos).mpr (by linarith)
    -- Compare `∫_{Ioc (-C) z} φ` and `∫_{Ioc (-C) (z+δ)} φ` with `v3StdNormalCDF z`:
    have hIoc_z : v3StdNormalCDF z = v3StdNormalCDF (-C) + ∫ u in Set.Ioc (-C) z, v3StdNormalPDF u := by
      unfold v3StdNormalCDF
      rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        integrable_v3StdNormalPDF.integrableOn integrable_v3StdNormalPDF.integrableOn,
        Set.Iic_union_Ioc_eq_Iic hC_lt_z.le]
    have hIoc_zδ : (∫ u in Set.Ioc (-C) (z + δ), v3StdNormalPDF u)
        - (∫ u in Set.Ioc (-C) z, v3StdNormalPDF u) ≤ δ := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc (b := z) hC_lt_z.le (by linarith),
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          integrable_v3StdNormalPDF.integrableOn integrable_v3StdNormalPDF.integrableOn]
      have hle : ∫ u in Set.Ioc z (z + δ), v3StdNormalPDF u ≤ ∫ _u in Set.Ioc z (z + δ), (1 : ℝ) :=
        setIntegral_mono_on integrable_v3StdNormalPDF.integrableOn (integrableOn_const (by simp))
          measurableSet_Ioc fun u _ => v3StdNormalPDF_le_one u
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by linarith)] at hle
      linarith
    have htail_N : v3StdNormalCDF (-C) ≤ 1 / C := v3StdNormalCDF_neg_le hC_pos
    have htail_N_nn : 0 ≤ v3StdNormalCDF (-C) := setIntegral_nonneg measurableSet_Iic fun _ _ => v3StdNormalPDF_nonneg _
    -- Partition `{V < z}` into `{V < -C} ∪ {-C ≤ V < z}`, and sandwich `{V ≤ z}` between `{V < z}` and `{V < z + δ}`:
    have hlt_split : ∀ r : ℝ, -C < r →
        ∑ x ∈ Finset.univ.filter (fun x => V x < r), w x
          = (∑ x ∈ Finset.univ.filter (fun x => V x < -C), w x)
            + (∑ x ∈ Finset.univ.filter (fun x => -C ≤ V x ∧ V x < r), w x) := fun r hr => by
      have hu : Finset.univ.filter (fun x => V x < r)
          = Finset.univ.filter (fun x => V x < -C) ∪ Finset.univ.filter (fun x => -C ≤ V x ∧ V x < r) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hlt; by_cases hc : V x < -C
          · exact Or.inl hc
          · exact Or.inr ⟨by linarith, hlt⟩
        · rintro (h | h) <;> linarith
      have hd : Disjoint (Finset.univ.filter (fun x => V x < -C))
          (Finset.univ.filter (fun x => -C ≤ V x ∧ V x < r)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        linarith [(Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2.1]
      rw [hu, Finset.sum_union hd]
    have hlt_le_le : ∑ x ∈ Finset.univ.filter (fun x => V x < z), w x
        ≤ ∑ x ∈ Finset.univ.filter (fun x => V x ≤ z), w x :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.le⟩)
        fun x _ _ => hw x
    have hle_le_ltδ : ∑ x ∈ Finset.univ.filter (fun x => V x ≤ z), w x
        ≤ ∑ x ∈ Finset.univ.filter (fun x => V x < z + δ), w x :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [(Finset.mem_filter.mp hx).2]⟩)
        fun x _ _ => hw x
    have hcompl : (∑ x ∈ Finset.univ.filter (fun x => V x < z), w x)
        + (∑ x ∈ Finset.univ.filter (fun x => z ≤ V x), w x) = 1 := by
      have hu : Finset.univ.filter (fun x => V x < z) ∪ Finset.univ.filter (fun x => z ≤ V x) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge (V x) z
      have hd : Disjoint (Finset.univ.filter (fun x => V x < z)) (Finset.univ.filter (fun x => z ≤ V x)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        linarith [(Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2]
      rw [← Finset.sum_union hd, hu, hw1]
    have hleft_nn : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x => V x < -C), w x :=
      Finset.sum_nonneg fun x _ => hw x
    have hlt_z_eq := hlt_split z hC_lt_z
    have hlt_zδ_eq := hlt_split (z + δ) (by linarith)
    have h3C : 3 / C ≤ 3 * ε / 32 := by rw [div_eq_mul_one_div]; nlinarith [hC_eps]
    have hP_lt_abs : |(∑ x ∈ Finset.univ.filter (fun x => V x < z), w x) - v3StdNormalCDF z| ≤ ε := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, hlt_z_eq, hIoc_z, hleft_tail, hleft_nn, htail_N, htail_N_nn, hC_eps, h3C]
    have hP_le_abs : |(∑ x ∈ Finset.univ.filter (fun x => V x ≤ z), w x) - v3StdNormalCDF z| ≤ ε := by
      rw [abs_le]
      constructor
      · linarith [(abs_le.mp hP_lt_abs).1, hlt_le_le]
      · linarith [(abs_le.mp h2).2, hle_le_ltδ, hlt_zδ_eq, hIoc_z, hIoc_zδ, hleft_tail, htail_N_nn, hC_eps, h3C, hδ_eps]
    have hP_ge_abs : |(∑ x ∈ Finset.univ.filter (fun x => z ≤ V x), w x) - (1 - v3StdNormalCDF z)| ≤ ε := by
      rw [show (∑ x ∈ Finset.univ.filter (fun x => z ≤ V x), w x) - (1 - v3StdNormalCDF z)
          = -((∑ x ∈ Finset.univ.filter (fun x => V x < z), w x) - v3StdNormalCDF z) by linarith [hcompl],
        abs_neg]
      exact hP_lt_abs
    exact ⟨hP_le_abs, hP_ge_abs⟩

end ChiGnpE2E

