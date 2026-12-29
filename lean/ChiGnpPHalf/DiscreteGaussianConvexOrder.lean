module

public import ChiGnpPHalf.PackingPhase
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Discrete Gaussian Family, Poisson Summation, and Convex Ordering (§5.1)

This module formalizes:
1. The capped discrete Gaussian family `P_{A, m}(j) ∝ exp (z j - j^2 / A)` on `ℕ`,
   strict monotonicity of its mean in both `z` and `A`, existence and uniqueness of the
   tilt `z(A, m)`, and the exact shift identity at `t = B(A, x)`;
2. The unrestricted discrete Gaussian family on `ℤ`, its exact Poisson-summation
   theta-function representation via `Complex.tsum_exp_neg_quadratic`, the uniform
   variance bound `Var ≤ 1.001 (A / 2)` and sub-Gaussian MGF bound
   `E[exp(h (J - μ))] ≤ exp(1.001 (A / 2) h^2 / 2)` for all `A ≥ 2.86` and `z, h ∈ ℝ`;
3. The exact discrete single-interval convex-ordering theorem (`convexOrder_of_single_interval`)
   and its §5.1 application `f^t ≤_cx dgUnrest`, inheriting both `Var(f^t) ≤ 1.001 (A / 2)`
   and `MGF(f^t, h) ≤ exp(1.001 (A / 2) h^2 / 2)`.

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher.
License: MIT.
-/

@[expose] public section

namespace ChiGnpPHalf

open Real Set Filter Topology

/-! ### Completing-the-square summability majorant on `ℕ` and `ℤ` -/

lemma pow_mul_exp_quadratic_le_nat {A M z : ℝ} (hA : 0 < A) (hz : |z| ≤ M) (k j : ℕ) :
    (j : ℝ) ^ k * Real.exp (z * j - (j : ℝ) ^ 2 / A) ≤
      (k.factorial : ℝ) * Real.exp (A * (M + 2) ^ 2 / 4) * Real.exp (-(j : ℝ)) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow : (j : ℝ) ^ k ≤ (k.factorial : ℝ) * Real.exp (j : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (j : ℝ) hj k
    exact (div_le_iff₀ hfac_pos).mp h |>.trans_eq (mul_comm _ _)
  have hz_le : z * (j : ℝ) ≤ M * (j : ℝ) := by
    have h1 : z ≤ M := (le_abs_self z).trans hz
    exact mul_le_mul_of_nonneg_right h1 hj
  have hcomp : (M + 2) * (j : ℝ) - (j : ℝ) ^ 2 / A ≤ A * (M + 2) ^ 2 / 4 := by
    have hsq : 0 ≤ ((j : ℝ) - A * (M + 2) / 2) ^ 2 / A := by positivity
    have hid : A * (M + 2) ^ 2 / 4 - ((M + 2) * (j : ℝ) - (j : ℝ) ^ 2 / A) =
        ((j : ℝ) - A * (M + 2) / 2) ^ 2 / A := by
      field_simp [hA.ne']; ring
    linarith
  calc
    (j : ℝ) ^ k * Real.exp (z * j - (j : ℝ) ^ 2 / A)
        ≤ (k.factorial : ℝ) * Real.exp (j : ℝ) * Real.exp (z * j - (j : ℝ) ^ 2 / A) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * Real.exp ((j : ℝ) + (z * j - (j : ℝ) ^ 2 / A)) := by
          rw [mul_assoc, ← Real.exp_add]
    _ ≤ (k.factorial : ℝ) * Real.exp (A * (M + 2) ^ 2 / 4 + (-(j : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hfac_pos.le
          apply Real.exp_le_exp.mpr
          linarith
    _ = (k.factorial : ℝ) * Real.exp (A * (M + 2) ^ 2 / 4) * Real.exp (-(j : ℝ)) := by
          rw [Real.exp_add, mul_assoc]

lemma summable_exp_neg_nat : Summable (fun j : ℕ => Real.exp (-(j : ℝ))) := by
  have h : (fun j : ℕ => Real.exp (-(j : ℝ))) = fun j : ℕ => (Real.exp (-1)) ^ j := by
    funext j
    rw [← Real.exp_natCast_mul]
    congr 1; ring
  rw [h]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))

lemma pow_abs_mul_exp_quadratic_le_int {A M z : ℝ} (hA : 0 < A) (hz : |z| ≤ M) (k : ℕ) (n : ℤ) :
    |(n : ℝ)| ^ k * Real.exp (z * n - (n : ℝ) ^ 2 / A) ≤
      (k.factorial : ℝ) * Real.exp (A * (M + 2) ^ 2 / 4) * Real.exp (-|(n : ℝ)|) := by
  have hn : (0 : ℝ) ≤ |(n : ℝ)| := abs_nonneg _
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow : |(n : ℝ)| ^ k ≤ (k.factorial : ℝ) * Real.exp |(n : ℝ)| := by
    have h := Real.pow_div_factorial_le_exp |(n : ℝ)| hn k
    exact (div_le_iff₀ hfac_pos).mp h |>.trans_eq (mul_comm _ _)
  have hz_le : z * (n : ℝ) ≤ M * |(n : ℝ)| := by
    calc
      z * (n : ℝ) ≤ |z * (n : ℝ)| := le_abs_self _
      _ = |z| * |(n : ℝ)| := abs_mul _ _
      _ ≤ M * |(n : ℝ)| := mul_le_mul_of_nonneg_right hz hn
  have hsq_abs : (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 := (sq_abs _).symm
  have hcomp : (M + 2) * |(n : ℝ)| - |(n : ℝ)| ^ 2 / A ≤ A * (M + 2) ^ 2 / 4 := by
    have hsq : 0 ≤ (|(n : ℝ)| - A * (M + 2) / 2) ^ 2 / A := by positivity
    have hid : A * (M + 2) ^ 2 / 4 - ((M + 2) * |(n : ℝ)| - |(n : ℝ)| ^ 2 / A) =
        (|(n : ℝ)| - A * (M + 2) / 2) ^ 2 / A := by
      field_simp [hA.ne']; ring
    linarith
  calc
    |(n : ℝ)| ^ k * Real.exp (z * n - (n : ℝ) ^ 2 / A)
        ≤ (k.factorial : ℝ) * Real.exp |(n : ℝ)| * Real.exp (z * n - (n : ℝ) ^ 2 / A) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * Real.exp (|(n : ℝ)| + (z * n - |(n : ℝ)| ^ 2 / A)) := by
          rw [mul_assoc, ← Real.exp_add, hsq_abs]
    _ ≤ (k.factorial : ℝ) * Real.exp (A * (M + 2) ^ 2 / 4 + (-|(n : ℝ)|)) := by
          apply mul_le_mul_of_nonneg_left _ hfac_pos.le
          apply Real.exp_le_exp.mpr
          linarith
    _ = (k.factorial : ℝ) * Real.exp (A * (M + 2) ^ 2 / 4) * Real.exp (-|(n : ℝ)|) := by
          rw [Real.exp_add, mul_assoc]

lemma neg_succ_injective : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := by
  intro a b h; dsimp at h; omega

lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-((n : ℤ) + 1)) := by
  have h1 : Summable (fun n : ℕ => f n) := hf.comp_injective Int.ofNat_injective
  have h2 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := hf.comp_injective neg_succ_injective
  exact tsum_of_nat_of_neg_add_one h1 h2

lemma summable_exp_neg_abs_int : Summable (fun n : ℤ => Real.exp (-|(n : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · convert summable_exp_neg_nat using 1
    funext n; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · convert summable_exp_neg_nat using 1
    funext n; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

/-! ### Section 1: Capped discrete Gaussian on `ℕ` -/

/-- Unnormalized discrete Gaussian weight on `ℕ`. -/
noncomputable def dgWeight (A z : ℝ) (j : ℕ) : ℝ :=
  Real.exp (z * j - (j : ℝ) ^ 2 / A)

/-- Partition function `Z_A(z) = ∑_{j ≥ 0} exp (z j - j^2 / A)`. -/
noncomputable def dgZ (A z : ℝ) : ℝ := ∑' j : ℕ, dgWeight A z j

/-- First unnormalized moment `M₁(A, z) = ∑_{j ≥ 0} j exp (z j - j^2 / A)`. -/
noncomputable def dgM1 (A z : ℝ) : ℝ := ∑' j : ℕ, (j : ℝ) * dgWeight A z j

/-- Second unnormalized moment `M₂(A, z) = ∑_{j ≥ 0} j^2 exp (z j - j^2 / A)`. -/
noncomputable def dgM2 (A z : ℝ) : ℝ := ∑' j : ℕ, (j : ℝ) ^ 2 * dgWeight A z j

/-- Capped discrete Gaussian probability mass at `j : ℕ`. -/
noncomputable def dgProb (A z : ℝ) (j : ℕ) : ℝ := dgWeight A z j / dgZ A z

/-- Mean of the capped discrete Gaussian with tilt `z`. -/
noncomputable def dgMean (A z : ℝ) : ℝ := dgM1 A z / dgZ A z

/-- Variance of the capped discrete Gaussian with tilt `z`. -/
noncomputable def dgVar (A z : ℝ) : ℝ := dgM2 A z / dgZ A z - (dgMean A z) ^ 2

theorem dgWeight_pos (A z : ℝ) (j : ℕ) : 0 < dgWeight A z j :=
  Real.exp_pos _

theorem dgWeight_zero (A z : ℝ) : dgWeight A z 0 = 1 := by
  simp [dgWeight]

theorem summable_pow_mul_dgWeight {A : ℝ} (hA : 0 < A) (z : ℝ) (k : ℕ) :
    Summable (fun j : ℕ => (j : ℝ) ^ k * dgWeight A z j) := by
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (dgWeight_pos A z j).le)
    (fun j => pow_mul_exp_quadratic_le_nat hA le_rfl k j) ?_
  exact summable_exp_neg_nat.mul_left _

theorem summable_dgWeight {A : ℝ} (hA : 0 < A) (z : ℝ) : Summable (dgWeight A z) := by
  simpa using summable_pow_mul_dgWeight hA z 0

theorem summable_mul_dgWeight {A : ℝ} (hA : 0 < A) (z : ℝ) :
    Summable (fun j : ℕ => (j : ℝ) * dgWeight A z j) := by
  simpa using summable_pow_mul_dgWeight hA z 1

theorem summable_sq_mul_dgWeight {A : ℝ} (hA : 0 < A) (z : ℝ) :
    Summable (fun j : ℕ => (j : ℝ) ^ 2 * dgWeight A z j) :=
  summable_pow_mul_dgWeight hA z 2

theorem dgZ_ge_one {A : ℝ} (hA : 0 < A) (z : ℝ) : 1 ≤ dgZ A z := by
  have h := (summable_dgWeight hA z).le_tsum (0 : ℕ) (fun j _ => (dgWeight_pos A z j).le)
  simpa [dgZ, dgWeight_zero] using h

theorem dgZ_pos {A : ℝ} (hA : 0 < A) (z : ℝ) : 0 < dgZ A z :=
  lt_of_lt_of_le zero_lt_one (dgZ_ge_one hA z)

theorem dgProb_pos {A : ℝ} (hA : 0 < A) (z : ℝ) (j : ℕ) : 0 < dgProb A z j :=
  div_pos (dgWeight_pos A z j) (dgZ_pos hA z)

theorem tsum_dgProb {A : ℝ} (hA : 0 < A) (z : ℝ) : ∑' j : ℕ, dgProb A z j = 1 := by
  unfold dgProb
  rw [tsum_div_const]
  exact div_self (dgZ_pos hA z).ne'

/-- Centered second moment representation of `dgVar`. -/
theorem dgVar_eq_tsum {A : ℝ} (hA : 0 < A) (z : ℝ) :
    dgVar A z = (∑' j : ℕ, ((j : ℝ) - dgMean A z) ^ 2 * dgWeight A z j) / dgZ A z := by
  set μ := dgMean A z
  have h0 := summable_dgWeight hA z
  have h1 := summable_mul_dgWeight hA z
  have h2 := summable_sq_mul_dgWeight hA z
  have hexp : (fun j : ℕ => ((j : ℝ) - μ) ^ 2 * dgWeight A z j) =
      fun j : ℕ => ((j : ℝ) ^ 2 * dgWeight A z j - 2 * μ * ((j : ℝ) * dgWeight A z j)) +
        μ ^ 2 * dgWeight A z j := by
    funext j; ring
  rw [hexp, Summable.tsum_add (h2.sub (h1.mul_left _)) (h0.mul_left _),
      Summable.tsum_sub h2 (h1.mul_left _), tsum_mul_left, tsum_mul_left]
  change dgM2 A z / dgZ A z - μ ^ 2 = (dgM2 A z - 2 * μ * dgM1 A z + μ ^ 2 * dgZ A z) / dgZ A z
  have hZ : dgZ A z ≠ 0 := (dgZ_pos hA z).ne'
  have hμ : dgM1 A z = μ * dgZ A z := by
    change dgM1 A z = (dgM1 A z / dgZ A z) * dgZ A z
    field_simp [hZ]
  rw [hμ]
  field_simp [hZ]
  ring

theorem dgVar_pos {A : ℝ} (hA : 0 < A) (z : ℝ) : 0 < dgVar A z := by
  rw [dgVar_eq_tsum hA z]
  apply div_pos _ (dgZ_pos hA z)
  set μ := dgMean A z
  have hsum : Summable (fun j : ℕ => ((j : ℝ) - μ) ^ 2 * dgWeight A z j) := by
    have h0 := summable_dgWeight hA z
    have h1 := summable_mul_dgWeight hA z
    have h2 := summable_sq_mul_dgWeight hA z
    have hexp : (fun j : ℕ => ((j : ℝ) - μ) ^ 2 * dgWeight A z j) =
        fun j : ℕ => ((j : ℝ) ^ 2 * dgWeight A z j - 2 * μ * ((j : ℝ) * dgWeight A z j)) +
          μ ^ 2 * dgWeight A z j := by
      funext j; ring
    rw [hexp]
    exact (h2.sub (h1.mul_left _)).add (h0.mul_left _)
  have hle : ∑ j ∈ ({0, 1} : Finset ℕ), ((j : ℝ) - μ) ^ 2 * dgWeight A z j ≤
      ∑' j : ℕ, ((j : ℝ) - μ) ^ 2 * dgWeight A z j :=
    hsum.sum_le_tsum {0, 1} (fun j _ => mul_nonneg (sq_nonneg _) (dgWeight_pos A z j).le)
  have hpair : 0 < ∑ j ∈ ({0, 1} : Finset ℕ), ((j : ℝ) - μ) ^ 2 * dgWeight A z j := by
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    have hw0 : 0 < dgWeight A z 0 := dgWeight_pos A z 0
    have hw1 : 0 < dgWeight A z 1 := dgWeight_pos A z 1
    have hmin : 0 < min (dgWeight A z 0) (dgWeight A z 1) := lt_min hw0 hw1
    have hsq : (1 : ℝ) / 2 ≤ ((0 : ℝ) - μ) ^ 2 + ((1 : ℝ) - μ) ^ 2 := by
      have hid : ((0 : ℝ) - μ) ^ 2 + ((1 : ℝ) - μ) ^ 2 - 1 / 2 = 2 * (μ - 1 / 2) ^ 2 := by ring
      nlinarith [sq_nonneg (μ - 1 / 2)]
    have hbound : min (dgWeight A z 0) (dgWeight A z 1) * (((0 : ℝ) - μ) ^ 2 + ((1 : ℝ) - μ) ^ 2) ≤
        ((0 : ℝ) - μ) ^ 2 * dgWeight A z 0 + ((1 : ℝ) - μ) ^ 2 * dgWeight A z 1 := by
      have hm0 := min_le_left (dgWeight A z 0) (dgWeight A z 1)
      have hm1 := min_le_right (dgWeight A z 0) (dgWeight A z 1)
      nlinarith [sq_nonneg ((0 : ℝ) - μ), sq_nonneg ((1 : ℝ) - μ)]
    have hpos : 0 < ((0 : ℝ) - μ) ^ 2 * dgWeight A z 0 + ((1 : ℝ) - μ) ^ 2 * dgWeight A z 1 := by
      nlinarith
    simpa using hpos
  linarith

/-- Differentiating `∑' j, j^k * dgWeight A z j` term-by-term with respect to `z`. -/
theorem hasDerivAt_dgMoment {A : ℝ} (hA : 0 < A) (k : ℕ) (z : ℝ) :
    HasDerivAt (fun u => ∑' j : ℕ, (j : ℝ) ^ k * dgWeight A u j)
      (∑' j : ℕ, (j : ℝ) ^ (k + 1) * dgWeight A z j) z := by
  let M : ℝ := |z| + 1
  let u : ℕ → ℝ := fun j =>
    ((k + 1).factorial : ℝ) * Real.exp (A * (M + 2) ^ 2 / 4) * Real.exp (-(j : ℝ))
  have hu : Summable u := summable_exp_neg_nat.mul_left _
  have hg : ∀ j : ℕ, ∀ y ∈ Ioo (z - 1) (z + 1),
      HasDerivAt (fun w => (j : ℝ) ^ k * dgWeight A w j)
        ((j : ℝ) ^ (k + 1) * dgWeight A y j) y := by
    intro j y _
    have hlin : HasDerivAt (fun w : ℝ => w * (j : ℝ) - (j : ℝ) ^ 2 / A) (j : ℝ) y := by
      have h1 : HasDerivAt (fun w : ℝ => w * (j : ℝ)) (1 * (j : ℝ)) y :=
        (hasDerivAt_id y).mul_const (j : ℝ)
      have h2 := h1.fun_sub (hasDerivAt_const y ((j : ℝ) ^ 2 / A))
      simpa using h2
    have hexp : HasDerivAt (fun w => dgWeight A w j) ((j : ℝ) * dgWeight A y j) y := by
      have h := (Real.hasDerivAt_exp (y * j - (j : ℝ) ^ 2 / A)).comp y hlin
      change HasDerivAt (fun w => dgWeight A w j) (dgWeight A y j * (j : ℝ)) y at h
      simpa [mul_comm] using h
    convert hexp.const_mul ((j : ℝ) ^ k) using 1
    rw [pow_succ]; ring
  have hg' : ∀ j : ℕ, ∀ y ∈ Ioo (z - 1) (z + 1),
      ‖(j : ℝ) ^ (k + 1) * dgWeight A y j‖ ≤ u j := by
    intro j y hy
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (dgWeight_pos A y j).le)]
    have hyM : |y| ≤ M := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2, le_abs_self z, neg_le_abs z]
    exact pow_mul_exp_quadratic_le_nat hA hyM (k + 1) j
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    ⟨by linarith, by linarith⟩ (summable_pow_mul_dgWeight hA z k) ⟨by linarith, by linarith⟩

theorem hasDerivAt_dgZ {A : ℝ} (hA : 0 < A) (z : ℝ) :
    HasDerivAt (dgZ A) (dgM1 A z) z := by
  have h := hasDerivAt_dgMoment hA 0 z
  unfold dgZ dgM1
  simpa only [pow_zero, one_mul, zero_add, pow_one] using h

theorem hasDerivAt_dgM1 {A : ℝ} (hA : 0 < A) (z : ℝ) :
    HasDerivAt (dgM1 A) (dgM2 A z) z := by
  have h := hasDerivAt_dgMoment hA 1 z
  unfold dgM1 dgM2
  simpa only [pow_one] using h

theorem hasDerivAt_dgMean {A : ℝ} (hA : 0 < A) (z : ℝ) :
    HasDerivAt (dgMean A) (dgVar A z) z := by
  have hZ := hasDerivAt_dgZ hA z
  have hM1 := hasDerivAt_dgM1 hA z
  have hZne : dgZ A z ≠ 0 := (dgZ_pos hA z).ne'
  have hq := hM1.fun_div hZ hZne
  change HasDerivAt (fun u => dgM1 A u / dgZ A u) (dgVar A z) z
  convert hq using 1
  unfold dgVar dgMean
  field_simp [hZne]

theorem dgMean_strictMono_z {A : ℝ} (hA : 0 < A) : StrictMono (dgMean A) :=
  strictMono_of_deriv_pos fun z => by
    rw [(hasDerivAt_dgMean hA z).deriv]
    exact dgVar_pos hA z

theorem dgZ_strictMono_z {A : ℝ} (hA : 0 < A) : StrictMono (dgZ A) :=
  strictMono_of_deriv_pos fun z => by
    rw [(hasDerivAt_dgZ hA z).deriv]
    have hsum := summable_mul_dgWeight hA z
    have h1 := hsum.le_tsum (1 : ℕ) (fun j _ => mul_nonneg (Nat.cast_nonneg _) (dgWeight_pos A z j).le)
    have hpos : 0 < ((1 : ℕ) : ℝ) * dgWeight A z 1 := by simp [dgWeight_pos]
    change 0 < ∑' j : ℕ, (j : ℝ) * dgWeight A z j
    linarith

theorem dgMean_continuous_z {A : ℝ} (hA : 0 < A) : Continuous (dgMean A) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_dgMean hA z).continuousAt

/-- Strict monotonicity of `dgMean A z` in `A > 0` (Chebyshev ratio argument). -/
theorem dgMean_strictMono_A {z A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hlt : A₁ < A₂) :
    dgMean A₁ z < dgMean A₂ z := by
  have hA₂ : 0 < A₂ := hA₁.trans hlt
  have hZ1 := dgZ_pos hA₁ z
  have hZ2 := dgZ_pos hA₂ z
  unfold dgMean
  rw [div_lt_div_iff₀ hZ1 hZ2]
  set r : ℕ → ℝ := fun j => Real.exp ((1 / A₁ - 1 / A₂) * (j : ℝ) ^ 2)
  have hrat : ∀ j : ℕ, dgWeight A₂ z j = r j * dgWeight A₁ z j := by
    intro j
    unfold dgWeight r
    rw [← Real.exp_add]
    congr 1; field_simp [hA₁.ne', hA₂.ne']; ring
  have hα : 0 < 1 / A₁ - 1 / A₂ := by
    have : 1 / A₂ < 1 / A₁ := one_div_lt_one_div_of_lt hA₁ hlt
    linarith
  have hr_strict : StrictMono r := by
    intro i j hij
    apply Real.exp_lt_exp.mpr
    have hsq : (i : ℝ) ^ 2 < (j : ℝ) ^ 2 := by
      have h1 : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    exact mul_lt_mul_of_pos_left hsq hα
  -- Show ∑' j, (j - μ₁) * r j * w₁ j > 0
  set μ₁ := dgMean A₁ z
  have hM1_eq : dgM1 A₁ z = μ₁ * dgZ A₁ z := by
    change dgM1 A₁ z = (dgM1 A₁ z / dgZ A₁ z) * dgZ A₁ z; field_simp [hZ1.ne']
  have hdiff_eq : dgM1 A₂ z * dgZ A₁ z - dgM1 A₁ z * dgZ A₂ z =
      dgZ A₁ z * (∑' j : ℕ, ((j : ℝ) - μ₁) * dgWeight A₂ z j) := by
    have h0 := summable_dgWeight hA₂ z
    have h1 := summable_mul_dgWeight hA₂ z
    have hsub : (fun j : ℕ => ((j : ℝ) - μ₁) * dgWeight A₂ z j) =
        fun j : ℕ => (j : ℝ) * dgWeight A₂ z j - μ₁ * dgWeight A₂ z j := by
      funext j; ring
    rw [hsub, Summable.tsum_sub h1 (h0.mul_left _), tsum_mul_left]
    change dgM1 A₂ z * dgZ A₁ z - dgM1 A₁ z * dgZ A₂ z =
      dgZ A₁ z * (dgM1 A₂ z - μ₁ * dgZ A₂ z)
    rw [hM1_eq]; ring
  suffices hpos : 0 < ∑' j : ℕ, ((j : ℝ) - μ₁) * dgWeight A₂ z j by
    nlinarith [hdiff_eq, hZ1]
  -- Pick k := Nat.floor μ₁ + 1? Even simpler: let c := r (Nat.ceil μ₁), wait:
  -- For j < ceil μ₁, j ≤ μ₁ and r j ≤ r (ceil μ₁) → (j - μ₁)(r j - c) ≥ 0.
  -- For j ≥ ceil μ₁, j ≥ μ₁ and r j ≥ r (ceil μ₁) → (j - μ₁)(r j - c) ≥ 0!
  set k : ℕ := Nat.ceil μ₁
  set c : ℝ := r k
  have hzero : ∑' j : ℕ, ((j : ℝ) - μ₁) * (c * dgWeight A₁ z j) = 0 := by
    have h0 := summable_dgWeight hA₁ z
    have h1 := summable_mul_dgWeight hA₁ z
    have hrew : (fun j : ℕ => ((j : ℝ) - μ₁) * (c * dgWeight A₁ z j)) =
        fun j : ℕ => c * ((j : ℝ) * dgWeight A₁ z j) - (c * μ₁) * dgWeight A₁ z j := by
      funext j; ring
    rw [hrew, Summable.tsum_sub (h1.mul_left _) (h0.mul_left _), tsum_mul_left, tsum_mul_left]
    change c * dgM1 A₁ z - c * μ₁ * dgZ A₁ z = 0
    rw [hM1_eq]; ring
  have hsum_term : Summable (fun j : ℕ => ((j : ℝ) - μ₁) * (r j - c) * dgWeight A₁ z j) := by
    have h0a := summable_dgWeight hA₂ z
    have h1a := summable_mul_dgWeight hA₂ z
    have h0b := summable_dgWeight hA₁ z
    have h1b := summable_mul_dgWeight hA₁ z
    have hrew : (fun j : ℕ => ((j : ℝ) - μ₁) * (r j - c) * dgWeight A₁ z j) =
        fun j : ℕ => ((j : ℝ) * dgWeight A₂ z j - μ₁ * dgWeight A₂ z j) -
          (c * ((j : ℝ) * dgWeight A₁ z j) - (c * μ₁) * dgWeight A₁ z j) := by
      funext j; rw [hrat j]; ring
    rw [hrew]
    exact (h1a.sub (h0a.mul_left _)).sub ((h1b.mul_left _).sub (h0b.mul_left _))
  have hEq : ∑' j : ℕ, ((j : ℝ) - μ₁) * dgWeight A₂ z j =
      ∑' j : ℕ, ((j : ℝ) - μ₁) * (r j - c) * dgWeight A₁ z j := by
    have hA2s : Summable (fun j : ℕ => ((j : ℝ) - μ₁) * dgWeight A₂ z j) := by
      have hrew : (fun j : ℕ => ((j : ℝ) - μ₁) * dgWeight A₂ z j) =
          fun j : ℕ => (j : ℝ) * dgWeight A₂ z j - μ₁ * dgWeight A₂ z j := by
        funext j; ring
      rw [hrew]; exact (summable_mul_dgWeight hA₂ z).sub ((summable_dgWeight hA₂ z).mul_left _)
    have hCs : Summable (fun j : ℕ => ((j : ℝ) - μ₁) * (c * dgWeight A₁ z j)) := by
      have hrew : (fun j : ℕ => ((j : ℝ) - μ₁) * (c * dgWeight A₁ z j)) =
          fun j : ℕ => c * ((j : ℝ) * dgWeight A₁ z j) - (c * μ₁) * dgWeight A₁ z j := by
        funext j; ring
      rw [hrew]
      exact ((summable_mul_dgWeight hA₁ z).mul_left _).sub ((summable_dgWeight hA₁ z).mul_left _)
    have hsub := Summable.tsum_sub hA2s hCs
    rw [hzero, sub_zero] at hsub
    rw [← hsub]
    congr 1; funext j; rw [hrat j]; ring
  rw [hEq]
  have hnn : ∀ j : ℕ, 0 ≤ ((j : ℝ) - μ₁) * (r j - c) * dgWeight A₁ z j := by
    intro j
    apply mul_nonneg _ (dgWeight_pos A₁ z j).le
    by_cases hjk : k ≤ j
    · have h1 : μ₁ ≤ (j : ℝ) := (Nat.le_ceil μ₁).trans (Nat.cast_le.mpr hjk)
      have h2 : c ≤ r j := hr_strict.monotone hjk
      exact mul_nonneg (by linarith) (by linarith)
    · have hlt_j : j < k := lt_of_not_ge hjk
      have h1 : (j : ℝ) ≤ μ₁ := by
        by_contra h
        push Not at h
        have hle : k ≤ j := Nat.ceil_le.mpr h.le
        omega
      have h2 : r j ≤ c := hr_strict.monotone hlt_j.le
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hpos_k1 : 0 < ((↑(k + 1) : ℝ) - μ₁) * (r (k + 1) - c) * dgWeight A₁ z (k + 1) := by
    have h1 : μ₁ < (↑(k + 1) : ℝ) := by
      have hk := Nat.le_ceil μ₁
      push_cast; linarith
    have h2 : c < r (k + 1) := hr_strict (Nat.lt_succ_self k)
    exact mul_pos (mul_pos (by linarith) (by linarith)) (dgWeight_pos A₁ z (k + 1))
  exact lt_of_lt_of_le hpos_k1 (hsum_term.le_tsum (k + 1) (fun j _ => hnn j))

/-- Limits of `dgMean A z` as `z → -∞` and `z → +∞`, yielding existence & uniqueness of tilt. -/
theorem existsUnique_dgTilt {A m : ℝ} (hA : 0 < A) (hm : 0 < m) :
    ∃! z : ℝ, dgMean A z = m := by
  -- 1. Find z_lo with dgMean A z_lo < m
  have h_lo : ∃ z_lo : ℝ, dgMean A z_lo < m := by
    have hC_sum : Summable (fun j : ℕ => (j : ℝ) * Real.exp (-(j : ℝ))) := by
      have hdom : Summable (fun j : ℕ => Real.exp (1 / 2 * (-(j : ℝ)))) := by
        have hrew : (fun j : ℕ => Real.exp (1 / 2 * (-(j : ℝ)))) =
            fun j : ℕ => (Real.exp (-1 / 2)) ^ j := by
          funext j; rw [← Real.exp_natCast_mul]; congr 1; ring
        rw [hrew]
        exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (hdom.mul_left 2)
      have h1 : (j : ℝ) / 2 ≤ Real.exp ((j : ℝ) / 2) := by
        have := Real.add_one_le_exp ((j : ℝ) / 2); linarith
      have h2 : (j : ℝ) * Real.exp (-(j : ℝ)) ≤ 2 * Real.exp ((j : ℝ) / 2) * Real.exp (-(j : ℝ)) := by
        nlinarith [Real.exp_pos (-(j : ℝ))]
      have h3 : Real.exp ((j : ℝ) / 2) * Real.exp (-(j : ℝ)) = Real.exp (1 / 2 * (-(j : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    set C : ℝ := ∑' j : ℕ, (j : ℝ) * Real.exp (-2 * (j : ℝ))
    have hsum2 : Summable (fun j : ℕ => (j : ℝ) * Real.exp (-2 * (j : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hC_sum
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg j)
      apply Real.exp_le_exp.mpr
      linarith [Nat.cast_nonneg (α := ℝ) j]
    -- For z ≤ -2, dgM1 A z ≤ exp(z + 2) * ∑' j, j * exp(-2 j)
    -- Wait: j * exp(z j - j^2/A) = 0 for j = 0, and for j ≥ 1:
    -- z * j = (z + 2) * j - 2 * j ≤ (z + 2) - 2 * j (since z + 2 ≤ 0 and j ≥ 1)!
    have hbound : ∀ z : ℝ, z ≤ -2 → dgMean A z ≤ Real.exp (z + 2) * C := by
      intro z hz
      have hM1 : dgM1 A z ≤ Real.exp (z + 2) * C := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun j => ?_) (summable_mul_dgWeight hA z) (hsum2.mul_left _)
        cases j with
        | zero => simp [dgWeight]
        | succ n =>
          have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
          have hexp : z * (n + 1 : ℕ) - ((n + 1 : ℕ) : ℝ) ^ 2 / A ≤
              (z + 2) + (-2 * ((n + 1 : ℕ) : ℝ)) := by
            have hsq : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 / A := by positivity
            nlinarith
          calc
            ((n + 1 : ℕ) : ℝ) * dgWeight A z (n + 1)
                ≤ ((n + 1 : ℕ) : ℝ) * Real.exp ((z + 2) + (-2 * ((n + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Nat.cast_nonneg _)
            _ = Real.exp (z + 2) * (((n + 1 : ℕ) : ℝ) * Real.exp (-2 * ((n + 1 : ℕ) : ℝ))) := by
                  rw [Real.exp_add]; ring
      have hZ1 : 1 ≤ dgZ A z := dgZ_ge_one hA z
      have hM1_nn : 0 ≤ dgM1 A z :=
        tsum_nonneg (fun j => mul_nonneg (Nat.cast_nonneg _) (dgWeight_pos A z j).le)
      unfold dgMean
      exact (div_le_self hM1_nn hZ1).trans hM1
    have hC_nn : 0 ≤ C := tsum_nonneg (fun j => by positivity)
    -- Pick z_lo := min (-2) (log (m / (C + 1)) - 3)
    let z_lo : ℝ := min (-2) (Real.log (m / (C + 1)) - 3)
    refine ⟨z_lo, ?_⟩
    have hle := hbound z_lo (min_le_left _ _)
    have hlt1 : Real.exp (z_lo + 2) < m / (C + 1) := by
      have h1 : z_lo + 2 < Real.log (m / (C + 1)) := by
        have := min_le_right (-2 : ℝ) (Real.log (m / (C + 1)) - 3)
        linarith
      calc
        Real.exp (z_lo + 2) < Real.exp (Real.log (m / (C + 1))) := Real.exp_lt_exp.mpr h1
        _ = m / (C + 1) := Real.exp_log (by positivity)
    have h2 : (m / (C + 1)) * C < m := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    have h3 : Real.exp (z_lo + 2) * C ≤ (m / (C + 1)) * C :=
      mul_le_mul_of_nonneg_right hlt1.le hC_nn
    linarith
  -- 2. Find z_hi with m < dgMean A z_hi
  have h_hi : ∃ z_hi : ℝ, m < dgMean A z_hi := by
    let N : ℕ := Nat.ceil (2 * m) + 1
    have hN_gt : 2 * m < (N : ℝ) := by
      have := Nat.le_ceil (2 * m)
      push_cast [N]; linarith
    have hN_pos : 0 < N := Nat.succ_pos _
    -- Pick z_hi so large that for every j < N, dgWeight A z_hi j ≤ dgWeight A z_hi (2 * N) / (2 * N)
    -- Wait: dgWeight (2*N) / dgWeight j = exp(z*(2N - j) - ((2N)^2 - j^2)/A)
    -- Since 2N - j ≥ N and (2N)^2 - j^2 ≤ 4 N^2, picking z ≥ (4 N^2 / A + log (2 N)) / N + 1 works!
    let z_hi : ℝ := max 1 ((4 * (N : ℝ) ^ 2 / A + Real.log (2 * (N : ℝ))) / (N : ℝ) + 1)
    refine ⟨z_hi, ?_⟩
    have hz_ge : (4 * (N : ℝ) ^ 2 / A + Real.log (2 * (N : ℝ))) / (N : ℝ) + 1 ≤ z_hi :=
      le_max_right _ _
    have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    -- Bound sum over j < N by dgWeight A z_hi (2 * N) / 2
    have hlow : ∀ j ∈ Finset.range N,
        dgWeight A z_hi j ≤ dgWeight A z_hi (2 * N) / (2 * (N : ℝ)) := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have hj_le : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hjN.le
      rw [le_div_iff₀ h2N_pos]
      have hlog : 2 * (N : ℝ) = Real.exp (Real.log (2 * (N : ℝ))) := (Real.exp_log h2N_pos).symm
      rw [dgWeight, dgWeight, hlog, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hz_mul : 4 * (N : ℝ) ^ 2 / A + Real.log (2 * (N : ℝ)) + (N : ℝ) ≤ z_hi * (N : ℝ) := by
        have h1 := (div_le_iff₀ hN_rpos).mp (by linarith : (4 * (N : ℝ) ^ 2 / A + Real.log (2 * (N : ℝ))) / (N : ℝ) ≤ z_hi - 1)
        linarith
      have h2Nj : (N : ℝ) ≤ (↑(2 * N) : ℝ) - (j : ℝ) := by push_cast; linarith
      have hz_pos : 0 < z_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hmul : z_hi * (N : ℝ) ≤ z_hi * ((↑(2 * N) : ℝ) - (j : ℝ)) :=
        mul_le_mul_of_nonneg_left h2Nj hz_pos.le
      have hsq : ((↑(2 * N) : ℝ) ^ 2 - (j : ℝ) ^ 2) / A ≤ 4 * (N : ℝ) ^ 2 / A := by
        apply div_le_div_of_nonneg_right _ hA.le
        push_cast
        nlinarith [sq_nonneg (j : ℝ)]
      have hsub_div : ((↑(2 * N) : ℝ) ^ 2 - (j : ℝ) ^ 2) / A =
          (↑(2 * N) : ℝ) ^ 2 / A - (j : ℝ) ^ 2 / A := sub_div _ _ _
      linarith
    have hsum_low : ∑ j ∈ Finset.range N, dgWeight A z_hi j ≤ dgWeight A z_hi (2 * N) / 2 := by
      calc
        ∑ j ∈ Finset.range N, dgWeight A z_hi j
            ≤ ∑ _j ∈ Finset.range N, dgWeight A z_hi (2 * N) / (2 * (N : ℝ)) :=
              Finset.sum_le_sum hlow
        _ = (N : ℝ) * (dgWeight A z_hi (2 * N) / (2 * (N : ℝ))) := by
              simp
        _ = dgWeight A z_hi (2 * N) / 2 := by
              field_simp [hN_rpos.ne']
    -- Now split dgZ = ∑_{j < N} + ∑_{j ≥ N}
    have hsplit_Z := (summable_dgWeight hA z_hi).sum_add_tsum_nat_add N
    have htail_ge : dgWeight A z_hi (2 * N) ≤ ∑' k : ℕ, dgWeight A z_hi (k + N) := by
      have hsum_shift : Summable (fun k : ℕ => dgWeight A z_hi (k + N)) :=
        (summable_dgWeight hA z_hi).comp_injective (add_left_injective N)
      have hle := hsum_shift.le_tsum N (fun k _ => (dgWeight_pos A z_hi (k + N)).le)
      have heq : N + N = 2 * N := by omega
      rwa [heq] at hle
    have htail_gt : dgZ A z_hi / 2 < ∑' k : ℕ, dgWeight A z_hi (k + N) := by
      change (∑' j : ℕ, dgWeight A z_hi j) / 2 < ∑' k : ℕ, dgWeight A z_hi (k + N)
      rw [← hsplit_Z]
      have hwpos := dgWeight_pos A z_hi (2 * N)
      linarith
    -- Meanwhile dgM1 ≥ ∑' k, (k + N) * w(k + N) ≥ N * ∑' k, w(k + N) > N * dgZ / 2 > m * dgZ
    have hsplit_M1 := (summable_mul_dgWeight hA z_hi).sum_add_tsum_nat_add N
    have hM1_ge : (N : ℝ) * (∑' k : ℕ, dgWeight A z_hi (k + N)) ≤ dgM1 A z_hi := by
      change (N : ℝ) * (∑' k : ℕ, dgWeight A z_hi (k + N)) ≤ ∑' j : ℕ, (j : ℝ) * dgWeight A z_hi j
      rw [← hsplit_M1]
      have hnn_low : 0 ≤ ∑ j ∈ Finset.range N, (j : ℝ) * dgWeight A z_hi j :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (dgWeight_pos A z_hi j).le)
      have hsum_shift_w : Summable (fun k : ℕ => dgWeight A z_hi (k + N)) :=
        (summable_dgWeight hA z_hi).comp_injective (add_left_injective N)
      have hsum_shift_m : Summable (fun k : ℕ => ((k + N : ℕ) : ℝ) * dgWeight A z_hi (k + N)) :=
        (summable_mul_dgWeight hA z_hi).comp_injective (add_left_injective N)
      have hterm : (N : ℝ) * (∑' k : ℕ, dgWeight A z_hi (k + N)) ≤
          ∑' k : ℕ, ((k + N : ℕ) : ℝ) * dgWeight A z_hi (k + N) := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k => ?_) (hsum_shift_w.mul_left _) hsum_shift_m
        apply mul_le_mul_of_nonneg_right _ (dgWeight_pos A z_hi _).le
        exact_mod_cast Nat.le_add_left N k
      linarith
    unfold dgMean
    rw [lt_div_iff₀ (dgZ_pos hA z_hi)]
    nlinarith [dgZ_pos hA z_hi]
  obtain ⟨z_lo, hz_lo⟩ := h_lo
  obtain ⟨z_hi, hz_hi⟩ := h_hi
  have hle : z_lo ≤ z_hi := by
    by_contra h
    push Not at h
    have := dgMean_strictMono_z hA h
    linarith
  obtain ⟨z, _, hz_eq⟩ := intermediate_value_Icc hle (dgMean_continuous_z hA).continuousOn ⟨hz_lo.le, hz_hi.le⟩
  refine ⟨z, hz_eq, fun w hw => (dgMean_strictMono_z hA).injective (hw.trans hz_eq.symm)⟩

/-- The unique tilt `z = dgTilt A m` solving `dgMean A z = m` for `A > 0, m > 0`. -/
noncomputable def dgTilt (A m : ℝ) : ℝ :=
  if h : 0 < A ∧ 0 < m then (existsUnique_dgTilt h.1 h.2).exists.choose else 0

theorem dgMean_dgTilt {A m : ℝ} (hA : 0 < A) (hm : 0 < m) :
    dgMean A (dgTilt A m) = m := by
  have h : 0 < A ∧ 0 < m := ⟨hA, hm⟩
  simp only [dgTilt, h]
  exact (existsUnique_dgTilt hA hm).exists.choose_spec

theorem dgTilt_eq_of_dgMean {A m z : ℝ} (hA : 0 < A) (hm : 0 < m) (hmean : dgMean A z = m) :
    dgTilt A m = z :=
  (existsUnique_dgTilt hA hm).unique (dgMean_dgTilt hA hm) hmean

theorem dgTilt_strictMono_m {A m₁ m₂ : ℝ} (hA : 0 < A) (hm₁ : 0 < m₁) (hlt : m₁ < m₂) :
    dgTilt A m₁ < dgTilt A m₂ := by
  by_contra h
  push Not at h
  have h2 : 0 < m₂ := hm₁.trans hlt
  have hle := (dgMean_strictMono_z hA).monotone h
  rw [dgMean_dgTilt hA hm₁, dgMean_dgTilt hA h2] at hle
  linarith

/-- Capped discrete Gaussian probability `P_{A, m}(j)` normalized to mean `m`. -/
noncomputable def dgP (A m : ℝ) (j : ℕ) : ℝ := dgProb A (dgTilt A m) j

/-- Zero-mass probability `B(A, x) = P_{A, A - x}(0)`. -/
noncomputable def dgB (A x : ℝ) : ℝ := dgP A (A - x) 0

theorem dgB_eq_inv_dgZ (A x : ℝ) : dgB A x = 1 / dgZ A (dgTilt A (A - x)) := by
  simp [dgB, dgP, dgProb, dgWeight_zero]

theorem dgB_mem_Ioo {A x : ℝ} (hA : 0 < A) : dgB A x ∈ Ioo (0 : ℝ) 1 := by
  rw [dgB_eq_inv_dgZ]
  have hZpos := dgZ_pos hA (dgTilt A (A - x))
  have hZgt : 1 < dgZ A (dgTilt A (A - x)) := by
    have hpair := (summable_dgWeight hA (dgTilt A (A - x))).sum_le_tsum ({0, 1} : Finset ℕ)
      (fun j _ => (dgWeight_pos A _ j).le)
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), dgWeight_zero] at hpair
    have hw1 := dgWeight_pos A (dgTilt A (A - x)) 1
    change 1 < ∑' j : ℕ, dgWeight A (dgTilt A (A - x)) j
    linarith
  exact ⟨div_pos one_pos hZpos, (div_lt_one hZpos).mpr hZgt⟩

/-- Exact index-shift identity for `dgWeight`: `w(z, k+1) = exp(z - 1/A) * w(z - 2/A, k)`. -/
theorem dgWeight_succ_shift (A z : ℝ) (k : ℕ) :
    dgWeight A z (k + 1) = Real.exp (z - 1 / A) * dgWeight A (z - 2 / A) k := by
  unfold dgWeight
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Partition-function shift identity: `Z_A(z) - 1 = exp(z - 1/A) * Z_A(z - 2/A)`. -/
theorem dgZ_sub_one_eq_shift {A : ℝ} (hA : 0 < A) (z : ℝ) :
    dgZ A z - 1 = Real.exp (z - 1 / A) * dgZ A (z - 2 / A) := by
  have hsplit := (summable_dgWeight hA z).tsum_eq_zero_add
  have hshift : ∑' k : ℕ, dgWeight A z (k + 1) = Real.exp (z - 1 / A) * dgZ A (z - 2 / A) := by
    change ∑' k : ℕ, dgWeight A z (k + 1) = Real.exp (z - 1 / A) * ∑' k : ℕ, dgWeight A (z - 2 / A) k
    rw [← tsum_mul_left]
    congr 1; funext k; exact dgWeight_succ_shift A z k
  change (∑' j : ℕ, dgWeight A z j) - 1 = Real.exp (z - 1 / A) * dgZ A (z - 2 / A)
  rw [hsplit, dgWeight_zero, hshift]
  ring

/-- First-moment shift identity: `M₁(A, z) = exp(z - 1/A) * (M₁(A, z - 2/A) + Z_A(z - 2/A))`. -/
theorem dgM1_eq_shift {A : ℝ} (hA : 0 < A) (z : ℝ) :
    dgM1 A z = Real.exp (z - 1 / A) * (dgM1 A (z - 2 / A) + dgZ A (z - 2 / A)) := by
  have hsplit := (summable_mul_dgWeight hA z).tsum_eq_zero_add
  have h0 : ((0 : ℕ) : ℝ) * dgWeight A z 0 = 0 := by simp
  have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * dgWeight A z (k + 1)) =
      fun k : ℕ => Real.exp (z - 1 / A) * ((k : ℝ) * dgWeight A (z - 2 / A) k) +
        Real.exp (z - 1 / A) * dgWeight A (z - 2 / A) k := by
    funext k
    rw [dgWeight_succ_shift A z k]
    push_cast; ring
  change ∑' j : ℕ, (j : ℝ) * dgWeight A z j =
    Real.exp (z - 1 / A) * (dgM1 A (z - 2 / A) + dgZ A (z - 2 / A))
  rw [hsplit, h0, zero_add, hrew,
      Summable.tsum_add ((summable_mul_dgWeight hA (z - 2 / A)).mul_left _)
        ((summable_dgWeight hA (z - 2 / A)).mul_left _),
      tsum_mul_left, tsum_mul_left]
  change Real.exp (z - 1 / A) * dgM1 A (z - 2 / A) + Real.exp (z - 1 / A) * dgZ A (z - 2 / A) =
    Real.exp (z - 1 / A) * (dgM1 A (z - 2 / A) + dgZ A (z - 2 / A))
  ring

/-- Exact shifted-mean identity at `t = B(A, x)`:
`dgTilt A ((A - x) / (1 - B(A, x)) - 1) = dgTilt A (A - x) - 2 / A`. -/
theorem dgTilt_shifted_at_B {A x : ℝ} (hA : 0 < A) (hx : x < A) :
    dgTilt A ((A - x) / (1 - dgB A x) - 1) = dgTilt A (A - x) - 2 / A := by
  set z0 := dgTilt A (A - x)
  set B := dgB A x
  have hB := dgB_mem_Ioo (x := x) hA
  have h1B : 0 < 1 - B := by linarith [hB.2]
  have hZ0 := dgZ_pos hA z0
  have hZm := dgZ_pos hA (z0 - 2 / A)
  have hmean0 : dgMean A z0 = A - x := dgMean_dgTilt hA (by linarith)
  have hshiftZ := dgZ_sub_one_eq_shift hA z0
  have hshiftM := dgM1_eq_shift hA z0
  have hmean_shift : dgMean A (z0 - 2 / A) = (A - x) / (1 - B) - 1 := by
    have hB_eq : B = 1 / dgZ A z0 := dgB_eq_inv_dgZ A x
    have h1B_eq : 1 - B = (dgZ A z0 - 1) / dgZ A z0 := by
      rw [hB_eq]; field_simp [hZ0.ne']
    have hM1_eq : dgM1 A z0 = (A - x) * dgZ A z0 := by
      unfold dgMean at hmean0
      exact (div_eq_iff hZ0.ne').mp hmean0
    have hexp_pos : 0 < Real.exp (z0 - 1 / A) := Real.exp_pos _
    have hdiv : dgM1 A z0 / (dgZ A z0 - 1) = dgMean A (z0 - 2 / A) + 1 := by
      rw [hshiftM, hshiftZ]
      unfold dgMean
      set zm := z0 - 2 / A
      have hZm_ne : dgZ A zm ≠ 0 := hZm.ne'
      field_simp [hexp_pos.ne', hZm_ne]
    have hlhs : dgM1 A z0 / (dgZ A z0 - 1) = (A - x) / (1 - B) := by
      rw [hM1_eq, h1B_eq]
      have hZ1_ne : dgZ A z0 - 1 ≠ 0 := by
        rw [hshiftZ]; positivity
      field_simp [hZ0.ne', hZ1_ne]
    linarith
  have hm_pos : 0 < (A - x) / (1 - B) - 1 := by
    rw [← hmean_shift]
    unfold dgMean
    have hM1_pos : 0 < dgM1 A (z0 - 2 / A) := by
      have hle := (summable_mul_dgWeight hA (z0 - 2 / A)).le_tsum (1 : ℕ)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (dgWeight_pos A _ j).le)
      have h1 : 0 < ((1 : ℕ) : ℝ) * dgWeight A (z0 - 2 / A) 1 := by simp [dgWeight_pos]
      change 0 < ∑' j : ℕ, (j : ℝ) * dgWeight A (z0 - 2 / A) j
      linarith
    exact div_pos hM1_pos hZm
  exact dgTilt_eq_of_dgMean hA hm_pos hmean_shift

/-! ### Section 2: Unrestricted discrete Gaussian on `ℤ` and Poisson summation -/

/-- Unnormalized unrestricted discrete Gaussian weight on `ℤ`. -/
noncomputable def dgUnrestWeight (A z : ℝ) (n : ℤ) : ℝ :=
  Real.exp (z * n - (n : ℝ) ^ 2 / A)

/-- Partition function `Z^unrest_A(z) = ∑_{n ∈ ℤ} exp (z n - n^2 / A)`. -/
noncomputable def dgUnrestZ (A z : ℝ) : ℝ := ∑' n : ℤ, dgUnrestWeight A z n

/-- First unnormalized moment on `ℤ`. -/
noncomputable def dgUnrestM1 (A z : ℝ) : ℝ := ∑' n : ℤ, (n : ℝ) * dgUnrestWeight A z n

/-- Second unnormalized moment on `ℤ`. -/
noncomputable def dgUnrestM2 (A z : ℝ) : ℝ := ∑' n : ℤ, (n : ℝ) ^ 2 * dgUnrestWeight A z n

/-- Unrestricted discrete Gaussian probability mass at `n : ℤ`. -/
noncomputable def dgUnrestProb (A z : ℝ) (n : ℤ) : ℝ := dgUnrestWeight A z n / dgUnrestZ A z

/-- Mean of the unrestricted discrete Gaussian on `ℤ`. -/
noncomputable def dgUnrestMean (A z : ℝ) : ℝ := dgUnrestM1 A z / dgUnrestZ A z

/-- Variance of the unrestricted discrete Gaussian on `ℤ`. -/
noncomputable def dgUnrestVar (A z : ℝ) : ℝ :=
  dgUnrestM2 A z / dgUnrestZ A z - (dgUnrestMean A z) ^ 2

/-- Centered MGF `E[exp (h (J - μ))]` of the unrestricted discrete Gaussian on `ℤ`. -/
noncomputable def dgUnrestMGF (A z h : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (h * ((n : ℝ) - dgUnrestMean A z)) * dgUnrestProb A z n

/-- Theta-function Fourier factor `Θ_A(z) = ∑_{m ∈ ℤ} exp (-π^2 A m^2) cos (π A z m)`. -/
noncomputable def dgTheta (A z : ℝ) : ℝ :=
  ∑' m : ℤ, Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) * Real.cos (Real.pi * A * z * m)

theorem dgUnrestWeight_pos (A z : ℝ) (n : ℤ) : 0 < dgUnrestWeight A z n :=
  Real.exp_pos _

theorem summable_pow_abs_mul_dgUnrestWeight {A : ℝ} (hA : 0 < A) (z : ℝ) (k : ℕ) :
    Summable (fun n : ℤ => |(n : ℝ)| ^ k * dgUnrestWeight A z n) := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (abs_nonneg _) _) (dgUnrestWeight_pos A z n).le)
    (fun n => pow_abs_mul_exp_quadratic_le_int hA le_rfl k n) ?_
  exact summable_exp_neg_abs_int.mul_left _

theorem summable_pow_mul_dgUnrestWeight {A : ℝ} (hA : 0 < A) (z : ℝ) (k : ℕ) :
    Summable (fun n : ℤ => (n : ℝ) ^ k * dgUnrestWeight A z n) := by
  refine Summable.of_norm_bounded (summable_pow_abs_mul_dgUnrestWeight hA z k) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (dgUnrestWeight_pos A z n)]

theorem summable_dgUnrestWeight {A : ℝ} (hA : 0 < A) (z : ℝ) :
    Summable (dgUnrestWeight A z) := by
  simpa using summable_pow_mul_dgUnrestWeight hA z 0

theorem summable_mul_dgUnrestWeight {A : ℝ} (hA : 0 < A) (z : ℝ) :
    Summable (fun n : ℤ => (n : ℝ) * dgUnrestWeight A z n) := by
  simpa using summable_pow_mul_dgUnrestWeight hA z 1

theorem summable_sq_mul_dgUnrestWeight {A : ℝ} (hA : 0 < A) (z : ℝ) :
    Summable (fun n : ℤ => (n : ℝ) ^ 2 * dgUnrestWeight A z n) :=
  summable_pow_mul_dgUnrestWeight hA z 2

theorem dgUnrestZ_pos {A : ℝ} (hA : 0 < A) (z : ℝ) : 0 < dgUnrestZ A z := by
  have h := (summable_dgUnrestWeight hA z).le_tsum (0 : ℤ) (fun n _ => (dgUnrestWeight_pos A z n).le)
  have h0 : dgUnrestWeight A z 0 = 1 := by simp [dgUnrestWeight]
  unfold dgUnrestZ
  linarith

theorem tsum_dgUnrestProb {A : ℝ} (hA : 0 < A) (z : ℝ) : ∑' n : ℤ, dgUnrestProb A z n = 1 := by
  unfold dgUnrestProb
  rw [tsum_div_const]
  exact div_self (dgUnrestZ_pos hA z).ne'

theorem dgUnrestMGF_eq_ratio (A z h : ℝ) :
    dgUnrestMGF A z h =
      Real.exp (-h * dgUnrestMean A z) * (dgUnrestZ A (z + h) / dgUnrestZ A z) := by
  unfold dgUnrestMGF dgUnrestProb dgUnrestZ
  have hrew : (fun n : ℤ => Real.exp (h * ((n : ℝ) - dgUnrestMean A z)) *
        (dgUnrestWeight A z n / ∑' m : ℤ, dgUnrestWeight A z m)) =
      fun n : ℤ => (Real.exp (-h * dgUnrestMean A z) / ∑' m : ℤ, dgUnrestWeight A z m) *
        dgUnrestWeight A (z + h) n := by
    funext n
    unfold dgUnrestWeight
    have hmul : Real.exp (h * ((n : ℝ) - dgUnrestMean A z)) *
        Real.exp (z * n - (n : ℝ) ^ 2 / A) =
        Real.exp (-h * dgUnrestMean A z) * Real.exp ((z + h) * n - (n : ℝ) ^ 2 / A) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [mul_div_assoc', hmul]
    ring
  rw [hrew, tsum_mul_left]
  ring

/-- Differentiating `∑' n : ℤ, n^k * dgUnrestWeight A z n` term-by-term with respect to `z`. -/
theorem hasDerivAt_dgUnrestMoment {A : ℝ} (hA : 0 < A) (k : ℕ) (z : ℝ) :
    HasDerivAt (fun u => ∑' n : ℤ, (n : ℝ) ^ k * dgUnrestWeight A u n)
      (∑' n : ℤ, (n : ℝ) ^ (k + 1) * dgUnrestWeight A z n) z := by
  let M : ℝ := |z| + 1
  let u : ℤ → ℝ := fun n =>
    ((k + 1).factorial : ℝ) * Real.exp (A * (M + 2) ^ 2 / 4) * Real.exp (-|(n : ℝ)|)
  have hu : Summable u := summable_exp_neg_abs_int.mul_left _
  have hg : ∀ n : ℤ, ∀ y ∈ Ioo (z - 1) (z + 1),
      HasDerivAt (fun w => (n : ℝ) ^ k * dgUnrestWeight A w n)
        ((n : ℝ) ^ (k + 1) * dgUnrestWeight A y n) y := by
    intro n y _
    have hlin : HasDerivAt (fun w : ℝ => w * (n : ℝ) - (n : ℝ) ^ 2 / A) (n : ℝ) y := by
      have h1 : HasDerivAt (fun w : ℝ => w * (n : ℝ)) (1 * (n : ℝ)) y :=
        (hasDerivAt_id y).mul_const (n : ℝ)
      have h2 := h1.fun_sub (hasDerivAt_const y ((n : ℝ) ^ 2 / A))
      simpa using h2
    have hexp : HasDerivAt (fun w => dgUnrestWeight A w n) ((n : ℝ) * dgUnrestWeight A y n) y := by
      have h := (Real.hasDerivAt_exp (y * n - (n : ℝ) ^ 2 / A)).comp y hlin
      change HasDerivAt (fun w => dgUnrestWeight A w n) (dgUnrestWeight A y n * (n : ℝ)) y at h
      simpa [mul_comm] using h
    convert hexp.const_mul ((n : ℝ) ^ k) using 1
    rw [pow_succ]; ring
  have hg' : ∀ n : ℤ, ∀ y ∈ Ioo (z - 1) (z + 1),
      ‖(n : ℝ) ^ (k + 1) * dgUnrestWeight A y n‖ ≤ u n := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (dgUnrestWeight_pos A y n)]
    have hyM : |y| ≤ M := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2, le_abs_self z, neg_le_abs z]
    exact pow_abs_mul_exp_quadratic_le_int hA hyM (k + 1) n
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    ⟨by linarith, by linarith⟩ (summable_pow_mul_dgUnrestWeight hA z k) ⟨by linarith, by linarith⟩

theorem hasDerivAt_dgUnrestZ {A : ℝ} (hA : 0 < A) (z : ℝ) :
    HasDerivAt (dgUnrestZ A) (dgUnrestM1 A z) z := by
  have h := hasDerivAt_dgUnrestMoment hA 0 z
  unfold dgUnrestZ dgUnrestM1
  simpa only [pow_zero, one_mul, zero_add, pow_one] using h

theorem hasDerivAt_dgUnrestM1 {A : ℝ} (hA : 0 < A) (z : ℝ) :
    HasDerivAt (dgUnrestM1 A) (dgUnrestM2 A z) z := by
  have h := hasDerivAt_dgUnrestMoment hA 1 z
  unfold dgUnrestM1 dgUnrestM2
  simpa only [pow_one] using h

theorem hasDerivAt_log_dgUnrestZ {A : ℝ} (hA : 0 < A) (z : ℝ) :
    HasDerivAt (fun u => Real.log (dgUnrestZ A u)) (dgUnrestMean A z) z := by
  have h := (Real.hasDerivAt_log (dgUnrestZ_pos hA z).ne').comp z (hasDerivAt_dgUnrestZ hA z)
  change HasDerivAt (fun u => Real.log (dgUnrestZ A u)) ((dgUnrestZ A z)⁻¹ * dgUnrestM1 A z) z at h
  convert h using 1
  unfold dgUnrestMean; ring

theorem hasDerivAt_dgUnrestMean {A : ℝ} (hA : 0 < A) (z : ℝ) :
    HasDerivAt (dgUnrestMean A) (dgUnrestVar A z) z := by
  have hZ := hasDerivAt_dgUnrestZ hA z
  have hM1 := hasDerivAt_dgUnrestM1 hA z
  have hZne : dgUnrestZ A z ≠ 0 := (dgUnrestZ_pos hA z).ne'
  have hq := hM1.fun_div hZ hZne
  change HasDerivAt (fun u => dgUnrestM1 A u / dgUnrestZ A u) (dgUnrestVar A z) z
  convert hq using 1
  unfold dgUnrestVar dgUnrestMean
  field_simp [hZne]

/-- Exact Poisson summation identity for `dgUnrestZ` via `Complex.tsum_exp_neg_quadratic`. -/
theorem dgUnrestZ_eq_theta {A : ℝ} (hA : 0 < A) (z : ℝ) :
    dgUnrestZ A z = Real.sqrt (Real.pi * A) * Real.exp (A * z ^ 2 / 4) * dgTheta A z := by
  set a : ℝ := 1 / (Real.pi * A)
  set b : ℝ := z / (2 * Real.pi)
  have ha_pos : 0 < a := by positivity
  have ha_re : 0 < ((a : ℂ)).re := by simpa using ha_pos
  have hpois := Complex.tsum_exp_neg_quadratic ha_re (b : ℂ)
  -- Identify LHS as ↑(dgUnrestZ A z)
  have hlhs : (∑' n : ℤ, Complex.exp (-↑Real.pi * (a : ℂ) * (n : ℂ) ^ 2 +
        2 * ↑Real.pi * (b : ℂ) * (n : ℂ))) = (dgUnrestZ A z : ℂ) := by
    rw [dgUnrestZ, Complex.ofReal_tsum]
    congr 1; funext n
    rw [dgUnrestWeight, Complex.ofReal_exp]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    simp only [a, b, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_intCast]
    field_simp [hpi, hAc]
    ring
  -- Identify prefactor 1 / (a : ℂ)^(1/2) = ↑(Real.sqrt (Real.pi * A))
  have hpre : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi * A) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    rw [← Complex.ofReal_cpow ha_pos.le, ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt a = 1 / Real.sqrt (Real.pi * A) := by
      simp only [a, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    rw [hsq, one_div_one_div]
  -- Expand each summand on RHS and take real parts
  have hrhs_term : ∀ n : ℤ,
      Complex.exp (-↑Real.pi / (a : ℂ) * ((n : ℂ) + Complex.I * (b : ℂ)) ^ 2) =
        ((Real.exp (A * z ^ 2 / 4) : ℂ) *
          Complex.exp (((-Real.pi ^ 2 * A * (n : ℝ) ^ 2 : ℝ) : ℂ) +
            (-(Real.pi * A * z * (n : ℝ)) : ℝ) * Complex.I)) := by
    intro n
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    simp only [a, b, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_intCast]
    field_simp [hpi, hAc]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hre_summand : ∀ n : ℤ,
      (Complex.exp (((-Real.pi ^ 2 * A * (n : ℝ) ^ 2 : ℝ) : ℂ) +
        (-(Real.pi * A * z * (n : ℝ)) : ℝ) * Complex.I)).re =
        Real.exp (-Real.pi ^ 2 * A * (n : ℝ) ^ 2) * Real.cos (Real.pi * A * z * (n : ℝ)) := by
    intro n
    set α : ℝ := -Real.pi ^ 2 * A * (n : ℝ) ^ 2
    set θ : ℝ := -(Real.pi * A * z * (n : ℝ))
    rw [Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_mul_I, Complex.add_re, Complex.mul_re,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, zero_mul, add_zero]
    dsimp [θ]
    rw [Real.cos_neg]
  have hsum_c : Summable (fun n : ℤ =>
      Complex.exp (((-Real.pi ^ 2 * A * (n : ℝ) ^ 2 : ℝ) : ℂ) +
        (-(Real.pi * A * z * (n : ℝ)) : ℝ) * Complex.I)) := by
    have hdom : Summable (fun n : ℤ => Real.exp (-Real.pi ^ 2 * A * |(n : ℝ)|)) := by
      have hα : 0 < Real.pi ^ 2 * A := by positivity
      have hgeom : Summable (fun k : ℕ => Real.exp (-Real.pi ^ 2 * A * (k : ℝ))) := by
        have hrew : (fun k : ℕ => Real.exp (-Real.pi ^ 2 * A * (k : ℝ))) =
            fun k : ℕ => (Real.exp (-Real.pi ^ 2 * A)) ^ k := by
          funext k; rw [← Real.exp_natCast_mul]; congr 1; ring
        rw [hrew]
        exact summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith))
      rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · convert hgeom using 1; funext k; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
      · convert hgeom using 1; funext k; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    refine Summable.of_norm_bounded hdom (fun n => ?_)
    rw [Complex.norm_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    apply Real.exp_le_exp.mpr
    have hle : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        rw [← sq_abs]; nlinarith
    have hα : 0 ≤ Real.pi ^ 2 * A := by positivity
    nlinarith
  rw [hlhs, hpre] at hpois
  have hrhs_rew : ∑' n : ℤ, Complex.exp (-↑Real.pi / (a : ℂ) * ((n : ℂ) + Complex.I * (b : ℂ)) ^ 2) =
      (Real.exp (A * z ^ 2 / 4) : ℂ) *
        ∑' n : ℤ, Complex.exp (((-Real.pi ^ 2 * A * (n : ℝ) ^ 2 : ℝ) : ℂ) +
          (-(Real.pi * A * z * (n : ℝ)) : ℝ) * Complex.I) := by
    rw [← tsum_mul_left]
    congr 1; funext n; exact hrhs_term n
  rw [hrhs_rew] at hpois
  have hre := congrArg Complex.re hpois
  simp only [Complex.ofReal_re, ← mul_assoc, ← Complex.ofReal_mul] at hre
  rw [Complex.re_ofReal_mul] at hre
  rw [Complex.re_tsum hsum_c] at hre
  simpa only [dgTheta, hre_summand] using hre

/-! ### Uniform Poisson variance and sub-Gaussian MGF bounds for `A ≥ 2.86` -/

/-- Geometric decay helper: `∑_{m ∈ ℤ} |m|^k exp(-π^2 A m^2)` is summable. -/
lemma summable_theta_deriv_majorant {A : ℝ} (hA : 0 < A) (k : ℕ) :
    Summable (fun m : ℤ => (Real.pi * A * |(m : ℝ)|) ^ k *
      Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2)) := by
  have hrew : (fun m : ℤ => (Real.pi * A * |(m : ℝ)|) ^ k *
        Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2)) =
      fun m : ℤ => (Real.pi * A) ^ k *
        (|(m : ℝ)| ^ k * dgUnrestWeight (1 / (Real.pi ^ 2 * A)) 0 m) := by
    funext m
    unfold dgUnrestWeight
    rw [mul_pow, mul_assoc]
    congr 2
    congr 1
    field_simp [Real.pi_ne_zero, hA.ne']
    ring
  rw [hrew]
  exact (summable_pow_abs_mul_dgUnrestWeight (by positivity) 0 k).mul_left _

/-- First derivative of `dgTheta A` in `z`. -/
noncomputable def dgTheta' (A z : ℝ) : ℝ :=
  ∑' m : ℤ, -(Real.pi * A * (m : ℝ)) *
    Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) * Real.sin (Real.pi * A * z * m)

/-- Second derivative of `dgTheta A` in `z`. -/
noncomputable def dgTheta'' (A z : ℝ) : ℝ :=
  ∑' m : ℤ, -((Real.pi * A * (m : ℝ)) ^ 2) *
    Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) * Real.cos (Real.pi * A * z * m)

theorem hasDerivAt_dgTheta {A : ℝ} (hA : 0 < A) (z : ℝ) :
    HasDerivAt (dgTheta A) (dgTheta' A z) z := by
  have hu := summable_theta_deriv_majorant hA 1
  have hg : ∀ m : ℤ, ∀ y : ℝ,
      HasDerivAt (fun w => Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) * Real.cos (Real.pi * A * w * m))
        (-(Real.pi * A * (m : ℝ)) * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) *
          Real.sin (Real.pi * A * y * m)) y := by
    intro m y
    have hlin : HasDerivAt (fun w : ℝ => Real.pi * A * w * (m : ℝ)) (Real.pi * A * (m : ℝ)) y := by
      have h1 : HasDerivAt (fun w : ℝ => Real.pi * A * w) (Real.pi * A * 1) y :=
        (hasDerivAt_id y).const_mul (Real.pi * A)
      simpa using h1.mul_const (m : ℝ)
    have hcos := (Real.hasDerivAt_cos (Real.pi * A * y * m)).comp y hlin
    change HasDerivAt (fun w => Real.cos (Real.pi * A * w * m))
      (-Real.sin (Real.pi * A * y * m) * (Real.pi * A * (m : ℝ))) y at hcos
    convert hcos.const_mul (Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2)) using 1
    ring
  have hg' : ∀ m : ℤ, ∀ y : ℝ,
      ‖-(Real.pi * A * (m : ℝ)) * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) *
        Real.sin (Real.pi * A * y * m)‖ ≤
        (Real.pi * A * |(m : ℝ)|) ^ 1 * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) := by
    intro m y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_mul, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos hA, abs_of_pos (Real.exp_pos _), pow_one]
    have hsin : |Real.sin (Real.pi * A * y * m)| ≤ 1 := Real.abs_sin_le_one _
    have hnn : 0 ≤ Real.pi * A * |(m : ℝ)| * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) := by
      positivity
    nlinarith
  have hg0 : Summable (fun m : ℤ =>
      Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) * Real.cos (Real.pi * A * 0 * m)) := by
    refine Summable.of_norm_bounded (summable_theta_deriv_majorant hA 0) (fun m => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, one_mul]
    have hcos : |Real.cos (Real.pi * A * 0 * m)| ≤ 1 := Real.abs_cos_le_one _
    nlinarith [Real.exp_pos (-Real.pi ^ 2 * A * (m : ℝ) ^ 2)]
  exact hasDerivAt_tsum hu hg hg' hg0 z

theorem hasDerivAt_dgTheta' {A : ℝ} (hA : 0 < A) (z : ℝ) :
    HasDerivAt (dgTheta' A) (dgTheta'' A z) z := by
  have hu := summable_theta_deriv_majorant hA 2
  have hg : ∀ m : ℤ, ∀ y : ℝ,
      HasDerivAt (fun w => -(Real.pi * A * (m : ℝ)) *
          Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) * Real.sin (Real.pi * A * w * m))
        (-((Real.pi * A * (m : ℝ)) ^ 2) * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) *
          Real.cos (Real.pi * A * y * m)) y := by
    intro m y
    have hlin : HasDerivAt (fun w : ℝ => Real.pi * A * w * (m : ℝ)) (Real.pi * A * (m : ℝ)) y := by
      have h1 : HasDerivAt (fun w : ℝ => Real.pi * A * w) (Real.pi * A * 1) y :=
        (hasDerivAt_id y).const_mul (Real.pi * A)
      simpa using h1.mul_const (m : ℝ)
    have hsin := (Real.hasDerivAt_sin (Real.pi * A * y * m)).comp y hlin
    change HasDerivAt (fun w => Real.sin (Real.pi * A * w * m))
      (Real.cos (Real.pi * A * y * m) * (Real.pi * A * (m : ℝ))) y at hsin
    convert hsin.const_mul (-(Real.pi * A * (m : ℝ)) * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2)) using 1
    ring
  have hg' : ∀ m : ℤ, ∀ y : ℝ,
      ‖-((Real.pi * A * (m : ℝ)) ^ 2) * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) *
        Real.cos (Real.pi * A * y * m)‖ ≤
        (Real.pi * A * |(m : ℝ)|) ^ 2 * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) := by
    intro m y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_pow, abs_mul, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos hA, abs_of_pos (Real.exp_pos _)]
    have hcos : |Real.cos (Real.pi * A * y * m)| ≤ 1 := Real.abs_cos_le_one _
    have hnn : 0 ≤ (Real.pi * A * |(m : ℝ)|) ^ 2 * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) := by
      positivity
    nlinarith
  have hg0 : Summable (fun m : ℤ =>
      -(Real.pi * A * (m : ℝ)) * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) *
        Real.sin (Real.pi * A * 0 * m)) := by
    simp [summable_zero]
  exact hasDerivAt_tsum hu hg hg' hg0 z

/-- Exact Poisson variance decomposition: `Var^unrest = A/2 + (Θ'' Θ - (Θ')^2) / Θ^2`. -/
theorem dgUnrestVar_eq_theta {A : ℝ} (hA : 0 < A) (z : ℝ) :
    dgUnrestVar A z =
      A / 2 + (dgTheta'' A z * dgTheta A z - (dgTheta' A z) ^ 2) / (dgTheta A z) ^ 2 := by
  have hTheta_pos : 0 < dgTheta A z := by
    have hZ := dgUnrestZ_pos hA z
    rw [dgUnrestZ_eq_theta hA z] at hZ
    have hpre : 0 < Real.sqrt (Real.pi * A) * Real.exp (A * z ^ 2 / 4) := by positivity
    nlinarith
  -- Compute dgUnrestMean via log-derivative of dgUnrestZ_eq_theta
  have hlog_eq : (fun u => Real.log (dgUnrestZ A u)) =
      fun u => Real.log (Real.sqrt (Real.pi * A)) + A * u ^ 2 / 4 + Real.log (dgTheta A u) := by
    funext u
    have hTu : 0 < dgTheta A u := by
      have hZ := dgUnrestZ_pos hA u
      rw [dgUnrestZ_eq_theta hA u] at hZ
      have hpre : 0 < Real.sqrt (Real.pi * A) * Real.exp (A * u ^ 2 / 4) := by positivity
      nlinarith
    rw [dgUnrestZ_eq_theta hA u, Real.log_mul (by positivity) hTu.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hmean_eq : ∀ u : ℝ, dgUnrestMean A u = A * u / 2 + dgTheta' A u / dgTheta A u := by
    intro u
    have hTu : 0 < dgTheta A u := by
      have hZ := dgUnrestZ_pos hA u
      rw [dgUnrestZ_eq_theta hA u] at hZ
      have hpre : 0 < Real.sqrt (Real.pi * A) * Real.exp (A * u ^ 2 / 4) := by positivity
      nlinarith
    have d1 := hasDerivAt_log_dgUnrestZ hA u
    rw [hlog_eq] at d1
    have d2 : HasDerivAt
        (fun w => Real.log (Real.sqrt (Real.pi * A)) + A * w ^ 2 / 4 + Real.log (dgTheta A w))
        (A * u / 2 + dgTheta' A u / dgTheta A u) u := by
      have dc : HasDerivAt (fun _ : ℝ => Real.log (Real.sqrt (Real.pi * A))) 0 u :=
        hasDerivAt_const u _
      have dq : HasDerivAt (fun w : ℝ => A * w ^ 2 / 4) (A * (2 * u ^ (2 - 1)) / 4) u :=
        ((hasDerivAt_pow 2 u).const_mul A).div_const 4
      have dl : HasDerivAt (fun w => Real.log (dgTheta A w)) ((dgTheta A u)⁻¹ * dgTheta' A u) u :=
        (Real.hasDerivAt_log hTu.ne').comp u (hasDerivAt_dgTheta hA u)
      convert (dc.fun_add dq).fun_add dl using 1
      ring
    exact d1.unique d2
  have dM1 := hasDerivAt_dgUnrestMean hA z
  have dM2 : HasDerivAt (fun u => A * u / 2 + dgTheta' A u / dgTheta A u)
      (A / 2 + (dgTheta'' A z * dgTheta A z - (dgTheta' A z) ^ 2) / (dgTheta A z) ^ 2) z := by
    have dl : HasDerivAt (fun u : ℝ => A * u / 2) (A * 1 / 2) z :=
      ((hasDerivAt_id z).const_mul A).div_const 2
    have dq := (hasDerivAt_dgTheta' hA z).fun_div (hasDerivAt_dgTheta hA z) hTheta_pos.ne'
    convert dl.fun_add dq using 1
    ring
  have hfun : dgUnrestMean A = fun u => A * u / 2 + dgTheta' A u / dgTheta A u :=
    funext hmean_eq
  rw [hfun] at dM1
  exact dM1.unique dM2

/-- Uniform Poisson variance upper bound: `Var^unrest(A, z) ≤ 1.001 (A / 2)` for all `A ≥ 2.86`. -/
theorem dgUnrestVar_le {A : ℝ} (hA : 2.86 ≤ A) (z : ℝ) :
    dgUnrestVar A z ≤ 1.001 * (A / 2) := by
  have hApos : 0 < A := by linarith
  set u : ℝ := Real.pi ^ 2 * A
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hu25 : (25 : ℝ) < u := by
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    nlinarith
  set w : ℝ := Real.exp (-u)
  have hw_pos : 0 < w := Real.exp_pos _
  -- Show w < 10^(-10) via exp 1 > 2.7 ⇒ exp 5 > 100 ⇒ exp 25 > 10^10
  have he5 : (100 : ℝ) < Real.exp 5 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h5 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have heq : Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
    have hnum : (100 : ℝ) < (2.7 : ℝ) ^ 5 := by norm_num
    linarith
  have hw_lt : w < (1 : ℝ) / 10 ^ 10 := by
    have h25 : (100 : ℝ) ^ 5 < Real.exp 25 := by
      have h1 : (100 : ℝ) ^ 5 < (Real.exp 5) ^ 5 := pow_lt_pow_left₀ he5 (by norm_num) (by norm_num)
      have heq : Real.exp (25 : ℝ) = (Real.exp 5) ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
      linarith
    have hmono : Real.exp 25 < Real.exp u := Real.exp_lt_exp.mpr hu25
    rw [show w = (Real.exp u)⁻¹ by rw [← Real.exp_neg]]
    rw [one_div]
    exact inv_strictAnti₀ (by positivity) (by linarith : (10 : ℝ) ^ 10 < Real.exp u)
  -- Bound u^2 * w ≤ 8 * exp(-u/2) < 8 / 10^5
  have hu2w : u ^ 2 * w < (8 : ℝ) / 10 ^ 5 := by
    have hhalf : (12.5 : ℝ) < u / 2 := by linarith
    have hexp_half : (10 : ℝ) ^ 5 < Real.exp (u / 2) := by
      have h1 : (100 : ℝ) ^ 2 * (10 : ℝ) = (10 : ℝ) ^ 5 := by norm_num
      have h10 : (100 : ℝ) ^ 2 < Real.exp 10 := by
        have hp : (100 : ℝ) ^ 2 < (Real.exp 5) ^ 2 := pow_lt_pow_left₀ he5 (by norm_num) (by norm_num)
        have heq : Real.exp (10 : ℝ) = (Real.exp 5) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        linarith
      have he25 : (10 : ℝ) < Real.exp 2.5 := by
        have h := taylor4_le_exp (x := (2.5 : ℝ)) (by norm_num)
        linarith
      have h125 : Real.exp (12.5 : ℝ) = Real.exp 10 * Real.exp 2.5 := by
        rw [← Real.exp_add]; norm_num
      have hmono : Real.exp 12.5 < Real.exp (u / 2) := Real.exp_lt_exp.mpr hhalf
      nlinarith
    have hquad : (u / 2) ^ 2 / 2 ≤ Real.exp (u / 2) := by
      have h := taylor4_le_exp (x := u / 2) (by linarith)
      have h3 : 0 ≤ (u / 2) ^ 3 / 6 := by positivity
      have h4 : 0 ≤ (u / 2) ^ 4 / 24 := by positivity
      linarith
    have hsplit : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod : (u ^ 2 / 8) * (10 : ℝ) ^ 5 < Real.exp u := by
      rw [hsplit]
      have h1 : (u ^ 2 / 8) = (u / 2) ^ 2 / 2 := by ring
      rw [h1]
      exact mul_lt_mul_of_pos_left hexp_half (by positivity) |>.trans_le
        (mul_le_mul_of_nonneg_right hquad (Real.exp_pos _).le)
    have hinv : u ^ 2 * w = u ^ 2 / Real.exp u := by
      rw [show w = (Real.exp u)⁻¹ by rw [← Real.exp_neg], div_eq_mul_inv]
    rw [hinv, div_lt_div_iff₀ (Real.exp_pos u) (by positivity)]
    linarith
  -- Step 1: Lower bound dgTheta A z ≥ 0.99
  have hTheta_ge : (0.99 : ℝ) ≤ dgTheta A z := by
    -- Split ℤ sum into m = 0 and m ≠ 0: ∑_{m ∈ ℤ} f m = f 0 + ∑_{k ≥ 1} (f k + f (-k))
    have hsum_abs : Summable (fun m : ℤ => Real.exp (-u * (m : ℝ) ^ 2)) := by
      simpa [u] using summable_theta_deriv_majorant hApos 0
    have hsum_th : Summable (fun m : ℤ => Real.exp (-u * (m : ℝ) ^ 2) * Real.cos (Real.pi * A * z * m)) := by
      refine Summable.of_norm_bounded hsum_abs (fun m => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.abs_cos_le_one (Real.pi * A * z * m), Real.exp_pos (-u * (m : ℝ) ^ 2)]
    -- Tail sum over k : ℕ, k ≥ 1 of w^(k^2) ≤ w / (1 - w)
    have hgeom : Summable (fun k : ℕ => w ^ (k + 1)) :=
      (summable_geometric_of_lt_one hw_pos.le (by linarith)).comp_injective (add_left_injective 1)
    have hgeom_val : ∑' k : ℕ, w ^ (k + 1) = w / (1 - w) := by
      have h1 : (fun k : ℕ => w ^ (k + 1)) = fun k : ℕ => w * w ^ k := by
        funext k; rw [pow_succ']
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hw_pos.le (by linarith), div_eq_mul_inv]
    have htail_le : ∀ k : ℕ,
        Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ w ^ (k + 1) := by
      intro k
      rw [show w ^ (k + 1) = Real.exp (-u * ((k + 1 : ℕ) : ℝ)) by
        rw [show w = Real.exp (-u) from rfl, ← Real.exp_natCast_mul]; congr 1; ring]
      apply Real.exp_le_exp.mpr
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      have hsq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hu_pos : 0 < u := by linarith
      nlinarith
    have hsplit_int : dgTheta A z =
        1 + ∑' k : ℕ, (Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2) * Real.cos (Real.pi * A * z * (k + 1 : ℕ)) +
          Real.exp (-u * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2) * Real.cos (Real.pi * A * z * (-((k : ℤ) + 1) : ℤ))) := by
      unfold dgTheta
      have hrew : (fun m : ℤ => Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) * Real.cos (Real.pi * A * z * m)) =
          fun m : ℤ => Real.exp (-u * (m : ℝ) ^ 2) * Real.cos (Real.pi * A * z * m) := by
        funext m; simp [u]
      rw [hrew, tsum_int_split hsum_th]
      have hpos_sum : Summable (fun n : ℕ => Real.exp (-u * (n : ℝ) ^ 2) * Real.cos (Real.pi * A * z * n)) := by
        have h := hsum_th.comp_injective Int.ofNat_injective
        simpa only [Function.comp_def, Int.ofNat_eq_natCast, Int.cast_natCast] using h
      have hpos_split := hpos_sum.tsum_eq_zero_add
      have h0 : Real.exp (-u * ((0 : ℕ) : ℝ) ^ 2) * Real.cos (Real.pi * A * z * (0 : ℕ)) = 1 := by
        simp
      have hs1 : Summable (fun k : ℕ => Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2) *
          Real.cos (Real.pi * A * z * (k + 1 : ℕ))) :=
        hpos_sum.comp_injective (add_left_injective 1)
      have hs2 : Summable (fun k : ℕ => Real.exp (-u * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2) *
          Real.cos (Real.pi * A * z * (-((k : ℤ) + 1) : ℤ))) :=
        hsum_th.comp_injective neg_succ_injective
      simp only [Int.cast_natCast]
      rw [hpos_split, h0, Summable.tsum_add hs1 hs2, add_assoc]
    rw [hsplit_int]
    have hsum_pair_ge : -(2 * (w / (1 - w))) ≤
        ∑' k : ℕ, (Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2) * Real.cos (Real.pi * A * z * (k + 1 : ℕ)) +
          Real.exp (-u * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2) * Real.cos (Real.pi * A * z * (-((k : ℤ) + 1) : ℤ))) := by
      have hpos_sum : Summable (fun n : ℕ => Real.exp (-u * (n : ℝ) ^ 2) * Real.cos (Real.pi * A * z * n)) := by
        have h := hsum_th.comp_injective Int.ofNat_injective
        simpa only [Function.comp_def, Int.ofNat_eq_natCast, Int.cast_natCast] using h
      have hhs1 : Summable (fun k : ℕ => Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2) *
          Real.cos (Real.pi * A * z * (k + 1 : ℕ)) +
          Real.exp (-u * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2) * Real.cos (Real.pi * A * z * (-((k : ℤ) + 1) : ℤ))) := by
        have hs1 := hpos_sum.comp_injective (add_left_injective 1)
        have hs2 : Summable (fun k : ℕ => Real.exp (-u * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2) *
            Real.cos (Real.pi * A * z * (-((k : ℤ) + 1) : ℤ))) :=
          hsum_th.comp_injective neg_succ_injective
        exact hs1.add hs2
      rw [← hgeom_val, ← tsum_mul_left, ← tsum_neg]
      refine Summable.tsum_le_tsum (fun k => ?_) (hgeom.mul_left 2).neg hhs1
      have h1 : -(w ^ (k + 1)) ≤ Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2) * Real.cos (Real.pi * A * z * (k + 1 : ℕ)) := by
        have hc := neg_le_of_abs_le (Real.abs_cos_le_one (Real.pi * A * z * (k + 1 : ℕ)))
        nlinarith [htail_le k, Real.exp_pos (-u * ((k + 1 : ℕ) : ℝ) ^ 2)]
      have h2 : -(w ^ (k + 1)) ≤ Real.exp (-u * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2) * Real.cos (Real.pi * A * z * (-((k : ℤ) + 1) : ℤ)) := by
        have hc := neg_le_of_abs_le (Real.abs_cos_le_one (Real.pi * A * z * (-((k : ℤ) + 1) : ℤ)))
        have hsq : ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
        rw [hsq]
        nlinarith [htail_le k, Real.exp_pos (-u * ((k + 1 : ℕ) : ℝ) ^ 2)]
      linarith
    have hfrac : 2 * (w / (1 - w)) < 0.01 := by
      have h1w : (0.99 : ℝ) < 1 - w := by linarith
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      linarith
    linarith
  -- Step 2: Upper bound dgTheta'' A z ≤ 0.001 * (A / 2) * 0.99
  have hTheta''_le : dgTheta'' A z ≤ 0.001 * (A / 2) * 0.99 := by
    have hsum_maj := summable_theta_deriv_majorant hApos 2
    have hsum_th2 : Summable (fun m : ℤ =>
        -((Real.pi * A * (m : ℝ)) ^ 2) * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) *
          Real.cos (Real.pi * A * z * m)) := by
      refine Summable.of_norm_bounded hsum_maj (fun m => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_pow, abs_mul, abs_mul,
        abs_of_pos Real.pi_pos, abs_of_pos hApos, abs_of_pos (Real.exp_pos _)]
      have hnn : 0 ≤ (Real.pi * A * |(m : ℝ)|) ^ 2 * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) :=
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      nlinarith [Real.abs_cos_le_one (Real.pi * A * z * m)]
    have hle1 : dgTheta'' A z ≤
        ∑' m : ℤ, (Real.pi * A * |(m : ℝ)|) ^ 2 * Real.exp (-u * (m : ℝ) ^ 2) := by
      unfold dgTheta''
      refine Summable.tsum_le_tsum (fun m => ?_) hsum_th2 (by simpa [u] using hsum_maj)
      have h1 : -((Real.pi * A * (m : ℝ)) ^ 2) * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) *
          Real.cos (Real.pi * A * z * m) ≤
          |-((Real.pi * A * (m : ℝ)) ^ 2) * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) *
            Real.cos (Real.pi * A * z * m)| := le_abs_self _
      have h2 : |-((Real.pi * A * (m : ℝ)) ^ 2) * Real.exp (-Real.pi ^ 2 * A * (m : ℝ) ^ 2) *
          Real.cos (Real.pi * A * z * m)| ≤
          (Real.pi * A * |(m : ℝ)|) ^ 2 * Real.exp (-u * (m : ℝ) ^ 2) := by
        rw [abs_mul, abs_mul, abs_neg, abs_pow, abs_mul, abs_mul,
          abs_of_pos Real.pi_pos, abs_of_pos hApos, abs_of_pos (Real.exp_pos _)]
        have hu_eq : -Real.pi ^ 2 * A * (m : ℝ) ^ 2 = -u * (m : ℝ) ^ 2 := by simp [u]
        rw [hu_eq]
        have hnn : 0 ≤ (Real.pi * A * |(m : ℝ)|) ^ 2 * Real.exp (-u * (m : ℝ) ^ 2) :=
          mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        nlinarith [Real.abs_cos_le_one (Real.pi * A * z * m)]
      linarith
    -- Now bound ∑' m : ℤ, (π A |m|)^2 exp(-u m^2) ≤ 2 (π A)^2 * ∑_{k ≥ 1} (4 w)^k
    have h4w_lt : 4 * w < 1 := by linarith
    have hgeom4 : Summable (fun k : ℕ => (4 * w) ^ (k + 1)) :=
      (summable_geometric_of_lt_one (by positivity) h4w_lt).comp_injective (add_left_injective 1)
    have hgeom4_val : ∑' k : ℕ, (4 * w) ^ (k + 1) = (4 * w) / (1 - 4 * w) := by
      have h1 : (fun k : ℕ => (4 * w) ^ (k + 1)) = fun k : ℕ => (4 * w) * (4 * w) ^ k := by
        funext k; rw [pow_succ']
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h4w_lt, div_eq_mul_inv]
    have hsq_le_pow4 : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ (k + 1) := by
      intro k
      induction k with
      | zero => norm_num
      | succ n ih =>
        have h1 : ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have h2 : (4 : ℝ) ^ (n + 2) = 4 * (4 : ℝ) ^ (n + 1) := by rw [pow_succ']
        linarith
    have hmaj_split : ∑' m : ℤ, (Real.pi * A * |(m : ℝ)|) ^ 2 * Real.exp (-u * (m : ℝ) ^ 2) ≤
        2 * (Real.pi * A) ^ 2 * ((4 * w) / (1 - 4 * w)) := by
      have hsm : Summable (fun m : ℤ => (Real.pi * A * |(m : ℝ)|) ^ 2 * Real.exp (-u * (m : ℝ) ^ 2)) := by
        simpa [u] using hsum_maj
      have hsm_nat : Summable (fun n : ℕ => (Real.pi * A * |(n : ℝ)|) ^ 2 * Real.exp (-u * (n : ℝ) ^ 2)) := by
        have h := hsm.comp_injective Int.ofNat_injective
        simpa only [Function.comp_def, Int.ofNat_eq_natCast, Int.cast_natCast] using h
      rw [tsum_int_split hsm]
      simp only [Int.cast_natCast]
      have hpos_sp := hsm_nat.tsum_eq_zero_add
      have h0 : (Real.pi * A * |((0 : ℕ) : ℝ)|) ^ 2 * Real.exp (-u * ((0 : ℕ) : ℝ) ^ 2) = 0 := by simp
      rw [hpos_sp, h0, zero_add]
      have hsym : ∀ k : ℕ,
          (Real.pi * A * |((-((k : ℤ) + 1) : ℤ) : ℝ)|) ^ 2 * Real.exp (-u * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2) =
          (Real.pi * A * |((k + 1 : ℕ) : ℝ)|) ^ 2 * Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2) := by
        intro k
        have h1 : ((-((k : ℤ) + 1) : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h1, abs_neg, neg_sq]
      simp_rw [hsym]
      have hbound_k : ∑' k : ℕ, (Real.pi * A * |((k + 1 : ℕ) : ℝ)|) ^ 2 * Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
          (Real.pi * A) ^ 2 * ((4 * w) / (1 - 4 * w)) := by
        rw [← hgeom4_val, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k => ?_)
          (hsm_nat.comp_injective (add_left_injective 1))
          (hgeom4.mul_left _)
        rw [abs_of_nonneg (Nat.cast_nonneg _), mul_pow, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hexp_le : Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ w ^ (k + 1) := by
          rw [show w ^ (k + 1) = Real.exp (-u * ((k + 1 : ℕ) : ℝ)) by
            rw [show w = Real.exp (-u) from rfl, ← Real.exp_natCast_mul]; congr 1; ring]
          apply Real.exp_le_exp.mpr
          have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
          have hsq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          have hu_pos : 0 < u := by linarith
          nlinarith
        calc
          ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2)
              ≤ (4 : ℝ) ^ (k + 1) * w ^ (k + 1) :=
                mul_le_mul (hsq_le_pow4 k) hexp_le (Real.exp_pos _).le (by positivity)
          _ = (4 * w) ^ (k + 1) := (mul_pow 4 w (k + 1)).symm
      linarith
    -- Now compare 2 (π A)^2 * (4 w / (1 - 4w)) ≤ 0.001 * (A / 2) * 0.99
    -- Notice (π A)^2 * w = (u^2 / π^2) * w ≤ (u^2 * w) / 9 < (8 / 10^5) / 9 < 10^(-5)
    -- And 2 * 4 / (1 - 4w) < 9, so LHS < 9 * 10^(-5) < 0.0001 < 0.001 * (2.86 / 2) * 0.99 ≈ 0.00141!
    have hnum : 2 * (Real.pi * A) ^ 2 * ((4 * w) / (1 - 4 * w)) ≤ 0.001 * (A / 2) * 0.99 := by
      have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
      have hpiA : (Real.pi * A) ^ 2 * w = (u ^ 2 * w) / Real.pi ^ 2 := by
        simp only [u]; field_simp [Real.pi_ne_zero]
      have hpiA_lt : (Real.pi * A) ^ 2 * w < (8 : ℝ) / 10 ^ 5 / 9 := by
        rw [hpiA]
        calc
          (u ^ 2 * w) / Real.pi ^ 2 < ((8 : ℝ) / 10 ^ 5) / Real.pi ^ 2 :=
            div_lt_div_of_pos_right hu2w (by positivity)
          _ < ((8 : ℝ) / 10 ^ 5) / 9 :=
            div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi2
      have hden : (0.99 : ℝ) < 1 - 4 * w := by linarith
      have hrew : 2 * (Real.pi * A) ^ 2 * ((4 * w) / (1 - 4 * w)) =
          (8 * ((Real.pi * A) ^ 2 * w)) / (1 - 4 * w) := by ring
      rw [hrew]
      have hstep : (8 * ((Real.pi * A) ^ 2 * w)) / (1 - 4 * w) <
          (8 * ((8 : ℝ) / 10 ^ 5 / 9)) / 0.99 := by
        calc
          (8 * ((Real.pi * A) ^ 2 * w)) / (1 - 4 * w)
              < (8 * ((8 : ℝ) / 10 ^ 5 / 9)) / (1 - 4 * w) :=
                div_lt_div_of_pos_right (by linarith) (by linarith)
          _ < (8 * ((8 : ℝ) / 10 ^ 5 / 9)) / 0.99 :=
                div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
      have hcmp : (8 * ((8 : ℝ) / 10 ^ 5 / 9)) / 0.99 ≤ 0.001 * (2.86 / 2) * 0.99 := by norm_num
      linarith
    linarith
  -- Combine via dgUnrestVar_eq_theta
  rw [dgUnrestVar_eq_theta hApos z]
  have hTheta_pos : 0 < dgTheta A z := by linarith
  have hquot : (dgTheta'' A z * dgTheta A z - (dgTheta' A z) ^ 2) / (dgTheta A z) ^ 2 ≤
      0.001 * (A / 2) := by
    have h1 : dgTheta'' A z * dgTheta A z - (dgTheta' A z) ^ 2 ≤ dgTheta'' A z * dgTheta A z := by
      linarith [sq_nonneg (dgTheta' A z)]
    have h2 : (dgTheta'' A z * dgTheta A z - (dgTheta' A z) ^ 2) / (dgTheta A z) ^ 2 ≤
        dgTheta'' A z / dgTheta A z := by
      calc
        (dgTheta'' A z * dgTheta A z - (dgTheta' A z) ^ 2) / (dgTheta A z) ^ 2
            ≤ (dgTheta'' A z * dgTheta A z) / (dgTheta A z) ^ 2 :=
              div_le_div_of_nonneg_right h1 (by positivity)
        _ = dgTheta'' A z / dgTheta A z := by field_simp [hTheta_pos.ne']
    have h3 : dgTheta'' A z / dgTheta A z ≤ 0.001 * (A / 2) := by
      rw [div_le_iff₀ hTheta_pos]
      nlinarith
    linarith
  linarith

/-- Uniform sub-Gaussian MGF bound: `E[exp (h (J - μ))] ≤ exp (1.001 (A / 2) h^2 / 2)`
for all `A ≥ 2.86` and all `z, h : ℝ`. -/
theorem dgUnrestMGF_le {A : ℝ} (hA : 2.86 ≤ A) (z h : ℝ) :
    dgUnrestMGF A z h ≤ Real.exp (1.001 * (A / 2) * h ^ 2 / 2) := by
  have hApos : 0 < A := by linarith
  set C : ℝ := 1.001 * (A / 2)
  let g : ℝ → ℝ := fun t =>
    C * t ^ 2 / 2 - (Real.log (dgUnrestZ A (z + t)) - Real.log (dgUnrestZ A z) -
      t * dgUnrestMean A z)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (C * t - (dgUnrestMean A (z + t) - dgUnrestMean A z)) t := by
    intro t
    have d1 : HasDerivAt (fun w : ℝ => C * w ^ 2 / 2) (C * (2 * t ^ (2 - 1)) / 2) t :=
      ((hasDerivAt_pow 2 t).const_mul C).div_const 2
    have dshift : HasDerivAt (fun w : ℝ => z + w) 1 t := by
      simpa using (hasDerivAt_const t z).fun_add (hasDerivAt_id t)
    have d2 : HasDerivAt (fun w => Real.log (dgUnrestZ A (z + w))) (dgUnrestMean A (z + t)) t := by
      have hc := (hasDerivAt_log_dgUnrestZ hApos (z + t)).comp t dshift
      simpa [Function.comp_def] using hc
    have d3 : HasDerivAt (fun _ : ℝ => Real.log (dgUnrestZ A z)) 0 t := hasDerivAt_const t _
    have d4 : HasDerivAt (fun w : ℝ => w * dgUnrestMean A z) (1 * dgUnrestMean A z) t :=
      (hasDerivAt_id t).mul_const _
    convert d1.fun_sub ((d2.fun_sub d3).fun_sub d4) using 1
    ring
  have haux_deriv : ∀ t : ℝ,
      HasDerivAt (fun w => C * w - (dgUnrestMean A (z + w) - dgUnrestMean A z))
        (C - dgUnrestVar A (z + t)) t := by
    intro t
    have d1 : HasDerivAt (fun w : ℝ => C * w) (C * 1) t := (hasDerivAt_id t).const_mul C
    have dshift : HasDerivAt (fun w : ℝ => z + w) 1 t := by
      simpa using (hasDerivAt_const t z).fun_add (hasDerivAt_id t)
    have d2 : HasDerivAt (fun w => dgUnrestMean A (z + w)) (dgUnrestVar A (z + t)) t := by
      have hc := (hasDerivAt_dgUnrestMean hApos (z + t)).comp t dshift
      simpa [Function.comp_def] using hc
    have d3 : HasDerivAt (fun _ : ℝ => dgUnrestMean A z) 0 t := hasDerivAt_const t _
    convert d1.fun_sub (d2.fun_sub d3) using 1
    ring
  have haux_mono : Monotone (fun w => C * w - (dgUnrestMean A (z + w) - dgUnrestMean A z)) :=
    monotone_of_deriv_nonneg (fun t => (haux_deriv t).differentiableAt) fun t => by
      rw [(haux_deriv t).deriv]
      have hv := dgUnrestVar_le hA (z + t)
      dsimp [C]
      linarith
  have hg_nn : 0 ≤ g h := by
    have hg0 : g 0 = 0 := by simp [g]
    rcases le_or_gt 0 h with hh | hh
    · have hmono : MonotoneOn g (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hg_deriv t).deriv]
          have h0 := haux_mono ht.le
          simp only [mul_zero, add_zero, sub_self] at h0
          exact h0
      have hle := hmono le_rfl hh hh
      linarith
    · have hanti : AntitoneOn g (Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Iic] at ht
          rw [(hg_deriv t).deriv]
          have h0 := haux_mono ht.le
          simp only [mul_zero, add_zero, sub_self] at h0
          exact h0
      have hle := hanti hh.le le_rfl hh.le
      linarith
  rw [dgUnrestMGF_eq_ratio A z h]
  have hlog_le : Real.log (Real.exp (-h * dgUnrestMean A z) *
      (dgUnrestZ A (z + h) / dgUnrestZ A z)) ≤ C * h ^ 2 / 2 := by
    rw [Real.log_mul (Real.exp_pos _).ne' (div_pos (dgUnrestZ_pos hApos _) (dgUnrestZ_pos hApos _)).ne',
      Real.log_exp, Real.log_div (dgUnrestZ_pos hApos _).ne' (dgUnrestZ_pos hApos _).ne']
    dsimp [g] at hg_nn
    linarith
  have hpos : 0 < Real.exp (-h * dgUnrestMean A z) * (dgUnrestZ A (z + h) / dgUnrestZ A z) :=
    mul_pos (Real.exp_pos _) (div_pos (dgUnrestZ_pos hApos _) (dgUnrestZ_pos hApos _))
  exact (Real.log_le_iff_le_exp hpos).mp hlog_le

/-- Conditioning on `j ≥ 0` strictly increases the mean: `dgUnrestMean A z < dgMean A z`. -/
theorem dgUnrestMean_lt_dgMean {A : ℝ} (hA : 0 < A) (z : ℝ) :
    dgUnrestMean A z < dgMean A z := by
  have hZpos := dgZ_pos hA z
  have hUZpos := dgUnrestZ_pos hA z
  -- Split Z^unrest = Z_pos + Z_neg, M1^unrest = M1_pos + M1_neg with Z_neg > 0 and M1_neg < 0
  set Z_neg : ℝ := ∑' k : ℕ, dgUnrestWeight A z (-((k : ℤ) + 1))
  set M1_neg : ℝ := ∑' k : ℕ, ((-((k : ℤ) + 1) : ℤ) : ℝ) * dgUnrestWeight A z (-((k : ℤ) + 1))
  have hsumZ := summable_dgUnrestWeight hA z
  have hsumM := summable_mul_dgUnrestWeight hA z
  have hZ_split : dgUnrestZ A z = dgZ A z + Z_neg := by
    unfold dgUnrestZ dgZ
    rw [tsum_int_split hsumZ]
    dsimp [Z_neg]
    simp only [dgUnrestWeight, dgWeight, Int.cast_natCast]
  have hM_split : dgUnrestM1 A z = dgM1 A z + M1_neg := by
    unfold dgUnrestM1 dgM1
    rw [tsum_int_split hsumM]
    dsimp [M1_neg]
    simp only [dgUnrestWeight, dgWeight, Int.cast_natCast]
  have hZneg_pos : 0 < Z_neg := by
    have hs : Summable (fun k : ℕ => dgUnrestWeight A z (-((k : ℤ) + 1))) :=
      hsumZ.comp_injective neg_succ_injective
    have hle := hs.le_tsum (0 : ℕ) (fun k _ => (dgUnrestWeight_pos A z _).le)
    have h0 := dgUnrestWeight_pos A z (-(((0 : ℕ) : ℤ) + 1))
    change 0 < ∑' k : ℕ, dgUnrestWeight A z (-((k : ℤ) + 1))
    linarith
  have hMneg_neg : M1_neg < 0 := by
    have hs : Summable (fun k : ℕ => -(((-((k : ℤ) + 1) : ℤ) : ℝ) * dgUnrestWeight A z (-((k : ℤ) + 1)))) :=
      (hsumM.comp_injective neg_succ_injective).neg
    have hnn : ∀ k : ℕ, 0 ≤ -(((-((k : ℤ) + 1) : ℤ) : ℝ) * dgUnrestWeight A z (-((k : ℤ) + 1))) := by
      intro k
      have hk : ((-((k : ℤ) + 1) : ℤ) : ℝ) ≤ -1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [dgUnrestWeight_pos A z (-((k : ℤ) + 1))]
    have hle := hs.le_tsum (0 : ℕ) (fun k _ => hnn k)
    have h0 : 0 < -(((-(((0 : ℕ) : ℤ) + 1) : ℤ) : ℝ) * dgUnrestWeight A z (-(((0 : ℕ) : ℤ) + 1))) := by
      simp [dgUnrestWeight_pos]
    rw [tsum_neg] at hle
    change ∑' k : ℕ, ((-((k : ℤ) + 1) : ℤ) : ℝ) * dgUnrestWeight A z (-((k : ℤ) + 1)) < 0
    linarith
  have hM1_pos : 0 < dgM1 A z := by
    have hle := (summable_mul_dgWeight hA z).le_tsum (1 : ℕ)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (dgWeight_pos A z j).le)
    have h1 : 0 < ((1 : ℕ) : ℝ) * dgWeight A z 1 := by simp [dgWeight_pos]
    change 0 < ∑' j : ℕ, (j : ℝ) * dgWeight A z j
    linarith
  unfold dgUnrestMean dgMean
  rw [div_lt_div_iff₀ hUZpos hZpos, hZ_split, hM_split]
  nlinarith

/-- For any `A > 0, m > 0`, if `dgUnrestMean A z_u = m`, then `dgTilt A m < z_u`. -/
theorem dgTilt_lt_of_dgUnrestMean {A m z_u : ℝ} (hA : 0 < A) (hm : 0 < m)
    (hu : dgUnrestMean A z_u = m) :
    dgTilt A m < z_u := by
  by_contra h
  push Not at h
  have hle := (dgMean_strictMono_z hA).monotone h
  rw [dgMean_dgTilt hA hm] at hle
  have hlt := dgUnrestMean_lt_dgMean hA z_u
  linarith

/-! ### Section 3: Exact Discrete Single-Interval Convex-Ordering Theorem (§5.1) -/

/-- Secant-line domination for convex functions: if `φ : ℝ → ℝ` is convex on `univ`
and `a ≤ b`, there exists an affine function `L(x) = c x + d` with:
- `φ(x) ≤ L(x)` on `[a, b]`, and
- `L(x) ≤ φ(x)` outside `[a, b]` (for `x ≤ a` or `b ≤ x`). -/
theorem exists_secant_line_of_convex {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ c d : ℝ,
      (∀ x : ℝ, a ≤ x → x ≤ b → φ x ≤ c * x + d) ∧
      (∀ x : ℝ, x ≤ a ∨ b ≤ x → c * x + d ≤ φ x) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · -- Degenerate interval [a, a]: pick any subgradient c between left and right slopes at a
    have hbd : ∀ u < a, ∀ v > a, slope φ a u ≤ slope φ a v := by
      intro u hu v hv
      exact hφ.slope_mono (mem_univ a) ⟨mem_univ u, hu.ne⟩ ⟨mem_univ v, hv.ne'⟩ (hu.trans hv).le
    let S : Set ℝ := slope φ a '' Iio a
    have hSne : S.Nonempty := ⟨slope φ a (a - 1), a - 1, by show a - 1 < a; linarith, rfl⟩
    have hSbdd : BddAbove S := by
      refine ⟨slope φ a (a + 1), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact hbd u hu (a + 1) (by linarith)
    set c : ℝ := sSup S
    refine ⟨c, φ a - c * a, ?_, ?_⟩
    · intro x hxa hax
      have hx : x = a := le_antisymm hax hxa
      subst hx; linarith
    · intro x _
      rcases lt_trichotomy x a with hxa | rfl | hax
      · have hle : slope φ a x ≤ c := le_csSup hSbdd ⟨x, hxa, rfl⟩
        rw [slope_def_field] at hle
        have hneg : x - a < 0 := by linarith
        have hmul := mul_le_mul_of_nonpos_right hle hneg.le
        rw [div_mul_cancel₀ _ hneg.ne] at hmul
        linarith
      · linarith
      · have hle : c ≤ slope φ a x := by
          apply csSup_le hSne
          rintro _ ⟨u, hu, rfl⟩
          exact hbd u hu x hax
        rw [slope_def_field] at hle
        have hpos : 0 < x - a := by linarith
        have hmul := mul_le_mul_of_nonneg_right hle hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at hmul
        linarith
  · -- Nondegenerate interval [a, b]: exact secant line through (a, φ a) and (b, φ b)
    set c : ℝ := (φ b - φ a) / (b - a)
    set d : ℝ := φ a - c * a
    have hba : 0 < b - a := by linarith
    have hc_eq : c = slope φ a b := by rw [slope_def_field]
    have hLb : c * b + d = φ b := by
      dsimp [c, d]; field_simp [hba.ne']; ring
    refine ⟨c, d, ?_, ?_⟩
    · intro x hax hxb
      rcases eq_or_lt_of_le hax with rfl | hax'
      · dsimp [d]; linarith
      · have hle : slope φ a x ≤ slope φ a b :=
          hφ.slope_mono (mem_univ a) ⟨mem_univ x, hax'.ne'⟩ ⟨mem_univ b, hlt.ne'⟩ hxb
        rw [← hc_eq, slope_def_field] at hle
        have hpos : 0 < x - a := by linarith
        have hmul := mul_le_mul_of_nonneg_right hle hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at hmul
        dsimp [d]; linarith
    · intro x hx
      rcases hx with hxa | hbx
      · rcases eq_or_lt_of_le hxa with rfl | hxa'
        · dsimp [d]; linarith
        · have hle : slope φ a x ≤ slope φ a b :=
            hφ.slope_mono (mem_univ a) ⟨mem_univ x, hxa'.ne⟩ ⟨mem_univ b, hlt.ne'⟩ (hxa.trans hlt.le)
          rw [← hc_eq, slope_def_field] at hle
          have hneg : x - a < 0 := by linarith
          have hmul := mul_le_mul_of_nonpos_right hle hneg.le
          rw [div_mul_cancel₀ _ hneg.ne] at hmul
          dsimp [d]; linarith
      · rcases eq_or_lt_of_le hbx with rfl | hbx'
        · linarith
        · have hle : slope φ a b ≤ slope φ a x :=
            hφ.slope_mono (mem_univ a) ⟨mem_univ b, hlt.ne'⟩ ⟨mem_univ x, (hlt.trans hbx').ne'⟩ hbx
          rw [← hc_eq, slope_def_field] at hle
          have hpos : 0 < x - a := by linarith
          have hmul := mul_le_mul_of_nonneg_right hle hpos.le
          rw [div_mul_cancel₀ _ hpos.ne'] at hmul
          dsimp [d]; linarith

/-- **Exact Single-Interval Discrete Convex-Ordering Theorem (§5.1):**
If two probability distributions `p, q` on `ℤ` have the same mean and `{j | p j > q j}`
is contained in a single integer interval `[a, b]` on which `q j ≤ p j` while outside `[a, b]`
we have `p j ≤ q j`, then `E_p[φ] ≤ E_q[φ]` for EVERY convex function `φ : ℝ → ℝ`. -/
theorem convexOrder_of_single_interval
    {p q : ℤ → ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hp_sum : Summable p) (hq_sum : Summable q)
    (hp_one : ∑' j : ℤ, p j = 1) (hq_one : ∑' j : ℤ, q j = 1)
    (hp_m1 : Summable (fun j : ℤ => (j : ℝ) * p j))
    (hq_m1 : Summable (fun j : ℤ => (j : ℝ) * q j))
    (hmean : ∑' j : ℤ, (j : ℝ) * p j = ∑' j : ℤ, (j : ℝ) * q j)
    (hp_φ : Summable (fun j : ℤ => φ (j : ℝ) * p j))
    (hq_φ : Summable (fun j : ℤ => φ (j : ℝ) * q j))
    {a b : ℤ} (hab : a ≤ b)
    (hin : ∀ j : ℤ, a ≤ j → j ≤ b → q j ≤ p j)
    (hout : ∀ j : ℤ, j < a ∨ b < j → p j ≤ q j) :
    ∑' j : ℤ, φ (j : ℝ) * p j ≤ ∑' j : ℤ, φ (j : ℝ) * q j := by
  obtain ⟨c, d, hle_in, hge_out⟩ :=
    exists_secant_line_of_convex hφ (Int.cast_le (R := ℝ).mpr hab)
  -- For every j : ℤ, (φ j - (c j + d)) * (p j - q j) ≤ 0
  have hpoint : ∀ j : ℤ, (φ (j : ℝ) - (c * (j : ℝ) + d)) * (p j - q j) ≤ 0 := by
    intro j
    by_cases hmem : a ≤ j ∧ j ≤ b
    · have h1 : φ (j : ℝ) ≤ c * (j : ℝ) + d :=
        hle_in (j : ℝ) (Int.cast_le.mpr hmem.1) (Int.cast_le.mpr hmem.2)
      have h2 : q j ≤ p j := hin j hmem.1 hmem.2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · have hout_j : j < a ∨ b < j := by omega
      have h1 : c * (j : ℝ) + d ≤ φ (j : ℝ) := by
        rcases hout_j with h | h
        · exact hge_out (j : ℝ) (Or.inl (Int.cast_le.mpr h.le))
        · exact hge_out (j : ℝ) (Or.inr (Int.cast_le.mpr h.le))
      have h2 : p j ≤ q j := hout j hout_j
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hsum_diff : Summable (fun j : ℤ => (φ (j : ℝ) - (c * (j : ℝ) + d)) * (p j - q j)) := by
    have hrew : (fun j : ℤ => (φ (j : ℝ) - (c * (j : ℝ) + d)) * (p j - q j)) =
        fun j : ℤ => (φ (j : ℝ) * p j - φ (j : ℝ) * q j) -
          (c * ((j : ℝ) * p j - (j : ℝ) * q j) + d * (p j - q j)) := by
      funext j; ring
    rw [hrew]
    exact (hp_φ.sub hq_φ).sub (((hp_m1.sub hq_m1).mul_left c).add ((hp_sum.sub hq_sum).mul_left d))
  have htsum_nonpos : ∑' j : ℤ, (φ (j : ℝ) - (c * (j : ℝ) + d)) * (p j - q j) ≤ 0 :=
    tsum_nonpos hpoint
  have hrew_sum : ∑' j : ℤ, (φ (j : ℝ) - (c * (j : ℝ) + d)) * (p j - q j) =
      (∑' j : ℤ, φ (j : ℝ) * p j) - (∑' j : ℤ, φ (j : ℝ) * q j) := by
    have hrew : (fun j : ℤ => (φ (j : ℝ) - (c * (j : ℝ) + d)) * (p j - q j)) =
        fun j : ℤ => (φ (j : ℝ) * p j - φ (j : ℝ) * q j) -
          (c * ((j : ℝ) * p j - (j : ℝ) * q j) + d * (p j - q j)) := by
      funext j; ring
    rw [hrew,
      Summable.tsum_sub (hp_φ.sub hq_φ) (((hp_m1.sub hq_m1).mul_left c).add ((hp_sum.sub hq_sum).mul_left d)),
      Summable.tsum_sub hp_φ hq_φ,
      Summable.tsum_add ((hp_m1.sub hq_m1).mul_left c) ((hp_sum.sub hq_sum).mul_left d),
      tsum_mul_left, tsum_mul_left,
      Summable.tsum_sub hp_m1 hq_m1, Summable.tsum_sub hp_sum hq_sum,
      hmean, hp_one, hq_one]
    ring
  linarith

/-! ### Section 4: Application to `f^t` (§5.1: `f^t ≤_cx dgUnrest`) -/

/-- The §5.1 distribution `f^t` on `ℤ`: mass `t` at `0`, `(1 - t) P_{A, m'(t)}(j - 1)` on `j ≥ 1`,
and `0` on `j < 0`, where `m'(t) = (A - x) / (1 - t) - 1`. -/
noncomputable def ftProb (A x t : ℝ) (j : ℤ) : ℝ :=
  if j < 0 then 0
  else if j = 0 then t
  else (1 - t) * dgP A ((A - x) / (1 - t) - 1) (j.toNat - 1)

theorem ftProb_nonneg {A x t : ℝ} (hA : 0 < A) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : ℤ) :
    0 ≤ ftProb A x t j := by
  unfold ftProb
  split_ifs
  · exact le_rfl
  · exact ht0
  · exact mul_nonneg (by linarith) (dgProb_pos hA _ _).le

theorem ftProb_pos_shift {A x t : ℝ} (k : ℕ) :
    ftProb A x t ((k + 1 : ℕ) : ℤ) = (1 - t) * dgP A ((A - x) / (1 - t) - 1) k := by
  unfold ftProb
  have h1 : ¬ ((k + 1 : ℕ) : ℤ) < 0 := by omega
  have h2 : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  simp

theorem summable_ftProb {A x t : ℝ} (hA : 0 < A) : Summable (ftProb A x t) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · rw [← summable_nat_add_iff 1]
    have hrew : (fun k : ℕ => ftProb A x t ((k + 1 : ℕ) : ℤ)) =
        fun k : ℕ => (1 - t) * (dgWeight A (dgTilt A ((A - x) / (1 - t) - 1)) k /
          dgZ A (dgTilt A ((A - x) / (1 - t) - 1))) := by
      funext k; rw [ftProb_pos_shift]; rfl
    rw [hrew]
    exact ((summable_dgWeight hA _).div_const _).mul_left _
  · rw [← summable_nat_add_iff 1]
    have hzero : (fun k : ℕ => ftProb A x t (-((k + 1 : ℕ) : ℤ))) = fun _ => 0 := by
      funext k; unfold ftProb; have hlt : (-((k + 1 : ℕ) : ℤ)) < 0 := by omega
      simp only [hlt, ↓reduceIte]
    rw [hzero]; exact summable_zero

theorem tsum_ftProb {A x t : ℝ} (hA : 0 < A) : ∑' j : ℤ, ftProb A x t j = 1 := by
  have hs := summable_ftProb (x := x) (t := t) hA
  rw [tsum_int_split hs]
  have hneg : (fun k : ℕ => ftProb A x t (-((k : ℤ) + 1))) = fun _ => 0 := by
    funext k; unfold ftProb; have hlt : (-((k : ℤ) + 1)) < 0 := by omega
    simp only [hlt, ↓reduceIte]
  rw [hneg, tsum_zero, add_zero]
  have hnat : Summable (fun n : ℕ => ftProb A x t (n : ℤ)) :=
    hs.comp_injective Int.ofNat_injective
  rw [hnat.tsum_eq_zero_add]
  have h0 : ftProb A x t ((0 : ℕ) : ℤ) = t := by unfold ftProb; simp
  have hshift : (fun k : ℕ => ftProb A x t ((k + 1 : ℕ) : ℤ)) =
      fun k : ℕ => (1 - t) * dgP A ((A - x) / (1 - t) - 1) k := funext (ftProb_pos_shift)
  rw [h0, hshift, tsum_mul_left]
  unfold dgP
  rw [tsum_dgProb hA]
  ring

theorem summable_mul_ftProb {A x t : ℝ} (hA : 0 < A) :
    Summable (fun j : ℤ => (j : ℝ) * ftProb A x t j) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · rw [← summable_nat_add_iff 1]
    have hrew : (fun k : ℕ => (((k + 1 : ℕ) : ℤ) : ℝ) * ftProb A x t ((k + 1 : ℕ) : ℤ)) =
        fun k : ℕ => (1 - t) / dgZ A (dgTilt A ((A - x) / (1 - t) - 1)) *
          ((k : ℝ) * dgWeight A (dgTilt A ((A - x) / (1 - t) - 1)) k +
            dgWeight A (dgTilt A ((A - x) / (1 - t) - 1)) k) := by
      funext k
      rw [ftProb_pos_shift]
      unfold dgP dgProb
      push_cast; ring
    rw [hrew]
    exact ((summable_mul_dgWeight hA _).add (summable_dgWeight hA _)).mul_left _
  · rw [← summable_nat_add_iff 1]
    have hzero : (fun k : ℕ => ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * ftProb A x t (-((k + 1 : ℕ) : ℤ))) =
        fun _ => 0 := by
      funext k; unfold ftProb; have hlt : (-((k + 1 : ℕ) : ℤ)) < 0 := by omega
      simp only [hlt, ↓reduceIte, mul_zero]
    rw [hzero]; exact summable_zero

theorem tsum_mul_ftProb {A x t : ℝ} (hA : 0 < A) (ht1 : t < 1)
    (hm' : 0 < (A - x) / (1 - t) - 1) :
    ∑' j : ℤ, (j : ℝ) * ftProb A x t j = A - x := by
  have hs := summable_mul_ftProb (x := x) (t := t) hA
  rw [tsum_int_split hs]
  have hneg : (fun k : ℕ => ((-((k : ℤ) + 1) : ℤ) : ℝ) * ftProb A x t (-((k : ℤ) + 1))) = fun _ => 0 := by
    funext k; unfold ftProb; have hlt : (-((k : ℤ) + 1)) < 0 := by omega
    simp only [hlt, ↓reduceIte, mul_zero]
  rw [hneg, tsum_zero, add_zero]
  have hnat : Summable (fun n : ℕ => ((n : ℤ) : ℝ) * ftProb A x t (n : ℤ)) :=
    hs.comp_injective Int.ofNat_injective
  rw [hnat.tsum_eq_zero_add]
  have h0 : (((0 : ℕ) : ℤ) : ℝ) * ftProb A x t ((0 : ℕ) : ℤ) = 0 := by simp
  rw [h0, zero_add]
  set m' := (A - x) / (1 - t) - 1
  set z' := dgTilt A m'
  have hrew : (fun k : ℕ => (((k + 1 : ℕ) : ℤ) : ℝ) * ftProb A x t ((k + 1 : ℕ) : ℤ)) =
      fun k : ℕ => ((1 - t) / dgZ A z') * ((k : ℝ) * dgWeight A z' k) +
        ((1 - t) / dgZ A z') * dgWeight A z' k := by
    funext k
    rw [ftProb_pos_shift]
    unfold dgP dgProb
    push_cast; ring
  rw [hrew,
    Summable.tsum_add ((summable_mul_dgWeight hA z').mul_left _) ((summable_dgWeight hA z').mul_left _),
    tsum_mul_left, tsum_mul_left]
  change (1 - t) / dgZ A z' * dgM1 A z' + (1 - t) / dgZ A z' * dgZ A z' = A - x
  have hZne : dgZ A z' ≠ 0 := (dgZ_pos hA z').ne'
  have hmean : dgM1 A z' = m' * dgZ A z' := by
    have hm := dgMean_dgTilt hA hm'
    unfold dgMean at hm
    exact (div_eq_iff hZne).mp hm
  rw [hmean]
  have h1t : 1 - t ≠ 0 := by linarith
  dsimp [m']
  field_simp [hZne, h1t]
  ring

/-- **Section 5.1 Convex Ordering Theorem (`f^t ≤_cx dgUnrest`):**
For every `A > 0`, `x < A`, `0 < t ≤ dgB A x`, and unrestricted discrete Gaussian
`dgUnrestProb A z_u` with mean `A - x`, we have `E_{f^t}[φ] ≤ E_{dgUnrest}[φ]`
for EVERY convex function `φ : ℝ → ℝ` (provided both expectations converge). -/
theorem ft_convexOrder_dgUnrest
    {A x t z_u : ℝ} (hA : 0 < A) (hx : x < A)
    (htB : t ≤ dgB A x)
    (hm' : 0 < (A - x) / (1 - t) - 1)
    (hzu : dgUnrestMean A z_u = A - x)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hft_φ : Summable (fun j : ℤ => φ (j : ℝ) * ftProb A x t j))
    (hu_φ : Summable (fun j : ℤ => φ (j : ℝ) * dgUnrestProb A z_u j)) :
    ∑' j : ℤ, φ (j : ℝ) * ftProb A x t j ≤
      ∑' j : ℤ, φ (j : ℝ) * dgUnrestProb A z_u j := by
  have hB := dgB_mem_Ioo (x := x) hA
  have ht1 : t < 1 := lt_of_le_of_lt htB hB.2
  -- Key tilt inequality: z'(t) + 2/A ≤ z_0 < z_u
  set m' := (A - x) / (1 - t) - 1
  set z' := dgTilt A m'
  set z0 := dgTilt A (A - x)
  have hm'_le : m' ≤ (A - x) / (1 - dgB A x) - 1 := by
    have h1 : (A - x) / (1 - t) ≤ (A - x) / (1 - dgB A x) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith [hB.2]) (by linarith)
    linarith
  have hz'_le : z' ≤ z0 - 2 / A := by
    have hshift := dgTilt_shifted_at_B hA hx
    rw [← hshift]
    rcases eq_or_lt_of_le hm'_le with heq | hlt
    · dsimp [z']; rw [heq]
    · exact (dgTilt_strictMono_m hA hm' hlt).le
  have hz0_lt : z0 < z_u := dgTilt_lt_of_dgUnrestMean hA (by linarith) hzu
  set Δ : ℝ := (z' + 2 / A) - z_u
  have hΔ_neg : Δ < 0 := by linarith
  -- Exact ratio on j ≥ 1: ftProb j / dgUnrestProb j = C * exp (Δ * j)
  set C : ℝ := (1 - t) * Real.exp (-z' - 1 / A) * dgUnrestZ A z_u / dgZ A z'
  have hC_pos : 0 < C := by
    have h1 := dgUnrestZ_pos hA z_u
    have h2 := dgZ_pos hA z'
    have h3 : 0 < 1 - t := by linarith
    positivity
  have hratio : ∀ j : ℤ, 1 ≤ j →
      ftProb A x t j / dgUnrestProb A z_u j = C * Real.exp (Δ * (j : ℝ)) := by
    intro j hj
    have hj_nat : ∃ k : ℕ, j = ((k + 1 : ℕ) : ℤ) := ⟨(j - 1).toNat, by omega⟩
    obtain ⟨k, rfl⟩ := hj_nat
    rw [ftProb_pos_shift]
    unfold dgP dgProb dgUnrestProb dgWeight dgUnrestWeight
    have hZne : dgZ A z' ≠ 0 := (dgZ_pos hA z').ne'
    have hUZne : dgUnrestZ A z_u ≠ 0 := (dgUnrestZ_pos hA z_u).ne'
    have hexp_eq : Real.exp (z' * (k : ℝ) - (k : ℝ) ^ 2 / A) /
        Real.exp (z_u * ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) ^ 2 / A) =
        Real.exp (-z' - 1 / A) * Real.exp (Δ * ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1
      dsimp [Δ]
      push_cast
      ring
    simp only [Int.cast_natCast]
    calc
      (1 - t) * (Real.exp (z' * ↑k - ↑k ^ 2 / A) / dgZ A z') /
          (Real.exp (z_u * ↑(k + 1 : ℕ) - (↑(k + 1 : ℕ) : ℝ) ^ 2 / A) / dgUnrestZ A z_u)
          = ((1 - t) * dgUnrestZ A z_u / dgZ A z') *
            (Real.exp (z' * ↑k - ↑k ^ 2 / A) /
              Real.exp (z_u * ↑(k + 1 : ℕ) - (↑(k + 1 : ℕ) : ℝ) ^ 2 / A)) := by
            field_simp [hZne, hUZne]
      _ = ((1 - t) * dgUnrestZ A z_u / dgZ A z') *
            (Real.exp (-z' - 1 / A) * Real.exp (Δ * ((k + 1 : ℕ) : ℝ))) := by
            rw [hexp_eq]
      _ = C * Real.exp (Δ * ((k + 1 : ℕ) : ℝ)) := by dsimp [C]; ring
  -- Define cutoff j_star := floor (log (1 / C) / Δ) = floor (-log C / Δ)
  -- For j ≥ 1: ftProb j ≥ dgUnrestProb j ↔ C * exp (Δ * j) ≥ 1 ↔ Δ * j ≥ -log C ↔ j ≤ -log C / Δ!
  have hiff_pos : ∀ j : ℤ, 1 ≤ j →
      (dgUnrestProb A z_u j ≤ ftProb A x t j ↔ (j : ℝ) ≤ -Real.log C / Δ) := by
    intro j hj
    have hu_pos : 0 < dgUnrestProb A z_u j := div_pos (dgUnrestWeight_pos A z_u j) (dgUnrestZ_pos hA z_u)
    rw [← one_le_div hu_pos, hratio j hj]
    have h1 : (1 : ℝ) ≤ C * Real.exp (Δ * (j : ℝ)) ↔ Real.exp (-Real.log C) ≤ Real.exp (Δ * (j : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hC_pos, inv_le_iff_one_le_mul₀ hC_pos, mul_comm]
    rw [h1, Real.exp_le_exp, le_div_iff_of_neg hΔ_neg]
    constructor <;> intro h <;> linarith
  set j_cut : ℤ := Int.floor (-Real.log C / Δ)
  -- Determine the exact single interval [a, b] on which dgUnrestProb ≤ ftProb
  have hinterval : ∃ a b : ℤ, a ≤ b ∧
      (∀ j : ℤ, a ≤ j → j ≤ b → dgUnrestProb A z_u j ≤ ftProb A x t j) ∧
      (∀ j : ℤ, j < a ∨ b < j → ftProb A x t j ≤ dgUnrestProb A z_u j) := by
    by_cases h0 : dgUnrestProb A z_u 0 ≤ ftProb A x t 0
    · -- j = 0 is in the interval; take a = 0, b = max 0 j_cut
      refine ⟨0, max 0 j_cut, le_max_left _ _, ?_, ?_⟩
      · intro j hj0 hjb
        rcases eq_or_lt_of_le hj0 with rfl | hjpos
        · exact h0
        · have hj1 : 1 ≤ j := by omega
          have hle_cut : j ≤ j_cut := by omega
          exact (hiff_pos j hj1).mpr ((Int.cast_le.mpr hle_cut).trans (Int.floor_le _))
      · intro j hj
        rcases hj with hlt0 | hgtb
        · have hft0 : ftProb A x t j = 0 := by unfold ftProb; simp only [hlt0, ↓reduceIte]
          rw [hft0]
          exact (div_pos (dgUnrestWeight_pos A z_u j) (dgUnrestZ_pos hA z_u)).le
        · have hj1 : 1 ≤ j := by omega
          have hgt_cut : j_cut < j := by omega
          have hgt_r : -Real.log C / Δ < (j : ℝ) := by
            have := Int.lt_floor_add_one (-Real.log C / Δ)
            have h1 : (j_cut : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt_cut
            linarith
          by_contra hnot
          push Not at hnot
          have := (hiff_pos j hj1).mp hnot.le
          linarith
    · -- j = 0 is NOT in the interval!
      have hjcut_ge1 : 1 ≤ j_cut := by
        by_contra hlt1
        push Not at hlt1
        have hall : ∀ j : ℤ, ftProb A x t j ≤ dgUnrestProb A z_u j := by
          intro j
          by_cases hneg : j < 0
          · unfold ftProb; simp only [hneg, ↓reduceIte]
            exact (div_pos (dgUnrestWeight_pos A z_u j) (dgUnrestZ_pos hA z_u)).le
          · by_cases hzero : j = 0
            · subst hzero; exact le_of_not_ge h0
            · have hj1 : 1 ≤ j := by omega
              have hgt_cut : j_cut < j := by omega
              have hgt_r : -Real.log C / Δ < (j : ℝ) := by
                have := Int.lt_floor_add_one (-Real.log C / Δ)
                have h1 : (j_cut : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt_cut
                linarith
              by_contra hnot
              push Not at hnot
              have := (hiff_pos j hj1).mp hnot.le
              linarith
        have hlt0 : ftProb A x t 0 < dgUnrestProb A z_u 0 := lt_of_not_ge h0
        have hu_sum' : Summable (dgUnrestProb A z_u) := (summable_dgUnrestWeight hA z_u).div_const _
        have hdiff_sum : Summable (fun j : ℤ => dgUnrestProb A z_u j - ftProb A x t j) :=
          hu_sum'.sub (summable_ftProb hA)
        have hpos_sum : 0 < ∑' j : ℤ, (dgUnrestProb A z_u j - ftProb A x t j) := by
          have hle := hdiff_sum.le_tsum (0 : ℤ) (fun j _ => by linarith [hall j])
          linarith
        rw [Summable.tsum_sub hu_sum' (summable_ftProb hA),
          tsum_dgUnrestProb hA z_u, tsum_ftProb hA] at hpos_sum
        linarith
      refine ⟨1, j_cut, hjcut_ge1, ?_, ?_⟩
      · intro j hj1 hjb
        exact (hiff_pos j hj1).mpr ((Int.cast_le.mpr hjb).trans (Int.floor_le _))
      · intro j hj
        rcases hj with hlt1 | hgtb
        · by_cases hneg : j < 0
          · unfold ftProb; simp only [hneg, ↓reduceIte]
            exact (div_pos (dgUnrestWeight_pos A z_u j) (dgUnrestZ_pos hA z_u)).le
          · have hzero : j = 0 := by omega
            subst hzero; exact le_of_not_ge h0
        · have hj1 : 1 ≤ j := by omega
          have hgt_r : -Real.log C / Δ < (j : ℝ) := by
            have := Int.lt_floor_add_one (-Real.log C / Δ)
            have h1 : (j_cut : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgtb
            linarith
          by_contra hnot
          push Not at hnot
          have := (hiff_pos j hj1).mp hnot.le
          linarith
  obtain ⟨a, b, hab, hin, hout⟩ := hinterval
  have hu_sum : Summable (dgUnrestProb A z_u) := (summable_dgUnrestWeight hA z_u).div_const _
  have hu_m1 : Summable (fun j : ℤ => (j : ℝ) * dgUnrestProb A z_u j) := by
    have hrew : (fun j : ℤ => (j : ℝ) * dgUnrestProb A z_u j) =
        fun j : ℤ => ((j : ℝ) * dgUnrestWeight A z_u j) / dgUnrestZ A z_u := by
      funext j; unfold dgUnrestProb; ring
    rw [hrew]; exact (summable_mul_dgUnrestWeight hA z_u).div_const _
  have hu_mean : ∑' j : ℤ, (j : ℝ) * dgUnrestProb A z_u j = A - x := by
    have hrew : (fun j : ℤ => (j : ℝ) * dgUnrestProb A z_u j) =
        fun j : ℤ => ((j : ℝ) * dgUnrestWeight A z_u j) / dgUnrestZ A z_u := by
      funext j; unfold dgUnrestProb; ring
    rw [hrew, tsum_div_const]
    exact hzu
  exact convexOrder_of_single_interval hφ
    (summable_ftProb hA) hu_sum (tsum_ftProb hA) (tsum_dgUnrestProb hA z_u)
    (summable_mul_ftProb hA) hu_m1
    ((tsum_mul_ftProb hA ht1 hm').trans hu_mean.symm)
    hft_φ hu_φ hab hin hout

/-- Corollary (§5.1): Variance of `f^t` is bounded by `1.001 (A / 2)` for `A ≥ 2.86`. -/
theorem ftVar_le {A x t z_u : ℝ} (hA : 2.86 ≤ A) (hx : x < A)
    (htB : t ≤ dgB A x)
    (hm' : 0 < (A - x) / (1 - t) - 1)
    (hzu : dgUnrestMean A z_u = A - x) :
    ∑' j : ℤ, ((j : ℝ) - (A - x)) ^ 2 * ftProb A x t j ≤ 1.001 * (A / 2) := by
  have hApos : 0 < A := by linarith
  let φ : ℝ → ℝ := fun u => (u - (A - x)) ^ 2
  have hφ : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    simp only [φ, smul_eq_mul]
    have hdiff : a * (u - (A - x)) ^ 2 + b * (v - (A - x)) ^ 2 -
        (a * u + b * v - (A - x)) ^ 2 = a * b * (u - v) ^ 2 := by
      have hb1 : b = 1 - a := by linarith
      subst hb1; ring
    have hnn : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have hft_sq : Summable (fun j : ℤ => φ (j : ℝ) * ftProb A x t j) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · rw [← summable_nat_add_iff 1]
      set z' := dgTilt A ((A - x) / (1 - t) - 1)
      have hrew : (fun k : ℕ => φ (((k + 1 : ℕ) : ℤ) : ℝ) * ftProb A x t ((k + 1 : ℕ) : ℤ)) =
          fun k : ℕ => ((1 - t) / dgZ A z') * ((k : ℝ) ^ 2 * dgWeight A z' k) +
            ((1 - t) / dgZ A z' * (2 * (1 - (A - x)))) * ((k : ℝ) * dgWeight A z' k) +
            ((1 - t) / dgZ A z' * (1 - (A - x)) ^ 2) * dgWeight A z' k := by
        funext k; rw [ftProb_pos_shift]; unfold dgP dgProb φ; push_cast; ring
      rw [hrew]
      exact (((summable_sq_mul_dgWeight hApos z').mul_left _).add
        ((summable_mul_dgWeight hApos z').mul_left _)).add ((summable_dgWeight hApos z').mul_left _)
    · rw [← summable_nat_add_iff 1]
      have h0 : (fun k : ℕ => φ ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * ftProb A x t (-((k + 1 : ℕ) : ℤ))) =
          fun _ => 0 := by
        funext k; unfold ftProb; have hlt : (-((k + 1 : ℕ) : ℤ)) < 0 := by omega
        simp only [hlt, ↓reduceIte, mul_zero]
      rw [h0]; exact summable_zero
  have hu_sq : Summable (fun j : ℤ => φ (j : ℝ) * dgUnrestProb A z_u j) := by
    have hrew : (fun j : ℤ => φ (j : ℝ) * dgUnrestProb A z_u j) =
        fun j : ℤ => ((j : ℝ) ^ 2 * dgUnrestWeight A z_u j) / dgUnrestZ A z_u -
          (2 * (A - x) / dgUnrestZ A z_u) * ((j : ℝ) * dgUnrestWeight A z_u j) +
          ((A - x) ^ 2 / dgUnrestZ A z_u) * dgUnrestWeight A z_u j := by
      funext j; unfold dgUnrestProb φ; ring
    rw [hrew]
    exact (((summable_sq_mul_dgUnrestWeight hApos z_u).div_const _).sub
      ((summable_mul_dgUnrestWeight hApos z_u).mul_left _)).add
      ((summable_dgUnrestWeight hApos z_u).mul_left _)
  have hcx := ft_convexOrder_dgUnrest hApos hx htB hm' hzu hφ hft_sq hu_sq
  have hu_var : ∑' j : ℤ, φ (j : ℝ) * dgUnrestProb A z_u j = dgUnrestVar A z_u := by
    have hrew : (fun j : ℤ => φ (j : ℝ) * dgUnrestProb A z_u j) =
        fun j : ℤ => ((j : ℝ) ^ 2 * dgUnrestWeight A z_u j) / dgUnrestZ A z_u -
          (2 * (A - x) / dgUnrestZ A z_u) * ((j : ℝ) * dgUnrestWeight A z_u j) +
          ((A - x) ^ 2 / dgUnrestZ A z_u) * dgUnrestWeight A z_u j := by
      funext j; unfold dgUnrestProb φ; ring
    rw [hrew,
      Summable.tsum_add
        (((summable_sq_mul_dgUnrestWeight hApos z_u).div_const _).sub
          ((summable_mul_dgUnrestWeight hApos z_u).mul_left _))
        ((summable_dgUnrestWeight hApos z_u).mul_left _),
      Summable.tsum_sub ((summable_sq_mul_dgUnrestWeight hApos z_u).div_const _)
        ((summable_mul_dgUnrestWeight hApos z_u).mul_left _),
      tsum_div_const, tsum_mul_left, tsum_mul_left]
    change dgUnrestM2 A z_u / dgUnrestZ A z_u -
      2 * (A - x) / dgUnrestZ A z_u * dgUnrestM1 A z_u +
      (A - x) ^ 2 / dgUnrestZ A z_u * dgUnrestZ A z_u = dgUnrestVar A z_u
    unfold dgUnrestVar
    rw [hzu]
    have hZne : dgUnrestZ A z_u ≠ 0 := (dgUnrestZ_pos hApos z_u).ne'
    have hM1 : dgUnrestM1 A z_u = (A - x) * dgUnrestZ A z_u := by
      unfold dgUnrestMean at hzu
      exact (div_eq_iff hZne).mp hzu
    rw [hM1]
    field_simp [hZne]
    ring
  exact hcx.trans (hu_var ▸ dgUnrestVar_le hA z_u)

/-- Corollary (§5.1): Sub-Gaussian MGF of `f^t` is bounded by `exp (1.001 (A / 2) h^2 / 2)`
for EVERY `A ≥ 2.86` and EVERY `h : ℝ`. -/
theorem ftMGF_le {A x t z_u : ℝ} (hA : 2.86 ≤ A) (hx : x < A)
    (htB : t ≤ dgB A x)
    (hm' : 0 < (A - x) / (1 - t) - 1)
    (hzu : dgUnrestMean A z_u = A - x) (h : ℝ) :
    ∑' j : ℤ, Real.exp (h * ((j : ℝ) - (A - x))) * ftProb A x t j ≤
      Real.exp (1.001 * (A / 2) * h ^ 2 / 2) := by
  have hApos : 0 < A := by linarith
  let φ : ℝ → ℝ := fun u => Real.exp (h * (u - (A - x)))
  have hφ : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    simp only [φ, smul_eq_mul]
    have heq : h * (a * u + b * v - (A - x)) =
        a * (h * (u - (A - x))) + b * (h * (v - (A - x))) := by
      have hb1 : b = 1 - a := by linarith
      subst hb1; ring
    rw [heq]
    simpa only [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have hft_exp : Summable (fun j : ℤ => φ (j : ℝ) * ftProb A x t j) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · rw [← summable_nat_add_iff 1]
      set z' := dgTilt A ((A - x) / (1 - t) - 1)
      have hrew : (fun k : ℕ => φ (((k + 1 : ℕ) : ℤ) : ℝ) * ftProb A x t ((k + 1 : ℕ) : ℤ)) =
          fun k : ℕ => ((1 - t) * Real.exp (h * (1 - (A - x))) / dgZ A z') *
            dgWeight A (z' + h) k := by
        funext k
        rw [ftProb_pos_shift]
        unfold dgP dgProb dgWeight φ
        have hexp : Real.exp (h * ((((k + 1 : ℕ) : ℤ) : ℝ) - (A - x))) *
            Real.exp (z' * (k : ℝ) - (k : ℝ) ^ 2 / A) =
            Real.exp (h * (1 - (A - x))) * Real.exp ((z' + h) * (k : ℝ) - (k : ℝ) ^ 2 / A) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1; push_cast; ring
        rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, mul_div_assoc', hexp]
        ring
      rw [hrew]
      exact (summable_dgWeight hApos (z' + h)).mul_left _
    · rw [← summable_nat_add_iff 1]
      have h0 : (fun k : ℕ => φ ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * ftProb A x t (-((k + 1 : ℕ) : ℤ))) =
          fun _ => 0 := by
        funext k; unfold ftProb; have hlt : (-((k + 1 : ℕ) : ℤ)) < 0 := by omega
        simp only [hlt, ↓reduceIte, mul_zero]
      rw [h0]; exact summable_zero
  have hu_exp : Summable (fun j : ℤ => φ (j : ℝ) * dgUnrestProb A z_u j) := by
    have hrew : (fun j : ℤ => φ (j : ℝ) * dgUnrestProb A z_u j) =
        fun j : ℤ => (Real.exp (-h * (A - x)) / dgUnrestZ A z_u) *
          dgUnrestWeight A (z_u + h) j := by
      funext j
      unfold dgUnrestProb dgUnrestWeight φ
      have hexp : Real.exp (h * ((j : ℝ) - (A - x))) * Real.exp (z_u * j - (j : ℝ) ^ 2 / A) =
          Real.exp (-h * (A - x)) * Real.exp ((z_u + h) * j - (j : ℝ) ^ 2 / A) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [mul_div_assoc', hexp]; ring
    rw [hrew]
    exact (summable_dgUnrestWeight hApos (z_u + h)).mul_left _
  have hcx := ft_convexOrder_dgUnrest hApos hx htB hm' hzu hφ hft_exp hu_exp
  have hu_mgf : ∑' j : ℤ, φ (j : ℝ) * dgUnrestProb A z_u j = dgUnrestMGF A z_u h := by
    unfold dgUnrestMGF φ
    rw [hzu]
  exact hcx.trans (hu_mgf ▸ dgUnrestMGF_le hA z_u h)

end ChiGnpPHalf
