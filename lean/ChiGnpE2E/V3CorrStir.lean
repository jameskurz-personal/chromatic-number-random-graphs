module

public import ChiGnpE2E.V3CorrSlope
public import ChiGnpE2E.V3CorrTransfer
public import ChiGnpE2E.V3CorrScale
import Mathlib.Tactic

/-!
# Stirling Estimate for the Saddle Potential (`V3CorrStir`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The end of Lemma 13.3 of Paper 13 v4: `S(n, k) = (n - k)(log k - s / (2H)) + O(k log L)` with `s = n / k`
(`SZ.S_stirling`), and the sign of `E 𝔉_k` away from `s₀` (`SZ.mean_neg`, `SZ.mean_pos`). Both bounds for
`log Z(ν) - s log ν` are elementary: the lower one uses the two sizes next to `s`, the upper one
the tilt `s e^{(s - 1/2)/H}` and the largest term.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- `log c! ≤ c log c - c + log c + 1`. -/
theorem log_fact_upper {c : ℕ} (hc : 1 ≤ c) :
    Real.log (c.factorial : ℝ) ≤ (c : ℝ) * Real.log c - c + Real.log c + 1 := by
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ c hc ih =>
    have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have h1 : 1 / ((c : ℝ) + 1) ≤ Real.log (c + 1) - Real.log c := by
      have h2 := Real.log_le_sub_one_of_pos (show 0 < (c : ℝ) / (c + 1) by positivity)
      rw [Real.log_div hc0.ne' (by positivity)] at h2
      have h3 : (c : ℝ) / (c + 1) - 1 = -(1 / ((c : ℝ) + 1)) := by field_simp; ring
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ c + 1 by positivity)
    rw [mul_one_div, div_self (by positivity)] at h4
    linarith

theorem log_fact_lower (c : ℕ) : (c : ℝ) * Real.log c - c ≤ Real.log (c.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos c with rfl | h
  · simp
  · exact (log_factorial_bounds h).1

/-- The logarithm of a weight. -/
theorem log_tiltedWeight {ν : ℝ} (hν : 0 < ν) (q : ℝ) (i : ℕ) :
    Real.log (tiltedWeight ν q i)
      = i * Real.log ν - Real.log (i.factorial : ℝ) - q * ((i : ℝ) * (i - 1) / 2) := by
  unfold tiltedWeight
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_div (by positivity)
    (by positivity), Real.log_pow, Nat.cast_choose_two]
  ring

/-- Lower bound for `log Z(ν) - s log ν` at every tilt, from the two sizes next to `s`. -/
theorem leg_lower {A : ℕ} {q s ν : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hs : 2 ≤ s) (hsA : s + 1 ≤ A)
    (hν : 0 < ν) :
    -(s * Real.log s - s) - q * (s * (s - 1) / 2) - Real.log s - 4
      ≤ Real.log (tiltedZ A ν q) - s * Real.log ν := by
  set j := ⌊s⌋₊ with hj
  have h1 : (j : ℝ) ≤ s := Nat.floor_le (by linarith)
  have h2 : s < j + 1 := Nat.lt_floor_add_one s
  have hj1 : 1 ≤ j := Nat.le_floor (by push_cast; linarith)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hjA : j + 1 ≤ A := by
    have : (j : ℝ) + 1 ≤ A := by linarith
    exact_mod_cast this
  set θ := s - j with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith
  have hZ := tiltedZ_pos A hν q
  have hw : ∀ i ≤ A, Real.log (tiltedWeight ν q i) ≤ Real.log (tiltedZ A ν q) := fun i hi =>
    Real.log_le_log (tiltedWeight_pos hν q i)
      (Finset.single_le_sum (f := tiltedWeight ν q) (fun i _ => (tiltedWeight_pos hν q i).le)
        (Finset.mem_range.mpr (by omega)))
  have w1 := hw j (by omega)
  have w2 := hw (j + 1) hjA
  rw [log_tiltedWeight hν] at w1 w2
  have hf : Real.log ((j + 1).factorial : ℝ) = Real.log (j + 1) + Real.log (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rw [Real.log_mul (by positivity) (by positivity)]
  rw [hf] at w2
  push_cast at w2
  have m1 := mul_le_mul_of_nonneg_left w1 (show 0 ≤ 1 - θ by linarith)
  have m2 := mul_le_mul_of_nonneg_left w2 hθ0
  have hl1 : Real.log j ≤ Real.log s := Real.log_le_log hj0 h1
  have hl2 : Real.log ((j : ℝ) + 1) ≤ Real.log s + 1 := by
    have h3 := Real.log_le_log (by positivity) (show (j : ℝ) + 1 ≤ s * 2 by linarith)
    rw [Real.log_mul (by linarith) (by norm_num)] at h3
    linarith [Real.log_two_lt_d9]
  have hl0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hfj := log_fact_upper hj1
  have e1 : (1 - θ) * Real.log (tiltedZ A ν q) + θ * Real.log (tiltedZ A ν q)
      = Real.log (tiltedZ A ν q) := by ring
  have e2 : (1 - θ) * (j * Real.log ν - Real.log (j.factorial : ℝ) - q * ((j : ℝ) * (j - 1) / 2))
      + θ * (((j : ℝ) + 1) * Real.log ν - (Real.log (j + 1) + Real.log (j.factorial : ℝ))
          - q * (((j : ℝ) + 1) * (j + 1 - 1) / 2))
      = s * Real.log ν - Real.log (j.factorial : ℝ) - θ * Real.log (j + 1)
          - q * (s * (s - 1) / 2) - q * (θ * (1 - θ) / 2) := by
    have : s = j + θ := by rw [hθ]; ring
    rw [this]; ring
  have h5 : θ * Real.log ((j : ℝ) + 1) ≤ θ * Real.log s + 1 := by nlinarith
  have h6 : (j : ℝ) * Real.log j ≤ j * Real.log s := by gcongr
  have h7 : s * Real.log s = j * Real.log s + θ * Real.log s := by rw [hθ]; ring
  have h8 : q * (θ * (1 - θ) / 2) ≤ 1 / 2 := by
    have : θ * (1 - θ) ≤ 1 := by nlinarith
    have : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 (by linarith)
    nlinarith
  linarith

/-- Upper bound for `log Z(ν) - s log ν` at one tilt. -/
theorem leg_upper {A : ℕ} {q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s) :
    ∃ ν : ℝ, 0 < ν ∧ Real.log (tiltedZ A ν q) - s * Real.log ν
      ≤ -(s * Real.log s - s) - q * (s * (s - 1) / 2) + Real.log (A + 1) := by
  refine ⟨s * Real.exp (q * (s - 1 / 2)), by positivity, ?_⟩
  set ν := s * Real.exp (q * (s - 1 / 2)) with hν
  have hν0 : 0 < ν := by positivity
  have hlν : Real.log ν = Real.log s + q * (s - 1 / 2) := by
    rw [hν, Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h1 : ∀ i ∈ Finset.range (A + 1), tiltedWeight ν q i ≤ Real.exp (s + q * s ^ 2 / 2) := by
    intro i _
    rw [← Real.log_le_iff_le_exp (tiltedWeight_pos hν0 q i), log_tiltedWeight hν0, hlν]
    have hf := log_fact_lower i
    have h2 : (i : ℝ) * Real.log s - (i * Real.log i - i) ≤ s := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp; exact hs.le
      · have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
        have h3 := Real.log_le_sub_one_of_pos (div_pos hs hi0)
        rw [Real.log_div hs.ne' hi0.ne'] at h3
        have h4 := mul_le_mul_of_nonneg_left h3 hi0.le
        have h5 : (i : ℝ) * (s / i - 1) = s - i := by field_simp
        rw [h5] at h4; linarith
    have h6 : (i : ℝ) * (q * (s - 1 / 2)) - q * ((i : ℝ) * (i - 1) / 2) ≤ q * s ^ 2 / 2 := by
      have : q * s ^ 2 / 2 - ((i : ℝ) * (q * (s - 1 / 2)) - q * ((i : ℝ) * (i - 1) / 2))
          = q * (s - i) ^ 2 / 2 := by ring
      have : 0 ≤ q * (s - i) ^ 2 / 2 := by positivity
      linarith
    linarith
  have h2 : tiltedZ A ν q ≤ ((A : ℝ) + 1) * Real.exp (s + q * s ^ 2 / 2) := by
    unfold tiltedZ
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h3 := Real.log_le_log (tiltedZ_pos A hν0 q) h2
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h3
  rw [hlν]
  nlinarith

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- **`S(n, k) = (n - k)(log k - s/(2H)) + O(k log L)`.** -/
theorem S_stirling (S : SZ n k p) :
    |Real.log (wt n k p ∅)
        - ((n : ℝ) - k) * (Real.log k - (n : ℝ) / k / (2 * v3H p))| ≤ 10 * (k * Real.log (v3L n)) := by
  have hn := S.n_pos
  have hk := S.k_pos
  have hH := S.hH
  have hH0 := S.H_pos
  have hll := S.logL_ge
  have hsb := S.s0_big
  have hs12 := S.s_bounds
  have hn1 : 1 ≤ n := by exact_mod_cast hn
  have hk1 := S.hk
  have hac := S.a_le_cube
  have hloc := S.aCut_loc.1
  have hq : v3q p = 1 / v3H p := S.q_eq
  have hq0 : 0 ≤ v3q p := by rw [hq]; positivity
  have hq1 : v3q p ≤ 1 := by rw [hq, div_le_one hH0]; linarith
  set s := (n : ℝ) / k with hs
  have hs0 : 0 < s := div_pos hn hk
  have hcap := S.cap_cast
  have hsA : s + 1 ≤ (cap n p : ℝ) := by rw [hcap]; linarith
  have hn0 := nu0_pos n k p
  have hZ0 := Z0_pos n k p
  have hmean := (v3SaddleNu_spec S.cap_pos (v3q p) hs0 (S.mean_lt_cap le_rfl)).2
  have hlog : Real.log (wt n k p ∅) = Real.log (n.factorial : ℝ) - Real.log (k.factorial : ℝ)
      + k * (Real.log (Z0 n k p) - s * Real.log (nu0 n k p)) := by
    rw [S.wt_empty_eq]
    unfold annW
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have : (k : ℝ) * (s * Real.log (nu0 n k p)) = n * Real.log (nu0 n k p) := by
      rw [hs]; field_simp
    rw [mul_sub, this]
  have lo := leg_lower (A := cap n p) (q := v3q p) (s := s) hq0 hq1 (by linarith) hsA hn0
  obtain ⟨ν₁, hν₁, up1⟩ := leg_upper (A := cap n p) (q := v3q p) (s := s) hq0 hs0
  have hmin := tilted_legendre_min S.cap_pos (v3q p) (v := s) (l := 1) one_pos hn0 hν₁
    (by rw [div_one]; exact hmean)
  rw [one_mul, one_mul] at hmin
  change Real.log (Z0 n k p) - s * Real.log (nu0 n k p) ≤ _ at hmin
  change _ ≤ Real.log (Z0 n k p) - s * Real.log (nu0 n k p) at lo
  have up := hmin.trans up1
  set X := Real.log (Z0 n k p) - s * Real.log (nu0 n k p)
  have f1 := log_fact_upper hn1
  have f2 := log_fact_lower n
  have f3 := log_fact_upper hk1
  have f4 := log_fact_lower k
  have hsa : s ≤ v3L n ^ 3 := by linarith
  have ls : Real.log s ≤ 3 * Real.log (v3L n) := by
    have := Real.log_le_log hs0 hsa
    rw [Real.log_pow] at this; push_cast at this; exact this
  have lA : Real.log ((cap n p : ℝ) + 1) ≤ 3 * Real.log (v3L n) := by
    have := Real.log_le_log (by positivity) (show (cap n p : ℝ) + 1 ≤ v3L n ^ 3 by rw [hcap]; linarith)
    rw [Real.log_pow] at this; push_cast at this; exact this
  have lnk : Real.log n = Real.log s + Real.log k := by
    rw [hs, Real.log_div hn.ne' hk.ne']; ring
  have lk : Real.log k ≤ k := by linarith [Real.log_le_sub_one_of_pos hk]
  have lk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hns : (n : ℝ) = k * s := by rw [hs]; field_simp
  have hkl : (k : ℝ) * 100 ≤ k * Real.log (v3L n) := by gcongr
  have hkls : (k : ℝ) * Real.log s ≤ k * (3 * Real.log (v3L n)) := by gcongr
  have hklA : (k : ℝ) * Real.log ((cap n p : ℝ) + 1) ≤ k * (3 * Real.log (v3L n)) := by gcongr
  have e : ((n : ℝ) - k) * (Real.log k - s / (2 * v3H p))
      = n * Real.log k - k * Real.log k - k * (v3q p * (s * (s - 1) / 2)) := by
    rw [hq, hns]; field_simp
  have e2 : (n : ℝ) * Real.log n = k * (s * Real.log s) + n * Real.log k := by
    rw [lnk, mul_add]; congr 1; rw [hns]; ring
  have ls1 : Real.log s ≤ k * (3 * Real.log (v3L n)) := by nlinarith
  have m1 := mul_le_mul_of_nonneg_left lo hk.le
  have m2 := mul_le_mul_of_nonneg_left up hk.le
  have e3 : (k : ℝ) * (-(s * Real.log s - s) - v3q p * (s * (s - 1) / 2) - Real.log s - 4)
      = -(k * (s * Real.log s)) + n - k * (v3q p * (s * (s - 1) / 2)) - k * Real.log s - 4 * k := by
    rw [hns]; ring
  have e4 : (k : ℝ) * (-(s * Real.log s - s) - v3q p * (s * (s - 1) / 2) + Real.log ((cap n p : ℝ) + 1))
      = -(k * (s * Real.log s)) + n - k * (v3q p * (s * (s - 1) / 2))
        + k * Real.log ((cap n p : ℝ) + 1) := by
    rw [hns]; ring
  rw [e3] at m1
  rw [e4] at m2
  rw [hlog, e, abs_le]
  constructor <;> linarith

/-- `n (s - s₀)` against the error terms. -/
theorem band_beats (S : SZ n k p) {y : ℝ} (hy : 2000 * Real.log (v3L n) / v3L n ≤ y) :
    900 * (k * Real.log (v3L n)) < ((n : ℝ) - k) * (y / (2 * v3H p)) := by
  have hk := S.k_pos
  have hH0 := S.H_pos
  have hL := S.L_pos
  have hll := S.logL_ge
  have hs0 := S.s0_ge
  have hsb := S.s0_big
  have hsB := S.s_bounds.1
  have hns : (n : ℝ) = k * ((n : ℝ) / k) := by field_simp
  set s := (n : ℝ) / k
  have h1 : 18 / 10 * (v3H p * v3L n) ≤ s - 1 := by nlinarith [mul_pos hH0 hL]
  have h2 : 2000 * Real.log (v3L n) / v3L n / (2 * v3H p) ≤ y / (2 * v3H p) := by gcongr
  have h3 : (18 / 10 * (v3H p * v3L n)) * (2000 * Real.log (v3L n) / v3L n / (2 * v3H p))
      = 1800 * Real.log (v3L n) := by field_simp; ring
  have h4 : 1800 * Real.log (v3L n) ≤ (s - 1) * (y / (2 * v3H p)) := by
    rw [← h3]
    exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  have h5 : ((n : ℝ) - k) * (y / (2 * v3H p)) = k * ((s - 1) * (y / (2 * v3H p))) := by
    rw [hns]; ring
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_left h4 hk.le
  have h7 : 0 < (k : ℝ) * Real.log (v3L n) := by positivity
  linarith

theorem T_le_k (S : SZ n k p) : v3TwoLayerT n p ≤ 4 * k := by
  have h1 := (S.T_xG).2
  have h2 := S.k_bounds.1
  have hs := S.s0_pos
  have hn := S.n_pos
  have h3 : xG p ≤ 1 := by
    unfold xG
    have hH := S.hH
    rw [div_le_one (Real.sqrt_pos.mpr S.H_pos)]
    refine (Real.exp_le_one_iff.mpr (by linarith)).trans ?_
    exact Real.one_le_sqrt.mpr (by linarith)
  have h4 : (n : ℝ) / (2 * v3S0 n p) = n / v3S0 n p / 2 := by field_simp
  rw [h4] at h2
  have h5 : (n : ℝ) / v3S0 n p * xG p ≤ n / v3S0 n p := mul_le_of_le_one_right (by positivity) h3
  linarith

/-- `E 𝔉_k < 0` if `n/k` exceeds `s₀` by `2000 log L / L`. -/
theorem mean_neg (S : SZ n k p) (h : v3S0 n p + 2000 * Real.log (v3L n) / v3L n ≤ (n : ℝ) / k) :
    gnpExp n p (F n k p) < 0 := by
  have h1 := (abs_le.mp S.S_stirling).2
  have h2 := S.mean_bounds.2
  have h3 := S.T_le_k
  have h4 := S.band_beats (y := (n : ℝ) / k - v3S0 n p) (by linarith)
  have hk := S.k_pos
  have hn := S.n_pos
  have hs := S.s0_pos
  have hll := S.logL_ge
  have hnk : (k : ℝ) ≤ n := S.k_bounds.2.2
  have hL := S.L_pos
  have hy : v3S0 n p ≤ (n : ℝ) / k := by
    have : 0 ≤ 2000 * Real.log (v3L n) / v3L n := by positivity
    linarith
  have h5 : Real.log k ≤ v3S0 n p / (2 * v3H p) := by
    rw [← S.log_ns0]
    refine Real.log_le_log hk ?_
    rw [le_div_iff₀ hs]; rw [le_div_iff₀ hk] at hy; linarith
  have h6 : ((n : ℝ) - k) * (Real.log k - (n : ℝ) / k / (2 * v3H p))
      ≤ -(((n : ℝ) - k) * (((n : ℝ) / k - v3S0 n p) / (2 * v3H p))) := by
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [sub_div]; linarith
  have h7 : (k : ℝ) * 100 ≤ k * Real.log (v3L n) := by gcongr
  linarith

/-- `E 𝔉_k > 0` if `n/k` is below `s₀` by `2000 log L / L`. -/
theorem mean_pos (S : SZ n k p) (h : (n : ℝ) / k ≤ v3S0 n p - 2000 * Real.log (v3L n) / v3L n) :
    0 < gnpExp n p (F n k p) := by
  have h1 := (abs_le.mp S.S_stirling).1
  have h2 := S.mean_bounds.1
  have h4 := S.band_beats (y := v3S0 n p - (n : ℝ) / k) (by linarith)
  have hk := S.k_pos
  have hs := S.s0_pos
  have hll := S.logL_ge
  have hnk : (k : ℝ) ≤ n := S.k_bounds.2.2
  have hL := S.L_pos
  have hy : (n : ℝ) / k ≤ v3S0 n p := by
    have : 0 ≤ 2000 * Real.log (v3L n) / v3L n := by positivity
    linarith
  have h5 : v3S0 n p / (2 * v3H p) ≤ Real.log k := by
    rw [← S.log_ns0]
    refine Real.log_le_log (div_pos S.n_pos hs) ?_
    rw [div_le_iff₀ hs]; rw [div_le_iff₀ hk] at hy; linarith
  have h6 : ((n : ℝ) - k) * ((v3S0 n p - (n : ℝ) / k) / (2 * v3H p))
      ≤ ((n : ℝ) - k) * (Real.log k - (n : ℝ) / k / (2 * v3H p)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [sub_div]; linarith
  have h7 : 0 < (k : ℝ) * Real.log (v3L n) := by positivity
  linarith

end SZ

end ChiGnpE2E.Corr
