module

public import ChiGnpE2E.V3CorrInsert
public import ChiGnpE2E.V3CorrAnneal
public import ChiGnpE2E.V3CorrReplace
import Mathlib.Tactic

/-!
# The Saddle for `H ≥ 6` (`V3CorrSaddle`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The facts of Lemmas 13.1-13.3 of Paper 13 v4 collected in `SaddleFacts`, for all `6 ≤ H ≤ C log L`: `seamSaddle : SeamSaddle`.

* `V3CorrGauss`: the tilted weights against a lattice Gaussian. The ratio of the two has the exact
  increments `s / j` (`rat_succ`), so the upper bound holds at every size and no digamma function is
  used. The tilt is located by convexity of `log Z` and Poisson summation; the constant is `0.04`
  instead of the `0.01` of the paper.
* `V3CorrSizes`: location of `α₊`, and the shift (138).
* `V3CorrInsert`: the insertion estimate (144).
* `V3CorrAnneal`: the annealed bound (148), by inserting the initial tilt.
* This file: the label supply (142) with the exact identity `sq_identity`, the prices (146), and the
  cutoff (147).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: The label supply (142) -/

/-- The three exponentials at `H = 6`. -/
theorem supply_num : Real.exp (-12 : ℝ) + Real.exp (-(121 / 12) : ℝ) + Real.exp (-(100 / 12) : ℝ)
    ≤ 28852 / 10 ^ 8 := by
  have key : ∀ (x : ℝ) (y : ℝ) (N K : ℕ), N ≠ 0 → 0 ≤ y → x * N = K →
      (1 : ℝ) ≤ y ^ N * (27182818283 / 10 ^ 10 : ℝ) ^ K → Real.exp (-x) ≤ y := by
    intro x y N K hN hy hx h
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    refine le_of_pow_le_pow_left₀ hN (by positivity) ?_
    rw [one_pow, mul_pow]
    have e : Real.exp x ^ N = Real.exp 1 ^ K := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; linarith
    rw [e]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have h1 := key 12 (62 / 10 ^ 7) 1 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := key (121 / 12) (4181 / 10 ^ 8) 12 121 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 := key (100 / 12) (24050 / 10 ^ 8) 3 25 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  linarith

/-- The exact monotonicity identity in `H`: nothing is lost at `H = 6`. -/
theorem sq_identity {H r : ℝ} (hH : 0 < H) :
    (2 * H - r) ^ 2 / (2 * H) - (12 - r) ^ 2 / 12 = (H - 6) * (2 - r ^ 2 / (12 * H)) := by
  field_simp; ring

theorem supply_mono {H : ℝ} (hH : 6 ≤ H) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 2) :
    Real.exp (-((2 * H - r) ^ 2 / (2 * H)))
      ≤ Real.exp (-((12 - r) ^ 2 / 12)) * Real.exp (-(194 / 100 * (H - 6))) := by
  have hH0 : 0 < H := by linarith
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := sq_identity (r := r) hH0
  have h2 : r ^ 2 / (12 * H) ≤ 6 / 100 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3 : (H - 6) * (194 / 100) ≤ (H - 6) * (2 - r ^ 2 / (12 * H)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- `1.0859 · (sum of the three weights) / √(2πH) ≤ 0.3249 ν(H)` for all `H ≥ 6`. -/
theorem supply_nu {H : ℝ} (hH : 6 ≤ H) :
    10859 / 10000 * (28852 / 10 ^ 8 * Real.exp (-(194 / 100 * (H - 6)))) / (6139 / 1000)
      ≤ 3249 / 10000 * nu H := by
  have hH0 : 0 < H := by linarith
  set x := H - 6 with hx
  have hx0 : 0 ≤ x := by linarith
  have hE := Real.exp_pos (194 / 100 * x)
  have h1 : H ≤ 6 * Real.exp (194 / 100 * x) := by linarith [Real.add_one_le_exp (194 / 100 * x)]
  have h2 : H ^ 4 ≤ 1296 * Real.exp (194 / 100 * x) := by
    have h3 : H ≤ 6 * Real.exp (x / 6) := by linarith [Real.add_one_le_exp (x / 6)]
    calc H ^ 4 ≤ (6 * Real.exp (x / 6)) ^ 4 := pow_le_pow_left₀ hH0.le h3 4
      _ = 1296 * Real.exp (4 * (x / 6)) := by
          rw [mul_pow, ← Real.exp_natCast_mul]; norm_num
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          linarith
  unfold nu
  rw [Real.exp_neg]
  rcases min_choice (1 / H ^ 4) (98 / (100000 * H)) with h | h <;> rw [h]
  · rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (Real.exp (194 / 100 * x))⁻¹ * H ^ 4 ≤ 1296 := by
      rw [inv_mul_le_iff₀ hE, mul_comm]; exact h2
    nlinarith
  · rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (Real.exp (194 / 100 * x))⁻¹ * H ≤ 6 := by
      rw [inv_mul_le_iff₀ hE, mul_comm]; exact h1
    nlinarith

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- One label size, `u = a - r`. -/
theorem pi_label (S : SZ n k p) {u : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 2)
    (hu : (u : ℝ) = v3ACut n p - r) :
    v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u
      ≤ 10859 / 10000 * (Real.exp (-((12 - r) ^ 2 / 12)) * Real.exp (-(194 / 100 * (v3H p - 6))))
        / (6139 / 1000) := by
  have hH := S.hH
  have hH0 := S.H_pos
  obtain ⟨s1, s2⟩ := S.s_bounds
  have G := S.gaussReg (s' := (n : ℝ) / k) (h := cap n p) (by linarith) s2
    (by unfold cap; omega) (by unfold cap; omega)
  obtain ⟨β, B⟩ := G.sadB
  have hsq := G.sqrt_ge
  have h1 := B.piHi u
  rw [S.q_eq]
  refine h1.trans ?_
  have hloc := S.aCut_loc.1
  set y := (u : ℝ) - (n : ℝ) / k with hy
  have hylo : 2 * v3H p - r - 11 / 10 ^ 5 ≤ y := by rw [hy, hu]; linarith
  have hβ := (abs_le.mp B.hβ).2
  have hy0 : 0 < y := by linarith
  have hg : gw (v3H p) β y ≤ 10837 / 10000 * Real.exp (-((2 * v3H p - r) ^ 2 / (2 * v3H p))) := by
    have h2 : -y ^ 2 / (2 * v3H p) + β * y ≤ 803 / 10000 + -((2 * v3H p - r) ^ 2 / (2 * v3H p)) := by
      have h3 : β * y ≤ 1 / (25 * v3H p) * y := mul_le_mul_of_nonneg_right hβ hy0.le
      have h4 : -y ^ 2 / (2 * v3H p) + 1 / (25 * v3H p) * y
          = -(y * (y - 2 / 25)) / (2 * v3H p) := by field_simp; ring
      have h5 : 803 / 10000 + -((2 * v3H p - r) ^ 2 / (2 * v3H p))
          = (803 / 10000 * (2 * v3H p) - (2 * v3H p - r) ^ 2) / (2 * v3H p) := by field_simp; ring
      rw [h5]
      refine le_trans (add_le_add_right h3 _) ?_
      rw [h4]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      set Y := 2 * v3H p - r - 11 / 10 ^ 5 with hY
      have h6 : Y * (Y - 2 / 25) ≤ y * (y - 2 / 25) :=
        mul_le_mul hylo (by linarith) (by linarith) hy0.le
      have h7 : 2 * v3H p - r = Y + 11 / 10 ^ 5 := by rw [hY]; ring
      have h8 : Y ≤ 2 * v3H p := by linarith
      rw [h7]
      nlinarith
    unfold gw
    refine (Real.exp_le_exp.mpr h2).trans ?_
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h9 := Real.exp_bound' (x := (803 / 10000 : ℝ)) (by norm_num) (by norm_num) (n := 4)
      (by norm_num)
    refine h9.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  unfold gd
  have h11 := supply_mono hH hr0 hr
  have hgw := gw_pos (v3H p) β y
  calc 1002 / 1000 * (gw (v3H p) β y / Real.sqrt (2 * Real.pi * v3H p))
      ≤ 1002 / 1000 * (gw (v3H p) β y / (6139 / 1000)) := by gcongr
    _ ≤ 1002 / 1000 * (10837 / 10000 * (Real.exp (-((12 - r) ^ 2 / 12))
          * Real.exp (-(194 / 100 * (v3H p - 6)))) / (6139 / 1000)) := by
        gcongr
        exact hg.trans (mul_le_mul_of_nonneg_left h11 (by norm_num))
    _ ≤ _ := by
        have : 0 < Real.exp (-((12 - r) ^ 2 / 12)) * Real.exp (-(194 / 100 * (v3H p - 6))) := by
          positivity
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by norm_num)]
        nlinarith

theorem nu_bounds (S : SZ n k p) :
    0 < nu (v3H p) ∧ nu (v3H p) ≤ 98 / (100000 * v3H p) ∧ 98 / 100000 ≤ nu (v3H p) * v3H p ^ 4 := by
  have hH := S.hH
  have hH0 := S.H_pos
  refine ⟨nu_pos hH0, min_le_right _ _, ?_⟩
  have h4 : 0 < v3H p ^ 4 := by positivity
  unfold nu
  rcases min_choice (1 / v3H p ^ 4) (98 / (100000 * v3H p)) with h | h <;> rw [h]
  · rw [one_div, inv_mul_cancel₀ h4.ne']; norm_num
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : 1 ≤ v3H p ^ 3 := one_le_pow₀ (by linarith)
    nlinarith

theorem m0_bounds (S : SZ n k p) :
    (m0 n p : ℝ) ≤ n * nu (v3H p) / v3S0 n p ∧ n * nu (v3H p) / v3S0 n p - 1 ≤ m0 n p ∧
      10 ^ 20 ≤ (n : ℝ) * nu (v3H p) / v3S0 n p := by
  obtain ⟨h1, h2, h3⟩ := S.nu_bounds
  have hs := S.s0_pos
  have hn := S.n_pos
  refine ⟨Nat.floor_le (by positivity), ?_, ?_⟩
  · have := Nat.lt_floor_add_one ((n : ℝ) * nu (v3H p) / v3S0 n p)
    unfold m0; linarith
  · have hsq := S.s0_sq_le
    have hH4 : 10 ^ 60 * v3H p ^ 4 ≤ v3L n := S.Hpow (by norm_num)
    have hs2 := S.s0_ge
    have hL := S.L_pos
    have hH := S.hH
    have h5 : v3H p ^ 4 ≤ v3S0 n p := by nlinarith [pow_pos S.H_pos 4]
    have h6 : 98 / 100000 ≤ nu (v3H p) * v3S0 n p :=
      h3.trans (mul_le_mul_of_nonneg_left h5 h1.le)
    rw [le_div_iff₀ hs]
    calc 10 ^ 20 * v3S0 n p ≤ 10 ^ 30 * v3S0 n p * (98 / 100000) := by nlinarith
      _ ≤ 10 ^ 30 * v3S0 n p * (nu (v3H p) * v3S0 n p) := by gcongr
      _ = 10 ^ 30 * v3S0 n p ^ 2 * nu (v3H p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq h1.le

theorem sizes_ne (S : SZ n k p) : v3ACut n p ≠ v3ACut n p - 1 ∧ v3ACut n p ≠ v3ACut n p - 2 ∧
    v3ACut n p - 1 ≠ v3ACut n p - 2 := by
  have := S.a_nat; omega

/-- (142) in the form used for the cutoff, with a small margin. -/
theorem demand_le' (S : SZ n k p) :
    demand n k p {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} ≤ 32495 / 100000 * (m0 n p : ℝ) ∧
      10 ^ 6 ≤ m0 n p := by
  obtain ⟨m1, m2, m3⟩ := S.m0_bounds
  obtain ⟨hν, -, -⟩ := S.nu_bounds
  obtain ⟨e1, e2, e3⟩ := S.sizes_ne
  have ha := S.a_nat
  have hs := S.s0_pos
  have hsb := S.s0_big
  have hk := S.k_pos
  have hn := S.n_pos
  have hX := S.nu_bounds
  refine ⟨?_, by exact_mod_cast (show (10 ^ 6 : ℝ) ≤ m0 n p by linarith)⟩
  have p0 := S.pi_label (u := v3ACut n p) (r := 0) le_rfl (by norm_num) (by ring)
  have p1 := S.pi_label (u := v3ACut n p - 1) (r := 1) (by norm_num) (by norm_num)
    (by rw [Nat.cast_sub (by omega)]; norm_num)
  have p2 := S.pi_label (u := v3ACut n p - 2) (r := 2) (by norm_num) (by norm_num)
    (by rw [Nat.cast_sub (by omega)]; norm_num)
  have hE := Real.exp_pos (-(194 / 100 * (v3H p - 6)))
  have hnum := supply_num
  have hsup := supply_nu S.hH
  norm_num at p0 p1 p2 hnum
  have hsum : demand n k p {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2}
      ≤ k * (3249 / 10000 * nu (v3H p)) := by
    unfold demand
    rw [Finset.sum_insert (by simp [e1, e2]), Finset.sum_insert (by simp [e3]),
      Finset.sum_singleton, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hsup) hk.le
    have h1 := mul_le_mul_of_nonneg_right hnum hE.le
    norm_num at h1 ⊢
    linarith
  have hkn : (k : ℝ) * nu (v3H p) ≤ (1 + 1 / 10 ^ 10) * (n * nu (v3H p) / v3S0 n p) := by
    have h1 := S.s_bounds.1
    rw [le_div_iff₀ hk] at h1
    have h2 : (k : ℝ) ≤ (1 + 1 / 10 ^ 10) * (n / v3S0 n p) := by
      rw [mul_div_assoc', le_div_iff₀ hs]; nlinarith
    calc _ ≤ (1 + 1 / 10 ^ 10) * (n / v3S0 n p) * nu (v3H p) := by gcongr
      _ = _ := by ring
  linarith

/-- (142): the demand for labels is at most `0.325 m₀`, also with `m₀ - 1` in place of `m₀`. -/
theorem demand_le (S : SZ n k p) :
    demand n k p {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} ≤ 325 / 1000 * (m0 n p : ℝ) ∧
      1000 ≤ m0 n p := by
  obtain ⟨h1, h2⟩ := S.demand_le'
  have h3 : (10 ^ 6 : ℝ) ≤ m0 n p := by exact_mod_cast h2
  exact ⟨by linarith, by omega⟩

theorem demand_pred (S : SZ n k p) :
    demand n k p {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} ≤ 325 / 1000 * ((m0 n p - 1 : ℕ) : ℝ) ∧
      1000 ≤ m0 n p - 1 := by
  obtain ⟨h1, h2⟩ := S.demand_le'
  have h3 : (10 ^ 6 : ℝ) ≤ m0 n p := by exact_mod_cast h2
  refine ⟨?_, by omega⟩
  rw [Nat.cast_sub (by omega)]; push_cast; linarith

/-! ### Part 2: Prices (146) -/

theorem room (S : SZ n k p) : 2 * (v3ACut n p * (m0 n p + 1)) ≤ n := by
  obtain ⟨m1, -, -⟩ := S.m0_bounds
  obtain ⟨hν, hν2, -⟩ := S.nu_bounds
  have hs := S.s0_pos
  have hsH := S.s0_bigH
  have hn := S.n_pos
  have hH := S.hH
  have hsq := S.s0_sq_le
  have hsb := S.s0_big
  have ha : (v3ACut n p : ℝ) ≤ 2 * v3S0 n p := by have := S.aCut_loc.2.1; linarith
  have hν3 : nu (v3H p) ≤ 1 / 1000 := hν2.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have h1 : (m0 n p : ℝ) ≤ n / (1000 * v3S0 n p) := by
    refine m1.trans ?_
    rw [div_le_div_iff₀ hs (by positivity)]
    nlinarith [mul_pos hn hs]
  have h2 : (2 : ℝ) * (v3ACut n p * (m0 n p + 1)) ≤ n := by
    calc (2 : ℝ) * (v3ACut n p * (m0 n p + 1)) ≤ 2 * (2 * v3S0 n p * (n / (1000 * v3S0 n p) + 1)) := by
          gcongr
      _ = 4 * n / 1000 + 4 * v3S0 n p := by field_simp; norm_num
      _ ≤ n := by nlinarith
  exact_mod_cast h2

/-- (143): the worst fitting price is at most `n^{0.002}`. -/
theorem Qinv_le (S : SZ n k p) {u : ℕ} (hu : u ≤ v3ACut n p) :
    0 < Qfit n (n - v3ACut n p * m0 n p) u ∧
    (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ ≤ Real.exp (v3L n / 500) := by
  have hroom := S.room
  obtain ⟨m1, -, -⟩ := S.m0_bounds
  obtain ⟨hν, hν2, -⟩ := S.nu_bounds
  have hs := S.s0_pos
  have hsH := S.s0_bigH
  have hsb := S.s0_big
  have hsle := S.s0_bounds.2
  have hn := S.n_pos
  have hH := S.hH
  have hH0 := S.H_pos
  have hsq := S.s0_sq_le
  have hL := S.L_pos
  set a := v3ACut n p
  set m := m0 n p
  have hrm : 2 * (a * m) + 2 * a ≤ n := by have : a * (m + 1) = a * m + a := by ring
                                           omega
  have ha : (a : ℝ) ≤ (1 + 1 / 10 ^ 10) * v3S0 n p := by have := S.aCut_loc.2.1; linarith
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hd1 : (0 : ℝ) < ((n - a * m).descFactorial u : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show u ≤ n - a * m by omega)
  have hd2 : (0 : ℝ) < (n.descFactorial u : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show u ≤ n by omega)
  refine ⟨div_pos hd1 hd2, ?_⟩
  unfold Qfit
  rw [inv_div]
  set y : ℝ := (a * m + a) / n with hy
  have hy0 : 0 ≤ y := by positivity
  have hay : (a : ℝ) * y ≤ 1965 / 10 ^ 6 * v3L n := by
    have h1 : (a : ℝ) ^ 2 ≤ (1 + 1 / 10 ^ 9) * v3S0 n p ^ 2 := by
      calc (a : ℝ) ^ 2 ≤ ((1 + 1 / 10 ^ 10) * v3S0 n p) ^ 2 := pow_le_pow_left₀ ha0 ha 2
        _ = (1 + 1 / 10 ^ 10) ^ 2 * v3S0 n p ^ 2 := by ring
        _ ≤ _ := by gcongr; norm_num
    have h2 : (a : ℝ) * y = a ^ 2 * m / n + a ^ 2 / n := by rw [hy]; ring
    have h3 : (a : ℝ) ^ 2 * m / n ≤ (1 + 1 / 10 ^ 9) * (v3S0 n p * nu (v3H p)) := by
      rw [div_le_iff₀ hn]
      calc (a : ℝ) ^ 2 * m ≤ (1 + 1 / 10 ^ 9) * v3S0 n p ^ 2 * (n * nu (v3H p) / v3S0 n p) := by
            gcongr
        _ = _ := by field_simp
    have h4 : v3S0 n p * nu (v3H p) ≤ 196 / 10 ^ 5 * v3L n := by
      calc v3S0 n p * nu (v3H p) ≤ 2 * v3H p * v3L n * (98 / (100000 * v3H p)) := by gcongr
        _ = _ := by field_simp; ring
    have h5 : (a : ℝ) ^ 2 / n ≤ 1 := by rw [div_le_one hn]; nlinarith [sq_nonneg (v3S0 n p)]
    have := S.hL
    rw [h2]; linarith
  have hy1 : y ≤ 1 / 500 := by
    have h1 : 98 / (100000 * v3H p) ≤ 98 / 600000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h2 : (a : ℝ) * m ≤ (1 + 1 / 10 ^ 10) * v3S0 n p * (n * nu (v3H p) / v3S0 n p) := by gcongr
    have h3 : (1 + 1 / 10 ^ 10) * v3S0 n p * (n * nu (v3H p) / v3S0 n p)
        = (1 + 1 / 10 ^ 10) * (n * nu (v3H p)) := by field_simp
    have h4 : (a : ℝ) ≤ n / 10 ^ 10 := by nlinarith
    have h5 : (n : ℝ) * nu (v3H p) ≤ n * (98 / 600000) := by gcongr; exact hν2.trans h1
    rw [hy, div_le_iff₀ hn]; linarith
  have h1y : 0 < 1 - y := by linarith
  -- compare factor by factor
  have h1 : ((1 - y) * n) ^ u ≤ ((n - a * m).descFactorial u : ℝ) := by
    have h2 : ((n - a * m + 1 - u : ℕ) : ℝ) ^ u ≤ ((n - a * m).descFactorial u : ℝ) := by
      exact_mod_cast Nat.pow_sub_le_descFactorial (n - a * m) u
    refine le_trans ?_ h2
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h3 : (1 - y) * n = n - a * m - a := by rw [hy]; field_simp; ring
    rw [h3]
    have h4 : ((n - a * m + 1 - u : ℕ) : ℝ) = n - a * m + 1 - u := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    have : (u : ℝ) ≤ a := by exact_mod_cast hu
    rw [h4]; linarith
  have h2 : (n.descFactorial u : ℝ) ≤ (n : ℝ) ^ u := by exact_mod_cast Nat.descFactorial_le_pow n u
  calc (n.descFactorial u : ℝ) / ((n - a * m).descFactorial u : ℝ)
      ≤ (n : ℝ) ^ u / ((1 - y) * n) ^ u := by gcongr
    _ = (1 / (1 - y)) ^ u := by rw [← div_pow]; congr 1; field_simp
    _ ≤ Real.exp (y / (1 - y)) ^ u := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have : 1 / (1 - y) = y / (1 - y) + 1 := by field_simp; ring
        rw [this]; exact Real.add_one_le_exp _
    _ = Real.exp (u * (y / (1 - y))) := by rw [← Real.exp_natCast_mul]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have h3 : (u : ℝ) ≤ a := by exact_mod_cast hu
        rw [mul_div_assoc', div_le_iff₀ h1y]
        have : (u : ℝ) * y ≤ a * y := by gcongr
        nlinarith

/-- (146), with the exponent `1.002` in the last bound. -/
theorem price_bounds' (S : SZ n k p) {u : ℕ}
    (hu : u ∈ ({v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} : Finset ℕ)) :
    0 ≤ price n k p u ∧ price n k p u ≤ 3 * v3L n ∧
      v3Mu n p u * price n k p u ≤ n * Real.exp (v3L n / 500) := by
  have ha := S.a_nat
  have hloc := S.aCut_loc
  have hH := S.hH
  have hL := S.hL
  have hL0 := S.L_pos
  have hn := S.n_pos
  have hk := S.k_pos
  have hlogL := S.logL_ge
  have hsb := S.s0_big
  have hu' : u ≤ v3ACut n p ∧ v3ACut n p ≤ u + 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu; omega
  have hπ : v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u ≤ 1 := by
    have hc : (v3ACut n p : ℝ) ≤ u + 2 := by exact_mod_cast hu'.2
    have hc2 : (u : ℝ) ≤ v3ACut n p := by exact_mod_cast hu'.1
    refine (S.pi_label (u := u) (r := v3ACut n p - u) (by linarith) (by linarith) (by ring)).trans ?_
    have h1 : Real.exp (-((12 - ((v3ACut n p : ℝ) - u)) ^ 2 / 12)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := sq_nonneg (12 - ((v3ACut n p : ℝ) - u)); linarith)
    have h2 : Real.exp (-(194 / 100 * (v3H p - 6))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hπ0 := pi_pos (cap n p) (v3q p) ((n : ℝ) / k) u
  have hun : u ≤ n := hu'.1.trans hloc.2.2.2
  have hmu := S.mu_pos hun
  have hmu1 : 1 / Real.log (v3L n) ≤ v3Mu n p u := by
    refine hloc.2.2.1.trans (S.mu_anti ?_ hu'.1 hloc.2.2.2)
    have : (v3ACut n p : ℝ) ≤ u + 2 := by exact_mod_cast hu'.2
    linarith [hloc.1]
  obtain ⟨hQ0, hQ⟩ := S.Qinv_le hu'.1
  set Qi := (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ with hQi
  have hQi0 : 0 < Qi := inv_pos.mpr hQ0
  have hρ : rho n k p u = k * v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u / v3Mu n p u := rfl
  set π := v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u
  have hk4 : 4 * (k : ℝ) ≤ n := by
    have h1 := S.s_bounds.1
    rw [le_div_iff₀ hk] at h1; nlinarith
  set X := 2 * rho n k p u * Qi with hX
  have hX0 : 0 ≤ X := by rw [hX, hρ]; positivity
  have hP : price n k p u = Real.log (1 + X) := rfl
  have hμX : v3Mu n p u * X ≤ n * Real.exp (v3L n / 500) := by
    have e : v3Mu n p u * X = 2 * (k * π) * Qi := by rw [hX, hρ]; field_simp
    rw [e]
    have : 2 * (k * π) ≤ n := by nlinarith
    exact mul_le_mul this hQ hQi0.le hn.le
  rw [hP]
  refine ⟨Real.log_nonneg (by linarith), ?_, ?_⟩
  · rw [Real.log_le_iff_le_exp (by linarith)]
    have h1 : X ≤ v3L n * (n * Real.exp (v3L n / 500)) := by
      rw [div_le_iff₀ (by linarith)] at hmu1
      have h2 : Real.log (v3L n) ≤ v3L n := by linarith [Real.log_le_sub_one_of_pos hL0]
      calc X = 1 * X := (one_mul _).symm
        _ ≤ v3Mu n p u * Real.log (v3L n) * X := by gcongr
        _ = Real.log (v3L n) * (v3Mu n p u * X) := by ring
        _ ≤ _ := mul_le_mul h2 hμX (by positivity) hL0.le
    have h3 : v3L n * (n * Real.exp (v3L n / 500)) ≤ Real.exp (2 * v3L n + v3L n / 500) := by
      rw [show 2 * v3L n + v3L n / 500 = v3L n + (v3L n + v3L n / 500) by ring, Real.exp_add,
        Real.exp_add (v3L n) (v3L n / 500), S.exp_L]
      gcongr
      have := S.Lpow_n (i := 1) (by norm_num); rwa [pow_one] at this
    have h4 : Real.exp (2 * v3L n + v3L n / 500) + 1 ≤ Real.exp (3 * v3L n) := by
      have h5 : Real.exp (3 * v3L n) = Real.exp (2 * v3L n + v3L n / 500)
          * Real.exp (v3L n - v3L n / 500) := by rw [← Real.exp_add]; congr 1; ring
      have h6 := Real.add_one_le_exp (v3L n - v3L n / 500)
      have h7 : 1 ≤ Real.exp (2 * v3L n + v3L n / 500) := Real.one_le_exp (by positivity)
      rw [h5]; nlinarith
    linarith
  · have h1 : Real.log (1 + X) ≤ X := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + X by linarith)]
    calc v3Mu n p u * Real.log (1 + X) ≤ v3Mu n p u * X := by gcongr
      _ ≤ _ := hμX

/-- (146). -/
theorem price_bounds (S : SZ n k p) {u : ℕ}
    (hu : u ∈ ({v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} : Finset ℕ)) :
    0 ≤ price n k p u ∧ price n k p u ≤ 3 * v3L n ∧
      v3Mu n p u * price n k p u ≤ (n : ℝ) ^ (1003 / 1000 : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := S.price_bounds' hu
  refine ⟨h1, h2, h3.trans ?_⟩
  have hL0 := S.L_pos
  calc (n : ℝ) * Real.exp (v3L n / 500) = Real.exp (v3L n + v3L n / 500) := by
        rw [Real.exp_add, S.exp_L]
    _ ≤ Real.exp (v3L n * (1003 / 1000)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.rpow_def_of_pos S.n_pos]; rfl

/-! ### Part 3: The cutoff (147) -/

theorem card_matchingEdges {M : Finset (Finset (Fin n))}
    (hM : (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    (matchingEdges M).card = ∑ W ∈ M, W.card.choose 2 := by
  unfold matchingEdges
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun W _ => card_indepEdges W
  · intro x hx y hy hxy
    by_contra h
    rw [not_disjoint_indepEdges_iff] at h
    have h2 : Disjoint x y := hM hx hy hxy
    rw [Finset.disjoint_iff_inter_eq_empty] at h2
    rw [h2] at h; simp at h

/-- A matching is available in `G(n, p)` with probability `∏ (1 - p)^{C(|W|, 2)}`. -/
theorem avail_exp {M : Finset (Finset (Fin n))}
    (hM : (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    gnpExp n p (fun G => if matchingIndep G M then (1 : ℝ) else 0) = prM p M := by
  have h := gnpExp_indicator_disjoint_eq n p (matchingEdges M) (matchingEdges_subset_edgePairs M)
    (fun _ => (1 : ℝ))
  rw [gnpExp_const, mul_one, card_matchingEdges hM] at h
  unfold prM
  rw [← Finset.prod_pow_eq_pow_sum] at h
  rw [← h]
  unfold gnpExp
  refine Finset.sum_congr rfl fun G _ => ?_
  congr 1
  show (if matchingIndep G M then (1 : ℝ) else 0) = if Disjoint (matchingEdges M) G.edgeFinset then 1 else 0
  by_cases hc : matchingIndep G M
  · rw [ite_eq_left hc, ite_eq_left ((matchingIndep_iff_disjoint_edgeFinset G M).mp hc)]
  · rw [ite_eq_right hc, ite_eq_right fun h' => hc ((matchingIndep_iff_disjoint_edgeFinset G M).mpr h')]

theorem m0_le_mStar' (S : SZ n k p) : m0 n p ≤ mStar n p := m0_le_mStar S.s0_pos S.H_pos

/-- Pointwise bound for the discarded terms. -/
theorem flZ_diff_le (S : SZ n k p) (X : Finset (Finset (Fin n)))
    (hX : X ⊆ labels n (v3ACut n p)) :
    flZ (mStar n p) (wt n k p) X - flZ (m0 n p) (wt n k p) X
      ≤ ∑ t ∈ Finset.Ioc (m0 n p) (mStar n p),
          ∑ M ∈ mt n {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} t,
            wt n k p M * (if M ⊆ X then (1 : ℝ) else 0) := by
  have hle := S.m0_le_mStar'
  have h1 : matchingsIn (m0 n p) X ⊆ matchingsIn (mStar n p) X := fun M hM => by
    rw [mem_matchingsIn_iff] at hM ⊢; exact ⟨hM.1, hM.2.1, hM.2.2.trans hle⟩
  unfold flZ
  rw [← Finset.sum_sdiff h1, add_sub_cancel_right]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Ioc (m0 n p) (mStar n p)) (g := Finset.card)]
  · refine Finset.sum_le_sum fun t _ => ?_
    refine (Finset.sum_congr rfl fun M hM => ?_).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (f := fun M =>
        wt n k p M * (if M ⊆ X then (1 : ℝ) else 0)) ?_ fun M _ _ =>
          mul_nonneg (wt_pos _ _ _ _).le (by split_ifs <;> norm_num))
    · have h2 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hM).1).1
      rw [ite_eq_left (mem_matchingsIn_iff.mp h2).1, mul_one]
    · intro M hM
      obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hM
      obtain ⟨h4, h5, -⟩ := mem_matchingsIn_iff.mp (Finset.mem_sdiff.mp h2).1
      exact mem_mt.mpr ⟨by rw [← labels_eq_setsOf]; exact h4.trans hX, h5, h3⟩
  · intro M hM
    obtain ⟨h2, h3⟩ := Finset.mem_sdiff.mp hM
    obtain ⟨h4, h5, h6⟩ := mem_matchingsIn_iff.mp h2
    refine Finset.mem_Ioc.mpr ⟨?_, h6⟩
    by_contra hc
    exact h3 (mem_matchingsIn_iff.mpr ⟨h4, h5, not_lt.mp hc⟩)

theorem log_sub_le {A B w : ℝ} (hB : 0 < B) (hAB : B ≤ A) (hw : 0 < w) (hwB : w ≤ B) :
    Real.log A - Real.log B ≤ w⁻¹ * (A - B) := by
  rw [← Real.log_div (hB.trans_le hAB).ne' hB.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (hB.trans_le hAB) hB)).trans ?_
  have : A / B - 1 = B⁻¹ * (A - B) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hw hwB) (by linarith)

theorem flZ_ge_empty (m : ℕ) (X : Finset (Finset (Fin n))) :
    wt n k p ∅ ≤ flZ m (wt n k p) X :=
  Finset.single_le_sum (f := wt n k p) (fun M _ => (wt_pos _ _ _ M).le)
    (empty_mem_matchingsIn m X)

theorem flZ_mono (S : SZ n k p) (X : Finset (Finset (Fin n))) :
    flZ (m0 n p) (wt n k p) X ≤ flZ (mStar n p) (wt n k p) X := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun M _ _ => (wt_pos n k p M).le
  intro M hM
  rw [mem_matchingsIn_iff] at hM ⊢
  exact ⟨hM.1, hM.2.1, hM.2.2.trans S.m0_le_mStar'⟩

/-- (147). -/
theorem cutoff (S : SZ n k p) :
    gnpExp n p (fun G => F n k p G - Phi n k p G) ≤ Real.exp (-(m0 n p : ℝ) / 10) := by
  have hw := wt_pos n k p (∅ : Finset (Finset (Fin n)))
  obtain ⟨hD, hm⟩ := S.demand_le
  set U : Finset ℕ := {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} with hU
  have h1 : ∀ G : SimpleGraph (Fin n), F n k p G - Phi n k p G
      ≤ (wt n k p ∅)⁻¹ * ∑ t ∈ Finset.Ioc (m0 n p) (mStar n p), ∑ M ∈ mt n U t,
          wt n k p M * (if matchingIndep G M then (1 : ℝ) else 0) := by
    intro G
    refine (log_sub_le (flZ_pos (wt_pos n k p) _) (S.flZ_mono _) hw (flZ_ge_empty _ _)).trans ?_
    refine mul_le_mul_of_nonneg_left ((S.flZ_diff_le _ (Finset.filter_subset _ _)).trans ?_)
      (inv_pos.mpr hw).le
    refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun M _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (wt_pos _ _ _ _).le
    split_ifs with h2 h3
    · exact le_rfl
    · exact absurd (fun W hW => (Finset.mem_filter.mp (h2 hW)).2) h3
    · exact zero_le_one
    · exact le_rfl
  refine (gnpExp_mono S.hp0.le S.hp1.le h1).trans ?_
  rw [gnpExp_mul_const]
  have h2 : gnpExp n p (fun G => ∑ t ∈ Finset.Ioc (m0 n p) (mStar n p), ∑ M ∈ mt n U t,
        wt n k p M * (if matchingIndep G M then (1 : ℝ) else 0))
      = ∑ t ∈ Finset.Ioc (m0 n p) (mStar n p), ∑ M ∈ mt n U t, wt n k p M * prM p M := by
    rw [gnpExp_eq_powersetExp, fl_exp_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [fl_exp_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [fl_exp_const_mul, ← gnpExp_eq_powersetExp (n := n) p
      (fun G => if matchingIndep G M then (1 : ℝ) else 0), avail_exp (mem_mt.mp hM).2.1]
  rw [h2]
  have h3 : ∑ t ∈ Finset.Ioc (m0 n p) (mStar n p), ∑ M ∈ mt n U t, wt n k p M * prM p M
      ≤ ∑ t ∈ Finset.Ioc (m0 n p) (mStar n p), ∑ M ∈ mt n U t, ann n k p M := by
    refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun M hM => ?_
    refine mul_le_mul_of_nonneg_right (S.wt_le_annW ?_) (S.prM_pos M).le
    exact mt_sub (Finset.Subset.refl _) (by have := (Finset.mem_Ioc.mp ht).2; omega) hM
  have h4 := h3.trans (S.annealed_tail (Finset.Subset.refl _) le_rfl hm hD)
  rw [inv_mul_le_iff₀ hw]
  exact h4

/-- **Lemmas 13.1-13.3 for one triple `(n, k, p)`.** -/
theorem saddleFacts (S : SZ n k p) : SaddleFacts n k p where
  shift M hM := ⟨(S.mfacts hM).hi, (S.mfacts hM).lo⟩
  insert _ hM _ hW hdis hc := S.insert_two hM hW hdis hc
  room := ⟨S.room, by have := S.demand_le.2; omega⟩
  priceL _ hu := S.price_bounds hu
  cutoff := S.cutoff

end SZ

/-- **Seam of module 1**, proved. -/
theorem seamSaddle : SeamSaddle := fun C K₀ hC hK => by
  obtain ⟨L₀, h⟩ := reg_sz C K₀ hC hK
  exact ⟨L₀, fun n k p R => (h n k p R).saddleFacts⟩

/-- **Lemma 14.2 without hypotheses on the saddle**: for all `(n, k, p)` in the corridor with `L`
large, the reciprocal of the matching sum has mixed differences bounded with constant `8`. -/
theorem seamMixed_uncond (C K₀ : ℝ) (hC : 0 < C) (hK : 0 < K₀) :
    ∃ L₀ : ℝ, ∀ (n k : ℕ) (p : ℝ), Reg L₀ C K₀ n k p →
      ∀ (G : SimpleGraph (Fin n)) (B : ℝ) (i : ℕ), 0 < B → 1 ≤ i → i ≤ 2 →
        MixedHyp (recip (m0 n p) (wt n k p) (labels n (v3ACut n p)) G B i)
          (hwt (labels n (v3ACut n p)) G (fun W => price n k p W.card)) 8 := by
  obtain ⟨L₀, h⟩ := reg_sz C K₀ hC hK
  exact ⟨L₀, fun n k p R G B i hB h1 h2 =>
    seamMixed n k p (h n k p R).saddleFacts (h n k p R).m0_le_mStar' G B i hB h1 h2⟩

/-- **Lemmas 14.1 and 14.2 together, without `SaddleFacts`.** -/
theorem menu_two_row_replace_uncond (C K₀ : ℝ) (hC : 0 < C) (hK : 0 < K₀) :
    ∃ L₀ : ℝ, ∀ (n k : ℕ) (p : ℝ), Reg L₀ C K₀ n k p →
      ∀ (G : SimpleGraph (Fin n)) (B : ℝ), 0 < B → ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
      ∀ {α β κ κ' : Type} [Fintype α] [Fintype β] (R₁ : Row (Sym2 (Fin n)) α κ)
        (R₂ : Row (Sym2 (Fin n)) β κ') (a₁ a₂ : ℕ) (Δ₁ Δ₂ : ℝ),
        R₁.Small a₁ Δ₁ (hwt (labels n (v3ACut n p)) G fun W => price n k p W.card) →
        R₂.Small a₂ Δ₂ (hwt (labels n (v3ACut n p)) G fun W => price n k p W.card) →
        ∀ (𝒯 : Finset (Finset (Sym2 (Fin n)))) (μ : Finset (Sym2 (Fin n)) → ℝ),
          (∀ T ∈ 𝒯, 0 ≤ μ T) →
          let K := recip (m0 n p) (wt n k p) (labels n (v3ACut n p)) G B i
          let h := hwt (labels n (v3ACut n p)) G fun W => price n k p W.card
          (1 - (rowErr R₁ a₁ Δ₁ 8 h R₁.act + rowErr R₂ a₂ Δ₂ 8 h R₂.act)) * bitExp R₁ R₂ 𝒯 μ K
              ≤ hitExp R₁ R₂ ∅ ∅ 𝒯 μ K ∧
          hitExp R₁ R₂ ∅ ∅ 𝒯 μ K
              ≤ Real.exp (rowErr R₁ a₁ Δ₁ 8 h R₁.act + rowErr R₂ a₂ Δ₂ 8 h R₂.act)
                * bitExp R₁ R₂ 𝒯 μ K := by
  obtain ⟨L₀, h⟩ := reg_sz C K₀ hC hK
  exact ⟨L₀, fun n k p R G B hB i h1 h2 _ _ _ _ _ _ R₁ R₂ a₁ a₂ Δ₁ Δ₂ H₁ H₂ 𝒯 μ hμ =>
    menu_two_row_replace (h n k p R).saddleFacts (h n k p R).m0_le_mStar' G hB h1 h2 H₁ H₂ 𝒯 μ hμ⟩

end ChiGnpE2E.Corr
