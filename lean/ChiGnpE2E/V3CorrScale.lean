module

public import ChiGnpE2E.V3CorrLin
import Mathlib.Tactic

/-!
# Orders of Magnitude in the Corridor (`V3CorrScale`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The demand `k π_u` against `T = v3TwoLayerT`, the means `μ_{a - r}`, and the lower bound `A ≥ n^{0.24}` for
the fluctuation scale, at every phase.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem k_bounds (S : SZ n k p) :
    (n : ℝ) / (2 * v3S0 n p) ≤ k ∧ (k : ℝ) ≤ 11 / 10 * (n / v3S0 n p) ∧ (k : ℝ) ≤ n := by
  obtain ⟨h1, h2⟩ := S.s_bounds
  have hk := S.k_pos
  have hs := S.s0_pos
  have hsb := S.s0_big
  rw [le_div_iff₀ hk] at h1
  rw [div_le_iff₀ hk] at h2
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · rw [mul_div_assoc', le_div_iff₀ hs]; nlinarith
  · nlinarith

theorem sqrt_bounds (S : SZ n k p) :
    25 / 10 * Real.sqrt (v3H p) ≤ Real.sqrt (2 * Real.pi * v3H p) ∧
      Real.sqrt (2 * Real.pi * v3H p) ≤ 3 * Real.sqrt (v3H p) := by
  have hH0 := S.H_pos
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hH0.le]
    nlinarith [Real.pi_gt_d4]
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hH0.le]
    nlinarith [Real.pi_lt_d2]

theorem T_pos (S : SZ n k p) : 0 < v3TwoLayerT n p := by
  have := S.n_pos; have := S.L_pos; have := S.H_pos
  unfold v3TwoLayerT; positivity

theorem rpow_three_half (S : SZ n k p) : v3H p ^ (3 / 2 : ℝ) = v3H p * Real.sqrt (v3H p) := by
  have hH0 := S.H_pos
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hH0, Real.rpow_one, Real.sqrt_eq_rpow]

/-- `T` in terms of `n / s₀`. -/
theorem T_eq (S : SZ n k p) :
    v3TwoLayerT n p * Real.exp (2 * v3H p) * (v3L n * v3H p * Real.sqrt (v3H p)) = n := by
  have hL := S.L_pos
  have hH0 := S.H_pos
  have hs : 0 < Real.sqrt (v3H p) := Real.sqrt_pos.mpr hH0
  unfold v3TwoLayerT
  rw [S.rpow_three_half, show -2 * v3H p = -(2 * v3H p) by ring, Real.exp_neg]
  field_simp

/-- The Gaussian weight at distance `2H`. -/
noncomputable def xG (p : ℝ) : ℝ := Real.exp (-(2 * v3H p)) / Real.sqrt (v3H p)

theorem xG_pos (S : SZ n k p) : 0 < xG p :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr S.H_pos)

theorem T_xG (S : SZ n k p) :
    19 / 10 * (n / v3S0 n p * xG p) ≤ v3TwoLayerT n p ∧ v3TwoLayerT n p ≤ 2 * (n / v3S0 n p * xG p) := by
  have hH0 := S.H_pos
  have hL := S.L_pos
  have hs0 := S.s0_pos
  have hn := S.n_pos
  have hX0 := S.xG_pos
  have hrH : 0 < Real.sqrt (v3H p) := Real.sqrt_pos.mpr hH0
  have hHL : 0 < v3H p * v3L n := mul_pos hH0 hL
  have hT : v3TwoLayerT n p * (v3H p * v3L n) = n * xG p := by
    have h1 : v3TwoLayerT n p * (v3H p * v3L n)
        = v3TwoLayerT n p * Real.exp (2 * v3H p) * (v3L n * v3H p * Real.sqrt (v3H p))
          * ((Real.exp (2 * v3H p))⁻¹ / Real.sqrt (v3H p)) := by
      have := (Real.exp_pos (2 * v3H p)).ne'
      field_simp
    rw [h1, S.T_eq]; unfold xG; rw [Real.exp_neg]
  have hTx : v3TwoLayerT n p = n * xG p / (v3H p * v3L n) := by
    rw [eq_div_iff hHL.ne']; exact hT
  have h0 : 0 < n * xG p := by positivity
  constructor
  · rw [hTx, le_div_iff₀ hHL]
    calc 19 / 10 * (n / v3S0 n p * xG p) * (v3H p * v3L n)
        = n * xG p / v3S0 n p * (19 / 10 * (v3H p * v3L n)) := by ring
      _ ≤ n * xG p / v3S0 n p * v3S0 n p := mul_le_mul_of_nonneg_left S.s0_ge (by positivity)
      _ = _ := by field_simp
  · rw [hTx, div_le_iff₀ hHL]
    calc n * xG p = n * xG p / v3S0 n p * v3S0 n p := by field_simp
      _ ≤ n * xG p / v3S0 n p * (2 * v3H p * v3L n) :=
          mul_le_mul_of_nonneg_left S.s0_bounds.2 (by positivity)
      _ = _ := by ring

theorem sz_loc (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) :
    2 * v3H p - 201 / 100 ≤ (u : ℝ) - (n : ℝ) / k ∧ (u : ℝ) - (n : ℝ) / k ≤ 2 * v3H p + 101 / 100 := by
  obtain ⟨s1, s2⟩ := S.s_bounds
  obtain ⟨h1, h2, -, -⟩ := S.aCut_loc
  have ha := S.a_nat
  simp only [sz, Finset.mem_insert, Finset.mem_singleton] at hu
  have h3 : (u : ℝ) ≤ v3ACut n p := by exact_mod_cast (show u ≤ v3ACut n p by omega)
  have h4 : (v3ACut n p : ℝ) ≤ u + 2 := by exact_mod_cast (show v3ACut n p ≤ u + 2 by omega)
  constructor <;> linarith

theorem exp_num_d : 1 / 21 ≤ Real.exp (-3 : ℝ) ∧ Real.exp (411 / 100 : ℝ) ≤ 62 := by
  constructor
  · rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 3 ≤ (2.72 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  · refine le_of_pow_le_pow_left₀ (by norm_num : (9 : ℕ) ≠ 0) (by norm_num) ?_
    have : Real.exp (411 / 100 : ℝ) ^ 9 ≤ Real.exp 1 ^ 37 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_; norm_num
    refine this.trans ?_
    calc Real.exp 1 ^ 37 ≤ (2.72 : ℝ) ^ 37 :=
          pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num

/-- The extrapolated weight of a label size. -/
theorem pi_xG (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) :
    xG p / 70 ≤ v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u ∧
      v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u ≤ 26 * xG p := by
  have hH := S.hH
  have hH0 := S.H_pos
  obtain ⟨s1, s2⟩ := S.s_bounds
  have G := S.gaussReg (s' := (n : ℝ) / k) (h := cap n p) (by linarith) s2
    (by unfold cap; omega) (by unfold cap; omega)
  obtain ⟨β, B⟩ := G.sadB
  obtain ⟨q1, q2⟩ := S.sqrt_bounds
  obtain ⟨e3, e4⟩ := exp_num_d
  have hrH : 0 < Real.sqrt (v3H p) := Real.sqrt_pos.mpr hH0
  obtain ⟨y1, y2⟩ := S.sz_loc hu
  have hR : (u : ℝ) - (n : ℝ) / k ≤ Real.sqrt (v3L n) / 10 ^ 4 := by
    rw [le_div_iff₀ (by norm_num)]
    have := S.L_sqrt
    have h1 : 10 ^ 29 * v3H p ≤ Real.sqrt (v3L n) := by
      refine Real.le_sqrt_of_sq_le ?_
      have := S.Hpow (i := 2) (by norm_num); nlinarith
    linarith
  have hπlo := B.piLo u (by rw [abs_of_pos (by linarith)]; exact hR)
  have hπhi := B.piHi u
  rw [← S.q_eq] at hπlo hπhi
  set y := (u : ℝ) - (n : ℝ) / k with hy
  have hy0 : 0 < y := by linarith
  have hby : |β * y| ≤ 9 / 100 := by
    rw [abs_mul, abs_of_pos hy0]
    calc |β| * y ≤ 1 / (25 * v3H p) * (2 * v3H p + 101 / 100) :=
          mul_le_mul B.hβ y2 hy0.le (by positivity)
      _ ≤ _ := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨c1, c2⟩ := abs_le.mp hby
  have e : -y ^ 2 / (2 * v3H p) = -(y ^ 2 / (2 * v3H p)) := by ring
  have hE := Real.exp_pos (-(2 * v3H p))
  have g1 : Real.exp (-(2 * v3H p)) * (1 / 21) ≤ gw (v3H p) β y := by
    refine (mul_le_mul_of_nonneg_left e3 hE.le).trans ?_
    unfold gw
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : y ^ 2 / (2 * v3H p) ≤ 2 * v3H p + 28 / 10 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ hy0.le y2 2]
    rw [e]; linarith
  have g2 : gw (v3H p) β y ≤ Real.exp (-(2 * v3H p)) * 62 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e4 hE.le)
    unfold gw
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : 2 * v3H p - 402 / 100 ≤ y ^ 2 / (2 * v3H p) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (by linarith) y1 2]
    rw [e]; linarith
  have hX0 := S.xG_pos
  have hg0 := (gw_pos (v3H p) β y).le
  have hq0 : 0 < Real.sqrt (2 * Real.pi * v3H p) := by linarith
  unfold gd at hπlo hπhi
  constructor
  · refine le_trans ?_ hπlo
    have h1 : xG p / 63 ≤ gw (v3H p) β y / Real.sqrt (2 * Real.pi * v3H p) := by
      calc xG p / 63 = Real.exp (-(2 * v3H p)) * (1 / 21) / (3 * Real.sqrt (v3H p)) := by
            unfold xG; field_simp; norm_num
        _ ≤ _ := by gcongr
    linarith
  · refine hπhi.trans ?_
    have h1 : gw (v3H p) β y / Real.sqrt (2 * Real.pi * v3H p) ≤ 248 / 10 * xG p := by
      calc _ ≤ Real.exp (-(2 * v3H p)) * 62 / (25 / 10 * Real.sqrt (v3H p)) := by gcongr
        _ = _ := by unfold xG; field_simp; norm_num
    linarith

/-- The demand for one label size is between `T / 1000` and `40 T`. -/
theorem dem_T (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) :
    v3TwoLayerT n p / 1000 ≤ dem n k p u ∧ dem n k p u ≤ 40 * v3TwoLayerT n p := by
  obtain ⟨t1, t2⟩ := S.T_xG
  obtain ⟨p1, p2⟩ := S.pi_xG hu
  obtain ⟨k1, k2, -⟩ := S.k_bounds
  have hs0 := S.s0_pos
  have hn := S.n_pos
  have hk := S.k_pos
  have hX0 := S.xG_pos
  have hw : 0 < (n : ℝ) / v3S0 n p := by positivity
  have k1' : (n : ℝ) / v3S0 n p / 2 ≤ k := by
    refine le_trans (le_of_eq ?_) k1; field_simp
  unfold dem
  set w := (n : ℝ) / v3S0 n p
  have hwX : 0 < w * xG p := by positivity
  constructor
  · calc _ ≤ w / 2 * (xG p / 70) := by linarith
      _ ≤ _ := by gcongr
  · calc _ ≤ 11 / 10 * w * (26 * xG p) := by
          refine mul_le_mul k2 p2 (pi_pos _ _ _ _).le (by positivity)
      _ ≤ _ := by linarith

theorem demand_eq (n k : ℕ) (p : ℝ) (U : Finset ℕ) : demand n k p U = ∑ u ∈ U, dem n k p u := rfl

theorem demand_T (S : SZ n k p) : demand n k p (sz n p) ≤ 120 * v3TwoLayerT n p := by
  rw [demand_eq]
  have hT := S.T_pos
  have hc : ((sz n p).card : ℝ) ≤ 3 := by unfold sz; exact_mod_cast Finset.card_le_three
  calc _ ≤ ∑ _u ∈ sz n p, 40 * v3TwoLayerT n p := Finset.sum_le_sum fun u hu => (S.dem_T hu).2
    _ = (sz n p).card * (40 * v3TwoLayerT n p) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * (40 * v3TwoLayerT n p) := by gcongr
    _ = _ := by ring

/-- `T = n^{1 - o(1)}`. -/
theorem T_ge (S : SZ n k p) :
    Real.exp (9999 / 10000 * v3L n) ≤ v3TwoLayerT n p ∧ v3TwoLayerT n p ≤ n := by
  have hH0 := S.H_pos
  have hH := S.hH
  have hL := S.L_pos
  have hHL := S.HL
  have hT := S.T_pos
  have h := S.T_eq
  have hr1 : 1 ≤ Real.sqrt (v3H p) := Real.one_le_sqrt.mpr (by linarith)
  have hL1 := S.hL
  constructor
  · have h1 : v3L n * v3H p * Real.sqrt (v3H p) ≤ Real.exp (3 * (v3L n / 10 ^ 29)) := by
      have h2 : Real.sqrt (v3H p) ≤ v3H p := by
        rw [Real.sqrt_le_iff]; exact ⟨hH0.le, by nlinarith⟩
      have h3 : v3H p ≤ v3L n := by linarith
      have h4 : v3L n * v3H p * Real.sqrt (v3H p) ≤ v3L n ^ 3 := by
        calc _ ≤ v3L n * v3L n * v3L n := by gcongr; exact h2.trans h3
          _ = _ := by ring
      have h5 : v3L n ^ 3 = Real.exp (3 * Real.log (v3L n)) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hL]
      rw [h5] at h4
      exact h4.trans (Real.exp_le_exp.mpr (by linarith [S.logL]))
    have h6 : (n : ℝ) ≤ v3TwoLayerT n p * Real.exp (2 * v3H p) * Real.exp (3 * (v3L n / 10 ^ 29)) := by
      rw [← h]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h7 : Real.exp (9999 / 10000 * v3L n) * (Real.exp (2 * v3H p) * Real.exp (3 * (v3L n / 10 ^ 29)))
        ≤ n := by
      rw [← Real.exp_add, ← Real.exp_add, ← S.exp_L]
      exact Real.exp_le_exp.mpr (by linarith)
    have h8 : 0 < Real.exp (2 * v3H p) * Real.exp (3 * (v3L n / 10 ^ 29)) := by positivity
    refine le_of_mul_le_mul_right ?_ h8
    calc _ ≤ _ := h7
      _ ≤ _ := h6
      _ = _ := by ring
  · have h1 : 1 ≤ Real.exp (2 * v3H p) := Real.one_le_exp (by linarith)
    have h2 : 1 ≤ v3L n * v3H p * Real.sqrt (v3H p) := by
      have : 1 ≤ v3L n * v3H p := by nlinarith
      nlinarith
    calc v3TwoLayerT n p = v3TwoLayerT n p * 1 * 1 := by ring
      _ ≤ v3TwoLayerT n p * Real.exp (2 * v3H p) * (v3L n * v3H p * Real.sqrt (v3H p)) := by gcongr
      _ = _ := h

/-- `log μ_{a - r} = L (x + r) + o(L)`. -/
theorem mu_next (S : SZ n k p) {r : ℕ} (hr : r ≤ 2) :
    |Real.log (v3Mu n p (v3ACut n p - r)) - Real.log (v3Mu n p (v3ACut n p)) - r * v3L n|
      ≤ v3L n / 10 ^ 10 := by
  have hH := S.hH
  have hH0 := S.H_pos
  have hL := S.L_pos
  have hHL := S.HL
  have hloc := S.aCut_loc
  have ha := S.a_nat
  have hlogL := S.logL
  have hs1 := S.s0_bounds
  have hrr : (r : ℝ) ≤ 2 := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hc : ((v3ACut n p - r : ℕ) : ℝ) = v3ACut n p - r := by rw [Nat.cast_sub (by omega)]
  have h1 := abs_le.mp (S.logMu (j := v3ACut n p) (by rw [abs_le]; constructor <;> linarith))
  have h2 := abs_le.mp (S.logMu (j := v3ACut n p - r) (by rw [hc, abs_le]; constructor <;> linarith))
  rw [hc] at h2
  set a : ℝ := (v3ACut n p : ℝ)
  set δ := v3S0 n p + 2 * v3H p + 1 - a with hδ
  have e : (a - r) / (2 * v3H p) * (v3S0 n p + 2 * v3H p + 1 - (a - r)) - a / (2 * v3H p) * δ
      = r * (a / (2 * v3H p)) - r * (δ + r) / (2 * v3H p) := by rw [hδ]; field_simp; ring
  have h3 : |a / (2 * v3H p) - v3L n| ≤ v3L n / 10 ^ 20 := by
    have h4 : a / (2 * v3H p) - v3L n = (a - 2 * v3H p * v3L n) / (2 * v3H p) := by field_simp
    rw [h4, abs_div, abs_of_pos (show 0 < 2 * v3H p by positivity), div_le_iff₀ (by positivity), abs_le]
    have : 0 < v3H p * v3L n := by positivity
    constructor <;> nlinarith [hloc.1, hloc.2.1]
  have h5 : |(r : ℝ) * (δ + r) / (2 * v3H p)| ≤ 1 := by
    rw [abs_div, abs_of_pos (show 0 < 2 * v3H p by positivity), div_le_one (by positivity), abs_mul,
      abs_of_nonneg hr0]
    have : |δ + r| ≤ 4 := by rw [abs_le]; constructor <;> linarith [hloc.1, hloc.2.1]
    calc (r : ℝ) * |δ + r| ≤ 2 * 4 := by gcongr
      _ ≤ _ := by linarith
  obtain ⟨m1, m2⟩ := abs_le.mp h3
  obtain ⟨m3, m4⟩ := abs_le.mp h5
  have m5 : |(r : ℝ) * (a / (2 * v3H p) - v3L n)| ≤ 2 * (v3L n / 10 ^ 20) := by
    rw [abs_mul, abs_of_nonneg hr0]; gcongr
  obtain ⟨m6, m7⟩ := abs_le.mp m5
  have := S.hL
  rw [abs_le]; constructor <;> linarith

theorem mu_a (S : SZ n k p) :
    -(v3L n / 10 ^ 10) ≤ Real.log (v3Mu n p (v3ACut n p)) ∧
      Real.log (v3Mu n p (v3ACut n p)) ≤ 101 / 100 * v3L n := by
  have hH := S.hH
  have hH0 := S.H_pos
  have hL := S.L_pos
  have hHL := S.HL
  have hloc := S.aCut_loc
  have hlogL := S.logL
  have hs1 := S.s0_bounds
  constructor
  · have h1 := Real.log_le_log (one_div_pos.mpr (by linarith [S.logL_ge])) hloc.2.2.1
    rw [one_div, Real.log_inv] at h1
    have h2 : Real.log (Real.log (v3L n)) ≤ Real.log (v3L n) := by
      have := Real.log_le_sub_one_of_pos (show 0 < Real.log (v3L n) by linarith [S.logL_ge]); linarith
    linarith
  · have h1 := (abs_le.mp (S.logMu (j := v3ACut n p) (by rw [abs_le]; constructor <;> linarith))).2
    have h2 : (v3ACut n p : ℝ) / (2 * v3H p) ≤ 1001 / 1000 * v3L n := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left S.hL hH0.le
      linarith [hloc.2.1, hs1.2]
    have h3 : (v3ACut n p : ℝ) / (2 * v3H p) * (v3S0 n p + 2 * v3H p + 1 - v3ACut n p)
        ≤ 1001 / 1000 * v3L n * (1 + 1 / 10 ^ 4) := by
      have h4 : v3S0 n p + 2 * v3H p + 1 - v3ACut n p ≤ 1 + 1 / 10 ^ 4 := by linarith [hloc.1]
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
      gcongr
    linarith

theorem log_half {ρ : ℝ} (hρ : 0 ≤ ρ) : min ρ 1 / 2 ≤ Real.log (1 + ρ) := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + ρ by linarith)
  refine le_trans ?_ h
  have e : 1 - (1 + ρ)⁻¹ = ρ / (1 + ρ) := by field_simp; ring
  rw [e, le_div_iff₀ (by linarith)]
  rcases le_total ρ 1 with h1 | h1
  · rw [min_eq_left h1]; nlinarith
  · rw [min_eq_right h1]; linarith

/-- The layer variance `μ_u log²(1 + ρ_u)`. -/
noncomputable def lay (n k : ℕ) (p : ℝ) (u : ℕ) : ℝ := v3Mu n p u * Real.log (1 + rho n k p u) ^ 2

theorem lay_lower (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) {α β : ℝ}
    (h1 : α * v3L n ≤ Real.log (v3Mu n p u)) (h2 : Real.log (v3Mu n p u) ≤ β * v3L n) :
    min (Real.exp (α * v3L n)) (Real.exp ((19995 / 10000 - β) * v3L n)) / 10 ^ 7 ≤ lay n k p u := by
  have hun : u ≤ n := (sz_le hu).trans S.aCut_loc.2.2.2
  have hmu := S.mu_pos hun
  have hρ := S.rho_pos hu
  have hd := (S.dem_T hu).1
  have hT := S.T_ge.1
  have hL := S.L_pos
  have hdp := S.dem_pos u
  have a1 : Real.exp (α * v3L n) ≤ v3Mu n p u := by
    rw [← Real.exp_log hmu]; exact Real.exp_le_exp.mpr h1
  have a2 : v3Mu n p u ≤ Real.exp (β * v3L n) := by
    rw [← Real.exp_log hmu]; exact Real.exp_le_exp.mpr h2
  have h3 := log_half hρ.le
  have h4 : 0 ≤ min (rho n k p u) 1 / 2 := by have := le_min hρ.le zero_le_one; linarith
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h3 2) hmu.le
  refine le_trans ?_ h5
  have hd2 : Real.exp (19998 / 10000 * v3L n) / 10 ^ 6 ≤ dem n k p u ^ 2 := by
    have h6 : Real.exp (9999 / 10000 * v3L n) / 1000 ≤ dem n k p u := by
      refine le_trans ?_ hd; gcongr
    have h7 := pow_le_pow_left₀ (by positivity) h6 2
    refine le_trans (le_of_eq ?_) h7
    rw [div_pow, ← Real.exp_natCast_mul]
    congr 1
    · congr 1; push_cast; ring
    · norm_num
  rcases le_total (rho n k p u) 1 with h6 | h6
  · rw [min_eq_left h6]
    have e : v3Mu n p u * (rho n k p u / 2) ^ 2 = dem n k p u ^ 2 / v3Mu n p u / 4 := by
      rw [rho_eq]; field_simp; norm_num
    rw [e]
    have h7 : Real.exp ((19995 / 10000 - β) * v3L n) / 10 ^ 7 * 4 ≤ dem n k p u ^ 2 / v3Mu n p u := by
      rw [le_div_iff₀ hmu]
      calc _ ≤ Real.exp ((19995 / 10000 - β) * v3L n) / 10 ^ 7 * 4 * Real.exp (β * v3L n) := by gcongr
        _ = Real.exp (19995 / 10000 * v3L n) * 4 / 10 ^ 7 := by
            rw [show 19995 / 10000 * v3L n = (19995 / 10000 - β) * v3L n + β * v3L n by ring, Real.exp_add]
            ring
        _ ≤ Real.exp (19998 / 10000 * v3L n) / 10 ^ 6 := by
            have : Real.exp (19995 / 10000 * v3L n) ≤ Real.exp (19998 / 10000 * v3L n) :=
              Real.exp_le_exp.mpr (by linarith)
            have := Real.exp_pos (19998 / 10000 * v3L n)
            linarith
        _ ≤ _ := hd2
    have := min_le_right (Real.exp (α * v3L n)) (Real.exp ((19995 / 10000 - β) * v3L n))
    linarith
  · rw [min_eq_right h6]
    have := min_le_left (Real.exp (α * v3L n)) (Real.exp ((19995 / 10000 - β) * v3L n))
    have := Real.exp_pos (α * v3L n)
    linarith

/-- The fluctuation scale `A` at the test value `k`, with cap `d = α₊ - 3`. -/
noncomputable def AA (n k : ℕ) (p : ℝ) : ℝ := scaleA (cap n p) n k p

theorem AA_sq (S : SZ n k p) :
    AA n k p ^ 2 = lay n k p (v3ACut n p) + lay n k p (v3ACut n p - 1) := by
  unfold AA scaleA
  rw [Real.sq_sqrt (Finset.sum_nonneg fun u _ => mul_nonneg (v3Mu_nonneg n u S.hp1.le) (sq_nonneg _)),
    Finset.sum_pair S.sizes_ne.1]
  rfl

theorem lay_nonneg (S : SZ n k p) (u : ℕ) : 0 ≤ lay n k p u :=
  mul_nonneg (v3Mu_nonneg n u S.hp1.le) (sq_nonneg _)

/-- **`A ≥ n^{0.24}` at every phase.** -/
theorem AA_ge (S : SZ n k p) : Real.exp (24 / 100 * v3L n) ≤ AA n k p := by
  have hL := S.hL
  have hL0 := S.L_pos
  have ha : v3ACut n p ∈ sz n p := by simp [sz]
  have hb : v3ACut n p - 1 ∈ sz n p := by simp [sz]
  obtain ⟨m1, m2⟩ := S.mu_a
  have m3 := abs_le.mp (S.mu_next (r := 1) (by norm_num))
  push_cast at m3
  have key : Real.exp (49 / 100 * v3L n) / 10 ^ 7 ≤ AA n k p ^ 2 := by
    rw [S.AA_sq]
    have l1 := S.lay_nonneg (k := k) (v3ACut n p)
    have l2 := S.lay_nonneg (k := k) (v3ACut n p - 1)
    rcases le_total (1 / 2 * v3L n) (Real.log (v3Mu n p (v3ACut n p))) with h | h
    · have h1 := S.lay_lower ha (α := 1 / 2) (β := 101 / 100) h m2
      have h2 : Real.exp (49 / 100 * v3L n)
          ≤ min (Real.exp (1 / 2 * v3L n)) (Real.exp ((19995 / 10000 - 101 / 100) * v3L n)) :=
        le_min (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by nlinarith))
      have h3 := div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ 10 ^ 7 by norm_num)
      linarith
    · have h1 := S.lay_lower hb (α := 99 / 100) (β := 1501 / 1000) (by linarith [m3.1]) (by linarith [m3.2])
      have h2 : Real.exp (49 / 100 * v3L n)
          ≤ min (Real.exp (99 / 100 * v3L n)) (Real.exp ((19995 / 10000 - 1501 / 1000) * v3L n)) :=
        le_min (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by nlinarith))
      have h3 := div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ 10 ^ 7 by norm_num)
      linarith
  have h0 : 0 ≤ AA n k p := Real.sqrt_nonneg _
  refine le_of_sq_le_sq ?_ h0
  refine le_trans ?_ key
  rw [← Real.exp_natCast_mul, le_div_iff₀ (by norm_num)]
  have e : Real.exp (49 / 100 * v3L n) = Real.exp ((2 : ℕ) * (24 / 100 * v3L n)) * Real.exp (v3L n / 100) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  linarith [Real.add_one_le_exp (v3L n / 100)]

/-- The third layer is negligible. -/
theorem lay_third (S : SZ n k p) : lay n k p (v3ACut n p - 2) ≤ Real.exp (v3L n / 50) := by
  have hu : v3ACut n p - 2 ∈ sz n p := by simp [sz]
  have hun : v3ACut n p - 2 ≤ n := (sz_le hu).trans S.aCut_loc.2.2.2
  have hmu := S.mu_pos hun
  have hρ := S.rho_pos hu
  have hL := S.L_pos
  have hL1 := S.hL
  have m1 := S.mu_a.1
  have m3 := (abs_le.mp (S.mu_next (r := 2) le_rfl)).1
  push_cast at m3
  have h1 : Real.log (1 + rho n k p (v3ACut n p - 2)) ≤ rho n k p (v3ACut n p - 2) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + rho n k p (v3ACut n p - 2) by linarith)]
  have h0 : 0 ≤ Real.log (1 + rho n k p (v3ACut n p - 2)) := Real.log_nonneg (by linarith)
  have h2 : lay n k p (v3ACut n p - 2) ≤ dem n k p (v3ACut n p - 2) ^ 2 / v3Mu n p (v3ACut n p - 2) := by
    unfold lay
    calc _ ≤ v3Mu n p (v3ACut n p - 2) * rho n k p (v3ACut n p - 2) ^ 2 := by gcongr
      _ = _ := by rw [rho_eq]; field_simp
  refine h2.trans ?_
  have h3 : dem n k p (v3ACut n p - 2) ≤ 40 * Real.exp (v3L n) := by
    rw [S.exp_L]; refine (S.dem_T hu).2.trans ?_; have := S.T_ge.2; linarith
  have h4 : Real.exp (199 / 100 * v3L n) ≤ v3Mu n p (v3ACut n p - 2) := by
    rw [← Real.exp_log hmu]; exact Real.exp_le_exp.mpr (by linarith)
  rw [div_le_iff₀ hmu]
  have hd0 := S.dem_pos (v3ACut n p - 2)
  calc _ ≤ (40 * Real.exp (v3L n)) ^ 2 := by gcongr
    _ = 1600 * Real.exp (2 * v3L n) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; norm_num
    _ ≤ Real.exp (v3L n / 100) * Real.exp (2 * v3L n) := by
        gcongr; linarith [Real.add_one_le_exp (v3L n / 100)]
    _ = Real.exp (v3L n / 50) * Real.exp (199 / 100 * v3L n) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by gcongr

/-! ### The mean of `𝔉_k`, second half of (147) -/

theorem flZ_le_sum (X : Finset (Finset (Fin n))) (hX : X ⊆ labels n (v3ACut n p)) :
    flZ (mStar n p) (wt n k p) X
      ≤ ∑ t ∈ Finset.range (mStar n p + 1),
          ∑ M ∈ mt n {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} t,
            wt n k p M * (if M ⊆ X then (1 : ℝ) else 0) := by
  unfold flZ
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (mStar n p + 1)) (g := Finset.card)]
  · refine Finset.sum_le_sum fun t _ => ?_
    refine (Finset.sum_congr rfl fun M hM => ?_).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (f := fun M =>
        wt n k p M * (if M ⊆ X then (1 : ℝ) else 0)) ?_ fun M _ _ =>
          mul_nonneg (wt_pos _ _ _ _).le (by split_ifs <;> norm_num))
    · rw [ite_eq_left (mem_matchingsIn_iff.mp (Finset.mem_filter.mp hM).1).1, mul_one]
    · intro M hM
      obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hM
      obtain ⟨h4, h5, -⟩ := mem_matchingsIn_iff.mp h2
      exact mem_mt.mpr ⟨by rw [← labels_eq_setsOf]; exact h4.trans hX, h5, h3⟩
  · intro M hM
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_matchingsIn_iff.mp hM).2.2)

/-- **(147), second half**: `S(n, k) ≤ E 𝔉_k ≤ S(n, k) + O(T)`, where `e^{S(n, k)}` is the weight of the
empty matching. -/
theorem mean_bounds (S : SZ n k p) :
    Real.log (wt n k p ∅) ≤ gnpExp n p (F n k p) ∧
      gnpExp n p (F n k p) ≤ Real.log (wt n k p ∅) + 120 * v3TwoLayerT n p := by
  have hw := wt_pos n k p (∅ : Finset (Finset (Fin n)))
  obtain ⟨e1, e2, e3⟩ := S.sizes_ne
  set U : Finset ℕ := {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} with hU
  constructor
  · calc _ = gnpExp n p (fun _ => Real.log (wt n k p ∅)) := (gnpExp_const _ _).symm
      _ ≤ _ := gnpExp_mono S.hp0.le S.hp1.le fun G => Real.log_le_log hw (flZ_ge_empty _ _)
  set c := wt n k p ∅ * Real.exp (demand n k p U) with hc
  have hc0 : 0 < c := by positivity
  have hD : demand n k p U ≤ 120 * v3TwoLayerT n p := by
    have h1 : demand n k p U = ∑ u ∈ U, dem n k p u := rfl
    rw [h1]
    calc _ ≤ ∑ _u ∈ U, 40 * v3TwoLayerT n p := Finset.sum_le_sum fun u hu => (S.dem_T hu).2
      _ ≤ 3 * (40 * v3TwoLayerT n p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have h2 : (U.card : ℝ) ≤ 3 := by exact_mod_cast Finset.card_le_three
          have := S.T_pos; gcongr
      _ = _ := by ring
  -- `log x ≤ log c + x / c - 1`
  have h1 : ∀ G : SimpleGraph (Fin n), F n k p G
      ≤ c⁻¹ * (∑ t ∈ Finset.range (mStar n p + 1), ∑ M ∈ mt n U t,
          wt n k p M * (if matchingIndep G M then (1 : ℝ) else 0)) + (Real.log c - 1) := by
    intro G
    have hZ : 0 < flZ (mStar n p) (wt n k p) (avail n p G) := flZ_pos (wt_pos n k p) _
    have h2 := Real.log_le_sub_one_of_pos (div_pos hZ hc0)
    rw [Real.log_div hZ.ne' hc0.ne', div_eq_inv_mul] at h2
    have h3 : flZ (mStar n p) (wt n k p) (avail n p G)
        ≤ ∑ t ∈ Finset.range (mStar n p + 1), ∑ M ∈ mt n U t,
          wt n k p M * (if matchingIndep G M then (1 : ℝ) else 0) := by
      refine (flZ_le_sum _ (Finset.filter_subset _ _)).trans ?_
      refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun M _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (wt_pos _ _ _ _).le
      split_ifs with h2 h3
      · exact le_rfl
      · exact absurd (fun W hW => (Finset.mem_filter.mp (h2 hW)).2) h3
      · exact zero_le_one
      · exact le_rfl
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hc0).le
    unfold F; linarith
  refine (gnpExp_mono S.hp0.le S.hp1.le h1).trans ?_
  rw [gnpExp_add, gnpExp_const, gnpExp_mul_const]
  have h2 : gnpExp n p (fun G => ∑ t ∈ Finset.range (mStar n p + 1), ∑ M ∈ mt n U t,
        wt n k p M * (if matchingIndep G M then (1 : ℝ) else 0))
      = ∑ t ∈ Finset.range (mStar n p + 1), ∑ M ∈ mt n U t, wt n k p M * prM p M := by
    rw [gnpExp_eq_powersetExp, fl_exp_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [fl_exp_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [fl_exp_const_mul, ← gnpExp_eq_powersetExp (n := n) p
      (fun G => if matchingIndep G M then (1 : ℝ) else 0), avail_exp (mem_mt.mp hM).2.1]
  have h3 : ∑ t ∈ Finset.range (mStar n p + 1), ∑ M ∈ mt n U t, wt n k p M * prM p M ≤ c := by
    calc _ ≤ ∑ t ∈ Finset.range (mStar n p + 1), ∑ M ∈ mt n U t, ann n k p M := by
          refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun M hM => ?_
          refine mul_le_mul_of_nonneg_right (S.wt_le_annW ?_) (S.prM_pos M).le
          exact mt_sub (Finset.Subset.refl _) (by have := Finset.mem_range.mp ht; omega) hM
      _ ≤ ∑ t ∈ Finset.range (mStar n p + 1), wt n k p ∅ * (demand n k p U ^ t / (t.factorial : ℝ)) :=
          Finset.sum_le_sum fun t ht => S.annealed (Finset.Subset.refl _)
            (by have := Finset.mem_range.mp ht; omega)
      _ ≤ c := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg ?_ _) hw.le
          exact Finset.sum_nonneg fun u _ => (S.dem_pos u).le
  rw [h2]
  have h4 : c⁻¹ * ∑ t ∈ Finset.range (mStar n p + 1), ∑ M ∈ mt n U t, wt n k p M * prM p M ≤ 1 := by
    rw [inv_mul_le_iff₀ hc0, mul_one]; exact h3
  have h5 : Real.log c = Real.log (wt n k p ∅) + demand n k p U := by
    rw [hc, Real.log_mul hw.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

end SZ

end ChiGnpE2E.Corr
