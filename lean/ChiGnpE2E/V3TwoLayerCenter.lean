module

public import ChiGnpE2E.V3TwoLayerSetup
import Mathlib.Tactic

/-!
# The Deterministic Centre of the Two-Layer Gaussian Law (`V3TwoLayerCenter`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

1. `V3Base`: standing hypotheses on `(n, p)` alone, with the size facts used throughout.
2. `v3SInt_step_approx`: one extra colour changes `S(v, l)` by `D + O(H L)`.
3. `v3MeanLogR_step`, `v3MeanLogR_bounds`: the same for `E[log ℜ_k]`, and
   `S(n, k) ≤ E[log ℜ_k] ≤ S(n, k) + O(T)`.
4. `v3TLCenter`: the unique zero `z_n` of (the piecewise linear interpolation of)
   `k ↦ E[log ℜ_k] - J₀` in the central band, and `v3TLCenter_spec`, its quantitative description.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Standing hypotheses and size facts -/

/-- Standing hypotheses of Section 12 on `(n, p)`. -/
structure V3Base (n : ℕ) (p : ℝ) : Prop where
  hL : (10 : ℝ) ^ 110 ≤ v3L n
  hp0 : 0 < p
  hp1 : p ≤ 1 / 2
  hH_lo : max (10 ^ 100 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p
  hH_hi : v3H p ≤ v3L n / 2
  hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ)

theorem V3Reg.base {n k : ℕ} {p : ℝ} (h : V3Reg n k p) : V3Base n p :=
  ⟨h.hL, h.hp0, h.hp1, h.hH_lo, h.hH_hi, h.hL_n⟩

theorem V3Base.reg {n k : ℕ} {p : ℝ} (h : V3Base n p) (hk1 : 1 ≤ k)
    (hb : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2) : V3Reg n k p :=
  ⟨h.hL, h.hp0, h.hp1, h.hH_lo, h.hH_hi, h.hL_n, hk1, hb⟩

/-- Size facts for the basic parameters. -/
structure V3Sizes (n : ℕ) (p : ℝ) : Prop where
  L_pos : 0 < v3L n
  L_big : (10 : ℝ) ^ 110 ≤ v3L n
  H_big : (10 : ℝ) ^ 100 ≤ v3H p
  H_le : v3H p ≤ v3L n / 2
  logL_pos : 0 < Real.log (v3L n)
  logL_le_H : 100 * Real.log (v3L n) ≤ v3H p
  logL_le_L : 200 * Real.log (v3L n) ≤ v3L n
  n_pos : (0 : ℝ) < (n : ℝ)
  n_eq : (n : ℝ) = Real.exp (v3L n)
  n_ge : (v3L n) ^ 200 ≤ (n : ℝ)
  expH : (v3L n) ^ 100 * Real.exp (-v3H p) ≤ 1
  q_eq : v3q p = 1 / v3H p
  s0_lo : (197 / 100 : ℝ) * (v3H p * v3L n) ≤ v3S0 n p
  s0_hi : v3S0 n p ≤ 2 * (v3H p * v3L n)
  D_lo : (194 / 100 : ℝ) * (v3H p * (v3L n) ^ 2) ≤ v3D n p
  D_hi : v3D n p ≤ 2 * (v3H p * (v3L n) ^ 2)
  D_eq : v3D n p = v3q p * (v3S0 n p) ^ 2 / 2
  a_lo : v3S0 n p + 2 * v3H p - 4 ≤ (v3ACut n p : ℝ)
  a_hi : (v3ACut n p : ℝ) ≤ v3S0 n p + 2 * v3H p + 4
  a_leL2 : (v3ACut n p : ℝ) ≤ 2 * (v3L n) ^ 2
  a_ge : 10 ≤ v3ACut n p
  m_hi : (v3L n) ^ 100 * (v3TwoLayerMCap n p : ℝ) ≤ (n : ℝ)
  m_lo : (v3L n) ^ 99 ≤ (v3TwoLayerMCap n p : ℝ)
  T_nonneg : 0 ≤ v3TwoLayerT n p
  T_hi : (v3L n) ^ 200 * v3TwoLayerT n p ≤ (n : ℝ)

theorem V3Base.sizes {n : ℕ} {p : ℝ} (B : V3Base n p) : V3Sizes n p := by
  have hL := B.hL
  have hp1 : p < 1 := by linarith only [B.hp1]
  have hL1 : (1 : ℝ) ≤ v3L n := le_trans (by norm_num) hL
  have hL_pos : 0 < v3L n := by linarith only [hL1]
  have hH_big : (10 : ℝ) ^ 100 ≤ v3H p := (le_max_left _ _).trans B.hH_lo
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) hH_big
  have hH_pos : 0 < v3H p := by linarith only [hH1]
  have hlogH : 100 * Real.log (v3L n) ≤ v3H p := (le_max_right _ _).trans B.hH_lo
  have hlog_pos : 0 < Real.log (v3L n) := Real.log_pos (lt_of_lt_of_le (by norm_num) hL)
  have hlogL : 200 * Real.log (v3L n) ≤ v3L n := by linarith only [hlogH, B.hH_hi]
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) B.hL_n
  have hn_eq : (n : ℝ) = Real.exp (v3L n) := by unfold v3L; rw [Real.exp_log hn_pos]
  have hpow : ∀ j : ℕ, (v3L n) ^ j = Real.exp ((j : ℝ) * Real.log (v3L n)) := by
    intro j; rw [mul_comm, Real.exp_mul, Real.exp_log hL_pos, Real.rpow_natCast]
  have hn_ge : (v3L n) ^ 200 ≤ (n : ℝ) := by
    rw [hn_eq]
    calc (v3L n) ^ 200 = Real.exp (((200 : ℕ) : ℝ) * Real.log (v3L n)) := hpow 200
      _ ≤ Real.exp (v3L n) := Real.exp_le_exp.mpr (by push_cast; exact hlogL)
  have hexpH : (v3L n) ^ 100 * Real.exp (-v3H p) ≤ 1 := by
    rw [hpow 100, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by push_cast; linarith only [hlogH])
  have hq_eq : v3q p = 1 / v3H p := by unfold v3H; rw [one_div_one_div]
  have hsb := v3S0_and_v3D_bounds (le_trans (by norm_num) hL) B.hp0 B.hp1 hlogH
    (by linarith only [B.hH_hi, hL_pos])
  have hloc := v3ACut_location_bounds (le_trans (by norm_num) hL) B.hp0 B.hp1 hlogH
    (by linarith only [B.hH_hi, hL_pos]) B.hL_n
  have hlow : (197 / 200 : ℝ) * v3L n ≤ v3L n - 3 * Real.log (v3L n) := by
    linarith only [hlogL]
  have hs_lo : (197 / 100 : ℝ) * (v3H p * v3L n) ≤ v3S0 n p := by
    have h := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 * v3H p)
    linarith only [h, hsb.1]
  have hs_hi : v3S0 n p ≤ 2 * (v3H p * v3L n) := by linarith only [hsb.2.1]
  have hD_lo : (194 / 100 : ℝ) * (v3H p * (v3L n) ^ 2) ≤ v3D n p := by
    have h1 : ((197 / 200 : ℝ) * v3L n) ^ 2 ≤ (v3L n - 3 * Real.log (v3L n)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * v3H p)
    have hnn : 0 ≤ v3H p * (v3L n) ^ 2 := by positivity
    have h2 : 2 * v3H p * ((197 / 200 : ℝ) * v3L n) ^ 2
        = (38809 / 20000 : ℝ) * (v3H p * (v3L n) ^ 2) := by ring
    linarith only [h, h2, hnn, hsb.2.2.2.2.1]
  have hD_hi : v3D n p ≤ 2 * (v3H p * (v3L n) ^ 2) := by linarith only [hsb.2.2.2.2.2]
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by
      have h4 : (1 : ℝ) ≤ (v3L n) ^ 4 := one_le_pow₀ hL1
      linarith only [h4, B.hL_n]
    exact_mod_cast this
  have hs0 := v3S0_spec hn2 B.hp0 hp1
  have hD_eq : v3D n p = v3q p * (v3S0 n p) ^ 2 / 2 := by
    have h1 : Real.log ((n : ℝ) / v3S0 n p) = v3S0 n p / (2 * v3H p) := by
      rw [eq_div_iff (by positivity)]; linarith only [hs0.2.2]
    unfold v3D
    rw [h1, hq_eq]
    field_simp
  have hHL_L2 : 2 * (v3H p * v3L n) ≤ (v3L n) ^ 2 := by
    have := mul_le_mul_of_nonneg_right B.hH_hi hL_pos.le
    nlinarith only [this]
  have ha_leL2 : (v3ACut n p : ℝ) ≤ 2 * (v3L n) ^ 2 := by
    have h1 : v3L n + 4 ≤ (v3L n) ^ 2 := by
      have : (10 : ℝ) ≤ v3L n := le_trans (by norm_num) hL
      nlinarith only [this]
    linarith only [hloc.1.2, hs_hi, hHL_L2, h1, B.hH_hi]
  have ha_ge : 10 ≤ v3ACut n p := by
    have h1 : (10 : ℝ) ≤ (v3ACut n p : ℝ) := by
      have h2 : (100 : ℝ) ≤ v3H p := le_trans (by norm_num) hH_big
      have h3 : 0 ≤ v3H p * v3L n := by positivity
      linarith only [hloc.1.1, hs_lo, h2, h3]
    exact_mod_cast h1
  have hm_floor : (v3TwoLayerMCap n p : ℝ) ≤ (n : ℝ) * Real.exp (-v3H p) :=
    Nat.floor_le (by positivity)
  have hm_hi : (v3L n) ^ 100 * (v3TwoLayerMCap n p : ℝ) ≤ (n : ℝ) := by
    calc (v3L n) ^ 100 * (v3TwoLayerMCap n p : ℝ)
        ≤ (v3L n) ^ 100 * ((n : ℝ) * Real.exp (-v3H p)) :=
          mul_le_mul_of_nonneg_left hm_floor (by positivity)
      _ = (n : ℝ) * ((v3L n) ^ 100 * Real.exp (-v3H p)) := by ring
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hexpH hn_pos.le
      _ = (n : ℝ) := mul_one _
  have hm_lo : (v3L n) ^ 99 ≤ (v3TwoLayerMCap n p : ℝ) := by
    have h1 : (n : ℝ) * Real.exp (-v3H p) < (v3TwoLayerMCap n p : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (v3L n) ^ 100 ≤ (n : ℝ) * Real.exp (-v3H p) := by
      rw [hn_eq, ← Real.exp_add]
      calc (v3L n) ^ 100 = Real.exp (((100 : ℕ) : ℝ) * Real.log (v3L n)) := hpow 100
        _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith only [hlogL, B.hH_hi])
    have h3 : (v3L n) ^ 99 + 1 ≤ (v3L n) ^ 100 := by
      have h4 : (v3L n) ^ 100 = v3L n * (v3L n) ^ 99 := by ring
      have h5 : (1 : ℝ) ≤ (v3L n) ^ 99 := one_le_pow₀ hL1
      have h6 : (2 : ℝ) ≤ v3L n := le_trans (by norm_num) hL
      nlinarith only [h4, h5, h6]
    linarith only [h1, h2, h3]
  have hden : (1 : ℝ) ≤ v3L n * (v3H p) ^ (3 / 2 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (v3H p) ^ (3 / 2 : ℝ) := Real.one_le_rpow hH1 (by norm_num)
    nlinarith only [h1, hL1]
  have hT_le : v3TwoLayerT n p ≤ (n : ℝ) * Real.exp (-2 * v3H p) :=
    div_le_self (by positivity) hden
  have hT_hi : (v3L n) ^ 200 * v3TwoLayerT n p ≤ (n : ℝ) := by
    have h2 : (v3L n) ^ 200 * Real.exp (-2 * v3H p)
        = ((v3L n) ^ 100 * Real.exp (-v3H p)) * ((v3L n) ^ 100 * Real.exp (-v3H p)) := by
      rw [show -2 * v3H p = -v3H p + -v3H p by ring, Real.exp_add]; ring
    have h3 : (v3L n) ^ 200 * Real.exp (-2 * v3H p) ≤ 1 := by
      rw [h2]
      calc _ ≤ 1 * 1 := mul_le_mul hexpH hexpH (by positivity) zero_le_one
        _ = 1 := one_mul 1
    calc (v3L n) ^ 200 * v3TwoLayerT n p
        ≤ (v3L n) ^ 200 * ((n : ℝ) * Real.exp (-2 * v3H p)) :=
          mul_le_mul_of_nonneg_left hT_le (by positivity)
      _ = (n : ℝ) * ((v3L n) ^ 200 * Real.exp (-2 * v3H p)) := by ring
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 hn_pos.le
      _ = (n : ℝ) := mul_one _
  exact
    { L_pos := hL_pos, L_big := hL, H_big := hH_big, H_le := B.hH_hi, logL_pos := hlog_pos
      logL_le_H := hlogH, logL_le_L := hlogL, n_pos := hn_pos, n_eq := hn_eq, n_ge := hn_ge
      expH := hexpH, q_eq := hq_eq, s0_lo := hs_lo, s0_hi := hs_hi, D_lo := hD_lo, D_hi := hD_hi
      D_eq := hD_eq, a_lo := hloc.1.1, a_hi := hloc.1.2, a_leL2 := ha_leL2, a_ge := ha_ge
      m_hi := hm_hi, m_lo := hm_lo
      T_nonneg := by unfold v3TwoLayerT; positivity
      T_hi := hT_hi }

/-! ### Part 2: The colour step of `S(v, l)` -/

/-- `log Z` at a central saddle, in terms of `s`. -/
theorem v3_logZ_formula {n : ℕ} {p s : ℝ} (B : V3Base n p) (hs : |s - v3S0 n p| ≤ 1) :
    |Real.log (tiltedZ (v3ACut n p - 2) (v3SaddleNu (v3ACut n p - 2) (v3q p) s) (v3q p))
        - (s * Real.log (v3SaddleNu (v3ACut n p - 2) (v3q p) s)
            - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2)
            - v3q p * s * (s - 1) / 2 + Real.log (2 * Real.pi * v3H p) / 2)| ≤ 1
    ∧ |Real.log (v3SaddleNu (v3ACut n p - 2) (v3q p) s)
        - (Real.log s + v3q p * s - v3q p / 2)| * s ≤ v3L n := by
  have S := B.sizes
  have hH_pos : 0 < v3H p := lt_of_lt_of_le (by norm_num) S.H_big
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hL1 : (1 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hinv : 1 / v3q p = v3H p := rfl
  have hq_pos : 0 < v3q p := v3q_pos B.hp0 (by linarith only [B.hp1])
  have hs1 := (abs_le.mp hs).1
  have hs2 := (abs_le.mp hs).2
  have hHL : v3H p * (10 : ℝ) ^ 110 ≤ v3H p * v3L n :=
    mul_le_mul_of_nonneg_left S.L_big hH_pos.le
  have hs_lo : v3H p * v3L n ≤ s := by
    have h1 : (2 : ℝ) ≤ v3H p * (10 : ℝ) ^ 110 := by linarith only [hH1]
    linarith only [hs1, S.s0_lo, h1, hHL]
  have hs_hi : s ≤ 3 * (v3H p * v3L n) := by
    have h1 : (2 : ℝ) ≤ v3H p * (10 : ℝ) ^ 110 := by linarith only [hH1]
    linarith only [hs2, S.s0_hi, h1, hHL]
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lo
  have hcast : ((v3ACut n p - 2 : ℕ) : ℝ) = (v3ACut n p : ℝ) - 2 := by
    rw [Nat.cast_sub (by have := S.a_ge; omega)]; norm_num
  have hH100 : (100 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hsqH : (10 : ℝ) ^ 50 ≤ Real.sqrt (v3H p) := by
    rw [Real.le_sqrt (by norm_num) hH_pos.le]
    exact le_trans (by norm_num) S.H_big
  have hsqH_pos : 0 < Real.sqrt (v3H p) := lt_of_lt_of_le (by norm_num) hsqH
  have h := tiltedSaddle_logNu_and_Z_asymp (A₀ := v3ACut n p - 2) (q := v3q p) (s := s)
    (by have := S.a_ge; omega) hq_pos
    (by rw [S.q_eq]; exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) S.H_big))
    (by
      rw [hinv]
      have h1 : v3H p * 200 ≤ v3H p * v3L n :=
        mul_le_mul_of_nonneg_left (le_trans (by norm_num) S.L_big) hH_pos.le
      linarith only [h1, hs_lo])
    (by
      rw [hinv]
      have h1 : (v3H p) ^ (3 / 2 : ℝ) = v3H p * Real.sqrt (v3H p) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hH_pos, Real.rpow_one,
          Real.sqrt_eq_rpow]
      rw [h1]
      have h2 : Real.sqrt (v3H p) ≤ v3L n := by
        rw [Real.sqrt_le_left S.L_pos.le]
        have h3 : v3L n * 1 ≤ v3L n * v3L n := mul_le_mul_of_nonneg_left hL1 S.L_pos.le
        nlinarith only [h3, S.H_le, S.L_pos]
      exact (mul_le_mul_of_nonneg_left h2 hH_pos.le).trans hs_lo)
    (by rw [hinv, hcast]; linarith only [S.a_lo, hs2, hH100])
    (by rw [hinv, hcast]; linarith only [S.a_hi, hs1, hH100])
  obtain ⟨-, hnu, hZ⟩ := h
  have he1 : (1 : ℝ) / Real.sqrt (v3H p) ≤ 1 / 10 ^ 50 :=
    one_div_le_one_div_of_le (by norm_num) hsqH
  have he2 : v3H p / s ≤ 1 / 10 ^ 110 := by
    rw [div_le_div_iff₀ hs_pos (by norm_num)]
    linarith only [hHL, hs_lo]
  constructor
  · refine le_trans hZ ?_
    rw [hinv]
    have h3 : (10 : ℝ) ^ 10 * (1 / Real.sqrt (v3H p) + v3H p / s)
        ≤ 10 ^ 10 * (1 / 10 ^ 50 + 1 / 10 ^ 110) :=
      mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by norm_num)
    exact h3.trans (by norm_num)
  · refine le_trans (mul_le_mul_of_nonneg_right hnu hs_pos.le) ?_
    rw [hinv]
    have h4 : v3q p * v3H p = 1 := by rw [S.q_eq]; field_simp
    have h5 : (10 : ℝ) ^ 10 * (v3q p / Real.sqrt (v3H p) + v3q p * v3H p / s) * s
        = 10 ^ 10 * (v3q p * s * (1 / Real.sqrt (v3H p))) + 10 ^ 10 := by
      rw [h4]; field_simp
    rw [h5]
    have h6 : v3q p * s ≤ 3 * v3L n := by
      calc v3q p * s ≤ v3q p * (3 * (v3H p * v3L n)) := mul_le_mul_of_nonneg_left hs_hi hq_pos.le
        _ = 3 * (v3q p * v3H p) * v3L n := by ring
        _ = 3 * v3L n := by rw [h4]; ring
    have h7 : v3q p * s * (1 / Real.sqrt (v3H p)) ≤ 3 * v3L n * (1 / 10 ^ 50) :=
      mul_le_mul h6 he1 (by positivity) (by positivity)
    have h8 : (10 : ℝ) ^ 10 ≤ v3L n / 2 := by
      have : (10 : ℝ) ^ 110 / 2 ≤ v3L n / 2 := by linarith only [S.L_big]
      exact le_trans (by norm_num) this
    linarith only [h7, h8, S.L_pos]

/-- `log Z = D + O(H L)` at every central saddle. -/
theorem v3_logZ_approx {n : ℕ} {p s : ℝ} (B : V3Base n p) (hs : |s - v3S0 n p| ≤ 1) :
    |Real.log (tiltedZ (v3ACut n p - 2) (v3SaddleNu (v3ACut n p - 2) (v3q p) s) (v3q p))
        - v3D n p| ≤ 8 * (v3H p * v3L n) := by
  have S := B.sizes
  obtain ⟨h1, h2⟩ := v3_logZ_formula B hs
  have hH_pos : 0 < v3H p := lt_of_lt_of_le (by norm_num) S.H_big
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hH100 : (100 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hq_pos : 0 < v3q p := v3q_pos B.hp0 (by linarith only [B.hp1])
  have hqH : v3q p * v3H p = 1 := by rw [S.q_eq]; field_simp
  have hs1 := (abs_le.mp hs).1
  have hs2 := (abs_le.mp hs).2
  have hHL100 : 100 * v3L n ≤ v3H p * v3L n := mul_le_mul_of_nonneg_right hH100 S.L_pos.le
  have hs_lo : v3H p * v3L n ≤ s := by linarith only [hs1, S.s0_lo, hHL100, hL100]
  have hs_hi : s ≤ 3 * (v3H p * v3L n) := by linarith only [hs2, S.s0_hi, hHL100, hL100]
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lo
  set ν := v3SaddleNu (v3ACut n p - 2) (v3q p) s
  set lZ := Real.log (tiltedZ (v3ACut n p - 2) ν (v3q p))
  have h2' : |s * Real.log ν - s * (Real.log s + v3q p * s - v3q p / 2)| ≤ v3L n := by
    rw [← mul_sub, abs_mul, abs_of_pos hs_pos, mul_comm]; exact h2
  -- logarithmic terms
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := by linarith only [Real.pi_lt_d2]
  have hs_one : (1 : ℝ) ≤ s := by nlinarith only [hs_lo, hH1, hL100]
  have hL2 : 2 * (v3H p * v3L n) ≤ (v3L n) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right S.H_le S.L_pos.le]
  have hlog_s0 : 0 ≤ Real.log (2 * Real.pi * s) := Real.log_nonneg (by nlinarith only [hpi3, hs_one])
  have hlog_H0 : 0 ≤ Real.log (2 * Real.pi * v3H p) :=
    Real.log_nonneg (by nlinarith only [hpi3, hH1])
  have hL3 : Real.log ((v3L n) ^ 3) ≤ v3L n := by
    rw [Real.log_pow]; push_cast; linarith only [S.logL_le_L, S.logL_pos]
  have hbig : 12 * (v3L n) ^ 2 ≤ (v3L n) ^ 3 := by
    have : (v3L n) ^ 3 = v3L n * (v3L n) ^ 2 := by ring
    nlinarith only [this, hL100, sq_nonneg (v3L n)]
  have hlog_s : Real.log (2 * Real.pi * s) ≤ v3L n := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hL3
    nlinarith only [hs_hi, hL2, hbig, hpi4, hs_pos]
  have hlog_H : Real.log (2 * Real.pi * v3H p) ≤ v3L n := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hL3
    nlinarith only [S.H_le, hbig, hpi4, hH_pos, hL100]
  -- quadratic term
  have hquad : |v3q p * s ^ 2 / 2 - v3D n p| ≤ 3 * v3L n := by
    rw [S.D_eq]
    have h3 : v3q p * s ^ 2 / 2 - v3q p * (v3S0 n p) ^ 2 / 2
        = v3q p * (s + v3S0 n p) / 2 * (s - v3S0 n p) := by ring
    have hs0_pos : 0 < v3S0 n p := by nlinarith only [S.s0_lo, hH1, hL100]
    rw [h3, abs_mul, abs_of_pos (by positivity)]
    calc v3q p * (s + v3S0 n p) / 2 * |s - v3S0 n p|
        ≤ v3q p * (5 * (v3H p * v3L n)) / 2 * 1 := by
          refine mul_le_mul ?_ hs (abs_nonneg _) (by positivity)
          have := mul_le_mul_of_nonneg_left
            (show s + v3S0 n p ≤ 5 * (v3H p * v3L n) by linarith only [hs_hi, S.s0_hi]) hq_pos.le
          linarith only [this]
      _ = 5 / 2 * (v3q p * v3H p) * v3L n := by ring
      _ ≤ 3 * v3L n := by rw [hqH]; linarith only [S.L_pos]
  have hs_hi' : s ≤ 2 * (v3H p * v3L n) + 1 := by linarith only [hs2, S.s0_hi]
  have key : s * (Real.log s + v3q p * s - v3q p / 2)
      - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2) - v3q p * s * (s - 1) / 2
      = v3q p * s ^ 2 / 2 + s - Real.log (2 * Real.pi * s) / 2 := by ring
  rw [abs_le] at h1 h2' hquad ⊢
  constructor
  · linarith only [h1.1, h2'.1, hquad.1, key, hs_pos, hlog_s, hlog_H0, hHL100, hL100]
  · linarith only [h1.2, h2'.2, hquad.2, key, hs_hi', hlog_s0, hlog_H, hHL100, hL100]

/-- **Colour step:** `S(v, l + 1) - S(v, l) = D + O(H L)` on the central band. -/
theorem v3SInt_step_approx {n : ℕ} {p : ℝ} (B : V3Base n p) {v l : ℕ} (hv : 1 ≤ v) (hl : 1 ≤ l)
    (hln : l + 1 ≤ n) (h1 : |(v : ℝ) / (l : ℝ) - v3S0 n p| ≤ 1)
    (h2 : |(v : ℝ) / ((l + 1 : ℕ) : ℝ) - v3S0 n p| ≤ 1) :
    |v3SInt (v3ACut n p - 2) (v3q p) v (l + 1) - v3SInt (v3ACut n p - 2) (v3q p) v l
        - v3D n p| ≤ 9 * (v3H p * v3L n) := by
  have S := B.sizes
  have hH100 : (100 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hcast : ((v3ACut n p - 2 : ℕ) : ℝ) = (v3ACut n p : ℝ) - 2 := by
    rw [Nat.cast_sub (by have := S.a_ge; omega)]; norm_num
  have hst := v3SInt_step_k_bounds (A₀ := v3ACut n p - 2) (v := v) (k := l) (v3q p)
    (by have := S.a_ge; omega) hv hl
    (by rw [hcast]; linarith only [(abs_le.mp h1).2, S.a_lo, hH100])
  have e1 := abs_le.mp (v3_logZ_approx B h1)
  have e2 := abs_le.mp (v3_logZ_approx B h2)
  have hl0 : 0 ≤ Real.log ((l + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hl1 : Real.log ((l + 1 : ℕ) : ℝ) ≤ v3L n :=
    Real.log_le_log (by positivity) (by exact_mod_cast hln)
  have hHL100 : 100 * v3L n ≤ v3H p * v3L n := mul_le_mul_of_nonneg_right hH100 S.L_pos.le
  rw [abs_le]
  constructor
  · linarith only [hst.1, e2.1, hl1, hHL100, S.L_pos]
  · linarith only [hst.2, e1.2, hl0, hHL100, S.L_pos]

/-- Closed form of `S(n, k)` up to `O(k log L)`. -/
theorem v3SInt_formula {n k : ℕ} {p : ℝ} (B : V3Base n p) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h1 : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 1) :
    |v3SInt (v3ACut n p - 2) (v3q p) n k
        - ((n : ℝ) - (k : ℝ)) * (Real.log ((n : ℝ) / ((n : ℝ) / (k : ℝ)))
            - v3q p * ((n : ℝ) / (k : ℝ)) / 2)|
      ≤ 2 * (k : ℝ) * Real.log (v3L n) + 4 * v3L n := by
  have S := B.sizes
  obtain ⟨hZ, -⟩ := v3_logZ_formula B h1
  have hH_pos : 0 < v3H p := lt_of_lt_of_le (by norm_num) S.H_big
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hHL100 : 100 * v3H p ≤ v3H p * v3L n := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hL100 hH_pos.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_pos := S.n_pos
  set s := (n : ℝ) / (k : ℝ) with hs_def
  have hs1 := (abs_le.mp h1).1
  have hs2 := (abs_le.mp h1).2
  have hs_lo : v3H p * v3L n ≤ s := by linarith only [hs1, S.s0_lo, hHL100, hH1]
  have hs_hi : s ≤ 3 * (v3H p * v3L n) := by linarith only [hs2, S.s0_hi, hHL100, hH1]
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lo
  have hnks : (n : ℝ) = (k : ℝ) * s := by rw [hs_def]; field_simp
  set ν := v3SaddleNu (v3ACut n p - 2) (v3q p) s
  set lZ := Real.log (tiltedZ (v3ACut n p - 2) ν (v3q p))
  have hSdef : v3SInt (v3ACut n p - 2) (v3q p) n k
      = Real.log (n.factorial : ℝ) - Real.log (k.factorial : ℝ)
        + ((k : ℝ) * lZ - (n : ℝ) * Real.log ν) := rfl
  have hlogk : Real.log (k : ℝ) = Real.log (n : ℝ) - Real.log s := by
    rw [hs_def, Real.log_div hn_pos.ne' hk_pos.ne']; ring
  have hlogns : Real.log ((n : ℝ) / s) = Real.log (n : ℝ) - Real.log s :=
    Real.log_div hn_pos.ne' hs_pos.ne'
  have hfn1 := nat_mul_log_sub_le_log_factorial n
  have hfn2 := log_factorial_le_nat_mul_log_sub n
  have hfk1 := nat_mul_log_sub_le_log_factorial k
  have hfk2 := log_factorial_le_nat_mul_log_sub k
  have hln1 : Real.log ((n : ℝ) + 1) ≤ v3L n + 1 := by
    have h2 : (n : ℝ) + 1 ≤ (n : ℝ) * Real.exp 1 := by
      have h3 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.trans hkn
      nlinarith only [h3, Real.add_one_le_exp (1 : ℝ)]
    calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) * Real.exp 1) :=
          Real.log_le_log (by positivity) h2
      _ = v3L n + 1 := by rw [Real.log_mul hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]; rfl
  have hlk1 : Real.log ((k : ℝ) + 1) ≤ v3L n + 1 := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hln1
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    linarith only [this]
  -- log(H / s) term
  have hpi_pos := Real.pi_pos
  have hratio : Real.log (2 * Real.pi * s) - Real.log (2 * Real.pi * v3H p)
      = Real.log (s / v3H p) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp
  have hr0 : 0 ≤ Real.log (s / v3H p) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hH_pos]
    linarith only [hs_lo, hHL100, hH_pos]
  have hr1 : Real.log (s / v3H p) ≤ 2 * Real.log (v3L n) := by
    have h3 : s / v3H p ≤ (v3L n) ^ 2 := by
      rw [div_le_iff₀ hH_pos]
      have : 3 * v3L n ≤ (v3L n) ^ 2 := by nlinarith only [hL100]
      nlinarith only [hs_hi, mul_le_mul_of_nonneg_left this hH_pos.le]
    calc Real.log (s / v3H p) ≤ Real.log ((v3L n) ^ 2) := Real.log_le_log (by positivity) h3
      _ = 2 * Real.log (v3L n) := by rw [Real.log_pow]; push_cast; ring
  have hlogL2 : (2 : ℝ) ≤ Real.log (v3L n) := by
    rw [Real.le_log_iff_exp_le S.L_pos]
    have h3 : Real.exp 2 ≤ 9 := by
      have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h5 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
      nlinarith only [h4, h5, Real.exp_pos 1]
    linarith only [h3, hL100]
  set lp := Real.log (2 * Real.pi * s)
  set lh := Real.log (2 * Real.pi * v3H p)
  have hZ1 : |(k : ℝ) * lZ - (n : ℝ) * Real.log ν
      - ((k : ℝ) * (-(s * Real.log s - s + lp / 2) - v3q p * s * (s - 1) / 2 + lh / 2))|
      ≤ (k : ℝ) := by
    have h3 : (k : ℝ) * lZ - (n : ℝ) * Real.log ν
        - ((k : ℝ) * (-(s * Real.log s - s + lp / 2) - v3q p * s * (s - 1) / 2 + lh / 2))
        = (k : ℝ) * (lZ - (s * Real.log ν - (s * Real.log s - s + lp / 2)
            - v3q p * s * (s - 1) / 2 + lh / 2)) := by rw [hnks]; ring
    rw [h3, abs_mul, abs_of_pos hk_pos]
    exact mul_le_of_le_one_right hk_pos.le hZ
  have hid : ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) - ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ))
      + (k : ℝ) * (-(s * Real.log s - s + lp / 2) - v3q p * s * (s - 1) / 2 + lh / 2)
      = ((n : ℝ) - (k : ℝ)) * (Real.log ((n : ℝ) / s) - v3q p * s / 2)
        + (k : ℝ) - (k : ℝ) * (Real.log (s / v3H p) / 2) := by
    rw [hlogk, hlogns, ← hratio]
    have : (k : ℝ) * (-(s * Real.log s - s + lp / 2) - v3q p * s * (s - 1) / 2 + lh / 2)
        = -((n : ℝ) * Real.log s) + (n : ℝ) - v3q p * s * ((n : ℝ) - (k : ℝ)) / 2
          - (k : ℝ) * ((lp - lh) / 2) := by
      rw [hnks]; ring
    rw [this]; ring
  have hkr0 : 0 ≤ (k : ℝ) * (Real.log (s / v3H p) / 2) := by positivity
  have hkr1 : (k : ℝ) * (Real.log (s / v3H p) / 2) ≤ (k : ℝ) * Real.log (v3L n) :=
    mul_le_mul_of_nonneg_left (by linarith only [hr1]) hk_pos.le
  have hk2 : 2 * (k : ℝ) ≤ (k : ℝ) * Real.log (v3L n) := by
    rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hlogL2 hk_pos.le
  rw [hSdef]
  rw [abs_le] at hZ1 ⊢
  constructor
  · linarith only [hZ1.1, hid, hfn1, hfk2, hlk1, hkr1, hk2, hL100, hk_pos]
  · linarith only [hZ1.2, hid, hfn2, hfk1, hln1, hkr0, hk2, hL100]

/-! ### Part 3: `E[log ℜ_k]` and its colour step -/

/-- Size of a central `k` against `n`, `m_cap`, and `L`. -/
theorem V3Reg.k_facts {n k : ℕ} {p : ℝ} (R : V3Reg n k p) :
    |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 1 / 2 ∧ (0 : ℝ) < (k : ℝ) ∧
    (n : ℝ) ≤ (k : ℝ) * (2 * (v3L n) ^ 2) ∧ (k : ℝ) * (v3H p * v3L n) ≤ (n : ℝ) ∧
    (v3L n) ^ 97 * (v3TwoLayerMCap n p : ℝ) ≤ (k : ℝ) ∧ k ≤ n := by
  have S := R.base.sizes
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hH_pos : 0 < v3H p := by linarith only [hH1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast R.hk1
  have hδ : (v3L n) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL100]) (by norm_num)
  have hb : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 1 / 2 := R.hk_band.trans (by linarith only [hδ])
  have h1 := abs_le.mp hb
  have hHL : 100 * v3H p ≤ v3H p * v3L n := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hL100 hH_pos.le
  have hHL2 : 2 * (v3H p * v3L n) ≤ (v3L n) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right S.H_le S.L_pos.le]
  have hn_le : (n : ℝ) ≤ (k : ℝ) * (2 * (v3L n) ^ 2) := by
    rw [mul_comm, ← div_le_iff₀ hk_pos]
    nlinarith only [h1.2, S.s0_hi, hHL2, hL100]
  have hk_le : (k : ℝ) * (v3H p * v3L n) ≤ (n : ℝ) := by
    rw [mul_comm, ← le_div_iff₀ hk_pos]
    linarith only [h1.1, S.s0_lo, hHL, hH1]
  refine ⟨hb, hk_pos, hn_le, hk_le, ?_, ?_⟩
  · have h2 : (v3L n) ^ 97 * (v3TwoLayerMCap n p : ℝ) * (2 * (v3L n) ^ 2)
        ≤ (k : ℝ) * (2 * (v3L n) ^ 2) := by
      refine le_trans ?_ hn_le
      refine le_trans ?_ S.m_hi
      have h3 : (v3L n) ^ 100 * (v3TwoLayerMCap n p : ℝ)
          = v3L n * ((v3L n) ^ 99 * (v3TwoLayerMCap n p : ℝ)) := by ring
      have h4 : (v3L n) ^ 97 * (v3TwoLayerMCap n p : ℝ) * (2 * (v3L n) ^ 2)
          = 2 * ((v3L n) ^ 99 * (v3TwoLayerMCap n p : ℝ)) := by ring
      rw [h3, h4]
      exact mul_le_mul_of_nonneg_right (by linarith only [hL100])
        (mul_nonneg (pow_nonneg S.L_pos.le _) (Nat.cast_nonneg _))
    exact le_of_mul_le_mul_right h2 (by have := S.L_pos; positivity)
  · have h2 : (k : ℝ) ≤ (n : ℝ) := by
      refine le_trans ?_ hk_le
      refine le_mul_of_one_le_right hk_pos.le ?_
      linarith only [hHL, hH1]
    exact_mod_cast h2

/-- Cardinality facts for a matching. -/
theorem matching_card_facts {n a m_cap : ℕ} {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n a m_cap) :
    𝒮.card ≤ m_cap ∧ (matchingVerts 𝒮).card ≤ a * 𝒮.card := by
  obtain ⟨hsub, -, hcard⟩ := Finset.mem_filter.mp h𝒮
  refine ⟨hcard, ?_⟩
  have h1 : (matchingVerts 𝒮).card ≤ ∑ W ∈ 𝒮, W.card := Finset.card_biUnion_le
  refine h1.trans ?_
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun W hW => ?_
  have hWm := Finset.mem_powerset.mp hsub hW
  rcases Finset.mem_union.mp hWm with h | h
  · exact (Finset.mem_powersetCard.mp h).2.le
  · rw [(Finset.mem_powersetCard.mp h).2]; omega

/-- Residual sizes `(v, l)` of a matching are central. -/
theorem V3Reg.matching_central {n k : ℕ} {p : ℝ} (R : V3Reg n k p)
    {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p)) :
    𝒮.card < k ∧ 1 ≤ n - (matchingVerts 𝒮).card ∧
    |((n - (matchingVerts 𝒮).card : ℕ) : ℝ) / ((k - 𝒮.card : ℕ) : ℝ) - v3S0 n p| ≤ 1 := by
  have S := R.base.sizes
  obtain ⟨hb, hk_pos, -, -, hmk, -⟩ := R.k_facts
  obtain ⟨hc, hv⟩ := matching_card_facts h𝒮
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hins := v3_twoLayer_insertion_identity R.hL6 R.hp0 R.hp1 R.hH_lo8 R.hH_hi R.hL_n R.hk1
    R.hk_band hc hv (Or.inl rfl)
  obtain ⟨h1, h2, -, -⟩ := hins
  have hm_lt : 𝒮.card < k := by
    have h3 : (𝒮.card : ℝ) < (k : ℝ) := by
      have h4 : (𝒮.card : ℝ) ≤ (v3TwoLayerMCap n p : ℝ) := by exact_mod_cast hc
      have h5 : 2 * (v3TwoLayerMCap n p : ℝ) ≤ (v3L n) ^ 97 * (v3TwoLayerMCap n p : ℝ) :=
        mul_le_mul_of_nonneg_right ((show (2 : ℝ) ≤ v3L n by linarith only [hL100]).trans
          (le_self_pow₀ hL1 (by norm_num))) (Nat.cast_nonneg _)
      have h6 : 0 < (v3TwoLayerMCap n p : ℝ) :=
        lt_of_lt_of_le (pow_pos S.L_pos _) S.m_lo
      linarith only [h4, h5, h6, hmk]
    exact_mod_cast h3
  refine ⟨hm_lt, ?_, ?_⟩
  · have h3 : (v3L n) ^ (-(3 : ℝ)) ≤ 1 / 2 := by
      rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg S.L_pos.le,
        Real.rpow_natCast, inv_le_comm₀ (pow_pos S.L_pos 3) (by norm_num)]
      have : v3L n ≤ (v3L n) ^ 3 := le_self_pow₀ hL1 (by norm_num)
      linarith only [this, hL100]
    have h4 : (0 : ℝ) < ((n - (matchingVerts 𝒮).card : ℕ) : ℝ) := by
      nlinarith only [h1, h3, S.n_pos]
    have h5 : 0 < n - (matchingVerts 𝒮).card := by exact_mod_cast h4
    omega
  · have h3 : (v3L n) ^ 5 * Real.exp (-v3H p) ≤ 1 / 2 := by
      have h4 : (v3L n) ^ 100 = (v3L n) ^ 95 * (v3L n) ^ 5 := by ring
      have h5 : (2 : ℝ) ≤ (v3L n) ^ 95 :=
        (show (2 : ℝ) ≤ v3L n by linarith only [hL100]).trans (le_self_pow₀ hL1 (by norm_num))
      have h6 : 0 ≤ (v3L n) ^ 5 * Real.exp (-v3H p) := by have := S.L_pos; positivity
      have h7 := S.expH
      rw [h4, mul_assoc] at h7
      nlinarith only [h5, h6, h7]
    have h7 : ((n - (matchingVerts 𝒮).card : ℕ) : ℝ) / ((k - 𝒮.card : ℕ) : ℝ) - v3S0 n p
        = (((n - (matchingVerts 𝒮).card : ℕ) : ℝ) / ((k - 𝒮.card : ℕ) : ℝ) - (n : ℝ) / (k : ℝ))
          + ((n : ℝ) / (k : ℝ) - v3S0 n p) := by ring
    rw [h7]
    refine (abs_add_le _ _).trans ?_
    linarith only [h2, h3, hb]

/-- **Pointwise colour step:** `log ℜ_{k+1}(G) - log ℜ_k(G) = D + O(H L)` for every graph `G`. -/
theorem v3LogR_step {n k : ℕ} {p : ℝ} (R : V3Reg n k p) (R' : V3Reg n (k + 1) p)
    (G : SimpleGraph (Fin n)) :
    |v3LogR n (k + 1) p G - v3LogR n k p G - v3D n p| ≤ 9 * (v3H p * v3L n) := by
  set ε := 9 * (v3H p * v3L n) with hε
  have hkn : k + 1 ≤ n := R'.k_facts.2.2.2.2.2
  have hterm : ∀ 𝒮 ∈ matchingsIn (v3TwoLayerMCap n p) (twoLayerLabelsOf (v3ACut n p) G),
      Real.exp (v3D n p - ε) * matchingWeight n k (v3ACut n p) (v3q p) 𝒮
        ≤ matchingWeight n (k + 1) (v3ACut n p) (v3q p) 𝒮 ∧
      matchingWeight n (k + 1) (v3ACut n p) (v3q p) 𝒮
        ≤ Real.exp (v3D n p + ε) * matchingWeight n k (v3ACut n p) (v3q p) 𝒮 := by
    intro 𝒮 h𝒮
    have hall : 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p) := by
      have := matchingsIn_twoLayerLabelsOf_eq_filter (a := v3ACut n p)
        (m_cap := v3TwoLayerMCap n p) G
      rw [this] at h𝒮
      exact (Finset.mem_filter.mp h𝒮).1
    obtain ⟨hlt, hv1, hc1⟩ := R.matching_central hall
    obtain ⟨hlt', -, hc2⟩ := R'.matching_central hall
    have hsub : k + 1 - 𝒮.card = (k - 𝒮.card) + 1 := by omega
    rw [hsub] at hc2
    have hst := abs_le.mp (v3SInt_step_approx R.base hv1 (by omega) (by omega) hc1 hc2)
    unfold matchingWeight
    rw [hsub, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    constructor <;> linarith only [hst.1, hst.2, hε]
  have hR1 : 0 < v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G := v3Rk_pos _ _ _ _ _ _
  have hR2 : 0 < v3Rk n (k + 1) (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G :=
    v3Rk_pos _ _ _ _ _ _
  have hlo : Real.exp (v3D n p - ε) * v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G
      ≤ v3Rk n (k + 1) (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G := by
    unfold v3Rk v3RkFamily
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun 𝒮 h => (hterm 𝒮 h).1
  have hhi : v3Rk n (k + 1) (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G
      ≤ Real.exp (v3D n p + ε) * v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G := by
    unfold v3Rk v3RkFamily
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun 𝒮 h => (hterm 𝒮 h).2
  have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hR1) hlo
  have h2 := Real.log_le_log hR2 hhi
  rw [Real.log_mul (Real.exp_pos _).ne' hR1.ne', Real.log_exp] at h1 h2
  unfold v3LogR
  rw [abs_le]
  constructor <;> linarith only [h1, h2]

/-- Colour step for the mean. -/
theorem v3MeanLogR_step {n k : ℕ} {p : ℝ} (R : V3Reg n k p) (R' : V3Reg n (k + 1) p) :
    |v3MeanLogR n (k + 1) p - v3MeanLogR n k p - v3D n p| ≤ 9 * (v3H p * v3L n) := by
  have hp0 := R.hp0.le
  have hp1 : p ≤ 1 := by linarith only [R.hp1]
  have hpt := fun G => abs_le.mp (v3LogR_step R R' G)
  have h1 := gnpExp_mono hp0 hp1 (f := v3LogR n (k + 1) p)
    (g := fun G => v3LogR n k p G + (v3D n p + 9 * (v3H p * v3L n)))
    (fun G => by linarith only [(hpt G).2])
  have h2 := gnpExp_mono hp0 hp1
    (f := fun G => v3LogR n k p G + (v3D n p - 9 * (v3H p * v3L n))) (g := v3LogR n (k + 1) p)
    (fun G => by linarith only [(hpt G).1])
  rw [gnpExp_add, gnpExp_const] at h1 h2
  unfold v3MeanLogR
  rw [abs_le]
  constructor <;> linarith only [h1, h2]

/-- Expected logarithmic price of all labels. -/
theorem v3_label_price_le {n k : ℕ} {p : ℝ} (R : V3Reg n k p) :
    gnpExp n p (fun G => ∑ W ∈ twoLayerLabelsOf (v3ACut n p) G,
        Real.log (1 + v3RhoHat n k (v3ACut n p) (v3TwoLayerMCap n p) W.card (v3q p)))
      ≤ 8 * Real.exp 12 * v3TwoLayerT n p := by
  have S := R.base.sizes
  set a := v3ACut n p
  set ρ : ℕ → ℝ := fun u =>
    Real.log (1 + v3RhoHat n k a (v3TwoLayerMCap n p) u (v3q p)) with hρ
  have ha : a - 1 ≠ a := by have := S.a_ge; omega
  have hpt : ∀ G : SimpleGraph (Fin n), ∑ W ∈ twoLayerLabelsOf a G, ρ W.card
      = ρ a * (indepSetCount G a : ℝ) + ρ (a - 1) * (indepSetCount G (a - 1) : ℝ) := by
    intro G
    unfold twoLayerLabelsOf twoLayerLabels
    rw [Finset.filter_union, Finset.sum_union]
    · congr 1
      · rw [Finset.sum_congr rfl (g := fun _ => ρ a) (fun W hW => by
          rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).2]),
          Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl
      · rw [Finset.sum_congr rfl (g := fun _ => ρ (a - 1)) (fun W hW => by
          rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).2]),
          Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl
    · rw [Finset.disjoint_left]
      intro W h1 h2
      have e1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
      have e2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
      exact ha (e2.symm.trans e1)
  have h1 : gnpExp n p (fun G => ∑ W ∈ twoLayerLabelsOf a G, ρ W.card)
      = ρ a * v3Mu n p a + ρ (a - 1) * v3Mu n p (a - 1) := by
    simp_rw [hpt]
    rw [gnpExp_add, gnpExp_mul_const, gnpExp_mul_const, ← v3Mu_eq_gnpExp, ← v3Mu_eq_gnpExp]
  have e1 := (v3RhoHat_le_of_insertion R.hL36 R.hp0 R.hp1 R.hH_lo24 R.hH_hi R.hL_n R.hk1
    R.hk_band (Or.inl rfl)).2
  have e2 := (v3RhoHat_le_of_insertion R.hL36 R.hp0 R.hp1 R.hH_lo24 R.hH_hi R.hL_n R.hk1
    R.hk_band (Or.inr rfl)).2
  calc _ = ρ a * v3Mu n p a + ρ (a - 1) * v3Mu n p (a - 1) := h1
    _ ≤ 4 * Real.exp 12 * v3TwoLayerT n p + 4 * Real.exp 12 * v3TwoLayerT n p := add_le_add e1 e2
    _ = _ := by ring

/-- `S(n, k) ≤ log ℜ_k(G)` for every graph `G`. -/
theorem v3SInt_le_v3LogR (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) :
    v3SInt (v3ACut n p - 2) (v3q p) n k ≤ v3LogR n k p G := by
  unfold v3LogR
  rw [Real.le_log_iff_exp_le (v3Rk_pos _ _ _ _ _ _)]
  exact exp_v3SInt_le_v3Rk _ _ _ _ _ _

/-- `log ℜ_k(G) ≤ S(n, k) + ∑_{W ∈ ℱ(G)} log(1 + ρ̂_{|W|})`. -/
theorem v3LogR_le_price (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) :
    v3LogR n k p G ≤ v3SInt (v3ACut n p - 2) (v3q p) n k
      + ∑ W ∈ twoLayerLabelsOf (v3ACut n p) G,
        Real.log (1 + v3RhoHat n k (v3ACut n p) (v3TwoLayerMCap n p) W.card (v3q p)) := by
  have h := v3RkFamily_union_le_prod_rhoHat (n := n) (k := k) (a := v3ACut n p)
    (m_cap := v3TwoLayerMCap n p) (q := v3q p) (F := ∅) (D := twoLayerLabelsOf (v3ACut n p) G)
    (Finset.empty_subset _) (Finset.filter_subset _ _)
  rw [Finset.empty_union, Finset.sdiff_empty] at h
  have h0 : v3RkFamily n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) ∅
      = Real.exp (v3SInt (v3ACut n p - 2) (v3q p) n k) := by
    unfold v3RkFamily
    have : matchingsIn (v3TwoLayerMCap n p) (∅ : Finset (Finset (Fin n))) = {∅} := by
      ext 𝒮
      constructor
      · intro h𝒮
        have := (Finset.mem_filter.mp h𝒮).1
        rw [Finset.powerset_empty] at this
        exact this
      · intro h𝒮
        rw [Finset.mem_singleton.mp h𝒮]
        exact empty_mem_matchingsIn _ _
    rw [this, Finset.sum_singleton]
    unfold matchingWeight matchingVerts
    simp
  have hpos : ∀ W ∈ twoLayerLabelsOf (v3ACut n p) G,
      0 < 1 + v3RhoHat n k (v3ACut n p) (v3TwoLayerMCap n p) W.card (v3q p) := fun W _ => by
    linarith only [v3RhoHat_nonneg n k (v3ACut n p) (v3TwoLayerMCap n p) W.card (v3q p)]
  rw [h0] at h
  have h1 := Real.log_le_log (v3Rk_pos n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G) h
  rw [Real.log_mul (Finset.prod_pos hpos).ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_prod (fun W hW => (hpos W hW).ne')] at h1
  unfold v3LogR
  linarith only [h1]

/-- `S(n, k) ≤ E[log ℜ_k] ≤ S(n, k) + 8 e^{12} T` (eq:v3-tl-centre). -/
theorem v3MeanLogR_bounds {n k : ℕ} {p : ℝ} (R : V3Reg n k p) :
    v3SInt (v3ACut n p - 2) (v3q p) n k ≤ v3MeanLogR n k p ∧
    v3MeanLogR n k p
      ≤ v3SInt (v3ACut n p - 2) (v3q p) n k + 8 * Real.exp 12 * v3TwoLayerT n p := by
  have hp0 := R.hp0.le
  have hp1 : p ≤ 1 := by linarith only [R.hp1]
  constructor
  · have h := gnpExp_mono hp0 hp1 (fun G => v3SInt_le_v3LogR n k p G)
    rw [gnpExp_const] at h
    exact h
  · have h := gnpExp_mono hp0 hp1 (fun G => v3LogR_le_price n k p G)
    rw [gnpExp_add, gnpExp_const] at h
    unfold v3MeanLogR
    linarith only [h, v3_label_price_le R]

/-! ### Part 4: The centre `z_n` -/

/-- `0 ≤ J₀ ≤ L⁴`. -/
theorem v3J0_bounds {n : ℕ} {p : ℝ} (B : V3Base n p) :
    0 ≤ v3J0 n p ∧ v3J0 n p ≤ (v3L n) ^ 4 := by
  have S := B.sizes
  have hL1 : (1 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hp1 := B.hp1
  have h1p : 0 < 1 - p := by linarith only [hp1]
  have hz0 : 0 ≤ p / (1 - p) := div_nonneg B.hp0.le h1p.le
  have hz1 : p / (1 - p) ≤ 1 := by rw [div_le_one h1p]; linarith only [hp1]
  have hn4 : (4 : ℝ) ≤ (n : ℝ) :=
    (show (4 : ℝ) ≤ v3L n from le_trans (by norm_num) S.L_big).trans
      ((le_self_pow₀ hL1 (by norm_num)).trans S.n_ge)
  have hN : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]; nlinarith only [hn4]
  have hn2 : 0 < (n : ℝ) ^ 2 := by have := S.n_pos; positivity
  have hs0 : 0 ≤ v3S0 n p := le_trans (by
    have := S.L_pos; have := S.H_big; have : 0 < v3H p := lt_of_lt_of_le (by norm_num) this
    positivity) S.s0_lo
  have hsL : v3S0 n p ≤ (v3L n) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right S.H_le S.L_pos.le, S.s0_hi]
  have hsL4 : (v3S0 n p) ^ 2 ≤ (v3L n) ^ 4 := by
    calc (v3S0 n p) ^ 2 ≤ ((v3L n) ^ 2) ^ 2 := pow_le_pow_left₀ hs0 hsL 2
      _ = _ := by ring
  unfold v3J0
  have hNpos : 0 < 2 * (n.choose 2 : ℝ) := by linarith only [hN, hn2]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hNpos]
  have h2 : ((n : ℝ) * v3S0 n p / 2) ^ 2 = (n : ℝ) ^ 2 / 4 * (v3S0 n p) ^ 2 := by ring
  calc p / (1 - p) * ((n : ℝ) * v3S0 n p / 2) ^ 2 ≤ 1 * ((n : ℝ) * v3S0 n p / 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hz1 (sq_nonneg _)
    _ = (n : ℝ) ^ 2 / 4 * (v3S0 n p) ^ 2 := by rw [one_mul, h2]
    _ ≤ (n.choose 2 : ℝ) * (v3L n) ^ 4 := mul_le_mul hN hsL4 (sq_nonneg _) (Nat.cast_nonneg _)
    _ ≤ (v3L n) ^ 4 * (2 * (n.choose 2 : ℝ)) := by
        have : 0 ≤ (n.choose 2 : ℝ) * (v3L n) ^ 4 := by positivity
        linarith only [this]

/-- First and last colour counts of the central band. -/
noncomputable def v3TLLo (n : ℕ) (p : ℝ) : ℕ :=
  Nat.ceil ((n : ℝ) / (v3S0 n p + (v3L n) ^ (-(1 / 3 : ℝ)) / 2))

noncomputable def v3TLHi (n : ℕ) (p : ℝ) : ℕ :=
  Nat.floor ((n : ℝ) / (v3S0 n p - (v3L n) ^ (-(1 / 3 : ℝ)) / 2))

/-- The recentred mean `f(k) = E[log ℜ_k] - J₀`. -/
noncomputable def v3TLPot (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  v3MeanLogR n k p - v3J0 n p

/-- **The deterministic centre `z_n`:** zero of the interpolated `k ↦ E[log ℜ_k] - J₀` in the
central band. -/
noncomputable def v3TLCenter (n : ℕ) (p : ℝ) : ℝ :=
  if h : ∃ z : ℝ, (v3TLLo n p : ℝ) ≤ z ∧ z ≤ (v3TLHi n p : ℝ) ∧ v3Pwl (v3TLPot n p) z = 0
  then h.choose else 0

/-- Facts on the band half-width `δ = L^{-1/3} / 2`. -/
theorem v3_band_width {n : ℕ} {p : ℝ} (B : V3Base n p) :
    0 < (v3L n) ^ (-(1 / 3 : ℝ)) / 2 ∧ (v3L n) ^ (-(1 / 3 : ℝ)) / 2 ≤ 1 / 2 ∧
    1 ≤ 2 * v3L n * ((v3L n) ^ (-(1 / 3 : ℝ)) / 2) ∧
    64 * Real.log (v3L n) ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2 * v3L n := by
  have S := B.sizes
  have hL1 : (1 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hpos : 0 < (v3L n) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos S.L_pos _
  have h1 : (v3L n) ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hmul : (v3L n) ^ (-(1 / 3 : ℝ)) * v3L n = Real.exp (2 / 3 * Real.log (v3L n)) := by
    nth_rewrite 2 [← Real.rpow_one (v3L n)]
    rw [← Real.rpow_add S.L_pos, mul_comm (2 / 3 : ℝ), Real.exp_mul, Real.exp_log S.L_pos]
    norm_num
  have hx : (100 : ℝ) ≤ Real.log (v3L n) := by
    have h2 : Real.log ((10 : ℝ) ^ 110) ≤ Real.log (v3L n) :=
      Real.log_le_log (by norm_num) S.L_big
    have h3 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith only [Real.exp_one_lt_d9]
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith only [h2, h3]
  set x := Real.log (v3L n)
  have hexp : (2 / 3 * x) ^ 3 / 6 ≤ Real.exp (2 / 3 * x) := by
    have := Real.pow_div_factorial_le_exp (2 / 3 * x) (by linarith only [hx]) 3
    simpa [Nat.factorial] using this
  have hcub : 128 * x ≤ (2 / 3 * x) ^ 3 / 6 := by
    have h4 : (2 / 3 * x) ^ 3 / 6 = 4 / 81 * x ^ 2 * x := by ring
    rw [h4]
    have h5 : (10000 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
    nlinarith only [h5, hx]
  refine ⟨by positivity, by linarith only [h1], ?_, ?_⟩
  · have h6 : 2 * v3L n * ((v3L n) ^ (-(1 / 3 : ℝ)) / 2)
        = (v3L n) ^ (-(1 / 3 : ℝ)) * v3L n := by ring
    rw [h6, hmul]
    exact Real.one_le_exp (by linarith only [hx])
  · have h6 : (v3L n) ^ (-(1 / 3 : ℝ)) / 2 * v3L n
        = ((v3L n) ^ (-(1 / 3 : ℝ)) * v3L n) / 2 := by ring
    rw [h6, hmul]
    linarith only [hexp, hcub]

/-- Every integer between `v3TLLo` and `v3TLHi` is central. -/
theorem v3TL_band_reg {n k : ℕ} {p : ℝ} (B : V3Base n p) (h1 : v3TLLo n p ≤ k)
    (h2 : k ≤ v3TLHi n p) : V3Reg n k p := by
  have S := B.sizes
  obtain ⟨hδ0, hδ1, -, -⟩ := v3_band_width B
  set δ := (v3L n) ^ (-(1 / 3 : ℝ)) / 2 with hδ
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hs0 : (2 : ℝ) ≤ v3S0 n p := by
    have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
    nlinarith only [S.s0_lo, mul_le_mul hH1 hL100 (by norm_num) (by linarith only [hH1])]
  have ha : 0 < v3S0 n p + δ := by linarith only [hs0, hδ0]
  have hb : 0 < v3S0 n p - δ := by linarith only [hs0, hδ1]
  have h3 : (n : ℝ) / (v3S0 n p + δ) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h4 : (k : ℝ) ≤ (n : ℝ) / (v3S0 n p - δ) :=
    (show (k : ℝ) ≤ (v3TLHi n p : ℝ) by exact_mod_cast h2).trans
      (Nat.floor_le (div_nonneg S.n_pos.le hb.le))
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (div_pos S.n_pos ha) h3
  refine B.reg (by exact_mod_cast hk_pos) ?_
  rw [← hδ, abs_le]
  have h5 : (n : ℝ) / (k : ℝ) ≤ v3S0 n p + δ := by
    rw [div_le_iff₀ hk_pos, mul_comm]; exact (div_le_iff₀ ha).mp h3
  have h6 : v3S0 n p - δ ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos, mul_comm]; exact (le_div_iff₀ hb).mp h4
  constructor <;> linarith only [h5, h6]

/-- Signs of `S(n, k)` at the two ends of the band. -/
theorem v3TL_ends {n : ℕ} {p : ℝ} (B : V3Base n p) :
    v3TLLo n p ≤ v3TLHi n p ∧
    v3SInt (v3ACut n p - 2) (v3q p) n (v3TLLo n p) ≤ -((n : ℝ) / (16 * (v3L n) ^ 2)) ∧
    (n : ℝ) / (16 * (v3L n) ^ 2) ≤ v3SInt (v3ACut n p - 2) (v3q p) n (v3TLHi n p) := by
  have S := B.sizes
  obtain ⟨hδ0, hδ1, hδ2, hδ3⟩ := v3_band_width B
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hH_pos : 0 < v3H p := by linarith only [hH1]
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hs2 : (2 : ℝ) ≤ v3S0 n p := by
    nlinarith only [S.s0_lo, mul_le_mul hH1 hL100 (by norm_num) (by linarith only [hH1])]
  have hsL : v3S0 n p ≤ (v3L n) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right S.H_le hL_pos.le, S.s0_hi]
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) :=
      (show (2 : ℝ) ≤ v3L n by linarith only [hL100]).trans
        ((le_self_pow₀ hL1 (by norm_num)).trans S.n_ge)
    exact_mod_cast this
  have hspec := v3S0_spec hn2 B.hp0 (by linarith only [B.hp1])
  set s0 := v3S0 n p with hs0_def
  have hroot : Real.log ((n : ℝ) / s0) - v3q p * s0 / 2 = 0 := by
    rw [S.q_eq]
    have : 1 / v3H p * s0 / 2 = Real.log ((n : ℝ) / s0) := by
      rw [div_mul_eq_mul_div, one_mul, div_div, div_eq_iff (by positivity)]
      linarith only [hspec.2.2]
    linarith only [this]
  have hs0_pos : 0 < s0 := by linarith only [hs2]
  have hq_pos : 0 < v3q p := by rw [S.q_eq]; positivity
  -- `φ(s) = log (n / s) - q s / 2` is negative above and positive below `s0`
  have hphi_hi : ∀ s : ℝ, s0 ≤ s → Real.log ((n : ℝ) / s) - v3q p * s / 2
      ≤ -(v3q p * (s - s0) / 2) := by
    intro s hs
    have h1 : Real.log ((n : ℝ) / s) ≤ Real.log ((n : ℝ) / s0) :=
      Real.log_le_log (div_pos S.n_pos (by linarith only [hs, hs0_pos]))
        (div_le_div_of_nonneg_left S.n_pos.le hs0_pos hs)
    linarith only [h1, hroot]
  have hphi_lo : ∀ s : ℝ, 0 < s → s ≤ s0 →
      v3q p * (s0 - s) / 2 ≤ Real.log ((n : ℝ) / s) - v3q p * s / 2 := by
    intro s hs0' hs
    have h1 : Real.log ((n : ℝ) / s0) ≤ Real.log ((n : ℝ) / s) :=
      Real.log_le_log (div_pos S.n_pos hs0_pos) (div_le_div_of_nonneg_left S.n_pos.le hs0' hs)
    linarith only [h1, hroot]
  have hLo_def : v3TLLo n p = Nat.ceil ((n : ℝ) / (s0 + (v3L n) ^ (-(1 / 3 : ℝ)) / 2)) := rfl
  have hHi_def : v3TLHi n p = Nat.floor ((n : ℝ) / (s0 - (v3L n) ^ (-(1 / 3 : ℝ)) / 2)) := rfl
  set δ := (v3L n) ^ (-(1 / 3 : ℝ)) / 2 with hδ
  have ha : 0 < s0 + δ := by linarith only [hs2, hδ0]
  have hb : 0 < s0 - δ := by linarith only [hs2, hδ1]
  have hbig : (s0 + δ) * (s0 + δ) ≤ (n : ℝ) * δ / 2 := by
    have h1 : s0 + δ ≤ 2 * (v3L n) ^ 2 := by nlinarith only [hsL, hδ1, hL100]
    have h2 : (s0 + δ) * (s0 + δ) ≤ (2 * (v3L n) ^ 2) * (2 * (v3L n) ^ 2) :=
      mul_le_mul h1 h1 ha.le (by positivity)
    have h3 : 16 * (v3L n) ^ 5 ≤ (n : ℝ) := by
      refine le_trans ?_ S.n_ge
      have h4 : (v3L n) ^ 6 ≤ (v3L n) ^ 200 := pow_le_pow_right₀ hL1 (by norm_num)
      have h5 : (v3L n) ^ 6 = v3L n * (v3L n) ^ 5 := by ring
      nlinarith only [h4, h5, hL100, pow_pos hL_pos 5]
    have h6 : (n : ℝ) ≤ (n : ℝ) * (2 * v3L n * δ) := le_mul_of_one_le_right S.n_pos.le hδ2
    have h7 : 16 * (v3L n) ^ 5 ≤ (n : ℝ) * (2 * v3L n * δ) := h3.trans h6
    have h8 : v3L n * (16 * (v3L n) ^ 4) ≤ v3L n * (2 * ((n : ℝ) * δ)) := by
      calc v3L n * (16 * (v3L n) ^ 4) = 16 * (v3L n) ^ 5 := by ring
        _ ≤ (n : ℝ) * (2 * v3L n * δ) := h7
        _ = v3L n * (2 * ((n : ℝ) * δ)) := by ring
    have h9 := le_of_mul_le_mul_left h8 hL_pos
    nlinarith only [h2, h9]
  -- common size estimate
  have hE : (n : ℝ) / (16 * (v3L n) ^ 2) ≤ (n : ℝ) / 2 * (v3q p * (δ / 2) / 2)
      - (2 * ((n : ℝ) / (v3H p * v3L n)) * Real.log (v3L n) + 4 * v3L n) := by
    have e1 : (n : ℝ) / 2 * (v3q p * (δ / 2) / 2) = (n : ℝ) / (8 * (v3H p * v3L n)) * (δ * v3L n) := by
      rw [S.q_eq]; field_simp; ring
    have e2 : 2 * ((n : ℝ) / (v3H p * v3L n)) * Real.log (v3L n)
        = (n : ℝ) / (8 * (v3H p * v3L n)) * (16 * Real.log (v3L n)) := by field_simp; ring
    have hc : 0 < (n : ℝ) / (8 * (v3H p * v3L n)) := by have := S.n_pos; positivity
    have h1 : (n : ℝ) / (8 * (v3H p * v3L n)) * (16 * Real.log (v3L n))
        ≤ (n : ℝ) / (8 * (v3H p * v3L n)) * (δ * v3L n / 4) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδ3]) hc.le
    have h2 : 4 * v3L n ≤ (n : ℝ) / (8 * (v3H p * v3L n)) * (1 / 8) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      have h3 : v3H p * v3L n ≤ (v3L n) ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right S.H_le hL_pos.le, hL_pos]
      have h4 : 256 * (v3L n) ^ 3 ≤ (n : ℝ) := by
        refine le_trans ?_ S.n_ge
        have h5 : (v3L n) ^ 5 ≤ (v3L n) ^ 200 := pow_le_pow_right₀ hL1 (by norm_num)
        have h6 : (v3L n) ^ 5 = (v3L n) ^ 2 * (v3L n) ^ 3 := by ring
        have h7 : (256 : ℝ) ≤ (v3L n) ^ 2 := by nlinarith only [hL100]
        nlinarith only [h5, h6, h7, pow_pos hL_pos 3]
      have h8 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 256 * v3L n)
      calc 4 * v3L n * (8 * (v3H p * v3L n) * 8) = 256 * v3L n * (v3H p * v3L n) := by ring
        _ ≤ 256 * v3L n * (v3L n) ^ 2 := h8
        _ = 256 * (v3L n) ^ 3 := by ring
        _ ≤ (n : ℝ) * 1 := by rw [mul_one]; exact h4
    have h9 : (1 / 2 : ℝ) ≤ δ * v3L n := by linarith only [hδ2]
    have h10 : (n : ℝ) / (16 * (v3L n) ^ 2) ≤ (n : ℝ) / (8 * (v3H p * v3L n)) * (1 / 4) := by
      rw [div_mul_div_comm, mul_one]
      refine div_le_div_of_nonneg_left S.n_pos.le (by positivity) ?_
      nlinarith only [mul_le_mul_of_nonneg_right S.H_le hL_pos.le]
    rw [e1, e2]
    have h11 := mul_le_mul_of_nonneg_left h9 hc.le
    linarith only [h1, h2, h10, h11]
  have hLo_lt : (v3TLLo n p : ℝ) < (n : ℝ) / (s0 + δ) + 1 := by
    rw [hLo_def]; exact Nat.ceil_lt_add_one (div_nonneg S.n_pos.le ha.le)
  have hHi_gt : (n : ℝ) / (s0 - δ) - 1 < (v3TLHi n p : ℝ) := by
    rw [hHi_def]; exact Nat.sub_one_lt_floor _
  have hle : v3TLLo n p ≤ v3TLHi n p := by
    have h1 : (n : ℝ) / (s0 + δ) + 2 ≤ (n : ℝ) / (s0 - δ) := by
      have h2 : (n : ℝ) / (s0 - δ) - (n : ℝ) / (s0 + δ)
          = (2 * ((n : ℝ) * δ)) / ((s0 - δ) * (s0 + δ)) := by field_simp; ring
      have h3 : 2 ≤ (2 * ((n : ℝ) * δ)) / ((s0 - δ) * (s0 + δ)) := by
        rw [le_div_iff₀ (mul_pos hb ha)]
        have h4 : (s0 - δ) * (s0 + δ) ≤ (s0 + δ) * (s0 + δ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hδ0]) ha.le
        have h5 : 0 ≤ (n : ℝ) * δ := mul_nonneg S.n_pos.le hδ0.le
        linarith only [h4, hbig, h5]
      linarith only [h2, h3]
    have h6 : (v3TLLo n p : ℝ) < (v3TLHi n p : ℝ) := by linarith only [h1, hLo_lt, hHi_gt]
    exact le_of_lt (by exact_mod_cast h6)
  have RLo := v3TL_band_reg B le_rfl hle
  have RHi := v3TL_band_reg B hle le_rfl
  have hhalf : ∀ k : ℕ, V3Reg n k p → (n : ℝ) / 2 ≤ (n : ℝ) - (k : ℝ) ∧
      2 * (k : ℝ) * Real.log (v3L n)
        ≤ 2 * ((n : ℝ) / (v3H p * v3L n)) * Real.log (v3L n) := by
    intro k R
    obtain ⟨-, hk_pos, -, hk1, -, -⟩ := R.k_facts
    have hkle : (k : ℝ) ≤ (n : ℝ) / (v3H p * v3L n) := by
      rw [le_div_iff₀ (by positivity)]; exact hk1
    constructor
    · have h1 : (100 : ℝ) ≤ v3H p * v3L n := by
        have := mul_le_mul hH1 hL100 (by norm_num) hH_pos.le
        linarith only [this]
      nlinarith only [h1, hk1, hk_pos]
    · exact mul_le_mul_of_nonneg_right (by linarith only [hkle]) S.logL_pos.le
  refine ⟨hle, ?_, ?_⟩
  · obtain ⟨hb1, hk_pos, -, -, -, hkn⟩ := RLo.k_facts
    have hf := abs_le.mp (v3SInt_formula B RLo.hk1 hkn (hb1.trans (by norm_num)))
    obtain ⟨hh1, hh2⟩ := hhalf _ RLo
    have hs : s0 + δ / 2 ≤ (n : ℝ) / (v3TLLo n p : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have h1 : (s0 + δ / 2) * (v3TLLo n p : ℝ) ≤ (s0 + δ / 2) * ((n : ℝ) / (s0 + δ) + 1) :=
        mul_le_mul_of_nonneg_left hLo_lt.le (by linarith only [hs0_pos, hδ0])
      have h2 : (s0 + δ / 2) * ((n : ℝ) / (s0 + δ) + 1)
          = (n : ℝ) - (n : ℝ) * δ / 2 / (s0 + δ) + (s0 + δ / 2) := by field_simp; ring
      have h3 : s0 + δ / 2 ≤ (n : ℝ) * δ / 2 / (s0 + δ) := by
        rw [le_div_iff₀ ha]
        exact (mul_le_mul_of_nonneg_right (by linarith only [hδ0]) ha.le).trans hbig
      linarith only [h1, h2, h3]
    have hphi := hphi_hi ((n : ℝ) / (v3TLLo n p : ℝ)) (by linarith only [hs, hδ0])
    have hphi2 : Real.log ((n : ℝ) / ((n : ℝ) / (v3TLLo n p : ℝ)))
        - v3q p * ((n : ℝ) / (v3TLLo n p : ℝ)) / 2 ≤ -(v3q p * (δ / 2) / 2) := by
      refine hphi.trans ?_
      have := mul_le_mul_of_nonneg_left
        (show δ / 2 ≤ (n : ℝ) / (v3TLLo n p : ℝ) - s0 by linarith only [hs]) hq_pos.le
      linarith only [this]
    have hneg : 0 ≤ v3q p * (δ / 2) / 2 := by positivity
    have h4 : ((n : ℝ) - (v3TLLo n p : ℝ)) * (Real.log ((n : ℝ) / ((n : ℝ) / (v3TLLo n p : ℝ)))
        - v3q p * ((n : ℝ) / (v3TLLo n p : ℝ)) / 2) ≤ -((n : ℝ) / 2 * (v3q p * (δ / 2) / 2)) := by
      have h5 := mul_le_mul_of_nonneg_left hphi2
        (show 0 ≤ (n : ℝ) - (v3TLLo n p : ℝ) by linarith only [hh1, S.n_pos])
      have h6 := mul_le_mul_of_nonneg_right hh1 hneg
      linarith only [h5, h6]
    linarith only [hf.2, h4, hh2, hE]
  · obtain ⟨hb1, hk_pos, -, -, -, hkn⟩ := RHi.k_facts
    have hf := abs_le.mp (v3SInt_formula B RHi.hk1 hkn (hb1.trans (by norm_num)))
    obtain ⟨hh1, hh2⟩ := hhalf _ RHi
    have hs : (n : ℝ) / (v3TLHi n p : ℝ) ≤ s0 - δ / 2 := by
      rw [div_le_iff₀ hk_pos]
      have h1 : (s0 - δ / 2) * ((n : ℝ) / (s0 - δ) - 1) ≤ (s0 - δ / 2) * (v3TLHi n p : ℝ) :=
        mul_le_mul_of_nonneg_left hHi_gt.le (by linarith only [hb, hδ0])
      have h2 : (s0 - δ / 2) * ((n : ℝ) / (s0 - δ) - 1)
          = (n : ℝ) + (n : ℝ) * δ / 2 / (s0 - δ) - (s0 - δ / 2) := by field_simp; ring
      have h3 : s0 - δ / 2 ≤ (n : ℝ) * δ / 2 / (s0 - δ) := by
        rw [le_div_iff₀ hb]
        exact (mul_le_mul (by linarith only [hδ0]) (by linarith only [hδ0]) hb.le ha.le).trans hbig
      linarith only [h1, h2, h3]
    have hspos : 0 < (n : ℝ) / (v3TLHi n p : ℝ) := div_pos S.n_pos hk_pos
    have hphi := hphi_lo _ hspos (by linarith only [hs, hδ0])
    have hphi2 : v3q p * (δ / 2) / 2 ≤ Real.log ((n : ℝ) / ((n : ℝ) / (v3TLHi n p : ℝ)))
        - v3q p * ((n : ℝ) / (v3TLHi n p : ℝ)) / 2 := by
      refine le_trans ?_ hphi
      have := mul_le_mul_of_nonneg_left
        (show δ / 2 ≤ s0 - (n : ℝ) / (v3TLHi n p : ℝ) by linarith only [hs]) hq_pos.le
      linarith only [this]
    have hneg : 0 ≤ v3q p * (δ / 2) / 2 := by positivity
    have h4 := mul_le_mul hh1 hphi2 hneg (by linarith only [hh1, S.n_pos] :
      0 ≤ (n : ℝ) - (v3TLHi n p : ℝ))
    linarith only [hf.1, h4, hh2, hE]

/-- **Quantitative description of the centre.** All integers `k` with `|k - z_n| ≤ n / L⁷` are
central, `E[log ℜ_k] - J₀ = (k - z_n) (D + O(H L))`, and `S(n, k) ≤ J₀ + 3 H L² |k - z_n|`. -/
theorem v3TLCenter_spec {n : ℕ} {p : ℝ} (B : V3Base n p) :
    0 ≤ v3TLCenter n p ∧ v3TLCenter n p ≤ (n : ℝ) ∧
    ∀ k : ℕ, |(k : ℝ) - v3TLCenter n p| ≤ (n : ℝ) / (v3L n) ^ 7 →
      V3Reg n k p ∧
      |v3MeanLogR n k p - v3J0 n p - ((k : ℝ) - v3TLCenter n p) * v3D n p|
        ≤ 9 * (v3H p * v3L n) * |(k : ℝ) - v3TLCenter n p| ∧
      v3SInt (v3ACut n p - 2) (v3q p) n k
        ≤ v3J0 n p + 3 * (v3H p * (v3L n) ^ 2) * |(k : ℝ) - v3TLCenter n p| := by
  have S := B.sizes
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hH_pos : 0 < v3H p := by linarith only [hH1]
  obtain ⟨hle, hSlo, hShi⟩ := v3TL_ends B
  obtain ⟨hJ0, hJ1⟩ := v3J0_bounds B
  have hstep : ∀ k, v3TLLo n p ≤ k → k < v3TLHi n p →
      v3D n p - 9 * (v3H p * v3L n) ≤ v3TLPot n p (k + 1) - v3TLPot n p k ∧
      v3TLPot n p (k + 1) - v3TLPot n p k ≤ v3D n p + 9 * (v3H p * v3L n) := by
    intro k h1 h2
    have h := abs_le.mp (v3MeanLogR_step (v3TL_band_reg B h1 h2.le)
      (v3TL_band_reg B (h1.trans (Nat.le_succ k)) h2))
    unfold v3TLPot
    constructor <;> linarith only [h.1, h.2]
  have hHLL : 100 * (v3H p * v3L n) ≤ v3H p * (v3L n) ^ 2 := by
    have : v3H p * (v3L n) ^ 2 = v3L n * (v3H p * v3L n) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hL100 (by positivity)
  have hHL_pos : 0 < v3H p * v3L n := by positivity
  have hdlo : 0 < v3D n p - 9 * (v3H p * v3L n) := by linarith only [S.D_lo, hHLL, hHL_pos]
  have hdhi : v3D n p + 9 * (v3H p * v3L n) ≤ 3 * (v3H p * (v3L n) ^ 2) := by
    linarith only [S.D_hi, hHLL, hHL_pos]
  set E := (n : ℝ) / (16 * (v3L n) ^ 2) with hE
  have hEpos : 0 < E := by have := S.n_pos; positivity
  have hTsmall : 8 * Real.exp 12 * v3TwoLayerT n p ≤ E / 2 := by
    have h1 : Real.exp 12 ≤ v3L n := by
      have h2 : Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h2]
      calc (Real.exp 1) ^ 12 ≤ 3 ^ 12 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 12
        _ ≤ 10 ^ 110 := by norm_num
        _ ≤ v3L n := S.L_big
    have h3 : (v3L n) ^ 4 * v3TwoLayerT n p ≤ (n : ℝ) := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ S.T_nonneg) S.T_hi
      exact pow_le_pow_right₀ hL1 (by norm_num)
    have h4 : 8 * Real.exp 12 * v3TwoLayerT n p ≤ 8 * v3L n * v3TwoLayerT n p :=
      mul_le_mul_of_nonneg_right (by linarith only [h1]) S.T_nonneg
    refine h4.trans ?_
    rw [hE, div_div, le_div_iff₀ (by positivity)]
    have h5 : 8 * v3L n * v3TwoLayerT n p * (16 * (v3L n) ^ 2 * 2)
        = 256 * ((v3L n) ^ 3 * v3TwoLayerT n p) := by ring
    have h6 : (v3L n) ^ 4 * v3TwoLayerT n p = v3L n * ((v3L n) ^ 3 * v3TwoLayerT n p) := by ring
    have h7 : 0 ≤ (v3L n) ^ 3 * v3TwoLayerT n p := mul_nonneg (by positivity) S.T_nonneg
    have h8 : (256 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
    rw [h5]
    rw [h6] at h3
    exact (mul_le_mul_of_nonneg_right h8 h7).trans h3
  have hJsmall : (v3L n) ^ 4 ≤ E / 2 := by
    rw [hE, div_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ S.n_ge
    calc (v3L n) ^ 4 * (16 * (v3L n) ^ 2 * 2) = 32 * (v3L n) ^ 6 := by ring
      _ ≤ v3L n * (v3L n) ^ 6 := mul_le_mul_of_nonneg_right (by linarith only [hL100]) (by positivity)
      _ = (v3L n) ^ 7 := by ring
      _ ≤ (v3L n) ^ 200 := pow_le_pow_right₀ hL1 (by norm_num)
  have hflo : v3TLPot n p (v3TLLo n p) ≤ -(E / 2) := by
    have h := (v3MeanLogR_bounds (v3TL_band_reg B le_rfl hle)).2
    unfold v3TLPot
    linarith only [h, hSlo, hTsmall, hJ0]
  have hfhi : E / 2 ≤ v3TLPot n p (v3TLHi n p) := by
    have h := (v3MeanLogR_bounds (v3TL_band_reg B hle le_rfl)).1
    unfold v3TLPot
    linarith only [h, hShi, hJ1, hJsmall]
  have hex : ∃ z : ℝ, (v3TLLo n p : ℝ) ≤ z ∧ z ≤ (v3TLHi n p : ℝ) ∧
      v3Pwl (v3TLPot n p) z = 0 :=
    (exists_unique_v3Pwl_zero (v3TLPot n p) hle (by linarith only [hflo, hEpos])
      (by linarith only [hfhi, hEpos])
      (fun k h1 h2 => lt_of_lt_of_le hdlo (hstep k h1 h2).1)).exists
  have hz : (v3TLLo n p : ℝ) ≤ v3TLCenter n p ∧ v3TLCenter n p ≤ (v3TLHi n p : ℝ) ∧
      v3Pwl (v3TLPot n p) (v3TLCenter n p) = 0 := by
    unfold v3TLCenter
    rw [dite_eq_left hex]
    exact hex.choose_spec
  set z := v3TLCenter n p
  obtain ⟨hz1, hz2, hz0⟩ := hz
  have hdist : (n : ℝ) / (v3L n) ^ 7 * (3 * (v3H p * (v3L n) ^ 2)) ≤ E / 2 := by
    have hn := S.n_pos
    have h1 : (n : ℝ) / (v3L n) ^ 7 * (3 * (v3H p * (v3L n) ^ 2)) = 3 * v3H p * (n : ℝ) / (v3L n) ^ 5 := by
      field_simp
    rw [h1, hE, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 96 * v3H p ≤ (v3L n) ^ 3 := by
      have h3 : (v3L n) ^ 3 = (v3L n) ^ 2 * v3L n := by ring
      have h4 : (10000 : ℝ) ≤ (v3L n) ^ 2 := by nlinarith only [hL100]
      nlinarith only [h3, h4, S.H_le, hL_pos]
    calc 3 * v3H p * (n : ℝ) * (16 * (v3L n) ^ 2 * 2)
        = (96 * v3H p) * ((n : ℝ) * (v3L n) ^ 2) := by ring
      _ ≤ (v3L n) ^ 3 * ((n : ℝ) * (v3L n) ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (n : ℝ) * (v3L n) ^ 5 := by ring
  have h3HL : 0 < 3 * (v3H p * (v3L n) ^ 2) := by positivity
  have hroomlo : (n : ℝ) / (v3L n) ^ 7 ≤ z - (v3TLLo n p : ℝ) := by
    have h1 := (v3Pwl_slope_bounds (v3TLPot n p) hstep le_rfl hz1 hz2).2
    rw [hz0, v3Pwl_nat] at h1
    have h2 := mul_le_mul_of_nonneg_right hdhi (sub_nonneg.mpr hz1)
    refine le_of_mul_le_mul_right ?_ h3HL
    linarith only [h1, h2, hdist, hflo]
  have hroomhi : (n : ℝ) / (v3L n) ^ 7 ≤ (v3TLHi n p : ℝ) - z := by
    have h1 := (v3Pwl_slope_bounds (v3TLPot n p) hstep hz1 hz2 le_rfl).2
    rw [hz0, v3Pwl_nat] at h1
    have h2 := mul_le_mul_of_nonneg_right hdhi (sub_nonneg.mpr hz2)
    refine le_of_mul_le_mul_right ?_ h3HL
    linarith only [h1, h2, hdist, hfhi]
  refine ⟨(Nat.cast_nonneg _).trans hz1, hz2.trans ?_, ?_⟩
  · exact_mod_cast (v3TL_band_reg B hle le_rfl).k_facts.2.2.2.2.2
  intro k hk
  have hk' := abs_le.mp hk
  have hk1 : (v3TLLo n p : ℝ) ≤ (k : ℝ) := by linarith only [hk'.1, hroomlo]
  have hk2 : (k : ℝ) ≤ (v3TLHi n p : ℝ) := by linarith only [hk'.2, hroomhi]
  have R := v3TL_band_reg B (by exact_mod_cast hk1 : v3TLLo n p ≤ k) (by exact_mod_cast hk2)
  have hmain : |v3MeanLogR n k p - v3J0 n p - ((k : ℝ) - z) * v3D n p|
      ≤ 9 * (v3H p * v3L n) * |(k : ℝ) - z| := by
    have hpot : v3Pwl (v3TLPot n p) (k : ℝ) = v3MeanLogR n k p - v3J0 n p := v3Pwl_nat _ k
    rcases le_total z (k : ℝ) with h | h
    · have h1 := v3Pwl_slope_bounds (v3TLPot n p) hstep hz1 h hk2
      rw [hz0, hpot] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le]
      constructor <;> linarith only [h1.1, h1.2]
    · have h1 := v3Pwl_slope_bounds (v3TLPot n p) hstep hk1 h hz2
      rw [hz0, hpot] at h1
      rw [abs_of_nonpos (sub_nonpos.mpr h), abs_le]
      constructor <;> linarith only [h1.1, h1.2]
  refine ⟨R, hmain, ?_⟩
  have h1 := (v3MeanLogR_bounds R).1
  have h2 := (abs_le.mp hmain).2
  have h3 : ((k : ℝ) - z) * v3D n p ≤ |(k : ℝ) - z| * v3D n p := by
    refine mul_le_mul_of_nonneg_right (le_abs_self _) ?_
    linarith only [hdlo, hHL_pos]
  have h4 := mul_le_mul_of_nonneg_right hdhi (abs_nonneg ((k : ℝ) - z))
  linarith only [h1, h2, h3, h4]

end ChiGnpE2E
