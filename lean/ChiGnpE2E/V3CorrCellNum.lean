module

public import ChiGnpE2E.V3CorrHist
import Mathlib.Tactic

/-!
# Weights of Single Cells (`V3CorrCellNum`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-moment bounds for one marked set of size `h ≥ 3` in a cell, used in Lemmas 15.2 and 15.3 of
Paper 13 v4. `cellE` is the logarithm of `n² C(a, h)² h! e^{q' C(h, 2)} n^{-h}`.

* `cell_low`: at most `-0.36 L - 4 h` for `3 ≤ h ≤ 0.87 s₀`.
* `cell_big`: at most `-0.94 L` for `0.8 s₀ ≤ h ≤ a - 3`.
* `cell_any`: at most `-0.36 L` for `3 ≤ h ≤ a - 3`.
* `cell_row`: the exponent of a large cell in a class of size `t`, (178).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- Logarithm of the total weight of one marked set of size `h`. -/
noncomputable def cellE (n : ℕ) (p q' : ℝ) (h : ℕ) : ℝ :=
  2 * v3L n + 2 * Real.log ((v3ACut n p).choose h : ℝ) + Real.log (h.factorial : ℝ)
    + q' * (h.choose 2 : ℕ) - h * v3L n

/-- `q'` exceeds `q` by a power of `L` over `n`. -/
def QP (n : ℕ) (p q' : ℝ) : Prop := v3q p ≤ q' ∧ (v3ACut n p : ℝ) ^ 2 * (q' - v3q p) ≤ 1

namespace SZ

variable {n k : ℕ} {p q' : ℝ}

theorem HlogL (S : SZ n k p) : v3H p * Real.log (v3L n) ≤ v3L n / 10 ^ 20 := by
  have h1 : 10 ^ 60 * v3H p ^ 2 ≤ v3L n := S.Hpow (by norm_num)
  have h2 := log_le_two_sqrt S.L_pos
  have hs := Real.sqrt_nonneg (v3L n)
  have hs2 := Real.sq_sqrt S.L_pos.le
  have hH0 := S.H_pos
  have h3 : 10 ^ 30 * v3H p ≤ Real.sqrt (v3L n) := by
    refine Real.le_sqrt_of_sq_le ?_
    calc _ = 10 ^ 60 * v3H p ^ 2 := by ring
      _ ≤ _ := h1
  calc v3H p * Real.log (v3L n) ≤ (Real.sqrt (v3L n) / 10 ^ 30) * (2 * Real.sqrt (v3L n)) := by
        refine mul_le_mul (by linarith) h2 (S.logL_ge.trans' (by norm_num)) (by positivity)
    _ = 2 * Real.sqrt (v3L n) ^ 2 / 10 ^ 30 := by ring
    _ ≤ _ := by rw [hs2]; have := S.L_pos; linarith

theorem loga (S : SZ n k p) : 0 ≤ Real.log (v3ACut n p) ∧ Real.log (v3ACut n p) ≤ 3 * Real.log (v3L n) ∧
    Real.log (v3ACut n p) ≤ v3L n / 10 ^ 20 := by
  have ha : (10 : ℝ) ≤ v3ACut n p := by exact_mod_cast S.a_nat
  have h1 := Real.log_le_log (by linarith) S.a_le_cube
  rw [Real.log_pow] at h1
  push_cast at h1
  refine ⟨Real.log_nonneg (by linarith), h1, h1.trans ?_⟩
  have := S.logL; have := S.L_pos; linarith

theorem log_choose_pow (S : SZ n k p) (h : ℕ) (hh : h ≤ v3ACut n p) :
    Real.log ((v3ACut n p).choose h : ℝ) ≤ h * Real.log (v3ACut n p) ∧
    Real.log ((v3ACut n p).choose h : ℝ) ≤ ((v3ACut n p : ℝ) - h) * Real.log (v3ACut n p) := by
  have h1 : (0 : ℝ) < ((v3ACut n p).choose h : ℝ) := by exact_mod_cast Nat.choose_pos hh
  have _ := S.hk
  constructor
  · rw [← Real.log_pow]
    exact Real.log_le_log h1 (by exact_mod_cast Nat.choose_le_pow _ _)
  · rw [← Nat.cast_sub hh, ← Real.log_pow]
    refine Real.log_le_log h1 ?_
    rw [← Nat.choose_symm hh]; exact_mod_cast Nat.choose_le_pow _ _

theorem qp_choose (S : SZ n k p) (hq : QP n p q') {h : ℕ} (hh : h ≤ v3ACut n p) :
    q' * (h.choose 2 : ℕ) ≤ v3q p * (h.choose 2 : ℕ) + 1 / 2 := by
  have h1 : ((h.choose 2 : ℕ) : ℝ) ≤ (v3ACut n p : ℝ) ^ 2 / 2 := by
    rw [choose2]
    have : (h : ℝ) ≤ v3ACut n p := by exact_mod_cast hh
    have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    nlinarith
  have h2 : (q' - v3q p) * (h.choose 2 : ℕ) ≤ (q' - v3q p) * ((v3ACut n p : ℝ) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hq.1)
  have _ := S.hk
  linarith [hq.2]

/-- Marked sets of moderate size, with a factor `30^h` to spare. -/
theorem cell_low (S : SZ n k p) (hq : QP n p q') {h : ℕ} (h3 : 3 ≤ h) {c : ℝ} (hc : c ≤ 87 / 100)
    (hh : (h : ℝ) ≤ c * v3S0 n p) : cellE n p q' h + 4 * h ≤ -(36 / 100) * v3L n := by
  have hL := S.hL
  have hL0 := S.L_pos
  have hs := S.s0_pos
  have hloc := S.aCut_loc.1
  have hH := S.hH
  have hha : h ≤ v3ACut n p := by
    have : (h : ℝ) ≤ v3ACut n p := by nlinarith
    exact_mod_cast this
  obtain ⟨l0, -, l2⟩ := S.loga
  have h1 := (S.log_choose_pow h hha).1
  have h2 := S.qp_choose hq hha
  have h4 : Real.log (h.factorial : ℝ) ≤ h * Real.log (v3ACut n p) := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by exact_mod_cast h.factorial_pos) ?_
    calc (h.factorial : ℝ) ≤ (h : ℝ) ^ h := by exact_mod_cast Nat.factorial_le_pow h
      _ ≤ _ := by gcongr
  have hh0 : (3 : ℝ) ≤ h := by exact_mod_cast h3
  have h5 : cellE n p q' h + 4 * h ≤ 2 * v3L n + 1 / 2
      + h * (3 * (v3L n / 10 ^ 20) + v3q p * (h - 1) / 2 - v3L n + 4) := by
    unfold cellE
    rw [choose2] at h2 ⊢
    have h6 : (h : ℝ) * Real.log (v3ACut n p) ≤ h * (v3L n / 10 ^ 20) := by gcongr
    linarith
  refine h5.trans ?_
  have hq6 := S.q_le
  have hq0 := S.q_pos
  rcases Nat.lt_or_ge h 17 with h7 | h7
  · have h8 : (h : ℝ) ≤ 16 := by exact_mod_cast (by omega : h ≤ 16)
    have h9 : v3q p * (h - 1) / 2 ≤ 5 / 4 := by
      have : v3q p * (h - 1) ≤ 1 / 6 * 15 := by gcongr <;> linarith
      linarith
    nlinarith
  · have h8 : (17 : ℝ) ≤ h := by exact_mod_cast h7
    have h9 : v3q p * (h - 1) / 2 ≤ 87 / 100 * v3L n := by
      have e1 : v3q p * h ≤ v3q p * (c * v3S0 n p) := by gcongr
      have e2 := S.q_s0
      have e3 := S.logs0.1
      have e4 : v3q p * (c * v3S0 n p) ≤ 87 / 100 * (v3q p * v3S0 n p) := by
        have := mul_pos hq0 hs
        nlinarith
      nlinarith
    nlinarith

/-- Large sizes: the logarithm in terms of the distance from `s₀`. -/
theorem cell_key (S : SZ n k p) (hq : QP n p q') {h : ℕ} (hh : h ≤ cap n p) (h5 : 4 / 5 * v3S0 n p ≤ (h : ℝ)) :
    cellE n p q' h ≤ 2 * v3L n + 2 * (((v3ACut n p : ℝ) - h) * Real.log (v3ACut n p))
        + h * ((Real.log h - Real.log (v3S0 n p)) + v3q p / 2 * (h - 1 - v3S0 n p) - 1)
        + (Real.log (v3ACut n p) + 3 / 2) := by
  have hsb := S.s0_big
  have hha : h ≤ v3ACut n p := by unfold cap at hh; omega
  have hh1 : (1 : ℝ) ≤ h := by linarith
  have h2 := S.qp_choose hq hha
  have h1 := (S.log_choose_pow h hha).2
  have h4 := log_factorial_le (m := h) (by exact_mod_cast hh1)
  have hlogh : Real.log h ≤ Real.log (v3ACut n p) := Real.log_le_log (by linarith) (by exact_mod_cast hha)
  have e3 : (h : ℝ) * v3L n = h * (v3q p * v3S0 n p / 2 + Real.log (v3S0 n p)) := by rw [S.q_s0]; ring
  unfold cellE
  rw [choose2] at h2 ⊢
  rw [e3]
  linarith

theorem Hloga (S : SZ n k p) : v3H p * Real.log (v3ACut n p) ≤ 3 * (v3L n / 10 ^ 20) := by
  have h1 := S.HlogL
  have h2 := S.H_pos
  calc _ ≤ v3H p * (3 * Real.log (v3L n)) := mul_le_mul_of_nonneg_left S.loga.2.1 h2.le
    _ = 3 * (v3H p * Real.log (v3L n)) := by ring
    _ ≤ _ := by gcongr

/-- Error terms above `s₀`. -/
theorem cell_up (S : SZ n k p) {h : ℕ} (hh : h ≤ cap n p) (h6 : v3S0 n p ≤ (h : ℝ)) :
    (h : ℝ) * (Real.log h - Real.log (v3S0 n p)) ≤ 4 * v3H p ∧
      ((v3ACut n p : ℝ) - h) * Real.log (v3ACut n p) ≤ 9 * (v3L n / 10 ^ 20) ∧
      (h : ℝ) - v3S0 n p ≤ 2 * v3H p - 2 + 1 / 10 ^ 4 := by
  have hs := S.s0_pos
  have hsb := S.s0_big
  have ha := S.aCut_loc.2.1
  have hH := S.hH
  have hsH := S.s0_bigH
  have hcap := S.cap_cast
  have hhc : (h : ℝ) ≤ cap n p := by exact_mod_cast hh
  have l0 := S.loga.1
  have hx0 : (h : ℝ) - v3S0 n p ≤ 2 * v3H p - 2 + 1 / 10 ^ 4 := by linarith
  refine ⟨?_, ?_, hx0⟩
  · have e4 : Real.log h - Real.log (v3S0 n p) ≤ (h - v3S0 n p) / v3S0 n p := by
      rw [← Real.log_div (by linarith) hs.ne']
      have := Real.log_le_sub_one_of_pos (show 0 < (h : ℝ) / v3S0 n p from div_pos (by linarith) hs)
      have e5 : ((h : ℝ) - v3S0 n p) / v3S0 n p = h / v3S0 n p - 1 := by field_simp
      rw [e5]; exact this
    calc _ ≤ (h : ℝ) * ((h - v3S0 n p) / v3S0 n p) := mul_le_mul_of_nonneg_left e4 (Nat.cast_nonneg _)
      _ = (h / v3S0 n p) * (h - v3S0 n p) := by ring
      _ ≤ 2 * (2 * v3H p) := by
          refine mul_le_mul ?_ (by linarith) (by linarith) (by norm_num)
          rw [div_le_iff₀ hs]; linarith
      _ = _ := by ring
  · calc _ ≤ (3 * v3H p) * Real.log (v3ACut n p) := mul_le_mul_of_nonneg_right (by linarith) l0
      _ = 3 * (v3H p * Real.log (v3ACut n p)) := by ring
      _ ≤ _ := by linarith [S.Hloga]

/-- Error terms below `s₀`. -/
theorem cell_down (S : SZ n k p) {h : ℕ} (h5 : 4 / 5 * v3S0 n p ≤ (h : ℝ)) (h6 : (h : ℝ) < v3S0 n p) :
    (h : ℝ) * (Real.log h - Real.log (v3S0 n p)) ≤ 0 ∧
      2 * (((v3ACut n p : ℝ) - h) * Real.log (v3ACut n p))
        ≤ 18 * (v3L n / 10 ^ 20) + 2 * ((v3S0 n p - h) * Real.log (v3ACut n p)) ∧
      2 * Real.log (v3ACut n p) + v3q p / 2 ≤ h * (v3q p / 2) := by
  have hsb := S.s0_big
  have ha := S.aCut_loc.2.1
  have hH := S.hH
  have l0 := S.loga.1
  have hq0 := S.q_pos
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (sub_nonpos.mpr (Real.log_le_log (by linarith) h6.le)), ?_, ?_⟩
  · have : ((v3ACut n p : ℝ) - v3S0 n p) * Real.log (v3ACut n p) ≤ 9 * (v3L n / 10 ^ 20) := by
      calc _ ≤ (3 * v3H p) * Real.log (v3ACut n p) := mul_le_mul_of_nonneg_right (by linarith) l0
        _ = 3 * (v3H p * Real.log (v3ACut n p)) := by ring
        _ ≤ _ := by linarith [S.Hloga]
    linarith
  · have h1 : 4 / 5 * v3S0 n p * (v3q p / 2) ≤ h * (v3q p / 2) :=
      mul_le_mul_of_nonneg_right h5 (by linarith)
    have h2 := S.q_s0
    have h3 := S.logs0.2
    have h4 := S.loga.2.2
    have h7 := S.q_le
    have h8 := S.hL
    linarith

theorem s0_L (S : SZ n k p) : 114 / 10 * v3L n ≤ v3S0 n p := by
  have h1 := S.s0_ge
  have h2 : 6 * v3L n ≤ v3H p * v3L n := mul_le_mul_of_nonneg_right S.hH S.L_pos.le
  linarith

/-- **Large marked sets.** -/
theorem cell_big (S : SZ n k p) (hq : QP n p q') {h : ℕ} (hh : h ≤ cap n p)
    (h5 : 4 / 5 * v3S0 n p ≤ (h : ℝ)) : cellE n p q' h ≤ -(94 / 100) * v3L n := by
  have hL := S.hL
  have hq0 := S.q_pos
  obtain ⟨g0, g1⟩ := S.logs0
  have e2 := S.q_s0
  have hs0L := S.s0_L
  have l2 := S.loga.2.2
  refine (S.cell_key hq hh h5).trans ?_
  rcases le_or_gt (v3S0 n p) h with h6 | h6
  · obtain ⟨u1, u2, u3⟩ := S.cell_up hh h6
    have hqH : v3q p * v3H p = 1 := by rw [S.q_eq]; have := S.H_pos; field_simp
    have e7 : v3q p / 2 * (h - 1 - v3S0 n p) ≤ 1 - 29998 / 20000 * v3q p := by
      calc _ ≤ v3q p / 2 * (2 * v3H p - 3 + 1 / 10 ^ 4) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = v3q p * v3H p - v3q p / 2 * (3 - 1 / 10 ^ 4) := by ring
        _ ≤ _ := by rw [hqH]; linarith
    have e8 : (h : ℝ) * (v3q p / 2 * (h - 1 - v3S0 n p) - 1) ≤ -(299 / 100) * v3L n := by
      have h9 : (h : ℝ) * (v3q p / 2 * (h - 1 - v3S0 n p) - 1) ≤ h * (-(29998 / 20000) * v3q p) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have h10 : v3S0 n p * v3q p ≤ h * v3q p := mul_le_mul_of_nonneg_right h6 hq0.le
      linarith
    have := S.HL
    linarith
  · obtain ⟨u1, u2, u3⟩ := S.cell_down h5 h6
    have e8 : 2 * ((v3S0 n p - h) * Real.log (v3ACut n p)) ≤ (v3S0 n p - h) * (h * (v3q p / 2)) := by
      have := mul_le_mul_of_nonneg_left (show 2 * Real.log (v3ACut n p) ≤ h * (v3q p / 2) by linarith)
        (show 0 ≤ v3S0 n p - h by linarith)
      linarith
    have e9 : 0 ≤ h * (v3q p / 2) := by positivity
    linarith

/-- **All marked sets of size at least `3`.** -/
theorem cell_any (S : SZ n k p) (hq : QP n p q') {h : ℕ} (h3 : 3 ≤ h) (hh : h ≤ cap n p) :
    cellE n p q' h ≤ -(36 / 100) * v3L n := by
  have hL := S.L_pos
  rcases le_or_gt (h : ℝ) (4 / 5 * v3S0 n p) with h5 | h5
  · have := S.cell_low hq h3 (c := 4 / 5) (by norm_num) h5
    have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    linarith
  · exact (S.cell_big hq hh h5.le).trans (by linarith)

/-- **The exponent of a large cell**, relative to `e^{-h}`, after paying for its column and its size. -/
theorem cell_row (S : SZ n k p) (hq : QP n p q') {h : ℕ} (hh : h ≤ cap n p)
    (h85 : (4 / 5 : ℝ) * v3S0 n p ≤ h) :
    cellE n p q' h + h - v3L n + Real.log (v3ACut n p) ≤ v3q p / 2 * h * max ((h : ℝ) - v3S0 n p) 0 + h / 1000 := by
  have hL := S.hL
  have hq0 := S.q_pos
  obtain ⟨g0, g1⟩ := S.logs0
  have e2 := S.q_s0
  have hs0L := S.s0_L
  have l2 := S.loga.2.2
  have key := S.cell_key hq hh h85
  have hq6 := S.q_le
  rcases le_or_gt (v3S0 n p) h with h6 | h6
  · rw [max_eq_left (by linarith)]
    obtain ⟨u1, u2, u3⟩ := S.cell_up hh h6
    have e11 : v3L n - Real.log (v3S0 n p) ≤ h * (v3q p / 2) := by
      have : v3S0 n p * (v3q p / 2) ≤ h * (v3q p / 2) := mul_le_mul_of_nonneg_right h6 (by linarith)
      linarith
    have := S.HL
    linarith
  · rw [max_eq_right (by linarith), mul_zero, zero_add]
    obtain ⟨u1, u2, u3⟩ := S.cell_down h85 h6
    -- the deficit `s₀ - h` pays for the binomials and for the missing part of `L`
    have e8 : (v3S0 n p - h) * (2 * Real.log (v3ACut n p) + v3q p / 2) ≤ (v3S0 n p - h) * (h * (v3q p / 2)) :=
      mul_le_mul_of_nonneg_left u3 (by linarith)
    have h10 : v3L n - Real.log (v3S0 n p) - h * (v3q p / 2) = v3q p / 2 * (v3S0 n p - h) := by linarith
    linarith

end SZ

end ChiGnpE2E.Corr
