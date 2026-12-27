module

public import ChiGnpE2E.V3CorrInsert
public import ChiGnpE2E.V3CorrNear
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

/-!
# Rounded Histograms (`V3CorrRound`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The histograms of Section 13.6 of Paper 13 v4: for every matching `M` there is a histogram of the
residual classes with exact sums, with first moment within `e^{L⁴}` of the saddle weight (150), and
such that every partition with labels `M` and this histogram satisfies `NearClass`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- Expected number of proper partitions of a `v`-set into classes with histogram `m`. -/
noncomputable def hcount (p : ℝ) (A v : ℕ) (m : ℕ → ℕ) : ℝ :=
  (v.factorial : ℝ) * ∏ i ∈ Finset.range (A + 1),
    ((1 - p) ^ (i.choose 2) / (i.factorial : ℝ)) ^ m i / ((m i).factorial : ℝ)

theorem log_factorial_le {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) ≤ m * Real.log m - m + Real.log m + 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hf : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) hf.ne']
    push_cast
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1 hm0)
    rw [Real.log_div hm1.ne' hm0.ne', inv_div] at h1
    have h2 : 1 ≤ ((m : ℝ) + 1) * (Real.log (m + 1) - Real.log m) := by
      calc (1 : ℝ) = (m + 1) * (1 - m / (m + 1)) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hm1.le
    nlinarith

theorem log_factorial_ge (m : ℕ) : m * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hc0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 := Real.pow_div_factorial_le_exp (m : ℝ) hc0.le m
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_pow] at h2
    linarith

/-- One term of the multinomial probability: `m ≤ xj + Δ` with `Δ` small against `m`. -/
theorem term_ge {j π Δ : ℝ} {m : ℕ} (hj : 1 ≤ j) (hπ : 0 < π) (hΔ : 0 ≤ Δ)
    (hm : (m : ℝ) ≤ j * π + Δ) (hm2 : Δ = 0 ∨ 2 * Δ ≤ m) :
    -(m * Real.log j) + m - (Real.log (m + 1) + 1) - 2 * Δ
      ≤ m * Real.log π - Real.log (m.factorial : ℝ) := by
  have hj0 : 0 < j := by linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp; linarith
  · have hc0 : (0 : ℝ) < m := by exact_mod_cast hm0
    have h1 := log_factorial_le hm0
    have h2 : Real.log m ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log hc0 (by linarith)
    have h3 : -(2 * Δ) ≤ m * (Real.log π + Real.log j - Real.log m) := by
      rw [← Real.log_mul hπ.ne' hj0.ne', ← Real.log_div (by positivity) hc0.ne']
      have hx : 0 < π * j / m := by positivity
      have h4 := Real.one_sub_inv_le_log_of_pos hx
      have h5 : -(2 * Δ) ≤ m * (1 - (π * j / m)⁻¹) := by
        have h6 : (m : ℝ) / 2 ≤ π * j := by
          rcases hm2 with h | h
          · rw [h] at hm; nlinarith
          · nlinarith
        have h7 : (m : ℝ) * (1 - (π * j / m)⁻¹) = m * (π * j - m) / (π * j) := by field_simp
        rw [h7, le_div_iff₀ (by positivity)]
        nlinarith
      exact h5.trans (mul_le_mul_of_nonneg_left h4 hc0.le)
    linarith

theorem exp_num_c : Real.exp (171 / 125 : ℝ) ≤ 393 / 100 := by
  refine le_of_pow_le_pow_left₀ (by norm_num : (125 : ℕ) ≠ 0) (by norm_num) ?_
  have : Real.exp (171 / 125 : ℝ) ^ 125 = Real.exp 1 ^ 171 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
  rw [this]
  calc Real.exp 1 ^ 171 ≤ (27183 / 10000 : ℝ) ^ 171 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

theorem exp_v3SInt {A v j : ℕ} {q : ℝ} (hν : 0 < v3SaddleNu A q ((v : ℝ) / j)) :
    Real.exp (v3SInt A q v j) = (v.factorial : ℝ) / (j.factorial : ℝ)
      * (tiltedZ A (v3SaddleNu A q ((v : ℝ) / j)) q ^ j / v3SaddleNu A q ((v : ℝ) / j) ^ v) := by
  have hZ := tiltedZ_pos A hν q
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (Real.exp_pos _)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_exp]
  unfold v3SInt v3Legendre
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]

/-- The first moment of a histogram is the saddle weight times a multinomial probability. -/
theorem hcount_eq {A v j : ℕ} {p ν : ℝ} (hp1 : p < 1) (hν : 0 < ν) {m : ℕ → ℕ}
    (h0 : ∑ i ∈ Finset.range (A + 1), m i = j) (h1 : ∑ i ∈ Finset.range (A + 1), i * m i = v) :
    hcount p A v m = (v.factorial : ℝ) * (tiltedZ A ν (v3q p) ^ j / ν ^ v)
      * ∏ i ∈ Finset.range (A + 1),
          (tiltedWeight ν (v3q p) i / tiltedZ A ν (v3q p)) ^ m i / ((m i).factorial : ℝ) := by
  have hZ := tiltedZ_pos A hν (v3q p)
  set Z := tiltedZ A ν (v3q p)
  have e1 : ∀ i ∈ Finset.range (A + 1),
      ((1 - p) ^ (i.choose 2) / (i.factorial : ℝ)) ^ m i / ((m i).factorial : ℝ)
        = (Z ^ m i / ν ^ (i * m i)) * ((tiltedWeight ν (v3q p) i / Z) ^ m i / ((m i).factorial : ℝ)) := by
    intro i _
    have h2 : (1 - p) ^ (i.choose 2) / (i.factorial : ℝ) = Z / ν ^ i * (tiltedWeight ν (v3q p) i / Z) := by
      have h3 : tiltedWeight ν (v3q p) i = ν ^ i / (i.factorial : ℝ) * (1 - p) ^ (i.choose 2) :=
        tiltedWeight_eq_one_sub_p hp1 i
      rw [h3]; field_simp
    rw [h2, mul_pow, div_pow, ← pow_mul]; ring
  unfold hcount
  rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, h0, h1]
  ring

/-- Upper bound: a multinomial probability is at most `1`. -/
theorem multinomial_le {A j : ℕ} {π : ℕ → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hs : ∑ i ∈ Finset.range (A + 1), π i = 1) {m : ℕ → ℕ}
    (h0 : ∑ i ∈ Finset.range (A + 1), m i = j) (hm : ∀ i, m i ≠ 0 → i ∈ Finset.range (A + 1)) :
    (j.factorial : ℝ) * ∏ i ∈ Finset.range (A + 1), π i ^ m i / ((m i).factorial : ℝ) ≤ 1 := by
  have h1 := Finset.sum_pow_eq_sum_piAntidiag (Finset.range (A + 1)) π j
  rw [hs, one_pow] at h1
  have hmem : m ∈ (Finset.range (A + 1)).piAntidiag j :=
    Finset.mem_piAntidiag.mpr ⟨h0, hm⟩
  have h2 := Finset.single_le_sum (f := fun k : ℕ → ℕ =>
      (Nat.multinomial (Finset.range (A + 1)) k : ℝ) * ∏ i ∈ Finset.range (A + 1), π i ^ k i)
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hπ i) _)) hmem
  rw [← h1] at h2
  refine le_trans (le_of_eq ?_) h2
  have h3 := Nat.multinomial_spec (Finset.range (A + 1)) m
  rw [h0] at h3
  have h4 : ((∏ i ∈ Finset.range (A + 1), (m i).factorial : ℕ) : ℝ)
      * (Nat.multinomial (Finset.range (A + 1)) m : ℝ) = (j.factorial : ℝ) := by exact_mod_cast h3
  push_cast at h4
  rw [← h4, Finset.prod_div_distrib]
  have h5 : (∏ i ∈ Finset.range (A + 1), ((m i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
  field_simp

/-- Lower bound for the multinomial probability of a rounded histogram. -/
theorem multinomial_ge {A j : ℕ} (hj : 1 ≤ j) {π : ℕ → ℝ} (hπ : ∀ i, 0 < π i) {m : ℕ → ℕ}
    (h0 : ∑ i ∈ Finset.range (A + 1), m i = j) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hm : ∀ i ∈ Finset.range (A + 1), (m i : ℝ) ≤ j * π i + δ i)
    (hm2 : ∀ i ∈ Finset.range (A + 1), δ i = 0 ∨ 2 * δ i ≤ m i) :
    Real.exp (-(((A : ℝ) + 1) * (Real.log (j + 1) + 1) + 2 * ∑ i ∈ Finset.range (A + 1), δ i))
      ≤ (j.factorial : ℝ) * ∏ i ∈ Finset.range (A + 1), π i ^ m i / ((m i).factorial : ℝ) := by
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hpos : ∀ i ∈ Finset.range (A + 1), 0 < π i ^ m i / ((m i).factorial : ℝ) := fun i _ => by
    have := hπ i; positivity
  have hP := Finset.prod_pos hpos
  rw [← Real.le_log_iff_exp_le (mul_pos (by positivity) hP), Real.log_mul (by positivity) hP.ne',
    Real.log_prod fun i hi => (hpos i hi).ne']
  have h1 : ∀ i ∈ Finset.range (A + 1),
      -((m i : ℝ) * Real.log j) + m i - (Real.log (j + 1) + 1) - 2 * δ i
        ≤ Real.log (π i ^ m i / ((m i).factorial : ℝ)) := by
    intro i hi
    have h2 := term_ge hj0 (hπ i) (hδ i) (hm i hi) (hm2 i hi)
    have hmj : (m i : ℝ) ≤ j := by
      rw [← h0]; exact_mod_cast Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hi
    have h3 : Real.log ((m i : ℝ) + 1) ≤ Real.log ((j : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div (pow_pos (hπ i) _).ne' (by positivity), Real.log_pow]
    linarith
  have h4 := Finset.sum_le_sum h1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h4
  have h5 : ∑ i ∈ Finset.range (A + 1), (m i : ℝ) = j := by exact_mod_cast h0
  rw [h5] at h4
  have h6 := log_factorial_ge j
  push_cast at h4
  linarith

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem s0_le_sq (S : SZ n k p) : v3S0 n p ≤ v3L n ^ 2 := by
  have h1 := S.s0_bounds.2
  have h2 := S.HL
  have := S.H_pos
  have := S.L_pos
  nlinarith

theorem k_big (S : SZ n k p) : v3L n ^ 10 ≤ k := by
  have h1 := S.Lpow_n (i := 13) (by norm_num)
  have h2 := S.s0_le_sq
  have h3 := S.s_bounds.2
  have hL := S.L_pos
  have hL1 := S.hL
  have hk := S.k_pos
  rw [div_le_iff₀ hk] at h3
  have h4 : v3L n ^ 13 ≤ (v3L n ^ 2 + 1) * k := by nlinarith
  have h5 : (v3L n ^ 2 + 1) * k ≤ v3L n ^ 3 * k := by
    refine mul_le_mul_of_nonneg_right ?_ hk.le
    nlinarith [pow_pos hL 2]
  have h6 : v3L n ^ 3 * v3L n ^ 10 ≤ v3L n ^ 3 * k := by
    calc _ = v3L n ^ 13 := by ring
      _ ≤ _ := h4.trans h5
  exact le_of_mul_le_mul_left h6 (by positivity)

theorem log_k_le (S : SZ n k p) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ k) : Real.log x ≤ v3L n := by
  refine Real.log_le_log hx0 (hx.trans ?_)
  have h1 := S.s_bounds.1
  have h2 := S.s0_big
  rw [le_div_iff₀ S.k_pos] at h1
  nlinarith [S.k_pos]

/-- Central weights are not small. -/
theorem pi_central (S : SZ n k p) {s' : ℝ} (h1 : v3S0 n p - 1 / 50 ≤ s')
    (h2 : s' ≤ v3S0 n p + 1 / 10 ^ 30) {i : ℕ} (hi : |(i : ℝ) - s'| ≤ 1) :
    1 / (10 * v3H p) ≤ v3PiExtrap (cap n p) (v3q p) s' i := by
  have hH := S.hH
  have hH0 := S.H_pos
  have G := S.gaussReg (s' := s') (h := cap n p) h1 h2 (by unfold cap; omega) (by unfold cap; omega)
  obtain ⟨β, B⟩ := G.sadB
  have h1 := B.piLo i (hi.trans (by rw [le_div_iff₀ (by norm_num)]; linarith [S.L_sqrt]))
  rw [← S.q_eq] at h1
  refine le_trans ?_ h1
  have h2 : 9 / 10 ≤ gw (v3H p) β ((i : ℝ) - s') := by
    unfold gw
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h3 : ((i : ℝ) - s') ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hi
    have h4 : ((i : ℝ) - s') ^ 2 / (2 * v3H p) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h5 : |β * ((i : ℝ) - s')| ≤ 1 / 150 := by
      rw [abs_mul]
      have := B.hβ
      have h6 : 1 / (25 * v3H p) ≤ 1 / 150 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      calc _ ≤ 1 / 150 * 1 := mul_le_mul (this.trans h6) hi (abs_nonneg _) (by norm_num)
        _ = _ := mul_one _
    have h7 := (abs_le.mp h5).1
    have h8 : -((i : ℝ) - s') ^ 2 / (2 * v3H p) = -(((i : ℝ) - s') ^ 2 / (2 * v3H p)) := by ring
    rw [h8]; linarith
  have hQ : Real.sqrt (2 * Real.pi * v3H p) ≤ 7 * v3H p := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hQ0 : 0 < Real.sqrt (2 * Real.pi * v3H p) := Real.sqrt_pos.mpr (by positivity)
  unfold gd
  calc 1 / (10 * v3H p) ≤ 998 / 1000 * ((9 / 10) / (7 * v3H p)) := by
        have e : 998 / 1000 * ((9 / 10) / (7 * v3H p)) = 8982 / 70000 * (1 / v3H p) := by
          field_simp; norm_num
        have e2 : 1 / (10 * v3H p) = 1 / 10 * (1 / v3H p) := by field_simp
        rw [e, e2]
        have : 0 < 1 / v3H p := by positivity
        nlinarith
    _ ≤ _ := by gcongr

/-- Weights below `s' - 10 √(HL)` are at most `n^{-20}`. -/
theorem pi_low (S : SZ n k p) {s' : ℝ} (h1 : v3S0 n p - 1 / 50 ≤ s')
    (h2 : s' ≤ v3S0 n p + 1 / 10 ^ 30) {i : ℕ}
    (hi : (i : ℝ) < s' - 10 * Real.sqrt (v3H p * v3L n)) :
    v3PiExtrap (cap n p) (v3q p) s' i ≤ Real.exp (-(20 * v3L n)) := by
  have hH := S.hH
  have hH0 := S.H_pos
  have hL := S.hL
  have hL0 := S.L_pos
  have G := S.gaussReg (s' := s') (h := cap n p) h1 h2 (by unfold cap; omega) (by unfold cap; omega)
  obtain ⟨β, B⟩ := G.sadB
  have hsq := G.sqrt_ge
  have h3 := B.piHi i
  rw [← S.q_eq] at h3
  set r := 10 * Real.sqrt (v3H p * v3L n) with hr
  have hr2 : r ^ 2 = 100 * (v3H p * v3L n) := by
    rw [hr, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hr0 : 0 < r := by positivity
  have hr10 : 10 ≤ r := by
    refine le_of_sq_le_sq ?_ hr0.le
    rw [hr2]; nlinarith
  refine h3.trans ?_
  have h6 : gw (v3H p) β ((i : ℝ) - s') ≤ Real.exp (-(20 * v3L n)) := by
    unfold gw
    refine Real.exp_le_exp.mpr ?_
    set z := s' - (i : ℝ) with hz
    have hz1 : r ≤ z := by linarith
    have e : (i : ℝ) - s' = -z := by rw [hz]; ring
    rw [e]
    have h7 : β * -z ≤ 1 / (25 * v3H p) * z := by
      have := (abs_le.mp B.hβ).1; nlinarith
    have h8 : -(-z) ^ 2 / (2 * v3H p) + 1 / (25 * v3H p) * z
        = -(z * (z - 2 / 25)) / (2 * v3H p) := by field_simp; ring
    have h9 : -(z * (z - 2 / 25)) / (2 * v3H p) ≤ -(20 * v3L n) := by
      rw [div_le_iff₀ (by positivity)]
      have : r * (r / 2) ≤ z * (z - 2 / 25) :=
        mul_le_mul hz1 (by linarith) (by positivity) (by linarith)
      have h10 : r * (r / 2) = 50 * (v3H p * v3L n) := by
        rw [show r * (r / 2) = r ^ 2 / 2 by ring, hr2]; ring
      nlinarith [mul_pos hH0 hL0]
    linarith
  unfold gd
  have h7 : gw (v3H p) β ((i : ℝ) - s') / Real.sqrt (2 * Real.pi * v3H p)
      ≤ Real.exp (-(20 * v3L n)) / 2 :=
    div_le_div₀ (Real.exp_pos _).le h6 (by norm_num) (by linarith)
  have := Real.exp_pos (-(20 * v3L n))
  linarith

/-- The exponential moment (152) of the saddle law. -/
theorem pi_mom (S : SZ n k p) {s s' : ℝ} (h1 : v3S0 n p - 1 / 50 ≤ s')
    (h2 : s' ≤ v3S0 n p + 1 / 10 ^ 30) (h3 : s' ≤ s) (h4 : s - 11 / 1000 ≤ s') (T : Finset ℕ) :
    Real.exp (4 * v3q p * (s - s'))
      * ∑ i ∈ T, v3PiExtrap (cap n p) (v3q p) s' i * Real.exp (-(4 * v3q p) * ((i : ℝ) - s'))
      ≤ 395 / 100 := by
  have hH := S.hH
  have hH0 := S.H_pos
  have G := S.gaussReg (s' := s') (h := cap n p) h1 h2 (by unfold cap; omega) (by unfold cap; omega)
  obtain ⟨β, B⟩ := G.sadB
  have hq0 : 0 < v3q p := v3q_pos S.hp0 S.hp1
  have hmom := B.expMom hH (-(4 * v3q p)) T
  rw [← S.q_eq] at hmom
  have hEE : Real.exp (4 * v3q p * (s - s')) * Real.exp ((β + -(4 * v3q p)) ^ 2 * v3H p / 2)
      ≤ 393 / 100 := by
    rw [← Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) exp_num_c
    have hq6 : v3q p ≤ 1 / 6 := by
      rw [S.q_eq]; exact one_div_le_one_div_of_le (by norm_num) hH
    have h1 : 4 * v3q p * (s - s') ≤ 74 / 10 ^ 4 := by
      calc 4 * v3q p * (s - s') ≤ 4 * (1 / 6) * (11 / 1000) := by
            refine mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
        _ ≤ _ := by norm_num
    have h2 : (β + -(4 * v3q p)) ^ 2 ≤ (101 / 25 * v3q p) ^ 2 := by
      have h3 := B.hβ
      have h4 : 1 / (25 * v3H p) = v3q p / 25 := by rw [S.q_eq]; field_simp
      rw [h4] at h3
      obtain ⟨h5, h6⟩ := abs_le.mp h3
      exact sq_le_sq' (by linarith) (by linarith)
    have h3 : v3q p * v3H p = 1 := by rw [S.q_eq]; field_simp
    have h4 : (101 / 25 * v3q p) ^ 2 * v3H p / 2 = (101 / 25) ^ 2 / 2 * v3q p := by
      calc _ = (101 / 25) ^ 2 / 2 * v3q p * (v3q p * v3H p) := by ring
        _ = _ := by rw [h3, mul_one]
    have h5 : (β + -(4 * v3q p)) ^ 2 * v3H p / 2 ≤ (101 / 25) ^ 2 / 2 * v3q p := by
      rw [← h4]; gcongr
    nlinarith
  calc _ ≤ Real.exp (4 * v3q p * (s - s'))
        * (1003 / 1000 * Real.exp ((β + -(4 * v3q p)) ^ 2 * v3H p / 2)) :=
        mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
    _ = 1003 / 1000 * (Real.exp (4 * v3q p * (s - s'))
        * Real.exp ((β + -(4 * v3q p)) ^ 2 * v3H p / 2)) := by ring
    _ ≤ 1003 / 1000 * (393 / 100) := by gcongr
    _ ≤ _ := by norm_num

/-- The size of the correction to the two central entries. -/
noncomputable def Dl (n : ℕ) (p : ℝ) : ℝ := ((cap n p + 1 : ℕ) : ℝ) ^ 2 + 1

theorem Dl_facts (S : SZ n k p) : 0 ≤ Dl n p ∧ Dl n p ≤ v3L n ^ 3 ∧ 6 * Dl n p ≤ k / 100 ∧
    3 * Dl n p + 1 ≤ 998 / 1000 * (k : ℝ) * (1 / (10 * v3H p)) := by
  have hH := S.hH
  have hH0 := S.H_pos
  have hL := S.hL
  have hL0 := S.L_pos
  have hs2 := S.s0_le_sq
  have hkb := S.k_big
  have hAs : ((cap n p + 1 : ℕ) : ℝ) ≤ 2 * v3S0 n p := by
    push_cast; rw [S.cap_cast]; linarith [S.s0_bigH, S.aCut_loc.2.1]
  have h2 : (1 : ℝ) ≤ v3L n ^ 4 := one_le_pow₀ (by linarith)
  have hD : Dl n p ≤ v3L n ^ 3 := by
    have h1 : ((cap n p + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (2 * v3H p * v3L n)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hAs.trans (by linarith [S.s0_bounds.2])) 2
    have h3 : (2 * (2 * v3H p * v3L n)) ^ 2 = 16 * v3H p ^ 2 * v3L n ^ 2 := by ring
    have h4 : 10 ^ 60 * v3H p ^ 2 ≤ v3L n := S.Hpow (by norm_num)
    have h5 : (1 : ℝ) ≤ v3L n ^ 2 := one_le_pow₀ (by linarith)
    have h6 : 10 ^ 60 * v3H p ^ 2 * v3L n ^ 2 ≤ v3L n * v3L n ^ 2 := by gcongr
    have h7 : 36 ≤ v3H p ^ 2 := by nlinarith
    unfold Dl
    nlinarith
  have h34 : v3L n ^ 3 ≤ v3L n ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL6 : 10 ^ 50 * (v3L n ^ 4 * v3H p) ≤ k := by
    refine le_trans ?_ hkb
    have h3 : (1 : ℝ) ≤ v3L n ^ 4 := h2
    have h4 := S.HL
    calc 10 ^ 50 * (v3L n ^ 4 * v3H p) ≤ v3L n ^ 4 * v3L n * v3L n ^ 4 := by
          have : 10 ^ 50 * (v3L n ^ 4 * v3H p) ≤ v3L n ^ 4 * v3L n := by
            have := mul_le_mul_of_nonneg_left (show 10 ^ 50 * v3H p ≤ v3L n by linarith)
              (show 0 ≤ v3L n ^ 4 by positivity)
            linarith
          exact this.trans (le_mul_of_one_le_right (by positivity) h3)
      _ = v3L n ^ 9 := by ring
      _ ≤ v3L n ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : v3L n ^ 4 * 6 ≤ v3L n ^ 4 * v3H p := by gcongr
  refine ⟨by unfold Dl; positivity, hD, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [mul_one_div, le_div_iff₀ (by positivity)]
    have h6 : (3 * Dl n p + 1) * (10 * v3H p) ≤ 16 * v3L n ^ 4 * (10 * v3H p) := by
      gcongr; linarith
    linarith

/-- Data of a rounded histogram for `v` vertices, `j` classes and mean `s'`. -/
structure RHist (n : ℕ) (p s' : ℝ) (v j : ℕ) (m : ℕ → ℕ) (c : ℕ) : Prop where
  supp : ∀ i, m i ≠ 0 → s' - 10 * Real.sqrt (v3H p * v3L n) ≤ i ∧ i ≤ cap n p
  sum0 : ∑ i ∈ Finset.range (cap n p + 1), m i = j
  sum1 : ∑ i ∈ Finset.range (cap n p + 1), i * m i = v
  cle : (c : ℝ) ≤ s'
  cge : s' < c + 1
  cA : c + 1 ≤ cap n p
  up : ∀ i ∈ Finset.range (cap n p + 1), (m i : ℝ) ≤ (j : ℝ) * v3PiExtrap (cap n p) (v3q p) s' i
      + (if i = c ∨ i = c + 1 then Dl n p else 0)
  big : ∀ i, i = c ∨ i = c + 1 → 2 * Dl n p ≤ m i

theorem pi_sum (S : SZ n k p) {s' : ℝ} (h1 : v3S0 n p - 1 / 50 ≤ s')
    (h2 : s' ≤ v3S0 n p + 1 / 10 ^ 30) :
    ∑ i ∈ Finset.range (cap n p + 1), v3PiExtrap (cap n p) (v3q p) s' i = 1 ∧
    ∑ i ∈ Finset.range (cap n p + 1), (i : ℝ) * v3PiExtrap (cap n p) (v3q p) s' i = s' ∧
    0 < v3SaddleNu (cap n p) (v3q p) s' := by
  have hsb := S.s0_big
  have hsA : s' < (cap n p : ℝ) := by rw [S.cap_cast]; linarith [S.aCut_loc.1, S.hH]
  have hA1 : 1 ≤ cap n p := by unfold cap; have := S.a_nat; omega
  obtain ⟨hν, hmean⟩ := v3SaddleNu_spec hA1 (v3q p) (show 0 < s' by linarith) hsA
  have hπP : ∀ i ∈ Finset.range (cap n p + 1),
      tiltedPMF (cap n p) (v3SaddleNu (cap n p) (v3q p) s') (v3q p) i
        = v3PiExtrap (cap n p) (v3q p) s' i := by
    intro i hi
    have : i ≤ cap n p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [tiltedPMF, this, v3PiExtrap]
  refine ⟨?_, ?_, hν⟩
  · rw [← Finset.sum_congr rfl hπP]; exact tiltedPMF_sum_eq_one _ hν _
  · nth_rewrite 2 [← hmean]; unfold finMean
    exact Finset.sum_congr rfl fun i hi => by rw [hπP i hi]

theorem low_sum (S : SZ n k p) {s' : ℝ} (h1 : v3S0 n p - 1 / 50 ≤ s')
    (h2 : s' ≤ v3S0 n p + 1 / 10 ^ 30) {j lo : ℕ} (hj : j ≤ k)
    (hlo : lo = ⌈s' - 10 * Real.sqrt (v3H p * v3L n)⌉₊) :
    (j : ℝ) * (∑ i ∈ (Finset.range (cap n p + 1)) \ (Finset.Icc lo (cap n p)),
      ((cap n p + 1 : ℕ) : ℝ) * v3PiExtrap (cap n p) (v3q p) s' i) ≤ 1 := by
  have h3 : ∀ i ∈ (Finset.range (cap n p + 1)) \ (Finset.Icc lo (cap n p)),
      ((cap n p + 1 : ℕ) : ℝ) * v3PiExtrap (cap n p) (v3q p) s' i
        ≤ ((cap n p + 1 : ℕ) : ℝ) * Real.exp (-(20 * v3L n)) := by
    intro i hi
    obtain ⟨h4, h5⟩ := Finset.mem_sdiff.mp hi
    have h6 : i < lo := by
      by_contra hcc
      exact h5 (Finset.mem_Icc.mpr ⟨not_lt.mp hcc, Nat.lt_succ_iff.mp (Finset.mem_range.mp h4)⟩)
    rw [hlo] at h6
    exact mul_le_mul_of_nonneg_left (S.pi_low h1 h2 (Nat.lt_ceil.mp h6)) (Nat.cast_nonneg _)
  have h4 := (Finset.sum_le_sum h3).trans (le_of_eq (Finset.sum_const _))
  rw [nsmul_eq_mul] at h4
  have h5 : (((Finset.range (cap n p + 1)) \ (Finset.Icc lo (cap n p))).card : ℝ)
      ≤ ((cap n p + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
  have h6 : Real.exp (-(20 * v3L n)) = ((n : ℝ) ^ 20)⁻¹ := by
    rw [Real.exp_neg, ← S.exp_L, ← Real.exp_natCast_mul]; norm_num
  have hn := S.n_pos
  have hn1 : (1 : ℝ) ≤ n := by linarith [S.n_ge]
  have hsq := S.s0_sq_le
  have hsb := S.s0_big
  have hAs : ((cap n p + 1 : ℕ) : ℝ) ≤ n := by
    push_cast; rw [S.cap_cast]; nlinarith [S.s0_bigH, S.aCut_loc.2.1]
  have hjn : (j : ℝ) ≤ n := by
    have h7 := S.s_bounds.1
    rw [le_div_iff₀ S.k_pos] at h7
    have h8 : (j : ℝ) ≤ k := by exact_mod_cast hj
    nlinarith [S.k_pos]
  calc _ ≤ (j : ℝ) * (((cap n p + 1 : ℕ) : ℝ) * (((cap n p + 1 : ℕ) : ℝ) * Real.exp (-(20 * v3L n)))) := by
        refine mul_le_mul_of_nonneg_left (h4.trans ?_) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right h5 (by positivity)
    _ ≤ (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) ^ 20)⁻¹)) := by rw [h6]; gcongr
    _ = ((n : ℝ) ^ 17)⁻¹ := by field_simp
    _ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn1)

theorem exists_rhist (S : SZ n k p) {v j : ℕ} (hj : j ≤ k)
    (hjge : 998 / 1000 * (k : ℝ) ≤ j) (h1 : v3S0 n p - 1 / 50 ≤ (v : ℝ) / j)
    (h2 : (v : ℝ) / j ≤ v3S0 n p + 1 / 10 ^ 30) : ∃ m c, RHist n p ((v : ℝ) / j) v j m c := by
  obtain ⟨d0, -, -, d3⟩ := S.Dl_facts
  have hk := S.k_pos
  have hH := S.hH
  have hL := S.hL
  have hsb := S.s0_big
  have hj0 : (0 : ℝ) < j := by linarith
  have hj1 : 1 ≤ j := by exact_mod_cast hj0
  obtain ⟨p0, p1, -⟩ := S.pi_sum h1 h2
  set s' := (v : ℝ) / (j : ℝ) with hs'
  set π : ℕ → ℝ := v3PiExtrap (cap n p) (v3q p) s' with hπ
  have hπ0 : ∀ i, 0 < π i := fun i => pi_pos _ _ _ _
  set r := 10 * Real.sqrt (v3H p * v3L n) with hr
  have hr1 : 10 ≤ r := by
    have : 1 ≤ Real.sqrt (v3H p * v3L n) := Real.one_le_sqrt.mpr (by nlinarith)
    linarith
  set c := ⌊s'⌋₊ with hc
  have hs'0 : 0 < s' := by linarith
  have hc1 : (c : ℝ) ≤ s' := Nat.floor_le hs'0.le
  have hc2 : s' < c + 1 := Nat.lt_floor_add_one s'
  set lo := ⌈s' - r⌉₊ with hlo
  have hlo1 : s' - r ≤ lo := Nat.le_ceil _
  have hloc : lo ≤ c := by
    rw [hlo, Nat.ceil_le]; linarith
  have hcA : c + 1 ≤ cap n p := by
    have : (c : ℝ) + 1 ≤ cap n p := by rw [S.cap_cast]; linarith [S.aCut_loc.1]
    exact_mod_cast this
  have hbig : ∀ i : ℕ, |(i : ℝ) - s'| ≤ 1 → 3 * Dl n p + 1 ≤ (j : ℝ) * π i := by
    intro i hi
    refine d3.trans (mul_le_mul hjge (S.pi_central h1 h2 hi) ?_ hj0.le)
    have := S.H_pos; positivity
  have hc0' := hbig c (by rw [abs_le]; constructor <;> linarith)
  have hc1' := hbig (c + 1) (by push_cast; rw [abs_le]; constructor <;> linarith)
  have htail := S.low_sum h1 h2 hj hlo
  obtain ⟨m, m1, m2, m3, m4, m5, m6⟩ := exists_v3_rounded_histogram (v := v) (l := j) (i_lo := lo)
    (A₀ := cap n p) (c₀ := c) (π := π) hloc hcA (fun i _ => (hπ0 i).le) p0 p1 hj1 (Δ_band := Dl n p)
    (by unfold Dl; linarith) (by linarith) (by linarith)
  have hsub : Finset.Icc lo (cap n p) ⊆ Finset.range (cap n p + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_Icc.mp hi).2)
  have hzero : ∀ i ∈ Finset.range (cap n p + 1), i ∉ Finset.Icc lo (cap n p) → m i = 0 := by
    intro i _ hi
    by_contra h
    exact hi (Finset.mem_Icc.mpr (m1 i h))
  refine ⟨m, c, ⟨fun i hi => ⟨hlo1.trans (by exact_mod_cast (m1 i hi).1), (m1 i hi).2⟩, ?_, ?_, hc1, hc2,
    hcA, ?_, ?_⟩⟩
  · rw [← m2]; exact (Finset.sum_subset hsub hzero).symm
  · rw [← m3]
    exact (Finset.sum_subset hsub fun i hi hi' => by rw [hzero i hi hi', mul_zero]).symm
  · intro i hi
    by_cases h3 : i = c ∨ i = c + 1
    · rw [ite_eq_left h3]
      rcases h3 with rfl | rfl
      · linarith [(abs_le.mp m5).2]
      · linarith [(abs_le.mp m6).2]
    · rw [ite_eq_right h3, add_zero]
      by_cases h4 : i ∈ Finset.Icc lo (cap n p)
      · rw [not_or] at h3
        rw [m4 i h4 h3.1 h3.2]
        exact Nat.floor_le (mul_nonneg hj0.le (hπ0 i).le)
      · rw [hzero i hi h4]; push_cast; exact mul_nonneg hj0.le (hπ0 i).le
  · rintro i (rfl | rfl)
    · linarith [(abs_le.mp m5).1]
    · linarith [(abs_le.mp m6).1]

theorem RHist.central {s' : ℝ} {v j : ℕ} {m : ℕ → ℕ} {c : ℕ} (R : RHist n p s' v j m c) (x : ℝ) :
    ∑ i ∈ Finset.range (cap n p + 1), (if i = c ∨ i = c + 1 then x else 0) = 2 * x := by
  have hcA := R.cA
  rw [← Finset.sum_filter]
  have : (Finset.range (cap n p + 1)).filter (fun i => i = c ∨ i = c + 1) = {c, c + 1} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [this, Finset.sum_pair (by omega)]; ring

/-- (152) for the rounded histogram. -/
theorem RHist.mom (S : SZ n k p) {s s' : ℝ} {v j : ℕ} {m : ℕ → ℕ} {c : ℕ}
    (R : RHist n p s' v j m c) (h1 : v3S0 n p - 1 / 50 ≤ s')
    (h2 : s' ≤ v3S0 n p + 1 / 10 ^ 30) (h3 : s' ≤ s) (h4 : s - 11 / 1000 ≤ s') :
    ∑ i ∈ Finset.range (cap n p + 1), (m i : ℝ) * Real.exp (4 * v3q p * max (s - i) 0)
      ≤ 495 / 100 * j + k / 100 := by
  obtain ⟨d0, -, d2, -⟩ := S.Dl_facts
  have hH := S.hH
  have hq0 : 0 < v3q p := v3q_pos S.hp0 S.hp1
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  set π : ℕ → ℝ := v3PiExtrap (cap n p) (v3q p) s' with hπ
  have hπ0 : ∀ i, 0 < π i := fun i => pi_pos _ _ _ _
  have hterm : ∀ i ∈ Finset.range (cap n p + 1),
      (m i : ℝ) * Real.exp (4 * v3q p * max (s - i) 0)
        ≤ (j : ℝ) * π i + (j : ℝ) * (Real.exp (4 * v3q p * (s - s'))
            * (π i * Real.exp (-(4 * v3q p) * ((i : ℝ) - s'))))
          + (if i = c ∨ i = c + 1 then 3 * Dl n p else 0) := by
    intro i hi
    have h5 := R.up i hi
    set E := Real.exp (4 * v3q p * (s - s')) * Real.exp (-(4 * v3q p) * ((i : ℝ) - s')) with hE
    have h6 : Real.exp (4 * v3q p * max (s - i) 0) ≤ 1 + E := by
      rw [hE, ← Real.exp_add]
      have e : 4 * v3q p * (s - s') + -(4 * v3q p) * ((i : ℝ) - s') = 4 * v3q p * (s - i) := by ring
      rw [e]
      rcases max_choice (s - i) 0 with h | h <;> rw [h]
      · linarith
      · rw [mul_zero, Real.exp_zero]; linarith [Real.exp_pos (4 * v3q p * (s - i))]
    have h7 : 0 ≤ (j : ℝ) * π i := mul_nonneg hj0 (hπ0 i).le
    have hX := Real.exp_pos (4 * v3q p * max (s - i) 0)
    have e2 : (j : ℝ) * π i + (j : ℝ) * (Real.exp (4 * v3q p * (s - s'))
            * (π i * Real.exp (-(4 * v3q p) * ((i : ℝ) - s')))) = (j : ℝ) * π i * (1 + E) := by
      rw [hE]; ring
    rw [e2]
    have h8 := mul_le_mul_of_nonneg_left h6 h7
    by_cases h9 : i = c ∨ i = c + 1
    · rw [ite_eq_left h9] at h5 ⊢
      have h10 : Real.exp (4 * v3q p * max (s - i) 0) ≤ 3 := by
        have h11 : max (s - (i : ℝ)) 0 ≤ 102 / 100 := by
          have h12 : (c : ℝ) ≤ i := by rcases h9 with rfl | rfl <;> push_cast <;> linarith
          exact max_le (by linarith [R.cge]) (by norm_num)
        have h13 : 4 * v3q p * max (s - (i : ℝ)) 0 ≤ 1 := by
          have : v3q p ≤ 1 / 6 := by
            rw [S.q_eq]; exact one_div_le_one_div_of_le (by norm_num) hH
          calc 4 * v3q p * max (s - (i : ℝ)) 0 ≤ 4 * (1 / 6) * (102 / 100) := by gcongr
            _ ≤ 1 := by norm_num
        exact (Real.exp_le_exp.mpr h13).trans (by linarith [Real.exp_one_lt_d9])
      have h14 := mul_le_mul_of_nonneg_right h5 hX.le
      have h15 := mul_le_mul_of_nonneg_left h10 d0
      linarith
    · rw [ite_eq_right h9, add_zero] at h5
      rw [ite_eq_right h9, add_zero]
      exact (mul_le_mul_of_nonneg_right h5 hX.le).trans h8
  refine (Finset.sum_le_sum hterm).trans ?_
  obtain ⟨p0, -, -⟩ := S.pi_sum h1 h2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, R.central, ← Finset.mul_sum, p0,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have h16 := mul_le_mul_of_nonneg_left (S.pi_mom h1 h2 h3 h4 (Finset.range (cap n p + 1))) hj0
  linarith

/-- (150) for the rounded histogram: `1 ≤ c_M ≤ e^{L⁴}`. -/
theorem RHist.count (S : SZ n k p) {v j : ℕ} {m : ℕ → ℕ} {c : ℕ}
    (R : RHist n p ((v : ℝ) / j) v j m c) (hj1 : 1 ≤ j) (hj : j ≤ k)
    (h1 : v3S0 n p - 1 / 50 ≤ (v : ℝ) / j) (h2 : (v : ℝ) / j ≤ v3S0 n p + 1 / 10 ^ 30) :
    hcount p (cap n p) v m ≤ Real.exp (v3SInt (cap n p) (v3q p) v j) ∧
    Real.exp (v3SInt (cap n p) (v3q p) v j) ≤ Real.exp (v3L n ^ 4) * hcount p (cap n p) v m := by
  obtain ⟨d0, d1, -, -⟩ := S.Dl_facts
  obtain ⟨p0, -, hν⟩ := S.pi_sum h1 h2
  have hL := S.hL
  have hL0 := S.L_pos
  have hZ := tiltedZ_pos (cap n p) hν (v3q p)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have e1 := hcount_eq S.hp1 hν R.sum0 R.sum1
  have e2 := exp_v3SInt (A := cap n p) (q := v3q p) hν
  set π : ℕ → ℝ := v3PiExtrap (cap n p) (v3q p) ((v : ℝ) / j) with hπ
  have hπ0 : ∀ i, 0 < π i := fun i => pi_pos _ _ _ _
  have e3 : ∏ i ∈ Finset.range (cap n p + 1),
        (tiltedWeight (v3SaddleNu (cap n p) (v3q p) ((v : ℝ) / j)) (v3q p) i
          / tiltedZ (cap n p) (v3SaddleNu (cap n p) (v3q p) ((v : ℝ) / j)) (v3q p)) ^ m i
          / ((m i).factorial : ℝ)
      = ∏ i ∈ Finset.range (cap n p + 1), π i ^ m i / ((m i).factorial : ℝ) := rfl
  rw [e3] at e1
  set E := Real.exp (v3SInt (cap n p) (v3q p) v j) with hE
  set P := ∏ i ∈ Finset.range (cap n p + 1), π i ^ m i / ((m i).factorial : ℝ) with hP
  have hE0 : 0 < E := Real.exp_pos _
  have e4 : hcount p (cap n p) v m = E * ((j.factorial : ℝ) * P) := by
    rw [e1, e2]; field_simp
  rw [e4]
  have hup := multinomial_le (fun i => (hπ0 i).le) p0 R.sum0
    (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (R.supp i hi).2))
  have hlo := multinomial_ge hj1 hπ0 R.sum0 (δ := fun i => if i = c ∨ i = c + 1 then Dl n p else 0)
    (fun i => by split_ifs <;> linarith) R.up (fun i _ => by
      by_cases h : i = c ∨ i = c + 1
      · right; simp only [h, ite_true]; exact R.big i h
      · left; simp only [h, ite_false])
  rw [R.central] at hlo
  refine ⟨mul_le_of_le_one_right hE0.le hup, ?_⟩
  have h5 : ((cap n p : ℝ) + 1) * (Real.log (j + 1) + 1) + 2 * (2 * Dl n p) ≤ v3L n ^ 4 := by
    have hA : (cap n p : ℝ) + 1 ≤ 3 * (v3H p * v3L n) := by
      rw [S.cap_cast]
      have := S.aCut_loc.2.1; have := S.s0_bounds.2; have := S.hH
      nlinarith [mul_pos S.H_pos hL0]
    have hlog : Real.log ((j : ℝ) + 1) ≤ 2 * v3L n := by
      have h6 : Real.log (2 * (j : ℝ)) = Real.log 2 + Real.log j :=
        Real.log_mul (by norm_num) hj0.ne'
      have h7 := S.log_k_le hj0 (by exact_mod_cast hj)
      have h8 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * (j : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        linarith
      have := Real.log_two_lt_d9
      linarith
    have hl0 : 0 ≤ Real.log ((j : ℝ) + 1) + 1 := by
      have : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith)
      linarith
    have h9 := S.HL
    have h10 : 3 * (v3H p * v3L n) ≤ v3L n * v3L n := by nlinarith
    have h11 : ((cap n p : ℝ) + 1) * (Real.log (j + 1) + 1) ≤ v3L n * v3L n * (3 * v3L n) :=
      mul_le_mul (hA.trans h10) (by linarith) hl0 (by positivity)
    have h12 : v3L n * v3L n * (3 * v3L n) = 3 * v3L n ^ 3 := by ring
    have h13 : 7 * v3L n ^ 3 ≤ v3L n * v3L n ^ 3 := by gcongr; linarith
    have h14 : v3L n * v3L n ^ 3 = v3L n ^ 4 := by ring
    linarith
  have h6 : Real.exp (-(v3L n ^ 4)) ≤ (j.factorial : ℝ) * P :=
    (Real.exp_le_exp.mpr (by linarith)).trans hlo
  calc E = Real.exp (v3L n ^ 4) * (E * Real.exp (-(v3L n ^ 4))) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ _ := by gcongr

/-! ### The numerical hypotheses of Lemma 15.4 -/

theorem log_k (S : SZ n k p) :
    |Real.log k - v3S0 n p / (2 * v3H p)| ≤ 1 / 10 ^ 10 ∧ 9 / 10 * v3L n ≤ Real.log k := by
  have hs0 := S.s0_pos
  have hsb := S.s0_big
  have hk := S.k_pos
  have hn := S.n_pos
  obtain ⟨s1, s2⟩ := S.s_bounds
  have hs : 0 < (n : ℝ) / k := by positivity
  have e : Real.log k - v3S0 n p / (2 * v3H p) = Real.log (v3S0 n p / ((n : ℝ) / k)) := by
    rw [← S.log_ns0, ← Real.log_div hk.ne' (by positivity)]
    congr 1; field_simp
  have h1 : |Real.log k - v3S0 n p / (2 * v3H p)| ≤ 1 / 10 ^ 10 := by
    rw [e, abs_le]
    have hx : 0 < v3S0 n p / ((n : ℝ) / k) := by positivity
    constructor
    · have h2 := Real.one_sub_inv_le_log_of_pos hx
      rw [inv_div] at h2
      have h3 : (n : ℝ) / k / v3S0 n p ≤ 1 + 1 / 10 ^ 10 := by rw [div_le_iff₀ hs0]; nlinarith
      linarith
    · have h2 := Real.log_le_sub_one_of_pos hx
      have h3 : v3S0 n p / ((n : ℝ) / k) ≤ 1 + 1 / 10 ^ 10 := by rw [div_le_iff₀ hs]; nlinarith
      linarith
  refine ⟨h1, ?_⟩
  have h2 := (abs_le.mp h1).1
  have h3 : 95 / 100 * v3L n ≤ v3S0 n p / (2 * v3H p) := by
    have := S.H_pos
    rw [le_div_iff₀ (by positivity)]; linarith [S.s0_ge]
  linarith [S.hL]

/-- **`NearReg` holds in the corridor**, with `l = k` classes, sizes up to `α₊` and `q = 1/H`. -/
theorem nearReg (S : SZ n k p) : NearReg n k (v3ACut n p) (v3q p) := by
  obtain ⟨l1, l2⟩ := S.log_k
  have hH := S.hH
  have hH0 := S.H_pos
  have hL := S.hL
  have hsb := S.s0_big
  have hsH := S.s0_bigH
  obtain ⟨s1, s2⟩ := S.s_bounds
  have ha := S.aCut_loc.2.1
  refine ⟨by linarith, by linarith, ?_, v3q_pos S.hp0 S.hp1, ?_, ?_⟩
  · have h1 : (v3ACut n p : ℝ) ≤ v3L n ^ 3 := by
      have h2 := S.s0_le_sq
      have h3 : 2 * v3L n ^ 2 ≤ v3L n * v3L n ^ 2 := by gcongr; linarith
      have h4 : v3L n * v3L n ^ 2 = v3L n ^ 3 := by ring
      linarith
    refine (h1.trans (S.Lpow (by norm_num))).trans (Real.exp_le_exp.mpr ?_)
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  · rw [S.q_eq]; exact one_div_le_one_div_of_le (by norm_num) hH
  · have e : v3q p * ((n : ℝ) / k) - 2 * Real.log k
        = ((n : ℝ) / k - v3S0 n p) / v3H p - 2 * (Real.log k - v3S0 n p / (2 * v3H p)) := by
      rw [S.q_eq]; field_simp; ring
    have h1 : |((n : ℝ) / k - v3S0 n p) / v3H p| ≤ 1 / 10 ^ 10 := by
      rw [abs_div, abs_of_pos hH0, div_le_iff₀ hH0]
      have := S.band'
      nlinarith
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- **`NearClass` holds for every partition with labels `M` and the rounded histogram.** -/
theorem nearClass (S : SZ n k p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p))) {m : ℕ → ℕ} {c : ℕ}
    (R : RHist n p (((n - (matchingVerts M).card : ℕ) : ℝ) / ((k - M.card : ℕ) : ℝ))
      (n - (matchingVerts M).card) (k - M.card) m c)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hMP : M ⊆ P.parts)
    (hh : ∀ i, ((P.parts \ M).filter (fun A => A.card = i)).card = m i) :
    NearClass k (v3ACut n p) (v3q p) (1 - 1 / 10 ^ 6) P := by
  have F := S.mfacts hM
  obtain ⟨hMΛ, hMd, hMc⟩ := mem_matchingsIn_iff.mp hM
  obtain ⟨s1, s2⟩ := S.s_bounds
  have a1 := F.lo
  have a2 := F.hi
  have hsb := S.s0_big
  have hH := S.hH
  have hk := S.k_pos
  have htle := F.tle
  set s' := ((n - (matchingVerts M).card : ℕ) : ℝ) / ((k - M.card : ℕ) : ℝ) with hs'
  have hres : ∀ A ∈ P.parts \ M, m A.card ≠ 0 := by
    intro A hA h
    rw [← hh, Finset.card_eq_zero] at h
    have h' : A ∈ (P.parts \ M).filter (fun B => B.card = A.card) := Finset.mem_filter.mpr ⟨hA, rfl⟩
    rw [h] at h'
    exact Finset.notMem_empty _ h'
  have hmaps : ∀ A ∈ P.parts \ M, A.card ∈ Finset.range (cap n p + 1) := fun A hA =>
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (R.supp _ (hres A hA)).2)
  have hr : 10 * Real.sqrt (v3H p * v3L n) ≤ v3S0 n p / 10 ^ 10 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_pos S.H_pos S.L_pos).le, div_pow]
    have := S.s0_ge
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_pos S.H_pos S.L_pos]
  have hcard : (P.parts \ M).card = k - M.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, ← R.sum0]
    exact Finset.sum_congr rfl fun i _ => hh i
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := Finset.card_sdiff_add_card_eq_card hMP
    omega
  · intro A hA
    by_cases h : A ∈ M
    · have := (S.label_loc (hMΛ h)).1; linarith
    · have := (R.supp _ (hres A (Finset.mem_sdiff.mpr ⟨hA, h⟩))).1; linarith
  · intro A hA
    by_cases h : A ∈ M
    · exact card_le_of_mem_labels (hMΛ h)
    · have := (R.supp _ (hres A (Finset.mem_sdiff.mpr ⟨hA, h⟩))).2
      unfold cap at this; omega
  · rw [← Finset.sum_sdiff hMP]
    have e1 : ∑ A ∈ M, Real.exp (4 * v3q p * max ((n : ℝ) / k - A.card) 0) = M.card := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have h1 := (S.label_loc (hMΛ hA)).1
      rw [max_eq_right (by linarith), mul_zero, Real.exp_zero, Nat.cast_one]
    have e2 : ∑ A ∈ P.parts \ M, Real.exp (4 * v3q p * max ((n : ℝ) / k - A.card) 0)
        = ∑ i ∈ Finset.range (cap n p + 1),
            (m i : ℝ) * Real.exp (4 * v3q p * max ((n : ℝ) / k - i) 0) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => Real.exp (4 * v3q p * max ((n : ℝ) / k - i) 0))
        fun A hA => by rw [(Finset.mem_filter.mp hA).2], Finset.sum_const, hh, nsmul_eq_mul]
    rw [e1, e2]
    have h2 := RHist.mom S R (by linarith) (by linarith) a2 a1
    have h3 : ((k - M.card : ℕ) : ℝ) = k - M.card := Nat.cast_sub (by omega)
    have h4 := F.jge
    rw [h3] at h2 h4
    linarith

/-- **Module 1 to module 5.** Every matching has a rounded histogram `m` whose first moment is within `e^{L⁴}` of
the saddle weight, and every partition with that matching and histogram satisfies `NearClass`. The full witness
`RHist` is returned: it contains the lower end of the support, the two sums, the pointwise upper bound and the size
of the two corrected entries. In particular `m 0 = 0`, so the histogram uses nonempty classes only. -/
theorem exists_hist (S : SZ n k p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p))) :
    ∃ (m : ℕ → ℕ) (c : ℕ),
      RHist n p (((n - (matchingVerts M).card : ℕ) : ℝ) / ((k - M.card : ℕ) : ℝ)) (n - (matchingVerts M).card)
        (k - M.card) m c ∧
      m 0 = 0 ∧
      hcount p (cap n p) (n - (matchingVerts M).card) m ≤ wt n k p M ∧
      wt n k p M ≤ Real.exp (v3L n ^ 4) * hcount p (cap n p) (n - (matchingVerts M).card) m ∧
      ∀ P : Finpartition (Finset.univ : Finset (Fin n)), M ⊆ P.parts →
        (∀ i, ((P.parts \ M).filter (fun A => A.card = i)).card = m i) →
        NearClass k (v3ACut n p) (v3q p) (1 - 1 / 10 ^ 6) P := by
  have F := S.mfacts hM
  obtain ⟨s1, s2⟩ := S.s_bounds
  have a1 := F.lo
  have a2 := F.hi
  have htle := F.tle
  have hsb := S.s0_big
  obtain ⟨m, c, R⟩ := S.exists_rhist (v := n - (matchingVerts M).card) (j := k - M.card)
    (Nat.sub_le _ _) F.jge (by linarith) (by linarith)
  obtain ⟨c1, c2⟩ := RHist.count S R (by omega) (Nat.sub_le _ _) (by linarith) (by linarith)
  have hr : 10 * Real.sqrt (v3H p * v3L n) ≤ v3S0 n p / 10 ^ 10 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_pos S.H_pos S.L_pos).le, div_pow]
    have := S.s0_ge
    have hH := S.hH
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_pos S.H_pos S.L_pos]
  have hz : m 0 = 0 := by
    by_contra h
    have := (R.supp 0 h).1
    push_cast at this; linarith
  exact ⟨m, c, R, hz, c1, c2, fun P h1 h2 => S.nearClass hM R P h1 h2⟩

theorem NearClass.weaken {l A₀ : ℕ} {q c c' : ℝ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (h : NearClass l A₀ q c P) (hc : c' ≤ c) :
    NearClass l A₀ q c' P :=
  ⟨h.card, fun A hA => (mul_le_mul_of_nonneg_right hc (by positivity)).trans (h.lo A hA), h.hi, h.mom⟩

/-- **Inequality (180) for the partitions of the corridor**, with no numerical hypothesis left. -/
theorem near_sum (S : SZ n k p) (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
    (h₀ : NearClass k (v3ACut n p) (v3q p) (1 - 1 / 10 ^ 6) P₀) :
    ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
        NearClass k (v3ACut n p) (v3q p) (1 - 1 / 10 ^ 6) P ∧ Near k P₀ P),
      Real.exp (-v3q p * ((partE P \ partE P₀).card : ℝ)) ≤ Real.exp (30 * ((n : ℝ) / k)) :=
  seamNear n k (v3ACut n p) (v3q p) S.nearReg P₀ (NearClass.weaken h₀ (by norm_num))

end SZ

end ChiGnpE2E.Corr
