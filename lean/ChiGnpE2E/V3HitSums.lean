module

public import ChiGnpE2E.V3Narrow
import Mathlib.Tactic

/-!
# The overlap sums of the hit expansion

For a test set of size `a` and a class of size `c ≤ a`, the sum over common
subsets of size between `2` and `a - 1` is at most `n^(-8/5)`, except for a
term of order `1 / (n μ)` that occurs only when `c ≥ a - 1`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

theorem v3_hit_sum : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p → ∀ N : ℝ, (n : ℝ) - Real.sqrt n ≤ N → N ≤ n →
    ∀ c : ℕ, c ≤ v3ACut n p →
    ∑ h ∈ Icc 2 (v3ACut n p - 1), ((v3ACut n p).choose h : ℝ) *
        (Real.exp (v3q p * (h.choose 2 : ℝ)) * ((c.descFactorial h : ℝ) / N ^ h)) ≤
      Real.exp (-(8 / 5 * v3L n)) +
        (if v3ACut n p - 1 ≤ c then 100 * v3L n ^ 6 / (n * v3Mu n p (v3ACut n p)) else 0) := by
  obtain ⟨Λ₁, h1, hΛ₁⟩ := v3_poly_exp 12 (10 ^ 6) (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨Λ₁, h1, fun n p h N hN1 hN2 c hc => ?_⟩
  have hP := hΛ₁ _ h.big
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hq0 := h.q0
  have hqs := h.q_small
  have hqa1 := h.qa1
  have hqa2 := h.qa2
  have ha0 := h.a0
  have ha100 := h.a100
  have hmu := h.mu0
  have hmuL := h.muL
  have hm3 := h.m3
  have haL := h.aL
  have ha5 := h.a3
  have ha4 := h.a4
  have hs0 := h.s0
  have hs2 := h.s2
  have hph := h.ph
  have hp0 := h.p0
  have hnexp := h.nexp
  set a := v3ACut n p
  set μ := v3Mu n p a
  set E := Real.exp (1 / 100 * v3L n)
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL4]) hij
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
  have hE1 : 10 ^ 6 ≤ E := by linarith only [hP, hpow1 12]
  have hE0 : 0 < E := Real.exp_pos _
  have hEn : (n : ℝ) = E ^ 100 := by rw [hnexp, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hsq : Real.sqrt n = E ^ 50 := by
    rw [hEn, show E ^ 100 = (E ^ 50) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hE50 : E ≤ E ^ 50 := le_self_pow₀ (by linarith only [hE1]) (by norm_num)
  -- the ground set
  have ha3 : (a : ℝ) ^ 2 ≤ 25 * v3L n ^ 4 := (pow_le_pow_left₀ ha0.le ha5 2).trans_eq (by ring)
  have hN0 : (n : ℝ) / 2 ≤ N := by
    have h2 : 2 * Real.sqrt n ≤ n := by
      rw [hsq, hEn, show E ^ 100 = E ^ 50 * E ^ 50 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hE1, hE50]) (by positivity)
    linarith only [hN1, h2]
  have hNpos : 0 < N := by linarith only [hN0, hn]
  have hlogN : v3L n - 1 ≤ Real.log N := by
    have h2 := Real.log_le_log (by positivity) hN0
    rw [Real.log_div hn.ne' (by norm_num)] at h2
    have h3 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    unfold v3L; linarith only [h2, h3]
  have hc' : (c : ℝ) ≤ a := by exact_mod_cast hc
  -- crude bound
  have hcrude : ∀ j : ℕ, 1 ≤ j → ((a.choose j : ℕ) : ℝ) * (Real.exp (v3q p * (j.choose 2 : ℝ)) * ((c.descFactorial j : ℝ) / N ^ j)) ≤
      Real.exp (j * (v3L n / 50 + v3q p * j / 2 - v3L n + 1)) := by
    intro j hj
    have h2 : ((a.choose j : ℕ) : ℝ) ≤ (a : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow a j
    have h3 : (c.descFactorial j : ℝ) ≤ (a : ℝ) ^ j :=
      le_trans (by exact_mod_cast Nat.descFactorial_le_pow c j) (pow_le_pow_left₀ (Nat.cast_nonneg _) hc' j)
    have h4 : (a : ℝ) ^ j = Real.exp (j * Real.log a) := by rw [Real.exp_natCast_mul, Real.exp_log ha0]
    have h5 : N ^ j = Real.exp (j * Real.log N) := by rw [Real.exp_natCast_mul, Real.exp_log hNpos]
    have h6 : (j.choose 2 : ℝ) ≤ j * j / 2 := by rw [choose_two_cast]; linarith only [Nat.cast_nonneg (α := ℝ) j]
    calc _ ≤ (a : ℝ) ^ j * (Real.exp (v3q p * (j.choose 2 : ℝ)) * ((a : ℝ) ^ j / N ^ j)) := by gcongr
      _ = Real.exp (j * Real.log a + (v3q p * (j.choose 2 : ℝ) + (j * Real.log a - j * Real.log N))) := by
          rw [h4, h5, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := by
          rw [Real.exp_le_exp]
          have h7 := mul_le_mul_of_nonneg_left haL (Nat.cast_nonneg (α := ℝ) j)
          have h8 := mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg (α := ℝ) j)
          have h9 := mul_le_mul_of_nonneg_left h6 hq0.le
          linarith only [h7, h8, h9]
  -- small, medium
  have hsmall : ∀ j : ℕ, 2 ≤ j → 10 * j ≤ 9 * a →
      ((a.choose j : ℕ) : ℝ) * (Real.exp (v3q p * (j.choose 2 : ℝ)) * ((c.descFactorial j : ℝ) / N ^ j)) ≤ Real.exp (-(19 / 10 * v3L n)) := by
    intro j hj2 hj9
    refine (hcrude j (by omega)).trans (Real.exp_le_exp.mpr ?_)
    have hj0 : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    have hj9' : 10 * (j : ℝ) ≤ 9 * a := by exact_mod_cast hj9
    have hqj := mul_le_mul_of_nonneg_left hj9' hq0.le
    by_cases h5 : 5 ≤ j ∧ 2 * j ≤ a
    · have hj5 : (5 : ℝ) ≤ j := by exact_mod_cast h5.1
      have hj2' : 2 * (j : ℝ) ≤ a := by exact_mod_cast h5.2
      have h6 := mul_le_mul_of_nonneg_left hj2' hq0.le
      have h7 : v3L n / 50 + v3q p * j / 2 - v3L n + 1 ≤ -(45 / 100 * v3L n) := by linarith only [h6, hqa2, hL4]
      have h8 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) j)
      have h9 := mul_le_mul_of_nonneg_right hj5 hL.le
      linarith only [h8, h9, hL]
    · by_cases h4 : j ≤ 4
      · have hj4 : (j : ℝ) ≤ 4 := by exact_mod_cast h4
        have h6 := mul_le_mul_of_nonneg_left hj4 hq0.le
        have h7 : v3L n / 50 + v3q p * j / 2 - v3L n + 1 ≤ -(97 / 100 * v3L n) := by linarith only [h6, hqs, hL4]
        have h8 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) j)
        have h9 := mul_le_mul_of_nonneg_right hj0 hL.le
        linarith only [h8, h9, hL]
      · have hja : (a : ℝ) ≤ 2 * j := by
          have : a ≤ 2 * j := by by_contra hneg; exact h5 ⟨by omega, by omega⟩
          exact_mod_cast this
        have h7 : v3L n / 50 + v3q p * j / 2 - v3L n + 1 ≤ -(7 / 100 * v3L n) := by linarith only [hqj, hqa2, hL4]
        have h8 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) j)
        have h9 : (1000 : ℝ) ≤ j := by nlinarith only [hja, ha4, hL4]
        have h10 := mul_le_mul_of_nonneg_right h9 hL.le
        linarith only [h8, h10, hL]
  -- exact form for large common subsets
  have hNn : ∀ j : ℕ, j ≤ a → (n : ℝ) ^ j ≤ 2 * N ^ j := by
    intro j hj
    have h2 : (1 - Real.sqrt n / n) ≤ N / n := by rw [le_div_iff₀ hn, sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']; exact hN1
    have h3 : Real.sqrt n / n ≤ 1 / E ^ 50 := by
      rw [hsq, hEn, div_le_div_iff₀ (by positivity) (by positivity)]; exact le_of_eq (by ring)
    have h4 : (j : ℝ) * (1 / E ^ 50) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have h5 : (j : ℝ) ≤ a := by exact_mod_cast hj
      linarith only [h5, ha5, hE50, hP, hpow 2 12 (by norm_num)]
    have h5 : (1 : ℝ) / 2 ≤ (N / n) ^ j := by
      have h6 : 1 / E ^ 50 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith only [hE1])
      refine le_trans ?_ (pow_le_pow_left₀ (by linarith only [h6]) (show 1 + -(1 / E ^ 50) ≤ N / n by linarith only [h2, h3]) j)
      refine le_trans ?_ (one_add_mul_le_pow (by linarith only [h6]) j)
      linarith only [h4]
    rw [div_pow, le_div_iff₀ (by positivity)] at h5
    linarith only [h5]
  have h1p : 0 < 1 - p := by linarith only [hph]
  have hmuj : ∀ j : ℕ, v3Mu n p j = n.choose j * Real.exp (-(v3q p * (j.choose 2 : ℝ))) := by
    intro j; unfold v3Mu v3q
    rw [show -(-Real.log (1 - p) * (j.choose 2 : ℝ)) = (j.choose 2 : ℝ) * Real.log (1 - p) by ring, Real.exp_natCast_mul, Real.exp_log h1p]
  have han : a ≤ n := by
    have h2 : (a : ℝ) ≤ n := by
      have h3 : E ≤ E ^ 100 := le_self_pow₀ (by linarith only [hE1]) (by norm_num)
      rw [hEn]; linarith only [h3, ha5, hP, hpow 2 12 (by norm_num)]
    exact_mod_cast h2
  have hexact : ∀ j : ℕ, 1 ≤ j → j < a → ((a.choose j : ℕ) : ℝ) * (Real.exp (v3q p * (j.choose 2 : ℝ)) * ((c.descFactorial j : ℝ) / N ^ j)) ≤
      2 * (a : ℝ) ^ (2 * (a - j)) / v3Mu n p j := by
    intro j hj hja
    have hmjpos : 0 < v3Mu n p j := by
      rw [hmuj]; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Real.exp_pos _)
    have h2 : ((a.choose j : ℕ) : ℝ) ≤ (a : ℝ) ^ (a - j) := by
      rw [← Nat.choose_symm hja.le]; exact_mod_cast Nat.choose_le_pow a (a - j)
    have h3 : (c.descFactorial j : ℝ) ≤ j.factorial * (a : ℝ) ^ (a - j) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast Nat.mul_le_mul_left _ (Nat.choose_le_choose j hc)
    have h4 : (j.factorial : ℝ) / N ^ j ≤ 2 / n.choose j := by
      rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
      have h5 := choose_le_pow_div_factorial n j
      have h6 : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos j)
      rw [le_div_iff₀ h6] at h5
      linarith only [h5, hNn j hja.le]
    calc _ ≤ (a : ℝ) ^ (a - j) * (Real.exp (v3q p * (j.choose 2 : ℝ)) * (j.factorial * (a : ℝ) ^ (a - j) / N ^ j)) := by gcongr
      _ = (a : ℝ) ^ (2 * (a - j)) * Real.exp (v3q p * (j.choose 2 : ℝ)) * (j.factorial / N ^ j) := by rw [two_mul, pow_add]; ring
      _ ≤ (a : ℝ) ^ (2 * (a - j)) * Real.exp (v3q p * (j.choose 2 : ℝ)) * (2 / n.choose j) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by rw [hmuj, Real.exp_neg]; field_simp
  -- supply grows quickly as the size decreases
  have hmstep : ∀ j : ℕ, 9 * a ≤ 10 * j → j < a → Real.exp (79 / 100 * v3L n) * v3Mu n p (j + 1) ≤ v3Mu n p j := by
    intro j hj hja
    rw [hmuj, hmuj]
    have h2 : (n.choose (j + 1) : ℝ) ≤ n.choose j * n := by
      have h3 := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n j)
      push_cast [Nat.cast_sub (show j ≤ n by omega)] at h3
      have h4 : (n.choose (j + 1) : ℝ) ≤ n.choose (j + 1) * (j + 1) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [Nat.cast_nonneg (α := ℝ) j])
      have h5 : (n.choose j : ℝ) * ((n : ℝ) - j) ≤ n.choose j * n := mul_le_mul_of_nonneg_left (by linarith only [Nat.cast_nonneg (α := ℝ) j]) (Nat.cast_nonneg _)
      linarith only [h3, h4, h5]
    have h3 : ((j + 1).choose 2 : ℝ) = j.choose 2 + j := by rw [choose_two_cast, choose_two_cast]; push_cast; ring
    rw [h3]
    have h4 : Real.exp (79 / 100 * v3L n) * (n * Real.exp (-(v3q p * j))) ≤ 1 := by
      conv_lhs => rw [hnexp]
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      have h5 : 9 * (a : ℝ) ≤ 10 * j := by exact_mod_cast hj
      linarith only [mul_le_mul_of_nonneg_left h5 hq0.le, hqa1, hL]
    have h5 : Real.exp (-(v3q p * ((j.choose 2 : ℝ) + j))) = Real.exp (-(v3q p * (j.choose 2 : ℝ))) * Real.exp (-(v3q p * j)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ Real.exp (79 / 100 * v3L n) * (Real.exp (-(v3q p * (j.choose 2 : ℝ))) * Real.exp (-(v3q p * j))) by positivity)
    have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (n.choose j : ℝ) * Real.exp (-(v3q p * (j.choose 2 : ℝ))) by positivity)
    linarith only [h6, h7]
  have hmub : n / (2 * v3L n ^ 2) * μ ≤ v3Mu n p (a - 1) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hmu.le) hm3
    exact div_le_div_of_nonneg_left hn.le hs0 hs2
  have hmub0 : 0 < v3Mu n p (a - 1) := lt_of_lt_of_le (by positivity) hmub
  have hmd : ∀ d : ℕ, 10 * (d + 1) ≤ a → Real.exp (79 / 100 * v3L n) ^ d * v3Mu n p (a - 1) ≤ v3Mu n p (a - 1 - d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h2 := hmstep (a - 1 - (d + 1)) (by omega) (by omega)
      rw [show a - 1 - (d + 1) + 1 = a - 1 - d by omega] at h2
      rw [pow_succ, mul_comm (_ ^ d), mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le).trans h2
  have hlarge : ∀ j : ℕ, 9 * a < 10 * j → j < a - 1 →
      ((a.choose j : ℕ) : ℝ) * (Real.exp (v3q p * (j.choose 2 : ℝ)) * ((c.descFactorial j : ℝ) / N ^ j)) ≤ Real.exp (-(165 / 100 * v3L n)) := by
    intro j hj hja
    obtain ⟨d, hd1, hd⟩ : ∃ d, 1 ≤ d ∧ j = a - 1 - d := ⟨a - 1 - j, by omega, by omega⟩
    have h2 := (hexact j (by omega) (by omega)).trans (div_le_div_of_nonneg_left (by positivity)
      (mul_pos (pow_pos (Real.exp_pos _) d) hmub0) (hd ▸ hmd d (by omega)))
    refine h2.trans ?_
    rw [show 2 * (a - j) = 2 * (d + 1) by omega, pow_mul]
    have h3 : 1 ≤ 2 * v3L n ^ 3 * v3Mu n p (a - 1) * Real.exp (-(v3L n)) := by
      have h4 := mul_le_mul_of_nonneg_left hmub (show 0 ≤ 2 * v3L n ^ 3 * Real.exp (-(v3L n)) by positivity)
      have h5 : (n : ℝ) * Real.exp (-(v3L n)) = 1 := by
        conv_lhs => rw [hnexp]
        rw [← Real.exp_add]; simp
      have h6 : 2 * v3L n ^ 3 * Real.exp (-(v3L n)) * (n / (2 * v3L n ^ 2) * μ) = v3L n * μ * (n * Real.exp (-(v3L n))) := by field_simp
      rw [h6, h5, mul_one] at h4
      linarith only [h4, hmuL]
    rw [div_le_iff₀ (by positivity)]
    have h4 : ((a : ℝ) ^ 2) ^ (d + 1) ≤ E ^ (d + 1) := pow_le_pow_left₀ (by positivity) (by linarith only [ha3, hP, hpow 4 12 (by norm_num), hpow1 12]) _
    have h5 : 4 * v3L n ^ 3 ≤ E := by linarith only [hP, hpow 3 12 (by norm_num), hpow1 12]
    have h6 : E ^ (d + 1) * E * Real.exp (-(v3L n)) ≤ Real.exp (-(165 / 100 * v3L n)) * Real.exp (79 / 100 * v3L n) ^ d := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h7 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have h8 := mul_le_mul_of_nonneg_right h7 hL.le
      push_cast
      linarith only [h8, hL]
    have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * ((a : ℝ) ^ 2) ^ (d + 1) by positivity)
    have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ ((a : ℝ) ^ 2) ^ (d + 1) * (v3Mu n p (a - 1) * Real.exp (-(v3L n))) by positivity)
    have h9 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ E * (v3Mu n p (a - 1) * Real.exp (-(v3L n))) by positivity)
    have h10 := mul_le_mul_of_nonneg_right h6 hmub0.le
    linarith only [h7, h8, h9, h10]
  -- the top term
  have htop : ((a.choose (a - 1) : ℕ) : ℝ) * (Real.exp (v3q p * ((a - 1).choose 2 : ℝ)) * ((c.descFactorial (a - 1) : ℝ) / N ^ (a - 1))) ≤
      if a - 1 ≤ c then 100 * v3L n ^ 6 / (n * μ) else 0 := by
    split_ifs with hca
    · refine (hexact (a - 1) (by omega) (by omega)).trans ?_
      rw [show 2 * (a - (a - 1)) = 2 by omega]
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hmub).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right ha3 (show 0 ≤ 2 * (n * μ) by positivity)
      have h3 : 100 * v3L n ^ 6 * (n / (2 * v3L n ^ 2) * μ) = 50 * v3L n ^ 4 * (n * μ) := by field_simp; ring
      rw [h3]; linarith only [h2]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
  have hsplit : Icc 2 (a - 1) = insert (a - 1) (Icc 2 (a - 2)) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp only [mem_Icc]; omega), add_comm]
  refine add_le_add ?_ htop
  refine (sum_le_card_nsmul _ _ (Real.exp (-(165 / 100 * v3L n))) fun j hj => ?_).trans ?_
  · obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
    by_cases h9 : 10 * j ≤ 9 * a
    · refine (hsmall j hj1 h9).trans (Real.exp_le_exp.mpr (by linarith only [hL]))
    · exact hlarge j (by omega) (by omega)
  · rw [nsmul_eq_mul, Nat.card_Icc]
    have h2 : ((a - 2 + 1 - 2 : ℕ) : ℝ) ≤ E ^ 5 := by
      have h3 : ((a - 2 + 1 - 2 : ℕ) : ℝ) ≤ a := by exact_mod_cast (by omega)
      have h4 : E ≤ E ^ 5 := le_self_pow₀ (by linarith only [hE1]) (by norm_num)
      linarith only [h3, h4, ha5, hP, hpow 2 12 (by norm_num)]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring

end ChiGnpE2E
