module

public import ChiGnpE2E.V3FirstUpper
public import ChiGnpE2E.V3Density
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# The first-moment bound in terms of the family potential
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- Removing at most `√n / (ln n)³` sets moves the mean class size by at most `1 / ln n`. -/
theorem v3_shift_mean : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p → ∀ k : ℕ, |(n : ℝ) / k - v3S0 n p| ≤ 5 / 4 →
    ∀ r : ℕ, (r : ℝ) ≤ Real.sqrt n / v3L n ^ 3 →
    r + 2 ≤ k ∧ 2 * (v3ACut n p * r) ≤ n ∧ (k : ℝ) ≤ n ∧ (v3ACut n p * r : ℝ) ≤ Real.sqrt n / 100 ∧
      |((n - v3ACut n p * r : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) - (n : ℝ) / k| ≤ 1 / v3L n := by
  obtain ⟨Λ₁, h1, hΛ₁⟩ := v3_poly_exp 6 (10 ^ 6) (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨Λ₁, h1, fun n p h k hk r hr => ?_⟩
  have hP := hΛ₁ _ h.big
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have ha5 := h.a3
  have ha0 := h.a0
  have hs1 := h.s1
  have hs2 := h.s2
  have ha1 := h.a1
  have ha2 := h.a2
  have hH2 := h.H2
  have hH0 := h.H0
  have hsq : Real.sqrt n = Real.exp (1 / 2 * v3L n) := by
    conv_lhs => rw [h.nexp, ← Real.exp_half]
    congr 1; ring
  rw [← hsq] at hP
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL4]) hij
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
  set a := v3ACut n p
  set s := (n : ℝ) / k with hs
  obtain ⟨hk1, hk2⟩ := abs_le.mp hk
  have hL2 : 10000 * v3L n ≤ v3L n ^ 2 := by nlinarith only [hL4]
  have hs0 : 0 < s := by linarith only [hs1, hk1, hL2, hL4]
  have hk0 : 0 < (k : ℝ) := by
    rcases Nat.eq_zero_or_pos k with h1 | h1
    · rw [hs, h1] at hs0; simp at hs0
    · exact_mod_cast h1
  have hkn : (k : ℝ) * s = n := by rw [hs]; field_simp
  have hsU : s ≤ 3 * v3L n ^ 2 := by linarith only [hs2, hk2, hL2, hL4]
  have hk3 : (n : ℝ) ≤ 3 * v3L n ^ 2 * k := by
    have := mul_le_mul_of_nonneg_left hsU hk0.le; linarith only [this, hkn]
  rw [le_div_iff₀ (by positivity)] at hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have har : (a : ℝ) * r * v3L n ≤ 5 * Real.sqrt n := by
    have h2 := mul_le_mul_of_nonneg_right ha5 (show 0 ≤ (r : ℝ) * v3L n by positivity)
    linarith only [h2, hr, show 5 * v3L n ^ 2 * (r * v3L n) = 5 * (r * v3L n ^ 3) by ring]
  have har1 : (a : ℝ) * r ≤ Real.sqrt n / 100 := by
    have h2 := mul_le_mul_of_nonneg_left (show 1000 ≤ v3L n by linarith only [hL4]) (show 0 ≤ (a : ℝ) * r by positivity)
    linarith only [h2, har, hsq0]
  have hrs : (r : ℝ) ≤ Real.sqrt n := by
    have := mul_le_mul_of_nonneg_left (hpow1 3) hr0; linarith only [this, hr]
  have hsqrt1 : 100 ≤ Real.sqrt n := by linarith only [hP, hpow1 6]
  have hsqn : 100 * Real.sqrt n ≤ n := by
    have := mul_le_mul_of_nonneg_right hsqrt1 hsq0.le; rwa [hss] at this
  have hkbig : 100 * Real.sqrt n ≤ k := by
    have h1 : 3 * v3L n ^ 2 * (100 * Real.sqrt n) ≤ 3 * v3L n ^ 2 * k := by
      have h2 := mul_le_mul_of_nonneg_right (show 300 * v3L n ^ 2 ≤ Real.sqrt n by linarith only [hP, hpow 2 6 (by norm_num), hpow1 6]) hsq0.le
      rw [hss] at h2
      linarith only [h2, hk3]
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hrk : r + 2 ≤ k := by
    have : (r : ℝ) + 2 ≤ k := by linarith only [hrs, hkbig, hsqrt1]
    exact_mod_cast this
  have harn : 2 * (a * r) ≤ n := by
    have : (2 : ℝ) * (a * r) ≤ n := by linarith only [har1, hsqn, hsq0]
    exact_mod_cast this
  have hkn' : (k : ℝ) ≤ n := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ s by linarith only [hs1, hk1, hL2, hL4]) hk0.le
    linarith only [this, hkn]
  refine ⟨hrk, harn, hkn', har1, ?_⟩
  have e1 : ((n - a * r : ℕ) : ℝ) = n - a * r := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((k - r : ℕ) : ℝ) = k - r := Nat.cast_sub (by omega)
  have hkt : (k : ℝ) / 2 ≤ (k : ℝ) - r := by linarith only [hrs, hkbig, hsq0]
  have hkt0 : 0 < (k : ℝ) - r := by linarith only [hkt, hk0]
  have h1 : ((n : ℝ) - a * r) / ((k : ℝ) - r) - s = r * (s - a) / ((k : ℝ) - r) := by
    rw [div_sub' hkt0.ne']; congr 1; rw [← hkn]; ring
  rw [e1, e2, h1, abs_div, abs_of_pos hkt0, abs_mul, abs_of_nonneg hr0, div_le_div_iff₀ hkt0 hL, one_mul]
  have h2 : |s - a| ≤ 4 * v3L n := by
    rw [abs_le]; constructor <;> linarith only [ha1, ha2, hk1, hk2, hH2, hL4, hH0]
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hr0) hL.le
  have h4 := mul_le_mul_of_nonneg_left (hpow 2 3 (by norm_num)) hr0
  linarith only [h3, h4, hr, hkt, hkbig]

/-- The hit sums are negligible after summation over the weights. -/
theorem v3_hit_absorb : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p → ∀ k : ℕ, |(n : ℝ) / k - v3S0 n p| ≤ 5 / 4 →
    ∀ I : ℕ, (I : ℝ) ≤ Real.sqrt n / v3L n ^ 3 → (I : ℝ) ≤ v3L n * v3Mu n p (v3ACut n p) → ∀ r ≤ I,
    ∀ ν, ν = v3SaddleNu (v3ACut n p - 1) (v3q p) (((n - v3ACut n p * r : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) →
      (∑ t ∈ range (v3ACut n p - 1 + 1), tiltedWeight ν (v3q p) t * Real.exp (((I - r : ℕ) : ℝ) * ∑ h ∈ Icc 2 (v3ACut n p), ((v3ACut n p).choose h : ℝ) *
        (Real.exp (v3q p * (h.choose 2 : ℝ)) * ((t.descFactorial h : ℝ) / (((n - v3ACut n p * r : ℕ) : ℝ) - (I * v3ACut n p : ℕ)) ^ h)))) ^ (k - r) ≤
      3 * tiltedZ (v3ACut n p - 1) ν (v3q p) ^ (k - r) := by
  obtain ⟨Λ₀, h0, hshift⟩ := v3_shift_mean
  obtain ⟨Λ₁, _, hhit⟩ := v3_hit_sum
  obtain ⟨Λ₂, _, hwin⟩ := v3_window_pi (show (0 : ℝ) < 1 by norm_num) le_rfl
  obtain ⟨Λ₃, _, hΛ₃⟩ := v3_poly_exp 7 (100 * Real.exp 40) (show (0 : ℝ) < 1 / 20 by norm_num)
  refine ⟨max Λ₀ (max Λ₁ (max Λ₂ Λ₃)), h0.trans (le_max_left _ _), fun n p h k hk I hI hIμ r hr ν hν => ?_⟩
  have hP := hΛ₃ _ ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h.big)
  have hrI : (r : ℝ) ≤ I := by exact_mod_cast hr
  obtain ⟨hrk, harn, hkn, har, hmean⟩ := hshift n p (h.mono (le_max_left _ _)) k hk r (hrI.trans hI)
  obtain ⟨_, _, _, haI, _⟩ := hshift n p (h.mono (le_max_left _ _)) k hk I hI
  replace hhit := hhit n p (h.mono ((le_max_left _ _).trans (le_max_right _ _)))
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hmu := h.mu0
  have ha100 := h.a100
  have hq0 := h.q0
  have hH0 := h.H0
  set a := v3ACut n p
  set μ := v3Mu n p a
  set q := v3q p
  set s := ((n - a * r : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hiL : 1 / v3L n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hL4])
  have hs2 : |s - v3S0 n p| ≤ 2 := by
    have h1 := abs_le.mp hmean
    have h2 := abs_le.mp hk
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hiL]
  obtain ⟨hs0, hsH, hA1, _, _, hπ⟩ := hwin n p (h.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))) (a - 1) (Or.inr rfl) s hs2
  obtain ⟨hν0, _⟩ := v3SaddleNu_spec hA1 q hs0 (by linarith only [hsH, hH0])
  rw [← hν] at hν0
  set l := k - r with hl
  have hl0 : (l : ℝ) ≤ n := le_trans (by exact_mod_cast Nat.sub_le _ _) hkn
  set E := Real.exp (1 / 20 * v3L n)
  have hE0 : 0 < E := Real.exp_pos _
  have hEn : (n : ℝ) = E ^ 20 := by rw [h.nexp, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hsqE : Real.sqrt n = E ^ 10 := by rw [hEn, show E ^ 20 = (E ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
  have he40 : 1 ≤ Real.exp 40 := Real.one_le_exp (by norm_num)
  have hE100 : 100 ≤ E := by
    have := one_le_mul_of_one_le_of_one_le he40 (hpow1 7); linarith only [this, hP]
  -- ground set
  set N : ℝ := ((n - a * r : ℕ) : ℝ) - (I * a : ℕ) with hN
  have e1 : ((n - a * r : ℕ) : ℝ) = n - a * r := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hN1 : (n : ℝ) - Real.sqrt n ≤ N := by
    rw [hN, e1]; push_cast; linarith only [har, haI, hsn]
  have hN2 : N ≤ n := by
    rw [hN, e1]; push_cast
    have h1 : 0 ≤ (a : ℝ) * r := by positivity
    have h2 : 0 ≤ (I : ℝ) * a := by positivity
    linarith only [h1, h2]
  set b := a - 1 with hb
  -- the exponent
  have hIr : ((I - r : ℕ) : ℝ) ≤ I := by exact_mod_cast Nat.sub_le _ _
  have hy : ∀ t ≤ b, ((I - r : ℕ) : ℝ) * ∑ h ∈ Icc 2 a, (a.choose h : ℝ) * (Real.exp (q * (h.choose 2 : ℝ)) * ((t.descFactorial h : ℝ) / N ^ h)) ≤
      (E ^ 21)⁻¹ + if t = b then (E ^ 18)⁻¹ else 0 := by
    intro t ht
    have h1 : ∑ h ∈ Icc 2 a, (a.choose h : ℝ) * (Real.exp (q * (h.choose 2 : ℝ)) * ((t.descFactorial h : ℝ) / N ^ h)) =
        ∑ h ∈ Icc 2 (a - 1), (a.choose h : ℝ) * (Real.exp (q * (h.choose 2 : ℝ)) * ((t.descFactorial h : ℝ) / N ^ h)) := by
      refine (sum_subset (Icc_subset_Icc le_rfl (Nat.sub_le _ _)) fun j hj hj' => ?_).symm
      have h2 : j = a := by
        have := mem_Icc.mp hj
        by_contra hne
        exact hj' (mem_Icc.mpr ⟨this.1, by omega⟩)
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
    rw [h1]
    have h2 := hhit N hN1 hN2 t (by omega)
    refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · have h3 : Real.exp (-(8 / 5 * v3L n)) = (E ^ 32)⁻¹ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
      rw [h3, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h4 : (I : ℝ) ≤ E ^ 10 := by rw [← hsqE]; exact hI.trans (div_le_self hsn.le (hpow1 3))
      have h5 : (E ^ 21)⁻¹ * E ^ 32 = E ^ 11 := by field_simp
      rw [h5]
      exact (hIr.trans h4).trans (pow_le_pow_right₀ (by linarith only [hE100]) (by norm_num))
    · by_cases htb : t = b
      · rw [ite_eq_left (by omega : a - 1 ≤ t), ite_eq_left htb]
        have h4 : (I : ℝ) * (100 * v3L n ^ 6 / (n * μ)) ≤ 100 * v3L n ^ 7 / n := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hn]
          have h5 := mul_le_mul_of_nonneg_right hIμ (show 0 ≤ 100 * v3L n ^ 6 * n by positivity)
          linarith only [h5]
        refine (mul_le_mul_of_nonneg_right hIr (by positivity)).trans (h4.trans ?_)
        rw [← one_div, div_le_div_iff₀ hn (by positivity), hEn]
        have h5 : 100 * v3L n ^ 7 ≤ E := by
          have := mul_le_mul_of_nonneg_left he40 (show 0 ≤ 100 * v3L n ^ 7 by positivity)
          linarith only [this, hP]
        have h6 := mul_le_mul_of_nonneg_right (h5.trans (le_self_pow₀ (by linarith only [hE100]) (by norm_num : (2 : ℕ) ≠ 0))) (show 0 ≤ E ^ 18 by positivity)
        linarith only [h6, show E ^ 2 * E ^ 18 = E ^ 20 by ring]
      · rw [ite_eq_right (by omega : ¬ a - 1 ≤ t), ite_eq_right htb, mul_zero]
  have hw := fun t => tiltedWeight_pos hν0 q t
  have hZ := tiltedZ_pos b hν0 q
  have hinv : ∀ i, 1 ≤ i → (E ^ i)⁻¹ ≤ 1 / 100 := by
    intro i hi
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have := hE100.trans (le_self_pow₀ (by linarith only [hE100]) (by omega : i ≠ 0))
    linarith only [this]
  have hsum : ∑ t ∈ range (b + 1), tiltedWeight ν q t * Real.exp (((I - r : ℕ) : ℝ) * ∑ h ∈ Icc 2 a, (a.choose h : ℝ) * (Real.exp (q * (h.choose 2 : ℝ)) * ((t.descFactorial h : ℝ) / N ^ h))) ≤
      tiltedZ b ν q * (1 + 2 * (E ^ 21)⁻¹ + 2 * v3PiExtrap b q s b * (E ^ 18)⁻¹) := by
    have h1 : ∀ t ∈ range (b + 1), tiltedWeight ν q t * Real.exp (((I - r : ℕ) : ℝ) * ∑ h ∈ Icc 2 a, (a.choose h : ℝ) * (Real.exp (q * (h.choose 2 : ℝ)) * ((t.descFactorial h : ℝ) / N ^ h))) ≤
        tiltedWeight ν q t * (1 + 2 * (E ^ 21)⁻¹) + if t = b then 2 * tiltedWeight ν q b * (E ^ 18)⁻¹ else 0 := by
      intro t ht
      have h2 := hy t (Nat.lt_succ_iff.mp (mem_range.mp ht))
      set y := ((I - r : ℕ) : ℝ) * ∑ h ∈ Icc 2 a, (a.choose h : ℝ) * (Real.exp (q * (h.choose 2 : ℝ)) * ((t.descFactorial h : ℝ) / N ^ h))
      have h21 := hinv 21 (by norm_num)
      have h18 := hinv 18 (by norm_num)
      have p21 : 0 < (E ^ 21)⁻¹ := by positivity
      have p18 : 0 < (E ^ 18)⁻¹ := by positivity
      have key : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 → y ≤ z → Real.exp y ≤ 1 + 2 * z := by
        intro z hz hz1 hyz
        refine (Real.exp_le_exp.mpr hyz).trans ((exp_le_one_add_add_sq hz (by linarith only [hz1])).trans ?_)
        nlinarith only [hz, hz1]
      split_ifs at h2 ⊢ with htb
      · have h3 := key _ (by positivity) (by linarith only [h21, h18]) h2
        have h4 := mul_le_mul_of_nonneg_left h3 (hw t).le
        rw [htb] at h4 ⊢
        linarith only [h4]
      · have h3 := key _ (by positivity) (by linarith only [h21]) h2
        have h4 := mul_le_mul_of_nonneg_left h3 (hw t).le
        linarith only [h4]
    refine (sum_le_sum h1).trans_eq ?_
    rw [sum_add_distrib, ← sum_mul, sum_ite_eq', ite_eq_left (mem_range.mpr (Nat.lt_succ_self b))]
    have h5 : v3PiExtrap b q s b * tiltedZ b ν q = tiltedWeight ν q b := by
      unfold v3PiExtrap; rw [← hν]; exact div_mul_cancel₀ _ hZ.ne'
    change tiltedZ b ν q * _ + _ = _
    rw [← h5]; ring
  have hsum0 : 0 ≤ ∑ t ∈ range (b + 1), tiltedWeight ν q t * Real.exp (((I - r : ℕ) : ℝ) * ∑ h ∈ Icc 2 a, (a.choose h : ℝ) * (Real.exp (q * (h.choose 2 : ℝ)) * ((t.descFactorial h : ℝ) / N ^ h))) :=
    sum_nonneg fun t _ => mul_nonneg (hw t).le (Real.exp_pos _).le
  refine (pow_le_pow_left₀ hsum0 hsum l).trans ?_
  rw [mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  -- the total correction is bounded
  have hπb : v3PiExtrap b q s b ≤ Real.exp (40 - 2 * v3H p) := by
    have hπ0 : 0 < v3PiExtrap b q s b := by unfold v3PiExtrap; rw [← hν]; exact div_pos (hw _) hZ
    have hbr : (b : ℝ) = a - 1 := by rw [hb, Nat.cast_sub (by omega)]; simp
    obtain ⟨u1, u2⟩ := abs_le.mp hs2
    have h2 := (abs_le.mp (hπ b (by rw [hbr, abs_le]; constructor <;> linarith only [h.a1, h.a2, u1, u2, h.H2, hL4, hH0]))).2
    have h3 : 0 ≤ Real.log (2 * Real.pi / q) := by
      apply Real.log_nonneg; rw [le_div_iff₀ hq0]
      have := Real.pi_gt_three; linarith only [this, h.q_small]
    have h4 : (2 * v3H p - 15) ^ 2 ≤ ((b : ℝ) - s) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [h.H1, hL4]) (by rw [hbr]; linarith only [h.a1, u2]) 2
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ q / 2 by positivity)
    have h6 : q / 2 * (2 * v3H p - 15) ^ 2 = 2 * v3H p - 30 + 225 / 2 * q := by
      linear_combination (2 * v3H p - 30) * h.qH
    have h7 : 0 ≤ 1 / s / 2 * ((b : ℝ) - s) ^ 2 := by positivity
    rw [← Real.log_le_iff_le_exp hπ0]
    linarith only [h2, h3, h5, h6, h7, hq0, show -((q + 1 / s) / 2) * ((b : ℝ) - s) ^ 2 = -(q / 2 * ((b : ℝ) - s) ^ 2) - 1 / s / 2 * ((b : ℝ) - s) ^ 2 by ring]
  have hπb2 : v3PiExtrap b q s b * (E ^ 18)⁻¹ ≤ (E ^ 20)⁻¹ / 100 := by
    have h1 : Real.exp (40 - 2 * v3H p) ≤ Real.exp 40 * (E ^ 8)⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]; push_cast; linarith only [h.H1]
    have h2 := mul_le_mul_of_nonneg_right (hπb.trans h1) (show 0 ≤ (E ^ 18)⁻¹ by positivity)
    refine h2.trans ?_
    have h3 : Real.exp 40 * 100 ≤ E := by
      have := mul_le_mul_of_nonneg_left (hpow1 7) (show 0 ≤ 100 * Real.exp 40 by positivity); linarith only [this, hP]
    have h4 : E ≤ E ^ 6 := le_self_pow₀ (by linarith only [hE100]) (by norm_num)
    rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, ← one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 := mul_le_mul_of_nonneg_right (h3.trans h4) (show 0 ≤ E ^ 20 by positivity)
    linarith only [h5, show E ^ 6 * E ^ 20 = E ^ 8 * E ^ 18 by ring]
  have h21 : (E ^ 21)⁻¹ ≤ (E ^ 20)⁻¹ / 100 := by
    rw [← one_div, ← one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hE100 (show 0 ≤ E ^ 20 by positivity)
    linarith only [this, show E * E ^ 20 = E ^ 21 by ring]
  have hx0 : 0 ≤ 2 * (E ^ 21)⁻¹ + 2 * v3PiExtrap b q s b * (E ^ 18)⁻¹ := by
    have : 0 ≤ v3PiExtrap b q s b := by unfold v3PiExtrap; rw [← hν]; exact (div_pos (hw _) hZ).le
    positivity
  refine (pow_le_pow_left₀ (by linarith only [hx0]) (show 1 + 2 * (E ^ 21)⁻¹ + 2 * v3PiExtrap b q s b * (E ^ 18)⁻¹ ≤
    Real.exp ((E ^ 20)⁻¹ / 20) from ?_) l).trans ?_
  · refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [hπb2, h21, show 0 < (E ^ 20)⁻¹ by positivity]
  · rw [← Real.exp_natCast_mul]
    refine (Real.exp_le_exp.mpr (show (l : ℝ) * ((E ^ 20)⁻¹ / 20) ≤ 1 from ?_)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have h1 : (l : ℝ) * (E ^ 20)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity), ← hEn]; exact hl0
    linarith only [h1]

/-- Convexity: the pairs inside `k` classes. -/
theorem v3_convex_pairs {n k : ℕ} (hk : 0 < k) (f : Fin n → Fin k) :
    (n : ℝ) * ((n : ℝ) / k - 1) / 2 ≤ ((∑ i, (colorClassFinset f i).card.choose 2 : ℕ) : ℝ) := by
  have h1 : ∑ i, ((colorClassFinset f i).card : ℝ) = n := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (f := f) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k))) (f := fun i => ((colorClassFinset f i).card : ℝ))
  rw [h1, card_univ, Fintype.card_fin] at h2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  push_cast
  simp_rw [choose_two_cast]
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have h3 : ∑ i, ((colorClassFinset f i).card : ℝ) * (((colorClassFinset f i).card : ℝ) - 1) =
      ∑ i, ((colorClassFinset f i).card : ℝ) ^ 2 - n := by
    rw [← h1, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [h3]
  have h4 : (n : ℝ) * (n / k) ≤ ∑ i, ((colorClassFinset f i).card : ℝ) ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hk0]; linarith only [h2]
  linarith only [h4]

/-- The conditional first moment over capped colourings whose top classes belong to `F`. -/
theorem v3_first_upper {ε : ℝ} (hε : 0 < ε) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard (v3ACut n p) → Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id →
    (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3 → (F.card : ℝ) ≤ v3L n * v3Mu n p (v3ACut n p) →
    ∀ M : ℕ, |(M : ℝ) - p * n.choose 2| ≤ v3L n * Real.sqrt (p * n.choose 2) →
    ∀ k : ℕ, |(n : ℝ) / k - v3S0 n p| ≤ 5 / 4 →
    ∑ f ∈ (boundedColorings n k (v3ACut n p)).filter (fun f => v3TopSets f (v3ACut n p) ⊆ F),
      (((edgePairs n \ (F.biUnion indepEdges ∪ monoEdges f)).card.choose M : ℕ) : ℝ) ≤
      ((edgePairs n \ F.biUnion indepEdges).card.choose M : ℝ) * (k.factorial * Real.exp (v3FamPot n p F k + ε * v3D n p)) := by
  obtain ⟨Λ₀, h0, hshift⟩ := v3_shift_mean
  obtain ⟨Λ₁, _, habs⟩ := v3_hit_absorb
  obtain ⟨Λ₂, _, hdens⟩ := v3_density
  obtain ⟨Λ₃, _, hJ⟩ := v3_J0_compare (show 0 < ε / 2 by positivity)
  refine ⟨max (max Λ₀ (10 ^ 3 / ε)) (max Λ₁ (max Λ₂ Λ₃)), h0.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun n p h F hF hd hFc hFμ M hM k hk => ?_⟩
  have hLε : 10 ^ 3 / ε ≤ v3L n := ((le_max_right _ _).trans (le_max_left _ _)).trans h.big
  have hdens := hdens n p (h.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))) M hM F hF hd hFc
  replace hJ := hJ n p (h.mono (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))) _ M hdens
  replace habs := habs n p (h.mono ((le_max_left _ _).trans (le_max_right _ _))) k hk F.card hFc hFμ
  replace hshift := hshift n p (h.mono ((le_max_left _ _).trans (le_max_left _ _))) k hk
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hq0 := h.q0
  have ha100 := h.a100
  have hD1 := h.D1
  have hs1 := h.s1
  have ha1 := h.a1
  have hH1 := h.H1
  rw [div_le_iff₀ hε] at hLε
  set a := v3ACut n p
  have hFa : ∀ L ∈ F, L.card = a := fun L hL => (mem_powersetCard.mp (hF hL)).2
  obtain ⟨hFk, hFn, hkn, hFs, _⟩ := hshift F.card hFc
  obtain ⟨hB, hBc, _⟩ := v3_force_size hF hd
  set B := F.biUnion indepEdges
  set U := (edgePairs n \ B).card
  obtain ⟨hk1, hk2⟩ := abs_le.mp hk
  have hiL : 1 / v3L n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hL4])
  have hs : ∀ r ≤ F.card, ((n - a * r : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) < ((a - 1 : ℕ) : ℝ) := by
    intro r hr
    have h1 := (abs_le.mp (hshift r (le_trans (by exact_mod_cast hr) hFc)).2.2.2.2).2
    have e : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [e]; linarith only [h1, hk2, hiL, ha1, hH1, hL4]
  have hsqn1 : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left hn.le]
    nlinarith only [show (1 : ℝ) ≤ n by exact_mod_cast (by have := h.n2; omega : 1 ≤ n)]
  have hFn2 : 2 * (F.card * a) < n := by
    have h1 : ((2 * (F.card * a) : ℕ) : ℝ) < n := by push_cast; linarith only [hsqn1, hFs, hn]
    exact_mod_cast h1
  have hFk2 : F.card < k := by omega
  have hsum := v3_capped_sum (n := n) (k := k) (a := a) (q := v3q p) (by omega) hFa hd hFk2 hFn2 hs habs
  have hk0 : 0 < k := by omega
  -- one colouring
  have hU0 : (0 : ℝ) < U := lt_of_lt_of_le (by positivity) hdens.U1
  have hMU : M ≤ U := by have := hdens.UM; omega
  have hcM : (0 : ℝ) < U.choose M := Nat.cast_pos.mpr (Nat.choose_pos hMU)
  have hone : ∀ f ∈ (boundedColorings n k a).filter (fun f => v3TopSets f a ⊆ F),
      (((edgePairs n \ (B ∪ monoEdges f)).card.choose M : ℕ) : ℝ) ≤ U.choose M * (Real.exp (-v3J0 n p + ε / 2 * v3D n p) *
        Real.exp (-v3q p * ((∑ i, (colorClassFinset f i).card.choose 2 : ℕ) : ℝ) + v3q p * (v3LabPairs F (colorClassFinset f) : ℝ))) := by
    intro f hf
    have hb : ∀ i, (colorClassFinset f i).card ≤ a := (mem_filter.mp (mem_filter.mp hf).1).2
    set x := (monoEdges f \ B).card
    have hmE : monoEdges f ⊆ edgePairs n := biUnion_subset.mpr fun i _ => indepEdges_subset_edgePairs _
    have e1 : (edgePairs n \ (B ∪ monoEdges f)).card = U - x := by
      rw [← sdiff_sdiff_left, show (edgePairs n \ B) \ monoEdges f = (edgePairs n \ B) \ (monoEdges f \ B) by
        ext e; simp only [Finset.mem_sdiff]; tauto]
      exact card_sdiff_of_subset (Finset.sdiff_subset_sdiff hmE le_rfl)
    have hsplit : x + (monoEdges f ∩ B).card = ∑ i, (colorClassFinset f i).card.choose 2 := by
      rw [← card_monoEdges]; exact card_sdiff_add_card_inter _ _
    have hlab : (monoEdges f ∩ B).card ≤ v3LabPairs F (colorClassFinset f) := by
      have h1 : monoEdges f ∩ B ⊆ F.biUnion fun L => univ.biUnion fun i => indepEdges (L ∩ colorClassFinset f i) := by
        intro e he
        obtain ⟨he1, he2⟩ := mem_inter.mp he
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp he1
        obtain ⟨L, hL, hL'⟩ := mem_biUnion.mp he2
        refine mem_biUnion.mpr ⟨L, hL, mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩⟩
        obtain ⟨d1, d2⟩ := mem_indepEdges_iff.mp hi
        obtain ⟨_, d4⟩ := mem_indepEdges_iff.mp hL'
        exact mem_indepEdges_iff.mpr ⟨d1, fun v hv => mem_inter.mpr ⟨d4 v hv, d2 v hv⟩⟩
      refine (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun L _ => card_biUnion_le.trans ?_))
      exact le_of_eq (sum_congr rfl fun i _ => card_indepEdges _)
    have hsplitr : (x : ℝ) + ((monoEdges f ∩ B).card : ℝ) = ((∑ i, (colorClassFinset f i).card.choose 2 : ℕ) : ℝ) := by exact_mod_cast hsplit
    have hlabr : ((monoEdges f ∩ B).card : ℝ) ≤ v3LabPairs F (colorClassFinset f) := by exact_mod_cast hlab
    have hBn : ((monoEdges f ∩ B).card : ℝ) ≤ n / 2 := by
      have h1 : ((monoEdges f ∩ B).card : ℝ) ≤ B.card := by exact_mod_cast card_le_card inter_subset_right
      have h2 : (B.card : ℝ) ≤ a * (a * F.card) := by
        rw [hBc]
        have h3 : a.choose 2 ≤ a * a := by
          rw [Nat.choose_two_right]; exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        have h4 := Nat.mul_le_mul_right F.card h3
        rw [mul_assoc] at h4; exact_mod_cast h4
      have h3 : (a : ℝ) ≤ Real.sqrt n := by
        have h4 := h.asq
        rw [div_le_iff₀ hn] at h4
        have h5 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        apply Real.le_sqrt_of_sq_le
        have h6 := mul_le_mul_of_nonneg_right h5 hn.le
        linarith only [h4, h6, sq_nonneg (a : ℝ)]
      have h4 := mul_le_mul h3 hFs (by positivity) (Real.sqrt_nonneg _)
      have h5 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
      linarith only [h1, h2, h4, h5, hn]
    have hconv := v3_convex_pairs hk0 f
    have hlow : (n : ℝ) * (v3S0 n p - 4) / 2 ≤ x := by
      have h1 := mul_le_mul_of_nonneg_left hk1 hn.le
      linarith only [hconv, hsplitr, hBn, h1, hn]
    have hhigh : (x : ℝ) ≤ n * (v3S0 n p + 4 * v3L n) / 2 := by
      have h1 : ((∑ i, (colorClassFinset f i).card.choose 2 : ℕ) : ℝ) ≤ n * ((a : ℝ) - 1) / 2 := by
        push_cast
        have h2 : ∀ i, ((colorClassFinset f i).card.choose 2 : ℝ) ≤ (colorClassFinset f i).card * (((a : ℝ) - 1) / 2) := by
          intro i
          rw [choose_two_cast, mul_div_assoc]
          have h3 : ((colorClassFinset f i).card : ℝ) ≤ a := by exact_mod_cast hb i
          exact mul_le_mul_of_nonneg_left (by linarith only [h3]) (Nat.cast_nonneg _)
        refine (sum_le_sum fun i _ => h2 i).trans ?_
        rw [← sum_mul]
        have h4 : ∑ i, ((colorClassFinset f i).card : ℝ) = n := by
          have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (f := f) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))
          rw [card_univ, Fintype.card_fin] at this
          exact_mod_cast this.symm
        rw [h4]; exact le_of_eq (by ring)
      have h2 := mul_le_mul_of_nonneg_left (show (a : ℝ) - 1 ≤ v3S0 n p + 4 * v3L n by linarith only [h.a2, h.H2, hL4]) hn.le
      have h3 : (0 : ℝ) ≤ (monoEdges f ∩ B).card := Nat.cast_nonneg _
      linarith only [h1, h2, h3, hsplitr]
    have hr := (hJ x hlow hhigh).2
    rw [div_le_iff₀ hcM] at hr
    rw [e1]
    refine hr.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hcM.le
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left (show ((∑ i, (colorClassFinset f i).card.choose 2 : ℕ) : ℝ) - v3LabPairs F (colorClassFinset f) ≤ x by linarith only [hsplitr, hlabr]) hq0.le
    linarith only [h1]
  refine (sum_le_sum hone).trans ?_
  rw [← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hcM.le
  refine (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le).trans ?_
  have hpos : 0 < ∑ S ∈ F.powerset, Real.exp (v3Residual n p k S.card) := sum_pos (fun _ _ => Real.exp_pos _) ⟨∅, empty_mem_powerset F⟩
  have e2 : ∑ S ∈ F.powerset, Real.exp (v3SInt (a - 1) (v3q p) (n - a * S.card) (k - S.card)) = Real.exp (v3FamPot n p F k + v3J0 n p) := by
    unfold v3FamPot
    rw [sub_add_cancel, Real.exp_log hpos]; rfl
  rw [e2]
  have h3 : (3 : ℝ) ≤ Real.exp (ε / 2 * v3D n p) := by
    have h4 := Real.add_one_le_exp (ε / 2 * v3D n p)
    have h5 := mul_le_mul_of_nonneg_left hD1 hε.le
    have h6 := mul_le_mul_of_nonneg_left (show v3L n ≤ v3L n ^ 3 from le_self_pow₀ (by linarith only [hL4]) (by norm_num)) hε.le
    linarith only [h4, h5, h6, hLε]
  have h7 : Real.exp (v3FamPot n p F k + ε * v3D n p) = Real.exp (-v3J0 n p + ε / 2 * v3D n p) * Real.exp (ε / 2 * v3D n p) * Real.exp (v3FamPot n p F k + v3J0 n p) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [h7]
  have h8 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Real.exp (-v3J0 n p + ε / 2 * v3D n p) * (k.factorial * Real.exp (v3FamPot n p F k + v3J0 n p)) by positivity)
  linarith only [h8]

end ChiGnpE2E
