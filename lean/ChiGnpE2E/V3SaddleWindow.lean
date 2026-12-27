module

public import ChiGnpE2E.V3Narrow
import Mathlib.Tactic

/-!
# The saddle weights on a logarithmic window

Uniform Gaussian approximation of the saddle weights at distance up to
`10 ln n` from the mean, for both caps `a` and `a - 1`, with the variance
and the tail below the window.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- Arithmetic of the error terms, in the variables `x = √(ln n)`, `y = √q`. -/
private theorem v3_window_aux {x y e R s H q : ℝ} (hR : 280 ≤ R) (he0 : 0 < e) (he1 : e ≤ 1)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxe : 10 ^ 16 * R ^ 3 ≤ e * x) (hqx : y ^ 2 * x ^ 2 ≤ 5)
    (hqx1 : 1 ≤ y ^ 2 * x ^ 2) (hsx : x ^ 4 ≤ 4 * s) (hq : y ^ 2 = q) (hqH : q * H = 1) (hH : 0 < H) :
    10 ^ 18 ≤ x ∧ R * y ≤ e / 100 ∧ R ^ 3 / (s * y) ≤ e / 10 ^ 7 ∧ R * 10 ^ 11 * q ≤ e / 100 ∧
      1 / (q * s) ≤ e / 20 ∧ (10 : ℝ) ^ 10 / y + (10 : ℝ) ^ 4 / (q ^ 2 * s) ≤ H / 2 ∧
      10 ^ 12 * y ≤ e / 5 ∧ y ≤ 10 ^ (-15 : ℤ) := by
  have hR3 : R ≤ R ^ 3 := le_self_pow₀ (by linarith only [hR]) (by norm_num)
  have hR1 : 1 ≤ R ^ 3 := by linarith only [hR3, hR]
  have hx18 : 10 ^ 18 ≤ x := by nlinarith only [hxe, hR3, hR, he1, hx0]
  have hyx : y * x ≤ 3 := le_of_sq_le_sq (by rw [mul_pow]; linarith only [hqx]) (by norm_num)
  have hyx1 : 1 ≤ y * x := le_of_sq_le_sq (by rw [mul_pow]; linarith only [hqx1]) (by positivity)
  have hy3 : y * (10 ^ 16 * R ^ 3) ≤ 3 * e := by
    have h1 := mul_le_mul_of_nonneg_left hxe hy0.le
    have h2 := mul_le_mul_of_nonneg_left hyx he0.le
    linarith only [h1, h2]
  have hyR : y * 10 ^ 16 ≤ 3 * e := by
    have := mul_le_mul_of_nonneg_left hR1 (show 0 ≤ y * 10 ^ 16 by positivity)
    linarith only [this, hy3]
  have hyR' : y * R * 10 ^ 16 ≤ 3 * e := by
    have := mul_le_mul_of_nonneg_left hR3 (show 0 ≤ y * 10 ^ 16 by positivity)
    linarith only [this, hy3]
  have hy15 : y ≤ 1 / 10 ^ 15 := by linarith only [hyR, he1]
  have hs0 : 0 < s := by have := pow_pos hx0 4; linarith only [this, hsx]
  have hsy : x ^ 3 ≤ 4 * (s * y) := by
    have h1 := mul_le_mul_of_nonneg_right hsx hy0.le
    have h2 := mul_le_mul_of_nonneg_left hyx1 (pow_pos hx0 3).le
    linarith only [h1, h2, show x ^ 3 * (y * x) = x ^ 4 * y by ring]
  have hx3 : 10 ^ 36 * x ≤ x ^ 3 := by
    have h1 : (10 ^ 18) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx18 2
    have := mul_le_mul_of_nonneg_right h1 hx0.le
    linarith only [this, show x ^ 2 * x = x ^ 3 by ring]
  have hsyx : 10 ^ 32 * x ≤ s * y := by linarith only [hsy, hx3, hx0]
  have hqs : 10 ^ 32 ≤ q * s := by
    have h1 := mul_le_mul_of_nonneg_right hsyx hy0.le
    rw [← hq]; linarith only [h1, hyx1, show s * y * y = y ^ 2 * s by ring]
  have hqs' : x ^ 2 ≤ 4 * (q * s) := by
    have h1 := mul_le_mul_of_nonneg_left hsx (sq_nonneg y)
    have h2 := mul_le_mul_of_nonneg_right hqx1 (sq_nonneg x)
    rw [← hq]; linarith only [h1, h2, show y ^ 2 * x ^ 4 = y ^ 2 * x ^ 2 * x ^ 2 by ring]
  refine ⟨hx18, by linarith only [hyR', he0], ?_, ?_, ?_, ?_, by linarith only [hyR, he0], by norm_num; linarith only [hy15]⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hsyx he0.le
    linarith only [h1, hxe, hR1]
  · have h1 : R * 10 ^ 11 * q = (y * R * 10 ^ 16) * (y / 10 ^ 5) := by rw [← hq]; ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_right hyR' (show 0 ≤ y / 10 ^ 5 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hy15 he0.le
    linarith only [h2, h3, he0]
  · rw [div_le_div_iff₀ (by linarith only [hqs]) (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_left hqs' he0.le
    have h2 : e * x * x = e * x ^ 2 := by ring
    have h3 : 10 ^ 16 * 10 ^ 18 ≤ e * x * x := mul_le_mul (by linarith only [hxe, hR1]) hx18 (by norm_num) (by positivity)
    linarith only [h1, h2, h3]
  · have h1 : (10 : ℝ) ^ 10 / y ≤ H / 4 := by
      rw [div_le_iff₀ hy0]
      have h3 : H * y * y = 1 := by rw [← hqH, ← hq]; ring
      have h4 := mul_le_mul_of_nonneg_left hy15 (show 0 ≤ H * y by positivity)
      linarith only [h3, h4]
    have h2 : (10 : ℝ) ^ 4 / (q ^ 2 * s) ≤ H / 4 := by
      have hq0 : 0 < q := by rw [← hq]; positivity
      rw [div_le_iff₀ (by positivity)]
      have h3 : H / 4 * (q ^ 2 * s) = q * s / 4 := by linear_combination (q * s / 4) * hqH
      rw [h3]; linarith only [hqs]
    linarith only [h1, h2]

private theorem v3_window_err {x y e s d q : ℝ} (he0 : 0 < e) (hx18 : 10 ^ 18 ≤ x) (hxe : 10 ^ 16 ≤ e * x)
    (hq0 : 0 < q) (hy0 : 0 < y) (hqx : q * x ^ 2 ≤ 5) (hsx : x ^ 4 ≤ 4 * s) (hd0 : 0 ≤ d) (hj : d ≤ 10 * x ^ 2)
    (hye : 10 ^ 12 * y ≤ e / 5) :
    e + 3 * d ^ 3 / s ^ 2 + d / s + d * ((10 : ℝ) ^ 11 * (q * y) + (10 : ℝ) ^ 5 / s) + 1 / (6 * s) ≤ 8 * e := by
  have hx0 : 0 < x := by linarith only [hx18]
  have hs0 : 0 < s := by have := pow_pos hx0 4; linarith only [this, hsx]
  have h34 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ (by linarith only [hx18]) (by norm_num)
  have h14 : x ≤ x ^ 4 := le_self_pow₀ (by linarith only [hx18]) (by norm_num)
  have hex4 : 10 ^ 16 * x ^ 3 ≤ e * x ^ 4 := by
    have := mul_le_mul_of_nonneg_right hxe (pow_pos hx0 3).le
    linarith only [this, show e * x * x ^ 3 = e * x ^ 4 by ring]
  have h23 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ (by linarith only [hx18]) (by norm_num)
  have hes := mul_le_mul_of_nonneg_left hsx he0.le
  have t1 : 3 * d ^ 3 / s ^ 2 ≤ e := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : d ^ 3 ≤ (10 * x ^ 2) ^ 3 := pow_le_pow_left₀ hd0 hj 3
    have h2 : (x ^ 4) ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ (by positivity) hsx 2
    have h4 := mul_le_mul_of_nonneg_left h2 he0.le
    have h5 := mul_le_mul_of_nonneg_right hex4 (show 0 ≤ x ^ 4 by positivity)
    have h6 : x ^ 6 ≤ x ^ 7 := pow_le_pow_right₀ (by linarith only [hx18]) (by norm_num)
    linarith only [h1, h4, h5, h6, show (10 * x ^ 2) ^ 3 = 1000 * x ^ 6 by ring,
      show e * x ^ 4 * x ^ 4 = e * (x ^ 4) ^ 2 by ring, show e * (4 * s) ^ 2 = 16 * (e * s ^ 2) by ring,
      show 10 ^ 16 * x ^ 3 * x ^ 4 = 10 ^ 16 * x ^ 7 by ring, pow_pos hx0 7]
  have t2 : d / s ≤ e := by
    rw [div_le_iff₀ hs0]; linarith only [hes, hex4, hj, h23, pow_pos hx0 3]
  have t3 : d * ((10 : ℝ) ^ 11 * (q * y) + (10 : ℝ) ^ 5 / s) ≤ 2 * e := by
    have h1 : d * ((10 : ℝ) ^ 11 * (q * y)) ≤ e := by
      calc d * ((10 : ℝ) ^ 11 * (q * y)) ≤ 10 * x ^ 2 * ((10 : ℝ) ^ 11 * (q * y)) :=
            mul_le_mul_of_nonneg_right hj (by positivity)
        _ = (q * x ^ 2) * (10 ^ 12 * y) := by ring
        _ ≤ 5 * (10 ^ 12 * y) := mul_le_mul_of_nonneg_right hqx (by positivity)
        _ ≤ e := by linarith only [hye]
    have h2 : d * ((10 : ℝ) ^ 5 / s) ≤ e := by
      rw [← mul_div_assoc, div_le_iff₀ hs0]; linarith only [hes, hex4, hj, h23, pow_pos hx0 3]
    rw [mul_add]; linarith only [h1, h2]
  have t4 : 1 / (6 * s) ≤ e := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith only [hx18])
    linarith only [hes, hex4, this]
  linarith only [t1, t2, t3, t4, he0]

/-- Uniform saddle estimates for real mean `s` within two of `s₀`. -/
theorem v3_window_pi {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    ∀ A₀ : ℕ, A₀ = v3ACut n p ∨ A₀ = v3ACut n p - 1 → ∀ s : ℝ, |s - v3S0 n p| ≤ 2 →
    0 < s ∧ s + v3H p ≤ A₀ ∧ 1 ≤ A₀ ∧
    v3H p / 2 ≤ finVariance A₀ (tiltedPMF A₀ (v3SaddleNu A₀ (v3q p) s) (v3q p)) ∧
    finVariance A₀ (tiltedPMF A₀ (v3SaddleNu A₀ (v3q p) s) (v3q p)) ≤ 2 * v3H p ∧
    ∀ j : ℕ, |(j : ℝ) - s| ≤ 10 * v3L n →
      |Real.log (v3PiExtrap A₀ (v3q p) s j)
        - (-((v3q p + 1 / s) / 2) * ((j : ℝ) - s) ^ 2 - (1 / 2) * Real.log (2 * Real.pi / v3q p))| ≤ ε := by
  set e := ε / 8 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 4 := by linarith only [he, hε1]
  set R := 280 + Real.sqrt (4 * Real.log (100 / e))
  have hR : 280 ≤ R := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  set X := 10 ^ 16 * R ^ 3 / e + 1 with hX
  have hX1 : 1 ≤ X := le_add_of_nonneg_left (by positivity)
  refine ⟨X ^ 2, one_le_pow₀ hX1, fun n p h A₀ hA s hs => ?_⟩
  have hL := h.L0
  have hL4 := h.L4
  have hx2 : Real.sqrt (v3L n) ^ 2 = v3L n := Real.sq_sqrt hL.le
  have hxX : X ≤ Real.sqrt (v3L n) := Real.le_sqrt_of_sq_le h.big
  have hx0 : 0 < Real.sqrt (v3L n) := by linarith only [hxX, hX1]
  have hxe : 10 ^ 16 * R ^ 3 ≤ e * Real.sqrt (v3L n) := by
    have h1 := mul_le_mul_of_nonneg_left hxX he0.le
    have h2 : e * X = 10 ^ 16 * R ^ 3 + e := by rw [hX]; field_simp
    linarith only [h1, h2, he0]
  have hq0 := h.q0
  have hy2 : Real.sqrt (v3q p) ^ 2 = v3q p := Real.sq_sqrt hq0.le
  have hy0 : 0 < Real.sqrt (v3q p) := Real.sqrt_pos.mpr hq0
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hL1 := mul_le_mul_of_nonneg_left hL4 hL.le
  have hsL : v3L n ^ 2 ≤ 4 * s := by nlinarith only [h.s1, hL4, hs1]
  have hs0 : 0 < s := by nlinarith only [hsL, hL4]
  have hsx : Real.sqrt (v3L n) ^ 4 ≤ 4 * s := by
    rw [show Real.sqrt (v3L n) ^ 4 = (Real.sqrt (v3L n) ^ 2) ^ 2 by ring, hx2]; exact hsL
  obtain ⟨hx18, c1, c2, c3, c4, c5, c6, c7⟩ := v3_window_aux hR he0 (by linarith only [he1]) hx0 hy0 hxe
    (by rw [hy2, hx2]; exact h.q5) (by rw [hy2, hx2]; exact h.q1) hsx hy2 h.qH h.H0
  have hA₀ : s + v3H p ≤ A₀ := by
    have ha := h.a1
    have ha' := h.a100
    have h1 : (v3ACut n p : ℝ) - 1 ≤ A₀ := by
      rcases hA with rfl | rfl
      · linarith only
      · rw [Nat.cast_sub (by omega)]; simp
    linarith only [h1, ha, h.H1, hL4, hs2]
  have hA1 : 1 ≤ A₀ := by have := h.a100; rcases hA with rfl | rfl <;> omega
  have hq16 : v3q p ≤ (10 : ℝ) ^ (-16 : ℤ) := by
    have h1 : v3q p ≤ (10 ^ (-15 : ℤ)) ^ 2 := by rw [← hy2]; exact pow_le_pow_left₀ hy0.le c7 2
    exact h1.trans (by norm_num)
  have hs1000 : 1000 / v3q p ≤ s := by
    rw [div_le_iff₀ hq0]
    have h1 := mul_le_mul_of_nonneg_left hsL hq0.le
    have h2 := mul_le_mul_of_nonneg_right h.q1 hL.le
    linarith only [h1, h2, hL4, show v3q p * v3L n ^ 2 = v3q p * v3L n * v3L n by ring]
  have key := v3TiltedZ_and_piExtrap_asymp hA1 hq0 hq16 hs1000 hA₀ he0 he1 c1 c2 c3 c4
  have hstein := (v3SaddleNu_stein_asymp hA1 hq0 hq16 hs1000 hA₀).1
  obtain ⟨hv1, hv2⟩ := abs_le.mp (hstein.trans c5)
  have hH1 : 1 / v3q p = v3H p := rfl
  rw [hH1] at hv1 hv2
  refine ⟨hs0, hA₀, hA1, by linarith only [hv1], by linarith only [hv2, h.H0], fun j hj => ?_⟩
  have hLs : 40 * v3L n ≤ s := by nlinarith only [hsL, hL4]
  have hj1 : 1 ≤ j := by
    have h2 := (abs_le.mp hj).1
    have h1 : (1 : ℝ) ≤ j := by linarith only [h2, hLs, hL4]
    exact_mod_cast h1
  refine (key.2 j hj1 (hj.trans (by linarith only [hLs, hL]))).trans ?_
  refine (v3_window_err he0 hx18 ?_ hq0 hy0 (by rw [hx2]; exact h.q5) hsx (abs_nonneg _)
    (by rw [hx2]; exact hj) c6).trans_eq (by rw [he]; ring)
  have : 1 ≤ R ^ 3 := one_le_pow₀ (by linarith only [hR])
  linarith only [this, hxe]

/-- The extrapolated weight is increasing up to any index where one ratio is at least one. -/
theorem v3_pi_mono_below {A₀ : ℕ} {q s : ℝ} (hν : 0 < v3SaddleNu A₀ q s) (hq : 0 ≤ q) {i : ℕ}
    (hi : v3PiExtrap A₀ q s i ≤ v3PiExtrap A₀ q s (i + 1)) : ∀ j ≤ i, v3PiExtrap A₀ q s j ≤ v3PiExtrap A₀ q s i := by
  set ν := v3SaddleNu A₀ q s
  have hZ := tiltedZ_pos A₀ hν q
  have hw := fun j => tiltedWeight_pos hν q j
  have hstep : ∀ j ≤ i, tiltedWeight ν q j ≤ tiltedWeight ν q (j + 1) := by
    intro j hj
    have h1 : tiltedWeight ν q i ≤ tiltedWeight ν q (i + 1) := by
      unfold v3PiExtrap at hi; exact (div_le_div_iff_of_pos_right hZ).mp hi
    rw [← Real.log_le_log_iff (hw _) (hw _)] at h1 ⊢
    have e1 := log_tiltedWeight_step hν q i
    have e2 := log_tiltedWeight_step hν q j
    have h2 : (j : ℝ) ≤ i := by exact_mod_cast hj
    have h3 : Real.log ((j : ℝ) + 1) ≤ Real.log ((i : ℝ) + 1) := Real.log_le_log (by positivity) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h2 hq
    push_cast at e1 e2
    linarith
  intro j hj
  unfold v3PiExtrap
  refine div_le_div_of_nonneg_right ?_ hZ.le
  have hgen : ∀ m, j ≤ m → m ≤ i → tiltedWeight ν q j ≤ tiltedWeight ν q m := by
    intro m hjm
    induction m, hjm using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ m _ ih => intro hm; exact (ih (by omega)).trans (hstep m (by omega))
  exact hgen i hj le_rfl

end ChiGnpE2E
