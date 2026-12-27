module

public import ChiGnpE2E.V3Narrow
import Mathlib.Tactic

/-!
# Small top supply is rare in the critical window

Along `p = critP A` the integers at which the supply `μ` of the top layer is
at most a fixed power of `ln n` have natural density zero. In one dyadic
block each cutoff value contributes a short interval of such integers and is
followed by a much longer interval with the same cutoff.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

private theorem v3Ltop' : Tendsto v3L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The density decreases, at rate at most `3 / (n (ln n)²)`. -/
theorem v3_critP_step (A : ℝ) : ∀ᶠ n : ℕ in atTop, 0 ≤ critP A n - critP A (n + 1) ∧
    critP A n - critP A (n + 1) ≤ 3 / (n * v3L n ^ 2) := by
  have hLL : Tendsto (fun n => Real.log (v3L n) / v3L n) atTop (𝓝 0) := by
    simpa [Function.comp_def, v3L] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_nat_atTop
  have h1 := (hLL.const_mul (4 * (|A| + 1)))
  rw [mul_zero] at h1
  filter_upwards [v3Ltop'.eventually_ge_atTop 100, h1.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
    eventually_ge_atTop 1] with n hx hsmall hn
  have hn0 : 0 < (n : ℝ) := by positivity
  set x := v3L n
  set y := v3L (n + 1)
  have hx0 : 0 < x := by linarith only [hx]
  have hxy : x ≤ y := Real.log_le_log hn0 (by exact_mod_cast Nat.le_succ _)
  have hy0 : 0 < y := by linarith only [hx0, hxy]
  have hd : y - x ≤ 1 / n := by
    unfold y x v3L
    rw [← Real.log_div (by positivity) hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    push_cast; field_simp; ring
  have hd0 : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hd1 : y - x ≤ 1 := hd.trans (by rw [div_le_one hn0]; exact_mod_cast hn)
  have hlx1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith only [Real.exp_one_lt_d9, hx]
  have hlxy : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hly : Real.log y - Real.log x ≤ (y - x) / x := by
    rw [← Real.log_div hy0.ne' hx0.ne', sub_div, div_self hx0.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
  -- the correction term
  have hcor : |Real.log x / x ^ 2 - Real.log y / y ^ 2| ≤ 3 * (Real.log x / x) * ((y - x) / x ^ 2) := by
    have e : Real.log x / x ^ 2 - Real.log y / y ^ 2 =
        Real.log x * ((y - x) * (y + x)) / (x ^ 2 * y ^ 2) - (Real.log y - Real.log x) / y ^ 2 := by field_simp; ring
    have t1 : Real.log x * ((y - x) * (y + x)) / (x ^ 2 * y ^ 2) ≤ 2 * (Real.log x / x) * ((y - x) / x ^ 2) := by
      have h2 : (y + x) / y ^ 2 ≤ 2 / x := by
        rw [div_le_div_iff₀ (by positivity) hx0]; nlinarith only [hxy, hx0, hy0]
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.log x * (y - x) / x ^ 2 by positivity)
      refine le_trans (le_of_eq (by field_simp)) (h3.trans_eq (by field_simp))
    have t2 : (Real.log y - Real.log x) / y ^ 2 ≤ Real.log x / x * ((y - x) / x ^ 2) := by
      have h2 : (Real.log y - Real.log x) / y ^ 2 ≤ ((y - x) / x) / x ^ 2 :=
        div_le_div₀ (by positivity) hly (by positivity) (pow_le_pow_left₀ hx0.le hxy 2)
      refine h2.trans ?_
      have h3 := mul_le_mul_of_nonneg_right hlx1 (show 0 ≤ (y - x) / x / x ^ 2 by positivity)
      refine le_trans (le_of_eq (one_mul _).symm) (h3.trans_eq (by field_simp))
    have p1 : 0 ≤ Real.log x * ((y - x) * (y + x)) / (x ^ 2 * y ^ 2) := by positivity
    have p2 : 0 ≤ (Real.log y - Real.log x) / y ^ 2 := div_nonneg (sub_nonneg.mpr hlxy) (by positivity)
    rw [e, abs_le]; constructor <;> linarith only [t1, t2, p1, p2]
  have hA : |A * (Real.log x / x ^ 2 - Real.log y / y ^ 2)| ≤ 1 / 4 * ((y - x) / x ^ 2) := by
    rw [abs_mul]
    have h2 := mul_le_mul_of_nonneg_left hcor (abs_nonneg A)
    have h3 : 3 * |A| * (Real.log x / x) ≤ 1 / 4 := by
      have h4 : 0 ≤ Real.log x / x := by positivity
      have h5 := mul_nonneg (abs_nonneg A) h4
      have h6 : 4 * (|A| + 1) * (Real.log x / x) < 1 / 4 := hsmall
      linarith only [h4, h5, h6]
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (y - x) / x ^ 2 by positivity)
    linarith only [h2, h4]
  have hmain : 2 / x - 2 / y = 2 * (y - x) / (x * y) := by field_simp
  have hup : 2 * (y - x) / (x * y) ≤ 2 * ((y - x) / x ^ 2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hxy, hx0])
  have hlo : 1 * ((y - x) / x ^ 2) ≤ 2 * (y - x) / (x * y) := by
    rw [one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : y ≤ 2 * x := by linarith only [hd1, hx]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (y - x) * x by positivity)
    linarith only [h3]
  have e : critP A n - critP A (n + 1) = (2 / x - 2 / y) + A * (Real.log x / x ^ 2 - Real.log y / y ^ 2) := by
    change (2 + A * Real.log x / x) / x - (2 + A * Real.log ((v3L (n + 1))) / _) / _ = _
    change (2 + A * Real.log x / x) / x - (2 + A * Real.log y / y) / y = _
    ring
  obtain ⟨a1, a2⟩ := abs_le.mp hA
  have hfr : 0 ≤ (y - x) / x ^ 2 := by positivity
  rw [e, hmain]
  constructor
  · linarith only [a1, hlo, hfr]
  · have h2 : (y - x) / x ^ 2 ≤ 1 / (n * x ^ 2) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right hd (by positivity)
    have h3 : 3 / ((n : ℝ) * x ^ 2) = 3 * (1 / (n * x ^ 2)) := by ring
    rw [h3]; linarith only [a2, hup, h2, hfr]

/-- Increments of the log supply of a fixed layer. -/
theorem v3_layer_step {n j : ℕ} {p p' L : ℝ} (hp : p ≤ 1 / 2) (hL : 0 < L) (h0 : 0 ≤ p - p')
    (h1 : p - p' ≤ 3 / (n * L ^ 2)) (hn : 1 ≤ n) (hj : 2 * j ≤ n + 1) (hjL : (j : ℝ) ≤ 3 * L ^ 2) :
    (j : ℝ) / (n + 1) ≤ Real.log (v3Mu (n + 1) p' j) - Real.log (v3Mu n p j) ∧
      Real.log (v3Mu (n + 1) p' j) - Real.log (v3Mu n p j) ≤ 11 * j / n := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hj' : 2 * (j : ℝ) ≤ n + 1 := by exact_mod_cast hj
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hx : 0 < (n : ℝ) + 1 - j := by linarith only [hj', hN]
  have hp0 : 0 < 1 - p := by linarith only [hp]
  have hp1 : 0 < 1 - p' := by linarith only [hp0, h0]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hch : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch' : (0 : ℝ) < ((n + 1).choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hid : ((n + 1).choose j : ℝ) / (n.choose j : ℝ) = (n + 1) / (n + 1 - j) := by
    rw [div_eq_div_iff hch.ne' hx.ne', mul_comm ((n : ℝ) + 1)]
    have h2 := (Nat.choose_mul_succ_eq n j).symm
    have h3 := congrArg (Nat.cast (R := ℝ)) h2
    push_cast [Nat.cast_sub (show j ≤ n + 1 by omega)] at h3
    exact h3
  have e : Real.log (v3Mu (n + 1) p' j) - Real.log (v3Mu n p j) =
      Real.log (((n : ℝ) + 1) / (n + 1 - j)) + (j.choose 2 : ℝ) * Real.log ((1 - p') / (1 - p)) := by
    unfold v3Mu
    rw [Real.log_mul hch'.ne' (by positivity), Real.log_mul hch.ne' (by positivity), Real.log_pow, Real.log_pow,
      ← hid, Real.log_div hch'.ne' hch.ne', Real.log_div hp1.ne' hp0.ne']
    ring
  rw [e]
  have hq0 : 0 ≤ Real.log ((1 - p') / (1 - p)) := Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith only [h0])
  have hq1 : Real.log ((1 - p') / (1 - p)) ≤ 2 * (p - p') := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
    have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - p by linarith only [hp]) h0
    linarith only [this]
  have hB : (j.choose 2 : ℝ) ≤ (j : ℝ) ^ 2 / 2 := by rw [choose_two_cast]; nlinarith only [hj0]
  constructor
  · have h2 : (j : ℝ) / (n + 1) ≤ Real.log (((n : ℝ) + 1) / (n + 1 - j)) := by
      have h3 := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1 - j) / (n + 1) by positivity)
      have h4 : Real.log (((n : ℝ) + 1) / (n + 1 - j)) = -Real.log (((n : ℝ) + 1 - j) / (n + 1)) := by
        rw [← Real.log_inv, inv_div]
      have h5 : ((n : ℝ) + 1 - j) / (n + 1) = 1 - j / (n + 1) := by field_simp
      rw [h4]; rw [h5] at h3 ⊢; linarith only [h3]
    have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (j.choose 2)) hq0
    linarith only [h2, h3]
  · have h2 : Real.log (((n : ℝ) + 1) / (n + 1 - j)) ≤ 2 * j / n := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one hx.ne', div_le_div_iff₀ hx hn0]
      have := mul_le_mul_of_nonneg_left hj' hj0
      linarith only [this]
    have h3 : (j.choose 2 : ℝ) * Real.log ((1 - p') / (1 - p)) ≤ 9 * j / n := by
      have h4 := mul_le_mul hB (hq1.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))) hq0 (by positivity)
      refine h4.trans ?_
      have h5 : (j : ℝ) ^ 2 / 2 * (2 * (3 / (n * L ^ 2))) = 3 * j * (j / L ^ 2) / n := by field_simp
      rw [h5]
      refine div_le_div_of_nonneg_right ?_ hn0.le
      have h6 : (j : ℝ) / L ^ 2 ≤ 3 := by rw [div_le_iff₀ (by positivity)]; exact hjL
      have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 3 * (j : ℝ) by positivity)
      linarith only [this]
    have h4 : 11 * (j : ℝ) / n = 2 * j / n + 9 * j / n := by ring
    rw [h4]; linarith only [h2, h3]

/-- Facts at one integer, needed uniformly over a block. -/
structure V3BlockPt (A : ℝ) (n : ℕ) : Prop where
  L : 10 ^ 6 ≤ v3L n
  p2 : critP A n ≤ 1 / 100
  p0 : 0 < critP A n
  pL : critP A n * v3L n ≤ 3
  s0 : 0 ≤ critP A n - critP A (n + 1)
  s1 : critP A n - critP A (n + 1) ≤ 3 / (n * v3L n ^ 2)
  a1 : v3L n ^ 2 / 2 ≤ v3ACut n (critP A n)
  a2 : (v3ACut n (critP A n) : ℝ) ≤ 2 * v3L n ^ 2
  qa : 199 / 100 * v3L n ≤ v3q (critP A n) * v3ACut n (critP A n)
  m1 : 1 / Real.log (v3L n) ≤ v3Mu n (critP A n) (v3ACut n (critP A n))
  sm : 100 * v3L n ^ 2 ≤ n
  ll : Real.log (v3L n) ≤ v3L n / 100

theorem v3_block_pt (A : ℝ) : ∀ᶠ n : ℕ in atTop, V3BlockPt A n := by
  have hr := v3_crit_regime A
  have hsm : Tendsto (fun n : ℕ => 100 * (v3L n ^ 2 / n)) atTop (𝓝 0) := by
    have := (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1)).const_mul 100
    rw [mul_zero] at this
    exact this.congr fun n => by rw [Real.rpow_one]; rfl
  have hLL : Tendsto (fun n => Real.log (v3L n) / v3L n) atTop (𝓝 0) := by
    simpa [Function.comp_def, v3L] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_nat_atTop
  have hpL : Tendsto (fun n => critP A n * v3L n) atTop (𝓝 2) := by
    have := (hLL.const_mul A).const_add 2
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [v3Ltop'.eventually_gt_atTop 0] with n hL
    change 2 + A * (Real.log (v3L n) / v3L n) = (2 + A * Real.log (v3L n) / v3L n) / v3L n * v3L n
    field_simp
  filter_upwards [v3Ltop'.eventually_ge_atTop (10 ^ 6), v3_critP_step A, v3_cut_geometry hr, v3ACut_bounds hr,
    (v3_crit_a_ratio A).eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
    hsm.eventually (Iio_mem_nhds zero_lt_one), hLL.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
    hpL.eventually (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3)), eventually_ge_atTop 1] with n hL hs hg hc ha hsm' hll hpl hn
  have hL0 : 0 < v3L n := by linarith only [hL]
  have hn0 : 0 < (n : ℝ) := by positivity
  refine ⟨hL, ?_, hg.2.2.1, le_of_lt hpl, hs.1, hs.2, ?_, ?_, hg.2.2.2.2.2.2.1, hc.1, ?_, ?_⟩
  · have h1 : critP A n * 10 ^ 6 ≤ critP A n * v3L n := mul_le_mul_of_nonneg_left hL hg.2.2.1.le
    have h2 : critP A n * v3L n < 3 := hpl
    linarith only [h1, h2]
  · have := (lt_div_iff₀ (by positivity)).mp ha.1; linarith only [this]
  · have := (div_lt_iff₀ (by positivity)).mp ha.2; exact this.le
  · have h1 : 100 * (v3L n ^ 2 / n) < 1 := hsm'
    rw [← mul_div_assoc, div_lt_one hn0] at h1; exact h1.le
  · have h1 : Real.log (v3L n) / v3L n < 1 / 100 := hll
    rw [div_lt_iff₀ hL0] at h1; linarith only [h1]

/-- Integers with small top supply. -/
def V3Rare (A K : ℝ) (n : ℕ) : Prop :=
  Real.log (v3Mu n (critP A n) (v3ACut n (critP A n))) ≤ K * Real.log (v3L n)

/-- The count in one block. -/
theorem v3_block_count {A K : ℝ} (hK : 1 ≤ K) {N : ℕ} (hN : 1 ≤ N) (hpt : ∀ n, N ≤ n → n ≤ 4 * N → V3BlockPt A n)
    (hKL : K * Real.log (v3L N + 2) ≤ v3L N / 100) :
    (((Icc N (2 * N)).filter (V3Rare A K)).card : ℝ) ≤ 2000 * v3L N * (64 * (K + 1) * Real.log (v3L N + 2) * N / v3L N ^ 2 + 2) := by
  set L := v3L N with hLdef
  have hNN := hpt N le_rfl (by omega)
  have hL6 := hNN.L
  have hL : 0 < L := by linarith only [hL6]
  have hN0 : (0 : ℝ) < N := by positivity
  let a := fun n => v3ACut n (critP A n)
  let h := fun j n => Real.log (v3Mu n (critP A n) j)
  -- logs inside the block
  have hlog : ∀ n, N ≤ n → n ≤ 4 * N → L ≤ v3L n ∧ v3L n ≤ L + 2 := by
    intro n h1 h2
    refine ⟨Real.log_le_log hN0 (by exact_mod_cast h1), ?_⟩
    have h3 : (n : ℝ) ≤ 4 * N := by exact_mod_cast h2
    have h4 := Real.log_le_log (show (0 : ℝ) < n by have : (N : ℝ) ≤ n := by exact_mod_cast h1
                                                    linarith only [this, hN0]) h3
    rw [Real.log_mul (by norm_num) hN0.ne'] at h4
    have h5 : Real.log 4 ≤ 2 := by
      have h6 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have h7 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith only [h6, h7]
    change Real.log n ≤ L + 2
    have h6 : L = Real.log N := rfl
    rw [h6]; linarith only [h4, h5]
  have hL2 : 10 ^ 6 * L ≤ L ^ 2 := by nlinarith only [hL6]
  have haL : ∀ n, N ≤ n → n ≤ 4 * N → L ^ 2 / 2 ≤ a n ∧ (a n : ℝ) ≤ 3 * L ^ 2 := by
    intro n h1 h2
    obtain ⟨l1, l2⟩ := hlog n h1 h2
    have h3 := hpt n h1 h2
    have h4 := pow_le_pow_left₀ hL.le l1 2
    have h5 := pow_le_pow_left₀ (hL.le.trans l1) l2 2
    exact ⟨by linarith only [h3.a1, h4], by nlinarith only [h3.a2, h5, hL2, hL6]⟩
  -- increments
  have hstep : ∀ j : ℕ, (j : ℝ) ≤ 3 * L ^ 2 → ∀ n, N ≤ n → n < 4 * N →
      (j : ℝ) / (8 * N) ≤ h j (n + 1) - h j n ∧ h j (n + 1) - h j n ≤ 33 * L ^ 2 / N := by
    intro j hj n h1 h2
    have h3 := hpt n h1 h2.le
    obtain ⟨l1, _⟩ := hlog n h1 h2.le
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast h1
    have hn4 : (n : ℝ) + 1 ≤ 4 * N := by exact_mod_cast h2
    have h4 := pow_le_pow_left₀ hL.le l1 2
    have hj2 : 2 * j ≤ n + 1 := by
      have h5 : (2 : ℝ) * j ≤ n + 1 := by linarith only [hj, h4, h3.sm, sq_nonneg L]
      exact_mod_cast h5
    have h5 := v3_layer_step (n := n) (j := j) (p := critP A n) (p' := critP A (n + 1)) (L := v3L n)
      (h3.p2.trans (by norm_num)) (by linarith only [l1, hL]) h3.s0 h3.s1 (by omega) hj2 (by linarith only [hj, h4])
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    refine ⟨le_trans ?_ h5.1, h5.2.trans ?_⟩
    · exact div_le_div_of_nonneg_left hj0 (by linarith only [hnN, hN0]) (by linarith only [hn4, hN0])
    · rw [div_le_div_iff₀ (by linarith only [hnN, hN0]) hN0]
      have h6 := mul_le_mul_of_nonneg_right hj hN0.le
      have h7 := mul_le_mul_of_nonneg_left hnN (show 0 ≤ 33 * L ^ 2 by positivity)
      linarith only [h6, h7]
  have hrun : ∀ j : ℕ, (j : ℝ) ≤ 3 * L ^ 2 → ∀ n, N ≤ n → ∀ d, n + d ≤ 4 * N →
      (j : ℝ) / (8 * N) * d ≤ h j (n + d) - h j n ∧ h j (n + d) - h j n ≤ 33 * L ^ 2 / N * d := by
    intro j hj n h1 d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h2 := ih (by omega)
      have h3 := hstep j hj (n + d) (by omega) (by omega)
      rw [← add_assoc]
      push_cast
      constructor <;> linarith only [h2.1, h2.2, h3.1, h3.2]
  have hlogL2 : ∀ n, N ≤ n → n ≤ 4 * N → 0 < Real.log (v3L n) ∧ Real.log (v3L n) ≤ Real.log (L + 2) := by
    intro n h1 h2
    obtain ⟨l1, l2⟩ := hlog n h1 h2
    exact ⟨Real.log_pos (by linarith only [l1, hL6]), Real.log_le_log (by linarith only [l1, hL]) l2⟩
  set ℓ := Real.log (L + 2) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by linarith only [hL])]; linarith only [Real.exp_one_lt_d9, hL6]
  -- lower bound for the top layer
  have hlow : ∀ n, N ≤ n → n ≤ 4 * N → -ℓ ≤ h (a n) n := by
    intro n h1 h2
    have h3 := hpt n h1 h2
    obtain ⟨l1, l2⟩ := hlogL2 n h1 h2
    have h4 := Real.log_le_log (one_div_pos.mpr l1) h3.m1
    rw [one_div, Real.log_inv] at h4
    have h5 : Real.log (Real.log (v3L n)) ≤ ℓ := by
      have := Real.log_le_sub_one_of_pos l1; linarith only [this, l2]
    change -ℓ ≤ Real.log (v3Mu n (critP A n) (v3ACut n (critP A n)))
    linarith only [h4, h5]
  -- persistence of the cutoff
  set g := ⌊(N : ℝ) / (1000 * L)⌋₊ with hg
  have hg1 : (g : ℝ) ≤ N / (1000 * L) := Nat.floor_le (by positivity)
  have hg2 : (N : ℝ) / (1000 * L) < g + 1 := Nat.lt_floor_add_one _
  have hgN : g ≤ N := by
    have : (g : ℝ) ≤ N := hg1.trans (div_le_self hN0.le (by linarith only [hL6]))
    exact_mod_cast this
  have hpersist : ∀ n, N ≤ n → n ≤ 2 * N → V3Rare A K n → ∀ d ≤ g, a (n + d) = a n := by
    intro n h1 h2 hrare d hd
    have h3 := hpt n h1 (by omega)
    have hm := hpt (n + d) (by omega) (by omega)
    obtain ⟨m1, m2⟩ := hlog (n + d) (by omega) (by omega)
    obtain ⟨n1, n2⟩ := hlog n h1 (by omega)
    obtain ⟨aL1, aL2⟩ := haL n h1 (by omega)
    set j := a n with hj
    have hdr : (d : ℝ) ≤ N / (1000 * L) := le_trans (by exact_mod_cast hd) hg1
    have hrunj := hrun j aL2 n h1 d (by omega)
    have hup : h j (n + d) ≤ L / 5 := by
      have h4 : h j n ≤ K * ℓ := by
        have h5 : h j n ≤ K * Real.log (v3L n) := hrare
        exact h5.trans (mul_le_mul_of_nonneg_left (hlogL2 n h1 (by omega)).2 (by linarith only [hK]))
      have h5 : 33 * L ^ 2 / N * d ≤ 33 * L / 1000 := by
        refine (mul_le_mul_of_nonneg_left hdr (by positivity)).trans_eq ?_
        field_simp
      linarith only [hrunj.2, h4, h5, hKL, hL]
    have hqm : 19 / 10 * L ≤ v3q (critP A (n + d)) * j := by
      -- the density moves by at most `9 / L²`
      have h4 : critP A n - critP A (n + d) ≤ 4 / L ^ 2 := by
        have h5 : ∀ e ≤ d, critP A n - critP A (n + e) ≤ 3 / (N * L ^ 2) * e := by
          intro e
          induction e with
          | zero => intro _; simp
          | succ e ih =>
            intro he
            have h6 := ih (by omega)
            have h7 := (hpt (n + e) (by omega) (by omega)).s1
            obtain ⟨e1, _⟩ := hlog (n + e) (by omega) (by omega)
            have h8 : 3 / (((n + e : ℕ) : ℝ) * v3L (n + e) ^ 2) ≤ 3 / (N * L ^ 2) := by
              refine div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul (by exact_mod_cast (by omega : N ≤ n + e)) (pow_le_pow_left₀ hL.le e1 2) (by positivity) (Nat.cast_nonneg _))
            rw [← add_assoc]
            push_cast at h7 h8 ⊢
            linarith only [h6, h7, h8]
        refine (h5 d le_rfl).trans ?_
        have h6 : (d : ℝ) ≤ N := by exact_mod_cast hd.trans hgN
        refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans ?_
        have h7 : 3 / ((N : ℝ) * L ^ 2) * N = 3 / L ^ 2 := by field_simp
        rw [h7]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have h5 := v3q_le_p_add_sq h3.p0.le (h3.p2.trans (by norm_num))
      have h6 := v3q_ge_p (p := critP A (n + d)) (by linarith only [hm.p2])
      have h7 : critP A n ^ 2 ≤ 9 / L ^ 2 := by
        rw [le_div_iff₀ (by positivity), ← mul_pow]
        have h8 : critP A n * L ≤ 3 := (mul_le_mul_of_nonneg_left n1 h3.p0.le).trans h3.pL
        exact (pow_le_pow_left₀ (mul_nonneg h3.p0.le hL.le) h8 2).trans_eq (by norm_num)
      have h8 : v3q (critP A n) - 13 / L ^ 2 ≤ v3q (critP A (n + d)) := by
        have h9 : 13 / L ^ 2 = 4 / L ^ 2 + 9 / L ^ 2 := by ring
        rw [h9]; linarith only [h4, h5, h6, h7]
      have h9 := mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg (α := ℝ) j)
      have h10 : 13 / L ^ 2 * (j : ℝ) ≤ 39 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [aL2]
      have h11 := h3.qa
      change 199 / 100 * v3L n ≤ v3q (critP A n) * j at h11
      linarith only [h9, h10, h11, n1, hL6]
    -- all higher layers are empty
    have hhigh : ∀ i, j ≤ i → i ≤ n + d → v3Mu (n + d) (critP A (n + d)) i ≤ v3Mu (n + d) (critP A (n + d)) j ∧
        (j < i → v3Mu (n + d) (critP A (n + d)) i < 1 / Real.log (v3L (n + d))) := by
      have hp1 : 0 < 1 - critP A (n + d) := by linarith only [hm.p2]
      have hmu0 : ∀ i, 0 ≤ v3Mu (n + d) (critP A (n + d)) i := fun i => v3Mu_nonneg _ _ (by linarith only [hm.p2])
      have hrat : ∀ i, j ≤ i → v3Mu (n + d) (critP A (n + d)) (i + 1) ≤ Real.exp (-(L / 2)) * v3Mu (n + d) (critP A (n + d)) i := by
        intro i hi
        have h4 : (((n + d).choose (i + 1) : ℕ) : ℝ) ≤ (n + d).choose i * ((n + d : ℕ) : ℝ) := by
          have h5 := Nat.choose_succ_right_eq (n + d) i
          have h6 : (n + d).choose (i + 1) ≤ (n + d).choose i * (n + d) := by
            calc (n + d).choose (i + 1) ≤ (n + d).choose (i + 1) * (i + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
              _ = (n + d).choose i * (n + d - i) := h5
              _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          exact_mod_cast h6
        have h5 : (i + 1).choose 2 = i.choose 2 + i := by rw [Nat.choose_succ_succ' i 1, Nat.choose_one_right]; ring
        have h6 : ((n + d : ℕ) : ℝ) * (1 - critP A (n + d)) ^ i ≤ Real.exp (-(L / 2)) := by
          have h7 : (1 - critP A (n + d)) ^ i = Real.exp (-(v3q (critP A (n + d)) * i)) := by
            unfold v3q
            rw [show -(-Real.log (1 - critP A (n + d)) * i) = (i : ℝ) * Real.log (1 - critP A (n + d)) by ring, Real.exp_natCast_mul, Real.exp_log hp1]
          have h8 : ((n + d : ℕ) : ℝ) = Real.exp (v3L (n + d)) := (Real.exp_log (by
            have : (0 : ℝ) < ((n + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + d)
            exact this)).symm
          rw [h7, h8, ← Real.exp_add, Real.exp_le_exp]
          have h9 : (j : ℝ) ≤ i := by exact_mod_cast hi
          have h10 := mul_le_mul_of_nonneg_left h9 (v3q_pos hm.p0 (by linarith only [hm.p2])).le
          linarith only [h10, hqm, m2, hL6]
        unfold v3Mu
        rw [h5, pow_add]
        have h7 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (1 - critP A (n + d)) ^ i.choose 2 * (1 - critP A (n + d)) ^ i by positivity)
        have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ (((n + d).choose i : ℕ) : ℝ) * (1 - critP A (n + d)) ^ i.choose 2 by positivity)
        linarith only [h7, h8]
      have he1 : Real.exp (-(L / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hL])
      have hmono : ∀ i, j ≤ i → v3Mu (n + d) (critP A (n + d)) i ≤ v3Mu (n + d) (critP A (n + d)) j := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => exact le_rfl
        | succ i hi ih => exact (hrat i hi).trans ((mul_le_of_le_one_left (hmu0 i) he1).trans ih)
      intro i hi _
      refine ⟨hmono i hi, fun hlt => ?_⟩
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h4 := (hrat i' (by omega)).trans (mul_le_mul_of_nonneg_left (hmono i' (by omega)) (Real.exp_pos _).le)
      have h5 : v3Mu (n + d) (critP A (n + d)) j ≤ Real.exp (L / 5) := by
        rcases (hmu0 j).eq_or_lt with h6 | h6
        · rw [← h6]; exact (Real.exp_pos _).le
        · exact (Real.log_le_iff_le_exp h6).mp hup
      have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-(L / 2))).le
      rw [← Real.exp_add] at h6
      obtain ⟨q1, q2⟩ := hlogL2 (n + d) (by omega) (by omega)
      refine lt_of_le_of_lt (h4.trans h6) ?_
      rw [lt_div_iff₀ q1]
      have h7 : Real.log (v3L (n + d)) ≤ L / 100 := by
        have h8 := mul_le_mul_of_nonneg_right hK (show 0 ≤ ℓ by linarith only [hℓ1])
        linarith only [q2, hKL, h8]
      have h8 := Real.add_one_le_exp (3 / 10 * L)
      have h9 : Real.exp (-(L / 2) + L / 5) * Real.exp (3 / 10 * L) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have h10 := mul_lt_mul_of_pos_left (show Real.log (v3L (n + d)) < Real.exp (3 / 10 * L) by linarith only [h7, h8, hL]) (Real.exp_pos (-(L / 2) + L / 5))
      rwa [h9] at h10
    have hjn : j ≤ n + d := by
      have h4 : (j : ℝ) ≤ n := by
        have h5 := pow_le_pow_left₀ hL.le n1 2
        linarith only [aL2, h3.sm, h5, sq_nonneg L]
      have h5 : j ≤ n := by exact_mod_cast h4
      omega
    -- the cutoff is exactly `j`
    have hmem : 1 / Real.log (v3L (n + d)) ≤ v3Mu (n + d) (critP A (n + d)) j := by
      obtain ⟨q1, _⟩ := hlogL2 n h1 (by omega)
      have h4 : 1 / Real.log (v3L (n + d)) ≤ 1 / Real.log (v3L n) :=
        one_div_le_one_div_of_le q1 (Real.log_le_log (by linarith only [n1, hL]) (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast Nat.le_add_right n d)))
      refine h4.trans (h3.m1.trans ?_)
      have h5 : 0 < v3Mu n (critP A n) j := (one_div_pos.mpr q1).trans_le h3.m1
      have h6 : 0 ≤ h j (n + d) - h j n := le_trans (by positivity) hrunj.1
      have h7 : 0 < v3Mu (n + d) (critP A (n + d)) j :=
        mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hjn)) (pow_pos (by linarith only [hm.p2]) _)
      exact (Real.log_le_log_iff h5 h7).mp (sub_nonneg.mp h6)
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
      change i ≤ j
      by_contra hlt
      exact absurd hi2 (not_le.mpr ((hhigh i (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hi1))).2 (by omega)))
    · exact Finset.le_sup (f := id) (b := j) (mem_filter.mpr ⟨mem_range.mpr (by omega), hmem⟩)
  -- counting
  set S := (Icc N (2 * N)).filter (V3Rare A K) with hS
  have hSm : ∀ n ∈ S, N ≤ n ∧ n ≤ 2 * N ∧ V3Rare A K n := fun n hn => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hn
    exact ⟨(mem_Icc.mp h1).1, (mem_Icc.mp h1).2, h2⟩
  let J := S.image a
  set w := 64 * (K + 1) * ℓ * N / L ^ 2 with hw
  have hw0 : 0 ≤ w := by positivity
  have hfib : ∀ j ∈ J, ((S.filter (fun n => a n = j)).card : ℝ) ≤ w + 2 := by
    intro j hj
    obtain ⟨n₀, hn₀, hj₀⟩ := Finset.mem_image.mp hj
    have hne : (S.filter (fun n => a n = j)).Nonempty := ⟨n₀, mem_filter.mpr ⟨hn₀, hj₀⟩⟩
    obtain ⟨u, hu, humin⟩ := exists_min_image _ id hne
    obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
    obtain ⟨u1, u2, u3⟩ := hSm u hu1
    have hjL := haL u u1 (by omega)
    rw [hu2] at hjL
    have hsub : S.filter (fun n => a n = j) ⊆ Icc u (u + ⌊w⌋₊) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := mem_filter.mp hm
      obtain ⟨v1, v2, v3⟩ := hSm m hm1
      have hum : u ≤ m := humin m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hum
      have h1 := (hrun j hjL.2 u u1 d (by omega)).1
      have h2 : -ℓ ≤ h j u := by have := hlow u u1 (by omega); rwa [hu2] at this
      have h3 : h j (u + d) ≤ K * ℓ := by
        have h4 : h (a (u + d)) (u + d) ≤ K * Real.log (v3L (u + d)) := v3
        rw [hm2] at h4
        exact h4.trans (mul_le_mul_of_nonneg_left (hlogL2 (u + d) v1 (by omega)).2 (by linarith only [hK]))
      have h4 : L ^ 2 / (16 * N) * d ≤ (j : ℝ) / (8 * N) * d := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right hjL.1 hN0.le
        linarith only [this]
      have h5 : (d : ℝ) ≤ w := by
        rw [hw, le_div_iff₀ (by positivity)]
        have h6 : L ^ 2 / (16 * N) * d ≤ (K + 1) * ℓ := by linarith only [h1, h2, h3, h4]
        have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 16 * (N : ℝ) by positivity)
        have h8 : L ^ 2 / (16 * N) * d * (16 * N) = d * L ^ 2 := by field_simp
        rw [h8] at h7
        have h9 : 0 ≤ (K + 1) * ℓ * N := by positivity
        linarith only [h7, h9]
      exact mem_Icc.mpr ⟨hum, Nat.add_le_add_left (Nat.le_floor h5) _⟩
    have h1 : ((S.filter (fun n => a n = j)).card : ℝ) ≤ ((u + ⌊w⌋₊ + 1 - u : ℕ) : ℝ) := by
      rw [← Nat.card_Icc]; exact_mod_cast card_le_card hsub
    rw [show u + ⌊w⌋₊ + 1 - u = ⌊w⌋₊ + 1 by omega] at h1
    push_cast at h1
    linarith only [h1, Nat.floor_le hw0]
  have hJ : (J.card : ℝ) ≤ 2000 * L := by
    have hch : ∀ j ∈ J, ∃ n ∈ S, a n = j := fun j hj => Finset.mem_image.mp hj
    choose! ν hν1 hν2 using hch
    have hdis : Set.PairwiseDisjoint (J : Set ℕ) (fun j => Icc (ν j) (ν j + g)) := by
      intro j hj j' hj' hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro m h1 h2
      obtain ⟨a1, a2⟩ := mem_Icc.mp h1
      obtain ⟨b1, b2⟩ := mem_Icc.mp h2
      obtain ⟨u1, u2, u3⟩ := hSm _ (hν1 j hj)
      obtain ⟨w1, w2, w3⟩ := hSm _ (hν1 j' hj')
      have e1 := hpersist (ν j) u1 u2 u3 (m - ν j) (by omega)
      have e2 := hpersist (ν j') w1 w2 w3 (m - ν j') (by omega)
      rw [Nat.add_sub_cancel' a1, hν2 j hj] at e1
      rw [Nat.add_sub_cancel' b1, hν2 j' hj'] at e2
      exact hne (e1.symm.trans e2)
    have hsub : J.biUnion (fun j => Icc (ν j) (ν j + g)) ⊆ Icc N (3 * N) := by
      refine biUnion_subset.mpr fun j hj m hm => ?_
      obtain ⟨a1, a2⟩ := mem_Icc.mp hm
      obtain ⟨u1, u2, _⟩ := hSm _ (hν1 j hj)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 := card_le_card hsub
    rw [card_biUnion hdis, sum_const_nat (m := g + 1) (fun j _ => by rw [Nat.card_Icc]; omega), Nat.card_Icc] at h1
    have h2 : (J.card : ℝ) * ((g : ℝ) + 1) ≤ 2 * N := by
      have hc : ((J.card * (g + 1) : ℕ) : ℝ) ≤ ((3 * N + 1 - N : ℕ) : ℝ) := by exact_mod_cast h1
      rw [show 3 * N + 1 - N = 2 * N + 1 by omega] at hc
      push_cast at hc
      -- integrality is not needed: use the next inequality with a small loss
      by_contra hneg
      push Not at hneg
      have h3 : J.card * (g + 1) = 2 * N + 1 := by
        have h4 : 2 * N < J.card * (g + 1) := by exact_mod_cast hneg
        omega
      -- the top point `3 N` would need `ν j + g = 3 N`, which forces `g = N`
      have h5 : g < N := by
        have : (g : ℝ) < N := by
          refine lt_of_le_of_lt hg1 ?_
          rw [div_lt_iff₀ (by positivity)]
          have := mul_lt_mul_of_pos_left (show (1 : ℝ) < 1000 * L by linarith only [hL6]) hN0
          linarith only [this]
        exact_mod_cast this
      have hsub' : J.biUnion (fun j => Icc (ν j) (ν j + g)) ⊆ Icc N (3 * N - 1) := by
        refine biUnion_subset.mpr fun j hj m hm => ?_
        obtain ⟨a1, a2⟩ := mem_Icc.mp hm
        obtain ⟨u1, u2, _⟩ := hSm _ (hν1 j hj)
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      have h6 := card_le_card hsub'
      rw [card_biUnion hdis, sum_const_nat (m := g + 1) (fun j _ => by rw [Nat.card_Icc]; omega), Nat.card_Icc] at h6
      omega
    have h3 := mul_le_mul_of_nonneg_left hg2.le (Nat.cast_nonneg (α := ℝ) J.card)
    have h4 : (J.card : ℝ) * (N / (1000 * L)) ≤ 2 * N := h3.trans h2
    have h5 : (J.card : ℝ) * N ≤ 2000 * L * N := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h4; linarith only [h4]
    exact le_of_mul_le_mul_right h5 hN0
  have hcard : (S.card : ℝ) = ∑ j ∈ J, ((S.filter (fun n => a n = j)).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (fun n hn => mem_coe.mpr (mem_image_of_mem a hn))
  rw [hcard]
  refine (sum_le_card_nsmul _ _ _ hfib).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hJ (by linarith only [hw0])

/-- Integers with small top supply have natural density zero. -/
theorem v3_rare_density (A : ℝ) {K : ℝ} (hK : 1 ≤ K) :
    Tendsto (fun X : ℕ => (((range X).filter (V3Rare A K)).card : ℝ) / X) atTop (𝓝 0) := by
  -- one block has small proportion
  have hblock : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (((Icc N (2 * N)).filter (V3Rare A K)).card : ℝ) ≤ ε * N := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (v3_block_pt A)
    have hL2 : Tendsto (fun N => v3L N + 2) atTop atTop := v3Ltop'.atTop_add tendsto_const_nhds
    have hlog : Tendsto (fun N => Real.log (v3L N + 2) / (v3L N + 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL2
    have hsm : Tendsto (fun N : ℕ => v3L N / N) atTop (𝓝 0) := by
      have := tendsto_log_pow_div_rpow_zero 1 (by norm_num : (0 : ℝ) < 1)
      exact this.congr fun n => by rw [Real.rpow_one, pow_one]; rfl
    filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 1, v3Ltop'.eventually_ge_atTop 2,
      hlog.eventually (Iio_mem_nhds (show 0 < min (1 / (200 * K)) (ε / (2000 * 64 * (K + 1) * 4)) by positivity)),
      hsm.eventually (Iio_mem_nhds (show 0 < ε / 8000 by positivity))] with N h1 h2 h3 h4 h5
    have hL : 0 < v3L N := by linarith only [h3]
    have hN0 : (0 : ℝ) < N := by positivity
    have h4' : Real.log (v3L N + 2) / (v3L N + 2) < min (1 / (200 * K)) (ε / (2000 * 64 * (K + 1) * 4)) := h4
    have h5' : v3L N / N < ε / 8000 := h5
    have hb := v3_block_count (A := A) hK h2 (fun n hn _ => hN₀ n (h1.trans hn)) (by
      have h6 := h4'.trans_le (min_le_left _ _)
      rw [div_lt_div_iff₀ (by linarith only [hL]) (by positivity)] at h6
      linarith only [h6, h3])
    refine hb.trans ?_
    have h6 : Real.log (v3L N + 2) ≤ ε / (2000 * 64 * (K + 1) * 4) * (2 * v3L N) := by
      have h7 := h4'.trans_le (min_le_right _ _)
      rw [div_lt_iff₀ (by linarith only [hL])] at h7
      refine h7.le.trans (mul_le_mul_of_nonneg_left (by linarith only [h3]) (by positivity))
    have h7 : 2000 * v3L N * (64 * (K + 1) * Real.log (v3L N + 2) * N / v3L N ^ 2) ≤ ε / 2 * N := by
      have h8 : 2000 * v3L N * (64 * (K + 1) * Real.log (v3L N + 2) * N / v3L N ^ 2) =
          2000 * 64 * (K + 1) * N / v3L N * Real.log (v3L N + 2) := by field_simp
      rw [h8]
      refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
      field_simp; norm_num
    have h8 : 4000 * v3L N ≤ ε / 2 * N := by
      rw [div_lt_iff₀ hN0] at h5'; linarith only [h5']
    linarith only [h7, h8]
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hblock (η / 8) (by positivity))
  set c := fun X : ℕ => (((range X).filter (V3Rare A K)).card : ℝ) with hc
  set M := 2 * N₁ + 4 with hM
  have hind : ∀ X : ℕ, c X ≤ η / 4 * X + M := by
    intro X
    induction X using Nat.strong_induction_on with
    | _ X ih =>
      by_cases hX : X ≤ M
      · have h1 : c X ≤ X := by
          have h0 := card_le_card (filter_subset (V3Rare A K) (range X)); rw [card_range] at h0
          change (((range X).filter (V3Rare A K)).card : ℝ) ≤ X
          exact Nat.cast_le.mpr h0
        have h2 : (X : ℝ) ≤ M := by exact_mod_cast hX
        have h3 : 0 ≤ η / 4 * (X : ℝ) := by positivity
        linarith only [h1, h2, h3]
      · set Y := (X + 1) / 2 with hY
        have hYX : Y < X := by omega
        have hYN : N₁ ≤ Y := by omega
        have h1 := ih Y hYX
        have h2 : (range X).filter (V3Rare A K) ⊆ (range Y).filter (V3Rare A K) ∪ (Icc Y (2 * Y)).filter (V3Rare A K) := by
          intro m hm
          obtain ⟨h3, h4⟩ := mem_filter.mp hm
          have h5 := mem_range.mp h3
          by_cases h6 : m < Y
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h6, h4⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h4⟩)
        have h3 : c X ≤ c Y + (((Icc Y (2 * Y)).filter (V3Rare A K)).card : ℝ) := by
          have h0 := (card_le_card h2).trans (card_union_le _ _)
          change (((range X).filter (V3Rare A K)).card : ℝ) ≤ (((range Y).filter (V3Rare A K)).card : ℝ) + _
          rw [← Nat.cast_add]; exact Nat.cast_le.mpr h0
        have h4 := hN₁ Y hYN
        have h5 : 3 * (Y : ℝ) ≤ 2 * X := by exact_mod_cast (by omega : 3 * Y ≤ 2 * X)
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ η / 8 by positivity)
        linarith only [h1, h3, h4, h6]
  have hlim : Tendsto (fun X : ℕ => (M : ℝ) / X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (Iio_mem_nhds (show 0 < η / 4 by positivity)), eventually_ge_atTop 1] with X h1 h2
  have hX0 : (0 : ℝ) < X := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have h3 := div_le_div_of_nonneg_right (hind X) hX0.le
  rw [add_div, mul_div_cancel_right₀ _ hX0.ne'] at h3
  have h4 : (M : ℝ) / X < η / 4 := h1
  linarith only [h3, h4, hη]

end ChiGnpE2E
