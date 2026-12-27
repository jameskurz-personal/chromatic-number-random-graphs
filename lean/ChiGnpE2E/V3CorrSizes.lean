module

public import ChiGnpE2E.V3CorrDefs
import Mathlib.Tactic

/-!
# Sizes in the Corridor (`V3CorrSizes`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Explicit size hypotheses -/

/-- The explicit form of `Reg` for large `L`: `H` is at most `L^{1/100}`, and the band has width at
most `L^{-1/2}`. -/
structure SZ (n k : ℕ) (p : ℝ) : Prop where
  hp0 : 0 < p
  hp1 : p < 1
  hH : 6 ≤ v3H p
  hpow : v3H p ^ 100 ≤ v3L n
  hk : 1 ≤ k
  band : |(n : ℝ) / k - v3S0 n p| ≤ 1 / Real.sqrt (v3L n)

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  rw [h2]; linarith [Real.log_le_sub_one_of_pos h1]

theorem tendsto_logL_pow : Filter.Tendsto (fun L : ℝ => Real.log L ^ 200 / L) Filter.atTop (nhds 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 200 one_ne_zero

/-- `Reg` gives the explicit hypotheses once `L` is large. -/
theorem reg_sz (C K₀ : ℝ) (hC : 0 < C) (hK : 0 < K₀) :
    ∃ L₀ : ℝ, ∀ (n k : ℕ) (p : ℝ), Reg L₀ C K₀ n k p → SZ n k p := by
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, Real.log L ^ 200 / L ≤ 1 / (C ^ 100 + K₀ ^ 2) :=
    (tendsto_logL_pow.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (C ^ 100 + K₀ ^ 2) by
      positivity))).mono fun _ h => le_of_lt h
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp h1
  refine ⟨max L₁ (Real.exp 1), fun n k p R => ?_⟩
  have hL := R.hL
  have hLe : Real.exp 1 ≤ v3L n := (le_max_right _ _).trans hL
  have hL0 : 0 < v3L n := (Real.exp_pos 1).trans_le hLe
  have hlog : 1 ≤ Real.log (v3L n) := by
    rw [Real.le_log_iff_exp_le hL0]; exact hLe
  have h2 := hL₁ (v3L n) ((le_max_left _ _).trans hL)
  have hD : 0 < C ^ 100 + K₀ ^ 2 := by positivity
  rw [div_le_div_iff₀ hL0 hD, one_mul] at h2
  have hl0 : 0 ≤ Real.log (v3L n) := by linarith
  have h3 : Real.log (v3L n) ^ 100 ≤ Real.log (v3L n) ^ 200 := pow_le_pow_right₀ hlog (by norm_num)
  have h4 : Real.log (v3L n) ^ 2 ≤ Real.log (v3L n) ^ 200 := pow_le_pow_right₀ hlog (by norm_num)
  have h5 : 0 ≤ Real.log (v3L n) ^ 200 := by positivity
  refine ⟨R.hp0, R.hp1, R.hH, ?_, R.hk, ?_⟩
  · calc v3H p ^ 100 ≤ (C * Real.log (v3L n)) ^ 100 :=
          pow_le_pow_left₀ (by linarith [R.hH]) R.hHhi _
      _ = C ^ 100 * Real.log (v3L n) ^ 100 := mul_pow _ _ _
      _ ≤ C ^ 100 * Real.log (v3L n) ^ 200 := by gcongr
      _ ≤ v3L n := by nlinarith [mul_nonneg (sq_nonneg K₀) h5]
  · refine R.band.trans ?_
    have hs : 0 < Real.sqrt (v3L n) := Real.sqrt_pos.mpr hL0
    rw [div_le_div_iff₀ hL0 hs, one_mul]
    nth_rewrite 3 [← Real.mul_self_sqrt hL0.le]
    refine mul_le_mul_of_nonneg_right ?_ hs.le
    refine Real.le_sqrt_of_sq_le ?_
    calc (K₀ * Real.log (v3L n)) ^ 2 = K₀ ^ 2 * Real.log (v3L n) ^ 2 := mul_pow _ _ _
      _ ≤ K₀ ^ 2 * Real.log (v3L n) ^ 200 := by gcongr
      _ ≤ v3L n := by nlinarith [mul_nonneg (pow_nonneg hC.le 100) h5]

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem H_pos (S : SZ n k p) : 0 < v3H p := by linarith [S.hH]

theorem q_eq (_S : SZ n k p) : v3q p = 1 / v3H p := by unfold v3H; rw [one_div_one_div]

/-- Powers of `H` are negligible against `L`. -/
theorem Hpow (S : SZ n k p) {i : ℕ} (hi : i ≤ 20) : 10 ^ 60 * v3H p ^ i ≤ v3L n := by
  have hH := S.hH
  have h1 : (6 : ℝ) ^ 80 ≤ v3H p ^ (100 - i) :=
    (pow_le_pow_right₀ (by norm_num) (by omega)).trans (pow_le_pow_left₀ (by norm_num) hH _)
  calc 10 ^ 60 * v3H p ^ i ≤ 6 ^ 80 * v3H p ^ i :=
        mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg S.H_pos.le _)
    _ ≤ v3H p ^ (100 - i) * v3H p ^ i := mul_le_mul_of_nonneg_right h1 (pow_nonneg S.H_pos.le _)
    _ = v3H p ^ 100 := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := S.hpow

theorem hL (S : SZ n k p) : 10 ^ 60 ≤ v3L n := by simpa using S.Hpow (i := 0) (by norm_num)

theorem HL (S : SZ n k p) : 10 ^ 60 * v3H p ≤ v3L n := by simpa using S.Hpow (i := 1) (by norm_num)

theorem L_pos (S : SZ n k p) : 0 < v3L n := lt_of_lt_of_le (by norm_num) S.hL

theorem logL (S : SZ n k p) : Real.log (v3L n) ≤ v3L n / 10 ^ 29 := by
  have h1 := log_le_two_sqrt S.L_pos
  have hs : (10 : ℝ) ^ 30 ≤ Real.sqrt (v3L n) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := S.hL; norm_num at this ⊢; linarith
  have h2 := Real.mul_self_sqrt S.L_pos.le
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem logL_ge (S : SZ n k p) : 100 ≤ Real.log (v3L n) := by
  rw [Real.le_log_iff_exp_le S.L_pos]
  refine le_trans ?_ S.hL
  have h1 : Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h1]
  calc Real.exp 1 ^ 100 ≤ (2.72 : ℝ) ^ 100 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

theorem n_pos (S : SZ n k p) : (0 : ℝ) < n := by
  by_contra h
  have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg n)
  have := S.L_pos
  unfold v3L at this
  rw [h0, Real.log_zero] at this
  exact lt_irrefl _ this

theorem exp_L (S : SZ n k p) : Real.exp (v3L n) = n := Real.exp_log S.n_pos

/-- `n` exceeds every fixed power of `L`. -/
theorem Lpow (S : SZ n k p) {i : ℕ} (hi : i ≤ 10 ^ 6) : v3L n ^ i ≤ Real.exp (v3L n / 10 ^ 20) := by
  have h1 : v3L n ^ i = Real.exp (i * Real.log (v3L n)) := by
    rw [Real.exp_natCast_mul, Real.exp_log S.L_pos]
  rw [h1]
  refine Real.exp_le_exp.mpr ?_
  have h2 : (i : ℝ) ≤ 10 ^ 6 := by exact_mod_cast hi
  have h3 := S.logL
  have h4 := S.logL_ge
  have := S.L_pos
  calc (i : ℝ) * Real.log (v3L n) ≤ 10 ^ 6 * (v3L n / 10 ^ 29) :=
        mul_le_mul h2 h3 (by linarith) (by norm_num)
    _ ≤ _ := by rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith

theorem Lpow_n (S : SZ n k p) {i : ℕ} (hi : i ≤ 10 ^ 6) : v3L n ^ i ≤ n := by
  refine (S.Lpow hi).trans ?_
  rw [← S.exp_L]
  refine Real.exp_le_exp.mpr ?_
  have := S.L_pos
  rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem n_ge (S : SZ n k p) : 10 ^ 60 ≤ (n : ℝ) := by
  have := S.Lpow_n (i := 1) (by norm_num)
  rw [pow_one] at this; exact S.hL.trans this

theorem two_le_n (S : SZ n k p) : 2 ≤ n := by
  have h : (2 : ℝ) ≤ n := le_trans (by norm_num) S.n_ge
  exact_mod_cast h

theorem s0_spec (S : SZ n k p) : 0 < v3S0 n p ∧ v3S0 n p < (n : ℝ) ∧
    v3S0 n p = 2 * v3H p * Real.log ((n : ℝ) / v3S0 n p) := v3S0_spec S.two_le_n S.hp0 S.hp1

theorem s0_pos (S : SZ n k p) : 0 < v3S0 n p := S.s0_spec.1

theorem log_ns0 (S : SZ n k p) : Real.log ((n : ℝ) / v3S0 n p) = v3S0 n p / (2 * v3H p) := by
  have h := S.s0_spec.2.2
  have hH := S.H_pos
  rw [eq_div_iff (by positivity)]; linarith

theorem s0_bounds (S : SZ n k p) :
    2 * v3H p * (v3L n * (1 - 1 / 10 ^ 25)) ≤ v3S0 n p ∧ v3S0 n p ≤ 2 * v3H p * v3L n := by
  have h := S.s0_spec.2.2
  have hs := S.s0_pos
  have hH := S.H_pos
  have hL := S.L_pos
  rw [Real.log_div S.n_pos.ne' hs.ne'] at h
  change v3S0 n p = 2 * v3H p * (v3L n - Real.log (v3S0 n p)) at h
  have h1 : 1 ≤ v3S0 n p := by
    by_contra hc
    rw [not_le] at hc
    have h2 := Real.log_neg hs hc
    have := S.hL
    have := S.hH
    nlinarith
  have hl0 : 0 ≤ Real.log (v3S0 n p) := Real.log_nonneg h1
  have hup : v3S0 n p ≤ 2 * v3H p * v3L n := by nlinarith
  refine ⟨?_, hup⟩
  have h3 : Real.log (v3S0 n p) ≤ 3 * Real.log (v3L n) := by
    have h4 : v3S0 n p ≤ v3L n ^ 3 := by
      have := S.HL
      have := S.hL
      calc v3S0 n p ≤ 2 * v3H p * v3L n := hup
        _ ≤ v3L n * v3L n := by nlinarith
        _ ≤ v3L n * v3L n * v3L n := le_mul_of_one_le_right (by positivity) (by linarith)
        _ = _ := by ring
    calc _ ≤ Real.log (v3L n ^ 3) := Real.log_le_log hs h4
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  have h5 := S.logL
  have h6 : v3L n * (1 - 1 / 10 ^ 25) ≤ v3L n - Real.log (v3S0 n p) := by
    have : 3 * (v3L n / 10 ^ 29) ≤ v3L n * (1 / 10 ^ 25) := by
      rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    linarith
  calc _ ≤ 2 * v3H p * (v3L n - Real.log (v3S0 n p)) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := h.symm

theorem s0_ge (S : SZ n k p) : 19 / 10 * (v3H p * v3L n) ≤ v3S0 n p := by
  have h := S.s0_bounds.1
  have : 0 < v3H p * v3L n := mul_pos S.H_pos S.L_pos
  nlinarith

/-! ### Part 2: Location of the sizes -/

/-- `log μ_j = (j / 2H)(s₀ + 2H + 1 - j)` up to `12 H + 2 log L`, for `|j - s₀| ≤ 4H + 4`. -/
theorem logMu (S : SZ n k p) {j : ℕ} (hj : |(j : ℝ) - v3S0 n p| ≤ 4 * v3H p + 4) :
    |Real.log (v3Mu n p j) - (j : ℝ) / (2 * v3H p) * (v3S0 n p + 2 * v3H p + 1 - j)|
      ≤ 12 * v3H p + 2 * Real.log (v3L n) := by
  have hH := S.hH
  have hH0 := S.H_pos
  have hL := S.hL
  have hL0 := S.L_pos
  have hHL := S.HL
  have hs0 := S.s0_pos
  have hsge := S.s0_ge
  have hsle := S.s0_bounds.2
  have hn := S.n_pos
  obtain ⟨hj1, hj2⟩ := abs_le.mp hj
  set H := v3H p
  set L := v3L n
  set s := v3S0 n p
  have hbig : 100 * H ≤ s := by nlinarith
  have hjlo : s / 2 ≤ (j : ℝ) := by nlinarith
  have hj0 : (0 : ℝ) < j := by linarith
  have hj1' : 1 ≤ j := by exact_mod_cast (show (1 : ℝ) ≤ j by nlinarith)
  have hjhi : (j : ℝ) ≤ 3 * (H * L) := by nlinarith
  have hjL : (j : ℝ) ≤ L ^ 2 := by nlinarith
  have hL4 : 10 * L ^ 4 ≤ n := by
    have h5 := S.Lpow_n (i := 5) (by norm_num)
    have : 10 * L ^ 4 ≤ L ^ 5 := by nlinarith [pow_pos hL0 4]
    linarith
  have hj2n : 10 * (j : ℝ) ^ 2 ≤ n := by
    have : (j : ℝ) ^ 2 ≤ (L ^ 2) ^ 2 := pow_le_pow_left₀ hj0.le hjL 2
    nlinarith
  have h2j : 2 * j ≤ n := by
    have : (2 : ℝ) * j ≤ n := by nlinarith [show (1 : ℝ) ≤ j by exact_mod_cast hj1']
    exact_mod_cast this
  have hmu := log_v3Mu_bounds hj1' h2j S.hp0 S.hp1
  rw [S.q_eq] at hmu
  have hns : Real.log ((n : ℝ) / s) = s / (2 * H) := S.log_ns0
  have hlogn : Real.log ((n : ℝ) / j) = s / (2 * H) - Real.log (j / s) := by
    rw [← hns, ← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp
  have hlogj : |Real.log ((j : ℝ) / s)| ≤ 2 * (4 * H + 4) / s := by
    have e : (j : ℝ) / s = 1 + (j - s) / s := by field_simp; ring
    have h1 : |((j : ℝ) - s) / s| ≤ (4 * H + 4) / s := by
      rw [abs_div, abs_of_pos hs0]; exact div_le_div_of_nonneg_right hj hs0.le
    have h2 : (4 * H + 4) / s ≤ 1 / 2 := by rw [div_le_div_iff₀ hs0 (by norm_num)]; linarith
    rw [e, abs_le]
    obtain ⟨h3, h4⟩ := abs_le.mp h1
    set x := ((j : ℝ) - s) / s
    have hx : 0 < 1 + x := by linarith
    have e2 : 2 * (4 * H + 4) / s = 2 * ((4 * H + 4) / s) := by ring
    rw [e2]
    constructor
    · have h5 := Real.one_sub_inv_le_log_of_pos hx
      have h6 : -(2 * ((4 * H + 4) / s)) ≤ 1 - (1 + x)⁻¹ := by
        have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
        rw [this, le_div_iff₀ hx]; nlinarith
      linarith
    · linarith [Real.log_le_sub_one_of_pos hx]
  have hlog2 : |(j : ℝ) * Real.log ((j : ℝ) / s)| ≤ 11 * H := by
    rw [abs_mul, abs_of_pos hj0]
    calc (j : ℝ) * |Real.log ((j : ℝ) / s)| ≤ j * (2 * (4 * H + 4) / s) :=
          mul_le_mul_of_nonneg_left hlogj hj0.le
      _ ≤ 11 * H := by rw [mul_div_assoc', div_le_iff₀ hs0]; nlinarith
  have hpi : Real.log (2 * Real.pi * j) ≤ 3 * Real.log L := by
    calc _ ≤ Real.log (L ^ 3) := by
          refine Real.log_le_log (by positivity) ?_
          have := Real.pi_lt_four
          calc 2 * Real.pi * j ≤ 8 * L ^ 2 := by nlinarith [Real.pi_pos]
            _ ≤ L ^ 3 := by nlinarith [sq_nonneg L]
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  have hpi0 : 0 ≤ Real.log (2 * Real.pi * j) := by
    refine Real.log_nonneg ?_
    have := Real.pi_gt_three
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj1'
    nlinarith
  have he1 : (j : ℝ) ^ 2 / n + 1 / j ≤ 2 := by
    have h1 : (j : ℝ) ^ 2 / n ≤ 1 := by rw [div_le_one hn]; nlinarith [sq_nonneg (j : ℝ)]
    have h2 : (1 : ℝ) / j ≤ 1 := by
      rw [div_le_one hj0]; exact_mod_cast hj1'
    linarith
  have hlL := S.logL_ge
  have key : (j : ℝ) * (Real.log ((n : ℝ) / j) + 1 - 1 / H * ((j : ℝ) - 1) / 2)
      = (j : ℝ) / (2 * H) * (s + 2 * H + 1 - j) - j * Real.log ((j : ℝ) / s) := by
    rw [hlogn]; field_simp; ring
  rw [key] at hmu
  obtain ⟨m1, m2⟩ := abs_le.mp hmu
  obtain ⟨l1, l2⟩ := abs_le.mp hlog2
  rw [abs_le]; constructor <;> linarith

theorem ratio_mu (S : SZ n k p) {j : ℕ} (hj : 1 ≤ j) (hjn : 2 * j ≤ n) :
    v3Mu n p (j - 1) = v3Mu n p j * (((j : ℝ) / ((n : ℝ) - j + 1))
      * ((n / v3S0 n p) ^ 2 * Real.exp (((j : ℝ) - 1 - v3S0 n p) / v3H p))) := by
  have hmu : 0 < v3Mu n p j := by
    unfold v3Mu
    have : 0 < n.choose j := Nat.choose_pos (by omega)
    have : 0 < 1 - p := by linarith [S.hp1]
    positivity
  have h := v3Mu_pred_div_v3Mu (n := n) hj (by omega) S.hp1
  rw [div_eq_iff hmu.ne'] at h
  rw [h, mul_comm]
  congr 1
  have e1 : ((n - j + 1 : ℕ) : ℝ) = (n : ℝ) - j + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1]
  congr 1
  have e2 : ((n : ℝ) / v3S0 n p) ^ 2 = Real.exp (v3S0 n p / v3H p) := by
    have hpos : 0 < (n : ℝ) / v3S0 n p := div_pos S.n_pos S.s0_pos
    rw [← Real.exp_log hpos, S.log_ns0, ← Real.exp_natCast_mul]
    congr 1; have := S.H_pos.ne'; push_cast; field_simp
  rw [e2, ← Real.exp_add, S.q_eq]
  congr 1
  push_cast [Nat.cast_sub hj]
  have := S.H_pos.ne'
  field_simp; ring

theorem mu_pos (S : SZ n k p) {j : ℕ} (hj : j ≤ n) : 0 < v3Mu n p j := by
  unfold v3Mu
  have : 0 < n.choose j := Nat.choose_pos hj
  have : 0 < 1 - p := by linarith [S.hp1]
  positivity

theorem s0_sq_le (S : SZ n k p) : 10 ^ 30 * v3S0 n p ^ 2 ≤ n := by
  have h1 := S.s0_bounds.2
  have h2 := S.HL
  have h3 := S.hL
  have h4 := S.Lpow_n (i := 5) (by norm_num)
  have hs := S.s0_pos
  have hH := S.H_pos
  have hL := S.L_pos
  have h5 : v3S0 n p ≤ v3L n ^ 2 := by nlinarith
  calc 10 ^ 30 * v3S0 n p ^ 2 ≤ v3L n * (v3L n ^ 2) ^ 2 := by
        refine mul_le_mul (by linarith) (pow_le_pow_left₀ hs.le h5 2) (by positivity) hL.le
    _ = v3L n ^ 5 := by ring
    _ ≤ _ := h4

/-- Beyond `s₀` the means decrease. -/
theorem mu_step (S : SZ n k p) {j : ℕ} (hj : v3S0 n p + 1 ≤ (j : ℝ)) (hjn : j ≤ n) :
    v3Mu n p j ≤ v3Mu n p (j - 1) := by
  have hs := S.s0_pos
  have hj1 : 1 ≤ j := by exact_mod_cast (show (1 : ℝ) ≤ j by linarith)
  have hmu := S.mu_pos hjn
  have h := v3Mu_pred_div_v3Mu (n := n) hj1 hjn S.hp1
  rw [div_eq_iff hmu.ne'] at h
  rw [h]
  refine le_mul_of_one_le_left hmu.le ?_
  have hden : (0 : ℝ) < ((n - j + 1 : ℕ) : ℝ) := by positivity
  have hdn : ((n - j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n - j + 1 ≤ n by omega)
  have e2 : (n : ℝ) / v3S0 n p ≤ Real.exp (v3q p * ((j - 1 : ℕ) : ℝ)) := by
    have hpos : 0 < (n : ℝ) / v3S0 n p := div_pos S.n_pos hs
    rw [← Real.log_le_iff_le_exp hpos, S.log_ns0, S.q_eq, Nat.cast_sub hj1]
    have hH := S.H_pos
    rw [div_le_iff₀ (by positivity)]
    push_cast
    field_simp
    linarith
  calc (1 : ℝ) = v3S0 n p / n * (n / v3S0 n p) := by field_simp [S.n_pos.ne', hs.ne']
    _ ≤ (j : ℝ) / ((n - j + 1 : ℕ) : ℝ) * Real.exp (v3q p * ((j - 1 : ℕ) : ℝ)) := by
        refine mul_le_mul ?_ e2 (div_pos S.n_pos hs).le (by positivity)
        exact div_le_div₀ (by positivity) (by linarith) hden hdn

theorem mu_anti (S : SZ n k p) {i j : ℕ} (hi : v3S0 n p ≤ (i : ℝ)) (hij : i ≤ j) (hjn : j ≤ n) :
    v3Mu n p j ≤ v3Mu n p i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h1 := S.mu_step (j := j + 1) (by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      push_cast; linarith) hjn
    exact h1.trans (ih (by omega))

/-- (137): the largest label size is `s₀ + 2H + (0, 1) ± 10⁻⁴`. -/
theorem aCut_loc (S : SZ n k p) :
    v3S0 n p + 2 * v3H p - 1 / 10 ^ 4 ≤ (v3ACut n p : ℝ) ∧
    (v3ACut n p : ℝ) ≤ v3S0 n p + 2 * v3H p + 1 + 1 / 10 ^ 4 ∧
    1 / Real.log (v3L n) ≤ v3Mu n p (v3ACut n p) ∧ v3ACut n p ≤ n := by
  have hH := S.hH
  have hH0 := S.H_pos
  have hL := S.hL
  have hL0 := S.L_pos
  have hHL := S.HL
  have hs := S.s0_pos
  have hsge := S.s0_ge
  have hlogL := S.logL
  have hlogL1 := S.logL_ge
  have hssq := S.s0_sq_le
  have hs100 : 100 * v3H p ≤ v3S0 n p := by nlinarith
  have hsn : v3S0 n p + 4 * v3H p + 4 ≤ n := by nlinarith
  set A := (Finset.range (n + 1)).filter
    (fun j => 1 / Real.log (Real.log (n : ℝ)) ≤ v3Mu n p j) with hA
  have ha : v3ACut n p = A.sup id := rfl
  have hinv : 1 / Real.log (v3L n) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  -- a good size below the root
  have hfl0 : 0 ≤ v3S0 n p + 2 * v3H p + 1 - 1 / 10 ^ 4 := by linarith
  set i := ⌊v3S0 n p + 2 * v3H p + 1 - 1 / 10 ^ 4⌋₊ with hi
  have hi1 := Nat.floor_le hfl0
  have hi2 := Nat.lt_floor_add_one (v3S0 n p + 2 * v3H p + 1 - 1 / 10 ^ 4)
  rw [← hi] at hi1 hi2
  have hin : i ≤ n := by exact_mod_cast (show (i : ℝ) ≤ n by linarith)
  have hslope : ∀ j : ℕ, v3S0 n p ≤ j → 9 / 10 * v3L n ≤ (j : ℝ) / (2 * v3H p) := fun j hj => by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hmui : 1 ≤ v3Mu n p i := by
    have h1 := (abs_le.mp (S.logMu (j := i) (by rw [abs_le]; constructor <;> linarith))).1
    have h2 := hslope i (by linarith)
    have h3 : 9 / 10 * v3L n * (1 / 10 ^ 4)
        ≤ (i : ℝ) / (2 * v3H p) * (v3S0 n p + 2 * v3H p + 1 - i) :=
      mul_le_mul h2 (by linarith) (by norm_num) (by positivity)
    have h4 : 0 ≤ Real.log (v3Mu n p i) := by linarith
    by_contra hc
    rw [not_le] at hc
    exact absurd (Real.log_neg (S.mu_pos hin) hc) (not_lt.mpr h4)
  have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hinv.trans hmui⟩
  have hia : i ≤ v3ACut n p := by rw [ha]; exact Finset.le_sup (f := id) hiA
  have haA : v3ACut n p ∈ A := by
    obtain ⟨m, hm, hm2⟩ := Finset.exists_mem_eq_sup A ⟨i, hiA⟩ id
    rw [ha, hm2]; exact hm
  obtain ⟨har, hamu⟩ := Finset.mem_filter.mp haA
  have han : v3ACut n p ≤ n := by have := Finset.mem_range.mp har; omega
  have hia' : (i : ℝ) ≤ v3ACut n p := by exact_mod_cast hia
  refine ⟨by linarith, ?_, hamu, han⟩
  by_contra hc
  rw [not_le] at hc
  set m := ⌈v3S0 n p + 2 * v3H p + 1 + 1 / 10 ^ 4⌉₊ with hm
  have hm1 := Nat.le_ceil (v3S0 n p + 2 * v3H p + 1 + 1 / 10 ^ 4)
  have hm2 := Nat.ceil_lt_add_one (show 0 ≤ v3S0 n p + 2 * v3H p + 1 + 1 / 10 ^ 4 by linarith)
  rw [← hm] at hm1 hm2
  have hma : m ≤ v3ACut n p := Nat.ceil_le.mpr hc.le
  have h1 := (abs_le.mp (S.logMu (j := m) (by rw [abs_le]; constructor <;> linarith))).2
  have h2 := hslope m (by linarith)
  have h3 : (m : ℝ) / (2 * v3H p) * (v3S0 n p + 2 * v3H p + 1 - m) ≤ -(9 / 10 * v3L n * (1 / 10 ^ 4)) := by
    have := mul_le_mul h2 (show 1 / 10 ^ 4 ≤ (m : ℝ) - (v3S0 n p + 2 * v3H p + 1) by linarith)
      (by norm_num) (by positivity)
    linarith
  have h4 : v3Mu n p (v3ACut n p) ≤ v3Mu n p m := S.mu_anti (by linarith) hma han
  have h5 := hamu.trans h4
  have h0 : 0 < 1 / Real.log (Real.log (n : ℝ)) :=
    one_div_pos.mpr (show 0 < Real.log (v3L n) by linarith)
  have h6 := Real.log_le_log h0 h5
  rw [one_div, Real.log_inv] at h6
  change -Real.log (Real.log (v3L n)) ≤ _ at h6
  have h7 : Real.log (Real.log (v3L n)) ≤ Real.log (v3L n) - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  linarith

/-! ### Part 3: Class sizes, labels and the cap -/

theorem L_sqrt (S : SZ n k p) : 10 ^ 30 ≤ Real.sqrt (v3L n) := by
  refine Real.le_sqrt_of_sq_le ?_
  have := S.hL; norm_num at this ⊢; linarith

theorem band' (S : SZ n k p) : |(n : ℝ) / k - v3S0 n p| ≤ 1 / 10 ^ 30 :=
  S.band.trans (one_div_le_one_div_of_le (by norm_num) S.L_sqrt)

theorem k_pos (S : SZ n k p) : (0 : ℝ) < k := by exact_mod_cast S.hk

theorem s0_big (S : SZ n k p) : 10 ^ 60 ≤ v3S0 n p := by
  have := S.s0_ge; have := S.hL; have := S.hH; nlinarith

theorem s0_bigH (S : SZ n k p) : 10 ^ 60 * v3H p ≤ v3S0 n p := by
  have := S.s0_ge; have := S.hL; have := S.hH; nlinarith

/-- The mean class size `s = n / k`. -/
theorem s_bounds (S : SZ n k p) :
    v3S0 n p - 1 / 10 ^ 30 ≤ (n : ℝ) / k ∧ (n : ℝ) / k ≤ v3S0 n p + 1 / 10 ^ 30 := by
  obtain ⟨h1, h2⟩ := abs_le.mp S.band'
  constructor <;> linarith

/-- `k` is of order `n / s₀`. -/
theorem k_ge (S : SZ n k p) : 10 ^ 25 * v3S0 n p ≤ k := by
  have h1 := S.s_bounds.2
  have hk := S.k_pos
  have hs := S.s0_big
  have hsq := S.s0_sq_le
  rw [div_le_iff₀ hk] at h1
  have h2 : (n : ℝ) ≤ k * (2 * v3S0 n p) := by nlinarith
  have h3 : 0 < v3S0 n p := S.s0_pos
  by_contra hc
  rw [not_le] at hc
  nlinarith

theorem a_nat (S : SZ n k p) : 10 ≤ v3ACut n p := by
  have h1 := S.aCut_loc.1
  have h2 := S.s0_big
  have h3 := S.hH
  have : (10 : ℝ) ≤ v3ACut n p := by linarith
  exact_mod_cast this

theorem cap_cast (S : SZ n k p) : (cap n p : ℝ) = v3ACut n p - 3 := by
  unfold cap; have := S.a_nat; rw [Nat.cast_sub (by omega)]; norm_num

/-- Sizes of labels relative to `s₀`. -/
theorem label_loc (S : SZ n k p) {W : Finset (Fin n)} (hW : W ∈ labels n (v3ACut n p)) :
    v3S0 n p + 2 * v3H p - 2 - 1 / 10 ^ 4 ≤ (W.card : ℝ) ∧
    (W.card : ℝ) ≤ v3S0 n p + 2 * v3H p + 1 + 1 / 10 ^ 4 := by
  obtain ⟨h1, h2, -, -⟩ := S.aCut_loc
  have ha := S.a_nat
  rcases mem_labels.mp hW with h | h | h <;> rw [h]
  · constructor <;> linarith
  · rw [Nat.cast_sub (by omega)]; push_cast; constructor <;> linarith
  · rw [Nat.cast_sub (by omega)]; push_cast; constructor <;> linarith

theorem card_verts {M : Finset (Finset (Fin n))}
    (hM : (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    (matchingVerts M).card = ∑ W ∈ M, W.card := by
  unfold matchingVerts
  rw [Finset.card_biUnion fun x hx y hy hxy => hM hx hy hxy]
  rfl

theorem mStar_le (S : SZ n k p) : (mStar n p : ℝ) ≤ n / (v3S0 n p * v3H p ^ 4) := by
  unfold mStar
  exact Nat.floor_le (by have := S.s0_pos; have := S.H_pos; positivity)

/-- The proportion of labels: `t ≤ m_* + 1` labels satisfy `t ≤ 1.0001 k / H⁴`. -/
theorem frac_labels (S : SZ n k p) {t : ℕ} (ht : t ≤ mStar n p + 1) :
    (t : ℝ) * v3H p ^ 4 ≤ (10001 / 10000) * k := by
  have h1 := S.mStar_le
  have hH := S.hH
  have hH0 := S.H_pos
  have hs := S.s0_pos
  have hsb := S.s0_big
  have hk := S.k_pos
  have hkg := S.k_ge
  have hH4 : 10 ^ 60 * v3H p ^ 4 ≤ v3L n := S.Hpow (by norm_num)
  have ht' : (t : ℝ) ≤ mStar n p + 1 := by exact_mod_cast ht
  have h2 : (n : ℝ) / (v3S0 n p * v3H p ^ 4) * v3H p ^ 4 = n / v3S0 n p := by
    have := (pow_pos hH0 4).ne'; field_simp
  have h3 : (n : ℝ) / v3S0 n p ≤ (100001 / 100000) * k := by
    rw [div_le_iff₀ hs]
    have h4 := S.s_bounds.2
    rw [div_le_iff₀ hk] at h4
    nlinarith
  have h5 : v3H p ^ 4 ≤ k / 10 ^ 5 := by
    have h6 := S.s0_ge
    have h7 := S.L_pos
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hp4 : 0 < v3H p ^ 4 := by positivity
  calc (t : ℝ) * v3H p ^ 4 ≤ (n / (v3S0 n p * v3H p ^ 4) + 1) * v3H p ^ 4 := by gcongr; linarith
    _ = n / v3S0 n p + v3H p ^ 4 := by rw [add_mul, h2, one_mul]
    _ ≤ _ := by linarith

/-- The mean residual class size, in natural-number form. -/
structure MFacts (n k : ℕ) (p : ℝ) (M : Finset (Finset (Fin n))) : Prop where
  /-- all subtractions are exact -/
  vle : (matchingVerts M).card ≤ n
  tle : M.card + 2 ≤ k
  hv : 2 * v3ACut n p < n - (matchingVerts M).card
  jge : 998 / 1000 * (k : ℝ) ≤ ((k - M.card : ℕ) : ℝ)
  lo : (n : ℝ) / k - 11 / 1000 ≤ ((n - (matchingVerts M).card : ℕ) : ℝ) / ((k - M.card : ℕ) : ℝ)
  hi : ((n - (matchingVerts M).card : ℕ) : ℝ) / ((k - M.card : ℕ) : ℝ) ≤ (n : ℝ) / k

/-- (138) together with the room needed for all natural-number subtractions. -/
theorem mfacts (S : SZ n k p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p))) : MFacts n k p M := by
  obtain ⟨hMΛ, hMd, hMc⟩ := mem_matchingsIn_iff.mp hM
  have hfr := S.frac_labels hMc
  have hk := S.k_pos
  have hH := S.hH
  have hH0 := S.H_pos
  have hs := S.s0_pos
  have hsb := S.s0_big
  have hsH := S.s0_bigH
  have hkg := S.k_ge
  obtain ⟨hs1, hs2⟩ := S.s_bounds
  have hcard := card_verts hMd
  set t : ℝ := (M.card : ℝ) with ht
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  set V : ℝ := ((matchingVerts M).card : ℝ) with hV
  have hVlo : t * (v3S0 n p + 2 * v3H p - 2 - 1 / 10 ^ 4) ≤ V := by
    rw [hV, hcard, ht]; push_cast
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun W hW => (S.label_loc (hMΛ hW)).1
  have hVhi : V ≤ t * (v3S0 n p + 2 * v3H p + 1 + 1 / 10 ^ 4) := by
    rw [hV, hcard, ht]; push_cast
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun W hW => (S.label_loc (hMΛ hW)).2
  have hH3 : 216 ≤ v3H p ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hH 3]
  -- `t H ≤ 1.0001 k / 216`
  have htH : t * v3H p ≤ 10001 / 2160000 * k := by
    have h1 : t * v3H p * 216 ≤ t * v3H p * v3H p ^ 3 :=
      mul_le_mul_of_nonneg_left hH3 (by positivity)
    have h2 : t * v3H p * v3H p ^ 3 = t * v3H p ^ 4 := by ring
    linarith
  have ht6 : 6 * t ≤ 10001 / 2160000 * k := by nlinarith
  have hn : (n : ℝ) = (n : ℝ) / k * k := by field_simp
  set s := (n : ℝ) / k with hsdef
  have hsk : v3S0 n p * k ≤ (n : ℝ) + k / 10 ^ 30 := by rw [hn]; nlinarith
  have htk : t ≤ k / 1000 := by linarith
  have hVn : V ≤ n / 100 := by
    have h1 : V ≤ t * (2 * v3S0 n p) := hVhi.trans (mul_le_mul_of_nonneg_left (by linarith) ht0)
    nlinarith
  have hnbig : 10 ^ 30 * v3S0 n p ≤ n := by have := S.s0_sq_le; nlinarith
  have hVnat : (matchingVerts M).card ≤ n := by
    have : V ≤ n := by linarith [S.n_pos]
    rw [hV] at this; exact_mod_cast this
  have htnat : M.card + 2 ≤ k := by
    have : t + 2 ≤ k := by linarith
    rw [ht] at this; exact_mod_cast this
  have ev : ((n - (matchingVerts M).card : ℕ) : ℝ) = n - V := by rw [Nat.cast_sub hVnat]
  have ej : ((k - M.card : ℕ) : ℝ) = k - t := by rw [Nat.cast_sub (by omega)]
  have hj0 : 0 < (k : ℝ) - t := by linarith
  refine ⟨hVnat, htnat, ?_, ?_, ?_, ?_⟩
  · have ha := S.aCut_loc.2.1
    have : (2 : ℝ) * v3ACut n p < ((n - (matchingVerts M).card : ℕ) : ℝ) := by rw [ev]; linarith
    exact_mod_cast this
  · rw [ej]; linarith
  · rw [ev, ej, le_div_iff₀ hj0]
    -- `V - t s ≤ 0.011 (k - t)`
    have h1 : V - t * s ≤ t * (2 * v3H p + 1 + 2 / 10 ^ 4) := by
      have : t * (v3S0 n p + 2 * v3H p + 1 + 1 / 10 ^ 4 - s) ≤ t * (2 * v3H p + 1 + 2 / 10 ^ 4) :=
        mul_le_mul_of_nonneg_left (by linarith) ht0
      nlinarith
    have h2 : t * (2 * v3H p + 1 + 2 / 10 ^ 4) ≤ 11 / 1000 * (k - t) := by
      nlinarith
    have h3 : (s - 11 / 1000) * (k - t) = n - t * s - 11 / 1000 * (k - t) := by
      linear_combination -hn
    linarith
  · rw [ev, ej, div_le_iff₀ hj0]
    have h1 : t * s ≤ V := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ ht0) hVlo
      linarith
    have h3 : s * (k - t) = n - t * s := by linear_combination -hn
    linarith

end SZ

end ChiGnpE2E.Corr
