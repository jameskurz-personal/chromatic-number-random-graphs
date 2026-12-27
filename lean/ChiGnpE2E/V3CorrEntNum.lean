module

public import ChiGnpE2E.V3CorrCellNum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# The Entropy Inequality for Large Cells (`V3CorrEntNum`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The numerical part of case (iv) in Lemma 15.3 of Paper 13 v4. If large cells cover the fraction `y` of the
vertices, the falling factorial saves `-(1 - y) log(1 - y) / y` per vertex, and the class sizes above the
mean cost at most `log(C_τ / y) / (2 H τ)` by Jensen's inequality with parameter `τ`. The saving wins for
`1 / (8 H) ≤ y ≤ 0.901`, with `τ = 1` for `y ≤ 1/2` and `τ = 1/2` above (`ent_num`).

The paper bounds the range `y > 1/4` by the first moment of the deviation. Here Jensen's inequality is used
in the whole range, applied only to the cells of size at least `s₀`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

/-- `-(1 - y) log (1 - y)` lies above its chord from `0` to `b`. -/
theorem chord {b y : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hy0 : 0 ≤ y) (hyb : y ≤ b) :
    (1 - y) * Real.log (1 - y) ≤ y / b * ((1 - b) * Real.log (1 - b)) := by
  have h := Real.concaveOn_negMulLog.2 (show (1 : ℝ) ∈ Set.Ici 0 by simp)
    (show (1 - b : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (by linarith))
    (show 0 ≤ 1 - y / b by rw [sub_nonneg, div_le_one hb0]; exact hyb) (show 0 ≤ y / b by positivity) (by ring)
  have e : (1 - y / b) • (1 : ℝ) + (y / b) • (1 - b) = 1 - y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at h
  simp only [smul_eq_mul, Real.negMulLog, Real.log_one, mul_zero, zero_add, neg_mul] at h
  linarith

theorem log_lower {x c : ℝ} (hx : 0 < x) (h : Real.exp c ≤ x) : c ≤ Real.log x :=
  (Real.le_log_iff_exp_le hx).mpr h

theorem exp_hund (m : ℕ) : Real.exp ((m : ℝ) / 100) ≤ (100 / 99) ^ m := by
  have h1 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 100) (by norm_num) (by norm_num)
  have e : (m : ℝ) / 100 = m * (1 / 100) := by ring
  rw [e, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (h1.trans (by norm_num)) m

theorem log_num₁ : (115 / 100 : ℝ) ≤ Real.log (1 / (3 / 10)) :=
  log_lower (by norm_num) ((exp_hund 115).trans (by norm_num))

theorem log_num₂ : (180 / 100 : ℝ) ≤ Real.log (1 / (15 / 100)) :=
  log_lower (by norm_num) ((exp_hund 180).trans (by norm_num))

theorem log_num₃ : (220 / 100 : ℝ) ≤ Real.log (1 / (99 / 1000)) :=
  log_lower (by norm_num) ((exp_hund 220).trans (by norm_num))

theorem log_upper {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c) (h : x ≤ 1 + c + c ^ 2 / 2) : Real.log x ≤ c :=
  (Real.log_le_iff_le_exp hx).mpr (h.trans (Real.quadratic_le_exp_of_nonneg hc))

/-- Upper bound for the logarithm of the moment constant, `τ = 1`. -/
theorem mom_one {H : ℝ} (hH : 6 ≤ H) :
    Real.log (1 + 105 / 100 * Real.exp (H * 1 ^ 2 / 2)) ≤ H / 2 + 1 / 10 := by
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h1 : (20 : ℝ) ≤ Real.exp (H / 2) := by
    have h2 : Real.exp 3 ≤ Real.exp (H / 2) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    have h4 := Real.exp_one_gt_d9
    have h5 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr
    have : (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
    linarith
  have h6 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 10 by norm_num)
  have e : H * 1 ^ 2 / 2 = H / 2 := by ring
  rw [e]
  nlinarith

/-- Upper bound for the logarithm of the moment constant, `τ = 1/2`. -/
theorem mom_half {H : ℝ} (hH : 6 ≤ H) :
    Real.log (1 + 105 / 100 * Real.exp (H * (1 / 2) ^ 2 / 2)) ≤ H / 8 + 44 / 100 := by
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h1 : (2115 / 1000 : ℝ) ≤ Real.exp (H / 8) := by
    have h2 : Real.exp (3 / 4) ≤ Real.exp (H / 8) := Real.exp_le_exp.mpr (by linarith)
    have h3 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h3
    linarith
  have h6 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 44 / 100 by norm_num)
  have e : H * (1 / 2) ^ 2 / 2 = H / 8 := by ring
  rw [e]
  nlinarith

/-- **The entropy inequality.** -/
theorem ent_num {H y : ℝ} (hH : 6 ≤ H) (hy0 : 1 / (8 * H) ≤ y) (hy1 : y ≤ 901 / 1000) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = 1 / 2) ∧
      y * ((1 + 1 / 10 ^ 6) / (2 * H * τ) * (Real.log (1 + 105 / 100 * Real.exp (H * τ ^ 2 / 2))
        + Real.log (1 / y) + 6 / 10 ^ 4) + 83 / 10 ^ 4) + (1 - y) * Real.log (1 - y) ≤ 0 := by
  have hH0 : 0 < H := by linarith
  have hy : 0 < y := lt_of_lt_of_le (by positivity) hy0
  have hinv : ∀ c : ℝ, 0 ≤ c → c / H ≤ c / 6 := fun c hc => div_le_div_of_nonneg_left hc (by norm_num) hH
  have hlogneg : ∀ b : ℝ, Real.log b = -Real.log (1 / b) := fun b => by rw [one_div, Real.log_inv, neg_neg]
  rcases le_or_gt y (1 / 2) with h1 | h1
  · refine ⟨1, Or.inl rfl, ?_⟩
    have m1 := mom_one hH
    have l1 : Real.log (1 / y) ≤ H / 6 + 291 / 100 := by
      have h2 : 1 / y ≤ 8 * H := by
        rw [div_le_iff₀ hy]
        rw [div_le_iff₀ (by positivity)] at hy0; linarith
      refine (Real.log_le_log (by positivity) h2).trans ?_
      have e : 8 * H = 48 * (H / 6) := by ring
      rw [e, Real.log_mul (by norm_num) (by positivity)]
      have h3 := Real.log_le_sub_one_of_pos (show 0 < H / 6 by positivity)
      have h4 : Real.log 48 ≤ 391 / 100 := by
        have e2 : (48 : ℝ) = 2 ^ 6 * (3 / 4) := by norm_num
        rw [e2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        have h5 := Real.log_two_lt_d9
        have h6 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
        push_cast; linarith
      linarith
    have c1 := chord (b := 1 / 2) (by norm_num) (by norm_num) hy.le h1
    have e1 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [e1, hlogneg (1 / 2)] at c1
    norm_num at c1
    have l2 := Real.log_two_gt_d9
    set X := Real.log (1 + 105 / 100 * Real.exp (H * 1 ^ 2 / 2)) + Real.log (1 / y) + 6 / 10 ^ 4 with hX
    have hX1 : X ≤ 2 / 3 * H + 3 + 11 / 10 ^ 3 := by rw [hX]; linarith
    have key : (1 + 1 / 10 ^ 6) / (2 * H * 1) * X ≤ 6 / 10 := by
      rw [mul_one, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have key2 := mul_le_mul_of_nonneg_left key hy.le
    have key3 := mul_le_mul_of_nonneg_left l2.le hy.le
    nlinarith
  · refine ⟨1 / 2, Or.inr rfl, ?_⟩
    have m1 := mom_half hH
    set X := Real.log (1 + 105 / 100 * Real.exp (H * (1 / 2) ^ 2 / 2)) + Real.log (1 / y) + 6 / 10 ^ 4 with hX
    have key : ∀ c : ℝ, 0 ≤ c → Real.log (1 / y) ≤ c →
        (1 + 1 / 10 ^ 6) / (2 * H * (1 / 2)) * X ≤ 1 / 8 + (4407 / 10 ^ 4 + c) / 6 + 1 / 10 ^ 4 := by
      intro c hc0 hc
      have e2 : 2 * H * (1 / 2) = H := by ring
      rw [e2, div_mul_eq_mul_div, div_le_iff₀ hH0]
      have hX1 : X ≤ H / 8 + 4406 / 10 ^ 4 + c := by rw [hX]; linarith
      have hc1 : (4407 / 10 ^ 4 + c) ≤ (4407 / 10 ^ 4 + c) / 6 * H := by nlinarith
      have hc3 : Real.log (1 / y) ≤ 8 / 10 := by
        refine log_upper (by positivity) (by norm_num) ?_
        have : 1 / y ≤ 2 := by rw [div_le_iff₀ hy]; linarith
        exact this.trans (by norm_num)
      have hX2 : X ≤ H / 8 + 125 / 100 := by rw [hX]; linarith
      nlinarith
    have fin : ∀ b g c : ℝ, 0 < b → b < 1 → y ≤ b → 0 ≤ c → Real.log (1 / y) ≤ c → g ≤ Real.log (1 / (1 - b)) →
        1 / 8 + (4407 / 10 ^ 4 + c) / 6 + 1 / 10 ^ 4 + 83 / 10 ^ 4 ≤ (1 - b) * g / b →
        y * ((1 + 1 / 10 ^ 6) / (2 * H * (1 / 2)) * X + 83 / 10 ^ 4) + (1 - y) * Real.log (1 - y) ≤ 0 := by
      intro b g c hb0 hb1 hyb hc0 hc hg hnum
      have c1 := chord hb0 hb1 hy.le hyb
      rw [hlogneg (1 - b)] at c1
      have c2 : (1 - b) * g / b ≤ (1 - b) * Real.log (1 / (1 - b)) / b :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by linarith)) hb0.le
      have c3 := mul_le_mul_of_nonneg_left (show (1 + 1 / 10 ^ 6) / (2 * H * (1 / 2)) * X + 83 / 10 ^ 4
        ≤ (1 - b) * Real.log (1 / (1 - b)) / b by linarith [key c hc0 hc]) hy.le
      have c4 : y / b * ((1 - b) * -Real.log (1 / (1 - b))) = -(y * ((1 - b) * Real.log (1 / (1 - b)) / b)) := by
        ring
      linarith
    rcases le_or_gt y (7 / 10) with h2 | h2
    · refine fin (7 / 10) (115 / 100) (8 / 10) (by norm_num) (by norm_num) h2 (by norm_num) ?_ ?_ (by norm_num)
      · refine log_upper (by positivity) (by norm_num) ?_
        have : 1 / y ≤ 2 := by rw [div_le_iff₀ hy]; linarith
        exact this.trans (by norm_num)
      · have := log_num₁; norm_num at this ⊢; exact this
    · rcases le_or_gt y (85 / 100) with h3 | h3
      · refine fin (85 / 100) (180 / 100) (37 / 100) (by norm_num) (by norm_num) h3 (by norm_num) ?_ ?_ (by norm_num)
        · refine log_upper (by positivity) (by norm_num) ?_
          have : 1 / y ≤ 10 / 7 := by rw [div_le_iff₀ hy]; linarith
          exact this.trans (by norm_num)
        · have := log_num₂; norm_num at this ⊢; exact this
      · refine fin (901 / 1000) (220 / 100) (165 / 1000) (by norm_num) (by norm_num) hy1 (by norm_num) ?_ ?_
          (by norm_num)
        · refine log_upper (by positivity) (by norm_num) ?_
          have : 1 / y ≤ 100 / 85 := by rw [div_le_iff₀ hy]; linarith
          exact this.trans (by norm_num)
        · have := log_num₃; norm_num at this ⊢; exact this

end ChiGnpE2E.Corr
