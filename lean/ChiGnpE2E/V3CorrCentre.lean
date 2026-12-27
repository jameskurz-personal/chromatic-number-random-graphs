module

public import ChiGnpE2E.V3CorrStir
import Mathlib.Tactic

/-!
# The Centre `z_n` (`V3CorrCentre`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The last claim of Lemma 13.3 of Paper 13 v4: the interpolated mean of `𝔉_k` has exactly one zero in the
band `|n/z - s₀| ≤ K₀ log L / L`, for every `K₀ ≥ 3000` and all large `n` (`centre_spec`). So `center` of
`V3CorrDefs` is the paper's `z_n`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Interpolation -/

theorem v3Pwl_le_succ {f : ℕ → ℝ} {z : ℝ} (hz : 0 ≤ z) (h : f ⌊z⌋₊ < f (⌊z⌋₊ + 1)) :
    f ⌊z⌋₊ ≤ v3Pwl f z ∧ v3Pwl f z < f (⌊z⌋₊ + 1) := by
  have h1 : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz
  have h2 : z < ⌊z⌋₊ + 1 := Nat.lt_floor_add_one z
  unfold v3Pwl
  simp only
  constructor <;> nlinarith

/-- The interpolation of a sequence that increases on a range is strictly increasing there. -/
theorem v3Pwl_strict {f : ℕ → ℝ} {y z : ℝ} (hy : 0 ≤ y) (hyz : y < z)
    (h : ∀ k, ⌊y⌋₊ ≤ k → k ≤ ⌊z⌋₊ → f k < f (k + 1)) : v3Pwl f y < v3Pwl f z := by
  have hz : 0 ≤ z := hy.trans hyz.le
  have hfl : ⌊y⌋₊ ≤ ⌊z⌋₊ := Nat.floor_le_floor hyz.le
  rcases hfl.eq_or_lt with he | hlt
  · have h1 := h ⌊z⌋₊ hfl le_rfl
    unfold v3Pwl
    simp only
    rw [he]
    nlinarith
  · have h1 := (v3Pwl_le_succ hy (h _ le_rfl hfl)).2
    have h2 := (v3Pwl_le_succ hz (h _ hfl le_rfl)).1
    have h3 : ∀ m, ⌊y⌋₊ + 1 ≤ m → m ≤ ⌊z⌋₊ → f (⌊y⌋₊ + 1) ≤ f m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ m hm ih => exact fun h4 => (ih (by omega)).trans (h m (by omega) (by omega)).le
    exact (h1.trans_le (h3 _ hlt le_rfl)).trans_le h2

/-! ### Part 2: The range of `n` and `p` -/

/-- The part of `SZ` that does not involve `k`, with room for the band constant `K`. -/
structure RG (K : ℝ) (n : ℕ) (p : ℝ) : Prop where
  hp0 : 0 < p
  hp1 : p < 1
  hH : 6 ≤ v3H p
  hpow : v3H p ^ 100 ≤ v3L n
  hK0 : 1 ≤ K
  hK : K * Real.log (v3L n) / v3L n + 1 / v3L n ≤ 1 / Real.sqrt (v3L n)

namespace RG

variable {K : ℝ} {n : ℕ} {p : ℝ}

theorem hL (R : RG K n p) : 10 ^ 60 ≤ v3L n := by
  refine le_trans ?_ R.hpow
  calc (10 : ℝ) ^ 60 ≤ 6 ^ 100 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) R.hH _

theorem n_pos (R : RG K n p) : (0 : ℝ) < n := by
  have := R.hL
  by_contra h
  have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg n)
  unfold v3L at this
  rw [h0, Real.log_zero] at this
  norm_num at this

theorem exp_L (R : RG K n p) : Real.exp (v3L n) = n := Real.exp_log R.n_pos

theorem logL_pos (R : RG K n p) : 0 < Real.log (v3L n) := Real.log_pos (by linarith [R.hL])

theorem H_le (R : RG K n p) : v3H p ≤ v3L n := by
  refine le_trans ?_ R.hpow
  have := R.hH
  calc v3H p = v3H p ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)

theorem s0 (R : RG K n p) : 2 ≤ v3S0 n p ∧ v3S0 n p ≤ 2 * v3L n ^ 2 := by
  have hL := R.hL
  have hH := R.hH
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by rw [← R.exp_L]; linarith [Real.add_one_le_exp (v3L n)]
    exact_mod_cast this
  obtain ⟨h1, -, h3⟩ := v3S0_spec hn2 R.hp0 R.hp1
  rw [Real.log_div R.n_pos.ne' h1.ne'] at h3
  change v3S0 n p = 2 * v3H p * (v3L n - Real.log (v3S0 n p)) at h3
  have h4 : 2 ≤ v3S0 n p := by
    by_contra h
    push Not at h
    have h5 : Real.log (v3S0 n p) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos h1]
    nlinarith
  refine ⟨h4, ?_⟩
  have h5 : 0 ≤ Real.log (v3S0 n p) := Real.log_nonneg (by linarith)
  have h6 := R.H_le
  have h7 : v3H p * (v3L n - Real.log (v3S0 n p)) ≤ v3L n * v3L n := by
    refine (mul_le_mul_of_nonneg_left (by linarith : v3L n - Real.log (v3S0 n p) ≤ v3L n)
      (by linarith)).trans ?_
    gcongr
  rw [h3]; nlinarith

theorem n_big (R : RG K n p) : 100 * v3L n ^ 5 ≤ n := by
  have hL := R.hL
  have h1 := Real.pow_div_factorial_le_exp (v3L n) (by linarith) 6
  rw [R.exp_L, div_le_iff₀ (by positivity)] at h1
  have h2 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h2] at h1
  have h3 : v3L n ^ 6 = v3L n * v3L n ^ 5 := by ring
  have h4 : 0 < v3L n ^ 5 := by positivity
  nlinarith

theorem band_le (R : RG K n p) : K * Real.log (v3L n) / v3L n ≤ 1 / 10 := by
  have hL := R.hL
  have h1 := R.hK
  have h2 : 0 < 1 / v3L n := by positivity
  have h3 : 1 / Real.sqrt (v3L n) ≤ 1 / 10 := by
    refine one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le (by linarith))
  linarith

/-- An integer next to a real point of the band satisfies `SZ`. -/
theorem sz_next (R : RG K n p) {z : ℝ} (hz : 0 < z)
    (hb : |(n : ℝ) / z - v3S0 n p| ≤ K * Real.log (v3L n) / v3L n) {k : ℕ}
    (hk1 : z - 1 ≤ k) (hk2 : (k : ℝ) ≤ z + 1) :
    |(n : ℝ) / k - (n : ℝ) / z| ≤ 1 / v3L n ∧ SZ n k p := by
  have hL := R.hL
  have hL0 : 0 < v3L n := by linarith
  have hn := R.n_pos
  have hnb := R.n_big
  obtain ⟨s1, s2⟩ := R.s0
  have hbl := R.band_le
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  set x := (n : ℝ) / z with hx
  have hx0 : 1 ≤ x := by linarith
  have hx1 : x ≤ 3 * v3L n ^ 2 := by nlinarith
  have hzx : z = n / x := by rw [hx]; field_simp
  have hzb : 30 * v3L n ^ 3 ≤ z := by
    rw [hzx, le_div_iff₀ (by linarith)]
    calc 30 * v3L n ^ 3 * x ≤ 30 * v3L n ^ 3 * (3 * v3L n ^ 2) := by gcongr
      _ = 90 * v3L n ^ 5 := by ring
      _ ≤ _ := by nlinarith [pow_pos hL0 5]
  have hL3 : 1 ≤ v3L n ^ 3 := one_le_pow₀ (by linarith)
  have hk0 : 15 * v3L n ^ 3 ≤ k := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have h1 : |(n : ℝ) / k - x| ≤ 1 / v3L n := by
    have e : (n : ℝ) / k - x = x * (z - k) / k := by rw [hx]; field_simp
    rw [e, abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos, abs_mul, abs_of_pos (by linarith : 0 < x)]
    have h2 : |z - k| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc x * |z - k| ≤ 3 * v3L n ^ 2 * 1 := by gcongr
      _ ≤ 1 / v3L n * (15 * v3L n ^ 3) := by
          have : 1 / v3L n * (15 * v3L n ^ 3) = 15 * v3L n ^ 2 := by field_simp
          rw [this]; nlinarith [sq_nonneg (v3L n)]
      _ ≤ _ := by gcongr
  refine ⟨h1, R.hp0, R.hp1, R.hH, R.hpow, ?_, ?_⟩
  · have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  · have h3 := abs_sub_le ((n : ℝ) / k) x (v3S0 n p)
    linarith [R.hK]

/-- `SZ` for every integer between two points of the band. -/
theorem sz_between (R : RG K n p) {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z)
    (hby : |(n : ℝ) / y - v3S0 n p| ≤ K * Real.log (v3L n) / v3L n)
    (hbz : |(n : ℝ) / z - v3S0 n p| ≤ K * Real.log (v3L n) / v3L n) {k : ℕ}
    (h1 : ⌊y⌋₊ ≤ k) (h2 : k ≤ ⌊z⌋₊ + 1) : SZ n k p := by
  have hz : 0 < z := hy.trans_le hyz
  have hf1 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have hf2 : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz.le
  have h1' : (⌊y⌋₊ : ℝ) ≤ k := by exact_mod_cast h1
  have h2' : (k : ℝ) ≤ ⌊z⌋₊ + 1 := by exact_mod_cast h2
  by_cases c1 : (k : ℝ) < y
  · exact (R.sz_next hy hby (by linarith) (by linarith)).2
  by_cases c2 : z < (k : ℝ)
  · exact (R.sz_next hz hbz (by linarith) (by linarith)).2
  push Not at c1 c2
  have hk : (0 : ℝ) < k := by linarith
  refine (R.sz_next hk ?_ (by linarith) (by linarith)).2
  have hn := R.n_pos
  have e1 : (n : ℝ) / k ≤ n / y := by gcongr
  have e2 : (n : ℝ) / z ≤ n / k := by gcongr
  rw [abs_le] at hby hbz ⊢
  constructor <;> linarith [hby.1, hby.2, hbz.1, hbz.2]

/-- The mean of `𝔉_k` increases in `k` between two points of the band. -/
theorem mean_strict (R : RG K n p) {y z : ℝ} (hy : 0 < y) (hyz : y < z)
    (hby : |(n : ℝ) / y - v3S0 n p| ≤ K * Real.log (v3L n) / v3L n)
    (hbz : |(n : ℝ) / z - v3S0 n p| ≤ K * Real.log (v3L n) / v3L n) :
    v3Pwl (fun k => gnpExp n p (F n k p)) y < v3Pwl (fun k => gnpExp n p (F n k p)) z := by
  refine v3Pwl_strict hy.le hyz fun k h1 h2 => ?_
  have S := R.sz_between hy hyz.le hby hbz h1 (by omega)
  have S' := R.sz_between hy hyz.le hby hbz (k := k + 1) (by omega) (by omega)
  have h3 := (abs_le.mp (S.mean_slope S').1).1
  have hL := R.hL
  have hD : 0 < v3D n p := by
    rw [S.D_eq]; have := S.s0_pos; have := S.H_pos; positivity
  have h4 : 11 / v3L n * v3D n p ≤ 1 / 2 * v3D n p := by
    refine mul_le_mul_of_nonneg_right ?_ hD.le
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- **The mean has a zero in the band** once `K ≥ 3000`. -/
theorem exists_zero (R : RG K n p) (hK : 3000 ≤ K) :
    ∃ z : ℝ, 0 < z ∧ |(n : ℝ) / z - v3S0 n p| ≤ K * Real.log (v3L n) / v3L n ∧
      v3Pwl (fun k => gnpExp n p (F n k p)) z = 0 := by
  have hL := R.hL
  have hL0 : 0 < v3L n := by linarith
  have hl := R.logL_pos
  have hn := R.n_pos
  obtain ⟨s1, s2⟩ := R.s0
  have hbl := R.band_le
  have hl1 : 1 ≤ Real.log (v3L n) := by
    rw [Real.le_log_iff_exp_le hL0]; linarith [Real.exp_one_lt_d9]
  set η := K * Real.log (v3L n) / v3L n with hη
  have hη1 : 2000 * Real.log (v3L n) / v3L n + 1 / v3L n ≤ η := by
    rw [hη, ← add_div]; gcongr; nlinarith
  have hinv : 0 < 1 / v3L n := by positivity
  have hη0 : 0 < η := by
    have : 0 < 2000 * Real.log (v3L n) / v3L n := by positivity
    linarith
  have hx1 : 0 < v3S0 n p + η := by linarith
  have hx2 : 0 < v3S0 n p - η := by linarith
  set y := (n : ℝ) / (v3S0 n p + η) with hy
  set z := (n : ℝ) / (v3S0 n p - η) with hz
  have hy0 : 0 < y := div_pos hn hx1
  have hz0 : 0 < z := div_pos hn hx2
  have ey : (n : ℝ) / y = v3S0 n p + η := by rw [hy]; field_simp
  have ez : (n : ℝ) / z = v3S0 n p - η := by rw [hz]; field_simp
  have hby : |(n : ℝ) / y - v3S0 n p| ≤ η := by
    rw [ey, add_sub_cancel_left, abs_of_pos hη0]
  have hbz : |(n : ℝ) / z - v3S0 n p| ≤ η := by
    rw [ez, sub_sub_cancel_left, abs_neg, abs_of_pos hη0]
  have hyz : y < z := by rw [hy, hz]; exact div_lt_div_of_pos_left hn hx2 (by linarith)
  -- the value at the lower end is negative
  have hfy := Nat.floor_le hy0.le
  have hfy' := Nat.lt_floor_add_one y
  have hfz := Nat.floor_le hz0.le
  have hfz' := Nat.lt_floor_add_one z
  obtain ⟨a1, A1⟩ := R.sz_next hy0 hby (k := ⌊y⌋₊) (by linarith) (by linarith)
  obtain ⟨a2, A2⟩ := R.sz_next hy0 hby (k := ⌊y⌋₊ + 1) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨b1, B1⟩ := R.sz_next hz0 hbz (k := ⌊z⌋₊) (by linarith) (by linarith)
  obtain ⟨b2, B2⟩ := R.sz_next hz0 hbz (k := ⌊z⌋₊ + 1) (by push_cast; linarith) (by push_cast; linarith)
  have v1 := A1.mean_neg (by have := (abs_le.mp a1).1; rw [ey] at this; linarith)
  have v2 := A2.mean_neg (by have := (abs_le.mp a2).1; rw [ey] at this; linarith)
  have w1 := B1.mean_pos (by have := (abs_le.mp b1).2; rw [ez] at this; linarith)
  have w2 := B2.mean_pos (by have := (abs_le.mp b2).2; rw [ez] at this; linarith)
  set f : ℕ → ℝ := fun k => gnpExp n p (F n k p) with hf
  have g1 : v3Pwl f y ≤ 0 := by
    have : v3Pwl f y = (1 - (y - ⌊y⌋₊)) * f ⌊y⌋₊ + (y - ⌊y⌋₊) * f (⌊y⌋₊ + 1) := by
      unfold v3Pwl; simp only; ring
    rw [this]
    have c1 : f ⌊y⌋₊ < 0 := v1
    have c2 : f (⌊y⌋₊ + 1) < 0 := v2
    nlinarith
  have g2 : 0 ≤ v3Pwl f z := by
    have : v3Pwl f z = (1 - (z - ⌊z⌋₊)) * f ⌊z⌋₊ + (z - ⌊z⌋₊) * f (⌊z⌋₊ + 1) := by
      unfold v3Pwl; simp only; ring
    rw [this]
    have c1 : 0 < f ⌊z⌋₊ := w1
    have c2 : 0 < f (⌊z⌋₊ + 1) := w2
    nlinarith
  have hcont : ContinuousOn (v3Pwl f) (Set.Icc y z) :=
    (v3Pwl_continuousOn f).mono fun x hx => Set.mem_Ici.mpr (hy0.le.trans hx.1)
  obtain ⟨x, hx, h0⟩ := intermediate_value_Icc hyz.le hcont ⟨g1, g2⟩
  have hx0 : 0 < x := hy0.trans_le hx.1
  refine ⟨x, hx0, ?_, h0⟩
  have e1 : (n : ℝ) / x ≤ n / y := by gcongr; exact hx.1
  have e2 : (n : ℝ) / z ≤ n / x := by gcongr; exact hx.2
  rw [ey] at e1; rw [ez] at e2
  rw [abs_le]; constructor <;> linarith

/-- **`center` is the unique zero in the band.** -/
theorem center_spec (R : RG K n p) (hK : 3000 ≤ K) :
    0 < center K n p ∧ |(n : ℝ) / center K n p - v3S0 n p| ≤ K * Real.log (v3L n) / v3L n ∧
      v3Pwl (fun k => gnpExp n p (F n k p)) (center K n p) = 0 ∧
      ∀ z : ℝ, 0 < z → |(n : ℝ) / z - v3S0 n p| ≤ K * Real.log (v3L n) / v3L n →
        v3Pwl (fun k => gnpExp n p (F n k p)) z = 0 → z = center K n p := by
  have h := R.exists_zero hK
  have hc : center K n p = h.choose := by unfold center; rw [dite_eq_left h]
  obtain ⟨c1, c2, c3⟩ := h.choose_spec
  rw [← hc] at c1 c2 c3
  refine ⟨c1, c2, c3, fun z hz hb h0 => ?_⟩
  rcases lt_trichotomy z (center K n p) with hlt | he | hgt
  · have := R.mean_strict hz hlt hb c2
    rw [h0, c3] at this; exact absurd this (lt_irrefl _)
  · exact he
  · have := R.mean_strict c1 hgt c2 hb
    rw [h0, c3] at this; exact absurd this (lt_irrefl _)

end RG

/-! ### Part 3: Uniform statement -/

/-- `RG` holds for large `L` when `6 ≤ H ≤ C log L`. -/
theorem exists_RG (C K : ℝ) (hC : 0 < C) (hK : 1 ≤ K) : ∃ L₀ : ℝ, ∀ (n : ℕ) (p : ℝ), L₀ ≤ v3L n →
    0 < p → p < 1 → 6 ≤ v3H p → v3H p ≤ C * Real.log (v3L n) → RG K n p := by
  have h1 : ∀ᶠ L : ℝ in atTop, Real.log L ^ 200 / L ≤ 1 / (C ^ 100 + (K + 1) ^ 2) :=
    (tendsto_logL_pow.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (C ^ 100 + (K + 1) ^ 2) by
      positivity))).mono fun _ h => le_of_lt h
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp h1
  refine ⟨max L₁ (Real.exp 1), fun n p hL hp0 hp1 hH hHC => ?_⟩
  have hLe : Real.exp 1 ≤ v3L n := (le_max_right _ _).trans hL
  have hL0 : 0 < v3L n := (Real.exp_pos 1).trans_le hLe
  have hlog : 1 ≤ Real.log (v3L n) := by
    rw [Real.le_log_iff_exp_le hL0]; exact hLe
  have h2 := hL₁ (v3L n) ((le_max_left _ _).trans hL)
  have hD : 0 < C ^ 100 + (K + 1) ^ 2 := by positivity
  rw [div_le_div_iff₀ hL0 hD, one_mul] at h2
  have h3 : Real.log (v3L n) ^ 100 ≤ Real.log (v3L n) ^ 200 := pow_le_pow_right₀ hlog (by norm_num)
  have h4 : Real.log (v3L n) ^ 2 ≤ Real.log (v3L n) ^ 200 := pow_le_pow_right₀ hlog (by norm_num)
  have h5 : 0 ≤ Real.log (v3L n) ^ 200 := by positivity
  refine ⟨hp0, hp1, hH, ?_, hK, ?_⟩
  · calc v3H p ^ 100 ≤ (C * Real.log (v3L n)) ^ 100 := pow_le_pow_left₀ (by linarith) hHC _
      _ = C ^ 100 * Real.log (v3L n) ^ 100 := mul_pow _ _ _
      _ ≤ C ^ 100 * Real.log (v3L n) ^ 200 := by gcongr
      _ ≤ v3L n := by nlinarith [sq_nonneg (K + 1)]
  · have hr : 0 < Real.sqrt (v3L n) := Real.sqrt_pos.mpr hL0
    have h6 : (K + 1) * Real.log (v3L n) ≤ Real.sqrt (v3L n) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow]
      calc (K + 1) ^ 2 * Real.log (v3L n) ^ 2 ≤ (K + 1) ^ 2 * Real.log (v3L n) ^ 200 := by gcongr
        _ ≤ v3L n := by nlinarith [pow_pos hC 100]
    rw [← add_div, div_le_div_iff₀ hL0 hr, one_mul]
    have h7 : v3L n = Real.sqrt (v3L n) * Real.sqrt (v3L n) := (Real.mul_self_sqrt hL0.le).symm
    calc (K * Real.log (v3L n) + 1) * Real.sqrt (v3L n)
        ≤ Real.sqrt (v3L n) * Real.sqrt (v3L n) := by gcongr; linarith
      _ = _ := h7.symm

/-- **The centre `z_n`** (Lemma 13.3): for `6 ≤ H ≤ C log L`, `K₀ ≥ 3000` and `L` large, `center K₀ n p` is the
unique zero in the band of the interpolated mean of `𝔉_k`. -/
theorem centre_spec (C K₀ : ℝ) (hC : 0 < C) (hK : 3000 ≤ K₀) : ∃ L₀ : ℝ, ∀ (n : ℕ) (p : ℝ),
    L₀ ≤ v3L n → 0 < p → p < 1 → 6 ≤ v3H p → v3H p ≤ C * Real.log (v3L n) →
    0 < center K₀ n p ∧ |(n : ℝ) / center K₀ n p - v3S0 n p| ≤ K₀ * Real.log (v3L n) / v3L n ∧
      v3Pwl (fun k => gnpExp n p (F n k p)) (center K₀ n p) = 0 ∧
      ∀ z : ℝ, 0 < z → |(n : ℝ) / z - v3S0 n p| ≤ K₀ * Real.log (v3L n) / v3L n →
        v3Pwl (fun k => gnpExp n p (F n k p)) z = 0 → z = center K₀ n p := by
  obtain ⟨L₀, h⟩ := exists_RG C K₀ hC (by linarith)
  exact ⟨L₀, fun n p h1 h2 h3 h4 h5 => (h n p h1 h2 h3 h4 h5).center_spec hK⟩

/-- The centre does not depend on the band constant. -/
theorem centre_indep (C K₁ K₂ : ℝ) (hC : 0 < C) (h1 : 3000 ≤ K₁) (h2 : K₁ ≤ K₂) : ∃ L₀ : ℝ,
    ∀ (n : ℕ) (p : ℝ), L₀ ≤ v3L n → 0 < p → p < 1 → 6 ≤ v3H p → v3H p ≤ C * Real.log (v3L n) →
      center K₁ n p = center K₂ n p := by
  obtain ⟨L₁, e1⟩ := exists_RG C K₁ hC (by linarith)
  obtain ⟨L₂, e2⟩ := exists_RG C K₂ hC (by linarith)
  refine ⟨max L₁ L₂, fun n p h3 h4 h5 h6 h7 => ?_⟩
  have R1 := e1 n p ((le_max_left _ _).trans h3) h4 h5 h6 h7
  have R2 := e2 n p ((le_max_right _ _).trans h3) h4 h5 h6 h7
  obtain ⟨a1, a2, a3, -⟩ := R1.center_spec h1
  refine (R2.center_spec (h1.trans h2)).2.2.2 _ a1 (a2.trans ?_) a3
  have hL := R1.hL
  have hl := R1.logL_pos
  gcongr

end ChiGnpE2E.Corr
