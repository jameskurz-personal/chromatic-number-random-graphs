module

public import ChiGnpE2E.ZeroSecondMomentAntiConcCore
import Mathlib.Tactic

/-!
# Paper 13 v3 — Theorem 1.9(ii): Zero-Second-Moment Anti-Concentration (`G(n, p)` & `G(n, m)`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Part 5 of the zero-second-moment anti-concentration engine (built on `ZeroSecondMomentAntiConcCore`):
proves **Paper 13 v3 Theorem 1.9(ii)** (`139A` Theorem B + Wave 140A §2.7 B7 & B8) end-to-end on
native Mathlib `SimpleGraph (Fin n)` and `SimpleGraph.chromaticNumber`, uniformly across the entire
range `(4 + ε) / log N ≤ p ≤ 1 / 2` in BOTH `G(n, p)` and exact fixed-edge `G(n, ⌊p C(n, 2)⌋)`:

- `main_thm_1_9_ii_anticonc_gnp` / `chi_anticonc_no_second_moment_gnp`
- `main_thm_1_9_ii_anticonc_gnm` / `chi_anticonc_no_second_moment_gnm`
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators
open Finset Filter Topology

/-! ### Part 5.1: Elementary Asymptotic Threshold & Cycle-Start Geometry -/

/-- For every `c > 0` and `C > 0`, `(N : ℝ) ^ c` eventually beats `C * (log N) ^ 20`. -/
lemma exists_N0_rpow_beats_log_pow {c C : ℝ} (hc : 0 < c) (_hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C * (Real.log (N : ℝ)) ^ 20 ≤ (N : ℝ) ^ c := by
  set M : ℝ := max (100 : ℝ) (max (22 * Real.log (max C 1) / c + 10) ((22 / c) ^ 21 * (Nat.factorial 21 : ℝ)))
  refine ⟨Nat.ceil (Real.exp M) + 3, fun N hN => ?_⟩
  have hN_ge : Real.exp M ≤ (N : ℝ) := by
    have h1 : (Nat.ceil (Real.exp M) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil (Real.exp M) ≤ N by omega)
    exact le_trans (Nat.le_ceil _) h1
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos M) hN_ge
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge : M ≤ L := by
    have h := Real.log_le_log (Real.exp_pos M) hN_ge
    rwa [Real.log_exp] at h
  have hL_pos : 0 < L := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hL_ge
  -- Split `c * L = (c / 22) * L + (21 / 22) * c * L`!
  have hC_le : C ≤ Real.exp ((c / 22) * L) := by
    have h1 : Real.log (max C 1) ≤ (c / 22) * L := by
      have hM1 : 22 * Real.log (max C 1) / c + 10 ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
      have hmul := mul_le_mul_of_nonneg_left hM1 (show 0 ≤ c / 22 by positivity)
      have heq : (c / 22) * (22 * Real.log (max C 1) / c + 10) = Real.log (max C 1) + 10 * c / 22 := by
        field_simp [hc.ne']
      linarith only [hmul, heq, hc]
    calc C ≤ max C 1 := le_max_left C 1
      _ = Real.exp (Real.log (max C 1)) := (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C 1))).symm
      _ ≤ Real.exp ((c / 22) * L) := Real.exp_le_exp.mpr h1
  have hL20_le : L ^ 20 ≤ Real.exp ((21 / 22) * c * L) := by
    set x : ℝ := (21 / 22) * c * L
    have hx_pos : 0 < x := by positivity
    have hpow : x ^ 21 / (Nat.factorial 21 : ℝ) ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx_pos.le 22
      exact le_trans (Finset.single_le_sum (f := fun k => x ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (by omega))) hsum
    have hL_ge2 : (22 / c) ^ 21 * (Nat.factorial 21 : ℝ) ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
    have hx_ge : (c / 22) * L ≤ x := by dsimp only [x]; nlinarith only [hc, hL_pos]
    have hx21_ge : ((c / 22) * L) ^ 21 ≤ x ^ 21 := pow_le_pow_left₀ (by positivity) hx_ge 21
    have hL20 : L ^ 20 ≤ ((c / 22) * L) ^ 21 / (Nat.factorial 21 : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos 21)), mul_pow]
      have hmul := mul_le_mul_of_nonneg_left hL_ge2 (show 0 ≤ (c / 22) ^ 21 * L ^ 20 by positivity)
      have hid : (c / 22) ^ 21 * L ^ 20 * ((22 / c) ^ 21 * (Nat.factorial 21 : ℝ))
          = L ^ 20 * (Nat.factorial 21 : ℝ) := by
        have h1 : (c / 22) ^ 21 * (22 / c) ^ 21 = 1 := by
          rw [← mul_pow]; have : c / 22 * (22 / c) = 1 := by field_simp [hc.ne']
          rw [this, one_pow]
        calc (c / 22) ^ 21 * L ^ 20 * ((22 / c) ^ 21 * (Nat.factorial 21 : ℝ))
            = ((c / 22) ^ 21 * (22 / c) ^ 21) * (L ^ 20 * (Nat.factorial 21 : ℝ)) := by ring
          _ = L ^ 20 * (Nat.factorial 21 : ℝ) := by rw [h1, one_mul]
      have hid2 : (c / 22) ^ 21 * L ^ 20 * L = (c / 22) ^ 21 * L ^ 21 := by ring
      linarith only [hmul, hid, hid2]
    exact le_trans hL20 (le_trans (div_le_div_of_nonneg_right hx21_ge (Nat.cast_nonneg _)) hpow)
  calc C * L ^ 20
      ≤ Real.exp ((c / 22) * L) * Real.exp ((21 / 22) * c * L) := mul_le_mul hC_le hL20_le (by positivity) (Real.exp_pos _).le
    _ = Real.exp (c * L) := by rw [← Real.exp_add]; congr 1; ring
    _ = (N : ℝ) ^ c := by rw [Real.rpow_def_of_pos hN_pos, mul_comm]

/-- Expected number of `a`-independent sets parameterized by `q = -log (1 - p)`. -/
noncomputable def muFn (q : ℝ) (a n : ℕ) : ℝ :=
  (n.choose a : ℝ) * Real.exp (-q * (a.choose 2 : ℝ))

lemma muFn_nonneg (q : ℝ) (a n : ℕ) : 0 ≤ muFn q a n := by
  unfold muFn; positivity

lemma muFn_mono {q : ℝ} {a n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) : muFn q a n₁ ≤ muFn q a n₂ := by
  unfold muFn
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose a hle) (Real.exp_pos _).le

lemma gnpExp_indepSetCount_eq_muFn (n a : ℕ) {p : ℝ} (hp1 : p < 1) :
    gnpExp n p (fun G => (indepSetCount G a : ℝ)) = muFn (-Real.log (1 - p)) a n := by
  rw [gnpExp_indepSetCount]; unfold muFn
  congr 1
  have h1p : 0 < 1 - p := by linarith only [hp1]
  rw [neg_neg, ← Real.exp_log h1p, ← Real.exp_natCast_mul]
  congr 1; rw [Real.log_exp]; ring

lemma exists_muFn_ge_one (q : ℝ) (a : ℕ) (ha : 1 ≤ a) : ∃ n : ℕ, 1 ≤ muFn q a n := by
  set K : ℕ := Nat.ceil (Real.exp (max q 0 * (a : ℝ))) + 1
  refine ⟨a + a * K, ?_⟩
  unfold muFn
  have hch : (((a + a * K) - a : ℕ) : ℝ) ^ a / (a.factorial : ℝ) ≤ ((a + a * K).choose a : ℝ) :=
    pow_sub_div_factorial_le_choose (by omega)
  have hsub : (a + a * K) - a = a * K := by omega
  rw [hsub] at hch
  have hfac_le : (a.factorial : ℝ) ≤ (a : ℝ) ^ a := by
    have h1 := factorial_le_pow_pred ha
    have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    calc (a.factorial : ℝ) ≤ (a : ℝ) ^ (a - 1) := h1
      _ ≤ (a : ℝ) ^ a := pow_le_pow_right₀ ha_ge1 (Nat.sub_le a 1)
  have hK_pow : (K : ℝ) ^ a ≤ (((a * K : ℕ) : ℝ) ^ a) / (a.factorial : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos a)), Nat.cast_mul, mul_pow, mul_comm ((a : ℝ) ^ a)]
    exact mul_le_mul_of_nonneg_left hfac_le (pow_nonneg (Nat.cast_nonneg K) a)
  have hK_ge : Real.exp (max q 0 * (a : ℝ)) ≤ (K : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (Real.exp (max q 0 * (a : ℝ))) ≤ K by omega))
  have hK_pow_ge : Real.exp (q * (a.choose 2 : ℝ)) ≤ (K : ℝ) ^ a := by
    calc Real.exp (q * (a.choose 2 : ℝ))
        ≤ Real.exp ((a : ℝ) * (max q 0 * (a : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          rw [choose_two_cast]
          have hq_le : q ≤ max q 0 := le_max_left q 0
          have hch_le : (a : ℝ) * ((a : ℝ) - 1) / 2 ≤ (a : ℝ) * (a : ℝ) := by
            have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
            nlinarith only [ha0, sq_nonneg (a : ℝ)]
          have hch_nn : 0 ≤ (a : ℝ) * ((a : ℝ) - 1) / 2 := by
            have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
            nlinarith only [ha1]
          calc q * ((a : ℝ) * ((a : ℝ) - 1) / 2)
              ≤ max q 0 * ((a : ℝ) * ((a : ℝ) - 1) / 2) := mul_le_mul_of_nonneg_right hq_le hch_nn
            _ ≤ max q 0 * ((a : ℝ) * (a : ℝ)) := mul_le_mul_of_nonneg_left hch_le (le_max_right q 0)
            _ = (a : ℝ) * (max q 0 * (a : ℝ)) := by ring
      _ = (Real.exp (max q 0 * (a : ℝ))) ^ a := by rw [← Real.exp_natCast_mul]
      _ ≤ (K : ℝ) ^ a := pow_le_pow_left₀ (Real.exp_pos _).le hK_ge a
  have h1 := le_trans hK_pow_ge (le_trans hK_pow hch)
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-q * (a.choose 2 : ℝ))).le
  rw [← Real.exp_add, show q * (a.choose 2 : ℝ) + -q * (a.choose 2 : ℝ) = 0 by ring, Real.exp_zero] at hmul
  exact hmul

/-- First vertex count `n` where `muFn q a n ≥ 1` (cycle start `C_a`). -/
noncomputable def cycleStart (q : ℝ) (a : ℕ) : ℕ :=
  if h : 1 ≤ a then Nat.find (exists_muFn_ge_one q a h) else 0

lemma one_le_muFn_cycleStart {q : ℝ} {a : ℕ} (ha : 1 ≤ a) :
    1 ≤ muFn q a (cycleStart q a) := by
  unfold cycleStart; simp only [ha, ↓reduceDIte]; exact Nat.find_spec (exists_muFn_ge_one q a ha)

lemma cycleStart_le_of_one_le {q : ℝ} {a n : ℕ} (ha : 1 ≤ a) (h : 1 ≤ muFn q a n) :
    cycleStart q a ≤ n := by
  unfold cycleStart; simp only [ha, ↓reduceDIte]; exact Nat.find_min' (exists_muFn_ge_one q a ha) h

lemma muFn_lt_one_of_lt_cycleStart {q : ℝ} {a n : ℕ} (ha : 1 ≤ a) (hlt : n < cycleStart q a) :
    muFn q a n < 1 := by
  unfold cycleStart at hlt; simp only [ha, ↓reduceDIte] at hlt
  have hnot := Nat.find_min (exists_muFn_ge_one q a ha) hlt
  linarith

lemma a_le_cycleStart {q : ℝ} {a : ℕ} (ha : 1 ≤ a) : a ≤ cycleStart q a := by
  by_contra h; push Not at h
  have h1 := one_le_muFn_cycleStart (q := q) ha
  unfold muFn at h1
  rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul] at h1
  linarith

/-- Completely unconditional factor-3 upper bound: `C_{a+1} ≤ 3 * C_a + 1` for all `a ≥ 1`, `0 < q ≤ log 2`. -/
lemma cycleStart_succ_le_three_mul {q : ℝ} {a : ℕ} (ha : 1 ≤ a) (hq1 : q ≤ Real.log 2) :
    cycleStart q (a + 1) ≤ 3 * cycleStart q a + 1 := by
  set C := cycleStart q a
  have haC : a ≤ C := a_le_cycleStart ha
  refine cycleStart_le_of_one_le (by omega) ?_
  have h1 : 1 ≤ muFn q a C := one_le_muFn_cycleStart ha
  -- `(3 * C).descFactorial a ≥ 3^a * C.descFactorial a`:
  have hdesc : 3 ^ a * C.descFactorial a ≤ (3 * C).descFactorial a := by
    have hgen : ∀ k ≤ a, 3 ^ k * C.descFactorial k ≤ (3 * C).descFactorial k := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Nat.descFactorial_succ, Nat.descFactorial_succ]
        have hstep : 3 * (C - k) ≤ 3 * C - k := by omega
        calc 3 * 3 ^ k * ((C - k) * C.descFactorial k)
            = (3 * (C - k)) * (3 ^ k * C.descFactorial k) := by ring
          _ ≤ (3 * C - k) * (3 * C).descFactorial k := Nat.mul_le_mul hstep (ih (by omega))
    exact hgen a le_rfl
  have hch1 : 3 ^ a * C.choose a ≤ (3 * C).choose a := by
    have hmul : (3 ^ a * C.choose a) * a.factorial ≤ (3 * C).choose a * a.factorial := by
      have h1' : (3 ^ a * C.choose a) * a.factorial = 3 ^ a * (a.factorial * C.choose a) := by ring
      have h2' : (3 * C).choose a * a.factorial = a.factorial * (3 * C).choose a := by ring
      rw [h1', h2', ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact hdesc
    exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos a)
  have hch2 : (3 * C).choose a ≤ (3 * C + 1).choose (a + 1) := by
    have hmul : (3 * C + 1).choose (a + 1) * (a + 1) = (3 * C + 1).choose a * (3 * C + 1 - a) := by
      have h := Nat.choose_succ_right_eq (3 * C + 1) a; linarith
    have hle : (3 * C).choose a * (a + 1) ≤ (3 * C + 1).choose a * (3 * C + 1 - a) :=
      Nat.mul_le_mul (Nat.choose_le_choose a (by omega)) (by omega)
    exact Nat.le_of_mul_le_mul_right (hmul ▸ hle) (by omega)
  have hch_all : (3 : ℝ) ^ a * (C.choose a : ℝ) ≤ ((3 * C + 1).choose (a + 1) : ℝ) := by
    exact_mod_cast le_trans hch1 hch2
  have hexp_ge : (1 : ℝ) ≤ (3 : ℝ) ^ a * Real.exp (-q * (a : ℝ)) := by
    have h1' : (1 / 2 : ℝ) ≤ Real.exp (-q) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]]
      exact Real.exp_le_exp.mpr (by linarith only [hq1])
    have h2 : (3 / 2 : ℝ) ^ a ≤ (3 : ℝ) ^ a * Real.exp (-q * (a : ℝ)) := by
      rw [show -q * (a : ℝ) = (a : ℝ) * (-q) by ring, Real.exp_natCast_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [h1']) a
    exact le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)) h2
  have hch2_eq : ((a + 1).choose 2 : ℝ) = (a.choose 2 : ℝ) + (a : ℝ) := by
    rw [choose_two_cast, choose_two_cast]; push_cast; ring
  unfold muFn at h1 ⊢
  rw [hch2_eq, show -q * ((a.choose 2 : ℝ) + (a : ℝ)) = -q * (a.choose 2 : ℝ) + -q * (a : ℝ) by ring, Real.exp_add]
  calc (1 : ℝ) ≤ ((C.choose a : ℝ) * Real.exp (-q * (a.choose 2 : ℝ))) * ((3 : ℝ) ^ a * Real.exp (-q * (a : ℝ))) :=
        by nlinarith only [h1, hexp_ge]
    _ = ((3 : ℝ) ^ a * (C.choose a : ℝ)) * (Real.exp (-q * (a.choose 2 : ℝ)) * Real.exp (-q * (a : ℝ))) := by ring
    _ ≤ ((3 * C + 1).choose (a + 1) : ℝ) * (Real.exp (-q * (a.choose 2 : ℝ)) * Real.exp (-q * (a : ℝ))) :=
        mul_le_mul_of_nonneg_right hch_all (by positivity)

/-- Small-`a` upper bound: for `1 ≤ a ≤ 12` and `q ≤ Real.log 2`, `cycleStart q a ≤ 12012`. -/
lemma cycleStart_le_of_a_le_12 {q : ℝ} {a : ℕ} (ha1 : 1 ≤ a) (ha12 : a ≤ 12) (hq1 : q ≤ Real.log 2) :
    cycleStart q a ≤ 12012 := by
  refine cycleStart_le_of_one_le ha1 ?_
  unfold muFn
  have hch : (((12012 - a : ℕ) : ℝ) ^ a) / (a.factorial : ℝ) ≤ ((12012 : ℕ).choose a : ℝ) :=
    pow_sub_div_factorial_le_choose (by omega)
  have hfac : (a.factorial : ℝ) ≤ (12 : ℝ) ^ a := by
    have h1 := factorial_le_pow_pred ha1
    have h2 : (a : ℝ) ≤ 12 := by exact_mod_cast ha12
    calc (a.factorial : ℝ) ≤ (a : ℝ) ^ (a - 1) := h1
      _ ≤ (12 : ℝ) ^ (a - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
      _ ≤ (12 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) (Nat.sub_le a 1)
  have hbase : (1000 : ℝ) ^ a ≤ (((12012 - a : ℕ) : ℝ) ^ a) / (a.factorial : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos a))]
    have h1 : (12000 : ℝ) ≤ ((12012 - a : ℕ) : ℝ) := by exact_mod_cast (show 12000 ≤ 12012 - a by omega)
    calc (1000 : ℝ) ^ a * (a.factorial : ℝ)
        ≤ (1000 : ℝ) ^ a * (12 : ℝ) ^ a := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (12000 : ℝ) ^ a := by rw [← mul_pow]; norm_num
      _ ≤ ((12012 - a : ℕ) : ℝ) ^ a := pow_le_pow_left₀ (by positivity) h1 a
  have hexp : Real.exp (q * (a.choose 2 : ℝ)) ≤ (1000 : ℝ) ^ a := by
    have hq_ch : q * (a.choose 2 : ℝ) ≤ (6 : ℝ) * (a : ℝ) := by
      rw [choose_two_cast]
      have hq1' : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
      have ha12R : (a : ℝ) ≤ 12 := by exact_mod_cast ha12
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have hch_nn : 0 ≤ (a : ℝ) * ((a : ℝ) - 1) / 2 := by nlinarith only [ha1R]
      have h1 := mul_le_mul_of_nonneg_right hq1' hch_nn
      nlinarith only [h1, ha12R, ha0]
    have he6 : Real.exp 6 ≤ (1000 : ℝ) := by
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 6
      rw [← Real.exp_natCast_mul] at h; norm_num at h; linarith only [h]
    calc Real.exp (q * (a.choose 2 : ℝ))
        ≤ Real.exp ((a : ℝ) * 6) := Real.exp_le_exp.mpr (by linarith only [hq_ch])
      _ = (Real.exp 6) ^ a := by rw [← Real.exp_natCast_mul]
      _ ≤ (1000 : ℝ) ^ a := pow_le_pow_left₀ (Real.exp_pos 6).le he6 a
  have h1 := le_trans hexp (le_trans hbase hch)
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-q * (a.choose 2 : ℝ))).le
  rw [← Real.exp_add, show q * (a.choose 2 : ℝ) + -q * (a.choose 2 : ℝ) = 0 by ring, Real.exp_zero] at hmul
  exact hmul

/-- Elementary upper bound `muFn q a C_a ≤ 2` whenever `2 * a ≤ C_a`. -/
lemma muFn_cycleStart_le_two {q : ℝ} {a : ℕ} (ha : 1 ≤ a) (h2a : 2 * a ≤ cycleStart q a) :
    muFn q a (cycleStart q a) ≤ 2 := by
  set C := cycleStart q a
  have hprev : muFn q a (C - 1) < 1 := muFn_lt_one_of_lt_cycleStart ha (by omega)
  have hch : C.choose a * (C - a) = (C - 1).choose a * C := by
    have hC_pos : 0 < C := by omega
    have h5 : (C - 1).choose a * a.factorial * (C - 1 - a).factorial = (C - 1).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ C - 1)
    have h6 : C.choose a * a.factorial * (C - a).factorial = C.factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ C)
    have h7 : C.factorial = C * (C - 1).factorial := (Nat.mul_factorial_pred hC_pos.ne').symm
    have h8 : (C - a).factorial = (C - a) * (C - 1 - a).factorial := by
      have hsub : C - a = (C - 1 - a) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    have h9 : C.choose a * (C - a) * (a.factorial * (C - 1 - a).factorial)
        = (C - 1).choose a * C * (a.factorial * (C - 1 - a).factorial) := by
      calc C.choose a * (C - a) * (a.factorial * (C - 1 - a).factorial)
          = C.choose a * a.factorial * ((C - a) * (C - 1 - a).factorial) := by ring
        _ = C.choose a * a.factorial * (C - a).factorial := by rw [h8]
        _ = C.factorial := h6
        _ = C * (C - 1).factorial := h7
        _ = C * ((C - 1).choose a * a.factorial * (C - 1 - a).factorial) := by rw [h5]
        _ = (C - 1).choose a * C * (a.factorial * (C - 1 - a).factorial) := by ring
    exact Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos (C - 1 - a))) h9
  have hch_le : C.choose a ≤ 2 * (C - 1).choose a := by
    have h1 : C ≤ 2 * (C - a) := by omega
    have h2 : C.choose a * (C - a) ≤ (2 * (C - 1).choose a) * (C - a) := by
      rw [hch]; nlinarith only [h1]
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  unfold muFn at hprev ⊢
  have hR : (C.choose a : ℝ) ≤ 2 * ((C - 1).choose a : ℝ) := by exact_mod_cast hch_le
  have hmul := mul_le_mul_of_nonneg_right hR (Real.exp_pos (-q * (a.choose 2 : ℝ))).le
  linarith only [hmul, hprev]

/-- Exact `log (muFn q a n)` sandwich when `2 * a^2 ≤ n`:
`|log (muFn q a n) - a * (log n - log a + 1 - q * (a - 1) / 2)| ≤ log a + 3`. -/
lemma log_muFn_stirling_bounds {q : ℝ} {a n : ℕ} (ha : 1 ≤ a) (h2a2 : 2 * a ^ 2 ≤ n) :
    (a : ℝ) * (Real.log (n : ℝ) - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2) - Real.log (a : ℝ) - 2
      ≤ Real.log (muFn q a n) ∧
    Real.log (muFn q a n)
      ≤ (a : ℝ) * (Real.log (n : ℝ) - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2) := by
  have han : a ≤ n := by nlinarith only [ha, h2a2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hch_pos : (0 : ℝ) < (n.choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos han)
  have hfac_pos : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  unfold muFn
  rw [Real.log_mul hch_pos.ne' (Real.exp_pos _).ne', Real.log_exp, choose_two_cast]
  have hfac_lo := stirling_le_log_factorial ha
  have hfac_hi := log_factorial_le_stirling ha
  have hch_ub : Real.log (n.choose a : ℝ) ≤ (a : ℝ) * Real.log (n : ℝ) - Real.log (a.factorial : ℝ) := by
    have h := Real.log_le_log hch_pos (choose_le_pow_div_factorial n a)
    rwa [Real.log_div (pow_pos hn_pos a).ne' hfac_pos.ne', Real.log_pow] at h
  have hch_lb := log_choose_ge_sub ha h2a2
  have h2a2_le1 : 2 * (a : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast h2a2
  constructor <;> linarith only [hfac_lo, hfac_hi, hch_ub, hch_lb, h2a2_le1,
    show -q * ((a : ℝ) * ((a : ℝ) - 1) / 2) = -(a : ℝ) * (q * ((a : ℝ) - 1) / 2) by ring]

/-- Sharp location & geometry of a cycle `[C_a, C_{a+1}]` in the asymptotic regime
`10^8 ≤ L_0 := log C_a`, `0 < q ≤ log 2`, `3 ≤ q * L_0`. -/
lemma cycleStart_spec {q : ℝ} {a : ℕ}
    (ha12 : 12 ≤ a) (hq0 : 0 < q) (hq1 : q ≤ Real.log 2)
    (hL0 : (10 : ℝ) ^ 8 ≤ Real.log (cycleStart q a : ℝ))
    (hqL0 : 3 ≤ q * Real.log (cycleStart q a : ℝ)) :
    let C := cycleStart q a
    let C' := cycleStart q (a + 1)
    let L0 := Real.log (C : ℝ)
    2 * a ^ 2 ≤ C ∧
    1 ≤ muFn q a C ∧ muFn q a C ≤ 2 ∧
    (15 / 10 : ℝ) * L0 / q ≤ (a : ℝ) ∧ (a : ℝ) ≤ (25 / 10 : ℝ) * L0 / q ∧
    |q * (a : ℝ) / 2 - (L0 - Real.log (a : ℝ) + 1)| ≤ 2 * Real.log L0 / L0 + 2 ∧
    C < C' ∧ C' ≤ 2 * C ∧
    |(2 / q) * Real.log ((C' : ℝ) / (C : ℝ)) - 1| ≤ 20 * Real.log L0 / L0 := by
  intro C C' L0
  have ha1 : 1 ≤ a := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hL0_pos : 0 < L0 := by linarith only [hL0]
  have hq_le1 : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
  obtain ⟨hC_pos, hL0_sq, hL0_4, _⟩ := n_ge_of_log_ge (n := C) hL0 hqL0
  have hlogL0 := log_le_rpow_quarter hL0
  have hL0_qtr : L0 ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * L0 := by
    have h34 : (100000 : ℝ) ≤ L0 ^ (3 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hL0 (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [h, heq]
    have hsp : L0 ^ (1 / 4 : ℝ) * L0 ^ (3 / 4 : ℝ) = L0 := by rw [← Real.rpow_add hL0_pos]; norm_num
    nlinarith only [h34, hsp, Real.rpow_pos_of_pos hL0_pos (1 / 4 : ℝ)]
  have hlogL0_nn : 0 ≤ Real.log L0 := Real.log_nonneg (by linarith only [hL0])
  -- First derive `a ≤ 2.5 * L0 / q` directly from `1 ≤ muFn q a C ≤ C^a * exp(-q * a(a-1)/2)`:
  have hmu_ge1 : 1 ≤ muFn q a C := one_le_muFn_cycleStart ha1
  have ha_hi : (a : ℝ) ≤ (25 / 10 : ℝ) * L0 / q := by
    have h1 : muFn q a C ≤ (C : ℝ) ^ a * Real.exp (-q * (a.choose 2 : ℝ)) := by
      unfold muFn
      exact mul_le_mul_of_nonneg_right
        (le_trans (choose_le_pow_div_factorial C a) (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos a)))
        (Real.exp_pos _).le
    have hlog := Real.log_le_log zero_lt_one (le_trans hmu_ge1 h1)
    rw [Real.log_one, Real.log_mul (pow_pos hC_pos a).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp, choose_two_cast] at hlog
    have ha11 : (11 / 12 : ℝ) * (a : ℝ) ≤ (a : ℝ) - 1 := by
      have : (12 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha12
      linarith only [this]
    have hqa : q * (a : ℝ) * ((11 / 12 : ℝ) * (a : ℝ)) / 2 ≤ (a : ℝ) * L0 := by
      have hm := mul_le_mul_of_nonneg_left ha11 (mul_nonneg hq0.le ha_pos.le)
      linarith only [hlog, hm, show q * ((a : ℝ) * ((a : ℝ) - 1) / 2) = q * (a : ℝ) * ((a : ℝ) - 1) / 2 by ring]
    rw [le_div_iff₀ hq0]
    nlinarith only [hqa, ha_pos, hL0_pos]
  have ha_le_L0_sq : (a : ℝ) ≤ L0 ^ 2 := by
    have h1 : (25 / 10 : ℝ) * L0 / q ≤ L0 ^ 2 := by rw [div_le_iff₀ hq0]; nlinarith only [hqL0, hL0_pos]
    exact le_trans ha_hi h1
  have h3L04_le_C : 3 * L0 ^ 4 ≤ (C : ℝ) := by
    have h5 : L0 ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp L0 := by
      have hsum := Real.sum_le_exp_of_nonneg hL0_pos.le 6
      exact le_trans (Finset.single_le_sum (f := fun k => L0 ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (by omega))) hsum
    rw [Real.exp_log hC_pos] at h5
    have hfac5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hfac5] at h5
    have hL0' : (10 : ℝ) ^ 8 ≤ L0 := hL0
    have h4nn : 0 ≤ L0 ^ 4 := by positivity
    nlinarith only [h5, hL0', h4nn, show L0 ^ 5 = L0 * L0 ^ 4 by ring]
  have h2a2 : 2 * a ^ 2 ≤ C := by
    have h1 : 2 * (a : ℝ) ^ 2 ≤ (C : ℝ) := by
      have ha2' : (a : ℝ) ^ 2 ≤ L0 ^ 4 := by
        have hsq := pow_le_pow_left₀ ha_pos.le ha_le_L0_sq 2
        linarith only [hsq, show (L0 ^ 2) ^ 2 = L0 ^ 4 by ring]
      nlinarith only [ha2', h3L04_le_C, sq_nonneg (a : ℝ)]
    exact_mod_cast h1
  have hmu_le2 : muFn q a C ≤ 2 := muFn_cycleStart_le_two ha1 (by nlinarith only [ha1, h2a2])
  have hlog_mu_lo : 0 ≤ Real.log (muFn q a C) := Real.log_nonneg hmu_ge1
  have hlog_mu_hi : Real.log (muFn q a C) ≤ 1 := by
    have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one hmu_ge1) hmu_le2
    linarith only [h, Real.log_two_lt_d9]
  obtain ⟨hlog_lb, hlog_ub⟩ := log_muFn_stirling_bounds (q := q) ha1 h2a2
  have hloga_le : Real.log (a : ℝ) ≤ 2 * Real.log L0 := by
    have h := Real.log_le_log ha_pos ha_le_L0_sq
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hloga_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
  -- Lower bound `a ≥ 1.5 * L0 / q`:
  have ha_lo : (15 / 10 : ℝ) * L0 / q ≤ (a : ℝ) := by
    have h1 : L0 - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2 ≤ (Real.log (a : ℝ) + 3) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]; linarith only [hlog_lb, hlog_mu_hi]
    have ha12R : (12 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha12
    have h2 : (Real.log (a : ℝ) + 3) / (a : ℝ) ≤ Real.log L0 + 1 := by
      rw [div_le_iff₀ ha_pos]; nlinarith only [hloga_le, hlogL0_nn, ha12R]
    have hqa : q * (a : ℝ) / 2 ≥ L0 - 3 * Real.log L0 - 1 := by
      linarith only [h1, h2, hloga_le, hq_le1, hq0, show q * ((a : ℝ) - 1) / 2 = q * (a : ℝ) / 2 - q / 2 by ring]
    rw [div_le_iff₀ hq0]
    nlinarith only [hqa, hlogL0, hL0_qtr, hL0]
  have ha_ge_L0 : L0 ≤ (a : ℝ) := by
    have h1 : (15 / 10 : ℝ) * L0 ≤ (15 / 10 : ℝ) * L0 / q := (le_div_iff₀ hq0).mpr (by nlinarith only [hq_le1, hL0_pos])
    linarith only [ha_lo, h1, hL0_pos]
  -- Sharp `q * a / 2` location:
  have hqa_sharp : |q * (a : ℝ) / 2 - (L0 - Real.log (a : ℝ) + 1)| ≤ 2 * Real.log L0 / L0 + 2 := by
    rw [abs_le]; constructor
    · -- Lower bound: from `hlog_lb` + `hlog_mu_hi`:
      have h1 : (a : ℝ) * (L0 - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2) ≤ Real.log (a : ℝ) + 3 := by
        linarith only [hlog_lb, hlog_mu_hi]
      have h2 : L0 - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2 ≤ (2 * Real.log L0 + 3) / L0 := by
        have h3 : (Real.log (a : ℝ) + 3) / (a : ℝ) ≤ (2 * Real.log L0 + 3) / L0 := by
          rw [div_le_div_iff₀ ha_pos hL0_pos]
          nlinarith only [hloga_le, ha_ge_L0, hlogL0_nn, hL0_pos]
        have h4 : L0 - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2 ≤ (Real.log (a : ℝ) + 3) / (a : ℝ) :=
          (le_div_iff₀ ha_pos).mpr (by linarith only [h1])
        exact le_trans h4 h3
      have h3L0 : 3 / L0 ≤ 1 := (div_le_one hL0_pos).mpr (by linarith only [hL0])
      linarith only [h2, h3L0, hq_le1, hq0,
        show (2 * Real.log L0 + 3) / L0 = 2 * Real.log L0 / L0 + 3 / L0 by ring,
        show q * ((a : ℝ) - 1) / 2 = q * (a : ℝ) / 2 - q / 2 by ring]
    · -- Upper bound: from `hlog_ub` + `hlog_mu_lo`:
      have h1 : 0 ≤ (a : ℝ) * (L0 - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2) := by
        linarith only [hlog_ub, hlog_mu_lo]
      have h2 : 0 ≤ L0 - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2 := by nlinarith only [h1, ha_pos]
      have hnn : 0 ≤ 2 * Real.log L0 / L0 := by positivity
      linarith only [h2, hq_le1, hnn, show q * ((a : ℝ) - 1) / 2 = q * (a : ℝ) / 2 - q / 2 by ring]
  -- Exact ratio for `muFn q (a + 1) n / muFn q a n`:
  have hmu_next_at_C : muFn q (a + 1) C < 1 := by
    have hratio : (C.choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) = (C.choose a : ℝ) * ((C - a : ℕ) : ℝ) := by
      exact_mod_cast (show C.choose (a + 1) * (a + 1) = C.choose a * (C - a) by
        have h := Nat.choose_succ_right_eq C a; linarith)
    have hch_next : (C.choose (a + 1) : ℝ) ≤ (C.choose a : ℝ) * (C : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      have h1 : ((C - a : ℕ) : ℝ) ≤ (C : ℝ) := by exact_mod_cast Nat.sub_le C a
      have h2 : (a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ a
      have hm1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (C.choose (a + 1)))
      have hm2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (C.choose a))
      linarith only [hratio, hm1, hm2]
    have hch2_eq : ((a + 1).choose 2 : ℝ) = (a.choose 2 : ℝ) + (a : ℝ) := by
      rw [choose_two_cast, choose_two_cast]; push_cast; ring
    have hqa_gt : L0 + 10 ≤ q * (a : ℝ) := by
      rw [abs_le] at hqa_sharp
      have h2 : 2 * Real.log L0 / L0 ≤ 1 := by
        rw [div_le_one hL0_pos]; nlinarith only [hlogL0, hL0_qtr, hL0]
      nlinarith only [hqa_sharp.1, h2, hloga_le, hlogL0, hL0_qtr, hL0]
    have hfac_lt : (C : ℝ) / (a : ℝ) * Real.exp (-q * (a : ℝ)) < 1 / 2 := by
      have h1 : (C : ℝ) / (a : ℝ) ≤ (C : ℝ) := div_le_self hC_pos.le (by exact_mod_cast ha1)
      have h2 : (C : ℝ) * Real.exp (-q * (a : ℝ)) ≤ Real.exp (-10) := by
        rw [← Real.exp_log hC_pos, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hqa_gt])
      have h3 : Real.exp (-10) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 10) (by norm_num)]
        have := Real.add_one_le_exp (10 : ℝ); norm_num at this ⊢; linarith only [this]
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-q * (a : ℝ))).le
      linarith only [hmul, h2, h3]
    unfold muFn at hmu_le2 ⊢
    rw [hch2_eq, show -q * ((a.choose 2 : ℝ) + (a : ℝ)) = -q * (a.choose 2 : ℝ) + -q * (a : ℝ) by ring, Real.exp_add]
    have hm := mul_le_mul_of_nonneg_right hch_next (mul_nonneg (Real.exp_pos (-q * (a.choose 2 : ℝ))).le (Real.exp_pos (-q * (a : ℝ))).le)
    have hid : (C.choose a : ℝ) * (C : ℝ) / (a : ℝ) * (Real.exp (-q * (a.choose 2 : ℝ)) * Real.exp (-q * (a : ℝ)))
        = ((C.choose a : ℝ) * Real.exp (-q * (a.choose 2 : ℝ))) * ((C : ℝ) / (a : ℝ) * Real.exp (-q * (a : ℝ))) := by ring
    rw [hid] at hm
    have hmu_pos : 0 < (C.choose a : ℝ) * Real.exp (-q * (a.choose 2 : ℝ)) := lt_of_lt_of_le zero_lt_one hmu_ge1
    nlinarith only [hm, hmu_le2, hfac_lt, hmu_pos]
  have hC_lt_C' : C < C' := by
    by_contra h; push Not at h
    have h1 := one_le_muFn_cycleStart (q := q) (a := a + 1) (by omega)
    have h2 := le_trans h1 (muFn_mono h)
    linarith only [h2, hmu_next_at_C]
  -- Coarse upper bound `C' ≤ 3 * C + 1 ≤ 4 * C` from `cycleStart_succ_le_three_mul`:
  have hC'_le_4C : C' ≤ 4 * C := by
    have h1 := cycleStart_succ_le_three_mul ha1 hq1
    have hC1 : 1 ≤ C := by exact_mod_cast (show (1 : ℝ) ≤ (C : ℝ) by nlinarith only [hL0, hL0_sq])
    omega
  have hC'_pos : (0 : ℝ) < (C' : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2a12 : 2 * (a + 1) ^ 2 ≤ C' := by
    have h1 : 2 * (a + 1) ^ 2 ≤ 3 * a ^ 2 := by nlinarith only [ha12]
    have h2 : 3 * a ^ 2 ≤ C := by
      have ha2' : (a : ℝ) ^ 2 ≤ L0 ^ 4 := by
        have hsq := pow_le_pow_left₀ ha_pos.le ha_le_L0_sq 2
        linarith only [hsq, show (L0 ^ 2) ^ 2 = L0 ^ 4 by ring]
      exact_mod_cast (by nlinarith only [ha2', h3L04_le_C] : 3 * (a : ℝ) ^ 2 ≤ (C : ℝ))
    omega
  have hmu'_ge1 : 1 ≤ muFn q (a + 1) C' := one_le_muFn_cycleStart (by omega)
  have hmu'_le2 : muFn q (a + 1) C' ≤ 2 := muFn_cycleStart_le_two (by omega) (by nlinarith only [h2a12])
  -- Compare `log (muFn q (a + 1) C') ∈ [0, 1]` with `log (muFn q a C) ∈ [0, 1]` via exact `log_choose_ge_sub` + `choose_le_pow_div_factorial`!
  have hlogC'_diff : |((a : ℝ) + 1) * Real.log ((C' : ℝ) / (C : ℝ)) - (q * (a : ℝ) - L0 + Real.log ((a : ℝ) + 1))| ≤ 5 := by
    -- Express `log (muFn q (a+1) C') - log (muFn q a C)`:
    have hch_C' := log_choose_ge_sub (n := C') (b := a + 1) (by omega) h2a12
    have hch_C'_ub : Real.log (C'.choose (a + 1) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * Real.log (C' : ℝ) - Real.log ((a + 1).factorial : ℝ) := by
      have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith only [h2a12]))) (choose_le_pow_div_factorial C' (a + 1))
      rwa [Real.log_div (pow_pos hC'_pos (a + 1)).ne' (Nat.cast_pos.mpr (Nat.factorial_pos (a + 1))).ne', Real.log_pow] at h
    have hch_C := log_choose_ge_sub (n := C) (b := a) ha1 h2a2
    have hch_C_ub : Real.log (C.choose a : ℝ) ≤ (a : ℝ) * Real.log (C : ℝ) - Real.log (a.factorial : ℝ) := by
      have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith only [ha1, h2a2]))) (choose_le_pow_div_factorial C a)
      rwa [Real.log_div (pow_pos hC_pos a).ne' (Nat.cast_pos.mpr (Nat.factorial_pos a)).ne', Real.log_pow] at h
    have hfac_diff : Real.log ((a + 1).factorial : ℝ) - Real.log (a.factorial : ℝ) = Real.log ((a : ℝ) + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos a)).ne']
      push_cast; ring
    have hlog_mu' : 0 ≤ Real.log (muFn q (a + 1) C') ∧ Real.log (muFn q (a + 1) C') ≤ 1 := by
      constructor
      · exact Real.log_nonneg hmu'_ge1
      · linarith only [Real.log_le_log (lt_of_lt_of_le zero_lt_one hmu'_ge1) hmu'_le2, Real.log_two_lt_d9]
    have hch2_eq : ((a + 1).choose 2 : ℝ) = (a.choose 2 : ℝ) + (a : ℝ) := by
      rw [choose_two_cast, choose_two_cast]; push_cast; ring
    have hmu'_eq : Real.log (muFn q (a + 1) C') = Real.log (C'.choose (a + 1) : ℝ) - q * (a.choose 2 : ℝ) - q * (a : ℝ) := by
      unfold muFn
      rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith only [h2a12]))).ne' (Real.exp_pos _).ne', Real.log_exp, hch2_eq]; ring
    have hmu_eq : Real.log (muFn q a C) = Real.log (C.choose a : ℝ) - q * (a.choose 2 : ℝ) := by
      unfold muFn
      rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith only [ha1, h2a2]))).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hdiv_log : Real.log ((C' : ℝ) / (C : ℝ)) = Real.log (C' : ℝ) - L0 := Real.log_div hC'_pos.ne' hC_pos.ne'
    have h2a2_1 : 2 * (a : ℝ) ^ 2 / (C : ℝ) ≤ 1 := (div_le_one hC_pos).mpr (by exact_mod_cast h2a2)
    have h2a12_1 : 2 * ((a + 1 : ℕ) : ℝ) ^ 2 / (C' : ℝ) ≤ 1 := (div_le_one hC'_pos).mpr (by exact_mod_cast h2a12)
    have hcast_a1 : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
    rw [hcast_a1] at hch_C' hch_C'_ub h2a12_1
    rw [hdiv_log, abs_le]
    constructor <;> linarith only [hlog_mu'.1, hlog_mu'.2, hlog_mu_lo, hlog_mu_hi,
      hmu'_eq, hmu_eq, hch_C', hch_C'_ub, hch_C, hch_C_ub, hfac_diff, h2a2_1, h2a12_1,
      show ((a : ℝ) + 1) * (Real.log (C' : ℝ) - L0) = ((a : ℝ) + 1) * Real.log (C' : ℝ) - (a : ℝ) * L0 - L0 by ring]
  -- Deduce sharp `|(2 / q) * log (C' / C) - 1| ≤ 20 * log L0 / L0`!
  have hlog_ratio_sharp : |(2 / q) * Real.log ((C' : ℝ) / (C : ℝ)) - 1| ≤ 20 * Real.log L0 / L0 := by
    rw [abs_le] at hqa_sharp hlogC'_diff
    have hlog_a1_le : Real.log ((a : ℝ) + 1) ≤ Real.log (a : ℝ) + 1 := by
      have h1 : (a : ℝ) + 1 ≤ 2 * (a : ℝ) := by linarith only [show (1 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha1]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul two_ne_zero ha_pos.ne'] at h2; linarith only [h2, Real.log_two_lt_d9]
    have hlog_a1_ge : Real.log (a : ℝ) ≤ Real.log ((a : ℝ) + 1) := Real.log_le_log ha_pos (by linarith)
    -- `q * a - L0 + log(a + 1) = L0 - log a + O(1) = q * a / 2 + O(1)`:
    have hnum_diff : |(q * (a : ℝ) - L0 + Real.log ((a : ℝ) + 1)) - q * ((a : ℝ) + 1) / 2| ≤ 4 * Real.log L0 / L0 + 7 := by
      rw [abs_le]
      have hnn : 0 ≤ 2 * Real.log L0 / L0 := by positivity
      constructor <;> linarith only [hqa_sharp.1, hqa_sharp.2, hlog_a1_le, hlog_a1_ge, hq_le1, hq0, hnn,
        show 4 * Real.log L0 / L0 = 2 * (2 * Real.log L0 / L0) by ring,
        show q * ((a : ℝ) + 1) / 2 = q * (a : ℝ) / 2 + q / 2 by ring]
    rw [abs_le] at hnum_diff
    have hcomb : |((a : ℝ) + 1) * Real.log ((C' : ℝ) / (C : ℝ)) - q * ((a : ℝ) + 1) / 2| ≤ 4 * Real.log L0 / L0 + 12 := by
      rw [abs_le]; constructor <;> linarith only [hlogC'_diff.1, hlogC'_diff.2, hnum_diff.1, hnum_diff.2]
    have hdiv_eq : (2 / q) * Real.log ((C' : ℝ) / (C : ℝ)) - 1
        = (((a : ℝ) + 1) * Real.log ((C' : ℝ) / (C : ℝ)) - q * ((a : ℝ) + 1) / 2) / (q * ((a : ℝ) + 1) / 2) := by
      field_simp [hq0.ne', (show (0 : ℝ) < (a : ℝ) + 1 by positivity).ne']
    rw [hdiv_eq, abs_div, abs_of_pos (show 0 < q * ((a : ℝ) + 1) / 2 by positivity)]
    have hden_ge : (7 / 10 : ℝ) * L0 ≤ q * ((a : ℝ) + 1) / 2 := by
      have h1 : (15 / 10 : ℝ) * L0 ≤ (a : ℝ) * q := (div_le_iff₀ hq0).mp ha_lo
      nlinarith only [h1, hq0]
    have hnum_le : 4 * Real.log L0 / L0 + 12 ≤ 14 * Real.log L0 := by
      have hlogL0_ge10 : 10 ≤ Real.log L0 := by
        have h1 : Real.exp 10 ≤ L0 := by
          have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 10
          rw [← Real.exp_natCast_mul] at h2; norm_num at h2; linarith only [h2, hL0]
        have h3 := Real.log_le_log (Real.exp_pos 10) h1; rwa [Real.log_exp] at h3
      have hdiv_le1 : 4 * Real.log L0 / L0 ≤ 1 := by
        rw [div_le_one hL0_pos]; nlinarith only [hlogL0, hL0_qtr, hL0]
      linarith only [hlogL0_ge10, hdiv_le1]
    calc |((a : ℝ) + 1) * Real.log ((C' : ℝ) / (C : ℝ)) - q * ((a : ℝ) + 1) / 2| / (q * ((a : ℝ) + 1) / 2)
        ≤ (14 * Real.log L0) / ((7 / 10 : ℝ) * L0) :=
          le_trans (div_le_div_of_nonneg_right (le_trans hcomb hnum_le) (by positivity))
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
      _ = 20 * Real.log L0 / L0 := by field_simp [hL0_pos.ne']; ring
  -- Deduce `C' ≤ 2 * C` from `log (C' / C) ≤ (q / 2) * (1 + 20 log L0 / L0) < log 2`!
  have hC'_le_2C : C' ≤ 2 * C := by
    rw [abs_le] at hlog_ratio_sharp
    have h20 : 20 * Real.log L0 / L0 ≤ 1 / 10 := by
      rw [div_le_iff₀ hL0_pos]; nlinarith only [hlogL0, hL0_qtr, hL0]
    have hlog_le : Real.log ((C' : ℝ) / (C : ℝ)) ≤ Real.log 2 := by
      have h1 : (2 / q) * Real.log ((C' : ℝ) / (C : ℝ)) ≤ 11 / 10 := by linarith only [hlog_ratio_sharp.2, h20]
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ q / 2 by positivity)
      rw [show q / 2 * ((2 / q) * Real.log ((C' : ℝ) / (C : ℝ))) = Real.log ((C' : ℝ) / (C : ℝ)) by field_simp [hq0.ne']] at hm
      linarith only [hm, hq1, Real.log_two_gt_d9]
    have hdiv_le : (C' : ℝ) / (C : ℝ) ≤ 2 := by
      have h := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (div_pos hC'_pos hC_pos), Real.exp_log zero_lt_two] at h
    have hR : (C' : ℝ) ≤ 2 * (C : ℝ) := (div_le_iff₀ hC_pos).mp hdiv_le
    exact_mod_cast hR
  exact ⟨h2a2, hmu_ge1, hmu_le2, ha_lo, ha_hi, hqa_sharp, hC_lt_C', hC'_le_2C, hlog_ratio_sharp⟩

/-- Uniform `log (muFn q b n) / log n` bounds for `b ∈ {a - 1, a, a + 1, a + 2}` inside a cycle
`C_a ≤ n` with dimensionless coordinate `x := (2 / q) * Real.log ((n : ℝ) / (C_a : ℝ)) ≤ 2`. -/
lemma muFn_in_cycle {q : ℝ} {a n : ℕ}
    (ha12 : 12 ≤ a) (hq0 : 0 < q) (hq1 : q ≤ Real.log 2)
    (hL0 : (10 : ℝ) ^ 8 ≤ Real.log (cycleStart q a : ℝ))
    (hqL0 : 3 ≤ q * Real.log (cycleStart q a : ℝ))
    (hn_lo : cycleStart q a ≤ n)
    (hx_hi : (2 / q) * Real.log ((n : ℝ) / (cycleStart q a : ℝ)) ≤ 2) :
    let C := cycleStart q a
    let L0 := Real.log (C : ℝ)
    let L := Real.log (n : ℝ)
    let x := (2 / q) * Real.log ((n : ℝ) / (C : ℝ))
    0 ≤ x ∧ n ≤ 2 * C ∧
    |Real.log (muFn q a n) / L - x| ≤ 15 * Real.log L0 / L0 ∧
    |Real.log (muFn q (a - 1) n) / L - (1 + x)| ≤ 15 * Real.log L0 / L0 ∧
    Real.log (muFn q (a + 1) n) / L ≤ x - 1 + 15 * Real.log L0 / L0 ∧
    Real.log (muFn q (a + 2) n) / L ≤ x - 2 + 30 * Real.log L0 / L0 := by
  intro C L0 L x
  obtain ⟨h2a2, hmu_ge1, hmu_le2, ha_lo, ha_hi, hqa_sharp, _, _, _⟩ :=
    cycleStart_spec ha12 hq0 hq1 hL0 hqL0
  have ha1 : 1 ≤ a := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hL0_pos : 0 < L0 := by linarith only [hL0]
  have hq_le1 : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
  obtain ⟨hC_pos, hL0_sq, hL0_4, _⟩ := n_ge_of_log_ge (n := C) hL0 hqL0
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hC_pos (by exact_mod_cast hn_lo)
  have hlog_nC_nn : 0 ≤ Real.log ((n : ℝ) / (C : ℝ)) :=
    Real.log_nonneg ((one_le_div hC_pos).mpr (by exact_mod_cast hn_lo))
  have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
  have hlog_nC_le_q : Real.log ((n : ℝ) / (C : ℝ)) ≤ q := by
    have hm := mul_le_mul_of_nonneg_left hx_hi (show 0 ≤ q / 2 by positivity)
    rw [show q / 2 * ((2 / q) * Real.log ((n : ℝ) / (C : ℝ))) = Real.log ((n : ℝ) / (C : ℝ)) by field_simp [hq0.ne']] at hm
    linarith only [hm]
  have hn_le_2C : n ≤ 2 * C := by
    have hlog2 : Real.log ((n : ℝ) / (C : ℝ)) ≤ Real.log 2 := le_trans hlog_nC_le_q hq1
    have hdiv : (n : ℝ) / (C : ℝ) ≤ 2 := by
      have h := Real.exp_le_exp.mpr hlog2
      rwa [Real.exp_log (div_pos hn_pos hC_pos), Real.exp_log zero_lt_two] at h
    exact_mod_cast ((div_le_iff₀ hC_pos).mp hdiv)
  have hL_ge : L0 ≤ L := Real.log_le_log hC_pos (by exact_mod_cast hn_lo)
  have hL_le : L ≤ L0 + 1 := by
    have h := Real.log_div hn_pos.ne' hC_pos.ne'
    linarith only [h, hlog_nC_le_q, hq_le1]
  have hL_pos : 0 < L := lt_of_lt_of_le hL0_pos hL_ge
  have hlogL0 := log_le_rpow_quarter hL0
  have hlogL0_ge10 : 10 ≤ Real.log L0 := by
    have h1 : Real.exp 10 ≤ L0 := by
      have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 10
      rw [← Real.exp_natCast_mul] at h2; norm_num at h2; linarith only [h2, hL0]
    have h3 := Real.log_le_log (Real.exp_pos 10) h1; rwa [Real.log_exp] at h3
  have hL0_qtr : L0 ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * L0 := by
    have h34 : (100000 : ℝ) ≤ L0 ^ (3 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hL0 (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [h, heq]
    have hsp : L0 ^ (1 / 4 : ℝ) * L0 ^ (3 / 4 : ℝ) = L0 := by rw [← Real.rpow_add hL0_pos]; norm_num
    nlinarith only [h34, hsp, Real.rpow_pos_of_pos hL0_pos (1 / 4 : ℝ)]
  have ha_le_L0_sq : (a : ℝ) ≤ L0 ^ 2 := by
    have h1 : (25 / 10 : ℝ) * L0 / q ≤ L0 ^ 2 := by rw [div_le_iff₀ hq0]; nlinarith only [hqL0, hL0_pos]
    exact le_trans ha_hi h1
  have hloga_le : Real.log (a : ℝ) ≤ 2 * Real.log L0 := by
    have h := Real.log_le_log ha_pos ha_le_L0_sq
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hloga_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
  have h2a2_n : 2 * a ^ 2 ≤ n := le_trans h2a2 hn_lo
  -- Step 1: `|log (muFn q a n) - a * log (n / C)| ≤ 2`:
  have hmu_a_diff : |Real.log (muFn q a n) - (a : ℝ) * Real.log ((n : ℝ) / (C : ℝ))| ≤ 2 := by
    have hch_n := log_choose_ge_sub ha1 h2a2_n
    have hch_n_ub : Real.log (n.choose a : ℝ) ≤ (a : ℝ) * L - Real.log (a.factorial : ℝ) := by
      have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith only [ha1, h2a2_n]))) (choose_le_pow_div_factorial n a)
      rwa [Real.log_div (pow_pos hn_pos a).ne' (Nat.cast_pos.mpr (Nat.factorial_pos a)).ne', Real.log_pow] at h
    have hch_C := log_choose_ge_sub ha1 h2a2
    have hch_C_ub : Real.log (C.choose a : ℝ) ≤ (a : ℝ) * L0 - Real.log (a.factorial : ℝ) := by
      have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith only [ha1, h2a2]))) (choose_le_pow_div_factorial C a)
      rwa [Real.log_div (pow_pos hC_pos a).ne' (Nat.cast_pos.mpr (Nat.factorial_pos a)).ne', Real.log_pow] at h
    have hmu_n_eq : Real.log (muFn q a n) = Real.log (n.choose a : ℝ) - q * (a.choose 2 : ℝ) := by
      unfold muFn
      rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith only [ha1, h2a2_n]))).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hmu_C_eq : Real.log (muFn q a C) = Real.log (C.choose a : ℝ) - q * (a.choose 2 : ℝ) := by
      unfold muFn
      rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith only [ha1, h2a2]))).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hlog_muC_lo : 0 ≤ Real.log (muFn q a C) := Real.log_nonneg hmu_ge1
    have hlog_muC_hi : Real.log (muFn q a C) ≤ 1 := by
      linarith only [Real.log_le_log (lt_of_lt_of_le zero_lt_one hmu_ge1) hmu_le2, Real.log_two_lt_d9]
    have h2a2_1 : 2 * (a : ℝ) ^ 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast h2a2_n)
    have h2a2_C1 : 2 * (a : ℝ) ^ 2 / (C : ℝ) ≤ 1 := (div_le_one hC_pos).mpr (by exact_mod_cast h2a2)
    rw [Real.log_div hn_pos.ne' hC_pos.ne', abs_le]
    constructor <;> linarith only [hch_n, hch_n_ub, hch_C, hch_C_ub, hmu_n_eq, hmu_C_eq,
      hlog_muC_lo, hlog_muC_hi, h2a2_1, h2a2_C1]
  -- Step 2: `|a * log(n / C) - L * x| = |(q * a / 2 - L) * x| ≤ 5 * log L0`:
  have hqa_L : |q * (a : ℝ) / 2 - L| ≤ 3 * Real.log L0 := by
    rw [abs_le] at hqa_sharp ⊢
    have h2div : 2 * Real.log L0 / L0 ≤ 1 := (div_le_one hL0_pos).mpr (by nlinarith only [hlogL0, hL0_qtr, hL0])
    constructor <;> linarith only [hqa_sharp.1, hqa_sharp.2, hL_ge, hL_le, hloga_le, hloga_nn, h2div, hlogL0_ge10]
  have hax_eq : (a : ℝ) * Real.log ((n : ℝ) / (C : ℝ)) = (q * (a : ℝ) / 2) * x := by
    dsimp only [x]; field_simp [hq0.ne']
  have hmu_a_div : |Real.log (muFn q a n) / L - x| ≤ 15 * Real.log L0 / L0 := by
    have hnum : |Real.log (muFn q a n) - L * x| ≤ 7 * Real.log L0 := by
      have h1 : Real.log (muFn q a n) - L * x = (Real.log (muFn q a n) - (a : ℝ) * Real.log ((n : ℝ) / (C : ℝ))) + (q * (a : ℝ) / 2 - L) * x := by
        rw [hax_eq]; ring
      rw [h1]
      have h2 := abs_add_le (Real.log (muFn q a n) - (a : ℝ) * Real.log ((n : ℝ) / (C : ℝ))) ((q * (a : ℝ) / 2 - L) * x)
      rw [abs_mul, abs_of_nonneg hx_nn] at h2
      have h3 : |q * (a : ℝ) / 2 - L| * x ≤ 3 * Real.log L0 * 2 := mul_le_mul hqa_L hx_hi hx_nn (by positivity)
      linarith only [h2, hmu_a_diff, h3, hlogL0_ge10]
    have heq : Real.log (muFn q a n) / L - x = (Real.log (muFn q a n) - L * x) / L := by field_simp [hL_pos.ne']
    rw [heq, abs_div, abs_of_pos hL_pos]
    calc |Real.log (muFn q a n) - L * x| / L
        ≤ (7 * Real.log L0) / L0 :=
          le_trans (div_le_div_of_nonneg_right hnum hL_pos.le) (div_le_div_of_nonneg_left (by positivity) hL0_pos hL_ge)
      _ ≤ 15 * Real.log L0 / L0 := div_le_div_of_nonneg_right (by linarith only [hlogL0_ge10]) hL0_pos.le
  -- Exact adjacent ratio helper: `muFn q (b + 1) n / muFn q b n = ((n - b) / (b + 1)) * exp(-q * b)`:
  have hstep_ratio : ∀ b : ℕ, 1 ≤ b → b + 1 ≤ a + 2 →
      Real.log (muFn q (b + 1) n) - Real.log (muFn q b n)
        = Real.log ((n - b : ℕ) : ℝ) - Real.log ((b + 1 : ℕ) : ℝ) - q * (b : ℝ) := fun b hb1 hb_hi => by
    have hbn : b + 1 ≤ n := by nlinarith only [ha12, h2a2_n, hb_hi]
    have hch_rel : (n.choose (b + 1) : ℝ) * ((b + 1 : ℕ) : ℝ) = (n.choose b : ℝ) * ((n - b : ℕ) : ℝ) := by
      exact_mod_cast (show n.choose (b + 1) * (b + 1) = n.choose b * (n - b) by
        have h := Nat.choose_succ_right_eq n b; linarith)
    have hch_b_pos : (0 : ℝ) < (n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hch_b1_pos : (0 : ℝ) < (n.choose (b + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
    have hnb_pos : (0 : ℝ) < ((n - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ch := congrArg Real.log hch_rel
    rw [Real.log_mul hch_b1_pos.ne' hb1_pos.ne', Real.log_mul hch_b_pos.ne' hnb_pos.ne'] at hlog_ch
    have hch2_eq : ((b + 1).choose 2 : ℝ) = (b.choose 2 : ℝ) + (b : ℝ) := by
      rw [choose_two_cast, choose_two_cast]; push_cast; ring
    unfold muFn
    rw [Real.log_mul hch_b1_pos.ne' (Real.exp_pos _).ne', Real.log_mul hch_b_pos.ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp, hch2_eq]
    linarith only [hlog_ch]
  -- Bound `log(n - b) ∈ [L - 1, L]` and `log(b + 1) ∈ [0, 3 log L0]` for `b ≤ a + 1`:
  have hnb_log : ∀ b : ℕ, b ≤ a + 1 → L - 1 ≤ Real.log ((n - b : ℕ) : ℝ) ∧ Real.log ((n - b : ℕ) : ℝ) ≤ L := fun b hb => by
    have hbn2 : 2 * b ≤ n := by nlinarith only [ha12, h2a2_n, hb]
    have hnb_pos : (0 : ℝ) < ((n - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    constructor
    · have h1 : (n : ℝ) / 2 ≤ ((n - b : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : b ≤ n)]
        have : 2 * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn2
        linarith only [this]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div hn_pos.ne' two_ne_zero] at h2; linarith only [h2, Real.log_two_lt_d9]
    · exact Real.log_le_log hnb_pos (by exact_mod_cast Nat.sub_le n b)
  have hlogb_bound : ∀ b : ℕ, 1 ≤ b → b ≤ a + 2 → 0 ≤ Real.log (b : ℝ) ∧ Real.log (b : ℝ) ≤ 2 * Real.log L0 + 1 := fun b hb1 hb_hi => by
    constructor
    · exact Real.log_nonneg (by exact_mod_cast hb1)
    · have hb_le : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (show b ≤ 2 * a by omega)
      have h1 := Real.log_le_log (Nat.cast_pos.mpr hb1) hb_le
      rw [Real.log_mul two_ne_zero ha_pos.ne'] at h1; linarith only [h1, hloga_le, Real.log_two_lt_d9]
  -- Step 3: `b = a - 1`: `log μ_{a-1}(n) - log μ_a(n) = q(a - 1) - log(n - a + 1) + log a = L + O(log L0)`:
  have hmu_am1_div : |Real.log (muFn q (a - 1) n) / L - (1 + x)| ≤ 15 * Real.log L0 / L0 := by
    have hsr := hstep_ratio (a - 1) (by omega) (by omega)
    rw [show a - 1 + 1 = a by omega] at hsr
    have hnb := hnb_log (a - 1) (by omega)
    have hba := hlogb_bound a ha1 (by omega)
    have hdiff_am1 : |(Real.log (muFn q (a - 1) n) - Real.log (muFn q a n)) - L| ≤ 5 * Real.log L0 := by
      have ha1_cast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha1, Nat.cast_one]
      rw [ha1_cast] at hsr
      have hqa_s := abs_le.mp hqa_sharp
      have h2div : 2 * Real.log L0 / L0 ≤ 1 := (div_le_one hL0_pos).mpr (by nlinarith only [hlogL0, hL0_qtr, hL0])
      rw [abs_le]
      constructor <;> linarith only [hsr, hnb.1, hnb.2, hba.1, hba.2, hqa_s.1, hqa_s.2, hL_ge, hL_le, hloga_le, hloga_nn, hq_le1, hq0, h2div, hlogL0_ge10]
    have hnum_am1 : |Real.log (muFn q (a - 1) n) - L * (1 + x)| ≤ 15 * Real.log L0 := by
      have hid : Real.log (muFn q (a - 1) n) - L * (1 + x)
          = ((Real.log (muFn q (a - 1) n) - Real.log (muFn q a n)) - L)
            + ((Real.log (muFn q a n) - (a : ℝ) * Real.log ((n : ℝ) / (C : ℝ)))
              + (q * (a : ℝ) / 2 - L) * x) := by rw [hax_eq]; ring
      rw [hid]
      have h1 := abs_add_le ((Real.log (muFn q (a - 1) n) - Real.log (muFn q a n)) - L)
        ((Real.log (muFn q a n) - (a : ℝ) * Real.log ((n : ℝ) / (C : ℝ))) + (q * (a : ℝ) / 2 - L) * x)
      have h2 := abs_add_le (Real.log (muFn q a n) - (a : ℝ) * Real.log ((n : ℝ) / (C : ℝ))) ((q * (a : ℝ) / 2 - L) * x)
      rw [abs_mul, abs_of_nonneg hx_nn] at h2
      have h3 : |q * (a : ℝ) / 2 - L| * x ≤ 3 * Real.log L0 * 2 := mul_le_mul hqa_L hx_hi hx_nn (by positivity)
      linarith only [h1, h2, hdiff_am1, hmu_a_diff, h3, hlogL0_ge10]
    have heq : Real.log (muFn q (a - 1) n) / L - (1 + x) = (Real.log (muFn q (a - 1) n) - L * (1 + x)) / L := by
      field_simp [hL_pos.ne']
    rw [heq, abs_div, abs_of_pos hL_pos]
    exact le_trans (div_le_div_of_nonneg_right hnum_am1 hL_pos.le) (div_le_div_of_nonneg_left (by positivity) hL0_pos hL_ge)
  -- Step 4: `b = a + 1`: `log μ_{a+1}(n) - log μ_a(n) ≤ -L + 5 log L0`:
  have hstep_ap1 : Real.log (muFn q (a + 1) n) - Real.log (muFn q a n) ≤ -L + 5 * Real.log L0 := by
    have hsr := hstep_ratio a ha1 (by omega)
    have hnb := hnb_log a (by omega)
    have hba1 := hlogb_bound (a + 1) (by omega) (by omega)
    have hqa_s := abs_le.mp hqa_sharp
    have h2div : 2 * Real.log L0 / L0 ≤ 1 := (div_le_one hL0_pos).mpr (by nlinarith only [hlogL0, hL0_qtr, hL0])
    linarith only [hsr, hnb.2, hba1.1, hqa_s.1, hL_ge, hL_le, hloga_le, h2div, hlogL0_ge10]
  have hmu_ap1_div : Real.log (muFn q (a + 1) n) / L ≤ x - 1 + 15 * Real.log L0 / L0 := by
    have hnum : Real.log (muFn q (a + 1) n) - L * (x - 1) ≤ 15 * Real.log L0 := by
      have h1 : Real.log (muFn q a n) - L * x ≤ 7 * Real.log L0 := by
        have hmu_s := abs_le.mp hmu_a_diff
        have hqa_s := abs_le.mp hqa_L
        have hid : Real.log (muFn q a n) - L * x
            = (Real.log (muFn q a n) - (a : ℝ) * Real.log ((n : ℝ) / (C : ℝ))) + (q * (a : ℝ) / 2 - L) * x := by rw [hax_eq]; ring
        have h3 : (q * (a : ℝ) / 2 - L) * x ≤ 3 * Real.log L0 * 2 := by nlinarith only [hqa_s.2, hx_nn, hx_hi, hlogL0_ge10]
        linarith only [hid, hmu_s.2, h3, hlogL0_ge10]
      linarith only [hstep_ap1, h1, hlogL0_ge10]
    have hdiv := div_le_div_of_nonneg_right hnum hL_pos.le
    have hle := div_le_div_of_nonneg_left (show 0 ≤ 15 * Real.log L0 by positivity) hL0_pos hL_ge
    have heq : (Real.log (muFn q (a + 1) n) - L * (x - 1)) / L = Real.log (muFn q (a + 1) n) / L - (x - 1) := by
      field_simp [hL_pos.ne']
    linarith only [hdiv, hle, heq]
  -- Step 5: `b = a + 2`: `log μ_{a+2}(n) - log μ_{a+1}(n) ≤ -L + 5 log L0`:
  have hmu_ap2_div : Real.log (muFn q (a + 2) n) / L ≤ x - 2 + 30 * Real.log L0 / L0 := by
    have hsr := hstep_ratio (a + 1) (by omega) (by omega)
    have hnb := hnb_log (a + 1) (by omega)
    have hba2 := hlogb_bound (a + 2) (by omega) (by omega)
    have hqa_s := abs_le.mp hqa_sharp
    have h2div : 2 * Real.log L0 / L0 ≤ 1 := (div_le_one hL0_pos).mpr (by nlinarith only [hlogL0, hL0_qtr, hL0])
    have hstep_ap2 : Real.log (muFn q (a + 2) n) - Real.log (muFn q (a + 1) n) ≤ -L + 5 * Real.log L0 := by
      rw [show a + 1 + 1 = a + 2 by omega] at hsr
      have hcast1 : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
      rw [hcast1] at hsr
      linarith only [hsr, hnb.2, hba2.1, hqa_s.1, hL_ge, hL_le, hloga_le, h2div, hlogL0_ge10, hq0,
        show q * ((a : ℝ) + 1) = q * (a : ℝ) + q by ring]
    have hdiv2 : Real.log (muFn q (a + 2) n) / L - Real.log (muFn q (a + 1) n) / L ≤ -1 + 15 * Real.log L0 / L0 := by
      rw [← sub_div]
      have h1 := div_le_div_of_nonneg_right hstep_ap2 hL_pos.le
      have h2 : (-L + 5 * Real.log L0) / L = -1 + 5 * Real.log L0 / L := by field_simp [hL_pos.ne']
      have h3 : 5 * Real.log L0 / L ≤ 15 * Real.log L0 / L0 :=
        le_trans (div_le_div_of_nonneg_left (by positivity) hL0_pos hL_ge)
          (div_le_div_of_nonneg_right (by linarith only [hlogL0_ge10]) hL0_pos.le)
      linarith only [h1, h2, h3]
    linarith only [hmu_ap1_div, hdiv2, show 15 * Real.log L0 / L0 + 15 * Real.log L0 / L0 = 30 * Real.log L0 / L0 by ring]
  exact ⟨hx_nn, hn_le_2C, hmu_a_div, hmu_am1_div, hmu_ap1_div, hmu_ap2_div⟩

/-! ### Part 5.2: Elementary Antiderivative `cycleG` & Two-Phase Integral Lower Bound -/

/-- Exact antiderivative of `(c₀ - x) * Real.exp (lam * x)` (ZERO `MeasureTheory.integral`!). -/
noncomputable def cycleG (lam c₀ x : ℝ) : ℝ :=
  ((1 + c₀ * lam - lam * x) * Real.exp (lam * x)) / lam ^ 2

lemma hasDerivAt_cycleG {lam : ℝ} (hlam : lam ≠ 0) (c₀ x : ℝ) :
    HasDerivAt (cycleG lam c₀) ((c₀ - x) * Real.exp (lam * x)) x := by
  unfold cycleG
  have h1 : HasDerivAt (fun y => 1 + c₀ * lam - lam * y) (-lam) x := by
    have := (hasDerivAt_const x (1 + c₀ * lam)).fun_sub ((hasDerivAt_id' x).const_mul lam)
    simpa using this
  have h2 : HasDerivAt (fun y => Real.exp (lam * y)) (Real.exp (lam * x) * lam) x := by
    have := ((hasDerivAt_id' x).const_mul lam).exp
    simpa [mul_comm] using this
  have h3 := (h1.mul h2).div_const (lam ^ 2)
  convert h3 using 1
  field_simp [hlam]; ring

/-- Elementary quadratic Taylor upper bound for `cycleG`: for `0 < lam ≤ log 2 / 2`, `|c₀| ≤ 1`,
`0 ≤ x₁ ≤ x₂ ≤ 11 / 10`: `cycleG lam c₀ x₂ - cycleG lam c₀ x₁ ≤ (c₀ - x₁) e^{lam x₁} (x₂ - x₁) + 3 (x₂ - x₁)^2`. -/
lemma cycleG_step_bound {lam c₀ x₁ x₂ : ℝ}
    (hlam0 : 0 < lam) (hlam_hi : lam ≤ Real.log 2 / 2) (hc0 : |c₀| ≤ 1)
    (hx1 : 0 ≤ x₁) (hx12 : x₁ ≤ x₂) (hx2 : x₂ ≤ 11 / 10) :
    cycleG lam c₀ x₂ - cycleG lam c₀ x₁
      ≤ (c₀ - x₁) * Real.exp (lam * x₁) * (x₂ - x₁) + 3 * (x₂ - x₁) ^ 2 := by
  -- Show `g(t) := cycleG lam c₀ t - (c₀ - x₁) e^{lam x₁} (t - x₁) - 3 (t - x₁)^2` is antitone on `[x₁, x₂]`!
  set g : ℝ → ℝ := fun t => cycleG lam c₀ t - (c₀ - x₁) * Real.exp (lam * x₁) * (t - x₁) - 3 * (t - x₁) ^ 2
  have hg_deriv : ∀ t, HasDerivAt g
      ((c₀ - t) * Real.exp (lam * t) - (c₀ - x₁) * Real.exp (lam * x₁) - 6 * (t - x₁)) t := fun t => by
    have h1 := hasDerivAt_cycleG hlam0.ne' c₀ t
    have h2 : HasDerivAt (fun y => (c₀ - x₁) * Real.exp (lam * x₁) * (y - x₁)) ((c₀ - x₁) * Real.exp (lam * x₁)) t := by
      have := ((hasDerivAt_id' t).sub_const x₁).const_mul ((c₀ - x₁) * Real.exp (lam * x₁))
      simpa using this
    have h3 : HasDerivAt (fun y => 3 * (y - x₁) ^ 2) (6 * (t - x₁)) t := by
      have := (((hasDerivAt_id' t).sub_const x₁).pow 2).const_mul (3 : ℝ)
      convert this using 1; ring
    exact (h1.fun_sub h2).fun_sub h3
  have hg_anti : AntitoneOn g (Set.Icc x₁ x₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x₁ x₂)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv]
    -- Bound `(c₀ - t) e^{lam t} - (c₀ - x₁) e^{lam x₁} ≤ 6 (t - x₁)` using MVT on `f'(y) = (c₀ - y) e^{lam y}`!
    set f' : ℝ → ℝ := fun y => (c₀ - y) * Real.exp (lam * y)
    have hf'_deriv : ∀ y, HasDerivAt f' ((lam * (c₀ - y) - 1) * Real.exp (lam * y)) y := fun y => by
      have ha : HasDerivAt (fun z => c₀ - z) (-1) y := by
        simpa using (hasDerivAt_const y c₀).fun_sub (hasDerivAt_id' y)
      have hb : HasDerivAt (fun z => Real.exp (lam * z)) (Real.exp (lam * y) * lam) y := by
        simpa [mul_comm] using ((hasDerivAt_id' y).const_mul lam).exp
      convert ha.mul hb using 1; ring
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope f' (fun y => (lam * (c₀ - y) - 1) * Real.exp (lam * y))
      ht.1 (fun y _ => (hf'_deriv y).continuousAt.continuousWithinAt) (fun y _ => hf'_deriv y)
    have hslope_le : (lam * (c₀ - ξ) - 1) * Real.exp (lam * ξ) ≤ 6 := by
      have hlam35 : lam ≤ 35 / 100 := by linarith only [hlam_hi, Real.log_two_lt_d9]
      have hξ_lo : 0 ≤ ξ := le_trans hx1 hξ.1.le
      have hξ_hi : ξ ≤ 11 / 10 := le_trans hξ.2.le (le_trans ht.2.le hx2)
      have hc0_ub : c₀ ≤ 1 := (abs_le.mp hc0).2
      have hfac : lam * (c₀ - ξ) - 1 ≤ 2 := by nlinarith only [hlam0, hlam35, hc0_ub, hξ_lo]
      have hexp : Real.exp (lam * ξ) ≤ 3 := by
        have h1 : lam * ξ ≤ 1 := by nlinarith only [hlam0, hlam35, hξ_lo, hξ_hi]
        exact le_trans (Real.exp_le_exp.mpr h1) (by linarith [Real.exp_one_lt_d9])
      by_cases hneg : lam * (c₀ - ξ) - 1 ≤ 0
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le) (by norm_num)
      · push Not at hneg
        nlinarith only [hfac, hexp, hneg, Real.exp_pos (lam * ξ)]
    have hdiff : f' t - f' x₁ = (lam * (c₀ - ξ) - 1) * Real.exp (lam * ξ) * (t - x₁) := by
      rw [hmv, div_mul_cancel₀ _ (by linarith only [ht.1] : t - x₁ ≠ 0)]
    dsimp only [f'] at hdiff
    nlinarith only [hdiff, hslope_le, ht.1]
  have hres := hg_anti ⟨le_rfl, hx12⟩ ⟨hx12, le_rfl⟩ hx12
  dsimp only [g] at hres
  simp only [sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hres
  linarith only [hres]

/-- Elementary Lipschitz bound `|cycleG lam c₀ y - cycleG lam c₀ x| ≤ 4 * |y - x|` on `[0, 11 / 10]`. -/
lemma cycleG_lipschitz {lam c₀ x y : ℝ}
    (hlam0 : 0 < lam) (hlam_hi : lam ≤ Real.log 2 / 2) (hc0 : |c₀| ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 11 / 10) (hy0 : 0 ≤ y) (hy1 : y ≤ 11 / 10) :
    |cycleG lam c₀ y - cycleG lam c₀ x| ≤ 4 * |y - x| := by
  have hbound : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 11 / 10 →
      |cycleG lam c₀ v - cycleG lam c₀ u| ≤ 4 * (v - u) := fun u v hu huv hv => by
    by_cases heq : u = v
    · subst heq; simp
    · have hlt : u < v := lt_of_le_of_ne huv heq
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (cycleG lam c₀)
        (fun z => (c₀ - z) * Real.exp (lam * z)) hlt
        (fun z _ => (hasDerivAt_cycleG hlam0.ne' c₀ z).continuousAt.continuousWithinAt)
        (fun z _ => hasDerivAt_cycleG hlam0.ne' c₀ z)
      have hdiff : cycleG lam c₀ v - cycleG lam c₀ u = (c₀ - ξ) * Real.exp (lam * ξ) * (v - u) := by
        rw [hmv, div_mul_cancel₀ _ (by linarith only [hlt] : v - u ≠ 0)]
      rw [hdiff, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (sub_pos.mpr hlt)]
      have hξ0 : 0 ≤ ξ := le_trans hu hξ.1.le
      have hξ1 : ξ ≤ 11 / 10 := le_trans hξ.2.le hv
      have habs_c : |c₀ - ξ| ≤ 22 / 10 := by
        rw [abs_le] at hc0 ⊢; constructor <;> linarith only [hc0.1, hc0.2, hξ0, hξ1]
      have hexp : Real.exp (lam * ξ) ≤ 17 / 10 := by
        have hlam35 : lam ≤ 35 / 100 := by linarith only [hlam_hi, Real.log_two_lt_d9]
        have hz : lam * ξ ≤ 4 / 10 := by nlinarith only [hlam0, hlam35, hξ0, hξ1]
        have h1 : Real.exp (lam * ξ) ≤ Real.exp (4 / 10) := Real.exp_le_exp.mpr hz
        have h2 : Real.exp (4 / 10 : ℝ) ≤ 17 / 10 := by
          have hb := Real.exp_bound (x := (4 / 10 : ℝ)) (n := 4) (by norm_num) (by norm_num)
          simp [Finset.sum_range_succ, Nat.factorial] at hb
          linarith only [(abs_le.mp hb).2]
        linarith only [h1, h2]
      have hprod : |c₀ - ξ| * Real.exp (lam * ξ) ≤ 4 := by nlinarith only [habs_c, hexp, Real.exp_pos (lam * ξ)]
      exact mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hlt.le)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hbound x y hx0 hxy hy1
  · rw [abs_sub_comm (cycleG lam c₀ y), abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hbound y x hy0 hyx hx1

/-- Exact two-phase antiderivative gain `≥ (3 / 4) * δ₀` from `weighted_cycle_integral_pos`. -/
lemma cycleG_two_phase_pos {lam a_c δ₀ : ℝ}
    (hlam0 : 0 < lam) (hlam_hi : lam ≤ Real.log 2 / 2)
    (ha0 : 0 < a_c) (ha_half : a_c < 1 / 2)
    (hδ0 : 0 < δ₀) (hδ_hi : δ₀ ≤ 1 / 50)
    (hκ_nn : 0 ≤ 1 / 2 - a_c - δ₀)
    (hregime : lam ≤ δ₀ / 2 ∨ a_c ≤ 1 / 100) :
    let κ := 1 / 2 - a_c - δ₀
    (3 / 4 : ℝ) * δ₀
      ≤ (cycleG lam (-a_c) κ - cycleG lam (-a_c) 0) + (cycleG lam (1 - a_c) 1 - cycleG lam (1 - a_c) κ) := by
  intro κ
  have hmain := weighted_cycle_integral_pos hlam0 hlam_hi ha0 ha_half hδ0 hδ_hi hκ_nn hregime
  have hid : (cycleG lam (-a_c) κ - cycleG lam (-a_c) 0) + (cycleG lam (1 - a_c) 1 - cycleG lam (1 - a_c) κ)
      = ((1 - a_c * lam) * (Real.exp lam - 1) - lam * Real.exp (lam * κ)) / lam ^ 2 := by
    unfold cycleG; simp only [mul_zero, Real.exp_zero, mul_one]; field_simp [hlam0.ne']; ring
  rw [hid, le_div_iff₀ (sq_pos_of_pos hlam0)]
  exact hmain

/-! ### Part 5.3: Shared Deterministic Cycle-Telescoping Engine (Both `G(n, p)` & `G(n, m)`) -/

/-- Elementary 12-line chain-crossing lemma: advancing `m ↦ step m` from `m₀` until `target ≤ m₁`
preserves any step-invariant `P` and monotone shifted potential `Φ`, with overshoot `≤ Δ_max`. -/
lemma exists_chain_crossing {step : ℕ → ℕ} {target Δ_max : ℕ} {P : ℕ → Prop} {Φ : ℕ → ℝ}
    (hstep_inc : ∀ m, m < target → P m → m < step m)
    (hstep_le : ∀ m, m < target → P m → step m ≤ m + Δ_max)
    (hstep_P : ∀ m, m < target → P m → P (step m))
    (hstep_Φ : ∀ m, m < target → P m → Φ m ≤ Φ (step m))
    {m₀ : ℕ} (hm0_le : m₀ ≤ target + Δ_max) (hP0 : P m₀) :
    ∃ m₁ : ℕ, target ≤ m₁ ∧ m₁ ≤ target + Δ_max ∧ P m₁ ∧ Φ m₀ ≤ Φ m₁ := by
  have hgen : ∀ k : ℕ, ∀ m : ℕ, target - m ≤ k → m ≤ target + Δ_max → P m →
      ∃ m₁ : ℕ, target ≤ m₁ ∧ m₁ ≤ target + Δ_max ∧ P m₁ ∧ Φ m ≤ Φ m₁ := by
    intro k; induction k with
    | zero =>
      intro m htm hm_le hPm
      exact ⟨m, by omega, hm_le, hPm, le_rfl⟩
    | succ k ih =>
      intro m htm hm_le hPm
      by_cases hlt : m < target
      · have hinc := hstep_inc m hlt hPm
        have hle := hstep_le m hlt hPm
        have hP' := hstep_P m hlt hPm
        have hΦ' := hstep_Φ m hlt hPm
        obtain ⟨m₁, hm1_ge, hm1_le, hPm1, hΦ1⟩ := ih (step m) (by omega) (by omega) hP'
        exact ⟨m₁, hm1_ge, hm1_le, hPm1, le_trans hΦ' hΦ1⟩
      · exact ⟨m, by omega, hm_le, hPm, le_rfl⟩
  exact hgen (target - m₀) m₀ le_rfl hm0_le hP0

set_option maxHeartbeats 800000 in
/-- **Single-Cycle Telescoping Gain (`139A §4.5` + `140A §2.7 B7`):**
For any complete cycle `[C_a, C_{a+1}] ⊆ [N / L_N^7, N - N^{1/2}]`, starting at `m₀ ∈ [C_a, C_a + N^{1/3}]`,
if every Phase-1 step (`b = a - 1`) and Phase-2 step (`b = a`) with `r(m) = ⌊m^{w_step}⌋₊` satisfies the
deterministic interval step `s(m + r * b) ≤ s(m) + ℓ(m) + r`, then there exists
`m₂ ∈ [C_{a+1}, C_{a+1} + N^{1/3}]` with
`D(m₂) - D(m₀) ≥ (1 / 2) * δ₀ * (C_a * (q / 2) / a^2)` where `D(m) := T_curve N q m - s m`! -/
lemma telescoping_single_cycle {N a m₀ : ℕ} {q δ₀ w_step : ℝ} {s ℓ : ℕ → ℕ}
    (ha12 : 12 ≤ a) (hq0 : 0 < q) (hq1 : q ≤ Real.log 2)
    (hδ0 : 0 < δ₀) (hδ_hi : δ₀ ≤ 1 / 50)
    (hLN : (10 : ℝ) ^ 10 ≤ Real.log (N : ℝ))
    (hLN_δ : (10 : ℝ) ^ 16 / δ₀ ^ 2 ≤ Real.log (N : ℝ))
    (hN_rpow : (10 : ℝ) ^ 6 * (Real.log (N : ℝ)) ^ 10 ≤ (N : ℝ) ^ (δ₀ / 8))
    (hM_lo : (N : ℝ) / (Real.log (N : ℝ)) ^ 7 ≤ (cycleStart q a : ℝ))
    (hC'_hi : (cycleStart q (a + 1) : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ))
    (hqLN : 4 < q * Real.log (N : ℝ))
    (hκ_ge : 4 * δ₀ ≤ 1 / 2 - 2 / (q * Real.log (N : ℝ)) - δ₀)
    (hw_eq : w_step = (1 / 2 - 2 / (q * Real.log (N : ℝ)) - δ₀) / 2 - δ₀ / 4)
    (hm0_ge : cycleStart q a ≤ m₀) (hm0_le : m₀ ≤ cycleStart q a + ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊)
    (hℓ_le : ∀ m, cycleStart q a ≤ m → m ≤ N → (ℓ m : ℝ) ≤ (m : ℝ) ^ (w_step - 3 * δ₀ / 4))
    (hstep1 : ∀ m, cycleStart q a ≤ m → m ≤ cycleStart q (a + 1) →
      (2 / q) * Real.log ((m : ℝ) / (cycleStart q a : ℝ)) < 1 / 2 - 2 / (q * Real.log (N : ℝ)) - δ₀ →
      let r := ⌊(m : ℝ) ^ w_step⌋₊
      s (m + r * (a - 1)) ≤ s m + ℓ m + r)
    (hstep2 : ∀ m, cycleStart q a ≤ m → m ≤ cycleStart q (a + 1) →
      1 / 2 - 2 / (q * Real.log (N : ℝ)) - δ₀ ≤ (2 / q) * Real.log ((m : ℝ) / (cycleStart q a : ℝ)) →
      let r := ⌊(m : ℝ) ^ w_step⌋₊
      s (m + r * a) ≤ s m + ℓ m + r) :
    ∃ m₂ : ℕ, cycleStart q (a + 1) ≤ m₂ ∧ m₂ ≤ cycleStart q (a + 1) + ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ ∧
      (1 / 2 : ℝ) * δ₀ * ((cycleStart q a : ℝ) * (q / 2) / (a : ℝ) ^ 2)
        ≤ (T_curve N q (m₂ : ℝ) - (s m₂ : ℝ)) - (T_curve N q (m₀ : ℝ) - (s m₀ : ℝ)) := by
  set C := cycleStart q a
  set C' := cycleStart q (a + 1)
  set LN := Real.log (N : ℝ)
  set L0 := Real.log (C : ℝ)
  set lam := q / 2
  set a_c := 2 / (q * LN)
  set κ := 1 / 2 - a_c - δ₀
  set Δ_max := ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊
  have hLN_pos : 0 < LN := by linarith only [hLN]
  have hlam0 : 0 < lam := by positivity
  have hlam_hi : lam ≤ Real.log 2 / 2 := by dsimp only [lam]; linarith only [hq1]
  have ha_c0 : 0 < a_c := by positivity
  have ha_c_half : a_c < 1 / 2 := by
    dsimp only [a_c]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith only [hqLN]
  have hκ_nn : 0 ≤ κ := by linarith only [hκ_ge, hδ0]
  have hκ_le : κ ≤ 1 / 2 := by dsimp only [κ]; linarith only [ha_c0, hδ0]
  have hw_ge_δ : δ₀ ≤ w_step := by rw [hw_eq]; linarith only [hκ_ge, hδ0]
  have hw_le_qtr : w_step ≤ 1 / 4 - δ₀ / 4 := by rw [hw_eq]; dsimp only [κ]; linarith only [ha_c0, hδ0]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    by_contra h; push Not at h
    have h0 : N = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg N)
    subst h0; simp [LN] at hLN; linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have h := Real.exp_le_exp.mpr hLN; rw [Real.exp_log hN_pos] at h
    exact le_trans (by linarith [Real.add_one_le_exp ((10 : ℝ) ^ 10)]) h
  have hLN_log_le : Real.log LN ≤ LN ^ (1 / 4 : ℝ) := log_le_rpow_quarter (by linarith only [hLN])
  have hLN_qtr : LN ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * LN := by
    have h34 : (100000 : ℝ) ≤ LN ^ (3 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN]) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [h, heq]
    have hsp : LN ^ (1 / 4 : ℝ) * LN ^ (3 / 4 : ℝ) = LN := by rw [← Real.rpow_add hLN_pos]; norm_num
    nlinarith only [h34, hsp, Real.rpow_pos_of_pos hLN_pos (1 / 4 : ℝ)]
  have hC_pos : (0 : ℝ) < (C : ℝ) := lt_of_lt_of_le (by positivity) hM_lo
  have hC_le_N : (C : ℝ) ≤ (N : ℝ) := by
    -- `C ≤ C'`? Wait: first show `L0 ≥ LN - 7 log LN ≥ LN / 2 ≥ 10^8`!
    -- Wait: we only know `C' + N^{1/2} ≤ N` and `C ≥ N / LN^7`, so we need `C ≤ N`? Wait: if `C > N`, we can get `L0 ≥ LN - 7 log LN` right away from `hM_lo`, and then `C < C' ≤ N`!
    -- Let's prove `L0 ≥ LN - 7 * log LN` FIRST (needs only `hM_lo`)!
    have hL0_ge_LN7 : LN - 7 * Real.log LN ≤ L0 := by
      have h := Real.log_le_log (by positivity) hM_lo
      rw [Real.log_div hN_pos.ne' (pow_pos hLN_pos 7).ne', Real.log_pow] at h
      push_cast at h; exact h
    have hL0_ge : (10 : ℝ) ^ 8 ≤ L0 := by nlinarith only [hL0_ge_LN7, hLN_log_le, hLN_qtr, hLN]
    have hqL0 : 3 ≤ q * L0 := by
      have h1 : (8 / 10 : ℝ) * LN ≤ L0 := by nlinarith only [hL0_ge_LN7, hLN_log_le, hLN_qtr, hLN]
      nlinarith only [h1, hqLN, hq0]
    obtain ⟨_, _, _, _, _, _, hC_lt_C', _, _⟩ := cycleStart_spec ha12 hq0 hq1 hL0_ge hqL0
    have hC'_le_N : (C' : ℝ) ≤ (N : ℝ) := by linarith only [hC'_hi, Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ)]
    have : (C : ℝ) < (C' : ℝ) := by exact_mod_cast hC_lt_C'
    linarith only [this, hC'_le_N]
  have hL0_ge_LN7 : LN - 7 * Real.log LN ≤ L0 := by
    have h := Real.log_le_log (by positivity) hM_lo
    rw [Real.log_div hN_pos.ne' (pow_pos hLN_pos 7).ne', Real.log_pow] at h
    push_cast at h; exact h
  have hL0_le_LN : L0 ≤ LN := Real.log_le_log hC_pos hC_le_N
  have hL0_ge_half : LN / 2 ≤ L0 := by nlinarith only [hL0_ge_LN7, hLN_log_le, hLN_qtr, hLN]
  have hL0 : (10 : ℝ) ^ 8 ≤ L0 := by linarith only [hL0_ge_half, hLN]
  have hL0_pos : 0 < L0 := by linarith only [hL0]
  have hqL0 : 3 ≤ q * L0 := by
    have h1 : (8 / 10 : ℝ) * LN ≤ L0 := by nlinarith only [hL0_ge_LN7, hLN_log_le, hLN_qtr, hLN]
    nlinarith only [h1, hqLN, hq0]
  obtain ⟨h2a2, _, _, ha_lo, ha_hi, _, hC_lt_C', hC'_le_2C, hC'_x⟩ :=
    cycleStart_spec ha12 hq0 hq1 hL0 hqL0
  have ha1 : 1 ≤ a := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have ha_le_LN2 : (a : ℝ) ≤ LN ^ 2 := by
    have h1 : (25 / 10 : ℝ) * L0 / q ≤ LN ^ 2 := by
      rw [div_le_iff₀ hq0]; nlinarith only [hL0_le_LN, hqLN, hLN_pos]
    exact le_trans ha_hi h1
  have ha_ge_L0 : L0 ≤ (a : ℝ) := by
    have hq_le1 : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
    have h1 : (15 / 10 : ℝ) * L0 ≤ (15 / 10 : ℝ) * L0 / q := (le_div_iff₀ hq0).mpr (by nlinarith only [hq_le1, hL0_pos])
    linarith only [ha_lo, h1, hL0_pos]
  -- Useful small-error bounds in terms of `δ₀` and `LN`:
  have hlogLN_div : Real.log LN / L0 ≤ δ₀ / 10000 := by
    rw [div_le_iff₀ hL0_pos]
    have h1 : (10000 : ℝ) / δ₀ * Real.log LN ≤ LN / 2 := by
      -- Since `Real.log LN ≤ (1 / 100000) * LN` and `LN ≥ 10^8 / δ₀^2`? Even better: `√LN ≥ 10^4 / δ₀` and `log LN ≤ LN^{1/4} ≤ √LN / 100`!
      have hsqLN_ge : (10 : ℝ) ^ 4 / δ₀ ≤ Real.sqrt LN := by
        rw [Real.le_sqrt (by positivity) hLN_pos.le, div_pow]
        have h1 : ((10 : ℝ) ^ 4) ^ 2 / δ₀ ^ 2 ≤ (10 : ℝ) ^ 16 / δ₀ ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg δ₀)
        linarith only [h1, hLN_δ]
      have hqtr_le_sq : LN ^ (1 / 4 : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt LN := by
        rw [Real.sqrt_eq_rpow]
        have hsp : LN ^ (1 / 4 : ℝ) * LN ^ (1 / 4 : ℝ) = LN ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hLN_pos]; norm_num
        have h100 : (100 : ℝ) ≤ LN ^ (1 / 4 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity) (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN]) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (1 / 4 : ℝ) = (100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith only [h, heq]
        nlinarith only [hsp, h100, Real.rpow_pos_of_pos hLN_pos (1 / 4 : ℝ)]
      have hsq_sq : Real.sqrt LN * Real.sqrt LN = LN := Real.mul_self_sqrt hLN_pos.le
      have hprod1 : (10000 : ℝ) / δ₀ * Real.log LN ≤ ((100 : ℝ) / δ₀) * Real.sqrt LN := by
        have hm := mul_le_mul_of_nonneg_left (le_trans hLN_log_le hqtr_le_sq) (show 0 ≤ (10000 : ℝ) / δ₀ by positivity)
        linarith only [hm, show (10000 : ℝ) / δ₀ * ((1 / 100 : ℝ) * Real.sqrt LN) = (100 / δ₀) * Real.sqrt LN by ring]
      have h100_le : (100 : ℝ) / δ₀ ≤ Real.sqrt LN / 2 := by
        have h1 : (100 : ℝ) / δ₀ ≤ ((10 : ℝ) ^ 4 / δ₀) / 2 := by
          rw [div_div, div_le_div_iff₀ hδ0 (by positivity)]; linarith only [hδ0]
        linarith only [h1, hsqLN_ge]
      nlinarith only [hprod1, h100_le, hsq_sq, Real.sqrt_pos.mpr hLN_pos]
    have hm := mul_le_mul_of_nonneg_left h1 hδ0.le
    rw [show δ₀ * (10000 / δ₀ * Real.log LN) = 10000 * Real.log LN by field_simp [hδ0.ne']] at hm
    nlinarith only [hm, hL0_ge_half, hδ0]
  have hlogL0_div : Real.log L0 / L0 ≤ δ₀ / 10000 :=
    le_trans (div_le_div_of_nonneg_right (Real.log_le_log hL0_pos hL0_le_LN) hL0_pos.le) hlogLN_div
  have hinv_sqrtL0 : 200000 / Real.sqrt L0 ≤ δ₀ / 200 := by
    have hsqL0_ge : (4 * (10 : ℝ) ^ 7) / δ₀ ≤ Real.sqrt L0 := by
      rw [Real.le_sqrt (by positivity) hL0_pos.le, div_pow]
      have h1 : (4 * (10 : ℝ) ^ 7) ^ 2 / δ₀ ^ 2 ≤ (10 : ℝ) ^ 16 / (2 * δ₀ ^ 2) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hδ0) (by positivity)]
        have hsq_nn : 0 ≤ δ₀ ^ 2 := sq_nonneg δ₀
        nlinarith only [hsq_nn]
      have h2 : (10 : ℝ) ^ 16 / (2 * δ₀ ^ 2) ≤ L0 := by
        have := div_le_div_of_nonneg_right hLN_δ (show (0 : ℝ) ≤ 2 by norm_num)
        rw [div_div, mul_comm (δ₀ ^ 2) 2] at this; linarith only [this, hL0_ge_half]
      linarith only [h1, h2]
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hL0_pos) (by norm_num)]
    have hm := mul_le_mul_of_nonneg_left hsqL0_ge hδ0.le
    rw [show δ₀ * (4 * (10 : ℝ) ^ 7 / δ₀) = 4 * (10 : ℝ) ^ 7 by field_simp [hδ0.ne']] at hm
    linarith only [hm]
  -- Useful `m`-step bounds for any `m ∈ [C, C' + Δ_max]`:
  have hN_half_ge : (N : ℝ) ^ (1 / 3 : ℝ) * (10 : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hsp : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have h16 : (10 : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 : (N : ℝ) ^ (δ₀ / 8) ≤ (N : ℝ) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hδ_hi])
      have h2 : (10 : ℝ) ^ 4 ≤ (10 : ℝ) ^ 6 * LN ^ 10 := by
        have h10 : (1 : ℝ) ≤ LN ^ 10 := one_le_pow₀ (by linarith only [hLN])
        nlinarith only [h10]
      linarith only [h1, h2, hN_rpow]
    nlinarith only [hsp, h16, Real.rpow_pos_of_pos hN_pos (1 / 3 : ℝ)]
  have hΔ_le_rpow : (Δ_max : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hΔ_div_C : (Δ_max : ℝ) / (C : ℝ) ≤ (q / 2) * (δ₀ / 10000) := by
    -- `(Δ_max / C) ≤ N^{1/3} * LN^7 / N = LN^7 / N^{2/3} ≪ q * δ₀`:
    have h1 : (Δ_max : ℝ) / (C : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) / ((N : ℝ) / LN ^ 7) :=
      le_trans (div_le_div_of_nonneg_right hΔ_le_rpow hC_pos.le)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hM_lo)
    have h2 : (N : ℝ) ^ (1 / 3 : ℝ) / ((N : ℝ) / LN ^ 7) = LN ^ 7 / (N : ℝ) ^ (2 / 3 : ℝ) := by
      have hsp : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      field_simp [hN_pos.ne', (pow_pos hLN_pos 7).ne', (Real.rpow_pos_of_pos hN_pos (2 / 3 : ℝ)).ne']
      linarith only [hsp, show (N : ℝ) ^ (1 / 3 : ℝ) * LN ^ 7 * (N : ℝ) ^ (2 / 3 : ℝ) = ((N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) * LN ^ 7 by ring]
    have h3 : LN ^ 7 / (N : ℝ) ^ (2 / 3 : ℝ) ≤ (q / 2) * (δ₀ / 10000) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hN_pos (2 / 3 : ℝ))]
      have hq_ge : 4 / LN ≤ q := (div_le_iff₀ hLN_pos).mpr (by linarith only [hqLN])
      have hN23 : (10 : ℝ) ^ 6 * LN ^ 10 ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
        le_trans hN_rpow (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hδ_hi]))
      have hδ_ge : (10 : ℝ) ^ 4 / LN ≤ δ₀ := by
        --Wait: `10^16 / δ₀^2 ≤ LN` → `10^8 / √LN ≤ δ₀`, and `1 / LN ≤ 1 / √LN`!
        have h1' : (10 : ℝ) ^ 16 / LN ≤ δ₀ ^ 2 := by
          rw [div_le_iff₀ hLN_pos]; have := (div_le_iff₀ (sq_pos_of_pos hδ0)).mp hLN_δ; linarith only [this]
        have h2' : ((10 : ℝ) ^ 4 / LN) ^ 2 ≤ (10 : ℝ) ^ 16 / LN := by
          rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hLN_pos) hLN_pos]
          have : (10 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 16 * LN := by nlinarith only [hLN]
          nlinarith only [this, hLN_pos]
        have hsq : ((10 : ℝ) ^ 4 / LN) ^ 2 ≤ δ₀ ^ 2 := le_trans h2' h1'
        nlinarith only [hsq, hδ0, show (0 : ℝ) ≤ (10 : ℝ) ^ 4 / LN by positivity]
      have hprod : (2 / LN) * ((10 : ℝ) ^ 4 / LN / 10000) ≤ (q / 2) * (δ₀ / 10000) :=
        mul_le_mul (by linarith only [hq_ge, show (2 : ℝ) / LN = (4 / LN) / 2 by ring]) (div_le_div_of_nonneg_right hδ_ge (by norm_num)) (by positivity) (by positivity)
      have hLHS : LN ^ 7 ≤ ((2 / LN) * ((10 : ℝ) ^ 4 / LN / 10000)) * ((10 : ℝ) ^ 6 * LN ^ 10) := by
        have heq : ((2 / LN) * ((10 : ℝ) ^ 4 / LN / 10000)) * ((10 : ℝ) ^ 6 * LN ^ 10) = 2 * (10 : ℝ) ^ 6 * LN ^ 8 := by
          field_simp [hLN_pos.ne']; ring
        rw [heq]; have h7 : (0 : ℝ) ≤ LN ^ 7 := by positivity
        nlinarith only [hLN, h7, show LN ^ 8 = LN * LN ^ 7 by ring]
      exact le_trans hLHS (mul_le_mul hprod hN23 (by positivity) (by positivity))
    linarith only [h1, h2, h3]
  -- Define dimensionless coordinate `x_fn m := (2 / q) * log (m / C)` and `D m := T_curve N q m - s m`:
  let x_fn : ℕ → ℝ := fun m => (2 / q) * Real.log ((m : ℝ) / (C : ℝ))
  let D : ℕ → ℝ := fun m => T_curve N q (m : ℝ) - (s m : ℝ)
  let r_fn : ℕ → ℕ := fun m => ⌊(m : ℝ) ^ w_step⌋₊
  -- Common per-step helper for BOTH Phase 1 (`b = a - 1`, `c₀ = -a_c`) and Phase 2 (`b = a`, `c₀ = 1 - a_c`):
  have hstep_common : ∀ (m b : ℕ) (c₀ : ℝ),
      C ≤ m → m ≤ C' → (b = a - 1 ∨ b = a) →
      (b = a - 1 → c₀ = -a_c ∧ x_fn m < κ) →
      (b = a → c₀ = 1 - a_c ∧ κ ≤ x_fn m) →
      s (m + r_fn m * b) ≤ s m + ℓ m + r_fn m →
      let m' := m + r_fn m * b
      m < m' ∧ m' ≤ m + Δ_max ∧
      (D m - ((C : ℝ) * lam / (a : ℝ) ^ 2) * cycleG lam c₀ (x_fn m) + (δ₀ / 10) * ((m : ℝ) / (a : ℝ) ^ 2))
        ≤ (D m' - ((C : ℝ) * lam / (a : ℝ) ^ 2) * cycleG lam c₀ (x_fn m') + (δ₀ / 10) * ((m' : ℝ) / (a : ℝ) ^ 2)) := by
    intro m b c₀ hm_lo hm_hi hb_cases hph1 hph2 hs_step
    dsimp only
    set r := r_fn m
    set m' := m + r * b
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hC_pos (by exact_mod_cast hm_lo)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : (1 : ℝ) ≤ (C : ℝ) := by
        obtain ⟨_, hsq, _, _⟩ := n_ge_of_log_ge (n := C) hL0 hqL0
        nlinarith only [hL0, hsq]
      exact le_trans this (by exact_mod_cast hm_lo)
    have hm_le_N : m ≤ N := by
      have h1 : (C' : ℝ) ≤ (N : ℝ) := by linarith only [hC'_hi, Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ)]
      have h2 : C' ≤ N := by exact_mod_cast h1
      omega
    have hm_le_2C : m ≤ 2 * C := le_trans hm_hi hC'_le_2C
    have hL_m_ge : L0 ≤ Real.log (m : ℝ) := Real.log_le_log hC_pos (by exact_mod_cast hm_lo)
    have hL_m_le : Real.log (m : ℝ) ≤ LN := Real.log_le_log hm_pos (by exact_mod_cast hm_le_N)
    have hL_m_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hL0_pos hL_m_ge
    have hxm_nn : 0 ≤ x_fn m := by
      dsimp only [x_fn]; exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hC_pos).mpr (by exact_mod_cast hm_lo)))
    have hxm_le_C' : x_fn m ≤ x_fn C' := by
      dsimp only [x_fn]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hm_pos hC_pos) (div_le_div_of_nonneg_right (by exact_mod_cast hm_hi) hC_pos.le)) (by positivity)
    have hxC'_le : x_fn C' ≤ 1 + δ₀ / 500 := by
      have h1 := (abs_le.mp hC'_x).2
      dsimp only [x_fn]; linarith only [h1, hlogL0_div, show 20 * Real.log L0 / L0 = 20 * (Real.log L0 / L0) by ring]
    have hxm_le101 : x_fn m ≤ 1 + δ₀ / 500 := le_trans hxm_le_C' hxC'_le
    have hxm_le2 : x_fn m ≤ 2 := by linarith only [hxm_le101, hδ_hi]
    -- Show `1 ≤ r` and `r * b ≤ m^{1/3}` and `r * b ≤ Δ_max`:
    have hm_rpow_ge : (10 : ℝ) ^ 4 * LN ^ 5 ≤ (m : ℝ) ^ (δ₀ / 4) := by
      -- Since `m ≥ N / LN^7`, `m^{δ₀/4} ≥ N^{δ₀/4} / LN^{7 δ₀/4} ≥ N^{δ₀/4} / LN ≥ N^{δ₀/8} * N^{δ₀/8} / LN ≥ 10^6 LN^9`:
      have hm_ge_N : (N : ℝ) / LN ^ 7 ≤ (m : ℝ) := le_trans hM_lo (by exact_mod_cast hm_lo)
      have h1 : ((N : ℝ) / LN ^ 7) ^ (δ₀ / 4) ≤ (m : ℝ) ^ (δ₀ / 4) :=
        Real.rpow_le_rpow (by positivity) hm_ge_N (by positivity)
      rw [Real.div_rpow hN_pos.le (by positivity)] at h1
      have hden : (LN ^ 7) ^ (δ₀ / 4) ≤ LN := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLN_pos.le]
        calc LN ^ ((7 : ℝ) * (δ₀ / 4)) ≤ LN ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hLN]) (by linarith only [hδ_hi])
          _ = LN := Real.rpow_one LN
      have hnum : (N : ℝ) ^ (δ₀ / 4) = (N : ℝ) ^ (δ₀ / 8) * (N : ℝ) ^ (δ₀ / 8) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      have hN8_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (δ₀ / 8) := Real.one_le_rpow hN_ge1 (by positivity)
      have hnum_ge : (10 : ℝ) ^ 6 * LN ^ 10 ≤ (N : ℝ) ^ (δ₀ / 4) := by nlinarith only [hnum, hN_rpow, hN8_ge1]
      have hdiv : (10 : ℝ) ^ 6 * LN ^ 9 ≤ (N : ℝ) ^ (δ₀ / 4) / (LN ^ 7) ^ (δ₀ / 4) := by
        calc (10 : ℝ) ^ 6 * LN ^ 9 = ((10 : ℝ) ^ 6 * LN ^ 10) / LN := by field_simp [hLN_pos.ne']
          _ ≤ (N : ℝ) ^ (δ₀ / 4) / LN := div_le_div_of_nonneg_right hnum_ge hLN_pos.le
          _ ≤ (N : ℝ) ^ (δ₀ / 4) / (LN ^ 7) ^ (δ₀ / 4) :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (pow_pos hLN_pos 7) _) hden
      have hLN4 : (1 : ℝ) ≤ LN ^ 4 := one_le_pow₀ (by linarith only [hLN])
      have hLN5_nn : (0 : ℝ) ≤ LN ^ 5 := by positivity
      have h59 : LN ^ 5 * LN ^ 4 = LN ^ 9 := by ring
      nlinarith only [h1, hdiv, hLN4, hLN5_nn, h59]
    have hr_pos_real : (10 : ℝ) ^ 4 * LN ^ 5 ≤ (m : ℝ) ^ w_step :=
      le_trans hm_rpow_ge (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hw_ge_δ, hδ0]))
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by
      have h1 : (1 : ℝ) ≤ LN ^ 5 := one_le_pow₀ (by linarith only [hLN])
      nlinarith only [hr_pos_real, h1])).ne'
    have hr_le : (r : ℝ) ≤ (m : ℝ) ^ w_step := Nat.floor_le (by positivity)
    have hr_ge : (m : ℝ) ^ w_step / 2 ≤ (r : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((m : ℝ) ^ w_step)
      have h1 : (2 : ℝ) ≤ (m : ℝ) ^ w_step := by
        have : (1 : ℝ) ≤ LN ^ 5 := one_le_pow₀ (by linarith only [hLN]); nlinarith only [hr_pos_real, this]
      linarith only [hfl, h1]
    have hb12 : 12 ≤ b := by
      -- Since `a ≥ L0 ≥ 10^8`, `a - 1 ≥ 12`!
      have ha20 : 20 ≤ a := by exact_mod_cast (show (20 : ℝ) ≤ (a : ℝ) by linarith only [ha_ge_L0, hL0])
      rcases hb_cases with rfl | rfl <;> omega
    have hb_le_a : b ≤ a := by rcases hb_cases with rfl | rfl <;> omega
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrb_le_m13 : ((r * b : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by
      push_cast
      have hb_le : (b : ℝ) ≤ LN ^ 2 := le_trans (by exact_mod_cast hb_le_a) ha_le_LN2
      have hsp : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 12 : ℝ) = (m : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have hr_14 : (r : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
        le_trans hr_le (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hw_le_qtr, hδ0]))
      have hb_112 : (b : ℝ) ≤ (m : ℝ) ^ (1 / 12 : ℝ) := by
        have h1 : (m : ℝ) ^ (δ₀ / 4) ≤ (m : ℝ) ^ (1 / 12 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hδ_hi])
        have h2 : LN ^ 2 ≤ (10 : ℝ) ^ 4 * LN ^ 5 := by
          have : (1 : ℝ) ≤ LN ^ 3 := one_le_pow₀ (by linarith only [hLN])
          nlinarith only [this, sq_nonneg LN, show LN ^ 2 * LN ^ 3 = LN ^ 5 by ring]
        linarith only [hb_le, h2, hm_rpow_ge, h1]
      nlinarith only [hr_14, hb_112, hsp, Real.rpow_pos_of_pos hm_pos (1 / 4 : ℝ), Real.rpow_pos_of_pos hm_pos (1 / 12 : ℝ)]
    have hrb_le_Δ : r * b ≤ Δ_max := by
      have h1 : ((r * b : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
        le_trans hrb_le_m13 (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hm_le_N) (by positivity))
      exact Nat.le_floor h1
    have hm'_le_N : m' ≤ N := by
      have h1 : (m' : ℝ) ≤ (C' : ℝ) + (N : ℝ) ^ (1 / 3 : ℝ) := by
        have hm'R : (m' : ℝ) = (m : ℝ) + ((r * b : ℕ) : ℝ) := by dsimp only [m']; push_cast; ring
        have hrb_N : ((r * b : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
          le_trans hrb_le_m13 (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hm_le_N) (by positivity))
        have hmC' : (m : ℝ) ≤ (C' : ℝ) := by exact_mod_cast hm_hi
        linarith only [hm'R, hrb_N, hmC']
      have h2 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      exact_mod_cast (by linarith only [h1, h2, hC'_hi] : (m' : ℝ) ≤ (N : ℝ))
    have hm_lt_m' : m < m' := by dsimp only [m']; nlinarith only [hr1, hb12]
    have hm'_le_mΔ : m' ≤ m + Δ_max := by dsimp only [m']; omega
    -- Apply `muFn_in_cycle` at `m` to get `log (muFn q b m) / L_m`:
    obtain ⟨_, _, hmu_a, hmu_am1, _, _⟩ := muFn_in_cycle ha12 hq0 hq1 hL0 hqL0 hm_lo hxm_le2
    have hmu_b_bounds : 1 ≤ muFn q b m ∧ muFn q b m ≤ Real.exp ((22 / 10 : ℝ) * Real.log (m : ℝ)) ∧
        Real.log (muFn q b m) / Real.log (m : ℝ) ≤ (if b = a - 1 then 1 + x_fn m else x_fn m) + δ₀ / 500 := by
      have h15 : 15 * Real.log L0 / L0 ≤ δ₀ / 500 := by
        linarith only [hlogL0_div, hδ0, show 15 * Real.log L0 / L0 = 15 * (Real.log L0 / L0) by ring]
      rcases hb_cases with hba | hba
      · subst b
        simp only [↓reduceIte]
        have habs := abs_le.mp hmu_am1
        have hlo : 0 ≤ Real.log (muFn q (a - 1) m) / Real.log (m : ℝ) := by linarith only [habs.1, h15, hxm_nn, hδ_hi]
        have hhi : Real.log (muFn q (a - 1) m) / Real.log (m : ℝ) ≤ 22 / 10 := by
          linarith only [habs.2, h15, hxm_le101, hδ_hi]
        have hmu_pos : 0 < muFn q (a - 1) m := by
          have ham : a - 1 ≤ m := by
            have haC : a ≤ C := by nlinarith only [ha12, h2a2]
            omega
          unfold muFn; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos ham)) (Real.exp_pos _)
        refine ⟨?_, ?_, by linarith only [habs.2, h15]⟩
        · have hlog0 : 0 ≤ Real.log (muFn q (a - 1) m) := (div_nonneg_iff.mp hlo).elim (fun h => h.1) (fun h => by linarith only [h.2, hL_m_pos])
          have := Real.exp_le_exp.mpr hlog0; rwa [Real.exp_zero, Real.exp_log hmu_pos] at this
        · have hloghi : Real.log (muFn q (a - 1) m) ≤ (22 / 10 : ℝ) * Real.log (m : ℝ) := (div_le_iff₀ hL_m_pos).mp hhi
          have := Real.exp_le_exp.mpr hloghi; rwa [Real.exp_log hmu_pos] at this
      · subst b
        have hne : ¬ a = a - 1 := by omega
        simp only [hne, ↓reduceIte]
        have hκ_le_xm : κ ≤ x_fn m := (hph2 rfl).2
        have habs := abs_le.mp hmu_a
        have hlo : 0 ≤ Real.log (muFn q a m) / Real.log (m : ℝ) := by linarith only [habs.1, h15, hκ_le_xm, hκ_ge, hδ0]
        have hhi : Real.log (muFn q a m) / Real.log (m : ℝ) ≤ 22 / 10 := by
          linarith only [habs.2, h15, hxm_le101, hδ_hi]
        have hmu_pos : 0 < muFn q a m := by
          have ham : a ≤ m := by nlinarith only [ha12, h2a2, hm_lo]
          unfold muFn; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos ham)) (Real.exp_pos _)
        refine ⟨?_, ?_, by linarith only [habs.2, h15]⟩
        · have hlog0 : 0 ≤ Real.log (muFn q a m) := (div_nonneg_iff.mp hlo).elim (fun h => h.1) (fun h => by linarith only [h.2, hL_m_pos])
          have := Real.exp_le_exp.mpr hlog0; rwa [Real.exp_zero, Real.exp_log hmu_pos] at this
        · have hloghi : Real.log (muFn q a m) ≤ (22 / 10 : ℝ) * Real.log (m : ℝ) := (div_le_iff₀ hL_m_pos).mp hhi
          have := Real.exp_le_exp.mpr hloghi; rwa [Real.exp_log hmu_pos] at this
    -- Apply `T_variational_step_lb` at `(m, b, r)`:
    have hT_step := T_variational_step_lb (N := N) (n := m) (b := b) (r := r) (q := q)
      hm'_le_N (le_trans hL0 hL_m_ge) (by linarith only [hL0_ge_half, hL_m_ge])
      hq0 hq1 (le_trans hqL0 (mul_le_mul_of_nonneg_left hL_m_ge hq0.le))
      hb12 hr1 (by nlinarith only [hb_le_a, h2a2, hm_lo]) hrb_le_m13 hmu_b_bounds.1 hmu_b_bounds.2.1
    dsimp only at hT_step
    -- Bound `2 / (q * L_m) ≤ a_c + δ₀ / 500`, `200000 / √L_m ≤ δ₀ / 200`, and `ℓ(m) ≤ (r / b) * (δ₀ / 500)`:
    have ha_c_local : 2 / (q * Real.log (m : ℝ)) ≤ a_c + δ₀ / 500 := by
      have hdiff : 2 / (q * Real.log (m : ℝ)) - a_c = a_c * ((LN - Real.log (m : ℝ)) / Real.log (m : ℝ)) := by
        dsimp only [a_c]; field_simp [hq0.ne', hL_m_pos.ne', hLN_pos.ne']
      have hnum : LN - Real.log (m : ℝ) ≤ 7 * Real.log LN := by linarith only [hL0_ge_LN7, hL_m_ge]
      have hlogLN_nn : 0 ≤ Real.log LN := Real.log_nonneg (by linarith only [hLN])
      have hdiv : (LN - Real.log (m : ℝ)) / Real.log (m : ℝ) ≤ 7 * Real.log LN / L0 :=
        le_trans (div_le_div_of_nonneg_right hnum hL_m_pos.le)
          (div_le_div_of_nonneg_left (by positivity) hL0_pos hL_m_ge)
      have h1 : a_c * ((LN - Real.log (m : ℝ)) / Real.log (m : ℝ)) ≤ (1 / 2) * (7 * (δ₀ / 10000)) :=
        mul_le_mul ha_c_half.le (by linarith only [hdiv, hlogLN_div, show 7 * Real.log LN / L0 = 7 * (Real.log LN / L0) by ring])
          (div_nonneg (by linarith only [hL_m_le]) hL_m_pos.le) (by norm_num)
      linarith only [hdiff, h1, hδ0]
    have h200k_m : 200000 / Real.sqrt (Real.log (m : ℝ)) ≤ δ₀ / 200 :=
      le_trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hL0_pos) (Real.sqrt_le_sqrt hL_m_ge)) hinv_sqrtL0
    have hℓ_tiny : (ℓ m : ℝ) ≤ ((r : ℝ) / (b : ℝ)) * (δ₀ / 500) := by
      have h1 := hℓ_le m hm_lo hm_le_N
      have hsp : (m : ℝ) ^ (w_step - 3 * δ₀ / 4) * (m : ℝ) ^ (3 * δ₀ / 4) = (m : ℝ) ^ w_step := by
        rw [← Real.rpow_add hm_pos]; congr 1; ring
      have hb_500 : 2 * (b : ℝ) * (500 / δ₀) ≤ (m : ℝ) ^ (3 * δ₀ / 4) := by
        have h1' : (b : ℝ) ≤ LN ^ 2 := le_trans (by exact_mod_cast hb_le_a) ha_le_LN2
        have hδ_inv : 1 / δ₀ ≤ LN := by
          have : (10 : ℝ) ^ 16 / δ₀ ^ 2 ≤ LN := hLN_δ
          have hsq : 1 / δ₀ ≤ (10 : ℝ) ^ 16 / δ₀ ^ 2 := by
            rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]; nlinarith only [hδ0, hδ_hi]
          linarith only [hsq, this]
        have hLHS : 2 * (b : ℝ) * (500 / δ₀) ≤ 1000 * LN ^ 3 := by
          have h2 : 500 / δ₀ ≤ 500 * LN := by
            have := mul_le_mul_of_nonneg_left hδ_inv (show (0 : ℝ) ≤ 500 by norm_num)
            linarith only [this, show 500 * (1 / δ₀) = 500 / δ₀ by ring]
          have hm := mul_le_mul h1' h2 (by positivity) (by positivity)
          nlinarith only [hm, show LN ^ 2 * (500 * LN) = 500 * LN ^ 3 by ring]
        have hRHS : 1000 * LN ^ 3 ≤ (m : ℝ) ^ (3 * δ₀ / 4) := by
          have hle1 : (m : ℝ) ^ (δ₀ / 4) ≤ (m : ℝ) ^ (3 * δ₀ / 4) :=
            Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hδ0])
          have hle2 : 1000 * LN ^ 3 ≤ (10 : ℝ) ^ 4 * LN ^ 5 := by
            have : (1 : ℝ) ≤ LN ^ 2 := one_le_pow₀ (by linarith only [hLN])
            nlinarith only [this, pow_nonneg hLN_pos.le 3, show LN ^ 3 * LN ^ 2 = LN ^ 5 by ring]
          linarith only [hle2, hm_rpow_ge, hle1]
        linarith only [hLHS, hRHS]
      have hmul : (ℓ m : ℝ) * (2 * (b : ℝ) * (500 / δ₀)) ≤ (m : ℝ) ^ w_step := by
        have := mul_le_mul h1 hb_500 (by positivity) (Real.rpow_nonneg hm_pos.le _)
        linarith only [this, hsp]
      have hmul2 : (ℓ m : ℝ) * (b : ℝ) ≤ (r : ℝ) * (δ₀ / 500) := by
        have h1' : (ℓ m : ℝ) * (b : ℝ) * (500 / δ₀) ≤ (r : ℝ) := by linarith only [hmul, hr_ge]
        have h2' := mul_le_mul_of_nonneg_right h1' (show 0 ≤ δ₀ / 500 by positivity)
        rw [show (ℓ m : ℝ) * (b : ℝ) * (500 / δ₀) * (δ₀ / 500) = (ℓ m : ℝ) * (b : ℝ) by field_simp [hδ0.ne']] at h2'
        exact h2'
      rw [div_mul_eq_mul_div, le_div_iff₀ hb_pos]; exact hmul2
    -- Combine `hT_step` and `hs_step` into `D m' - D m ≥ (r / b) * (c₀ - x_fn m - δ₀ / 50)`:
    have hD_step_rb : ((r : ℝ) / (b : ℝ)) * (c₀ - x_fn m - δ₀ / 50) ≤ D m' - D m := by
      have hgain : c₀ - x_fn m - δ₀ / 100 ≤ 1 - 2 / (q * Real.log (m : ℝ)) - Real.log (muFn q b m) / Real.log (m : ℝ) - 200000 / Real.sqrt (Real.log (m : ℝ)) := by
        rcases hb_cases with hba | hba
        · subst b
          have hc0 := (hph1 rfl).1
          have hmu := hmu_b_bounds.2.2; simp only [↓reduceIte] at hmu
          linarith only [hc0, ha_c_local, hmu, h200k_m, hδ0]
        · subst b
          have hc0 := (hph2 rfl).1
          have hne : ¬ a = a - 1 := by omega
          have hmu := hmu_b_bounds.2.2; simp only [hne, ↓reduceIte] at hmu
          linarith only [hc0, ha_c_local, hmu, h200k_m, hδ0]
      have hs_R : (s m' : ℝ) ≤ (s m : ℝ) + (ℓ m : ℝ) + (r : ℝ) := by exact_mod_cast hs_step
      have hrb_nn : 0 ≤ (r : ℝ) / (b : ℝ) := by positivity
      have hm1 := mul_le_mul_of_nonneg_left hgain hrb_nn
      have hℓ_100 : (ℓ m : ℝ) ≤ ((r : ℝ) / (b : ℝ)) * (δ₀ / 100) :=
        le_trans hℓ_tiny (mul_le_mul_of_nonneg_left (by linarith only [hδ0]) hrb_nn)
      dsimp only [D]
      unfold muFn at hm1
      linarith only [hT_step, hm1, hs_R, hℓ_100,
        show ((r : ℝ) / (b : ℝ)) * (c₀ - x_fn m - δ₀ / 50) = ((r : ℝ) / (b : ℝ)) * (c₀ - x_fn m - δ₀ / 100) - ((r : ℝ) / (b : ℝ)) * (δ₀ / 100) by ring]
    -- Convert `r / b = Δn / b^2` to `Δn / a^2` (absorbing `a / (a - 1) - 1 ≤ 2 / a ≤ δ₀ / 1000`):
    set Δn : ℝ := ((r * b : ℕ) : ℝ)
    have hΔn_pos : 0 < Δn := by dsimp only [Δn]; positivity
    have hD_step_a2 : (Δn / (a : ℝ) ^ 2) * (c₀ - x_fn m - δ₀ / 25) ≤ D m' - D m := by
      have hrb_eq : (r : ℝ) / (b : ℝ) = Δn / (b : ℝ) ^ 2 := by
        dsimp only [Δn]; push_cast; field_simp [hb_pos.ne']
      rw [hrb_eq] at hD_step_rb
      rcases hb_cases with hba | hba
      · subst b
        -- `b = a - 1`: `|c₀ - x_fn m - δ₀ / 50| ≤ 3`, and `1 / (a - 1)^2 - 1 / a^2 ≤ (δ₀ / 200) / a^2`!
        have hc0 := (hph1 rfl).1
        have hdiff_inv : 1 / ((a - 1 : ℕ) : ℝ) ^ 2 - 1 / (a : ℝ) ^ 2 ≤ (δ₀ / 200) / (a : ℝ) ^ 2 := by
          have ha_cast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha1, Nat.cast_one]
          rw [ha_cast]
          have ha_ge : 2000 / δ₀ ≤ (a : ℝ) := by
            have h1 : 2000 / δ₀ ≤ L0 := by
              have : 2000 / δ₀ ≤ (10 : ℝ) ^ 16 / (2 * δ₀ ^ 2) := by
                rw [div_le_div_iff₀ hδ0 (by positivity)]; nlinarith only [hδ0, hδ_hi]
              have h2 : (10 : ℝ) ^ 16 / (2 * δ₀ ^ 2) ≤ L0 := by
                have := div_le_div_of_nonneg_right hLN_δ (show (0 : ℝ) ≤ 2 by norm_num)
                rw [div_div, mul_comm (δ₀ ^ 2) 2] at this; linarith only [this, hL0_ge_half]
              linarith only [this, h2]
            linarith only [h1, ha_ge_L0]
          have hsub_pos : 0 < (a : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by omega)
            linarith only [this]
          rw [div_sub_div _ _ (sq_pos_of_pos hsub_pos).ne' (sq_pos_of_pos ha_pos).ne',
              div_le_div_iff₀ (mul_pos (sq_pos_of_pos hsub_pos) (sq_pos_of_pos ha_pos)) (sq_pos_of_pos ha_pos)]
          have hsub_ge : (a : ℝ) / 2 ≤ (a : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by omega)
            linarith only [this]
          have hsq_ge : (a : ℝ) ^ 2 / 4 ≤ ((a : ℝ) - 1) ^ 2 := by nlinarith only [hsub_ge, ha_pos]
          have hδa : 2000 ≤ (a : ℝ) * δ₀ := (div_le_iff₀ hδ0).mp ha_ge
          have h1 : 2 * (a : ℝ) ≤ (δ₀ / 200) * ((a : ℝ) ^ 2 / 4) := by nlinarith only [hδa, ha_pos, hδ0]
          have h2 : 1 * (a : ℝ) ^ 2 - ((a : ℝ) - 1) ^ 2 * 1 ≤ 2 * (a : ℝ) := by linarith
          have h3 : (1 * (a : ℝ) ^ 2 - ((a : ℝ) - 1) ^ 2 * 1) ≤ (δ₀ / 200) * ((a : ℝ) - 1) ^ 2 := by
            nlinarith only [h1, h2, hsq_ge, hδ0]
          have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (a : ℝ))
          linarith only [h4, show (δ₀ / 200) * ((a : ℝ) - 1) ^ 2 * (a : ℝ) ^ 2 = (δ₀ / 200) * (((a : ℝ) - 1) ^ 2 * (a : ℝ) ^ 2) by ring]
        have hneg_ge : -(3 : ℝ) ≤ c₀ - x_fn m - δ₀ / 50 := by
          linarith only [hc0, ha_c_half, hxm_le101, hδ_hi]
        have h1 : (Δn / (a : ℝ) ^ 2) * (c₀ - x_fn m - δ₀ / 25) ≤ (Δn / ((a - 1 : ℕ) : ℝ) ^ 2) * (c₀ - x_fn m - δ₀ / 50) := by
          have hdiff_nn : 0 ≤ 1 / ((a - 1 : ℕ) : ℝ) ^ 2 - 1 / (a : ℝ) ^ 2 := by
            have hle : ((a - 1 : ℕ) : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := pow_le_pow_left₀ hb_pos.le (by exact_mod_cast Nat.sub_le a 1) 2
            have := one_div_le_one_div_of_le (sq_pos_of_pos hb_pos) hle
            linarith only [this]
          have h2 : (1 / ((a - 1 : ℕ) : ℝ) ^ 2 - 1 / (a : ℝ) ^ 2) * (-(3 : ℝ)) ≤ (1 / ((a - 1 : ℕ) : ℝ) ^ 2 - 1 / (a : ℝ) ^ 2) * (c₀ - x_fn m - δ₀ / 50) :=
            mul_le_mul_of_nonneg_left hneg_ge hdiff_nn
          have h3 : -(3 : ℝ) * ((δ₀ / 200) / (a : ℝ) ^ 2) ≤ (1 / ((a - 1 : ℕ) : ℝ) ^ 2 - 1 / (a : ℝ) ^ 2) * (-(3 : ℝ)) := by
            linarith only [mul_le_mul_of_nonneg_right hdiff_inv (show (0 : ℝ) ≤ 3 by norm_num)]
          have h4 := mul_le_mul_of_nonneg_left (le_trans h3 h2) hΔn_pos.le
          have hpos_da : 0 < Δn / (a : ℝ) ^ 2 := by positivity
          have h100 : (3 : ℝ) * (δ₀ / 200) ≤ δ₀ / 50 := by linarith only [hδ0]
          nlinarith only [h4, hpos_da, h100,
            show Δn * (-(3 : ℝ) * (δ₀ / 200 / (a : ℝ) ^ 2)) = -(Δn / (a : ℝ) ^ 2) * (3 * (δ₀ / 200)) by ring,
            show Δn * ((1 / ((a - 1 : ℕ) : ℝ) ^ 2 - 1 / (a : ℝ) ^ 2) * (c₀ - x_fn m - δ₀ / 50))
              = (Δn / ((a - 1 : ℕ) : ℝ) ^ 2) * (c₀ - x_fn m - δ₀ / 50) - (Δn / (a : ℝ) ^ 2) * (c₀ - x_fn m - δ₀ / 50) by ring]
        linarith only [h1, hD_step_rb]
      · subst b
        have hpos_da : 0 < Δn / (a : ℝ) ^ 2 := by positivity
        nlinarith only [hD_step_rb, hpos_da, hδ0]
    -- Compare `(Δn / (C * lam)) * (c₀ - x_fn m)` with `cycleG lam c₀ (x_fn m') - cycleG lam c₀ (x_fn m)`:
    set x₁ := x_fn m
    set x₂ := x_fn m'
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm'_eq : (m' : ℝ) = (m : ℝ) + Δn := by dsimp only [m', Δn]; push_cast; ring
    have hx12 : x₁ ≤ x₂ := by
      dsimp only [x₁, x₂, x_fn]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hm_pos hC_pos) (div_le_div_of_nonneg_right (by linarith only [hm'_eq, hΔn_pos]) hC_pos.le)) (by positivity)
    have hΔx_ub : x₂ - x₁ ≤ Δn / ((m : ℝ) * lam) := by
      have hdiff : x₂ - x₁ = (1 / lam) * Real.log (1 + Δn / (m : ℝ)) := by
        dsimp only [x₁, x₂, x_fn, lam]
        rw [← mul_sub, ← Real.log_div (div_pos hm'_pos hC_pos).ne' (div_pos hm_pos hC_pos).ne']
        have hrat : ((m' : ℝ) / (C : ℝ)) / ((m : ℝ) / (C : ℝ)) = 1 + Δn / (m : ℝ) := by
          rw [hm'_eq]; field_simp [hm_pos.ne', hC_pos.ne']
        rw [hrat]; field_simp [hq0.ne']
      rw [hdiff]
      have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + Δn / (m : ℝ) by positivity)
      have hm1 := mul_le_mul_of_nonneg_left (show Real.log (1 + Δn / (m : ℝ)) ≤ Δn / (m : ℝ) by linarith only [hlog]) (show 0 ≤ 1 / lam by positivity)
      rw [show (1 / lam) * (Δn / (m : ℝ)) = Δn / ((m : ℝ) * lam) by ring] at hm1
      exact hm1
    have hΔx_tiny : x₂ - x₁ ≤ δ₀ / 10000 := by
      have h1 : Δn / ((m : ℝ) * lam) ≤ (Δ_max : ℝ) / ((C : ℝ) * lam) := by
        have hΔn_le : Δn ≤ (Δ_max : ℝ) := by dsimp only [Δn]; exact_mod_cast hrb_le_Δ
        have hm_ge_C : (C : ℝ) * lam ≤ (m : ℝ) * lam := mul_le_mul_of_nonneg_right (by exact_mod_cast hm_lo) hlam0.le
        exact le_trans (div_le_div_of_nonneg_right hΔn_le (by positivity))
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hm_ge_C)
      have h2 : (Δ_max : ℝ) / ((C : ℝ) * lam) ≤ δ₀ / 10000 := by
        rw [div_mul_eq_div_div, div_le_iff₀ hlam0]; dsimp only [lam]; linarith only [hΔ_div_C]
      linarith only [hΔx_ub, h1, h2]
    have hx2_le : x₂ ≤ 11 / 10 := by linarith only [hxm_le101, hΔx_tiny, hδ_hi]
    have hc0_abs : |c₀| ≤ 1 := by
      rcases hb_cases with hba | hba
      · subst b; rw [(hph1 rfl).1, abs_neg, abs_of_pos ha_c0]; linarith only [ha_c_half]
      · subst b; rw [(hph2 rfl).1, abs_of_pos (by linarith only [ha_c_half])]; linarith only [ha_c0]
    have hG_step := cycleG_step_bound hlam0 hlam_hi hc0_abs hxm_nn hx12 hx2_le
    -- Exact identity `Real.exp (lam * x₁) = (m : ℝ) / (C : ℝ)` and `Real.exp (lam * x₂) = (m' : ℝ) / (C : ℝ)`:
    have hexp_x1 : Real.exp (lam * x₁) = (m : ℝ) / (C : ℝ) := by
      dsimp only [x₁, x_fn, lam]
      rw [show q / 2 * (2 / q * Real.log ((m : ℝ) / (C : ℝ))) = Real.log ((m : ℝ) / (C : ℝ)) by field_simp [hq0.ne'],
          Real.exp_log (div_pos hm_pos hC_pos)]
    have hexp_x2 : Real.exp (lam * x₂) = (m' : ℝ) / (C : ℝ) := by
      dsimp only [x₂, x_fn, lam]
      rw [show q / 2 * (2 / q * Real.log ((m' : ℝ) / (C : ℝ))) = Real.log ((m' : ℝ) / (C : ℝ)) by field_simp [hq0.ne'],
          Real.exp_log (div_pos hm'_pos hC_pos)]
    -- Compare `Δn / (C * lam) = (exp(lam * x₂) - exp(lam * x₁)) / lam` with `exp(lam * x₁) * (x₂ - x₁)`:
    have hΔn_exp : Δn / ((C : ℝ) * lam) = (Real.exp (lam * x₁) * (Real.exp (lam * (x₂ - x₁)) - 1)) / lam := by
      rw [mul_sub, mul_one, ← Real.exp_add, show lam * x₁ + lam * (x₂ - x₁) = lam * x₂ by ring, hexp_x1, hexp_x2, hm'_eq]
      field_simp [hC_pos.ne', hlam0.ne']; ring
    have hexp_diff : lam * (x₂ - x₁) ≤ Real.exp (lam * (x₂ - x₁)) - 1 ∧
        Real.exp (lam * (x₂ - x₁)) - 1 ≤ lam * (x₂ - x₁) * (1 + δ₀ / 1000) := by
      set z := lam * (x₂ - x₁)
      have hz0 : 0 ≤ z := mul_nonneg hlam0.le (by linarith only [hx12])
      have hz_le : z ≤ δ₀ / 10000 := by
        have hlam1 : lam ≤ 1 := by linarith only [hlam_hi, Real.log_two_lt_d9]
        nlinarith only [hΔx_tiny, hlam0, hlam1, hx12]
      constructor
      · linarith only [Real.add_one_le_exp z]
      · have h1 := Real.exp_bound (x := z) (n := 2) (by rw [abs_of_nonneg hz0]; linarith only [hz_le, hδ_hi]) (by norm_num)
        simp [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hz0] at h1
        have h2 := (abs_le.mp h1).2
        have hz2 : z ^ 2 * 3 / 4 ≤ z * (δ₀ / 1000) := by nlinarith only [hz0, hz_le]
        linarith only [h2, hz2]
    have hΔx_exp_lo : Real.exp (lam * x₁) * (x₂ - x₁) ≤ Δn / ((C : ℝ) * lam) := by
      rw [hΔn_exp, le_div_iff₀ hlam0]
      have hm1 := mul_le_mul_of_nonneg_left hexp_diff.1 (Real.exp_pos (lam * x₁)).le
      linarith only [hm1, show Real.exp (lam * x₁) * (x₂ - x₁) * lam = Real.exp (lam * x₁) * (lam * (x₂ - x₁)) by ring]
    have hΔx_exp_hi : Δn / ((C : ℝ) * lam) ≤ Real.exp (lam * x₁) * (x₂ - x₁) * (1 + δ₀ / 1000) := by
      rw [hΔn_exp, div_le_iff₀ hlam0]
      have hm1 := mul_le_mul_of_nonneg_left hexp_diff.2 (Real.exp_pos (lam * x₁)).le
      linarith only [hm1, show Real.exp (lam * x₁) * (x₂ - x₁) * (1 + δ₀ / 1000) * lam
        = Real.exp (lam * x₁) * (lam * (x₂ - x₁) * (1 + δ₀ / 1000)) by ring]
    have hquad_tiny : 3 * (x₂ - x₁) ^ 2 ≤ (δ₀ / 1000) * (Δn / ((C : ℝ) * lam)) := by
      have hexp1 : 1 ≤ Real.exp (lam * x₁) := Real.one_le_exp (mul_nonneg hlam0.le hxm_nn)
      have h1 : x₂ - x₁ ≤ Δn / ((C : ℝ) * lam) := by nlinarith only [hΔx_exp_lo, hexp1, hx12]
      have h2 : 3 * (x₂ - x₁) ≤ δ₀ / 1000 := by linarith only [hΔx_tiny, hδ0]
      have h3 : 3 * (x₂ - x₁) ^ 2 = (3 * (x₂ - x₁)) * (x₂ - x₁) := by ring
      nlinarith only [h1, h2, h3, hx12, hδ0]
    have hcompare : cycleG lam c₀ x₂ - cycleG lam c₀ x₁
        ≤ (Δn / ((C : ℝ) * lam)) * (c₀ - x₁) + (δ₀ / 100) * (Δn / ((C : ℝ) * lam)) := by
      have hcx_abs : |c₀ - x₁| ≤ 3 := by
        rw [abs_le] at hc0_abs ⊢; constructor <;> linarith only [hc0_abs.1, hc0_abs.2, hxm_nn, hxm_le101, hδ_hi]
      have hdiff_factor : |Real.exp (lam * x₁) * (x₂ - x₁) - Δn / ((C : ℝ) * lam)|
          ≤ (δ₀ / 1000) * (Δn / ((C : ℝ) * lam)) := by
        rw [abs_le]; constructor
        · have h1 : (1 : ℝ) ≤ 1 + δ₀ / 1000 := by linarith only [hδ0]
          have h2 : Δn / ((C : ℝ) * lam) - Real.exp (lam * x₁) * (x₂ - x₁)
              ≤ (δ₀ / 1000) * (Real.exp (lam * x₁) * (x₂ - x₁)) := by linarith only [hΔx_exp_hi]
          nlinarith only [h2, hΔx_exp_lo, hδ0]
        · linarith only [hΔx_exp_lo, show 0 ≤ (δ₀ / 1000) * (Δn / ((C : ℝ) * lam)) by positivity]
      have hprod_diff : (c₀ - x₁) * (Real.exp (lam * x₁) * (x₂ - x₁)) - (c₀ - x₁) * (Δn / ((C : ℝ) * lam))
          ≤ 3 * ((δ₀ / 1000) * (Δn / ((C : ℝ) * lam))) := by
        calc (c₀ - x₁) * (Real.exp (lam * x₁) * (x₂ - x₁)) - (c₀ - x₁) * (Δn / ((C : ℝ) * lam))
            = (c₀ - x₁) * (Real.exp (lam * x₁) * (x₂ - x₁) - Δn / ((C : ℝ) * lam)) := by ring
          _ ≤ |(c₀ - x₁) * (Real.exp (lam * x₁) * (x₂ - x₁) - Δn / ((C : ℝ) * lam))| := le_abs_self _
          _ = |c₀ - x₁| * |Real.exp (lam * x₁) * (x₂ - x₁) - Δn / ((C : ℝ) * lam)| := abs_mul _ _
          _ ≤ 3 * ((δ₀ / 1000) * (Δn / ((C : ℝ) * lam))) := mul_le_mul hcx_abs hdiff_factor (abs_nonneg _) (by norm_num)
      have hpos_d : 0 < Δn / ((C : ℝ) * lam) := by positivity
      nlinarith only [hG_step, hquad_tiny, hprod_diff, hpos_d, hδ0,
        show (c₀ - x₁) * Real.exp (lam * x₁) * (x₂ - x₁) = (c₀ - x₁) * (Real.exp (lam * x₁) * (x₂ - x₁)) by ring,
        show (Δn / ((C : ℝ) * lam)) * (c₀ - x₁) = (c₀ - x₁) * (Δn / ((C : ℝ) * lam)) by ring]
    -- Multiply `hcompare` by `C * lam / a^2` and combine with `hD_step_a2`!
    have hmul_G := mul_le_mul_of_nonneg_left hcompare (show 0 ≤ (C : ℝ) * lam / (a : ℝ) ^ 2 by positivity)
    have hcancel : (C : ℝ) * lam / (a : ℝ) ^ 2 * (Δn / ((C : ℝ) * lam)) = Δn / (a : ℝ) ^ 2 := by
      field_simp [hC_pos.ne', hlam0.ne', ha_pos.ne']
    have hpot : ((C : ℝ) * lam / (a : ℝ) ^ 2) * (cycleG lam c₀ x₂ - cycleG lam c₀ x₁)
        ≤ (D m' - D m) + (δ₀ / 10) * (Δn / (a : ℝ) ^ 2) := by
      have hpos_da : 0 < Δn / (a : ℝ) ^ 2 := by positivity
      have hrew : (C : ℝ) * lam / (a : ℝ) ^ 2 * ((Δn / ((C : ℝ) * lam)) * (c₀ - x₁) + (δ₀ / 100) * (Δn / ((C : ℝ) * lam)))
          = (Δn / (a : ℝ) ^ 2) * (c₀ - x₁) + (δ₀ / 100) * (Δn / (a : ℝ) ^ 2) := by
        calc _ = ((C : ℝ) * lam / (a : ℝ) ^ 2 * (Δn / ((C : ℝ) * lam))) * (c₀ - x₁)
              + (δ₀ / 100) * ((C : ℝ) * lam / (a : ℝ) ^ 2 * (Δn / ((C : ℝ) * lam))) := by ring
          _ = (Δn / (a : ℝ) ^ 2) * (c₀ - x₁) + (δ₀ / 100) * (Δn / (a : ℝ) ^ 2) := by rw [hcancel]
      rw [hrew] at hmul_G
      nlinarith only [hmul_G, hD_step_a2, hpos_da, hδ0]
    refine ⟨hm_lt_m', hm'_le_mΔ, ?_⟩
    have hm_diff : ((m' : ℝ) / (a : ℝ) ^ 2) - ((m : ℝ) / (a : ℝ) ^ 2) = Δn / (a : ℝ) ^ 2 := by
      rw [hm'_eq]; ring
    rw [← hm_diff] at hpot
    linarith only [hpot, show ((C : ℝ) * lam / (a : ℝ) ^ 2) * (cycleG lam c₀ x₂ - cycleG lam c₀ x₁)
      = ((C : ℝ) * lam / (a : ℝ) ^ 2) * cycleG lam c₀ x₂ - ((C : ℝ) * lam / (a : ℝ) ^ 2) * cycleG lam c₀ x₁ by ring]
  -- Phase 1: run `exists_chain_crossing` from `m₀` to `m_sw := Nat.ceil (C * exp(lam * κ))`!
  set m_sw : ℕ := Nat.ceil ((C : ℝ) * Real.exp (lam * κ))
  have hm_sw_ge_C : C ≤ m_sw := by
    have h1 : (C : ℝ) ≤ (C : ℝ) * Real.exp (lam * κ) :=
      le_mul_of_one_le_right hC_pos.le (Real.one_le_exp (mul_nonneg hlam0.le hκ_nn))
    have h2 : (C : ℝ) ≤ (m_sw : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  have hm_sw_le_C' : m_sw ≤ C' := by
    have hxC'_ge : 1 - δ₀ / 500 ≤ x_fn C' := by
      have h1 := (abs_le.mp hC'_x).1
      dsimp only [x_fn]; linarith only [h1, hlogL0_div, show 20 * Real.log L0 / L0 = 20 * (Real.log L0 / L0) by ring]
    have hlt_exp : (C : ℝ) * Real.exp (lam * κ) + 2 ≤ (C' : ℝ) := by
      have hexpC' : (C' : ℝ) = (C : ℝ) * Real.exp (lam * x_fn C') := by
        dsimp only [x_fn, lam]
        have hC'_pos : (0 : ℝ) < (C' : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [show q / 2 * (2 / q * Real.log ((C' : ℝ) / (C : ℝ))) = Real.log ((C' : ℝ) / (C : ℝ)) by field_simp [hq0.ne'],
            Real.exp_log (div_pos hC'_pos hC_pos), mul_div_cancel₀ _ hC_pos.ne']
      rw [hexpC']
      have hgap : lam * (1 / 4 : ℝ) ≤ lam * (x_fn C' - κ) := by
        have h1 : 1 / 4 ≤ x_fn C' - κ := by linarith only [hxC'_ge, hκ_le, hδ_hi]
        exact mul_le_mul_of_nonneg_left h1 hlam0.le
      have hexp_gap : 1 + lam / 4 ≤ Real.exp (lam * (x_fn C' - κ)) :=
        le_trans (by linarith only [hgap]) (Real.add_one_le_exp _)
      have hmul : (C : ℝ) * Real.exp (lam * κ) * (lam / 4) ≥ 2 := by
        have hlam_ge : 2 / LN ≤ lam := by dsimp only [lam]; rw [div_le_iff₀ hLN_pos]; linarith only [hqLN]
        have hC_ge : 8 * LN ≤ (C : ℝ) := by
          obtain ⟨_, hsq, _, _⟩ := n_ge_of_log_ge (n := C) hL0 hqL0
          nlinarith only [hL0, hsq, hL0_ge_half]
        have h1 : 1 ≤ Real.exp (lam * κ) := Real.one_le_exp (mul_nonneg hlam0.le hκ_nn)
        have h2 : 4 ≤ (C : ℝ) * (lam / 4) := by
          have := mul_le_mul hC_ge (show 2 / LN / 4 ≤ lam / 4 by linarith only [hlam_ge]) (by positivity) hC_pos.le
          have heq : 8 * LN * (2 / LN / 4) = 4 := by field_simp [hLN_pos.ne']; ring
          linarith only [this, heq]
        nlinarith only [h1, h2]
      have hsplit : Real.exp (lam * x_fn C') = Real.exp (lam * κ) * Real.exp (lam * (x_fn C' - κ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hmul2 := mul_le_mul_of_nonneg_left hexp_gap (show 0 ≤ (C : ℝ) * Real.exp (lam * κ) by positivity)
      linarith only [hmul2, hmul,
        show (C : ℝ) * Real.exp (lam * κ) * (1 + lam / 4) = (C : ℝ) * Real.exp (lam * κ) + (C : ℝ) * Real.exp (lam * κ) * (lam / 4) by ring,
        show (C : ℝ) * (Real.exp (lam * κ) * Real.exp (lam * (x_fn C' - κ))) = (C : ℝ) * Real.exp (lam * κ) * Real.exp (lam * (x_fn C' - κ)) by ring]
    have hcl : (m_sw : ℝ) < (C : ℝ) * Real.exp (lam * κ) + 1 := Nat.ceil_lt_add_one (by positivity)
    exact_mod_cast (by linarith only [hcl, hlt_exp] : (m_sw : ℝ) ≤ (C' : ℝ))
  let Φ₁ : ℕ → ℝ := fun m => D m - ((C : ℝ) * lam / (a : ℝ) ^ 2) * cycleG lam (-a_c) (x_fn m) + (δ₀ / 10) * ((m : ℝ) / (a : ℝ) ^ 2)
  let Φ₂ : ℕ → ℝ := fun m => D m - ((C : ℝ) * lam / (a : ℝ) ^ 2) * cycleG lam (1 - a_c) (x_fn m) + (δ₀ / 10) * ((m : ℝ) / (a : ℝ) ^ 2)
  have hph1_step_all : ∀ m, m < m_sw → C ≤ m →
      let m' := m + r_fn m * (a - 1)
      m < m' ∧ m' ≤ m + Δ_max ∧ C ≤ m' ∧ Φ₁ m ≤ Φ₁ m' := fun m hm_lt hm_ge => by
    have hxm_lt_κ : x_fn m < κ := by
      have hm_ltR : (m : ℝ) < (C : ℝ) * Real.exp (lam * κ) := (Nat.lt_ceil).mp hm_lt
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hC_pos (by exact_mod_cast hm_ge)
      have hdiv : (m : ℝ) / (C : ℝ) < Real.exp (lam * κ) := (div_lt_iff₀ hC_pos).mpr (by linarith only [hm_ltR])
      have hlog := Real.log_lt_log (div_pos hm_pos hC_pos) hdiv
      rw [Real.log_exp] at hlog
      dsimp only [x_fn, lam] at hlog ⊢
      have hm1 := mul_lt_mul_of_pos_left hlog (show 0 < 2 / q by positivity)
      rwa [show 2 / q * (q / 2 * κ) = κ by field_simp [hq0.ne']] at hm1
    have hst := hstep_common m (a - 1) (-a_c) hm_ge (by omega) (Or.inl rfl)
      (fun _ => ⟨rfl, hxm_lt_κ⟩) (fun h => by omega) (hstep1 m hm_ge (by omega) hxm_lt_κ)
    exact ⟨hst.1, hst.2.1, by omega, hst.2.2⟩
  obtain ⟨m₁, hm1_ge, hm1_le, hm1_geC, hΦ1_le⟩ := exists_chain_crossing
    (step := fun m => m + r_fn m * (a - 1)) (target := m_sw) (Δ_max := Δ_max) (P := fun m => C ≤ m) (Φ := Φ₁)
    (fun m hlt hP => (hph1_step_all m hlt hP).1)
    (fun m hlt hP => (hph1_step_all m hlt hP).2.1)
    (fun m hlt hP => (hph1_step_all m hlt hP).2.2.1)
    (fun m hlt hP => (hph1_step_all m hlt hP).2.2.2)
    (by omega) hm0_ge
  -- Phase 2: run `exists_chain_crossing` from `m₁` to `C'`!
  have hph2_step_all : ∀ m, m < C' → m_sw ≤ m →
      let m' := m + r_fn m * a
      m < m' ∧ m' ≤ m + Δ_max ∧ m_sw ≤ m' ∧ Φ₂ m ≤ Φ₂ m' := fun m hm_lt hm_ge => by
    have hκ_le_xm : κ ≤ x_fn m := by
      have hm_geR : (C : ℝ) * Real.exp (lam * κ) ≤ (m : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hm_ge)
      have hdiv : Real.exp (lam * κ) ≤ (m : ℝ) / (C : ℝ) := (le_div_iff₀ hC_pos).mpr (by linarith only [hm_geR])
      have hlog := Real.log_le_log (Real.exp_pos _) hdiv
      rw [Real.log_exp] at hlog
      dsimp only [x_fn, lam] at hlog ⊢
      have hm1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 / q by positivity)
      rwa [show 2 / q * (q / 2 * κ) = κ by field_simp [hq0.ne']] at hm1
    have hst := hstep_common m a (1 - a_c) (by omega) (by omega) (Or.inr rfl)
      (fun h => by omega) (fun _ => ⟨rfl, hκ_le_xm⟩) (hstep2 m (by omega) (by omega) hκ_le_xm)
    exact ⟨hst.1, hst.2.1, by omega, hst.2.2⟩
  obtain ⟨m₂, hm2_ge, hm2_le, _, hΦ2_le⟩ := exists_chain_crossing
    (step := fun m => m + r_fn m * a) (target := C') (Δ_max := Δ_max) (P := fun m => m_sw ≤ m) (Φ := Φ₂)
    (fun m hlt hP => (hph2_step_all m hlt hP).1)
    (fun m hlt hP => (hph2_step_all m hlt hP).2.1)
    (fun m hlt hP => (hph2_step_all m hlt hP).2.2.1)
    (fun m hlt hP => (hph2_step_all m hlt hP).2.2.2)
    (by omega) hm1_ge
  -- Combine `hΦ1_le` and `hΦ2_le` and evaluate boundary differences using `cycleG_two_phase_pos` + `cycleG_lipschitz`!
  refine ⟨m₂, hm2_ge, hm2_le, ?_⟩
  have hx_bound_near : ∀ m t : ℕ, C ≤ t → t ≤ m → m ≤ t + Δ_max →
      0 ≤ x_fn m - x_fn t ∧ x_fn m - x_fn t ≤ δ₀ / 10000 := fun m t htC htm hm_hi => by
    have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le hC_pos (by exact_mod_cast htC)
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le ht_pos (by exact_mod_cast htm)
    have hdiff : x_fn m - x_fn t = (1 / lam) * Real.log ((m : ℝ) / (t : ℝ)) := by
      dsimp only [x_fn, lam]
      rw [← mul_sub, ← Real.log_div (div_pos hm_pos hC_pos).ne' (div_pos ht_pos hC_pos).ne',
          div_div_div_cancel_right₀ hC_pos.ne']; field_simp [hq0.ne']
    rw [hdiff]
    constructor
    · exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div ht_pos).mpr (by exact_mod_cast htm)))
    · have h1 : Real.log ((m : ℝ) / (t : ℝ)) ≤ (Δ_max : ℝ) / (C : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos ht_pos)
        have h2 : (m : ℝ) / (t : ℝ) - 1 ≤ (Δ_max : ℝ) / (t : ℝ) := by
          rw [div_sub_one ht_pos.ne', div_le_div_iff_of_pos_right ht_pos]
          have : (m : ℝ) ≤ (t : ℝ) + (Δ_max : ℝ) := by exact_mod_cast hm_hi
          linarith only [this]
        have h3 : (Δ_max : ℝ) / (t : ℝ) ≤ (Δ_max : ℝ) / (C : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hC_pos (by exact_mod_cast htC)
        linarith only [hlog, h2, h3]
      have h4 := mul_le_mul_of_nonneg_left (le_trans h1 hΔ_div_C) (show 0 ≤ 1 / lam by positivity)
      dsimp only [lam] at h4
      rwa [show 1 / (q / 2) * (q / 2 * (δ₀ / 10000)) = δ₀ / 10000 by field_simp [hq0.ne']] at h4
  have hx0_near : 0 ≤ x_fn m₀ ∧ x_fn m₀ ≤ δ₀ / 10000 := by
    have h := hx_bound_near m₀ C le_rfl hm0_ge hm0_le
    have hxC : x_fn C = 0 := by dsimp only [x_fn]; rw [div_self hC_pos.ne', Real.log_one, mul_zero]
    rwa [hxC, sub_zero] at h
  have hx1_near : |x_fn m₁ - κ| ≤ δ₀ / 5000 := by
    have h1 := hx_bound_near m₁ m_sw hm_sw_ge_C hm1_ge hm1_le
    have hmsw_diff : 0 ≤ x_fn m_sw - κ ∧ x_fn m_sw - κ ≤ δ₀ / 10000 := by
      have hm_geR : (C : ℝ) * Real.exp (lam * κ) ≤ (m_sw : ℝ) := Nat.le_ceil _
      have hm_ltR : (m_sw : ℝ) < (C : ℝ) * Real.exp (lam * κ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hmsw_pos : (0 : ℝ) < (m_sw : ℝ) := lt_of_lt_of_le (by positivity) hm_geR
      constructor
      · have hdiv : Real.exp (lam * κ) ≤ (m_sw : ℝ) / (C : ℝ) := (le_div_iff₀ hC_pos).mpr (by linarith only [hm_geR])
        have hlog := Real.log_le_log (Real.exp_pos _) hdiv
        rw [Real.log_exp] at hlog
        have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 / q by positivity)
        dsimp only [x_fn, lam] at hm ⊢
        rw [show 2 / q * (q / 2 * κ) = κ by field_simp [hq0.ne']] at hm; linarith only [hm]
      · have hdiv : (m_sw : ℝ) / ((C : ℝ) * Real.exp (lam * κ)) ≤ 1 + 1 / (C : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have h1' : 1 ≤ Real.exp (lam * κ) := Real.one_le_exp (mul_nonneg hlam0.le hκ_nn)
          have h2' : ((C : ℝ) * Real.exp (lam * κ)) * (1 + 1 / (C : ℝ)) = (C : ℝ) * Real.exp (lam * κ) + Real.exp (lam * κ) := by
            field_simp [hC_pos.ne']
          linarith only [hm_ltR, h1', h2']
        have hlog := Real.log_le_log (div_pos hmsw_pos (by positivity)) hdiv
        rw [Real.log_div hmsw_pos.ne' (by positivity), Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
        have hlog1 : Real.log (1 + 1 / (C : ℝ)) ≤ 1 / (C : ℝ) := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (C : ℝ) by positivity); linarith only [this]
        have h1_le_Δ : (1 : ℝ) ≤ (Δ_max : ℝ) := by
          have : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hN_ge1 (by norm_num)
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr this).ne')
        have h1C : 1 / (C : ℝ) ≤ lam * (δ₀ / 10000) :=
          le_trans (div_le_div_of_nonneg_right h1_le_Δ hC_pos.le) hΔ_div_C
        have hdiff_eq : x_fn m_sw - κ = (1 / lam) * (Real.log (m_sw : ℝ) - Real.log (C : ℝ) - lam * κ) := by
          dsimp only [x_fn, lam]; rw [Real.log_div hmsw_pos.ne' hC_pos.ne']; field_simp [hq0.ne']
        rw [hdiff_eq]
        have hm := mul_le_mul_of_nonneg_left (show Real.log (m_sw : ℝ) - Real.log (C : ℝ) - lam * κ ≤ lam * (δ₀ / 10000) by linarith only [hlog, hlog1, h1C]) (show 0 ≤ 1 / lam by positivity)
        rwa [show 1 / lam * (lam * (δ₀ / 10000)) = δ₀ / 10000 by field_simp [hlam0.ne']] at hm
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hmsw_diff.1, hmsw_diff.2]
  have hx2_near : |x_fn m₂ - 1| ≤ δ₀ / 400 := by
    have h1 := hx_bound_near m₂ C' (by omega) hm2_ge hm2_le
    rw [abs_le] at hC'_x ⊢
    constructor <;> linarith only [h1.1, h1.2, hC'_x.1, hC'_x.2, hlogL0_div, hδ0,
      show 20 * Real.log L0 / L0 = 20 * (Real.log L0 / L0) by ring]
  -- Apply `cycleG_two_phase_pos` and `cycleG_lipschitz`:
  have hregime : lam ≤ δ₀ / 2 ∨ a_c ≤ 1 / 100 := by
    by_cases h : lam ≤ δ₀ / 2
    · exact Or.inl h
    · push Not at h
      refine Or.inr ?_
      dsimp only [a_c, lam] at h ⊢
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hLN_big : 200 / δ₀ ≤ LN := by
        have h1 : 200 / δ₀ ≤ (10 : ℝ) ^ 16 / δ₀ ^ 2 := by
          rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]; nlinarith only [hδ0, hδ_hi]
        linarith only [h1, hLN_δ]
      have h200 : 200 ≤ LN * δ₀ := (div_le_iff₀ hδ0).mp hLN_big
      nlinarith only [h, h200, hLN_pos]
  have hG_main := cycleG_two_phase_pos hlam0 hlam_hi ha_c0 ha_c_half hδ0 hδ_hi hκ_nn hregime
  have hx1_in : 0 ≤ x_fn m₁ ∧ x_fn m₁ ≤ 11 / 10 := by
    rw [abs_le] at hx1_near; constructor <;> linarith only [hx1_near.1, hx1_near.2, hκ_ge, hκ_le, hδ_hi, hδ0]
  have hx2_in : 0 ≤ x_fn m₂ ∧ x_fn m₂ ≤ 11 / 10 := by
    rw [abs_le] at hx2_near; constructor <;> linarith only [hx2_near.1, hx2_near.2, hδ_hi, hδ0]
  have hc1_abs : |-a_c| ≤ 1 := by rw [abs_neg, abs_of_pos ha_c0]; linarith only [ha_c_half]
  have hc2_abs : |1 - a_c| ≤ 1 := by rw [abs_of_pos (by linarith only [ha_c_half])]; linarith only [ha_c0]
  have hL0' := cycleG_lipschitz hlam0 hlam_hi hc1_abs (le_refl 0) (by norm_num) hx0_near.1 (by linarith only [hx0_near.2, hδ_hi])
  have hL1a := cycleG_lipschitz hlam0 hlam_hi hc1_abs hκ_nn (by linarith only [hκ_le]) hx1_in.1 hx1_in.2
  have hL1b := cycleG_lipschitz hlam0 hlam_hi hc2_abs hκ_nn (by linarith only [hκ_le]) hx1_in.1 hx1_in.2
  have hL2 := cycleG_lipschitz hlam0 hlam_hi hc2_abs (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 11 / 10) hx2_in.1 hx2_in.2
  rw [sub_zero, abs_of_nonneg hx0_near.1] at hL0'
  have hG_actual : (7 / 10 : ℝ) * δ₀
      ≤ (cycleG lam (-a_c) (x_fn m₁) - cycleG lam (-a_c) (x_fn m₀))
        + (cycleG lam (1 - a_c) (x_fn m₂) - cycleG lam (1 - a_c) (x_fn m₁)) := by
    rw [abs_le] at hL0' hL1a hL1b hL2
    linarith only [hG_main, hL0'.2, hL1a.1, hL1b.2, hL2.1, hx0_near.2, hx1_near, hx2_near, hδ0]
  -- Bound `(m₂ - m₀) / (C * lam) ≤ 2` (so `(δ₀ / 10) * ((m₂ - m₀) / a^2) ≤ (2 / 10) * δ₀ * (C * lam / a^2)`!):
  have hm_span : (m₂ : ℝ) - (m₀ : ℝ) ≤ 2 * ((C : ℝ) * lam) := by
    have hm2_exp : (m₂ : ℝ) = (C : ℝ) * Real.exp (lam * x_fn m₂) := by
      have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := lt_of_lt_of_le hC_pos (by exact_mod_cast (show C ≤ m₂ by omega))
      dsimp only [x_fn, lam]
      rw [show q / 2 * (2 / q * Real.log ((m₂ : ℝ) / (C : ℝ))) = Real.log ((m₂ : ℝ) / (C : ℝ)) by field_simp [hq0.ne'],
          Real.exp_log (div_pos hm2_pos hC_pos), mul_div_cancel₀ _ hC_pos.ne']
    have hexp_m2 : Real.exp (lam * x_fn m₂) - 1 ≤ 2 * lam := by
      set z := lam * x_fn m₂
      have hz0 : 0 ≤ z := mul_nonneg hlam0.le hx2_in.1
      have hz_le : z ≤ 4 / 10 := by
        have hlam35 : lam ≤ 35 / 100 := by linarith only [hlam_hi, Real.log_two_lt_d9]
        nlinarith only [hlam0, hlam35, hx2_in.1, hx2_in.2]
      have hb := Real.exp_bound (x := z) (n := 2) (by rw [abs_of_nonneg hz0]; linarith only [hz_le]) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hz0] at hb
      have h2 := (abs_le.mp hb).2
      have h1 : z + z ^ 2 * 3 / 4 ≤ 15 / 10 * z := by nlinarith only [hz0, hz_le]
      have h2' : 15 / 10 * z ≤ 2 * lam := by
        dsimp only [z]; nlinarith only [hx2_in.2, hlam0]
      linarith only [h2, h1, h2']
    have hm0_ge_C : (C : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm0_ge
    nlinarith only [hm2_exp, hexp_m2, hm0_ge_C, hC_pos]
  -- Finish: add `hΦ1_le` and `hΦ2_le`!
  have hsum_Φ : ((C : ℝ) * lam / (a : ℝ) ^ 2) *
        ((cycleG lam (-a_c) (x_fn m₁) - cycleG lam (-a_c) (x_fn m₀))
          + (cycleG lam (1 - a_c) (x_fn m₂) - cycleG lam (1 - a_c) (x_fn m₁)))
        - (δ₀ / 10) * (((m₂ : ℝ) - (m₀ : ℝ)) / (a : ℝ) ^ 2)
      ≤ D m₂ - D m₀ := by
    dsimp only [Φ₁, Φ₂] at hΦ1_le hΦ2_le
    linarith only [hΦ1_le, hΦ2_le,
      show (δ₀ / 10) * ((m₂ : ℝ) / (a : ℝ) ^ 2) - (δ₀ / 10) * ((m₀ : ℝ) / (a : ℝ) ^ 2)
        = (δ₀ / 10) * (((m₂ : ℝ) - (m₀ : ℝ)) / (a : ℝ) ^ 2) by ring,
      show ((C : ℝ) * lam / (a : ℝ) ^ 2) * ((cycleG lam (-a_c) (x_fn m₁) - cycleG lam (-a_c) (x_fn m₀))
          + (cycleG lam (1 - a_c) (x_fn m₂) - cycleG lam (1 - a_c) (x_fn m₁)))
        = ((C : ℝ) * lam / (a : ℝ) ^ 2) * cycleG lam (-a_c) (x_fn m₁) - ((C : ℝ) * lam / (a : ℝ) ^ 2) * cycleG lam (-a_c) (x_fn m₀)
          + ((C : ℝ) * lam / (a : ℝ) ^ 2) * cycleG lam (1 - a_c) (x_fn m₂) - ((C : ℝ) * lam / (a : ℝ) ^ 2) * cycleG lam (1 - a_c) (x_fn m₁) by ring]
  have hterm1 := mul_le_mul_of_nonneg_left hG_actual (show 0 ≤ (C : ℝ) * lam / (a : ℝ) ^ 2 by positivity)
  have hterm2 : (δ₀ / 10) * (((m₂ : ℝ) - (m₀ : ℝ)) / (a : ℝ) ^ 2) ≤ (2 / 10 : ℝ) * δ₀ * ((C : ℝ) * lam / (a : ℝ) ^ 2) := by
    have h1 := div_le_div_of_nonneg_right hm_span (sq_nonneg (a : ℝ))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ₀ / 10 by positivity)
    linarith only [h2, show (δ₀ / 10) * (2 * ((C : ℝ) * lam) / (a : ℝ) ^ 2) = (2 / 10 : ℝ) * δ₀ * ((C : ℝ) * lam / (a : ℝ) ^ 2) by ring]
  dsimp only [D] at hsum_Φ
  linarith only [hsum_Φ, hterm1, hterm2,
    show (C : ℝ) * lam / (a : ℝ) ^ 2 * ((7 / 10 : ℝ) * δ₀) = (7 / 10 : ℝ) * δ₀ * ((C : ℝ) * lam / (a : ℝ) ^ 2) by ring]

/-- **Shared Deterministic Multi-Cycle Telescoping Contradiction (Used by BOTH `G(n, p)` & `G(n, m)`):**
Chains `telescoping_single_cycle` across all complete cycles `[C_a, C_{a+1}]` in `[N / L_N^7, N - N^{1/2}]`,
accumulating `D(n_end) > N^{1/4} + 2`, contradicting `D(n_end) ≤ ℓ(n_end) + 2 ≤ N^{1/4} + 2`! -/
lemma telescoping_cycle_contradiction {N : ℕ} {q δ₀ w_step : ℝ} {s ℓ : ℕ → ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ Real.log 2)
    (hδ0 : 0 < δ₀) (hδ_hi : δ₀ ≤ 1 / 50)
    (hLN : (10 : ℝ) ^ 10 ≤ Real.log (N : ℝ))
    (hLN_δ : (10 : ℝ) ^ 16 / δ₀ ^ 2 ≤ Real.log (N : ℝ))
    (hN_rpow : (10 : ℝ) ^ 6 * (Real.log (N : ℝ)) ^ 10 ≤ (N : ℝ) ^ (δ₀ / 8))
    (hqLN : 4 < q * Real.log (N : ℝ))
    (hκ_ge : 4 * δ₀ ≤ 1 / 2 - 2 / (q * Real.log (N : ℝ)) - δ₀)
    (hw_eq : w_step = (1 / 2 - 2 / (q * Real.log (N : ℝ)) - δ₀) / 2 - δ₀ / 4)
    (hs_le_n : ∀ m : ℕ, (N : ℝ) / (Real.log (N : ℝ)) ^ 7 ≤ (m : ℝ) → m ≤ N → s m ≤ m)
    (hℓ_le : ∀ m : ℕ, (N : ℝ) / (Real.log (N : ℝ)) ^ 7 ≤ (m : ℝ) → m ≤ N → (ℓ m : ℝ) ≤ (m : ℝ) ^ (w_step - 3 * δ₀ / 4))
    (hT_lb : ∀ m : ℕ, (N : ℝ) / (Real.log (N : ℝ)) ^ 7 ≤ (m : ℝ) → m ≤ N →
      T_curve N q (m : ℝ) - 2 ≤ (s m : ℝ) + (ℓ m : ℝ))
    (hstep1 : ∀ a m, 12 ≤ a → (N : ℝ) / (Real.log (N : ℝ)) ^ 7 ≤ (cycleStart q a : ℝ) →
      (cycleStart q (a + 1) : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) →
      cycleStart q a ≤ m → m ≤ cycleStart q (a + 1) →
      (2 / q) * Real.log ((m : ℝ) / (cycleStart q a : ℝ)) < 1 / 2 - 2 / (q * Real.log (N : ℝ)) - δ₀ →
      let r := ⌊(m : ℝ) ^ w_step⌋₊
      s (m + r * (a - 1)) ≤ s m + ℓ m + r)
    (hstep2 : ∀ a m, 12 ≤ a → (N : ℝ) / (Real.log (N : ℝ)) ^ 7 ≤ (cycleStart q a : ℝ) →
      (cycleStart q (a + 1) : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) →
      cycleStart q a ≤ m → m ≤ cycleStart q (a + 1) →
      1 / 2 - 2 / (q * Real.log (N : ℝ)) - δ₀ ≤ (2 / q) * Real.log ((m : ℝ) / (cycleStart q a : ℝ)) →
      let r := ⌊(m : ℝ) ^ w_step⌋₊
      s (m + r * a) ≤ s m + ℓ m + r) : False := by
  set LN := Real.log (N : ℝ)
  set M_lo : ℕ := Nat.ceil ((N : ℝ) / LN ^ 7)
  set M_hi : ℕ := ⌊(N : ℝ) - (N : ℝ) ^ (1 / 2 : ℝ)⌋₊
  have hLN_pos : 0 < LN := by linarith only [hLN]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    by_contra h; push Not at h
    have h0 : N = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg N)
    subst h0; simp [LN] at hLN; linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have h := Real.exp_le_exp.mpr hLN; rw [Real.exp_log hN_pos] at h
    exact le_trans (by linarith [Real.add_one_le_exp ((10 : ℝ) ^ 10)]) h
  have hN_rpow12 : (10 : ℝ) ^ 6 * LN ^ 10 ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    le_trans hN_rpow (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hδ_hi]))
  have hN_ge_LN10 : (10 : ℝ) ^ 6 * LN ^ 10 ≤ (N : ℝ) :=
    le_trans hN_rpow12 (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN_ge1 (show (1 / 2 : ℝ) ≤ 1 by norm_num))
  have hM_lo_ge : (10 : ℝ) ^ 6 * LN ^ 3 ≤ (N : ℝ) / LN ^ 7 := by
    rw [le_div_iff₀ (pow_pos hLN_pos 7)]
    linarith only [hN_ge_LN10, show (10 : ℝ) ^ 6 * LN ^ 3 * LN ^ 7 = (10 : ℝ) ^ 6 * LN ^ 10 by ring]
  -- Pick first `a₀` with `M_lo ≤ cycleStart q a₀`:
  have hex_ge : ∃ a : ℕ, 1 ≤ a ∧ M_lo ≤ cycleStart q a :=
    ⟨M_lo + 1, by omega, le_trans (by omega) (a_le_cycleStart (by omega))⟩
  set a₀ : ℕ := Nat.find hex_ge
  have ha0_spec : 1 ≤ a₀ ∧ M_lo ≤ cycleStart q a₀ := Nat.find_spec hex_ge
  have ha0_ge13 : 13 ≤ a₀ := by
    by_contra h; push Not at h
    have h1 := cycleStart_le_of_a_le_12 ha0_spec.1 (by omega) hq1
    have h2 : (12012 : ℝ) < (M_lo : ℝ) := by
      have h3 : (12012 : ℝ) < (N : ℝ) / LN ^ 7 := by
        have : (1 : ℝ) ≤ LN ^ 3 := one_le_pow₀ (by linarith only [hLN])
        nlinarith only [hM_lo_ge, this]
      exact lt_of_lt_of_le h3 (Nat.le_ceil _)
    have h4 : (cycleStart q a₀ : ℝ) ≤ 12012 := by exact_mod_cast h1
    have h5 : (M_lo : ℝ) ≤ (cycleStart q a₀ : ℝ) := by exact_mod_cast ha0_spec.2
    linarith only [h2, h4, h5]
  have hCa0_le : cycleStart q a₀ ≤ 3 * M_lo := by
    have hprev_lt : cycleStart q (a₀ - 1) < M_lo := by
      have hmin := Nat.find_min hex_ge (show a₀ - 1 < a₀ by omega)
      by_contra hge; push Not at hge; exact hmin ⟨by omega, hge⟩
    have hstep3 := cycleStart_succ_le_three_mul (q := q) (a := a₀ - 1) (by omega) hq1
    rw [show a₀ - 1 + 1 = a₀ by omega] at hstep3
    omega
  -- Pick first `a_stop ≥ a₀` with `M_hi < cycleStart q (a_stop + 1)` (so `a_last := a_stop - 1` has `C_{a_last+1} ≤ M_hi` and `C_{a_last+2} > M_hi`):
  have hex_hi : ∃ a : ℕ, a₀ ≤ a ∧ M_hi < cycleStart q (a + 1) :=
    ⟨max a₀ (M_hi + 1), le_max_left _ _, lt_of_lt_of_le (by omega) (a_le_cycleStart (by omega))⟩
  set a_stop : ℕ := Nat.find hex_hi
  have hastop_spec : a₀ ≤ a_stop ∧ M_hi < cycleStart q (a_stop + 1) := Nat.find_spec hex_hi
  have hastop_gt : M_hi < cycleStart q (a_stop + 1) := hastop_spec.2
  -- Verify `a₀ < a_stop` (because `C_{a₀ + 1} ≤ 3 * C_{a₀} + 1 ≤ 9 * M_lo + 1 ≤ M_hi`):
  have ha0_lt_stop : a₀ < a_stop := by
    have hC1_le : cycleStart q (a₀ + 1) ≤ M_hi := by
      have h1 := cycleStart_succ_le_three_mul (q := q) (a := a₀) (by omega) hq1
      have h2 : (9 * M_lo + 1 : ℝ) ≤ (N : ℝ) - (N : ℝ) ^ (1 / 2 : ℝ) := by
        have hM_lt : (M_lo : ℝ) < (N : ℝ) / LN ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
        have hdiv_le : (N : ℝ) / LN ^ 7 ≤ (N : ℝ) / 100 :=
          div_le_div_of_nonneg_left hN_pos.le (by norm_num) (by
            have : (10 : ℝ) ≤ LN := by linarith only [hLN]
            have h7 := pow_le_pow_left₀ (by norm_num) this 7; norm_num at h7; linarith only [h7])
        have hsqrt_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / 10 := by
          have hsp : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
          have h10 : (10 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
            have : (1 : ℝ) ≤ LN ^ 10 := one_le_pow₀ (by linarith only [hLN]); nlinarith only [hN_rpow12, this]
          nlinarith only [hsp, h10, Real.rpow_pos_of_pos hN_pos (1 / 2 : ℝ)]
        have hN_100 : (1000 : ℝ) ≤ (N : ℝ) := by
          have : (1 : ℝ) ≤ LN ^ 10 := one_le_pow₀ (by linarith only [hLN]); nlinarith only [hN_ge_LN10, this]
        linarith only [hM_lt, hdiv_le, hsqrt_le, hN_100]
      have h3 : (cycleStart q (a₀ + 1) : ℝ) ≤ (N : ℝ) - (N : ℝ) ^ (1 / 2 : ℝ) := by
        have h1R : (cycleStart q (a₀ + 1) : ℝ) ≤ 9 * (M_lo : ℝ) + 1 := by exact_mod_cast (show cycleStart q (a₀ + 1) ≤ 9 * M_lo + 1 by omega)
        linarith only [h1R, h2]
      exact Nat.le_floor h3
    by_contra h; push Not at h
    have heq : a_stop = a₀ := by omega
    rw [heq] at hastop_gt; omega
  set a_last : ℕ := a_stop - 1
  have ha0_le_last : a₀ ≤ a_last := by omega
  have hC_last_hi : ∀ a, a₀ ≤ a → a ≤ a_last →
      (N : ℝ) / LN ^ 7 ≤ (cycleStart q a : ℝ) ∧ (cycleStart q (a + 1) : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
    intro a ha_lo ha_hi
    have hhi : cycleStart q (a + 1) ≤ M_hi := by
      have hnot := Nat.find_min hex_hi (show a < a_stop by omega)
      by_contra hgt; push Not at hgt; exact hnot ⟨ha_lo, hgt⟩
    have hhiR : (cycleStart q (a + 1) : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
      have hfl : (M_hi : ℝ) ≤ (N : ℝ) - (N : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (by
        have h1 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN_ge1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
        linarith only [h1])
      have h2 : (cycleStart q (a + 1) : ℝ) ≤ (M_hi : ℝ) := by exact_mod_cast hhi
      linarith only [h2, hfl]
    -- Show `M_lo ≤ cycleStart q a` by induction from `a₀` using `cycleStart_spec` (`C_k < C_{k+1}`)!
    have hlo_all : ∀ k, M_lo ≤ cycleStart q (a₀ + k) := by
      intro k; induction k with
      | zero => simpa using ha0_spec.2
      | succ k ih =>
        have hM_le : (N : ℝ) / LN ^ 7 ≤ (cycleStart q (a₀ + k) : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast ih)
        have hL_ge : (10 : ℝ) ^ 8 ≤ Real.log (cycleStart q (a₀ + k) : ℝ) := by
          have h := Real.log_le_log (by positivity) hM_le
          rw [Real.log_div hN_pos.ne' (pow_pos hLN_pos 7).ne', Real.log_pow] at h; push_cast at h
          have hlogL := log_le_rpow_quarter (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN])
          have hqtr : LN ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * LN := by
            have h34 : (100000 : ℝ) ≤ LN ^ (3 / 4 : ℝ) := by
              have h' := Real.rpow_le_rpow (by positivity) (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN]) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
              have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              linarith only [h', heq]
            have hsp : LN ^ (1 / 4 : ℝ) * LN ^ (3 / 4 : ℝ) = LN := by rw [← Real.rpow_add hLN_pos]; norm_num
            nlinarith only [h34, hsp, Real.rpow_pos_of_pos hLN_pos (1 / 4 : ℝ)]
          nlinarith only [h, hlogL, hqtr, hLN]
        have hqL_ge : 3 ≤ q * Real.log (cycleStart q (a₀ + k) : ℝ) := by
          have h := Real.log_le_log (by positivity) hM_le
          rw [Real.log_div hN_pos.ne' (pow_pos hLN_pos 7).ne', Real.log_pow] at h; push_cast at h
          have hlogL := log_le_rpow_quarter (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN])
          have hqtr : LN ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * LN := by
            have h34 : (100000 : ℝ) ≤ LN ^ (3 / 4 : ℝ) := by
              have h' := Real.rpow_le_rpow (by positivity) (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN]) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
              have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              linarith only [h', heq]
            have hsp : LN ^ (1 / 4 : ℝ) * LN ^ (3 / 4 : ℝ) = LN := by rw [← Real.rpow_add hLN_pos]; norm_num
            nlinarith only [h34, hsp, Real.rpow_pos_of_pos hLN_pos (1 / 4 : ℝ)]
          have h8 : (8 / 10 : ℝ) * LN ≤ Real.log (cycleStart q (a₀ + k) : ℝ) := by nlinarith only [h, hlogL, hqtr, hLN]
          nlinarith only [h8, hqLN, hq0]
        have hlt := (cycleStart_spec (q := q) (a := a₀ + k) (by omega) hq0 hq1 hL_ge hqL_ge).2.2.2.2.2.2.1
        rw [show a₀ + (k + 1) = (a₀ + k) + 1 by omega]; omega
    have hM_le_a : M_lo ≤ cycleStart q a := by
      have h := hlo_all (a - a₀); rwa [show a₀ + (a - a₀) = a by omega] at h
    exact ⟨le_trans (Nat.le_ceil _) (by exact_mod_cast hM_le_a), hhiR⟩
  -- Chain `telescoping_single_cycle` from `a₀` through `a_last`!
  set D : ℕ → ℝ := fun m => T_curve N q (m : ℝ) - (s m : ℝ)
  have hchain : ∀ k : ℕ, a₀ + k ≤ a_last + 1 →
      ∃ m : ℕ, cycleStart q (a₀ + k) ≤ m ∧ m ≤ cycleStart q (a₀ + k) + ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ ∧
        D (cycleStart q a₀) ≤ D m := by
    intro k; induction k with
    | zero =>
      intro _; exact ⟨cycleStart q a₀, le_rfl, Nat.le_add_right _ _, le_rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨m, hm_ge, hm_le, hD_ge⟩ := ih (by omega)
      have hbd := hC_last_hi (a₀ + k) (by omega) (by omega)
      obtain ⟨m', hm'_ge, hm'_le, hgain⟩ := telescoping_single_cycle (N := N) (a := a₀ + k) (m₀ := m)
        (by omega) hq0 hq1 hδ0 hδ_hi hLN hLN_δ hN_rpow hbd.1 hbd.2 hqLN hκ_ge hw_eq
        hm_ge hm_le
        (fun x hx1 hx2 => hℓ_le x (le_trans hbd.1 (by exact_mod_cast hx1)) hx2)
        (fun x hx1 hx2 hlt => hstep1 (a₀ + k) x (by omega) hbd.1 hbd.2 hx1 hx2 hlt)
        (fun x hx1 hx2 hge => hstep2 (a₀ + k) x (by omega) hbd.1 hbd.2 hx1 hx2 hge)
      have hgain_nn : 0 ≤ (1 / 2 : ℝ) * δ₀ * ((cycleStart q (a₀ + k) : ℝ) * (q / 2) / ((a₀ + k : ℕ) : ℝ) ^ 2) := by positivity
      rw [show a₀ + (k + 1) = (a₀ + k) + 1 by omega]
      exact ⟨m', hm'_ge, hm'_le, by dsimp only [D] at hD_ge ⊢; linarith only [hD_ge, hgain, hgain_nn]⟩
  -- Run to `a_last`, then apply ONE more `telescoping_single_cycle` at `a_last` to harvest its explicit positive gain!
  obtain ⟨m_pre, hm_pre_ge, hm_pre_le, hD_pre⟩ := hchain (a_last - a₀) (by omega)
  rw [show a₀ + (a_last - a₀) = a_last by omega] at hm_pre_ge hm_pre_le
  have hbd_last := hC_last_hi a_last ha0_le_last le_rfl
  obtain ⟨m_end, hm_end_ge, hm_end_le, hgain_last⟩ := telescoping_single_cycle (N := N) (a := a_last) (m₀ := m_pre)
    (by omega) hq0 hq1 hδ0 hδ_hi hLN hLN_δ hN_rpow hbd_last.1 hbd_last.2 hqLN hκ_ge hw_eq
    hm_pre_ge hm_pre_le
    (fun x hx1 hx2 => hℓ_le x (le_trans hbd_last.1 (by exact_mod_cast hx1)) hx2)
    (fun x hx1 hx2 hlt => hstep1 a_last x (by omega) hbd_last.1 hbd_last.2 hx1 hx2 hlt)
    (fun x hx1 hx2 hge => hstep2 a_last x (by omega) hbd_last.1 hbd_last.2 hx1 hx2 hge)
  -- Lower bound `C_{a_last} ≥ N / 10` (since `C_{a_last + 2} > M_hi` and `C_{a+1} ≤ 3 C_a + 1`)!
  have hC_last_ge : (N : ℝ) / 10 ≤ (cycleStart q a_last : ℝ) := by
    have h1 := cycleStart_succ_le_three_mul (q := q) (a := a_last) (by omega) hq1
    have h2 := cycleStart_succ_le_three_mul (q := q) (a := a_last + 1) (by omega) hq1
    have h3 : a_last + 1 + 1 = a_stop + 1 := by omega
    rw [h3] at h2
    have h4 : M_hi < 9 * cycleStart q a_last + 4 := by omega
    have hMhi_ge : (N : ℝ) - (N : ℝ) ^ (1 / 2 : ℝ) - 1 ≤ (M_hi : ℝ) := by
      have h := Nat.lt_floor_add_one ((N : ℝ) - (N : ℝ) ^ (1 / 2 : ℝ)); linarith only [h]
    have hsqrt_le : (N : ℝ) ^ (1 / 2 : ℝ) + 5 ≤ (N : ℝ) / 10 := by
      have hsp : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      have h100 : (100 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        have : (1 : ℝ) ≤ LN ^ 10 := one_le_pow₀ (by linarith only [hLN]); nlinarith only [hN_rpow12, this]
      nlinarith only [hsp, h100]
    have h4R : (M_hi : ℝ) ≤ 9 * (cycleStart q a_last : ℝ) + 4 := by exact_mod_cast (show M_hi ≤ 9 * cycleStart q a_last + 4 by omega)
    linarith only [hMhi_ge, hsqrt_le, h4R]
  -- Upper bound `a_last ≤ 2.5 * LN / q` (from `cycleStart_spec` at `a_last`):
  have ha_last_hi : (a_last : ℝ) ≤ (25 / 10 : ℝ) * LN / q := by
    have hL_ge : (10 : ℝ) ^ 8 ≤ Real.log (cycleStart q a_last : ℝ) := by
      have h := Real.log_le_log (by positivity) hC_last_ge
      rw [Real.log_div hN_pos.ne' (by norm_num)] at h
      have hlog10 : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
      linarith only [h, hlog10, hLN]
    have hqL_ge : 3 ≤ q * Real.log (cycleStart q a_last : ℝ) := by
      have h := Real.log_le_log (by positivity) hC_last_ge
      rw [Real.log_div hN_pos.ne' (by norm_num)] at h
      have hlog10 : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
      have h8 : (8 / 10 : ℝ) * LN ≤ Real.log (cycleStart q a_last : ℝ) := by linarith only [h, hlog10, hLN]
      nlinarith only [h8, hqLN, hq0]
    have hspec := (cycleStart_spec (q := q) (a := a_last) (by omega) hq0 hq1 hL_ge hqL_ge).2.2.2.2.1
    have hle_LN : Real.log (cycleStart q a_last : ℝ) ≤ LN := by
      have hC_le : (cycleStart q a_last : ℝ) ≤ (N : ℝ) := by
        have hlt := (cycleStart_spec (q := q) (a := a_last) (by omega) hq0 hq1 hL_ge hqL_ge).2.2.2.2.2.2.1
        have h1 : (cycleStart q a_last : ℝ) ≤ (cycleStart q (a_last + 1) : ℝ) := by exact_mod_cast hlt.le
        linarith only [h1, hbd_last.2, Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ)]
      exact Real.log_le_log (lt_of_lt_of_le (by positivity) hC_last_ge) hC_le
    exact le_trans hspec (div_le_div_of_nonneg_right (by linarith only [hle_LN]) hq0.le)
  -- Lower bound the last-cycle gain `≥ (δ₀ / 4) * N / LN^5`:
  have hgain_big : (δ₀ / 4) * ((N : ℝ) / LN ^ 5)
      ≤ (1 / 2 : ℝ) * δ₀ * ((cycleStart q a_last : ℝ) * (q / 2) / (a_last : ℝ) ^ 2) := by
    have ha_pos : (0 : ℝ) < (a_last : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : (a_last : ℝ) ^ 2 ≤ ((25 / 10 : ℝ) * LN / q) ^ 2 := pow_le_pow_left₀ ha_pos.le ha_last_hi 2
    have h1 : ((N : ℝ) / 10) * (q / 2) / (((25 / 10 : ℝ) * LN / q) ^ 2)
        ≤ (cycleStart q a_last : ℝ) * (q / 2) / (a_last : ℝ) ^ 2 :=
      le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_last_ge (by positivity)) (by positivity))
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha_pos) hden)
    have h2 : ((N : ℝ) / 10) * (q / 2) / (((25 / 10 : ℝ) * LN / q) ^ 2) = (N : ℝ) * q ^ 3 / (125 * LN ^ 2) := by
      field_simp [hq0.ne', hLN_pos.ne']; ring
    have hq3 : 64 / LN ^ 3 ≤ q ^ 3 := by
      have hq4 : 4 / LN ≤ q := (div_le_iff₀ hLN_pos).mpr (by linarith only [hqLN])
      have h := pow_le_pow_left₀ (by positivity) hq4 3
      rw [div_pow] at h; norm_num at h; exact h
    have h3 : (1 / 2 : ℝ) * ((N : ℝ) / LN ^ 5) ≤ (N : ℝ) * q ^ 3 / (125 * LN ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hq3 hN_pos.le
      have hdiv := div_le_div_of_nonneg_right hm (show 0 ≤ 125 * LN ^ 2 by positivity)
      have heq : (N : ℝ) * (64 / LN ^ 3) / (125 * LN ^ 2) = (64 / 125 : ℝ) * ((N : ℝ) / LN ^ 5) := by
        field_simp [hLN_pos.ne']
      rw [heq] at hdiv
      have hnn : 0 ≤ (N : ℝ) / LN ^ 5 := by positivity
      nlinarith only [hdiv, hnn]
    have h4 : (1 / 2 : ℝ) * ((N : ℝ) / LN ^ 5) ≤ (cycleStart q a_last : ℝ) * (q / 2) / (a_last : ℝ) ^ 2 := by
      linarith only [h1, h2, h3]
    have hm := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (1 / 2 : ℝ) * δ₀ by positivity)
    linarith only [hm, show (1 / 2 : ℝ) * δ₀ * ((1 / 2 : ℝ) * ((N : ℝ) / LN ^ 5)) = (δ₀ / 4) * ((N : ℝ) / LN ^ 5) by ring]
  -- Compare `D(C_{a₀}) ≥ -4 * N / LN^7` with `D(m_end) ≤ ℓ(m_end) + 2 ≤ N^{1/4} + 2`!
  have hm_end_lo : (N : ℝ) / LN ^ 7 ≤ (m_end : ℝ) := by
    have h1 := hbd_last.1
    have hC_lt : cycleStart q a_last < cycleStart q (a_last + 1) := by
      have hL_ge : (10 : ℝ) ^ 8 ≤ Real.log (cycleStart q a_last : ℝ) := by
        have h := Real.log_le_log (by positivity) hC_last_ge
        rw [Real.log_div hN_pos.ne' (by norm_num)] at h
        have hlog10 : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
        linarith only [h, hlog10, hLN]
      have hqL_ge : 3 ≤ q * Real.log (cycleStart q a_last : ℝ) := by
        have h := Real.log_le_log (by positivity) hC_last_ge
        rw [Real.log_div hN_pos.ne' (by norm_num)] at h
        have hlog10 : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
        have h8 : (8 / 10 : ℝ) * LN ≤ Real.log (cycleStart q a_last : ℝ) := by linarith only [h, hlog10, hLN]
        nlinarith only [h8, hqLN, hq0]
      exact (cycleStart_spec (q := q) (a := a_last) (by omega) hq0 hq1 hL_ge hqL_ge).2.2.2.2.2.2.1
    exact le_trans h1 (by exact_mod_cast (show cycleStart q a_last ≤ m_end by omega))
  have hm_end_le_N : m_end ≤ N := by
    have h1 : (m_end : ℝ) ≤ (cycleStart q (a_last + 1) : ℝ) + (N : ℝ) ^ (1 / 3 : ℝ) := by
      have hfl : (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have hmR : (m_end : ℝ) ≤ (cycleStart q (a_last + 1) : ℝ) + (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hm_end_le
      linarith only [hmR, hfl]
    have h2 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    exact_mod_cast (by linarith only [h1, h2, hbd_last.2] : (m_end : ℝ) ≤ (N : ℝ))
  have hCa0_lo : (N : ℝ) / LN ^ 7 ≤ (cycleStart q a₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast ha0_spec.2)
  have hCa0_le_N : cycleStart q a₀ ≤ N := by
    have hbd0 := hC_last_hi a₀ le_rfl ha0_le_last
    have hC1 : (cycleStart q (a₀ + 1) : ℝ) ≤ (N : ℝ) := by linarith only [hbd0.2, Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ)]
    have hM_lt : (M_lo : ℝ) < (N : ℝ) / LN ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiv_le : (N : ℝ) / LN ^ 7 ≤ (N : ℝ) / 100 :=
      div_le_div_of_nonneg_left hN_pos.le (by norm_num) (by
        have : (10 : ℝ) ≤ LN := by linarith only [hLN]
        have h7 := pow_le_pow_left₀ (by norm_num) this 7; norm_num at h7; linarith only [h7])
    have hN_100 : (1000 : ℝ) ≤ (N : ℝ) := by
      have : (1 : ℝ) ≤ LN ^ 10 := one_le_pow₀ (by linarith only [hLN]); nlinarith only [hN_ge_LN10, this]
    have hCa0R : (cycleStart q a₀ : ℝ) ≤ 3 * (M_lo : ℝ) := by exact_mod_cast hCa0_le
    exact_mod_cast (by linarith only [hCa0R, hM_lt, hdiv_le, hN_100] : (cycleStart q a₀ : ℝ) ≤ (N : ℝ))
  have hD0_ge : -(4 : ℝ) * ((N : ℝ) / LN ^ 7) ≤ D (cycleStart q a₀) := by
    have hs0 : (s (cycleStart q a₀) : ℝ) ≤ (cycleStart q a₀ : ℝ) := by exact_mod_cast hs_le_n (cycleStart q a₀) hCa0_lo hCa0_le_N
    have hT0_nn : 0 ≤ T_curve N q (cycleStart q a₀ : ℝ) := by
      have hL0_ge : (10 : ℝ) ^ 8 ≤ Real.log (cycleStart q a₀ : ℝ) := by
        have h := Real.log_le_log (by positivity) hCa0_lo
        rw [Real.log_div hN_pos.ne' (pow_pos hLN_pos 7).ne', Real.log_pow] at h; push_cast at h
        have hlogL := log_le_rpow_quarter (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN])
        have hqtr : LN ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * LN := by
          have h34 : (100000 : ℝ) ≤ LN ^ (3 / 4 : ℝ) := by
            have h' := Real.rpow_le_rpow (by positivity) (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN]) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
            have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            linarith only [h', heq]
          have hsp : LN ^ (1 / 4 : ℝ) * LN ^ (3 / 4 : ℝ) = LN := by rw [← Real.rpow_add hLN_pos]; norm_num
          nlinarith only [h34, hsp, Real.rpow_pos_of_pos hLN_pos (1 / 4 : ℝ)]
        nlinarith only [h, hlogL, hqtr, hLN]
      have hqL0_ge : 3 ≤ q * Real.log (cycleStart q a₀ : ℝ) := by
        have h := Real.log_le_log (by positivity) hCa0_lo
        rw [Real.log_div hN_pos.ne' (pow_pos hLN_pos 7).ne', Real.log_pow] at h; push_cast at h
        have hlogL := log_le_rpow_quarter (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN])
        have hqtr : LN ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * LN := by
          have h34 : (100000 : ℝ) ≤ LN ^ (3 / 4 : ℝ) := by
            have h' := Real.rpow_le_rpow (by positivity) (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN]) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
            have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            linarith only [h', heq]
          have hsp : LN ^ (1 / 4 : ℝ) * LN ^ (3 / 4 : ℝ) = LN := by rw [← Real.rpow_add hLN_pos]; norm_num
          nlinarith only [h34, hsp, Real.rpow_pos_of_pos hLN_pos (1 / 4 : ℝ)]
        have h8 : (8 / 10 : ℝ) * LN ≤ Real.log (cycleStart q a₀ : ℝ) := by nlinarith only [h, hlogL, hqtr, hLN]
        nlinarith only [h8, hqLN, hq0]
      have hLN_le2 : LN ≤ 2 * Real.log (cycleStart q a₀ : ℝ) := by
        have h := Real.log_le_log (by positivity) hCa0_lo
        rw [Real.log_div hN_pos.ne' (pow_pos hLN_pos 7).ne', Real.log_pow] at h; push_cast at h
        have hlogL := log_le_rpow_quarter (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN])
        have hqtr : LN ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * LN := by
          have h34 : (100000 : ℝ) ≤ LN ^ (3 / 4 : ℝ) := by
            have h' := Real.rpow_le_rpow (by positivity) (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN]) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
            have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            linarith only [h', heq]
          have hsp : LN ^ (1 / 4 : ℝ) * LN ^ (3 / 4 : ℝ) = LN := by rw [← Real.rpow_add hLN_pos]; norm_num
          nlinarith only [h34, hsp, Real.rpow_pos_of_pos hLN_pos (1 / 4 : ℝ)]
        nlinarith only [h, hlogL, hqtr, hLN]
      have hT_lo := (T_curve_spec hCa0_le_N hL0_ge hLN_le2 hq0 hq1 hqL0_ge).1
      exact le_trans (by positivity) hT_lo
    have hCa0_ub : (cycleStart q a₀ : ℝ) ≤ 4 * ((N : ℝ) / LN ^ 7) := by
      have h1 : (cycleStart q a₀ : ℝ) ≤ 3 * (M_lo : ℝ) := by exact_mod_cast hCa0_le
      have h2 : (M_lo : ℝ) < (N : ℝ) / LN ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : (3 : ℝ) ≤ (N : ℝ) / LN ^ 7 := by
        have : (1 : ℝ) ≤ LN ^ 3 := one_le_pow₀ (by linarith only [hLN]); nlinarith only [hM_lo_ge, this]
      linarith only [h1, h2, h3]
    dsimp only [D]; linarith only [hs0, hT0_nn, hCa0_ub]
  have hDend_le : D m_end ≤ (N : ℝ) ^ (1 / 4 : ℝ) + 2 := by
    have hlb := hT_lb m_end hm_end_lo hm_end_le_N
    have hℓ := hℓ_le m_end hm_end_lo hm_end_le_N
    have hm_pos : (0 : ℝ) < (m_end : ℝ) := lt_of_lt_of_le (by positivity) hm_end_lo
    have hw_lt : w_step - 3 * δ₀ / 4 ≤ 1 / 4 := by
      rw [hw_eq]
      have : 0 < 2 / (q * LN) := by positivity
      linarith only [this, hδ0]
    have hℓ_N : (ℓ m_end : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      le_trans hℓ (le_trans (Real.rpow_le_rpow_of_exponent_le (by
        have h1 : (1 : ℝ) ≤ (N : ℝ) / LN ^ 7 := by
          have : (1 : ℝ) ≤ LN ^ 3 := one_le_pow₀ (by linarith only [hLN]); nlinarith only [hM_lo_ge, this]
        linarith only [h1, hm_end_lo]) hw_lt)
        (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hm_end_le_N) (by norm_num)))
    dsimp only [D]; linarith only [hlb, hℓ_N]
  -- Final contradiction: `(δ₀ / 4) * (N / LN^5) - 4 * (N / LN^7) > N^{1/4} + 2`!
  have h4_le : 4 * ((N : ℝ) / LN ^ 7) ≤ (δ₀ / 8) * ((N : ℝ) / LN ^ 5) := by
    have hLN2_ge : 32 / δ₀ ≤ LN ^ 2 := by
      have h1 : 32 / δ₀ ≤ (10 : ℝ) ^ 16 / δ₀ ^ 2 := by
        rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]; nlinarith only [hδ0, hδ_hi]
      have h2 : LN ≤ LN ^ 2 := by nlinarith only [hLN]
      linarith only [h1, hLN_δ, h2]
    have h32 : 32 ≤ LN ^ 2 * δ₀ := (div_le_iff₀ hδ0).mp hLN2_ge
    rw [show 4 * ((N : ℝ) / LN ^ 7) = (4 / LN ^ 2) * ((N : ℝ) / LN ^ 5) by field_simp [hLN_pos.ne']]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (sq_pos_of_pos hLN_pos) (by norm_num)]; linarith only [h32]
  have hN14_lt : (N : ℝ) ^ (1 / 4 : ℝ) + 2 < (δ₀ / 8) * ((N : ℝ) / LN ^ 5) := by
    have hN34 : (10 : ℝ) ^ 6 * LN ^ 10 ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
      le_trans hN_rpow12 (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
    have hsp : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    have hδ_inv : 16 / δ₀ ≤ LN := by
      have h1 : 16 / δ₀ ≤ (10 : ℝ) ^ 16 / δ₀ ^ 2 := by
        rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]; nlinarith only [hδ0, hδ_hi]
      linarith only [h1, hLN_δ]
    have h16 : 16 * LN ^ 5 ≤ δ₀ * LN ^ 6 := by
      have h1 : 16 ≤ LN * δ₀ := (div_le_iff₀ hδ0).mp hδ_inv
      have h5 : (0 : ℝ) ≤ LN ^ 5 := by positivity
      nlinarith only [h1, h5, show LN ^ 6 = LN * LN ^ 5 by ring]
    have hLN6_le : LN ^ 6 ≤ (10 : ℝ) ^ 6 * LN ^ 10 := by
      have h4 : (1 : ℝ) ≤ LN ^ 4 := one_le_pow₀ (by linarith only [hLN])
      have h6 : (0 : ℝ) ≤ LN ^ 6 := by positivity
      nlinarith only [h4, h6, show LN ^ 6 * LN ^ 4 = LN ^ 10 by ring]
    have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (16 : ℝ) ≤ (N : ℝ) := by
        have : (1 : ℝ) ≤ LN ^ 10 := one_le_pow₀ (by linarith only [hLN]); nlinarith only [hN_ge_LN10, this]
      have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      have h16_4 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [h2, h16_4]
    have hLHS : 2 * (N : ℝ) ^ (1 / 4 : ℝ) < (δ₀ / 8) * ((N : ℝ) / LN ^ 5) := by
      rw [show (δ₀ / 8) * ((N : ℝ) / LN ^ 5) = (δ₀ * (N : ℝ)) / (8 * LN ^ 5) by ring, lt_div_iff₀ (by positivity)]
      have hstrict : 16 * LN ^ 5 < δ₀ * (N : ℝ) ^ (3 / 4 : ℝ) := by
        have hLN6_lt : LN ^ 6 < (10 : ℝ) ^ 6 * LN ^ 10 := by
          have h4 : (1 : ℝ) ≤ LN ^ 4 := one_le_pow₀ (by linarith only [hLN])
          have h6 : (0 : ℝ) < LN ^ 6 := pow_pos hLN_pos 6
          nlinarith only [h4, h6, show LN ^ 6 * LN ^ 4 = LN ^ 10 by ring]
        nlinarith only [h16, hLN6_lt, hN34, hδ0]
      have hm := mul_lt_mul_of_pos_left hstrict (Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ))
      linarith only [hm,
        show (N : ℝ) ^ (1 / 4 : ℝ) * (16 * LN ^ 5) = 2 * (N : ℝ) ^ (1 / 4 : ℝ) * (8 * LN ^ 5) by ring,
        show (N : ℝ) ^ (1 / 4 : ℝ) * (δ₀ * (N : ℝ) ^ (3 / 4 : ℝ)) = δ₀ * (N : ℝ) by
          calc (N : ℝ) ^ (1 / 4 : ℝ) * (δ₀ * (N : ℝ) ^ (3 / 4 : ℝ))
              = δ₀ * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) := by ring
            _ = δ₀ * (N : ℝ) := by rw [hsp]]
    linarith only [hLHS, h2_le]
  dsimp only [D] at hD_pre hD0_ge hDend_le
  linarith only [hD0_ge, hD_pre, hgain_last, hgain_big, h4_le, hN14_lt, hDend_le]

/-! ### Part 5.4: Exact `G(n, ⌊p C(n, 2)⌋)` vs. `G(n, p)` Independent-Set Expectation Sandwich -/

lemma chromaticNumber_le_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.chromaticNumber ≤ (n : ℕ∞) :=
  (chromaticNumber_le_iff_colorable_bridge G).mpr ⟨⟨id, fun h => G.ne_of_adj h⟩⟩

/-- Elementary sandwich `(1 / 2) * muFn q b n ≤ E_{G(n, ⌊p C(n, 2)⌋)}[I_b] ≤ 2 * muFn q b n`
whenever `0 < p ≤ 1 / 2`, `100 * (b.choose 2)^2 ≤ n.choose 2`, and `100 ≤ n`. -/
lemma gnmExp_indepSetCount_sandwich {n b : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hB2 : 100 * (b.choose 2) ^ 2 + 100 * b.choose 2 + 100 ≤ n.choose 2) :
    let q := -Real.log (1 - p)
    let m := ⌊p * (n.choose 2 : ℝ)⌋₊
    (1 / 2 : ℝ) * muFn q b n ≤ gnmExp n m (fun G => (indepSetCount G b : ℝ)) ∧
    gnmExp n m (fun G => (indepSetCount G b : ℝ)) ≤ 2 * muFn q b n := by
  intro q m
  set M := n.choose 2
  set B := b.choose 2
  have hM_pos_nat : 0 < M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have h1p_pos : 0 < 1 - p := by linarith only [hp1]
  have h1p_ge : (1 / 2 : ℝ) ≤ 1 - p := by linarith only [hp1]
  have hm_le_pM : (m : ℝ) ≤ p * (M : ℝ) := Nat.floor_le (by positivity)
  have hpM_lt_m1 : p * (M : ℝ) - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one (p * (M : ℝ)); linarith only [this]
  have hm_le_half : 2 * m ≤ M := by
    have h1 : 2 * (m : ℝ) ≤ (M : ℝ) := by nlinarith only [hm_le_pM, hp1, hM_pos]
    exact_mod_cast h1
  have hBM_lt : B + m < M := by omega
  have h1p_exp : (1 - p) ^ B = Real.exp (-q * (B : ℝ)) := by
    dsimp only [q]; rw [neg_neg, ← Real.exp_log h1p_pos, ← Real.exp_natCast_mul]
    congr 1; rw [Real.log_exp]; ring
  rw [gnmExp_indepSetCount]; unfold muFn; rw [← h1p_exp]
  constructor
  · -- Lower bound: `(1 - m / (M - B))^B ≤ C(M - B, m) / C(M, m)` via `pow_le_choose_sub_div_choose`!
    have hlow := pow_le_choose_sub_div_choose (N := M) (F := B) (m := m) hBM_lt
    have hratio : (1 / 2 : ℝ) * (1 - p) ^ B ≤ (1 - (m : ℝ) / ((M - B : ℕ) : ℝ)) ^ B := by
      have hMB_ge : (M : ℝ) / 2 ≤ ((M - B : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : B ≤ M)]
        have : 2 * (B : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 * B ≤ M by omega)
        linarith only [this]
      have hMB_pos : (0 : ℝ) < ((M - B : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hMB_ge
      have hsub_ge : (1 - p) * (1 - 4 * (B : ℝ) / (M : ℝ)) ≤ 1 - (m : ℝ) / ((M - B : ℕ) : ℝ) := by
        have h1 : (m : ℝ) / ((M - B : ℕ) : ℝ) ≤ p + 2 * (B : ℝ) / (M : ℝ) := by
          have h2 : (m : ℝ) / ((M - B : ℕ) : ℝ) ≤ p * (M : ℝ) / ((M - B : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hm_le_pM hMB_pos.le
          have h3 : p * (M : ℝ) / ((M - B : ℕ) : ℝ) - p = p * (B : ℝ) / ((M - B : ℕ) : ℝ) := by
            have hMB_ne : (M : ℝ) - (B : ℝ) ≠ 0 := by rw [← Nat.cast_sub (by omega : B ≤ M)]; exact hMB_pos.ne'
            rw [Nat.cast_sub (by omega : B ≤ M)]; field_simp [hMB_ne]; ring
          have h4 : p * (B : ℝ) / ((M - B : ℕ) : ℝ) ≤ 2 * (B : ℝ) / (M : ℝ) := by
            rw [div_le_div_iff₀ hMB_pos hM_pos]
            have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
            have hpB : p * (B : ℝ) ≤ (B : ℝ) := mul_le_of_le_one_left hB_nn (by linarith only [hp1])
            nlinarith only [hMB_ge, hpB, hB_nn, hM_pos]
          linarith only [h2, h3, h4]
        have h2 : 2 * (B : ℝ) / (M : ℝ) ≤ (1 - p) * (4 * (B : ℝ) / (M : ℝ)) := by
          have hnn : 0 ≤ (B : ℝ) / (M : ℝ) := by positivity
          nlinarith only [h1p_ge, hnn, show 2 * (B : ℝ) / (M : ℝ) = 2 * ((B : ℝ) / (M : ℝ)) by ring,
            show 4 * (B : ℝ) / (M : ℝ) = 4 * ((B : ℝ) / (M : ℝ)) by ring]
        linarith only [h1, h2]
      have h4BM_le1 : 4 * (B : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hM_pos]; exact_mod_cast (show 4 * B ≤ M by omega)
      have hpow_ge : (1 / 2 : ℝ) ≤ (1 - 4 * (B : ℝ) / (M : ℝ)) ^ B := by
        have hbern : ∀ k : ℕ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
          intro k u hu0 hu1; induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, Nat.cast_succ]
            have h1 := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - u by linarith only [hu1])
            have h2 : 0 ≤ (k : ℝ) * u ^ 2 := by positivity
            nlinarith only [h1, h2]
        have h1 := hbern B (4 * (B : ℝ) / (M : ℝ)) (by positivity) h4BM_le1
        have h2 : (B : ℝ) * (4 * (B : ℝ) / (M : ℝ)) ≤ 1 / 2 := by
          rw [← mul_div_assoc, div_le_div_iff₀ hM_pos zero_lt_two]
          have hR : 8 * (B : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast (show 8 * B ^ 2 ≤ M by omega)
          nlinarith only [hR]
        linarith only [h1, h2]
      calc (1 / 2 : ℝ) * (1 - p) ^ B
          = (1 - p) ^ B * (1 / 2) := by ring
        _ ≤ (1 - p) ^ B * (1 - 4 * (B : ℝ) / (M : ℝ)) ^ B := mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg h1p_pos.le B)
        _ = ((1 - p) * (1 - 4 * (B : ℝ) / (M : ℝ))) ^ B := (mul_pow _ _ _).symm
        _ ≤ (1 - (m : ℝ) / ((M - B : ℕ) : ℝ)) ^ B :=
            pow_le_pow_left₀ (mul_nonneg h1p_pos.le (by linarith only [h4BM_le1])) hsub_ge B
    have hmul := mul_le_mul_of_nonneg_left (le_trans hratio hlow) (Nat.cast_nonneg (α := ℝ) (n.choose b))
    linarith only [hmul, show (n.choose b : ℝ) * (((M - B).choose m : ℝ) / (M.choose m : ℝ))
      = (n.choose b : ℝ) * ((M - B).choose m : ℝ) / (M.choose m : ℝ) by ring]
  · -- Upper bound: `C(M - B, m) / C(M, m) ≤ (1 - m / M)^B` via `choose_sub_sub_le_choose_mul_pow` (`F = 0, D = B`)!
    have hch_ub := choose_sub_sub_le_choose_mul_pow (N := M) (F := 0) (D := B) (m := m) hM_pos_nat (by omega)
    simp only [Nat.sub_zero] at hch_ub
    have hdiv_ub : ((M - B).choose m : ℝ) / (M.choose m : ℝ) ≤ (1 - (m : ℝ) / (M : ℝ)) ^ B := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega : m ≤ M)))]
      linarith only [hch_ub, show (1 - (m : ℝ) / (M : ℝ)) ^ B * (M.choose m : ℝ) = (M.choose m : ℝ) * (1 - (m : ℝ) / (M : ℝ)) ^ B by ring]
    have hratio : (1 - (m : ℝ) / (M : ℝ)) ^ B ≤ 2 * (1 - p) ^ B := by
      have hbase : 1 - (m : ℝ) / (M : ℝ) ≤ (1 - p) * (1 + 2 / (M : ℝ)) := by
        have h1 : p - 1 / (M : ℝ) ≤ (m : ℝ) / (M : ℝ) := by
          rw [le_div_iff₀ hM_pos, sub_mul, div_mul_cancel₀ _ hM_pos.ne']; linarith only [hpM_lt_m1]
        have h2 : 1 / (M : ℝ) ≤ (1 - p) * (2 / (M : ℝ)) := by
          have hnn : 0 ≤ 1 / (M : ℝ) := by positivity
          nlinarith only [h1p_ge, hnn, show 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) by ring]
        linarith only [h1, h2]
      have h1m_nn : 0 ≤ 1 - (m : ℝ) / (M : ℝ) := by
        have : (m : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast (show m ≤ M by omega))
        linarith only [this]
      have hexp_ub : (1 + 2 / (M : ℝ)) ^ B ≤ 2 := by
        have h1 : (1 + 2 / (M : ℝ)) ^ B ≤ Real.exp (2 * (B : ℝ) / (M : ℝ)) := by
          calc (1 + 2 / (M : ℝ)) ^ B
              ≤ (Real.exp (2 / (M : ℝ))) ^ B := pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (2 / (M : ℝ))]) B
            _ = Real.exp ((B : ℝ) * (2 / (M : ℝ))) := (Real.exp_natCast_mul _ _).symm
            _ = Real.exp (2 * (B : ℝ) / (M : ℝ)) := by congr 1; ring
        have h2 : 2 * (B : ℝ) / (M : ℝ) ≤ Real.log 2 := by
          have hle : 2 * (B : ℝ) / (M : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hM_pos zero_lt_two]
            have h4 : (4 * B : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 4 * B ≤ M by omega)
            linarith only [h4]
          linarith only [hle, Real.log_two_gt_d9]
        exact le_trans h1 (le_trans (Real.exp_le_exp.mpr h2) (by rw [Real.exp_log zero_lt_two]))
      calc (1 - (m : ℝ) / (M : ℝ)) ^ B
          ≤ ((1 - p) * (1 + 2 / (M : ℝ))) ^ B := pow_le_pow_left₀ h1m_nn hbase B
        _ = (1 - p) ^ B * (1 + 2 / (M : ℝ)) ^ B := mul_pow _ _ _
        _ ≤ (1 - p) ^ B * 2 := mul_le_mul_of_nonneg_left hexp_ub (pow_nonneg h1p_pos.le B)
        _ = 2 * (1 - p) ^ B := by ring
    have hmul := mul_le_mul_of_nonneg_left (le_trans hdiv_ub hratio) (Nat.cast_nonneg (α := ℝ) (n.choose b))
    linarith only [hmul, show (n.choose b : ℝ) * (((M - B).choose m : ℝ) / (M.choose m : ℝ))
      = (n.choose b : ℝ) * ((M - B).choose m : ℝ) / (M.choose m : ℝ) by ring]

/-! ### Part 5.5: Flagship Theorem 1.9(ii) in BOTH `G(n, p)` and `G(n, ⌊p C(n, 2)⌋)` (`p ≤ 1 / 2`) -/

set_option maxHeartbeats 800000 in
/-- **Paper 13 v3 Theorem 1.9(ii) — Zero-Second-Moment Anti-Concentration in `G(n, p)`
(`139A` Theorem B + Wave 140A §2.7 B7 up to `p_0 = 1 / 2`):**
For every `ε > 0` and `β ∈ (0, 1 / 2)`, there exists `N₀` such that for every `N ≥ N₀` and EVERY
`p ∈ [(4 + ε) / log N, 1 / 2]`, there exists `n ∈ [N / (log N)^7, N]` where NO interval of length
`⌊n^{1/4 - 1/(q log N) - ε}⌋` (with `q = -log(1 - p)`) captures `χ(G(n, p))` with probability `≥ 1/2 + β`. -/
theorem main_thm_1_9_ii_anticonc_gnp
    {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) (_hβ_half : β < 1 / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ p : ℝ, (4 + ε) / Real.log (N : ℝ) ≤ p → p ≤ 1 / 2 →
        ∃ n : ℕ,
          (N : ℝ) / (Real.log (N : ℝ)) ^ 7 ≤ (n : ℝ) ∧ n ≤ N ∧
          ∀ s : ℕ,
            gnpProb n p (fun G =>
              (s : ℕ∞) ≤ G.chromaticNumber ∧
              G.chromaticNumber ≤ ((s + ⌊(n : ℝ) ^ (1 / 4 - 1 / ((-Real.log (1 - p)) * Real.log (N : ℝ)) - ε)⌋₊ : ℕ) : ℕ∞))
            < 1 / 2 + β := by
  set δ₀ : ℝ := min ε 1 / 50
  have hδ0 : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ_hi : δ₀ ≤ 1 / 50 := by dsimp only [δ₀]; linarith only [min_le_right ε 1]
  have hδ_le_ε : δ₀ ≤ ε / 50 := by dsimp only [δ₀]; linarith only [min_le_left ε 1]
  obtain ⟨N₁, hN₁⟩ := exists_N0_rpow_beats_log_pow (c := δ₀ / 16) (C := (10 : ℝ) ^ 10 / β ^ 2 + (10 : ℝ) ^ 10) (by positivity) (by positivity)
  set L_min : ℝ := max ((10 : ℝ) ^ 10) ((10 : ℝ) ^ 16 / δ₀ ^ 2)
  refine ⟨max N₁ (Nat.ceil (Real.exp L_min) + 100), fun N hN p hp_lo hp_hi => ?_⟩
  set LN := Real.log (N : ℝ)
  have hN_ge_exp : Real.exp L_min ≤ (N : ℝ) := by
    have h1 : (Nat.ceil (Real.exp L_min) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil (Real.exp L_min) ≤ N by omega)
    exact le_trans (Nat.le_ceil _) h1
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos L_min) hN_ge_exp
  have hLN_ge_min : L_min ≤ LN := by have h := Real.log_le_log (Real.exp_pos L_min) hN_ge_exp; rwa [Real.log_exp] at h
  have hLN : (10 : ℝ) ^ 10 ≤ LN := le_trans (le_max_left _ _) hLN_ge_min
  have hLN_δ : (10 : ℝ) ^ 16 / δ₀ ^ 2 ≤ LN := le_trans (le_max_right _ _) hLN_ge_min
  have hLN_pos : 0 < LN := by linarith only [hLN]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have h := Real.exp_le_exp.mpr hLN; rw [Real.exp_log hN_pos] at h
    exact le_trans (by linarith [Real.add_one_le_exp ((10 : ℝ) ^ 10)]) h
  have hN_rpow16 : ((10 : ℝ) ^ 10 / β ^ 2 + (10 : ℝ) ^ 10) * LN ^ 20 ≤ (N : ℝ) ^ (δ₀ / 16) :=
    hN₁ N (le_trans (le_max_left _ _) hN)
  have hN_rpow8 : (10 : ℝ) ^ 6 * LN ^ 10 ≤ (N : ℝ) ^ (δ₀ / 8) := by
    have h1 : (N : ℝ) ^ (δ₀ / 16) ≤ (N : ℝ) ^ (δ₀ / 8) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hδ0])
    have h2 : (10 : ℝ) ^ 6 * LN ^ 10 ≤ ((10 : ℝ) ^ 10 / β ^ 2 + (10 : ℝ) ^ 10) * LN ^ 20 := by
      have h10 : (1 : ℝ) ≤ LN ^ 10 := one_le_pow₀ (by linarith only [hLN])
      have hnn : 0 ≤ (10 : ℝ) ^ 10 / β ^ 2 := by positivity
      have h10' : (0 : ℝ) ≤ LN ^ 10 := by positivity
      nlinarith only [h10, hnn, h10', show LN ^ 20 = LN ^ 10 * LN ^ 10 by ring]
    linarith only [h2, hN_rpow16, h1]
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  have h1p_pos : 0 < 1 - p := by linarith only [hp_hi]
  set q : ℝ := -Real.log (1 - p)
  have hq_ge_p : p ≤ q := by
    dsimp only [q]
    have h := Real.log_le_sub_one_of_pos h1p_pos
    linarith only [h]
  have hq0 : 0 < q := lt_of_lt_of_le hp_pos hq_ge_p
  have hq1 : q ≤ Real.log 2 := by
    dsimp only [q]
    have h := Real.log_le_log (by norm_num) (show (1 / 2 : ℝ) ≤ 1 - p by linarith only [hp_hi])
    rw [one_div, Real.log_inv] at h; linarith only [h]
  have hqLN_ge : 4 + ε ≤ q * LN := by
    have h1 : 4 + ε ≤ p * LN := (div_le_iff₀ hLN_pos).mp hp_lo
    nlinarith only [h1, hq_ge_p, hLN_pos]
  have hqLN : 4 < q * LN := by linarith only [hqLN_ge, hε]
  have hκ_ge : 4 * δ₀ ≤ 1 / 2 - 2 / (q * LN) - δ₀ := by
    have h1 : 2 / (q * LN) ≤ 2 / (4 + ε) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith only [hε]) hqLN_ge
    have h2 : 5 * δ₀ ≤ 1 / 2 - 2 / (4 + ε) := by
      have hid : 1 / 2 - 2 / (4 + ε) = ε / (2 * (4 + ε)) := by field_simp [(show 0 < 4 + ε by linarith only [hε]).ne']; ring
      rw [hid, le_div_iff₀ (by linarith only [hε])]
      by_cases hle1 : ε ≤ 1
      · have hδ_eq : δ₀ = ε / 50 := by dsimp only [δ₀]; rw [min_eq_left hle1]
        rw [hδ_eq]; nlinarith only [hε, hle1]
      · push Not at hle1
        have hδ_eq : δ₀ = 1 / 50 := by dsimp only [δ₀]; rw [min_eq_right hle1.le]
        rw [hδ_eq]; linarith only [hle1]
    linarith only [h1, h2]
  set w_step : ℝ := (1 / 2 - 2 / (q * LN) - δ₀) / 2 - δ₀ / 4
  set e₀ : ℝ := 1 / 4 - 1 / (q * LN) - ε
  set ℓ_N : ℕ := ⌊(N : ℝ) ^ (max 0 e₀)⌋₊
  have hw_ge_74 : 7 * δ₀ / 4 ≤ w_step := by dsimp only [w_step]; linarith only [hκ_ge, hδ0]
  have hw_le_qtr : w_step ≤ 1 / 4 - δ₀ / 4 := by
    dsimp only [w_step]
    have : 0 < 2 / (q * LN) := by positivity
    linarith only [this, hδ0]
  have he0_le : max 0 e₀ ≤ w_step - δ₀ := by
    refine max_le (by linarith only [hw_ge_74, hδ0]) ?_
    dsimp only [e₀, w_step]
    linarith only [hδ_le_ε, hδ0, show (2 / (q * LN)) / 2 = 1 / (q * LN) by ring]
  -- Proceed by contradiction: suppose every `m ∈ [N / LN^7, N]` has a concentration interval `[s m, s m + ℓ_N]`:
  by_contra hall; push Not at hall
  let s : ℕ → ℕ := fun m =>
    if h : (N : ℝ) / LN ^ 7 ≤ (m : ℝ) ∧ m ≤ N then Classical.choose (hall m h.1 h.2) else 0
  have hs_spec : ∀ m : ℕ, (N : ℝ) / LN ^ 7 ≤ (m : ℝ) → m ≤ N →
      1 / 2 + β ≤ gnpProb m p (fun G => (s m : ℕ∞) ≤ G.chromaticNumber ∧ G.chromaticNumber ≤ ((s m + ℓ_N : ℕ) : ℕ∞)) := by
    intro m h1 h2
    have hcond : (N : ℝ) / LN ^ 7 ≤ (m : ℝ) ∧ m ≤ N := ⟨h1, h2⟩
    have hraw := Classical.choose_spec (hall m h1 h2)
    have hℓ_mono : ⌊(m : ℝ) ^ e₀⌋₊ ≤ ℓ_N := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) h1
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
        have hN_ge : (10 : ℝ) ^ 6 * LN ^ 10 ≤ (N : ℝ) :=
          le_trans hN_rpow8 (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN_ge1 (show δ₀ / 8 ≤ 1 by linarith only [hδ_hi]))
        have hdiv : (1 : ℝ) ≤ (N : ℝ) / LN ^ 7 := by
          rw [one_le_div (pow_pos hLN_pos 7)]
          have h3 : (1 : ℝ) ≤ LN ^ 3 := one_le_pow₀ (by linarith only [hLN])
          have h7 : (0 : ℝ) ≤ LN ^ 7 := by positivity
          nlinarith only [hN_ge, h3, h7, show LN ^ 10 = LN ^ 7 * LN ^ 3 by ring]
        linarith only [hdiv, h1]
      refine Nat.floor_mono ?_
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hm_ge1 (le_max_right 0 e₀))
        (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast h2) (le_max_left 0 e₀))
    dsimp only [s]; simp only [hcond]
    exact le_trans hraw (gnpProb_mono hp_pos.le (by linarith only [hp_hi]) fun G hG =>
      ⟨hG.1, le_trans hG.2 (by exact_mod_cast (show Classical.choose (hall m h1 h2) + ⌊(m : ℝ) ^ e₀⌋₊ ≤ Classical.choose (hall m h1 h2) + ℓ_N by omega))⟩)
  -- Helper: `L(m)` bounds for any `m ∈ [N / LN^7, N]`:
  have hLm_bounds : ∀ m : ℕ, (N : ℝ) / LN ^ 7 ≤ (m : ℝ) → m ≤ N →
      (10 : ℝ) ^ 8 ≤ Real.log (m : ℝ) ∧ LN ≤ 2 * Real.log (m : ℝ) ∧ 3 ≤ q * Real.log (m : ℝ) ∧
      (10 : ℝ) ^ 4 ≤ (m : ℝ) ^ (1 / 100 : ℝ) ∧ 10000 ≤ m ∧
      ((10 : ℝ) ^ 8 / β ^ 2 + (10 : ℝ) ^ 8) * LN ^ 10 ≤ (m : ℝ) ^ (δ₀ / 8) := fun m h1 _ => by
    have hlogLN := log_le_rpow_quarter (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN])
    have hqtr : LN ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * LN := by
      have h34 : (100000 : ℝ) ≤ LN ^ (3 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN]) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
        have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith only [h, heq]
      have hsp : LN ^ (1 / 4 : ℝ) * LN ^ (3 / 4 : ℝ) = LN := by rw [← Real.rpow_add hLN_pos]; norm_num
      nlinarith only [h34, hsp, Real.rpow_pos_of_pos hLN_pos (1 / 4 : ℝ)]
    have hL_ge : LN - 7 * Real.log LN ≤ Real.log (m : ℝ) := by
      have h := Real.log_le_log (by positivity) h1
      rw [Real.log_div hN_pos.ne' (pow_pos hLN_pos 7).ne', Real.log_pow] at h; push_cast at h; exact h
    have hL_half : (8 / 10 : ℝ) * LN ≤ Real.log (m : ℝ) := by nlinarith only [hL_ge, hlogLN, hqtr, hLN]
    have hL8 : (10 : ℝ) ^ 8 ≤ Real.log (m : ℝ) := by linarith only [hL_half, hLN]
    have hqL : 3 ≤ q * Real.log (m : ℝ) := by nlinarith only [hL_half, hqLN, hq0]
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) h1
    have h100 : (10 : ℝ) ^ 4 ≤ (m : ℝ) ^ (1 / 100 : ℝ) := by
      rw [Real.rpow_def_of_pos hm_pos]
      have h10 : (10 : ℝ) ≤ Real.log (m : ℝ) * (1 / 100 : ℝ) := by linarith only [hL8]
      have he10 : (10 : ℝ) ^ 4 ≤ Real.exp 10 := by
        have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow := pow_le_pow_left₀ (by norm_num) he1 10
        rw [← Real.exp_natCast_mul] at hpow; norm_num at hpow; linarith only [hpow]
      exact le_trans he10 (Real.exp_le_exp.mpr h10)
    have hm10k : 10000 ≤ m := by
      have h4 := (n_ge_of_log_ge hL8 hqL).2.1
      exact_mod_cast (by nlinarith only [hL8, h4] : (10000 : ℝ) ≤ (m : ℝ))
    have hrpow_m : ((10 : ℝ) ^ 8 / β ^ 2 + (10 : ℝ) ^ 8) * LN ^ 10 ≤ (m : ℝ) ^ (δ₀ / 8) := by
      have h1' : ((N : ℝ) / LN ^ 7) ^ (δ₀ / 8) ≤ (m : ℝ) ^ (δ₀ / 8) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      rw [Real.div_rpow hN_pos.le (by positivity)] at h1'
      have hden : (LN ^ 7) ^ (δ₀ / 8) ≤ LN := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLN_pos.le]
        calc LN ^ ((7 : ℝ) * (δ₀ / 8)) ≤ LN ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hLN]) (by linarith only [hδ_hi])
          _ = LN := Real.rpow_one LN
      have hnum : (N : ℝ) ^ (δ₀ / 16) ≤ (N : ℝ) ^ (δ₀ / 8) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hδ0])
      have hdiv : ((10 : ℝ) ^ 10 / β ^ 2 + (10 : ℝ) ^ 10) * LN ^ 19 ≤ (N : ℝ) ^ (δ₀ / 8) / (LN ^ 7) ^ (δ₀ / 8) := by
        calc ((10 : ℝ) ^ 10 / β ^ 2 + (10 : ℝ) ^ 10) * LN ^ 19
            = (((10 : ℝ) ^ 10 / β ^ 2 + (10 : ℝ) ^ 10) * LN ^ 20) / LN := by field_simp [hLN_pos.ne']
          _ ≤ (N : ℝ) ^ (δ₀ / 8) / LN := div_le_div_of_nonneg_right (le_trans hN_rpow16 hnum) hLN_pos.le
          _ ≤ (N : ℝ) ^ (δ₀ / 8) / (LN ^ 7) ^ (δ₀ / 8) := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (pow_pos hLN_pos 7) _) hden
      have hLN9 : (1 : ℝ) ≤ LN ^ 9 := one_le_pow₀ (by linarith only [hLN])
      have hLN10_nn : (0 : ℝ) ≤ LN ^ 10 := by positivity
      have hcoef : (10 : ℝ) ^ 8 / β ^ 2 + (10 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 10 / β ^ 2 + (10 : ℝ) ^ 10 := by
        have : 0 ≤ 1 / β ^ 2 := by positivity
        nlinarith only [this, show (10 : ℝ) ^ 8 / β ^ 2 = (10 : ℝ) ^ 8 * (1 / β ^ 2) by ring,
          show (10 : ℝ) ^ 10 / β ^ 2 = (10 : ℝ) ^ 10 * (1 / β ^ 2) by ring]
      have hA : ((10 : ℝ) ^ 8 / β ^ 2 + (10 : ℝ) ^ 8) * LN ^ 10 ≤ ((10 : ℝ) ^ 10 / β ^ 2 + (10 : ℝ) ^ 10) * LN ^ 19 := by
        calc ((10 : ℝ) ^ 8 / β ^ 2 + (10 : ℝ) ^ 8) * LN ^ 10
            ≤ ((10 : ℝ) ^ 10 / β ^ 2 + (10 : ℝ) ^ 10) * LN ^ 10 := mul_le_mul_of_nonneg_right hcoef hLN10_nn
          _ = ((10 : ℝ) ^ 10 / β ^ 2 + (10 : ℝ) ^ 10) * LN ^ 10 * 1 := (mul_one _).symm
          _ ≤ ((10 : ℝ) ^ 10 / β ^ 2 + (10 : ℝ) ^ 10) * LN ^ 10 * LN ^ 9 := mul_le_mul_of_nonneg_left hLN9 (by positivity)
          _ = ((10 : ℝ) ^ 10 / β ^ 2 + (10 : ℝ) ^ 10) * LN ^ 19 := by ring
      exact le_trans hA (le_trans hdiv h1')
    exact ⟨hL8, by linarith only [hL_half, hLN_pos], hqL, h100, hm10k, hrpow_m⟩
  have hLN_dom : ∀ k : ℕ, k ≤ 10 → (1000 : ℝ) * LN ^ k ≤ ((10 : ℝ) ^ 8 / β ^ 2 + (10 : ℝ) ^ 8) * LN ^ 10 := fun k hk => by
    have hpow : LN ^ k ≤ LN ^ 10 := pow_le_pow_right₀ (by linarith only [hLN]) hk
    have h1 : (1000 : ℝ) ≤ (10 : ℝ) ^ 8 / β ^ 2 + (10 : ℝ) ^ 8 := by
      have : 0 ≤ (10 : ℝ) ^ 8 / β ^ 2 := by positivity
      linarith only [this]
    exact mul_le_mul h1 hpow (by positivity) (by positivity)
  -- Shared planting step helper for BOTH Phase 1 (`b = a - 1`) and Phase 2 (`b = a`) in `G(n, p)`:
  have hstep_gnp : ∀ (a m b : ℕ), 12 ≤ a →
      (N : ℝ) / LN ^ 7 ≤ (cycleStart q a : ℝ) →
      (cycleStart q (a + 1) : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) →
      cycleStart q a ≤ m → m ≤ cycleStart q (a + 1) →
      ((b = a - 1 ∧ (2 / q) * Real.log ((m : ℝ) / (cycleStart q a : ℝ)) < 1 / 2 - 2 / (q * LN) - δ₀) ∨
       (b = a ∧ 1 / 2 - 2 / (q * LN) - δ₀ ≤ (2 / q) * Real.log ((m : ℝ) / (cycleStart q a : ℝ)))) →
      s (m + ⌊(m : ℝ) ^ w_step⌋₊ * b) ≤ s m + ℓ_N + ⌊(m : ℝ) ^ w_step⌋₊ := by
    intro a m b ha12 hCa_lo hC'_hi hm_lo hm_hi hphase
    set r := ⌊(m : ℝ) ^ w_step⌋₊
    set C := cycleStart q a
    set L0 := Real.log (C : ℝ)
    have hC'_le_N : cycleStart q (a + 1) ≤ N := by
      have h1 : (cycleStart q (a + 1) : ℝ) ≤ (N : ℝ) := by linarith only [hC'_hi, Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ)]
      exact_mod_cast h1
    have hCa_le_N : C ≤ N := by
      have hL_ge := hLm_bounds C hCa_lo (by
        -- Directly from `cycleStart_spec` at `C`:
        have hlogLN := log_le_rpow_quarter (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN])
        have hqtr : LN ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * LN := by
          have h34 : (100000 : ℝ) ≤ LN ^ (3 / 4 : ℝ) := by
            have h := Real.rpow_le_rpow (by positivity) (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN]) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
            have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            linarith only [h, heq]
          have hsp : LN ^ (1 / 4 : ℝ) * LN ^ (3 / 4 : ℝ) = LN := by rw [← Real.rpow_add hLN_pos]; norm_num
          nlinarith only [h34, hsp, Real.rpow_pos_of_pos hLN_pos (1 / 4 : ℝ)]
        have h := Real.log_le_log (by positivity) hCa_lo
        rw [Real.log_div hN_pos.ne' (pow_pos hLN_pos 7).ne', Real.log_pow] at h; push_cast at h
        have h8 : (8 / 10 : ℝ) * LN ≤ L0 := by nlinarith only [h, hlogLN, hqtr, hLN]
        have hlt := (cycleStart_spec ha12 hq0 hq1 (by linarith only [h8, hLN]) (by nlinarith only [h8, hqLN, hq0])).2.2.2.2.2.2.1
        omega)
      have hlt := (cycleStart_spec ha12 hq0 hq1 hL_ge.1 hL_ge.2.2.1).2.2.2.2.2.2.1
      omega
    obtain ⟨hL0_8, hL0_LN2, hqL0, _, _, _⟩ := hLm_bounds C hCa_lo hCa_le_N
    obtain ⟨h2a2, _, _, ha_lo, ha_hi, hqa_sharp, _, _, hC'_x⟩ := cycleStart_spec ha12 hq0 hq1 hL0_8 hqL0
    have hL0_pos : 0 < L0 := by linarith only [hL0_8]
    have hC_pos : (0 : ℝ) < (C : ℝ) := lt_of_lt_of_le (by positivity) hCa_lo
    have hL0_le_LN : L0 ≤ LN := Real.log_le_log hC_pos (by exact_mod_cast hCa_le_N)
    have hlogL0_div : Real.log L0 / L0 ≤ δ₀ / 10000 := by
      have hlogLN := log_le_rpow_quarter (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN])
      have hsqLN : (10 : ℝ) ^ 4 / δ₀ ≤ Real.sqrt LN := by
        rw [Real.le_sqrt (by positivity) hLN_pos.le, div_pow]
        linarith only [div_le_div_of_nonneg_right (show ((10 : ℝ) ^ 4) ^ 2 ≤ (10 : ℝ) ^ 16 by norm_num) (sq_nonneg δ₀), hLN_δ]
      have hqtr : LN ^ (1 / 4 : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt LN := by
        rw [Real.sqrt_eq_rpow]
        have hsp : LN ^ (1 / 4 : ℝ) * LN ^ (1 / 4 : ℝ) = LN ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hLN_pos]; norm_num
        have h100 : (100 : ℝ) ≤ LN ^ (1 / 4 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity) (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN]) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (1 / 4 : ℝ) = (100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith only [h, heq]
        nlinarith only [hsp, h100, Real.rpow_pos_of_pos hLN_pos (1 / 4 : ℝ)]
      have hsq_sq : Real.sqrt LN * Real.sqrt LN = LN := Real.mul_self_sqrt hLN_pos.le
      have h1 : Real.log LN ≤ (δ₀ / 20000) * LN := by
        have h2 : (10000 : ℝ) / δ₀ * Real.log LN ≤ ((100 : ℝ) / δ₀) * Real.sqrt LN := by
          have hm := mul_le_mul_of_nonneg_left (le_trans hlogLN hqtr) (show 0 ≤ (10000 : ℝ) / δ₀ by positivity)
          linarith only [hm, show (10000 : ℝ) / δ₀ * ((1 / 100 : ℝ) * Real.sqrt LN) = (100 / δ₀) * Real.sqrt LN by ring]
        have h3 : (100 : ℝ) / δ₀ ≤ Real.sqrt LN / 2 := by
          have h4 : (100 : ℝ) / δ₀ ≤ ((10 : ℝ) ^ 4 / δ₀) / 2 := by rw [div_div, div_le_div_iff₀ hδ0 (by positivity)]; linarith only [hδ0]
          linarith only [h4, hsqLN]
        have h4 : (10000 : ℝ) / δ₀ * Real.log LN ≤ LN / 2 := by nlinarith only [h2, h3, hsq_sq, Real.sqrt_pos.mpr hLN_pos]
        have hm := mul_le_mul_of_nonneg_left h4 hδ0.le
        rw [show δ₀ * (10000 / δ₀ * Real.log LN) = 10000 * Real.log LN by field_simp [hδ0.ne']] at hm
        linarith only [hm]
      rw [div_le_iff₀ hL0_pos]
      have hlog_le : Real.log L0 ≤ Real.log LN := Real.log_le_log hL0_pos hL0_le_LN
      nlinarith only [hlog_le, h1, hL0_LN2, hδ0]
    have hm_lo_N : (N : ℝ) / LN ^ 7 ≤ (m : ℝ) := le_trans hCa_lo (by exact_mod_cast hm_lo)
    have hm_le_N : m ≤ N := by omega
    obtain ⟨hLm8, _, _, _, hm10k, hm_rpow⟩ := hLm_bounds m hm_lo_N hm_le_N
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hLm_pos : 0 < Real.log (m : ℝ) := by linarith only [hLm8]
    have ha_le_LN2 : (a : ℝ) ≤ LN ^ 2 := by
      have h1 : (25 / 10 : ℝ) * L0 / q ≤ LN ^ 2 := by rw [div_le_iff₀ hq0]; nlinarith only [hL0_le_LN, hqLN, hLN_pos]
      exact le_trans ha_hi h1
    have hb_le_a : b ≤ a := by rcases hphase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hb12 : 12 ≤ b := by
      have hq_le1 : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
      have ha_ge : L0 ≤ (a : ℝ) := by
        have h1 : (15 / 10 : ℝ) * L0 ≤ (15 / 10 : ℝ) * L0 / q := (le_div_iff₀ hq0).mpr (by nlinarith only [hq_le1, hL0_pos])
        linarith only [ha_lo, h1, hL0_pos]
      have ha20 : 20 ≤ a := by exact_mod_cast (show (20 : ℝ) ≤ (a : ℝ) by linarith only [ha_ge, hL0_8])
      rcases hphase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hr_le : (r : ℝ) ≤ (m : ℝ) ^ w_step := Nat.floor_le (by positivity)
    have hrb_le_m13 : ((r * b : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by
      push_cast
      have hsp : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 12 : ℝ) = (m : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
      have hr14 : (r : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := le_trans hr_le (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hw_le_qtr, hδ0]))
      have hb112 : (b : ℝ) ≤ (m : ℝ) ^ (1 / 12 : ℝ) := by
        have h1 : (b : ℝ) ≤ LN ^ 2 := le_trans (by exact_mod_cast hb_le_a) ha_le_LN2
        have h2 : LN ^ 2 ≤ ((10 : ℝ) ^ 8 / β ^ 2 + (10 : ℝ) ^ 8) * LN ^ 10 := by
          linarith only [hLN_dom 2 (by omega), sq_nonneg LN]
        have h3 : (m : ℝ) ^ (δ₀ / 8) ≤ (m : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hδ_hi])
        linarith only [h1, h2, hm_rpow, h3]
      nlinarith only [hr14, hb112, hsp, Real.rpow_pos_of_pos hm_pos (1 / 4 : ℝ), Real.rpow_pos_of_pos hm_pos (1 / 12 : ℝ)]
    have hm_end_le_N : m + r * b ≤ N := by
      have h1 : ((r * b : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        le_trans hrb_le_m13 (le_trans (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hm_le_N) (by positivity))
          (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)))
      have h2 : (m : ℝ) ≤ (cycleStart q (a + 1) : ℝ) := by exact_mod_cast hm_hi
      exact_mod_cast (by rw [Nat.cast_add]; linarith only [h1, h2, hC'_hi] : ((m + r * b : ℕ) : ℝ) ≤ (N : ℝ))
    have hxm_le101 : (2 / q) * Real.log ((m : ℝ) / (C : ℝ)) ≤ 1 + δ₀ / 500 := by
      have h1 : (2 / q) * Real.log ((m : ℝ) / (C : ℝ)) ≤ (2 / q) * Real.log ((cycleStart q (a + 1) : ℝ) / (C : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hm_pos hC_pos) (div_le_div_of_nonneg_right (by exact_mod_cast hm_hi) hC_pos.le)) (by positivity)
      have h2 := (abs_le.mp hC'_x).2
      linarith only [h1, h2, hlogL0_div, show 20 * Real.log L0 / L0 = 20 * (Real.log L0 / L0) by ring]
    have hmu_b_m_ge : (m : ℝ) ^ (2 * w_step + δ₀ / 4) ≤ muFn q b m := by
      obtain ⟨hxm_nn, _, hmu_a, hmu_am1, _, _⟩ := muFn_in_cycle ha12 hq0 hq1 hL0_8 hqL0 hm_lo (by linarith only [hxm_le101, hδ_hi])
      have h15 : 15 * Real.log L0 / L0 ≤ δ₀ / 500 := by
        linarith only [hlogL0_div, hδ0, show 15 * Real.log L0 / L0 = 15 * (Real.log L0 / L0) by ring]
      have hlog_ge : (2 * w_step + δ₀ / 4) * Real.log (m : ℝ) ≤ Real.log (muFn q b m) := by
        rw [← le_div_iff₀ hLm_pos]
        rcases hphase with ⟨hb_eq, _⟩ | ⟨hb_eq, hxm_ge⟩
        · subst b
          have h1 := (abs_le.mp hmu_am1).1
          dsimp only [w_step]; have : 0 < 2 / (q * LN) := by positivity
          linarith only [h1, h15, hxm_nn, this, hδ0, hδ_hi]
        · subst b
          have h1 := (abs_le.mp hmu_a).1
          dsimp only [w_step]; linarith only [h1, h15, hxm_ge, hδ0]
      have hmu_pos : 0 < muFn q b m := by
        have hbm : b ≤ m := by
          have : a ≤ C := by nlinarith only [ha12, h2a2]
          omega
        unfold muFn; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hbm)) (Real.exp_pos _)
      rw [Real.rpow_def_of_pos hm_pos, mul_comm]
      have := Real.exp_le_exp.mpr hlog_ge; rwa [Real.exp_log hmu_pos] at this
    -- Apply `interval_step_of_planting_gnp` directly with uniform `ℓ := ℓ_N`!
    refine interval_step_of_planting_gnp (n := m) (a := b) (r := r) (s₁ := s m) (s₂ := s (m + r * b)) (ℓ := ℓ_N)
      (p := p) (β := β) hp_pos.le (by linarith only [hp_hi]) hβ0 ?_ ?_ ?_
      (hs_spec m hm_lo_N hm_le_N) (hs_spec (m + r * b) (le_trans hm_lo_N (by exact_mod_cast Nat.le_add_right m _)) hm_end_le_N)
    · rw [gnpExp_indepSetCount_eq_muFn m b (by linarith only [hp_hi])]
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos _) hmu_b_m_ge
    · rw [gnpExp_indepSetCount_eq_muFn m b (by linarith only [hp_hi])]
      have hsq_ge : (m : ℝ) ^ (w_step + δ₀ / 8) ≤ Real.sqrt (muFn q b m) := by
        rw [Real.le_sqrt (by positivity) (le_trans (by positivity) hmu_b_m_ge), ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
        have heq : (w_step + δ₀ / 8) * (2 : ℕ) = 2 * w_step + δ₀ / 4 := by push_cast; ring
        rw [heq]; exact hmu_b_m_ge
      have h1β : 1 ≤ β * (m : ℝ) ^ (δ₀ / 8) := by
        have h1 : 1 / β ≤ ((10 : ℝ) ^ 8 / β ^ 2 + (10 : ℝ) ^ 8) * LN ^ 10 := by
          have hLN10 : (1 : ℝ) ≤ LN ^ 10 := one_le_pow₀ (by linarith only [hLN])
          have hnn : 0 ≤ (1 / β - 1) ^ 2 := sq_nonneg _
          have hinv : 1 / β ^ 2 = (1 / β) ^ 2 := by ring
          have hsq : 1 / β ≤ (10 : ℝ) ^ 8 / β ^ 2 + (10 : ℝ) ^ 8 := by
            nlinarith only [hnn, hinv, show 0 < 1 / β by positivity, show (10 : ℝ) ^ 8 / β ^ 2 = (10 : ℝ) ^ 8 * (1 / β ^ 2) by ring]
          nlinarith only [hsq, hLN10, show 0 < 1 / β by positivity]
        have hm1 := mul_le_mul_of_nonneg_left (le_trans h1 hm_rpow) hβ0.le
        rwa [mul_one_div_cancel hβ0.ne'] at hm1
      have hsp : (m : ℝ) ^ w_step * (m : ℝ) ^ (δ₀ / 8) = (m : ℝ) ^ (w_step + δ₀ / 8) := (Real.rpow_add hm_pos _ _).symm
      have hbeat : (m : ℝ) ^ w_step ≤ β * (m : ℝ) ^ (w_step + δ₀ / 8) := by
        have hm := mul_le_mul_of_nonneg_left h1β (Real.rpow_nonneg hm_pos.le w_step)
        rw [mul_one, show (m : ℝ) ^ w_step * (β * (m : ℝ) ^ (δ₀ / 8)) = β * ((m : ℝ) ^ w_step * (m : ℝ) ^ (δ₀ / 8)) by ring, hsp] at hm
        exact hm
      exact le_trans hr_le (le_trans hbeat (mul_le_mul_of_nonneg_left hsq_ge hβ0.le))
    · intro j hj
      set n_j := m + (j + 1) * b
      have hnj_lo : (N : ℝ) / LN ^ 7 ≤ (n_j : ℝ) := le_trans hm_lo_N (by exact_mod_cast (show m ≤ n_j by omega))
      have hnj_le_N : n_j ≤ N := by
        have : (j + 1) * b ≤ r * b := Nat.mul_le_mul_right b (by omega)
        omega
      obtain ⟨hLj8, _, _, hnj100, hnj10k, _⟩ := hLm_bounds n_j hnj_lo hnj_le_N
      have hnj_pos : (0 : ℝ) < (n_j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hLj_pos : 0 < Real.log (n_j : ℝ) := by linarith only [hLj8]
      -- Bound `x(n_j) - x(m) ≤ 1 / 20`:
      have hxnj_diff : (2 / q) * Real.log ((n_j : ℝ) / (C : ℝ)) - (2 / q) * Real.log ((m : ℝ) / (C : ℝ)) ≤ 1 / 20 := by
        have hdiff : (2 / q) * Real.log ((n_j : ℝ) / (C : ℝ)) - (2 / q) * Real.log ((m : ℝ) / (C : ℝ))
            = (2 / q) * Real.log ((n_j : ℝ) / (m : ℝ)) := by
          rw [← mul_sub, ← Real.log_div (div_pos hnj_pos hC_pos).ne' (div_pos hm_pos hC_pos).ne', div_div_div_cancel_right₀ hC_pos.ne']
        rw [hdiff]
        have hrat : Real.log ((n_j : ℝ) / (m : ℝ)) ≤ ((r * b : ℕ) : ℝ) / (m : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hnj_pos hm_pos)
          have h2 : (n_j : ℝ) / (m : ℝ) - 1 ≤ ((r * b : ℕ) : ℝ) / (m : ℝ) := by
            rw [div_sub_one hm_pos.ne', div_le_div_iff_of_pos_right hm_pos]
            have hle : n_j ≤ m + r * b := by have : (j + 1) * b ≤ r * b := Nat.mul_le_mul_right b (by omega); omega
            have hR : (n_j : ℝ) ≤ (m : ℝ) + ((r * b : ℕ) : ℝ) := by exact_mod_cast hle
            linarith only [hR]
          linarith only [h1, h2]
        have h1 : ((r * b : ℕ) : ℝ) / (m : ℝ) ≤ 1 / (m : ℝ) ^ (2 / 3 : ℝ) := by
          rw [div_le_div_iff₀ hm_pos (Real.rpow_pos_of_pos hm_pos _), one_mul]
          have hsp : (m : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) = (m : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
          nlinarith only [hrb_le_m13, hsp, Real.rpow_pos_of_pos hm_pos (2 / 3 : ℝ)]
        have hq4 : 2 / q ≤ LN / 2 := by rw [div_le_div_iff₀ hq0 zero_lt_two]; linarith only [hqLN]
        have hm23 : 10 * LN ≤ (m : ℝ) ^ (2 / 3 : ℝ) := by
          have h2 : (m : ℝ) ^ (δ₀ / 8) ≤ (m : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hδ_hi])
          have h3 : 10 * LN ≤ ((10 : ℝ) ^ 8 / β ^ 2 + (10 : ℝ) ^ 8) * LN ^ 10 := by
            have := hLN_dom 1 (by omega); simp only [pow_one] at this; linarith only [this, hLN_pos]
          linarith only [h3, hm_rpow, h2]
        have hmul := mul_le_mul hq4 (le_trans hrat h1)
          (Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast (show m ≤ n_j by omega)))) (by positivity)
        have h2 : (LN / 2) * (1 / (m : ℝ) ^ (2 / 3 : ℝ)) ≤ 1 / 20 := by
          rw [mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hm_pos _) (by norm_num)]; linarith only [hm23]
        linarith only [hmul, h2]
      have hxnj_le2 : (2 / q) * Real.log ((n_j : ℝ) / (C : ℝ)) ≤ 2 := by linarith only [hxnj_diff, hxm_le101, hδ_hi]
      obtain ⟨hxnj_nn, _, hmu_a_j, hmu_am1_j, _, _⟩ := muFn_in_cycle ha12 hq0 hq1 hL0_8 hqL0 (by omega : C ≤ n_j) hxnj_le2
      refine gnpVar_indepSetCount_le hnj10k hb12 hp_pos hp_hi ?_ hnj100 ?_ ?_ ?_
      · have h1 : (b : ℝ) ≤ LN ^ 2 := le_trans (by exact_mod_cast hb_le_a) ha_le_LN2
        have h2 : LN ^ 2 ≤ (n_j : ℝ) ^ (1 / 100 : ℝ) := by
          have h3 : (m : ℝ) ^ (δ₀ / 8) ≤ (n_j : ℝ) ^ (1 / 100 : ℝ) :=
            le_trans (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hδ_hi]))
              (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast (show m ≤ n_j by omega)) (by positivity))
          have h4 : LN ^ 2 ≤ ((10 : ℝ) ^ 8 / β ^ 2 + (10 : ℝ) ^ 8) * LN ^ 10 := by
            linarith only [hLN_dom 2 (by omega), sq_nonneg LN]
          linarith only [h4, hm_rpow, h3]
        linarith only [h1, h2]
      · have hqa_s := (abs_le.mp hqa_sharp).1
        have hLj_le : Real.log (n_j : ℝ) ≤ L0 + 1 := by
          have h1 : Real.log ((n_j : ℝ) / (C : ℝ)) ≤ q := by
            have hm1 := mul_le_mul_of_nonneg_left hxnj_le2 (show 0 ≤ q / 2 by positivity)
            rw [show q / 2 * ((2 / q) * Real.log ((n_j : ℝ) / (C : ℝ))) = Real.log ((n_j : ℝ) / (C : ℝ)) by field_simp [hq0.ne']] at hm1
            linarith only [hm1]
          rw [Real.log_div hnj_pos.ne' hC_pos.ne'] at h1
          have hq_le1 : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
          linarith only [h1, hq_le1]
        have hloga : Real.log (a : ℝ) ≤ 2 * Real.log L0 := by
          have ha_L02 : (a : ℝ) ≤ L0 ^ 2 := by
            have : (25 / 10 : ℝ) * L0 / q ≤ L0 ^ 2 := by rw [div_le_iff₀ hq0]; nlinarith only [hqL0, hL0_pos]
            exact le_trans ha_hi this
          have h := Real.log_le_log (Nat.cast_pos.mpr (by omega)) ha_L02
          rw [Real.log_pow] at h; push_cast at h; exact h
        have hlogL0_sm : Real.log L0 ≤ (1 / 100 : ℝ) * L0 := by
          have h1 := mul_le_mul_of_nonneg_right hlogL0_div hL0_pos.le
          rw [div_mul_cancel₀ _ hL0_pos.ne'] at h1; nlinarith only [h1, hδ_hi, hL0_pos]
        have hq_le1 : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
        have hb_ge_am1 : (a : ℝ) - 1 ≤ (b : ℝ) := by
          rcases hphase with ⟨hb_eq, _⟩ | ⟨hb_eq, _⟩
          · subst b; rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
          · subst b; linarith
        change (18 / 10 : ℝ) * Real.log (n_j : ℝ) ≤ q * (b : ℝ)
        have hqb := mul_le_mul_of_nonneg_left hb_ge_am1 hq0.le
        linarith only [hqa_s, hLj_le, hloga, hlogL0_sm, hlogL0_div, hδ_hi, hq_le1, hL0_8, hqb,
          show q * ((a : ℝ) - 1) = 2 * (q * (a : ℝ) / 2) - q by ring,
          show 2 * Real.log L0 / L0 = 2 * (Real.log L0 / L0) by ring]
      · rw [gnpExp_indepSetCount_eq_muFn n_j b (by linarith only [hp_hi])]
        have hmono : muFn q b m ≤ muFn q b n_j := muFn_mono (by omega)
        exact le_trans (Real.one_le_rpow hm_ge1 (by linarith only [hw_ge_74, hδ0])) (le_trans hmu_b_m_ge hmono)
      · rw [gnpExp_indepSetCount_eq_muFn n_j b (by linarith only [hp_hi])]
        have h15 : 15 * Real.log L0 / L0 ≤ 1 / 100 := by
          linarith only [hlogL0_div, hδ_hi, show 15 * Real.log L0 / L0 = 15 * (Real.log L0 / L0) by ring]
        have hloghi : Real.log (muFn q b n_j) ≤ (16 / 10 : ℝ) * Real.log (n_j : ℝ) := by
          rw [← div_le_iff₀ hLj_pos]
          rcases hphase with ⟨hb_eq, hxm_lt⟩ | ⟨hb_eq, _⟩
          · subst b
            have h1 := (abs_le.mp hmu_am1_j).2
            have hxm_half : (2 / q) * Real.log ((m : ℝ) / (C : ℝ)) < 1 / 2 := by
              have : 0 < 2 / (q * LN) := by positivity
              linarith only [hxm_lt, this, hδ0]
            linarith only [h1, h15, hxnj_diff, hxm_half]
          · subst b
            have h1 := (abs_le.mp hmu_a_j).2
            linarith only [h1, h15, hxnj_diff, hxm_le101, hδ_hi]
        have hmu_pos : 0 < muFn q b n_j := by
          have hbn : b ≤ n_j := by
            have : a ≤ C := by nlinarith only [ha12, h2a2]
            omega
          unfold muFn; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hbn)) (Real.exp_pos _)
        rw [Real.rpow_def_of_pos hnj_pos, mul_comm]
        have := Real.exp_le_exp.mpr hloghi; rwa [Real.exp_log hmu_pos] at this
  -- Invoke `telescoping_cycle_contradiction`!
  refine telescoping_cycle_contradiction (N := N) (q := q) (δ₀ := δ₀) (w_step := w_step) (s := s) (ℓ := fun _ => ℓ_N)
    hq0 hq1 hδ0 hδ_hi hLN hLN_δ hN_rpow8 hqLN hκ_ge rfl ?_ ?_ ?_
    (fun a m ha12 h1 h2 h3 h4 h5 => hstep_gnp a m (a - 1) ha12 h1 h2 h3 h4 (Or.inl ⟨rfl, h5⟩))
    (fun a m ha12 h1 h2 h3 h4 h5 => hstep_gnp a m a ha12 h1 h2 h3 h4 (Or.inr ⟨rfl, h5⟩))
  · -- `hs_le_n`:
    intro m hm_lo hm_hi
    have hprob := hs_spec m hm_lo hm_hi
    by_contra hgt; push Not at hgt
    have h0 : gnpProb m p (fun G => (s m : ℕ∞) ≤ G.chromaticNumber ∧ G.chromaticNumber ≤ ((s m + ℓ_N : ℕ) : ℕ∞)) = 0 := by
      rw [gnpProb_eq_exp_indicator]; unfold gnpExp
      refine Finset.sum_eq_zero fun G _ => ?_
      have hne : ¬ ((s m : ℕ∞) ≤ G.chromaticNumber ∧ G.chromaticNumber ≤ ((s m + ℓ_N : ℕ) : ℕ∞)) := fun h => by
        have hnat : s m ≤ m := by exact_mod_cast le_trans h.1 (chromaticNumber_le_card G)
        omega
      dsimp only
      split_ifs
      exact mul_zero _
    linarith only [hprob, h0, hβ0]
  · -- `hℓ_le`: `(ℓ_N : ℝ) ≤ m^(w_step - 3 δ₀ / 4)`:
    intro m hm_lo hm_hi
    obtain ⟨_, _, _, _, hm10k, hm_rpow⟩ := hLm_bounds m hm_lo hm_hi
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have h1 : (ℓ_N : ℝ) ≤ (N : ℝ) ^ (w_step - δ₀) :=
      le_trans (Nat.floor_le (by positivity)) (Real.rpow_le_rpow_of_exponent_le hN_ge1 he0_le)
    have hN_le : (N : ℝ) ≤ (m : ℝ) * LN ^ 7 := (div_le_iff₀ (pow_pos hLN_pos 7)).mp hm_lo
    have h2 : (N : ℝ) ^ (w_step - δ₀) ≤ (m : ℝ) ^ (w_step - δ₀) * LN ^ 2 := by
      calc (N : ℝ) ^ (w_step - δ₀)
          ≤ ((m : ℝ) * LN ^ 7) ^ (w_step - δ₀) := Real.rpow_le_rpow hN_pos.le hN_le (by linarith only [hw_ge_74, hδ0])
        _ = (m : ℝ) ^ (w_step - δ₀) * (LN ^ 7) ^ (w_step - δ₀) := Real.mul_rpow hm_pos.le (by positivity)
        _ ≤ (m : ℝ) ^ (w_step - δ₀) * LN ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hm_pos.le _)
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLN_pos.le]
            calc LN ^ ((7 : ℝ) * (w_step - δ₀)) ≤ LN ^ ((2 : ℕ) : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith only [hLN]) (by push_cast; linarith only [hw_le_qtr, hδ0])
              _ = LN ^ 2 := Real.rpow_natCast LN 2
    have hLN2_le : LN ^ 2 ≤ (m : ℝ) ^ (δ₀ / 4) := by
      have h3 : (m : ℝ) ^ (δ₀ / 8) ≤ (m : ℝ) ^ (δ₀ / 4) := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hδ0])
      have h4 : LN ^ 2 ≤ ((10 : ℝ) ^ 8 / β ^ 2 + (10 : ℝ) ^ 8) * LN ^ 10 := by
        linarith only [hLN_dom 2 (by omega), sq_nonneg LN]
      linarith only [h4, hm_rpow, h3]
    have hsp : (m : ℝ) ^ (w_step - δ₀) * (m : ℝ) ^ (δ₀ / 4) = (m : ℝ) ^ (w_step - 3 * δ₀ / 4) := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    exact le_trans h1 (le_trans h2 (by rw [← hsp]; exact mul_le_mul_of_nonneg_left hLN2_le (Real.rpow_nonneg hm_pos.le _)))
  · -- `hT_lb`:
    intro m hm_lo hm_hi
    obtain ⟨hL8, hLN2, hqL, _, hm10k, _⟩ := hLm_bounds m hm_lo hm_hi
    have hlb := T_lower_bound_gnp (N := N) (n := m) (p := p) hp_pos.le hp_hi hm_hi hL8 hLN2 hqL
    dsimp only at hlb
    have hprob := le_trans (hs_spec m hm_lo hm_hi) (gnpProb_mono hp_pos.le (by linarith only [hp_hi]) fun _ h => h.2)
    have hlt_floor : ⌊T_curve N q (m : ℝ) - 1⌋₊ < s m + ℓ_N := by
      by_contra hle; push Not at hle
      have hmono : gnpProb m p (fun G => G.chromaticNumber ≤ ((s m + ℓ_N : ℕ) : ℕ∞)) ≤
          gnpProb m p (fun G => G.chromaticNumber ≤ (⌊T_curve N q (m : ℝ) - 1⌋₊ : ℕ∞)) :=
        gnpProb_mono hp_pos.le (by linarith only [hp_hi]) (fun G hG => le_trans hG (by exact_mod_cast hle))
      have h1m : 1 / (m : ℝ) < 1 / 2 + β := by
        have hmR : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10k
        have h1 : 1 / (m : ℝ) ≤ 1 / 10000 := one_div_le_one_div_of_le (by norm_num) hmR
        linarith only [h1, hβ0]
      linarith only [hprob, hmono, hlb, h1m]
    have hfl := Nat.lt_floor_add_one (T_curve N q (m : ℝ) - 1)
    have hltR : (⌊T_curve N q (m : ℝ) - 1⌋₊ : ℝ) < (s m : ℝ) + (ℓ_N : ℝ) := by exact_mod_cast hlt_floor
    linarith only [hfl, hltR]

/-- Public alias for `main_thm_1_9_ii_anticonc_gnp` (`139A` Theorem B in `G(n, p)` up to `p_0 = 1/2`). -/
theorem chi_anticonc_no_second_moment_gnp
    {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) (hβ_half : β < 1 / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ p : ℝ, (4 + ε) / Real.log (N : ℝ) ≤ p → p ≤ 1 / 2 →
        ∃ n : ℕ,
          (N : ℝ) / (Real.log (N : ℝ)) ^ 7 ≤ (n : ℝ) ∧ n ≤ N ∧
          ∀ s : ℕ,
            gnpProb n p (fun G =>
              (s : ℕ∞) ≤ G.chromaticNumber ∧
              G.chromaticNumber ≤ ((s + ⌊(n : ℝ) ^ (1 / 4 - 1 / ((-Real.log (1 - p)) * Real.log (N : ℝ)) - ε)⌋₊ : ℕ) : ℕ∞))
            < 1 / 2 + β :=
  main_thm_1_9_ii_anticonc_gnp hε hβ0 hβ_half

set_option maxHeartbeats 1200000 in
/-- **Paper 13 v3 Theorem 1.9(ii) — Zero-Second-Moment Anti-Concentration in Exact `G(n, ⌊p C(n, 2)⌋)`
(`139A` Theorem B + Wave 140A §2.7 B7 & B8 up to `p_0 = 1 / 2`):**
For every `ε > 0` and `β ∈ (0, 1 / 2)`, there exists `N₀` such that for every `N ≥ N₀` and EVERY
`p ∈ [(4 + ε) / log N, 1 / 2]`, there exists `n ∈ [N / (log N)^7, N]` where NO interval of length
`⌊n^{1/4 - 1/(q log N) - ε}⌋` (with `q = -log(1 - p)`) captures `χ(G(n, ⌊p C(n, 2)⌋))` with
probability `≥ 1/2 + β`. -/
theorem main_thm_1_9_ii_anticonc_gnm
    {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) (_hβ_half : β < 1 / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ p : ℝ, (4 + ε) / Real.log (N : ℝ) ≤ p → p ≤ 1 / 2 →
        ∃ n : ℕ,
          (N : ℝ) / (Real.log (N : ℝ)) ^ 7 ≤ (n : ℝ) ∧ n ≤ N ∧
          ∀ s : ℕ,
            gnmProb n ⌊p * (n.choose 2 : ℝ)⌋₊ (fun G =>
              (s : ℕ∞) ≤ G.chromaticNumber ∧
              G.chromaticNumber ≤ ((s + ⌊(n : ℝ) ^ (1 / 4 - 1 / ((-Real.log (1 - p)) * Real.log (N : ℝ)) - ε)⌋₊ : ℕ) : ℕ∞))
            < 1 / 2 + β := by
  set δ₀ : ℝ := min ε 1 / 50
  have hδ0 : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ_hi : δ₀ ≤ 1 / 50 := by dsimp only [δ₀]; linarith only [min_le_right ε 1]
  have hδ_le_ε : δ₀ ≤ ε / 50 := by dsimp only [δ₀]; linarith only [min_le_left ε 1]
  obtain ⟨N₁, hN₁⟩ := exists_N0_rpow_beats_log_pow (c := δ₀ / 16) (C := (10 : ℝ) ^ 10 / β ^ 3 + (10 : ℝ) ^ 10) (by positivity) (by positivity)
  set L_min : ℝ := max ((10 : ℝ) ^ 10) ((10 : ℝ) ^ 16 / δ₀ ^ 2)
  refine ⟨max N₁ (Nat.ceil (Real.exp L_min) + 100), fun N hN p hp_lo hp_hi => ?_⟩
  set LN := Real.log (N : ℝ)
  have hN_ge_exp : Real.exp L_min ≤ (N : ℝ) := by
    have h1 : (Nat.ceil (Real.exp L_min) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil (Real.exp L_min) ≤ N by omega)
    exact le_trans (Nat.le_ceil _) h1
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos L_min) hN_ge_exp
  have hLN_ge_min : L_min ≤ LN := by have h := Real.log_le_log (Real.exp_pos L_min) hN_ge_exp; rwa [Real.log_exp] at h
  have hLN : (10 : ℝ) ^ 10 ≤ LN := le_trans (le_max_left _ _) hLN_ge_min
  have hLN_δ : (10 : ℝ) ^ 16 / δ₀ ^ 2 ≤ LN := le_trans (le_max_right _ _) hLN_ge_min
  have hLN_pos : 0 < LN := by linarith only [hLN]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have h := Real.exp_le_exp.mpr hLN; rw [Real.exp_log hN_pos] at h
    exact le_trans (by linarith [Real.add_one_le_exp ((10 : ℝ) ^ 10)]) h
  have hN_rpow16 : ((10 : ℝ) ^ 10 / β ^ 3 + (10 : ℝ) ^ 10) * LN ^ 20 ≤ (N : ℝ) ^ (δ₀ / 16) :=
    hN₁ N (le_trans (le_max_left _ _) hN)
  have hN_rpow8 : (10 : ℝ) ^ 6 * LN ^ 10 ≤ (N : ℝ) ^ (δ₀ / 8) := by
    have h1 : (N : ℝ) ^ (δ₀ / 16) ≤ (N : ℝ) ^ (δ₀ / 8) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hδ0])
    have h2 : (10 : ℝ) ^ 6 * LN ^ 10 ≤ ((10 : ℝ) ^ 10 / β ^ 3 + (10 : ℝ) ^ 10) * LN ^ 20 := by
      have h10 : (1 : ℝ) ≤ LN ^ 10 := one_le_pow₀ (by linarith only [hLN])
      have hnn : 0 ≤ (10 : ℝ) ^ 10 / β ^ 3 := by positivity
      have h10' : (0 : ℝ) ≤ LN ^ 10 := by positivity
      nlinarith only [h10, hnn, h10', show LN ^ 20 = LN ^ 10 * LN ^ 10 by ring]
    linarith only [h2, hN_rpow16, h1]
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  have h1p_pos : 0 < 1 - p := by linarith only [hp_hi]
  set q : ℝ := -Real.log (1 - p)
  have hq_ge_p : p ≤ q := by dsimp only [q]; linarith only [Real.log_le_sub_one_of_pos h1p_pos]
  have hq0 : 0 < q := lt_of_lt_of_le hp_pos hq_ge_p
  have hq1 : q ≤ Real.log 2 := by
    dsimp only [q]
    have h := Real.log_le_log (by norm_num) (show (1 / 2 : ℝ) ≤ 1 - p by linarith only [hp_hi])
    rw [one_div, Real.log_inv] at h; linarith only [h]
  have hqLN_ge : 4 + ε ≤ q * LN := by
    have h1 : 4 + ε ≤ p * LN := (div_le_iff₀ hLN_pos).mp hp_lo
    nlinarith only [h1, hq_ge_p, hLN_pos]
  have hqLN : 4 < q * LN := by linarith only [hqLN_ge, hε]
  have hκ_ge : 4 * δ₀ ≤ 1 / 2 - 2 / (q * LN) - δ₀ := by
    have h1 : 2 / (q * LN) ≤ 2 / (4 + ε) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith only [hε]) hqLN_ge
    have h2 : 5 * δ₀ ≤ 1 / 2 - 2 / (4 + ε) := by
      have hid : 1 / 2 - 2 / (4 + ε) = ε / (2 * (4 + ε)) := by field_simp [(show 0 < 4 + ε by linarith only [hε]).ne']; ring
      rw [hid, le_div_iff₀ (by linarith only [hε])]
      by_cases hle1 : ε ≤ 1
      · have hδ_eq : δ₀ = ε / 50 := by dsimp only [δ₀]; rw [min_eq_left hle1]
        rw [hδ_eq]; nlinarith only [hε, hle1]
      · push Not at hle1
        have hδ_eq : δ₀ = 1 / 50 := by dsimp only [δ₀]; rw [min_eq_right hle1.le]
        rw [hδ_eq]; linarith only [hle1]
    linarith only [h1, h2]
  set w_step : ℝ := (1 / 2 - 2 / (q * LN) - δ₀) / 2 - δ₀ / 4
  set e₀ : ℝ := 1 / 4 - 1 / (q * LN) - ε
  set ℓ_N : ℕ := ⌊(N : ℝ) ^ (max 0 e₀)⌋₊
  have hw_ge_74 : 7 * δ₀ / 4 ≤ w_step := by dsimp only [w_step]; linarith only [hκ_ge, hδ0]
  have hw_le_qtr : w_step ≤ 1 / 4 - δ₀ / 4 := by
    dsimp only [w_step]
    have : 0 < 2 / (q * LN) := by positivity
    linarith only [this, hδ0]
  have he0_le : max 0 e₀ ≤ w_step - δ₀ := by
    refine max_le (by linarith only [hw_ge_74, hδ0]) ?_
    dsimp only [e₀, w_step]
    linarith only [hδ_le_ε, hδ0, show (2 / (q * LN)) / 2 = 1 / (q * LN) by ring]
  by_contra hall; push Not at hall
  let s : ℕ → ℕ := fun m =>
    if h : (N : ℝ) / LN ^ 7 ≤ (m : ℝ) ∧ m ≤ N then Classical.choose (hall m h.1 h.2) else 0
  have hs_spec : ∀ m : ℕ, (N : ℝ) / LN ^ 7 ≤ (m : ℝ) → m ≤ N →
      1 / 2 + β ≤ gnmProb m ⌊p * (m.choose 2 : ℝ)⌋₊ (fun G => (s m : ℕ∞) ≤ G.chromaticNumber ∧ G.chromaticNumber ≤ ((s m + ℓ_N : ℕ) : ℕ∞)) := by
    intro m h1 h2
    have hcond : (N : ℝ) / LN ^ 7 ≤ (m : ℝ) ∧ m ≤ N := ⟨h1, h2⟩
    have hraw := Classical.choose_spec (hall m h1 h2)
    have hℓ_mono : ⌊(m : ℝ) ^ e₀⌋₊ ≤ ℓ_N := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) h1
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
        have hN_ge : (10 : ℝ) ^ 6 * LN ^ 10 ≤ (N : ℝ) :=
          le_trans hN_rpow8 (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN_ge1 (show δ₀ / 8 ≤ 1 by linarith only [hδ_hi]))
        have hdiv : (1 : ℝ) ≤ (N : ℝ) / LN ^ 7 := by
          rw [one_le_div (pow_pos hLN_pos 7)]
          have h3 : (1 : ℝ) ≤ LN ^ 3 := one_le_pow₀ (by linarith only [hLN])
          have h7 : (0 : ℝ) ≤ LN ^ 7 := by positivity
          nlinarith only [hN_ge, h3, h7, show LN ^ 10 = LN ^ 7 * LN ^ 3 by ring]
        linarith only [hdiv, h1]
      refine Nat.floor_mono ?_
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hm_ge1 (le_max_right 0 e₀))
        (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast h2) (le_max_left 0 e₀))
    dsimp only [s]; simp only [hcond]
    exact le_trans hraw (gnmProb_mono m _ fun G hG =>
      ⟨hG.1, le_trans hG.2 (by exact_mod_cast (show Classical.choose (hall m h1 h2) + ⌊(m : ℝ) ^ e₀⌋₊ ≤ Classical.choose (hall m h1 h2) + ℓ_N by omega))⟩)
  have hLm_bounds : ∀ m : ℕ, (N : ℝ) / LN ^ 7 ≤ (m : ℝ) → m ≤ N →
      (10 : ℝ) ^ 8 ≤ Real.log (m : ℝ) ∧ LN ≤ 2 * Real.log (m : ℝ) ∧ 3 ≤ q * Real.log (m : ℝ) ∧
      (10 : ℝ) ^ 4 ≤ (m : ℝ) ^ (1 / 100 : ℝ) ∧ 10000 ≤ m ∧
      ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 ≤ (m : ℝ) ^ (δ₀ / 8) := fun m h1 _ => by
    have hlogLN := log_le_rpow_quarter (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN])
    have hqtr : LN ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * LN := by
      have h34 : (100000 : ℝ) ≤ LN ^ (3 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN]) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
        have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith only [h, heq]
      have hsp : LN ^ (1 / 4 : ℝ) * LN ^ (3 / 4 : ℝ) = LN := by rw [← Real.rpow_add hLN_pos]; norm_num
      nlinarith only [h34, hsp, Real.rpow_pos_of_pos hLN_pos (1 / 4 : ℝ)]
    have hL_ge : LN - 7 * Real.log LN ≤ Real.log (m : ℝ) := by
      have h := Real.log_le_log (by positivity) h1
      rw [Real.log_div hN_pos.ne' (pow_pos hLN_pos 7).ne', Real.log_pow] at h; push_cast at h; exact h
    have hL_half : (8 / 10 : ℝ) * LN ≤ Real.log (m : ℝ) := by nlinarith only [hL_ge, hlogLN, hqtr, hLN]
    have hL8 : (10 : ℝ) ^ 8 ≤ Real.log (m : ℝ) := by linarith only [hL_half, hLN]
    have hqL : 3 ≤ q * Real.log (m : ℝ) := by nlinarith only [hL_half, hqLN, hq0]
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) h1
    have h100 : (10 : ℝ) ^ 4 ≤ (m : ℝ) ^ (1 / 100 : ℝ) := by
      rw [Real.rpow_def_of_pos hm_pos]
      have h10 : (10 : ℝ) ≤ Real.log (m : ℝ) * (1 / 100 : ℝ) := by linarith only [hL8]
      have he10 : (10 : ℝ) ^ 4 ≤ Real.exp 10 := by
        have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow := pow_le_pow_left₀ (by norm_num) he1 10
        rw [← Real.exp_natCast_mul] at hpow; norm_num at hpow; linarith only [hpow]
      exact le_trans he10 (Real.exp_le_exp.mpr h10)
    have hm10k : 10000 ≤ m := by
      have h4 := (n_ge_of_log_ge hL8 hqL).2.1
      exact_mod_cast (by nlinarith only [hL8, h4] : (10000 : ℝ) ≤ (m : ℝ))
    have hrpow_m : ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 ≤ (m : ℝ) ^ (δ₀ / 8) := by
      have h1' : ((N : ℝ) / LN ^ 7) ^ (δ₀ / 8) ≤ (m : ℝ) ^ (δ₀ / 8) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      rw [Real.div_rpow hN_pos.le (by positivity)] at h1'
      have hden : (LN ^ 7) ^ (δ₀ / 8) ≤ LN := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLN_pos.le]
        calc LN ^ ((7 : ℝ) * (δ₀ / 8)) ≤ LN ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hLN]) (by linarith only [hδ_hi])
          _ = LN := Real.rpow_one LN
      have hnum : (N : ℝ) ^ (δ₀ / 16) ≤ (N : ℝ) ^ (δ₀ / 8) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hδ0])
      have hdiv : ((10 : ℝ) ^ 10 / β ^ 3 + (10 : ℝ) ^ 10) * LN ^ 19 ≤ (N : ℝ) ^ (δ₀ / 8) / (LN ^ 7) ^ (δ₀ / 8) := by
        calc ((10 : ℝ) ^ 10 / β ^ 3 + (10 : ℝ) ^ 10) * LN ^ 19
            = (((10 : ℝ) ^ 10 / β ^ 3 + (10 : ℝ) ^ 10) * LN ^ 20) / LN := by field_simp [hLN_pos.ne']
          _ ≤ (N : ℝ) ^ (δ₀ / 8) / LN := div_le_div_of_nonneg_right (le_trans hN_rpow16 hnum) hLN_pos.le
          _ ≤ (N : ℝ) ^ (δ₀ / 8) / (LN ^ 7) ^ (δ₀ / 8) := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (pow_pos hLN_pos 7) _) hden
      have hLN9 : (1 : ℝ) ≤ LN ^ 9 := one_le_pow₀ (by linarith only [hLN])
      have hLN10_nn : (0 : ℝ) ≤ LN ^ 10 := by positivity
      have hcoef : (10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 10 / β ^ 3 + (10 : ℝ) ^ 10 := by
        have : 0 ≤ 1 / β ^ 3 := by positivity
        nlinarith only [this, show (10 : ℝ) ^ 8 / β ^ 3 = (10 : ℝ) ^ 8 * (1 / β ^ 3) by ring,
          show (10 : ℝ) ^ 10 / β ^ 3 = (10 : ℝ) ^ 10 * (1 / β ^ 3) by ring]
      have hA : ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 ≤ ((10 : ℝ) ^ 10 / β ^ 3 + (10 : ℝ) ^ 10) * LN ^ 19 := by
        calc ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10
            ≤ ((10 : ℝ) ^ 10 / β ^ 3 + (10 : ℝ) ^ 10) * LN ^ 10 := mul_le_mul_of_nonneg_right hcoef hLN10_nn
          _ = ((10 : ℝ) ^ 10 / β ^ 3 + (10 : ℝ) ^ 10) * LN ^ 10 * 1 := (mul_one _).symm
          _ ≤ ((10 : ℝ) ^ 10 / β ^ 3 + (10 : ℝ) ^ 10) * LN ^ 10 * LN ^ 9 := mul_le_mul_of_nonneg_left hLN9 (by positivity)
          _ = ((10 : ℝ) ^ 10 / β ^ 3 + (10 : ℝ) ^ 10) * LN ^ 19 := by ring
      exact le_trans hA (le_trans hdiv h1')
    exact ⟨hL8, by linarith only [hL_half, hLN_pos], hqL, h100, hm10k, hrpow_m⟩
  have hLN_dom : ∀ k : ℕ, k ≤ 10 → (1000 : ℝ) * LN ^ k ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := fun k hk => by
    have hpow : LN ^ k ≤ LN ^ 10 := pow_le_pow_right₀ (by linarith only [hLN]) hk
    have h1 : (1000 : ℝ) ≤ (10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8 := by
      have : 0 ≤ (10 : ℝ) ^ 8 / β ^ 3 := by positivity
      linarith only [this]
    exact mul_le_mul h1 hpow (by positivity) (by positivity)
  -- Shared planting step helper for BOTH Phase 1 (`b = a - 1`) and Phase 2 (`b = a`) in `G(n, ⌊p C(n, 2)⌋)`!
  have hstep_gnm : ∀ (a m b : ℕ), 12 ≤ a →
      (N : ℝ) / LN ^ 7 ≤ (cycleStart q a : ℝ) →
      (cycleStart q (a + 1) : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) →
      cycleStart q a ≤ m → m ≤ cycleStart q (a + 1) →
      ((b = a - 1 ∧ (2 / q) * Real.log ((m : ℝ) / (cycleStart q a : ℝ)) < 1 / 2 - 2 / (q * LN) - δ₀) ∨
       (b = a ∧ 1 / 2 - 2 / (q * LN) - δ₀ ≤ (2 / q) * Real.log ((m : ℝ) / (cycleStart q a : ℝ)))) →
      s (m + ⌊(m : ℝ) ^ w_step⌋₊ * b) ≤ s m + ℓ_N + ⌊(m : ℝ) ^ w_step⌋₊ := by
    intro a m b ha12 hCa_lo hC'_hi hm_lo hm_hi hphase
    set r := ⌊(m : ℝ) ^ w_step⌋₊
    set C := cycleStart q a
    set L0 := Real.log (C : ℝ)
    have hC'_le_N : cycleStart q (a + 1) ≤ N := by
      have h1 : (cycleStart q (a + 1) : ℝ) ≤ (N : ℝ) := by linarith only [hC'_hi, Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ)]
      exact_mod_cast h1
    have hCa_le_N : C ≤ N := by
      have hlogLN := log_le_rpow_quarter (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN])
      have hqtr : LN ^ (1 / 4 : ℝ) ≤ (1 / 100000 : ℝ) * LN := by
        have h34 : (100000 : ℝ) ≤ LN ^ (3 / 4 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity) (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN]) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
          have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (6 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith only [h, heq]
        have hsp : LN ^ (1 / 4 : ℝ) * LN ^ (3 / 4 : ℝ) = LN := by rw [← Real.rpow_add hLN_pos]; norm_num
        nlinarith only [h34, hsp, Real.rpow_pos_of_pos hLN_pos (1 / 4 : ℝ)]
      have h := Real.log_le_log (by positivity) hCa_lo
      rw [Real.log_div hN_pos.ne' (pow_pos hLN_pos 7).ne', Real.log_pow] at h; push_cast at h
      have h8 : (8 / 10 : ℝ) * LN ≤ L0 := by nlinarith only [h, hlogLN, hqtr, hLN]
      have hlt := (cycleStart_spec ha12 hq0 hq1 (by linarith only [h8, hLN]) (by nlinarith only [h8, hqLN, hq0])).2.2.2.2.2.2.1
      omega
    obtain ⟨hL0_8, hL0_LN2, hqL0, _, _, _⟩ := hLm_bounds C hCa_lo hCa_le_N
    obtain ⟨h2a2, _, _, ha_lo, ha_hi, hqa_sharp, _, _, hC'_x⟩ := cycleStart_spec ha12 hq0 hq1 hL0_8 hqL0
    have hL0_pos : 0 < L0 := by linarith only [hL0_8]
    have hC_pos : (0 : ℝ) < (C : ℝ) := lt_of_lt_of_le (by positivity) hCa_lo
    have hL0_le_LN : L0 ≤ LN := Real.log_le_log hC_pos (by exact_mod_cast hCa_le_N)
    have hlogL0_div : Real.log L0 / L0 ≤ δ₀ / 10000 := by
      have hlogLN := log_le_rpow_quarter (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN])
      have hsqLN : (10 : ℝ) ^ 4 / δ₀ ≤ Real.sqrt LN := by
        rw [Real.le_sqrt (by positivity) hLN_pos.le, div_pow]
        linarith only [div_le_div_of_nonneg_right (show ((10 : ℝ) ^ 4) ^ 2 ≤ (10 : ℝ) ^ 16 by norm_num) (sq_nonneg δ₀), hLN_δ]
      have hqtr : LN ^ (1 / 4 : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt LN := by
        rw [Real.sqrt_eq_rpow]
        have hsp : LN ^ (1 / 4 : ℝ) * LN ^ (1 / 4 : ℝ) = LN ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hLN_pos]; norm_num
        have h100 : (100 : ℝ) ≤ LN ^ (1 / 4 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity) (show (10 : ℝ) ^ 8 ≤ LN by linarith only [hLN]) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          have heq : ((10 : ℝ) ^ (8 : ℕ)) ^ (1 / 4 : ℝ) = (100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith only [h, heq]
        nlinarith only [hsp, h100, Real.rpow_pos_of_pos hLN_pos (1 / 4 : ℝ)]
      have hsq_sq : Real.sqrt LN * Real.sqrt LN = LN := Real.mul_self_sqrt hLN_pos.le
      have h1 : Real.log LN ≤ (δ₀ / 20000) * LN := by
        have h2 : (10000 : ℝ) / δ₀ * Real.log LN ≤ ((100 : ℝ) / δ₀) * Real.sqrt LN := by
          have hm := mul_le_mul_of_nonneg_left (le_trans hlogLN hqtr) (show 0 ≤ (10000 : ℝ) / δ₀ by positivity)
          linarith only [hm, show (10000 : ℝ) / δ₀ * ((1 / 100 : ℝ) * Real.sqrt LN) = (100 / δ₀) * Real.sqrt LN by ring]
        have h3 : (100 : ℝ) / δ₀ ≤ Real.sqrt LN / 2 := by
          have h4 : (100 : ℝ) / δ₀ ≤ ((10 : ℝ) ^ 4 / δ₀) / 2 := by rw [div_div, div_le_div_iff₀ hδ0 (by positivity)]; linarith only [hδ0]
          linarith only [h4, hsqLN]
        have h4 : (10000 : ℝ) / δ₀ * Real.log LN ≤ LN / 2 := by nlinarith only [h2, h3, hsq_sq, Real.sqrt_pos.mpr hLN_pos]
        have hm := mul_le_mul_of_nonneg_left h4 hδ0.le
        rw [show δ₀ * (10000 / δ₀ * Real.log LN) = 10000 * Real.log LN by field_simp [hδ0.ne']] at hm
        linarith only [hm]
      rw [div_le_iff₀ hL0_pos]
      have hlog_le : Real.log L0 ≤ Real.log LN := Real.log_le_log hL0_pos hL0_le_LN
      nlinarith only [hlog_le, h1, hL0_LN2, hδ0]
    have hm_lo_N : (N : ℝ) / LN ^ 7 ≤ (m : ℝ) := le_trans hCa_lo (by exact_mod_cast hm_lo)
    have hm_le_N : m ≤ N := by omega
    obtain ⟨hLm8, _, _, _, hm10k, hm_rpow⟩ := hLm_bounds m hm_lo_N hm_le_N
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hLm_pos : 0 < Real.log (m : ℝ) := by linarith only [hLm8]
    have ha_le_LN2 : (a : ℝ) ≤ LN ^ 2 := by
      have h1 : (25 / 10 : ℝ) * L0 / q ≤ LN ^ 2 := by rw [div_le_iff₀ hq0]; nlinarith only [hL0_le_LN, hqLN, hLN_pos]
      exact le_trans ha_hi h1
    have hb_le_a : b ≤ a := by rcases hphase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hb12 : 12 ≤ b := by
      have hq_le1 : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
      have ha_ge : L0 ≤ (a : ℝ) := by
        have h1 : (15 / 10 : ℝ) * L0 ≤ (15 / 10 : ℝ) * L0 / q := (le_div_iff₀ hq0).mpr (by nlinarith only [hq_le1, hL0_pos])
        linarith only [ha_lo, h1, hL0_pos]
      have ha20 : 20 ≤ a := by exact_mod_cast (show (20 : ℝ) ≤ (a : ℝ) by linarith only [ha_ge, hL0_8])
      rcases hphase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hr_le : (r : ℝ) ≤ (m : ℝ) ^ w_step := Nat.floor_le (by positivity)
    have hrb_le_m13 : ((r * b : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by
      push_cast
      have hsp : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 12 : ℝ) = (m : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
      have hr14 : (r : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := le_trans hr_le (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hw_le_qtr, hδ0]))
      have hb112 : (b : ℝ) ≤ (m : ℝ) ^ (1 / 12 : ℝ) := by
        have h1 : (b : ℝ) ≤ LN ^ 2 := le_trans (by exact_mod_cast hb_le_a) ha_le_LN2
        have h2 : LN ^ 2 ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
          linarith only [hLN_dom 2 (by omega), sq_nonneg LN]
        have h3 : (m : ℝ) ^ (δ₀ / 8) ≤ (m : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hδ_hi])
        linarith only [h1, h2, hm_rpow, h3]
      nlinarith only [hr14, hb112, hsp, Real.rpow_pos_of_pos hm_pos (1 / 4 : ℝ), Real.rpow_pos_of_pos hm_pos (1 / 12 : ℝ)]
    have hm_end_le_N : m + r * b ≤ N := by
      have h1 : ((r * b : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        le_trans hrb_le_m13 (le_trans (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hm_le_N) (by positivity))
          (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)))
      have h2 : (m : ℝ) ≤ (cycleStart q (a + 1) : ℝ) := by exact_mod_cast hm_hi
      exact_mod_cast (by rw [Nat.cast_add]; linarith only [h1, h2, hC'_hi] : ((m + r * b : ℕ) : ℝ) ≤ (N : ℝ))
    have hxm_le101 : (2 / q) * Real.log ((m : ℝ) / (C : ℝ)) ≤ 1 + δ₀ / 500 := by
      have h1 : (2 / q) * Real.log ((m : ℝ) / (C : ℝ)) ≤ (2 / q) * Real.log ((cycleStart q (a + 1) : ℝ) / (C : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hm_pos hC_pos) (div_le_div_of_nonneg_right (by exact_mod_cast hm_hi) hC_pos.le)) (by positivity)
      have h2 := (abs_le.mp hC'_x).2
      linarith only [h1, h2, hlogL0_div, show 20 * Real.log L0 / L0 = 20 * (Real.log L0 / L0) by ring]
    have hmu_b_m_ge : (m : ℝ) ^ (2 * w_step + δ₀ / 4) ≤ muFn q b m := by
      obtain ⟨hxm_nn, _, hmu_a, hmu_am1, _, _⟩ := muFn_in_cycle ha12 hq0 hq1 hL0_8 hqL0 hm_lo (by linarith only [hxm_le101, hδ_hi])
      have h15 : 15 * Real.log L0 / L0 ≤ δ₀ / 500 := by
        linarith only [hlogL0_div, hδ0, show 15 * Real.log L0 / L0 = 15 * (Real.log L0 / L0) by ring]
      have hlog_ge : (2 * w_step + δ₀ / 4) * Real.log (m : ℝ) ≤ Real.log (muFn q b m) := by
        rw [← le_div_iff₀ hLm_pos]
        rcases hphase with ⟨hb_eq, _⟩ | ⟨hb_eq, hxm_ge⟩
        · subst b
          have h1 := (abs_le.mp hmu_am1).1
          dsimp only [w_step]; have : 0 < 2 / (q * LN) := by positivity
          linarith only [h1, h15, hxm_nn, this, hδ0, hδ_hi]
        · subst b
          have h1 := (abs_le.mp hmu_a).1
          dsimp only [w_step]; linarith only [h1, h15, hxm_ge, hδ0]
      have hmu_pos : 0 < muFn q b m := by
        have hbm : b ≤ m := by
          have : a ≤ C := by nlinarith only [ha12, h2a2]
          omega
        unfold muFn; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hbm)) (Real.exp_pos _)
      rw [Real.rpow_def_of_pos hm_pos, mul_comm]
      have := Real.exp_le_exp.mpr hlog_ge; rwa [Real.exp_log hmu_pos] at this
    -- Apply `interval_step_of_planting_gnm` + `planting_step_gnm`!
    refine interval_step_of_planting_gnm (n := m) (a := b) (r := r) (s₁ := s m) (s₂ := s (m + r * b)) (ℓ := ℓ_N)
      (p := p) (β := β) hβ0 ?_
      (hs_spec m hm_lo_N hm_le_N) (hs_spec (m + r * b) (le_trans hm_lo_N (by exact_mod_cast Nat.le_add_right m _)) hm_end_le_N)
    intro j hj
    set n_j := m + j * b
    set n_j1 := n_j + b
    have hnj1_eq : m + (j + 1) * b = n_j1 := by dsimp only [n_j, n_j1]; ring
    rw [hnj1_eq]
    set m_j := ⌊p * (n_j.choose 2 : ℝ)⌋₊
    set m_j1 := ⌊p * (n_j1.choose 2 : ℝ)⌋₊
    have hnj_lo : (N : ℝ) / LN ^ 7 ≤ (n_j : ℝ) := le_trans hm_lo_N (by exact_mod_cast (show m ≤ n_j by omega))
    have hnj1_lo : (N : ℝ) / LN ^ 7 ≤ (n_j1 : ℝ) := le_trans hnj_lo (by exact_mod_cast (show n_j ≤ n_j1 by omega))
    have hnj1_le_N : n_j1 ≤ N := by
      have : (j + 1) * b ≤ r * b := Nat.mul_le_mul_right b (by omega)
      omega
    have hnj_le_N : n_j ≤ N := by omega
    obtain ⟨hLj8, _, _, hnj100, hnj10k, hnj_rpow⟩ := hLm_bounds n_j hnj_lo hnj_le_N
    obtain ⟨hLj1_8, _, _, hnj1_100, hnj1_10k, _⟩ := hLm_bounds n_j1 hnj1_lo hnj1_le_N
    have hnj_pos : (0 : ℝ) < (n_j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnj_ge1 : (1 : ℝ) ≤ (n_j : ℝ) := by exact_mod_cast (show 1 ≤ n_j by omega)
    have hnj1_pos : (0 : ℝ) < (n_j1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLj_pos : 0 < Real.log (n_j : ℝ) := by linarith only [hLj8]
    have hLj1_pos : 0 < Real.log (n_j1 : ℝ) := by linarith only [hLj1_8]
    have hr_pos_nat : 0 < r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos_nat
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_le_LN2 : (b : ℝ) ≤ LN ^ 2 := le_trans (by exact_mod_cast hb_le_a) ha_le_LN2
    -- Useful size bounds on `n_j.choose 2` and `b`:
    have hch_nj_ge : (n_j : ℝ) ^ 2 / 4 ≤ (n_j.choose 2 : ℝ) := by
      rw [choose_two_cast]; have h1 : (4 : ℝ) ≤ (n_j : ℝ) := by exact_mod_cast (show 4 ≤ n_j by omega)
      nlinarith only [h1, hnj_pos]
    have hb_rpow12 : (b + 2 : ℝ) ≤ (n_j : ℝ) ^ (1 / 12 : ℝ) := by
      have h1 : (b + 2 : ℝ) ≤ 2 * LN ^ 2 := by
        have : (2 : ℝ) ≤ LN ^ 2 := by nlinarith only [hLN]
        linarith only [hb_le_LN2, this]
      have h2 : 2 * LN ^ 2 ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
        linarith only [hLN_dom 2 (by omega), sq_nonneg LN]
      have h3 : (n_j : ℝ) ^ (δ₀ / 8) ≤ (n_j : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnj_ge1 (by linarith only [hδ_hi])
      linarith only [h1, h2, hnj_rpow, h3]
    have hB2_ok : ∀ n' k : ℕ, n_j ≤ n' → k ≤ b + 2 → 100 * (k.choose 2) ^ 2 + 100 * k.choose 2 + 100 ≤ n'.choose 2 := by
      intro n' k hn' hk
      have hch_k : (k.choose 2 : ℝ) ≤ (n_j : ℝ) ^ (1 / 6 : ℝ) := by
        rw [choose_two_cast]
        have hkR : (k : ℝ) ≤ (n_j : ℝ) ^ (1 / 12 : ℝ) := le_trans (by exact_mod_cast hk) hb_rpow12
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg k) hkR 2
        have heq : ((n_j : ℝ) ^ (1 / 12 : ℝ)) ^ 2 = (n_j : ℝ) ^ (1 / 6 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnj_pos.le]; norm_num
        nlinarith only [hsq, heq, Nat.cast_nonneg (α := ℝ) k]
      have hch_k2 : (k.choose 2 : ℝ) ^ 2 ≤ (n_j : ℝ) ^ (1 / 3 : ℝ) := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hch_k 2
        have heq : ((n_j : ℝ) ^ (1 / 6 : ℝ)) ^ 2 = (n_j : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnj_pos.le]; norm_num
        linarith only [hsq, heq]
      have hnj_big : (1000 : ℝ) * (n_j : ℝ) ^ (1 / 3 : ℝ) ≤ (n_j : ℝ) ^ 2 / 4 := by
        have hsp : (n_j : ℝ) ^ (1 / 3 : ℝ) * (n_j : ℝ) ^ (5 / 3 : ℝ) = (n_j : ℝ) ^ 2 := by
          rw [← Real.rpow_add hnj_pos, ← Real.rpow_natCast]; norm_num
        have h4k : (4000 : ℝ) ≤ (n_j : ℝ) ^ (5 / 3 : ℝ) := by
          have h1 : (10000 : ℝ) ≤ (n_j : ℝ) := by exact_mod_cast hnj10k
          exact le_trans (by norm_num) (le_trans h1 (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnj_ge1 (show (1 : ℝ) ≤ 5 / 3 by norm_num)))
        nlinarith only [hsp, h4k, Real.rpow_pos_of_pos hnj_pos (1 / 3 : ℝ)]
      have h1_le : (1 : ℝ) ≤ (n_j : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hnj_ge1 (by norm_num)
      have hle_k : (k.choose 2 : ℝ) ≤ (n_j : ℝ) ^ (1 / 3 : ℝ) :=
        le_trans hch_k (Real.rpow_le_rpow_of_exponent_le hnj_ge1 (by norm_num))
      have hn'_ch : (n_j.choose 2 : ℝ) ≤ (n'.choose 2 : ℝ) := by exact_mod_cast Nat.choose_le_choose 2 hn'
      exact_mod_cast (by linarith only [hch_k2, hle_k, h1_le, hnj_big, hch_nj_ge, hn'_ch] :
        (100 * (k.choose 2 : ℝ) ^ 2 + 100 * (k.choose 2 : ℝ) + 100 : ℝ) ≤ (n'.choose 2 : ℝ))
    -- Choose `t_dev`, `Δ`, `F_cap` for `planting_step_gnm`:
    set t_dev : ℝ := Real.sqrt (16 * (r : ℝ) * p * (n_j : ℝ) * (b : ℝ) / β)
    set Δ : ℕ := Nat.ceil (t_dev + p * (b : ℝ) ^ 2 + 4)
    set F_cap : ℕ := n_j * b
    have ht_pos : 0 < t_dev := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t_dev ^ 2 = 16 * (r : ℝ) * p * (n_j : ℝ) * (b : ℝ) / β := Real.sq_sqrt (by positivity)
    -- Bound `t_dev` and `Δ` vs `p * n_j * b / 4`:
    have ht_le_pnb : t_dev ≤ p * (n_j : ℝ) * (b : ℝ) / 4 := by
      rw [show t_dev = Real.sqrt (16 * (r : ℝ) * p * (n_j : ℝ) * (b : ℝ) / β) from rfl,
          Real.sqrt_le_left (by positivity)]
      -- Need `256 * r / β ≤ p * n_j * b` (true since `r ≤ n_j^{1/4}`, `1/β ≤ n_j^{δ₀/8}`, `p ≥ 4/LN`):
      have hr_14 : (r : ℝ) ≤ (n_j : ℝ) ^ (1 / 4 : ℝ) :=
        le_trans hr_le (le_trans (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hw_le_qtr, hδ0]))
          (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast (show m ≤ n_j by omega)) (by norm_num)))
      have hp_ge : 4 / LN ≤ p := le_trans (div_le_div_of_nonneg_right (by linarith only [hε]) hLN_pos.le) hp_lo
      have h256 : 256 * LN / β ≤ (n_j : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : 256 * LN / β ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
          have h9 : (1 : ℝ) ≤ LN ^ 9 := one_le_pow₀ (by linarith only [hLN])
          have hβ_cube : 1 / β ≤ 1 / β ^ 3 + 1 := by
            by_cases hβ1 : β ≤ 1
            · have hβ2 : β ^ 2 ≤ β := by nlinarith only [hβ0, hβ1]
              have : β ^ 3 ≤ β := by nlinarith only [hβ2, hβ0, hβ1, show β ^ 3 = β ^ 2 * β by ring]
              have := one_div_le_one_div_of_le (pow_pos hβ0 3) this; linarith only [this]
            · push Not at hβ1
              have : 1 / β ≤ 1 := (div_le_one hβ0).mpr hβ1.le
              linarith only [this, show 0 ≤ 1 / β ^ 3 by positivity]
          have hmul := mul_le_mul_of_nonneg_right hβ_cube (show 0 ≤ (10 : ℝ) ^ 8 * LN ^ 10 by positivity)
          have h10 : 256 * LN ≤ (10 : ℝ) ^ 8 * LN ^ 10 := by
            nlinarith only [h9, hLN_pos, show LN ^ 10 = LN * LN ^ 9 by ring]
          have h256' : 256 * LN / β ≤ ((10 : ℝ) ^ 8 * LN ^ 10) * (1 / β) := by
            rw [div_eq_mul_inv, mul_one_div]; exact div_le_div_of_nonneg_right h10 hβ0.le
          linarith only [h256', hmul, show (1 / β ^ 3 + 1) * ((10 : ℝ) ^ 8 * LN ^ 10) = ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 by ring]
        have h2 : (n_j : ℝ) ^ (δ₀ / 8) ≤ (n_j : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnj_ge1 (by linarith only [hδ_hi])
        linarith only [h1, hnj_rpow, h2]
      have hprod : 256 * (r : ℝ) / β ≤ p * (n_j : ℝ) * (b : ℝ) := by
        have hsp : (n_j : ℝ) ^ (1 / 4 : ℝ) * (n_j : ℝ) ^ (1 / 2 : ℝ) ≤ (n_j : ℝ) := by
          rw [← Real.rpow_add hnj_pos]
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnj_ge1 (show (1 / 4 : ℝ) + 1 / 2 ≤ 1 by norm_num)
        have h1 : 256 * (r : ℝ) / β ≤ (n_j : ℝ) / LN := by
          have hm := mul_le_mul hr_14 h256 (by positivity) (by positivity)
          have hdiv := div_le_div_of_nonneg_right hm hLN_pos.le
          have heq : (r : ℝ) * (256 * LN / β) / LN = 256 * (r : ℝ) / β := by
            field_simp [hLN_pos.ne', hβ0.ne']
          have hle2 : (n_j : ℝ) ^ (1 / 4 : ℝ) * (n_j : ℝ) ^ (1 / 2 : ℝ) / LN ≤ (n_j : ℝ) / LN :=
            div_le_div_of_nonneg_right hsp hLN_pos.le
          linarith only [heq, hdiv, hle2]
        have h2 : (n_j : ℝ) / LN ≤ p * (n_j : ℝ) * (b : ℝ) := by
          have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
          have hpn : (4 / LN) * (n_j : ℝ) ≤ p * (n_j : ℝ) := mul_le_mul_of_nonneg_right hp_ge hnj_pos.le
          nlinarith only [hpn, hb1, show (4 / LN) * (n_j : ℝ) = 4 * ((n_j : ℝ) / LN) by ring, show 0 < (n_j : ℝ) / LN by positivity]
        linarith only [h1, h2]
      have hm := mul_le_mul_of_nonneg_right hprod (show 0 ≤ p * (n_j : ℝ) * (b : ℝ) / 16 by positivity)
      linarith only [hm,
        show 256 * (r : ℝ) / β * (p * (n_j : ℝ) * (b : ℝ) / 16) = 16 * (r : ℝ) * p * (n_j : ℝ) * (b : ℝ) / β by ring,
        show p * (n_j : ℝ) * (b : ℝ) * (p * (n_j : ℝ) * (b : ℝ) / 16) = (p * (n_j : ℝ) * (b : ℝ) / 4) ^ 2 by ring]
    have hΔ_le_half : (Δ : ℝ) ≤ p * (n_j : ℝ) * (b : ℝ) / 2 := by
      have hcl : (Δ : ℝ) < t_dev + p * (b : ℝ) ^ 2 + 5 := by
        have := Nat.ceil_lt_add_one (show 0 ≤ t_dev + p * (b : ℝ) ^ 2 + 4 by positivity); linarith only [this]
      have hb2_le : p * (b : ℝ) ^ 2 + 5 ≤ p * (n_j : ℝ) * (b : ℝ) / 4 := by
        have hb_n8 : 8 * (b : ℝ) ≤ (n_j : ℝ) := by
          have h1 : (b : ℝ) ≤ (n_j : ℝ) ^ (1 / 12 : ℝ) := by linarith only [hb_rpow12]
          have hsp : (n_j : ℝ) ^ (1 / 12 : ℝ) * (n_j : ℝ) ^ (11 / 12 : ℝ) = (n_j : ℝ) := by rw [← Real.rpow_add hnj_pos]; norm_num
          have h8 : (8 : ℝ) ≤ (n_j : ℝ) ^ (11 / 12 : ℝ) :=
            le_trans (by norm_num) (le_trans hnj100 (Real.rpow_le_rpow_of_exponent_le hnj_ge1 (by norm_num)))
          nlinarith only [h1, hsp, h8, Real.rpow_pos_of_pos hnj_pos (1 / 12 : ℝ)]
        have hpnb_big : (40 : ℝ) ≤ p * (n_j : ℝ) * (b : ℝ) := by
          have hp_ge : 4 / LN ≤ p := le_trans (div_le_div_of_nonneg_right (by linarith only [hε]) hLN_pos.le) hp_lo
          have hnj_LN : 10 * LN ≤ (n_j : ℝ) := by
            have h1 : 10 * LN ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
              have := hLN_dom 1 (by omega); simp only [pow_one] at this; linarith only [this, hLN_pos]
            have h2 : (n_j : ℝ) ^ (δ₀ / 8) ≤ (n_j : ℝ) := by
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnj_ge1 (show δ₀ / 8 ≤ 1 by linarith only [hδ_hi])
            linarith only [h1, hnj_rpow, h2]
          have h1 : 40 ≤ p * (n_j : ℝ) := by
            have hm := mul_le_mul hp_ge hnj_LN (by positivity) hp_pos.le
            have heq : 4 / LN * (10 * LN) = 40 := by field_simp [hLN_pos.ne']; ring
            linarith only [hm, heq]
          have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
          nlinarith only [h1, hb1]
        have hpb2 : p * (b : ℝ) ^ 2 ≤ p * (n_j : ℝ) * (b : ℝ) / 8 := by
          have hm := mul_le_mul_of_nonneg_left hb_n8 (show 0 ≤ p * (b : ℝ) by positivity)
          linarith only [hm]
        linarith only [hpb2, hpnb_big]
      linarith only [hcl, ht_le_pnb, hb2_le]
    -- Verify all 6 hypotheses of `planting_step_gnm`!
    have hch_diff_nat : n_j1.choose 2 = n_j.choose 2 + n_j * b + b.choose 2 := by
      have h2 : 2 * n_j1.choose 2 = 2 * n_j.choose 2 + 2 * (n_j * b) + 2 * b.choose 2 := by
        dsimp only [n_j1]
        rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right,
            Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
            Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
            Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
        cases n_j <;> cases b <;> simp; ring
      omega
    have hm_j1_le : m_j1 ≤ n_j1.choose 2 - b.choose 2 := by
      have h1 : (m_j1 : ℝ) ≤ (1 / 2 : ℝ) * (n_j1.choose 2 : ℝ) :=
        le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_right hp_hi (Nat.cast_nonneg _))
      have h2 : 2 * m_j1 ≤ n_j1.choose 2 := by exact_mod_cast (by linarith only [h1] : 2 * (m_j1 : ℝ) ≤ (n_j1.choose 2 : ℝ))
      have hB_ok := hB2_ok n_j1 b (by omega) (by omega)
      omega
    have hmD : m_j + Δ ≤ m_j1 := by
      have h1 : (m_j : ℝ) ≤ p * (n_j.choose 2 : ℝ) := Nat.floor_le (by positivity)
      have h2 : p * (n_j1.choose 2 : ℝ) - 1 < (m_j1 : ℝ) := by linarith only [Nat.lt_floor_add_one (p * (n_j1.choose 2 : ℝ))]
      have h3 : (n_j1.choose 2 : ℝ) = (n_j.choose 2 : ℝ) + (n_j : ℝ) * (b : ℝ) + (b.choose 2 : ℝ) := by
        exact_mod_cast hch_diff_nat
      have hpnb_big : (4 : ℝ) ≤ p * (n_j : ℝ) * (b : ℝ) / 2 := by
        have hp_ge : 4 / LN ≤ p := le_trans (div_le_div_of_nonneg_right (by linarith only [hε]) hLN_pos.le) hp_lo
        have hnj_LN : 10 * LN ≤ (n_j : ℝ) := by
          have h1' : 10 * LN ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
            have := hLN_dom 1 (by omega); simp only [pow_one] at this; linarith only [this, hLN_pos]
          have h2' : (n_j : ℝ) ^ (δ₀ / 8) ≤ (n_j : ℝ) := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnj_ge1 (show δ₀ / 8 ≤ 1 by linarith only [hδ_hi])
          linarith only [h1', hnj_rpow, h2']
        have h40 : 40 ≤ p * (n_j : ℝ) := by
          have hm := mul_le_mul hp_ge hnj_LN (by positivity) hp_pos.le
          have heq : 4 / LN * (10 * LN) = 40 := by field_simp [hLN_pos.ne']; ring
          linarith only [hm, heq]
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
        nlinarith only [h40, hb1]
      have hR : (m_j : ℝ) + (Δ : ℝ) ≤ (m_j1 : ℝ) := by
        have hch_nn : 0 ≤ p * (b.choose 2 : ℝ) := by positivity
        rw [h3] at h2
        linarith only [h1, h2, hΔ_le_half, hpnb_big, hch_nn]
      exact_mod_cast hR
    have hNF : m_j + Δ + F_cap < n_j.choose 2 := by
      have hm_le_half : (m_j : ℝ) ≤ (n_j.choose 2 : ℝ) / 2 := by
        have h1 : (m_j : ℝ) ≤ p * (n_j.choose 2 : ℝ) := Nat.floor_le (by positivity)
        nlinarith only [h1, hp_hi, Nat.cast_nonneg (α := ℝ) (n_j.choose 2)]
      have hnb_small : (n_j : ℝ) * (b : ℝ) ≤ (n_j.choose 2 : ℝ) / 10 := by
        have hb_n : 40 * (b : ℝ) ≤ (n_j : ℝ) := by
          have h1 : (b : ℝ) ≤ (n_j : ℝ) ^ (1 / 12 : ℝ) := by linarith only [hb_rpow12]
          have hsp : (n_j : ℝ) ^ (1 / 12 : ℝ) * (n_j : ℝ) ^ (11 / 12 : ℝ) = (n_j : ℝ) := by rw [← Real.rpow_add hnj_pos]; norm_num
          have h40 : (40 : ℝ) ≤ (n_j : ℝ) ^ (11 / 12 : ℝ) :=
            le_trans (by norm_num) (le_trans hnj100 (Real.rpow_le_rpow_of_exponent_le hnj_ge1 (by norm_num)))
          nlinarith only [h1, hsp, h40, Real.rpow_pos_of_pos hnj_pos (1 / 12 : ℝ)]
        nlinarith only [hb_n, hch_nj_ge, hnj_pos]
      have hΔ_small : (Δ : ℝ) ≤ (n_j.choose 2 : ℝ) / 10 := by
        have hp1 : p * (n_j : ℝ) * (b : ℝ) / 2 ≤ (n_j : ℝ) * (b : ℝ) := by
          have hnn : 0 ≤ (n_j : ℝ) * (b : ℝ) := by positivity
          have hm := mul_le_mul_of_nonneg_right hp_hi hnn
          linarith only [hm, hnn, show p * (n_j : ℝ) * (b : ℝ) = p * ((n_j : ℝ) * (b : ℝ)) by ring]
        linarith only [hΔ_le_half, hp1, hnb_small]
      have hch_ge10 : (10 : ℝ) ≤ (n_j.choose 2 : ℝ) := by
        have : (10000 : ℝ) ≤ (n_j : ℝ) := by exact_mod_cast hnj10k
        nlinarith only [this, hch_nj_ge]
      exact_mod_cast (by dsimp only [F_cap]; push_cast; linarith only [hm_le_half, hΔ_small, hnb_small, hch_ge10] :
        ((m_j + Δ + F_cap : ℕ) : ℝ) < (n_j.choose 2 : ℝ))
    have hD_hyp : (m_j1 : ℝ) * (n_j.choose 2 : ℝ) / (((n_j.choose 2 + n_j * b : ℕ) : ℝ)) + t_dev ≤ ((m_j + Δ : ℕ) : ℝ) := by
      have hm1_le : (m_j1 : ℝ) ≤ p * (((n_j.choose 2 + n_j * b : ℕ) : ℝ) + (b.choose 2 : ℝ)) := by
        have h1 : (m_j1 : ℝ) ≤ p * (n_j1.choose 2 : ℝ) := Nat.floor_le (by positivity)
        have h2 : (n_j1.choose 2 : ℝ) = ((n_j.choose 2 + n_j * b : ℕ) : ℝ) + (b.choose 2 : ℝ) := by exact_mod_cast hch_diff_nat
        rw [h2] at h1; exact h1
      have hden_pos : (0 : ℝ) < ((n_j.choose 2 + n_j * b : ℕ) : ℝ) := by
        have : 0 < n_j.choose 2 := Nat.choose_pos (by omega)
        exact Nat.cast_pos.mpr (by omega)
      have hrat_le1 : (n_j.choose 2 : ℝ) / ((n_j.choose 2 + n_j * b : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hden_pos]; exact_mod_cast Nat.le_add_right _ _
      have hfrac_ub : (m_j1 : ℝ) * (n_j.choose 2 : ℝ) / ((n_j.choose 2 + n_j * b : ℕ) : ℝ)
          ≤ p * (n_j.choose 2 : ℝ) + p * (b : ℝ) ^ 2 := by
        have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm1_le (Nat.cast_nonneg (α := ℝ) (n_j.choose 2))) hden_pos.le
        have h2 : p * (((n_j.choose 2 + n_j * b : ℕ) : ℝ) + (b.choose 2 : ℝ)) * (n_j.choose 2 : ℝ) / ((n_j.choose 2 + n_j * b : ℕ) : ℝ)
            = p * (n_j.choose 2 : ℝ) + p * (b.choose 2 : ℝ) * ((n_j.choose 2 : ℝ) / ((n_j.choose 2 + n_j * b : ℕ) : ℝ)) := by
          field_simp [hden_pos.ne']
        have h3 : p * (b.choose 2 : ℝ) * ((n_j.choose 2 : ℝ) / ((n_j.choose 2 + n_j * b : ℕ) : ℝ)) ≤ p * (b : ℝ) ^ 2 := by
          have hb_ch : (b.choose 2 : ℝ) ≤ (b : ℝ) ^ 2 := by rw [choose_two_cast]; nlinarith only [hb_pos]
          have hm1 := mul_le_mul_of_nonneg_left hrat_le1 (show 0 ≤ p * (b.choose 2 : ℝ) by positivity)
          nlinarith only [hm1, hb_ch, hp_pos]
        linarith only [h1, h2, h3]
      have hpm_lt : p * (n_j.choose 2 : ℝ) ≤ (m_j : ℝ) + 1 := by linarith only [Nat.lt_floor_add_one (p * (n_j.choose 2 : ℝ))]
      have hΔ_ge : t_dev + p * (b : ℝ) ^ 2 + 4 ≤ (Δ : ℝ) := Nat.le_ceil _
      rw [Nat.cast_add m_j Δ]; linarith only [hfrac_ub, hpm_lt, hΔ_ge]
    -- Sandwich `gnmExp n_j1 m_j1 I_b` against `muFn q b n_j1`:
    have hsand_j1 := gnmExp_indepSetCount_sandwich (n := n_j1) (b := b) hp_pos hp_hi (hB2_ok n_j1 b (by omega) (by omega))
    dsimp only at hsand_j1
    have hmu_j1_ge : (m : ℝ) ^ (2 * w_step + δ₀ / 4) ≤ muFn q b n_j1 := le_trans hmu_b_m_ge (muFn_mono (by omega))
    have hμ'_pos : 0 < gnmExp n_j1 m_j1 (fun G => (indepSetCount G b : ℝ)) :=
      lt_of_lt_of_le (by positivity) (le_trans (mul_le_mul_of_nonneg_left hmu_j1_ge (by norm_num)) hsand_j1.1)
    have hstep_main := planting_step_gnm (n := n_j) (a := b) (t := s m + ℓ_N + j) (m := m_j) (m' := m_j1)
      (Δ := Δ) (F_cap := F_cap) (t_dev := t_dev) hm_j1_le hmD hNF (by dsimp only [F_cap]; omega) ht_pos hD_hyp hμ'_pos
    -- Bound all 4 error terms ≤ `β / (4 * r)`!
    -- Error 1: `√(gnmVar n_j1 m_j1 I_b) / (2 * μ') ≤ β / (4 * r)`!
    have herr1 : Real.sqrt (gnmVar n_j1 m_j1 (fun G => (indepSetCount G b : ℝ)))
          / (2 * gnmExp n_j1 m_j1 (fun G => (indepSetCount G b : ℝ))) ≤ β / (4 * (r : ℝ)) := by
      -- First prove `gnmVar n_j1 m_j1 I_b ≤ 2 * μ'` via `gnmVar_indepSetCount_le`:
      have hxnj1_diff : (2 / q) * Real.log ((n_j1 : ℝ) / (C : ℝ)) - (2 / q) * Real.log ((m : ℝ) / (C : ℝ)) ≤ 1 / 20 := by
        have hdiff : (2 / q) * Real.log ((n_j1 : ℝ) / (C : ℝ)) - (2 / q) * Real.log ((m : ℝ) / (C : ℝ))
            = (2 / q) * Real.log ((n_j1 : ℝ) / (m : ℝ)) := by
          rw [← mul_sub, ← Real.log_div (div_pos hnj1_pos hC_pos).ne' (div_pos hm_pos hC_pos).ne', div_div_div_cancel_right₀ hC_pos.ne']
        rw [hdiff]
        have hrat : Real.log ((n_j1 : ℝ) / (m : ℝ)) ≤ ((r * b : ℕ) : ℝ) / (m : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hnj1_pos hm_pos)
          have h2 : (n_j1 : ℝ) / (m : ℝ) - 1 ≤ ((r * b : ℕ) : ℝ) / (m : ℝ) := by
            rw [div_sub_one hm_pos.ne', div_le_div_iff_of_pos_right hm_pos]
            have hle : n_j1 ≤ m + r * b := by have : (j + 1) * b ≤ r * b := Nat.mul_le_mul_right b (by omega); omega
            have hR : (n_j1 : ℝ) ≤ (m : ℝ) + ((r * b : ℕ) : ℝ) := by exact_mod_cast hle
            linarith only [hR]
          linarith only [h1, h2]
        have h1 : ((r * b : ℕ) : ℝ) / (m : ℝ) ≤ 1 / (m : ℝ) ^ (2 / 3 : ℝ) := by
          rw [div_le_div_iff₀ hm_pos (Real.rpow_pos_of_pos hm_pos _), one_mul]
          have hsp : (m : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) = (m : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
          nlinarith only [hrb_le_m13, hsp, Real.rpow_pos_of_pos hm_pos (2 / 3 : ℝ)]
        have hq4 : 2 / q ≤ LN / 2 := by rw [div_le_div_iff₀ hq0 zero_lt_two]; linarith only [hqLN]
        have hm23 : 10 * LN ≤ (m : ℝ) ^ (2 / 3 : ℝ) := by
          have h2 : (m : ℝ) ^ (δ₀ / 8) ≤ (m : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hδ_hi])
          have h3 : 10 * LN ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
            have := hLN_dom 1 (by omega); simp only [pow_one] at this; linarith only [this, hLN_pos]
          linarith only [h3, hm_rpow, h2]
        have hmul := mul_le_mul hq4 (le_trans hrat h1)
          (Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast (show m ≤ n_j1 by omega)))) (by positivity)
        have h2 : (LN / 2) * (1 / (m : ℝ) ^ (2 / 3 : ℝ)) ≤ 1 / 20 := by
          rw [mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hm_pos _) (by norm_num)]; linarith only [hm23]
        linarith only [hmul, h2]
      have hxnj1_le2 : (2 / q) * Real.log ((n_j1 : ℝ) / (C : ℝ)) ≤ 2 := by linarith only [hxnj1_diff, hxm_le101, hδ_hi]
      obtain ⟨_, _, hmu_a_j1, hmu_am1_j1, _, _⟩ := muFn_in_cycle ha12 hq0 hq1 hL0_8 hqL0 (by omega : C ≤ n_j1) hxnj1_le2
      have hvar_j1 : gnmVar n_j1 m_j1 (fun G => (indepSetCount G b : ℝ)) ≤ 2 * gnmExp n_j1 m_j1 (fun G => (indepSetCount G b : ℝ)) := by
        have hm1_pos_nat : 0 < m_j1 := by
          have hch1 : (n_j1 : ℝ) ^ 2 / 4 ≤ (n_j1.choose 2 : ℝ) := by
            rw [choose_two_cast]; have : (4 : ℝ) ≤ (n_j1 : ℝ) := by exact_mod_cast (show 4 ≤ n_j1 by omega)
            nlinarith only [this, hnj1_pos]
          have hpn : 2 ≤ p * (n_j1.choose 2 : ℝ) := by
            have hp_ge : 4 / LN ≤ p := le_trans (div_le_div_of_nonneg_right (by linarith only [hε]) hLN_pos.le) hp_lo
            have h1 : (n_j1 : ℝ) ≥ LN := by
              have h1' : LN ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
                have := hLN_dom 1 (by omega); simp only [pow_one] at this; linarith only [this, hLN_pos]
              have h2' : (n_j : ℝ) ^ (δ₀ / 8) ≤ (n_j : ℝ) := by
                simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnj_ge1 (show δ₀ / 8 ≤ 1 by linarith only [hδ_hi])
              have h3' : (n_j : ℝ) ≤ (n_j1 : ℝ) := by exact_mod_cast (show n_j ≤ n_j1 by omega)
              linarith only [h1', hnj_rpow, h2', h3']
            have h2 : (n_j1 : ℝ) ^ 2 / 4 ≥ 2 * LN := by nlinarith only [h1, hLN]
            have hm := mul_le_mul hp_ge (le_trans h2 hch1) (by positivity) hp_pos.le
            have heq : 4 / LN * (2 * LN) = 8 := by field_simp [hLN_pos.ne']; ring
            linarith only [hm, heq]
          exact Nat.floor_pos.mpr (by linarith only [hpn])
        have hm1_half : 2 * m_j1 ≤ n_j1.choose 2 := by
          have h1 : (m_j1 : ℝ) ≤ (1 / 2 : ℝ) * (n_j1.choose 2 : ℝ) :=
            le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_right hp_hi (Nat.cast_nonneg _))
          exact_mod_cast (by linarith only [h1] : 2 * (m_j1 : ℝ) ≤ (n_j1.choose 2 : ℝ))
        refine gnmVar_indepSetCount_le hnj1_10k hb12 hm1_pos_nat hm1_half ?_ hnj1_100 ?_ ?_ ?_
        · have h1 : (b : ℝ) ≤ LN ^ 2 := hb_le_LN2
          have h2 : LN ^ 2 ≤ (n_j1 : ℝ) ^ (1 / 100 : ℝ) := by
            have h3 : (m : ℝ) ^ (δ₀ / 8) ≤ (n_j1 : ℝ) ^ (1 / 100 : ℝ) :=
              le_trans (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hδ_hi]))
                (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast (show m ≤ n_j1 by omega)) (by positivity))
            have h4 : LN ^ 2 ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
              linarith only [hLN_dom 2 (by omega), sq_nonneg LN]
            linarith only [h4, hm_rpow, h3]
          linarith only [h1, h2]
        · -- `(18 / 10) * log n_j1 ≤ (-log (1 - m_j1 / C(n_j1, 2))) * b`:
          -- Compare `-log(1 - m_j1 / M1)` with `q = -log(1 - p)`: difference is `≤ 2 / M1`!
          have hq_close : q - 2 / (n_j1.choose 2 : ℝ) ≤ -Real.log (1 - (m_j1 : ℝ) / (n_j1.choose 2 : ℝ)) := by
            set M1 := (n_j1.choose 2 : ℝ)
            have hM1_pos : 0 < M1 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
            have hpm : p - 1 / M1 ≤ (m_j1 : ℝ) / M1 := by
              rw [le_div_iff₀ hM1_pos, sub_mul, div_mul_cancel₀ _ hM1_pos.ne']
              linarith only [Nat.lt_floor_add_one (p * M1)]
            have h1m_le : 1 - (m_j1 : ℝ) / M1 ≤ (1 - p) * (1 + 2 / M1) := by
              have h1p_half : (1 / 2 : ℝ) ≤ 1 - p := by linarith only [hp_hi]
              have hnn : 0 ≤ 1 / M1 := by positivity
              nlinarith only [hpm, h1p_half, hnn, show 2 / M1 = 2 * (1 / M1) by ring]
            have h1m_pos : 0 < 1 - (m_j1 : ℝ) / M1 := by
              have : (m_j1 : ℝ) / M1 ≤ 1 / 2 := (div_le_div_iff₀ hM1_pos zero_lt_two).mpr (by
                have h2 : 2 * (m_j1 : ℝ) ≤ M1 := by dsimp only [M1]; exact_mod_cast hm1_half
                linarith only [h2])
              linarith only [this]
            have hlog := Real.log_le_log h1m_pos h1m_le
            rw [Real.log_mul h1p_pos.ne' (by positivity)] at hlog
            have hlog2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / M1 by positivity)
            dsimp only [q]; linarith only [hlog, hlog2]
          have h2bM : 2 * (b : ℝ) / (n_j1.choose 2 : ℝ) ≤ 1 / 100 := by
            have h1 : 200 * (b : ℝ) ≤ (n_j1.choose 2 : ℝ) := by
              have hB := hB2_ok n_j1 b (by omega) (by omega)
              have hch_b : b ≤ b.choose 2 := by
                have h2 : b * 2 ≤ b * (b - 1) := Nat.mul_le_mul_left b (by omega)
                have h3 : 2 * b.choose 2 = b * (b - 1) := by
                  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd]
                omega
              have hR : (200 * b : ℝ) ≤ (n_j1.choose 2 : ℝ) := by exact_mod_cast (show 200 * b ≤ n_j1.choose 2 by nlinarith only [hB, hch_b])
              linarith only [hR]
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by norm_num)]; linarith only [h1]
          have hqa_s := (abs_le.mp hqa_sharp).1
          have hLj1_le : Real.log (n_j1 : ℝ) ≤ L0 + 1 := by
            have h1 : Real.log ((n_j1 : ℝ) / (C : ℝ)) ≤ q := by
              have hm1 := mul_le_mul_of_nonneg_left hxnj1_le2 (show 0 ≤ q / 2 by positivity)
              rw [show q / 2 * ((2 / q) * Real.log ((n_j1 : ℝ) / (C : ℝ))) = Real.log ((n_j1 : ℝ) / (C : ℝ)) by field_simp [hq0.ne']] at hm1
              linarith only [hm1]
            rw [Real.log_div hnj1_pos.ne' hC_pos.ne'] at h1
            have hq_le1 : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
            linarith only [h1, hq_le1]
          have hloga : Real.log (a : ℝ) ≤ 2 * Real.log L0 := by
            have ha_L02 : (a : ℝ) ≤ L0 ^ 2 := by
              have : (25 / 10 : ℝ) * L0 / q ≤ L0 ^ 2 := by rw [div_le_iff₀ hq0]; nlinarith only [hqL0, hL0_pos]
              exact le_trans ha_hi this
            have h := Real.log_le_log (Nat.cast_pos.mpr (by omega)) ha_L02
            rw [Real.log_pow] at h; push_cast at h; exact h
          have hlogL0_sm : Real.log L0 ≤ (1 / 100 : ℝ) * L0 := by
            have h1 := mul_le_mul_of_nonneg_right hlogL0_div hL0_pos.le
            rw [div_mul_cancel₀ _ hL0_pos.ne'] at h1; nlinarith only [h1, hδ_hi, hL0_pos]
          have hq_le1 : q ≤ 1 := le_trans hq1 (by linarith [Real.log_two_lt_d9])
          have hb_ge_am1 : (a : ℝ) - 1 ≤ (b : ℝ) := by
            rcases hphase with ⟨hb_eq, _⟩ | ⟨hb_eq, _⟩
            · subst b; rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
            · subst b; linarith
          have hqb := mul_le_mul_of_nonneg_left hb_ge_am1 hq0.le
          have hqm := mul_le_mul_of_nonneg_right hq_close hb_pos.le
          linarith only [hqm, h2bM, hqa_s, hLj1_le, hloga, hlogL0_sm, hlogL0_div, hδ_hi, hq_le1, hL0_8, hqb,
            show (q - 2 / (n_j1.choose 2 : ℝ)) * (b : ℝ) = q * (b : ℝ) - 2 * (b : ℝ) / (n_j1.choose 2 : ℝ) by ring,
            show q * ((a : ℝ) - 1) = 2 * (q * (a : ℝ) / 2) - q by ring,
            show 2 * Real.log L0 / L0 = 2 * (Real.log L0 / L0) by ring]
        · -- `1 ≤ gnmExp n_j1 m_j1 I_b`:
          have h2le : (2 : ℝ) ≤ (m : ℝ) ^ (2 * w_step + δ₀ / 4) := by
            have h1 : (m : ℝ) ^ (δ₀ / 8) ≤ (m : ℝ) ^ (2 * w_step + δ₀ / 4) :=
              Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hw_ge_74, hδ0])
            have h2 : (2 : ℝ) ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
              have h10 : (1 : ℝ) ≤ LN ^ 10 := one_le_pow₀ (by linarith only [hLN])
              have hnn : 0 ≤ (10 : ℝ) ^ 8 / β ^ 3 := by positivity
              nlinarith only [h10, hnn]
            linarith only [h2, hm_rpow, h1]
          linarith only [hsand_j1.1, hmu_j1_ge, h2le]
        · -- `gnmExp n_j1 m_j1 I_b ≤ n_j1 ^ (16 / 10)`:
          have h15 : 15 * Real.log L0 / L0 ≤ 1 / 100 := by
            linarith only [hlogL0_div, hδ_hi, show 15 * Real.log L0 / L0 = 15 * (Real.log L0 / L0) by ring]
          have hloghi : Real.log (muFn q b n_j1) ≤ (158 / 100 : ℝ) * Real.log (n_j1 : ℝ) := by
            rw [← div_le_iff₀ hLj1_pos]
            rcases hphase with ⟨hb_eq, hxm_lt⟩ | ⟨hb_eq, _⟩
            · subst b
              have h1 := (abs_le.mp hmu_am1_j1).2
              have hxm_half : (2 / q) * Real.log ((m : ℝ) / (C : ℝ)) < 1 / 2 := by
                have : 0 < 2 / (q * LN) := by positivity
                linarith only [hxm_lt, this, hδ0]
              linarith only [h1, h15, hxnj1_diff, hxm_half]
            · subst b
              have h1 := (abs_le.mp hmu_a_j1).2
              linarith only [h1, h15, hxnj1_diff, hxm_le101, hδ_hi]
          have hmu_pos : 0 < muFn q b n_j1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos _) hmu_j1_ge
          have hmu_le : muFn q b n_j1 ≤ (n_j1 : ℝ) ^ (158 / 100 : ℝ) := by
            rw [Real.rpow_def_of_pos hnj1_pos, mul_comm]
            have := Real.exp_le_exp.mpr hloghi; rwa [Real.exp_log hmu_pos] at this
          have h2_le : 2 * (n_j1 : ℝ) ^ (158 / 100 : ℝ) ≤ (n_j1 : ℝ) ^ (16 / 10 : ℝ) := by
            have hsp : (n_j1 : ℝ) ^ (158 / 100 : ℝ) * (n_j1 : ℝ) ^ (2 / 100 : ℝ) = (n_j1 : ℝ) ^ (16 / 10 : ℝ) := by
              rw [← Real.rpow_add hnj1_pos]; norm_num
            have h2 : (2 : ℝ) ≤ (n_j1 : ℝ) ^ (2 / 100 : ℝ) :=
              le_trans (by norm_num) (le_trans hnj1_100 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n_j1 by omega)) (by norm_num)))
            nlinarith only [hsp, h2, Real.rpow_pos_of_pos hnj1_pos (158 / 100 : ℝ)]
          linarith only [hsand_j1.2, hmu_le, h2_le]
      -- From `gnmVar ≤ 2 * μ'` and `μ' ≥ (1/2) * m^{2 w_step + δ₀/4}`:
      have h1 : Real.sqrt (gnmVar n_j1 m_j1 (fun G => (indepSetCount G b : ℝ))) / (2 * gnmExp n_j1 m_j1 (fun G => (indepSetCount G b : ℝ)))
          ≤ 1 / Real.sqrt (2 * gnmExp n_j1 m_j1 (fun G => (indepSetCount G b : ℝ))) := by
        set μ' := gnmExp n_j1 m_j1 (fun G => (indepSetCount G b : ℝ))
        calc Real.sqrt (gnmVar n_j1 m_j1 (fun G => (indepSetCount G b : ℝ))) / (2 * μ')
            ≤ Real.sqrt (2 * μ') / (2 * μ') := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hvar_j1) (by positivity)
          _ = 1 / Real.sqrt (2 * μ') := by rw [div_eq_div_iff (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne', one_mul, Real.mul_self_sqrt (by positivity)]
      have h2μ'_ge : (m : ℝ) ^ (2 * w_step + δ₀ / 4) ≤ 2 * gnmExp n_j1 m_j1 (fun G => (indepSetCount G b : ℝ)) := by
        linarith only [hsand_j1.1, hmu_j1_ge]
      have hsq_ge : (m : ℝ) ^ (w_step + δ₀ / 8) ≤ Real.sqrt (2 * gnmExp n_j1 m_j1 (fun G => (indepSetCount G b : ℝ))) := by
        rw [Real.le_sqrt (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
        have heq : (w_step + δ₀ / 8) * (2 : ℕ) = 2 * w_step + δ₀ / 4 := by push_cast; ring
        rw [heq]; exact h2μ'_ge
      have h4β : 4 * (r : ℝ) / β ≤ (m : ℝ) ^ (w_step + δ₀ / 8) := by
        have h4 : 4 / β ≤ (m : ℝ) ^ (δ₀ / 8) := by
          have h1' : 4 / β ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
            have h10 : (1 : ℝ) ≤ LN ^ 10 := one_le_pow₀ (by linarith only [hLN])
            have hβ_cube : 4 / β ≤ (10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8 := by
              by_cases hβ1 : β ≤ 1
              · have hβ2 : β ^ 2 ≤ β := by nlinarith only [hβ0, hβ1]
                have : β ^ 3 ≤ β := by nlinarith only [hβ2, hβ0, hβ1, show β ^ 3 = β ^ 2 * β by ring]
                have := one_div_le_one_div_of_le (pow_pos hβ0 3) this
                have h4' : 4 / β ≤ 4 / β ^ 3 := by nlinarith only [this, show 4 / β = 4 * (1 / β) by ring, show 4 / β ^ 3 = 4 * (1 / β ^ 3) by ring]
                nlinarith only [h4', show 0 ≤ 1 / β ^ 3 by positivity, show 4 / β ^ 3 = 4 * (1 / β ^ 3) by ring,
                  show (10 : ℝ) ^ 8 / β ^ 3 = (10 : ℝ) ^ 8 * (1 / β ^ 3) by ring]
              · push Not at hβ1
                have : 4 / β ≤ 4 := (div_le_iff₀ hβ0).mpr (by linarith only [hβ1])
                linarith only [this, show 0 ≤ (10 : ℝ) ^ 8 / β ^ 3 by positivity]
            nlinarith only [hβ_cube, h10, show 0 < 4 / β by positivity]
          linarith only [h1', hm_rpow]
        have hsp : (m : ℝ) ^ w_step * (m : ℝ) ^ (δ₀ / 8) = (m : ℝ) ^ (w_step + δ₀ / 8) := (Real.rpow_add hm_pos _ _).symm
        have hm1 := mul_le_mul hr_le h4 (by positivity) (by positivity)
        linarith only [hm1, hsp, show (r : ℝ) * (4 / β) = 4 * (r : ℝ) / β by ring]
      have hdiv2 : 1 / Real.sqrt (2 * gnmExp n_j1 m_j1 (fun G => (indepSetCount G b : ℝ))) ≤ β / (4 * (r : ℝ)) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity), one_mul]
        have hm1 := mul_le_mul_of_nonneg_left (le_trans h4β hsq_ge) hβ0.le
        rwa [show β * (4 * (r : ℝ) / β) = 4 * (r : ℝ) by field_simp [hβ0.ne']] at hm1
      exact le_trans h1 hdiv2
    -- Error 2: hypergeometric tail `≤ β / (4 * r)`!
    have herr2 : ((m_j1 : ℝ) * ((n_j * b : ℕ) : ℝ) / (((n_j.choose 2 + n_j * b : ℕ) : ℝ))) / t_dev ^ 2 ≤ β / (4 * (r : ℝ)) := by
      have hden_pos : (0 : ℝ) < ((n_j.choose 2 + n_j * b : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := Nat.choose_pos (show 2 ≤ n_j by omega); omega)
      have hm1_le : (m_j1 : ℝ) ≤ 2 * p * ((n_j.choose 2 + n_j * b : ℕ) : ℝ) := by
        have h1 : (m_j1 : ℝ) ≤ p * (n_j1.choose 2 : ℝ) := Nat.floor_le (by positivity)
        have h2 : (n_j1.choose 2 : ℝ) ≤ 2 * ((n_j.choose 2 + n_j * b : ℕ) : ℝ) := by
          have hB := hB2_ok n_j b le_rfl (by omega)
          exact_mod_cast (show n_j1.choose 2 ≤ 2 * (n_j.choose 2 + n_j * b) by omega)
        nlinarith only [h1, h2, hp_pos]
      have hnum_le : (m_j1 : ℝ) * ((n_j * b : ℕ) : ℝ) / ((n_j.choose 2 + n_j * b : ℕ) : ℝ) ≤ 2 * p * (n_j : ℝ) * (b : ℝ) := by
        rw [div_le_iff₀ hden_pos]
        have hm := mul_le_mul_of_nonneg_right hm1_le (Nat.cast_nonneg (α := ℝ) (n_j * b))
        rw [Nat.cast_mul] at hm ⊢
        linarith only [hm]
      have h1 := div_le_div_of_nonneg_right hnum_le (sq_nonneg t_dev)
      rw [ht_sq] at h1 ⊢
      have heq : 2 * p * (n_j : ℝ) * (b : ℝ) / (16 * (r : ℝ) * p * (n_j : ℝ) * (b : ℝ) / β) = β / (8 * (r : ℝ)) := by
        field_simp [hp_pos.ne', hnj_pos.ne', hb_pos.ne', hr_pos.ne', hβ0.ne']; ring
      rw [heq] at h1
      have h84 : β / (8 * (r : ℝ)) ≤ β / (4 * (r : ℝ)) :=
        div_le_div_of_nonneg_left hβ0.le (by positivity) (by linarith only [hr_pos])
      exact le_trans h1 h84
    -- Error 3: `gnmExp n_j m_j I_{b+2} ≤ β / (4 * r)`!
    have herr3 : gnmExp n_j m_j (fun G => (indepSetCount G (b + 2) : ℝ)) ≤ β / (4 * (r : ℝ)) := by
      have hsand_b2 := (gnmExp_indepSetCount_sandwich (n := n_j) (b := b + 2) hp_pos hp_hi (hB2_ok n_j (b + 2) le_rfl le_rfl)).2
      have hxnj_diff : (2 / q) * Real.log ((n_j : ℝ) / (C : ℝ)) - (2 / q) * Real.log ((m : ℝ) / (C : ℝ)) ≤ 1 / 20 := by
        have hdiff : (2 / q) * Real.log ((n_j : ℝ) / (C : ℝ)) - (2 / q) * Real.log ((m : ℝ) / (C : ℝ))
            = (2 / q) * Real.log ((n_j : ℝ) / (m : ℝ)) := by
          rw [← mul_sub, ← Real.log_div (div_pos hnj_pos hC_pos).ne' (div_pos hm_pos hC_pos).ne', div_div_div_cancel_right₀ hC_pos.ne']
        rw [hdiff]
        have hrat : Real.log ((n_j : ℝ) / (m : ℝ)) ≤ ((r * b : ℕ) : ℝ) / (m : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hnj_pos hm_pos)
          have h2 : (n_j : ℝ) / (m : ℝ) - 1 ≤ ((r * b : ℕ) : ℝ) / (m : ℝ) := by
            rw [div_sub_one hm_pos.ne', div_le_div_iff_of_pos_right hm_pos]
            have hle : n_j ≤ m + r * b := by have : j * b ≤ r * b := Nat.mul_le_mul_right b (by omega); omega
            have hR : (n_j : ℝ) ≤ (m : ℝ) + ((r * b : ℕ) : ℝ) := by exact_mod_cast hle
            linarith only [hR]
          linarith only [h1, h2]
        have h1 : ((r * b : ℕ) : ℝ) / (m : ℝ) ≤ 1 / (m : ℝ) ^ (2 / 3 : ℝ) := by
          rw [div_le_div_iff₀ hm_pos (Real.rpow_pos_of_pos hm_pos _), one_mul]
          have hsp : (m : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) = (m : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
          nlinarith only [hrb_le_m13, hsp, Real.rpow_pos_of_pos hm_pos (2 / 3 : ℝ)]
        have hq4 : 2 / q ≤ LN / 2 := by rw [div_le_div_iff₀ hq0 zero_lt_two]; linarith only [hqLN]
        have hm23 : 10 * LN ≤ (m : ℝ) ^ (2 / 3 : ℝ) := by
          have h2 : (m : ℝ) ^ (δ₀ / 8) ≤ (m : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hδ_hi])
          have h3 : 10 * LN ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
            have := hLN_dom 1 (by omega); simp only [pow_one] at this; linarith only [this, hLN_pos]
          linarith only [h3, hm_rpow, h2]
        have hmul := mul_le_mul hq4 (le_trans hrat h1)
          (Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast (show m ≤ n_j by omega)))) (by positivity)
        have h2 : (LN / 2) * (1 / (m : ℝ) ^ (2 / 3 : ℝ)) ≤ 1 / 20 := by
          rw [mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hm_pos _) (by norm_num)]; linarith only [hm23]
        linarith only [hmul, h2]
      obtain ⟨_, _, _, _, hmu_ap1, hmu_ap2⟩ := muFn_in_cycle ha12 hq0 hq1 hL0_8 hqL0 (by omega : C ≤ n_j) (by linarith only [hxnj_diff, hxm_le101, hδ_hi])
      have hlog_b2 : Real.log (muFn q (b + 2) n_j) ≤ -(4 / 10 : ℝ) * Real.log (n_j : ℝ) := by
        rw [← div_le_iff₀ hLj_pos]
        have h30 : 30 * Real.log L0 / L0 ≤ 1 / 50 := by
          linarith only [hlogL0_div, hδ_hi, show 30 * Real.log L0 / L0 = 30 * (Real.log L0 / L0) by ring]
        rcases hphase with ⟨hb_eq, hxm_lt⟩ | ⟨hb_eq, _⟩
        · subst b
          rw [show a - 1 + 2 = a + 1 by omega]
          have hxm_half : (2 / q) * Real.log ((m : ℝ) / (C : ℝ)) < 1 / 2 := by
            have : 0 < 2 / (q * LN) := by positivity
            linarith only [hxm_lt, this, hδ0]
          have h15 : 15 * Real.log L0 / L0 ≤ 1 / 50 := by
            linarith only [hlogL0_div, hδ_hi, show 15 * Real.log L0 / L0 = 15 * (Real.log L0 / L0) by ring]
          linarith only [hmu_ap1, hxnj_diff, hxm_half, h15]
        · subst b
          linarith only [hmu_ap2, hxnj_diff, hxm_le101, hδ_hi, h30]
      have hmu_b2_pos : 0 < muFn q (b + 2) n_j := by
        have hb2n : b + 2 ≤ n_j := by
          have : a + 2 ≤ C := by nlinarith only [ha12, h2a2]
          omega
        unfold muFn; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hb2n)) (Real.exp_pos _)
      have hmu_b2_le : muFn q (b + 2) n_j ≤ (n_j : ℝ) ^ (-(4 / 10 : ℝ)) := by
        rw [Real.rpow_def_of_pos hnj_pos, mul_comm]
        have := Real.exp_le_exp.mpr hlog_b2; rwa [Real.exp_log hmu_b2_pos] at this
      have h2_le : 2 * (n_j : ℝ) ^ (-(4 / 10 : ℝ)) ≤ β / (4 * (r : ℝ)) := by
        rw [Real.rpow_neg hnj_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hnj_pos _) (by positivity)]
        have hr_14 : (r : ℝ) ≤ (n_j : ℝ) ^ (1 / 4 : ℝ) :=
          le_trans hr_le (le_trans (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hw_le_qtr, hδ0]))
            (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast (show m ≤ n_j by omega)) (by norm_num)))
        have h8β : 8 / β ≤ (n_j : ℝ) ^ (15 / 100 : ℝ) := by
          have h1 : 8 / β ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
            have h10 : (1 : ℝ) ≤ LN ^ 10 := one_le_pow₀ (by linarith only [hLN])
            have hβ_cube : 8 / β ≤ (10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8 := by
              by_cases hβ1 : β ≤ 1
              · have hβ2 : β ^ 2 ≤ β := by nlinarith only [hβ0, hβ1]
                have : β ^ 3 ≤ β := by nlinarith only [hβ2, hβ0, hβ1, show β ^ 3 = β ^ 2 * β by ring]
                have := one_div_le_one_div_of_le (pow_pos hβ0 3) this
                nlinarith only [this, show 8 / β = 8 * (1 / β) by ring, show (10 : ℝ) ^ 8 / β ^ 3 = (10 : ℝ) ^ 8 * (1 / β ^ 3) by ring, show 0 ≤ 1 / β ^ 3 by positivity]
              · push Not at hβ1
                have : 8 / β ≤ 8 := (div_le_iff₀ hβ0).mpr (by linarith only [hβ1])
                linarith only [this, show 0 ≤ (10 : ℝ) ^ 8 / β ^ 3 by positivity]
            nlinarith only [hβ_cube, h10, show 0 < 8 / β by positivity]
          have h2 : (n_j : ℝ) ^ (δ₀ / 8) ≤ (n_j : ℝ) ^ (15 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnj_ge1 (by linarith only [hδ_hi])
          linarith only [h1, hnj_rpow, h2]
        have hsp : (n_j : ℝ) ^ (1 / 4 : ℝ) * (n_j : ℝ) ^ (15 / 100 : ℝ) = (n_j : ℝ) ^ (4 / 10 : ℝ) := by
          rw [← Real.rpow_add hnj_pos]; norm_num
        have hm1 := mul_le_mul hr_14 h8β (by positivity) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hm1 hβ0.le
        rw [hsp] at hm2
        linarith only [hm2, show β * ((r : ℝ) * (8 / β)) = 2 * (4 * (r : ℝ)) by field_simp [hβ0.ne']; ring]
      linarith only [hsand_b2, hmu_b2_le, h2_le]
    -- Error 4: frozen-coloring penalty `Δ * F_cap / (C(n_j, 2) - m_j - Δ) ≤ β / (4 * r)`!
    have herr4 : (Δ : ℝ) * (F_cap : ℝ) / ((n_j.choose 2 - m_j - Δ : ℕ) : ℝ) ≤ β / (4 * (r : ℝ)) := by
      have hden_ge : (n_j : ℝ) ^ 2 / 12 ≤ ((n_j.choose 2 - m_j - Δ : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : Δ ≤ n_j.choose 2 - m_j), Nat.cast_sub (by omega : m_j ≤ n_j.choose 2)]
        have hm_le_half : (m_j : ℝ) ≤ (n_j.choose 2 : ℝ) / 2 := by
          have h1 : (m_j : ℝ) ≤ p * (n_j.choose 2 : ℝ) := Nat.floor_le (by positivity)
          nlinarith only [h1, hp_hi, Nat.cast_nonneg (α := ℝ) (n_j.choose 2)]
        have hnb_small : (n_j : ℝ) * (b : ℝ) ≤ (n_j.choose 2 : ℝ) / 10 := by
          have hb_n : 40 * (b : ℝ) ≤ (n_j : ℝ) := by
            have h1 : (b : ℝ) ≤ (n_j : ℝ) ^ (1 / 12 : ℝ) := by linarith only [hb_rpow12]
            have hsp : (n_j : ℝ) ^ (1 / 12 : ℝ) * (n_j : ℝ) ^ (11 / 12 : ℝ) = (n_j : ℝ) := by rw [← Real.rpow_add hnj_pos]; norm_num
            have h40 : (40 : ℝ) ≤ (n_j : ℝ) ^ (11 / 12 : ℝ) :=
              le_trans (by norm_num) (le_trans hnj100 (Real.rpow_le_rpow_of_exponent_le hnj_ge1 (by norm_num)))
            nlinarith only [h1, hsp, h40, Real.rpow_pos_of_pos hnj_pos (1 / 12 : ℝ)]
          nlinarith only [hb_n, hch_nj_ge, hnj_pos]
        have hΔ_small : (Δ : ℝ) ≤ (n_j.choose 2 : ℝ) / 10 := by
          have hp1 : p * (n_j : ℝ) * (b : ℝ) / 2 ≤ (n_j : ℝ) * (b : ℝ) := by
            have hnn : 0 ≤ (n_j : ℝ) * (b : ℝ) := by positivity
            have hm := mul_le_mul_of_nonneg_right hp_hi hnn
            linarith only [hm, hnn, show p * (n_j : ℝ) * (b : ℝ) = p * ((n_j : ℝ) * (b : ℝ)) by ring]
          linarith only [hΔ_le_half, hp1, hnb_small]
        linarith only [hm_le_half, hΔ_small, hch_nj_ge]
      have hΔ_ub : (Δ : ℝ) ≤ 5 * (n_j : ℝ) ^ (5 / 8 : ℝ) * (b : ℝ) / Real.sqrt β := by
        have hcl : (Δ : ℝ) < t_dev + p * (b : ℝ) ^ 2 + 5 := by
          have := Nat.ceil_lt_add_one (show 0 ≤ t_dev + p * (b : ℝ) ^ 2 + 4 by positivity); linarith only [this]
        have ht_ub : t_dev ≤ 4 * (n_j : ℝ) ^ (5 / 8 : ℝ) * (b : ℝ) / Real.sqrt β := by
          rw [show t_dev = Real.sqrt (16 * (r : ℝ) * p * (n_j : ℝ) * (b : ℝ) / β) from rfl,
              Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt hβ0.le]
          refine div_le_div_of_nonneg_right ?_ hβ0.le
          have hr_14 : (r : ℝ) ≤ (n_j : ℝ) ^ (1 / 4 : ℝ) :=
            le_trans hr_le (le_trans (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hw_le_qtr, hδ0]))
              (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast (show m ≤ n_j by omega)) (by norm_num)))
          have hsp : ((n_j : ℝ) ^ (5 / 8 : ℝ)) ^ 2 = (n_j : ℝ) ^ (1 / 4 : ℝ) * (n_j : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnj_pos.le, ← Real.rpow_add_one hnj_pos.ne']; norm_num
          have hb_le_b2 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith only [hb_pos, show (1 : ℝ) ≤ (b : ℝ) by exact_mod_cast (show 1 ≤ b by omega)]
          have hp1 : p ≤ 1 := by linarith only [hp_hi]
          have h1 : (r : ℝ) * p * (n_j : ℝ) * (b : ℝ) ≤ (n_j : ℝ) ^ (1 / 4 : ℝ) * (n_j : ℝ) * (b : ℝ) ^ 2 := by
            have h1' : (r : ℝ) * p ≤ (n_j : ℝ) ^ (1 / 4 : ℝ) := le_trans (mul_le_of_le_one_right hr_pos.le hp1) hr_14
            have h2' := mul_le_mul h1' hb_le_b2 hb_pos.le (by positivity)
            have h3' := mul_le_mul_of_nonneg_right h2' hnj_pos.le
            linarith only [h3', show (r : ℝ) * p * (b : ℝ) * (n_j : ℝ) = (r : ℝ) * p * (n_j : ℝ) * (b : ℝ) by ring,
              show (n_j : ℝ) ^ (1 / 4 : ℝ) * (b : ℝ) ^ 2 * (n_j : ℝ) = (n_j : ℝ) ^ (1 / 4 : ℝ) * (n_j : ℝ) * (b : ℝ) ^ 2 by ring]
          have heq : (4 * (n_j : ℝ) ^ (5 / 8 : ℝ) * (b : ℝ)) ^ 2 = 16 * ((n_j : ℝ) ^ (5 / 8 : ℝ)) ^ 2 * (b : ℝ) ^ 2 := by ring
          rw [heq, hsp]; linarith only [h1]
        have hb2_ub : p * (b : ℝ) ^ 2 + 5 ≤ (n_j : ℝ) ^ (5 / 8 : ℝ) * (b : ℝ) / Real.sqrt β := by
          have hsqβ_le : Real.sqrt β ≤ 1 := by rw [Real.sqrt_le_one]; linarith only [_hβ_half]
          have h1 : (n_j : ℝ) ^ (5 / 8 : ℝ) * (b : ℝ) ≤ (n_j : ℝ) ^ (5 / 8 : ℝ) * (b : ℝ) / Real.sqrt β :=
            le_div_iff₀ (Real.sqrt_pos.mpr hβ0) |>.mpr (mul_le_of_le_one_right (by positivity) hsqβ_le)
          have hb_le : (b : ℝ) + 5 ≤ (n_j : ℝ) ^ (5 / 8 : ℝ) := by
            have h2 : (b : ℝ) + 5 ≤ 2 * (n_j : ℝ) ^ (1 / 12 : ℝ) := by
              have : (5 : ℝ) ≤ (n_j : ℝ) ^ (1 / 12 : ℝ) := le_trans (by norm_num) (le_trans hnj100 (Real.rpow_le_rpow_of_exponent_le hnj_ge1 (by norm_num)))
              linarith only [hb_rpow12, this]
            have hsp : (n_j : ℝ) ^ (1 / 12 : ℝ) * (n_j : ℝ) ^ (13 / 24 : ℝ) = (n_j : ℝ) ^ (5 / 8 : ℝ) := by rw [← Real.rpow_add hnj_pos]; norm_num
            have h2' : (2 : ℝ) ≤ (n_j : ℝ) ^ (13 / 24 : ℝ) := le_trans (by norm_num) (le_trans hnj100 (Real.rpow_le_rpow_of_exponent_le hnj_ge1 (by norm_num)))
            nlinarith only [h2, hsp, h2', Real.rpow_pos_of_pos hnj_pos (1 / 12 : ℝ)]
          have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
          have hpb : p * (b : ℝ) ^ 2 + 5 ≤ ((b : ℝ) + 5) * (b : ℝ) := by nlinarith only [hp_hi, hb1, hb_pos]
          nlinarith only [hpb, hb_le, h1, hb_pos]
        linarith only [hcl, ht_ub, hb2_ub,
          show 4 * (n_j : ℝ) ^ (5 / 8 : ℝ) * (b : ℝ) / Real.sqrt β + (n_j : ℝ) ^ (5 / 8 : ℝ) * (b : ℝ) / Real.sqrt β
            = 5 * (n_j : ℝ) ^ (5 / 8 : ℝ) * (b : ℝ) / Real.sqrt β by ring]
      have hnum_le : (Δ : ℝ) * (F_cap : ℝ) ≤ 5 * (n_j : ℝ) ^ (13 / 8 : ℝ) * (b : ℝ) ^ 2 / Real.sqrt β := by
        have hF : (F_cap : ℝ) = (n_j : ℝ) * (b : ℝ) := by dsimp only [F_cap]; push_cast; ring
        rw [hF]
        have hm1 := mul_le_mul_of_nonneg_right hΔ_ub (show 0 ≤ (n_j : ℝ) * (b : ℝ) by positivity)
        have hsp : (n_j : ℝ) ^ (5 / 8 : ℝ) * (n_j : ℝ) = (n_j : ℝ) ^ (13 / 8 : ℝ) := by rw [← Real.rpow_add_one hnj_pos.ne']; norm_num
        have heq : 5 * (n_j : ℝ) ^ (5 / 8 : ℝ) * (b : ℝ) / Real.sqrt β * ((n_j : ℝ) * (b : ℝ))
            = 5 * ((n_j : ℝ) ^ (5 / 8 : ℝ) * (n_j : ℝ)) * (b : ℝ) ^ 2 / Real.sqrt β := by ring
        rw [heq, hsp] at hm1; exact hm1
      have hfrac : (Δ : ℝ) * (F_cap : ℝ) / ((n_j.choose 2 - m_j - Δ : ℕ) : ℝ)
          ≤ 60 * (b : ℝ) ^ 2 / (Real.sqrt β * (n_j : ℝ) ^ (3 / 8 : ℝ)) := by
        have h1 := le_trans (div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg _))
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
        have hsp : (n_j : ℝ) ^ (13 / 8 : ℝ) * (n_j : ℝ) ^ (3 / 8 : ℝ) = (n_j : ℝ) ^ 2 := by
          rw [← Real.rpow_add hnj_pos, ← Real.rpow_natCast]; norm_num
        have heq : 5 * (n_j : ℝ) ^ (13 / 8 : ℝ) * (b : ℝ) ^ 2 / Real.sqrt β / ((n_j : ℝ) ^ 2 / 12)
            = 60 * (b : ℝ) ^ 2 / (Real.sqrt β * (n_j : ℝ) ^ (3 / 8 : ℝ)) := by
          rw [← hsp]; field_simp [(Real.sqrt_pos.mpr hβ0).ne', (Real.rpow_pos_of_pos hnj_pos (13 / 8 : ℝ)).ne', (Real.rpow_pos_of_pos hnj_pos (3 / 8 : ℝ)).ne']; ring
        rwa [heq] at h1
      refine le_trans hfrac ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      -- Need `240 * r * b^2 ≤ β * √β * n_j^{3/8}` (since `r ≤ n_j^{1/4}`, `b^2 / (β^{3/2}) ≤ n_j^{1/8}`)!
      have hr_14 : (r : ℝ) ≤ (n_j : ℝ) ^ (1 / 4 : ℝ) :=
        le_trans hr_le (le_trans (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hw_le_qtr, hδ0]))
          (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast (show m ≤ n_j by omega)) (by norm_num)))
      have h240 : 240 * (b : ℝ) ^ 2 / (β * Real.sqrt β) ≤ (n_j : ℝ) ^ (1 / 8 : ℝ) := by
        have hβ3 : β ^ 3 ≤ β * Real.sqrt β := by
          have h1 : β ^ 2 ≤ Real.sqrt β := by
            have hβ1 : β ≤ 1 := by linarith only [_hβ_half]
            have hβ2 : β ^ 2 ≤ β := by nlinarith only [hβ0, hβ1]
            rw [Real.le_sqrt (by positivity) hβ0.le]
            nlinarith only [hβ2, hβ0, hβ1, sq_nonneg β]
          nlinarith only [h1, hβ0]
        have h1 : 240 * (b : ℝ) ^ 2 / (β * Real.sqrt β) ≤ 240 * LN ^ 4 / β ^ 3 := by
          have hb4 : (b : ℝ) ^ 2 ≤ LN ^ 4 := by
            have := pow_le_pow_left₀ hb_pos.le hb_le_LN2 2; linarith only [this, show (LN ^ 2) ^ 2 = LN ^ 4 by ring]
          exact le_trans (div_le_div_of_nonneg_right (by linarith only [hb4]) (by positivity))
            (div_le_div_of_nonneg_left (by positivity) (pow_pos hβ0 3) hβ3)
        have h2 : 240 * LN ^ 4 / β ^ 3 ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
          have hpow : LN ^ 4 ≤ LN ^ 10 := pow_le_pow_right₀ (by linarith only [hLN]) (by omega)
          have h1' : 240 / β ^ 3 ≤ (10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8 := by
            have : 0 ≤ 1 / β ^ 3 := by positivity
            nlinarith only [this, show 240 / β ^ 3 = 240 * (1 / β ^ 3) by ring,
              show (10 : ℝ) ^ 8 / β ^ 3 = (10 : ℝ) ^ 8 * (1 / β ^ 3) by ring]
          have hm := mul_le_mul h1' hpow (by positivity) (by positivity)
          linarith only [hm, show 240 / β ^ 3 * LN ^ 4 = 240 * LN ^ 4 / β ^ 3 by ring]
        have h3 : (n_j : ℝ) ^ (δ₀ / 8) ≤ (n_j : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnj_ge1 (by linarith only [hδ_hi])
        linarith only [h1, h2, hnj_rpow, h3]
      have hsp : (n_j : ℝ) ^ (1 / 4 : ℝ) * (n_j : ℝ) ^ (1 / 8 : ℝ) = (n_j : ℝ) ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_add hnj_pos]; norm_num
      have hm1 := mul_le_mul hr_14 h240 (by positivity) (by positivity)
      rw [hsp] at hm1
      have hm2 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ β * Real.sqrt β by positivity)
      linarith only [hm2,
        show β * Real.sqrt β * ((r : ℝ) * (240 * (b : ℝ) ^ 2 / (β * Real.sqrt β))) = 60 * (b : ℝ) ^ 2 * (4 * (r : ℝ)) by
          field_simp [hβ0.ne', (Real.sqrt_pos.mpr hβ0).ne']; ring,
        show β * Real.sqrt β * (n_j : ℝ) ^ (3 / 8 : ℝ) = β * (Real.sqrt β * (n_j : ℝ) ^ (3 / 8 : ℝ)) by ring]
    -- Sum the 4 error bounds `≤ β / r`!
    rw [show s m + ℓ_N + (j + 1) = s m + ℓ_N + j + 1 by omega]
    dsimp only [n_j1] at herr1 ⊢
    linarith only [hstep_main, herr1, herr2, herr3, herr4,
      show β / (4 * (r : ℝ)) + β / (4 * (r : ℝ)) + β / (4 * (r : ℝ)) + β / (4 * (r : ℝ)) = β / (r : ℝ) by ring]
  -- Invoke `telescoping_cycle_contradiction`!
  refine telescoping_cycle_contradiction (N := N) (q := q) (δ₀ := δ₀) (w_step := w_step) (s := s) (ℓ := fun _ => ℓ_N)
    hq0 hq1 hδ0 hδ_hi hLN hLN_δ hN_rpow8 hqLN hκ_ge rfl ?_ ?_ ?_
    (fun a m ha12 h1 h2 h3 h4 h5 => hstep_gnm a m (a - 1) ha12 h1 h2 h3 h4 (Or.inl ⟨rfl, h5⟩))
    (fun a m ha12 h1 h2 h3 h4 h5 => hstep_gnm a m a ha12 h1 h2 h3 h4 (Or.inr ⟨rfl, h5⟩))
  · -- `hs_le_n`:
    intro m hm_lo hm_hi
    have hprob := hs_spec m hm_lo hm_hi
    by_contra hgt; push Not at hgt
    have h0 : gnmProb m ⌊p * (m.choose 2 : ℝ)⌋₊ (fun G => (s m : ℕ∞) ≤ G.chromaticNumber ∧ G.chromaticNumber ≤ ((s m + ℓ_N : ℕ) : ℕ∞)) = 0 := by
      unfold gnmProb
      refine div_eq_zero_iff.mpr (Or.inl ?_)
      rw [Nat.cast_eq_zero, Finset.card_eq_zero]
      ext G
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h _
      have hnat : s m ≤ m := by exact_mod_cast le_trans h (chromaticNumber_le_card G)
      omega
    linarith only [hprob, h0, hβ0]
  · -- `hℓ_le`:
    intro m hm_lo hm_hi
    obtain ⟨_, _, _, _, hm10k, hm_rpow⟩ := hLm_bounds m hm_lo hm_hi
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have h1 : (ℓ_N : ℝ) ≤ (N : ℝ) ^ (w_step - δ₀) :=
      le_trans (Nat.floor_le (by positivity)) (Real.rpow_le_rpow_of_exponent_le hN_ge1 he0_le)
    have hN_le : (N : ℝ) ≤ (m : ℝ) * LN ^ 7 := (div_le_iff₀ (pow_pos hLN_pos 7)).mp hm_lo
    have h2 : (N : ℝ) ^ (w_step - δ₀) ≤ (m : ℝ) ^ (w_step - δ₀) * LN ^ 2 := by
      calc (N : ℝ) ^ (w_step - δ₀)
          ≤ ((m : ℝ) * LN ^ 7) ^ (w_step - δ₀) := Real.rpow_le_rpow hN_pos.le hN_le (by linarith only [hw_ge_74, hδ0])
        _ = (m : ℝ) ^ (w_step - δ₀) * (LN ^ 7) ^ (w_step - δ₀) := Real.mul_rpow hm_pos.le (by positivity)
        _ ≤ (m : ℝ) ^ (w_step - δ₀) * LN ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hm_pos.le _)
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLN_pos.le]
            calc LN ^ ((7 : ℝ) * (w_step - δ₀)) ≤ LN ^ ((2 : ℕ) : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith only [hLN]) (by push_cast; linarith only [hw_le_qtr, hδ0])
              _ = LN ^ 2 := Real.rpow_natCast LN 2
    have hLN2_le : LN ^ 2 ≤ (m : ℝ) ^ (δ₀ / 4) := by
      have h3 : (m : ℝ) ^ (δ₀ / 8) ≤ (m : ℝ) ^ (δ₀ / 4) := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hδ0])
      have h4 : LN ^ 2 ≤ ((10 : ℝ) ^ 8 / β ^ 3 + (10 : ℝ) ^ 8) * LN ^ 10 := by
        linarith only [hLN_dom 2 (by omega), sq_nonneg LN]
      linarith only [h4, hm_rpow, h3]
    have hsp : (m : ℝ) ^ (w_step - δ₀) * (m : ℝ) ^ (δ₀ / 4) = (m : ℝ) ^ (w_step - 3 * δ₀ / 4) := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    exact le_trans h1 (le_trans h2 (by rw [← hsp]; exact mul_le_mul_of_nonneg_left hLN2_le (Real.rpow_nonneg hm_pos.le _)))
  · -- `hT_lb`:
    intro m hm_lo hm_hi
    obtain ⟨hL8, hLN2, hqL, _, hm10k, _⟩ := hLm_bounds m hm_lo hm_hi
    have hlb := T_lower_bound_gnm (N := N) (n := m) (p := p) hp_pos.le hp_hi hm_hi hL8 hLN2 hqL
    dsimp only at hlb
    have hprob := le_trans (hs_spec m hm_lo hm_hi) (gnmProb_mono m _ fun _ h => h.2)
    have hlt_floor : ⌊T_curve N q (m : ℝ) - 1⌋₊ < s m + ℓ_N := by
      by_contra hle; push Not at hle
      have hmono : gnmProb m ⌊p * (m.choose 2 : ℝ)⌋₊ (fun G => G.chromaticNumber ≤ ((s m + ℓ_N : ℕ) : ℕ∞)) ≤
          gnmProb m ⌊p * (m.choose 2 : ℝ)⌋₊ (fun G => G.chromaticNumber ≤ (⌊T_curve N q (m : ℝ) - 1⌋₊ : ℕ∞)) :=
        gnmProb_mono m ⌊p * (m.choose 2 : ℝ)⌋₊ (fun G hG => le_trans hG (by exact_mod_cast hle))
      have h1m : 1 / (m : ℝ) < 1 / 2 + β := by
        have hmR : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10k
        have h1 : 1 / (m : ℝ) ≤ 1 / 10000 := one_div_le_one_div_of_le (by norm_num) hmR
        linarith only [h1, hβ0]
      linarith only [hprob, hmono, hlb, h1m]
    have hfl := Nat.lt_floor_add_one (T_curve N q (m : ℝ) - 1)
    have hltR : (⌊T_curve N q (m : ℝ) - 1⌋₊ : ℝ) < (s m : ℝ) + (ℓ_N : ℝ) := by exact_mod_cast hlt_floor
    linarith only [hfl, hltR]

/-- Public alias for `main_thm_1_9_ii_anticonc_gnm` (`139A` Theorem B + Wave 140A B8 in `G(n, ⌊p C(n, 2)⌋)`). -/
theorem chi_anticonc_no_second_moment_gnm
    {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) (hβ_half : β < 1 / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ p : ℝ, (4 + ε) / Real.log (N : ℝ) ≤ p → p ≤ 1 / 2 →
        ∃ n : ℕ,
          (N : ℝ) / (Real.log (N : ℝ)) ^ 7 ≤ (n : ℝ) ∧ n ≤ N ∧
          ∀ s : ℕ,
            gnmProb n ⌊p * (n.choose 2 : ℝ)⌋₊ (fun G =>
              (s : ℕ∞) ≤ G.chromaticNumber ∧
              G.chromaticNumber ≤ ((s + ⌊(n : ℝ) ^ (1 / 4 - 1 / ((-Real.log (1 - p)) * Real.log (N : ℝ)) - ε)⌋₊ : ℕ) : ℕ∞))
            < 1 / 2 + β :=
  main_thm_1_9_ii_anticonc_gnm hε hβ0 hβ_half

end ChiGnpE2E




