module

public import ChiGnpE2E.V3CorrDefs
public import ChiGnpE2E.V3TwoLayerNearSum
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!
# Near Pairs at Bounded `H` (`V3CorrNear`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves the counting part of Lemma 15.4 of Paper 13 v4 (`seamNear`): for a fixed partition `σ` into
`l` classes, the sum of `e^{-q |E(τ) ∖ E(σ)|}` over the unordered partitions `τ` near `σ` is at most
`e^{30 s}`, `s = n / l`, for `q ≤ 1 / 6`.

Off-diagonal cells with at least `7` vertices are *marked*. Marked cells are paid for by a factor
`k^{-0.29}` per vertex. The remaining weight is a product over columns, which are *light*
(`e + c ≤ 0.1 s`), *intermediate*, or *heavy* (`e + c > 0.999 s` with few marked vertices). Jensen's
inequality for the class sizes of `τ`, followed by `x log (M / x) ≤ M / e`, removes the coupling
between the heavy columns, so the sum over all column data factorises.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Scalar margins -/

/-- `log 10 ≥ 2.302`. -/
theorem near_log_ten : (2302 / 1000 : ℝ) ≤ Real.log 10 := by
  have h2 := Real.log_two_gt_d9
  have h : (93 : ℝ) * Real.log 2 ≤ 28 * Real.log 10 := by
    have h1 : Real.log ((2 : ℝ) ^ 93) ≤ Real.log ((10 : ℝ) ^ 28) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    exact_mod_cast h1
  linarith

/-- `log 5 ≤ 1.618`. -/
theorem near_log_five : Real.log 5 ≤ (1618 / 1000 : ℝ) := by
  have h2 := Real.log_two_lt_d9
  have h : (3 : ℝ) * Real.log 5 ≤ 7 * Real.log 2 := by
    have h1 : Real.log ((5 : ℝ) ^ 3) ≤ Real.log ((2 : ℝ) ^ 7) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    exact_mod_cast h1
  linarith

/-- **Intermediate columns.** For `0.1 < γ = ξ + ζ ≤ 1 + θ`, and `max(ζ, η) ≥ 0.001` if
`γ > 0.999`, the exponent `ξ (1 - γ) + 0.018 (ζ + η)` is at least `0.000018 - θ (1 + θ)`. With
`θ = 0` this is the constant `0.000018` of the paper; `θ` allows for the classes that are slightly
larger than `s`. -/
theorem near_mid_margin {ξ ζ η θ : ℝ} (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ) (hη : 0 ≤ η) (hθ : 0 ≤ θ)
    (hlo : 1 / 10 < ξ + ζ) (hhi : ξ + ζ ≤ 1 + θ)
    (h : ξ + ζ ≤ 999 / 1000 ∨ 1 / 1000 ≤ ζ ∨ 1 / 1000 ≤ η) :
    18 / 1000000 - θ * (1 + θ) ≤ ξ * (1 - (ξ + ζ)) + 18 / 1000 * (ζ + η) := by
  by_cases hγ : ξ + ζ ≤ 999 / 1000
  · nlinarith [mul_nonneg hξ (by linarith : 0 ≤ 999 / 1000 - (ξ + ζ)), mul_nonneg hθ hθ]
  · have h' : 1 / 1000 ≤ ζ ∨ 1 / 1000 ≤ η := h.resolve_left hγ
    have h1 : 1 / 1000 ≤ ζ + η := by rcases h' with h' | h' <;> linarith
    have h2 : -(θ * (1 + θ)) ≤ ξ * (1 - (ξ + ζ)) := by
      have h3 : ξ ≤ 1 + θ := by linarith
      nlinarith [mul_nonneg hξ (by linarith : 0 ≤ 1 + θ - (ξ + ζ)), mul_nonneg hθ (by linarith : 0 ≤ 1 + θ - ξ)]
    linarith

/-- **Heavy columns, constants of the paper:** `1.59 + 0.085 + 0.126 log 5 - 0.871 log 10 < -0.12`,
valid when the classes of both partitions have size `(1 - o(1)) s`. -/
theorem near_heavy_margin_paper :
    (1.59 : ℝ) + 0.085 + 0.126 * Real.log 5 - 0.871 * Real.log 10 < -0.12 := by
  have h1 := near_log_ten
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have h4 : (3 : ℝ) * Real.log 5 ≤ 7 * Real.log 2 := by
    have h1 : Real.log ((5 : ℝ) ^ 3) ≤ Real.log ((2 : ℝ) ^ 7) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    exact_mod_cast h1
  norm_num
  linarith

/-- **Heavy columns, as used below:** the fixed partition only has classes of size `≥ 0.99 s`, which
replaces `0.997` by `0.987`. The cost `0.085` of choosing the columns is not yet included. -/
theorem near_heavy_margin {X : ℝ} (hX : Real.log 10 ≤ X) :
    (159 / 100 : ℝ) + 126 / 1000 * Real.log 5 - 861 / 1000 * X ≤ -(18 / 100) := by
  have h1 := near_log_ten
  have h2 := near_log_five
  linarith

/-- `M! ≤ e M^{M+1} e^{-M}` for `M ≥ 1`. -/
theorem near_factorial_le {M : ℕ} (hM : 1 ≤ M) :
    (M.factorial : ℝ) * Real.exp M ≤ Real.exp 1 * (M : ℝ) ^ (M + 1) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have hMp : (0 : ℝ) < M := by exact_mod_cast hM
    have hkey : Real.exp 1 * (M : ℝ) ^ (M + 1) ≤ ((M : ℝ) + 1) ^ (M + 1) := by
      have h1 : 1 ≤ ((M : ℝ) + 1) * Real.log (((M : ℝ) + 1) / M) := by
        have h2 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < ((M : ℝ) + 1) / M)
        rw [inv_div] at h2
        have h3 : 1 - (M : ℝ) / (M + 1) = 1 / (M + 1) := by field_simp; ring
        rw [h3, div_le_iff₀ (by positivity)] at h2
        linarith
      have h4 : Real.exp 1 ≤ (((M : ℝ) + 1) / M) ^ (M + 1) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < ((M : ℝ) + 1) / M), ← Real.exp_natCast_mul]
        exact Real.exp_le_exp.mpr (by push_cast; exact h1)
      rw [div_pow, le_div_iff₀ (by positivity)] at h4
      exact h4
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.exp_add]
    calc ((M : ℝ) + 1) * M.factorial * (Real.exp M * Real.exp 1)
        = ((M : ℝ) + 1) * Real.exp 1 * (M.factorial * Real.exp M) := by ring
      _ ≤ ((M : ℝ) + 1) * Real.exp 1 * (Real.exp 1 * (M : ℝ) ^ (M + 1)) := by gcongr
      _ ≤ ((M : ℝ) + 1) * Real.exp 1 * ((M : ℝ) + 1) ^ (M + 1) := by gcongr
      _ = Real.exp 1 * ((M : ℝ) + 1) ^ (M + 1 + 1) := by ring

/-- `C(N, w) ≤ exp(0.01 N + 5 w)`. -/
theorem near_choose_le (N w : ℕ) :
    (N.choose w : ℝ) ≤ Real.exp (1 / 100 * N + 5 * w) := by
  have h1 : (N.choose w : ℝ) * (1 / 100) ^ w ≤ (1 / 100 + 1) ^ N := by
    by_cases hw : w ≤ N
    · rw [add_pow]
      have h := Finset.single_le_sum (f := fun m => (1 / 100 : ℝ) ^ m * 1 ^ (N - m) * (N.choose m : ℝ))
        (fun m _ => by positivity) (Finset.mem_range.mpr (by omega : w < N + 1))
      simpa [mul_comm] using h
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp only [Nat.cast_zero, zero_mul]; positivity
  have h2 : (1 / 100 + 1 : ℝ) ^ N ≤ Real.exp (1 / 100 * N) := by
    rw [mul_comm, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) N
  have h3 : (100 : ℝ) ^ w ≤ Real.exp (5 * w) := by
    rw [mul_comm, Real.exp_natCast_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ w
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h4 : (1 / 100 : ℝ) ^ w * 100 ^ w = 1 := by rw [← mul_pow]; norm_num
  calc (N.choose w : ℝ) = (N.choose w : ℝ) * (1 / 100) ^ w * 100 ^ w := by rw [mul_assoc, h4, mul_one]
    _ ≤ Real.exp (1 / 100 * N) * Real.exp (5 * w) := by
        refine mul_le_mul (h1.trans h2) h3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (1 / 100 * N + 5 * w) := (Real.exp_add _ _).symm

/-! ### Part 2: The energy of a column -/

/-- Diagonal, unmarked and marked entries of a column add up to its class size. -/
theorem near_col_sum {n l r₁ : ℕ} (σ τ : Fin n → Fin l) (j : Fin l) :
    overlapMatrix σ τ j j + lightIn r₁ σ τ j + matColSum (medMat r₁ σ τ) j
      = (colorClassFinset τ j).card := by
  have htot : ∑ i : Fin l, overlapMatrix σ τ i j = (colorClassFinset τ j).card := by
    have hs : ∀ i : Fin l, overlapMatrix σ τ i j = overlapMatrix τ σ j i := fun i => by
      unfold overlapMatrix; congr 1; ext w; simp [and_comm]
    simp_rw [hs]; exact sum_overlapMatrix_col τ σ j
  rw [← htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  unfold lightIn matColSum medMat
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add, add_assoc]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i ≠ j := (Finset.mem_erase.mp hi).1
  by_cases hlt : overlapMatrix σ τ i j < r₁
  · have hge : ¬ (r₁ ≤ overlapMatrix σ τ i j) := by omega
    simp [hlt, hge]
  · have hge : r₁ ≤ overlapMatrix σ τ i j := by omega
    simp [hlt, hne, hge]

/-- **New pairs in a column** (181), with marking threshold `7`:
`C(v, 2) - ∑ C(m_i, 2) ≥ (v - (e + c) / 2 - 3) e + (v / 2 - a / 3) c`. -/
theorem near_col_energy {n l a : ℕ} (σ τ : Fin n → Fin l)
    (hopt : ∀ i j : Fin l,
      overlapMatrix σ τ i j + overlapMatrix σ τ j i
        ≤ overlapMatrix σ τ i i + overlapMatrix σ τ j j)
    (hσa : ∀ i : Fin l, (colorClassFinset σ i).card ≤ a)
    (hτa : ∀ j : Fin l, (colorClassFinset τ j).card ≤ a) (j : Fin l) :
    (((colorClassFinset τ j).card : ℝ)
        - ((lightIn 7 σ τ j : ℝ) + (matColSum (medMat 7 σ τ) j : ℝ)) / 2 - 3) * (lightIn 7 σ τ j : ℝ)
      + (((colorClassFinset τ j).card : ℝ) / 2 - (a : ℝ) / 3) * (matColSum (medMat 7 σ τ) j : ℝ)
      ≤ ((colorClassFinset τ j).card.choose 2 : ℝ)
          - ∑ i : Fin l, ((overlapMatrix σ τ i j).choose 2 : ℝ) := by
  have hcol := near_col_sum (r₁ := 7) σ τ j
  have htot : ∑ i : Fin l, (overlapMatrix σ τ i j : ℝ) = ((colorClassFinset τ j).card : ℝ) := by
    have hs : ∀ i : Fin l, overlapMatrix σ τ i j = overlapMatrix τ σ j i := fun i => by
      unfold overlapMatrix; congr 1; ext w; simp [and_comm]
    have h : ∑ i : Fin l, overlapMatrix σ τ i j = (colorClassFinset τ j).card := by
      simp_rw [hs]; exact sum_overlapMatrix_col τ σ j
    exact_mod_cast h
  have hsq : ∑ i ∈ Finset.univ.erase j, (overlapMatrix σ τ i j : ℝ) ^ 2
      ≤ 6 * (lightIn 7 σ τ j : ℝ) + (2 * (a : ℝ) / 3) * (matColSum (medMat 7 σ τ) j : ℝ) := by
    have hc : (matColSum (medMat 7 σ τ) j : ℝ) = ∑ i ∈ Finset.univ.erase j,
        ((if i ≠ j ∧ 7 ≤ overlapMatrix σ τ i j then overlapMatrix σ τ i j else 0 : ℕ) : ℝ) := by
      unfold matColSum medMat
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp
    have he : (lightIn 7 σ τ j : ℝ) = ∑ i ∈ Finset.univ.erase j,
        ((if overlapMatrix σ τ i j < 7 then overlapMatrix σ τ i j else 0 : ℕ) : ℝ) := by
      unfold lightIn; rw [Nat.cast_sum]
    rw [hc, he, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    have hm0 : (0 : ℝ) ≤ (overlapMatrix σ τ i j : ℝ) := Nat.cast_nonneg _
    by_cases hlt : overlapMatrix σ τ i j < 7
    · have hge : ¬ (7 ≤ overlapMatrix σ τ i j) := by omega
      have h6 : (overlapMatrix σ τ i j : ℝ) ≤ 6 := by exact_mod_cast (by omega : overlapMatrix σ τ i j ≤ 6)
      simp only [hlt, hge, and_false, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero]
      nlinarith only [hm0, h6]
    · have hge : 7 ≤ overlapMatrix σ τ i j := by omega
      have h3 := overlapMatrix_optimal_three_m_le σ τ hopt hne
      have h1 := hσa i
      have h2 := hτa j
      have h3r : 3 * (overlapMatrix σ τ i j : ℝ) ≤ 2 * (a : ℝ) := by
        exact_mod_cast (by omega : 3 * overlapMatrix σ τ i j ≤ 2 * a)
      simp only [hlt, hne, hge, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Nat.cast_zero,
        mul_zero, zero_add]
      nlinarith only [hm0, h3r]
  have hsum2 : ∑ i : Fin l, ((overlapMatrix σ τ i j).choose 2 : ℝ)
      = ((overlapMatrix σ τ j j : ℝ) ^ 2 + (∑ i ∈ Finset.univ.erase j, (overlapMatrix σ τ i j : ℝ) ^ 2)
          - ((colorClassFinset τ j).card : ℝ)) / 2 := by
    rw [← htot]
    simp_rw [choose_two_cast]
    rw [Finset.add_sum_erase _ (fun i => (overlapMatrix σ τ i j : ℝ) ^ 2) (Finset.mem_univ j),
      ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum2, choose_two_cast]
  have hcolR : (overlapMatrix σ τ j j : ℝ) = ((colorClassFinset τ j).card : ℝ)
      - (lightIn 7 σ τ j : ℝ) - (matColSum (medMat 7 σ τ) j : ℝ) := by
    have : (overlapMatrix σ τ j j : ℝ) + (lightIn 7 σ τ j : ℝ) + (matColSum (medMat 7 σ τ) j : ℝ)
        = ((colorClassFinset τ j).card : ℝ) := by exact_mod_cast hcol
    linarith
  have hd0 : (0 : ℝ) ≤ (overlapMatrix σ τ j j : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ (matColSum (medMat 7 σ τ) j : ℝ) := Nat.cast_nonneg _
  rw [hcolR] at hd0 ⊢
  nlinarith only [hsq, mul_nonneg hd0 hc0]

/-! ### Part 3: The marked matrix -/

/-- **Choice of the marked cells:** with `k^{-0.29}` per marked vertex and marks of size at least
`7`, all choices sum to at most `2`; here `7 · 0.29 > 2`. -/
theorem near_marked_sum_le {l A₀ : ℕ} (hlog : (10 : ℝ) ^ 12 ≤ Real.log l)
    (hAl : (A₀ : ℝ) ≤ Real.exp (Real.log l / 1000)) (u : Fin l → ℕ) (hu : ∀ i, u i ≤ A₀) :
    ∑ H ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin l =>
        (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 7 ≤ m),
      ∏ i : Fin l, ∏ j : Fin l,
        ((u i).choose (H i j) : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.log l * (H i j : ℝ)) ≤ 2 := by
  have hl0 : (0 : ℝ) < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; norm_num at hlog
    · exact_mod_cast h
  have hswap : ∑ H ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin l =>
        (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 7 ≤ m),
      ∏ i : Fin l, ∏ j : Fin l,
        ((u i).choose (H i j) : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.log l * (H i j : ℝ))
      = ∏ i : Fin l, ∏ _j : Fin l, ∑ m ∈ (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 7 ≤ m),
          ((u i).choose m : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.log l * (m : ℝ)) := by
    rw [Finset.sum_prod_piFinset (g := fun (i : Fin l) (row : Fin l → ℕ) => ∏ j : Fin l,
      ((u i).choose (row j) : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.log l * (row j : ℝ)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact Finset.sum_prod_piFinset _ (g := fun (_ : Fin l) (m : ℕ) =>
      ((u i).choose m : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.log l * (m : ℝ)))
  rw [hswap]
  set x : ℝ := Real.exp (-(289 / 1000) * Real.log l) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hxh : x ≤ 1 / 2 := by
    have h1 : x ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith [Real.add_one_le_exp (2 : ℝ)]
    linarith
  have hinner : ∀ i : Fin l, ∑ m ∈ (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 7 ≤ m),
      ((u i).choose m : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.log l * (m : ℝ))
        ≤ Real.exp (2 * x ^ 7) := by
    intro i
    have hterm : ∀ m ∈ (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 7 ≤ m),
        ((u i).choose m : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.log l * (m : ℝ)) ≤ x ^ m := by
      intro m _
      have hch : ((u i).choose m : ℝ) ≤ (A₀ : ℝ) ^ m := by
        have h1 : ((u i).choose m : ℝ) ≤ ((u i : ℕ) : ℝ) ^ m := by
          exact_mod_cast Nat.choose_le_pow (u i) m
        exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hu i) m)
      have he : Real.exp (-(29 / 100 : ℝ) * Real.log l * (m : ℝ))
          = Real.exp (-(29 / 100 : ℝ) * Real.log l) ^ m := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [he]
      calc _ ≤ (A₀ : ℝ) ^ m * Real.exp (-(29 / 100 : ℝ) * Real.log l) ^ m := by gcongr
        _ = ((A₀ : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.log l)) ^ m := (mul_pow _ _ _).symm
        _ ≤ x ^ m := by
            refine pow_le_pow_left₀ (by positivity) ?_ m
            calc _ ≤ Real.exp (Real.log l / 1000) * Real.exp (-(29 / 100 : ℝ) * Real.log l) := by gcongr
              _ = x := by rw [hx, ← Real.exp_add]; congr 1; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    have hsub : (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 7 ≤ m)
        ⊆ insert 0 (Finset.Ico 7 (A₀ + 8)) := by
      intro m hm
      have h := Finset.mem_filter.mp hm
      have h1 := Finset.mem_range.mp h.1
      rcases h.2 with h2 | h2
      · exact Finset.mem_insert.mpr (Or.inl h2)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_Ico.mpr ⟨h2, by omega⟩))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    rw [Finset.sum_insert (by simp), pow_zero]
    have hgeo : ∑ m ∈ Finset.Ico 7 (A₀ + 8), x ^ m ≤ 2 * x ^ 7 := by
      have h := geom_sum_Ico_le_of_lt_one (m := 7) (n := A₀ + 8) hx0.le (by linarith : x < 1)
      refine h.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_pos hx0 7]
    linarith [Real.add_one_le_exp (2 * x ^ 7)]
  calc ∏ i : Fin l, ∏ _j : Fin l, ∑ m ∈ (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 7 ≤ m),
          ((u i).choose m : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.log l * (m : ℝ))
      ≤ ∏ _i : Fin l, ∏ _j : Fin l, Real.exp (2 * x ^ 7) := by
        refine Finset.prod_le_prod₀
          (fun i _ => Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun m _ => by positivity)
          fun i _ => ?_
        exact Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun m _ => by positivity)
          fun j _ => hinner i
    _ = Real.exp ((l : ℝ) ^ 2 * (2 * x ^ 7)) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; ring
    _ ≤ Real.exp (1 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hl2 : (l : ℝ) ^ 2 = Real.exp (2 * Real.log l) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hl0]; norm_cast
        have hx7 : x ^ 7 = Real.exp (-(2023 / 1000) * Real.log l) := by
          rw [hx, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
        have h1 : (l : ℝ) ^ 2 * x ^ 7 ≤ 1 / 4 := by
          rw [hl2, hx7, ← Real.exp_add]
          have h2 : Real.exp (2 * Real.log l + -(2023 / 1000) * Real.log l) ≤ Real.exp (-3) :=
            Real.exp_le_exp.mpr (by linarith)
          have h3 : Real.exp (-3 : ℝ) ≤ 1 / 4 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
            linarith [Real.add_one_le_exp (3 : ℝ)]
          linarith
        linarith
    _ ≤ 2 := by
        have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
        linarith

/-! ### Part 4: Bounds for one column -/

/-- Numerical facts about `λ = log l`, `q`, `s = n / l` and the bound `A₀` on the class sizes. -/
structure NearNum (lam q s A : ℝ) : Prop where
  hlam : (10 : ℝ) ^ 12 ≤ lam
  hq0 : 0 < q
  hq1 : q ≤ 1 / 6
  hqs1 : 2 * lam - 1 / 1000 ≤ q * s
  hqs2 : q * s ≤ 2 * lam + 1 / 1000
  hs : 1199 / 100 * lam ≤ s
  hsl : Real.log s ≤ lam / 500
  hA : A ≤ (1 + 1 / 10 ^ 6) * s
  hAl : A ≤ Real.exp (lam / 1000)

theorem NearNum.s0 {lam q s A : ℝ} (h : NearNum lam q s A) : 0 < s := by
  have := h.hlam; have := h.hs; linarith

/-- The factor (182) of a column with class sizes `u`, `v`, marked totals `hh` (out), `c` (in) and
unmarked totals `d` (out), `e` (in); `y = M / n`. -/
noncomputable def colW (lam q s y : ℝ) (u hh d c e v : ℕ) : ℝ :=
  ((u - hh).choose d : ℝ) * y ^ d * ((Real.exp (6 / 100 + lam) * s) ^ e / (e.factorial : ℝ))
    * Real.exp (-(q * (((v : ℝ) - ((e : ℝ) + c) / 2 - 3) * e)) - 18 / 1000 * lam * ((c : ℝ) + hh))

theorem colW_nonneg {lam q s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) (u hh d c e v : ℕ) :
    0 ≤ colW lam q s y u hh d c e v := by
  unfold colW; positivity

/-- Light columns without outgoing vertices. -/
theorem colW_light_zero {lam q s y A : ℝ} (N : NearNum lam q s A) {u c e v : ℕ}
    (hv : v = u + c + e) :
    colW lam q s y u 0 0 c e v
      ≤ (2 * s * Real.exp (q * max (s - u) 0) * Real.exp (-lam)) ^ e / (e.factorial : ℝ) := by
  have hs := N.s0
  have hlam : 0 < lam := by have := N.hlam; linarith
  unfold colW
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
  have h1 : Real.exp (-(q * (((v : ℝ) - ((e : ℝ) + c) / 2 - 3) * e))
      - 18 / 1000 * lam * ((c : ℝ) + (0 : ℕ))) ≤ Real.exp (-(q * (u - 3))) ^ e := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have hvR : (v : ℝ) = u + c + e := by exact_mod_cast hv
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    have h2 : (u : ℝ) - 3 ≤ (v : ℝ) - ((e : ℝ) + c) / 2 - 3 := by rw [hvR]; linarith
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 he) N.hq0.le
    have h4 : 0 ≤ 18 / 1000 * lam * ((c : ℝ) + (0 : ℕ)) := by positivity
    nlinarith only [h3, h4]
  calc _ ≤ (Real.exp (6 / 100 + lam) * s) ^ e / (e.factorial : ℝ) * Real.exp (-(q * (u - 3))) ^ e := by
        gcongr
    _ = (Real.exp (6 / 100 + lam) * s * Real.exp (-(q * (u - 3)))) ^ e / (e.factorial : ℝ) := by
        rw [mul_pow (Real.exp (6 / 100 + lam) * s)]; ring
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ e) (by positivity)
        have h5 : Real.exp (6 / 100 + lam) * Real.exp (-(q * (u - 3)))
            ≤ 2 * (Real.exp (q * max (s - u) 0) * Real.exp (-lam)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          have h6 : Real.exp (561 / 1000 : ℝ) ≤ 2 := by
            have h := Real.log_two_gt_d9
            rw [← Real.le_log_iff_exp_le (by norm_num)]; linarith
          have h7 : 6 / 100 + lam + -(q * (u - 3)) ≤ 561 / 1000 + (q * max (s - u) 0 + -lam) := by
            have h8 := mul_le_mul_of_nonneg_left (le_max_left (s - u) 0) N.hq0.le
            have h9 := N.hqs1
            have h10 := N.hq1
            nlinarith only [h8, h9, h10]
          calc _ ≤ Real.exp (561 / 1000 + (q * max (s - u) 0 + -lam)) := Real.exp_le_exp.mpr h7
            _ = Real.exp (561 / 1000) * Real.exp (q * max (s - u) 0 + -lam) := Real.exp_add _ _
            _ ≤ _ := by gcongr
        nlinarith only [mul_le_mul_of_nonneg_left h5 hs.le]

/-- Light columns in general: the bracket of (182) is at most `k^{-0.89}`. -/
theorem colW_light {lam q s y A : ℝ} (N : NearNum lam q s A) (hy : 0 ≤ y) {u hh d c e v : ℕ}
    (hv : (1 - 1 / 10 ^ 6) * s ≤ v) (hec : (e : ℝ) + c ≤ 1 / 10 * s) :
    colW lam q s y u hh d c e v
      ≤ ((u - hh).choose d : ℝ) * y ^ d
        * (Real.exp (-(89 / 100) * lam) ^ e / (e.factorial : ℝ)) := by
  have hs := N.s0
  have hlam := N.hlam
  unfold colW
  have h1 : Real.exp (-(q * (((v : ℝ) - ((e : ℝ) + c) / 2 - 3) * e))
      - 18 / 1000 * lam * ((c : ℝ) + hh)) ≤ Real.exp (-(949999 / 1000000 * (2 * lam - 1 / 1000) - 1 / 2)) ^ e := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    have h2 : 949999 / 1000000 * s - 3 ≤ (v : ℝ) - ((e : ℝ) + c) / 2 - 3 := by linarith
    have h3 : 949999 / 1000000 * (2 * lam - 1 / 1000) - 1 / 2
        ≤ q * ((v : ℝ) - ((e : ℝ) + c) / 2 - 3) := by
      have h4 := mul_le_mul_of_nonneg_left h2 N.hq0.le
      have h5 := N.hqs1; have h6 := N.hq1
      nlinarith only [h4, h5, h6]
    have h7 := mul_le_mul_of_nonneg_right h3 he
    have h8 : 0 ≤ 18 / 1000 * lam * ((c : ℝ) + hh) := by
      have : 0 ≤ lam := by linarith
      positivity
    nlinarith only [h7, h8]
  calc _ ≤ ((u - hh).choose d : ℝ) * y ^ d * ((Real.exp (6 / 100 + lam) * s) ^ e / (e.factorial : ℝ))
          * Real.exp (-(949999 / 1000000 * (2 * lam - 1 / 1000) - 1 / 2)) ^ e := by gcongr
    _ = ((u - hh).choose d : ℝ) * y ^ d * ((Real.exp (6 / 100 + lam) * s
          * Real.exp (-(949999 / 1000000 * (2 * lam - 1 / 1000) - 1 / 2))) ^ e / (e.factorial : ℝ)) := by
        rw [mul_pow (Real.exp (6 / 100 + lam) * s)]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) ?_ e) (by positivity)) (by positivity)
        have h9 : s ≤ Real.exp (lam / 500) := (Real.log_le_iff_le_exp hs).mp N.hsl
        calc _ ≤ Real.exp (6 / 100 + lam) * Real.exp (lam / 500)
              * Real.exp (-(949999 / 1000000 * (2 * lam - 1 / 1000) - 1 / 2)) := by gcongr
          _ = Real.exp (6 / 100 + lam + lam / 500
              + -(949999 / 1000000 * (2 * lam - 1 / 1000) - 1 / 2)) := by
              rw [← Real.exp_add, ← Real.exp_add]
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- `(e^{0.06 + λ} s)^e / e! ≤ exp(e (0.06 + λ) + s)`. -/
theorem near_pow_div_le {lam s : ℝ} (hs : 0 < s) (e : ℕ) :
    (Real.exp (6 / 100 + lam) * s) ^ e / (e.factorial : ℝ)
      ≤ Real.exp (e * (6 / 100 + lam) + s) := by
  rw [mul_pow, ← Real.exp_natCast_mul, mul_div_assoc, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp s hs.le e) (Real.exp_pos _).le

/-- Intermediate columns. -/
theorem colW_mid {lam q s y A : ℝ} (N : NearNum lam q s A) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    {u hh d c e v : ℕ} (hu : (u : ℝ) ≤ A) (hv : (1 - 1 / 10 ^ 6) * s ≤ v) (hvA : (v : ℝ) ≤ A)
    (hecv : e + c ≤ v) (hec : 1 / 10 * s < (e : ℝ) + c)
    (hnot : (e : ℝ) + c ≤ 999 / 1000 * s ∨ 1 / 1000 * s ≤ c ∨ 1 / 1000 * s ≤ hh) :
    colW lam q s y u hh d c e v ≤ Real.exp (-(1 / 100000) * (s * lam)) := by
  have hs := N.s0
  have hlam := N.hlam
  have hA := N.hA
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hhn : (0 : ℝ) ≤ hh := Nat.cast_nonneg _
  have hecvR : (e : ℝ) + c ≤ v := by exact_mod_cast hecv
  have h1 : ((u - hh).choose d : ℝ) ≤ Real.exp (7 / 10 * (u : ℝ)) := by
    refine (v3TwoLayerNear_choose_le_exp_07 (u - hh) d).trans (Real.exp_le_exp.mpr ?_)
    have : ((u - hh : ℕ) : ℝ) ≤ u := by exact_mod_cast Nat.sub_le u hh
    linarith
  have h2 : y ^ d ≤ 1 := pow_le_one₀ hy hy1
  have hm := near_mid_margin (ξ := e / s) (ζ := c / s) (η := hh / s) (θ := 1 / 10 ^ 6)
    (by positivity) (by positivity) (by positivity) (by norm_num)
    (by rw [← add_div, lt_div_iff₀ hs]; linarith)
    (by rw [← add_div, div_le_iff₀ hs]; linarith)
    (by rw [← add_div, div_le_iff₀ hs, le_div_iff₀ hs, le_div_iff₀ hs]; exact hnot)
  have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ s * lam)
  have hid : s * lam * (e / s * (1 - (e / s + c / s)) + 18 / 1000 * (c / s + hh / s))
      = e * lam * (1 - ((e : ℝ) + c) / s) + 18 / 1000 * lam * (c + hh) := by
    field_simp
  rw [hid] at hm2
  have hq : (e : ℝ) * ((1 - 1 / 10 ^ 6) * (2 * lam - 1 / 1000)
        - ((e : ℝ) + c) / s * (lam + 1 / 2000) - 1 / 2)
      ≤ q * (((v : ℝ) - ((e : ℝ) + c) / 2 - 3) * e) := by
    have h3 : (1 - 1 / 10 ^ 6) * (2 * lam - 1 / 1000) ≤ q * v := by
      have h4 := mul_le_mul_of_nonneg_left hv N.hq0.le
      have h5 := N.hqs1
      nlinarith only [h4, h5]
    have h6 : q * (((e : ℝ) + c) / 2) ≤ ((e : ℝ) + c) / s * (lam + 1 / 2000) := by
      have h7 := mul_le_mul_of_nonneg_left N.hqs2 (by positivity : 0 ≤ ((e : ℝ) + c) / s / 2)
      have h8 : ((e : ℝ) + c) / s / 2 * (q * s) = q * (((e : ℝ) + c) / 2) := by field_simp
      rw [h8] at h7; linarith
    have h9 := N.hq1
    have h10 : (1 - 1 / 10 ^ 6) * (2 * lam - 1 / 1000)
        - ((e : ℝ) + c) / s * (lam + 1 / 2000) - 1 / 2 ≤ q * ((v : ℝ) - ((e : ℝ) + c) / 2 - 3) := by
      linarith only [h3, h6, h9]
    calc _ ≤ (e : ℝ) * (q * ((v : ℝ) - ((e : ℝ) + c) / 2 - 3)) := mul_le_mul_of_nonneg_left h10 he
      _ = _ := by ring
  unfold colW
  calc _ ≤ Real.exp (7 / 10 * (u : ℝ)) * 1 * Real.exp (e * (6 / 100 + lam) + s)
        * Real.exp (-(q * (((v : ℝ) - ((e : ℝ) + c) / 2 - 3) * e)) - 18 / 1000 * lam * ((c : ℝ) + hh)) := by
        have := near_pow_div_le (lam := lam) hs e
        gcongr
    _ = Real.exp (7 / 10 * (u : ℝ) + (e * (6 / 100 + lam) + s)
        + (-(q * (((v : ℝ) - ((e : ℝ) + c) / 2 - 3) * e)) - 18 / 1000 * lam * ((c : ℝ) + hh))) := by
        rw [mul_one, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have hγ : ((e : ℝ) + c) / s ≤ 2 := by rw [div_le_iff₀ hs]; linarith
        have heA : (e : ℝ) ≤ (1 + 1 / 10 ^ 6) * s := by linarith
        have h11 : (e : ℝ) * (((e : ℝ) + c) / s * (1 / 2000)) ≤ e * (1 / 1000) :=
          mul_le_mul_of_nonneg_left (by linarith) he
        have h12 : (e : ℝ) * (2 / 10 ^ 6 * lam) ≤ (1 + 1 / 10 ^ 6) * s * (2 / 10 ^ 6 * lam) :=
          mul_le_mul_of_nonneg_right heA (by positivity)
        have h13 : (10 : ℝ) ^ 12 * s ≤ lam * s := mul_le_mul_of_nonneg_right hlam hs.le
        have hid2 : (e : ℝ) * ((1 - 1 / 10 ^ 6) * (2 * lam - 1 / 1000)
            - ((e : ℝ) + c) / s * (lam + 1 / 2000) - 1 / 2)
            = e * lam * (1 - ((e : ℝ) + c) / s) + e * lam - e * (2 / 10 ^ 6 * lam)
              - (1 - 1 / 10 ^ 6) * (1 / 1000) * e - e * (((e : ℝ) + c) / s * (1 / 2000)) - e / 2 := by
          ring
        rw [hid2] at hq
        linarith only [hq, hm2, h11, h12, h13, heA, hu, hA, hs, he]

/-- Heavy columns; the last term is removed by Jensen's inequality. -/
theorem colW_heavy {lam q s y A : ℝ} (N : NearNum lam q s A) (hy : 0 < y) (hy1 : y ≤ 1)
    {u hh d c e v : ℕ} (hu : 99 / 100 * s ≤ (u : ℝ)) (huA : (u : ℝ) ≤ A)
    (hvA : (v : ℝ) ≤ A) (hecv : e + c ≤ v)
    (hbal : v + hh + d = u + c + e) (hec : 999 / 1000 * s < (e : ℝ) + c)
    (hc : (c : ℝ) < 1 / 1000 * s) (hhs : (hh : ℝ) < 1 / 1000 * s) :
    colW lam q s y u hh d c e v
      ≤ Real.exp (s * (159 / 100 - 987 / 1000 * Real.log (1 / y))
          + 501 / 1000 * s * (q * max (s - v) 0)) := by
  have hs := N.s0
  have hlam := N.hlam
  have hA := N.hA
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) ≤ hh := Nat.cast_nonneg _
  have hecvR : (e : ℝ) + c ≤ v := by exact_mod_cast hecv
  have hbalR : (v : ℝ) + hh + d = u + c + e := by exact_mod_cast hbal
  have hdle : d ≤ u - hh := by omega
  have hNR : ((u - hh : ℕ) : ℝ) ≤ u := by exact_mod_cast Nat.sub_le u hh
  have hwR : ((u - hh - d : ℕ) : ℝ) = (v : ℝ) - e - c := by
    have h : u - hh - d + e + c = v := by omega
    have h' : ((u - hh - d : ℕ) : ℝ) + e + c = v := by exact_mod_cast h
    linarith
  have h1 : ((u - hh).choose d : ℝ) ≤ Real.exp (25 / 1000 * s) := by
    rw [← Nat.choose_symm hdle]
    refine (near_choose_le _ _).trans (Real.exp_le_exp.mpr ?_)
    rw [hwR]
    linarith
  have hd : 987 / 1000 * s ≤ (d : ℝ) := by linarith
  have hly : 0 ≤ Real.log (1 / y) := Real.log_nonneg (by rw [le_div_iff₀ hy]; linarith)
  have h2 : y ^ d ≤ Real.exp (-(987 / 1000 * s * Real.log (1 / y))) := by
    have h3 : y ^ d = Real.exp (-(d * Real.log (1 / y))) := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_natCast_mul, Real.exp_log hy]
    rw [h3]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hd hly))
  unfold colW
  calc _ ≤ Real.exp (25 / 1000 * s) * Real.exp (-(987 / 1000 * s * Real.log (1 / y)))
        * Real.exp (e * (6 / 100 + lam) + s)
        * Real.exp (-(q * (((v : ℝ) - ((e : ℝ) + c) / 2 - 3) * e)) - 18 / 1000 * lam * ((c : ℝ) + hh)) := by
        have := near_pow_div_le (lam := lam) hs e
        gcongr
    _ = Real.exp (25 / 1000 * s + -(987 / 1000 * s * Real.log (1 / y))
        + (e * (6 / 100 + lam) + s)
        + (-(q * (((v : ℝ) - ((e : ℝ) + c) / 2 - 3) * e)) - 18 / 1000 * lam * ((c : ℝ) + hh))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have hx0 : 0 ≤ max (s - (v : ℝ)) 0 := le_max_right _ _
        have hx1 : s - (v : ℝ) ≤ max (s - (v : ℝ)) 0 := le_max_left _ _
        set X := max (s - (v : ℝ)) 0
        have heA : (e : ℝ) ≤ (1 + 1 / 10 ^ 6) * s := by linarith
        have h4 : q * (((v : ℝ) / 2 - 3) * e) ≤ q * (((v : ℝ) - ((e : ℝ) + c) / 2 - 3) * e) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) he) N.hq0.le
        have h5 : (e : ℝ) * (lam - 1 / 2000) - e / 2 * (q * X) - e / 2 ≤ q * (((v : ℝ) / 2 - 3) * e) := by
          have h6 : lam - 1 / 2000 - q * X / 2 - 1 / 2 ≤ q * ((v : ℝ) / 2 - 3) := by
            have h7 := mul_le_mul_of_nonneg_left hx1 N.hq0.le
            have h8 := N.hqs1; have h9 := N.hq1
            nlinarith only [h7, h8, h9]
          have h10 := mul_le_mul_of_nonneg_left h6 he
          nlinarith only [h10]
        have h11 : (e : ℝ) / 2 * (q * X) ≤ 501 / 1000 * s * (q * X) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg N.hq0.le hx0)
        have h12 : 0 ≤ 18 / 1000 * lam * ((c : ℝ) + hh) := by positivity
        linarith only [h4, h5, h11, h12, heA, hs, he]

/-! ### Part 5: Jensen's inequality for the heavy columns -/

/-- Jensen's inequality on a set `J` of columns, from the moment bound (152). -/
theorem near_jensen {l : ℕ} (hl : 0 < l) (x : Fin l → ℝ)
    (hmom : ∑ j : Fin l, Real.exp (4 * x j) ≤ 5 * l) (J : Finset (Fin l)) (hJ : J.Nonempty) :
    ∑ j ∈ J, x j ≤ (J.card : ℝ) / 4 * Real.log (5 * l / J.card) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hr : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hJ
  have h1 : ∑ j ∈ J, Real.exp (4 * x j) ≤ 5 * l :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      fun _ _ _ => (Real.exp_pos _).le).trans hmom
  have h2 : Real.exp ((∑ j ∈ J, 4 * x j) / J.card) ≤ (∑ j ∈ J, Real.exp (4 * x j)) / J.card := by
    have h := convexOn_exp.map_sum_le (t := J) (w := fun _ => 1 / (J.card : ℝ))
      (p := fun j => 4 * x j) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum, one_div] at h
    simpa only [div_eq_inv_mul, Finset.mul_sum] using h
  have h3 := h2.trans (div_le_div_of_nonneg_right h1 hr.le)
  have h4 := (Real.le_log_iff_exp_le (by positivity)).mpr h3
  rw [← Finset.mul_sum, div_le_iff₀ hr] at h4
  linarith

/-- `r s log(5 l / r) ≤ r s log(1 / y) + r s log 5 + M / e` for `M = y l s`. -/
theorem near_decouple {r s l y M : ℝ} (hr : 0 < r) (hs : 0 < s) (hl : 0 < l) (hy : 0 < y)
    (hM : M = y * (l * s)) :
    r * s * Real.log (5 * l / r) ≤ r * s * Real.log (1 / y) + r * s * Real.log 5 + M * Real.exp (-1) := by
  have hM0 : 0 < M := by rw [hM]; positivity
  have hid : 5 * l / r = 1 / y * 5 * (M / (r * s)) := by rw [hM]; field_simp
  have hz : 0 < M / (r * s) := by positivity
  have h1 : Real.log (M / (r * s)) ≤ M / (r * s) * Real.exp (-1) := by
    have h2 := Real.add_one_le_exp (Real.log (M / (r * s)) - 1)
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hz] at h2
    linarith
  rw [hid, Real.log_mul (by positivity) hz.ne', Real.log_mul (by positivity) (by norm_num)]
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ r * s)
  have h4 : r * s * (M / (r * s) * Real.exp (-1)) = M * Real.exp (-1) := by field_simp
  rw [h4] at h3
  linarith

/-- **All heavy columns together** cost at most `exp(-0.18 s)` each, up to one factor `e^{0.047 M}`. -/
theorem near_heavy_total {l : ℕ} (hl : 0 < l) {q s y M : ℝ} (hs : 0 < s) (hy : 0 < y)
    (hy1 : y ≤ 1 / 10) (hM : M = y * ((l : ℝ) * s)) (x : Fin l → ℝ)
    (hmom : ∑ j : Fin l, Real.exp (4 * (q * x j)) ≤ 5 * l) (J : Finset (Fin l)) :
    ∏ j ∈ J, Real.exp (s * (159 / 100 - 987 / 1000 * Real.log (1 / y)) + 501 / 1000 * s * (q * x j))
      ≤ Real.exp (47 / 1000 * M) * ∏ _j ∈ J, Real.exp (-(18 / 100) * s) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hM0 : 0 < M := by rw [hM]; positivity
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp only [Finset.prod_empty, mul_one]
    exact Real.one_le_exp (by positivity)
  have hr : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hJ
  rw [← Real.exp_sum, Finset.prod_const, ← Real.exp_natCast_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hS : ∑ j ∈ J, 501 / 1000 * s * (q * x j) = 501 / 1000 * s * ∑ j ∈ J, q * x j :=
    (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_add_distrib, hS, Finset.sum_const, nsmul_eq_mul]
  have h1 := near_jensen hl (fun j => q * x j) hmom J hJ
  have h2 := near_decouple hr hs hl0 hy hM
  have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 501 / 1000 * s)
  have hX : Real.log 10 ≤ Real.log (1 / y) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hy]; linarith)
  have h3 := near_heavy_margin hX
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (J.card : ℝ) * s)
  have h5 : Real.exp (-1) ≤ 37 / 100 := by
    have := Real.exp_neg_one_lt_d9; linarith
  have h6 : M * Real.exp (-1) ≤ M * (37 / 100) := mul_le_mul_of_nonneg_left h5 hM0.le
  have h7 : 0 ≤ Real.log (5 * (l : ℝ) / J.card) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hr]
    have : (J.card : ℝ) ≤ l := by
      exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin l)
    linarith
  have h8 : 0 ≤ (J.card : ℝ) * s * Real.log (5 * (l : ℝ) / J.card) := by positivity
  generalize Real.log (5 * (l : ℝ) / J.card) = LG at *
  generalize Real.log (1 / y) = X at *
  generalize ∑ j ∈ J, q * x j = S at *
  linarith only [h1', h2, h4, h6, h8, hM0]

/-! ### Part 6: Summation over the data of one column -/

/-- The bound for a light column, split according to whether vertices leave the class. -/
noncomputable def lightG (B ε y : ℝ) (u hh d e : ℕ) : ℝ :=
  if d = 0 ∧ hh = 0 then B ^ e / (e.factorial : ℝ)
  else ((u - hh).choose d : ℝ) * y ^ d * (ε ^ e / (e.factorial : ℝ))

theorem lightG_nonneg {B ε y : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hy : 0 ≤ y) (u hh d e : ℕ) :
    0 ≤ lightG B ε y u hh d e := by
  unfold lightG; split_ifs <;> positivity

theorem near_binom_sum_le {y : ℝ} (hy : 0 ≤ y) (N A : ℕ) :
    ∑ d ∈ Finset.range (A + 1), (N.choose d : ℝ) * y ^ d ≤ (1 + y) ^ N := by
  have h1 : (1 + y) ^ N = ∑ d ∈ Finset.range (N + 1), (N.choose d : ℝ) * y ^ d := by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun d _ => by rw [one_pow, mul_one, mul_comm]
  have h2 : ∑ d ∈ Finset.range (N + 1), (N.choose d : ℝ) * y ^ d
      = ∑ d ∈ Finset.range (N + A + 1), (N.choose d : ℝ) * y ^ d := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun d _ hd => ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hd)]; simp
  rw [h1, h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
    fun _ _ _ => by positivity

/-- **Sum of a light column over `d` and `e`.** Bernoulli's inequality avoids counting the columns
with outgoing vertices. -/
theorem near_lightG_sum_le {B ε y : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hy : 0 ≤ y) (u hh A : ℕ) :
    ∑ d ∈ Finset.range (A + 1), ∑ e ∈ Finset.range (A + 1), lightG B ε y u hh d e
      ≤ Real.exp (B + Real.exp ε * (u * y) + ε * hh) := by
  have hexp : ∀ z : ℝ, 0 ≤ z → ∑ e ∈ Finset.range (A + 1), z ^ e / (e.factorial : ℝ) ≤ Real.exp z :=
    fun z hz => Real.sum_le_exp_of_nonneg hz _
  have hpow : ∀ N : ℕ, (1 + y) ^ N ≤ Real.exp (N * y) := fun N => by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp y]) N
  have hε1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  by_cases hh0 : hh = 0
  · subst hh0
    have h0 : ∀ e, lightG B ε y u 0 0 e = B ^ e / (e.factorial : ℝ) := fun e => by simp [lightG]
    have h1 : ∀ d e, lightG B ε y u 0 (d + 1) e
        = (u.choose (d + 1) : ℝ) * y ^ (d + 1) * (ε ^ e / (e.factorial : ℝ)) := fun d e => by
      simp [lightG]
    rw [Finset.sum_range_succ']
    simp_rw [h0, h1, ← Finset.mul_sum]
    have h2 : ∑ d ∈ Finset.range A, (u.choose (d + 1) : ℝ) * y ^ (d + 1) ≤ (1 + y) ^ u - 1 := by
      have h := near_binom_sum_le hy u A
      rw [Finset.sum_range_succ'] at h
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at h
      linarith
    have h2' : 0 ≤ ∑ d ∈ Finset.range A, (u.choose (d + 1) : ℝ) * y ^ (d + 1) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h3 : ∑ d ∈ Finset.range A, (u.choose (d + 1) : ℝ) * y ^ (d + 1)
        * ∑ e ∈ Finset.range (A + 1), ε ^ e / (e.factorial : ℝ) ≤ Real.exp ε * ((1 + y) ^ u - 1) := by
      rw [← Finset.sum_mul, mul_comm]
      exact mul_le_mul (hexp ε hε) h2 h2' (Real.exp_pos _).le
    have h4 : 1 + Real.exp ε * ((1 + y) ^ u - 1) ≤ Real.exp (Real.exp ε * (u * y)) := by
      have hX : 1 ≤ (1 + y) ^ u := one_le_pow₀ (by linarith)
      have h5 := one_add_mul_self_le_rpow_one_add (s := (1 + y) ^ u - 1) (by linarith) hε1
      rw [add_sub_cancel] at h5
      refine h5.trans ?_
      rw [mul_comm, Real.exp_mul]
      exact Real.rpow_le_rpow (by positivity) (hpow u) (Real.exp_pos _).le
    have h6 : 1 ≤ Real.exp B := Real.one_le_exp hB
    have h7 : 0 ≤ Real.exp ε * ((1 + y) ^ u - 1) :=
      mul_nonneg (Real.exp_pos _).le (by linarith [one_le_pow₀ (n := u) (by linarith : 1 ≤ 1 + y)])
    calc _ ≤ Real.exp ε * ((1 + y) ^ u - 1) + Real.exp B := add_le_add h3 (hexp B hB)
      _ ≤ Real.exp B * (1 + Real.exp ε * ((1 + y) ^ u - 1)) := by nlinarith only [h6, h7]
      _ ≤ Real.exp B * Real.exp (Real.exp ε * (u * y)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; simp
  · have h1 : ∀ d e, lightG B ε y u hh d e
        = ((u - hh).choose d : ℝ) * y ^ d * (ε ^ e / (e.factorial : ℝ)) := fun d e => by
      simp [lightG, hh0]
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
    have hhh : (1 : ℝ) ≤ hh := by exact_mod_cast Nat.pos_of_ne_zero hh0
    calc _ ≤ (1 + y) ^ (u - hh) * Real.exp ε := by
          refine mul_le_mul (near_binom_sum_le hy _ A) (hexp ε hε)
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ (1 + y) ^ u * Real.exp ε := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact pow_le_pow_right₀ (by linarith) (Nat.sub_le u hh)
      _ ≤ Real.exp (u * y) * Real.exp ε := by gcongr; exact hpow u
      _ = Real.exp (u * y + ε) := (Real.exp_add _ _).symm
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have h2 : 0 ≤ (u : ℝ) * y := by positivity
          nlinarith only [h2, hε1, hB, mul_le_mul_of_nonneg_left hhh hε]

/-- The same with an additional constant `β` for the columns that are not light. -/
theorem near_column_sum_le {B ε y β : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hy : 0 ≤ y) (hβ : 0 ≤ β)
    (u hh A : ℕ) :
    ∑ d ∈ Finset.range (A + 1), ∑ e ∈ Finset.range (A + 1), (lightG B ε y u hh d e + β)
      ≤ Real.exp (B + Real.exp ε * (u * y) + ε * hh + ((A : ℝ) + 1) ^ 2 * β) := by
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 := near_lightG_sum_le hB hε hy u hh A
  have h2 : 1 ≤ Real.exp (B + Real.exp ε * (u * y) + ε * hh) := Real.one_le_exp (by positivity)
  have h3 : 0 ≤ ((A : ℝ) + 1) ^ 2 * β := by positivity
  rw [Real.exp_add _ (((A : ℝ) + 1) ^ 2 * β)]
  have h4 := Real.add_one_le_exp (((A : ℝ) + 1) ^ 2 * β)
  push_cast
  nlinarith only [h1, h2, h3, mul_le_mul_of_nonneg_left h4 (by linarith :
    0 ≤ Real.exp (B + Real.exp ε * (u * y) + ε * hh)), mul_nonneg h3 (by linarith :
    0 ≤ Real.exp (B + Real.exp ε * (u * y) + ε * hh) - 1)]

/-- A sum over all column data of a product over columns factorises. -/
theorem near_sum_prod (l A : ℕ) (g : Fin l → ℕ → ℕ → ℝ) :
    ∑ de ∈ (Fintype.piFinset fun _ : Fin l => Finset.range (A + 1)) ×ˢ
        (Fintype.piFinset fun _ : Fin l => Finset.range (A + 1)), ∏ j, g j (de.1 j) (de.2 j)
      = ∏ j, ∑ d ∈ Finset.range (A + 1), ∑ e ∈ Finset.range (A + 1), g j d e := by
  rw [Finset.sum_product]
  have h : ∀ d : Fin l → ℕ, ∑ e ∈ Fintype.piFinset fun _ : Fin l => Finset.range (A + 1),
      ∏ j, g j (d j) (e j) = ∏ j, ∑ e ∈ Finset.range (A + 1), g j (d j) e := fun d =>
    Finset.sum_prod_piFinset _ (g := fun j e => g j (d j) e)
  simp_rw [h]
  exact Finset.sum_prod_piFinset _ (g := fun j d => ∑ e ∈ Finset.range (A + 1), g j d e)

/-! ### Part 7: The oriented sum -/

/-- The maps `τ` over which the oriented sum runs. -/
noncomputable def nearGood {n l : ℕ} (A₀ : ℕ) (q : ℝ) (σ : Fin n → Fin l) :
    Finset (Fin n → Fin l) :=
  Finset.univ.filter fun τ => isOptimalOriented (1 / 10) σ τ ∧
    (∀ j, (1 - 1 / 10 ^ 6) * ((n : ℝ) / l) ≤ ((colorClassFinset τ j).card : ℝ) ∧
      (colorClassFinset τ j).card ≤ A₀) ∧
    ∑ j, Real.exp (4 * q * max ((n : ℝ) / l - (colorClassFinset τ j).card) 0) ≤ 5 * l

theorem near_l_pos {n l A₀ : ℕ} {q : ℝ} (hR : NearReg n l A₀ q) : 0 < l := by
  rcases Nat.eq_zero_or_pos l with h | h
  · have := hR.hlog; subst h; norm_num at this
  · exact h

theorem near_num {n l A₀ : ℕ} {q : ℝ} (hR : NearReg n l A₀ q) (σ : Fin n → Fin l)
    (hσ_lo : ∀ i, 99 / 100 * ((n : ℝ) / l) ≤ ((colorClassFinset σ i).card : ℝ))
    (hσ_hi : ∀ i, (colorClassFinset σ i).card ≤ A₀) :
    NearNum (Real.log l) q ((n : ℝ) / l) A₀ := by
  have hlam := hR.hlog
  have hs0 : 0 ≤ (n : ℝ) / l := by positivity
  have h1 := abs_le.mp hR.hqs
  have hs : 1199 / 100 * Real.log l ≤ (n : ℝ) / l := by
    have h2 : q * ((n : ℝ) / l) ≤ 1 / 6 * ((n : ℝ) / l) := mul_le_mul_of_nonneg_right hR.hq1 hs0
    linarith [h1.1]
  have hsp : 0 < (n : ℝ) / l := by linarith
  refine ⟨hlam, hR.hq0, hR.hq1, by linarith [h1.1], by linarith [h1.2], hs, ?_, hR.hAs, hR.hAl⟩
  have h3 := hσ_lo ⟨0, near_l_pos hR⟩
  have h4 : ((colorClassFinset σ ⟨0, near_l_pos hR⟩).card : ℝ) ≤ A₀ := by exact_mod_cast hσ_hi _
  have h5 : (n : ℝ) / l ≤ 2 * Real.exp (Real.log l / 1000) := by linarith [hR.hAl]
  rw [Real.log_le_iff_le_exp hsp]
  refine h5.trans ?_
  have h6 : (2 : ℝ) ≤ Real.exp (Real.log l / 1000) := by
    linarith [Real.add_one_le_exp (Real.log l / 1000)]
  calc 2 * Real.exp (Real.log l / 1000)
      ≤ Real.exp (Real.log l / 1000) * Real.exp (Real.log l / 1000) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- **Lower bound (181) for the number of new pairs.** The marked vertices pay `0.29 + 0.004` per
vertex globally and `0.018 (c_j + h_j)` in each column, since `0.294 + 2 · 0.018 = 0.33 < 1/3`. -/
theorem near_energy {n l A₀ : ℕ} {q : ℝ} {σ τ : Fin n → Fin l}
    (N : NearNum (Real.log l) q ((n : ℝ) / l) A₀)
    (hσ_hi : ∀ i, (colorClassFinset σ i).card ≤ A₀) (hτ : τ ∈ nearGood A₀ q σ) :
    294 / 1000 * Real.log l * ((∑ i, ∑ j, medMat 7 σ τ i j : ℕ) : ℝ)
      + ∑ j, (q * ((((colorClassFinset τ j).card : ℝ)
            - ((lightIn 7 σ τ j : ℝ) + matColSum (medMat 7 σ τ) j) / 2 - 3) * lightIn 7 σ τ j)
          + 18 / 1000 * Real.log l
            * ((matColSum (medMat 7 σ τ) j : ℝ) + matRowSum (medMat 7 σ τ) j))
      ≤ q * ((monoEdges τ \ monoEdges σ).card : ℝ) := by
  obtain ⟨hopt, hbd, -⟩ := (Finset.mem_filter.mp hτ).2
  have hlam := N.hlam
  rw [v3TwoLayerNear_card_monoEdges_sdiff_eq_sum, Finset.mul_sum]
  have hc : ((∑ i, ∑ j, medMat 7 σ τ i j : ℕ) : ℝ) = ∑ j, (matColSum (medMat 7 σ τ) j : ℝ) := by
    unfold matColSum; rw [Finset.sum_comm]; push_cast; rfl
  have hr : ∑ j, (matRowSum (medMat 7 σ τ) j : ℝ) = ∑ j, (matColSum (medMat 7 σ τ) j : ℝ) := by
    unfold matRowSum matColSum; push_cast; exact Finset.sum_comm
  have hcol : ∀ j, q * ((((colorClassFinset τ j).card : ℝ)
            - ((lightIn 7 σ τ j : ℝ) + matColSum (medMat 7 σ τ) j) / 2 - 3) * lightIn 7 σ τ j)
          + 33 / 100 * Real.log l * (matColSum (medMat 7 σ τ) j : ℝ)
        ≤ q * (((colorClassFinset τ j).card.choose 2 : ℝ)
            - ∑ i, ((overlapMatrix σ τ i j).choose 2 : ℝ)) := by
    intro j
    have h1 := mul_le_mul_of_nonneg_left
      (near_col_energy σ τ hopt.2 hσ_hi (fun j => (hbd j).2) j) N.hq0.le
    have h2 : 33 / 100 * Real.log l ≤ q * (((colorClassFinset τ j).card : ℝ) / 2 - (A₀ : ℝ) / 3) := by
      have h3 : 1666 / 10000 * ((n : ℝ) / l) ≤ ((colorClassFinset τ j).card : ℝ) / 2 - (A₀ : ℝ) / 3 := by
        have := (hbd j).1; have := N.hA; have := N.s0; linarith
      have h4 := mul_le_mul_of_nonneg_left h3 N.hq0.le
      have h5 := N.hqs1
      linarith
    have h6 := mul_le_mul_of_nonneg_right h2
      (Nat.cast_nonneg (α := ℝ) (matColSum (medMat 7 σ τ) j))
    linarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => hcol j)
  rw [hc]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hr]
  ring

/-- Weight of the choice of the marked cells. -/
noncomputable def markW {l : ℕ} (u : Fin l → ℕ) (H : Fin l → Fin l → ℕ) : ℝ :=
  ∏ i, ∏ j, ((u i).choose (H i j) : ℝ)

theorem markW_nonneg {l : ℕ} (u : Fin l → ℕ) (H : Fin l → Fin l → ℕ) : 0 ≤ markW u H :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

/-- The maps with prescribed marked matrix `H` and unmarked degrees `d`, `e`. -/
noncomputable def nearFib {n l : ℕ} (A₀ : ℕ) (q : ℝ) (σ : Fin n → Fin l) (H : Fin l → Fin l → ℕ)
    (d e : Fin l → ℕ) : Finset (Fin n → Fin l) :=
  (nearGood A₀ q σ).filter fun τ => medMat 7 σ τ = H ∧ lightOut 7 σ τ = d ∧ lightIn 7 σ τ = e

/-- Class sizes of `τ` are determined by the column data. -/
theorem nearFib_size {n l A₀ : ℕ} {q : ℝ} {σ τ : Fin n → Fin l} {H : Fin l → Fin l → ℕ}
    {d e : Fin l → ℕ} (hτ : τ ∈ nearFib A₀ q σ H d e) (j : Fin l) :
    (colorClassFinset τ j).card
      = (colorClassFinset σ j).card + matColSum H j + e j - matRowSum H j - d j := by
  obtain ⟨-, rfl, rfl, rfl⟩ := Finset.mem_filter.mp hτ
  have := v3TwoLayerNear_col_size_identity (r₁ := 7) σ τ j
  omega

/-- Weight of a fibre before the split over columns. -/
theorem nearFib_le {n l A₀ : ℕ} {q : ℝ} {σ : Fin n → Fin l}
    (N : NearNum (Real.log l) q ((n : ℝ) / l) A₀)
    (hσ_hi : ∀ i, (colorClassFinset σ i).card ≤ A₀) {H : Fin l → Fin l → ℕ}
    {d e v : Fin l → ℕ} {M : ℕ} (hd : ∑ i, d i = M) (he : ∑ j, e j = M)
    (hv : ∀ j, v j = (colorClassFinset σ j).card + matColSum H j + e j - matRowSum H j - d j) :
    ∑ τ ∈ nearFib A₀ q σ H d e, Real.exp (-q * ((monoEdges τ \ monoEdges σ).card : ℝ))
      ≤ markW (fun i => (colorClassFinset σ i).card) H
          * Real.exp (-(294 / 1000) * Real.log l * ((∑ i, ∑ j, H i j : ℕ) : ℝ))
          * ((M.factorial : ℝ) * ∏ j, (((colorClassFinset σ j).card - matRowSum H j).choose (d j) : ℝ)
              / ((e j).factorial : ℝ)
              * Real.exp (-(q * (((v j : ℝ) - ((e j : ℝ) + matColSum H j) / 2 - 3) * e j))
                  - 18 / 1000 * Real.log l * ((matColSum H j : ℝ) + matRowSum H j))) := by
  set E : ℝ := 294 / 1000 * Real.log l * ((∑ i, ∑ j, H i j : ℕ) : ℝ)
      + ∑ j, (q * (((v j : ℝ) - ((e j : ℝ) + matColSum H j) / 2 - 3) * e j)
          + 18 / 1000 * Real.log l * ((matColSum H j : ℝ) + matRowSum H j)) with hE
  have hpt : ∀ τ ∈ nearFib A₀ q σ H d e,
      Real.exp (-q * ((monoEdges τ \ monoEdges σ).card : ℝ)) ≤ Real.exp (-E) := by
    intro τ hτ
    have hsz := nearFib_size hτ
    have h := near_energy N hσ_hi (Finset.mem_filter.mp hτ).1
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hτ
    rw [h1, h3] at h
    simp_rw [hsz, ← hv] at h
    refine Real.exp_le_exp.mpr ?_
    rw [hE]; linarith
  have hcard : ((nearFib A₀ q σ H d e).card : ℝ) * ∏ j, ((e j).factorial : ℝ)
      ≤ markW (fun i => (colorClassFinset σ i).card) H
        * (∏ j, (((colorClassFinset σ j).card - matRowSum H j).choose (d j) : ℝ)) * M.factorial := by
    have h := card_coloring_of_Hde_le (r₁ := 7) (by norm_num) σ H d e hd he
    have hsub : (nearFib A₀ q σ H d e).card ≤ (Finset.univ.filter fun τ =>
        medMat 7 σ τ = H ∧ lightOut 7 σ τ = d ∧ lightIn 7 σ τ = e).card :=
      Finset.card_le_card fun τ hτ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2⟩
    have h' := (Nat.mul_le_mul_right (∏ j, (e j).factorial) hsub).trans h
    unfold markW
    exact_mod_cast h'
  have hfac : (0 : ℝ) < ∏ j, ((e j).factorial : ℝ) :=
    Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
  calc _ ≤ ∑ _τ ∈ nearFib A₀ q σ H d e, Real.exp (-E) := Finset.sum_le_sum hpt
    _ = ((nearFib A₀ q σ H d e).card : ℝ) * Real.exp (-E) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (markW (fun i => (colorClassFinset σ i).card) H
        * (∏ j, (((colorClassFinset σ j).card - matRowSum H j).choose (d j) : ℝ)) * M.factorial
          / ∏ j, ((e j).factorial : ℝ)) * Real.exp (-E) := by
        gcongr
        rwa [le_div_iff₀ hfac]
    _ = _ := by
        have h1 : Real.exp (-E) = Real.exp (-(294 / 1000) * Real.log l * ((∑ i, ∑ j, H i j : ℕ) : ℝ))
            * ∏ j, Real.exp (-(q * (((v j : ℝ) - ((e j : ℝ) + matColSum H j) / 2 - 3) * e j))
                  - 18 / 1000 * Real.log l * ((matColSum H j : ℝ) + matRowSum H j)) := by
          rw [← Real.exp_sum, ← Real.exp_add, hE, neg_add, ← Finset.sum_neg_distrib]
          congr 1
          rw [neg_mul, neg_mul]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1, Finset.prod_mul_distrib, Finset.prod_div_distrib]
        ring

/-- Row version of `near_col_sum`: outgoing vertices do not exceed the class size. -/
theorem near_row_le {n l r₁ : ℕ} (σ τ : Fin n → Fin l) (j : Fin l) :
    matRowSum (medMat r₁ σ τ) j + lightOut r₁ σ τ j ≤ (colorClassFinset σ j).card := by
  have h1 := near_col_sum (r₁ := r₁) σ τ j
  have h2 := v3TwoLayerNear_col_size_identity (r₁ := r₁) σ τ j
  omega

/-- The parameter `B_j` of a light column. -/
noncomputable def nearB (lam q s : ℝ) (u : ℕ) : ℝ :=
  2 * s * Real.exp (q * max (s - u) 0) * Real.exp (-lam)

/-- The constant that covers intermediate and heavy columns. -/
noncomputable def nearBeta (lam s : ℝ) : ℝ :=
  Real.exp (-(1 / 100000) * (s * lam)) + Real.exp (-(18 / 100) * s)

/-- **Product over the columns** of a nonempty fibre with `M ≥ 1` unmarked vertices. -/
theorem near_prod_colW_le {n l A₀ : ℕ} {q : ℝ} {σ τ : Fin n → Fin l}
    (N : NearNum (Real.log l) q ((n : ℝ) / l) A₀) (hl : 0 < l)
    (hσ_lo : ∀ i, 99 / 100 * ((n : ℝ) / l) ≤ ((colorClassFinset σ i).card : ℝ))
    (hσ_hi : ∀ i, (colorClassFinset σ i).card ≤ A₀) (hτ : τ ∈ nearGood A₀ q σ) {M : ℕ}
    (hM : 1 ≤ M) (hMd : ∑ i, lightOut 7 σ τ i = M) :
    ∏ j, colW (Real.log l) q ((n : ℝ) / l) ((M : ℝ) / n) (colorClassFinset σ j).card
        (matRowSum (medMat 7 σ τ) j) (lightOut 7 σ τ j) (matColSum (medMat 7 σ τ) j)
        (lightIn 7 σ τ j) (colorClassFinset τ j).card
      ≤ Real.exp (47 / 1000 * M) * ∏ j,
          (lightG (nearB (Real.log l) q ((n : ℝ) / l) (colorClassFinset σ j).card)
            (Real.exp (-(89 / 100) * Real.log l)) ((M : ℝ) / n) (colorClassFinset σ j).card
            (matRowSum (medMat 7 σ τ) j) (lightOut 7 σ τ j) (lightIn 7 σ τ j)
            + nearBeta (Real.log l) ((n : ℝ) / l)) := by
  obtain ⟨hopt, hbd, hmom⟩ := (Finset.mem_filter.mp hτ).2
  have hs := N.s0
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [h0, zero_div] at hs; exact lt_irrefl _ hs
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hy0 : 0 < (M : ℝ) / n := by positivity
  have hy1 : (M : ℝ) / n ≤ 1 / 10 := by
    rw [div_le_iff₀ hn0]
    have h1 := v3TwoLayerNear_moved_eq_sum (r₁ := 7) σ τ
    have h2 : (M : ℝ) ≤ (movedVertices σ τ 1 : ℝ) := by exact_mod_cast (by omega)
    exact h2.trans hopt.1
  set s : ℝ := (n : ℝ) / l
  set y : ℝ := (M : ℝ) / n
  set lam := Real.log l
  set u : Fin l → ℕ := fun j => (colorClassFinset σ j).card
  set v : Fin l → ℕ := fun j => (colorClassFinset τ j).card
  set hh : Fin l → ℕ := matRowSum (medMat 7 σ τ)
  set c : Fin l → ℕ := matColSum (medMat 7 σ τ)
  set d : Fin l → ℕ := lightOut 7 σ τ
  set e : Fin l → ℕ := lightIn 7 σ τ
  have hbal : ∀ j, v j + hh j + d j = u j + c j + e j := fun j =>
    v3TwoLayerNear_col_size_identity (r₁ := 7) σ τ j
  have hecv : ∀ j, e j + c j ≤ v j := fun j => by
    have := near_col_sum (r₁ := 7) σ τ j
    change overlapMatrix σ τ j j + e j + c j = v j at this
    omega
  have hvA : ∀ j, (v j : ℝ) ≤ A₀ := fun j => by exact_mod_cast (hbd j).2
  have huA : ∀ j, (u j : ℝ) ≤ A₀ := fun j => by exact_mod_cast hσ_hi j
  set Hv : Fin l → Prop := fun j =>
    999 / 1000 * s < (e j : ℝ) + c j ∧ (c j : ℝ) < 1 / 1000 * s ∧ (hh j : ℝ) < 1 / 1000 * s
  set G : Fin l → ℝ := fun j => lightG (nearB lam q s (u j)) (Real.exp (-(89 / 100) * lam)) y
    (u j) (hh j) (d j) (e j) + nearBeta lam s
  have hLG : ∀ j, 0 ≤ lightG (nearB lam q s (u j)) (Real.exp (-(89 / 100) * lam)) y
      (u j) (hh j) (d j) (e j) := fun j =>
    lightG_nonneg (by unfold nearB; positivity) (Real.exp_pos _).le hy0.le _ _ _ _
  have hβ1 : Real.exp (-(1 / 100000) * (s * lam)) ≤ nearBeta lam s := by
    unfold nearBeta; linarith [Real.exp_pos (-(18 / 100) * s)]
  have hβ2 : Real.exp (-(18 / 100) * s) ≤ nearBeta lam s := by
    unfold nearBeta; linarith [Real.exp_pos (-(1 / 100000) * (s * lam))]
  have hβ0 : 0 ≤ nearBeta lam s := (Real.exp_pos _).le.trans hβ1
  have hW0 : ∀ j, 0 ≤ colW lam q s y (u j) (hh j) (d j) (c j) (e j) (v j) := fun j =>
    colW_nonneg hs hy0.le _ _ _ _ _ _
  have hother : ∀ j, ¬ Hv j → colW lam q s y (u j) (hh j) (d j) (c j) (e j) (v j) ≤ G j := by
    intro j hj
    by_cases hlight : (e j : ℝ) + c j ≤ 1 / 10 * s
    · refine le_trans ?_ (le_add_of_nonneg_right hβ0)
      unfold lightG
      split_ifs with h0
      · have hb := hbal j
        rw [h0.1, h0.2]
        exact colW_light_zero N (by omega)
      · exact colW_light N hy0.le (hbd j).1 hlight
    · refine le_trans (colW_mid N hy0.le (by linarith) (huA j) (hbd j).1 (hvA j) (hecv j)
        (not_le.mp hlight) ?_) (hβ1.trans (le_add_of_nonneg_left (hLG j)))
      by_contra hcon
      push Not at hcon
      exact hj hcon
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ Hv,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ Hv G, ← mul_assoc]
  refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun j _ => hW0 j)
    fun j hj => hother j (Finset.mem_filter.mp hj).2) (Finset.prod_nonneg fun j _ => hW0 j)
    (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => add_nonneg (hLG j) hβ0))
  have hstep1 : ∏ j ∈ Finset.univ.filter Hv, colW lam q s y (u j) (hh j) (d j) (c j) (e j) (v j)
      ≤ ∏ j ∈ Finset.univ.filter Hv, Real.exp (s * (159 / 100 - 987 / 1000 * Real.log (1 / y))
          + 501 / 1000 * s * (q * max (s - v j) 0)) := by
    refine Finset.prod_le_prod₀ (fun j _ => hW0 j) fun j hj => ?_
    obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hj).2
    exact colW_heavy N hy0 (by linarith) (hσ_lo j) (huA j) (hvA j) (hecv j) (hbal j) h1 h2 h3
  refine hstep1.trans ((near_heavy_total hl hs hy0 hy1 (M := M) ?_ (fun j => max (s - v j) 0) ?_
    (Finset.univ.filter Hv)).trans ?_)
  · change (M : ℝ) = (M : ℝ) / n * (l * ((n : ℝ) / l)); field_simp
  · simp_rw [← mul_assoc]; exact hmom
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      fun j _ => hβ2.trans (le_add_of_nonneg_left (hLG j))

/-- The powers of `y = M / n` and `n` extracted from the columns multiply to `(e^{0.06} M)^M`. -/
theorem near_extract {l M : ℕ} {n lam q s : ℝ} (hl : 0 < l) (hlam : lam = Real.log l) (hn : 0 < n)
    (hs : s = n / l) (u hh d c e v : Fin l → ℕ) (hd : ∑ j, d j = M) (he : ∑ j, e j = M) :
    (∏ j, ((u j - hh j).choose (d j) : ℝ) / ((e j).factorial : ℝ)
        * Real.exp (-(q * (((v j : ℝ) - ((e j : ℝ) + c j) / 2 - 3) * e j))
            - 18 / 1000 * lam * ((c j : ℝ) + hh j))) * (Real.exp (6 / 100) * M) ^ M
      = ∏ j, colW lam q s ((M : ℝ) / n) (u j) (hh j) (d j) (c j) (e j) (v j) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 : Real.exp (6 / 100) * (M : ℝ) = (M : ℝ) / n * (Real.exp (6 / 100 + lam) * s) := by
    rw [Real.exp_add, hlam, Real.exp_log hl0, hs]; field_simp
  have h2 : (Real.exp (6 / 100) * (M : ℝ)) ^ M
      = ∏ j, (((M : ℝ) / n) ^ d j * (Real.exp (6 / 100 + lam) * s) ^ e j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hd, he,
      h1, mul_pow]
  rw [h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold colW; ring

/-- `M! / (e^{0.06} M)^M` times the factors `e^{0.047 M}` and `e^{1.01 M}` is at most `3 M`. -/
theorem near_series_term {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : t ≤ 101 / 100) :
    (M.factorial : ℝ) / (Real.exp (6 / 100) * M) ^ M * Real.exp (47 / 1000 * M) * Real.exp (t * M)
      ≤ 3 * M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := near_factorial_le hM
  have h2 : Real.exp (47 / 1000 * M) * Real.exp (t * M) ≤ Real.exp (6 / 100) ^ M * Real.exp M := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith only [mul_le_mul_of_nonneg_right ht hM0.le, hM0]
  have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [mul_assoc]
  calc _ ≤ (M.factorial : ℝ) / (Real.exp (6 / 100) * M) ^ M * (Real.exp (6 / 100) ^ M * Real.exp M) := by
        gcongr
    _ = (M.factorial : ℝ) * Real.exp M / (M : ℝ) ^ M := by
        rw [mul_pow]; field_simp
    _ ≤ Real.exp 1 * (M : ℝ) ^ (M + 1) / (M : ℝ) ^ M := by gcongr
    _ = Real.exp 1 * M := by rw [pow_succ]; field_simp
    _ ≤ 3 * M := by gcongr

/-- Total weight of the columns that are not light: `l (A₀ + 1)² β ≤ 1`. -/
theorem near_beta_total {l A₀ : ℕ} {q s : ℝ} (N : NearNum (Real.log l) q s A₀) (hl : 0 < l) :
    (l : ℝ) * (((A₀ : ℝ) + 1) ^ 2 * nearBeta (Real.log l) s) ≤ 1 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hlam := N.hlam
  have hs := N.hs
  have hAl := N.hAl
  have h1 : nearBeta (Real.log l) s ≤ 2 * Real.exp (-2 * Real.log l) := by
    unfold nearBeta
    have h2 : Real.exp (-(1 / 100000) * (s * Real.log l)) ≤ Real.exp (-2 * Real.log l) := by
      refine Real.exp_le_exp.mpr ?_
      have h3 : (10 : ℝ) ^ 6 ≤ s := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ Real.log l), hlam]
    have h4 : Real.exp (-(18 / 100) * s) ≤ Real.exp (-2 * Real.log l) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have h5 : (A₀ : ℝ) + 1 ≤ Real.exp (Real.log l / 100) := by
    have h6 : (2 : ℝ) ≤ Real.exp (Real.log l / 1000) := by
      linarith [Real.add_one_le_exp (Real.log l / 1000)]
    calc (A₀ : ℝ) + 1 ≤ Real.exp (Real.log l / 1000) * Real.exp (Real.log l / 1000) := by
          nlinarith only [hAl, h6]
      _ = Real.exp (Real.log l / 1000 + Real.log l / 1000) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hβ0 : 0 ≤ nearBeta (Real.log l) s := by unfold nearBeta; positivity
  calc _ ≤ Real.exp (Real.log l)
        * (Real.exp (Real.log l / 100) ^ 2 * (2 * Real.exp (-2 * Real.log l))) := by
        rw [Real.exp_log hl0]; gcongr
    _ = 2 * Real.exp (-(98 / 100) * Real.log l) := by
        rw [← Real.exp_natCast_mul]
        have : Real.exp (-(98 / 100) * Real.log l) = Real.exp (Real.log l)
            * (Real.exp (((2 : ℕ) : ℝ) * (Real.log l / 100)) * Real.exp (-2 * Real.log l)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
        rw [this]; ring
    _ ≤ 2 * Real.exp (-1) := by gcongr; linarith
    _ ≤ 1 := by have := Real.exp_neg_one_lt_d9; linarith

/-- `∑_j B_j ≤ 10 s`, from the moment bound for `σ`. -/
theorem near_sum_B {l : ℕ} (hl : 0 < l) {q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (u : Fin l → ℕ)
    (hmom : ∑ j, Real.exp (4 * q * max (s - u j) 0) ≤ 5 * l) :
    ∑ j, nearB (Real.log l) q s (u j) ≤ 10 * s := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  unfold nearB
  have h1 : ∑ j, Real.exp (q * max (s - u j) 0) ≤ 5 * l := by
    refine (Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_).trans hmom
    have : 0 ≤ q * max (s - (u j : ℝ)) 0 := mul_nonneg hq (le_max_right _ _)
    nlinarith only [this]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Real.exp_neg, Real.exp_log hl0]
  calc _ ≤ 2 * s * (5 * l) * (l : ℝ)⁻¹ := by gcongr
    _ = 10 * s := by field_simp; ring

/-- Majorant of the fibre with unmarked degrees `de`, when `M` vertices are unmarked. -/
noncomputable def nearT {n l : ℕ} (q : ℝ) (σ : Fin n → Fin l) (H : Fin l → Fin l → ℕ)
    (M : ℕ) (de : (Fin l → ℕ) × (Fin l → ℕ)) : ℝ :=
  if M = 0 then (if de = (0, 0) then 1 else 0)
  else (M.factorial : ℝ) / (Real.exp (6 / 100) * M) ^ M * Real.exp (47 / 1000 * M)
    * ∏ j, (lightG (nearB (Real.log l) q ((n : ℝ) / l) (colorClassFinset σ j).card)
        (Real.exp (-(89 / 100) * Real.log l)) ((M : ℝ) / n) (colorClassFinset σ j).card
        (matRowSum H j) (de.1 j) (de.2 j) + nearBeta (Real.log l) ((n : ℝ) / l))

theorem nearT_nonneg {n l : ℕ} (q : ℝ) (σ : Fin n → Fin l) (H : Fin l → Fin l → ℕ)
    (M : ℕ) (de : (Fin l → ℕ) × (Fin l → ℕ)) : 0 ≤ nearT q σ H M de := by
  unfold nearT
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => add_nonneg
      (lightG_nonneg ?_ (Real.exp_pos _).le (by positivity) _ _ _ _) ?_)
    · unfold nearB; positivity
    · unfold nearBeta; positivity

theorem nearFib_le_nearT {n l A₀ : ℕ} {q : ℝ} {σ : Fin n → Fin l}
    (N : NearNum (Real.log l) q ((n : ℝ) / l) A₀) (hl : 0 < l)
    (hσ_lo : ∀ i, 99 / 100 * ((n : ℝ) / l) ≤ ((colorClassFinset σ i).card : ℝ))
    (hσ_hi : ∀ i, (colorClassFinset σ i).card ≤ A₀) (H : Fin l → Fin l → ℕ)
    (de : (Fin l → ℕ) × (Fin l → ℕ)) :
    ∑ τ ∈ nearFib A₀ q σ H de.1 de.2, Real.exp (-q * ((monoEdges τ \ monoEdges σ).card : ℝ))
      ≤ markW (fun i => (colorClassFinset σ i).card) H
          * Real.exp (-(294 / 1000) * Real.log l * ((∑ i, ∑ j, H i j : ℕ) : ℝ))
          * ∑ M ∈ Finset.range (n + 1), nearT q σ H M de := by
  have hW : 0 ≤ markW (fun i => (colorClassFinset σ i).card) H
      * Real.exp (-(294 / 1000) * Real.log l * ((∑ i, ∑ j, H i j : ℕ) : ℝ)) :=
    mul_nonneg (markW_nonneg _ _) (Real.exp_pos _).le
  rcases (nearFib A₀ q σ H de.1 de.2).eq_empty_or_nonempty with h0 | ⟨τ, hτ⟩
  · rw [h0, Finset.sum_empty]
    exact mul_nonneg hW (Finset.sum_nonneg fun M _ => nearT_nonneg _ _ _ _ _)
  obtain ⟨hG, h1, h2, h3⟩ := Finset.mem_filter.mp hτ
  have hn0 : (0 : ℝ) < n := by
    have hs := N.s0
    by_contra h
    have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [h0, zero_div] at hs; exact lt_irrefl _ hs
  set M : ℕ := ∑ i, de.1 i with hMdef
  have hMe : ∑ j, de.2 j = M := by
    rw [hMdef, ← h2, ← h3]; exact (v3TwoLayerNear_sum_lightOut_eq_lightIn σ τ).symm
  have hMn : M ∈ Finset.range (n + 1) := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    have h4 := v3TwoLayerNear_moved_eq_sum (r₁ := 7) σ τ
    have h5 : movedVertices σ τ 1 ≤ n := Nat.sub_le _ _
    rw [h2] at h4; omega
  refine (nearFib_le N hσ_hi (M := M) (v := fun j => (colorClassFinset τ j).card) hMdef.symm hMe
    (fun j => nearFib_size hτ j)).trans (mul_le_mul_of_nonneg_left ?_ hW)
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun M => nearT q σ H M de) (fun M _ => nearT_nonneg _ _ _ _ _) hMn)
  by_cases hM0 : M = 0
  · have hd0 : de.1 = 0 := by
      funext i; exact Finset.sum_eq_zero_iff.mp (hMdef.symm.trans hM0) i (Finset.mem_univ i)
    have he0 : de.2 = 0 := by
      funext i; exact Finset.sum_eq_zero_iff.mp (hMe.trans hM0) i (Finset.mem_univ i)
    have hT : nearT q σ H M de = 1 := by
      unfold nearT; rw [ite_eq_left hM0, ite_eq_left (Prod.ext hd0 he0)]
    change _ ≤ nearT q σ H M de
    rw [hT, hM0, hd0, he0]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Pi.zero_apply, Nat.choose_zero_right,
      div_one, Nat.cast_zero, mul_zero, neg_zero, zero_sub]
    refine Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le) fun j _ => ?_
    refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)
    have : 0 ≤ Real.log l := by have := N.hlam; linarith
    positivity
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
    change _ ≤ nearT q σ H M de
    unfold nearT
    rw [ite_eq_right hM0]
    have hpos : (0 : ℝ) < (Real.exp (6 / 100) * M) ^ M := by
      have : (0 : ℝ) < M := by exact_mod_cast hM1
      positivity
    have hex := near_extract (q := q) hl rfl hn0 rfl (fun j => (colorClassFinset σ j).card)
      (matRowSum H) de.1 (matColSum H) de.2 (fun j => (colorClassFinset τ j).card) hMdef.symm hMe
    have hpr := near_prod_colW_le N hl hσ_lo hσ_hi hG hM1 (by rw [h2])
    rw [h1, h2, h3] at hpr
    rw [← hex, ← le_div_iff₀ hpos] at hpr
    refine (mul_le_mul_of_nonneg_left hpr (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    ring

/-- **Sum over the unmarked data for a fixed marked matrix.** -/
theorem near_fixedH {n l A₀ : ℕ} {q : ℝ} {σ : Fin n → Fin l}
    (N : NearNum (Real.log l) q ((n : ℝ) / l) A₀) (hl : 0 < l)
    (hσ_lo : ∀ i, 99 / 100 * ((n : ℝ) / l) ≤ ((colorClassFinset σ i).card : ℝ))
    (hσ_hi : ∀ i, (colorClassFinset σ i).card ≤ A₀)
    (hσm : ∑ j, Real.exp (4 * q * max ((n : ℝ) / l - (colorClassFinset σ j).card) 0) ≤ 5 * l)
    (H : Fin l → Fin l → ℕ) :
    ∑ de ∈ (Fintype.piFinset fun _ : Fin l => Finset.range (A₀ + 1)) ×ˢ
        (Fintype.piFinset fun _ : Fin l => Finset.range (A₀ + 1)),
      ∑ τ ∈ nearFib A₀ q σ H de.1 de.2, Real.exp (-q * ((monoEdges τ \ monoEdges σ).card : ℝ))
      ≤ Real.exp (20 * ((n : ℝ) / l)) * ∏ i, ∏ j, (((colorClassFinset σ i).card.choose (H i j) : ℝ)
          * Real.exp (-(29 / 100) * Real.log l * (H i j : ℝ))) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hs := N.s0
  have hlam := N.hlam
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [h0, zero_div] at hs; exact lt_irrefl _ hs
  set DE := (Fintype.piFinset fun _ : Fin l => Finset.range (A₀ + 1)) ×ˢ
        (Fintype.piFinset fun _ : Fin l => Finset.range (A₀ + 1))
  set Bt : ℝ := ((∑ i, ∑ j, H i j : ℕ) : ℝ) with hBt
  have hBt0 : 0 ≤ Bt := Nat.cast_nonneg _
  set s : ℝ := (n : ℝ) / l with hsdef
  set ε : ℝ := Real.exp (-(89 / 100) * Real.log l) with hεdef
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 4 / 1000 := by
    have h1 : ε ≤ Real.exp (-1000) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1000 : ℝ) ≤ 4 / 1000 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1000 : ℝ)]
    linarith
  have hεe : Real.exp ε ≤ 101 / 100 := by
    have h1 := Real.exp_bound_div_one_sub_of_interval' (x := ε) hε0 (by linarith)
    refine h1.le.trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  -- one value of `M`
  have hterm : ∀ M ∈ Finset.range (n + 1), ∑ de ∈ DE, nearT q σ H M de
      ≤ 3 * (n : ℝ) * Real.exp (10 * s + 1 + 4 / 1000 * Real.log l * Bt) := by
    intro M hM
    have hMn : (M : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hn0 : 0 < n)
    have hE1 : 1 ≤ Real.exp (10 * s + 1 + 4 / 1000 * Real.log l * Bt) :=
      Real.one_le_exp (by have : 0 ≤ Real.log l := by linarith
                          positivity)
    by_cases hM0 : M = 0
    · subst hM0
      simp only [nearT, ↓reduceIte]
      rw [Finset.sum_ite_eq']
      split_ifs
      · nlinarith only [hn1, hE1]
      · positivity
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have hT : ∀ de, nearT q σ H M de
          = (M.factorial : ℝ) / (Real.exp (6 / 100) * M) ^ M * Real.exp (47 / 1000 * M)
            * ∏ j, (lightG (nearB (Real.log l) q s (colorClassFinset σ j).card) ε ((M : ℝ) / n)
                (colorClassFinset σ j).card (matRowSum H j) (de.1 j) (de.2 j)
                + nearBeta (Real.log l) s) := fun de => by
        unfold nearT; rw [ite_eq_right hM0]
      simp_rw [hT, ← Finset.mul_sum]
      have hprod := near_sum_prod l A₀ (fun j d e =>
        lightG (nearB (Real.log l) q s (colorClassFinset σ j).card) ε ((M : ℝ) / n)
          (colorClassFinset σ j).card (matRowSum H j) d e + nearBeta (Real.log l) s)
      rw [hprod]
      have hB0 : ∀ j, 0 ≤ nearB (Real.log l) q s (colorClassFinset σ j).card := fun j => by
        unfold nearB; positivity
      have hβ0 : 0 ≤ nearBeta (Real.log l) s := by unfold nearBeta; positivity
      have hcols := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin l)))
        (fun j _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ =>
          add_nonneg (lightG_nonneg (hB0 j) hε0.le (by positivity : 0 ≤ (M : ℝ) / n)
            (colorClassFinset σ j).card (matRowSum H j) d e) hβ0)
        (fun j _ => near_column_sum_le (hB0 j) hε0.le (by positivity : 0 ≤ (M : ℝ) / n) hβ0
          (colorClassFinset σ j).card (matRowSum H j) A₀)
      rw [← Real.exp_sum] at hcols
      have hsum : ∑ j, (nearB (Real.log l) q s (colorClassFinset σ j).card
            + Real.exp ε * (((colorClassFinset σ j).card : ℝ) * ((M : ℝ) / n))
            + ε * (matRowSum H j : ℝ) + ((A₀ : ℝ) + 1) ^ 2 * nearBeta (Real.log l) s)
          ≤ Real.exp ε * M + (10 * s + 1 + 4 / 1000 * Real.log l * Bt) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        have h1 : ∑ j, ((colorClassFinset σ j).card : ℝ) = n := by
          exact_mod_cast sum_card_colorClassFinset σ
        have h2 : ∑ j, (matRowSum H j : ℝ) = Bt := by
          rw [hBt]; unfold matRowSum; push_cast; rfl
        have h3 : (n : ℝ) * ((M : ℝ) / n) = M := by field_simp
        have h4 := near_sum_B hl N.hq0.le hs (fun j => (colorClassFinset σ j).card) hσm
        have h5 := near_beta_total N hl
        have h6 : ε * Bt ≤ 4 / 1000 * Real.log l * Bt :=
          mul_le_mul_of_nonneg_right (by linarith) hBt0
        rw [h1, h2, h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      have hcols' := hcols.trans (Real.exp_le_exp.mpr hsum)
      rw [Real.exp_add] at hcols'
      have h7 := near_series_term hM1 hεe
      calc _ ≤ (M.factorial : ℝ) / (Real.exp (6 / 100) * M) ^ M * Real.exp (47 / 1000 * M)
            * (Real.exp (Real.exp ε * M) * Real.exp (10 * s + 1 + 4 / 1000 * Real.log l * Bt)) :=
            mul_le_mul_of_nonneg_left hcols' (by positivity)
        _ = (M.factorial : ℝ) / (Real.exp (6 / 100) * M) ^ M * Real.exp (47 / 1000 * M)
            * Real.exp (Real.exp ε * M) * Real.exp (10 * s + 1 + 4 / 1000 * Real.log l * Bt) := by ring
        _ ≤ 3 * M * Real.exp (10 * s + 1 + 4 / 1000 * Real.log l * Bt) := by gcongr
        _ ≤ _ := by gcongr
  have hnexp : (n : ℝ) + 1 ≤ 2 * Real.exp s := by
    have h1 : (n : ℝ) = Real.exp (Real.log l + Real.log s) := by
      rw [Real.exp_add, Real.exp_log hl0, Real.exp_log hs, hsdef]; field_simp
    have h2 : (n : ℝ) ≤ Real.exp s := by
      rw [h1]; exact Real.exp_le_exp.mpr (by linarith [N.hsl, N.hs])
    linarith [Real.one_le_exp hs.le]
  have hall : ∑ de ∈ DE, ∑ M ∈ Finset.range (n + 1), nearT q σ H M de
      ≤ Real.exp (20 * s) * Real.exp (4 / 1000 * Real.log l * Bt) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    have h3 : (n : ℝ) ≤ 2 * Real.exp s := by linarith
    calc _ ≤ 2 * Real.exp s * (3 * (2 * Real.exp s)
          * Real.exp (10 * s + 1 + 4 / 1000 * Real.log l * Bt)) := by gcongr
      _ = 12 * Real.exp (12 * s + 1) * Real.exp (4 / 1000 * Real.log l * Bt) := by
          rw [show 10 * s + 1 + 4 / 1000 * Real.log l * Bt
              = (10 * s + 1) + 4 / 1000 * Real.log l * Bt by ring,
            Real.exp_add (10 * s + 1), show 12 * s + 1 = s + (s + (10 * s + 1)) by ring,
            Real.exp_add s, Real.exp_add s (10 * s + 1)]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have h4 : (12 : ℝ) ≤ Real.exp 11 := by linarith [Real.add_one_le_exp (11 : ℝ)]
          calc _ ≤ Real.exp 11 * Real.exp (12 * s + 1) := by gcongr
            _ = Real.exp (11 + (12 * s + 1)) := (Real.exp_add _ _).symm
            _ ≤ _ := Real.exp_le_exp.mpr (by linarith [N.hs])
  refine (Finset.sum_le_sum fun de _ => nearFib_le_nearT N hl hσ_lo hσ_hi H de).trans ?_
  rw [← Finset.mul_sum]
  have hW : 0 ≤ markW (fun i => (colorClassFinset σ i).card) H
      * Real.exp (-(294 / 1000) * Real.log l * Bt) :=
    mul_nonneg (markW_nonneg _ _) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hall hW).trans (le_of_eq ?_)
  have hexpH : ∏ i, ∏ j, Real.exp (-(29 / 100) * Real.log l * (H i j : ℝ))
      = Real.exp (-(29 / 100) * Real.log l * Bt) := by
    simp_rw [← Real.exp_sum, ← Finset.mul_sum]
    rw [hBt]; push_cast; rfl
  simp_rw [Finset.prod_mul_distrib]
  rw [hexpH]
  have h5 : Real.exp (-(29 / 100) * Real.log l * Bt)
      = Real.exp (-(294 / 1000) * Real.log l * Bt) * Real.exp (4 / 1000 * Real.log l * Bt) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h5]; unfold markW; ring

/-- **Oriented form of Lemma 15.4.** -/
theorem near_oriented_sum_le {n l A₀ : ℕ} {q : ℝ} (hR : NearReg n l A₀ q) (σ : Fin n → Fin l)
    (hσ_lo : ∀ i, 99 / 100 * ((n : ℝ) / l) ≤ ((colorClassFinset σ i).card : ℝ))
    (hσ_hi : ∀ i, (colorClassFinset σ i).card ≤ A₀)
    (hσm : ∑ j, Real.exp (4 * q * max ((n : ℝ) / l - (colorClassFinset σ j).card) 0) ≤ 5 * l) :
    ∑ τ ∈ nearGood A₀ q σ, Real.exp (-q * ((monoEdges τ \ monoEdges σ).card : ℝ))
      ≤ Real.exp (30 * ((n : ℝ) / l)) := by
  have hl := near_l_pos hR
  have N := near_num hR σ hσ_lo hσ_hi
  set VH := Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin l =>
        (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 7 ≤ m)
  set DE := (Fintype.piFinset fun _ : Fin l => Finset.range (A₀ + 1)) ×ˢ
        (Fintype.piFinset fun _ : Fin l => Finset.range (A₀ + 1))
  have hmap : ∀ τ ∈ nearGood A₀ q σ,
      (medMat 7 σ τ, (lightOut 7 σ τ, lightIn 7 σ τ)) ∈ VH ×ˢ DE := by
    intro τ hτ
    obtain ⟨-, hbd, -⟩ := (Finset.mem_filter.mp hτ).2
    have hrow : ∀ i, matRowSum (medMat 7 σ τ) i + lightOut 7 σ τ i ≤ A₀ := fun i =>
      (near_row_le σ τ i).trans (hσ_hi i)
    have hin : ∀ j, lightIn 7 σ τ j ≤ A₀ := fun j => by
      have h1 := near_col_sum (r₁ := 7) σ τ j
      have h2 := (hbd j).2
      omega
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · have h1 : medMat 7 σ τ i j ≤ matRowSum (medMat 7 σ τ) i :=
          Finset.single_le_sum (f := fun j => medMat 7 σ τ i j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
        have h2 := hrow i
        change medMat 7 σ τ i j < A₀ + 1
        omega
      · change medMat 7 σ τ i j = 0 ∨ 7 ≤ medMat 7 σ τ i j
        unfold medMat
        split_ifs with h
        · exact Or.inr h.2
        · exact Or.inl rfl
    · exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (by
        have := hrow i
        change lightOut 7 σ τ i < A₀ + 1
        omega)
    · exact Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (Nat.lt_succ_of_le (hin j))
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_product]
  have hfib : ∀ (H : Fin l → Fin l → ℕ) (de : (Fin l → ℕ) × (Fin l → ℕ)),
      (nearGood A₀ q σ).filter (fun τ => (medMat 7 σ τ, (lightOut 7 σ τ, lightIn 7 σ τ)) = (H, de))
        = nearFib A₀ q σ H de.1 de.2 := by
    intro H de
    unfold nearFib
    refine Finset.filter_congr fun τ _ => ?_
    rw [Prod.mk.injEq, Prod.ext_iff]
  simp_rw [hfib]
  refine (Finset.sum_le_sum fun H _ => near_fixedH N hl hσ_lo hσ_hi hσm H).trans ?_
  rw [← Finset.mul_sum]
  have h1 := near_marked_sum_le hR.hlog hR.hAl (fun i => (colorClassFinset σ i).card) hσ_hi
  have h2 : (2 : ℝ) ≤ Real.exp (10 * ((n : ℝ) / l)) := by
    linarith [Real.add_one_le_exp (10 * ((n : ℝ) / l)), N.hs, N.hlam]
  calc _ ≤ Real.exp (20 * ((n : ℝ) / l)) * Real.exp (10 * ((n : ℝ) / l)) := by
        gcongr; exact h1.trans h2
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-! ### Part 8: Unordered partitions -/

/-- A partition into `l` classes is the family of colour classes of some map. -/
theorem near_exists_map {n l : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (hP : P.parts.card = l) :
    ∃ τ : Fin n → Fin l, Function.Injective (colorClassFinset τ) ∧
      Finset.univ.image (colorClassFinset τ) = P.parts := by
  let E : P.parts ≃ Fin l := Finset.equivFinOfCardEq hP
  let τ : Fin n → Fin l := fun w => E ⟨P.part w, P.part_mem.mpr (Finset.mem_univ w)⟩
  have hc : ∀ j, colorClassFinset τ j = (E.symm j).1 := by
    intro j
    ext w
    simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and, τ]
    rw [← Equiv.eq_symm_apply, Subtype.ext_iff]
    exact P.part_eq_iff_mem (E.symm j).2
  refine ⟨τ, fun i j h => ?_, ?_⟩
  · rw [hc, hc] at h
    exact E.symm.injective (Subtype.ext h)
  · ext A
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hc]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (E.symm j).2, fun hA => ⟨E ⟨A, hA⟩, by simp⟩⟩

theorem near_sum_parts {n l : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {τ : Fin n → Fin l} (hinj : Function.Injective (colorClassFinset τ))
    (him : Finset.univ.image (colorClassFinset τ) = P.parts) {α : Type*} [AddCommMonoid α]
    (f : Finset (Fin n) → α) : ∑ A ∈ P.parts, f A = ∑ j, f (colorClassFinset τ j) := by
  rw [← him, Finset.sum_image fun i _ j _ h => hinj h]

theorem near_monoEdges_eq {n l : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {τ : Fin n → Fin l} (him : Finset.univ.image (colorClassFinset τ) = P.parts) :
    monoEdges τ = partE P := by
  unfold partE matchingEdges monoEdges
  rw [← him, Finset.image_biUnion]

/-- A near partition has an optimally oriented representative in `nearGood`. -/
theorem near_exists_good {n l A₀ : ℕ} {q : ℝ} (hR : NearReg n l A₀ q)
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {σ : Fin n → Fin l}
    (hσi : Function.Injective (colorClassFinset σ))
    (hσ : Finset.univ.image (colorClassFinset σ) = P₀.parts)
    (h₀ : NearClass l A₀ q (99 / 100) P₀) (h : NearClass l A₀ q (1 - 1 / 10 ^ 6) P)
    (hn : Near l P₀ P) :
    ∃ τ ∈ nearGood A₀ q σ, Finset.univ.image (colorClassFinset τ) = P.parts := by
  obtain ⟨τ, hτi, hτ⟩ := near_exists_map P h.card
  have hmemσ : ∀ i, colorClassFinset σ i ∈ P₀.parts := fun i =>
    hσ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hmemτ : ∀ i, colorClassFinset τ i ∈ P.parts := fun i =>
    hτ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hs : 0 < (n : ℝ) / l :=
    (near_num hR σ (fun i => h₀.lo _ (hmemσ i)) (fun i => h₀.hi _ (hmemσ i))).s0
  set t : ℝ := 85 / 100 * ((n : ℝ) / l) with ht
  have hmass : v3TwoLayerNearSumMass ⌈t⌉₊ σ τ = bigMass t P₀ P := by
    unfold bigMass v3TwoLayerNearSumMass
    rw [near_sum_parts hσi hσ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [near_sum_parts hτi hτ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hov : overlapMatrix σ τ i j = (colorClassFinset σ i ∩ colorClassFinset τ j).card := by
      unfold overlapMatrix colorClassFinset; rw [Finset.filter_and]
    rw [hov]
    simp only [Nat.ceil_le]
  have h2 : A₀ < 2 * ⌈t⌉₊ := by
    have h3 : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    have h4 := hR.hAs
    have h5 : (A₀ : ℝ) < 2 * (⌈t⌉₊ : ℝ) := by linarith
    exact_mod_cast h5
  obtain ⟨π, hπ⟩ := v3TwoLayerNearSum_exists_orient (δ := 1 / 10) h2 σ τ
    (fun i => h₀.hi _ (hmemσ i)) (fun i => h.hi _ (hmemτ i)) (by
      rw [hmass]; have h6 := hn; unfold Near at h6; rw [← ht] at h6; linarith)
  have hcl : ∀ j, colorClassFinset (fun w => π (τ w)) j = colorClassFinset τ (π.symm j) :=
    v3TwoLayerNearSum_class_perm τ π
  refine ⟨fun w => π (τ w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ, fun j => ?_, ?_⟩, ?_⟩
  · rw [hcl]; exact ⟨h.lo _ (hmemτ _), h.hi _ (hmemτ _)⟩
  · simp_rw [hcl]
    rw [Equiv.sum_comp π.symm (fun j => Real.exp (4 * q
      * max ((n : ℝ) / l - ((colorClassFinset τ j).card : ℝ)) 0))]
    have h7 := h.mom
    rwa [near_sum_parts hτi hτ] at h7
  · rw [← hτ]
    ext A
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hcl]
    exact ⟨fun ⟨j, hj⟩ => ⟨_, hj⟩, fun ⟨j, hj⟩ => ⟨π j, by simpa using hj⟩⟩

/-- Unordered partitions are counted once by any family of maps that represents them. -/
theorem near_transfer {n l : ℕ} (𝒯 : Finset (Finpartition (Finset.univ : Finset (Fin n))))
    (𝒢 : Finset (Fin n → Fin l)) (w : Finset (Sym2 (Fin n)) → ℝ) (hw : ∀ E, 0 ≤ w E)
    (hex : ∀ P ∈ 𝒯, ∃ τ ∈ 𝒢, Finset.univ.image (colorClassFinset τ) = P.parts) :
    ∑ P ∈ 𝒯, w (partE P) ≤ ∑ τ ∈ 𝒢, w (monoEdges τ) := by
  choose g hg1 hg2 using hex
  have hinj : Function.Injective fun P : 𝒯 => g P.1 P.2 := by
    intro P Q hPQ
    refine Subtype.ext (Finpartition.ext ?_)
    rw [← hg2 P.1 P.2, ← hg2 Q.1 Q.2]
    exact congrArg (fun τ => Finset.univ.image (colorClassFinset τ)) hPQ
  rw [← Finset.sum_attach]
  calc ∑ P ∈ 𝒯.attach, w (partE P.1) = ∑ P ∈ 𝒯.attach, w (monoEdges (g P.1 P.2)) :=
        Finset.sum_congr rfl fun P _ => by rw [near_monoEdges_eq (hg2 P.1 P.2)]
    _ = ∑ τ ∈ 𝒯.attach.image fun P : 𝒯 => g P.1 P.2, w (monoEdges τ) :=
        (Finset.sum_image (f := fun τ => w (monoEdges τ)) (g := fun P : 𝒯 => g P.1 P.2)
          fun P _ Q _ h => hinj h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr fun P _ => hg1 P.1 P.2) fun _ _ _ => hw _

/-- **Lemma 15.4 (near pairs), counting part.** -/
theorem seamNear : SeamNear := by
  intro n l A₀ q hR P₀ h₀
  obtain ⟨σ, hσi, hσ⟩ := near_exists_map P₀ h₀.card
  have hmem : ∀ i, colorClassFinset σ i ∈ P₀.parts := fun i =>
    hσ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hmain := near_oriented_sum_le hR σ (fun i => h₀.lo _ (hmem i)) (fun i => h₀.hi _ (hmem i))
    (by have h1 := h₀.mom; rwa [near_sum_parts hσi hσ] at h1)
  rw [near_monoEdges_eq hσ] at hmain
  refine le_trans (near_transfer _ (nearGood A₀ q σ)
    (fun E => Real.exp (-q * ((E \ partE P₀).card : ℝ))) (fun _ => (Real.exp_pos _).le) ?_) hmain
  intro P hP
  have hP2 := (Finset.mem_filter.mp hP).2
  exact near_exists_good hR hσi hσ h₀ hP2.1 hP2.2

/-- The numerical hypotheses `NearReg` are satisfiable, so `SeamNear` is not vacuous on their
account: take `log l ≈ 10^{12}`, `s = ⌈12 log l⌉` and `q = 2 log l / s`. -/
theorem nearReg_exists : ∃ (n l A₀ : ℕ) (q : ℝ), NearReg n l A₀ q := by
  obtain ⟨l, hl⟩ := exists_nat_ge (Real.exp ((10 : ℝ) ^ 12))
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le (Real.exp_pos _) hl
  have hlog : (10 : ℝ) ^ 12 ≤ Real.log l := (Real.le_log_iff_exp_le hl0).mpr hl
  set lam := Real.log (l : ℝ)
  have hlam : 0 < lam := lt_of_lt_of_le (by norm_num) hlog
  set s := ⌈12 * lam⌉₊
  have hs1 : 12 * lam ≤ (s : ℝ) := Nat.le_ceil _
  have hs2 : (s : ℝ) < 12 * lam + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs0 : (0 : ℝ) < s := by linarith
  have hns : ((l * s : ℕ) : ℝ) / l = s := by push_cast; field_simp
  refine ⟨l * s, l, s, 2 * lam / s, hlog, ?_, ?_, by positivity, ?_, ?_⟩
  · rw [hns]; linarith
  · have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ lam / 1000)
    have h2 : 13 * lam ≤ (lam / 1000) ^ 2 / 2 := by nlinarith
    have h3 : 0 ≤ lam / 1000 := by positivity
    linarith
  · rw [div_le_iff₀ hs0]; linarith
  · rw [hns, div_mul_cancel₀ _ hs0.ne', sub_self, abs_zero]; norm_num

end ChiGnpE2E.Corr
