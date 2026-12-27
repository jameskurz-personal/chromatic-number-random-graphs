module

public import ChiGnpE2E.V3CorrList
import Mathlib.Tactic

/-!
# Long Lists of Large Cells (`V3CorrLong`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Case (iv) of Lemma 15.3 of Paper 13 v4. `jensen` bounds the total gain of the classes above `s₀`,
`long_term` is the exponent (178) of one list, and `list_long` sums over all lists by rows.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- **Jensen's inequality** for selected rows, as a tangent bound of the logarithm. If `r` rows are selected,
`r ≤ r₀`, and `e r₀ ≤ K`, where `K` bounds the sum of `e^{z}` over all rows, then the selected values of `z`
sum to at most `r₀ log (K / r₀)`. -/
theorem jensen {ι κ : Type*} [Fintype κ] {P : Finset ι} {f : ι → κ} (hf : Set.InjOn f P) {z : κ → ℝ}
    {K r₀ : ℝ} (hr₀ : 0 < r₀) (hP : (P.card : ℝ) ≤ r₀) (hK : ∑ c, Real.exp (z c) ≤ K)
    (h1 : 1 ≤ Real.log (K / r₀)) : ∑ x ∈ P, z (f x) ≤ r₀ * Real.log (K / r₀) := by
  have hK0 : 0 < K := by
    by_contra h
    have h2 : K / r₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hr₀.le
    have h3 : K = 0 := by
      refine le_antisymm (not_lt.mp h) ((Finset.sum_nonneg fun c _ => (Real.exp_pos _).le).trans hK)
    rw [h3, zero_div, Real.log_zero] at h1
    linarith
  set m := K / r₀ with hm
  have hm0 : 0 < m := div_pos hK0 hr₀
  have hterm : ∀ x ∈ P, z (f x) ≤ (Real.log m - 1) + m⁻¹ * Real.exp (z (f x)) := fun x _ => by
    have h2 := Real.log_le_sub_one_of_pos (show 0 < m⁻¹ * Real.exp (z (f x)) by positivity)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at h2
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have h3 : ∑ x ∈ P, Real.exp (z (f x)) ≤ K := by
    refine le_trans ?_ hK
    rw [← Finset.sum_image (f := fun c => Real.exp (z c)) hf]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => (Real.exp_pos _).le
  have h4 : (P.card : ℝ) * (Real.log m - 1) ≤ r₀ * (Real.log m - 1) :=
    mul_le_mul_of_nonneg_right hP (by linarith)
  have h5 : m⁻¹ * ∑ x ∈ P, Real.exp (z (f x)) ≤ m⁻¹ * K := by gcongr
  have h6 : m⁻¹ * K = r₀ := by rw [hm]; field_simp
  linarith

variable {n k l₁ l₂ : ℕ} {p q' : ℝ} {μ₁ μ₂ : Type} [Fintype μ₁] [Fintype μ₂]

namespace SZ

variable {w v₁ v₂ : ℕ} {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ} {b₁ : μ₂ → ℕ} {b₂ : μ₁ → ℕ}

/-- The gain of the classes above `s₀` in a list of total size `G = y w`. -/
theorem gain (S : SZ n k p) (hw1 : (9996 / 10000 : ℝ) * n ≤ w) (hM : Mom k n p t₁) (ht : ∀ c, t₁ c ≤ cap n p)
    {g : Fin l₁ × Fin l₂ → ℕ} (hg1 : ∀ x, g x ≤ t₁ x.1) {P : Finset (Fin l₁ × Fin l₂)}
    (hinj : Set.InjOn Prod.fst (P : Set (Fin l₁ × Fin l₂))) {G : ℕ} (hG : ∑ x ∈ P, g x ≤ G) (hG0 : 0 < G)
    (hGn : (G : ℝ) ≤ 9 / 10 * n) {τ : ℝ} (hτ : τ = 1 ∨ τ = 1 / 2) :
    ∑ x ∈ P, v3q p / 2 * g x * max ((g x : ℝ) - v3S0 n p) 0
      ≤ G * ((1 + 1 / 10 ^ 6) / (2 * v3H p * τ) * (Real.log (1 + 105 / 100 * Real.exp (v3H p * τ ^ 2 / 2))
        + Real.log (1 / (G / w)) + 6 / 10 ^ 4)) := by
  have hs := S.s0_pos
  have hsb := S.s0_big
  have hH := S.hH
  have hH0 := S.H_pos
  have hn := S.n_pos
  have hk := S.k_pos
  have hsH := S.s0_bigH
  have hq0 := S.q_pos
  have hτ0 : 0 < τ := by rcases hτ with rfl | rfl <;> norm_num
  have hw : (0 : ℝ) < w := by linarith
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG0
  set C := 1 + 105 / 100 * Real.exp (v3H p * τ ^ 2 / 2) with hC
  have hC3 : 32 / 10 ≤ C := by
    have h1 : 3 / 4 ≤ v3H p * τ ^ 2 / 2 := by rcases hτ with rfl | rfl <;> linarith
    have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    have h3 := Real.exp_le_exp.mpr h1
    rw [hC]; linarith
  -- `n ≈ k s₀`
  obtain ⟨s1, s2⟩ := S.s_bounds
  have hks : (n : ℝ) = (n : ℝ) / k * k := by field_simp
  have ks1 : (k : ℝ) * v3S0 n p ≤ (1 + 1 / 10 ^ 5) * n := by
    have : v3S0 n p ≤ (1 + 1 / 10 ^ 5) * ((n : ℝ) / k) := by linarith
    calc (k : ℝ) * v3S0 n p ≤ k * ((1 + 1 / 10 ^ 5) * ((n : ℝ) / k)) := by gcongr
      _ = _ := by field_simp
  have ks2 : (999 / 1000 : ℝ) * n ≤ k * v3S0 n p := by
    have : (999 / 1000 : ℝ) * ((n : ℝ) / k) ≤ v3S0 n p := by linarith
    calc (999 / 1000 : ℝ) * n = k * (999 / 1000 * ((n : ℝ) / k)) := by field_simp
      _ ≤ _ := by gcongr
  set P' := P.filter fun x => v3S0 n p ≤ (g x : ℝ) with hP'
  set z : Fin l₁ → ℝ := fun c => τ * max ((t₁ c : ℝ) - v3S0 n p) 0 with hz
  set r₀ := (G : ℝ) / v3S0 n p with hr₀
  have hr₀0 : 0 < r₀ := div_pos hGR hs
  have hcard : (P'.card : ℝ) ≤ r₀ := by
    rw [hr₀, le_div_iff₀ hs]
    calc (P'.card : ℝ) * v3S0 n p = ∑ _x ∈ P', v3S0 n p := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ P', (g x : ℝ) := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x ∈ P, (g x : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Nat.cast_nonneg _
      _ ≤ G := by exact_mod_cast hG
  have hKr : C * k / r₀ = C * (k * v3S0 n p / G) := by rw [hr₀]; field_simp
  have hrat1 : 11 / 10 ≤ (k : ℝ) * v3S0 n p / G := by rw [le_div_iff₀ hGR]; linarith
  have hrat2 : (k : ℝ) * v3S0 n p / G ≤ (1 / (G / w)) * (1 + 5 / 10 ^ 4) := by
    rw [one_div_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hGR.le
    linarith
  have hlogC : Real.log (C * k / r₀) = Real.log C + Real.log (k * v3S0 n p / G) := by
    rw [hKr, Real.log_mul (by positivity) (by positivity)]
  have hone : 1 ≤ Real.log (C * k / r₀) := by
    rw [Real.le_log_iff_exp_le (by rw [hKr]; positivity), hKr]
    have := Real.exp_one_lt_d9
    nlinarith
  have hlogle : Real.log (C * k / r₀) ≤ Real.log C + Real.log (1 / (G / w)) + 6 / 10 ^ 4 := by
    rw [hlogC]
    have h1 := Real.log_le_log (by positivity) hrat2
    rw [Real.log_mul (by positivity) (by norm_num)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 5 / 10 ^ 4 by norm_num)
    linarith
  have hJ := jensen (P := P') (f := Prod.fst) (hinj.mono (by exact_mod_cast Finset.filter_subset _ _)) (z := z)
    hr₀0 hcard (hM τ hτ) hone
  -- each term
  set d := (cap n p : ℝ) with hd
  have hdle : d ≤ (1 + 1 / 10 ^ 6) * v3S0 n p := by
    have := S.cap_cast
    have := S.aCut_loc.2.1
    rw [hd]; linarith
  have hterm : ∀ x ∈ P, v3q p / 2 * g x * max ((g x : ℝ) - v3S0 n p) 0
      ≤ if v3S0 n p ≤ (g x : ℝ) then v3q p / 2 * d / τ * z x.1 else 0 := by
    intro x _
    split_ifs with h1
    · have h2 : (g x : ℝ) ≤ t₁ x.1 := by exact_mod_cast hg1 x
      have h3 : (g x : ℝ) ≤ d := h2.trans (by rw [hd]; exact_mod_cast ht x.1)
      have h4 : max ((g x : ℝ) - v3S0 n p) 0 ≤ max ((t₁ x.1 : ℝ) - v3S0 n p) 0 :=
        max_le_max (by linarith) le_rfl
      calc _ ≤ v3q p / 2 * d * max ((t₁ x.1 : ℝ) - v3S0 n p) 0 := by gcongr
        _ = _ := by simp only [hz]; field_simp
    · rw [max_eq_right (by linarith), mul_zero]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hR0 : 0 ≤ Real.log C + Real.log (1 / (G / w)) + 6 / 10 ^ 4 := by linarith
  calc _ ≤ v3q p / 2 * d / τ * (r₀ * (Real.log C + Real.log (1 / (G / w)) + 6 / 10 ^ 4)) := by
        refine mul_le_mul_of_nonneg_left (hJ.trans ?_) (by positivity)
        gcongr
    _ ≤ v3q p / 2 * ((1 + 1 / 10 ^ 6) * v3S0 n p) / τ
          * (r₀ * (Real.log C + Real.log (1 / (G / w)) + 6 / 10 ^ 4)) := by gcongr
    _ = _ := by rw [S.q_eq, hr₀]; field_simp

/-- Lower bound for the falling factorial, with the full entropy term. -/
theorem desc_ent {w G : ℕ} (hG : G < w) :
    Real.exp (G * Real.log w - G - (w - G) * Real.log (1 - G / w) - Real.log w - 1)
      ≤ (w.descFactorial G : ℝ) := by
  have hw : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hwG : (0 : ℝ) < (w : ℝ) - G := by
    have : (G : ℝ) < w := by exact_mod_cast hG
    linarith
  have h1 := log_factorial_ge w
  have h2 := log_factorial_le (m := w - G) (by omega)
  have h3 : ((w - G : ℕ) : ℝ) = w - G := Nat.cast_sub hG.le
  rw [h3] at h2
  have h4 := Nat.factorial_mul_descFactorial hG.le
  have hf : (0 : ℝ) < ((w - G).factorial : ℝ) := by exact_mod_cast (w - G).factorial_pos
  have hd : (0 : ℝ) < (w.descFactorial G : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => by
      rw [h, mul_zero] at h4; exact w.factorial_ne_zero h4.symm
  have h5 : Real.log (w.factorial : ℝ) = Real.log ((w - G).factorial : ℝ) + Real.log (w.descFactorial G : ℝ) := by
    rw [← Real.log_mul hf.ne' hd.ne']; congr 1; exact_mod_cast h4.symm
  have h6 : Real.log ((w : ℝ) - G) = Real.log w + Real.log (1 - G / w) := by
    rw [← Real.log_mul hw.ne' (by rw [one_sub_div hw.ne']; positivity)]; congr 1; field_simp
  have h7 : Real.log ((w : ℝ) - G) ≤ Real.log w := Real.log_le_log hwG (by
    have : (0 : ℝ) ≤ G := Nat.cast_nonneg _
    linarith)
  rw [← Real.le_log_iff_exp_le hd]
  have h8 : ((w : ℝ) - G) * Real.log ((w : ℝ) - G) = (w - G) * Real.log w + (w - G) * Real.log (1 - G / w) := by
    rw [h6]; ring
  linarith

end SZ

end ChiGnpE2E.Corr
