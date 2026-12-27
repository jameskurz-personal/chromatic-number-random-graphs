module

public import ChiGnpE2E.V3CoreNumerics
import Mathlib.Tactic

/-!
# Size relations for a core

Consequences of `V3CoreGeo` for the cap, the edge counts and the density.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

structure V3CoreB (ζ : ℝ) (n : ℕ) (p : ℝ) (A₀ v l v' U M : ℕ) (b : Fin l → ℕ) : Prop where
  geo : V3CoreGeo ζ n p v l v' U M
  A1 : 1 ≤ A₀
  As : (v : ℝ) / l + v3H p ≤ A₀
  Ah : (A₀ : ℝ) ≤ (v : ℝ) / l + 3 * v3L n
  Ab : (A₀ : ℝ) ≤ (1 + 1 / 10000) * ((v' : ℝ) / l)
  A5 : (A₀ : ℝ) ≤ 5 * v3L n ^ 2
  A8 : (A₀ : ℝ) ^ 8 ≤ (v' : ℝ) / (2 * (10 : ℝ) ^ 12)
  Al : (A₀ : ℝ) ≤ (l : ℝ) ^ (1 / 100 : ℝ)
  Av : (A₀ : ℝ) ^ 2 ≤ (v' : ℝ) ^ (1 / 10 : ℝ)
  lA : Real.log A₀ ≤ ζ * v3L n
  lL : Real.log (3 * v3L n ^ 2) ≤ ζ * v3L n
  poly : 10 ^ 9 * v3L n ^ 20 ≤ ζ * Real.sqrt n
  v2 : 20000 ≤ v'
  l2 : 2 ≤ l
  s4 : 10 ^ 4 ≤ (v' : ℝ) / l
  l5 : 10 ^ 5 ≤ Real.log l
  F : ((∑ i, (b i).choose 2 : ℕ) : ℝ) ≤ 3 * n * v3L n ^ 2
  FU : 8 * ∑ i, (b i).choose 2 ≤ U
  q0 : 0 < -Real.log (1 - (M : ℝ) / U)
  qz : -Real.log (1 - (M : ℝ) / U) ≤ ζ
  q9 : 99 / 100 * v3q p ≤ -Real.log (1 - (M : ℝ) / U)
  q1 : -Real.log (1 - (M : ℝ) / U) ≤ 101 / 100 * v3q p
  ps : (M : ℝ) / U / (1 - (M : ℝ) / U) ≤ 10 / v3L n
  ps0 : 0 < (M : ℝ) / U / (1 - (M : ℝ) / U)
  pq : (M : ℝ) / U / (1 - (M : ℝ) / U) ≤ 2 * -Real.log (1 - (M : ℝ) / U)

theorem v3_core_sizes {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 1000) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    ∀ A₀ : ℕ, A₀ = v3ACut n p ∨ A₀ = v3ACut n p - 1 → ∀ v l (b : Fin l → ℕ), V3Prof n p A₀ v l b →
    ∀ v' U M : ℕ, V3CorePt n p v l v' U M → V3CoreB ζ n p A₀ v l v' U M b := by
  obtain ⟨Λ₀, h0, hgeo⟩ := v3_core_geo hζ (hζ1.trans (by norm_num))
  obtain ⟨Λ₁, _, hΛ₁⟩ := v3_poly_exp 20 (10 ^ 9 / ζ) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨Λ₂, _, hΛ₂⟩ := v3_poly_exp 4 25 (show (0 : ℝ) < ζ / 2 by positivity)
  obtain ⟨Λ₃, _, hΛ₃⟩ := v3_poly_exp 2 5 (show (0 : ℝ) < ζ by positivity)
  refine ⟨max (max Λ₀ (10 ^ 6 / ζ)) (max Λ₁ (max Λ₂ Λ₃)), h0.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun n p h A₀ hA v l b hb v' U M hc => ?_⟩
  have hbig := h.big
  have g := hgeo n p (h.mono ((le_max_left _ _).trans (le_max_left _ _))) v l v' U M hc
  have hLζ : 10 ^ 6 / ζ ≤ v3L n := ((le_max_right _ _).trans (le_max_left _ _)).trans hbig
  have hP := hΛ₁ _ (((le_max_left _ _).trans (le_max_right _ _)).trans hbig)
  have hP2 := hΛ₂ _ ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hbig)
  have hP3 := hΛ₃ _ ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hbig)
  clear hΛ₁ hΛ₂ hΛ₃ hgeo hbig
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hLζ' : 10 ^ 6 ≤ v3L n * ζ := (div_le_iff₀ hζ).mp hLζ
  have hL9 : 10 ^ 9 ≤ v3L n := by
    have := mul_le_mul_of_nonneg_left hζ1 hL.le; linarith only [this, hLζ']
  have hsq : Real.sqrt n = Real.exp (1 / 2 * v3L n) := by
    conv_lhs => rw [h.nexp, ← Real.exp_half]
    congr 1; ring
  have hpoly : 10 ^ 9 * v3L n ^ 20 ≤ ζ * Real.sqrt n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hζ] at hP; rw [hsq]; linarith only [hP]
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL4]) hij
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
  have hsqL : 10 ^ 12 * v3L n ^ 20 ≤ Real.sqrt n := by
    have := mul_le_mul_of_nonneg_right hζ1 hs0.le; linarith only [this, hpoly]
  have hs1 : 10 ^ 12 ≤ Real.sqrt n := by linarith only [hsqL, hpow1 20]
  have hnL : 10 ^ 24 * v3L n ^ 20 ≤ n := by
    have := mul_le_mul hsqL hs1 (by positivity) hs0.le; rw [hss] at this; linarith only [this]
  have hl0 : 0 < (l : ℝ) := by have := hc.l1; positivity
  have hv'0 : 0 < (v' : ℝ) := by linarith only [g.nv, hn]
  obtain ⟨hb1, hb2⟩ := abs_le.mp hc.band
  have hAa : (A₀ : ℝ) ≤ v3ACut n p := by rcases hA with rfl | rfl; exacts [le_rfl, by exact_mod_cast Nat.sub_le _ _]
  have hAa' : (v3ACut n p : ℝ) - 1 ≤ A₀ := by
    have := h.a100
    rcases hA with rfl | rfl
    · linarith only
    · rw [Nat.cast_sub (by omega)]; simp
  have hA5 : (A₀ : ℝ) ≤ 5 * v3L n ^ 2 := hAa.trans h.a3
  have hH2 := h.H2
  have hAs : (v : ℝ) / l + v3H p ≤ A₀ := by linarith only [hAa', h.a1, hb2, h.H1, hL9]
  have hAh : (A₀ : ℝ) ≤ (v : ℝ) / l + 3 * v3L n := by linarith only [hAa, h.a2, hb1, hH2, hL9]
  have hA0 : (0 : ℝ) < A₀ := by linarith only [hAs, g.s2, g.sL, h.H0, sq_nonneg (v3L n)]
  have hA1 : 1 ≤ A₀ := Nat.cast_pos.mp hA0
  have hL2 : 10 ^ 9 * v3L n ≤ v3L n ^ 2 := by nlinarith only [hL9]
  have hlA : Real.log A₀ ≤ ζ * v3L n := (Real.log_le_iff_le_exp hA0).mpr (hA5.trans hP3)
  have hl9 := g.ll
  have hF : ((∑ i, (b i).choose 2 : ℕ) : ℝ) ≤ 3 * n * v3L n ^ 2 := by
    push_cast
    have h1 : ∀ i, ((b i).choose 2 : ℝ) ≤ b i * (5 / 2 * v3L n ^ 2) := by
      intro i
      rw [choose_two_cast]
      have h2 : (b i : ℝ) ≤ A₀ := by exact_mod_cast hb.hi i
      have h3 := mul_le_mul_of_nonneg_left (show ((b i : ℝ) - 1) / 2 ≤ 5 / 2 * v3L n ^ 2 by linarith only [h2, hA5])
        (Nat.cast_nonneg (α := ℝ) (b i))
      linarith only [h3]
    refine (sum_le_sum fun i _ => h1 i).trans ?_
    rw [← sum_mul]
    have h2 : ∑ i, (b i : ℝ) = v := by exact_mod_cast hb.sum
    have h3 : (v : ℝ) ≤ n := by exact_mod_cast hc.vn
    rw [h2]
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 5 / 2 * v3L n ^ 2 by positivity)
    have h5 : 0 ≤ (n : ℝ) * v3L n ^ 2 := by positivity
    linarith only [h4, h5]
  have hpU2 : (M : ℝ) / U ≤ 1 / 2 := by
    refine g.pU1.trans ?_
    rw [div_le_div_iff₀ hL (by norm_num)]; linarith only [hL4]
  have h1p : 1 / 2 ≤ 1 - (M : ℝ) / U := by linarith only [hpU2]
  have hqp : (M : ℝ) / U ≤ -Real.log (1 - (M : ℝ) / U) := by
    have := log_one_sub_le (show (M : ℝ) / U < 1 by linarith only [hpU2]); linarith only [this]
  have hps2 : (M : ℝ) / U / (1 - (M : ℝ) / U) ≤ 2 * ((M : ℝ) / U) := by
    rw [div_le_iff₀ (by linarith only [h1p])]
    have := mul_le_mul_of_nonneg_left h1p g.pU0.le; linarith only [this]
  have hqq : |-Real.log (1 - (M : ℝ) / U) - v3q p| ≤ v3q p / 100 := by
    refine g.qq.trans ?_
    have h1 : 1 / v3L n ≤ v3q p := by rw [div_le_iff₀ hL]; exact h.q1
    refine le_trans ?_ (div_le_div_of_nonneg_right h1 (by norm_num))
    rw [div_div, div_le_div_iff₀ hn (by positivity)]
    have h2 := hpow 2 20 (by norm_num)
    linarith only [hnL, h2, hpow1 20, show 4 * v3L n * (v3L n * 100) = 400 * v3L n ^ 2 by ring]
  obtain ⟨hq1, hq2⟩ := abs_le.mp hqq
  refine { geo := g, A1 := hA1, As := hAs, Ah := hAh, Ab := ?_, A5 := hA5, A8 := ?_, Al := ?_, Av := ?_, lA := hlA, lL := ?_,
           poly := hpoly, v2 := ?_, l2 := ?_, s4 := ?_, l5 := ?_, F := hF, FU := ?_, q0 := ?_, qz := ?_,
           q9 := by linarith only [hq1], q1 := by linarith only [hq2], ps := ?_, ps0 := ?_, pq := by linarith only [hps2, hqp] }
  · linarith only [hAh, g.s1, g.sL, hL2, hζ1, hL9]
  · rw [le_div_iff₀ (by positivity)]
    have h1 := pow_le_pow_left₀ hA0.le hA5 8
    linarith only [h1, hnL, g.nv, hpow 16 20 (by norm_num), hpow1 20, show (5 * v3L n ^ 2) ^ 8 = 390625 * v3L n ^ 16 by ring]
  · rw [Real.rpow_def_of_pos hl0]
    refine hA5.trans (hP3.trans (Real.exp_le_exp.mpr ?_))
    have := mul_le_mul_of_nonneg_right hζ1 hL.le
    linarith only [this, hl9, hL]
  · rw [Real.rpow_def_of_pos hv'0]
    have h1 := pow_le_pow_left₀ hA0.le hA5 2
    have h3 : v3L n - 1 ≤ Real.log v' := by
      have h4 := Real.log_le_log hn g.nv
      rw [Real.log_mul (by norm_num) hv'0.ne'] at h4
      have h5 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      unfold v3L; linarith only [h4, h5]
    refine le_trans ?_ (hP2.trans (Real.exp_le_exp.mpr ?_))
    · refine h1.trans_eq (by ring)
    · have := mul_le_mul_of_nonneg_right hζ1 hL.le
      linarith only [this, h3, hL9]
  · rw [Real.log_le_iff_le_exp (by positivity)]
    linarith only [hP3, sq_nonneg (v3L n)]
  · have : (20000 : ℝ) ≤ v' := by linarith only [g.nv, hnL, hpow1 20]
    exact_mod_cast this
  · have : (2 : ℝ) ≤ l := by
      have h1 := Real.log_le_sub_one_of_pos hl0
      linarith only [h1, hl9, hL9]
    exact_mod_cast this
  · linarith only [g.sL, hL2, hL9]
  · linarith only [hl9, hL9]
  · have h1 : ((8 * ∑ i, (b i).choose 2 : ℕ) : ℝ) ≤ U := by
      rw [Nat.cast_mul]; push_cast at hF ⊢
      have h2 := mul_le_mul_of_nonneg_left hnL hn.le
      have h3 := mul_le_mul_of_nonneg_left (hpow 2 20 (by norm_num)) hn.le
      have h4 : 0 ≤ (n : ℝ) * v3L n ^ 20 := by positivity
      linarith only [hF, hc.U1, h2, h3, h4]
    exact_mod_cast h1
  · linarith only [hqp, g.pU0]
  · have h1 := mul_le_mul_of_nonneg_left hLζ' h.q0.le
    have h2 := mul_le_mul_of_nonneg_right h.q5 hζ.le
    linarith only [hq2, h1, h2, h.q0, hζ]
  · refine hps2.trans ?_
    have h1 : 10 / v3L n = 2 * (5 / v3L n) := by ring
    rw [h1]; exact mul_le_mul_of_nonneg_left g.pU1 (by norm_num)
  · exact div_pos g.pU0 (by linarith only [h1p])

end ChiGnpE2E
