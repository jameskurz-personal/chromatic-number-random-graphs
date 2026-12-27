module

public import ChiGnpE2E.V3FiberBounds
public import ChiGnpE2E.V3Removal
import Mathlib.Tactic

/-!
# Edge density after removing the pairs inside a small family

Uniform estimates over the edge window, and the probability that a set of
pairs is absent compared with the binomial weight and the constant `J₀`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- Sizes of the free pair set, uniformly over the window. -/
structure V3Dens (n : ℕ) (p : ℝ) (U M : ℕ) : Prop where
  U1 : (n : ℝ) ^ 2 / 5 ≤ U
  U2 : (U : ℝ) ≤ n.choose 2
  U3 : (n.choose 2 : ℝ) ≤ U + 25 * v3L n * Real.sqrt n
  UM : 4 * M ≤ U
  dens : |(M : ℝ) / U - p| ≤ 10 * Real.sqrt (v3L n) / n
  q : |-Real.log (1 - (M : ℝ) / U) - v3q p| ≤ 40 * Real.sqrt (v3L n) / n
  M0 : 0 < M

theorem v3_density : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p → ∀ M : ℕ,
    |(M : ℝ) - p * n.choose 2| ≤ v3L n * Real.sqrt (p * n.choose 2) →
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard (v3ACut n p) → Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id →
    (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3 → V3Dens n p (edgePairs n \ F.biUnion indepEdges).card M := by
  obtain ⟨Λ₁, h1, hΛ₁⟩ := v3_poly_exp 2 1000 (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨max Λ₁ (10 ^ 6), h1.trans (le_max_left _ _), fun n p h M hM F hF hd hFc => ?_⟩
  have hP := hΛ₁ _ ((le_max_left _ _).trans h.big)
  have hL6 : 10 ^ 6 ≤ v3L n := (le_max_right _ _).trans h.big
  have hL := h.L0
  have hn := h.n0
  have hsq : Real.sqrt n = Real.exp (1 / 2 * v3L n) := by
    conv_lhs => rw [h.nexp, ← Real.exp_half]
    congr 1; ring
  rw [← hsq] at hP
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  obtain ⟨hN1, hN2⟩ := v3_choose_two_bounds h.n2
  obtain ⟨hB, hBc, _⟩ := v3_force_size hF hd
  set B := F.biUnion indepEdges
  have hU := v3_rest_card hB
  have hBr : (B.card : ℝ) ≤ 25 * v3L n * Real.sqrt n := by
    rw [hBc]; push_cast
    have h2 := mul_le_mul h.choose2_le hFc (Nat.cast_nonneg _) (by positivity)
    refine h2.trans_eq ?_
    field_simp
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  set N : ℝ := (n.choose 2 : ℝ)
  set U : ℕ := (edgePairs n \ B).card
  have hLL : 1000 * v3L n ≤ Real.sqrt n := by
    have h2 : v3L n ≤ v3L n ^ 2 := le_self_pow₀ (by linarith only [hL6]) (by norm_num)
    linarith only [hP, h2]
  have hBn : (B.card : ℝ) ≤ n / 40 := by
    have h2 := mul_le_mul_of_nonneg_right hLL hsq0.le
    rw [hss] at h2; linarith only [hBr, h2]
  have hn1 : 1000 ≤ (n : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_right hLL hsq0.le
    rw [hss] at h2
    have h3 := mul_le_mul_of_nonneg_left (show 1 ≤ Real.sqrt n by linarith only [hLL, hL6]) (show 0 ≤ 1000 * v3L n by positivity)
    linarith only [h2, h3, hL6]
  have hnn : 1000 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hn1 hn.le
  have hU1 : (n : ℝ) ^ 2 / 5 ≤ U := by linarith only [hU, hN1, hBn, hnn]
  have hU0 : (0 : ℝ) < U := lt_of_lt_of_le (by positivity) hU1
  set r := Real.sqrt (v3L n)
  have hr0 : 0 < r := Real.sqrt_pos.mpr hL
  have hrr : r * r = v3L n := Real.mul_self_sqrt hL.le
  have hr1 : 1000 ≤ r := Real.le_sqrt_of_sq_le (by linarith only [hL6])
  have hw : v3L n * Real.sqrt (p * N) ≤ 3 / 2 * n * r := by
    have h2 : Real.sqrt (p * N) ≤ 3 / 2 * n / r := by
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity), sq r, hrr]
      have h3 := mul_le_mul_of_nonneg_right h.p4 (show 0 ≤ N by positivity)
      linarith only [h3, hN2, sq_nonneg (n : ℝ), show (3 / 2 * (n : ℝ)) ^ 2 = 9 / 4 * (n : ℝ) ^ 2 by ring]
    refine (mul_le_mul_of_nonneg_left h2 hL.le).trans_eq ?_
    rw [← hrr]; field_simp
  obtain ⟨hM1, hM2⟩ := abs_le.mp (hM.trans hw)
  have hpB : p * B.card ≤ n * r / 100 := by
    have h2 : p * B.card ≤ 1 * B.card := mul_le_mul_of_nonneg_right (h.ph.trans (by norm_num)) hB0
    have h3 := mul_le_mul_of_nonneg_left hr1 hn.le
    linarith only [h2, h3, hBn]
  have hpB0 : 0 ≤ p * B.card := mul_nonneg h.p0.le hB0
  have hdens : |(M : ℝ) / U - p| ≤ 10 * r / n := by
    rw [div_sub' hU0.ne', abs_div, abs_of_pos hU0, div_le_div_iff₀ hU0 hn]
    have h2 : |(M : ℝ) - U * p| ≤ 2 * n * r := by
      rw [show (M : ℝ) - U * p = (M - p * N) + p * B.card by rw [hU]; ring, abs_le]
      constructor <;> linarith only [hM1, hM2, hpB, hpB0, mul_pos hn hr0]
    have h3 := mul_le_mul_of_nonneg_right h2 hn.le
    have h4 := mul_le_mul_of_nonneg_left hU1 (show 0 ≤ 10 * r by positivity)
    linarith only [h3, h4]
  have hrn : 10 * r / n ≤ 1 / 1000 / v3L n := by
    rw [div_div, div_le_div_iff₀ hn (by positivity)]
    have h2 : r ≤ v3L n := by rw [← hrr]; exact le_mul_of_one_le_left hr0.le (by linarith only [hr1])
    have h3 := mul_le_mul_of_nonneg_right h2 hL.le
    have h4 := mul_le_mul_of_nonneg_right hP hsq0.le
    rw [hss] at h4
    have h5 := mul_le_mul_of_nonneg_left (show 1000 ≤ Real.sqrt n by linarith only [hLL, hL6]) (show 0 ≤ 1000 * v3L n ^ 2 by positivity)
    linarith only [h3, h4, h5, show v3L n * v3L n = v3L n ^ 2 by ring, sq_nonneg (v3L n)]
  have hiL : 1 / 1000 / v3L n ≤ 1 / 1000 := div_le_self (by norm_num) (by linarith only [hL6])
  obtain ⟨hd1, hd2⟩ := abs_le.mp hdens
  have hp100 : p ≤ 1 / 100 := by nlinarith only [h.p4, hL6, h.p0]
  have hpU : (M : ℝ) / U ≤ 1 / 50 := by linarith only [hd2, hrn, hiL, hp100]
  have hpU0 : 0 < (M : ℝ) / U := by
    have h2 : 1 / v3L n ≤ p := by rw [div_le_iff₀ hL]; exact h.p1
    have h3 : 1 / 1000 / v3L n = 1 / v3L n / 1000 := by ring
    have h4 : 0 < 1 / v3L n := by positivity
    linarith only [hd1, hrn, h2, h3, h4]
  refine { U1 := hU1, U2 := by linarith only [hU, hB0], U3 := by linarith only [hU, hBr], UM := ?_, dens := hdens, q := ?_, M0 := ?_ }
  · have h2 : (4 : ℝ) * M ≤ U := by
      rw [div_le_iff₀ hU0] at hpU; linarith only [hpU, hU0]
    exact_mod_cast h2
  · have h1 : ∀ x y δ : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ y → |x - y| ≤ δ → Real.log x - Real.log y ≤ 2 * δ := by
      intro x y δ hx hy hxy
      rw [← Real.log_div (by linarith only [hx]) (by linarith only [hy])]
      refine (Real.log_le_sub_one_of_pos (div_pos (by linarith only [hx]) (by linarith only [hy]))).trans ?_
      have hy0 : 0 < y := by linarith only [hy]
      rw [div_sub_one hy0.ne', div_le_iff₀ hy0]
      have h2 := (le_abs_self _).trans hxy
      have h4 := mul_le_mul_of_nonneg_left hy ((abs_nonneg _).trans hxy)
      linarith only [h2, h4]
    have h2 : |(1 - (M : ℝ) / U) - (1 - p)| ≤ 10 * r / n := by
      rw [show (1 - (M : ℝ) / U) - (1 - p) = -((M : ℝ) / U - p) by ring, abs_neg]; exact hdens
    have h3 := h1 _ _ _ (by linarith only [hpU]) (by linarith only [hp100]) h2
    have h4 := h1 _ _ _ (by linarith only [hp100]) (by linarith only [hpU]) (abs_sub_comm (1 - (M : ℝ) / U) (1 - p) ▸ h2)
    have h5 : 0 < 10 * r / n := by positivity
    have h6 : 40 * r / n = 4 * (10 * r / n) := by ring
    unfold v3q
    rw [h6, abs_le]
    constructor <;> linarith only [h3, h4, h5]
  · by_contra h0
    have : M = 0 := by omega
    rw [this] at hpU0; simp at hpU0

/-- Constants in the comparison with `J₀`. -/
theorem v3_J0_compare {ε : ℝ} (hε : 0 < ε) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p → ∀ U M : ℕ, V3Dens n p U M →
    ∀ x : ℕ, (n : ℝ) * (v3S0 n p - 4) / 2 ≤ x → (x : ℝ) ≤ n * (v3S0 n p + 4 * v3L n) / 2 →
    Real.exp (-v3q p * x - v3J0 n p - ε * v3D n p) ≤ ((U - x).choose M : ℝ) / (U.choose M : ℝ) ∧
      ((U - x).choose M : ℝ) / (U.choose M : ℝ) ≤ Real.exp (-v3q p * x - v3J0 n p + ε * v3D n p) := by
  obtain ⟨Λ₁, h1, hΛ₁⟩ := v3_poly_exp 8 (10 ^ 9) (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨max Λ₁ (max (10 ^ 6) ((10 ^ 5 / ε) ^ 2)), h1.trans (le_max_left _ _), fun n p h U M hU x hx1 hx2 => ?_⟩
  have hP := hΛ₁ _ ((le_max_left _ _).trans h.big)
  have hL6 : 10 ^ 6 ≤ v3L n := ((le_max_left _ _).trans (le_max_right _ _)).trans h.big
  have hLε : (10 ^ 5 / ε) ^ 2 ≤ v3L n := ((le_max_right _ _).trans (le_max_right _ _)).trans h.big
  have hL := h.L0
  have hn := h.n0
  have hD1 := h.D1
  have hD3 := h.D3
  have hs1 := h.s1
  have hs2 := h.s2
  have hs0 := h.s0
  have hp0 := h.p0
  have hsq : Real.sqrt n = Real.exp (1 / 2 * v3L n) := by
    conv_lhs => rw [h.nexp, ← Real.exp_half]
    congr 1; ring
  rw [← hsq] at hP
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL6]) hij
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL6])
  have hnL : 10 ^ 9 * v3L n ^ 8 * Real.sqrt n ≤ n := by
    have := mul_le_mul_of_nonneg_right hP hsq0.le; rwa [hss] at this
  have hnL' : 10 ^ 9 * v3L n ^ 8 ≤ n := by
    refine le_trans (le_mul_of_one_le_right (by positivity) ?_) hnL
    linarith only [hP, hpow1 8]
  obtain ⟨hN1, hN2⟩ := v3_choose_two_bounds h.n2
  set r := Real.sqrt (v3L n)
  have hr0 : 0 < r := Real.sqrt_pos.mpr hL
  have hrr : r * r = v3L n := Real.mul_self_sqrt hL.le
  have hrε : 10 ^ 5 ≤ ε * r := by
    have h2 : 10 ^ 5 / ε ≤ r := Real.le_sqrt_of_sq_le hLε
    rw [div_le_iff₀ hε] at h2; linarith only [h2]
  set s₀ := v3S0 n p
  set D := v3D n p
  set N : ℝ := (n.choose 2 : ℝ) with hNdef
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN1
  have hU0 : (0 : ℝ) < U := lt_of_lt_of_le (by positivity) hU.U1
  have hL2 : 10 ^ 6 * v3L n ≤ v3L n ^ 2 := by nlinarith only [hL6]
  have hs100 : 100 * v3L n ≤ s₀ := by linarith only [hs1, hL2, hL]
  have hx3 : (x : ℝ) ≤ 2 * n * v3L n ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left (show s₀ + 4 * v3L n ≤ 4 * v3L n ^ 2 by linarith only [hs2, hL2, hL]) hn.le
    linarith only [hx2, h2]
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hU4 : 4 ≤ U := by
    have h2 : (4 : ℝ) ≤ U := by
      refine le_trans ?_ hU.U1
      nlinarith only [hnL', hpow1 8]
    exact_mod_cast h2
  have h4x : 4 * x ≤ U := by
    have h2 : (4 : ℝ) * x ≤ U := by
      refine le_trans ?_ hU.U1
      have h3 := mul_le_mul_of_nonneg_left hnL' hn.le
      have h4 := mul_le_mul_of_nonneg_left (hpow 2 8 (by norm_num)) hn.le
      have h5 : 0 ≤ (n : ℝ) * v3L n ^ 8 := by positivity
      linarith only [hx3, h3, h4, h5]
    exact_mod_cast h2
  have h2M : 2 * M ≤ U := by have := hU.UM; omega
  obtain ⟨hlow, hhigh⟩ := v3_log_fixedM_avoid_bounds hU4 h4x h2M
  set pU := (M : ℝ) / U with hpU
  set qU := -Real.log (1 - pU)
  have hpU1 : pU ≤ 1 / 4 := by
    rw [hpU, div_le_iff₀ hU0]; have : (4 : ℝ) * M ≤ U := by exact_mod_cast hU.UM
    linarith only [this]
  have hpU0 : 0 < pU := div_pos (Nat.cast_pos.mpr hU.M0) hU0
  have hpos : (0 : ℝ) < ((U - x).choose M : ℝ) / (U.choose M : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  -- the linear term
  have hlin : |(qU - v3q p) * x| ≤ ε * D / 4 := by
    rw [abs_mul, abs_of_nonneg hx0]
    refine (mul_le_mul hU.q hx3 hx0 (by positivity)).trans ?_
    have e : 40 * r / n * (2 * n * v3L n ^ 2) = 80 * r * v3L n ^ 2 := by field_simp; ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left hD1 hε.le
    have h3 := mul_le_mul_of_nonneg_right hrε (show 0 ≤ r * v3L n ^ 2 by positivity)
    have h4 : ε * r * (r * v3L n ^ 2) = ε * v3L n ^ 3 := by rw [show ε * r * (r * v3L n ^ 2) = ε * (r * r) * v3L n ^ 2 by ring, hrr]; ring
    have h5 : 0 ≤ r * v3L n ^ 2 := by positivity
    linarith only [h2, h3, h4, h5]
  -- the quadratic term
  set X := (n : ℝ) * s₀ / 2 with hX
  have hX0 : 0 < X := by positivity
  have hJ : v3J0 n p = p / (1 - p) * X ^ 2 / (2 * N) := rfl
  have hpp : |pU / (1 - pU) - p / (1 - p)| ≤ 40 * r / n := by
    have h2 : 0 < 1 - pU := by linarith only [hpU1]
    have h3 : 0 < 1 - p := by linarith only [h.ph]
    have e : pU / (1 - pU) - p / (1 - p) = (pU - p) / ((1 - pU) * (1 - p)) := by field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos h2 h3), div_le_iff₀ (mul_pos h2 h3)]
    refine hU.dens.trans ?_
    have h4 : (1 : ℝ) / 4 ≤ (1 - pU) * (1 - p) := by
      have := mul_le_mul (show (3 : ℝ) / 4 ≤ 1 - pU by linarith only [hpU1]) (show (1 : ℝ) / 2 ≤ 1 - p by linarith only [h.ph]) (by norm_num) h2.le
      linarith only [this]
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 40 * r / n by positivity)
    refine le_trans (le_of_eq (by ring)) h5
  have hX2 : X ^ 2 / (2 * N) ≤ s₀ ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), hX]
    have h2 := mul_le_mul_of_nonneg_left hN1 (sq_nonneg s₀)
    linarith only [h2, show ((n : ℝ) * s₀ / 2) ^ 2 * 2 = s₀ ^ 2 * ((n : ℝ) ^ 2 / 4) * 2 by ring]
  have hps : p / (1 - p) ≤ 8 / v3L n := by
    have h3 : 0 < 1 - p := by linarith only [h.ph]
    rw [div_le_div_iff₀ h3 hL]
    linarith only [h.p4, h.ph]
  have hps0 : 0 < p / (1 - p) := div_pos hp0 (by linarith only [h.ph])
  -- compare (x² or x(x-1)) / (2U) with X² / (2N)
  have hrat : ∀ y : ℝ, |y - X ^ 2| ≤ 8 * n * v3L n * X → |pU / (1 - pU) * (y / (2 * U)) - v3J0 n p| ≤ ε * D / 4 := by
    intro y hy
    have hUN : X ^ 2 / (2 * U) - X ^ 2 / (2 * N) ≤ 1 ∧ 0 ≤ X ^ 2 / (2 * U) - X ^ 2 / (2 * N) := by
      have h2 : X ^ 2 / (2 * U) - X ^ 2 / (2 * N) = X ^ 2 * (N - U) / (2 * U * N) := by field_simp
      rw [h2]
      constructor
      · rw [div_le_one (by positivity)]
        have h3 : N - U ≤ 25 * v3L n * Real.sqrt n := by linarith only [hU.U3]
        have h4 : X ^ 2 ≤ (n : ℝ) ^ 2 * v3L n ^ 4 := by
          have h5 : X ≤ n * v3L n ^ 2 := by rw [hX]; have := mul_le_mul_of_nonneg_left hs2 hn.le; linarith only [this]
          refine (pow_le_pow_left₀ hX0.le h5 2).trans_eq (by ring)
        have h5 := mul_le_mul h4 h3 (sub_nonneg.mpr hU.U2) (by positivity)
        have h6 : (n : ℝ) ^ 2 / 5 * ((n : ℝ) ^ 2 / 4) ≤ U * N := mul_le_mul hU.U1 hN1 (by positivity) hU0.le
        have h7 : 25 * v3L n ^ 5 * Real.sqrt n ≤ n / 100 := by
          have h8 := mul_le_mul_of_nonneg_right (hpow 5 8 (by norm_num)) hsq0.le
          have h9 : 0 ≤ v3L n ^ 8 * Real.sqrt n := by positivity
          linarith only [h8, h9, hnL]
        have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (n : ℝ))
        have h9 : (n : ℝ) ^ 2 * n ≤ (n : ℝ) ^ 4 := by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ n by linarith only [hnL', hpow1 8]) (show 0 ≤ (n : ℝ) ^ 3 by positivity)
          linarith only [this, show (n : ℝ) ^ 3 * n = (n : ℝ) ^ 4 by ring, show (n : ℝ) ^ 2 * n = (n : ℝ) ^ 3 by ring]
        linarith only [h5, h6, h8, h9, show 0 ≤ (n : ℝ) ^ 4 by positivity]
      · exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hU.U2)) (by positivity)
    have hyU : |y / (2 * U) - X ^ 2 / (2 * U)| ≤ 20 * v3L n * s₀ := by
      rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 * U by positivity), div_le_iff₀ (by positivity)]
      refine hy.trans ?_
      have h2 := mul_le_mul_of_nonneg_left hU.U1 (show 0 ≤ 40 * v3L n * s₀ by positivity)
      have h3 : 0 ≤ v3L n * s₀ * (n : ℝ) ^ 2 := by positivity
      rw [hX]; linarith only [h2, h3]
    have hA : |y / (2 * U) - X ^ 2 / (2 * N)| ≤ 21 * v3L n * s₀ := by
      have h2 := abs_le.mp hyU
      have h3 : 1 ≤ v3L n * s₀ := one_le_mul_of_one_le_of_one_le (by linarith only [hL6]) (by linarith only [hs100, hL6])
      rw [abs_le]; constructor <;> linarith only [h2.1, h2.2, h3, hUN.1, hUN.2]
    have hYb : |y / (2 * U)| ≤ s₀ ^ 2 := by
      have h2 := abs_le.mp hA
      have h3 : 0 ≤ X ^ 2 / (2 * N) := by positivity
      have h4 := mul_le_mul_of_nonneg_right hs100 hs0.le
      rw [abs_le]; constructor <;> linarith only [h2.1, h2.2, h3, h4, hX2, show s₀ * s₀ = s₀ ^ 2 by ring]
    have e : pU / (1 - pU) * (y / (2 * U)) - v3J0 n p = (pU / (1 - pU) - p / (1 - p)) * (y / (2 * U)) + p / (1 - p) * (y / (2 * U) - X ^ 2 / (2 * N)) := by
      rw [hJ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hps0]
    have t1 := mul_le_mul hpp hYb (abs_nonneg _) (by positivity)
    have t2 := mul_le_mul hps hA (abs_nonneg _) (by positivity)
    have t3 : 40 * r / n * s₀ ^ 2 ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hn]
      have h2 := pow_le_pow_left₀ hs0.le hs2 2
      have h3 : r ≤ v3L n := by rw [← hrr]; exact le_mul_of_one_le_left hr0.le (Real.one_le_sqrt.mpr (by linarith only [hL6]))
      have h4 := mul_le_mul h3 h2 (sq_nonneg _) hL.le
      linarith only [h4, hnL', hpow 5 8 (by norm_num), hpow1 8, show v3L n * (2 * v3L n ^ 2) ^ 2 = 4 * v3L n ^ 5 by ring]
    have t4 : 8 / v3L n * (21 * v3L n * s₀) = 168 * s₀ := by field_simp; norm_num
    rw [t4] at t2
    have t5 : 400 * v3L n ^ 2 ≤ ε * D / 4 := by
      have h2 := mul_le_mul_of_nonneg_left hD1 hε.le
      have h3 : 10 ^ 5 ≤ ε * v3L n := by
        have h4 : r ≤ v3L n := by rw [← hrr]; exact le_mul_of_one_le_left hr0.le (Real.one_le_sqrt.mpr (by linarith only [hL6]))
        exact hrε.trans (mul_le_mul_of_nonneg_left h4 hε.le)
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (v3L n))
      linarith only [h2, h4, sq_nonneg (v3L n), show ε * v3L n * v3L n ^ 2 = ε * v3L n ^ 3 by ring]
    linarith only [t1, t2, t3, t5, hs2, hpow1 2]
  have hxX : |(x : ℝ) - X| ≤ 2 * n * v3L n := by
    have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ v3L n by linarith only [hL6]) hn.le
    rw [abs_le, hX]; constructor <;> linarith only [hx1, hx2, h2, hn]
  have hXn : (n : ℝ) ≤ X := by
    rw [hX]; have := mul_le_mul_of_nonneg_left (show 2 ≤ s₀ by linarith only [hs100, hL6]) hn.le; linarith only [this]
  obtain ⟨hxa, hxb⟩ := abs_le.mp hxX
  have hxsum : (x : ℝ) + X ≤ 3 * X := by
    have h2 : 4 * n * v3L n ≤ X := by
      rw [hX]; have := mul_le_mul_of_nonneg_left hs100 hn.le; have h3 := mul_pos hn hL; linarith only [this, h3]
    linarith only [hxb, h2, mul_pos hn hL]
  have hx2d : |(x : ℝ) ^ 2 - X ^ 2| ≤ 6 * n * v3L n * X := by
    rw [show (x : ℝ) ^ 2 - X ^ 2 = (x - X) * (x + X) by ring, abs_mul, abs_of_nonneg (show 0 ≤ (x : ℝ) + X by linarith only [hx0, hX0])]
    refine (mul_le_mul hxX hxsum (by linarith only [hx0, hX0]) (by positivity)).trans_eq (by ring)
  have hnLX : 0 ≤ n * v3L n * X := by positivity
  have hq1 := hrat ((x : ℝ) ^ 2) (hx2d.trans (by linarith only [hnLX]))
  have hq2 := hrat ((x : ℝ) * (x - 1)) (by
    have h2 := abs_le.mp hx2d
    have h3 : (x : ℝ) ≤ n * v3L n * X := by
      have h4 : (1 : ℝ) ≤ n * v3L n := one_le_mul_of_one_le_of_one_le (by linarith only [hnL', hpow1 8]) (by linarith only [hL6])
      have h5 := mul_le_mul_of_nonneg_right h4 hX0.le
      have h6 : 2 * X ≤ n * v3L n * X := by
        have h7 : (2 : ℝ) ≤ n * v3L n := by
          have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ n by linarith only [hnL', hpow1 8]) hL.le; linarith only [this, hL6]
        exact mul_le_mul_of_nonneg_right h7 hX0.le
      linarith only [hxsum, h6]
    rw [abs_le]; constructor <;> linarith only [h2.1, h2.2, h3, hx0, hnLX, show (x : ℝ) * (x - 1) = (x : ℝ) ^ 2 - x by ring])
  obtain ⟨g1, g2⟩ := abs_le.mp hlin
  have hcub : 8 * pU * (x : ℝ) ^ 3 / (U : ℝ) ^ 2 ≤ ε * D / 4 := by
    have h2 : (x : ℝ) ^ 3 ≤ 8 * (n : ℝ) ^ 3 * v3L n ^ 6 := (pow_le_pow_left₀ hx0 hx3 3).trans_eq (by ring)
    have h3 : ((n : ℝ) ^ 2 / 5) ^ 2 ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hU.U1 2
    have h4 : 8 * pU * (x : ℝ) ^ 3 / (U : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h5 : 8 * pU * (x : ℝ) ^ 3 ≤ 2 * (8 * (n : ℝ) ^ 3 * v3L n ^ 6) := mul_le_mul (by linarith only [hpU1]) h2 (by positivity) (by norm_num)
      have h6 := mul_le_mul_of_nonneg_left hnL' (show 0 ≤ (n : ℝ) ^ 3 by positivity)
      have h7 := mul_le_mul_of_nonneg_left (hpow 6 8 (by norm_num)) (show 0 ≤ (n : ℝ) ^ 3 by positivity)
      have h8 : 0 ≤ (n : ℝ) ^ 3 * v3L n ^ 8 := by positivity
      linarith only [h3, h5, h6, h7, h8, show ((n : ℝ) ^ 2 / 5) ^ 2 = (n : ℝ) ^ 3 * n / 25 by ring]
    have h5 := mul_le_mul_of_nonneg_left hD1 hε.le
    have h6 : 10 ^ 5 ≤ ε * v3L n := by
      have h4 : r ≤ v3L n := by rw [← hrr]; exact le_mul_of_one_le_left hr0.le (Real.one_le_sqrt.mpr (by linarith only [hL6]))
      exact hrε.trans (mul_le_mul_of_nonneg_left h4 hε.le)
    have h7 := mul_le_mul_of_nonneg_left (hpow 1 3 (by norm_num)) hε.le
    rw [pow_one] at h7
    linarith only [h4, h5, h6, h7]
  obtain ⟨j1, j2⟩ := abs_le.mp hq1
  obtain ⟨j3, j4⟩ := abs_le.mp hq2
  have hDε : 0 < ε * D := mul_pos hε h.D0
  constructor
  · rw [← Real.le_log_iff_exp_le hpos]
    linarith only [hlow, g2, j2, hcub, hDε, show (qU - v3q p) * x = qU * x - v3q p * x by ring]
  · rw [← Real.log_le_iff_le_exp hpos]
    linarith only [hhigh, g1, j3, hDε, show (qU - v3q p) * x = qU * x - v3q p * x by ring]

end ChiGnpE2E
