module

public import ChiGnpE2E.V3CorrDraws
import Mathlib.Tactic

/-!
# The Normal Limit at Interior Phases (`V3CorrInterior`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proposition 16.4 of Paper 13 v4 (Theorem 1.11(a), logarithmic side): if `H → ∞` and the phase
`log μ_{α₊} / L` stays in a compact subset of `(0, 1)`, then `(𝔉_k - E 𝔉_k) / A → N(0, 1)`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- (143) for large `H`: the fitting price is at most `n^{5 / H³}`. -/
theorem Qinv_H (S : SZ n k p) {u : ℕ} (hu : u ≤ v3ACut n p) :
    (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ ≤ Real.exp (5 / v3H p ^ 3 * v3L n) := by
  have hroom := S.room
  have hn := S.n_pos
  have hs := S.s0_pos
  have hH := S.hH
  have hH0 := S.H_pos
  have hL := S.L_pos
  have hsb := S.s0_big
  have e0 : v3ACut n p * (m0 n p + 1) = v3ACut n p * m0 n p + v3ACut n p := by ring
  refine (S.Qinv_gen (c := v3ACut n p * m0 n p) (u := u) (by omega)).2.trans (Real.exp_le_exp.mpr ?_)
  have hm := S.m0_bounds.1
  have hν : nu (v3H p) ≤ 1 / v3H p ^ 4 := min_le_left _ _
  have hν0 := S.nu_bounds.1
  have ha : (v3ACut n p : ℝ) ≤ 1001 / 1000 * v3S0 n p := by
    have := S.aCut_loc.2.1; have := S.s0_bigH; linarith
  have hur : (u : ℝ) ≤ v3ACut n p := by exact_mod_cast hu
  set a : ℝ := (v3ACut n p : ℝ)
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have h1 : 2 * (u : ℝ) * ((v3ACut n p * m0 n p : ℕ) + u) / n ≤ 2 * a ^ 2 * m0 n p / n + 2 * a ^ 2 / n := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hn.le
    push_cast
    calc 2 * (u : ℝ) * (a * m0 n p + u) ≤ 2 * a * (a * m0 n p + a) := by gcongr
      _ = _ := by ring
  have ha2 : a ^ 2 ≤ 101 / 100 * v3S0 n p ^ 2 := by
    calc a ^ 2 ≤ (1001 / 1000 * v3S0 n p) ^ 2 := by gcongr
      _ ≤ _ := by have := pow_pos hs 2; nlinarith
  have h2 : 2 * a ^ 2 * m0 n p / n ≤ 202 / 100 * (v3S0 n p * (1 / v3H p ^ 4)) := by
    rw [div_le_iff₀ hn]
    calc 2 * a ^ 2 * m0 n p ≤ 2 * (101 / 100 * v3S0 n p ^ 2) * (n * (1 / v3H p ^ 4) / v3S0 n p) := by
          gcongr
          exact hm.trans (by gcongr)
      _ = _ := by field_simp; ring
  have h3 : v3S0 n p * (1 / v3H p ^ 4) ≤ 2 * (v3L n / v3H p ^ 3) := by
    calc _ ≤ 2 * v3H p * v3L n * (1 / v3H p ^ 4) := by gcongr; exact S.s0_bounds.2
      _ = _ := by field_simp
  have h4 : 2 * a ^ 2 / n ≤ 1 / 100 := by
    rw [div_le_iff₀ hn]
    have := S.s0_sq_le; have := pow_pos hs 2; nlinarith
  have h5 : 1 ≤ v3L n / v3H p ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have := S.Hpow (i := 3) (by norm_num); have := pow_pos hH0 3; linarith
  have e : 5 / v3H p ^ 3 * v3L n = 5 * (v3L n / v3H p ^ 3) := by ring
  rw [e]; linarith

end SZ

namespace CSeq

variable {N K : ℕ → ℕ} {P : ℕ → ℝ}

theorem inv_H3 (hH : Tendsto (fun j => v3H (P j)) atTop atTop) {C : ℝ} :
    Tendsto (fun j => C / v3H (P j) ^ 3) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => v3H (P j) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hH
  have h2 := h1.inv_tendsto_atTop.const_mul C
  rw [mul_zero] at h2
  exact h2.congr fun j => by rw [Pi.inv_apply, div_eq_mul_inv]

/-- Powers of `L` against `n^c`, and `H` against `L`. -/
theorem poly_ev (Q : CSeq N K P) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j in atTop, v3L (N j) ^ 100 ≤ Real.exp (c / 100 * v3L (N j)) ∧ v3H (P j) ≤ c / 1000 * v3L (N j) := by
  have h1 : Tendsto (fun x : ℝ => x ^ 100 * Real.exp (-(c / 100) * x)) atTop (𝓝 0) := by
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 100
    have h2 : Tendsto (fun x : ℝ => c / 100 * x) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
    have h3 := (this.comp h2).const_mul ((100 / c) ^ 100)
    rw [mul_zero] at h3
    refine h3.congr fun x => ?_
    simp only [Function.comp]
    rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow]
    have : 100 / c * (c / 100) = 1 := by field_simp
    rw [this, one_pow, one_mul]; congr 2; ring
  have h2 := (h1.comp Q.hL).eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have h3 := Q.hL.eventually_ge_atTop ((1000 / c) ^ 2)
  filter_upwards [h2, h3] with j j1 j2
  have S := Q.S j
  have hL := S.L_pos
  constructor
  · have j1' : v3L (N j) ^ 100 * Real.exp (-(c / 100) * v3L (N j)) ≤ 1 := j1
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at j1'
    exact j1'
  · have h4 := S.Hpow (i := 2) (by norm_num)
    have hH0 := S.H_pos
    -- `H ≤ √L` and `√L ≤ (c / 1000) L`
    have h5 : v3H (P j) ^ 2 ≤ (c / 1000 * v3L (N j)) ^ 2 := by
      have h6 : 1 ≤ (c / 1000) ^ 2 * v3L (N j) := by
        have : (c / 1000) ^ 2 * (1000 / c) ^ 2 = 1 := by field_simp
        calc (1 : ℝ) = (c / 1000) ^ 2 * (1000 / c) ^ 2 := this.symm
          _ ≤ _ := by gcongr
      calc v3H (P j) ^ 2 ≤ v3L (N j) := by nlinarith [pow_pos hH0 2]
        _ ≤ (c / 1000) ^ 2 * v3L (N j) * v3L (N j) := by nlinarith
        _ = _ := by ring
    exact le_of_sq_le_sq h5 (by positivity)

theorem errD_zero (Q : CSeq N K P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop) {κ : ℕ → ℝ}
    (hκ : ∀ᶠ j in atTop, κ j ≤ 1 / 100) : Tendsto (fun j => SZ.errD (N j) (κ j) (P j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => Real.exp (2 / v3L (N j))) atTop (𝓝 1) := by
    have h2 := (Q.one_div_L.const_mul 2)
    rw [mul_zero] at h2
    have h3 := (Real.continuous_exp.tendsto _).comp h2
    rw [Real.exp_zero] at h3
    exact h3.congr fun j => by simp only [Function.comp]; congr 1; ring
  have h2 : Tendsto (fun j => Real.exp (κ j * v3L (N j) - v3L (N j) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun j => (Real.exp_pos _).le) ?_
      (Q.exp_neg_L (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hκ] with j hj
    refine Real.exp_le_exp.mpr ?_
    have := (Q.S j).hL
    nlinarith
  have h3 : Tendsto (fun j => Real.exp (-((m0 (N j) (P j) - 1 : ℕ) : ℝ) / 10)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => (Real.exp_pos _).le) (fun j => ?_)
      (Q.exp_neg_L (show (0 : ℝ) < 1 / 100 by norm_num))
    refine Real.exp_le_exp.mpr ?_
    have h1 := (Q.S j).demand_pred.1
    have h2 := (Q.S j).mT_bounds.2.2.2
    have h3 : v3TwoLayerT (N j) (P j) / 1000 ≤ demand (N j) (K j) (P j) (SZ.sz (N j) (P j)) := by
      refine ((Q.S j).dem_T (u := v3ACut (N j) (P j)) (by simp [SZ.sz])).1.trans ?_
      rw [SZ.demand_eq]
      exact Finset.single_le_sum (f := SZ.dem (N j) (K j) (P j)) (fun u _ => ((Q.S j).dem_pos u).le)
        (by simp [SZ.sz])
    unfold SZ.sz at h3
    have := (Q.S j).L_pos
    linarith
  have h4 : Tendsto (fun j => Real.exp (SZ.epsH (P j)) - 1) atTop (𝓝 0) := by
    have h5 := (Real.continuous_exp.tendsto _).comp (eps_zero hH)
    rw [Real.exp_zero] at h5
    simpa using h5.sub_const 1
  have h := ((((h1.sub_const 1).add (h2.const_mul 3)).add (h3.const_mul 2)).const_mul 2).add
    (((h4.pow 2).const_mul 2).mul (h1.add (h2.const_mul 3)))
  simpa [SZ.errD] using h

/-- Phases in a compact subset of `(0, 1)` eventually satisfy the hypotheses of Lemma 16.3. -/
theorem mid_ev (Q : CSeq N K P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop) {c₀ : ℝ} (hc : 0 < c₀)
    (hlo : ∀ᶠ j in atTop, c₀ * v3L (N j) ≤ Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))))
    (hhi : ∀ᶠ j in atTop, Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) ≤ (1 - c₀) * v3L (N j)) :
    ∀ᶠ j in atTop, SZ.Mid (N j) (K j) (P j) (5 / v3H (P j) ^ 3) (min (c₀ / 2) (1 / 100)) := by
  have hc' : 0 < min (c₀ / 2) (1 / 100) := lt_min (by positivity) (by norm_num)
  have hκ := (inv_H3 hH (C := 5)).eventually (Iic_mem_nhds hc')
  filter_upwards [hlo, hhi, hκ, Q.poly_ev hc'] with j j1 j2 j3 j4
  have S := Q.S j
  have hL := S.L_pos
  have hH0 := S.H_pos
  have j3' : 5 / v3H (P j) ^ 3 ≤ min (c₀ / 2) (1 / 100) := j3
  have m1 := min_le_left (c₀ / 2) (1 / 100 : ℝ)
  refine ⟨by positivity, j3'.trans (min_le_right _ _), hc', min_le_right _ _,
    fun u hu => S.Qinv_H hu, ?_, ?_, j4.1, j4.2⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hL.le) j1
    linarith
  · refine j2.trans (mul_le_mul_of_nonneg_right ?_ hL.le)
    linarith

/-- **The normal limit at interior phases** (Proposition 16.4, Theorem 1.11(a), logarithmic side). -/
theorem clt_interior (Q : CSeq N K P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop) {c₀ : ℝ} (hc : 0 < c₀)
    (hlo : ∀ᶠ j in atTop, c₀ * v3L (N j) ≤ Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))))
    (hhi : ∀ᶠ j in atTop, Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) ≤ (1 - c₀) * v3L (N j)) (x : ℝ) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G => F (N j) (K j) (P j) G
        - gnpExp (N j) (P j) (F (N j) (K j) (P j)) ≤ x * SZ.AA (N j) (K j) (P j)))
      atTop (𝓝 (stdNormalCDF x)) := by
  refine Q.clt_of_lin ?_ x
  have hκ : ∀ᶠ j in atTop, 5 / v3H (P j) ^ 3 ≤ 1 / 100 :=
    (inv_H3 hH (C := 5)).eventually (Iic_mem_nhds (by norm_num))
  have hb : Tendsto (fun j => SZ.errD (N j) (5 / v3H (P j) ^ 3) (P j)
      + 4 * Real.exp (-(4 / 10 * v3L (N j)))) atTop (𝓝 0) := by
    simpa using (Q.errD_zero hH hκ).add
      ((Q.exp_neg_L (show (0 : ℝ) < 4 / 10 by norm_num)).const_mul 4)
  refine squeeze_zero' (Filter.Eventually.of_forall fun j =>
    div_nonneg (prodVar_nonneg (Q.S j).prob01 _) (by positivity)) ?_ hb
  filter_upwards [Q.mid_ev hH hc hlo hhi] with j D
  refine (Q.S j).lin_err fun u hu => SZ.Mid.layer (Q.S j) D ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  unfold SZ.sz; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

end CSeq

end ChiGnpE2E.Corr
