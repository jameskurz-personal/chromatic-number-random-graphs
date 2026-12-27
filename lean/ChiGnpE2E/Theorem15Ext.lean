module

public import ChiGnpE2E.Theorem15Part1LLNAndCLT
public import ChiGnpE2E.Theorem13Ext
import Mathlib.Tactic

/-!
# Theorem 1.5(1) Complete Observable Coverage, `F_bal` Transfer, and Theorem 1.3(3)–(4) Exact Exports (`Theorem15Ext`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Closes two Section 9.1 formalization seams cleanly on top of the 34 v2 `ChiGnpE2E` modules:
1. **Seam 2a — Theorem 1.5(1) Complete Observable Coverage & `F_bal(k)` Scale Equivalence:**
   - Exact identity `equitableMonoPairs n k - F_bal n k = r * (k - r) / (2 * k) ∈ [0, k / 8]`
     and asymptotic equivalence `sigma_edge_bal / sigma_edge → 1` (`sigma_edge_bal ≤ sigma_edge`),
     with general transfer theorems for both the Log-Normal CLT and unconditional `G(n, p)` LLN
     failure between `sigma_edge` and `sigma_edge_bal`.
   - Conditional LLN in `G(n, p)` extended to **all five** observables
     `{Z_tame (both fixed-cap and e(G)-cap), Z_surj, Z_all, Y_all, Z_eq}`.
   - Log-Normal CLT against native `stdNormalCDF` and unconditional `G(n, p)` LLN failure
     extended to **all five** observables `{Z_tame, Z_surj, Z_all, Y_all, Z_eq}`, in both
     `sigma_edge` and `sigma_edge_bal` scales.
2. **Seam 3 — Theorem 1.3(3)–(4) Full Exact Palomar-Ready Exports & Exact Equidistribution:**
   - Theorem 1.3(3) full two-sided exponent bounds for both `0 < c < 2` (`N_{α_+} → 0`)
     and `c > 2` (`N_{α_+} → ∞`).
   - Exact equidistribution of `Int.fract (alpha0Seq c n)` in `[0, 1)` (exact natural density
     `v - u` on every subinterval `[u, v] ⊆ [0, 1]`).
   - Theorem 1.3(4) full exact variance-ratio lower bound for `c > 2`, polynomial divergence
     `Var / E^2 → ∞` for `c > 4`, and explicit exact natural-density `2 - 4 / c - δ`
     subsequence divergence for `2 < c ≤ 4`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology MeasureTheory
open scoped Classical BigOperators

/-! ### Part 1: Exact `F_bal(n, k)` vs `equitableMonoPairs n k` and `sigma_edge_bal` Transfer -/

/-- Continuous balanced monochromatic-pair count `F_bal(n, k) := n * (n / k - 1) / 2`. -/
noncomputable def F_bal (n k : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2

/-- Paper's exact continuous edge-fluctuation log-scale standard deviation
`σ_edge^bal(n, p, k) := F_bal(n, k) * √(p / ((1 - p) * C(n, 2)))`. -/
noncomputable def sigma_edge_bal (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  F_bal n k * Real.sqrt (p / ((1 - p) * (n.choose 2 : ℝ)))

/-- Exact algebraic identity between the integer equitable monochromatic-pair count
`equitableMonoPairs n k` and the continuous balanced count `F_bal n k`:
`equitableMonoPairs n k - F_bal n k = r * (k - r) / (2 * k)` where `r = n % k`. -/
theorem equitableMonoPairs_sub_F_bal_eq {n k : ℕ} (hk : 1 ≤ k) :
    (equitableMonoPairs n k : ℝ) - F_bal n k
      = ((n % k : ℕ) : ℝ) * ((k : ℝ) - ((n % k : ℕ) : ℝ)) / (2 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set q := n / k
  set r := n % k
  have hr_le : r ≤ k := (Nat.mod_lt n hk).le
  have hdiv : n = k * q + r := (Nat.div_add_mod n k).symm
  have hnR : (n : ℝ) = (k : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
  unfold equitableMonoPairs F_bal
  push_cast
  rw [Nat.cast_sub hr_le, choose_two_cast, choose_two_cast]
  push_cast
  rw [hnR]
  field_simp [hk_pos.ne']
  ring

/-- `F_bal n k ≤ equitableMonoPairs n k` for every `k ≥ 1`. -/
theorem F_bal_le_equitableMonoPairs {n k : ℕ} (hk : 1 ≤ k) :
    F_bal n k ≤ (equitableMonoPairs n k : ℝ) := by
  have h := equitableMonoPairs_sub_F_bal_eq (n := n) hk
  have hr_le : ((n % k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.mod_lt n hk).le
  have hnn : 0 ≤ ((n % k : ℕ) : ℝ) * ((k : ℝ) - ((n % k : ℕ) : ℝ)) / (2 * (k : ℝ)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr_le)) (by positivity)
  linarith only [h, hnn]

/-- Sharp uniform upper bound `equitableMonoPairs n k - F_bal n k ≤ k / 8` for every `k ≥ 1`. -/
theorem equitableMonoPairs_sub_F_bal_le {n k : ℕ} (hk : 1 ≤ k) :
    (equitableMonoPairs n k : ℝ) - F_bal n k ≤ (k : ℝ) / 8 := by
  rw [equitableMonoPairs_sub_F_bal_eq hk]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsq : ((n % k : ℕ) : ℝ) * ((k : ℝ) - ((n % k : ℕ) : ℝ)) ≤ (k : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg (((n % k : ℕ) : ℝ) - (k : ℝ) / 2)]
  have h1 := div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
  have h2 : (k : ℝ) ^ 2 / 4 / (2 * (k : ℝ)) = (k : ℝ) / 8 := by field_simp [hk_pos.ne']; ring
  linarith only [h1, h2]

/-- Pointwise comparison `sigma_edge_bal n p k ≤ sigma_edge n p k` for every `k ≥ 1`. -/
theorem sigma_edge_bal_le_sigma_edge {n k : ℕ} {p : ℝ} (hk : 1 ≤ k) :
    sigma_edge_bal n p k ≤ sigma_edge n p k := by
  unfold sigma_edge_bal sigma_edge
  exact mul_le_mul_of_nonneg_right (F_bal_le_equitableMonoPairs hk) (Real.sqrt_nonneg _)

/-- Exact two-sided ratio comparison between `sigma_edge_bal` and `sigma_edge`:
whenever `1 ≤ k`, `2 ≤ n`, `0 < p < 1`, and `2 ≤ n / k`,
`1 - 1 / (n / k)^2 ≤ sigma_edge_bal n p k / sigma_edge n p k ≤ 1`. -/
theorem sigma_edge_bal_div_sigma_edge_bounds {n k : ℕ} {p : ℝ}
    (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hp0 : 0 < p) (hp1 : p < 1)
    (hs2 : 2 ≤ (n : ℝ) / (k : ℝ)) :
    1 - 1 / ((n : ℝ) / (k : ℝ)) ^ 2 ≤ sigma_edge_bal n p k / sigma_edge n p k ∧
    sigma_edge_bal n p k / sigma_edge n p k ≤ 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn2)
  have hsq_pos : 0 < Real.sqrt (p / ((1 - p) * (n.choose 2 : ℝ))) :=
    Real.sqrt_pos.mpr (div_pos hp0 (mul_pos (by linarith) hN_pos))
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hs_pos : 0 < s := by linarith
  have hFbal_ge : (k : ℝ) * s ^ 2 / 4 ≤ F_bal n k := by
    unfold F_bal
    have hns : (n : ℝ) = (k : ℝ) * s := by dsimp only [s]; field_simp [hk_pos.ne']
    rw [hns, mul_div_cancel_left₀ _ hk_pos.ne']
    have hsq : s ^ 2 / 2 ≤ s * (s - 1) := by nlinarith only [hs2]
    nlinarith only [hsq, hk_pos]
  have hFbal_pos : 0 < F_bal n k := lt_of_lt_of_le (by positivity) hFbal_ge
  have hFeq_pos : 0 < (equitableMonoPairs n k : ℝ) :=
    lt_of_lt_of_le hFbal_pos (F_bal_le_equitableMonoPairs hk)
  have hrat_eq : sigma_edge_bal n p k / sigma_edge n p k
      = F_bal n k / (equitableMonoPairs n k : ℝ) := by
    unfold sigma_edge_bal sigma_edge
    exact mul_div_mul_right _ _ hsq_pos.ne'
  rw [hrat_eq]
  refine ⟨?_, (div_le_one hFeq_pos).mpr (F_bal_le_equitableMonoPairs hk)⟩
  have hgap : ((equitableMonoPairs n k : ℝ) - F_bal n k) / (equitableMonoPairs n k : ℝ) ≤ 1 / s ^ 2 := by
    have h1 := equitableMonoPairs_sub_F_bal_le (n := n) hk
    have h2 : (k : ℝ) * s ^ 2 / 4 ≤ (equitableMonoPairs n k : ℝ) :=
      le_trans hFbal_ge (F_bal_le_equitableMonoPairs hk)
    have h3 : ((equitableMonoPairs n k : ℝ) - F_bal n k) / (equitableMonoPairs n k : ℝ)
        ≤ ((k : ℝ) / 8) / ((k : ℝ) * s ^ 2 / 4) :=
      div_le_div₀ (by positivity) h1 (by positivity) h2
    have h4 : ((k : ℝ) / 8) / ((k : ℝ) * s ^ 2 / 4) = 1 / (2 * s ^ 2) := by
      field_simp [hk_pos.ne', hs_pos.ne']; ring
    have h5 : 1 / (2 * s ^ 2) ≤ 1 / s ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hs_pos) (by nlinarith [sq_pos_of_pos hs_pos])
    linarith only [h3, h4, h5]
  have hid : 1 - F_bal n k / (equitableMonoPairs n k : ℝ)
      = ((equitableMonoPairs n k : ℝ) - F_bal n k) / (equitableMonoPairs n k : ℝ) := by
    field_simp [hFeq_pos.ne']
  linarith only [hgap, hid]

/-- **General CLT Scale Transfer (`sigma_edge` → `sigma_edge_bal`):**
Whenever `n / k n → ∞` and a sequence of observables `Z n` satisfies the Log-Normal CLT under
`sigma_edge n (p n) (k n)`, it automatically satisfies the exact same Log-Normal CLT under the
continuous balanced scale `sigma_edge_bal n (p n) (k n)`. -/
theorem lognormal_clt_transfer_sigma_edge_bal
    (p : ℕ → ℝ) (k : ℕ → ℕ) (Z : (n : ℕ) → SimpleGraph (Fin n) → ℝ)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n)
    (hp1 : ∀ᶠ n : ℕ in atTop, p n < 1)
    (hk1 : ∀ᶠ n : ℕ in atTop, 1 ≤ k n)
    (hs_top : Tendsto (fun n : ℕ => (n : ℝ) / (k n : ℝ)) atTop atTop)
    (hclt : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      gnpProb n (p n) (fun G =>
        0 < Z n G ∧
        (Real.log (Z n G) - Real.log (gnmExp n m (Z n)))
          / sigma_edge n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) :
    ∀ t : ℝ, Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      gnpProb n (p n) (fun G =>
        0 < Z n G ∧
        (Real.log (Z n G) - Real.log (gnmExp n m (Z n)))
          / sigma_edge_bal n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t)) := by
  intro t
  rw [Metric.tendsto_atTop]
  intro η hη
  set δ : ℝ := η / 4
  have hδ : 0 < δ := by positivity
  have hlo_clt := (hclt (t - δ)).eventually (Metric.ball_mem_nhds _ (show 0 < η / 4 by positivity))
  have hhi_clt := (hclt (t + δ)).eventually (Metric.ball_mem_nhds _ (show 0 < η / 4 by positivity))
  have hs_big : ∀ᶠ n : ℕ in atTop, max 2 (Real.sqrt ((|t| + 1) / δ)) ≤ (n : ℝ) / (k n : ℝ) :=
    hs_top.eventually_ge_atTop _
  have hall : ∀ᶠ n : ℕ in atTop,
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      dist (gnpProb n (p n) (fun G =>
        0 < Z n G ∧
        (Real.log (Z n G) - Real.log (gnmExp n m (Z n)))
          / sigma_edge_bal n (p n) (k n) ≤ t)) (stdNormalCDF t) < η := by
    filter_upwards [eventually_ge_atTop 2, hp0, hp1, hk1, hs_big, hlo_clt, hhi_clt] with
      n hn2 hp_pos hp_lt1 hkn1 hsb hlo hhi
    set m := Nat.floor (p n * (n.choose 2 : ℝ))
    set s : ℝ := (n : ℝ) / (k n : ℝ)
    set σ := sigma_edge n (p n) (k n)
    set σb := sigma_edge_bal n (p n) (k n)
    have hs2 : 2 ≤ s := le_trans (le_max_left _ _) hsb
    have hrat := sigma_edge_bal_div_sigma_edge_bounds hkn1 hn2 hp_pos hp_lt1 hs2
    have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn2)
    have hsq_pos : 0 < Real.sqrt (p n / ((1 - p n) * (n.choose 2 : ℝ))) :=
      Real.sqrt_pos.mpr (div_pos hp_pos (mul_pos (by linarith) hN_pos))
    have hFbal_pos : 0 < F_bal n (k n) := by
      unfold F_bal
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith only [hs2, hn_pos]
    have hσb_pos : 0 < σb := mul_pos hFbal_pos hsq_pos
    have hσ_pos : 0 < σ := lt_of_lt_of_le hσb_pos (sigma_edge_bal_le_sigma_edge hkn1)
    set r := σb / σ
    have hr_close : |t * r - t| ≤ δ := by
      have h1 : |t * r - t| = |t| * (1 - r) := by
        rw [show t * r - t = t * (r - 1) by ring, abs_mul, show r - 1 = -(1 - r) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hrat.2)]
      rw [h1]
      have h1mr : 1 - r ≤ 1 / s ^ 2 := by linarith only [hrat.1]
      have hs_sq : (|t| + 1) / δ ≤ s ^ 2 := by
        have ha : Real.sqrt ((|t| + 1) / δ) ≤ s := le_trans (le_max_right _ _) hsb
        have hb := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
        rwa [Real.sq_sqrt (by positivity)] at hb
      have hmul := mul_le_mul_of_nonneg_left h1mr (abs_nonneg t)
      have h2 : |t| * (1 / s ^ 2) ≤ δ := by
        rw [mul_one_div, div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < s))]
        have h3 := (div_le_iff₀ hδ).mp hs_sq
        nlinarith only [h3, hδ]
      linarith only [hmul, h2]
    have htr_ab := abs_le.mp hr_close
    have hiff : ∀ G : SimpleGraph (Fin n),
        (Real.log (Z n G) - Real.log (gnmExp n m (Z n))) / σb ≤ t ↔
        (Real.log (Z n G) - Real.log (gnmExp n m (Z n))) / σ ≤ t * r := by
      intro G
      rw [div_le_iff₀ hσb_pos, div_le_iff₀ hσ_pos]
      have hrw : t * r * σ = t * σb := by dsimp only [r]; field_simp [hσ_pos.ne']
      rw [hrw]
    have hP_lo : gnpProb n (p n) (fun G => 0 < Z n G ∧ (Real.log (Z n G) - Real.log (gnmExp n m (Z n))) / σ ≤ t - δ)
        ≤ gnpProb n (p n) (fun G => 0 < Z n G ∧ (Real.log (Z n G) - Real.log (gnmExp n m (Z n))) / σb ≤ t) :=
      gnpProb_mono hp_pos.le hp_lt1.le fun G ⟨hZ, hle⟩ => ⟨hZ, (hiff G).mpr (by linarith only [hle, htr_ab.1])⟩
    have hP_hi : gnpProb n (p n) (fun G => 0 < Z n G ∧ (Real.log (Z n G) - Real.log (gnmExp n m (Z n))) / σb ≤ t)
        ≤ gnpProb n (p n) (fun G => 0 < Z n G ∧ (Real.log (Z n G) - Real.log (gnmExp n m (Z n))) / σ ≤ t + δ) :=
      gnpProb_mono hp_pos.le hp_lt1.le fun G ⟨hZ, hle⟩ => ⟨hZ, by linarith only [(hiff G).mp hle, htr_ab.2]⟩
    have hlip_lo := stdNormalCDF_sub_le_abs (t - δ) t
    have hlip_hi := stdNormalCDF_sub_le_abs (t + δ) t
    rw [show t - δ - t = -δ by ring, abs_neg, abs_of_pos hδ] at hlip_lo
    rw [show t + δ - t = δ by ring, abs_of_pos hδ] at hlip_hi
    dsimp only [δ] at hlip_lo hlip_hi
    dsimp only at hlo hhi ⊢
    rw [Real.dist_eq] at hlo hhi ⊢
    rw [abs_lt] at hlo hhi ⊢
    constructor
    · linarith only [hP_lo, hlo.1, (abs_le.mp hlip_lo).1, hη]
    · linarith only [hP_hi, hhi.2, (abs_le.mp hlip_hi).2, hη]
  exact Filter.eventually_atTop.mp hall

/-- **General Unconditional LLN Failure Scale Transfer (`sigma_edge` → `sigma_edge_bal`):**
Whenever `1 ≤ k n ≤ n`, unconditional LLN failure under `sigma_edge` implies the identical
unconditional LLN failure under `sigma_edge_bal` (since `0 ≤ sigma_edge_bal ≤ sigma_edge`). -/
theorem uncond_lln_failure_transfer_sigma_edge_bal
    (p : ℕ → ℝ) (k : ℕ → ℕ) (Z : (n : ℕ) → SimpleGraph (Fin n) → ℝ)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n)
    (hp1 : ∀ᶠ n : ℕ in atTop, p n < 1)
    (hk1 : ∀ᶠ n : ℕ in atTop, 1 ≤ k n)
    (hkn : ∀ᶠ n : ℕ in atTop, k n ≤ n)
    (hfail : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        Z n G / gnpExp n (p n) (Z n)
          ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k n)) ^ 2))) atTop (nhds 1)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        Z n G / gnpExp n (p n) (Z n)
          ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge_bal n (p n) (k n)) ^ 2))) atTop (nhds 1) := by
  intro δ hδ
  set δ' := min δ (1 / 4 : ℝ)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_14 : δ' ≤ 1 / 4 := min_le_right _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hfail δ' hδ'0) tendsto_const_nhds ?_ ?_
  · filter_upwards [hp0, hp1, hk1, hkn] with n hp_pos hp_lt1 hkn1 hknn
    refine gnpProb_mono hp_pos.le hp_lt1.le fun G hG => le_trans hG (Real.exp_le_exp.mpr ?_)
    have hσb_nn : 0 ≤ sigma_edge_bal n (p n) (k n) := by
      unfold sigma_edge_bal F_bal
      have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hkn1
      have h1 : (1 : ℝ) ≤ (n : ℝ) / (k n : ℝ) := (one_le_div hk_pos).mpr (by exact_mod_cast hknn)
      exact mul_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n, h1]) (Real.sqrt_nonneg _)
    have hsq : (sigma_edge_bal n (p n) (k n)) ^ 2 ≤ (sigma_edge n (p n) (k n)) ^ 2 :=
      pow_le_pow_left₀ hσb_nn (sigma_edge_bal_le_sigma_edge hkn1) 2
    nlinarith only [hsq, hδ'_le, hδ'_14, sq_nonneg (sigma_edge_bal n (p n) (k n))]
  · filter_upwards [hp0, hp1] with n hp_pos hp_lt1
    exact gnpProb_le_one hp_pos.le hp_lt1.le _

/-! ### Part 2: Generic Engines for Conditional LLN, Log-Normal CLT, and Unconditional Failure -/

/-- **Upper-Markov Ratio LLN Transfer:**
If `0 ≤ A G ≤ B G` pointwise, `0 < E_M[A]`, and `(E_M[B] - E_M[A]) / E_M[A] ≤ γ ≤ min (δ / 6) 1`,
then `P_M(|A / E_M[A] - 1| ≥ δ) ≤ P_M(|B / E_M[B] - 1| ≥ δ / 6) + (3 / δ) * γ`. -/
theorem gnmProb_ratio_lln_of_upper_markov {n M : ℕ}
    (A B : SimpleGraph (Fin n) → ℝ) {δ γ : ℝ}
    (hδ : 0 < δ) (hγ_δ : γ ≤ δ / 6) (hγ_1 : γ ≤ 1)
    (hAB : ∀ G, A G ≤ B G)
    (hEA_pos : 0 < gnmExp n M A)
    (hgap : (gnmExp n M B - gnmExp n M A) / gnmExp n M A ≤ γ) :
    gnmProb n M (fun G => δ ≤ |A G / gnmExp n M A - 1|)
      ≤ gnmProb n M (fun G => δ / 6 ≤ |B G / gnmExp n M B - 1|) + (3 / δ) * γ := by
  set μA := gnmExp n M A
  set μB := gnmExp n M B
  have hμA_le_μB : μA ≤ μB := by
    unfold μA μB gnmExp
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => hAB G) (Nat.cast_nonneg _)
  have hμB_pos : 0 < μB := lt_of_lt_of_le hEA_pos hμA_le_μB
  set ρ := (μB - μA) / μA
  have hρ_nn : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr hμA_le_μB) hEA_pos.le
  have hρ_le : ρ ≤ γ := hgap
  have hsub : gnmProb n M (fun G => δ ≤ |A G / μA - 1|)
      ≤ gnmProb n M (fun G => δ / 6 ≤ |B G / μB - 1| ∨ δ / 3 ≤ (B G - A G) / μA) := by
    refine gnmProb_mono n M fun G hG => ?_
    by_contra hnot; push Not at hnot
    have hid : A G / μA - 1 = (1 + ρ) * (B G / μB - 1) + ρ - (B G - A G) / μA := by
      dsimp only [ρ]; field_simp [hEA_pos.ne', hμB_pos.ne']; ring
    have htri : |A G / μA - 1| ≤ (1 + ρ) * |B G / μB - 1| + ρ + (B G - A G) / μA := by
      rw [hid]
      have h1 := abs_sub ((1 + ρ) * (B G / μB - 1) + ρ) ((B G - A G) / μA)
      have h2 := abs_add_le ((1 + ρ) * (B G / μB - 1)) ρ
      rw [abs_mul, abs_of_pos (by linarith only [hρ_nn] : 0 < 1 + ρ), abs_of_nonneg hρ_nn] at h2
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hAB G)) hEA_pos.le)] at h1
      linarith only [h1, h2]
    have h1pρ : 1 + ρ ≤ 2 := by linarith only [hρ_le, hγ_1]
    have hmul : (1 + ρ) * |B G / μB - 1| ≤ 2 * (δ / 6) := by
      have ha := mul_le_mul h1pρ hnot.1.le (abs_nonneg _) (by norm_num)
      exact ha
    linarith only [hG, htri, hmul, hnot.2, hρ_le, hγ_δ, hδ]
  have hunion := gnmProb_union_le n M
    (fun G => δ / 6 ≤ |B G / μB - 1|) (fun G => δ / 3 ≤ (B G - A G) / μA)
  have hmk := gnmExp_markov (n := n) (m := M) (show 0 < δ / 3 by positivity)
    (fun G => (B G - A G) / μA) (fun G => div_nonneg (sub_nonneg.mpr (hAB G)) hEA_pos.le)
  have hEeq : gnmExp n M (fun G => (B G - A G) / μA) = ρ := by
    unfold ρ μB μA gnmExp
    rw [← Finset.sum_div, div_right_comm, Finset.sum_sub_distrib, sub_div]
  rw [hEeq] at hmk
  have hmk' : gnmProb n M (fun G => δ / 3 ≤ (B G - A G) / μA) ≤ (3 / δ) * γ := by
    have h1 : ρ / (δ / 3) ≤ γ / (δ / 3) := div_le_div_of_nonneg_right hρ_le (by positivity)
    have h2 : γ / (δ / 3) = (3 / δ) * γ := by field_simp [hδ.ne']
    linarith only [hmk, h1, h2]
  linarith only [hsub, hunion, hmk']

/-- Helper: integrating uniform `gnmProb n M (E n) ≤ η` across an `ω'`-window in `G(n, p)`
yields `gnpProb n (p n) (E n) → 0`. -/
private lemma gnpProb_tendsto_zero_of_uniform_window
    (p ω' : ℕ → ℝ) (E : (n : ℕ) → SimpleGraph (Fin n) → Prop)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n)
    (hp1 : ∀ᶠ n : ℕ in atTop, p n < 1)
    (hω'_top : Tendsto ω' atTop atTop)
    (hE : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M ≤ n.choose 2 →
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω' n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
      gnmProb n M (E n) ≤ η) :
    Tendsto (fun n : ℕ => gnpProb n (p n) (E n)) atTop (nhds 0) := by
  have hwin := tendsto_gnpProb_edgeCard_window p ω' hp0 hp1 hω'_top
  rw [Metric.tendsto_atTop]
  intro η hη
  have hE' := hE (η / 2) (by positivity)
  have hwin' := hwin.eventually (Ici_mem_nhds (show 1 - η / 4 < 1 by linarith))
  have hall : ∀ᶠ n : ℕ in atTop, dist (gnpProb n (p n) (E n)) 0 < η := by
    filter_upwards [hp0, hp1, hE', hwin'] with n hp_pos hp_lt1 hEn hwn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gnpProb_nonneg hp_pos.le hp_lt1.le _)]
    set W : SimpleGraph (Fin n) → Prop := fun G =>
      |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
        ≤ ω' n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
    have hdecomp := gnpProb_eq_sum_gnmProb n (p n) (E n)
    have hW_decomp := gnpProb_eq_sum_gnmProb n (p n) W
    have h1_eq : ∑ M ∈ Finset.range (n.choose 2 + 1), gnpProb n (p n) (fun G => G.edgeFinset.card = M) = 1 := by
      have h := gnpProb_eq_sum_gnmProb n (p n) (fun _ => True)
      rw [show gnpProb n (p n) (fun _ => True) = 1 from by simpa [gnpProb] using gnpProb_univ n (p n)] at h
      have h2 : ∑ M ∈ Finset.range (n.choose 2 + 1), gnpProb n (p n) (fun G => G.edgeFinset.card = M) * gnmProb n M (fun _ => True)
          = ∑ M ∈ Finset.range (n.choose 2 + 1), gnpProb n (p n) (fun G => G.edgeFinset.card = M) := by
        refine Finset.sum_congr rfl fun M hM => ?_
        have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
        rw [show gnmProb n M (fun _ => True) = 1 from by simpa [gnmProb] using gnmProb_univ hM_le, mul_one]
      linarith only [h, h2]
    have hsum_le : ∑ M ∈ Finset.range (n.choose 2 + 1),
          gnpProb n (p n) (fun G => G.edgeFinset.card = M) * gnmProb n M (E n)
        ≤ ∑ M ∈ Finset.range (n.choose 2 + 1),
          gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (if |(M : ℝ) - p n * (n.choose 2 : ℝ)|
            ≤ ω' n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) then η / 2 else 1) := by
      refine Finset.sum_le_sum fun M hM => ?_
      have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
      refine mul_le_mul_of_nonneg_left ?_ (gnpProb_nonneg hp_pos.le hp_lt1.le _)
      split_ifs with hMW
      · exact hEn M hM_le hMW
      · exact gnmProb_le_one hM_le _
    have hrhs : ∑ M ∈ Finset.range (n.choose 2 + 1),
          gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (if |(M : ℝ) - p n * (n.choose 2 : ℝ)|
            ≤ ω' n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) then η / 2 else 1)
        = (η / 2) * gnpProb n (p n) W + (1 - gnpProb n (p n) W) := by
      have hW_eq : gnpProb n (p n) W = ∑ M ∈ Finset.range (n.choose 2 + 1),
          gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (if |(M : ℝ) - p n * (n.choose 2 : ℝ)|
            ≤ ω' n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) then (1 : ℝ) else 0) := by
        rw [hW_decomp]
        refine Finset.sum_congr rfl fun M hM => ?_
        have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
        congr 1; split_ifs with hMW
        · rw [← gnmProb_univ hM_le]; unfold gnmProb; congr 1
          refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
          ext G; simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact and_iff_left_of_imp fun hc => by dsimp only [W]; rwa [hc]
        · rw [gnmProb_eq_exp_indicator]; unfold gnmExp; rw [div_eq_zero_iff]; left
          refine Finset.sum_eq_zero fun G hG => ?_
          have hc : G.edgeFinset.card = M := (Finset.mem_filter.mp hG).2
          have hnot : ¬ W G := by dsimp only [W]; rwa [hc]
          simp [hnot]
      have h1mW : 1 - gnpProb n (p n) W = ∑ M ∈ Finset.range (n.choose 2 + 1),
          gnpProb n (p n) (fun G => G.edgeFinset.card = M) * (if |(M : ℝ) - p n * (n.choose 2 : ℝ)|
            ≤ ω' n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) then (0 : ℝ) else 1) := by
        conv_lhs => rw [← h1_eq, hW_eq]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun M _ => ?_
        split_ifs <;> ring
      rw [h1mW, hW_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun M _ => ?_
      split_ifs <;> ring
    have hW_le1 : gnpProb n (p n) W ≤ 1 := gnpProb_le_one hp_pos.le hp_lt1.le _
    have hW_nn : 0 ≤ gnpProb n (p n) W := gnpProb_nonneg hp_pos.le hp_lt1.le _
    nlinarith only [hdecomp, hsum_le, hrhs, hwn, hW_le1, hW_nn, hη]
  exact Filter.eventually_atTop.mp hall

/-- Helper: event `{e(G) ∈ 𝓜_{ω₀} ∧ |Z(G) / E[Z | e(G)] - 1| < 1 / 2}` has `G(n, p)`
probability `→ 1` whenever uniform `G(n, M)` LLN at `δ = 1 / 2` holds on `𝓜_{ω₀}`. -/
private lemma gnpProb_good_event_tendsto_one
    (p ω₀ : ℕ → ℝ) (Z : (n : ℕ) → SimpleGraph (Fin n) → ℝ)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n)
    (hp1 : ∀ᶠ n : ℕ in atTop, p n < 1)
    (hω₀_top : Tendsto ω₀ atTop atTop)
    (hunif : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M ≤ n.choose 2 →
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
      gnmProb n M (fun G => (1 / 2 : ℝ) ≤ |Z n G / gnmExp n M (Z n) - 1|) ≤ η) :
    Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ∧
        |Z n G / gnmExp n G.edgeFinset.card (Z n) - 1| < 1 / 2)) atTop (nhds 1) := by
  have hwin₀ := tendsto_gnpProb_edgeCard_window p ω₀ hp0 hp1 hω₀_top
  have hbad : Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G => (1 / 2 : ℝ) ≤ |Z n G / gnmExp n G.edgeFinset.card (Z n) - 1|)) atTop (nhds 0) := by
    refine gnpProb_tendsto_zero_of_uniform_window p ω₀ _ hp0 hp1 hω₀_top fun η hη => ?_
    filter_upwards [hunif η hη] with n hn M hM_le hMW
    have heq : gnmProb n M (fun G => (1 / 2 : ℝ) ≤ |Z n G / gnmExp n G.edgeFinset.card (Z n) - 1|)
        = gnmProb n M (fun G => (1 / 2 : ℝ) ≤ |Z n G / gnmExp n M (Z n) - 1|) := by
      unfold gnmProb; congr 1
      refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
      ext G; simp only [graphsWithEdges, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1.2] at h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1.2]; exact h2⟩
    rw [heq]; exact hn M hM_le hMW
  have hsub_lim : Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)))
      - gnpProb n (p n) (fun G => (1 / 2 : ℝ) ≤ |Z n G / gnmExp n G.edgeFinset.card (Z n) - 1|)) atTop (nhds 1) := by
    have h := hwin₀.sub hbad; rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hp0, hp1] with n hp_pos hp_lt1
    set W₀ : SimpleGraph (Fin n) → Prop := fun G =>
      |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ))
    set B : SimpleGraph (Fin n) → Prop := fun G =>
      (1 / 2 : ℝ) ≤ |Z n G / gnmExp n G.edgeFinset.card (Z n) - 1|
    have h1 : gnpProb n (p n) W₀ ≤ gnpProb n (p n) (fun G => (W₀ G ∧ ¬ B G) ∨ B G) :=
      gnpProb_mono hp_pos.le hp_lt1.le fun G hW => by
        by_cases hB : B G
        · exact Or.inr hB
        · exact Or.inl ⟨hW, hB⟩
    have h2 := gnpProb_union_le hp_pos.le hp_lt1.le (fun G => W₀ G ∧ ¬ B G) B
    have heq : gnpProb n (p n) (fun G => W₀ G ∧ ¬ B G)
        = gnpProb n (p n) (fun G => W₀ G ∧ |Z n G / gnmExp n G.edgeFinset.card (Z n) - 1| < 1 / 2) := by
      congr 1; funext G; simp only [B, not_le]
    linarith only [h1, h2, heq]
  · filter_upwards [hp0, hp1] with n hp_pos hp_lt1
    exact gnpProb_le_one hp_pos.le hp_lt1.le _

/-- **Generic Slutsky Log-Normal CLT Engine in `G(n, p)`:**
For any nonnegative observable sequence `Z n` and color count `k n` having:
- good conditional concentration on `𝓜_{ω₀}` (`hGood`),
- diverging `sigma_edge n (p n) (k n) → ∞`,
- bounded uniform unit-edge linearization error `≤ C_lin` on `𝓜_{ω₀}`:
`(log Z(G) - log E_m[Z]) / sigma_edge → N(0, 1)` against native `stdNormalCDF`! -/
private lemma gnp_lognormal_clt_of_linearization_and_good
    (p ω₀ : ℕ → ℝ) (k : ℕ → ℕ) (Z : (n : ℕ) → SimpleGraph (Fin n) → ℝ) (C_lin : ℝ)
    (hC_nn : 0 ≤ C_lin)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n)
    (hp1 : ∀ᶠ n : ℕ in atTop, p n < 1)
    (hvar_top : Tendsto (fun n : ℕ => p n * (1 - p n) * (n.choose 2 : ℝ)) atTop atTop)
    (hZ_nn : ∀ n G, 0 ≤ Z n G)
    (hGood : Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ∧
        |Z n G / gnmExp n G.edgeFinset.card (Z n) - 1| < 1 / 2)) atTop (nhds 1))
    (hσ_top : Tendsto (fun n : ℕ => sigma_edge n (p n) (k n)) atTop atTop)
    (hlin : ∀ᶠ n : ℕ in atTop,
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let F_bal_i := equitableMonoPairs n (k n)
      ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        |Real.log (gnmExp n M (Z n)) - Real.log (gnmExp n m (Z n))
          + ((F_bal_i : ℝ) / ((1 - p n) * (n.choose 2 : ℝ))) * ((M : ℝ) - (m : ℝ))| ≤ C_lin) :
    ∀ t : ℝ, Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      gnpProb n (p n) (fun G =>
        0 < Z n G ∧
        (Real.log (Z n G) - Real.log (gnmExp n m (Z n)))
          / sigma_edge n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t)) := by
  intro t
  rw [Metric.tendsto_atTop]
  intro η hη
  set δ_sl : ℝ := min (η / 8) (1 / 4)
  have hδ_pos : 0 < δ_sl := lt_min (by positivity) (by norm_num)
  have hclt_lo := (binomial_clt_gnp p hp0 hp1 hvar_top (-(t - δ_sl))).eventually (Metric.ball_mem_nhds _ (show 0 < η / 4 by positivity))
  have hclt_hi := (binomial_clt_gnp p hp0 hp1 hvar_top (-(t + 2 * δ_sl))).eventually (Metric.ball_mem_nhds _ (show 0 < η / 4 by positivity))
  have hgood_ev := hGood.eventually (Ioi_mem_nhds (show 1 - η / 4 < 1 by linarith))
  set B_σ : ℝ := (C_lin + 10) / δ_sl
  have hσ_big : ∀ᶠ n : ℕ in atTop, B_σ ≤ sigma_edge n (p n) (k n) ∧ B_σ ≤ Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) := by
    filter_upwards [hσ_top.eventually_ge_atTop B_σ, hvar_top.eventually_ge_atTop (B_σ ^ 2)] with n h1 h2
    exact ⟨h1, Real.le_sqrt_of_sq_le h2⟩
  have hall : ∀ᶠ n : ℕ in atTop,
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      dist (gnpProb n (p n) (fun G =>
        0 < Z n G ∧
        (Real.log (Z n G) - Real.log (gnmExp n m (Z n)))
          / sigma_edge n (p n) (k n) ≤ t)) (stdNormalCDF t) < η := by
    filter_upwards [eventually_ge_atTop 2, hp0, hp1, hlin, hclt_lo, hclt_hi, hgood_ev, hσ_big] with
      n hn2 hp_pos hp_lt1 hlin_n hlo hhi hgood hσb
    set N := n.choose 2
    set m := Nat.floor (p n * (N : ℝ))
    set σ_e := sigma_edge n (p n) (k n)
    set σ_bin := Real.sqrt (p n * (1 - p n) * (N : ℝ))
    set F_i := equitableMonoPairs n (k n)
    have hB_pos : 0 < B_σ := by dsimp only [B_σ]; positivity
    have hσe_pos : 0 < σ_e := lt_of_lt_of_le hB_pos hσb.1
    have hσb_pos : 0 < σ_bin := lt_of_lt_of_le hB_pos hσb.2
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn2)
    have h1p : 0 < 1 - p n := by linarith
    have hF_pos : 0 < (F_i : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : (F_i : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      have : σ_e = 0 := by dsimp only [σ_e, sigma_edge]; rw [h0, zero_mul]
      linarith only [hσe_pos, this]
    have hscale : ((F_i : ℝ) / ((1 - p n) * (N : ℝ))) / σ_e = 1 / σ_bin := by
      dsimp only [σ_e, sigma_edge, σ_bin, F_i, N]
      have hNpos' : (0 : ℝ) < (n.choose 2 : ℝ) := hN_pos
      rw [Real.sqrt_div hp_pos.le, mul_assoc (p n), Real.sqrt_mul hp_pos.le]
      have hsq : Real.sqrt ((1 - p n) * (n.choose 2 : ℝ)) ^ 2 = (1 - p n) * (n.choose 2 : ℝ) :=
        Real.sq_sqrt (by positivity)
      field_simp [hF_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne',
        (Real.sqrt_pos.mpr (show 0 < (1 - p n) * (n.choose 2 : ℝ) by positivity)).ne']
      rw [hsq]
      exact mul_div_cancel_left₀ _ hF_pos.ne'
    set Good : SimpleGraph (Fin n) → Prop := fun G =>
      |(G.edgeFinset.card : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * σ_bin ∧
      |Z n G / gnmExp n G.edgeFinset.card (Z n) - 1| < 1 / 2
    have hGood_approx : ∀ G, Good G →
        0 < Z n G ∧
        |(Real.log (Z n G) - Real.log (gnmExp n m (Z n))) / σ_e
          + ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin| < δ_sl := by
      intro G hG
      set M := G.edgeFinset.card
      have hM_le : M ≤ N := card_edgeFinset_le_choose_two G
      have hlinM := hlin_n M hM_le hG.1
      have hEZ_pos : 0 < gnmExp n M (Z n) := by
        by_contra hle; push Not at hle
        have h0 : gnmExp n M (Z n) = 0 :=
          le_antisymm hle (div_nonneg (Finset.sum_nonneg fun H _ => hZ_nn n H) (Nat.cast_nonneg _))
        have h2 := hG.2; rw [h0, div_zero, zero_sub, abs_neg, abs_one] at h2; linarith
      have hZ_lo : (1 / 2 : ℝ) * gnmExp n M (Z n) < Z n G := by
        have := (abs_lt.mp hG.2).1
        have := (lt_div_iff₀ hEZ_pos).mp (by linarith : (1 / 2 : ℝ) < Z n G / gnmExp n M (Z n))
        linarith
      have hZ_hi : Z n G < (3 / 2 : ℝ) * gnmExp n M (Z n) := by
        have := (abs_lt.mp hG.2).2
        have := (div_lt_iff₀ hEZ_pos).mp (by linarith : Z n G / gnmExp n M (Z n) < 3 / 2)
        linarith
      have hZ_pos : 0 < Z n G := lt_trans (by positivity) hZ_lo
      refine ⟨hZ_pos, ?_⟩
      have hlog_ratio : |Real.log (Z n G) - Real.log (gnmExp n M (Z n))| ≤ 1 := by
        rw [← Real.log_div hZ_pos.ne' hEZ_pos.ne', abs_le]; constructor
        · have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (Z n G / gnmExp n M (Z n)) :=
            Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (by rw [le_div_iff₀ hEZ_pos]; linarith only [hZ_lo])
          have h2 : -1 ≤ Real.log (1 / 2 : ℝ) := by
            rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
          linarith only [h1, h2]
        · have h1 : Real.log (Z n G / gnmExp n M (Z n)) ≤ Real.log (3 / 2 : ℝ) :=
            Real.log_le_log (div_pos hZ_pos hEZ_pos) (by rw [div_le_iff₀ hEZ_pos]; linarith only [hZ_hi])
          have h2 : Real.log (3 / 2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
          linarith only [h1, h2]
      have hm_pN : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor
        · linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
        · linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]
      have hid : (Real.log (Z n G) - Real.log (gnmExp n m (Z n))) / σ_e
            + ((M : ℝ) - p n * (N : ℝ)) / σ_bin
          = (Real.log (Z n G) - Real.log (gnmExp n M (Z n))) / σ_e
            + (Real.log (gnmExp n M (Z n)) - Real.log (gnmExp n m (Z n))
              + ((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e
            + ((m : ℝ) - p n * (N : ℝ)) / σ_bin := by
        rw [show ((M : ℝ) - p n * (N : ℝ)) / σ_bin = ((M : ℝ) - p n * (N : ℝ)) * (1 / σ_bin) by ring,
          show ((m : ℝ) - p n * (N : ℝ)) / σ_bin = ((m : ℝ) - p n * (N : ℝ)) * (1 / σ_bin) by ring, ← hscale]
        field_simp [hσe_pos.ne']; ring
      rw [hid]
      have htri : |(Real.log (Z n G) - Real.log (gnmExp n M (Z n))) / σ_e
            + (Real.log (gnmExp n M (Z n)) - Real.log (gnmExp n m (Z n))
              + ((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e
            + ((m : ℝ) - p n * (N : ℝ)) / σ_bin|
          ≤ 1 / σ_e + C_lin / σ_e + 1 / σ_bin := by
        have ha : |(Real.log (Z n G) - Real.log (gnmExp n M (Z n))) / σ_e| ≤ 1 / σ_e := by
          rw [abs_div, abs_of_pos hσe_pos]; exact div_le_div_of_nonneg_right hlog_ratio hσe_pos.le
        have hb : |(Real.log (gnmExp n M (Z n)) - Real.log (gnmExp n m (Z n))
              + ((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e| ≤ C_lin / σ_e := by
          rw [abs_div, abs_of_pos hσe_pos]; exact div_le_div_of_nonneg_right hlinM hσe_pos.le
        have hc : |((m : ℝ) - p n * (N : ℝ)) / σ_bin| ≤ 1 / σ_bin := by
          rw [abs_div, abs_of_pos hσb_pos]; exact div_le_div_of_nonneg_right hm_pN hσb_pos.le
        have h1 := abs_add_le ((Real.log (Z n G) - Real.log (gnmExp n M (Z n))) / σ_e
            + (Real.log (gnmExp n M (Z n)) - Real.log (gnmExp n m (Z n))
              + ((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e) (((m : ℝ) - p n * (N : ℝ)) / σ_bin)
        have h2 := abs_add_le ((Real.log (Z n G) - Real.log (gnmExp n M (Z n))) / σ_e)
          ((Real.log (gnmExp n M (Z n)) - Real.log (gnmExp n m (Z n))
            + ((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))) / σ_e)
        linarith only [h1, h2, ha, hb, hc]
      have h1 : (C_lin + 1) / σ_e + 1 / σ_bin < δ_sl := by
        have ha : (C_lin + 1) / σ_e ≤ (C_lin + 1) / B_σ := div_le_div_of_nonneg_left (by positivity) hB_pos hσb.1
        have hb : 1 / σ_bin ≤ 1 / B_σ := div_le_div_of_nonneg_left (by norm_num) hB_pos hσb.2
        have hc : (C_lin + 1) / B_σ + 1 / B_σ = ((C_lin + 2) / (C_lin + 10)) * δ_sl := by
          dsimp only [B_σ]; field_simp [hδ_pos.ne', (show C_lin + 10 ≠ 0 by positivity)]; ring
        have hd : (C_lin + 2) / (C_lin + 10) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        have he := mul_lt_mul_of_pos_right hd hδ_pos
        linarith only [ha, hb, hc, he]
      linarith only [htri, h1, show 1 / σ_e + C_lin / σ_e = (C_lin + 1) / σ_e by ring]
    set Ev : SimpleGraph (Fin n) → Prop := fun G =>
      0 < Z n G ∧ (Real.log (Z n G) - Real.log (gnmExp n m (Z n))) / σ_e ≤ t
    have hP_ub : gnpProb n (p n) Ev ≤ 1 - gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t + 2 * δ_sl))
        + (1 - gnpProb n (p n) Good) := by
      have hmono : gnpProb n (p n) Ev ≤ gnpProb n (p n) (fun G => ¬ (((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t + 2 * δ_sl)) ∨ ¬ Good G) := by
        refine gnpProb_mono hp_pos.le hp_lt1.le fun G hE => ?_
        by_contra hnot; push Not at hnot
        have hG := (hGood_approx G hnot.2).2
        linarith only [(abs_lt.mp hG).1, hE.2, hnot.1, hδ_pos]
      have hu := gnpProb_union_le hp_pos.le hp_lt1.le
        (fun G => ¬ (((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t + 2 * δ_sl))) (fun G => ¬ Good G)
      rw [gnpProb_compl, gnpProb_compl] at hu
      linarith only [hmono, hu]
    have hP_lb : 1 - gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t - δ_sl))
        - (1 - gnpProb n (p n) Good) ≤ gnpProb n (p n) Ev := by
      have hmono : gnpProb n (p n) (fun G => ¬ Ev G)
          ≤ gnpProb n (p n) (fun G => ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t - δ_sl) ∨ ¬ Good G) := by
        refine gnpProb_mono hp_pos.le hp_lt1.le fun G hnotE => ?_
        by_contra hnot; push Not at hnot
        apply hnotE
        have hG := hGood_approx G hnot.2
        exact ⟨hG.1, by linarith only [(abs_lt.mp hG.2).2, hnot.1]⟩
      have hu := gnpProb_union_le hp_pos.le hp_lt1.le
        (fun G => ((G.edgeFinset.card : ℝ) - p n * (N : ℝ)) / σ_bin ≤ -(t - δ_sl)) (fun G => ¬ Good G)
      rw [gnpProb_compl] at hu
      have hc := gnpProb_compl (n := n) (p n) Ev
      linarith only [hmono, hu, hc]
    rw [Real.dist_eq] at hlo hhi
    have hsym_lo := stdNormalCDF_symm (t - δ_sl)
    have hsym_hi := stdNormalCDF_symm (t + 2 * δ_sl)
    have hlip_lo := stdNormalCDF_sub_le_abs (t - δ_sl) t
    have hlip_hi := stdNormalCDF_sub_le_abs (t + 2 * δ_sl) t
    rw [show t - δ_sl - t = -δ_sl by ring, abs_neg, abs_of_pos hδ_pos] at hlip_lo
    rw [show t + 2 * δ_sl - t = 2 * δ_sl by ring, abs_of_pos (show 0 < 2 * δ_sl by linarith only [hδ_pos])] at hlip_hi
    have hδ_le : δ_sl ≤ η / 8 := min_le_left _ _
    change dist (gnpProb n (p n) Ev) (stdNormalCDF t) < η
    rw [Real.dist_eq, abs_lt]; constructor
    · linarith only [hP_lb, (abs_lt.mp hlo).2, hgood, hsym_lo, (abs_le.mp hlip_lo).1, hδ_le, hη]
    · linarith only [hP_ub, (abs_lt.mp hhi).1, hgood, hsym_hi, (abs_le.mp hlip_hi).2, hδ_le, hη]
  exact Filter.eventually_atTop.mp hall

/-- **Generic Unconditional LLN Failure Engine in `G(n, p)`:**
Combines `Good`, unit-edge linearization (`≤ C_lin`), and the `G(n, m)`-vs-`G(n, p)` strict-concavity
mean gap `E_m[Z] ≤ C_gap * exp(-(1/2) σ_e² + 3) * E_p[Z]` to deduce
`P_{G(n, p)}(Z / E_p[Z] ≤ exp(-(1/2 - δ) σ_e²)) → 1` for every `δ > 0`! -/
private lemma gnp_uncond_lln_failure_of_linearization_and_gap
    (p ω₀ : ℕ → ℝ) (k : ℕ → ℕ) (Z : (n : ℕ) → SimpleGraph (Fin n) → ℝ)
    (C_lin C_gap : ℝ) (_hC_lin : 0 ≤ C_lin) (hC_gap : 1 ≤ C_gap)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n)
    (hp1 : ∀ᶠ n : ℕ in atTop, p n < 1)
    (hvar_top : Tendsto (fun n : ℕ => p n * (1 - p n) * (n.choose 2 : ℝ)) atTop atTop)
    (hω₀_ub : ∀ᶠ n : ℕ in atTop, ω₀ n ≤ Real.log (n : ℝ))
    (hZ_nn : ∀ n G, 0 ≤ Z n G)
    (hGood : Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ∧
        |Z n G / gnmExp n G.edgeFinset.card (Z n) - 1| < 1 / 2)) atTop (nhds 1))
    (hσ_lo : ∀ᶠ n : ℕ in atTop, (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ sigma_edge n (p n) (k n))
    (hEm_pos : ∀ᶠ n : ℕ in atTop, 0 < gnmExp n (Nat.floor (p n * (n.choose 2 : ℝ))) (Z n))
    (hEp_pos : ∀ᶠ n : ℕ in atTop, 0 < gnpExp n (p n) (Z n))
    (hlin : ∀ᶠ n : ℕ in atTop,
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let F_i := equitableMonoPairs n (k n)
      ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        |Real.log (gnmExp n M (Z n)) - Real.log (gnmExp n m (Z n))
          + ((F_i : ℝ) / ((1 - p n) * (n.choose 2 : ℝ))) * ((M : ℝ) - (m : ℝ))| ≤ C_lin)
    (hgap : ∀ᶠ n : ℕ in atTop,
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      gnmExp n m (Z n)
        ≤ C_gap * Real.exp (-(1 / 2 : ℝ) * (sigma_edge n (p n) (k n)) ^ 2 + 3) * gnpExp n (p n) (Z n)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        Z n G / gnpExp n (p n) (Z n)
          ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k n)) ^ 2))) atTop (nhds 1) := by
  intro δ hδ
  set C_tot : ℝ := C_lin + Real.log (2 * C_gap) + 4
  have hlog_big : ∀ᶠ n : ℕ in atTop,
      max (max (10000 / δ ^ 2) 10000) (1000 * (|C_tot| + 1) / δ) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hGood tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hp0, hp1, hvar_top.eventually_ge_atTop 1,
      hω₀_ub, hσ_lo, hEm_pos, hEp_pos, hlin, hgap, hlog_big] with
      n hn2 hp_pos hp_lt1 hvar1 hωhi hσlo hEmp hEpp hlin_n hgap_n hbig
    refine gnpProb_mono hp_pos.le hp_lt1.le fun G hG => ?_
    set N := n.choose 2
    set m := Nat.floor (p n * (N : ℝ))
    set M := G.edgeFinset.card
    set σ_e := sigma_edge n (p n) (k n)
    set σ_bin := Real.sqrt (p n * (1 - p n) * (N : ℝ))
    set F_i := equitableMonoPairs n (k n)
    have hlog10000 : (10000 : ℝ) ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hbig)
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog10000]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn2)
    have h1p : 0 < 1 - p n := by linarith
    have hσe_pos : 0 < σ_e := lt_of_lt_of_le (by positivity) hσlo
    have hσb_ge1 : 1 ≤ σ_bin := Real.le_sqrt_of_sq_le (by simpa using hvar1)
    have hM_le : M ≤ N := card_edgeFinset_le_choose_two G
    have hEZM_pos : 0 < gnmExp n M (Z n) := by
      by_contra hle; push Not at hle
      have h0 : gnmExp n M (Z n) = 0 :=
        le_antisymm hle (div_nonneg (Finset.sum_nonneg fun H _ => hZ_nn n H) (Nat.cast_nonneg _))
      have h2 := hG.2; rw [h0, div_zero, zero_sub, abs_neg, abs_one] at h2; linarith
    have hZG_le : Z n G ≤ 2 * gnmExp n M (Z n) := by
      have h1 := (div_lt_iff₀ hEZM_pos).mp (by linarith only [(abs_lt.mp hG.2).2] : Z n G / gnmExp n M (Z n) < 3 / 2)
      linarith only [h1, hEZM_pos]
    have hlinM := hlin_n M hM_le hG.1
    have hEM_le_Em : gnmExp n M (Z n) ≤ Real.exp ((ω₀ n + 1) * σ_e + C_lin) * gnmExp n m (Z n) := by
      have h1 := (abs_le.mp hlinM).2
      have hMm : |(M : ℝ) - (m : ℝ)| ≤ (ω₀ n + 1) * σ_bin := by
        have h1' := abs_sub ((M : ℝ) - p n * (N : ℝ)) ((m : ℝ) - p n * (N : ℝ))
        have hrw : (M : ℝ) - p n * (N : ℝ) - ((m : ℝ) - p n * (N : ℝ)) = (M : ℝ) - (m : ℝ) := by ring
        rw [hrw] at h1'
        have hm1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := abs_le.mpr
          ⟨by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))],
           by linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]⟩
        nlinarith only [h1', hG.1, hm1, hσb_ge1]
      have hF_σ : ((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * σ_bin = σ_e := by
        dsimp only [σ_e, sigma_edge, σ_bin, F_i, N]
        have hNpos' : (0 : ℝ) < (n.choose 2 : ℝ) := hN_pos
        rw [Real.sqrt_div hp_pos.le, mul_assoc (p n), Real.sqrt_mul hp_pos.le]
        have hsq : Real.sqrt ((1 - p n) * (n.choose 2 : ℝ)) ^ 2 = (1 - p n) * (n.choose 2 : ℝ) :=
          Real.sq_sqrt (by positivity)
        field_simp [(Real.sqrt_pos.mpr (show 0 < (1 - p n) * (n.choose 2 : ℝ) by positivity)).ne']
        rw [hsq]; ring
      have hshift_le : -((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ)) ≤ (ω₀ n + 1) * σ_e := by
        have hnn : 0 ≤ (F_i : ℝ) / ((1 - p n) * (N : ℝ)) := by positivity
        have habs : -((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))
            ≤ ((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * |(M : ℝ) - (m : ℝ)| := by
          have := mul_le_mul_of_nonneg_left (neg_le_abs ((M : ℝ) - (m : ℝ))) hnn
          linarith only [this]
        have hm := mul_le_mul_of_nonneg_left hMm hnn
        rw [show (F_i : ℝ) / ((1 - p n) * (N : ℝ)) * ((ω₀ n + 1) * σ_bin)
          = (ω₀ n + 1) * ((F_i : ℝ) / ((1 - p n) * (N : ℝ)) * σ_bin) by ring, hF_σ] at hm
        linarith only [habs, hm]
      have hlog_ub : Real.log (gnmExp n M (Z n)) ≤ (ω₀ n + 1) * σ_e + C_lin + Real.log (gnmExp n m (Z n)) := by
        linarith only [h1, hshift_le]
      have hexp := Real.exp_le_exp.mpr hlog_ub
      rwa [Real.exp_add, Real.exp_log hEZM_pos, Real.exp_log hEmp] at hexp
    rw [div_le_iff₀ hEpp]
    have hcomb : Z n G ≤ (2 * C_gap) * Real.exp ((ω₀ n + 1) * σ_e + C_lin + 3 - (1 / 2 : ℝ) * σ_e ^ 2) * gnpExp n (p n) (Z n) := by
      have h1 := le_trans hZG_le (mul_le_mul_of_nonneg_left
        (le_trans hEM_le_Em (mul_le_mul_of_nonneg_left hgap_n (Real.exp_pos _).le)) (by norm_num : (0 : ℝ) ≤ 2))
      refine le_trans h1 (le_of_eq ?_)
      rw [show 2 * (Real.exp ((ω₀ n + 1) * σ_e + C_lin) * (C_gap * Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (Z n)))
          = (2 * C_gap) * (Real.exp ((ω₀ n + 1) * σ_e + C_lin) * Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3)) * gnpExp n (p n) (Z n) by ring,
        ← Real.exp_add]
      congr 3; ring
    refine le_trans hcomb (mul_le_mul_of_nonneg_right ?_ hEpp.le)
    have h2C_pos : 0 < 2 * C_gap := by linarith
    rw [← Real.exp_log h2C_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hσe_sq_ge : (1 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤ σ_e ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hσlo 2
      rw [mul_pow, ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hlogn_pos.le] at h1
      norm_num at h1; exact h1
    have hω1_le : ω₀ n + 1 ≤ 2 * Real.log (n : ℝ) := by linarith only [hωhi, hlog10000]
    have hδσ : 2 * Real.log (n : ℝ) ≤ (δ / 2) * σ_e := by
      have hsq : (2 * Real.log (n : ℝ)) ^ 2 ≤ ((δ / 2) * σ_e) ^ 2 := by
        have h1 : 10000 / δ ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hbig)
        have h2 : 10000 ≤ δ ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hδ)).mp h1]
        have h3 : 4 * (Real.log (n : ℝ)) ^ 2 ≤ (δ ^ 2 / 400) * (Real.log (n : ℝ)) ^ 3 := by
          have hm := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.log (n : ℝ)))
          have hrw : (Real.log (n : ℝ)) ^ 2 * (δ ^ 2 * Real.log (n : ℝ)) = δ ^ 2 * (Real.log (n : ℝ)) ^ 3 := by ring
          rw [hrw] at hm; nlinarith only [hm, sq_nonneg (Real.log (n : ℝ))]
        rw [mul_pow, mul_pow]; nlinarith only [h3, hσe_sq_ge, sq_nonneg δ]
      have hpos : 0 ≤ (δ / 2) * σ_e := by positivity
      nlinarith only [hsq, hlogn_pos, hpos]
    have hCtot_le : C_tot ≤ (δ / 2) * σ_e ^ 2 := by
      have h1 : 1000 * (|C_tot| + 1) / δ ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hbig
      have h2 : 1000 * (|C_tot| + 1) ≤ δ * Real.log (n : ℝ) := by linarith [(div_le_iff₀ hδ).mp h1]
      have hlog_le_σ2 : Real.log (n : ℝ) ≤ σ_e ^ 2 := by
        have hlog2 : (100 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog10000]
        have h3 : Real.log (n : ℝ) ≤ (1 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
          nlinarith only [hlog2, hlogn_pos, show (Real.log (n : ℝ)) ^ 3 = (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) by ring]
        linarith only [h3, hσe_sq_ge]
      have h3 := mul_le_mul_of_nonneg_left hlog_le_σ2 hδ.le
      have h4 : C_tot ≤ |C_tot| := le_abs_self C_tot
      nlinarith only [h2, h3, h4, abs_nonneg C_tot]
    have hlin_C : Real.log (2 * C_gap) + C_lin + 3 ≤ C_tot := by dsimp only [C_tot]; linarith
    nlinarith only [hω1_le, hδσ, hCtot_le, hlin_C, hσe_pos]
  · filter_upwards [hp0, hp1] with n hp_pos hp_lt1
    exact gnpProb_le_one hp_pos.le hp_lt1.le _

/-! ### Part 3: Observable-Specific Linearization, Gaps, and Complete Theorem 1.5(1) Coverage -/

/-- Helper: `p(n) > 0`, `p(n) < 1`, and `p(n) (1 - p(n)) C(n, 2) → ∞` under the standard
Theorem 1.5(1) density hypotheses. -/
private lemma std_gnp_density_basics {ε : ℝ} (hε0 : 0 < ε) (p : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ)) :
    (∀ᶠ n : ℕ in atTop, 0 < p n) ∧
    (∀ᶠ n : ℕ in atTop, p n < 1) ∧
    Tendsto (fun n : ℕ => p n * (1 - p n) * (n.choose 2 : ℝ)) atTop atTop := by
  have hlog_big : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hp0 : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [eventually_ge_atTop 10, hp_lo, hlog_big] with n hn hlo hlog
    have : 0 < Real.log (n : ℝ) := by linarith only [hlog]
    exact lt_of_lt_of_le (by positivity) hlo
  have hp1 : ∀ᶠ n : ℕ in atTop, p n < 1 := by
    filter_upwards [hp_hi, hlog_big] with n hhi hlog
    have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / (10 : ℝ) ^ 12 :=
      le_trans (div_le_div_of_nonneg_right (by linarith only [hε0]) (by linarith only [hlog]))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog)
    linarith only [hhi, h1]
  have hvar_top : Tendsto (fun n : ℕ => p n * (1 - p n) * (n.choose 2 : ℝ)) atTop atTop := by
    have hlo : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 3)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono' atTop ?_ hlo
    filter_upwards [eventually_ge_atTop 100, hp_lo, hp_hi, hlog_big] with n hn hplo hphi hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      rw [choose_two_cast]
      have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR]
    have hp_half : p n ≤ 1 / 2 := by
      have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith only [hlog]) (by norm_num)]; linarith only [hlog, hε0]
      linarith only [hphi, h1]
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
    have hlog2_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog]
    have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ p n := by
      nlinarith only [hplo, hlog2_ge1, Real.rpow_pos_of_pos hn_pos (-(2 / 3 : ℝ))]
    have h2 := mul_le_mul h1 hN_ge (by positivity) (lt_of_lt_of_le (by positivity) h1).le
    rw [show (n : ℝ) ^ (-(2 / 3 : ℝ)) * ((n : ℝ) ^ 2 / 4) = (1 / 4 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2) by ring, hsp] at h2
    nlinarith only [h2, hp_half, Real.rpow_pos_of_pos hn_pos (4 / 3 : ℝ)]
  exact ⟨hp0, hp1, hvar_top⟩

/-- Helper: `ω₀ n := min (ω n) (log (log n))` satisfies `ω₀ → ∞`, `ω₀ ≤ ω`, `ω₀ / log n → 0`,
and `ω₀² / log n → 0`. -/
private lemma omega0_basics (ω : ℕ → ℝ) (hω_top : Tendsto ω atTop atTop) :
    let ω₀ : ℕ → ℝ := fun n => min (ω n) (Real.log (Real.log (n : ℝ)))
    Tendsto ω₀ atTop atTop ∧
    (∀ n, ω₀ n ≤ ω n) ∧
    Tendsto (fun n : ℕ => 1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
  intro ω₀
  have hloglog_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_nat_atTop
  have hω₀_top : Tendsto ω₀ atTop atTop := Filter.tendsto_atTop.mpr fun b => by
    filter_upwards [hω_top.eventually_ge_atTop b, hloglog_top.eventually_ge_atTop b] with n h1 h2
    exact le_min h1 h2
  have hω₀_le : ∀ n, ω₀ n ≤ ω n := fun n => min_le_left _ _
  have h1 : Tendsto (fun n : ℕ => ω₀ n / Real.log (n : ℝ)) atTop (nhds 0) := by
    have hhi : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_nat_atTop).congr
        fun n => by simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hω₀_top.eventually_ge_atTop 0, tendsto_log_nat_atTop.eventually_ge_atTop 1] with n ha hb
      exact div_nonneg ha (by linarith)
    · filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n hb
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)
  have h2 : Tendsto (fun n : ℕ => (ω₀ n) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
    have hhi : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_log_nat_atTop).congr
        fun n => by simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n hb; positivity
    · filter_upwards [hω₀_top.eventually_ge_atTop 0, tendsto_log_nat_atTop.eventually_ge_atTop 1] with n ha hb
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha (min_le_right _ _) 2) (by linarith)
  have hsum : Tendsto (fun n : ℕ => 1000 * (ω₀ n / Real.log (n : ℝ)) + 1000 * ((ω₀ n) ^ 2 / Real.log (n : ℝ))) atTop (nhds 0) := by
    simpa using (h1.const_mul 1000).add (h2.const_mul 1000)
  exact ⟨hω₀_top, hω₀_le, hsum.congr fun n => by ring⟩

set_option maxHeartbeats 800000 in
/-- **Unified Structural Package for `Z_tame` (fixed `m`-cap), `Z_surj`, and `Z_all`:**
Simultaneously provides:
- `t_m < n / k n` (so `T_m ⊆ surjectiveColorings` and `Z_tame ≤ Z_surj ≤ Z_all` pointwise),
- exact `G(n, m)`-vs-`G(n, p)` strict-concavity mean gap for `Z_tame` and `Z_surj`,
- uniform unit-edge linearization on `𝓜_{ω₀}` for `Z_tame` (fixed cap `t_m, L2_m`) and `Z_surj`,
- uniform mass-gap bound `(E_M[Z_all] - E_M[Z_tame]) / E_M[Z_tame] → 0` across `M ∈ 𝓜_{ω₀}`. -/
private lemma near_threshold_tame_surj_all_package {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ) (k : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) :
    let ω₀ : ℕ → ℝ := fun n => min (ω n) (Real.log (Real.log (n : ℝ)))
    ∀ᶠ n : ℕ in atTop,
      let N := n.choose 2
      let m := Nat.floor (p n * (N : ℝ))
      let q_m : ℝ := -Real.log (1 - (m : ℝ) / (N : ℝ))
      let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
      let L2_m : ℝ := 2 * (k n : ℝ) / q_m
      let F_i := equitableMonoPairs n (k n)
      let σ_e := sigma_edge n (p n) (k n)
      let E_lin : ℝ := 1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ)
      10000 ≤ n ∧ 1 ≤ k n ∧ k n ≤ n ∧ (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k n : ℝ) ∧
      (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k n : ℝ) ∧
      (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ σ_e ∧
      t_m < (n : ℝ) / (k n : ℝ) ∧
      0 < gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) ∧
      0 < gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m) ∧
      gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
        ≤ Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m) ∧
      gnmExp n m (fun H => Z_surj H (k n))
        ≤ 2 * Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => Z_surj H (k n)) ∧
      (∀ M : ℕ, M ≤ N →
        |(M : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) →
        0 < gnmExp n M (fun H => Z_tame H (k n) t_m L2_m) ∧
        |Real.log (gnmExp n M (fun H => Z_tame H (k n) t_m L2_m))
          - Real.log (gnmExp n m (fun H => Z_tame H (k n) t_m L2_m))
          + ((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))| ≤ E_lin ∧
        (gnmExp n M (fun H => Z_all H (k n)) - gnmExp n M (fun H => Z_tame H (k n) t_m L2_m))
          / gnmExp n M (fun H => Z_tame H (k n) t_m L2_m)
          ≤ Real.exp (2 * E_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) * (1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) - 1 ∧
        |Real.log (gnmExp n M (fun H => Z_surj H (k n)))
          - Real.log (gnmExp n m (fun H => Z_surj H (k n)))
          + ((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))|
          ≤ 3 * E_lin + 32 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) + 8) := by
  intro ω₀
  obtain ⟨hω₀_top, hω₀_le_ω, _⟩ := omega0_basics ω hω_top
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  have hstruct := log_Z_all_unit_edge_linearization hε0 hε2 p ω ω₀ k hp_lo hp_hi hω_top hω_ub hω₀_top hω₀_le_ω hk_lo hk_hi
  filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hlog2_ev, hp_lo, hp_hi,
    hω_top.eventually_ge_atTop 4, hω_ub, hω₀_top.eventually_ge_atTop 4, hk_lo, hk_hi, hstruct] with
    n hn hlog hn001 hlog2r hplo hphi hω4 hωhi hω₀4 hkl hkh hs
  set N := n.choose 2
  set m := Nat.floor (p n * (N : ℝ))
  set q_m : ℝ := -Real.log (1 - (m : ℝ) / (N : ℝ))
  set t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
  set L2_m : ℝ := 2 * (k n : ℝ) / q_m
  set T_m := tameColorings n (k n) t_m L2_m
  set F_i := equitableMonoPairs n (k n)
  set σ_e := sigma_edge n (p n) (k n)
  set σ_bin := Real.sqrt (p n * (1 - p n) * (N : ℝ))
  set E_lin : ℝ := 1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ)
  set s : ℝ := (n : ℝ) / (k n : ℝ)
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk1 : 1 ≤ k n := hs.2.1
  have hkn : k n ≤ n := hs.2.2.1
  have hk_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k n : ℝ) := hs.2.2.2.1
  have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk1
  have hfac_pos : (0 : ℝ) < ((k n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hs_lo6 : (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s := hs.2.2.2.2.1
  have hs_lo_p : (1 / 2 : ℝ) * Real.log (n : ℝ) / (2 * p n) ≤ s := hs.2.2.2.2.2.1
  have hs_hi_p : s ≤ 3 * Real.log (n : ℝ) / p n := hs.2.2.2.2.2.2.1
  have hσ_lo : (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ σ_e := hs.2.2.2.2.2.2.2.1
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hn_pos]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
  have hp_le2 : p n ≤ 2 / Real.log (n : ℝ) := le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hp_le14 : p n ≤ 1 / 4 := le_trans hp_le2 (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
  have h1p : (3 / 4 : ℝ) ≤ 1 - p n := by linarith only [hp_le14]
  have hpN_ge : 16 * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by
    have h1 := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
    have h43 : (64 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
      le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
    have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
        = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
    rw [hrw] at h1; nlinarith only [h1, h43, sq_nonneg (Real.log (n : ℝ))]
  have hσ_ge1 : 1 ≤ σ_bin := by
    dsimp only [σ_bin]; rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h1 := mul_le_mul hpN_ge h1p (by norm_num) (by positivity)
    have hrw : p n * (N : ℝ) * (1 - p n) = p n * (1 - p n) * (N : ℝ) := by ring
    nlinarith only [h1, hrw, hlogn12]
  have hm_le : m ≤ N := Nat.floor_le_of_le (by nlinarith only [hp_le14, hN_pos])
  have hm1 : 1 ≤ m := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ p n * (N : ℝ) by norm_num; nlinarith only [hpN_ge, hlogn12])
  have hm_lt : m < N := by
    have h1 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
    exact_mod_cast (show (m : ℝ) < (N : ℝ) by linarith only [h1, hN_pos])
  have hpm_ge : (1 / 2 : ℝ) * p n ≤ (m : ℝ) / (N : ℝ) := by
    have h1 : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
    rw [le_div_iff₀ hN_pos]; nlinarith only [h1, hpN_ge, hlogn12]
  have hpm_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) / (N : ℝ) := by
    nlinarith only [hpm_ge, hplo]
  have hpm_hi : (m : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
    have h1 : (m : ℝ) / (N : ℝ) ≤ p n := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
    have h2 : (2 - ε) / Real.log (n : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
    linarith only [h1, hphi, h2]
  have hqm_ge : (1 / 2 : ℝ) * p n ≤ q_m := by
    have hlt1 : (m : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hm_lt)
    have h1 : (m : ℝ) / (N : ℝ) ≤ q_m := by dsimp only [q_m]; linarith only [log_one_sub_le hlt1]
    exact le_trans hpm_ge h1
  have hqm_pos : 0 < q_m := lt_of_lt_of_le (by positivity) hqm_ge
  have hm_dev1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := abs_le.mpr
    ⟨by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))], by linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]⟩
  have hm_win : |(m : ℝ) - p n * (N : ℝ)| ≤ ω n * σ_bin := by nlinarith only [hm_dev1, hσ_ge1, hω4]
  have hMlo_m : M_minus n (p n) (ω n) ≤ m := by
    unfold M_minus
    by_cases hneg : p n * (N : ℝ) - ω n * σ_bin ≤ 0
    · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
    · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [(abs_le.mp hm_win).1])
  have hMhi_m : m ≤ M_plus n (p n) (ω n) := by
    unfold M_plus
    exact le_min (by exact_mod_cast le_trans (show (m : ℝ) ≤ p n * (N : ℝ) + ω n * σ_bin by linarith only [(abs_le.mp hm_win).2]) (Nat.le_ceil _)) hm_le
  have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
  have hK1_m := K_gnm_monotone_m (by omega) hMlo_m hm_le hη1
  have hK2_m := K_gnm_monotone_m (by omega) hMhi_m (min_le_right _ _) hη1
  have hsm_m := near_threshold_second_moment_single (k := k n) hε0 hε2 hn hm1 hm_lt hlog hn001 hlog2 hpm_lo hpm_hi hω4 hωhi
    (by omega) (le_trans (by exact_mod_cast (show k n - K_gnm n m (1 / ω n) ≤ k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
      (le_trans hkh (div_le_div_of_nonneg_right (by exact_mod_cast hK1_m) (by positivity))))
  dsimp only at hsm_m
  have htm_lt : t_m < s := hsm_m.2.1
  have hEm_Tm_pos : 0 < gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) := hsm_m.2.2.2.1
  have hgap_m : (gnmExp n m (fun H => Z_all H (k n)) - gnmExp n m (fun H => Z_tame H (k n) t_m L2_m))
      / gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) ≤ 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) := hsm_m.2.2.2.2.1
  -- Uniform monochromatic-pair bounds for every `σ_col ∈ T_m`:
  have hF_Tm : ∀ σ_col ∈ T_m,
      F_i ≤ (monoEdges σ_col).card ∧
      (((monoEdges σ_col).card - F_i : ℕ) : ℝ) ≤ (k n : ℝ) / q_m ∧
      ((monoEdges σ_col).card : ℝ) ≤ (n : ℝ) * s ∧
      ((monoEdges σ_col).card : ℝ) ≤ (N : ℝ) / 8 := by
    intro σ_col hσ_mem
    have hF_ge : F_i ≤ (monoEdges σ_col).card := equitableMonoPairs_le_card_monoEdges hk1 σ_col
    have hL2 := (Finset.mem_filter.mp hσ_mem).2.2
    have hF_diff : (((monoEdges σ_col).card - F_i : ℕ) : ℝ) ≤ (k n : ℝ) / q_m := by
      have h1 := monoEdges_card_sub_equitable_le_half_L2 hk1 σ_col
      dsimp only [L2_m] at hL2
      linarith only [h1, hL2, show (1 / 2 : ℝ) * (2 * (k n : ℝ) / q_m) = (k n : ℝ) / q_m by ring]
    have hkq_le : (k n : ℝ) / q_m ≤ (n : ℝ) * s / 4 := by
      have hkn_le : (k n : ℝ) / (n : ℝ) ≤ 4 * p n / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hlogn_pos]
        have h1' := (div_le_iff₀ (by positivity : 0 < 2 * p n)).mp hs_lo_p
        have h2' := mul_le_mul_of_nonneg_right h1' hk_pos.le
        have hrw : s * (2 * p n) * (k n : ℝ) = (n : ℝ) * (2 * p n) := by dsimp only [s]; field_simp [hk_pos.ne']
        rw [hrw] at h2'; linarith only [h2']
      have hsq : ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ 16 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
        calc ((k n : ℝ) / (n : ℝ)) ^ 2 ≤ (4 * p n / Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hkn_le 2
          _ = 16 * (p n) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by ring
      have hrat : (k n : ℝ) / q_m / ((n : ℝ) * s) ≤ 1 / 4 := by
        have hid : (k n : ℝ) / q_m / ((n : ℝ) * s) = ((k n : ℝ) / (n : ℝ)) ^ 2 / q_m := by
          dsimp only [s]; field_simp [hk_pos.ne', hn_pos.ne', hqm_pos.ne']
        rw [hid]
        have h1' := div_le_div₀ (by positivity) hsq (by positivity : 0 < (1 / 2 : ℝ) * p n) hqm_ge
        have hrw : 16 * p n ^ 2 / Real.log (n : ℝ) ^ 2 / ((1 / 2 : ℝ) * p n) = 32 * p n / (Real.log (n : ℝ)) ^ 2 := by
          field_simp [hp_pos.ne', hlogn_pos.ne']; ring
        have h2' : 32 * p n / (Real.log (n : ℝ)) ^ 2 ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (by norm_num)]; nlinarith only [hp_le14, hlogn12]
        linarith only [h1', hrw, h2']
      have := (div_le_iff₀ (by positivity : 0 < (n : ℝ) * s)).mp hrat
      linarith only [this]
    have hFeq_hi : (F_i : ℝ) ≤ (n : ℝ) * (s + 1) / 2 := equitableMonoPairs_le_ns_half hk1
    have hF_ub : ((monoEdges σ_col).card : ℝ) ≤ (n : ℝ) * s := by
      have h1 : ((monoEdges σ_col).card : ℝ) = (F_i : ℝ) + (((monoEdges σ_col).card - F_i : ℕ) : ℝ) := by
        rw [Nat.cast_sub hF_ge]; ring
      have h2_le : (2 : ℝ) ≤ s := by nlinarith only [hs_lo6, hlogn12]
      have h1s : (n : ℝ) * (s + 1) / 2 ≤ (3 / 4 : ℝ) * ((n : ℝ) * s) := by nlinarith only [h2_le, hn_pos]
      linarith only [h1, hFeq_hi, hF_diff, hkq_le, h1s]
    have hF_N8 : ((monoEdges σ_col).card : ℝ) ≤ (N : ℝ) / 8 := by
      have hk32 : (32 : ℝ) ≤ (k n : ℝ) :=
        le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))) hk_n13
      have hns : (n : ℝ) * s ≤ (n : ℝ) ^ 2 / 32 := by
        dsimp only [s]; rw [show (n : ℝ) * ((n : ℝ) / (k n : ℝ)) = (n : ℝ) ^ 2 / (k n : ℝ) by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hk32
      linarith only [hF_ub, hns, hN_ge]
    exact ⟨hF_ge, hF_diff, hF_ub, hF_N8⟩
  -- Step A: exact `G(n, m)`-vs-`G(n, p)` comparison on `T_m` via `hypergeom_le_exp_neg_sq_mul_gnp`:
  have hTm_stepA : gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
      ≤ Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m) := by
    have hZ_gnm : gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
        = gnmExp n m (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ) := by
      unfold Z_tame tameColoringCount gnmExp; rw [← Finset.sum_div, div_right_comm]
    have hZ_gnp : gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m)
        = gnpExp n (p n) (fun H => (coloringSubsetCount T_m H : ℝ)) / ((k n).factorial : ℝ) := by
      unfold Z_tame tameColoringCount; exact gnpExp_div_const (p n) ((k n).factorial : ℝ) _
    rw [hZ_gnm, hZ_gnp, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hfac_pos.le
    rw [gnmExp_coloringSubsetCount, gnpExp_coloringSubsetCount, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ_col hσ_mem => ?_
    obtain ⟨hF_ge, _, _, hF_N8⟩ := hF_Tm σ_col hσ_mem
    have h2F : 2 * (monoEdges σ_col).card ≤ N := by
      exact_mod_cast (show ((2 * (monoEdges σ_col).card : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_N8, hN_pos])
    have hFm_lt : (monoEdges σ_col).card + m < N := by
      have hmN4 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
      exact_mod_cast (show (((monoEdges σ_col).card + m : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith only [hF_N8, hmN4, hN_pos])
    have hhyp := hypergeom_le_exp_neg_sq_mul_gnp (N := n.choose 2) (F := (monoEdges σ_col).card) (m := m) (p := p n)
      hp_pos.le (by linarith only [hp_le14]) (by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]) h2F hFm_lt
    rw [← card_monoEdges σ_col]
    refine le_trans hhyp (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg (by linarith only [hp_le14]) _))
    have hσe_sq : σ_e ^ 2 = (F_i : ℝ) ^ 2 * (p n / ((1 - p n) * (N : ℝ))) := by
      dsimp only [σ_e, sigma_edge]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hF_geR : (F_i : ℝ) ≤ ((monoEdges σ_col).card : ℝ) := by exact_mod_cast hF_ge
    have hsq_ge : (F_i : ℝ) ^ 2 - (F_i : ℝ) ≤ ((monoEdges σ_col).card : ℝ) * (((monoEdges σ_col).card : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos (monoEdges σ_col).card with h0 | hpos
      · have hF0 : F_i = 0 := by omega
        rw [h0, hF0]; norm_num
      · have h1 : (1 : ℝ) ≤ ((monoEdges σ_col).card : ℝ) := by exact_mod_cast hpos
        nlinarith only [hF_geR, Nat.cast_nonneg (α := ℝ) F_i, h1]
    have hterm1 : (1 / 2 : ℝ) * σ_e ^ 2 - 1 ≤ p n * ((monoEdges σ_col).card : ℝ) * (((monoEdges σ_col).card : ℝ) - 1) / (2 * (1 - p n) * (N : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hsq_ge (show 0 ≤ p n / (2 * (1 - p n) * (N : ℝ)) by positivity)
      have hrw1 : p n / (2 * (1 - p n) * (N : ℝ)) * (((monoEdges σ_col).card : ℝ) * (((monoEdges σ_col).card : ℝ) - 1))
          = p n * ((monoEdges σ_col).card : ℝ) * (((monoEdges σ_col).card : ℝ) - 1) / (2 * (1 - p n) * (N : ℝ)) := by ring
      have hrw2 : p n / (2 * (1 - p n) * (N : ℝ)) * ((F_i : ℝ) ^ 2 - (F_i : ℝ))
          = (1 / 2 : ℝ) * σ_e ^ 2 - p n * (F_i : ℝ) / (2 * (1 - p n) * (N : ℝ)) := by
        rw [hσe_sq]; field_simp [hN_pos.ne', (show 1 - p n ≠ 0 by linarith only [h1p])]
      have hFbal_le : (F_i : ℝ) ≤ (N : ℝ) := le_trans hF_geR (by linarith only [hF_N8, hN_pos])
      have hlin_sm : p n * (F_i : ℝ) / (2 * (1 - p n) * (N : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith only [hFbal_le, hp_le14, h1p, hN_pos]
      linarith only [h1, hrw1, hrw2, hlin_sm]
    have hterm2 : 2 * ((monoEdges σ_col).card : ℝ) / ((1 - p n) * (N : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hF_N8, h1p, hN_pos]
    linarith only [hterm1, hterm2]
  have hEp_Tm_pos : 0 < gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m) := by
    by_contra hle; push Not at hle
    have h0 : gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m) = 0 :=
      le_antisymm hle (gnpExp_nonneg hp_pos.le (by linarith only [hp_le14]) fun H => Z_tame_nonneg H _ _ _)
    rw [h0, mul_zero] at hTm_stepA; linarith only [hEm_Tm_pos, hTm_stepA]
  have hSurj_stepA : gnmExp n m (fun H => Z_surj H (k n))
      ≤ 2 * Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => Z_surj H (k n)) := by
    have htm_le_surj : gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m) ≤ gnpExp n (p n) (fun H => Z_surj H (k n)) := by
      unfold gnpExp
      exact Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
        (Z_tame_le_Z_surj_le_Z_all htm_lt H).1 (gnpWeight_nonneg hp_pos.le (by linarith only [hp_le14]) H)
    have hsurj_le_all : gnmExp n m (fun H => Z_surj H (k n)) ≤ gnmExp n m (fun H => Z_all H (k n)) := by
      unfold gnmExp
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_m) htm_lt H).2) (Nat.cast_nonneg _)
    have hall_le_2tm : gnmExp n m (fun H => Z_all H (k n)) ≤ 2 * gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) := by
      have hkp : 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 := by
        have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k n : ℝ) := by
          have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_n13; rwa [Real.log_rpow hn_pos] at this
        have hlog_ε : (10 : ℝ) ^ 12 / ε ^ 2 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog
        have h1 : 100 ≤ (ε / 32 : ℝ) * Real.log (k n : ℝ) := by
          have ha : (10 : ℝ) ^ 12 ≤ ε ^ 2 * Real.log (n : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hε0)).mp hlog_ε]
          nlinarith only [ha, hlogk_ge, hε0, hε2]
        have h2 : (k n : ℝ) ^ (-(ε / 32 : ℝ)) ≤ Real.exp (-100) := by
          rw [Real.rpow_def_of_pos hk_pos]; exact Real.exp_le_exp.mpr (by linarith only [h1])
        have h3 : (4 : ℝ) ≤ Real.exp 100 := by
          have := Real.add_one_le_exp (100 : ℝ); linarith
        have h4 : 4 * Real.exp (-100) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 100)]; exact h3
        linarith only [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4), h4]
      have h1 := (div_le_iff₀ hEm_Tm_pos).mp (le_trans hgap_m hkp)
      linarith only [h1]
    have h1 := le_trans hsurj_le_all (le_trans hall_le_2tm (mul_le_mul_of_nonneg_left hTm_stepA (by norm_num : (0 : ℝ) ≤ 2)))
    have h2 := mul_le_mul_of_nonneg_left htm_le_surj (show 0 ≤ 2 * Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) by positivity)
    linarith only [h1, h2, show 2 * (Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m))
      = 2 * Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m) by ring]
  refine ⟨hn, hk1, hkn, hk_n13, hs_lo6, hσ_lo, htm_lt, hEm_Tm_pos, hEp_Tm_pos, hTm_stepA, hSurj_stepA, ?_⟩
  -- Uniform linearization & mass gap on `M ∈ 𝓜_{ω₀}`:
  intro M hM_le hM_win₀
  set ΔM := ω₀ n * σ_bin
  have hΔM_pos : 0 < ΔM := mul_pos (by linarith only [hω₀4]) (by linarith only [hσ_ge1])
  have hm_dev_Δ : |(m : ℝ) - p n * (N : ℝ)| ≤ ΔM := by nlinarith only [hm_dev1, hσ_ge1, hω₀4]
  have hΔM_N8 : ΔM ≤ (N : ℝ) / 8 := by
    have hsq1 : σ_bin ≤ Real.sqrt (p n * (N : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
    have ha : 4 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith only [hpN_ge]
    have hω₀_log : ω₀ n ≤ Real.log (n : ℝ) := le_trans (hω₀_le_ω n) hωhi
    have hb := mul_le_mul hω₀_log hsq1 (Real.sqrt_nonneg _) hlogn_pos.le
    have hc := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (p n * (N : ℝ)) by linarith only [ha])
      (Real.sqrt_nonneg (p n * (N : ℝ)))
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hc
    nlinarith only [hb, hc, hp_le14, hN_pos]
  have hm_N2 : (m : ℝ) ≤ (N : ℝ) / 2 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
  have hM_N2 : (M : ℝ) ≤ (N : ℝ) / 2 := by
    have h1 : (M : ℝ) ≤ p n * (N : ℝ) + ΔM := by linarith only [(abs_le.mp hM_win₀).2]
    nlinarith only [h1, hΔM_N8, hp_le14, hN_pos]
  have hN100 : 100 ≤ N := by
    dsimp only [N]; rw [Nat.choose_two_right]; have := Nat.mul_le_mul hn (show 99 ≤ n - 1 by omega); omega
  have hσ_le : σ_bin ≤ Real.sqrt (p n) * (n : ℝ) := by
    dsimp only [σ_bin]; rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hp_pos.le]
    have h1' : p n * (1 - p n) * (N : ℝ) ≤ p n * (N : ℝ) := by
      have hsq : 0 ≤ p n ^ 2 * (N : ℝ) := mul_nonneg (sq_nonneg (p n)) hN_pos.le
      linarith only [hsq, show p n * (1 - p n) * (N : ℝ) = p n * (N : ℝ) - p n ^ 2 * (N : ℝ) by ring]
    nlinarith only [h1', hN_le, hp_pos]
  -- Term-by-term log-hypergeometric linearization for every `σ_col ∈ T_m`:
  have hpt_lin : ∀ σ_col ∈ T_m,
      |Real.log ((((N - (monoEdges σ_col).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
        - Real.log ((((N - (monoEdges σ_col).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
        + ((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))| ≤ E_lin := by
    intro σ_col hσ_mem
    obtain ⟨hF_ge, hF_diff, hF_ub, hF_N8⟩ := hF_Tm σ_col hσ_mem
    have hlin := log_hypergeom_linearization hN100 hp_pos hp_le14 hF_ge hF_N8 hm_N2 hM_N2 hm_dev_Δ hM_win₀ hΔM_N8
    refine le_trans hlin ?_
    have hT1 : 2 * ΔM * (2 * (((monoEdges σ_col).card - F_i : ℕ) : ℝ) / (N : ℝ)) ≤ 200 * ω₀ n / Real.log (n : ℝ) := by
      have h1 : (((monoEdges σ_col).card - F_i : ℕ) : ℝ) ≤ 2 * (k n : ℝ) / p n := by
        have ha := div_le_div_of_nonneg_left hk_pos.le (by positivity : 0 < (1 / 2 : ℝ) * p n) hqm_ge
        linarith only [hF_diff, ha, show (k n : ℝ) / ((1 / 2 : ℝ) * p n) = 2 * (k n : ℝ) / p n by ring]
      have hk_le_np : (k n : ℝ) ≤ 4 * (n : ℝ) * p n / Real.log (n : ℝ) := by
        have ha := (div_le_iff₀ (by positivity : 0 < 2 * p n)).mp hs_lo_p
        have hb := mul_le_mul_of_nonneg_right ha hk_pos.le
        have hrw : s * (2 * p n) * (k n : ℝ) = 2 * (n : ℝ) * p n := by dsimp only [s]; field_simp [hk_pos.ne']
        rw [hrw] at hb; rw [le_div_iff₀ hlogn_pos]; linarith only [hb]
      have h2 : (((monoEdges σ_col).card - F_i : ℕ) : ℝ) ≤ 8 * (n : ℝ) / Real.log (n : ℝ) := by
        have ha := div_le_div_of_nonneg_right (show 2 * (k n : ℝ) ≤ 8 * (n : ℝ) * p n / Real.log (n : ℝ) by
          linarith only [hk_le_np, show 2 * (4 * (n : ℝ) * p n / Real.log (n : ℝ)) = 8 * (n : ℝ) * p n / Real.log (n : ℝ) by ring]) hp_pos.le
        have hrw : 8 * (n : ℝ) * p n / Real.log (n : ℝ) / p n = 8 * (n : ℝ) / Real.log (n : ℝ) := by field_simp [hp_pos.ne']
        linarith only [h1, ha, hrw]
      have h3 : 2 * (((monoEdges σ_col).card - F_i : ℕ) : ℝ) / (N : ℝ) ≤ 64 / ((n : ℝ) * Real.log (n : ℝ)) := by
        have ha := div_le_div₀ (by positivity) (show 2 * (((monoEdges σ_col).card - F_i : ℕ) : ℝ) ≤ 16 * (n : ℝ) / Real.log (n : ℝ) by
          linarith only [h2, show 2 * (8 * (n : ℝ) / Real.log (n : ℝ)) = 16 * (n : ℝ) / Real.log (n : ℝ) by ring])
          (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
        have hrw : 16 * (n : ℝ) / Real.log (n : ℝ) / ((n : ℝ) ^ 2 / 4) = 64 / ((n : ℝ) * Real.log (n : ℝ)) := by
          field_simp [hn_pos.ne', hlogn_pos.ne']; ring
        linarith only [ha, hrw]
      have h4 : 2 * ΔM ≤ 2 * ω₀ n * (n : ℝ) := by
        have hsp1 : Real.sqrt (p n) ≤ 1 := by rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by linarith only [hp_le14]⟩
        have hσn : σ_bin ≤ (n : ℝ) := le_trans hσ_le (by nlinarith only [hsp1, hn_pos])
        dsimp only [ΔM]; nlinarith only [hσn, hω₀4]
      have hm := mul_le_mul h4 h3 (by positivity) (by positivity)
      have hrw : 2 * ω₀ n * (n : ℝ) * (64 / ((n : ℝ) * Real.log (n : ℝ))) = 128 * ω₀ n / Real.log (n : ℝ) := by
        field_simp [hn_pos.ne', hlogn_pos.ne']; ring
      linarith only [hm, hrw, show 128 * ω₀ n / Real.log (n : ℝ) ≤ 200 * ω₀ n / Real.log (n : ℝ)
        from div_le_div_of_nonneg_right (by linarith only [hω₀4]) hlogn_pos.le]
    have hT2 : 2 * ΔM * (4 * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2) ≤ 800 * ω₀ n / Real.log (n : ℝ) := by
      have hΔM_le : 2 * ΔM ≤ 2 * ω₀ n * (Real.sqrt (p n) * (n : ℝ)) := by dsimp only [ΔM]; nlinarith only [hσ_le, hω₀4]
      have hnp32 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) * p n * Real.sqrt (p n) := by
        have h1 : (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) ≤ Real.sqrt (p n) := by
          rw [Real.le_sqrt (by positivity) hp_pos.le, mul_pow,
            ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
          norm_num; exact hplo
        have h2 := mul_le_mul hplo h1 (by positivity) (by positivity)
        have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h3 : (n : ℝ) ^ (-(1 : ℝ)) * (Real.log (n : ℝ)) ^ 3 ≤ p n * Real.sqrt (p n) := by
          have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ))
              = ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ))) * (Real.log (n : ℝ)) ^ 3 := by ring
          rw [hrw, hsp] at h2; exact h2
        have h4 := mul_le_mul_of_nonneg_left h3 hn_pos.le
        rw [← mul_assoc (n : ℝ), show (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) = 1 by rw [Real.rpow_neg_one]; field_simp [hn_pos.ne'], one_mul] at h4
        linarith only [h4]
      have hN_49 : (4 / 9 : ℝ) * (n : ℝ) ^ 2 ≤ (N : ℝ) := by
        dsimp only [N]; rw [choose_two_cast]
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hnR]
      have hF_N : ((monoEdges σ_col).card : ℝ) / (N : ℝ) ≤ 7 * Real.log (n : ℝ) / ((n : ℝ) * p n) := by
        have h1 : ((monoEdges σ_col).card : ℝ) ≤ 3 * (n : ℝ) * Real.log (n : ℝ) / p n := by
          have ha := mul_le_mul_of_nonneg_left hs_hi_p hn_pos.le
          linarith only [hF_ub, ha, show (n : ℝ) * (3 * Real.log (n : ℝ) / p n) = 3 * (n : ℝ) * Real.log (n : ℝ) / p n by ring]
        have h2 := div_le_div₀ (by positivity) h1 (by positivity : 0 < (4 / 9 : ℝ) * (n : ℝ) ^ 2) hN_49
        have hrw : 3 * (n : ℝ) * Real.log (n : ℝ) / p n / ((4 / 9 : ℝ) * (n : ℝ) ^ 2)
            = (27 / 4 : ℝ) * Real.log (n : ℝ) / ((n : ℝ) * p n) := by
          field_simp [hn_pos.ne', hp_pos.ne']; ring
        have h27 : (27 / 4 : ℝ) * Real.log (n : ℝ) / ((n : ℝ) * p n) ≤ 7 * Real.log (n : ℝ) / ((n : ℝ) * p n) :=
          div_le_div_of_nonneg_right (by linarith only [hlogn_pos]) (by positivity)
        linarith only [h2, hrw, h27]
      have hF_N_sq : (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2 ≤ 49 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * p n ^ 2) := by
        calc (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2 ≤ (7 * Real.log (n : ℝ) / ((n : ℝ) * p n)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hF_N 2
          _ = 49 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * p n ^ 2) := by ring
      have hprod : 2 * ΔM * (4 * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2)
          ≤ 392 * ω₀ n * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * p n * Real.sqrt (p n)) := by
        have h1 := mul_le_mul hΔM_le (mul_le_mul_of_nonneg_left hF_N_sq (by norm_num : (0 : ℝ) ≤ 4)) (by positivity) (by positivity)
        have hsq : Real.sqrt (p n) * Real.sqrt (p n) = p n := Real.mul_self_sqrt hp_pos.le
        have hrw : 2 * ω₀ n * (Real.sqrt (p n) * (n : ℝ)) * (4 * (49 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * p n ^ 2)))
            = 392 * ω₀ n * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * p n * Real.sqrt (p n)) := by
          field_simp [hn_pos.ne', hp_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']
          nlinarith only [hsq, show (0 : ℝ) < Real.log (n : ℝ) ^ 2 by positivity,
            show (0 : ℝ) < (n : ℝ) by positivity, show (0 : ℝ) < p n by positivity, hω₀4]
        linarith only [h1, hrw]
      have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 392 * ω₀ n * (Real.log (n : ℝ)) ^ 2 by positivity)
        (pow_pos hlogn_pos 3) hnp32
      have hrw : 392 * ω₀ n * (Real.log (n : ℝ)) ^ 2 / (Real.log (n : ℝ)) ^ 3 = 392 * ω₀ n / Real.log (n : ℝ) := by
        field_simp [hlogn_pos.ne']
      have h392 : 392 * ω₀ n / Real.log (n : ℝ) ≤ 800 * ω₀ n / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hω₀4]) hlogn_pos.le
      linarith only [hprod, hdiv, hrw, h392]
    have hT3 : 2 * ΔM * (4 * ((monoEdges σ_col).card : ℝ) * ΔM / (N : ℝ) ^ 2) ≤ 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) := by
      have h1 : 2 * ΔM * (4 * ((monoEdges σ_col).card : ℝ) * ΔM / (N : ℝ) ^ 2)
          = 8 * (ω₀ n) ^ 2 * (p n * (1 - p n)) * ((monoEdges σ_col).card : ℝ) / (N : ℝ) := by
        dsimp only [ΔM, σ_bin]
        have hsq : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ^ 2 = p n * (1 - p n) * (N : ℝ) := Real.sq_sqrt (by positivity)
        have hrw : 2 * (ω₀ n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) *
              (4 * ((monoEdges σ_col).card : ℝ) * (ω₀ n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) / (N : ℝ) ^ 2)
            = 8 * (ω₀ n) ^ 2 * Real.sqrt (p n * (1 - p n) * (N : ℝ)) ^ 2 * ((monoEdges σ_col).card : ℝ) / (N : ℝ) ^ 2 := by ring
        rw [hrw, hsq]; field_simp [hN_pos.ne']
      rw [h1]
      have hF_N : ((monoEdges σ_col).card : ℝ) / (N : ℝ) ≤ 12 * Real.log (n : ℝ) / ((n : ℝ) * p n) := by
        have ha : ((monoEdges σ_col).card : ℝ) ≤ 3 * (n : ℝ) * Real.log (n : ℝ) / p n := by
          have := mul_le_mul_of_nonneg_left hs_hi_p hn_pos.le
          linarith only [hF_ub, this, show (n : ℝ) * (3 * Real.log (n : ℝ) / p n) = 3 * (n : ℝ) * Real.log (n : ℝ) / p n by ring]
        have hb := div_le_div₀ (by positivity) ha (by positivity : 0 < (n : ℝ) ^ 2 / 4) hN_ge
        have hrw : 3 * (n : ℝ) * Real.log (n : ℝ) / p n / ((n : ℝ) ^ 2 / 4) = 12 * Real.log (n : ℝ) / ((n : ℝ) * p n) := by
          field_simp [hn_pos.ne', hp_pos.ne']; ring
        linarith only [hb, hrw]
      have hprod : 8 * (ω₀ n) ^ 2 * (p n * (1 - p n)) * (((monoEdges σ_col).card : ℝ) / (N : ℝ))
          ≤ 96 * (ω₀ n) ^ 2 * Real.log (n : ℝ) / (n : ℝ) := by
        have ha := mul_le_mul_of_nonneg_left hF_N (show 0 ≤ 8 * (ω₀ n) ^ 2 * (p n * (1 - p n)) by positivity)
        have h1m : 1 - p n ≤ 1 := by linarith only [hp_pos]
        have hb : 8 * (ω₀ n) ^ 2 * (p n * (1 - p n)) * (12 * Real.log (n : ℝ) / ((n : ℝ) * p n))
            ≤ 8 * (ω₀ n) ^ 2 * p n * (12 * Real.log (n : ℝ) / ((n : ℝ) * p n)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (by nlinarith only [hp_pos, h1m]) (by positivity)
        have hrw : 8 * (ω₀ n) ^ 2 * p n * (12 * Real.log (n : ℝ) / ((n : ℝ) * p n))
            = 96 * (ω₀ n) ^ 2 * Real.log (n : ℝ) / (n : ℝ) := by field_simp [hp_pos.ne', hn_pos.ne']; ring
        linarith only [ha, hb, hrw]
      have hlog2_n : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hlogn_pos]
        have hle_n : (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (n : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        nlinarith only [hlog2, hle_n]
      have h2 := mul_le_mul_of_nonneg_left hlog2_n (show 0 ≤ 96 * (ω₀ n) ^ 2 by positivity)
      have hrw1 : 8 * (ω₀ n) ^ 2 * (p n * (1 - p n)) * ((monoEdges σ_col).card : ℝ) / (N : ℝ)
          = 8 * (ω₀ n) ^ 2 * (p n * (1 - p n)) * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) := by ring
      have hrw2 : 96 * (ω₀ n) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) = 96 * (ω₀ n) ^ 2 * Real.log (n : ℝ) / (n : ℝ) := by ring
      have hrw3 : 96 * (ω₀ n) ^ 2 * (1 / Real.log (n : ℝ)) = 96 * (ω₀ n) ^ 2 / Real.log (n : ℝ) := by ring
      have h96 : 96 * (ω₀ n) ^ 2 / Real.log (n : ℝ) ≤ 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [sq_nonneg (ω₀ n)]) hlogn_pos.le
      linarith only [hprod, h2, hrw1, hrw2, hrw3, h96]
    have hMm : |(M : ℝ) - (m : ℝ)| ≤ 2 * ΔM := by
      have h1 := abs_sub ((M : ℝ) - p n * (N : ℝ)) ((m : ℝ) - p n * (N : ℝ))
      have hrw : (M : ℝ) - p n * (N : ℝ) - ((m : ℝ) - p n * (N : ℝ)) = (M : ℝ) - (m : ℝ) := by ring
      rw [hrw] at h1; linarith only [h1, hM_win₀, hm_dev_Δ]
    have hmul := mul_le_mul_of_nonneg_right hMm (show 0 ≤ 2 * (((monoEdges σ_col).card - F_i : ℕ) : ℝ) / (N : ℝ)
        + 4 * (((monoEdges σ_col).card : ℝ) / (N : ℝ)) ^ 2 + 4 * ((monoEdges σ_col).card : ℝ) * ΔM / (N : ℝ) ^ 2 by positivity)
    have hdist : ∀ a b c : ℝ, 2 * ΔM * (a + b + c) = 2 * ΔM * a + 2 * ΔM * b + 2 * ΔM * c :=
      fun a b c => by ring
    have hE_split : E_lin = 200 * ω₀ n / Real.log (n : ℝ) + 800 * ω₀ n / Real.log (n : ℝ)
        + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) := by
      dsimp only [E_lin]; ring
    rw [hE_split]
    exact hmul.trans ((hdist _ _ _).trans_le (add_le_add (add_le_add hT1 hT2) hT3))
  -- Sum the term-by-term linearization over `T_m`:
  set α_slope : ℝ := ((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))
  have hTm_lin_mul :
      Real.exp (-α_slope - E_lin) * gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
        ≤ gnmExp n M (fun H => Z_tame H (k n) t_m L2_m) ∧
      gnmExp n M (fun H => Z_tame H (k n) t_m L2_m)
        ≤ Real.exp (-α_slope + E_lin) * gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) := by
    have hZ_eq : ∀ M' : ℕ, gnmExp n M' (fun H => Z_tame H (k n) t_m L2_m)
        = (∑ σ_col ∈ T_m, (((N - (monoEdges σ_col).card).choose M' : ℕ) : ℝ) / ((N.choose M' : ℕ) : ℝ)) / ((k n).factorial : ℝ) := by
      intro M'
      unfold Z_tame tameColoringCount gnmExp
      rw [← Finset.sum_div, div_right_comm]
      congr 1
      have h := gnmExp_coloringSubsetCount (n := n) (m := M') T_m
      unfold gnmExp at h
      rw [h]; refine Finset.sum_congr rfl fun σ_col _ => by rw [← card_monoEdges σ_col]
    rw [hZ_eq M, hZ_eq m, ← mul_div_assoc, ← mul_div_assoc]
    constructor <;> refine div_le_div_of_nonneg_right ?_ hfac_pos.le <;> rw [Finset.mul_sum] <;>
      refine Finset.sum_le_sum fun σ_col hσ_mem => ?_
    · have hF_N8 := (hF_Tm σ_col hσ_mem).2.2.2
      have hFM_lt : (monoEdges σ_col).card + M ≤ N := by
        exact_mod_cast (show (((monoEdges σ_col).card + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_N8, hM_N2, hN_pos])
      have hFm_lt : (monoEdges σ_col).card + m ≤ N := by
        exact_mod_cast (show (((monoEdges σ_col).card + m : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_N8, hm_N2, hN_pos])
      have hpM_pos : 0 < (((N - (monoEdges σ_col).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos hM_le))
      have hpm_pos : 0 < (((N - (monoEdges σ_col).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos hm_le))
      have h1 := (abs_le.mp (hpt_lin σ_col hσ_mem)).1
      have hexp := Real.exp_le_exp.mpr (show -α_slope - E_lin + Real.log ((((N - (monoEdges σ_col).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
          ≤ Real.log ((((N - (monoEdges σ_col).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ)) by dsimp only [α_slope]; linarith only [h1])
      rwa [Real.exp_add, Real.exp_log hpm_pos, Real.exp_log hpM_pos] at hexp
    · have hF_N8 := (hF_Tm σ_col hσ_mem).2.2.2
      have hFM_lt : (monoEdges σ_col).card + M ≤ N := by
        exact_mod_cast (show (((monoEdges σ_col).card + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_N8, hM_N2, hN_pos])
      have hFm_lt : (monoEdges σ_col).card + m ≤ N := by
        exact_mod_cast (show (((monoEdges σ_col).card + m : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_N8, hm_N2, hN_pos])
      have hpM_pos : 0 < (((N - (monoEdges σ_col).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos hM_le))
      have hpm_pos : 0 < (((N - (monoEdges σ_col).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos hm_le))
      have h1 := (abs_le.mp (hpt_lin σ_col hσ_mem)).2
      have hexp := Real.exp_le_exp.mpr (show Real.log ((((N - (monoEdges σ_col).card).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
          ≤ -α_slope + E_lin + Real.log ((((N - (monoEdges σ_col).card).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) by dsimp only [α_slope]; linarith only [h1])
      rwa [Real.exp_add, Real.exp_log hpm_pos, Real.exp_log hpM_pos] at hexp
  have hEM_Tm_pos : 0 < gnmExp n M (fun H => Z_tame H (k n) t_m L2_m) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hEm_Tm_pos) hTm_lin_mul.1
  have hTm_lin_log : |Real.log (gnmExp n M (fun H => Z_tame H (k n) t_m L2_m))
      - Real.log (gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)) + α_slope| ≤ E_lin := by
    rw [abs_le]; constructor
    · have h := Real.log_le_log (mul_pos (Real.exp_pos _) hEm_Tm_pos) hTm_lin_mul.1
      rw [Real.log_mul (Real.exp_pos _).ne' hEm_Tm_pos.ne', Real.log_exp] at h; linarith only [h]
    · have h := Real.log_le_log hEM_Tm_pos hTm_lin_mul.2
      rw [Real.log_mul (Real.exp_pos _).ne' hEm_Tm_pos.ne', Real.log_exp] at h; linarith only [h]
  -- Deduce mass gap `(E_M[Z_all] - E_M[Z_{T_m}]) / E_M[Z_{T_m}]`:
  have hZall_lin := hs.2.2.2.2.2.2.2.2.2 M hM_le hM_win₀
  have hEm_all_pos : 0 < gnmExp n m (fun H => Z_all H (k n)) := by
    have hle : gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) ≤ gnmExp n m (fun H => Z_all H (k n)) := by
      unfold gnmExp
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => le_trans (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_m) htm_lt H).1 (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_m) htm_lt H).2) (Nat.cast_nonneg _)
    exact lt_of_lt_of_le hEm_Tm_pos hle
  have hEM_all_pos : 0 < gnmExp n M (fun H => Z_all H (k n)) := by
    have hle : gnmExp n M (fun H => Z_tame H (k n) t_m L2_m) ≤ gnmExp n M (fun H => Z_all H (k n)) := by
      unfold gnmExp
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => le_trans (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_m) htm_lt H).1 (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_m) htm_lt H).2) (Nat.cast_nonneg _)
    exact lt_of_lt_of_le hEM_Tm_pos hle
  have hEm_all_le : gnmExp n m (fun H => Z_all H (k n)) ≤ (1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) * gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) := by
    have h1 := (div_le_iff₀ hEm_Tm_pos).mp hgap_m; linarith only [h1]
  have hEM_all_le : gnmExp n M (fun H => Z_all H (k n))
      ≤ Real.exp (2 * E_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) * (1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)))
          * gnmExp n M (fun H => Z_tame H (k n) t_m L2_m) := by
    have h1 := (abs_le.mp hZall_lin).2
    have h2 : Real.log (gnmExp n M (fun H => Z_all H (k n)))
        ≤ (-α_slope + E_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) + Real.log (gnmExp n m (fun H => Z_all H (k n))) := by
      dsimp only [α_slope, E_lin]; linarith only [h1]
    have h3 := Real.exp_le_exp.mpr h2
    rw [Real.exp_add, Real.exp_log hEM_all_pos, Real.exp_log hEm_all_pos] at h3
    have h4 : gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)
        ≤ Real.exp (α_slope + E_lin) * gnmExp n M (fun H => Z_tame H (k n) t_m L2_m) := by
      have ha := mul_le_mul_of_nonneg_left hTm_lin_mul.1 (Real.exp_pos (α_slope + E_lin)).le
      rw [← mul_assoc, ← Real.exp_add, show α_slope + E_lin + (-α_slope - E_lin) = 0 by ring, Real.exp_zero, one_mul] at ha
      exact ha
    have h5 := le_trans h3 (mul_le_mul_of_nonneg_left (le_trans hEm_all_le (mul_le_mul_of_nonneg_left h4 (by positivity))) (Real.exp_pos _).le)
    refine le_trans h5 (le_of_eq ?_)
    have hrw : Real.exp (-α_slope + E_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) *
          ((1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) * (Real.exp (α_slope + E_lin) * gnmExp n M (fun H => Z_tame H (k n) t_m L2_m)))
        = (Real.exp (-α_slope + E_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) * Real.exp (α_slope + E_lin))
          * (1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) * gnmExp n M (fun H => Z_tame H (k n) t_m L2_m) := by ring
    rw [hrw, ← Real.exp_add, show (-α_slope + E_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) + (α_slope + E_lin)
      = 2 * E_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) by ring]
  have hmass_gap : (gnmExp n M (fun H => Z_all H (k n)) - gnmExp n M (fun H => Z_tame H (k n) t_m L2_m))
      / gnmExp n M (fun H => Z_tame H (k n) t_m L2_m)
      ≤ Real.exp (2 * E_lin + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) * (1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ))) - 1 := by
    rw [div_le_iff₀ hEM_Tm_pos]; linarith only [hEM_all_le]
  -- Deduce `Z_surj` linearization from `Z_tame ≤ Z_surj ≤ Z_all` sandwich at `M` and `m`:
  have hSurj_lin : |Real.log (gnmExp n M (fun H => Z_surj H (k n)))
      - Real.log (gnmExp n m (fun H => Z_surj H (k n))) + α_slope|
      ≤ 3 * E_lin + 32 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) + 8 := by
    have hsw : ∀ M' : ℕ,
        gnmExp n M' (fun H => Z_tame H (k n) t_m L2_m) ≤ gnmExp n M' (fun H => Z_surj H (k n)) ∧
        gnmExp n M' (fun H => Z_surj H (k n)) ≤ gnmExp n M' (fun H => Z_all H (k n)) := fun M' =>
      ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_m) htm_lt H).1) (Nat.cast_nonneg _),
       div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_m) htm_lt H).2) (Nat.cast_nonneg _)⟩
    have hlogM_lo : Real.log (gnmExp n M (fun H => Z_tame H (k n) t_m L2_m)) ≤ Real.log (gnmExp n M (fun H => Z_surj H (k n))) :=
      Real.log_le_log hEM_Tm_pos (hsw M).1
    have hlogM_hi : Real.log (gnmExp n M (fun H => Z_surj H (k n))) ≤ Real.log (gnmExp n M (fun H => Z_all H (k n))) :=
      Real.log_le_log (lt_of_lt_of_le hEM_Tm_pos (hsw M).1) (hsw M).2
    have hlogm_lo : Real.log (gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)) ≤ Real.log (gnmExp n m (fun H => Z_surj H (k n))) :=
      Real.log_le_log hEm_Tm_pos (hsw m).1
    have hlogm_hi : Real.log (gnmExp n m (fun H => Z_surj H (k n))) ≤ Real.log (gnmExp n m (fun H => Z_all H (k n))) :=
      Real.log_le_log (lt_of_lt_of_le hEm_Tm_pos (hsw m).1) (hsw m).2
    have hlog_m_gap : Real.log (gnmExp n m (fun H => Z_all H (k n))) - Real.log (gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)) ≤ 4 := by
      have h1 := Real.log_le_log hEm_all_pos hEm_all_le
      rw [Real.log_mul (by positivity) hEm_Tm_pos.ne'] at h1
      have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) by positivity)
      have hkp : (k n : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hk_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hk_pos _)]
        exact Real.one_le_rpow (by exact_mod_cast hk1) (by positivity)
      linarith only [h1, h2, hkp]
    have hElin_nn : 0 ≤ E_lin := by dsimp only [E_lin]; positivity
    have hkp_nn : 0 ≤ (k n : ℝ) ^ (-(ε / 32 : ℝ)) := by positivity
    rw [abs_le]; constructor
    · linarith only [hlogM_lo, hlogm_hi, hlog_m_gap, (abs_le.mp hTm_lin_log).1, hElin_nn, hkp_nn]
    · linarith only [hlogM_hi, hlogm_lo, hlog_m_gap, (abs_le.mp hZall_lin).2, hElin_nn, hkp_nn]
  exact ⟨hEM_Tm_pos, hTm_lin_log, hmass_gap, hSurj_lin⟩

/-- **1. `Y_all` Log-Normal CLT & Unconditional LLN Failure in `G(n, p)`:**
Follows identically from `Z_all = Y_all / k!` by exact scale-invariance of log-ratios and ratios. -/
theorem main_thm_1_5_1_Y_all_clt_and_failure_gnp {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ) (k : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) :
    (∀ t : ℝ, Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      gnpProb n (p n) (fun G =>
        0 < Y_all G (k n) ∧
        (Real.log (Y_all G (k n)) - Real.log (gnmExp n m (fun H => Y_all H (k n))))
          / sigma_edge n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        Y_all G (k n) / gnpExp n (p n) (fun H => Y_all H (k n))
          ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k n)) ^ 2))) atTop (nhds 1)) := by
  have hall := main_thm_1_5_1_lognormal_clt_and_uncond_failure_gnp hε0 hε2 p ω k hp_lo hp_hi hω_top hω_ub hk_lo hk_hi
  have hpkg := near_threshold_tame_surj_all_package hε0 hε2 p ω k hp_lo hp_hi hω_top hω_ub hk_lo hk_hi
  constructor
  · intro t
    refine (hall.2.2.1 t).congr' ?_
    filter_upwards [hpkg] with n hp
    dsimp only at hp ⊢
    set m := Nat.floor (p n * (n.choose 2 : ℝ))
    set q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
    set t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
    set L2_m : ℝ := 2 * (k n : ℝ) / q_m
    have hfac_pos : (0 : ℝ) < ((k n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hEZ_eq : gnmExp n m (fun H => Z_all H (k n)) = gnmExp n m (fun H => Y_all H (k n)) / ((k n).factorial : ℝ) := by
      unfold Z_all gnmExp; rw [← Finset.sum_div, div_right_comm]
    have hEm_all_pos : 0 < gnmExp n m (fun H => Z_all H (k n)) := by
      have hle : gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) ≤ gnmExp n m (fun H => Z_all H (k n)) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ =>
          le_trans (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_m) hp.2.2.2.2.2.2.1 H).1
            (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_m) hp.2.2.2.2.2.2.1 H).2) (Nat.cast_nonneg _)
      exact lt_of_lt_of_le hp.2.2.2.2.2.2.2.1 hle
    have hEm_Y_pos : 0 < gnmExp n m (fun H => Y_all H (k n)) :=
      (div_pos_iff_of_pos_right hfac_pos).mp (by rwa [← hEZ_eq])
    congr 1; funext G
    have hZ_eq : Z_all G (k n) = Y_all G (k n) / ((k n).factorial : ℝ) := rfl
    apply propext; constructor
    · rintro ⟨hZpos, hle⟩
      have hYpos : 0 < Y_all G (k n) := (div_pos_iff_of_pos_right hfac_pos).mp hZpos
      refine ⟨hYpos, ?_⟩
      rw [hZ_eq, hEZ_eq, Real.log_div hYpos.ne' hfac_pos.ne', Real.log_div hEm_Y_pos.ne' hfac_pos.ne'] at hle
      simpa [sub_sub_sub_cancel_right] using hle
    · rintro ⟨hYpos, hle⟩
      have hZpos : 0 < Z_all G (k n) := div_pos hYpos hfac_pos
      refine ⟨hZpos, ?_⟩
      rw [hZ_eq, hEZ_eq, Real.log_div hYpos.ne' hfac_pos.ne', Real.log_div hEm_Y_pos.ne' hfac_pos.ne']
      simpa [sub_sub_sub_cancel_right] using hle
  · intro δ hδ
    refine (hall.2.2.2 δ hδ).congr fun n => ?_
    have hfac_pos : (0 : ℝ) < ((k n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hEp_eq : gnpExp n (p n) (fun H => Z_all H (k n)) = gnpExp n (p n) (fun H => Y_all H (k n)) / ((k n).factorial : ℝ) := by
      unfold Z_all; exact gnpExp_div_const (p n) ((k n).factorial : ℝ) (fun H => Y_all H (k n))
    congr 1; funext G
    have hZ_eq : Z_all G (k n) = Y_all G (k n) / ((k n).factorial : ℝ) := rfl
    rw [hZ_eq, hEp_eq, div_div_div_cancel_right₀ hfac_pos.ne']

/-- **2. `Z_surj` Log-Normal CLT & Unconditional LLN Failure in `G(n, p)`:** -/
theorem main_thm_1_5_1_Z_surj_clt_and_failure_gnp {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ) (k : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) :
    (∀ t : ℝ, Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      gnpProb n (p n) (fun G =>
        0 < Z_surj G (k n) ∧
        (Real.log (Z_surj G (k n)) - Real.log (gnmExp n m (fun H => Z_surj H (k n))))
          / sigma_edge n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        Z_surj G (k n) / gnpExp n (p n) (fun H => Z_surj H (k n))
          ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k n)) ^ 2))) atTop (nhds 1)) := by
  obtain ⟨hp0, hp1, hvar_top⟩ := std_gnp_density_basics hε0 p hp_lo hp_hi
  obtain ⟨hω₀_top, hω₀_le_ω, hElin_zero⟩ := omega0_basics ω hω_top
  set ω₀ : ℕ → ℝ := fun n => min (ω n) (Real.log (Real.log (n : ℝ)))
  have hpkg := near_threshold_tame_surj_all_package hε0 hε2 p ω k hp_lo hp_hi hω_top hω_ub hk_lo hk_hi
  have hunif := main_thm_1_5_1_lln_uniform_gnm (δ := 1 / 2) hε0 hε2 (by norm_num) p ω hp_lo hp_hi hω_top hω_ub
  have hGood : Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ∧
        |Z_surj G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_surj H (k n)) - 1| < 1 / 2)) atTop (nhds 1) := by
    refine gnpProb_good_event_tendsto_one p ω₀ (fun n G => Z_surj G (k n)) hp0 hp1 hω₀_top fun η hη => ?_
    filter_upwards [eventually_ge_atTop 10, hp0, hp1, hω_top.eventually_ge_atTop 4,
      hk_lo, hk_hi, hunif η hη, tendsto_log_nat_atTop.eventually_ge_atTop 10] with
      n hn hp_pos hp_lt1 hω4 hkl hkh hu hlog M hM_le hM_win₀
    have hM_win : |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) :=
      le_trans hM_win₀ (mul_le_mul_of_nonneg_right (hω₀_le_ω n) (Real.sqrt_nonneg _))
    have hM_ab := abs_le.mp hM_win
    have hMlo : M_minus n (p n) (ω n) ≤ M := by
      unfold M_minus
      by_cases hneg : p n * (n.choose 2 : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ 0
      · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
      · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
    have hMhi : M ≤ M_plus n (p n) (ω n) := by
      unfold M_plus
      exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (n.choose 2 : ℝ) + ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
    have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
    have hK1 := K_gnm_monotone_m (by omega) hMlo hM_le hη1
    have hK2 := K_gnm_monotone_m (by omega) hMhi (min_le_right _ _) hη1
    exact ((hu M hM_le hM_win).1 (k n) (by omega)
      (le_trans (by exact_mod_cast (show k n - K_gnm n M (1 / ω n) ≤ k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
        (le_trans hkh (div_le_div_of_nonneg_right (by exact_mod_cast hK1) (by positivity))))).2.1
  have hσ_lo : ∀ᶠ n : ℕ in atTop, (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ sigma_edge n (p n) (k n) := by
    filter_upwards [hpkg] with n hp; exact hp.2.2.2.2.2.1
  have hσ_top : Tendsto (fun n : ℕ => sigma_edge n (p n) (k n)) atTop atTop :=
    tendsto_atTop_mono' atTop hσ_lo
      (Tendsto.const_mul_atTop (by norm_num) ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_log_nat_atTop))
  have hlin : ∀ᶠ n : ℕ in atTop,
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let F_i := equitableMonoPairs n (k n)
      ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        |Real.log (gnmExp n M (fun H => Z_surj H (k n))) - Real.log (gnmExp n m (fun H => Z_surj H (k n)))
          + ((F_i : ℝ) / ((1 - p n) * (n.choose 2 : ℝ))) * ((M : ℝ) - (m : ℝ))| ≤ 50 := by
    filter_upwards [hpkg, hElin_zero.eventually (Iic_mem_nhds one_pos)] with n hp hE1
    dsimp only at hp ⊢
    intro M hM_le hM_win₀
    have h1 := (hp.2.2.2.2.2.2.2.2.2.2.2 M hM_le hM_win₀).2.2.2
    have hkp1 : (k n : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 := by
      have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hp.2.1
      rw [Real.rpow_neg hk_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hk_pos _)]
      exact Real.one_le_rpow (by exact_mod_cast hp.2.1) (by positivity)
    linarith only [h1, hE1, hkp1]
  have hEm_pos : ∀ᶠ n : ℕ in atTop, 0 < gnmExp n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun H => Z_surj H (k n)) := by
    filter_upwards [hpkg] with n hp
    dsimp only at hp
    set m := Nat.floor (p n * (n.choose 2 : ℝ))
    set q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
    set t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
    set L2_m : ℝ := 2 * (k n : ℝ) / q_m
    have hle : gnmExp n m (fun H => Z_tame H (k n) t_m L2_m) ≤ gnmExp n m (fun H => Z_surj H (k n)) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_m) hp.2.2.2.2.2.2.1 H).1) (Nat.cast_nonneg _)
    exact lt_of_lt_of_le hp.2.2.2.2.2.2.2.1 hle
  have hEp_pos : ∀ᶠ n : ℕ in atTop, 0 < gnpExp n (p n) (fun H => Z_surj H (k n)) := by
    filter_upwards [hpkg, hp0, hp1] with n hp hp_pos hp_lt1
    dsimp only at hp
    set m := Nat.floor (p n * (n.choose 2 : ℝ))
    set q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
    set t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
    set L2_m : ℝ := 2 * (k n : ℝ) / q_m
    have hle : gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m) ≤ gnpExp n (p n) (fun H => Z_surj H (k n)) :=
      Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_m) hp.2.2.2.2.2.2.1 H).1
        (gnpWeight_nonneg hp_pos.le hp_lt1.le H)
    exact lt_of_lt_of_le hp.2.2.2.2.2.2.2.2.1 hle
  have hgap : ∀ᶠ n : ℕ in atTop,
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      gnmExp n m (fun H => Z_surj H (k n))
        ≤ 2 * Real.exp (-(1 / 2 : ℝ) * (sigma_edge n (p n) (k n)) ^ 2 + 3) * gnpExp n (p n) (fun H => Z_surj H (k n)) := by
    filter_upwards [hpkg] with n hp; exact hp.2.2.2.2.2.2.2.2.2.2.1
  have hω₀_ub : ∀ᶠ n : ℕ in atTop, ω₀ n ≤ Real.log (n : ℝ) := by
    filter_upwards [hω_ub] with n h; exact le_trans (hω₀_le_ω n) h
  exact ⟨gnp_lognormal_clt_of_linearization_and_good p ω₀ k (fun n G => Z_surj G (k n)) 50 (by norm_num)
      hp0 hp1 hvar_top (fun _ G => Z_surj_nonneg G _) hGood hσ_top hlin,
    gnp_uncond_lln_failure_of_linearization_and_gap p ω₀ k (fun n G => Z_surj G (k n)) 50 2 (by norm_num) (by norm_num)
      hp0 hp1 hvar_top hω₀_ub (fun _ G => Z_surj_nonneg G _) hGood hσ_lo hEm_pos hEp_pos hlin hgap⟩

/-- **3. `Z_tame` Conditional LLN (both fixed-`m` cap and `e(G)`-cap), Log-Normal CLT, and Unconditional LLN Failure in `G(n, p)`:** -/
theorem main_thm_1_5_1_Z_tame_cond_lln_clt_and_failure_gnp {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ) (k : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) :
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
      let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
      let L2_m : ℝ := 2 * (k n : ℝ) / q_m
      gnpProb n (p n) (fun G =>
        δ ≤ |Z_tame G (k n) t_m L2_m / gnmExp n G.edgeFinset.card (fun H => Z_tame H (k n) t_m L2_m) - 1|))
      atTop (nhds 0)) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        let p_G : ℝ := (G.edgeFinset.card : ℝ) / (n.choose 2 : ℝ)
        let q_G : ℝ := -Real.log (1 - p_G)
        let t_G : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_G)
        let L2_G : ℝ := 2 * (k n : ℝ) / q_G
        δ ≤ |Z_tame G (k n) t_G L2_G / gnmExp n G.edgeFinset.card (fun H => Z_tame H (k n) t_G L2_G) - 1|))
      atTop (nhds 0)) ∧
    (∀ t : ℝ, Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
      let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
      let L2_m : ℝ := 2 * (k n : ℝ) / q_m
      gnpProb n (p n) (fun G =>
        0 < Z_tame G (k n) t_m L2_m ∧
        (Real.log (Z_tame G (k n) t_m L2_m) - Real.log (gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)))
          / sigma_edge n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
      let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
      let L2_m : ℝ := 2 * (k n : ℝ) / q_m
      gnpProb n (p n) (fun G =>
        Z_tame G (k n) t_m L2_m / gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m)
          ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k n)) ^ 2))) atTop (nhds 1)) := by
  obtain ⟨hp0, hp1, hvar_top⟩ := std_gnp_density_basics hε0 p hp_lo hp_hi
  obtain ⟨hω₀_top, hω₀_le_ω, hElin_zero⟩ := omega0_basics ω hω_top
  set ω₀ : ℕ → ℝ := fun n => min (ω n) (Real.log (Real.log (n : ℝ)))
  have hpkg := near_threshold_tame_surj_all_package hε0 hε2 p ω k hp_lo hp_hi hω_top hω_ub hk_lo hk_hi
  -- Define fixed-`m` tame observable:
  let ZT : (n : ℕ) → SimpleGraph (Fin n) → ℝ := fun n G =>
    let m := Nat.floor (p n * (n.choose 2 : ℝ))
    let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
    let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
    let L2_m : ℝ := 2 * (k n : ℝ) / q_m
    Z_tame G (k n) t_m L2_m
  -- Helper: uniform-`M` LLN on `𝓜_{ω₀}` for `ZT` via `gnmProb_ratio_lln_of_upper_markov` + `Z_all`:
  have hunif_ZT : ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        gnmProb n M (fun G => δ ≤ |ZT n G / gnmExp n M (ZT n) - 1|) ≤ η := by
    intro δ hδ η hη
    have hu_all := main_thm_1_5_1_lln_uniform_gnm (δ := δ / 6) hε0 hε2 (by positivity) p ω hp_lo hp_hi hω_top hω_ub (η / 2) (by positivity)
    set γ_tgt : ℝ := min (min (δ / 6) 1) (δ * η / 6)
    have hγ_pos : 0 < γ_tgt := lt_min (lt_min (by positivity) one_pos) (by positivity)
    have hkp_zero : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ))) atTop (nhds 0) := by
      have hrw : (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)))
          =ᶠ[atTop] (fun n : ℕ => (n : ℝ) ^ (-(ε / 96 : ℝ))) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [← Real.rpow_mul (Nat.cast_nonneg n)]; congr 2; ring
      exact ((tendsto_rpow_neg_atTop (show (0 : ℝ) < ε / 96 by positivity)).comp tendsto_natCast_atTop_atTop).congr' hrw.symm
    have hgap_zero : Tendsto (fun n : ℕ =>
        Real.exp (2 * (1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ))
          + 16 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)))
        * (1 + 4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ))) - 1) atTop (nhds 0) := by
      have harg : Tendsto (fun n : ℕ =>
          2 * (1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ))
            + 16 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ))) atTop (nhds 0) := by
        simpa using (hElin_zero.const_mul 2).add (hkp_zero.const_mul 16)
      have hexp : Tendsto (fun n : ℕ => Real.exp (2 * (1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ))
          + 16 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)))) atTop (nhds 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg
      have hfac : Tendsto (fun n : ℕ => 1 + 4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ))) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add (hkp_zero.const_mul 4)
      have hprod := (hexp.mul hfac).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using hprod
    filter_upwards [eventually_ge_atTop 10, hp0, hp1, hω_top.eventually_ge_atTop 4,
      hk_lo, hk_hi, hu_all, hpkg, hgap_zero.eventually (Iic_mem_nhds hγ_pos),
      tendsto_log_nat_atTop.eventually_ge_atTop 10] with
      n hn hp_pos hp_lt1 hω4 hkl hkh hu hp hgap_n hlog M hM_le hM_win₀
    have hM_win : |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) :=
      le_trans hM_win₀ (mul_le_mul_of_nonneg_right (hω₀_le_ω n) (Real.sqrt_nonneg _))
    have hM_ab := abs_le.mp hM_win
    have hMlo : M_minus n (p n) (ω n) ≤ M := by
      unfold M_minus
      by_cases hneg : p n * (n.choose 2 : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ 0
      · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
      · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
    have hMhi : M ≤ M_plus n (p n) (ω n) := by
      unfold M_plus
      exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (n.choose 2 : ℝ) + ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
    have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
    have hK1 := K_gnm_monotone_m (by omega) hMlo hM_le hη1
    have hK2 := K_gnm_monotone_m (by omega) hMhi (min_le_right _ _) hη1
    have hall_le := ((hu M hM_le hM_win).1 (k n) (by omega)
      (le_trans (by exact_mod_cast (show k n - K_gnm n M (1 / ω n) ≤ k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
        (le_trans hkh (div_le_div_of_nonneg_right (by exact_mod_cast hK1) (by positivity))))).2.2.1
    have hM_pkg := hp.2.2.2.2.2.2.2.2.2.2.2 M hM_le hM_win₀
    have hkp_mono : (k n : ℝ) ^ (-(ε / 32 : ℝ)) ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) hp.2.2.2.1 (by linarith only [hε0])
    have hgap_le : (gnmExp n M (fun H => Z_all H (k n)) - gnmExp n M (ZT n)) / gnmExp n M (ZT n) ≤ γ_tgt := by
      refine le_trans hM_pkg.2.2.1 (le_trans ?_ hgap_n)
      have ha : Real.exp (2 * (1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ))
            + 16 * (k n : ℝ) ^ (-(ε / 32 : ℝ)))
          ≤ Real.exp (2 * (1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ))
            + 16 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith only [hkp_mono])
      have hb : 1 + 4 * (k n : ℝ) ^ (-(ε / 32 : ℝ)) ≤ 1 + 4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-(ε / 32 : ℝ)) := by
        linarith only [hkp_mono]
      have hc := mul_le_mul ha hb (by positivity) (Real.exp_pos _).le
      linarith only [hc]
    have htr := gnmProb_ratio_lln_of_upper_markov (n := n) (M := M) (ZT n) (fun G => Z_all G (k n))
      hδ (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (min_le_left _ _) (min_le_right _ _))
      (fun G => by
        set m := Nat.floor (p n * (n.choose 2 : ℝ))
        set q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
        set L2_m : ℝ := 2 * (k n : ℝ) / q_m
        exact le_trans (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_m) hp.2.2.2.2.2.2.1 G).1
          (Z_tame_le_Z_surj_le_Z_all (L2_cap := L2_m) hp.2.2.2.2.2.2.1 G).2)
      hM_pkg.1 hgap_le
    have h3γ : (3 / δ) * γ_tgt ≤ η / 2 := by
      have h1 : γ_tgt ≤ δ * η / 6 := min_le_right _ _
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 / δ by positivity)
      have hrw : (3 / δ) * (δ * η / 6) = η / 2 := by field_simp [hδ.ne']; ring
      linarith only [hm, hrw]
    linarith only [htr, hall_le, h3γ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Fixed-cap `Z_tame` conditional LLN in `G(n, p)`:
    intro δ hδ
    refine gnpProb_tendsto_zero_of_uniform_window p ω₀ _ hp0 hp1 hω₀_top fun η hη => ?_
    filter_upwards [hunif_ZT δ hδ η hη] with n hn M hM_le hM_win₀
    have heq : gnmProb n M (fun G => δ ≤ |ZT n G / gnmExp n G.edgeFinset.card (ZT n) - 1|)
        = gnmProb n M (fun G => δ ≤ |ZT n G / gnmExp n M (ZT n) - 1|) := by
      unfold gnmProb; congr 1
      refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
      ext G; simp only [graphsWithEdges, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1.2] at h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1.2]; exact h2⟩
    rw [heq]; exact hn M hM_le hM_win₀
  · -- (2) `e(G)`-cap `Z_tame` conditional LLN in `G(n, p)`:
    intro δ hδ
    have hunif := main_thm_1_5_1_lln_uniform_gnm hε0 hε2 hδ p ω hp_lo hp_hi hω_top hω_ub
    refine gnpProb_tendsto_zero_of_uniform_window p ω _ hp0 hp1 hω_top fun η hη => ?_
    filter_upwards [eventually_ge_atTop 10, hp0, hp1, hω_top.eventually_ge_atTop 4,
      hk_lo, hk_hi, hunif η hη, tendsto_log_nat_atTop.eventually_ge_atTop 10] with
      n hn hp_pos hp_lt1 hω4 hkl hkh hu hlog M hM_le hM_win
    have hM_ab := abs_le.mp hM_win
    have hMlo : M_minus n (p n) (ω n) ≤ M := by
      unfold M_minus
      by_cases hneg : p n * (n.choose 2 : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ 0
      · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
      · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
    have hMhi : M ≤ M_plus n (p n) (ω n) := by
      unfold M_plus
      exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (n.choose 2 : ℝ) + ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
    have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
    have hK1 := K_gnm_monotone_m (by omega) hMlo hM_le hη1
    have hK2 := K_gnm_monotone_m (by omega) hMhi (min_le_right _ _) hη1
    have heq : gnmProb n M (fun G =>
        let p_G : ℝ := (G.edgeFinset.card : ℝ) / (n.choose 2 : ℝ)
        let q_G : ℝ := -Real.log (1 - p_G)
        let t_G : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_G)
        let L2_G : ℝ := 2 * (k n : ℝ) / q_G
        δ ≤ |Z_tame G (k n) t_G L2_G / gnmExp n G.edgeFinset.card (fun H => Z_tame H (k n) t_G L2_G) - 1|)
      = gnmProb n M (fun G =>
        let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
        let q_M : ℝ := -Real.log (1 - p_M)
        let t_M : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_M)
        let L2_M : ℝ := 2 * (k n : ℝ) / q_M
        δ ≤ |Z_tame G (k n) t_M L2_M / gnmExp n M (fun H => Z_tame H (k n) t_M L2_M) - 1|) := by
      unfold gnmProb; congr 1
      refine congrArg (fun F : Finset (SimpleGraph (Fin n)) => (F.card : ℝ)) ?_
      ext G; simp only [graphsWithEdges, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1.2] at h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1.2]; exact h2⟩
    rw [heq]
    exact ((hu M hM_le hM_win).1 (k n) (by omega)
      (le_trans (by exact_mod_cast (show k n - K_gnm n M (1 / ω n) ≤ k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
        (le_trans hkh (div_le_div_of_nonneg_right (by exact_mod_cast hK1) (by positivity))))).1
  · -- (3) Fixed-cap `Z_tame` Log-Normal CLT in `G(n, p)`:
    have hGood := gnpProb_good_event_tendsto_one p ω₀ ZT hp0 hp1 hω₀_top (hunif_ZT (1 / 2) (by norm_num))
    have hσ_lo : ∀ᶠ n : ℕ in atTop, (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ sigma_edge n (p n) (k n) := by
      filter_upwards [hpkg] with n hp; exact hp.2.2.2.2.2.1
    have hσ_top : Tendsto (fun n : ℕ => sigma_edge n (p n) (k n)) atTop atTop :=
      tendsto_atTop_mono' atTop hσ_lo
        (Tendsto.const_mul_atTop (by norm_num) ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_log_nat_atTop))
    have hlin : ∀ᶠ n : ℕ in atTop,
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        let F_i := equitableMonoPairs n (k n)
        ∀ M : ℕ, M ≤ n.choose 2 →
          |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
          |Real.log (gnmExp n M (ZT n)) - Real.log (gnmExp n m (ZT n))
            + ((F_i : ℝ) / ((1 - p n) * (n.choose 2 : ℝ))) * ((M : ℝ) - (m : ℝ))| ≤ 1 := by
      filter_upwards [hpkg, hElin_zero.eventually (Iic_mem_nhds one_pos)] with n hp hE1
      dsimp only at hp ⊢
      intro M hM_le hM_win₀
      exact le_trans (hp.2.2.2.2.2.2.2.2.2.2.2 M hM_le hM_win₀).2.1 hE1
    exact gnp_lognormal_clt_of_linearization_and_good p ω₀ k ZT 1 zero_le_one
      hp0 hp1 hvar_top (fun _ G => Z_tame_nonneg G _ _ _) hGood hσ_top hlin
  · -- (4) Fixed-cap `Z_tame` unconditional LLN failure in `G(n, p)`:
    have hGood := gnpProb_good_event_tendsto_one p ω₀ ZT hp0 hp1 hω₀_top (hunif_ZT (1 / 2) (by norm_num))
    have hσ_lo : ∀ᶠ n : ℕ in atTop, (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ sigma_edge n (p n) (k n) := by
      filter_upwards [hpkg] with n hp; exact hp.2.2.2.2.2.1
    have hlin : ∀ᶠ n : ℕ in atTop,
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        let F_i := equitableMonoPairs n (k n)
        ∀ M : ℕ, M ≤ n.choose 2 →
          |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
          |Real.log (gnmExp n M (ZT n)) - Real.log (gnmExp n m (ZT n))
            + ((F_i : ℝ) / ((1 - p n) * (n.choose 2 : ℝ))) * ((M : ℝ) - (m : ℝ))| ≤ 1 := by
      filter_upwards [hpkg, hElin_zero.eventually (Iic_mem_nhds one_pos)] with n hp hE1
      dsimp only at hp ⊢
      intro M hM_le hM_win₀
      exact le_trans (hp.2.2.2.2.2.2.2.2.2.2.2 M hM_le hM_win₀).2.1 hE1
    have hEm_pos : ∀ᶠ n : ℕ in atTop, 0 < gnmExp n (Nat.floor (p n * (n.choose 2 : ℝ))) (ZT n) := by
      filter_upwards [hpkg] with n hp; exact hp.2.2.2.2.2.2.2.1
    have hEp_pos : ∀ᶠ n : ℕ in atTop, 0 < gnpExp n (p n) (ZT n) := by
      filter_upwards [hpkg] with n hp; exact hp.2.2.2.2.2.2.2.2.1
    have hgap : ∀ᶠ n : ℕ in atTop,
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        gnmExp n m (ZT n) ≤ 1 * Real.exp (-(1 / 2 : ℝ) * (sigma_edge n (p n) (k n)) ^ 2 + 3) * gnpExp n (p n) (ZT n) := by
      filter_upwards [hpkg] with n hp; simpa using hp.2.2.2.2.2.2.2.2.2.1
    have hω₀_ub : ∀ᶠ n : ℕ in atTop, ω₀ n ≤ Real.log (n : ℝ) := by
      filter_upwards [hω_ub] with n h; exact le_trans (hω₀_le_ω n) h
    exact gnp_uncond_lln_failure_of_linearization_and_gap p ω₀ k ZT 1 1 zero_le_one le_rfl
      hp0 hp1 hvar_top hω₀_ub (fun _ G => Z_tame_nonneg G _ _ _) hGood hσ_lo hEm_pos hEp_pos hlin hgap

set_option maxHeartbeats 800000 in
/-- **Structural Package for Equitable Colorings `Z_eq`:**
Exact single-term unit-edge linearization (zero `F - F_bal` error!), exact `sigma_edge(k_eq)`
asymptotics, and exact `G(n, m)`-vs-`G(n, p)` strict-concavity mean gap for `Z_eq`. -/
private lemma near_threshold_eq_package {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ) (k_eq : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hkeq_lo : ∀ᶠ n : ℕ in atTop, K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k_eq n)
    (hkeq_hi : ∀ᶠ n : ℕ in atTop,
      ((k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) :
    let ω₀ : ℕ → ℝ := fun n => min (ω n) (Real.log (Real.log (n : ℝ)))
    ∀ᶠ n : ℕ in atTop,
      let N := n.choose 2
      let m := Nat.floor (p n * (N : ℝ))
      let s : ℝ := (n : ℝ) / (k_eq n : ℝ)
      let F_i := equitableMonoPairs n (k_eq n)
      let σ_e := sigma_edge n (p n) (k_eq n)
      let E_lin : ℝ := 1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ)
      10000 ≤ n ∧ 1 ≤ k_eq n ∧ k_eq n ≤ n ∧
      (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s ∧
      (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ σ_e ∧
      |σ_e / (s * Real.sqrt (p n) / Real.sqrt 2) - 1| ≤ 10 / Real.log (n : ℝ) ∧
      0 < gnmExp n m (fun H => Z_eq H (k_eq n)) ∧
      0 < gnpExp n (p n) (fun H => Z_eq H (k_eq n)) ∧
      gnmExp n m (fun H => Z_eq H (k_eq n))
        ≤ Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => Z_eq H (k_eq n)) ∧
      (∀ M : ℕ, M ≤ N →
        |(M : ℝ) - p n * (N : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (N : ℝ)) →
        |Real.log (gnmExp n M (fun H => Z_eq H (k_eq n)))
          - Real.log (gnmExp n m (fun H => Z_eq H (k_eq n)))
          + ((F_i : ℝ) / ((1 - p n) * (N : ℝ))) * ((M : ℝ) - (m : ℝ))| ≤ E_lin) := by
  intro ω₀
  obtain ⟨hω₀_top, hω₀_le_ω, _⟩ := omega0_basics ω hω_top
  have hlog_big : ∀ᶠ n : ℕ in atTop, max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn001_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 10000, hlog_big, hn001_ev, hlog2_ev, hp_lo, hp_hi,
    hω_top.eventually_ge_atTop 4, hω_ub, hω₀_top.eventually_ge_atTop 4, hkeq_lo, hkeq_hi] with
    n hn hlog hn001 hlog2r hplo hphi hω4 hωhi hω₀4 hkl hkh
  set N := n.choose 2
  set m := Nat.floor (p n * (N : ℝ))
  set s : ℝ := (n : ℝ) / (k_eq n : ℝ)
  set F_i := equitableMonoPairs n (k_eq n)
  set σ_e := sigma_edge n (p n) (k_eq n)
  set σ_bin := Real.sqrt (p n * (1 - p n) * (N : ℝ))
  set E_lin : ℝ := 1000 * ω₀ n / Real.log (n : ℝ) + 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ)
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_49 : (4 / 9 : ℝ) * (n : ℝ) ^ 2 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hn_pos]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hp_pos : 0 < p n := lt_of_lt_of_le (by positivity) hplo
  have hp_le2 : p n ≤ 2 / Real.log (n : ℝ) := le_trans hphi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hp_le14 : p n ≤ 1 / 4 := le_trans hp_le2 (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
  have h1p : (3 / 4 : ℝ) ≤ 1 - p n := by linarith only [hp_le14]
  have hpN_ge : 16 * (Real.log (n : ℝ)) ^ 2 ≤ p n * (N : ℝ) := by
    have h1 := mul_le_mul hplo hN_ge (by positivity) hp_pos.le
    have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
    have h43 : (64 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
      le_trans (le_trans (by norm_num) hn001) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
    have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4)
        = ((n : ℝ) ^ (4 / 3 : ℝ) / 4) * (Real.log (n : ℝ)) ^ 2 := by rw [← hsp]; ring
    rw [hrw] at h1; nlinarith only [h1, h43, sq_nonneg (Real.log (n : ℝ))]
  have hσ_ge1 : 1 ≤ σ_bin := by
    dsimp only [σ_bin]; rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h1 := mul_le_mul hpN_ge h1p (by norm_num) (by positivity)
    have hrw : p n * (N : ℝ) * (1 - p n) = p n * (1 - p n) * (N : ℝ) := by ring
    nlinarith only [h1, hrw, hlogn12]
  have hm_le : m ≤ N := Nat.floor_le_of_le (by nlinarith only [hp_le14, hN_pos])
  have hm1 : 1 ≤ m := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ p n * (N : ℝ) by norm_num; nlinarith only [hpN_ge, hlogn12])
  have hm_lt : m < N := by
    have h1 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
    exact_mod_cast (show (m : ℝ) < (N : ℝ) by linarith only [h1, hN_pos])
  have hpm_ge : (1 / 2 : ℝ) * p n ≤ (m : ℝ) / (N : ℝ) := by
    have h1 : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
    rw [le_div_iff₀ hN_pos]; nlinarith only [h1, hpN_ge, hlogn12]
  have hpm_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) / (N : ℝ) := by
    nlinarith only [hpm_ge, hplo]
  have hpm_hi : (m : ℝ) / (N : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) := by
    have h1 : (m : ℝ) / (N : ℝ) ≤ p n := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
    have h2 : (2 - ε) / Real.log (n : ℝ) ≤ (2 - ε / 2) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
    linarith only [h1, hphi, h2]
  have hpm_hi3 : (m : ℝ) / (N : ℝ) ≤ 3 / Real.log (n : ℝ) :=
    le_trans hpm_hi (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
  have hm_dev1 : |(m : ℝ) - p n * (N : ℝ)| ≤ 1 := abs_le.mpr
    ⟨by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))], by linarith [Nat.floor_le (show 0 ≤ p n * (N : ℝ) by positivity)]⟩
  have hm_win : |(m : ℝ) - p n * (N : ℝ)| ≤ ω n * σ_bin := by nlinarith only [hm_dev1, hσ_ge1, hω4]
  have hMlo_m : M_minus n (p n) (ω n) ≤ m := by
    unfold M_minus
    by_cases hneg : p n * (N : ℝ) - ω n * σ_bin ≤ 0
    · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
    · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [(abs_le.mp hm_win).1])
  have hMhi_m : m ≤ M_plus n (p n) (ω n) := by
    unfold M_plus
    exact le_min (by exact_mod_cast le_trans (show (m : ℝ) ≤ p n * (N : ℝ) + ω n * σ_bin by linarith only [(abs_le.mp hm_win).2]) (Nat.le_ceil _)) hm_le
  have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
  have hK1_m := K_eq_gnm_monotone_m (by omega) hMlo_m hm_le hη1
  have hK2_m := K_eq_gnm_monotone_m (by omega) hMhi_m (min_le_right _ _) hη1
  have hsm_eq := near_threshold_eq_second_moment_single (k := k_eq n) hε0 hε2 hn hm1 hm_lt hlog hn001 hlog2 hpm_lo hpm_hi hω4 hωhi
    (by omega) (le_trans (by exact_mod_cast (show k_eq n - K_eq_gnm n m (1 / ω n) ≤ k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
      (le_trans hkh (div_le_div_of_nonneg_right (by exact_mod_cast hK1_m) (by positivity))))
  dsimp only at hsm_eq
  have hloc := threshold_qs_sharp_location hn hm1 hm_lt hlogn12 hn001 hpm_lo hpm_hi3
    (one_div_le_one_div_of_le (by linarith only [hω4]) hωhi) hη1
  dsimp only at hloc
  have hk_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k_eq n : ℝ) :=
    le_trans hloc.1 (by exact_mod_cast le_trans hloc.2.2.1 (show K_eq_gnm n m (1 / ω n) ≤ k_eq n by omega))
  have hk1 : 1 ≤ k_eq n := by
    have : (1 : ℝ) ≤ (k_eq n : ℝ) := le_trans (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)) hk_n13
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k_eq n : ℝ) := Nat.cast_pos.mpr hk1
  have hfac_pos : (0 : ℝ) < ((k_eq n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  set p_m : ℝ := (m : ℝ) / (N : ℝ)
  set q_m : ℝ := -Real.log (1 - p_m)
  have hpm_nn : 0 ≤ p_m := by positivity
  have hpm_le_p : p_m ≤ p n := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
  have hqm_ge_p : p_m ≤ q_m := by dsimp only [q_m]; linarith only [log_one_sub_le (show p_m < 1 by linarith only [hpm_le_p, hp_le14])]
  have hqm_le_3log : q_m ≤ 3 / Real.log (n : ℝ) := by
    have hq := le_log_one_sub_quad hpm_nn (by linarith only [hpm_le_p, hp_le14])
    have hsq : p_m ^ 2 ≤ 1 / Real.log (n : ℝ) := by
      have ha := pow_le_pow_left₀ hpm_nn (le_trans hpm_le_p hp_le2) 2
      have hb : (2 / Real.log (n : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]; nlinarith only [hlogn12]
      exact le_trans ha hb
    dsimp only [q_m]; linarith only [hq, hsq, le_trans hpm_le_p hp_le2, show 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 3 / Real.log (n : ℝ) by ring]
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k_eq n : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hk_n13; rwa [Real.log_rpow hn_pos] at h
  have hqs_ge_half : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ q_m * s := by
    linarith only [(abs_le.mp hsm_eq.1).1, hlogk_ge3, hlogn12]
  have hs_lo6 : (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ s := by
    have h1 := le_trans hqs_ge_half (mul_le_mul_of_nonneg_right hqm_le_3log hs_pos.le)
    have h2 := (le_div_iff₀ hlogn_pos).mp (by linarith only [h1, show 3 / Real.log (n : ℝ) * s = 3 * s / Real.log (n : ℝ) by ring] : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ 3 * s / Real.log (n : ℝ))
    nlinarith only [h2]
  have hkn : k_eq n ≤ n := by
    have h1 : (1 : ℝ) ≤ s := by nlinarith only [hs_lo6, hlogn12]
    exact_mod_cast (one_le_div hk_pos).mp h1
  have hlogk_le_n : Real.log (k_eq n : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hs_hi_p : s ≤ 3 * Real.log (n : ℝ) / p n := by
    have hpm_9 : (9 / 10 : ℝ) * p n ≤ p_m := by
      have h1 : p n * (N : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]
      rw [show p_m = (m : ℝ) / (N : ℝ) from rfl, le_div_iff₀ hN_pos]; nlinarith only [h1, hpN_ge, hlogn12]
    have h1 : (9 / 10 : ℝ) * p n * s ≤ 2 * Real.log (n : ℝ) + 1 := by
      have ha := mul_le_mul_of_nonneg_right (le_trans hpm_9 hqm_ge_p) hs_pos.le
      linarith only [ha, (abs_le.mp hsm_eq.1).2, hlogk_le_n]
    rw [le_div_iff₀ hp_pos]; nlinarith only [h1, hlogn12]
  -- Exact ratio `σ_e / (s * √p / √2)` and lower bound `σ_e ≥ (1/10) (log n)^{3/2}`:
  have hFeq_lo : (n : ℝ) * (s - 1) / 2 ≤ (F_i : ℝ) := by
    have hge_id := equitableMonoPairs_ge_ns_sub (n := n) hk1
    have hrw : (n : ℝ) * (s - 1) / 2 = (n : ℝ) ^ 2 / (2 * (k_eq n : ℝ)) - (n : ℝ) / 2 := by dsimp only [s]; ring
    linarith only [hge_id, hrw]
  have hFeq_hi : (F_i : ℝ) ≤ (n : ℝ) * (s + 1) / 2 := equitableMonoPairs_le_ns_half hk1
  have hσ_ratio : |σ_e / (s * Real.sqrt (p n) / Real.sqrt 2) - 1| ≤ 10 / Real.log (n : ℝ) := by
    have hσ_eq : σ_e / (s * Real.sqrt (p n) / Real.sqrt 2)
        = ((F_i : ℝ) / ((n : ℝ) * s / 2)) * Real.sqrt (((n : ℝ) ^ 2 / 2) / ((1 - p n) * (N : ℝ))) := by
      dsimp only [σ_e, sigma_edge, F_i, N]
      have hsq1 : Real.sqrt (p n / ((1 - p n) * (n.choose 2 : ℝ)))
          = Real.sqrt (p n) / Real.sqrt ((1 - p n) * (n.choose 2 : ℝ)) := Real.sqrt_div hp_pos.le _
      have hsq2 : Real.sqrt (((n : ℝ) ^ 2 / 2) / ((1 - p n) * (n.choose 2 : ℝ)))
          = ((n : ℝ) / Real.sqrt 2) / Real.sqrt ((1 - p n) * (n.choose 2 : ℝ)) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]
      rw [hsq1, hsq2]
      have hNpos' : (0 : ℝ) < (n.choose 2 : ℝ) := hN_pos
      field_simp [hn_pos.ne', hs_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).ne',
        (Real.sqrt_pos.mpr (show 0 < (1 - p n) * (n.choose 2 : ℝ) by positivity)).ne']
      rw [Real.sq_sqrt (by norm_num)]
    rw [hσ_eq]
    have hs_ge_log : Real.log (n : ℝ) ≤ s := by nlinarith only [hs_lo6, hlogn12]
    have hA_lo : 1 - 1 / Real.log (n : ℝ) ≤ (F_i : ℝ) / ((n : ℝ) * s / 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 1 / s ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlogn_pos hs_ge_log
      have h2 : (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2) ≤ (n : ℝ) * (s - 1) / 2 := by
        have h3 : (1 - 1 / s) * ((n : ℝ) * s / 2) = (n : ℝ) * (s - 1) / 2 := by field_simp [hs_pos.ne']
        have hm := mul_le_mul_of_nonneg_right (show 1 - 1 / Real.log (n : ℝ) ≤ 1 - 1 / s by linarith only [h1]) (show 0 ≤ (n : ℝ) * s / 2 by positivity)
        linarith only [hm, h3]
      linarith only [h2, hFeq_lo]
    have hA_hi : (F_i : ℝ) / ((n : ℝ) * s / 2) ≤ 1 + 1 / Real.log (n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 / s ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlogn_pos hs_ge_log
      have h2 : (n : ℝ) * (s + 1) / 2 ≤ (1 + 1 / Real.log (n : ℝ)) * ((n : ℝ) * s / 2) := by
        have h3 : (1 + 1 / s) * ((n : ℝ) * s / 2) = (n : ℝ) * (s + 1) / 2 := by field_simp [hs_pos.ne']
        have hm := mul_le_mul_of_nonneg_right (show 1 + 1 / s ≤ 1 + 1 / Real.log (n : ℝ) by linarith only [h1]) (show 0 ≤ (n : ℝ) * s / 2 by positivity)
        linarith only [hm, h3]
      linarith only [h2, hFeq_hi]
    have hB_lo : 1 ≤ Real.sqrt (((n : ℝ) ^ 2 / 2) / ((1 - p n) * (N : ℝ))) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, one_le_div (by positivity)]
      nlinarith only [hN_le, hp_pos, hN_pos]
    have hB_hi : Real.sqrt (((n : ℝ) ^ 2 / 2) / ((1 - p n) * (N : ℝ))) ≤ 1 + 4 / Real.log (n : ℝ) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hN_lo' : (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) ≤ (N : ℝ) := by
        dsimp only [N]; rw [choose_two_cast]
        have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
        have h1 : 1 / (n : ℝ) ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlogn_pos hlog_n
        have h2 := mul_le_mul_of_nonneg_right (show 1 - 1 / Real.log (n : ℝ) ≤ 1 - 1 / (n : ℝ) by linarith only [h1]) (show 0 ≤ (n : ℝ) ^ 2 / 2 by positivity)
        have hrw : (1 - 1 / (n : ℝ)) * ((n : ℝ) ^ 2 / 2) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by field_simp [hn_pos.ne']
        linarith only [h2, hrw]
      have h1m : (1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) ≤ (1 - p n) * (N : ℝ) := by
        have h12 : 0 ≤ 1 - 2 / Real.log (n : ℝ) := by
          have : 2 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
          linarith only [this]
        have h11 : 0 ≤ (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) := by
          have : 1 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
          exact mul_nonneg (by linarith only [this]) (by positivity)
        have hb := mul_le_mul (show 1 - 2 / Real.log (n : ℝ) ≤ 1 - p n by linarith only [hp_le2]) hN_lo' h11 (by linarith only [hp_le14])
        linarith only [hb, show (1 - 2 / Real.log (n : ℝ)) * ((1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2))
          = (1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2) by ring]
      have hsq_ge : 1 ≤ (1 + 4 / Real.log (n : ℝ)) ^ 2 * ((1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ))) := by
        set u := 1 / Real.log (n : ℝ)
        have hu_pos : 0 < u := one_div_pos.mpr hlogn_pos
        have hu_sm : u ≤ 1 / 100 := by dsimp only [u]; rw [one_div_le_one_div hlogn_pos (by norm_num)]; linarith only [hlogn12]
        have hrw : (1 + 4 * u) ^ 2 * ((1 - 2 * u) * (1 - u)) - 1 = u * (5 - 6 * u - 32 * u ^ 2 + 32 * u ^ 3) := by ring
        have hmul : 0 ≤ u * (5 - 6 * u - 32 * u ^ 2 + 32 * u ^ 3) := mul_nonneg hu_pos.le (by nlinarith only [hu_pos, hu_sm])
        rw [show 4 / Real.log (n : ℝ) = 4 * u by dsimp only [u]; ring, show 2 / Real.log (n : ℝ) = 2 * u by dsimp only [u]; ring]
        linarith only [hrw, hmul]
      have hm1 := mul_le_mul_of_nonneg_left h1m (sq_nonneg (1 + 4 / Real.log (n : ℝ)))
      have hm2 := mul_le_mul_of_nonneg_right hsq_ge (show 0 ≤ (n : ℝ) ^ 2 / 2 by positivity)
      linarith only [hm1, hm2, show (1 + 4 / Real.log (n : ℝ)) ^ 2 * ((1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ)) * ((n : ℝ) ^ 2 / 2))
        = (1 + 4 / Real.log (n : ℝ)) ^ 2 * ((1 - 2 / Real.log (n : ℝ)) * (1 - 1 / Real.log (n : ℝ))) * ((n : ℝ) ^ 2 / 2) by ring]
    rw [abs_le]; constructor
    · have h1 := mul_le_mul hA_lo hB_lo (by norm_num) (by positivity)
      linarith only [h1, show 10 / Real.log (n : ℝ) - 1 / Real.log (n : ℝ) = 9 / Real.log (n : ℝ) by ring,
        show (0 : ℝ) ≤ 9 / Real.log (n : ℝ) by positivity]
    · have h1 := mul_le_mul hA_hi hB_hi (by positivity) (by positivity)
      have hsq : (1 / Real.log (n : ℝ)) * (4 / Real.log (n : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
        have : 4 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
        nlinarith only [this, one_div_pos.mpr hlogn_pos]
      linarith only [h1, hsq, show (1 + 1 / Real.log (n : ℝ)) * (1 + 4 / Real.log (n : ℝ))
        = 1 + 5 / Real.log (n : ℝ) + (1 / Real.log (n : ℝ)) * (4 / Real.log (n : ℝ)) by ring,
        show 5 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 6 / Real.log (n : ℝ) by ring,
        show 10 / Real.log (n : ℝ) - 6 / Real.log (n : ℝ) = 4 / Real.log (n : ℝ) by ring,
        show (0 : ℝ) ≤ 4 / Real.log (n : ℝ) by positivity]
  have hσ_lo : (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ σ_e := by
    have hsqrtp_le : Real.sqrt (p n) ≤ Real.sqrt 2 / Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_div (by norm_num)]; exact Real.sqrt_le_sqrt hp_le2
    have hqm_le_11p : q_m ≤ (11 / 10 : ℝ) * p n := by
      have hq := le_log_one_sub_quad hpm_nn (by linarith only [hpm_le_p, hp_le14])
      have hp10 : p n ≤ 1 / 10 := le_trans hp_le2 (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12])
      dsimp only [q_m]; nlinarith only [hq, hpm_nn, hpm_le_p, hp10, hp_pos]
    have hs_lo_sharp : (3 / 5 : ℝ) * Real.log (n : ℝ) / ((11 / 10 : ℝ) * p n) ≤ s := by
      have h1 : (3 / 5 : ℝ) * Real.log (n : ℝ) ≤ q_m * s := by linarith only [(abs_le.mp hsm_eq.1).1, hlogk_ge3, hlogn12]
      rw [div_le_iff₀ (by positivity)]
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_right hqm_le_11p hs_pos.le)
      linarith only [h2, mul_comm ((11 / 10 : ℝ) * p n) s]
    have hsp_sharp : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt 2 ≤ s * Real.sqrt (p n) := by
      have hm := mul_le_mul_of_nonneg_right hs_lo_sharp (Real.sqrt_nonneg (p n))
      have hrw : (3 / 5 : ℝ) * Real.log (n : ℝ) / ((11 / 10 : ℝ) * p n) * Real.sqrt (p n)
          = (6 / 11 : ℝ) * Real.log (n : ℝ) / Real.sqrt (p n) := by
        have hsq : Real.sqrt (p n) * Real.sqrt (p n) = p n := Real.mul_self_sqrt hp_pos.le
        field_simp [hp_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']; linarith [hsq]
      have h1' := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (6 / 11 : ℝ) * Real.log (n : ℝ))
        (Real.sqrt_pos.mpr hp_pos) hsqrtp_le
      have hrw2 : (6 / 11 : ℝ) * Real.log (n : ℝ) / (Real.sqrt 2 / Real.sqrt (Real.log (n : ℝ)))
          = (6 / 11 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt 2 := by
        have h32 : Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) = (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]; conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (n : ℝ))]
          rw [← Real.rpow_add hlogn_pos]; norm_num
        field_simp [(Real.sqrt_pos.mpr hlogn_pos).ne', (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).ne']
        linarith only [h32]
      have hge := div_le_div_of_nonneg_right (show (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)
        ≤ (6 / 11 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) by linarith only [Real.rpow_pos_of_pos hlogn_pos (3 / 2 : ℝ)]) (Real.sqrt_nonneg 2)
      linarith only [hm, hrw, h1', hrw2, hge]
    have h910 : (9 / 10 : ℝ) * (s * Real.sqrt (p n) / Real.sqrt 2) ≤ σ_e := by
      have h10 : 10 / Real.log (n : ℝ) ≤ 1 / 10 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
      have hge910 : (9 / 10 : ℝ) ≤ σ_e / (s * Real.sqrt (p n) / Real.sqrt 2) := by linarith only [(abs_le.mp hσ_ratio).1, h10]
      exact (le_div_iff₀ (show 0 < s * Real.sqrt (p n) / Real.sqrt 2 by positivity)).mp hge910
    have hdiv := div_le_div_of_nonneg_right hsp_sharp (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).le
    have hrw : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt 2 / Real.sqrt 2
        = (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [(Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).ne']; linarith [h2]
    nlinarith only [h910, hdiv, hrw, Real.rpow_pos_of_pos hlogn_pos (3 / 2 : ℝ)]
  -- Bound `F_i ≤ (n : ℝ) * s` and `F_i ≤ N / 8`:
  have hF_ub : (F_i : ℝ) ≤ (n : ℝ) * s := by
    have h2_le : (2 : ℝ) ≤ s := by nlinarith only [hs_lo6, hlogn12]
    nlinarith only [hFeq_hi, h2_le, hn_pos]
  have hF_N8 : (F_i : ℝ) ≤ (N : ℝ) / 8 := by
    have hk32 : (32 : ℝ) ≤ (k_eq n : ℝ) :=
      le_trans (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)))) hk_n13
    have hns : (n : ℝ) * s ≤ (n : ℝ) ^ 2 / 32 := by
      dsimp only [s]; rw [show (n : ℝ) * ((n : ℝ) / (k_eq n : ℝ)) = (n : ℝ) ^ 2 / (k_eq n : ℝ) by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hk32
    linarith only [hF_ub, hns, hN_ge]
  -- Exact closed-form formulas for `gnmExp n M (Z_eq)` and `gnpExp n p (Z_eq)`:
  have hEm_eq_form : ∀ M' : ℕ, gnmExp n M' (fun H => Z_eq H (k_eq n))
      = ((equitableColorings n (k_eq n)).card : ℝ) / ((k_eq n).factorial : ℝ)
          * (((N - F_i).choose M' : ℕ) : ℝ) / ((N.choose M' : ℕ) : ℝ) := by
    intro M'
    have h1 : gnmExp n M' (fun H => Z_eq H (k_eq n))
        = gnmExp n M' (fun H => (equitableColoringCount H (k_eq n) : ℝ)) / ((k_eq n).factorial : ℝ) := by
      unfold Z_eq gnmExp; rw [← Finset.sum_div, div_right_comm]
    rw [h1, gnmExp_equitableColoringCount hk1]
    dsimp only [N, F_i]; ring
  have hEp_eq_form : gnpExp n (p n) (fun H => Z_eq H (k_eq n))
      = ((equitableColorings n (k_eq n)).card : ℝ) / ((k_eq n).factorial : ℝ) * (1 - p n) ^ F_i := by
    have h1 : gnpExp n (p n) (fun H => Z_eq H (k_eq n))
        = gnpExp n (p n) (fun H => (equitableColoringCount H (k_eq n) : ℝ)) / ((k_eq n).factorial : ℝ) := by
      unfold Z_eq; exact gnpExp_div_const (p n) ((k_eq n).factorial : ℝ) _
    rw [h1, gnpExp_equitableColoringCount hk1]; dsimp only [F_i]; ring
  have hEm_pos : 0 < gnmExp n m (fun H => Z_eq H (k_eq n)) := hsm_eq.2.1
  have hcard_pos : 0 < ((equitableColorings n (k_eq n)).card : ℝ) / ((k_eq n).factorial : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : ((equitableColorings n (k_eq n)).card : ℝ) / ((k_eq n).factorial : ℝ) = 0 :=
      le_antisymm hle (by positivity)
    have := hEm_eq_form m; rw [h0, zero_mul, zero_div] at this; linarith only [hEm_pos, this]
  have hEp_pos : 0 < gnpExp n (p n) (fun H => Z_eq H (k_eq n)) := by
    rw [hEp_eq_form]; exact mul_pos hcard_pos (pow_pos (by linarith only [hp_le14]) _)
  -- Step A for `Z_eq`: ONE call to `hypergeom_le_exp_neg_sq_mul_gnp`!
  have hEq_stepA : gnmExp n m (fun H => Z_eq H (k_eq n))
      ≤ Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * gnpExp n (p n) (fun H => Z_eq H (k_eq n)) := by
    rw [hEm_eq_form m, hEp_eq_form, mul_div_assoc]
    have h2F : 2 * F_i ≤ N := by
      exact_mod_cast (show ((2 * F_i : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_N8, hN_pos])
    have hFm_lt : F_i + m < N := by
      have hmN4 : (m : ℝ) ≤ (N : ℝ) / 4 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
      exact_mod_cast (show ((F_i + m : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith only [hF_N8, hmN4, hN_pos])
    have hhyp := hypergeom_le_exp_neg_sq_mul_gnp (N := n.choose 2) (F := F_i) (m := m) (p := p n)
      hp_pos.le (by linarith only [hp_le14]) (by linarith [Nat.sub_one_lt_floor (p n * (N : ℝ))]) h2F hFm_lt
    have hexp_le : Real.exp (-(p n * (F_i : ℝ) * ((F_i : ℝ) - 1) / (2 * (1 - p n) * (N : ℝ))) + 2 * (F_i : ℝ) / ((1 - p n) * (N : ℝ)))
        ≤ Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) := by
      refine Real.exp_le_exp.mpr ?_
      have hσe_sq : σ_e ^ 2 = (F_i : ℝ) ^ 2 * (p n / ((1 - p n) * (N : ℝ))) := by
        dsimp only [σ_e, sigma_edge]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : p n * (F_i : ℝ) * ((F_i : ℝ) - 1) / (2 * (1 - p n) * (N : ℝ))
          = (1 / 2 : ℝ) * σ_e ^ 2 - p n * (F_i : ℝ) / (2 * (1 - p n) * (N : ℝ)) := by
        rw [hσe_sq]; field_simp [hN_pos.ne', (show 1 - p n ≠ 0 by linarith only [h1p])]
      have hlin_sm : p n * (F_i : ℝ) / (2 * (1 - p n) * (N : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith only [hF_N8, hp_le14, h1p, hN_pos]
      have hterm2 : 2 * (F_i : ℝ) / ((1 - p n) * (N : ℝ)) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hF_N8, h1p, hN_pos]
      linarith only [h1, hlin_sm, hterm2]
    have hcomb := le_trans hhyp (mul_le_mul_of_nonneg_right hexp_le (pow_nonneg (by linarith only [hp_le14]) _))
    have hmul := mul_le_mul_of_nonneg_left hcomb hcard_pos.le
    linarith only [hmul, show ((equitableColorings n (k_eq n)).card : ℝ) / ((k_eq n).factorial : ℝ)
        * (Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3) * (1 - p n) ^ F_i)
      = Real.exp (-(1 / 2 : ℝ) * σ_e ^ 2 + 3)
        * (((equitableColorings n (k_eq n)).card : ℝ) / ((k_eq n).factorial : ℝ) * (1 - p n) ^ F_i) by ring]
  refine ⟨hn, hk1, hkn, hs_lo6, hσ_lo, hσ_ratio, hEm_pos, hEp_pos, hEq_stepA, ?_⟩
  -- Uniform single-term linearization for `Z_eq` on `M ∈ 𝓜_{ω₀}`:
  intro M hM_le hM_win₀
  set ΔM := ω₀ n * σ_bin
  have hm_dev_Δ : |(m : ℝ) - p n * (N : ℝ)| ≤ ΔM := by nlinarith only [hm_dev1, hσ_ge1, hω₀4]
  have hΔM_N8 : ΔM ≤ (N : ℝ) / 8 := by
    have hsq1 : σ_bin ≤ Real.sqrt (p n * (N : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith only [hp_pos, hN_pos, sq_nonneg (p n)])
    have ha : 4 * Real.log (n : ℝ) ≤ Real.sqrt (p n * (N : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith only [hpN_ge]
    have hω₀_log : ω₀ n ≤ Real.log (n : ℝ) := le_trans (hω₀_le_ω n) hωhi
    have hb := mul_le_mul hω₀_log hsq1 (Real.sqrt_nonneg _) hlogn_pos.le
    have hc := mul_le_mul_of_nonneg_right (show Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (p n * (N : ℝ)) by linarith only [ha])
      (Real.sqrt_nonneg (p n * (N : ℝ)))
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at hc
    nlinarith only [hb, hc, hp_le14, hN_pos]
  have hm_N2 : (m : ℝ) ≤ (N : ℝ) / 2 := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hp_le14, hN_pos])
  have hM_N2 : (M : ℝ) ≤ (N : ℝ) / 2 := by
    have h1 : (M : ℝ) ≤ p n * (N : ℝ) + ΔM := by linarith only [(abs_le.mp hM_win₀).2]
    nlinarith only [h1, hΔM_N8, hp_le14, hN_pos]
  have hN100 : 100 ≤ N := by
    dsimp only [N]; rw [Nat.choose_two_right]; have := Nat.mul_le_mul hn (show 99 ≤ n - 1 by omega); omega
  have hFM_lt : F_i + M ≤ N := by
    exact_mod_cast (show ((F_i + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_N8, hM_N2, hN_pos])
  have hFm_lt : F_i + m ≤ N := by
    exact_mod_cast (show ((F_i + m : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF_N8, hm_N2, hN_pos])
  have hpM_pos : 0 < (((N - F_i).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos hM_le))
  have hpm_pos : 0 < (((N - F_i).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos hm_le))
  have hlog_eq : Real.log (gnmExp n M (fun H => Z_eq H (k_eq n))) - Real.log (gnmExp n m (fun H => Z_eq H (k_eq n)))
      = Real.log ((((N - F_i).choose M : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ))
        - Real.log ((((N - F_i).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
    rw [hEm_eq_form M, hEm_eq_form m, mul_div_assoc, mul_div_assoc,
      Real.log_mul hcard_pos.ne' hpM_pos.ne', Real.log_mul hcard_pos.ne' hpm_pos.ne']
    ring
  rw [hlog_eq]
  have hlin := log_hypergeom_linearization (F_bal := F_i) hN100 hp_pos hp_le14 le_rfl hF_N8 hm_N2 hM_N2 hm_dev_Δ hM_win₀ hΔM_N8
  rw [Nat.sub_self, Nat.cast_zero, mul_zero, zero_div, zero_add] at hlin
  refine le_trans hlin ?_
  have hσ_le : σ_bin ≤ Real.sqrt (p n) * (n : ℝ) := by
    dsimp only [σ_bin]; rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hp_pos.le]
    have h1' : p n * (1 - p n) * (N : ℝ) ≤ p n * (N : ℝ) := by
      have hsq : 0 ≤ p n ^ 2 * (N : ℝ) := mul_nonneg (sq_nonneg (p n)) hN_pos.le
      linarith only [hsq, show p n * (1 - p n) * (N : ℝ) = p n * (N : ℝ) - p n ^ 2 * (N : ℝ) by ring]
    nlinarith only [h1', hN_le, hp_pos]
  have hF_N_tight : (F_i : ℝ) / (N : ℝ) ≤ 7 * Real.log (n : ℝ) / ((n : ℝ) * p n) := by
    have h1 : (F_i : ℝ) ≤ 3 * (n : ℝ) * Real.log (n : ℝ) / p n := by
      have ha := mul_le_mul_of_nonneg_left hs_hi_p hn_pos.le
      linarith only [hF_ub, ha, show (n : ℝ) * (3 * Real.log (n : ℝ) / p n) = 3 * (n : ℝ) * Real.log (n : ℝ) / p n by ring]
    have h2 := div_le_div₀ (by positivity) h1 (by positivity : 0 < (4 / 9 : ℝ) * (n : ℝ) ^ 2) hN_49
    have hrw : 3 * (n : ℝ) * Real.log (n : ℝ) / p n / ((4 / 9 : ℝ) * (n : ℝ) ^ 2)
        = (27 / 4 : ℝ) * Real.log (n : ℝ) / ((n : ℝ) * p n) := by field_simp [hn_pos.ne', hp_pos.ne']; ring
    have h27 : (27 / 4 : ℝ) * Real.log (n : ℝ) / ((n : ℝ) * p n) ≤ 7 * Real.log (n : ℝ) / ((n : ℝ) * p n) :=
      div_le_div_of_nonneg_right (by linarith only [hlogn_pos]) (by positivity)
    linarith only [h2, hrw, h27]
  have hT2 : 2 * ΔM * (4 * ((F_i : ℝ) / (N : ℝ)) ^ 2) ≤ 1000 * ω₀ n / Real.log (n : ℝ) := by
    have hΔM_le : 2 * ΔM ≤ 2 * ω₀ n * (Real.sqrt (p n) * (n : ℝ)) := by dsimp only [ΔM]; nlinarith only [hσ_le, hω₀4]
    have hnp32 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) * p n * Real.sqrt (p n) := by
      have h1 : (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) ≤ Real.sqrt (p n) := by
        rw [Real.le_sqrt (by positivity) hp_pos.le, mul_pow,
          ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
        norm_num; exact hplo
      have h2 := mul_le_mul hplo h1 (by positivity) (by positivity)
      have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h3 : (n : ℝ) ^ (-(1 : ℝ)) * (Real.log (n : ℝ)) ^ 3 ≤ p n * Real.sqrt (p n) := by
        have hrw : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ))
            = ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ))) * (Real.log (n : ℝ)) ^ 3 := by ring
        rw [hrw, hsp] at h2; exact h2
      have h4 := mul_le_mul_of_nonneg_left h3 hn_pos.le
      rw [← mul_assoc (n : ℝ), show (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) = 1 by rw [Real.rpow_neg_one]; field_simp [hn_pos.ne'], one_mul] at h4
      linarith only [h4]
    have hsq_le : ((F_i : ℝ) / (N : ℝ)) ^ 2 ≤ 49 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * p n ^ 2) := by
      calc ((F_i : ℝ) / (N : ℝ)) ^ 2 ≤ (7 * Real.log (n : ℝ) / ((n : ℝ) * p n)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hF_N_tight 2
        _ = 49 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * p n ^ 2) := by ring
    have hprod : 2 * ΔM * (4 * ((F_i : ℝ) / (N : ℝ)) ^ 2)
        ≤ 392 * ω₀ n * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * p n * Real.sqrt (p n)) := by
      have h1 := mul_le_mul hΔM_le (mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 4)) (by positivity) (by positivity)
      have hsq : Real.sqrt (p n) * Real.sqrt (p n) = p n := Real.mul_self_sqrt hp_pos.le
      have hrw : 2 * ω₀ n * (Real.sqrt (p n) * (n : ℝ)) * (4 * (49 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * p n ^ 2)))
          = 392 * ω₀ n * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * p n * Real.sqrt (p n)) := by
        field_simp [hn_pos.ne', hp_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']
        nlinarith only [hsq, show (0 : ℝ) < Real.log (n : ℝ) ^ 2 by positivity,
          show (0 : ℝ) < (n : ℝ) by positivity, show (0 : ℝ) < p n by positivity, hω₀4]
      linarith only [h1, hrw]
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 392 * ω₀ n * (Real.log (n : ℝ)) ^ 2 by positivity)
      (pow_pos hlogn_pos 3) hnp32
    have hrw : 392 * ω₀ n * (Real.log (n : ℝ)) ^ 2 / (Real.log (n : ℝ)) ^ 3 = 392 * ω₀ n / Real.log (n : ℝ) := by
      field_simp [hlogn_pos.ne']
    have h392 : 392 * ω₀ n / Real.log (n : ℝ) ≤ 1000 * ω₀ n / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hω₀4]) hlogn_pos.le
    linarith only [hprod, hdiv, hrw, h392]
  have hT3 : 2 * ΔM * (4 * (F_i : ℝ) * ΔM / (N : ℝ) ^ 2) ≤ 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) := by
    have h1 : 2 * ΔM * (4 * (F_i : ℝ) * ΔM / (N : ℝ) ^ 2)
        = 8 * (ω₀ n) ^ 2 * (p n * (1 - p n)) * ((F_i : ℝ) / (N : ℝ)) := by
      dsimp only [ΔM, σ_bin]
      have hsq : Real.sqrt (p n * (1 - p n) * (N : ℝ)) ^ 2 = p n * (1 - p n) * (N : ℝ) := Real.sq_sqrt (by positivity)
      have hrw : 2 * (ω₀ n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) *
            (4 * (F_i : ℝ) * (ω₀ n * Real.sqrt (p n * (1 - p n) * (N : ℝ))) / (N : ℝ) ^ 2)
          = 8 * (ω₀ n) ^ 2 * Real.sqrt (p n * (1 - p n) * (N : ℝ)) ^ 2 * (F_i : ℝ) / (N : ℝ) ^ 2 := by ring
      rw [hrw, hsq]; field_simp [hN_pos.ne']
    rw [h1]
    have ha := mul_le_mul_of_nonneg_left hF_N_tight (show 0 ≤ 8 * (ω₀ n) ^ 2 * (p n * (1 - p n)) by positivity)
    have h1m : 1 - p n ≤ 1 := by linarith only [hp_pos]
    have hb : 8 * (ω₀ n) ^ 2 * (p n * (1 - p n)) * (7 * Real.log (n : ℝ) / ((n : ℝ) * p n))
        ≤ 56 * (ω₀ n) ^ 2 * Real.log (n : ℝ) / (n : ℝ) := by
      have h' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show p n * (1 - p n) ≤ p n by nlinarith only [hp_pos, h1m]) (show 0 ≤ 8 * (ω₀ n) ^ 2 by positivity))
        (show 0 ≤ 7 * Real.log (n : ℝ) / ((n : ℝ) * p n) by positivity)
      have hrw : 8 * (ω₀ n) ^ 2 * p n * (7 * Real.log (n : ℝ) / ((n : ℝ) * p n))
          = 56 * (ω₀ n) ^ 2 * Real.log (n : ℝ) / (n : ℝ) := by field_simp [hp_pos.ne', hn_pos.ne']; ring
      linarith only [h', hrw]
    have hlog2_n : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hlogn_pos]
      have hle_n : (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (n : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
      nlinarith only [hlog2, hle_n]
    have h2 := mul_le_mul_of_nonneg_left hlog2_n (show 0 ≤ 56 * (ω₀ n) ^ 2 by positivity)
    have hrw2 : 56 * (ω₀ n) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) = 56 * (ω₀ n) ^ 2 * Real.log (n : ℝ) / (n : ℝ) := by ring
    have hrw3 : 56 * (ω₀ n) ^ 2 * (1 / Real.log (n : ℝ)) = 56 * (ω₀ n) ^ 2 / Real.log (n : ℝ) := by ring
    have h56 : 56 * (ω₀ n) ^ 2 / Real.log (n : ℝ) ≤ 1000 * (ω₀ n) ^ 2 / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [sq_nonneg (ω₀ n)]) hlogn_pos.le
    linarith only [ha, hb, h2, hrw2, hrw3, h56]
  have hMm : |(M : ℝ) - (m : ℝ)| ≤ 2 * ΔM := by
    have h1 := abs_sub ((M : ℝ) - p n * (N : ℝ)) ((m : ℝ) - p n * (N : ℝ))
    have hrw : (M : ℝ) - p n * (N : ℝ) - ((m : ℝ) - p n * (N : ℝ)) = (M : ℝ) - (m : ℝ) := by ring
    rw [hrw] at h1; linarith only [h1, hM_win₀, hm_dev_Δ]
  have hmul := mul_le_mul_of_nonneg_right hMm
    (show 0 ≤ 4 * ((F_i : ℝ) / (N : ℝ)) ^ 2 + 4 * (F_i : ℝ) * ΔM / (N : ℝ) ^ 2 by positivity)
  dsimp only [E_lin]; linarith only [hmul, hT2, hT3]

/-- **4. `Z_eq` `sigma_edge` Asymptotics, Log-Normal CLT, and Unconditional LLN Failure in `G(n, p)`:** -/
theorem main_thm_1_5_1_Z_eq_clt_and_failure_gnp {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ) (k_eq : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hkeq_lo : ∀ᶠ n : ℕ in atTop, K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k_eq n)
    (hkeq_hi : ∀ᶠ n : ℕ in atTop,
      ((k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ => sigma_edge n (p n) (k_eq n) / (((n : ℝ) / (k_eq n : ℝ)) * Real.sqrt (p n) / Real.sqrt 2)) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ => sigma_edge n (p n) (k_eq n)) atTop atTop ∧
    (∀ t : ℝ, Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      gnpProb n (p n) (fun G =>
        0 < Z_eq G (k_eq n) ∧
        (Real.log (Z_eq G (k_eq n)) - Real.log (gnmExp n m (fun H => Z_eq H (k_eq n))))
          / sigma_edge n (p n) (k_eq n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        Z_eq G (k_eq n) / gnpExp n (p n) (fun H => Z_eq H (k_eq n))
          ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k_eq n)) ^ 2))) atTop (nhds 1)) := by
  obtain ⟨hp0, hp1, hvar_top⟩ := std_gnp_density_basics hε0 p hp_lo hp_hi
  obtain ⟨hω₀_top, hω₀_le_ω, hElin_zero⟩ := omega0_basics ω hω_top
  set ω₀ : ℕ → ℝ := fun n => min (ω n) (Real.log (Real.log (n : ℝ)))
  have hpkg := near_threshold_eq_package hε0 hε2 p ω k_eq hp_lo hp_hi hω_top hω_ub hkeq_lo hkeq_hi
  have hunif := main_thm_1_5_1_lln_uniform_gnm (δ := 1 / 2) hε0 hε2 (by norm_num) p ω hp_lo hp_hi hω_top hω_ub
  have hGood : Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ∧
        |Z_eq G (k_eq n) / gnmExp n G.edgeFinset.card (fun H => Z_eq H (k_eq n)) - 1| < 1 / 2)) atTop (nhds 1) := by
    refine gnpProb_good_event_tendsto_one p ω₀ (fun n G => Z_eq G (k_eq n)) hp0 hp1 hω₀_top fun η hη => ?_
    filter_upwards [eventually_ge_atTop 10, hp0, hp1, hω_top.eventually_ge_atTop 4,
      hkeq_lo, hkeq_hi, hunif η hη, tendsto_log_nat_atTop.eventually_ge_atTop 10] with
      n hn hp_pos hp_lt1 hω4 hkl hkh hu hlog M hM_le hM_win₀
    have hM_win : |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) :=
      le_trans hM_win₀ (mul_le_mul_of_nonneg_right (hω₀_le_ω n) (Real.sqrt_nonneg _))
    have hM_ab := abs_le.mp hM_win
    have hMlo : M_minus n (p n) (ω n) ≤ M := by
      unfold M_minus
      by_cases hneg : p n * (n.choose 2 : ℝ) - ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) ≤ 0
      · rw [max_eq_left hneg, Nat.floor_zero]; exact Nat.zero_le _
      · push Not at hneg; rw [max_eq_right hneg.le]; exact Nat.floor_le_of_le (by linarith only [hM_ab.1])
    have hMhi : M ≤ M_plus n (p n) (ω n) := by
      unfold M_plus
      exact le_min (by exact_mod_cast le_trans (show (M : ℝ) ≤ p n * (n.choose 2 : ℝ) + ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) by linarith only [hM_ab.2]) (Nat.le_ceil _)) hM_le
    have hη1 : 1 / ω n ≤ 1 := by rw [one_div_le (by linarith only [hω4]) zero_lt_one]; linarith only [hω4]
    have hK1 := K_eq_gnm_monotone_m (by omega) hMlo hM_le hη1
    have hK2 := K_eq_gnm_monotone_m (by omega) hMhi (min_le_right _ _) hη1
    exact (hu M hM_le hM_win).2 (k_eq n) (by omega)
      (le_trans (by exact_mod_cast (show k_eq n - K_eq_gnm n M (1 / ω n) ≤ k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) by omega))
        (le_trans hkh (div_le_div_of_nonneg_right (by exact_mod_cast hK1) (by positivity))))
  have hσ_lo : ∀ᶠ n : ℕ in atTop, (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ sigma_edge n (p n) (k_eq n) := by
    filter_upwards [hpkg] with n hp; exact hp.2.2.2.2.1
  have hσ_top : Tendsto (fun n : ℕ => sigma_edge n (p n) (k_eq n)) atTop atTop :=
    tendsto_atTop_mono' atTop hσ_lo
      (Tendsto.const_mul_atTop (by norm_num) ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_log_nat_atTop))
  have hσ_asymp : Tendsto (fun n : ℕ => sigma_edge n (p n) (k_eq n) / (((n : ℝ) / (k_eq n : ℝ)) * Real.sqrt (p n) / Real.sqrt 2)) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]; intro η hη
    have hlog_η : ∀ᶠ n : ℕ in atTop, 10 / Real.log (n : ℝ) < η :=
      (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop).eventually (Iio_mem_nhds hη)
    have hall : ∀ᶠ n : ℕ in atTop,
        dist (sigma_edge n (p n) (k_eq n) / (((n : ℝ) / (k_eq n : ℝ)) * Real.sqrt (p n) / Real.sqrt 2)) 1 < η := by
      filter_upwards [hpkg, hlog_η] with n hp hηn
      rw [Real.dist_eq]; exact lt_of_le_of_lt hp.2.2.2.2.2.1 hηn
    exact Filter.eventually_atTop.mp hall
  have hlin : ∀ᶠ n : ℕ in atTop,
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let F_i := equitableMonoPairs n (k_eq n)
      ∀ M : ℕ, M ≤ n.choose 2 →
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω₀ n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
        |Real.log (gnmExp n M (fun H => Z_eq H (k_eq n))) - Real.log (gnmExp n m (fun H => Z_eq H (k_eq n)))
          + ((F_i : ℝ) / ((1 - p n) * (n.choose 2 : ℝ))) * ((M : ℝ) - (m : ℝ))| ≤ 1 := by
    filter_upwards [hpkg, hElin_zero.eventually (Iic_mem_nhds one_pos)] with n hp hE1
    dsimp only at hp ⊢
    intro M hM_le hM_win₀
    exact le_trans (hp.2.2.2.2.2.2.2.2.2 M hM_le hM_win₀) hE1
  have hEm_pos : ∀ᶠ n : ℕ in atTop, 0 < gnmExp n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun H => Z_eq H (k_eq n)) := by
    filter_upwards [hpkg] with n hp; exact hp.2.2.2.2.2.2.1
  have hEp_pos : ∀ᶠ n : ℕ in atTop, 0 < gnpExp n (p n) (fun H => Z_eq H (k_eq n)) := by
    filter_upwards [hpkg] with n hp; exact hp.2.2.2.2.2.2.2.1
  have hgap : ∀ᶠ n : ℕ in atTop,
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      gnmExp n m (fun H => Z_eq H (k_eq n))
        ≤ 1 * Real.exp (-(1 / 2 : ℝ) * (sigma_edge n (p n) (k_eq n)) ^ 2 + 3) * gnpExp n (p n) (fun H => Z_eq H (k_eq n)) := by
    filter_upwards [hpkg] with n hp; simpa using hp.2.2.2.2.2.2.2.2.1
  have hω₀_ub : ∀ᶠ n : ℕ in atTop, ω₀ n ≤ Real.log (n : ℝ) := by
    filter_upwards [hω_ub] with n h; exact le_trans (hω₀_le_ω n) h
  exact ⟨hσ_asymp, hσ_top,
    gnp_lognormal_clt_of_linearization_and_good p ω₀ k_eq (fun n G => Z_eq G (k_eq n)) 1 zero_le_one
      hp0 hp1 hvar_top (fun _ G => Z_eq_nonneg G _) hGood hσ_top hlin,
    gnp_uncond_lln_failure_of_linearization_and_gap p ω₀ k_eq (fun n G => Z_eq G (k_eq n)) 1 1 zero_le_one le_rfl
      hp0 hp1 hvar_top hω₀_ub (fun _ G => Z_eq_nonneg G _) hGood hσ_lo hEm_pos hEp_pos hlin hgap⟩

/-- **THEOREM 1.5(1) — COMPLETE CONDITIONAL LLN IN `G(n, p)` ACROSS ALL FIVE OBSERVABLES:**
Extends `main_thm_1_5_1_cond_lln_gnp` by adding `Z_tame` (both fixed-`m` cap and `e(G)`-cap),
giving conditional LLN `Z(G) / E[Z | e(G)] → 1` in probability under `G(n, p)` for EVERY
`Z ∈ {Z_tame (fixed cap), Z_tame (e(G)-cap), Z_surj, Z_all, Y_all, Z_eq}`. -/
theorem main_thm_1_5_1_cond_lln_gnp_complete {ε δ : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hδ : 0 < δ)
    (p ω : ℕ → ℝ) (k k_eq : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ)))
    (hkeq_lo : ∀ᶠ n : ℕ in atTop, K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k_eq n)
    (hkeq_hi : ∀ᶠ n : ℕ in atTop,
      ((k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ =>
      let m := Nat.floor (p n * (n.choose 2 : ℝ))
      let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
      let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
      let L2_m : ℝ := 2 * (k n : ℝ) / q_m
      gnpProb n (p n) (fun G =>
        δ ≤ |Z_tame G (k n) t_m L2_m / gnmExp n G.edgeFinset.card (fun H => Z_tame H (k n) t_m L2_m) - 1|))
      atTop (nhds 0) ∧
    Tendsto (fun n : ℕ =>
      gnpProb n (p n) (fun G =>
        let p_G : ℝ := (G.edgeFinset.card : ℝ) / (n.choose 2 : ℝ)
        let q_G : ℝ := -Real.log (1 - p_G)
        let t_G : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_G)
        let L2_G : ℝ := 2 * (k n : ℝ) / q_G
        δ ≤ |Z_tame G (k n) t_G L2_G / gnmExp n G.edgeFinset.card (fun H => Z_tame H (k n) t_G L2_G) - 1|))
      atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        δ ≤ |Z_surj G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_surj H (k n)) - 1|)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        δ ≤ |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1|)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        δ ≤ |Y_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Y_all H (k n)) - 1|)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        δ ≤ |Z_eq G (k_eq n) / gnmExp n G.edgeFinset.card (fun H => Z_eq H (k_eq n)) - 1|)) atTop (nhds 0) := by
  have htame := main_thm_1_5_1_Z_tame_cond_lln_clt_and_failure_gnp hε0 hε2 p ω k hp_lo hp_hi hω_top hω_ub hk_lo hk_hi
  have hrest := main_thm_1_5_1_cond_lln_gnp hε0 hε2 hδ p ω k k_eq hp_lo hp_hi hω_top hω_ub hk_lo hk_hi hkeq_lo hkeq_hi
  exact ⟨htame.1 δ hδ, htame.2.1 δ hδ, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩

/-- **THEOREM 1.5(1) — COMPLETE LOG-NORMAL CLT & UNCONDITIONAL LLN FAILURE ACROSS ALL FIVE OBSERVABLES (`sigma_edge`):**
Simultaneously proves the Log-Normal CLT against native `stdNormalCDF` and unconditional
`G(n, p)` LLN failure for EVERY observable `Z ∈ {Z_tame, Z_surj, Z_all, Y_all, Z_eq}`. -/
theorem main_thm_1_5_1_lognormal_clt_and_uncond_failure_all_gnp {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ) (k k_eq : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ)))
    (hkeq_lo : ∀ᶠ n : ℕ in atTop, K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k_eq n)
    (hkeq_hi : ∀ᶠ n : ℕ in atTop,
      ((k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) :
    -- (1) `Z_tame` (fixed `m`-cap):
    ((∀ t : ℝ, Tendsto (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
        let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
        let L2_m : ℝ := 2 * (k n : ℝ) / q_m
        gnpProb n (p n) (fun G =>
          0 < Z_tame G (k n) t_m L2_m ∧
          (Real.log (Z_tame G (k n) t_m L2_m) - Real.log (gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)))
            / sigma_edge n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
     (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
        let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
        let L2_m : ℝ := 2 * (k n : ℝ) / q_m
        gnpProb n (p n) (fun G =>
          Z_tame G (k n) t_m L2_m / gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m)
            ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k n)) ^ 2))) atTop (nhds 1))) ∧
    -- (2) `Z_surj`:
    ((∀ t : ℝ, Tendsto (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        gnpProb n (p n) (fun G =>
          0 < Z_surj G (k n) ∧
          (Real.log (Z_surj G (k n)) - Real.log (gnmExp n m (fun H => Z_surj H (k n))))
            / sigma_edge n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
     (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
        gnpProb n (p n) (fun G =>
          Z_surj G (k n) / gnpExp n (p n) (fun H => Z_surj H (k n))
            ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k n)) ^ 2))) atTop (nhds 1))) ∧
    -- (3) `Z_all`:
    ((∀ t : ℝ, Tendsto (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        gnpProb n (p n) (fun G =>
          0 < Z_all G (k n) ∧
          (Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n))))
            / sigma_edge n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
     (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
        gnpProb n (p n) (fun G =>
          Z_all G (k n) / gnpExp n (p n) (fun H => Z_all H (k n))
            ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k n)) ^ 2))) atTop (nhds 1))) ∧
    -- (4) `Y_all`:
    ((∀ t : ℝ, Tendsto (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        gnpProb n (p n) (fun G =>
          0 < Y_all G (k n) ∧
          (Real.log (Y_all G (k n)) - Real.log (gnmExp n m (fun H => Y_all H (k n))))
            / sigma_edge n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
     (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
        gnpProb n (p n) (fun G =>
          Y_all G (k n) / gnpExp n (p n) (fun H => Y_all H (k n))
            ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k n)) ^ 2))) atTop (nhds 1))) ∧
    -- (5) `Z_eq`:
    ((∀ t : ℝ, Tendsto (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        gnpProb n (p n) (fun G =>
          0 < Z_eq G (k_eq n) ∧
          (Real.log (Z_eq G (k_eq n)) - Real.log (gnmExp n m (fun H => Z_eq H (k_eq n))))
            / sigma_edge n (p n) (k_eq n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
     (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
        gnpProb n (p n) (fun G =>
          Z_eq G (k_eq n) / gnpExp n (p n) (fun H => Z_eq H (k_eq n))
            ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k_eq n)) ^ 2))) atTop (nhds 1))) := by
  have htame := main_thm_1_5_1_Z_tame_cond_lln_clt_and_failure_gnp hε0 hε2 p ω k hp_lo hp_hi hω_top hω_ub hk_lo hk_hi
  have hsurj := main_thm_1_5_1_Z_surj_clt_and_failure_gnp hε0 hε2 p ω k hp_lo hp_hi hω_top hω_ub hk_lo hk_hi
  have hall := main_thm_1_5_1_lognormal_clt_and_uncond_failure_gnp hε0 hε2 p ω k hp_lo hp_hi hω_top hω_ub hk_lo hk_hi
  have hY := main_thm_1_5_1_Y_all_clt_and_failure_gnp hε0 hε2 p ω k hp_lo hp_hi hω_top hω_ub hk_lo hk_hi
  have heq := main_thm_1_5_1_Z_eq_clt_and_failure_gnp hε0 hε2 p ω k_eq hp_lo hp_hi hω_top hω_ub hkeq_lo hkeq_hi
  exact ⟨⟨htame.2.2.1, htame.2.2.2⟩, hsurj, ⟨hall.2.2.1, hall.2.2.2⟩, hY, ⟨heq.2.2.1, heq.2.2.2⟩⟩

/-- **THEOREM 1.5(1) — COMPLETE LOG-NORMAL CLT & UNCONDITIONAL LLN FAILURE UNDER PAPER'S `sigma_edge_bal` (`F_bal(n, k)`):**
Transfers the complete five-observable Log-Normal CLT and unconditional LLN failure from
`sigma_edge` (`equitableMonoPairs`) to the paper's continuous `sigma_edge_bal` (`F_bal(n, k)`). -/
theorem main_thm_1_5_1_lognormal_clt_and_uncond_failure_all_bal_gnp {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (p ω : ℕ → ℝ) (k k_eq : ℕ → ℕ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ))
    (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
    (hk_hi : ∀ᶠ n : ℕ in atTop,
      ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ)))
    (hkeq_lo : ∀ᶠ n : ℕ in atTop, K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k_eq n)
    (hkeq_hi : ∀ᶠ n : ℕ in atTop,
      ((k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
        ≤ (K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) :
    -- (1) `Z_tame`:
    ((∀ t : ℝ, Tendsto (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
        let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
        let L2_m : ℝ := 2 * (k n : ℝ) / q_m
        gnpProb n (p n) (fun G =>
          0 < Z_tame G (k n) t_m L2_m ∧
          (Real.log (Z_tame G (k n) t_m L2_m) - Real.log (gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)))
            / sigma_edge_bal n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
     (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
        let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
        let L2_m : ℝ := 2 * (k n : ℝ) / q_m
        gnpProb n (p n) (fun G =>
          Z_tame G (k n) t_m L2_m / gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m)
            ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge_bal n (p n) (k n)) ^ 2))) atTop (nhds 1))) ∧
    -- (2) `Z_surj`:
    ((∀ t : ℝ, Tendsto (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        gnpProb n (p n) (fun G =>
          0 < Z_surj G (k n) ∧
          (Real.log (Z_surj G (k n)) - Real.log (gnmExp n m (fun H => Z_surj H (k n))))
            / sigma_edge_bal n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
     (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
        gnpProb n (p n) (fun G =>
          Z_surj G (k n) / gnpExp n (p n) (fun H => Z_surj H (k n))
            ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge_bal n (p n) (k n)) ^ 2))) atTop (nhds 1))) ∧
    -- (3) `Z_all`:
    ((∀ t : ℝ, Tendsto (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        gnpProb n (p n) (fun G =>
          0 < Z_all G (k n) ∧
          (Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n))))
            / sigma_edge_bal n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
     (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
        gnpProb n (p n) (fun G =>
          Z_all G (k n) / gnpExp n (p n) (fun H => Z_all H (k n))
            ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge_bal n (p n) (k n)) ^ 2))) atTop (nhds 1))) ∧
    -- (4) `Y_all`:
    ((∀ t : ℝ, Tendsto (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        gnpProb n (p n) (fun G =>
          0 < Y_all G (k n) ∧
          (Real.log (Y_all G (k n)) - Real.log (gnmExp n m (fun H => Y_all H (k n))))
            / sigma_edge_bal n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
     (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
        gnpProb n (p n) (fun G =>
          Y_all G (k n) / gnpExp n (p n) (fun H => Y_all H (k n))
            ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge_bal n (p n) (k n)) ^ 2))) atTop (nhds 1))) ∧
    -- (5) `Z_eq`:
    ((∀ t : ℝ, Tendsto (fun n : ℕ =>
        let m := Nat.floor (p n * (n.choose 2 : ℝ))
        gnpProb n (p n) (fun G =>
          0 < Z_eq G (k_eq n) ∧
          (Real.log (Z_eq G (k_eq n)) - Real.log (gnmExp n m (fun H => Z_eq H (k_eq n))))
            / sigma_edge_bal n (p n) (k_eq n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
     (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
        gnpProb n (p n) (fun G =>
          Z_eq G (k_eq n) / gnpExp n (p n) (fun H => Z_eq H (k_eq n))
            ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge_bal n (p n) (k_eq n)) ^ 2))) atTop (nhds 1))) := by
  obtain ⟨hp0, hp1, _⟩ := std_gnp_density_basics hε0 p hp_lo hp_hi
  have hpkg := near_threshold_tame_surj_all_package hε0 hε2 p ω k hp_lo hp_hi hω_top hω_ub hk_lo hk_hi
  have hpkg_eq := near_threshold_eq_package hε0 hε2 p ω k_eq hp_lo hp_hi hω_top hω_ub hkeq_lo hkeq_hi
  have hall := main_thm_1_5_1_lognormal_clt_and_uncond_failure_all_gnp hε0 hε2 p ω k k_eq
    hp_lo hp_hi hω_top hω_ub hk_lo hk_hi hkeq_lo hkeq_hi
  have hk1 : ∀ᶠ n : ℕ in atTop, 1 ≤ k n := by filter_upwards [hpkg] with n hp; exact hp.2.1
  have hkn : ∀ᶠ n : ℕ in atTop, k n ≤ n := by filter_upwards [hpkg] with n hp; exact hp.2.2.1
  have hs_top : Tendsto (fun n : ℕ => (n : ℝ) / (k n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (by filter_upwards [hpkg] with n hp; exact hp.2.2.2.2.1)
      (Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_log_nat_atTop))
  have hkeq1 : ∀ᶠ n : ℕ in atTop, 1 ≤ k_eq n := by filter_upwards [hpkg_eq] with n hp; exact hp.2.1
  have hkeqn : ∀ᶠ n : ℕ in atTop, k_eq n ≤ n := by filter_upwards [hpkg_eq] with n hp; exact hp.2.2.1
  have hseq_top : Tendsto (fun n : ℕ => (n : ℝ) / (k_eq n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (by filter_upwards [hpkg_eq] with n hp; exact hp.2.2.2.1)
      (Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_log_nat_atTop))
  refine ⟨⟨lognormal_clt_transfer_sigma_edge_bal p k _ hp0 hp1 hk1 hs_top hall.1.1,
           uncond_lln_failure_transfer_sigma_edge_bal p k _ hp0 hp1 hk1 hkn hall.1.2⟩,
          ⟨lognormal_clt_transfer_sigma_edge_bal p k _ hp0 hp1 hk1 hs_top hall.2.1.1,
           uncond_lln_failure_transfer_sigma_edge_bal p k _ hp0 hp1 hk1 hkn hall.2.1.2⟩,
          ⟨lognormal_clt_transfer_sigma_edge_bal p k _ hp0 hp1 hk1 hs_top hall.2.2.1.1,
           uncond_lln_failure_transfer_sigma_edge_bal p k _ hp0 hp1 hk1 hkn hall.2.2.1.2⟩,
          ⟨lognormal_clt_transfer_sigma_edge_bal p k _ hp0 hp1 hk1 hs_top hall.2.2.2.1.1,
           uncond_lln_failure_transfer_sigma_edge_bal p k _ hp0 hp1 hk1 hkn hall.2.2.2.1.2⟩,
          ⟨lognormal_clt_transfer_sigma_edge_bal p k_eq _ hp0 hp1 hkeq1 hseq_top hall.2.2.2.2.1,
           uncond_lln_failure_transfer_sigma_edge_bal p k_eq _ hp0 hp1 hkeq1 hkeqn hall.2.2.2.2.2⟩⟩

end ChiGnpE2E
