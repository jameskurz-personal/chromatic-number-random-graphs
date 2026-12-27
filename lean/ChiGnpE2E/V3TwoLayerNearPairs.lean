module

public import ChiGnpE2E.V3Saddle
public import ChiGnpE2E.RegionIIAsymptotics
public import ChiGnpE2E.RegionIIIAndMainEngine2
import Mathlib.Tactic

/-!
# Two-Layer Near-Identity Oriented Sum (`V3TwoLayerNearPairs`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Standalone Palomar-compliant near-identity oriented sum bound (`eq:v3-tl-near` in Section 12.3
of Paper 13 v3), providing `v3TwoLayerNear_oriented_sum_le` for arbitrary class-size histograms
in `[0.99 s, a]` satisfying the exponential moment bound.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 3: Near-Identity Analytic & Combinatorial Core (`139B` §8) -/

/-- **Exact Near-Identity Column Energy Bound (`139B` §8 line 359, `r₁ = 300`):**
For any optimal diagonal orientation (`∀ i j, 3 * m_{ij} ≤ u_i + v_j` via `overlapMatrix_optimal_three_m_le`),
let `c_j = matColSum (medMat 300 σ τ) j` (incoming marked vertices, cells `≥ 300`) and
`e_j = lightIn 300 σ τ j` (incoming unmarked vertices, cells `< 300`).
If `∀ i, (colorClassFinset σ i).card ≤ a` and `∀ j, (colorClassFinset τ j).card ≤ a`, then in EVERY column `j`:
`((colorClassFinset τ j).card.choose 2 - ∑ i, (overlapMatrix σ τ i j).choose 2 : ℝ)
  ≥ (v_j - (e_j + c_j) / 2 - 150) * e_j + (v_j / 2 - a / 3) * c_j`. -/
theorem v3TwoLayerNear_col_energy_ge {n k a : ℕ} (σ τ : Fin n → Fin k)
    (hopt : ∀ i j : Fin k,
      overlapMatrix σ τ i j + overlapMatrix σ τ j i
        ≤ overlapMatrix σ τ i i + overlapMatrix σ τ j j)
    (hσa : ∀ i : Fin k, (colorClassFinset σ i).card ≤ a)
    (hτa : ∀ j : Fin k, (colorClassFinset τ j).card ≤ a) (j : Fin k) :
    let vj : ℝ := ((colorClassFinset τ j).card : ℝ)
    let ej : ℝ := (lightIn 300 σ τ j : ℝ)
    let cj : ℝ := (matColSum (medMat 300 σ τ) j : ℝ)
    (vj - (ej + cj) / 2 - 150) * ej + (vj / 2 - (a : ℝ) / 3) * cj
      ≤ ((colorClassFinset τ j).card.choose 2 : ℝ)
          - ∑ i : Fin k, ((overlapMatrix σ τ i j).choose 2 : ℝ) := by
  intro vj ej cj
  have h3m : ∀ i j : Fin k, i ≠ j → 3 * overlapMatrix σ τ i j ≤ (colorClassFinset σ i).card + (colorClassFinset τ j).card := fun i j hne => overlapMatrix_optimal_three_m_le σ τ hopt hne
  have htot_col : ∑ i : Fin k, overlapMatrix σ τ i j = (colorClassFinset τ j).card := by
    have hsymm : ∀ i : Fin k, overlapMatrix σ τ i j = overlapMatrix τ σ j i := fun i => by
      unfold overlapMatrix; congr 1; ext v; simp [and_comm]
    simp_rw [hsymm]
    exact sum_overlapMatrix_col τ σ j
  -- Column sum identity: `m_{jj} + ej + cj = vj`.
  have hcol_sum : overlapMatrix σ τ j j + lightIn 300 σ τ j + matColSum (medMat 300 σ τ) j
      = (colorClassFinset τ j).card := by
    have htot : ∑ i : Fin k, overlapMatrix σ τ i j = (colorClassFinset τ j).card := htot_col
    rw [← htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    unfold lightIn matColSum medMat
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hdiag0 : (if j ≠ j ∧ 300 ≤ overlapMatrix σ τ j j then overlapMatrix σ τ j j else 0) = 0 := by simp
    rw [hdiag0, zero_add, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    by_cases hlt : overlapMatrix σ τ i j < 300
    · have hge : ¬ (300 ≤ overlapMatrix σ τ i j) := by omega
      simp [hlt, hge]
    · have hge : 300 ≤ overlapMatrix σ τ i j := by omega
      simp [hlt, hne, hge]
  have hmjj_eq : (overlapMatrix σ τ j j : ℝ) = vj - ej - cj := by
    have : (overlapMatrix σ τ j j : ℝ) + ej + cj = vj := by dsimp only [vj, ej, cj]; exact_mod_cast hcol_sum
    linarith
  -- Rewrite RHS = `(vj^2 - vj - (m_{jj}^2 - m_{jj}) - ∑_{i ≠ j} (m_{ij}^2 - m_{ij})) / 2`.
  have hrhs :
      ((colorClassFinset τ j).card.choose 2 : ℝ) - ∑ i : Fin k, ((overlapMatrix σ τ i j).choose 2 : ℝ)
        = (vj ^ 2 - (overlapMatrix σ τ j j : ℝ) ^ 2 - ej - cj
            - ∑ i ∈ Finset.univ.erase j, ((overlapMatrix σ τ i j : ℝ) ^ 2 - (overlapMatrix σ τ i j : ℝ))) / 2 := by
    rw [choose_two_cast, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp_rw [choose_two_cast]
    have hdiv : ∑ i ∈ Finset.univ.erase j,
        ((overlapMatrix σ τ i j : ℝ) * ((overlapMatrix σ τ i j : ℝ) - 1) / 2)
        = (∑ i ∈ Finset.univ.erase j, ((overlapMatrix σ τ i j : ℝ) ^ 2 - (overlapMatrix σ τ i j : ℝ))) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiv]
    change vj * (vj - 1) / 2 - _ = _
    have : vj = (overlapMatrix σ τ j j : ℝ) + ej + cj := by linarith [hmjj_eq]
    rw [this]; ring
  rw [hrhs, hmjj_eq]
  have hej_nn : 0 ≤ ej := Nat.cast_nonneg _
  have hcj_nn : 0 ≤ cj := Nat.cast_nonneg _
  -- Check: `vj^2 - (vj - ej - cj)^2 - ej - cj - (300 ej + 2a/3 cj) ≥ 2 * ((vj - (ej+cj)/2 - 150) ej + (vj/2 - a/3) cj)`?
  -- Wait: `vj^2 - (vj - ej - cj)^2 = 2 vj (ej + cj) - (ej + cj)^2`!
  -- And `-(ej + cj)` gives `-ej - cj`! Wait: `-150 * 2 = -300`, so the `-ej` makes it `-301`, NOT `-300`!
  -- Wait: in `hoff_sq`, `m^2 - m ≤ (300 - 1) * m = 299 * m` when `m ≤ 299` (`m < 300`)!!
  -- YES!! Because `m < 300` is a NATURAL NUMBER, so `m ≤ 299`, hence `m^2 - m + m = m^2 ≤ 299 * m < 300 * m`!!
  -- And for marked cells, `m^2 - m + m = m^2 ≤ (2 a / 3) * m`!!
  -- OH!! In `hrhs`, `-ej - cj + ∑ (m_{ij})` cancels `-m_{ij}` inside `∑ (m_{ij}^2 - m_{ij})`!!
  -- Because `∑_{i ≠ j} m_{ij} = ej + cj`!! So `vj - m_{jj} - ∑_{i ≠ j} m_{ij} = 0` IDENTICALLY!!
  -- Let's use `∑ m_{ij}^2` directly (ZERO `-ej - cj` loss)!
  have hlin_cancel : vj - (overlapMatrix σ τ j j : ℝ) = ej + cj := by linarith
  have hsq_bound : ∑ i ∈ Finset.univ.erase j, (overlapMatrix σ τ i j : ℝ) ^ 2
      ≤ 300 * ej + (2 * (a : ℝ) / 3) * cj := by
    have hpt : ∀ i ∈ Finset.univ.erase j,
        (overlapMatrix σ τ i j : ℝ) ^ 2
          ≤ 300 * (if overlapMatrix σ τ i j < 300 then (overlapMatrix σ τ i j : ℝ) else 0)
            + (2 * (a : ℝ) / 3) * (if i ≠ j ∧ 300 ≤ overlapMatrix σ τ i j then (overlapMatrix σ τ i j : ℝ) else 0) := by
      intro i hi
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      set m := (overlapMatrix σ τ i j : ℝ)
      have hm_nn : 0 ≤ m := Nat.cast_nonneg _
      by_cases hlt : overlapMatrix σ τ i j < 300
      · have hge : ¬ (300 ≤ overlapMatrix σ τ i j) := by omega
        have hm300 : m ≤ 300 := by dsimp only [m]; exact_mod_cast hlt.le
        simp only [hlt, hge, and_false, ↓reduceIte, mul_zero, add_zero]
        nlinarith only [hm_nn, hm300]
      · have hge : 300 ≤ overlapMatrix σ τ i j := by omega
        have h3 := h3m i j hne
        have hui : ((colorClassFinset σ i).card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hσa i
        have hvj : ((colorClassFinset τ j).card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hτa j
        have h3r : 3 * m ≤ ((colorClassFinset σ i).card : ℝ) + ((colorClassFinset τ j).card : ℝ) := by
          dsimp only [m]; exact_mod_cast h3
        have hm_le : m ≤ 2 * (a : ℝ) / 3 := by linarith only [h3r, hui, hvj]
        have hboth : i ≠ j ∧ 300 ≤ overlapMatrix σ τ i j := ⟨hne, hge⟩
        rw [ite_eq_right_iff.mpr (fun h => (hlt h).elim), ite_eq_left_iff.mpr (fun h => (h hboth).elim)]
        nlinarith only [hm_nn, hm_le]
    calc
      ∑ i ∈ Finset.univ.erase j, (overlapMatrix σ τ i j : ℝ) ^ 2
          ≤ ∑ i ∈ Finset.univ.erase j,
              (300 * (if overlapMatrix σ τ i j < 300 then (overlapMatrix σ τ i j : ℝ) else 0)
                + (2 * (a : ℝ) / 3) * (if i ≠ j ∧ 300 ≤ overlapMatrix σ τ i j then (overlapMatrix σ τ i j : ℝ) else 0)) :=
            Finset.sum_le_sum hpt
      _ = 300 * ej + (2 * (a : ℝ) / 3) * cj := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            congr 1
            · congr 1; unfold ej lightIn; rw [Nat.cast_sum]
              refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
            · congr 1; unfold cj matColSum medMat
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
              have h0 : (if j ≠ j ∧ 300 ≤ overlapMatrix σ τ j j then overlapMatrix σ τ j j else 0) = 0 := by simp
              rw [h0, zero_add, Nat.cast_sum]
              refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hsum_off : ∑ i ∈ Finset.univ.erase j, (overlapMatrix σ τ i j : ℝ) = ej + cj := by
    have htot : ∑ i : Fin k, (overlapMatrix σ τ i j : ℝ) = vj := by
      dsimp only [vj]; exact_mod_cast htot_col
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at htot
    linarith
  have hdiff_eq :
      ∑ i ∈ Finset.univ.erase j, ((overlapMatrix σ τ i j : ℝ) ^ 2 - (overlapMatrix σ τ i j : ℝ))
        = (∑ i ∈ Finset.univ.erase j, (overlapMatrix σ τ i j : ℝ) ^ 2) - (ej + cj) := by
    rw [Finset.sum_sub_distrib, hsum_off]
  have hcj_le_vj : cj ≤ vj := by
    have : 0 ≤ (overlapMatrix σ τ j j : ℝ) := Nat.cast_nonneg _
    linarith
  rw [hdiff_eq]
  -- `vj^2 - (vj - ej - cj)^2 - (300 ej + 2a/3 cj) = 2 vj (ej + cj) - (ej + cj)^2 - 300 ej - 2a/3 cj`
  -- `= 2 (vj - (ej + cj)/2 - 150) ej + (2 vj - (ej + cj) - 2a/3) cj`
  -- Since `ej + cj ≤ vj`, `2 vj - (ej + cj) ≥ vj`, so `(2 vj - (ej + cj) - 2a/3) cj ≥ (vj - 2a/3) cj = 2 (vj/2 - a/3) cj`!
  have hec_le_vj : ej + cj ≤ vj := by
    have : 0 ≤ (overlapMatrix σ τ j j : ℝ) := Nat.cast_nonneg _
    linarith
  nlinarith

/-- **Exact Non-Exceptional Large-Column Negative Exponent (`139B` §8 line 377):**
For all `ξ, ζ, η ≥ 0` with `γ = ξ + ζ ≤ 1.001`:
if `(0.1 < γ ∧ γ ≤ 0.95) ∨ (0.95 < γ ∧ (0.01 ≤ ζ ∨ 0.01 ≤ η))`, then
`-ξ * (1 - γ) - 0.14 * (ζ + η) ≤ -0.001`. -/
theorem v3TwoLayerNear_large_col_exponent {ξ ζ η : ℝ} (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ) (hη : 0 ≤ η)
    (hγ_hi : ξ + ζ ≤ 1 + 1 / 2000)
    (hcase : (1 / 10 < ξ + ζ ∧ ξ + ζ ≤ 95 / 100)
      ∨ (95 / 100 < ξ + ζ ∧ (1 / 100 ≤ ζ ∨ 1 / 100 ≤ η))) :
    -ξ * (1 - (ξ + ζ)) - (14 / 100 : ℝ) * (ζ + η) ≤ -(1 / 2000 : ℝ) := by
  rcases hcase with ⟨hlo, hhi⟩ | ⟨_, hbig⟩
  · by_cases hζ1 : (1 / 100 : ℝ) ≤ ζ <;> nlinarith
  · rcases hbig with hζ1 | hη1 <;> nlinarith

/-- **Exact Exceptional-Column Jensen & Decoupling Bound (`139B` §8 lines 385–390):**
1. If `l⁻¹ ∑_{j ∈ Fin l} exp(20 * x j) ≤ 2` (`l ≥ 1`), then for any nonempty `J ⊆ Fin l`:
   `∑_{j ∈ J} x j ≤ (|J| / 20) * Real.log (2 * l / |J|)`.
2. For any `rJ > 0`, `s' > 0`, `l > 0`, `z > 0`, `M₀ = z * l * s'`:
   `rJ * s' * Real.log (2 * l / rJ) ≤ rJ * s' * Real.log (1 / z) + 2 * M₀ / Real.exp 1`. -/
theorem v3TwoLayerNear_exceptional_jensen {l : ℕ} (hl : 1 ≤ l) (x : Fin l → ℝ)
    (havg : (∑ j : Fin l, Real.exp (20 * x j)) / (l : ℝ) ≤ 2)
    (J : Finset (Fin l)) (hJ : J.Nonempty) :
    ∑ j ∈ J, x j ≤ ((J.card : ℝ) / 20) * Real.log (2 * (l : ℝ) / (J.card : ℝ)) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hJc_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
  -- Jensen on `Real.exp` (convex): `exp((1 / |J|) ∑_{j ∈ J} 20 x_j) ≤ (1 / |J|) ∑_{j ∈ J} exp(20 x_j) ≤ 2 l / |J|`.
  have hsum_exp : ∑ j ∈ J, Real.exp (20 * x j) ≤ 2 * (l : ℝ) := by
    have hsub : ∑ j ∈ J, Real.exp (20 * x j) ≤ ∑ j : Fin l, Real.exp (20 * x j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun _ _ _ => (Real.exp_pos _).le
    have h2l : ∑ j : Fin l, Real.exp (20 * x j) ≤ 2 * (l : ℝ) := (div_le_iff₀ hl_pos).mp havg
    linarith
  have hjensen :
      Real.exp ((∑ j ∈ J, 20 * x j) / (J.card : ℝ))
        ≤ (∑ j ∈ J, Real.exp (20 * x j)) / (J.card : ℝ) := by
    have h := convexOn_exp.map_sum_le (t := J)
      (w := fun _ => 1 / (J.card : ℝ)) (p := fun j => 20 * x j)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hJc_pos.ne'])
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum, one_div] at h
    simpa only [div_eq_inv_mul, Finset.mul_sum] using h
  have hle : Real.exp ((∑ j ∈ J, 20 * x j) / (J.card : ℝ)) ≤ 2 * (l : ℝ) / (J.card : ℝ) :=
    hjensen.trans (div_le_div_of_nonneg_right hsum_exp hJc_pos.le)
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  have h20 : ∑ j ∈ J, 20 * x j = 20 * ∑ j ∈ J, x j := (Finset.mul_sum _ _ _).symm
  rw [h20] at hlog
  have hmul := (div_le_iff₀ hJc_pos).mp hlog
  linarith

theorem v3TwoLayerNear_log_decouple {rJ s' l z M₀ : ℝ}
    (hrJ : 0 < rJ) (hs' : 0 < s') (hl : 0 < l) (hz : 0 < z)
    (hM₀ : M₀ = z * l * s') :
    rJ * s' * Real.log (2 * l / rJ)
      ≤ rJ * s' * Real.log (1 / z) + 2 * M₀ / Real.exp 1 := by
  have hM₀_pos : 0 < M₀ := by rw [hM₀]; positivity
  have hident : 2 * l / rJ = (1 / z) * (2 * M₀ / (rJ * s')) := by
    rw [hM₀]; field_simp [hrJ.ne', hs'.ne', hz.ne']
  rw [hident, Real.log_mul (by positivity) (by positivity)]
  -- Elementary: `log u ≤ u / exp 1` for all `u > 0` (from `log (u / e) ≤ u / e - 1`!).
  have hlog_u : Real.log (2 * M₀ / (rJ * s')) ≤ (2 * M₀ / (rJ * s')) / Real.exp 1 := by
    have hu_pos : 0 < 2 * M₀ / (rJ * s') := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos (Real.exp_pos 1))
    rw [Real.log_div hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_u (mul_pos hrJ hs').le
  have hsimp : rJ * s' * ((2 * M₀ / (rJ * s')) / Real.exp 1) = 2 * M₀ / Real.exp 1 := by
    field_simp [hrJ.ne', hs'.ne']
  linarith

/-- **Convergent `M₀`-Series (`139B` §8 line 394):**
For any `N : ℕ`:
`∑_{M₀ ∈ Icc 1 N} (M₀! : ℝ) * (10 * M₀)^(-M₀) * exp(1.05 * M₀) ≤ 10`. -/
theorem v3TwoLayerNear_M0_series_le (N : ℕ) :
    ∑ M₀ ∈ Finset.Icc 1 N,
        (M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀) * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))
      ≤ 10 := by
  -- Use Robbins upper bound `M₀! ≤ e * √(2 π M₀) * (M₀ / e)^M₀` (via `factorial_le_robbins`!):
  -- Actually `log(M₀!) ≤ M₀ log M₀ - M₀ + log(2 π M₀)/2 + 1/(12 M₀) ≤ M₀ log M₀ - M₀ + M₀ * 0.95 + 2`!
  -- Even simpler: `M₀! ≤ (M₀)^M₀`? No, we need `(M₀ / e)^M₀`!
  -- `factorial_le_robbins` gives `M₀! ≤ √(2 π M₀) * (M₀ / e)^M₀ * exp(1 / (12 M₀))`!
  -- And `√(2 π M₀) * exp(1 / (12 M₀)) ≤ 4 * (3/2)^M₀`, while `(1/10) * exp(0.05) * (3/2) < 1/5`!
  -- Wait: `exp(1.05) / (10 * e) = exp(0.05) / 10 ≤ 1.1 / 10 = 11 / 100`, times `3/2` is `< 1/5`!
  have hterm : ∀ M₀ ∈ Finset.Icc 1 N,
      (M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀) * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))
        ≤ 4 * (1 / 2 : ℝ) ^ M₀ := by
    intro M₀ hM₀
    have hM1 : 1 ≤ M₀ := (Finset.mem_Icc.mp hM₀).1
    have hM_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM1
    have hrob := factorial_le_robbins hM1
    have h12 : Real.exp (1 / (12 * (M₀ : ℝ))) ≤ 2 := by
      have h1 : 1 / (12 * (M₀ : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM1
        linarith
      have h2 := exp_le_one_add_add_sq (by positivity : 0 ≤ 1 / (12 * (M₀ : ℝ))) (by linarith)
      have hnn : 0 ≤ 1 / (12 * (M₀ : ℝ)) := by positivity
      nlinarith only [h1, h2, hnn]
    have hsqrt : Real.sqrt (2 * Real.pi * (M₀ : ℝ)) ≤ 2 * (3 / 2 : ℝ) ^ M₀ := by
      -- `2 * π * M₀ ≤ 4 * (9/4)^M₀` since `2 π < 7` and `M₀ ≤ (9/4)^M₀` (Bernoulli: `(9/4)^M₀ ≥ 1 + 5/4 M₀ > 2 M₀` for `M₀ ≥ 2` and at `M₀=1`, `4 * 9/4 = 9 > 2 π`!).
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hpow_ge : (2 : ℝ) * (M₀ : ℝ) ≤ (9 / 4 : ℝ) ^ M₀ := by
        -- For `M₀ = 1`: `2 ≤ 9/4`; for `M₀ ≥ 2`: `(1 + 5/4)^M₀ ≥ 1 + (5/4) M₀`? Wait `5/4 < 2`!
        -- Use induction on `M₀ ≥ 1`: base `M₀=1`, `2 ≤ 9/4`; step: `2(k+1) ≤ (9/4) * 2k` iff `k+1 ≤ 9/4 k` iff `1 ≤ 5/4 k` (TRUE for all `k ≥ 1`!!)!
        clear hrob h12 hM₀
        induction M₀, hM1 using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hih := ih (by positivity)
          nlinarith only [hih, hk1]
      have hsq_le : 2 * Real.pi * (M₀ : ℝ) ≤ (2 * (3 / 2 : ℝ) ^ M₀) ^ 2 := by
        rw [mul_pow, ← pow_mul, show M₀ * 2 = 2 * M₀ by ring, pow_mul]
        norm_num
        nlinarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
    have hexp05 : Real.exp ((5 / 100 : ℝ)) ≤ 2 := by
      have h := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 5 / 100) (by norm_num)
      linarith
    -- Combine:
    have hsimp : ((M₀ : ℝ) / Real.exp 1) ^ M₀ / ((10 * (M₀ : ℝ)) ^ M₀) * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))
        = (Real.exp (5 / 100 : ℝ) / 10) ^ M₀ := by
      have h105 : Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))
          = (Real.exp 1) ^ M₀ * (Real.exp (5 / 100 : ℝ)) ^ M₀ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1; ring
      rw [h105, div_pow, mul_pow, div_pow]
      field_simp [hM_pos.ne', (Real.exp_pos 1).ne']
    have hmain :
        (M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀) * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))
          ≤ Real.sqrt (2 * Real.pi * (M₀ : ℝ)) * Real.exp (1 / (12 * (M₀ : ℝ)))
              * (Real.exp (5 / 100 : ℝ) / 10) ^ M₀ := by
      have hmul := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hrob (by positivity : 0 ≤ (10 * (M₀ : ℝ)) ^ M₀))
        (Real.exp_pos ((105 / 100 : ℝ) * (M₀ : ℝ))).le
      calc
        (M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀) * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))
            ≤ (Real.exp (1 / (12 * (M₀ : ℝ))) * Real.sqrt (2 * Real.pi * (M₀ : ℝ))
                * ((M₀ : ℝ) / Real.exp 1) ^ M₀)
              / ((10 * (M₀ : ℝ)) ^ M₀) * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ)) := hmul
        _ = Real.sqrt (2 * Real.pi * (M₀ : ℝ)) * Real.exp (1 / (12 * (M₀ : ℝ)))
              * (((M₀ : ℝ) / Real.exp 1) ^ M₀ / ((10 * (M₀ : ℝ)) ^ M₀)
                  * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))) := by ring
        _ = Real.sqrt (2 * Real.pi * (M₀ : ℝ)) * Real.exp (1 / (12 * (M₀ : ℝ)))
              * (Real.exp (5 / 100 : ℝ) / 10) ^ M₀ := by rw [hsimp]
    have hbase : (3 / 2 : ℝ) * (Real.exp (5 / 100 : ℝ) / 10) ≤ 1 / 2 := by linarith
    have hpow_comb : (3 / 2 : ℝ) ^ M₀ * (Real.exp (5 / 100 : ℝ) / 10) ^ M₀ ≤ (1 / 2 : ℝ) ^ M₀ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase M₀
    have hprod1 : Real.sqrt (2 * Real.pi * (M₀ : ℝ)) * Real.exp (1 / (12 * (M₀ : ℝ)))
        ≤ 4 * (3 / 2 : ℝ) ^ M₀ := by
      have := mul_le_mul hsqrt h12 (Real.exp_pos _).le (by positivity)
      linarith
    calc
      (M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀) * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))
          ≤ (4 * (3 / 2 : ℝ) ^ M₀) * (Real.exp (5 / 100 : ℝ) / 10) ^ M₀ :=
            hmain.trans (mul_le_mul_of_nonneg_right hprod1 (by positivity))
      _ = 4 * ((3 / 2 : ℝ) ^ M₀ * (Real.exp (5 / 100 : ℝ) / 10) ^ M₀) := by ring
      _ ≤ 4 * (1 / 2 : ℝ) ^ M₀ := mul_le_mul_of_nonneg_left hpow_comb (by norm_num)
  calc
    ∑ M₀ ∈ Finset.Icc 1 N,
        (M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀) * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))
        ≤ ∑ M₀ ∈ Finset.Icc 1 N, 4 * (1 / 2 : ℝ) ^ M₀ := Finset.sum_le_sum hterm
    _ ≤ ∑ M₀ ∈ Finset.range (N + 1), 4 * (1 / 2 : ℝ) ^ M₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hx).2))
            (fun _ _ _ => by positivity)
    _ = 4 * ∑ M₀ ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ M₀ := (Finset.mul_sum _ _ _).symm
    _ ≤ 10 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
          have hrew : 4 * (((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1)) = 8 * (1 - (1 / 2 : ℝ) ^ (N + 1)) := by ring
          linarith



private theorem v3TwoLayerNear_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))


/-- Exact new-edge decomposition for `monoEdges τ \ monoEdges σ` as a sum over color classes of `τ`. -/
theorem v3TwoLayerNear_card_monoEdges_sdiff_eq_sum {v l : ℕ} (σ τ : Fin v → Fin l) :
    ((monoEdges τ \ monoEdges σ).card : ℝ)
      = ∑ j : Fin l, (((colorClassFinset τ j).card.choose 2 : ℝ)
          - ∑ i : Fin l, ((overlapMatrix σ τ i j).choose 2 : ℝ)) := by
  have hsdiff : (monoEdges τ \ monoEdges σ).card + (monoEdges σ ∩ monoEdges τ).card
      = (monoEdges τ).card := by
    have h := Finset.card_sdiff_add_card_inter (monoEdges τ) (monoEdges σ)
    rw [Finset.inter_comm] at h; exact h
  have hcast : ((monoEdges τ \ monoEdges σ).card : ℝ)
      = ((monoEdges τ).card : ℝ) - ((monoEdges σ ∩ monoEdges τ).card : ℝ) := by
    have : ((monoEdges τ \ monoEdges σ).card : ℝ) + ((monoEdges σ ∩ monoEdges τ).card : ℝ)
        = ((monoEdges τ).card : ℝ) := by exact_mod_cast hsdiff
    linarith
  rw [hcast, card_monoEdges τ, card_monoEdges_inter_eq_overlapBadEdges σ τ]
  unfold overlapBadEdges
  simp_rw [Nat.cast_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  rw [← Finset.sum_sub_distrib]

/-- Exact column-size identity from `(H, d, e)` (`139B` §8):
`v_j + matRowSum H j + d j = u_j + matColSum H j + e j`. -/
theorem v3TwoLayerNear_col_size_identity {v l r₁ : ℕ} (σ τ : Fin v → Fin l) (j : Fin l) :
    (colorClassFinset τ j).card + matRowSum (medMat r₁ σ τ) j + lightOut r₁ σ τ j
      = (colorClassFinset σ j).card + matColSum (medMat r₁ σ τ) j + lightIn r₁ σ τ j := by
  have hcol : overlapMatrix σ τ j j + lightIn r₁ σ τ j + matColSum (medMat r₁ σ τ) j
      = (colorClassFinset τ j).card := by
    have htot : ∑ i : Fin l, overlapMatrix σ τ i j = (colorClassFinset τ j).card := by
      have hsymm : ∀ i : Fin l, overlapMatrix σ τ i j = overlapMatrix τ σ j i := fun i => by
        unfold overlapMatrix; congr 1; ext w; simp [and_comm]
      simp_rw [hsymm]; exact sum_overlapMatrix_col τ σ j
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
  have hrow : overlapMatrix σ τ j j + lightOut r₁ σ τ j + matRowSum (medMat r₁ σ τ) j
      = (colorClassFinset σ j).card := by
    have htot : ∑ i : Fin l, overlapMatrix σ τ j i = (colorClassFinset σ j).card :=
      sum_overlapMatrix_col σ τ j
    rw [← htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    unfold lightOut matRowSum medMat
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add, add_assoc]
    congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hi).1.symm
    by_cases hlt : overlapMatrix σ τ j i < r₁
    · have hge : ¬ (r₁ ≤ overlapMatrix σ τ j i) := by omega
      simp [hlt, hge]
    · have hge : r₁ ≤ overlapMatrix σ τ j i := by omega
      simp [hlt, hne, hge]
  omega

/-- Exact moved-vertices sum identity:
`movedVertices σ τ 1 = ∑ i, lightOut r₁ σ τ i + ∑ i, matRowSum (medMat r₁ σ τ) i`. -/
theorem v3TwoLayerNear_moved_eq_sum {v l r₁ : ℕ} (σ τ : Fin v → Fin l) :
    movedVertices σ τ 1
      = (∑ i : Fin l, lightOut r₁ σ τ i) + (∑ i : Fin l, matRowSum (medMat r₁ σ τ) i) := by
  have hrow : ∀ j : Fin l,
      overlapMatrix σ τ j j + lightOut r₁ σ τ j + matRowSum (medMat r₁ σ τ) j
        = (colorClassFinset σ j).card := by
    intro j
    have htot : ∑ i : Fin l, overlapMatrix σ τ j i = (colorClassFinset σ j).card :=
      sum_overlapMatrix_col σ τ j
    rw [← htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    unfold lightOut matRowSum medMat
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add, add_assoc]
    congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hi).1.symm
    by_cases hlt : overlapMatrix σ τ j i < r₁
    · have hge : ¬ (r₁ ≤ overlapMatrix σ τ j i) := by omega
      simp [hlt, hge]
    · have hge : r₁ ≤ overlapMatrix σ τ j i := by omega
      simp [hlt, hne, hge]
  have hsum_all : (∑ j : Fin l, overlapMatrix σ τ j j)
      + (∑ j : Fin l, lightOut r₁ σ τ j) + (∑ j : Fin l, matRowSum (medMat r₁ σ τ) j) = v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hc : ∑ j : Fin l, (overlapMatrix σ τ j j + lightOut r₁ σ τ j + matRowSum (medMat r₁ σ τ) j)
        = ∑ j : Fin l, (colorClassFinset σ j).card := Finset.sum_congr rfl fun j _ => hrow j
    rw [hc, sum_card_colorClassFinset σ]
  have hdiag : (∑ j : Fin l, overlapMatrix σ τ j j) + movedVertices σ τ 1 = v := by
    unfold movedVertices
    simp only [Equiv.Perm.one_apply]
    have hle : ∑ i : Fin l, overlapMatrix σ τ i i ≤ v := by omega
    exact Nat.add_sub_of_le hle
  omega

/-- Exact light-in / light-out total equality: `∑ i, lightOut r₁ σ τ i = ∑ j, lightIn r₁ σ τ j`. -/
theorem v3TwoLayerNear_sum_lightOut_eq_lightIn {v l r₁ : ℕ} (σ τ : Fin v → Fin l) :
    ∑ i : Fin l, lightOut r₁ σ τ i = ∑ j : Fin l, lightIn r₁ σ τ j := by
  have h1 : ∑ j : Fin l, ((colorClassFinset τ j).card + matRowSum (medMat r₁ σ τ) j + lightOut r₁ σ τ j)
      = ∑ j : Fin l, ((colorClassFinset σ j).card + matColSum (medMat r₁ σ τ) j + lightIn r₁ σ τ j) :=
    Finset.sum_congr rfl fun j _ => v3TwoLayerNear_col_size_identity (r₁ := r₁) σ τ j
  simp only [Finset.sum_add_distrib, sum_card_colorClassFinset] at h1
  have hH : ∑ j : Fin l, matRowSum (medMat r₁ σ τ) j = ∑ j : Fin l, matColSum (medMat r₁ σ τ) j := by
    unfold matRowSum matColSum; exact Finset.sum_comm
  omega

theorem v3TwoLayerNear_pow_div_factorial_exp_4s {s' : ℝ} {e : ℕ}
    (hs' : 0 < s') (he_lo : (94 / 100 : ℝ) * s' ≤ (e : ℝ)) (he_hi : (e : ℝ) ≤ (101 / 100 : ℝ) * s') :
    (10 * s') ^ e / (e.factorial : ℝ) ≤ Real.exp (4 * s') := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by linarith
  have hfac_ge : ((e : ℝ) / Real.exp 1) ^ e ≤ (e.factorial : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (e : ℝ) he_pos.le e
    have h2 : (e : ℝ) ^ e / Real.exp (e : ℝ) ≤ (e.factorial : ℝ) := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      have hmul := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) e.factorial)
      rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr (Nat.factorial_pos e)).ne'] at hmul
      linarith
    have h3 : ((e : ℝ) / Real.exp 1) ^ e = (e : ℝ) ^ e / Real.exp (e : ℝ) := by
      rw [div_pow, ← Real.exp_natCast_mul, mul_one]
    linarith
  have hbase : 10 * s' / ((e : ℝ) / Real.exp 1) ≤ Real.exp (36 / 10 : ℝ) := by
    have he1 : Real.exp 1 ≤ 28 / 10 := by linarith [Real.exp_one_lt_d9]
    have hlhs : 10 * s' / ((e : ℝ) / Real.exp 1) ≤ 30 := by
      rw [div_div_eq_mul_div, div_le_iff₀ he_pos]
      nlinarith only [he1, he_lo, hs']
    have hexp36 : (30 : ℝ) ≤ Real.exp (36 / 10 : ℝ) := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 36 / 10) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at h1
      linarith
    linarith
  calc
    (10 * s') ^ e / (e.factorial : ℝ)
        ≤ (10 * s') ^ e / ((e : ℝ) / Real.exp 1) ^ e :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
    _ = (10 * s' / ((e : ℝ) / Real.exp 1)) ^ e := (div_pow _ _ _).symm
    _ ≤ (Real.exp (36 / 10 : ℝ)) ^ e := pow_le_pow_left₀ (by positivity) hbase e
    _ = Real.exp ((e : ℝ) * (36 / 10 : ℝ)) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp (4 * s') := Real.exp_le_exp.mpr (by nlinarith only [he_hi, hs'])

theorem v3TwoLayerNear_choose_le_exp_07 (a d : ℕ) : (a.choose d : ℝ) ≤ Real.exp ((7 / 10 : ℝ) * (a : ℝ)) := by
  have h2 : (a.choose d : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast Nat.choose_le_two_pow a d
  have h2e : (2 : ℝ) ≤ Real.exp (7 / 10 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  calc
    (a.choose d : ℝ) ≤ (2 : ℝ) ^ a := h2
    _ ≤ (Real.exp (7 / 10 : ℝ)) ^ a := pow_le_pow_left₀ (by norm_num) h2e a
    _ = Real.exp ((7 / 10 : ℝ) * (a : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- Marked-cell matrix `H` sum bound (`139B` §8 line 361):
Summing `∏_{i, j} (u_i.choose (H i j)) * exp(-(3/100) * (log l) * (H i j))` over all matrices
`H : Fin l → Fin l → ℕ` whose entries are `0` or in `[300, A₀]` gives `≤ 2` whenever
`100 ≤ Real.log l` and `(A₀ : ℝ) ≤ l^{1/100}`. -/
theorem v3TwoLayerNear_H_sum_le {l A₀ : ℕ} (hl : 2 ≤ l) (hlogl : 100 ≤ Real.log (l : ℝ))
    (hA₀_l : (A₀ : ℝ) ≤ (l : ℝ) ^ (1 / 100 : ℝ))
    (u : Fin l → ℕ) (hu : ∀ i : Fin l, u i ≤ A₀) :
    let validH : Finset (Fin l → Fin l → ℕ) :=
      Fintype.piFinset fun _ : Fin l =>
        Fintype.piFinset fun _ : Fin l =>
          (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m)
    ∑ H ∈ validH,
        ∏ i : Fin l, ∏ j : Fin l,
          ((u i).choose (H i j) : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (H i j : ℝ))
      ≤ 2 := by
  intro validH
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_sum :
      ∑ H ∈ validH,
          ∏ i : Fin l, ∏ j : Fin l,
            ((u i).choose (H i j) : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (H i j : ℝ))
        = ∏ i : Fin l, ∏ j : Fin l,
            ∑ m ∈ (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m),
              ((u i).choose m : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (m : ℝ)) := by
    dsimp only [validH]
    symm
    calc
      ∏ i : Fin l, ∏ j : Fin l,
          ∑ m ∈ (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m),
            ((u i).choose m : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (m : ℝ))
          = ∏ i : Fin l, ∑ row ∈ Fintype.piFinset (fun _ : Fin l => (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m)),
              ∏ j : Fin l, ((u i).choose (row j) : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (row j : ℝ)) :=
            Finset.prod_congr rfl fun i _ => prod_sum_eq_sum_piFinset _ _
      _ = _ := prod_sum_eq_sum_piFinset _ _
  rw [hprod_sum]
  set r : ℝ := Real.exp (-(2 / 100 : ℝ) * Real.log (l : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_half : r ≤ 1 / 2 := by
    dsimp only [r]
    have h1 : Real.exp (-(2 / 100 : ℝ) * Real.log (l : ℝ)) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      have := Real.add_one_le_exp (2 : ℝ); linarith
    linarith
  have hbase_le : (A₀ : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ)) ≤ r := by
    have heq : Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ)) = (l : ℝ) ^ (-(3 / 100 : ℝ)) := by
      rw [Real.rpow_def_of_pos hl_pos]; ring_nf
    have hreq : r = (l : ℝ) ^ (-(2 / 100 : ℝ)) := by
      dsimp only [r]; rw [Real.rpow_def_of_pos hl_pos]; ring_nf
    rw [heq, hreq]
    calc
      (A₀ : ℝ) * (l : ℝ) ^ (-(3 / 100 : ℝ))
          ≤ (l : ℝ) ^ (1 / 100 : ℝ) * (l : ℝ) ^ (-(3 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_right hA₀_l (Real.rpow_nonneg hl_pos.le _)
      _ = (l : ℝ) ^ ((1 / 100 : ℝ) + -(3 / 100 : ℝ)) := (Real.rpow_add hl_pos _ _).symm
      _ = (l : ℝ) ^ (-(2 / 100 : ℝ)) := by norm_num
  have hr300 : 2 * r ^ 300 ≤ Real.exp (-3 * Real.log (l : ℝ)) := by
    have hr300_eq : r ^ 300 = Real.exp (-6 * Real.log (l : ℝ)) := by
      dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hr300_eq]
    have h2e : (2 : ℝ) ≤ Real.exp (3 * Real.log (l : ℝ)) := by
      have := Real.add_one_le_exp (3 * Real.log (l : ℝ)); linarith
    have hmul := mul_le_mul_of_nonneg_right h2e (Real.exp_pos (-6 * Real.log (l : ℝ))).le
    rw [← Real.exp_add] at hmul
    convert hmul using 2; ring
  have hinner : ∀ i : Fin l,
      ∑ m ∈ (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m),
          ((u i).choose m : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (m : ℝ))
        ≤ Real.exp (Real.exp (-3 * Real.log (l : ℝ))) := by
    intro i
    have h0_mem : 0 ∈ (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m) := by
      simp
    rw [← Finset.add_sum_erase _ _ h0_mem]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    have htail :
        ∑ m ∈ ((Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m)).erase 0,
            ((u i).choose m : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (m : ℝ))
          ≤ 2 * r ^ 300 := by
      have hterm : ∀ m ∈ ((Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m)).erase 0,
          ((u i).choose m : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (m : ℝ))
            ≤ r ^ m := by
        intro m hm
        have hch : ((u i).choose m : ℝ) ≤ (A₀ : ℝ) ^ m := by
          have h1 : (u i).choose m ≤ (u i) ^ m := by
            have hmul : (u i).choose m ≤ (u i).choose m * m.factorial :=
              Nat.le_mul_of_pos_right _ (Nat.factorial_pos m)
            have hdesc : (u i).choose m * m.factorial = (u i).descFactorial m := by
              rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
            exact (hmul.trans_eq hdesc).trans (Nat.descFactorial_le_pow (u i) m)
          have h2 : (u i) ^ m ≤ A₀ ^ m := Nat.pow_le_pow_left (hu i) m
          exact_mod_cast h1.trans h2
        have hexp_m : Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (m : ℝ))
            = (Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ))) ^ m := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
        rw [hexp_m]
        calc
          ((u i).choose m : ℝ) * (Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ))) ^ m
              ≤ (A₀ : ℝ) ^ m * (Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ))) ^ m :=
                mul_le_mul_of_nonneg_right hch (by positivity)
          _ = ((A₀ : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ))) ^ m := (mul_pow _ _ _).symm
          _ ≤ r ^ m := pow_le_pow_left₀ (by positivity) hbase_le m
      have hsub : ((Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m)).erase 0
          ⊆ Finset.Icc 300 (A₀ + 300) := by
        intro m hm
        have hne : m ≠ 0 := (Finset.mem_erase.mp hm).1
        have hflt := Finset.mem_filter.mp (Finset.mem_erase.mp hm).2
        have hlt : m < A₀ + 1 := Finset.mem_range.mp hflt.1
        have hge : 300 ≤ m := hflt.2.resolve_left hne
        exact Finset.mem_Icc.mpr ⟨hge, by omega⟩
      calc
        ∑ m ∈ ((Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m)).erase 0,
            ((u i).choose m : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (m : ℝ))
            ≤ ∑ m ∈ ((Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m)).erase 0, r ^ m :=
              Finset.sum_le_sum hterm
        _ ≤ ∑ m ∈ Finset.Icc 300 (A₀ + 300), r ^ m :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = r ^ 300 * ∑ t ∈ Finset.range (A₀ + 1), r ^ t := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun m _ => m - 300) ?_ ?_ ?_ ?_
              · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
              · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
              · intro t ht; rw [Finset.mem_range] at ht
                exact ⟨t + 300, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro m hm; rw [Finset.mem_Icc] at hm
                rw [← pow_add, show 300 + (m - 300) = m by omega]
        _ ≤ r ^ 300 * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [geom_sum_eq (by linarith : r ≠ 1)]
              have hnn : 0 ≤ r ^ (A₀ + 1) := by positivity
              have h1mr : (1 / 2 : ℝ) ≤ 1 - r := by linarith
              have hrew : (r ^ (A₀ + 1) - 1) / (r - 1) = (1 - r ^ (A₀ + 1)) / (1 - r) := by
                have hne : r - 1 ≠ 0 := by linarith
                field_simp [hne]; ring
              rw [hrew, div_le_iff₀ (by linarith)]
              linarith
        _ = 2 * r ^ 300 := by ring
    calc
      1 + ∑ m ∈ ((Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m)).erase 0,
            ((u i).choose m : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (m : ℝ))
          ≤ 1 + 2 * r ^ 300 := by linarith
      _ ≤ 1 + Real.exp (-3 * Real.log (l : ℝ)) := by linarith
      _ ≤ Real.exp (Real.exp (-3 * Real.log (l : ℝ))) := by linarith [Real.add_one_le_exp (Real.exp (-3 * Real.log (l : ℝ)))]
  calc
    ∏ i : Fin l, ∏ j : Fin l,
        ∑ m ∈ (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m),
          ((u i).choose m : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (m : ℝ))
        ≤ ∏ _i : Fin l, ∏ _j : Fin l, Real.exp (Real.exp (-3 * Real.log (l : ℝ))) := by
          refine v3TwoLayerNear_prod_le_prod _ _ _ (fun i _ => Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun m _ => by positivity) fun i _ => ?_
          exact v3TwoLayerNear_prod_le_prod _ _ _ (fun j _ => Finset.sum_nonneg fun m _ => by positivity) fun j _ => hinner i
    _ = Real.exp (((l : ℝ) ^ 2) * Real.exp (-3 * Real.log (l : ℝ))) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; ring
    _ = Real.exp (Real.exp (-Real.log (l : ℝ))) := by
          congr 1
          have hl2 : (l : ℝ) ^ 2 = Real.exp (2 * Real.log (l : ℝ)) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log hl_pos]; norm_cast
          rw [hl2, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (1 / 2) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : Real.exp (-Real.log (l : ℝ)) ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
          have h2 : Real.exp (-100 : ℝ) ≤ 1 / 2 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 100) (by norm_num)]
            linarith [Real.add_one_le_exp (100 : ℝ)]
          linarith
    _ ≤ 2 := by
          have h := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          linarith

set_option maxHeartbeats 1200000 in
/-- **Near-Identity Oriented Sum (`139B` §8, `r₁ = 300`, `δ = exp(-100)`):**
For any `σ : Fin v → Fin l` satisfying the `(11)` moment bound with `s' = v / l`,
summing `exp(-q_U * |monoEdges τ \ monoEdges σ|)` over ALL `τ : Fin v → Fin l` satisfying
`isOptimalOriented (exp(-100)) σ τ`, class sizes in `[0.99 s', A₀]`, `(11)` moment bound,
and `q_U |v_j - s'| ≤ (1/10000) log l` is bounded by `exp(45 * s')`! -/
theorem v3TwoLayerNear_oriented_sum_le {v l A₀ : ℕ} {qU : ℝ}
    (hl : 2 ≤ l) (hlogl : 10 ^ 5 ≤ Real.log (l : ℝ))
    (hs'_lo : 10 ^ 4 ≤ (v : ℝ) / (l : ℝ))
    (hA₀_hi : (A₀ : ℝ) ≤ (1 + 1 / 10000 : ℝ) * ((v : ℝ) / (l : ℝ)))
    (hA₀_l : (A₀ : ℝ) ≤ (l : ℝ) ^ (1 / 100 : ℝ))
    (hqU_pos : 0 < qU) (hqU_hi : qU ≤ 1 / 10000)
    (hqU_s'_lo : 2 * Real.log (l : ℝ) - 1 / 100 ≤ qU * ((v : ℝ) / (l : ℝ)))
    (_hqU_s'_hi : qU * ((v : ℝ) / (l : ℝ)) ≤ 2 * Real.log (l : ℝ) + 1 / 100)
    (σ : Fin v → Fin l)
    (hσ_lo : ∀ i : Fin l, (99 / 100 : ℝ) * ((v : ℝ) / (l : ℝ)) ≤ ((colorClassFinset σ i).card : ℝ))
    (hσ_hi : ∀ i : Fin l, (colorClassFinset σ i).card ≤ A₀)
    (hσ_mom : (∑ i : Fin l, Real.exp (20 * qU * |((colorClassFinset σ i).card : ℝ) - (v : ℝ) / (l : ℝ)|)) / (l : ℝ) ≤ 2) :
    let s' : ℝ := (v : ℝ) / (l : ℝ)
    let δ : ℝ := Real.exp (-100)
    let GoodTau : Finset (Fin v → Fin l) := Finset.univ.filter fun τ =>
      isOptimalOriented δ σ τ ∧
      (∀ j : Fin l, (99 / 100 : ℝ) * s' ≤ ((colorClassFinset τ j).card : ℝ) ∧ (colorClassFinset τ j).card ≤ A₀) ∧
      ((∑ j : Fin l, Real.exp (20 * qU * |((colorClassFinset τ j).card : ℝ) - s'|)) / (l : ℝ) ≤ 2) ∧
      (∀ j : Fin l, qU * |((colorClassFinset τ j).card : ℝ) - s'| ≤ (1 / 10000 : ℝ) * Real.log (l : ℝ))
    ∑ τ ∈ GoodTau, Real.exp (-qU * ((monoEdges τ \ monoEdges σ).card : ℝ))
      ≤ Real.exp (45 * s') := by
  intro s' δ GoodTau
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs'_pos : 0 < s' := by linarith
  have hv_eq : (v : ℝ) = (l : ℝ) * s' := by dsimp only [s']; field_simp [hl_pos.ne']
  have hv_pos : (0 : ℝ) < (v : ℝ) := by rw [hv_eq]; positivity
  have hlogl_pos : 0 < Real.log (l : ℝ) := by linarith
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  let u : Fin l → ℕ := fun i => (colorClassFinset σ i).card
  have hu_sum : ∑ i : Fin l, u i = v := sum_card_colorClassFinset σ
  -- Valid `H` matrices:
  let validH : Finset (Fin l → Fin l → ℕ) :=
    Fintype.piFinset fun _ : Fin l =>
      Fintype.piFinset fun _ : Fin l =>
        (Finset.range (A₀ + 1)).filter (fun m => m = 0 ∨ 300 ≤ m)
  -- Valid `(d, e)` pairs for a fixed `H` and `M₀`:
  let validDE : Finset ((Fin l → ℕ) × (Fin l → ℕ)) :=
    (Fintype.piFinset fun _ : Fin l => Finset.range (A₀ + 1)) ×ˢ
    (Fintype.piFinset fun _ : Fin l => Finset.range (A₀ + 1))
  -- Group `GoodTau` by `(H, M₀, (d, e))`:
  let keyOf : (Fin v → Fin l) → ((Fin l → Fin l → ℕ) × ℕ) × ((Fin l → ℕ) × (Fin l → ℕ)) :=
    fun τ => ((medMat 300 σ τ, ∑ i : Fin l, lightOut 300 σ τ i), (lightOut 300 σ τ, lightIn 300 σ τ))
  let validM0 : Finset ℕ := (Finset.range (v + 1)).filter (fun M₀ => (M₀ : ℝ) ≤ δ * (v : ℝ))
  -- For each `τ ∈ GoodTau`, check `keyOf τ ∈ validH ×ˢ validM0 ×ˢ validDE`:
  have hkey_mem : ∀ τ ∈ GoodTau, keyOf τ ∈ (validH ×ˢ validM0) ×ˢ validDE := by
    intro τ hτ
    obtain ⟨hopt, hτ_bd, _, _⟩ := (Finset.mem_filter.mp hτ).2
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · dsimp only [keyOf]; unfold medMat
        split_ifs
        · have hle : overlapMatrix σ τ i j ≤ u i := by
            have := sum_overlapMatrix_col σ τ i
            calc overlapMatrix σ τ i j ≤ ∑ j' : Fin l, overlapMatrix σ τ i j' :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              _ = u i := this
          have hhi : u i ≤ A₀ := hσ_hi i; omega
        · omega
      · dsimp only [keyOf]; unfold medMat; split_ifs with hc
        · exact Or.inr hc.2
        · exact Or.inl rfl
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · have hm := v3TwoLayerNear_moved_eq_sum (r₁ := 300) σ τ
        have hmv : movedVertices σ τ 1 ≤ v := by unfold movedVertices; exact Nat.sub_le _ _
        dsimp only [keyOf]; omega
      · have hm := v3TwoLayerNear_moved_eq_sum (r₁ := 300) σ τ
        have h1 : ((∑ i : Fin l, lightOut 300 σ τ i : ℕ) : ℝ) ≤ (movedVertices σ τ 1 : ℝ) := by
          exact_mod_cast (show ∑ i : Fin l, lightOut 300 σ τ i ≤ movedVertices σ τ 1 by omega)
        dsimp only [keyOf]; linarith only [h1, hopt.1]
    · refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_,
        Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_⟩
      · have h1 : lightOut 300 σ τ i ≤ u i := by
          have := sum_overlapMatrix_col σ τ i
          unfold lightOut
          calc ∑ j ∈ Finset.univ.erase i, _ ≤ ∑ j : Fin l, overlapMatrix σ τ i j := by
                refine (Finset.sum_le_sum fun j _ => ?_).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => Nat.zero_le _)
                split_ifs <;> omega
            _ = u i := this
        dsimp only [keyOf]; have hhi : u i ≤ A₀ := hσ_hi i; omega
      · have htot : lightIn 300 σ τ j ≤ (colorClassFinset τ j).card := by
          have hsymm : ∑ i : Fin l, overlapMatrix σ τ i j = (colorClassFinset τ j).card := by
            have hs : ∀ i : Fin l, overlapMatrix σ τ i j = overlapMatrix τ σ j i := fun i => by
              unfold overlapMatrix; congr 1; ext w; simp [and_comm]
            simp_rw [hs]; exact sum_overlapMatrix_col τ σ j
          unfold lightIn
          calc ∑ i ∈ Finset.univ.erase j, _ ≤ ∑ i : Fin l, overlapMatrix σ τ i j := by
                refine (Finset.sum_le_sum fun i _ => ?_).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => Nat.zero_le _)
                split_ifs <;> omega
            _ = (colorClassFinset τ j).card := hsymm
        dsimp only [keyOf]; have := (hτ_bd j).2; omega
  -- Helper: column weight for fixed `(H, d, e, z)` where `v_j = u_j - h_j - d_j + c_j + e_j`:
  let vOf : (Fin l → Fin l → ℕ) → (Fin l → ℕ) → (Fin l → ℕ) → Fin l → ℕ :=
    fun H d e j => u j + matColSum H j + e j - matRowSum H j - d j
  -- Helper: check when `(H, M₀, d, e)` can be realized by some `τ ∈ GoodTau`:
  let fiberWeight : (Fin l → Fin l → ℕ) → ℕ → (Fin l → ℕ) → (Fin l → ℕ) → ℝ :=
    fun H M₀ d e =>
      ∑ τ ∈ GoodTau.filter (fun τ => keyOf τ = ((H, M₀), (d, e))),
        Real.exp (-qU * ((monoEdges τ \ monoEdges σ).card : ℝ))
  -- Rewrite the total sum over `GoodTau` by fibers of `keyOf`:
  have hsum_fibers :
      ∑ τ ∈ GoodTau, Real.exp (-qU * ((monoEdges τ \ monoEdges σ).card : ℝ))
        = ∑ H ∈ validH, ∑ M₀ ∈ validM0, ∑ de ∈ validDE, fiberWeight H M₀ de.1 de.2 := by
    have h1 := (Finset.sum_fiberwise_of_maps_to (fun τ hτ => hkey_mem τ hτ)
      (fun τ => Real.exp (-qU * ((monoEdges τ \ monoEdges σ).card : ℝ)))).symm
    rw [h1, Finset.sum_product, Finset.sum_product]
  -- Step 1: Bound `fiberWeight H M₀ d e` whenever its fiber is nonempty!
  -- Define the `(H, M₀, d, e)` upper bound:
  -- Note `M₀ = 0` forces `d = 0, e = 0`, where `card_coloring_of_Hde_le` gives `≤ ∏_{i,j} (u i).choose (H i j)`
  -- and `E_new ≥ ∑_j (v_j/2 - A₀/3) c_j ≥ (0.161 s') B_*` so `exp(-qU E_new) ≤ exp(-0.321 (log l) B_*) ≤ exp(-0.03 (log l) B_*)`!
  -- For `M₀ ≥ 1`, let `z = M₀ / v ≤ δ`:
  let hFactor : (Fin l → Fin l → ℕ) → ℝ := fun H =>
    ∏ i : Fin l, ∏ j : Fin l,
      ((u i).choose (H i j) : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (H i j : ℝ))
  -- For a fixed `H ∈ validH`, show `∑_{M₀ ∈ validM0} ∑_{de ∈ validDE} fiberWeight H M₀ de.1 de.2 ≤ hFactor H * 45 * exp(40 * s')`!
  -- Wait: for `M₀ = 0`, `∑_{de} fiberWeight H 0 de.1 de.2 ≤ hFactor H` (since `d=0, e=0` uniquely!).
  -- For `M₀ ≥ 1`, `∑_{de} fiberWeight H M₀ de.1 de.2 ≤ hFactor H * (M₀! / (10 M₀)^M₀) * exp(40 * s' + 1.05 * M₀) * 4`!
  have hfixedH : ∀ H ∈ validH,
      ∑ M₀ ∈ validM0, ∑ de ∈ validDE, fiberWeight H M₀ de.1 de.2
        ≤ hFactor H * (41 * Real.exp (40 * s')) := by
    intro H hH
    -- Split `validM0` into `M₀ = 0` and `M₀ ≥ 1`:
    have h0_mem : 0 ∈ validM0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos v), ?_⟩
      simp only [Nat.cast_zero]; positivity
    rw [← Finset.add_sum_erase _ _ h0_mem]
    -- Part A: `M₀ = 0` bound `≤ hFactor H`:
    have hM0_zero : ∑ de ∈ validDE, fiberWeight H 0 de.1 de.2 ≤ hFactor H := by
      have hzero_mem : ((fun _ => 0), (fun _ => 0)) ∈ validDE := by
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (Nat.succ_pos A₀),
          Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (Nat.succ_pos A₀)⟩
      rw [← Finset.add_sum_erase _ _ hzero_mem]
      have hrest : ∑ de ∈ validDE.erase ((fun _ => 0), (fun _ => 0)), fiberWeight H 0 de.1 de.2 = 0 := by
        refine Finset.sum_eq_zero fun de hde => ?_
        have hne : de ≠ ((fun _ => 0), (fun _ => 0)) := (Finset.mem_erase.mp hde).1
        dsimp only [fiberWeight]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        exfalso
        have hkey := (Finset.mem_filter.mp hτ).2
        have hsum0 : ∑ i : Fin l, lightOut 300 σ τ i = 0 := (Prod.mk.inj (Prod.mk.inj hkey).1).2
        have hsum_in0 : ∑ j : Fin l, lightIn 300 σ τ j = 0 := by
          rw [← v3TwoLayerNear_sum_lightOut_eq_lightIn]; exact hsum0
        have hd0 : de.1 = fun _ => 0 := by
          have h1 : lightOut 300 σ τ = de.1 := (Prod.mk.inj (Prod.mk.inj hkey).2).1
          ext i; rw [← h1]
          exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
        have he0 : de.2 = fun _ => 0 := by
          have h2 : lightIn 300 σ τ = de.2 := (Prod.mk.inj (Prod.mk.inj hkey).2).2
          ext j; rw [← h2]
          exact Finset.sum_eq_zero_iff.mp hsum_in0 j (Finset.mem_univ j)
        exact hne (Prod.ext hd0 he0)
      rw [hrest, add_zero]
      -- Bound `fiberWeight H 0 0 0 ≤ hFactor H`:
      dsimp only [fiberWeight]
      set F0 := GoodTau.filter (fun τ => keyOf τ = ((H, 0), ((fun _ => 0), (fun _ => 0))))
      have hE_ge : ∀ τ ∈ F0,
          (3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
            ≤ qU * ((monoEdges τ \ monoEdges σ).card : ℝ) := by
        intro τ hτ
        have hτG := (Finset.mem_filter.mp hτ).1
        have hkey := (Finset.mem_filter.mp hτ).2
        have hHτ : medMat 300 σ τ = H := (Prod.mk.inj (Prod.mk.inj hkey).1).1
        have heτ : lightIn 300 σ τ = fun _ => 0 := (Prod.mk.inj (Prod.mk.inj hkey).2).2
        obtain ⟨hopt, hτ_bd, _, _⟩ := (Finset.mem_filter.mp hτG).2
        rw [v3TwoLayerNear_card_monoEdges_sdiff_eq_sum]
        have hcol_ge : ∀ j : Fin l,
            (161 / 1000 : ℝ) * s' * (matColSum H j : ℝ)
              ≤ (((colorClassFinset τ j).card.choose 2 : ℝ)
                  - ∑ i : Fin l, ((overlapMatrix σ τ i j).choose 2 : ℝ)) := by
          intro j
          have h1 := v3TwoLayerNear_col_energy_ge (a := A₀) σ τ hopt.2 hσ_hi (fun j' => (hτ_bd j').2) j
          rw [hHτ, heτ] at h1
          simp only [Nat.cast_zero, mul_zero, zero_add] at h1
          have hvj : (99 / 100 : ℝ) * s' ≤ ((colorClassFinset τ j).card : ℝ) := (hτ_bd j).1
          have hcoeff : (161 / 1000 : ℝ) * s' ≤ ((colorClassFinset τ j).card : ℝ) / 2 - (A₀ : ℝ) / 3 := by
            linarith only [hvj, hA₀_hi, hs'_pos]
          have hcj_nn : (0 : ℝ) ≤ (matColSum H j : ℝ) := Nat.cast_nonneg _
          exact (mul_le_mul_of_nonneg_right hcoeff hcj_nn).trans h1
        have hsum_ge : (161 / 1000 : ℝ) * s' * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
            ≤ ∑ j : Fin l, (((colorClassFinset τ j).card.choose 2 : ℝ)
                - ∑ i : Fin l, ((overlapMatrix σ τ i j).choose 2 : ℝ)) := by
          calc
            (161 / 1000 : ℝ) * s' * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
                = ∑ j : Fin l, (161 / 1000 : ℝ) * s' * (matColSum H j : ℝ) := by
                  rw [← Finset.mul_sum]; congr 1
                  unfold matColSum; rw [Finset.sum_comm]; simp_rw [Nat.cast_sum]
            _ ≤ _ := Finset.sum_le_sum fun j _ => hcol_ge j
        have hqmul := mul_le_mul_of_nonneg_left hsum_ge hqU_pos.le
        have hqs : (3 / 100 : ℝ) * Real.log (l : ℝ) ≤ qU * ((161 / 1000 : ℝ) * s') := by
          have hqlo : 2 * Real.log (l : ℝ) - 1 / 100 ≤ qU * s' := hqU_s'_lo
          nlinarith only [hqlo, hlogl]
        have hBnn : (0 : ℝ) ≤ ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ) := Nat.cast_nonneg _
        calc
          (3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
              ≤ (qU * ((161 / 1000 : ℝ) * s')) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hqs hBnn
          _ = qU * ((161 / 1000 : ℝ) * s' * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)) := by ring
          _ ≤ _ := hqmul
      have hcard0 : (F0.card : ℝ) ≤ ∏ i : Fin l, ∏ j : Fin l, ((u i).choose (H i j) : ℝ) := by
        have hsub : F0 ⊆ Finset.univ.filter (fun τ => medMat 300 σ τ = H ∧ lightOut 300 σ τ = (fun _ => 0) ∧ lightIn 300 σ τ = (fun _ => 0)) := by
          intro τ hτ
          have hkey := (Finset.mem_filter.mp hτ).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj (Prod.mk.inj hkey).1).1,
            (Prod.mk.inj (Prod.mk.inj hkey).2).1,
            (Prod.mk.inj (Prod.mk.inj hkey).2).2⟩
        have hcc := card_coloring_of_Hde_le (n := v) (k := l) (r₁ := 300) (M := 0) (by omega) σ H
          (fun _ => 0) (fun _ => 0) (by simp) (by simp)
        simp only [Nat.factorial_zero, Finset.prod_const_one, mul_one, Nat.choose_zero_right] at hcc
        have hle : F0.card ≤ ∏ i : Fin l, ∏ j : Fin l, (u i).choose (H i j) :=
          (Finset.card_le_card hsub).trans hcc
        exact_mod_cast hle
      have hexp_H : Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
          = ∏ i : Fin l, ∏ j : Fin l, Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (H i j : ℝ)) := by
        simp_rw [← Real.exp_sum, ← Finset.mul_sum, Nat.cast_sum]
      calc
        ∑ τ ∈ F0, Real.exp (-qU * ((monoEdges τ \ monoEdges σ).card : ℝ))
            ≤ ∑ _τ ∈ F0, Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun τ hτ => Real.exp_le_exp.mpr (by linarith [hE_ge τ hτ])
        _ = (F0.card : ℝ) * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (∏ i : Fin l, ∏ j : Fin l, ((u i).choose (H i j) : ℝ))
              * (∏ i : Fin l, ∏ j : Fin l, Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (H i j : ℝ))) := by
              rw [← hexp_H]; exact mul_le_mul_of_nonneg_right hcard0 (Real.exp_pos _).le
        _ = hFactor H := by
              dsimp only [hFactor]; simp_rw [← Finset.prod_mul_distrib]
    -- Part B: For each `M₀ ∈ validM0.erase 0` (`1 ≤ M₀` and `M₀ ≤ δ * v`), bound
    -- `∑ de ∈ validDE, fiberWeight H M₀ de.1 de.2 ≤ hFactor H * 4 * exp(40 * s') * (M₀! / (10 M₀)^M₀) * exp(1.05 * M₀)`!
    have hM0_pos : ∀ M₀ ∈ validM0.erase 0,
        ∑ de ∈ validDE, fiberWeight H M₀ de.1 de.2
          ≤ hFactor H * (4 * Real.exp (40 * s'))
              * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀) * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))) := by
      intro M₀ hM₀
      have hM0_ne : M₀ ≠ 0 := (Finset.mem_erase.mp hM₀).1
      have hM0_ge1 : 1 ≤ M₀ := Nat.pos_of_ne_zero hM0_ne
      have hM0_le_δv : (M₀ : ℝ) ≤ δ * (v : ℝ) := (Finset.mem_filter.mp (Finset.mem_erase.mp hM₀).2).2
      have hM0_posR : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM0_ge1
      set z : ℝ := (M₀ : ℝ) / (v : ℝ)
      have hz_pos : 0 < z := div_pos hM0_posR hv_pos
      have hz_le_δ : z ≤ δ := (div_le_iff₀ hv_pos).mpr hM0_le_δv
      have hlog_inv_z : 100 ≤ Real.log (1 / z) := by
        have h1 : Real.exp 100 ≤ 1 / z := by
          rw [le_div_iff₀ hz_pos]
          have h2 : δ * Real.exp 100 = 1 := by dsimp only [δ]; rw [← Real.exp_add]; simp
          nlinarith only [hz_le_δ, h2, Real.exp_pos (100 : ℝ)]
        have h2 := Real.log_le_log (Real.exp_pos 100) h1
        rwa [Real.log_exp] at h2
      have h10M0 : (10 * (M₀ : ℝ)) ^ M₀ = (10 * (l : ℝ) * s') ^ M₀ * z ^ M₀ := by
        rw [← mul_pow]; congr 1
        dsimp only [z]; rw [hv_eq]; field_simp [hl_pos.ne', hs'_pos.ne']
      -- Classify columns of `(d, e)` into `J` (exceptional large), `Lne` (non-exceptional large), and `S` (small):
      let isExc : (Fin l → ℕ) → (Fin l → ℕ) → Fin l → Prop := fun _ e j =>
        (95 / 100 : ℝ) * s' < (e j : ℝ) + (matColSum H j : ℝ) ∧
        (matColSum H j : ℝ) < (1 / 100 : ℝ) * s' ∧
        (matRowSum H j : ℝ) < (1 / 100 : ℝ) * s'
      let isLarge : (Fin l → ℕ) → (Fin l → ℕ) → Fin l → Prop := fun _ e j =>
        (1 / 10 : ℝ) * s' < (e j : ℝ) + (matColSum H j : ℝ)
      let Jof : (Fin l → ℕ) → (Fin l → ℕ) → Finset (Fin l) :=
        fun d e => Finset.univ.filter (isExc d e)
      let LneOf : (Fin l → ℕ) → (Fin l → ℕ) → Finset (Fin l) :=
        fun d e => Finset.univ.filter (fun j => isLarge d e j ∧ ¬ isExc d e j)
      -- Keep only `(d, e) ∈ validDE` whose fiber is nonempty!
      let activeDE : Finset ((Fin l → ℕ) × (Fin l → ℕ)) :=
        validDE.filter fun de => (GoodTau.filter (fun τ => keyOf τ = ((H, M₀), de))).Nonempty
      have hsum_active : ∑ de ∈ validDE, fiberWeight H M₀ de.1 de.2
          = ∑ de ∈ activeDE, fiberWeight H M₀ de.1 de.2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun de _ hna => ?_
        have hempty : GoodTau.filter (fun τ => keyOf τ = ((H, M₀), de)) = ∅ := by
          by_contra hne
          exact hna (Finset.mem_filter.mpr ⟨‹_›, Finset.ne_empty_iff_nonempty.mp hne⟩)
        dsimp only [fiberWeight]; rw [hempty, Finset.sum_empty]
      rw [hsum_active]
      -- Step B1: Pointwise bound on `fiberWeight H M₀ d e` for every `(d, e) ∈ activeDE`!
      -- Define the per-column small bound `smallTerm j d_j e_j` and large/exc constants:
      let B0 : Fin l → ℝ := fun j =>
        20 * (s' / (l : ℝ)) * Real.exp (qU * |(s' - (u j : ℝ))|)
      let ε_l : ℝ := Real.exp (-(8 / 10 : ℝ) * Real.log (l : ℝ))
      have hεl_le : ε_l ≤ 1 / 1000 := by
        dsimp only [ε_l]
        have h1 : Real.exp (-(8 / 10 : ℝ) * Real.log (l : ℝ)) ≤ Real.exp (-10) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-10 : ℝ) ≤ 1 / 1000 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 10) (by norm_num)]
          have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 7
          norm_num [Finset.sum_range_succ, Nat.factorial] at h3; linarith
        linarith
      let smallColBound : Fin l → ℕ → ℕ → ℝ := fun j dj ej =>
        if dj = 0 ∧ matRowSum H j = 0 then
          (B0 j) ^ ej / (ej.factorial : ℝ)
        else
          ((u j - matRowSum H j).choose dj : ℝ) * z ^ dj * (ε_l ^ ej / (ej.factorial : ℝ))
      let α_Lne : ℝ := Real.exp (-(1 / 4000 : ℝ) * Real.log (l : ℝ) * s')
      let excFactor : ℕ → ℝ := fun rJ =>
        if rJ = 0 then 1
        else Real.exp ((5 * (rJ : ℝ) * s')
            - (9 / 10 : ℝ) * (rJ : ℝ) * s' * Real.log (1 / z)
            + (1 / 20 : ℝ) * (rJ : ℝ) * s' * Real.log (2 * (l : ℝ) / (rJ : ℝ)))
      have hpt_de : ∀ de ∈ activeDE,
          fiberWeight H M₀ de.1 de.2
            ≤ hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                * Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                * excFactor (Jof de.1 de.2).card
                * (α_Lne ^ (LneOf de.1 de.2).card)
                * (∏ j ∈ Finset.univ \ (Jof de.1 de.2 ∪ LneOf de.1 de.2), smallColBound j (de.1 j) (de.2 j)) := by
        intro de hde
        obtain ⟨τ₀, hτ₀⟩ := (Finset.mem_filter.mp hde).2
        have hτ₀G := (Finset.mem_filter.mp hτ₀).1
        have hkey₀ := (Finset.mem_filter.mp hτ₀).2
        have hH₀ : medMat 300 σ τ₀ = H := (Prod.mk.inj (Prod.mk.inj hkey₀).1).1
        have hd₀ : lightOut 300 σ τ₀ = de.1 := (Prod.mk.inj (Prod.mk.inj hkey₀).2).1
        have he₀ : lightIn 300 σ τ₀ = de.2 := (Prod.mk.inj (Prod.mk.inj hkey₀).2).2
        have hsum_d : ∑ i : Fin l, de.1 i = M₀ := by rw [← hd₀]; exact (Prod.mk.inj (Prod.mk.inj hkey₀).1).2
        have hsum_e : ∑ j : Fin l, de.2 j = M₀ := by
          rw [← he₀, ← v3TwoLayerNear_sum_lightOut_eq_lightIn, hd₀]; exact hsum_d
        obtain ⟨hopt₀, hτ₀_bd, hτ₀_mom, hτ₀_dev⟩ := (Finset.mem_filter.mp hτ₀G).2
        -- Every `τ` in the fiber has the EXACT SAME `v_j = (colorClassFinset τ j).card` as `τ₀`!
        let vj : Fin l → ℕ := fun j => (colorClassFinset τ₀ j).card
        have hvj_eq : ∀ τ ∈ GoodTau.filter (fun τ => keyOf τ = ((H, M₀), de)), ∀ j : Fin l,
            (colorClassFinset τ j).card = vj j := by
          intro τ hτ j
          have hk := (Finset.mem_filter.mp hτ).2
          have h1 := v3TwoLayerNear_col_size_identity (r₁ := 300) σ τ j
          have h2 := v3TwoLayerNear_col_size_identity (r₁ := 300) σ τ₀ j
          rw [(Prod.mk.inj (Prod.mk.inj hk).1).1, (Prod.mk.inj (Prod.mk.inj hk).2).1,
            (Prod.mk.inj (Prod.mk.inj hk).2).2] at h1
          rw [hH₀, hd₀, he₀] at h2
          dsimp only [vj]; omega
        -- Lower bound `qU * E_new` uniformly over `τ` in the fiber:
        have hE_unif : ∀ τ ∈ GoodTau.filter (fun τ => keyOf τ = ((H, M₀), de)),
            (3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
              + (1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
              + ∑ j : Fin l,
                  (qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                    + (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))
              ≤ qU * ((monoEdges τ \ monoEdges σ).card : ℝ) := by
          intro τ hτ
          have hτG := (Finset.mem_filter.mp hτ).1
          have hk := (Finset.mem_filter.mp hτ).2
          obtain ⟨hopt, hτ_bd, _, _⟩ := (Finset.mem_filter.mp hτG).2
          rw [v3TwoLayerNear_card_monoEdges_sdiff_eq_sum, Finset.mul_sum]
          have hB_eq : ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ) = ∑ j : Fin l, (matColSum H j : ℝ) := by
            unfold matColSum; rw [Finset.sum_comm]; simp_rw [Nat.cast_sum]
          have hB_row : ∑ j : Fin l, (matRowSum H j : ℝ) = ∑ j : Fin l, (matColSum H j : ℝ) := by
            unfold matRowSum matColSum; simp_rw [Nat.cast_sum]; exact Finset.sum_comm
          have hcol : ∀ j : Fin l,
              qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                + (32 / 100 : ℝ) * Real.log (l : ℝ) * (matColSum H j : ℝ)
                ≤ qU * (((colorClassFinset τ j).card.choose 2 : ℝ)
                    - ∑ i : Fin l, ((overlapMatrix σ τ i j).choose 2 : ℝ)) := by
            intro j
            have h1 := v3TwoLayerNear_col_energy_ge (a := A₀) σ τ hopt.2 hσ_hi (fun j' => (hτ_bd j').2) j
            rw [(Prod.mk.inj (Prod.mk.inj hk).1).1, (Prod.mk.inj (Prod.mk.inj hk).2).2, hvj_eq τ hτ j] at h1
            have hmul := mul_le_mul_of_nonneg_left h1 hqU_pos.le
            have hvj_lo : (99 / 100 : ℝ) * s' ≤ (vj j : ℝ) := (hτ₀_bd j).1
            have hcoeff : (161 / 1000 : ℝ) * s' ≤ (vj j : ℝ) / 2 - (A₀ : ℝ) / 3 := by
              linarith only [hvj_lo, hA₀_hi, hs'_pos]
            have hqs : (32 / 100 : ℝ) * Real.log (l : ℝ) ≤ qU * ((161 / 1000 : ℝ) * s') := by
              have hqlo : 2 * Real.log (l : ℝ) - 1 / 100 ≤ qU * s' := hqU_s'_lo
              nlinarith only [hqlo, hlogl]
            have hcj_nn : (0 : ℝ) ≤ (matColSum H j : ℝ) := Nat.cast_nonneg _
            have h2 : (32 / 100 : ℝ) * Real.log (l : ℝ) * (matColSum H j : ℝ)
                ≤ qU * (((vj j : ℝ) / 2 - (A₀ : ℝ) / 3) * (matColSum H j : ℝ)) := by
              have ha := mul_le_mul_of_nonneg_right hqs hcj_nn
              have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff hcj_nn) hqU_pos.le
              have hassoc : (qU * ((161 / 1000 : ℝ) * s')) * (matColSum H j : ℝ)
                  = qU * (((161 / 1000 : ℝ) * s') * (matColSum H j : ℝ)) := by ring
              linarith only [ha, hb, hassoc]
            rw [mul_add] at hmul; rw [hvj_eq τ hτ j]; linarith only [hmul, h2]
          have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcol j
          rw [Finset.sum_add_distrib] at hsum
          have halg :
              (3 / 100 : ℝ) * Real.log (l : ℝ) * (∑ j : Fin l, (matColSum H j : ℝ))
                + (1 / 100 : ℝ) * Real.log (l : ℝ) * (∑ j : Fin l, (matColSum H j : ℝ))
                + ∑ j : Fin l, (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))
              = ∑ j : Fin l, (32 / 100 : ℝ) * Real.log (l : ℝ) * (matColSum H j : ℝ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hB_row]
            ring
          rw [hB_eq, Finset.sum_add_distrib]
          linarith only [hsum, halg]
        -- Fiber cardinality bound from `card_coloring_of_Hde_le`:
        have hcard_de :
            ((GoodTau.filter (fun τ => keyOf τ = ((H, M₀), de))).card : ℝ)
              ≤ (∏ i : Fin l, ∏ j : Fin l, ((u i).choose (H i j) : ℝ))
                  * (∏ i : Fin l, (((u i - matRowSum H i).choose (de.1 i)) : ℝ))
                  * (M₀.factorial : ℝ) / (∏ j : Fin l, ((de.2 j).factorial : ℝ)) := by
          have hsub : GoodTau.filter (fun τ => keyOf τ = ((H, M₀), de))
              ⊆ Finset.univ.filter (fun τ => medMat 300 σ τ = H ∧ lightOut 300 σ τ = de.1 ∧ lightIn 300 σ τ = de.2) := by
            intro τ hτ
            have hk := (Finset.mem_filter.mp hτ).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj (Prod.mk.inj hk).1).1,
              (Prod.mk.inj (Prod.mk.inj hk).2).1,
              (Prod.mk.inj (Prod.mk.inj hk).2).2⟩
          have hcc := card_coloring_of_Hde_le (n := v) (k := l) (r₁ := 300) (M := M₀) (by omega) σ H
            de.1 de.2 hsum_d hsum_e
          have hle_nat : (GoodTau.filter (fun τ => keyOf τ = ((H, M₀), de))).card * (∏ j : Fin l, (de.2 j).factorial)
              ≤ (∏ i : Fin l, ∏ j : Fin l, (u i).choose (H i j))
                  * (∏ i : Fin l, (u i - matRowSum H i).choose (de.1 i)) * M₀.factorial :=
            (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans hcc
          have hle_R : ((GoodTau.filter (fun τ => keyOf τ = ((H, M₀), de))).card : ℝ)
              * (∏ j : Fin l, ((de.2 j).factorial : ℝ))
              ≤ (∏ i : Fin l, ∏ j : Fin l, ((u i).choose (H i j) : ℝ))
                  * (∏ i : Fin l, (((u i - matRowSum H i).choose (de.1 i)) : ℝ)) * (M₀.factorial : ℝ) := by
            exact_mod_cast hle_nat
          have hfac_pos : (0 : ℝ) < ∏ j : Fin l, ((de.2 j).factorial : ℝ) :=
            Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
          exact (le_div_iff₀ hfac_pos).mpr hle_R
        -- Multiply and divide by `(10 M₀)^M₀ = (∏_j z^(d j)) * (∏_j (10 l s')^(e j))`:
        let Wcol : Fin l → ℝ := fun j =>
          (((u j - matRowSum H j).choose (de.1 j)) : ℝ) * z ^ (de.1 j)
            * ((10 * (l : ℝ) * s') ^ (de.2 j) / ((de.2 j).factorial : ℝ))
            * Real.exp (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))
        have hWcol_nn : ∀ j : Fin l, 0 ≤ Wcol j := fun j => by dsimp only [Wcol]; positivity
        have hfw_le_prod :
            fiberWeight H M₀ de.1 de.2
              ≤ hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                  * Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                  * (∏ j : Fin l, Wcol j) := by
          have hexp_H :
              Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                = ∏ i : Fin l, ∏ j : Fin l, Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * (H i j : ℝ)) := by
            simp_rw [← Real.exp_sum, ← Finset.mul_sum, Nat.cast_sum]
          have hz_prod : ∏ j : Fin l, z ^ (de.1 j) = z ^ M₀ := by
            rw [Finset.prod_pow_eq_pow_sum, hsum_d]
          have h10_prod : ∏ j : Fin l, (10 * (l : ℝ) * s') ^ (de.2 j) = (10 * (l : ℝ) * s') ^ M₀ := by
            rw [Finset.prod_pow_eq_pow_sum, hsum_e]
          have hprod_W :
              ∏ j : Fin l, Wcol j
                = (∏ j : Fin l, (((u j - matRowSum H j).choose (de.1 j)) : ℝ))
                    * z ^ M₀ * ((10 * (l : ℝ) * s') ^ M₀ / (∏ j : Fin l, ((de.2 j).factorial : ℝ)))
                    * Real.exp (- ∑ j : Fin l,
                        (qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                          + (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))) := by
            dsimp only [Wcol]
            simp_rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, ← Real.exp_sum,
              hz_prod, h10_prod]
            have hneg : ∑ j : Fin l,
                (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                  - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))
                = - ∑ j : Fin l,
                    (qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                      + (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
            rw [hneg]
          have h10M0_pos : (0 : ℝ) < (10 * (M₀ : ℝ)) ^ M₀ := by positivity
          calc
            fiberWeight H M₀ de.1 de.2
                ≤ ((GoodTau.filter (fun τ => keyOf τ = ((H, M₀), de))).card : ℝ)
                    * Real.exp (-((3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
                        + (1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
                        + ∑ j : Fin l,
                            (qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                              + (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))))) := by
                  dsimp only [fiberWeight]
                  set boundExp : ℝ := (3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
                      + (1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
                      + ∑ j : Fin l,
                          (qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                            + (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))
                  calc
                    ∑ τ ∈ GoodTau.filter (fun τ => keyOf τ = ((H, M₀), de)),
                        Real.exp (-qU * ((monoEdges τ \ monoEdges σ).card : ℝ))
                        ≤ ∑ _τ ∈ GoodTau.filter (fun τ => keyOf τ = ((H, M₀), de)), Real.exp (-boundExp) :=
                          Finset.sum_le_sum fun τ hτ => Real.exp_le_exp.mpr (by have h := hE_unif τ hτ; linarith only [h])
                    _ = ((GoodTau.filter (fun τ => keyOf τ = ((H, M₀), de))).card : ℝ) * Real.exp (-boundExp) := by
                          rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((∏ i : Fin l, ∏ j : Fin l, ((u i).choose (H i j) : ℝ))
                    * (∏ i : Fin l, (((u i - matRowSum H i).choose (de.1 i)) : ℝ))
                    * (M₀.factorial : ℝ) / (∏ j : Fin l, ((de.2 j).factorial : ℝ)))
                  * Real.exp (-((3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
                      + (1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
                      + ∑ j : Fin l,
                          (qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                            + (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))))) :=
                  mul_le_mul_of_nonneg_right hcard_de (Real.exp_pos _).le
            _ = hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                  * Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                  * (∏ j : Fin l, Wcol j) := by
                  rw [hprod_W, h10M0]
                  have hfac_H : hFactor H
                      = (∏ i : Fin l, ∏ j : Fin l, ((u i).choose (H i j) : ℝ))
                          * Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)) := by
                    rw [hexp_H]; dsimp only [hFactor]; simp_rw [← Finset.prod_mul_distrib]
                  rw [hfac_H]
                  have hexp_split :
                      Real.exp (-((3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
                          + (1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)
                          + ∑ j : Fin l,
                              (qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                                + (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))))
                        = Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                            * Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                            * Real.exp (- ∑ j : Fin l,
                                (qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                                  + (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                  rw [hexp_split]
                  have hzM_ne : z ^ M₀ ≠ 0 := (pow_pos hz_pos M₀).ne'
                  have h10_ne : (10 * (l : ℝ) * s') ^ M₀ ≠ 0 := (by positivity : (0 : ℝ) < (10 * (l : ℝ) * s') ^ M₀).ne'
                  have hfac_ne : (∏ j : Fin l, ((de.2 j).factorial : ℝ)) ≠ 0 :=
                    (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
                  set E_H := Real.exp (-(3 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                  set E_1 := Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                  set E_S := Real.exp (- ∑ j : Fin l,
                      (qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                        + (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))))
                  field_simp [hzM_ne, h10_ne, hfac_ne]
        -- Partition `Finset.univ` into `J`, `Lne`, and `S = univ \ (J ∪ Lne)`:
        set J := Jof de.1 de.2
        set Lne := LneOf de.1 de.2
        set S := Finset.univ \ (J ∪ Lne)
        have hdisj_JL : Disjoint J Lne := Finset.disjoint_left.mpr fun j hj1 hj2 =>
          (Finset.mem_filter.mp hj2).2.2 (Finset.mem_filter.mp hj1).2
        have hprod_split : ∏ j : Fin l, Wcol j
            = (∏ j ∈ J, Wcol j) * (∏ j ∈ Lne, Wcol j) * (∏ j ∈ S, Wcol j) := by
          have h1 : ∏ j : Fin l, Wcol j = (∏ j ∈ J ∪ Lne, Wcol j) * (∏ j ∈ S, Wcol j) := by
            rw [← Finset.prod_union (Finset.disjoint_sdiff)]
            congr 1; ext j; simp
          rw [h1, Finset.prod_union hdisj_JL]
        -- Bound 1: Small columns (`j ∈ S`): `Wcol j ≤ smallColBound j (de.1 j) (de.2 j)`:
        have hS_bound : ∀ j ∈ S, Wcol j ≤ smallColBound j (de.1 j) (de.2 j) := by
          intro j hj
          have hnotL : ¬ isLarge de.1 de.2 j := by
            intro hL
            have hmem : j ∈ J ∪ Lne := by
              by_cases hE : isExc de.1 de.2 j
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hE⟩)
            exact (Finset.mem_sdiff.mp hj).2 hmem
          have hsmall : (de.2 j : ℝ) + (matColSum H j : ℝ) ≤ (1 / 10 : ℝ) * s' := not_lt.mp hnotL
          have hch_neg : Real.exp (-(14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))) ≤ 1 := by
            have hc_nn : (0 : ℝ) ≤ (matColSum H j : ℝ) := Nat.cast_nonneg _
            have hr_nn : (0 : ℝ) ≤ (matRowSum H j : ℝ) := Nat.cast_nonneg _
            exact Real.exp_le_one_iff.mpr (by nlinarith only [hc_nn, hr_nn, hlogl_pos])
          dsimp only [smallColBound, Wcol]
          split_ifs with hdh0
          · -- `d_j = 0 ∧ h_j = 0` ⇒ `v_j = u_j + c_j + e_j` ⇒ `v_j - (e_j + c_j)/2 - 150 ≥ u_j - 150`:
            have hvj_ge : (u j : ℝ) - 150 ≤ (vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150 := by
              have hid := v3TwoLayerNear_col_size_identity (r₁ := 300) σ τ₀ j
              rw [hH₀, hd₀, he₀, hdh0.1, hdh0.2] at hid
              have hcast : (vj j : ℝ) = (u j : ℝ) + (matColSum H j : ℝ) + (de.2 j : ℝ) := by
                dsimp only [vj]; exact_mod_cast hid
              have hc_nn : (0 : ℝ) ≤ (matColSum H j : ℝ) := Nat.cast_nonneg _
              have he_nn : (0 : ℝ) ≤ (de.2 j : ℝ) := Nat.cast_nonneg _
              linarith only [hcast, hc_nn, he_nn]
            have hbase_le : 10 * (l : ℝ) * s' * Real.exp (-qU * ((u j : ℝ) - 150)) ≤ B0 j := by
              have hl_exp : (l : ℝ) = Real.exp (Real.log (l : ℝ)) := (Real.exp_log hl_pos).symm
              have hB0_rew : B0 j = 20 * s' * Real.exp (-Real.log (l : ℝ) + qU * |(s' - (u j : ℝ))|) := by
                dsimp only [B0]
                rw [Real.exp_add, Real.exp_neg, Real.exp_log hl_pos]
                ring
              rw [hB0_rew]
              have h10_20 : 10 * (l : ℝ) * s' * Real.exp (-qU * ((u j : ℝ) - 150))
                  = 10 * s' * Real.exp (Real.log (l : ℝ) - qU * (u j : ℝ) + 150 * qU) := by
                conv_lhs => rw [hl_exp]
                rw [show 10 * Real.exp (Real.log (l : ℝ)) * s' * Real.exp (-qU * ((u j : ℝ) - 150))
                    = 10 * s' * (Real.exp (Real.log (l : ℝ)) * Real.exp (-qU * ((u j : ℝ) - 150))) by ring,
                  ← Real.exp_add]
                congr 2; ring
              rw [h10_20]
              have hexp_150 : Real.exp (150 * qU + 1 / 100) ≤ 2 := by
                have hle : 150 * qU + 1 / 100 ≤ 1 / 2 := by linarith
                have h := exp_le_one_add_add_sq (by linarith : 0 ≤ 150 * qU + 1 / 100) (by linarith)
                nlinarith
              have hexp_le : Real.exp (Real.log (l : ℝ) - qU * (u j : ℝ) + 150 * qU)
                  ≤ Real.exp (150 * qU + 1 / 100) * Real.exp (-Real.log (l : ℝ) + qU * |s' - (u j : ℝ)|) := by
                rw [← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                have habs : s' - (u j : ℝ) ≤ |s' - (u j : ℝ)| := le_abs_self _
                have hmul := mul_le_mul_of_nonneg_left habs hqU_pos.le
                linarith only [hqU_s'_lo, hmul]
              have h2 := mul_le_mul_of_nonneg_left
                (hexp_le.trans (mul_le_mul_of_nonneg_right hexp_150 (Real.exp_pos _).le))
                (by positivity : 0 ≤ 10 * s')
              linarith only [h2]
            rw [hdh0.1, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]
            have hexp_split :
                Real.exp (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                    - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))
                  ≤ (Real.exp (-qU * ((u j : ℝ) - 150))) ^ (de.2 j) := by
              rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_natCast_mul]
              calc
                Real.exp (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ)))
                    * Real.exp (-((14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))))
                    ≤ Real.exp (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))) * 1 := by
                      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                      simpa [neg_mul] using hch_neg
                _ = Real.exp (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))) := mul_one _
                _ ≤ Real.exp ((de.2 j : ℝ) * (-qU * ((u j : ℝ) - 150))) := by
                      refine Real.exp_le_exp.mpr ?_
                      have := mul_le_mul_of_nonneg_right hvj_ge (Nat.cast_nonneg (α := ℝ) (de.2 j))
                      nlinarith only [this, hqU_pos]
            calc
              (10 * (l : ℝ) * s') ^ (de.2 j) / ((de.2 j).factorial : ℝ)
                  * Real.exp (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                      - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))
                  ≤ (10 * (l : ℝ) * s') ^ (de.2 j) / ((de.2 j).factorial : ℝ)
                      * (Real.exp (-qU * ((u j : ℝ) - 150))) ^ (de.2 j) :=
                    mul_le_mul_of_nonneg_left hexp_split (by positivity)
              _ = (10 * (l : ℝ) * s' * Real.exp (-qU * ((u j : ℝ) - 150))) ^ (de.2 j) / ((de.2 j).factorial : ℝ) := by
                    rw [mul_pow]; ring
              _ ≤ (B0 j) ^ (de.2 j) / ((de.2 j).factorial : ℝ) :=
                    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase_le _) (by positivity)
          · -- `d_j + h_j ≥ 1`: `v_j - (e_j + c_j)/2 - 150 ≥ 0.925 * s'` ⇒ bracket `≤ ε_l`:
            have hvj_ge : (925 / 1000 : ℝ) * s' ≤ (vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150 := by
              have hvj_lo : (99 / 100 : ℝ) * s' ≤ (vj j : ℝ) := (hτ₀_bd j).1
              linarith only [hvj_lo, hsmall, hs'_lo]
            have hbase_le : 10 * (l : ℝ) * s' * Real.exp (-qU * ((925 / 1000 : ℝ) * s')) ≤ ε_l := by
              have h10s : 10 * s' ≤ (l : ℝ) ^ (2 / 100 : ℝ) := by
                have h99 : (99 / 100 : ℝ) * s' ≤ (u j : ℝ) := hσ_lo j
                have h20 : (20 : ℝ) ≤ (l : ℝ) ^ (1 / 100 : ℝ) := by
                  rw [Real.rpow_def_of_pos hl_pos]
                  have := Real.add_one_le_exp (Real.log (l : ℝ) * (1 / 100 : ℝ)); linarith
                have hA₀_nn : (0 : ℝ) ≤ (A₀ : ℝ) := Nat.cast_nonneg _
                have hmul := mul_le_mul h20 hA₀_l hA₀_nn (by positivity)
                rw [← Real.rpow_add hl_pos] at hmul
                have h10_20 : 10 * s' ≤ 20 * (A₀ : ℝ) := by
                  have hhi : (u j : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hσ_hi j
                  linarith only [h99, hhi, hs'_pos]
                linarith only [h10_20, hmul, (show (1 / 100 : ℝ) + 1 / 100 = 2 / 100 by norm_num)]
              have hl_exp : (l : ℝ) = Real.exp (Real.log (l : ℝ)) := (Real.exp_log hl_pos).symm
              have h200 : (l : ℝ) ^ (2 / 100 : ℝ) = Real.exp ((2 / 100 : ℝ) * Real.log (l : ℝ)) := by
                rw [Real.rpow_def_of_pos hl_pos]; ring_nf
              calc
                10 * (l : ℝ) * s' * Real.exp (-qU * ((925 / 1000 : ℝ) * s'))
                    = (10 * s') * (l : ℝ) * Real.exp (-qU * ((925 / 1000 : ℝ) * s')) := by ring
                _ ≤ (l : ℝ) ^ (2 / 100 : ℝ) * (l : ℝ) * Real.exp (-qU * ((925 / 1000 : ℝ) * s')) := by
                      gcongr
                _ = Real.exp ((102 / 100 : ℝ) * Real.log (l : ℝ) - (925 / 1000 : ℝ) * (qU * s')) := by
                      rw [h200]
                      have hmul_l : Real.exp ((2 / 100 : ℝ) * Real.log (l : ℝ)) * (l : ℝ)
                          = Real.exp ((102 / 100 : ℝ) * Real.log (l : ℝ)) := by
                        conv_lhs => arg 2; rw [hl_exp]
                        rw [← Real.exp_add]; congr 1; ring
                      rw [hmul_l, ← Real.exp_add]; congr 1; ring
                _ ≤ ε_l := by
                      dsimp only [ε_l]
                      refine Real.exp_le_exp.mpr ?_
                      have hqlo : 2 * Real.log (l : ℝ) - 1 / 100 ≤ qU * s' := hqU_s'_lo
                      nlinarith only [hqlo, hlogl]
            have hexp_split :
                Real.exp (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                    - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))
                  ≤ (Real.exp (-qU * ((925 / 1000 : ℝ) * s'))) ^ (de.2 j) := by
              rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_natCast_mul]
              calc
                Real.exp (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ)))
                    * Real.exp (-((14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))))
                    ≤ Real.exp (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))) * 1 := by
                      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                      simpa [neg_mul] using hch_neg
                _ = Real.exp (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))) := mul_one _
                _ ≤ Real.exp ((de.2 j : ℝ) * (-qU * ((925 / 1000 : ℝ) * s'))) := by
                      refine Real.exp_le_exp.mpr ?_
                      have := mul_le_mul_of_nonneg_right hvj_ge (Nat.cast_nonneg (α := ℝ) (de.2 j))
                      nlinarith only [this, hqU_pos]
            calc
              (((u j - matRowSum H j).choose (de.1 j)) : ℝ) * z ^ (de.1 j)
                  * ((10 * (l : ℝ) * s') ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                  * Real.exp (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                      - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))
                  ≤ (((u j - matRowSum H j).choose (de.1 j)) : ℝ) * z ^ (de.1 j)
                      * (((10 * (l : ℝ) * s') ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                          * (Real.exp (-qU * ((925 / 1000 : ℝ) * s'))) ^ (de.2 j)) := by
                    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split (by positivity)) (by positivity)
              _ = (((u j - matRowSum H j).choose (de.1 j)) : ℝ) * z ^ (de.1 j)
                    * ((10 * (l : ℝ) * s' * Real.exp (-qU * ((925 / 1000 : ℝ) * s'))) ^ (de.2 j) / ((de.2 j).factorial : ℝ)) := by
                    rw [mul_pow]; ring
              _ ≤ (((u j - matRowSum H j).choose (de.1 j)) : ℝ) * z ^ (de.1 j) * (ε_l ^ (de.2 j) / ((de.2 j).factorial : ℝ)) :=
                    mul_le_mul_of_nonneg_left
                      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase_le _) (by positivity)) (by positivity)
        -- Bound 2: Non-exceptional large columns (`j ∈ Lne`): `Wcol j ≤ α_Lne`:
        have hLne_bound : ∀ j ∈ Lne, Wcol j ≤ α_Lne := by
          intro j hj
          have hL : isLarge de.1 de.2 j := (Finset.mem_filter.mp hj).2.1
          have hNE : ¬ isExc de.1 de.2 j := (Finset.mem_filter.mp hj).2.2
          set ξ : ℝ := (de.2 j : ℝ) / s'
          set ζ : ℝ := (matColSum H j : ℝ) / s'
          set η : ℝ := (matRowSum H j : ℝ) / s'
          have hξ_nn : 0 ≤ ξ := by positivity
          have hζ_nn : 0 ≤ ζ := by positivity
          have hη_nn : 0 ≤ η := by positivity
          -- `e_j + c_j ≤ v_j ≤ A₀ ≤ (1 + 1/10000) * s'`, so `ξ + ζ ≤ 1 + 1/2000`:
          have hec_le_vj : de.2 j + matColSum H j ≤ vj j := by
            have hcol : overlapMatrix σ τ₀ j j + lightIn 300 σ τ₀ j + matColSum (medMat 300 σ τ₀) j = vj j := by
              have htot : ∑ i : Fin l, overlapMatrix σ τ₀ i j = vj j := by
                have hsymm : ∀ i : Fin l, overlapMatrix σ τ₀ i j = overlapMatrix τ₀ σ j i := fun i => by
                  unfold overlapMatrix; congr 1; ext w; simp [and_comm]
                simp_rw [hsymm]; exact sum_overlapMatrix_col τ₀ σ j
              rw [← htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
              unfold lightIn matColSum medMat
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
              simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add, add_assoc]
              congr 1; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hne : i ≠ j := (Finset.mem_erase.mp hi).1
              by_cases hlt : overlapMatrix σ τ₀ i j < 300
              · have hge : ¬ (300 ≤ overlapMatrix σ τ₀ i j) := by omega
                simp [hlt, hge]
              · have hge : 300 ≤ overlapMatrix σ τ₀ i j := by omega
                simp [hlt, hne, hge]
            rw [hH₀, he₀] at hcol; omega
          have hγ_hi : ξ + ζ ≤ 1 + 1 / 2000 := by
            have h1 : (de.2 j : ℝ) + (matColSum H j : ℝ) ≤ (A₀ : ℝ) := by
              have : de.2 j + matColSum H j ≤ A₀ := hec_le_vj.trans (hτ₀_bd j).2
              exact_mod_cast this
            have h2 : ξ + ζ = ((de.2 j : ℝ) + (matColSum H j : ℝ)) / s' := by
              dsimp only [ξ, ζ]; ring
            rw [h2, div_le_iff₀ hs'_pos]
            linarith only [h1, hA₀_hi, hs'_pos]
          have hcase : (1 / 10 < ξ + ζ ∧ ξ + ζ ≤ 95 / 100)
              ∨ (95 / 100 < ξ + ζ ∧ (1 / 100 ≤ ζ ∨ 1 / 100 ≤ η)) := by
            have hlo : 1 / 10 < ξ + ζ := by
              have h2 : ξ + ζ = ((de.2 j : ℝ) + (matColSum H j : ℝ)) / s' := by dsimp only [ξ, ζ]; ring
              rw [h2, lt_div_iff₀ hs'_pos]; exact hL
            by_cases h95 : ξ + ζ ≤ 95 / 100
            · exact Or.inl ⟨hlo, h95⟩
            · right; refine ⟨not_le.mp h95, ?_⟩
              by_contra hboth
              push Not at hboth
              apply hNE
              refine ⟨?_, ?_, ?_⟩
              · have h2 : ξ + ζ = ((de.2 j : ℝ) + (matColSum H j : ℝ)) / s' := by dsimp only [ξ, ζ]; ring
                rw [h2, not_le, lt_div_iff₀ hs'_pos] at h95; exact h95
              · exact (div_lt_iff₀ hs'_pos).mp hboth.1
              · exact (div_lt_iff₀ hs'_pos).mp hboth.2
          have hexp_neg := v3TwoLayerNear_large_col_exponent hξ_nn hζ_nn hη_nn hγ_hi hcase
          -- Bound each factor of `Wcol j`:
          have hch_le : (((u j - matRowSum H j).choose (de.1 j)) : ℝ) * z ^ (de.1 j) ≤ Real.exp (s') := by
            have h1 : (((u j - matRowSum H j).choose (de.1 j)) : ℝ) ≤ Real.exp ((7 / 10 : ℝ) * (A₀ : ℝ)) := by
              have := v3TwoLayerNear_choose_le_exp_07 (u j - matRowSum H j) (de.1 j)
              have hle : ((u j - matRowSum H j : ℕ) : ℝ) ≤ (A₀ : ℝ) := by
                have := hσ_hi j; exact_mod_cast (Nat.sub_le (u j) (matRowSum H j)).trans this
              exact this.trans (Real.exp_le_exp.mpr (by linarith))
            have hz1 : z ^ (de.1 j) ≤ 1 := pow_le_one₀ hz_pos.le (by linarith)
            calc
              (((u j - matRowSum H j).choose (de.1 j)) : ℝ) * z ^ (de.1 j)
                  ≤ Real.exp ((7 / 10 : ℝ) * (A₀ : ℝ)) * 1 := mul_le_mul h1 hz1 (by positivity) (Real.exp_pos _).le
              _ ≤ Real.exp s' := by rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith only [hA₀_hi, hs'_pos])
          have h10s_fac : (10 * s') ^ (de.2 j) / ((de.2 j).factorial : ℝ) ≤ Real.exp (10 * s') :=
            Real.pow_div_factorial_le_exp (10 * s') (by positivity) (de.2 j)
          have hl_pow : (l : ℝ) ^ (de.2 j) = Real.exp ((de.2 j : ℝ) * Real.log (l : ℝ)) := by
            rw [Real.exp_natCast_mul, Real.exp_log hl_pos]
          have hW_rew : Wcol j
              = (((u j - matRowSum H j).choose (de.1 j)) : ℝ) * z ^ (de.1 j)
                  * ((10 * s') ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                  * Real.exp ((de.2 j : ℝ) * Real.log (l : ℝ)
                      - qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                      - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))) := by
            dsimp only [Wcol]
            have h1 : (10 * (l : ℝ) * s') ^ (de.2 j) = (10 * s') ^ (de.2 j) * (l : ℝ) ^ (de.2 j) := by
              rw [← mul_pow]; congr 1; ring
            rw [h1, mul_div_right_comm, hl_pow]
            have hexp : Real.exp ((de.2 j : ℝ) * Real.log (l : ℝ))
                * Real.exp (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                    - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))
                = Real.exp ((de.2 j : ℝ) * Real.log (l : ℝ)
                    - qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                    - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [← hexp]; ring
          rw [hW_rew]
          have hmain_exp :
              (de.2 j : ℝ) * Real.log (l : ℝ)
                - qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))
                ≤ -(3 / 8000 : ℝ) * Real.log (l : ℝ) * s' := by
            have hξ_le : ξ ≤ 1 + 1 / 2000 := by linarith only [hγ_hi, hζ_nn]
            have hej_eq : (de.2 j : ℝ) = ξ * s' := by dsimp only [ξ]; field_simp [hs'_pos.ne']
            have hcj_eq : (matColSum H j : ℝ) = ζ * s' := by dsimp only [ζ]; field_simp [hs'_pos.ne']
            have hhj_eq : (matRowSum H j : ℝ) = η * s' := by dsimp only [η]; field_simp [hs'_pos.ne']
            have hdev : qU * |(vj j : ℝ) - s'| ≤ (1 / 10000 : ℝ) * Real.log (l : ℝ) := hτ₀_dev j
            have hdev_lb : s' - (vj j : ℝ) ≤ |(vj j : ℝ) - s'| := by
              rw [abs_sub_comm]; exact le_abs_self _
            have hdev_q : qU * (s' - (vj j : ℝ)) ≤ (1 / 10000 : ℝ) * Real.log (l : ℝ) :=
              (mul_le_mul_of_nonneg_left hdev_lb hqU_pos.le).trans hdev
            -- Rewrite the exponent in terms of `ξ, ζ, η`:
            have hq_mid :
                (de.2 j : ℝ) * Real.log (l : ℝ)
                  - qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                  - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))
                  = ξ * s' * Real.log (l : ℝ) - (qU * s') * (1 - (ξ + ζ) / 2) * ξ * s'
                      + (qU * (s' - (vj j : ℝ)) + 150 * qU) * (ξ * s')
                      - (14 / 100 : ℝ) * Real.log (l : ℝ) * (ζ * s' + η * s') := by
              rw [hej_eq, hcj_eq, hhj_eq]; ring
            rw [hq_mid]
            have h1m_pos : 0 ≤ 1 - (ξ + ζ) / 2 := by linarith only [hγ_hi]
            have hqs_term : -(qU * s') * (1 - (ξ + ζ) / 2) * ξ * s'
                ≤ -(2 * Real.log (l : ℝ) - 1 / 100) * (1 - (ξ + ζ) / 2) * ξ * s' := by
              have hqlo : 2 * Real.log (l : ℝ) - 1 / 100 ≤ qU * s' := hqU_s'_lo
              have hmul : (2 * Real.log (l : ℝ) - 1 / 100) * ((1 - (ξ + ζ) / 2) * ξ * s')
                  ≤ (qU * s') * ((1 - (ξ + ζ) / 2) * ξ * s') :=
                mul_le_mul_of_nonneg_right hqlo (by positivity)
              linarith only [hmul]
            have hdev_term : (qU * (s' - (vj j : ℝ)) + 150 * qU) * (ξ * s')
                ≤ ((1 / 10000 : ℝ) * Real.log (l : ℝ) + 150 / 10000) * (ξ * s') := by
              refine mul_le_mul_of_nonneg_right (by linarith only [hdev_q, hqU_hi]) (by positivity)
            have hlead :
                ξ * s' * Real.log (l : ℝ) - (2 * Real.log (l : ℝ)) * (1 - (ξ + ζ) / 2) * ξ * s'
                  - (14 / 100 : ℝ) * Real.log (l : ℝ) * (ζ * s' + η * s')
                  = Real.log (l : ℝ) * s' * (-ξ * (1 - (ξ + ζ)) - (14 / 100 : ℝ) * (ζ + η)) := by ring
            have hlead_le : Real.log (l : ℝ) * s' * (-ξ * (1 - (ξ + ζ)) - (14 / 100 : ℝ) * (ζ + η))
                ≤ -(1 / 2000 : ℝ) * Real.log (l : ℝ) * s' := by
              have := mul_le_mul_of_nonneg_left hexp_neg (mul_pos hlogl_pos hs'_pos).le
              linarith only [this]
            have hq_exp : -(2 * Real.log (l : ℝ) - 1 / 100) * (1 - (ξ + ζ) / 2) * ξ * s'
                = -(2 * Real.log (l : ℝ)) * (1 - (ξ + ζ) / 2) * ξ * s' + (1 / 100) * (1 - (ξ + ζ) / 2) * ξ * s' := by ring
            have h1m_le : 1 - (ξ + ζ) / 2 ≤ 1 := by linarith only [hξ_nn, hζ_nn]
            have hsm1 : (1 / 100 : ℝ) * (1 - (ξ + ζ) / 2) * ξ * s' ≤ (2 / 100 : ℝ) * s' := by
              have hA : (1 - (ξ + ζ) / 2) * ξ ≤ 2 := by nlinarith only [h1m_pos, h1m_le, hξ_nn, hξ_le]
              nlinarith only [hA, hs'_pos]
            have hsm2 : ((1 / 10000 : ℝ) * Real.log (l : ℝ) + 150 / 10000) * (ξ * s')
                ≤ (11 / 100000 : ℝ) * Real.log (l : ℝ) * s' + (2 / 100 : ℝ) * s' := by
              have hB : ((1 / 10000 : ℝ) * Real.log (l : ℝ) + 150 / 10000) * ξ
                  ≤ (11 / 100000 : ℝ) * Real.log (l : ℝ) + 2 / 100 := by
                nlinarith only [hξ_nn, hξ_le, hlogl]
              nlinarith only [hB, hs'_pos]
            nlinarith only [hqs_term, hq_exp, hdev_term, hlead, hlead_le, hsm1, hsm2, hlogl, hs'_pos]
          calc
            (((u j - matRowSum H j).choose (de.1 j)) : ℝ) * z ^ (de.1 j)
                * ((10 * s') ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                * Real.exp ((de.2 j : ℝ) * Real.log (l : ℝ)
                    - qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                    - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))
                ≤ Real.exp s' * Real.exp (10 * s') * Real.exp (-(3 / 8000 : ℝ) * Real.log (l : ℝ) * s') := by
                  gcongr
            _ = Real.exp (11 * s' - (3 / 8000 : ℝ) * Real.log (l : ℝ) * s') := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ α_Lne := by
                  dsimp only [α_Lne]
                  refine Real.exp_le_exp.mpr ?_
                  nlinarith only [hlogl, hs'_pos]
        -- Bound 3: Exceptional large columns (`j ∈ J`): `∏_{j ∈ J} Wcol j ≤ excFactor J.card`:
        have hJ_bound : ∏ j ∈ J, Wcol j ≤ excFactor J.card := by
          by_cases hJ0 : J = ∅
          · simp [hJ0, excFactor]
          · have hJne : J.Nonempty := Finset.ne_empty_iff_nonempty.mp hJ0
            have hJc_ne : J.card ≠ 0 := (Finset.card_pos.mpr hJne).ne'
            dsimp only [excFactor]; simp only [hJc_ne, ↓reduceIte]
            have hcolJ : ∀ j ∈ J,
                Wcol j ≤ Real.exp (5 * s' - (9 / 10 : ℝ) * s' * Real.log (1 / z)
                    + s' * (qU * |(vj j : ℝ) - s'|)) := by
              intro j hj
              obtain ⟨hec_gt, hc_lt, hh_lt⟩ := (Finset.mem_filter.mp hj).2
              have he_gt : (94 / 100 : ℝ) * s' < (de.2 j : ℝ) := by linarith only [hec_gt, hc_lt]
              have he_le : (de.2 j : ℝ) ≤ (101 / 100 : ℝ) * s' := by
                have hcol : de.2 j ≤ vj j := by
                  have htot : ∑ i : Fin l, overlapMatrix σ τ₀ i j = vj j := by
                    have hsymm : ∀ i : Fin l, overlapMatrix σ τ₀ i j = overlapMatrix τ₀ σ j i := fun i => by
                      unfold overlapMatrix; congr 1; ext w; simp [and_comm]
                    simp_rw [hsymm]; exact sum_overlapMatrix_col τ₀ σ j
                  rw [← he₀]; unfold lightIn
                  calc ∑ i ∈ Finset.univ.erase j, _ ≤ ∑ i : Fin l, overlapMatrix σ τ₀ i j := by
                        refine (Finset.sum_le_sum fun i _ => ?_).trans
                          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => Nat.zero_le _)
                        split_ifs <;> omega
                    _ = vj j := htot
                have hle : de.2 j ≤ A₀ := hcol.trans (hτ₀_bd j).2
                have hleR : (de.2 j : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hle
                linarith only [hleR, hA₀_hi, hs'_pos]
              have hd_ge : (9 / 10 : ℝ) * s' ≤ (de.1 j : ℝ) := by
                have hid := v3TwoLayerNear_col_size_identity (r₁ := 300) σ τ₀ j
                rw [hH₀, hd₀, he₀] at hid
                have hidR : (vj j : ℝ) + (matRowSum H j : ℝ) + (de.1 j : ℝ)
                    = (u j : ℝ) + (matColSum H j : ℝ) + (de.2 j : ℝ) := by
                  dsimp only [vj]; exact_mod_cast hid
                have hu_lo : (99 / 100 : ℝ) * s' ≤ (u j : ℝ) := hσ_lo j
                have hv_hi : (vj j : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast (hτ₀_bd j).2
                linarith only [hidR, hu_lo, hv_hi, hA₀_hi, hec_gt, hh_lt, hs'_pos]
              have hch_le : (((u j - matRowSum H j).choose (de.1 j)) : ℝ) ≤ Real.exp ((8 / 10 : ℝ) * s') := by
                have h1 := v3TwoLayerNear_choose_le_exp_07 (u j - matRowSum H j) (de.1 j)
                have hle : ((u j - matRowSum H j : ℕ) : ℝ) ≤ (A₀ : ℝ) := by
                  have := hσ_hi j; exact_mod_cast (Nat.sub_le (u j) (matRowSum H j)).trans this
                exact h1.trans (Real.exp_le_exp.mpr (by linarith only [hle, hA₀_hi, hs'_pos]))
              have hz_le : z ^ (de.1 j) ≤ Real.exp (-(9 / 10 : ℝ) * s' * Real.log (1 / z)) := by
                have hz_rew : z ^ (de.1 j) = Real.exp (-(de.1 j : ℝ) * Real.log (1 / z)) := by
                  rw [Real.log_div one_ne_zero hz_pos.ne', Real.log_one, zero_sub, mul_neg, neg_mul, neg_neg,
                    Real.exp_natCast_mul, Real.exp_log hz_pos]
                rw [hz_rew]
                refine Real.exp_le_exp.mpr ?_
                have := mul_le_mul_of_nonneg_right hd_ge (by linarith only [hlog_inv_z] : 0 ≤ Real.log (1 / z))
                linarith only [this]
              have hfac_le : (10 * s') ^ (de.2 j) / ((de.2 j).factorial : ℝ) ≤ Real.exp (4 * s') :=
                v3TwoLayerNear_pow_div_factorial_exp_4s hs'_pos he_gt.le he_le
              have hl_pow : (l : ℝ) ^ (de.2 j) = Real.exp ((de.2 j : ℝ) * Real.log (l : ℝ)) := by
                rw [Real.exp_natCast_mul, Real.exp_log hl_pos]
              have hW_rew : Wcol j
                  = (((u j - matRowSum H j).choose (de.1 j)) : ℝ) * z ^ (de.1 j)
                      * ((10 * s') ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                      * Real.exp ((de.2 j : ℝ) * Real.log (l : ℝ)
                          - qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                          - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))) := by
                dsimp only [Wcol]
                have h1 : (10 * (l : ℝ) * s') ^ (de.2 j) = (10 * s') ^ (de.2 j) * (l : ℝ) ^ (de.2 j) := by
                  rw [← mul_pow]; congr 1; ring
                rw [h1, mul_div_right_comm, hl_pow]
                have hexp : Real.exp ((de.2 j : ℝ) * Real.log (l : ℝ))
                    * Real.exp (-qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                        - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))
                    = Real.exp ((de.2 j : ℝ) * Real.log (l : ℝ)
                        - qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                        - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))) := by
                  rw [← Real.exp_add]; congr 1; ring
                rw [← hexp]; ring
              rw [hW_rew]
              -- `v_j - (e_j + c_j)/2 ≥ v_j / 2` since `e_j + c_j ≤ v_j`:
              have hec_le_vj : (de.2 j : ℝ) + (matColSum H j : ℝ) ≤ (vj j : ℝ) := by
                have htot : ∑ i : Fin l, overlapMatrix σ τ₀ i j = vj j := by
                  have hsymm : ∀ i : Fin l, overlapMatrix σ τ₀ i j = overlapMatrix τ₀ σ j i := fun i => by
                    unfold overlapMatrix; congr 1; ext w; simp [and_comm]
                  simp_rw [hsymm]; exact sum_overlapMatrix_col τ₀ σ j
                have hcol : overlapMatrix σ τ₀ j j + de.2 j + matColSum H j = vj j := by
                  rw [← hH₀, ← he₀, ← htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
                  unfold lightIn matColSum medMat
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
                  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add, add_assoc]
                  congr 1; rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i hi => ?_
                  have hne : i ≠ j := (Finset.mem_erase.mp hi).1
                  by_cases hlt : overlapMatrix σ τ₀ i j < 300
                  · have hge : ¬ (300 ≤ overlapMatrix σ τ₀ i j) := by omega
                    simp [hlt, hge]
                  · have hge : 300 ≤ overlapMatrix σ τ₀ i j := by omega
                    simp [hlt, hne, hge]
                exact_mod_cast (show de.2 j + matColSum H j ≤ vj j by omega)
              have hexp_rem :
                  (de.2 j : ℝ) * Real.log (l : ℝ)
                    - qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                    - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ))
                    ≤ (2 / 10 : ℝ) * s' + s' * (qU * |(vj j : ℝ) - s'|) := by
                have hch_nn : 0 ≤ (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)) := by
                  have := Nat.cast_nonneg (α := ℝ) (matColSum H j)
                  have := Nat.cast_nonneg (α := ℝ) (matRowSum H j)
                  positivity
                have hhalf : (vj j : ℝ) / 2 - 150 ≤ (vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150 := by
                  linarith only [hec_le_vj]
                have h1 : -qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                    ≤ -qU * (((vj j : ℝ) / 2 - 150) * (de.2 j : ℝ)) := by
                  have := mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg (α := ℝ) (de.2 j))
                  nlinarith only [this, hqU_pos]
                have h2 : (de.2 j : ℝ) * Real.log (l : ℝ) - qU * (((vj j : ℝ) / 2 - 150) * (de.2 j : ℝ))
                    = (de.2 j : ℝ) * (Real.log (l : ℝ) - qU * s' / 2 + 150 * qU + qU * (s' - (vj j : ℝ)) / 2) := by ring
                have habs : s' - (vj j : ℝ) ≤ |(vj j : ℝ) - s'| := by
                  rw [abs_sub_comm]; exact le_abs_self _
                have h3 : Real.log (l : ℝ) - qU * s' / 2 + 150 * qU + qU * (s' - (vj j : ℝ)) / 2
                    ≤ (1 / 10 : ℝ) + (qU * |(vj j : ℝ) - s'|) / 2 := by
                  have hqabs := mul_le_mul_of_nonneg_left habs hqU_pos.le
                  linarith only [hqU_s'_lo, hqU_hi, hqabs]
                have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (de.2 j))
                have h5 : (de.2 j : ℝ) * ((1 / 10 : ℝ) + (qU * |(vj j : ℝ) - s'|) / 2)
                    ≤ (2 / 10 : ℝ) * s' + s' * (qU * |(vj j : ℝ) - s'|) := by
                  have hnn : 0 ≤ qU * |(vj j : ℝ) - s'| := mul_nonneg hqU_pos.le (abs_nonneg _)
                  nlinarith only [he_le, hs'_pos, hnn]
                linarith only [hch_nn, h1, h2, h4, h5]
              calc
                (((u j - matRowSum H j).choose (de.1 j)) : ℝ) * z ^ (de.1 j)
                    * ((10 * s') ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                    * Real.exp ((de.2 j : ℝ) * Real.log (l : ℝ)
                        - qU * (((vj j : ℝ) - ((de.2 j : ℝ) + (matColSum H j : ℝ)) / 2 - 150) * (de.2 j : ℝ))
                        - (14 / 100 : ℝ) * Real.log (l : ℝ) * ((matColSum H j : ℝ) + (matRowSum H j : ℝ)))
                    ≤ Real.exp ((8 / 10 : ℝ) * s') * Real.exp (-(9 / 10 : ℝ) * s' * Real.log (1 / z))
                        * Real.exp (4 * s') * Real.exp ((2 / 10 : ℝ) * s' + s' * (qU * |(vj j : ℝ) - s'|)) := by
                      gcongr
                _ = Real.exp (5 * s' - (9 / 10 : ℝ) * s' * Real.log (1 / z) + s' * (qU * |(vj j : ℝ) - s'|)) := by
                      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            -- Multiply over `j ∈ J` and apply `v3TwoLayerNear_exceptional_jensen`!
            have hjensen := v3TwoLayerNear_exceptional_jensen (l := l) (by omega)
              (fun j => qU * |(vj j : ℝ) - s'|)
              (by simpa [vj, mul_assoc] using hτ₀_mom) J hJne
            calc
              ∏ j ∈ J, Wcol j
                  ≤ ∏ j ∈ J, Real.exp (5 * s' - (9 / 10 : ℝ) * s' * Real.log (1 / z) + s' * (qU * |(vj j : ℝ) - s'|)) :=
                    v3TwoLayerNear_prod_le_prod _ _ _ (fun j _ => hWcol_nn j) hcolJ
              _ = Real.exp (∑ j ∈ J, (5 * s' - (9 / 10 : ℝ) * s' * Real.log (1 / z) + s' * (qU * |(vj j : ℝ) - s'|))) :=
                    (Real.exp_sum _ _).symm
              _ = Real.exp (5 * (J.card : ℝ) * s' - (9 / 10 : ℝ) * (J.card : ℝ) * s' * Real.log (1 / z)
                    + s' * ∑ j ∈ J, qU * |(vj j : ℝ) - s'|) := by
                    congr 1; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
              _ ≤ Real.exp (5 * (J.card : ℝ) * s' - (9 / 10 : ℝ) * (J.card : ℝ) * s' * Real.log (1 / z)
                    + (1 / 20 : ℝ) * (J.card : ℝ) * s' * Real.log (2 * (l : ℝ) / (J.card : ℝ))) := by
                    refine Real.exp_le_exp.mpr ?_
                    have hmul := mul_le_mul_of_nonneg_left hjensen hs'_pos.le
                    linarith only [hmul]
        -- Combine Bounds 1, 2, 3!
        have hprod_le :
            ∏ j : Fin l, Wcol j
              ≤ excFactor J.card * (α_Lne ^ Lne.card) * (∏ j ∈ S, smallColBound j (de.1 j) (de.2 j)) := by
          rw [hprod_split]
          have hLne_prod : ∏ j ∈ Lne, Wcol j ≤ α_Lne ^ Lne.card := by
            calc
              ∏ j ∈ Lne, Wcol j ≤ ∏ _j ∈ Lne, α_Lne := v3TwoLayerNear_prod_le_prod _ _ _ (fun j _ => hWcol_nn j) hLne_bound
              _ = α_Lne ^ Lne.card := by rw [Finset.prod_const]
          have hS_prod : ∏ j ∈ S, Wcol j ≤ ∏ j ∈ S, smallColBound j (de.1 j) (de.2 j) :=
            v3TwoLayerNear_prod_le_prod _ _ _ (fun j _ => hWcol_nn j) hS_bound
          have hJ_nn : 0 ≤ ∏ j ∈ J, Wcol j := Finset.prod_nonneg fun j _ => hWcol_nn j
          have hL_nn : 0 ≤ ∏ j ∈ Lne, Wcol j := Finset.prod_nonneg fun j _ => hWcol_nn j
          have hS_nn : 0 ≤ ∏ j ∈ S, Wcol j := Finset.prod_nonneg fun j _ => hWcol_nn j
          have hexc_nn : 0 ≤ excFactor J.card := by dsimp only [excFactor]; split_ifs <;> positivity
          have hα_nn : 0 ≤ α_Lne ^ Lne.card := by positivity
          exact mul_le_mul (mul_le_mul hJ_bound hLne_prod hL_nn hexc_nn) hS_prod hS_nn (mul_nonneg hexc_nn hα_nn)
        calc
          fiberWeight H M₀ de.1 de.2
              ≤ hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                  * Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                  * (∏ j : Fin l, Wcol j) := hfw_le_prod
          _ ≤ _ := by
                have hpref_nn : 0 ≤ hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                    * Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)) := by
                  have : 0 ≤ hFactor H := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
                  positivity
                have hmul := mul_le_mul_of_nonneg_left hprod_le hpref_nn
                linarith only [hmul]
      -- Step B2: Sum over `de ∈ activeDE` grouped by `(J, Lne)`!
      -- For fixed disjoint `(J, Lne)`, sum over `(d, e) ∈ validDE` with `Jof = J, LneOf = Lne`:
      let pairJL : Finset (Finset (Fin l) × Finset (Fin l)) :=
        Finset.univ.powerset.biUnion fun J =>
          (Finset.univ \ J).powerset.image fun Lne => (J, Lne)
      have hJL_mem : ∀ de ∈ activeDE, (Jof de.1 de.2, LneOf de.1 de.2) ∈ pairJL := by
        intro de _
        refine Finset.mem_biUnion.mpr ⟨Jof de.1 de.2, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        refine Finset.mem_image.mpr ⟨LneOf de.1 de.2, Finset.mem_powerset.mpr ?_, rfl⟩
        intro j hj
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hJ => (Finset.mem_filter.mp hj).2.2 (Finset.mem_filter.mp hJ).2⟩
      -- Bound the sum over all `de ∈ validDE` for a FIXED `(J, Lne)`:
      have hsmall_prod_bound : ∀ S : Finset (Fin l),
          ∑ de ∈ validDE,
              (if Jof de.1 de.2 = Jof de.1 de.2 then ∏ j ∈ S, smallColBound j (de.1 j) (de.2 j) else 0)
            ≤ ((A₀ + 1 : ℝ) ^ (2 * (l - S.card)))
                * Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ) + ε_l * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)) := by
        intro S
        simp only [↓reduceIte]
        -- Factor `∑_{de ∈ validDE} ∏_{j ∈ S} smallColBound j (de.1 j) (de.2 j)` as a product over ALL `j : Fin l`!
        let fCol : Fin l → ℕ → ℕ → ℝ := fun j dj ej =>
          if j ∈ S then smallColBound j dj ej else 1
        have hrew_prod : ∀ de : (Fin l → ℕ) × (Fin l → ℕ),
            ∏ j ∈ S, smallColBound j (de.1 j) (de.2 j) = ∏ j : Fin l, fCol j (de.1 j) (de.2 j) := by
          intro de
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ S)]
          have h1 : (Finset.univ.filter (fun j : Fin l => j ∈ S)) = S := by ext j; simp
          rw [h1]
          have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin l => j ∉ S), fCol j (de.1 j) (de.2 j) = 1 :=
            Finset.prod_eq_one fun j hj => by dsimp only [fCol]; simp [(Finset.mem_filter.mp hj).2]
          rw [h2, mul_one]
          exact Finset.prod_congr rfl fun j hj => by dsimp only [fCol]; simp [hj]
        simp_rw [hrew_prod]
        -- Rewrite `validDE` as `Fintype.piFinset (fun j => range (A₀+1) ×ˢ range (A₀+1))` via bijection!
        have hsum_eq_prod :
            ∑ de ∈ validDE, ∏ j : Fin l, fCol j (de.1 j) (de.2 j)
              = ∏ j : Fin l, ∑ dj ∈ Finset.range (A₀ + 1), ∑ ej ∈ Finset.range (A₀ + 1), fCol j dj ej := by
          let E := Fintype.piFinset fun _ : Fin l => (Finset.range (A₀ + 1)) ×ˢ (Finset.range (A₀ + 1))
          have hbij : ∑ de ∈ validDE, ∏ j : Fin l, fCol j (de.1 j) (de.2 j)
              = ∑ g ∈ E, ∏ j : Fin l, fCol j (g j).1 (g j).2 := by
            refine Finset.sum_bij (fun de _ j => (de.1 j, de.2 j)) ?_ ?_ ?_ ?_
            · intro de hde
              obtain ⟨hd, he⟩ := Finset.mem_product.mp hde
              exact Fintype.mem_piFinset.mpr fun j =>
                Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hd j, Fintype.mem_piFinset.mp he j⟩
            · intro de₁ _ de₂ _ h
              exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
                (funext fun j => congrArg Prod.snd (congrFun h j))
            · intro g hg
              refine ⟨(fun j => (g j).1, fun j => (g j).2), ?_, by ext j <;> rfl⟩
              exact Finset.mem_product.mpr ⟨
                Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (Fintype.mem_piFinset.mp hg j)).1,
                Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (Fintype.mem_piFinset.mp hg j)).2⟩
            · intro _ _; rfl
          rw [hbij]
          dsimp only [E]
          rw [← prod_sum_eq_sum_piFinset (fun _ : Fin l => (Finset.range (A₀ + 1)) ×ˢ (Finset.range (A₀ + 1))) (fun j p => fCol j p.1 p.2)]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Finset.sum_product]
        rw [hsum_eq_prod]
        -- Bound each `j`: for `j ∉ S` it equals `(A₀ + 1)^2`; for `j ∈ S` it is `≤ exp(B0 j + z * exp ε_l * u j + ε_l * h j)`!
        have hj_notS : ∀ j : Fin l, j ∉ S →
            ∑ dj ∈ Finset.range (A₀ + 1), ∑ ej ∈ Finset.range (A₀ + 1), fCol j dj ej = ((A₀ + 1 : ℝ) ^ 2) := by
          intro j hj
          simp [fCol, hj, sq]; ring
        have hj_inS : ∀ j : Fin l, j ∈ S →
            ∑ dj ∈ Finset.range (A₀ + 1), ∑ ej ∈ Finset.range (A₀ + 1), fCol j dj ej
              ≤ Real.exp (B0 j + z * Real.exp ε_l * (u j : ℝ) + ε_l * (matRowSum H j : ℝ)) := by
          intro j hj
          simp only [fCol, hj, ↓reduceIte]
          --Wait: if `dj = 0 ∧ h_j = 0`, we got `exp(B0 j) + 1`, NOT `exp(B0 j)`!
          -- Better: when `dj = 0 ∧ h_j = 0`, `B0 j ≥ 0` and `exp(B0 j) = exp(B0 j) * 1`, while for `dj ≥ 1`, `exp(B0 j) ≥ 1`, so we factor `exp(B0 j)` OUT!
          have hdj2 : ∀ dj ∈ Finset.range (A₀ + 1),
              ∑ ej ∈ Finset.range (A₀ + 1), smallColBound j dj ej
                ≤ Real.exp (B0 j) * Real.exp (ε_l * (matRowSum H j : ℝ))
                    * (((u j - matRowSum H j).choose dj : ℝ) * (z * Real.exp ε_l) ^ dj) := by
            intro dj _
            dsimp only [smallColBound]
            split_ifs with hdh0
            · rw [hdh0.1, hdh0.2, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero,
                mul_zero, Real.exp_zero, mul_one]
              have h1 := Real.sum_le_exp_of_nonneg (show 0 ≤ B0 j by dsimp only [B0]; positivity) (A₀ + 1)
              simpa only [mul_one] using h1
            · rw [← Finset.mul_sum]
              have h1 := Real.sum_le_exp_of_nonneg (show 0 ≤ ε_l by dsimp only [ε_l]; positivity) (A₀ + 1)
              have h2 : Real.exp ε_l ≤ (Real.exp ε_l) ^ dj * Real.exp (ε_l * (matRowSum H j : ℝ)) := by
                rw [← Real.exp_natCast_mul, ← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                have hpos_sum : 1 ≤ dj + matRowSum H j := by
                  by_contra hlt; push Not at hlt; exact hdh0 ⟨by omega, by omega⟩
                have hcast : (1 : ℝ) ≤ (dj : ℝ) + (matRowSum H j : ℝ) := by exact_mod_cast hpos_sum
                have hε_nn : 0 ≤ ε_l := by dsimp only [ε_l]; positivity
                nlinarith only [hcast, hε_nn]
              have hB0_ge1 : (1 : ℝ) ≤ Real.exp (B0 j) := Real.one_le_exp (by dsimp only [B0]; positivity)
              calc
                (((u j - matRowSum H j).choose dj : ℝ) * z ^ dj) * ∑ ej ∈ Finset.range (A₀ + 1), ε_l ^ ej / (ej.factorial : ℝ)
                    ≤ (((u j - matRowSum H j).choose dj : ℝ) * z ^ dj) * Real.exp ε_l :=
                      mul_le_mul_of_nonneg_left h1 (by positivity)
                _ ≤ (((u j - matRowSum H j).choose dj : ℝ) * z ^ dj)
                      * ((Real.exp ε_l) ^ dj * Real.exp (ε_l * (matRowSum H j : ℝ))) :=
                      mul_le_mul_of_nonneg_left h2 (by positivity)
                _ = 1 * Real.exp (ε_l * (matRowSum H j : ℝ))
                      * (((u j - matRowSum H j).choose dj : ℝ) * (z * Real.exp ε_l) ^ dj) := by
                      rw [mul_pow]; ring
                _ ≤ Real.exp (B0 j) * Real.exp (ε_l * (matRowSum H j : ℝ))
                      * (((u j - matRowSum H j).choose dj : ℝ) * (z * Real.exp ε_l) ^ dj) := by
                      gcongr
          -- Sum over `dj ∈ Finset.range (A₀ + 1)` using Binomial theorem `(1 + z exp ε_l)^(u j - h j)`:
          have hbinom :
              ∑ dj ∈ Finset.range (A₀ + 1), (((u j - matRowSum H j).choose dj : ℝ) * (z * Real.exp ε_l) ^ dj)
                ≤ Real.exp (z * Real.exp ε_l * (u j : ℝ)) := by
            have hle_A : u j - matRowSum H j ≤ A₀ := (Nat.sub_le _ _).trans (hσ_hi j)
            have hsum_eq : ∑ dj ∈ Finset.range (A₀ + 1), (((u j - matRowSum H j).choose dj : ℝ) * (z * Real.exp ε_l) ^ dj)
                = ∑ dj ∈ Finset.range (u j - matRowSum H j + 1), (((u j - matRowSum H j).choose dj : ℝ) * (z * Real.exp ε_l) ^ dj) := by
              symm
              refine Finset.sum_subset (Finset.range_mono (by omega)) fun dj _ hnot => ?_
              have hgt : u j - matRowSum H j < dj := by rw [Finset.mem_range] at hnot; omega
              simp [Nat.choose_eq_zero_of_lt hgt]
            rw [hsum_eq]
            have hbin := add_pow (z * Real.exp ε_l) (1 : ℝ) (u j - matRowSum H j)
            simp only [one_pow, mul_one] at hbin
            have hsum_bin : ∑ dj ∈ Finset.range (u j - matRowSum H j + 1),
                (((u j - matRowSum H j).choose dj : ℝ) * (z * Real.exp ε_l) ^ dj)
                = (z * Real.exp ε_l + 1) ^ (u j - matRowSum H j) := by
              rw [hbin]; refine Finset.sum_congr rfl fun dj _ => by ring
            rw [hsum_bin]
            calc
              (z * Real.exp ε_l + 1) ^ (u j - matRowSum H j)
                  ≤ (Real.exp (z * Real.exp ε_l)) ^ (u j - matRowSum H j) :=
                    pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
              _ = Real.exp (((u j - matRowSum H j : ℕ) : ℝ) * (z * Real.exp ε_l)) := by
                    rw [← Real.exp_natCast_mul]
              _ ≤ Real.exp (z * Real.exp ε_l * (u j : ℝ)) := by
                    refine Real.exp_le_exp.mpr ?_
                    have hle : ((u j - matRowSum H j : ℕ) : ℝ) ≤ (u j : ℝ) := by exact_mod_cast Nat.sub_le _ _
                    nlinarith [hle, show 0 ≤ z * Real.exp ε_l by positivity]
          calc
            ∑ dj ∈ Finset.range (A₀ + 1), ∑ ej ∈ Finset.range (A₀ + 1), smallColBound j dj ej
                ≤ ∑ dj ∈ Finset.range (A₀ + 1),
                    Real.exp (B0 j) * Real.exp (ε_l * (matRowSum H j : ℝ))
                      * (((u j - matRowSum H j).choose dj : ℝ) * (z * Real.exp ε_l) ^ dj) :=
                  Finset.sum_le_sum hdj2
            _ = Real.exp (B0 j) * Real.exp (ε_l * (matRowSum H j : ℝ))
                  * ∑ dj ∈ Finset.range (A₀ + 1), (((u j - matRowSum H j).choose dj : ℝ) * (z * Real.exp ε_l) ^ dj) :=
                  (Finset.mul_sum _ _ _).symm
            _ ≤ Real.exp (B0 j) * Real.exp (ε_l * (matRowSum H j : ℝ)) * Real.exp (z * Real.exp ε_l * (u j : ℝ)) :=
                  mul_le_mul_of_nonneg_left hbinom (by positivity)
            _ = Real.exp (B0 j + z * Real.exp ε_l * (u j : ℝ) + ε_l * (matRowSum H j : ℝ)) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        -- Split the product over `j : Fin l` into `j ∈ S` and `j ∉ S`:
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ S)]
        have hS_flt : Finset.univ.filter (fun j : Fin l => j ∈ S) = S := by ext j; simp
        have hnotS_flt : (Finset.univ.filter (fun j : Fin l => j ∉ S)).card = l - S.card := by
          have h1 : Finset.univ.filter (fun j : Fin l => j ∉ S) = Finset.univ \ S := by ext j; simp
          rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
        rw [hS_flt]
        have hprod_notS :
            ∏ j ∈ Finset.univ.filter (fun j : Fin l => j ∉ S),
                ∑ dj ∈ Finset.range (A₀ + 1), ∑ ej ∈ Finset.range (A₀ + 1), fCol j dj ej
              = (A₀ + 1 : ℝ) ^ (2 * (l - S.card)) := by
          calc
            ∏ j ∈ Finset.univ.filter (fun j : Fin l => j ∉ S),
                ∑ dj ∈ Finset.range (A₀ + 1), ∑ ej ∈ Finset.range (A₀ + 1), fCol j dj ej
                = ∏ _j ∈ Finset.univ.filter (fun j : Fin l => j ∉ S), (A₀ + 1 : ℝ) ^ 2 :=
                  Finset.prod_congr rfl fun j hj => hj_notS j (Finset.mem_filter.mp hj).2
            _ = ((A₀ + 1 : ℝ) ^ 2) ^ (l - S.card) := by rw [Finset.prod_const, hnotS_flt]
            _ = (A₀ + 1 : ℝ) ^ (2 * (l - S.card)) := by rw [← pow_mul]
        have hprod_S :
            ∏ j ∈ S, ∑ dj ∈ Finset.range (A₀ + 1), ∑ ej ∈ Finset.range (A₀ + 1), fCol j dj ej
              ≤ Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ) + ε_l * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)) := by
          calc
            ∏ j ∈ S, ∑ dj ∈ Finset.range (A₀ + 1), ∑ ej ∈ Finset.range (A₀ + 1), fCol j dj ej
                ≤ ∏ j ∈ S, Real.exp (B0 j + z * Real.exp ε_l * (u j : ℝ) + ε_l * (matRowSum H j : ℝ)) :=
                  v3TwoLayerNear_prod_le_prod _ _ _ (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [fCol, smallColBound]; split_ifs <;> positivity) hj_inS
            _ = Real.exp (∑ j ∈ S, (B0 j + z * Real.exp ε_l * (u j : ℝ) + ε_l * (matRowSum H j : ℝ))) :=
                  (Real.exp_sum _ _).symm
            _ ≤ Real.exp (∑ j : Fin l, (B0 j + z * Real.exp ε_l * (u j : ℝ) + ε_l * (matRowSum H j : ℝ))) :=
                  Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => by
                    dsimp only [B0, ε_l]; positivity)
            _ ≤ Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ) + ε_l * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)) := by
                  refine Real.exp_le_exp.mpr ?_
                  simp_rw [Finset.sum_add_distrib]
                  -- Bound `∑_j B0 j ≤ 40 * s'`:
                  have hB0_sum : ∑ j : Fin l, B0 j ≤ 40 * s' := by
                    dsimp only [B0]
                    rw [← Finset.mul_sum]
                    have hle2 : ∑ j : Fin l, Real.exp (qU * |s' - (u j : ℝ)|) ≤ 2 * (l : ℝ) := by
                      have h1 : ∀ j : Fin l, Real.exp (qU * |s' - (u j : ℝ)|)
                          ≤ Real.exp (20 * qU * |(u j : ℝ) - s'|) := fun j => by
                        rw [abs_sub_comm]
                        refine Real.exp_le_exp.mpr ?_
                        nlinarith [hqU_pos, abs_nonneg ((u j : ℝ) - s')]
                      have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
                      have h3 : ∑ j : Fin l, Real.exp (20 * qU * |(u j : ℝ) - s'|) ≤ 2 * (l : ℝ) :=
                        (div_le_iff₀ hl_pos).mp hσ_mom
                      linarith only [h2, h3]
                    have hmul := mul_le_mul_of_nonneg_left hle2 (show 0 ≤ 20 * (s' / (l : ℝ)) by positivity)
                    have hsimp : 20 * (s' / (l : ℝ)) * (2 * (l : ℝ)) = 40 * s' := by field_simp [hl_pos.ne']; ring
                    linarith only [hmul, hsimp]
                  -- Bound `∑_j z * exp ε_l * u j ≤ 1.01 * M₀`:
                  have hz_sum : ∑ j : Fin l, z * Real.exp ε_l * (u j : ℝ) ≤ (101 / 100 : ℝ) * (M₀ : ℝ) := by
                    rw [← Finset.mul_sum]
                    have hsum_u : ∑ j : Fin l, (u j : ℝ) = (v : ℝ) := by exact_mod_cast hu_sum
                    rw [hsum_u]
                    have hzv : z * (v : ℝ) = (M₀ : ℝ) := by dsimp only [z]; field_simp [hv_pos.ne']
                    have hexp_εl : Real.exp ε_l ≤ 101 / 100 := by
                      have h := exp_le_one_add_add_sq (show 0 ≤ ε_l by dsimp only [ε_l]; positivity) (by linarith)
                      nlinarith only [h, hεl_le, (show 0 ≤ ε_l by dsimp only [ε_l]; positivity)]
                    have hrew : z * Real.exp ε_l * (v : ℝ) = Real.exp ε_l * (M₀ : ℝ) := by
                      calc z * Real.exp ε_l * (v : ℝ) = Real.exp ε_l * (z * (v : ℝ)) := by ring
                        _ = Real.exp ε_l * (M₀ : ℝ) := by rw [hzv]
                    rw [hrew]; nlinarith only [hexp_εl, hM0_posR]
                  -- Exact `∑_j ε_l * matRowSum H j = ε_l * B_*`:
                  have hH_sum : ∑ j : Fin l, ε_l * (matRowSum H j : ℝ)
                      = ε_l * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ) := by
                    rw [← Finset.mul_sum]; congr 1
                    unfold matRowSum; simp_rw [Nat.cast_sum]
                  linarith only [hB0_sum, hz_sum, hH_sum]
        rw [hprod_notS, mul_comm]
        exact mul_le_mul_of_nonneg_left hprod_S (by positivity)
      -- Now sum over `(J, Lne) ∈ pairJL`!
      have hB_kill :
          Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
            * Real.exp (ε_l * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)) ≤ 1 := by
        rw [← Real.exp_add]
        refine Real.exp_le_one_iff.mpr ?_
        have hBnn : (0 : ℝ) ≤ ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith only [hlogl, hεl_le, hBnn]
      have hsum_JL_outer :
          ∑ de ∈ activeDE, fiberWeight H M₀ de.1 de.2
            ≤ hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                * Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ))
                * ∑ J ∈ (Finset.univ : Finset (Fin l)).powerset,
                    (excFactor J.card * ((A₀ + 1 : ℝ) ^ (2 * J.card)))
                      * ∑ Lne ∈ (Finset.univ \ J).powerset,
                          (α_Lne * ((A₀ + 1 : ℝ) ^ 2)) ^ Lne.card := by
        -- Group `activeDE` by `(Jof, LneOf) ∈ pairJL`:
        have hgrp :
            ∑ de ∈ activeDE, fiberWeight H M₀ de.1 de.2
              = ∑ p ∈ pairJL, ∑ de ∈ activeDE.filter (fun de => (Jof de.1 de.2, LneOf de.1 de.2) = p),
                  fiberWeight H M₀ de.1 de.2 := by
          symm
          exact Finset.sum_fiberwise_of_maps_to hJL_mem _
        rw [hgrp]
        have hpair_le : ∀ p ∈ pairJL,
            ∑ de ∈ activeDE.filter (fun de => (Jof de.1 de.2, LneOf de.1 de.2) = p),
                fiberWeight H M₀ de.1 de.2
              ≤ hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                  * Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ))
                  * ((excFactor p.1.card * ((A₀ + 1 : ℝ) ^ (2 * p.1.card)))
                      * (α_Lne * ((A₀ + 1 : ℝ) ^ 2)) ^ p.2.card) := by
          intro p hp
          obtain ⟨J, _, hL_im⟩ := Finset.mem_biUnion.mp hp
          obtain ⟨Lne, hLne_sub, hp_eq⟩ := Finset.mem_image.mp hL_im
          subst hp_eq
          have hdisj : Disjoint J Lne := by
            refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
            exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hLne_sub hj2)).2 hj1
          set S := Finset.univ \ (J ∪ Lne)
          have hS_card : l - S.card = J.card + Lne.card := by
            have h1 : S.card = l - (J ∪ Lne).card := by
              dsimp only [S]
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
            have h2 : (J ∪ Lne).card = J.card + Lne.card := Finset.card_union_of_disjoint hdisj
            have h3 : (J ∪ Lne).card ≤ l := by
              calc (J ∪ Lne).card ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_le_card (Finset.subset_univ _)
                _ = l := Fintype.card_fin l
            omega
          have hsub_valid : activeDE.filter (fun de => (Jof de.1 de.2, LneOf de.1 de.2) = (J, Lne)) ⊆ validDE :=
            (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          have hsum_step := calc
            ∑ de ∈ activeDE.filter (fun de => (Jof de.1 de.2, LneOf de.1 de.2) = (J, Lne)),
                fiberWeight H M₀ de.1 de.2
                ≤ ∑ de ∈ activeDE.filter (fun de => (Jof de.1 de.2, LneOf de.1 de.2) = (J, Lne)),
                    hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                      * Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                      * excFactor J.card * (α_Lne ^ Lne.card)
                      * (∏ j ∈ S, smallColBound j (de.1 j) (de.2 j)) := by
                  refine Finset.sum_le_sum fun de hde => ?_
                  have h1 := hpt_de de (Finset.mem_filter.mp hde).1
                  have h2 := (Finset.mem_filter.mp hde).2
                  rw [(Prod.mk.inj h2).1, (Prod.mk.inj h2).2] at h1
                  exact h1
            _ = (hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                    * Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                    * excFactor J.card * (α_Lne ^ Lne.card))
                  * ∑ de ∈ activeDE.filter (fun de => (Jof de.1 de.2, LneOf de.1 de.2) = (J, Lne)),
                      ∏ j ∈ S, smallColBound j (de.1 j) (de.2 j) := (Finset.mul_sum _ _ _).symm
            _ ≤ (hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                    * Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                    * excFactor J.card * (α_Lne ^ Lne.card))
                  * ∑ de ∈ validDE, ∏ j ∈ S, smallColBound j (de.1 j) (de.2 j) := by
                  refine mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum_of_subset_of_nonneg hsub_valid fun de _ _ =>
                      Finset.prod_nonneg fun j _ => by dsimp only [smallColBound]; split_ifs <;> positivity) ?_
                  have : 0 ≤ hFactor H := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
                  have : 0 ≤ excFactor J.card := by dsimp only [excFactor]; split_ifs <;> positivity
                  positivity
            _ ≤ (hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                    * Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                    * excFactor J.card * (α_Lne ^ Lne.card))
                  * (((A₀ + 1 : ℝ) ^ (2 * (l - S.card)))
                      * Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ)
                          + ε_l * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left ?_ ?_
                  · simpa only [↓reduceIte] using hsmall_prod_bound S
                  · have : 0 ≤ hFactor H := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
                    have : 0 ≤ excFactor J.card := by dsimp only [excFactor]; split_ifs <;> positivity
                    positivity
          refine hsum_step.trans ?_
          dsimp only; rw [hS_card, mul_add, pow_add, Real.exp_add, mul_pow α_Lne ((A₀ + 1 : ℝ) ^ 2) Lne.card, ← pow_mul (A₀ + 1 : ℝ) 2 Lne.card]
          have hpref_nn : 0 ≤ hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
              * Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ))
              * ((excFactor J.card * ((A₀ + 1 : ℝ) ^ (2 * J.card)))
                  * (α_Lne ^ Lne.card * ((A₀ + 1 : ℝ) ^ (2 * Lne.card)))) := by
            have : 0 ≤ hFactor H := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
            have : 0 ≤ excFactor J.card := by dsimp only [excFactor]; split_ifs <;> positivity
            positivity
          have hrew :
              (hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                  * Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                  * excFactor J.card * α_Lne ^ Lne.card)
                * ((A₀ + 1 : ℝ) ^ (2 * J.card) * (A₀ + 1 : ℝ) ^ (2 * Lne.card)
                    * (Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ))
                        * Real.exp (ε_l * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))))
              = (Real.exp (-(1 / 100 : ℝ) * Real.log (l : ℝ) * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ))
                  * Real.exp (ε_l * ((∑ i : Fin l, ∑ j : Fin l, H i j : ℕ) : ℝ)))
                * (hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                    * Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ))
                    * (excFactor J.card * (A₀ + 1 : ℝ) ^ (2 * J.card)
                        * (α_Lne ^ Lne.card * (A₀ + 1 : ℝ) ^ (2 * Lne.card)))) := by ring
          rw [hrew]
          have := mul_le_mul_of_nonneg_right hB_kill hpref_nn
          linarith only [this]
        -- Sum `hpair_le` over `p ∈ pairJL`:
        calc
          ∑ p ∈ pairJL, ∑ de ∈ activeDE.filter (fun de => (Jof de.1 de.2, LneOf de.1 de.2) = p),
              fiberWeight H M₀ de.1 de.2
              ≤ ∑ p ∈ pairJL,
                  hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                    * Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ))
                    * ((excFactor p.1.card * ((A₀ + 1 : ℝ) ^ (2 * p.1.card)))
                        * (α_Lne * ((A₀ + 1 : ℝ) ^ 2)) ^ p.2.card) := Finset.sum_le_sum hpair_le
          _ = hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                * Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ))
                * ∑ p ∈ pairJL,
                    (excFactor p.1.card * ((A₀ + 1 : ℝ) ^ (2 * p.1.card)))
                      * (α_Lne * ((A₀ + 1 : ℝ) ^ 2)) ^ p.2.card := (Finset.mul_sum _ _ _).symm
          _ = _ := by
                congr 1
                dsimp only [pairJL]
                rw [Finset.sum_biUnion]
                · refine Finset.sum_congr rfl fun J _ => ?_
                  rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]; dsimp only; rw [← Finset.mul_sum]
                · intro J₁ _ J₂ _ hne
                  refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
                  obtain ⟨_, _, h1⟩ := Finset.mem_image.mp hp1
                  obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
                  exact (Prod.mk.inj (h1.trans h2.symm)).1
      -- Step B3: Bound the inner `Lne` sum by `2`, and the outer `J` sum by `2 * exp(0.04 * M₀)`!
      have hA₀_p1 : (A₀ + 1 : ℝ) ^ 2 ≤ Real.exp s' := by
        have h1 : (A₀ + 1 : ℝ) ≤ 2 * s' := by linarith only [hA₀_hi, hs'_lo]
        have h2 : 2 * s' ≤ Real.exp (s' / 2) := by
          have := Real.sum_le_exp_of_nonneg (show 0 ≤ s' / 2 by positivity) 3
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          nlinarith only [this, hs'_lo]
        calc
          (A₀ + 1 : ℝ) ^ 2 ≤ (Real.exp (s' / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) (h1.trans h2) 2
          _ = Real.exp s' := by rw [← Real.exp_natCast_mul]; congr 1; ring
      have hLne_sum_le2 : ∀ J : Finset (Fin l),
          ∑ Lne ∈ (Finset.univ \ J).powerset, (α_Lne * ((A₀ + 1 : ℝ) ^ 2)) ^ Lne.card ≤ 2 := by
        intro J
        set β : ℝ := α_Lne * ((A₀ + 1 : ℝ) ^ 2)
        have hβ_le : β ≤ 1 / (2 * (l : ℝ)) := by
          dsimp only [β, α_Lne]
          have h1 : Real.exp (-(1 / 4000 : ℝ) * Real.log (l : ℝ) * s') * (A₀ + 1 : ℝ) ^ 2
              ≤ Real.exp (-(1 / 4000 : ℝ) * Real.log (l : ℝ) * s' + s') := by
            rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left hA₀_p1 (Real.exp_pos _).le
          have h2 : Real.exp (-(1 / 4000 : ℝ) * Real.log (l : ℝ) * s' + s') ≤ Real.exp (-2 * Real.log (l : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            nlinarith only [hlogl, hs'_lo]
          have h3 : Real.exp (-2 * Real.log (l : ℝ)) ≤ 1 / (2 * (l : ℝ)) := by
            have heq : Real.exp (-2 * Real.log (l : ℝ)) = 1 / ((l : ℝ) ^ 2) := by
              rw [show -2 * Real.log (l : ℝ) = -(2 * Real.log (l : ℝ)) by ring, Real.exp_neg,
                mul_comm, Real.exp_mul, Real.exp_log hl_pos, one_div]; norm_cast
            rw [heq]
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
            nlinarith only [hl2]
          linarith only [h1, h2, h3]
        -- `∑_{Lne ⊆ T} β^{|Lne|} = (1 + β)^{|T|} ≤ (1 + 1/(2l))^l ≤ exp(1/2) ≤ 2`!
        have hsum_pow : ∑ Lne ∈ (Finset.univ \ J).powerset, β ^ Lne.card = (1 + β) ^ (Finset.univ \ J).card := by
          have h1 : ∑ Lne ∈ (Finset.univ \ J).powerset, β ^ Lne.card
              = ∑ r ∈ Finset.range ((Finset.univ \ J).card + 1), ((Finset.univ \ J).card.choose r) • β ^ r :=
            Finset.sum_powerset_apply_card (f := fun r => β ^ r)
          rw [h1, add_comm 1 β, add_pow]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [nsmul_eq_mul, one_pow, mul_one]; ring
        rw [hsum_pow]
        have hcard_le : (Finset.univ \ J).card ≤ l := by
          calc (Finset.univ \ J).card ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = l := Fintype.card_fin l
        calc
          (1 + β) ^ (Finset.univ \ J).card
              ≤ (1 + 1 / (2 * (l : ℝ))) ^ l := by
                calc (1 + β) ^ (Finset.univ \ J).card
                    ≤ (1 + 1 / (2 * (l : ℝ))) ^ (Finset.univ \ J).card :=
                      pow_le_pow_left₀ (by dsimp only [β]; positivity) (by linarith) _
                  _ ≤ (1 + 1 / (2 * (l : ℝ))) ^ l :=
                      pow_le_pow_right₀ (by linarith [show 0 ≤ 1 / (2 * (l : ℝ)) by positivity]) hcard_le
          _ ≤ (Real.exp (1 / (2 * (l : ℝ)))) ^ l :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (2 * (l : ℝ)))]) l
          _ = Real.exp (1 / 2) := by
                rw [← Real.exp_natCast_mul]; congr 1; field_simp [hl_pos.ne']
          _ ≤ 2 := by
                have h := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
                linarith
      have hJ_sum_le :
          ∑ J ∈ (Finset.univ : Finset (Fin l)).powerset, excFactor J.card * ((A₀ + 1 : ℝ) ^ (2 * J.card))
            ≤ 2 * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)) := by
        rw [Finset.sum_powerset_apply_card (f := fun r => excFactor r * ((A₀ + 1 : ℝ) ^ (2 * r)))]
        simp only [Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_range_succ']
        simp only [nsmul_eq_mul, Nat.choose_zero_right, Nat.cast_one, mul_zero, pow_zero, mul_one, excFactor, ↓reduceIte]
        have htail :
            ∑ r ∈ Finset.range l,
                ((l.choose (r + 1) : ℝ) * (excFactor (r + 1) * (A₀ + 1 : ℝ) ^ (2 * (r + 1))))
              ≤ Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)) := by
          have hterm : ∀ r ∈ Finset.range l,
              (l.choose (r + 1) : ℝ) * (excFactor (r + 1) * (A₀ + 1 : ℝ) ^ (2 * (r + 1)))
                ≤ (1 / 2 : ℝ) ^ (r + 1) * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)) := by
            intro r hr
            set rJ : ℕ := r + 1
            have hrJ_pos : (0 : ℝ) < (rJ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
            have hch_le : (l.choose rJ : ℝ) ≤ Real.exp ((rJ : ℝ) * Real.log (Real.exp 1 * (l : ℝ) / (rJ : ℝ))) := by
              -- `l.choose rJ ≤ l^rJ / rJ! ≤ (e l / rJ)^rJ`:
              have h1 : (l.choose rJ : ℝ) ≤ (l : ℝ) ^ rJ / (rJ.factorial : ℝ) := by
                have hnat : l.choose rJ * rJ.factorial ≤ l ^ rJ := by
                  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
                  exact Nat.descFactorial_le_pow l rJ
                have hR : (l.choose rJ : ℝ) * (rJ.factorial : ℝ) ≤ (l : ℝ) ^ rJ := by exact_mod_cast hnat
                exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos rJ))).mpr hR
              have hfac : ((rJ : ℝ) / Real.exp 1) ^ rJ ≤ (rJ.factorial : ℝ) := by
                have h2 := Real.pow_div_factorial_le_exp (rJ : ℝ) hrJ_pos.le rJ
                have h3 : (rJ : ℝ) ^ rJ / Real.exp (rJ : ℝ) ≤ (rJ.factorial : ℝ) := by
                  rw [div_le_iff₀ (Real.exp_pos _)]
                  have hmul := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) rJ.factorial)
                  rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr (Nat.factorial_pos rJ)).ne'] at hmul
                  linarith
                have h4 : ((rJ : ℝ) / Real.exp 1) ^ rJ = (rJ : ℝ) ^ rJ / Real.exp (rJ : ℝ) := by
                  rw [div_pow, ← Real.exp_natCast_mul, mul_one]
                linarith
              calc
                (l.choose rJ : ℝ) ≤ (l : ℝ) ^ rJ / ((rJ : ℝ) / Real.exp 1) ^ rJ :=
                  h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac)
                _ = (Real.exp 1 * (l : ℝ) / (rJ : ℝ)) ^ rJ := by
                      rw [← div_pow]; congr 1; field_simp [hrJ_pos.ne', (Real.exp_pos 1).ne']
                _ = Real.exp ((rJ : ℝ) * Real.log (Real.exp 1 * (l : ℝ) / (rJ : ℝ))) := by
                      rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
            have hA₀_pow : (A₀ + 1 : ℝ) ^ (2 * rJ) ≤ Real.exp ((rJ : ℝ) * s') := by
              rw [pow_mul]
              calc ((A₀ + 1 : ℝ) ^ 2) ^ rJ ≤ (Real.exp s') ^ rJ := pow_le_pow_left₀ (by positivity) hA₀_p1 rJ
                _ = Real.exp ((rJ : ℝ) * s') := by rw [← Real.exp_natCast_mul]
            have hdec := v3TwoLayerNear_log_decouple (M₀ := (M₀ : ℝ)) hrJ_pos hs'_pos hl_pos hz_pos (by dsimp only [z]; rw [hv_eq]; field_simp [hl_pos.ne', hs'_pos.ne'])
            have hlog_e2 : Real.log (Real.exp 1 * (l : ℝ) / (rJ : ℝ)) ≤ 1 + Real.log (2 * (l : ℝ) / (rJ : ℝ)) := by
              have h1 : Real.exp 1 * (l : ℝ) / (rJ : ℝ) ≤ Real.exp 1 * (2 * (l : ℝ) / (rJ : ℝ)) := by
                have hdiv_pos : (0 : ℝ) < (l : ℝ) / (rJ : ℝ) := div_pos hl_pos hrJ_pos
                have h12 : (1 : ℝ) * (Real.exp 1 * ((l : ℝ) / (rJ : ℝ))) ≤ 2 * (Real.exp 1 * ((l : ℝ) / (rJ : ℝ))) := by
                  nlinarith [Real.exp_pos (1 : ℝ), hdiv_pos]
                linarith only [h12, (show Real.exp 1 * (l : ℝ) / (rJ : ℝ) = Real.exp 1 * ((l : ℝ) / (rJ : ℝ)) by ring),
                  (show Real.exp 1 * (2 * (l : ℝ) / (rJ : ℝ)) = 2 * (Real.exp 1 * ((l : ℝ) / (rJ : ℝ))) by ring)]
              have h2 := Real.log_le_log (by positivity) h1
              rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at h2
              exact h2
            have he1_ge : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have hM0_coeff : (1 / 20 + 1 / 1000 : ℝ) * (2 * (M₀ : ℝ) / Real.exp 1) ≤ (4 / 100 : ℝ) * (M₀ : ℝ) := by
              have hdiv : 2 * (M₀ : ℝ) / Real.exp 1 ≤ 2 * (M₀ : ℝ) / (27 / 10 : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) he1_ge
              linarith only [hdiv, hM0_posR]
            dsimp only [excFactor]
            have hrJ_ne : rJ ≠ 0 := Nat.succ_ne_zero r
            simp only [hrJ_ne, ↓reduceIte]
            calc
              (l.choose rJ : ℝ) * (Real.exp (5 * (rJ : ℝ) * s'
                  - (9 / 10 : ℝ) * (rJ : ℝ) * s' * Real.log (1 / z)
                  + (1 / 20 : ℝ) * (rJ : ℝ) * s' * Real.log (2 * (l : ℝ) / (rJ : ℝ))) * (A₀ + 1 : ℝ) ^ (2 * rJ))
                  ≤ Real.exp ((rJ : ℝ) * Real.log (Real.exp 1 * (l : ℝ) / (rJ : ℝ)))
                      * (Real.exp (5 * (rJ : ℝ) * s' - (9 / 10 : ℝ) * (rJ : ℝ) * s' * Real.log (1 / z)
                          + (1 / 20 : ℝ) * (rJ : ℝ) * s' * Real.log (2 * (l : ℝ) / (rJ : ℝ)))
                        * Real.exp ((rJ : ℝ) * s')) := by gcongr
              _ = Real.exp ((rJ : ℝ) * Real.log (Real.exp 1 * (l : ℝ) / (rJ : ℝ))
                    + 6 * (rJ : ℝ) * s' - (9 / 10 : ℝ) * (rJ : ℝ) * s' * Real.log (1 / z)
                    + (1 / 20 : ℝ) * (rJ : ℝ) * s' * Real.log (2 * (l : ℝ) / (rJ : ℝ))) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp (-(rJ : ℝ) + (4 / 100 : ℝ) * (M₀ : ℝ)) := by
                    refine Real.exp_le_exp.mpr ?_
                    have hlog_pos : 0 ≤ Real.log (2 * (l : ℝ) / (rJ : ℝ)) := by
                      apply Real.log_nonneg
                      rw [one_le_div hrJ_pos]
                      have hrJ_le : (rJ : ℝ) ≤ (l : ℝ) := by
                        have : r + 1 ≤ l := by have := Finset.mem_range.mp hr; omega
                        exact_mod_cast this
                      linarith
                    have hch_s : (rJ : ℝ) * Real.log (Real.exp 1 * (l : ℝ) / (rJ : ℝ))
                        ≤ (rJ : ℝ) + (1 / 1000 : ℝ) * ((rJ : ℝ) * s' * Real.log (2 * (l : ℝ) / (rJ : ℝ))) := by
                      have h1 := mul_le_mul_of_nonneg_left hlog_e2 hrJ_pos.le
                      have h2 : (rJ : ℝ) * Real.log (2 * (l : ℝ) / (rJ : ℝ))
                          ≤ (1 / 1000 : ℝ) * ((rJ : ℝ) * s' * Real.log (2 * (l : ℝ) / (rJ : ℝ))) := by
                        have h10 : (1 : ℝ) ≤ (1 / 1000 : ℝ) * s' := by linarith only [hs'_lo]
                        have hrl : 0 ≤ (rJ : ℝ) * Real.log (2 * (l : ℝ) / (rJ : ℝ)) := mul_nonneg hrJ_pos.le hlog_pos
                        have hrew : (1 / 1000 : ℝ) * ((rJ : ℝ) * s' * Real.log (2 * (l : ℝ) / (rJ : ℝ)))
                            = ((1 / 1000 : ℝ) * s') * ((rJ : ℝ) * Real.log (2 * (l : ℝ) / (rJ : ℝ))) := by ring
                        rw [hrew]; nlinarith only [h10, hrl]
                      linarith only [h1, h2]
                    have hrs_pos : 0 < (rJ : ℝ) * s' := mul_pos hrJ_pos hs'_pos
                    have hrlz : 100 * ((rJ : ℝ) * s') ≤ (rJ : ℝ) * s' * Real.log (1 / z) := by
                      nlinarith only [hlog_inv_z, hrs_pos]
                    have hrJ_le_rs : (rJ : ℝ) ≤ (1 / 10000 : ℝ) * ((rJ : ℝ) * s') := by
                      nlinarith only [hs'_lo, hrJ_pos]
                    linarith only [hch_s, hdec, hM0_coeff, hrlz, hrJ_le_rs, hrs_pos]
              _ = (Real.exp (-1)) ^ rJ * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)) := by
                    rw [Real.exp_add, ← Real.exp_natCast_mul]; congr 1; congr 1; ring
              _ ≤ (1 / 2 : ℝ) ^ rJ * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)) := by
                    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le ?_ rJ) (Real.exp_pos _).le
                    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
                    linarith only [he1_ge]
          calc
            ∑ r ∈ Finset.range l,
                ((l.choose (r + 1) : ℝ) * (excFactor (r + 1) * (A₀ + 1 : ℝ) ^ (2 * (r + 1))))
                ≤ ∑ r ∈ Finset.range l, (1 / 2 : ℝ) ^ (r + 1) * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)) :=
                  Finset.sum_le_sum hterm
            _ = ((1 / 2 : ℝ) * ∑ r ∈ Finset.range l, (1 / 2 : ℝ) ^ r) * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)) := by
                  rw [← Finset.sum_mul, Finset.mul_sum]
                  congr 1; refine Finset.sum_congr rfl fun r _ => by rw [pow_succ]; ring
            _ ≤ 1 * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l := by positivity
                  have hrew : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ l - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ l := by ring
                  linarith only [hrew, hnn]
            _ = Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)) := one_mul _
        have h1_le : (1 : ℝ) ≤ Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)) := Real.one_le_exp (by positivity)
        linarith only [htail, h1_le]
      -- Combine `hsum_JL_outer`, `hLne_sum_le2`, `hJ_sum_le`:
      have hcomb_JL :
          ∑ J ∈ (Finset.univ : Finset (Fin l)).powerset,
              (excFactor J.card * ((A₀ + 1 : ℝ) ^ (2 * J.card)))
                * ∑ Lne ∈ (Finset.univ \ J).powerset, (α_Lne * ((A₀ + 1 : ℝ) ^ 2)) ^ Lne.card
            ≤ 4 * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)) := by
        calc
          _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin l)).powerset,
                (excFactor J.card * ((A₀ + 1 : ℝ) ^ (2 * J.card))) * 2 :=
              Finset.sum_le_sum fun J _ =>
                mul_le_mul_of_nonneg_left (hLne_sum_le2 J) (by dsimp only [excFactor]; split_ifs <;> positivity)
          _ = (∑ J ∈ (Finset.univ : Finset (Fin l)).powerset,
                excFactor J.card * ((A₀ + 1 : ℝ) ^ (2 * J.card))) * 2 := (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ))) * 2 := mul_le_mul_of_nonneg_right hJ_sum_le (by norm_num)
          _ = 4 * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)) := by ring
      have hpref_nn : 0 ≤ hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
          * Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ)) := by
        have : 0 ≤ hFactor H := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
        positivity
      calc
        ∑ de ∈ activeDE, fiberWeight H M₀ de.1 de.2
            ≤ hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                * Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ))
                * (4 * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ))) :=
              hsum_JL_outer.trans (mul_le_mul_of_nonneg_left hcomb_JL hpref_nn)
        _ = hFactor H * (4 * Real.exp (40 * s'))
              * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀) * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))) := by
              rw [show Real.exp (40 * s' + (101 / 100 : ℝ) * (M₀ : ℝ))
                  = Real.exp (40 * s') * Real.exp ((101 / 100 : ℝ) * (M₀ : ℝ)) from Real.exp_add _ _]
              have h105 : Real.exp ((101 / 100 : ℝ) * (M₀ : ℝ)) * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ))
                  = Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ)) := by
                rw [← Real.exp_add]; congr 1; ring
              calc
                hFactor H * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀))
                    * (Real.exp (40 * s') * Real.exp ((101 / 100 : ℝ) * (M₀ : ℝ)))
                    * (4 * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)))
                    = hFactor H * (4 * Real.exp (40 * s'))
                        * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀)
                            * (Real.exp ((101 / 100 : ℝ) * (M₀ : ℝ)) * Real.exp ((4 / 100 : ℝ) * (M₀ : ℝ)))) := by ring
                _ = _ := by rw [h105]
    -- Sum `hM0_pos` over `validM0.erase 0 ⊆ Finset.Icc 1 v` via `v3TwoLayerNear_M0_series_le`!
    have hM0_sum :
        ∑ M₀ ∈ validM0.erase 0, ∑ de ∈ validDE, fiberWeight H M₀ de.1 de.2
          ≤ hFactor H * (40 * Real.exp (40 * s')) := by
      have hsub_Icc : validM0.erase 0 ⊆ Finset.Icc 1 v := by
        intro M₀ hM₀
        have hne : M₀ ≠ 0 := (Finset.mem_erase.mp hM₀).1
        have hlt : M₀ < v + 1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hM₀).2).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hH_nn : 0 ≤ hFactor H := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
      calc
        ∑ M₀ ∈ validM0.erase 0, ∑ de ∈ validDE, fiberWeight H M₀ de.1 de.2
            ≤ ∑ M₀ ∈ validM0.erase 0,
                hFactor H * (4 * Real.exp (40 * s'))
                  * ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀) * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))) :=
              Finset.sum_le_sum hM0_pos
        _ = hFactor H * (4 * Real.exp (40 * s'))
              * ∑ M₀ ∈ validM0.erase 0,
                  ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀) * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ hFactor H * (4 * Real.exp (40 * s'))
              * ∑ M₀ ∈ Finset.Icc 1 v,
                  ((M₀.factorial : ℝ) / ((10 * (M₀ : ℝ)) ^ M₀) * Real.exp ((105 / 100 : ℝ) * (M₀ : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ => by positivity) (by positivity)
        _ ≤ hFactor H * (4 * Real.exp (40 * s')) * 10 :=
              mul_le_mul_of_nonneg_left (v3TwoLayerNear_M0_series_le v) (by positivity)
        _ = hFactor H * (40 * Real.exp (40 * s')) := by ring
    have hH_nn : 0 ≤ hFactor H := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (40 * s') := Real.one_le_exp (by positivity)
    calc
      ∑ de ∈ validDE, fiberWeight H 0 de.1 de.2
          + ∑ M₀ ∈ validM0.erase 0, ∑ de ∈ validDE, fiberWeight H M₀ de.1 de.2
          ≤ hFactor H + hFactor H * (40 * Real.exp (40 * s')) := add_le_add hM0_zero hM0_sum
      _ ≤ hFactor H * Real.exp (40 * s') + hFactor H * (40 * Real.exp (40 * s')) := by
            have := mul_le_mul_of_nonneg_left h1_le_exp hH_nn; linarith only [this]
      _ = hFactor H * (41 * Real.exp (40 * s')) := by ring
  -- Final step: Sum `hfixedH` over `H ∈ validH` using `v3TwoLayerNear_H_sum_le`!
  rw [hsum_fibers]
  have hHsum := v3TwoLayerNear_H_sum_le hl (by linarith) hA₀_l u hσ_hi
  calc
    ∑ H ∈ validH, ∑ M₀ ∈ validM0, ∑ de ∈ validDE, fiberWeight H M₀ de.1 de.2
        ≤ ∑ H ∈ validH, hFactor H * (41 * Real.exp (40 * s')) := Finset.sum_le_sum hfixedH
    _ = (∑ H ∈ validH, hFactor H) * (41 * Real.exp (40 * s')) := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * (41 * Real.exp (40 * s')) := mul_le_mul_of_nonneg_right hHsum (by positivity)
    _ = 82 * Real.exp (40 * s') := by ring
    _ ≤ Real.exp (5 * s') * Real.exp (40 * s') := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have := Real.add_one_le_exp (5 * s'); linarith only [this, hs'_lo]
    _ = Real.exp (45 * s') := by rw [← Real.exp_add]; congr 1; ring

end ChiGnpE2E
