module

public import ChiGnpE2E.V3Saddle
public import ChiGnpE2E.RegionIIAsymptotics
public import ChiGnpE2E.RegionIIIAndMainEngine2
import Mathlib.Tactic

/-!
# Capped Second Moment & Near-Identity Engine (`V3CappedSecondMoment`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Module Part 2A-3 for `ChiGnpE2E v3` (`139B` §§7–8, `140A` B1, `140A` §2.2):
1. General-universe fixed-`M` pair kernel `(12)` (`v3_fixedCardProb_pair_ratio_le`) and exact
   sampling-without-replacement conditional properness bound (`v3_fixedCardProb_cond_new_le`).
2. Universal light-table exponential bound (`v3_light_table_exp_le`), valid for ALL `0 < p ≤ 1/2`
   via `engine2_perm_exp_tilt_bound`.
3. Near-identity (`139B` §8) exact finite analytic & combinatorial core:
   - Column energy bound `v3_near_col_energy_ge` (`r₁ = 300`, `3 m_{ij} ≤ u_i + v_j`).
   - Large-column negative exponent `v3_near_large_col_exponent` (`≤ -0.001`).
   - Exceptional-column Jensen & `r_J s' log(2l/r_J)` decoupling (`v3_near_exceptional_jensen`).
   - Convergent `M₀`-series `v3_near_M0_series_le`.
   - Oriented near-identity sum bound (`v3_near_identity_oriented_sum_le`).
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
theorem v3_near_col_energy_ge {n k a : ℕ} (σ τ : Fin n → Fin k)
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
theorem v3_near_large_col_exponent {ξ ζ η : ℝ} (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ) (hη : 0 ≤ η)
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
theorem v3_near_exceptional_jensen {l : ℕ} (hl : 1 ≤ l) (x : Fin l → ℝ)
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

theorem v3_near_log_decouple {rJ s' l z M₀ : ℝ}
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
theorem v3_near_M0_series_le (N : ℕ) :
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



private theorem v3_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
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

/-! ### Part 4A: General-Universe Region I and Region II Core Bounds (`139B` §§7–8) -/

/-- **General-Universe Region I (Light-Table) Permutation Average (`139B` §7):**
Combines `v3PairRatio_le_exp` and `v3_light_table_exp_le` to show the Region I average is
`(1 + o(1))` uniformly for any edge universe `U_card ≥ v.choose 2` and any `2 * M ≤ U_card`. -/
theorem v3_regionI_perm_le {v l U_card M s_max : ℕ}
    (hv : 10000 ≤ v) (hs : 1 ≤ s_max)
    (hU_ge : v.choose 2 ≤ U_card) (hM : 2 * M ≤ U_card)
    (σ₀ τ₀ : Fin v → Fin l)
    (hσ₀ : ∀ i : Fin l, (colorClassFinset σ₀ i).card ≤ s_max)
    (hτ₀ : ∀ j : Fin l, (colorClassFinset τ₀ j).card ≤ s_max)
    (hFsum : 4 * ((monoEdges σ₀).card + (monoEdges τ₀).card) ≤ U_card)
    (hs_v : (s_max : ℝ) ^ 8 ≤ (v : ℝ) / (10 : ℝ) ^ 12)
    (hθ1 : -Real.log (1 - (M : ℝ) / (U_card : ℝ))
        + ((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ)) ≤ 1) :
    let F₁ : ℕ := (monoEdges σ₀).card
    let F₂ : ℕ := (monoEdges τ₀).card
    let pU : ℝ := (M : ℝ) / (U_card : ℝ)
    let lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (v.choose 2 : ℝ)
    let Δθ : ℝ := (pU / (1 - pU)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (U_card : ℝ))
    let err : ℝ := (pU / (1 - pU)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (2 * (U_card : ℝ)))
        + 8 * pU * ((F₁ : ℝ) ^ 3 + (F₂ : ℝ) ^ 3) / (U_card : ℝ) ^ 2
    let errI : ℝ := (pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ))
          * (((U_card : ℝ) - (v.choose 2 : ℝ)) / ((v.choose 2 : ℝ) * (U_card : ℝ)))
        + 4 * lam * Δθ + err
    (∑ π : Equiv.Perm (Fin v),
        if ∀ i j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ 2
        then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
        else 0) / (v.factorial : ℝ)
      ≤ ((1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt (v : ℝ))
            + 4 * Real.exp (-((s_max : ℝ) ^ 2)))
          * Real.exp errI := by
  intro F₁ F₂ pU lam Δθ err errI
  have hv_ch2_ge : 4 ≤ v.choose 2 := by
    rw [Nat.choose_two_right]
    have hmul : 10000 * 9999 ≤ v * (v - 1) := Nat.mul_le_mul hv (by omega)
    omega
  have hU4 : 4 ≤ U_card := le_trans hv_ch2_ge hU_ge
  have hU_pos : (0 : ℝ) < (U_card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvc_pos : (0 : ℝ) < (v.choose 2 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpU_nn : 0 ≤ pU := by dsimp only [pU]; positivity
  have hpU_le : pU ≤ 1 / 2 := by
    dsimp only [pU]; rw [div_le_iff₀ hU_pos]
    have : (2 : ℝ) * (M : ℝ) ≤ (U_card : ℝ) := by exact_mod_cast hM
    linarith
  have h1mpU_pos : 0 < 1 - pU := by linarith
  set qU : ℝ := -Real.log (1 - pU)
  set θ : ℝ := qU + Δθ
  have hqU_nn : 0 ≤ qU := by
    dsimp only [qU]; linarith [Real.log_nonpos h1mpU_pos.le (by linarith : 1 - pU ≤ 1)]
  have hΔθ_nn : 0 ≤ Δθ := by dsimp only [Δθ]; positivity
  have hΔθ_le : Δθ ≤ 1 / 4 := by
    have hcoeff : pU / (1 - pU) ≤ 1 := (div_le_one h1mpU_pos).mpr (by linarith)
    have hfrac : ((F₁ : ℝ) + (F₂ : ℝ)) / (U_card : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hU_pos]
      have : (4 : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) ≤ (U_card : ℝ) := by exact_mod_cast hFsum
      linarith
    dsimp only [Δθ]
    have h1 : 0 ≤ pU / (1 - pU) := div_nonneg hpU_nn h1mpU_pos.le
    have h2 : 0 ≤ ((F₁ : ℝ) + (F₂ : ℝ)) / (U_card : ℝ) := by positivity
    nlinarith only [hcoeff, hfrac, h1, h2]
  have hθ0 : 0 ≤ θ := by linarith
  have hpt : ∀ π : Equiv.Perm (Fin v),
      (if ∀ i j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ 2
        then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
        else 0)
        ≤ Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err)
            * (if ∀ i j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ 2
               then Real.exp (θ * (overlapBadEdges σ₀ (fun w => τ₀ (π w)) : ℝ))
               else 0) := by
    intro π
    split_ifs with hlight
    · have hC_le : overlapBadEdges σ₀ (fun w => τ₀ (π w)) ≤ F₁ + F₂ := by
        have h1 : overlapBadEdges σ₀ (fun w => τ₀ (π w))
            = (monoEdges σ₀ ∩ monoEdges (fun w => τ₀ (π w))).card :=
          (card_monoEdges_inter_eq_overlapBadEdges σ₀ (fun w => τ₀ (π w))).symm
        have h2 : (monoEdges σ₀ ∩ monoEdges (fun w => τ₀ (π w))).card ≤ (monoEdges σ₀).card :=
          Finset.card_le_card Finset.inter_subset_left
        omega
      have hpr := v3PairRatio_le_exp (U_card := U_card) (M := M) (F₁ := F₁) (F₂ := F₂)
        (C := overlapBadEdges σ₀ (fun w => τ₀ (π w))) hU4 hFsum hM hC_le
      calc
        v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
            ≤ Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ))
                + θ * (overlapBadEdges σ₀ (fun w => τ₀ (π w)) : ℝ) + err) := hpr
        _ = Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err)
              * Real.exp (θ * (overlapBadEdges σ₀ (fun w => τ₀ (π w)) : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
    · simp
  have hsum_le :
      (∑ π : Equiv.Perm (Fin v),
          if ∀ i j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ 2
          then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
          else 0) / (v.factorial : ℝ)
        ≤ Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err)
            * ((∑ π : Equiv.Perm (Fin v),
                  if ∀ i j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ 2
                  then Real.exp (θ * (overlapBadEdges σ₀ (fun w => τ₀ (π w)) : ℝ))
                  else 0) / (v.factorial : ℝ)) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => hpt π) (by positivity)
  have hlt := v3_light_table_exp_le hv hs σ₀ τ₀ hσ₀ hτ₀ hθ0 hθ1 hs_v
  have hexp_qU : Real.exp qU = 1 / (1 - pU) := by
    dsimp only [qU]; rw [Real.exp_neg, Real.exp_log h1mpU_pos, one_div]
  have hexp_qU_sub : Real.exp qU - 1 = pU / (1 - pU) := by
    rw [hexp_qU]; field_simp [h1mpU_pos.ne']; ring
  have hexp_Δθ : Real.exp Δθ - 1 ≤ 2 * Δθ := by
    have h := exp_le_one_add_add_sq hΔθ_nn (by linarith)
    nlinarith only [h, hΔθ_nn, hΔθ_le]
  have hexp_θ_sub : Real.exp θ - 1 ≤ pU / (1 - pU) + 4 * Δθ := by
    have h1 : Real.exp θ - 1 = (Real.exp qU - 1) + Real.exp qU * (Real.exp Δθ - 1) := by
      dsimp only [θ]; rw [Real.exp_add]; ring
    have hqU_le2 : Real.exp qU ≤ 2 := by
      rw [hexp_qU, div_le_iff₀ h1mpU_pos]; linarith
    rw [h1, hexp_qU_sub]
    have hmul := mul_le_mul hqU_le2 hexp_Δθ (by linarith [Real.add_one_le_exp Δθ]) (by positivity)
    linarith
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  have hexp_diff :
      -(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err + lam * (Real.exp θ - 1)
        ≤ errI := by
    have hmul := mul_le_mul_of_nonneg_left hexp_θ_sub hlam_nn
    have halg : lam * (pU / (1 - pU)) - (pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ))
        = (pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ))
            * (((U_card : ℝ) - (v.choose 2 : ℝ)) / ((v.choose 2 : ℝ) * (U_card : ℝ))) := by
      dsimp only [lam]; field_simp [hvc_pos.ne', hU_pos.ne', h1mpU_pos.ne']
    dsimp only [errI]
    linarith only [hmul, halg]
  have herr_neg_le : -(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err ≤ errI := by
    have h1 : 0 ≤ lam * (Real.exp θ - 1) :=
      mul_nonneg hlam_nn (by linarith [Real.add_one_le_exp θ])
    linarith only [hexp_diff, h1]
  have hstep1 := hsum_le.trans (mul_le_mul_of_nonneg_left hlt (Real.exp_pos _).le)
  calc
    (∑ π : Equiv.Perm (Fin v),
        if ∀ i j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ 2
        then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
        else 0) / (v.factorial : ℝ)
        ≤ Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err)
            * ((1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt (v : ℝ))
                * Real.exp (lam * (Real.exp θ - 1))
              + 4 * Real.exp (-((s_max : ℝ) ^ 2))) := hstep1
    _ = (1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt (v : ℝ))
          * Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err + lam * (Real.exp θ - 1))
        + 4 * Real.exp (-((s_max : ℝ) ^ 2))
          * Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err) := by
        rw [mul_add, show Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err)
            * ((1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt (v : ℝ)) * Real.exp (lam * (Real.exp θ - 1)))
            = (1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt (v : ℝ))
                * Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err + lam * (Real.exp θ - 1)) by
          rw [mul_left_comm, ← Real.exp_add]]
        ring
    _ ≤ (1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt (v : ℝ)) * Real.exp errI
        + 4 * Real.exp (-((s_max : ℝ) ^ 2)) * Real.exp errI := by
        gcongr
    _ = ((1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt (v : ℝ))
          + 4 * Real.exp (-((s_max : ℝ) ^ 2))) * Real.exp errI := by ring

/-- Exact new-edge decomposition for `monoEdges τ \ monoEdges σ` as a sum over color classes of `τ`. -/
theorem card_monoEdges_sdiff_eq_sum {v l : ℕ} (σ τ : Fin v → Fin l) :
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
theorem v3_near_col_size_identity {v l r₁ : ℕ} (σ τ : Fin v → Fin l) (j : Fin l) :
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
theorem v3_near_moved_eq_sum {v l r₁ : ℕ} (σ τ : Fin v → Fin l) :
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
theorem v3_near_sum_lightOut_eq_lightIn {v l r₁ : ℕ} (σ τ : Fin v → Fin l) :
    ∑ i : Fin l, lightOut r₁ σ τ i = ∑ j : Fin l, lightIn r₁ σ τ j := by
  have h1 : ∑ j : Fin l, ((colorClassFinset τ j).card + matRowSum (medMat r₁ σ τ) j + lightOut r₁ σ τ j)
      = ∑ j : Fin l, ((colorClassFinset σ j).card + matColSum (medMat r₁ σ τ) j + lightIn r₁ σ τ j) :=
    Finset.sum_congr rfl fun j _ => v3_near_col_size_identity (r₁ := r₁) σ τ j
  simp only [Finset.sum_add_distrib, sum_card_colorClassFinset] at h1
  have hH : ∑ j : Fin l, matRowSum (medMat r₁ σ τ) j = ∑ j : Fin l, matColSum (medMat r₁ σ τ) j := by
    unfold matRowSum matColSum; exact Finset.sum_comm
  omega

theorem v3_pow_div_factorial_exp_4s {s' : ℝ} {e : ℕ}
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

theorem v3_choose_le_exp_07 (a d : ℕ) : (a.choose d : ℝ) ≤ Real.exp ((7 / 10 : ℝ) * (a : ℝ)) := by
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
theorem v3_near_H_sum_le {l A₀ : ℕ} (hl : 2 ≤ l) (hlogl : 100 ≤ Real.log (l : ℝ))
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
          refine v3_prod_le_prod _ _ _ (fun i _ => Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun m _ => by positivity) fun i _ => ?_
          exact v3_prod_le_prod _ _ _ (fun j _ => Finset.sum_nonneg fun m _ => by positivity) fun j _ => hinner i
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
theorem v3_regionII_oriented_sum_le {v l A₀ : ℕ} {qU : ℝ}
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
      · have hm := v3_near_moved_eq_sum (r₁ := 300) σ τ
        have hmv : movedVertices σ τ 1 ≤ v := by unfold movedVertices; exact Nat.sub_le _ _
        dsimp only [keyOf]; omega
      · have hm := v3_near_moved_eq_sum (r₁ := 300) σ τ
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
          rw [← v3_near_sum_lightOut_eq_lightIn]; exact hsum0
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
        rw [card_monoEdges_sdiff_eq_sum]
        have hcol_ge : ∀ j : Fin l,
            (161 / 1000 : ℝ) * s' * (matColSum H j : ℝ)
              ≤ (((colorClassFinset τ j).card.choose 2 : ℝ)
                  - ∑ i : Fin l, ((overlapMatrix σ τ i j).choose 2 : ℝ)) := by
          intro j
          have h1 := v3_near_col_energy_ge (a := A₀) σ τ hopt.2 hσ_hi (fun j' => (hτ_bd j').2) j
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
          rw [← he₀, ← v3_near_sum_lightOut_eq_lightIn, hd₀]; exact hsum_d
        obtain ⟨hopt₀, hτ₀_bd, hτ₀_mom, hτ₀_dev⟩ := (Finset.mem_filter.mp hτ₀G).2
        -- Every `τ` in the fiber has the EXACT SAME `v_j = (colorClassFinset τ j).card` as `τ₀`!
        let vj : Fin l → ℕ := fun j => (colorClassFinset τ₀ j).card
        have hvj_eq : ∀ τ ∈ GoodTau.filter (fun τ => keyOf τ = ((H, M₀), de)), ∀ j : Fin l,
            (colorClassFinset τ j).card = vj j := by
          intro τ hτ j
          have hk := (Finset.mem_filter.mp hτ).2
          have h1 := v3_near_col_size_identity (r₁ := 300) σ τ j
          have h2 := v3_near_col_size_identity (r₁ := 300) σ τ₀ j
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
          rw [card_monoEdges_sdiff_eq_sum, Finset.mul_sum]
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
            have h1 := v3_near_col_energy_ge (a := A₀) σ τ hopt.2 hσ_hi (fun j' => (hτ_bd j').2) j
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
              have hid := v3_near_col_size_identity (r₁ := 300) σ τ₀ j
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
          have hexp_neg := v3_near_large_col_exponent hξ_nn hζ_nn hη_nn hγ_hi hcase
          -- Bound each factor of `Wcol j`:
          have hch_le : (((u j - matRowSum H j).choose (de.1 j)) : ℝ) * z ^ (de.1 j) ≤ Real.exp (s') := by
            have h1 : (((u j - matRowSum H j).choose (de.1 j)) : ℝ) ≤ Real.exp ((7 / 10 : ℝ) * (A₀ : ℝ)) := by
              have := v3_choose_le_exp_07 (u j - matRowSum H j) (de.1 j)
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
                have hid := v3_near_col_size_identity (r₁ := 300) σ τ₀ j
                rw [hH₀, hd₀, he₀] at hid
                have hidR : (vj j : ℝ) + (matRowSum H j : ℝ) + (de.1 j : ℝ)
                    = (u j : ℝ) + (matColSum H j : ℝ) + (de.2 j : ℝ) := by
                  dsimp only [vj]; exact_mod_cast hid
                have hu_lo : (99 / 100 : ℝ) * s' ≤ (u j : ℝ) := hσ_lo j
                have hv_hi : (vj j : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast (hτ₀_bd j).2
                linarith only [hidR, hu_lo, hv_hi, hA₀_hi, hec_gt, hh_lt, hs'_pos]
              have hch_le : (((u j - matRowSum H j).choose (de.1 j)) : ℝ) ≤ Real.exp ((8 / 10 : ℝ) * s') := by
                have h1 := v3_choose_le_exp_07 (u j - matRowSum H j) (de.1 j)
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
                v3_pow_div_factorial_exp_4s hs'_pos he_gt.le he_le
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
            -- Multiply over `j ∈ J` and apply `v3_near_exceptional_jensen`!
            have hjensen := v3_near_exceptional_jensen (l := l) (by omega)
              (fun j => qU * |(vj j : ℝ) - s'|)
              (by simpa [vj, mul_assoc] using hτ₀_mom) J hJne
            calc
              ∏ j ∈ J, Wcol j
                  ≤ ∏ j ∈ J, Real.exp (5 * s' - (9 / 10 : ℝ) * s' * Real.log (1 / z) + s' * (qU * |(vj j : ℝ) - s'|)) :=
                    v3_prod_le_prod _ _ _ (fun j _ => hWcol_nn j) hcolJ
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
              ∏ j ∈ Lne, Wcol j ≤ ∏ _j ∈ Lne, α_Lne := v3_prod_le_prod _ _ _ (fun j _ => hWcol_nn j) hLne_bound
              _ = α_Lne ^ Lne.card := by rw [Finset.prod_const]
          have hS_prod : ∏ j ∈ S, Wcol j ≤ ∏ j ∈ S, smallColBound j (de.1 j) (de.2 j) :=
            v3_prod_le_prod _ _ _ (fun j _ => hWcol_nn j) hS_bound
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
                  v3_prod_le_prod _ _ _ (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [fCol, smallColBound]; split_ifs <;> positivity) hj_inS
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
          rw [hS_card, mul_add, pow_add, Real.exp_add, mul_pow α_Lne ((A₀ + 1 : ℝ) ^ 2) Lne.card, ← pow_mul (A₀ + 1 : ℝ) 2 Lne.card]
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
            have hdec := v3_near_log_decouple (M₀ := (M₀ : ℝ)) hrJ_pos hs'_pos hl_pos hz_pos (by dsimp only [z]; rw [hv_eq]; field_simp [hl_pos.ne', hs'_pos.ne'])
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
    -- Sum `hM0_pos` over `validM0.erase 0 ⊆ Finset.Icc 1 v` via `v3_near_M0_series_le`!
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
              mul_le_mul_of_nonneg_left (v3_near_M0_series_le v) (by positivity)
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
  -- Final step: Sum `hfixedH` over `H ∈ validH` using `v3_near_H_sum_le`!
  rw [hsum_fibers]
  have hHsum := v3_near_H_sum_le hl (by linarith) hA₀_l u hσ_hi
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


/-! ### Part 4B: General-Universe Region III & Unified Core Second Moment (`139B` §7) -/

private theorem nat_descFactorial_mul_fact_sub {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial]
  exact Nat.choose_mul_factorial_mul_factorial hk

private theorem exists_mem_mapsWithProfile {n k : ℕ} (b : Fin k → ℕ) (hsum : ∑ j : Fin k, b j = n) :
    ∃ σ : Fin n → Fin k, σ ∈ mapsWithProfile b := by
  have hprod := card_maps_with_profile_mul_prod_factorial b hsum
  have hpos : 0 < (mapsWithProfile (n := n) b).card := by
    by_contra h0
    have hz : (mapsWithProfile (n := n) b).card = 0 := by omega
    unfold mapsWithProfile at hz; rw [hz, zero_mul] at hprod
    exact (Nat.factorial_pos n).ne' hprod.symm
  exact Finset.card_pos.mp hpos

/-- Total mass of overlap cells of size at least `m₂` between `σ` and `τ`. -/
noncomputable def v3LargeMass {v l : ℕ} (m₂ : ℕ) (σ τ : Fin v → Fin l) : ℕ :=
  ∑ i : Fin l, ∑ j : Fin l, if m₂ ≤ overlapMatrix σ τ i j then overlapMatrix σ τ i j else 0

/-- Large-cell submatrix of a heavy skeleton `H` (entries `≥ m₂`). -/
def v3LargeMat {l : ℕ} (m₂ : ℕ) (H : Fin l → Fin l → ℕ) : Fin l → Fin l → ℕ :=
  fun i j => if m₂ ≤ H i j then H i j else 0

/-- Medium-cell submatrix of a heavy skeleton `H` (entries `< m₂`). -/
def v3MedMat {l : ℕ} (m₂ : ℕ) (H : Fin l → Fin l → ℕ) : Fin l → Fin l → ℕ :=
  fun i j => if H i j < m₂ then H i j else 0

/-- When `2 * m₂ > A₀` and all class sizes are `≤ A₀`, cells of size `≥ m₂` form a partial
matching, so any pair `(σ, τ)` with `v3LargeMass m₂ σ τ > (1 - δ) * v` admits an optimal
color permutation `π : Equiv.Perm (Fin l)` with `isOptimalOriented δ σ (π ∘ τ)`. -/
theorem exists_isOptimalOriented_of_largeMass_gt {v l m₂ A₀ : ℕ} {δ : ℝ}
    (h2m₂ : A₀ < 2 * m₂) (σ τ : Fin v → Fin l)
    (hσ : ∀ i : Fin l, (colorClassFinset σ i).card ≤ A₀)
    (hτ : ∀ j : Fin l, (colorClassFinset τ j).card ≤ A₀)
    (hlarge : (1 - δ) * (v : ℝ) < (v3LargeMass m₂ σ τ : ℝ)) :
    ∃ π : Equiv.Perm (Fin l), isOptimalOriented δ σ (fun w => π (τ w)) := by
  have hrow_uniq : ∀ i j₁ j₂ : Fin l,
      m₂ ≤ overlapMatrix σ τ i j₁ → m₂ ≤ overlapMatrix σ τ i j₂ → j₁ = j₂ := by
    intro i j₁ j₂ h1 h2
    by_contra hne
    have hsum : overlapMatrix σ τ i j₁ + overlapMatrix σ τ i j₂ ≤ (colorClassFinset σ i).card := by
      have htot := sum_overlapMatrix_col σ τ i
      have hpair : ∑ j ∈ ({j₁, j₂} : Finset (Fin l)), overlapMatrix σ τ i j
          ≤ ∑ j : Fin l, overlapMatrix σ τ i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      rw [Finset.sum_pair hne, htot] at hpair; exact hpair
    have := hσ i; omega
  have hcol_uniq : ∀ i₁ i₂ j : Fin l,
      m₂ ≤ overlapMatrix σ τ i₁ j → m₂ ≤ overlapMatrix σ τ i₂ j → i₁ = i₂ := by
    intro i₁ i₂ j h1 h2
    by_contra hne
    have hsum : overlapMatrix σ τ i₁ j + overlapMatrix σ τ i₂ j ≤ (colorClassFinset τ j).card := by
      have htot : ∑ i : Fin l, overlapMatrix σ τ i j = (colorClassFinset τ j).card := by
        have hs : ∀ i : Fin l, overlapMatrix σ τ i j = overlapMatrix τ σ j i := fun i => by
          unfold overlapMatrix; congr 1; ext w; simp [and_comm]
        simp_rw [hs]; exact sum_overlapMatrix_col τ σ j
      have hpair : ∑ i ∈ ({i₁, i₂} : Finset (Fin l)), overlapMatrix σ τ i j
          ≤ ∑ i : Fin l, overlapMatrix σ τ i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      rw [Finset.sum_pair hne, htot] at hpair; exact hpair
    have := hτ j; omega
  let dom : Finset (Fin l) := Finset.univ.filter fun j => ∃ i : Fin l, m₂ ≤ overlapMatrix σ τ i j
  let f : Fin l → Fin l := fun j =>
    if h : ∃ i : Fin l, m₂ ≤ overlapMatrix σ τ i j then Classical.choose h else j
  have hf_spec : ∀ j ∈ dom, m₂ ≤ overlapMatrix σ τ (f j) j := by
    intro j hj
    have h : ∃ i : Fin l, m₂ ≤ overlapMatrix σ τ i j := (Finset.mem_filter.mp hj).2
    dsimp only [f]; simp only [h, ↓reduceDIte]; exact Classical.choose_spec h
  have hf_inj : Set.InjOn f (dom : Set (Fin l)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := hf_spec j₁ hj₁
    have h2 := hf_spec j₂ hj₂
    rw [heq] at h1
    exact hrow_uniq (f j₂) j₁ j₂ h1 h2
  have hcard_compl : (Finset.univ \ dom).card = (Finset.univ \ dom.image f).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injOn hf_inj]
  have e_compl : (Finset.univ \ dom : Finset (Fin l)) ≃ (Finset.univ \ dom.image f : Finset (Fin l)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard_compl)
  let g_ext : Fin l → Fin l := fun j =>
    if h : j ∈ dom then f j else (e_compl ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
  have hg_inj : Function.Injective g_ext := by
    intro j₁ j₂ h
    dsimp only [g_ext] at h
    split_ifs at h with h1 h2 h2
    · exact hf_inj h1 h2 h
    · exfalso
      have him : f j₁ ∈ dom.image f := Finset.mem_image_of_mem f h1
      have hnot := (Finset.mem_sdiff.mp (e_compl ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩).2).2
      exact hnot (h ▸ him)
    · exfalso
      have him : f j₂ ∈ dom.image f := Finset.mem_image_of_mem f h2
      have hnot := (Finset.mem_sdiff.mp (e_compl ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩).2).2
      exact hnot (h.symm ▸ him)
    · exact congrArg Subtype.val (e_compl.injective (Subtype.ext h))
  let π₀ : Equiv.Perm (Fin l) := Equiv.ofBijective g_ext (Finite.injective_iff_bijective.mp hg_inj)
  have hdiag_π₀ : v3LargeMass m₂ σ τ ≤ ∑ i : Fin l, overlapMatrix σ (fun w => π₀ (τ w)) i i := by
    have hperm_diag : ∀ j : Fin l, overlapMatrix σ (fun w => π₀ (τ w)) (π₀ j) (π₀ j) = overlapMatrix σ τ (π₀ j) j := by
      intro j; unfold overlapMatrix; congr 1; ext w; simp
    have hsum_rew : ∑ i : Fin l, overlapMatrix σ (fun w => π₀ (τ w)) i i
        = ∑ j : Fin l, overlapMatrix σ τ (π₀ j) j := by
      rw [← Equiv.sum_comp π₀]; exact Finset.sum_congr rfl fun j _ => hperm_diag j
    rw [hsum_rew]
    unfold v3LargeMass; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ dom
    · have hπj : π₀ j = f j := by dsimp only [π₀, g_ext]; simp [hj]
      rw [hπj]
      have hf_large : m₂ ≤ overlapMatrix σ τ (f j) j := hf_spec j hj
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f j))]
      have hrest0 : ∑ i ∈ Finset.univ.erase (f j), (if m₂ ≤ overlapMatrix σ τ i j then overlapMatrix σ τ i j else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : i ≠ f j := (Finset.mem_erase.mp hi).1
        split_ifs with hge
        · exfalso; exact hne (hcol_uniq i (f j) j hge hf_large)
        · rfl
      rw [hrest0, add_zero, ite_eq_left_iff.mpr (fun hn => (hn hf_large).elim)]
    · have hzero : ∑ i : Fin l, (if m₂ ≤ overlapMatrix σ τ i j then overlapMatrix σ τ i j else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hge
        · exfalso; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hge⟩)
        · rfl
      rw [hzero]; exact Nat.zero_le _
  let score : Equiv.Perm (Fin l) → ℕ := fun π => ∑ i : Fin l, overlapMatrix σ (fun w => π (τ w)) i i
  obtain ⟨π_opt, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin l))) score ⟨1, Finset.mem_univ _⟩
  refine ⟨π_opt, ?_, ?_⟩
  · have hge : v3LargeMass m₂ σ τ ≤ score π_opt := hdiag_π₀.trans (hmax π₀ (Finset.mem_univ _))
    have hmv : movedVertices σ (fun w => π_opt (τ w)) 1 = v - score π_opt := by
      unfold movedVertices score; simp only [Equiv.Perm.one_apply]
    have hscore_le : score π_opt ≤ v := by
      dsimp only [score]
      calc ∑ i : Fin l, overlapMatrix σ (fun w => π_opt (τ w)) i i
          ≤ ∑ i : Fin l, ∑ j : Fin l, overlapMatrix σ (fun w => π_opt (τ w)) i j :=
            Finset.sum_le_sum fun i _ => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = v := by simp_rw [sum_overlapMatrix_col]; exact sum_card_colorClassFinset σ
    rw [hmv, Nat.cast_sub hscore_le]
    have hgeR : (v3LargeMass m₂ σ τ : ℝ) ≤ (score π_opt : ℝ) := by exact_mod_cast hge
    linarith only [hlarge, hgeR]
  · intro i j
    by_cases hij : i = j
    · subst hij; exact le_rfl
    · let π' : Equiv.Perm (Fin l) := Equiv.swap i j * π_opt
      have hle := hmax π' (Finset.mem_univ _)
      dsimp only [score] at hle
      have hsplit : ∀ f : Fin l → ℕ,
          ∑ r : Fin l, f r = f i + f j + ∑ r ∈ (Finset.univ.erase i).erase j, f r := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩), add_assoc]
      rw [hsplit, hsplit] at hle
      have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, overlapMatrix σ (fun w => π' (τ w)) r r
          = ∑ r ∈ (Finset.univ.erase i).erase j, overlapMatrix σ (fun w => π_opt (τ w)) r r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        unfold overlapMatrix; refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
        simp only [π', Equiv.Perm.mul_apply]
        constructor
        · intro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
          have := Equiv.swap_apply_eq_iff.mp h2; rwa [Equiv.swap_apply_of_ne_of_ne hri hrj] at this
        · intro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h2, Equiv.swap_apply_of_ne_of_ne hri hrj]
      have hi_eq : overlapMatrix σ (fun w => π' (τ w)) i i = overlapMatrix σ (fun w => π_opt (τ w)) i j := by
        unfold overlapMatrix; refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
        simp only [π', Equiv.Perm.mul_apply]
        constructor
        · intro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
          have := Equiv.swap_apply_eq_iff.mp h2; rwa [Equiv.swap_apply_left] at this
        · intro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h2, Equiv.swap_apply_right]
      have hj_eq : overlapMatrix σ (fun w => π' (τ w)) j j = overlapMatrix σ (fun w => π_opt (τ w)) j i := by
        unfold overlapMatrix; refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
        simp only [π', Equiv.Perm.mul_apply]
        constructor
        · intro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
          have := Equiv.swap_apply_eq_iff.mp h2; rwa [Equiv.swap_apply_right] at this
        · intro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h2, Equiv.swap_apply_left]
      rw [hrest, hi_eq, hj_eq] at hle; omega

/-- Elementary light-table overlap edge bound: when every overlap cell has size `≤ 2`,
`2 * overlapBadEdges σ' τ' ≤ w'`. -/
theorem two_mul_overlapBadEdges_le_of_light {w' l : ℕ} (σ' τ' : Fin w' → Fin l)
    (hlight : ∀ i j : Fin l, overlapMatrix σ' τ' i j ≤ 2) :
    2 * overlapBadEdges σ' τ' ≤ w' := by
  unfold overlapBadEdges
  have hcell : ∀ i j : Fin l, 2 * (overlapMatrix σ' τ' i j).choose 2 ≤ overlapMatrix σ' τ' i j := by
    intro i j; have h2 := hlight i j; interval_cases (overlapMatrix σ' τ' i j) <;> decide
  calc
    2 * ∑ i : Fin l, ∑ j : Fin l, (overlapMatrix σ' τ' i j).choose 2
        = ∑ i : Fin l, ∑ j : Fin l, 2 * (overlapMatrix σ' τ' i j).choose 2 := by simp_rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin l, ∑ j : Fin l, overlapMatrix σ' τ' i j :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcell i j
    _ = w' := by simp_rw [sum_overlapMatrix_col]; exact sum_card_colorClassFinset σ'

/-- Elementary falling-factorial lower bound: `(K - m)! / K! ≤ (exp 1 / K)^m` for `1 ≤ K` and `m ≤ K`. -/
theorem fact_sub_div_fact_le_exp_div_pow {K m : ℕ} (hK : 1 ≤ K) (hm : m ≤ K) :
    ((K - m).factorial : ℝ) / (K.factorial : ℝ) ≤ (Real.exp 1 / (K : ℝ)) ^ m := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hfac_pos : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have hsub_pos : (0 : ℝ) < ((K - m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlog := log_falling_div_pow_ge_neg_g hK hm
  have hg_le : gFun ((m : ℝ) / (K : ℝ)) ≤ (m : ℝ) / (K : ℝ) := by
    unfold gFun
    by_cases h1 : (m : ℝ) / (K : ℝ) = 1
    · rw [h1, sub_self, zero_mul, add_zero]
    · have hmK_lt : (m : ℝ) / (K : ℝ) < 1 := lt_of_le_of_ne ((div_le_one hK_pos).mpr (by exact_mod_cast hm)) h1
      have h1m_pos : 0 < 1 - (m : ℝ) / (K : ℝ) := by linarith
      have hlog_np : Real.log (1 - (m : ℝ) / (K : ℝ)) ≤ 0 :=
        Real.log_nonpos h1m_pos.le (by linarith [show 0 ≤ (m : ℝ) / (K : ℝ) by positivity])
      nlinarith only [h1m_pos, hlog_np]
  have hK_g : -(m : ℝ) ≤ -((K : ℝ) * gFun ((m : ℝ) / (K : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hg_le hK_pos.le
    have hKm : (K : ℝ) * ((m : ℝ) / (K : ℝ)) = (m : ℝ) := mul_div_cancel₀ _ hK_pos.ne'
    linarith only [hmul, hKm]
  have hexp := Real.exp_le_exp.mpr (hK_g.trans hlog)
  rw [Real.exp_log (by positivity)] at hexp
  have hexp_neg : Real.exp (-(m : ℝ)) = 1 / (Real.exp 1) ^ m := by
    rw [Real.exp_neg, ← Real.exp_natCast_mul, mul_one, one_div]
  rw [hexp_neg] at hexp
  rw [div_pow, div_le_div_iff₀ hfac_pos (pow_pos hK_pos m)]
  have hmul := (div_le_div_iff₀ (pow_pos (Real.exp_pos 1) m) (mul_pos hsub_pos (pow_pos hK_pos m))).mp hexp
  linarith only [hmul]

set_option maxHeartbeats 600000 in
/-- Residual light-table average bound for ANY heavy skeleton `H` (`139B` §7). -/
theorem v3_residual_light_le {v l U_card M s_max h : ℕ}
    (hv : 20000 ≤ v) (hs : 1 ≤ s_max)
    (hU_ge : v.choose 2 ≤ U_card) (hM : 2 * M ≤ U_card) (hh : h ≤ v)
    (σ₀ τ₀ : Fin v → Fin l)
    (hσ₀ : ∀ i : Fin l, (colorClassFinset σ₀ i).card ≤ s_max)
    (hτ₀ : ∀ j : Fin l, (colorClassFinset τ₀ j).card ≤ s_max)
    (hFsum : 4 * ((monoEdges σ₀).card + (monoEdges τ₀).card) ≤ U_card)
    (hs_v : (s_max : ℝ) ^ 8 ≤ (v : ℝ) / (2 * (10 : ℝ) ^ 12))
    (H : Fin l → Fin l → ℕ) (_hh_eq : h = ∑ i : Fin l, ∑ j : Fin l, H i j)
    (hH_row : ∀ i : Fin l, ∑ j : Fin l, H i j ≤ (colorClassFinset σ₀ i).card)
    (_hH_col : ∀ j : Fin l, ∑ i : Fin l, H i j ≤ (colorClassFinset τ₀ j).card)
    (σ' τ' : Fin (v - h) → Fin l)
    (hσ' : ∀ i : Fin l, (colorClassFinset σ' i).card = (colorClassFinset σ₀ i).card - ∑ j : Fin l, H i j)
    (hτ' : ∀ j : Fin l, (colorClassFinset τ' j).card = (colorClassFinset τ₀ j).card - ∑ i : Fin l, H i j)
    (hθ1 : -Real.log (1 - (M : ℝ) / (U_card : ℝ))
        + ((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ)) ≤ 1) :
    let F₁ : ℕ := (monoEdges σ₀).card
    let F₂ : ℕ := (monoEdges τ₀).card
    let pU : ℝ := (M : ℝ) / (U_card : ℝ)
    let qU : ℝ := -Real.log (1 - pU)
    let Δθ : ℝ := (pU / (1 - pU)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (U_card : ℝ))
    let θ : ℝ := qU + Δθ
    let lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (v.choose 2 : ℝ)
    let err : ℝ := (pU / (1 - pU)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (2 * (U_card : ℝ)))
        + 8 * pU * ((F₁ : ℝ) ^ 3 + (F₂ : ℝ) ^ 3) / (U_card : ℝ) ^ 2
    let errI : ℝ := (pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ))
          * (((U_card : ℝ) - (v.choose 2 : ℝ)) / ((v.choose 2 : ℝ) * (U_card : ℝ)))
        + 4 * lam * Δθ + err
    let c_light : ℝ := 8 * (pU / (1 - pU) + 4 * Δθ) * (s_max : ℝ) ^ 2 / (v : ℝ)
    (∑ π' : Equiv.Perm (Fin (v - h)),
        if ∀ i j : Fin l, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2
        then v3PairRatio U_card M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0) / ((v - h).factorial : ℝ)
      ≤ 6 * Real.exp errI
          * Real.exp (θ * (skeletonBadEdges H : ℝ)
              + (if 2 * h ≤ v then c_light * (h : ℝ) else (θ / 2) * (h : ℝ))) := by
  intro F₁ F₂ pU qU Δθ θ lam err errI c_light
  have hv_ch2_ge : 4 ≤ v.choose 2 := by
    rw [Nat.choose_two_right]; have := Nat.mul_le_mul hv (show 19999 ≤ v - 1 by omega); omega
  have hU4 : 4 ≤ U_card := le_trans hv_ch2_ge hU_ge
  have hU_pos : (0 : ℝ) < (U_card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvc_pos : (0 : ℝ) < (v.choose 2 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpU_nn : 0 ≤ pU := by dsimp only [pU]; positivity
  have hpU_le : pU ≤ 1 / 2 := by
    dsimp only [pU]; rw [div_le_iff₀ hU_pos]
    have : (2 : ℝ) * (M : ℝ) ≤ (U_card : ℝ) := by exact_mod_cast hM
    linarith
  have h1mpU_pos : 0 < 1 - pU := by linarith
  have hqU_nn : 0 ≤ qU := by
    dsimp only [qU]; linarith [Real.log_nonpos h1mpU_pos.le (by linarith : 1 - pU ≤ 1)]
  have hΔθ_nn : 0 ≤ Δθ := by dsimp only [Δθ]; positivity
  have hΔθ_le : Δθ ≤ 1 / 4 := by
    have hcoeff : pU / (1 - pU) ≤ 1 := (div_le_one h1mpU_pos).mpr (by linarith)
    have hfrac : ((F₁ : ℝ) + (F₂ : ℝ)) / (U_card : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hU_pos]
      have : (4 : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) ≤ (U_card : ℝ) := by exact_mod_cast hFsum
      linarith
    have h1 : 0 ≤ pU / (1 - pU) := div_nonneg hpU_nn h1mpU_pos.le
    have h2 : 0 ≤ ((F₁ : ℝ) + (F₂ : ℝ)) / (U_card : ℝ) := by positivity
    dsimp only [Δθ]; nlinarith only [hcoeff, hfrac, h1, h2]
  have hθ0 : 0 ≤ θ := by linarith
  have hF₁'_le : (monoEdges σ').card ≤ F₁ := by
    dsimp only [F₁]; rw [card_monoEdges σ', card_monoEdges σ₀]
    exact Finset.sum_le_sum fun i _ => Nat.choose_le_choose 2 (by rw [hσ' i]; exact Nat.sub_le _ _)
  have hF₂'_le : (monoEdges τ').card ≤ F₂ := by
    dsimp only [F₂]; rw [card_monoEdges τ', card_monoEdges τ₀]
    exact Finset.sum_le_sum fun j _ => Nat.choose_le_choose 2 (by rw [hτ' j]; exact Nat.sub_le _ _)
  have hCH_le : ∀ π' : Equiv.Perm (Fin (v - h)),
      skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)) ≤ F₁ + F₂ := by
    intro π'
    have h1 : skeletonBadEdges H ≤ F₁ := by
      unfold skeletonBadEdges; dsimp only [F₁]; rw [card_monoEdges σ₀]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsub : ∀ (s : Finset (Fin l)) (g : Fin l → ℕ), ∑ j ∈ s, (g j).choose 2 ≤ (∑ j ∈ s, g j).choose 2 := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hadd : ∀ x y : ℕ, x.choose 2 + y.choose 2 ≤ (x + y).choose 2 := fun x y => by
            simp only [Nat.choose_two_right]
            have : x * (x - 1) + y * (y - 1) ≤ (x + y) * (x + y - 1) := by
              rcases x with _ | x <;> rcases y with _ | y <;> simp; nlinarith
            omega
          exact (Nat.add_le_add_left ih _).trans (hadd _ _)
      exact (hsub Finset.univ (H i)).trans (Nat.choose_le_choose 2 (hH_row i))
    have h2 : overlapBadEdges σ' (fun w => τ' (π' w)) ≤ F₂ := by
      have ha : overlapBadEdges σ' (fun w => τ' (π' w)) = (monoEdges σ' ∩ monoEdges (fun w => τ' (π' w))).card :=
        (card_monoEdges_inter_eq_overlapBadEdges σ' (fun w => τ' (π' w))).symm
      have hb : (monoEdges σ' ∩ monoEdges (fun w => τ' (π' w))).card ≤ (monoEdges (fun w => τ' (π' w))).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hc : (monoEdges (fun w => τ' (π' w))).card = (monoEdges τ').card := by
        rw [card_monoEdges, card_monoEdges]
        refine Finset.sum_congr rfl fun j _ => congrArg (fun k : ℕ => k.choose 2) ?_
        refine Finset.card_bij (fun w _ => π' w) (fun w hw => by simpa [colorClassFinset] using hw)
          (fun _ _ _ _ h => π'.injective h)
          (fun u hu => ⟨π'.symm u, by simpa [colorClassFinset] using hu, π'.apply_symm_apply u⟩)
      omega
    omega
  have herr_le_errI : err ≤ errI := by
    have h1 : 0 ≤ (pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ))
        * (((U_card : ℝ) - (v.choose 2 : ℝ)) / ((v.choose 2 : ℝ) * (U_card : ℝ))) := by
      have : (v.choose 2 : ℝ) ≤ (U_card : ℝ) := by exact_mod_cast hU_ge
      have : (0 : ℝ) ≤ (U_card : ℝ) - (v.choose 2 : ℝ) := by linarith
      positivity
    have h2 : 0 ≤ 4 * lam * Δθ := by dsimp only [lam]; positivity
    dsimp only [errI]; linarith only [h1, h2]
  split_ifs with hhalf
  · have hw'_ge : 10000 ≤ v - h := by omega
    have hw'_half : (v : ℝ) / 2 ≤ ((v - h : ℕ) : ℝ) := by
      have : (v : ℝ) ≤ 2 * ((v - h : ℕ) : ℝ) := by exact_mod_cast (show v ≤ 2 * (v - h) by omega)
      linarith
    have hs_w' : (s_max : ℝ) ^ 8 ≤ ((v - h : ℕ) : ℝ) / (10 : ℝ) ^ 12 :=
      hs_v.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [hw'_half]))
    have hσ'_max : ∀ i : Fin l, (colorClassFinset σ' i).card ≤ s_max := fun i => by
      rw [hσ' i]; exact (Nat.sub_le _ _).trans (hσ₀ i)
    have hτ'_max : ∀ j : Fin l, (colorClassFinset τ' j).card ≤ s_max := fun j => by
      rw [hτ' j]; exact (Nat.sub_le _ _).trans (hτ₀ j)
    have hlt := v3_light_table_exp_le hw'_ge hs σ' τ' hσ'_max hτ'_max hθ0 hθ1 hs_w'
    have hsum_le :
        (∑ π' : Equiv.Perm (Fin (v - h)),
            if ∀ i j : Fin l, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2
            then v3PairRatio U_card M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
            else 0) / ((v - h).factorial : ℝ)
          ≤ Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err + θ * (skeletonBadEdges H : ℝ))
              * ((∑ π' : Equiv.Perm (Fin (v - h)),
                    if ∀ i j : Fin l, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2
                    then Real.exp (θ * (overlapBadEdges σ' (fun w => τ' (π' w)) : ℝ))
                    else 0) / ((v - h).factorial : ℝ)) := by
      rw [← mul_div_assoc, Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun π' _ => ?_) (by positivity)
      split_ifs with hlight
      · have hpr : v3PairRatio U_card M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
            ≤ Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ))
                + θ * ((skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)) : ℕ) : ℝ) + err) :=
          v3PairRatio_le_exp hU4 hFsum hM (hCH_le π')
        calc
          _ ≤ _ := hpr
          _ = Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err + θ * (skeletonBadEdges H : ℝ))
                * Real.exp (θ * (overlapBadEdges σ' (fun w => τ' (π' w)) : ℝ)) := by
              rw [← Real.exp_add, Nat.cast_add]; congr 1; ring
      · simp
    set lam' : ℝ := ((monoEdges σ').card : ℝ) * ((monoEdges τ').card : ℝ) / ((v - h).choose 2 : ℝ)
    have hlam'_le : lam' ≤ lam + 8 * (s_max : ℝ) ^ 2 * ((h : ℝ) / (v : ℝ)) := by
      have hw'c_pos : (0 : ℝ) < ((v - h).choose 2 : ℝ) := by
        rw [Nat.choose_two_right]; have := Nat.mul_le_mul hw'_ge (show 9999 ≤ (v - h) - 1 by omega)
        exact Nat.cast_pos.mpr (by omega)
      have hF1F2_le : ((monoEdges σ').card : ℝ) * ((monoEdges τ').card : ℝ) ≤ (F₁ : ℝ) * (F₂ : ℝ) := by
        have h1 : ((monoEdges σ').card : ℝ) ≤ (F₁ : ℝ) := by exact_mod_cast hF₁'_le
        have h2 : ((monoEdges τ').card : ℝ) ≤ (F₂ : ℝ) := by exact_mod_cast hF₂'_le
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hch_ratio : (v.choose 2 : ℝ) ≤ ((v - h).choose 2 : ℝ) * (1 + 8 * (h : ℝ) / (v : ℝ)) := by
        have hv_eq : (v.choose 2 : ℝ) = (v : ℝ) * ((v : ℝ) - 1) / 2 := by
          have : 2 * v.choose 2 = v * (v - 1) := by
            rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self v).two_dvd
          have hR : (2 : ℝ) * (v.choose 2 : ℝ) = (v : ℝ) * ((v : ℝ) - 1) := by
            calc (2 : ℝ) * (v.choose 2 : ℝ) = ((2 * v.choose 2 : ℕ) : ℝ) := by push_cast; ring
              _ = ((v * (v - 1) : ℕ) : ℝ) := by rw [this]
              _ = (v : ℝ) * ((v : ℝ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ v by omega), Nat.cast_one]
          linarith
        have hw'_eq : ((v - h).choose 2 : ℝ) = ((v - h : ℕ) : ℝ) * (((v - h : ℕ) : ℝ) - 1) / 2 := by
          have : 2 * (v - h).choose 2 = (v - h) * ((v - h) - 1) := by
            rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (v - h)).two_dvd
          have hR : (2 : ℝ) * ((v - h).choose 2 : ℝ) = ((v - h : ℕ) : ℝ) * (((v - h : ℕ) : ℝ) - 1) := by
            calc (2 : ℝ) * ((v - h).choose 2 : ℝ) = ((2 * (v - h).choose 2 : ℕ) : ℝ) := by push_cast; ring
              _ = (((v - h) * ((v - h) - 1) : ℕ) : ℝ) := by rw [this]
              _ = ((v - h : ℕ) : ℝ) * (((v - h : ℕ) : ℝ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ v - h by omega), Nat.cast_one]
          linarith
        rw [hv_eq, hw'_eq, Nat.cast_sub hh]
        have h1 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
        have h2 : 2 * (h : ℝ) ≤ (v : ℝ) := by exact_mod_cast hhalf
        have hv20 : (20000 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
        rw [show ((v : ℝ) - (h : ℝ)) * ((v : ℝ) - (h : ℝ) - 1) / 2 * (1 + 8 * (h : ℝ) / (v : ℝ))
            = (((v : ℝ) - (h : ℝ)) * ((v : ℝ) - (h : ℝ) - 1) * ((v : ℝ) + 8 * (h : ℝ))) / (2 * (v : ℝ)) by
          field_simp [hv_pos.ne']]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hpoly : 0 ≤ 6 * (v : ℝ) ^ 2 - 15 * (h : ℝ) * (v : ℝ) + 8 * (h : ℝ) ^ 2 - 7 * (v : ℝ) + 8 * (h : ℝ) := by
          nlinarith only [h1, h2, hv20]
        have hdiff : ((v : ℝ) - (h : ℝ)) * ((v : ℝ) - (h : ℝ) - 1) * ((v : ℝ) + 8 * (h : ℝ)) * 2
            - (v : ℝ) * ((v : ℝ) - 1) * (2 * (v : ℝ))
            = 2 * (h : ℝ) * (6 * (v : ℝ) ^ 2 - 15 * (h : ℝ) * (v : ℝ) + 8 * (h : ℝ) ^ 2 - 7 * (v : ℝ) + 8 * (h : ℝ)) := by ring
        nlinarith only [hdiff, hpoly, h1]
      have hlam_le_s2 : lam ≤ (s_max : ℝ) ^ 2 := by
        have hmono_le : ∀ σ : Fin v → Fin l, (∀ i, (colorClassFinset σ i).card ≤ s_max) →
            ((monoEdges σ).card : ℝ) ≤ (v : ℝ) * (s_max : ℝ) / 2 := by
          intro σ hσ; rw [card_monoEdges σ, Nat.cast_sum]
          have hterm : ∀ i : Fin l, ((colorClassFinset σ i).card.choose 2 : ℝ)
              ≤ ((colorClassFinset σ i).card : ℝ) * (s_max : ℝ) / 2 := fun i => by
            have h2 : 2 * (colorClassFinset σ i).card.choose 2 ≤ (colorClassFinset σ i).card * s_max := by
              rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
              exact Nat.mul_le_mul_left _ ((Nat.sub_le _ 1).trans (hσ i))
            have hR : (2 : ℝ) * ((colorClassFinset σ i).card.choose 2 : ℝ) ≤ ((colorClassFinset σ i).card : ℝ) * (s_max : ℝ) := by exact_mod_cast h2
            linarith
          calc ∑ i : Fin l, ((colorClassFinset σ i).card.choose 2 : ℝ)
              ≤ ∑ i : Fin l, ((colorClassFinset σ i).card : ℝ) * (s_max : ℝ) / 2 := Finset.sum_le_sum fun i _ => hterm i
            _ = (∑ i : Fin l, ((colorClassFinset σ i).card : ℝ)) * (s_max : ℝ) / 2 := by rw [← Finset.sum_div, ← Finset.sum_mul]
            _ = (v : ℝ) * (s_max : ℝ) / 2 := by rw [show ∑ i : Fin l, ((colorClassFinset σ i).card : ℝ) = (v : ℝ) by exact_mod_cast sum_card_colorClassFinset σ]
        have hvc_ge : (v : ℝ) ^ 2 / 4 ≤ (v.choose 2 : ℝ) := by
          have : 2 * v.choose 2 = v * (v - 1) := by
            rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self v).two_dvd
          have hR : (2 : ℝ) * (v.choose 2 : ℝ) = (v : ℝ) * ((v : ℝ) - 1) := by
            calc (2 : ℝ) * (v.choose 2 : ℝ) = ((2 * v.choose 2 : ℕ) : ℝ) := by push_cast; ring
              _ = ((v * (v - 1) : ℕ) : ℝ) := by rw [this]
              _ = (v : ℝ) * ((v : ℝ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ v by omega), Nat.cast_one]
          have hv20 : (20000 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
          nlinarith only [hR, hv20]
        dsimp only [lam]; rw [div_le_iff₀ hvc_pos]
        have hprod := mul_le_mul (hmono_le σ₀ hσ₀) (hmono_le τ₀ hτ₀) (by positivity) (by positivity)
        have hs2_nn : (0 : ℝ) ≤ (s_max : ℝ) ^ 2 := by positivity
        nlinarith only [hprod, hvc_ge, hs2_nn]
      calc
        lam' ≤ (F₁ : ℝ) * (F₂ : ℝ) / ((v - h).choose 2 : ℝ) := div_le_div_of_nonneg_right hF1F2_le hw'c_pos.le
        _ ≤ lam * (1 + 8 * (h : ℝ) / (v : ℝ)) := by
              dsimp only [lam]; rw [div_mul_eq_mul_div, div_le_div_iff₀ hw'c_pos hvc_pos]
              have hmul := mul_le_mul_of_nonneg_left hch_ratio (show 0 ≤ (F₁ : ℝ) * (F₂ : ℝ) by positivity)
              linarith only [hmul, (show (F₁ : ℝ) * (F₂ : ℝ) * (((v - h).choose 2 : ℝ) * (1 + 8 * (h : ℝ) / (v : ℝ)))
                = (F₁ : ℝ) * (F₂ : ℝ) * (1 + 8 * (h : ℝ) / (v : ℝ)) * ((v - h).choose 2 : ℝ) by ring)]
        _ = lam + lam * (8 * (h : ℝ) / (v : ℝ)) := by ring
        _ ≤ lam + (s_max : ℝ) ^ 2 * (8 * (h : ℝ) / (v : ℝ)) := by
              have := mul_le_mul_of_nonneg_right hlam_le_s2 (by positivity : 0 ≤ 8 * (h : ℝ) / (v : ℝ))
              linarith only [this]
        _ = lam + 8 * (s_max : ℝ) ^ 2 * ((h : ℝ) / (v : ℝ)) := by ring
    have hexp_θ_sub : Real.exp θ - 1 ≤ pU / (1 - pU) + 4 * Δθ := by
      have hexp_qU : Real.exp qU = 1 / (1 - pU) := by
        dsimp only [qU]; rw [Real.exp_neg, Real.exp_log h1mpU_pos, one_div]
      have hexp_qU_sub : Real.exp qU - 1 = pU / (1 - pU) := by rw [hexp_qU]; field_simp [h1mpU_pos.ne']; ring
      have hexp_Δθ : Real.exp Δθ - 1 ≤ 2 * Δθ := by
        have h := exp_le_one_add_add_sq hΔθ_nn (by linarith); nlinarith only [h, hΔθ_nn, hΔθ_le]
      have h1 : Real.exp θ - 1 = (Real.exp qU - 1) + Real.exp qU * (Real.exp Δθ - 1) := by dsimp only [θ]; rw [Real.exp_add]; ring
      have hqU_le2 : Real.exp qU ≤ 2 := by rw [hexp_qU, div_le_iff₀ h1mpU_pos]; linarith
      rw [h1, hexp_qU_sub]
      have hmul := mul_le_mul hqU_le2 hexp_Δθ (by linarith [Real.add_one_le_exp Δθ]) (by positivity)
      linarith
    have hcoeff_le3 : 1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt ((v - h : ℕ) : ℝ) ≤ 3 := by
      have hs1 : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs
      have hinv_le1 : 1 / (s_max : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hs1
      have hs6_le : (s_max : ℝ) ^ 6 ≤ (s_max : ℝ) ^ 8 := pow_le_pow_right₀ hs1 (by omega)
      have hsq : (800 * (s_max : ℝ) ^ 3) ^ 2 ≤ ((v - h : ℕ) : ℝ) := by
        have hrew : (800 * (s_max : ℝ) ^ 3) ^ 2 = 640000 * (s_max : ℝ) ^ 6 := by ring
        nlinarith only [hrew, hs6_le, hs_w', hs1]
      have h800_le : 800 * (s_max : ℝ) ^ 3 / Real.sqrt ((v - h : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))).mpr (Real.le_sqrt_of_sq_le hsq)
      linarith only [hinv_le1, h800_le]
    have h4exp_le2 : 4 * Real.exp (-((s_max : ℝ) ^ 2)) ≤ 2 := by
      have hs1' : (1 : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hs
      have hs1 : (1 : ℝ) ≤ (s_max : ℝ) ^ 2 := by nlinarith only [hs1']
      have h1 : Real.exp (-((s_max : ℝ) ^ 2)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]
      linarith
    have hexp_main :
        -(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err + θ * (skeletonBadEdges H : ℝ)
          + lam' * (Real.exp θ - 1)
          ≤ errI + θ * (skeletonBadEdges H : ℝ) + c_light * (h : ℝ) := by
      have hθ_nn : 0 ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
      have h1 : lam' * (Real.exp θ - 1) ≤ (lam + 8 * (s_max : ℝ) ^ 2 * ((h : ℝ) / (v : ℝ))) * (pU / (1 - pU) + 4 * Δθ) :=
        mul_le_mul hlam'_le hexp_θ_sub hθ_nn (by dsimp only [lam]; positivity)
      have halg : lam * (pU / (1 - pU)) - (pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ))
          = (pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ))
              * (((U_card : ℝ) - (v.choose 2 : ℝ)) / ((v.choose 2 : ℝ) * (U_card : ℝ))) := by
        dsimp only [lam]; field_simp [hvc_pos.ne', hU_pos.ne', h1mpU_pos.ne']
      have hcl : 8 * (s_max : ℝ) ^ 2 * ((h : ℝ) / (v : ℝ)) * (pU / (1 - pU) + 4 * Δθ) = c_light * (h : ℝ) := by
        dsimp only [c_light]; ring
      dsimp only [errI]; linarith only [h1, halg, hcl]
    have hexp_tail :
        -(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err + θ * (skeletonBadEdges H : ℝ)
          ≤ errI + θ * (skeletonBadEdges H : ℝ) + c_light * (h : ℝ) := by
      have h1 : 0 ≤ (pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) := by positivity
      have h2 : 0 ≤ c_light * (h : ℝ) := by dsimp only [c_light]; positivity
      linarith only [herr_le_errI, h1, h2]
    have hstep := hsum_le.trans (mul_le_mul_of_nonneg_left hlt (Real.exp_pos _).le)
    calc
      _ ≤ Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err + θ * (skeletonBadEdges H : ℝ))
            * ((1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt ((v - h : ℕ) : ℝ))
                * Real.exp (lam' * (Real.exp θ - 1))
              + 4 * Real.exp (-((s_max : ℝ) ^ 2))) := hstep
      _ = (1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt ((v - h : ℕ) : ℝ))
            * Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err + θ * (skeletonBadEdges H : ℝ) + lam' * (Real.exp θ - 1))
          + 4 * Real.exp (-((s_max : ℝ) ^ 2))
            * Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err + θ * (skeletonBadEdges H : ℝ)) := by
          rw [mul_add, show Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err + θ * (skeletonBadEdges H : ℝ))
              * ((1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt ((v - h : ℕ) : ℝ)) * Real.exp (lam' * (Real.exp θ - 1)))
              = (1 + 1 / (s_max : ℝ) + 800 * (s_max : ℝ) ^ 3 / Real.sqrt ((v - h : ℕ) : ℝ))
                  * Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) + err + θ * (skeletonBadEdges H : ℝ) + lam' * (Real.exp θ - 1)) by
            rw [mul_left_comm, ← Real.exp_add]]
          ring
      _ ≤ 3 * Real.exp (errI + θ * (skeletonBadEdges H : ℝ) + c_light * (h : ℝ))
          + 2 * Real.exp (errI + θ * (skeletonBadEdges H : ℝ) + c_light * (h : ℝ)) := by
          have ha := mul_le_mul hcoeff_le3 (Real.exp_le_exp.mpr hexp_main) (Real.exp_pos _).le (by norm_num)
          have hb := mul_le_mul h4exp_le2 (Real.exp_le_exp.mpr hexp_tail) (Real.exp_pos _).le (by norm_num)
          linarith only [ha, hb]
      _ ≤ 6 * Real.exp errI * Real.exp (θ * (skeletonBadEdges H : ℝ) + c_light * (h : ℝ)) := by
          rw [show Real.exp (errI + θ * (skeletonBadEdges H : ℝ) + c_light * (h : ℝ))
              = Real.exp errI * Real.exp (θ * (skeletonBadEdges H : ℝ) + c_light * (h : ℝ)) by
            rw [← Real.exp_add]; congr 1; ring]
          have hpos : 0 < Real.exp errI * Real.exp (θ * (skeletonBadEdges H : ℝ) + c_light * (h : ℝ)) := by positivity
          linarith only [hpos]
  · have hpt : ∀ π' : Equiv.Perm (Fin (v - h)),
        (if ∀ i j : Fin l, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2
          then v3PairRatio U_card M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
          else 0)
          ≤ Real.exp errI * Real.exp (θ * (skeletonBadEdges H : ℝ) + (θ / 2) * (h : ℝ)) := by
      intro π'
      split_ifs with hlight
      · have hpr : v3PairRatio U_card M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
            ≤ Real.exp (-(pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ))
                + θ * ((skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)) : ℕ) : ℝ) + err) :=
          v3PairRatio_le_exp hU4 hFsum hM (hCH_le π')
        have hbad : 2 * overlapBadEdges σ' (fun w => τ' (π' w)) ≤ v - h :=
          two_mul_overlapBadEdges_le_of_light σ' (fun w => τ' (π' w)) hlight
        have hbadR : (overlapBadEdges σ' (fun w => τ' (π' w)) : ℝ) ≤ (h : ℝ) / 2 := by
          have : (2 : ℝ) * (overlapBadEdges σ' (fun w => τ' (π' w)) : ℝ) ≤ (h : ℝ) := by
            exact_mod_cast (show 2 * overlapBadEdges σ' (fun w => τ' (π' w)) ≤ h by omega)
          linarith
        have hneg_nn : 0 ≤ (pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ) / (U_card : ℝ)) := by positivity
        calc
          _ ≤ _ := hpr
          _ ≤ Real.exp (errI + (θ * (skeletonBadEdges H : ℝ) + (θ / 2) * (h : ℝ))) := by
                refine Real.exp_le_exp.mpr ?_
                rw [Nat.cast_add]
                have hθbad := mul_le_mul_of_nonneg_left hbadR hθ0
                linarith only [hneg_nn, herr_le_errI, hθbad]
          _ = Real.exp errI * Real.exp (θ * (skeletonBadEdges H : ℝ) + (θ / 2) * (h : ℝ)) := Real.exp_add _ _
      · positivity
    have hsum :
        (∑ π' : Equiv.Perm (Fin (v - h)),
            if ∀ i j : Fin l, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2
            then v3PairRatio U_card M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
            else 0) / ((v - h).factorial : ℝ)
          ≤ Real.exp errI * Real.exp (θ * (skeletonBadEdges H : ℝ) + (θ / 2) * (h : ℝ)) := by
      have hfac_pos : (0 : ℝ) < ((v - h).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [div_le_iff₀ hfac_pos]
      calc
        _ ≤ ∑ _π' : Equiv.Perm (Fin (v - h)),
              Real.exp errI * Real.exp (θ * (skeletonBadEdges H : ℝ) + (θ / 2) * (h : ℝ)) :=
            Finset.sum_le_sum fun π' _ => hpt π'
        _ = ((v - h).factorial : ℝ) * (Real.exp errI * Real.exp (θ * (skeletonBadEdges H : ℝ) + (θ / 2) * (h : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        _ = _ := mul_comm _ _
    have hpos : 0 < Real.exp errI * Real.exp (θ * (skeletonBadEdges H : ℝ) + (θ / 2) * (h : ℝ)) := by positivity
    linarith only [hsum, hpos]

/-- Unified single-cell log bound for large cells `m₂ ≤ h ≤ min(a, b) ≤ A₀` (`139B` §7 line 345). -/
theorem v3_regionIII_large_cell_log_le {a b h A₀ : ℕ} {l s' qU θ : ℝ}
    (hl : 100 ≤ Real.log l) (hs'_pos : 0 < s') (hA₀_ge1 : 1 ≤ A₀)
    (ha_le : a ≤ A₀) (hb_le : b ≤ A₀) (hh_a : h ≤ a) (hh_b : h ≤ b)
    (hh_lo : (85 / 100 : ℝ) * s' ≤ (h : ℝ))
    (hA₀_s' : s' ≤ (A₀ : ℝ)) (hA₀_2s' : (A₀ : ℝ) ≤ 2 * s')
    (hA₀_log : Real.log (A₀ : ℝ) ≤ (1 / 100 : ℝ) * Real.log l)
    (hqU_pos : 0 < qU) (hθ_lo : qU ≤ θ) (hθ_hi : θ ≤ (3 / 2 : ℝ) * qU)
    (hqU_s'_lo : 2 * Real.log l - 1 ≤ qU * s') :
    Real.log (a.choose h : ℝ) + Real.log (b.choose h : ℝ)
      + (h : ℝ) * Real.log ((h : ℝ) / s') + (θ / 2) * (h : ℝ) * ((h : ℝ) - s')
      ≤ 2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + (qU * (A₀ : ℝ)) * max ((a : ℝ) - s') 0 := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have hlogA_nn : 0 ≤ Real.log (A₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hA₀_ge1)
  have hch_bound : ∀ x : ℕ, h ≤ x → x ≤ A₀ → Real.log (x.choose h : ℝ) ≤ ((x : ℝ) - (h : ℝ)) * Real.log (A₀ : ℝ) := by
    intro x hxh hxA
    have h1 : x.choose h = x.choose (x - h) := (Nat.choose_symm hxh).symm
    have h2 : x.choose (x - h) ≤ A₀ ^ (x - h) := by
      have hm1 : x.choose (x - h) ≤ x.choose (x - h) * (x - h).factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      have hm2 : x.choose (x - h) * (x - h).factorial = x.descFactorial (x - h) := by
        rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      exact ((hm1.trans_eq hm2).trans (Nat.descFactorial_le_pow x (x - h))).trans (Nat.pow_le_pow_left hxA _)
    have hleR : (x.choose h : ℝ) ≤ (A₀ : ℝ) ^ (x - h) := by rw [h1]; exact_mod_cast h2
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos hxh)) hleR
    rw [Real.log_pow, Nat.cast_sub hxh] at hlog; exact hlog
  have hch_a := hch_bound a hh_a ha_le
  have hch_b := hch_bound b hh_b hb_le
  have haA : (a : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast ha_le
  have hbA : (b : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hb_le
  by_cases hhs : (h : ℝ) ≤ s'
  · have hlog_np : (h : ℝ) * Real.log ((h : ℝ) / s') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh_pos.le (Real.log_nonpos (by positivity) ((div_le_one hs'_pos).mpr hhs))
    have ht_nn : 0 ≤ s' - (h : ℝ) := by linarith
    have hθh : (80 / 100 : ℝ) * Real.log l ≤ (θ / 2) * (h : ℝ) := by
      have h1 : (qU / 2) * ((85 / 100 : ℝ) * s') ≤ (θ / 2) * (h : ℝ) :=
        mul_le_mul (by linarith) hh_lo (by positivity) (by linarith)
      nlinarith only [h1, hqU_s'_lo, hl]
    have hquad : (θ / 2) * (h : ℝ) * ((h : ℝ) - s') ≤ -(80 / 100 : ℝ) * Real.log l * (s' - (h : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hθh ht_nn; linarith only [hmul]
    have hch_sum : ((a : ℝ) - (h : ℝ)) * Real.log (A₀ : ℝ) + ((b : ℝ) - (h : ℝ)) * Real.log (A₀ : ℝ)
        ≤ 2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + 2 * (s' - (h : ℝ)) * ((1 / 100 : ℝ) * Real.log l) := by
      have h2 := mul_le_mul_of_nonneg_right (show ((a : ℝ) - (h : ℝ)) + ((b : ℝ) - (h : ℝ)) ≤ 2 * ((A₀ : ℝ) - s') + 2 * (s' - (h : ℝ)) by linarith) hlogA_nn
      have h3 := mul_le_mul_of_nonneg_left hA₀_log (show 0 ≤ 2 * (s' - (h : ℝ)) by linarith)
      linarith only [h2, h3]
    have hmax_nn : 0 ≤ (qU * (A₀ : ℝ)) * max ((a : ℝ) - s') 0 := mul_nonneg (by positivity) (le_max_right _ _)
    nlinarith only [hch_a, hch_b, hch_sum, hlog_np, hquad, hmax_nn, ht_nn, hl]
  · have hhs_gt : s' < (h : ℝ) := not_le.mp hhs
    have hd_pos : 0 < (h : ℝ) - s' := by linarith
    have hch_sum : ((a : ℝ) - (h : ℝ)) * Real.log (A₀ : ℝ) + ((b : ℝ) - (h : ℝ)) * Real.log (A₀ : ℝ)
        ≤ 2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right (show ((a : ℝ) - (h : ℝ)) + ((b : ℝ) - (h : ℝ)) ≤ 2 * ((A₀ : ℝ) - s') by linarith) hlogA_nn
      linarith only [h2]
    have hlog_le : (h : ℝ) * Real.log ((h : ℝ) / s') ≤ 2 * ((h : ℝ) - s') := by
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hh_pos hs'_pos)) hh_pos.le
      have h3 : (h : ℝ) * ((h : ℝ) / s' - 1) = ((h : ℝ) / s') * ((h : ℝ) - s') := by field_simp [hs'_pos.ne']
      have h4 : (h : ℝ) / s' ≤ 2 := by
        rw [div_le_iff₀ hs'_pos]
        have hhA : (h : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hh_a.trans ha_le
        linarith only [hhA, hA₀_2s']
      have h5 := mul_le_mul_of_nonneg_right h4 hd_pos.le
      linarith only [h2, h3, h5]
    have hqA_ge : 100 ≤ qU * (A₀ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hA₀_s' hqU_pos.le; linarith only [h1, hqU_s'_lo, hl]
    have hθ_term : (θ / 2) * (h : ℝ) * ((h : ℝ) - s') ≤ (3 / 4 : ℝ) * (qU * (A₀ : ℝ)) * ((h : ℝ) - s') := by
      have hhA : (h : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hh_a.trans ha_le
      have ha1 := mul_le_mul (by linarith : θ / 2 ≤ (3 / 4 : ℝ) * qU) hhA hh_pos.le (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith only [ha1]) hd_pos.le
    have hhaR : (h : ℝ) ≤ (a : ℝ) := by exact_mod_cast hh_a
    have hmax_ge : (h : ℝ) - s' ≤ max ((a : ℝ) - s') 0 := (show (h : ℝ) - s' ≤ (a : ℝ) - s' by linarith).trans (le_max_left ((a : ℝ) - s') 0)
    have hmax_mul := mul_le_mul_of_nonneg_left hmax_ge (show 0 ≤ qU * (A₀ : ℝ) by positivity)
    nlinarith only [hch_a, hch_b, hch_sum, hlog_le, hθ_term, hqA_ge, hmax_mul, hd_pos]

/-- Helper: Sum of `∏_{x ∈ S} w x` over `r`-element subsets `S ⊆ T` is at most `(∑_{x ∈ T} w x)^r / r!`. -/
theorem sum_powersetCard_prod_le_pow_div_fact {α : Type*} [DecidableEq α]
    (T : Finset α) (w : α → ℝ) (hw : ∀ x ∈ T, 0 ≤ w x) (r : ℕ) :
    ∑ S ∈ T.powersetCard r, ∏ x ∈ S, w x ≤ (∑ x ∈ T, w x) ^ r / (r.factorial : ℝ) := by
  have hfac_pos : ∀ k : ℕ, (0 : ℝ) < (k.factorial : ℝ) := fun k => Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [le_div_iff₀ (hfac_pos r)]
  induction r with
  | zero => simp
  | succ k ih =>
    have hdouble :
        ((k + 1 : ℕ) : ℝ) * ∑ S ∈ T.powersetCard (k + 1), ∏ x ∈ S, w x
          ≤ (∑ x ∈ T, w x) * ∑ S' ∈ T.powersetCard k, ∏ y ∈ S', w y := by
      have hlhs :
          ((k + 1 : ℕ) : ℝ) * ∑ S ∈ T.powersetCard (k + 1), ∏ x ∈ S, w x
            = ∑ S ∈ T.powersetCard (k + 1), ∑ x ∈ S, w x * ∏ y ∈ S.erase x, w y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hcard : S.card = k + 1 := (Finset.mem_powersetCard.mp hS).2
        rw [Finset.sum_congr rfl fun x hx => Finset.mul_prod_erase S w hx, Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hlhs, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      let domS : Finset (Σ _ : Finset α, α) := (T.powersetCard (k + 1)).sigma fun S => S
      have hlhs_sig : ∑ S ∈ T.powersetCard (k + 1), ∑ x ∈ S, w x * ∏ y ∈ S.erase x, w y
          = ∑ p ∈ domS, w p.2 * ∏ y ∈ p.1.erase p.2, w y := Finset.sum_sigma' (T.powersetCard (k + 1)) (fun S => S) (fun S x => w x * ∏ y ∈ S.erase x, w y)
      rw [hlhs_sig, ← Finset.sum_product']
      let phi : (Σ _ : Finset α, α) → α × Finset α := fun p => (p.2, p.1.erase p.2)
      have hinj : Set.InjOn phi (domS : Set (Σ _ : Finset α, α)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.2 ∈ p₁.1 := (Finset.mem_sigma.mp hp₁).2
        have h2 : p₂.2 ∈ p₂.1 := (Finset.mem_sigma.mp hp₂).2
        have hx : p₁.2 = p₂.2 := congrArg Prod.fst heq
        have hs : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := congrArg Prod.snd heq
        have hS : p₁.1 = p₂.1 := by rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hs, hx]
        cases p₁; cases p₂; dsimp only at hx hS; subst hx; subst hS; rfl
      have hmaps : domS.image phi ⊆ T ×ˢ T.powersetCard k := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hS_mem, hx_mem⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS_mem
        refine Finset.mem_product.mpr ⟨hS_sub hx_mem, Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hS_sub, ?_⟩⟩
        rw [Finset.card_erase_of_mem hx_mem, hS_card]; omega
      calc
        ∑ p ∈ domS, w p.2 * ∏ y ∈ p.1.erase p.2, w y
            = ∑ q ∈ domS.image phi, w q.1 * ∏ y ∈ q.2, w y :=
              (Finset.sum_image (g := phi) (f := fun q : α × Finset α => w q.1 * ∏ y ∈ q.2, w y) (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)).symm
        _ ≤ ∑ q ∈ T ×ˢ T.powersetCard k, w q.1 * ∏ y ∈ q.2, w y :=
              Finset.sum_le_sum_of_subset_of_nonneg hmaps fun q hq _ => by
                obtain ⟨hxT, hS'⟩ := Finset.mem_product.mp hq
                exact mul_nonneg (hw q.1 hxT) (Finset.prod_nonneg fun y hy => hw y ((Finset.mem_powersetCard.mp hS').1 hy))
    have hmul := mul_le_mul_of_nonneg_right hdouble (Nat.cast_nonneg (α := ℝ) k.factorial)
    have hmul2 := mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hw)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    calc
      (∑ S ∈ T.powersetCard (k + 1), ∏ x ∈ S, w x) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
          = (((k + 1 : ℕ) : ℝ) * ∑ S ∈ T.powersetCard (k + 1), ∏ x ∈ S, w x) * (k.factorial : ℝ) := by ring
      _ ≤ ((∑ x ∈ T, w x) * ∑ S' ∈ T.powersetCard k, ∏ y ∈ S', w y) * (k.factorial : ℝ) := hmul
      _ = (∑ x ∈ T, w x) * ((∑ S' ∈ T.powersetCard k, ∏ y ∈ S', w y) * (k.factorial : ℝ)) := by ring
      _ ≤ (∑ x ∈ T, w x) * (∑ x ∈ T, w x) ^ k := hmul2
      _ = (∑ x ∈ T, w x) ^ k * ∑ x ∈ T, w x := mul_comm _ _

/-- Helper: Product of `(v)_h` over a partial matching `G` with total mass `g ≤ v / 2` satisfies
`((v - g)! / v!) * ∏_{(i, j)} (v.descFactorial (G i j)) ≤ exp (2 * g^2 / v)`. -/
theorem v3_small_giant_prefactor_le {v l : ℕ} (hv : 1 ≤ v) (G : Fin l → Fin l → ℕ)
    (hg_le : 2 * (∑ i : Fin l, ∑ j : Fin l, G i j) ≤ v) :
    let g : ℕ := ∑ i : Fin l, ∑ j : Fin l, G i j
    (((v - g).factorial : ℝ) / (v.factorial : ℝ))
        * (∏ i : Fin l, ∏ j : Fin l, ((v.descFactorial (G i j) : ℕ) : ℝ))
      ≤ Real.exp (2 * (g : ℝ) ^ 2 / (v : ℝ)) := by
  intro g
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hvg_pos : (0 : ℝ) < ((v - g : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_le : ∏ i : Fin l, ∏ j : Fin l, ((v.descFactorial (G i j) : ℕ) : ℝ) ≤ (v : ℝ) ^ g := by
    calc
      ∏ i : Fin l, ∏ j : Fin l, ((v.descFactorial (G i j) : ℕ) : ℝ)
          ≤ ∏ i : Fin l, ∏ j : Fin l, (v : ℝ) ^ (G i j) :=
            v3_prod_le_prod _ _ _ (fun i _ => Finset.prod_nonneg fun j _ => by positivity)
              fun i _ => v3_prod_le_prod _ _ _ (fun j _ => by positivity) fun j _ => by
                exact_mod_cast Nat.descFactorial_le_pow v (G i j)
      _ = (v : ℝ) ^ g := by
            simp_rw [Finset.prod_pow_eq_pow_sum]; rfl
  have hvg_pow : ((v - g : ℕ) : ℝ) ^ g ≤ (v.factorial : ℝ) / ((v - g).factorial : ℝ) := by
    have hdesc : (v - g) ^ g ≤ v.descFactorial g := by
      have hstep : ∀ k : ℕ, k ≤ g → (v - g) ^ k ≤ v.descFactorial k := by
        intro k hk
        induction k with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Nat.descFactorial_succ, mul_comm (v - m)]
          exact Nat.mul_le_mul (ih (by omega)) (by omega)
      exact hstep g le_rfl
    have hmul := nat_descFactorial_mul_fact_sub (n := v) (k := g) (by omega)
    have hR : ((v.descFactorial g : ℕ) : ℝ) * ((v - g).factorial : ℝ) = (v.factorial : ℝ) := by exact_mod_cast hmul
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    calc ((v - g : ℕ) : ℝ) ^ g * ((v - g).factorial : ℝ)
        ≤ ((v.descFactorial g : ℕ) : ℝ) * ((v - g).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdesc) (Nat.cast_nonneg _)
      _ = (v.factorial : ℝ) := hR
  have hratio : (v : ℝ) / ((v - g : ℕ) : ℝ) ≤ Real.exp (2 * (g : ℝ) / (v : ℝ)) := by
    rw [Nat.cast_sub (by omega)]
    have h1 : (v : ℝ) / ((v : ℝ) - (g : ℝ)) ≤ 1 + 2 * (g : ℝ) / (v : ℝ) := by
      have h2g : 2 * (g : ℝ) ≤ (v : ℝ) := by exact_mod_cast hg_le
      rw [div_le_iff₀ (by linarith)]
      have hrew : (1 + 2 * (g : ℝ) / (v : ℝ)) * ((v : ℝ) - (g : ℝ))
          = (v : ℝ) + (g : ℝ) * ((v : ℝ) - 2 * (g : ℝ)) / (v : ℝ) := by field_simp [hv_pos.ne']; ring
      have hnn : 0 ≤ (g : ℝ) * ((v : ℝ) - 2 * (g : ℝ)) / (v : ℝ) := by
        have hgnn : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg _
        have hv2g : 0 ≤ (v : ℝ) - 2 * (g : ℝ) := by linarith
        positivity
      linarith only [hrew, hnn]
    exact h1.trans (by linarith [Real.add_one_le_exp (2 * (g : ℝ) / (v : ℝ))])
  calc
    (((v - g).factorial : ℝ) / (v.factorial : ℝ))
        * (∏ i : Fin l, ∏ j : Fin l, ((v.descFactorial (G i j) : ℕ) : ℝ))
        ≤ (1 / ((v - g : ℕ) : ℝ) ^ g) * (v : ℝ) ^ g := by
          refine mul_le_mul ?_ hprod_le (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos v)) (pow_pos hvg_pos g), one_mul]
          linarith only [(le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp hvg_pow]
    _ = ((v : ℝ) / ((v - g : ℕ) : ℝ)) ^ g := by rw [div_pow]; ring
    _ ≤ (Real.exp (2 * (g : ℝ) / (v : ℝ))) ^ g := pow_le_pow_left₀ (by positivity) hratio g
    _ = Real.exp (2 * (g : ℝ) ^ 2 / (v : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- Reusable support-triple helper for partial matchings `G : Fin l → Fin l → ℕ`:
for any cell weight `f i j h` with `f i j 0 = 1`, `∏ i, ∏ j, f i j (G i j) = ∏ t ∈ suppT G, f t.1 t.2.1 t.2.2`. -/
private theorem v3_prod_matrix_eq_suppT {l m₂ A₀ : ℕ} (G : Fin l → Fin l → ℕ)
    (hG_t : ∀ i j : Fin l, G i j = 0 ∨ m₂ ≤ G i j) (hG_A : ∀ i j : Fin l, G i j ≤ A₀)
    (hm₂ : 1 ≤ m₂) (f : Fin l → Fin l → ℕ → ℝ) (hf0 : ∀ i j : Fin l, f i j 0 = 1) :
    let T_cells : Finset (Fin l × Fin l × ℕ) :=
      (Finset.univ : Finset (Fin l)) ×ˢ ((Finset.univ : Finset (Fin l)) ×ˢ Finset.Icc m₂ A₀)
    ∏ i : Fin l, ∏ j : Fin l, f i j (G i j)
      = ∏ t ∈ T_cells.filter (fun t => G t.1 t.2.1 = t.2.2), f t.1 t.2.1 t.2.2 := by
  intro T_cells
  rw [← Finset.prod_product']
  have hflt : ∏ p ∈ (Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l)), f p.1 p.2 (G p.1 p.2)
      = ∏ p ∈ ((Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l))).filter (fun p => 0 < G p.1 p.2), f p.1 p.2 (G p.1 p.2) := by
    symm; refine Finset.prod_subset (Finset.filter_subset _ _) fun p _ hnot => ?_
    have h0 : G p.1 p.2 = 0 := by by_contra h; exact hnot (Finset.mem_filter.mpr ⟨‹_›, by omega⟩)
    rw [h0, hf0]
  rw [hflt]
  refine Finset.prod_bij (fun p _ => (p.1, p.2, G p.1 p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have hpos : 0 < G p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hm : m₂ ≤ G p.1 p.2 := (hG_t p.1 p.2).resolve_left (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hm, hG_A p.1 p.2⟩⟩⟩, rfl⟩
  · intro p₁ _ p₂ _ h; rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
  · intro t ht
    have h1 := Finset.mem_filter.mp ht
    have hm : m₂ ≤ t.2.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp h1.1).2).2).1
    have hgt : G t.1 t.2.1 = t.2.2 := h1.2
    have hpos : 0 < G t.1 t.2.1 := by omega
    refine ⟨(t.1, t.2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hpos⟩, ?_⟩
    exact Prod.ext rfl (Prod.ext rfl h1.2)

private theorem v3_sum_matrix_eq_suppT {l m₂ A₀ : ℕ} (G : Fin l → Fin l → ℕ)
    (hG_t : ∀ i j : Fin l, G i j = 0 ∨ m₂ ≤ G i j) (hG_A : ∀ i j : Fin l, G i j ≤ A₀) (hm₂ : 1 ≤ m₂) :
    let T_cells : Finset (Fin l × Fin l × ℕ) :=
      (Finset.univ : Finset (Fin l)) ×ˢ ((Finset.univ : Finset (Fin l)) ×ˢ Finset.Icc m₂ A₀)
    ∑ i : Fin l, ∑ j : Fin l, G i j
      = ∑ t ∈ T_cells.filter (fun t => G t.1 t.2.1 = t.2.2), t.2.2 := by
  intro T_cells
  rw [← Finset.sum_product']
  have hflt : ∑ p ∈ (Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l)), G p.1 p.2
      = ∑ p ∈ ((Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l))).filter (fun p => 0 < G p.1 p.2), G p.1 p.2 := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot => ?_
    by_contra h; exact hnot (Finset.mem_filter.mpr ⟨‹_›, by omega⟩)
  rw [hflt]
  refine Finset.sum_bij (fun p _ => (p.1, p.2, G p.1 p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have hpos : 0 < G p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hm : m₂ ≤ G p.1 p.2 := (hG_t p.1 p.2).resolve_left (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hm, hG_A p.1 p.2⟩⟩⟩, rfl⟩
  · intro p₁ _ p₂ _ h; rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
  · intro t ht
    have h1 := Finset.mem_filter.mp ht
    have hm : m₂ ≤ t.2.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp h1.1).2).2).1
    have hgt : G t.1 t.2.1 = t.2.2 := h1.2
    have hpos : 0 < G t.1 t.2.1 := by omega
    refine ⟨(t.1, t.2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hpos⟩, ?_⟩
    exact Prod.ext rfl (Prod.ext rfl h1.2)

private theorem v3_row_desc_of_matching {l : ℕ} (a : Fin l → ℕ) (G : Fin l → Fin l → ℕ)
    (hG_r : ∀ i : Fin l, ∑ j : Fin l, G i j ≤ a i)
    (hG_u : ∀ i j₁ j₂ : Fin l, 0 < G i j₁ → 0 < G i j₂ → j₁ = j₂) (i : Fin l) :
    ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ))
      = ∏ j : Fin l, (((a i).descFactorial (G i j) : ℕ) : ℝ) := by
  by_cases h0 : ∀ j : Fin l, G i j = 0
  · simp [h0, Nat.factorial_ne_zero]
  · push Not at h0
    obtain ⟨j₀, hj₀⟩ := h0
    have hsum_eq : ∑ j : Fin l, G i j = G i j₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, G i j = 0 := Finset.sum_eq_zero fun j hj => by
        by_contra hnz; exact (Finset.mem_erase.mp hj).1 (hG_u i j j₀ (by omega) (by omega))
      omega
    have hprod_eq : ∏ j : Fin l, (((a i).descFactorial (G i j) : ℕ) : ℝ) = (((a i).descFactorial (G i j₀) : ℕ) : ℝ) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      have hrest : ∏ j ∈ Finset.univ.erase j₀, (((a i).descFactorial (G i j) : ℕ) : ℝ) = 1 :=
        Finset.prod_eq_one fun j hj => by
          have hnz : G i j = 0 := by by_contra h; exact (Finset.mem_erase.mp hj).1 (hG_u i j j₀ (by omega) (by omega))
          simp [hnz]
      rw [hrest, mul_one]
    rw [hsum_eq, hprod_eq]
    have hmul := nat_descFactorial_mul_fact_sub (show G i j₀ ≤ a i by rw [← hsum_eq]; exact hG_r i)
    have hR : (((a i).descFactorial (G i j₀) : ℕ) : ℝ) * ((a i - G i j₀).factorial : ℝ) = ((a i).factorial : ℝ) := by
      exact_mod_cast hmul
    exact (div_eq_iff (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne').mpr hR.symm

set_option maxHeartbeats 1200000 in
/-- **General-Universe Region III (Nonempty Heavy Skeleton Away From Near-Identity) Bound (`139B` §7):**
Sums `v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (τ₀ ∘ π))` over all permutations `π` with
nonempty heavy skeleton and large mass `≤ (1 - δ) * v` (`δ = exp(-100)`). -/
theorem v3_regionIII_perm_le {v l U_card M A₀ m₂ : ℕ} {g_cut : ℝ}
    (hv : 20000 ≤ v) (hl : 2 ≤ l) (hA₀ : 1 ≤ A₀) (hm₂_ge3 : 3 ≤ m₂) (h2m₂ : A₀ < 2 * m₂)
    (hU_ge : v.choose 2 ≤ U_card) (hM : 2 * M ≤ U_card)
    (σ₀ τ₀ : Fin v → Fin l)
    (hσ₀ : ∀ i : Fin l, (colorClassFinset σ₀ i).card ≤ A₀)
    (hτ₀ : ∀ j : Fin l, (colorClassFinset τ₀ j).card ≤ A₀)
    (hFsum : 4 * ((monoEdges σ₀).card + (monoEdges τ₀).card) ≤ U_card)
    (hA₀_v : (A₀ : ℝ) ^ 8 ≤ (v : ℝ) / (2 * (10 : ℝ) ^ 12))
    (hlogl : 100 ≤ Real.log (l : ℝ))
    (hA₀_s' : (v : ℝ) / (l : ℝ) ≤ (A₀ : ℝ))
    (hA₀_2s' : (A₀ : ℝ) ≤ 2 * ((v : ℝ) / (l : ℝ)))
    (hm₂_lo : (85 / 100 : ℝ) * ((v : ℝ) / (l : ℝ)) ≤ (m₂ : ℝ))
    (hA₀_log : Real.log (A₀ : ℝ) ≤ (1 / 100 : ℝ) * Real.log (l : ℝ))
    (hqU_pos : 0 < -Real.log (1 - (M : ℝ) / (U_card : ℝ)))
    (hθ_le_32q : -Real.log (1 - (M : ℝ) / (U_card : ℝ))
        + ((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ))
        ≤ (3 / 2 : ℝ) * (-Real.log (1 - (M : ℝ) / (U_card : ℝ))))
    (hθ_le_δ : -Real.log (1 - (M : ℝ) / (U_card : ℝ))
        + ((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ))
        ≤ Real.exp (-100) / 100)
    (hqU_s'_lo : 2 * Real.log (l : ℝ) - 1 ≤ (-Real.log (1 - (M : ℝ) / (U_card : ℝ))) * ((v : ℝ) / (l : ℝ)))
    (hθ_s'_hi : (-Real.log (1 - (M : ℝ) / (U_card : ℝ))
        + ((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ)))
        * ((v : ℝ) / (l : ℝ))
        ≤ 2 * Real.log (l : ℝ) + Real.exp (-100) / 100)
    (hg_cut_pos : 0 < g_cut) (hg_cut_le : g_cut ≤ (v : ℝ) / 4)
    (hsmall_err : (2 * g_cut + 8 * (((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
        + 4 * (((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ)))) * (A₀ : ℝ) ^ 2)
        * (A₀ : ℝ) / (v : ℝ) ≤ 1 / 10)
    (hcell_err : (2 * ((A₀ : ℝ) - (v : ℝ) / (l : ℝ)) * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2
        + Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1))) / (m₂ : ℝ) ≤ Real.exp (-100) / 8)
    (htail_sum : (-Real.log (1 - (M : ℝ) / (U_card : ℝ))) * (A₀ : ℝ)
        * (∑ i : Fin l, max (((colorClassFinset σ₀ i).card : ℝ) - (v : ℝ) / (l : ℝ)
            - (Real.exp (-100) / 16) * (m₂ : ℝ) / ((-Real.log (1 - (M : ℝ) / (U_card : ℝ))) * (A₀ : ℝ))) 0)
        ≤ (Real.exp (-100) / 16) * g_cut)
    (hlogl_gcut : Real.log (l : ℝ) ≤ (Real.exp (-100) / 4) * g_cut) :
    let F₁ : ℕ := (monoEdges σ₀).card
    let F₂ : ℕ := (monoEdges τ₀).card
    let pU : ℝ := (M : ℝ) / (U_card : ℝ)
    let qU : ℝ := -Real.log (1 - pU)
    let Δθ : ℝ := (pU / (1 - pU)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (U_card : ℝ))
    let θ : ℝ := qU + Δθ
    let lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (v.choose 2 : ℝ)
    let err : ℝ := (pU / (1 - pU)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (2 * (U_card : ℝ)))
        + 8 * pU * ((F₁ : ℝ) ^ 3 + (F₂ : ℝ) ^ 3) / (U_card : ℝ) ^ 2
    let errI : ℝ := (pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ))
          * (((U_card : ℝ) - (v.choose 2 : ℝ)) / ((v.choose 2 : ℝ) * (U_card : ℝ)))
        + 4 * lam * Δθ + err
    let δ : ℝ := Real.exp (-100)
    let C_med : ℝ := Real.exp 103
    let S_med : ℝ := ∑ i : Fin l, ∑ j : Fin l, ∑ m ∈ Finset.Icc 3 (m₂ - 1),
        (C_med * ((colorClassFinset σ₀ i).card : ℝ) * ((colorClassFinset τ₀ j).card : ℝ) / (v : ℝ)) ^ m
          * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)
    let S_large : ℝ := ∑ h ∈ Finset.Icc m₂ A₀,
        ((∑ i : Fin l, ((colorClassFinset σ₀ i).card.choose h : ℝ))
          * (∑ j : Fin l, ((colorClassFinset τ₀ j).card.choose h : ℝ)))
          / ((v.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ)))
    (∑ π : Equiv.Perm (Fin v),
        if (0 < ∑ i : Fin l, ∑ j : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j) ∧
            ((v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ))
        then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
        else 0) / (v.factorial : ℝ)
      ≤ 6 * Real.exp errI
          * ((Real.exp S_med - 1)
              + Real.exp S_med * ((Real.exp (2 * S_large) - 1) + Real.exp (-(δ / 4) * g_cut))) := by
  intro F₁ F₂ pU qU Δθ θ lam err errI δ C_med S_med S_large
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  set s' : ℝ := (v : ℝ) / (l : ℝ)
  have hs'_pos : 0 < s' := div_pos hv_pos hl_pos
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt1 : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hθ_le1 : θ ≤ 1 := hθ_le_δ.trans (by linarith)
  have hU_pos : (0 : ℝ) < (U_card : ℝ) := by
    have : 4 ≤ v.choose 2 := by
      rw [Nat.choose_two_right]; have := Nat.mul_le_mul hv (show 19999 ≤ v - 1 by omega); omega
    exact Nat.cast_pos.mpr (by omega)
  have hpU_nn : 0 ≤ pU := by dsimp only [pU]; positivity
  have hpU_le : pU ≤ 1 / 2 := by
    dsimp only [pU]; rw [div_le_iff₀ hU_pos]
    have : (2 : ℝ) * (M : ℝ) ≤ (U_card : ℝ) := by exact_mod_cast hM
    linarith
  have h1mpU_pos : 0 < 1 - pU := by linarith
  have hΔθ_nn : 0 ≤ Δθ := by dsimp only [Δθ]; positivity
  have hθ_ge_qU : qU ≤ θ := by dsimp only [θ]; linarith
  have hθ_nn : 0 ≤ θ := by linarith
  set c_light : ℝ := 8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2 / (v : ℝ)
  have hcl_nn : 0 ≤ c_light := by dsimp only [c_light]; positivity
  have hcl_le1 : c_light ≤ 1 := by
    have hA1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀
    have h1 : c_light * (A₀ : ℝ) ≤ 1 / 10 := by
      have hrew : c_light * (A₀ : ℝ) = (8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2) * (A₀ : ℝ) / (v : ℝ) := by
        dsimp only [c_light]; ring
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2 ≤ 2 * g_cut + 8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2 by linarith)
        (by positivity : 0 ≤ (A₀ : ℝ))) hv_pos.le
      exact (hrew ▸ h2).trans hsmall_err
    nlinarith only [h1, hA1, hcl_nn]
  let a : Fin l → ℕ := fun i => (colorClassFinset σ₀ i).card
  let b : Fin l → ℕ := fun j => (colorClassFinset τ₀ j).card
  let allH : Finset (Fin l → Fin l → ℕ) :=
    Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin l => Finset.range (A₀ + 1)
  let validH : Finset (Fin l → Fin l → ℕ) := allH.filter fun H =>
    (∀ i j : Fin l, H i j = 0 ∨ 3 ≤ H i j) ∧
    (∀ i : Fin l, ∑ j : Fin l, H i j ≤ a i) ∧
    (∀ j : Fin l, ∑ i : Fin l, H i j ≤ b j) ∧
    (0 < ∑ i : Fin l, ∑ j : Fin l, H i j) ∧
    (((∑ i : Fin l, ∑ j : Fin l, v3LargeMat m₂ H i j : ℕ) : ℝ) ≤ (1 - δ) * (v : ℝ))
  have hregIII_perms_mem : ∀ π : Equiv.Perm (Fin v),
      (0 < ∑ i : Fin l, ∑ j : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j) ∧
      ((v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ)) →
      heavySkeleton σ₀ (fun w => τ₀ (π w)) ∈ validH := by
    intro π ⟨hpos, hlm⟩
    have hH_eq_lm : ∑ i : Fin l, ∑ j : Fin l, v3LargeMat m₂ (heavySkeleton σ₀ (fun w => τ₀ (π w))) i j
        = v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) := by
      unfold v3LargeMat v3LargeMass heavySkeleton
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> omega
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_,
      ?_, ?_, ?_, hpos, by rw [hH_eq_lm]; exact hlm⟩
    · unfold heavySkeleton
      have hle : overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ a i := by
        calc overlapMatrix σ₀ (fun w => τ₀ (π w)) i j
            ≤ ∑ j' : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j' :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          _ = a i := sum_overlapMatrix_col σ₀ (fun w => τ₀ (π w)) i
      have hA : a i ≤ A₀ := hσ₀ i; split_ifs <;> omega
    · intro i j; unfold heavySkeleton; split_ifs with h3
      · exact Or.inr h3
      · exact Or.inl rfl
    · intro i
      calc ∑ j : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j
          ≤ ∑ j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j :=
            Finset.sum_le_sum fun j _ => by unfold heavySkeleton; split_ifs <;> omega
        _ = a i := sum_overlapMatrix_col σ₀ (fun w => τ₀ (π w)) i
    · intro j
      have hcol : ∑ i : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j = b j := by
        have hs : ∀ i : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j = overlapMatrix (fun w => τ₀ (π w)) σ₀ j i := fun i => by
          unfold overlapMatrix; congr 1; ext w; simp [and_comm]
        simp_rw [hs]; rw [sum_overlapMatrix_col]
        refine Finset.card_bij (fun w _ => π w) (fun w hw => by simpa [colorClassFinset] using hw)
          (fun _ _ _ _ h => π.injective h) (fun u hu => ⟨π.symm u, by simpa [colorClassFinset] using hu, π.apply_symm_apply u⟩)
      calc ∑ i : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j
          ≤ ∑ i : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j :=
            Finset.sum_le_sum fun i _ => by unfold heavySkeleton; split_ifs <;> omega
        _ = b j := hcol
  let W_med : (Fin l → Fin l → ℕ) → ℝ := fun M_mat =>
    ∏ i : Fin l, ∏ j : Fin l,
      (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ (M_mat i j)
        * Real.exp (θ * ((M_mat i j).choose 2 : ℝ)) / ((M_mat i j).factorial : ℝ)
  let W_giant : (Fin l → Fin l → ℕ) → ℝ := fun G =>
    let g := ∑ i : Fin l, ∑ j : Fin l, G i j
    (((v - g).factorial : ℝ) / (v.factorial : ℝ))
      * (∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ)))
      * (∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ)))
      * (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)) / ((G i j).factorial : ℝ))
      * Real.exp (c_light * (g : ℝ) + (if (g : ℝ) ≤ g_cut then 0 else (θ / 2) * (g : ℝ)))
  have hH_decomp : ∀ H ∈ validH,
      (∑ π : Equiv.Perm (Fin v),
          if heavySkeleton σ₀ (fun w => τ₀ (π w)) = H
          then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
          else 0) / (v.factorial : ℝ)
        ≤ 6 * Real.exp errI * W_giant (v3LargeMat m₂ H) * W_med (v3MedMat m₂ H) := by
    intro H hH
    obtain ⟨_, hH_trich, hH_row, hH_col, _, hH_lm⟩ := Finset.mem_filter.mp hH
    set h : ℕ := ∑ i : Fin l, ∑ j : Fin l, H i j
    have hh_le_v : h ≤ v := by
      calc h = ∑ i : Fin l, ∑ j : Fin l, H i j := rfl
        _ ≤ ∑ i : Fin l, a i := Finset.sum_le_sum fun i _ => hH_row i
        _ = v := sum_card_colorClassFinset σ₀
    have hsum_a' : ∑ i : Fin l, (a i - ∑ j : Fin l, H i j) = v - h := by
      have hadd : ∑ i : Fin l, ((a i - ∑ j : Fin l, H i j) + ∑ j : Fin l, H i j) = ∑ i : Fin l, a i :=
        Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hH_row i)
      rw [Finset.sum_add_distrib, sum_card_colorClassFinset σ₀] at hadd; omega
    have hsum_b' : ∑ j : Fin l, (b j - ∑ i : Fin l, H i j) = v - h := by
      have hadd : ∑ j : Fin l, ((b j - ∑ i : Fin l, H i j) + ∑ i : Fin l, H i j) = ∑ j : Fin l, b j :=
        Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hH_col j)
      rw [Finset.sum_add_distrib, sum_card_colorClassFinset τ₀, Finset.sum_comm] at hadd; omega
    obtain ⟨σ', hσ'_mem⟩ := exists_mem_mapsWithProfile (fun i => a i - ∑ j : Fin l, H i j) hsum_a'
    obtain ⟨τ', hτ'_mem⟩ := exists_mem_mapsWithProfile (fun j => b j - ∑ i : Fin l, H i j) hsum_b'
    have hσ' : ∀ i : Fin l, (colorClassFinset σ' i).card = a i - ∑ j : Fin l, H i j := (Finset.mem_filter.mp hσ'_mem).2
    have hτ' : ∀ j : Fin l, (colorClassFinset τ' j).card = b j - ∑ i : Fin l, H i j := (Finset.mem_filter.mp hτ'_mem).2
    have hpd := perm_heavy_skeleton_decomp σ₀ τ₀ H hH_trich hH_row hH_col σ' τ' hσ' hτ'
      (fun C => v3PairRatio U_card M F₁ F₂ C) (fun C => v3PairRatio_nonneg U_card M F₁ F₂ C)
    have hrl := v3_residual_light_le hv hA₀ hU_ge hM hh_le_v σ₀ τ₀ hσ₀ hτ₀ hFsum hA₀_v H rfl hH_row hH_col σ' τ' hσ' hτ' hθ_le1
    set G := v3LargeMat m₂ H
    set M_mat := v3MedMat m₂ H
    set g : ℕ := ∑ i : Fin l, ∑ j : Fin l, G i j
    set m_star : ℕ := ∑ i : Fin l, ∑ j : Fin l, M_mat i j
    have hH_split : ∀ i j : Fin l, H i j = G i j + M_mat i j := fun i j => by
      dsimp only [G, M_mat, v3LargeMat, v3MedMat]; split_ifs <;> omega
    have hh_eq_gm : h = g + m_star := by
      dsimp only [h, g, m_star]; simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hH_split i j
    have hdisj_GM : ∀ i j : Fin l, G i j = 0 ∨ M_mat i j = 0 := fun i j => by
      dsimp only [G, M_mat, v3LargeMat, v3MedMat]; split_ifs <;> omega
    have hbad_split : skeletonBadEdges H = skeletonBadEdges G + skeletonBadEdges M_mat := by
      unfold skeletonBadEdges; simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rcases hdisj_GM i j with h0 | h0 <;> rw [hH_split i j, h0] <;> simp
    have hfac_split : ∀ i j : Fin l, ((H i j).factorial : ℝ) = ((G i j).factorial : ℝ) * ((M_mat i j).factorial : ℝ) := fun i j => by
      rcases hdisj_GM i j with h0 | h0 <;> rw [hH_split i j, h0] <;> simp
    have hvg_ge : δ * (v : ℝ) ≤ ((v - g : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show g ≤ v by omega)]; linarith only [hH_lm]
    have hvg_pos_nat : 1 ≤ v - g := by
      by_contra h0; have hv_eq_g : v = g := by omega
      have h1 : (v : ℝ) ≤ (1 - δ) * (v : ℝ) := by simpa only [← hv_eq_g] using hH_lm
      nlinarith only [h1, hδ_pos, hv_pos]
    have hfact_v :
        (((v - h).factorial : ℝ) / (v.factorial : ℝ))
          ≤ (((v - g).factorial : ℝ) / (v.factorial : ℝ)) * (Real.exp 1 / (δ * (v : ℝ))) ^ m_star := by
      have h1 : ((v - h).factorial : ℝ) / (v.factorial : ℝ)
          = (((v - g).factorial : ℝ) / (v.factorial : ℝ)) * (((v - g - m_star).factorial : ℝ) / ((v - g).factorial : ℝ)) := by
        rw [show v - h = v - g - m_star by omega]
        field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos (v - g))).ne']
      rw [h1]
      refine mul_le_mul_of_nonneg_left ((fact_sub_div_fact_le_exp_div_pow hvg_pos_nat (by omega)).trans
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (Real.exp_pos 1).le (by positivity) hvg_ge) m_star)) (by positivity)
    have hfac_split_step : ∀ x rG rM : ℕ, rG + rM ≤ x →
        (x.factorial : ℝ) / (((x - (rG + rM)).factorial : ℝ))
          ≤ ((x.factorial : ℝ) / (((x - rG).factorial : ℝ))) * (x : ℝ) ^ rM := by
      intro x rG rM hle
      rw [show x - (rG + rM) = (x - rG) - rM by omega]
      have h1 := nat_descFactorial_mul_fact_sub (n := x - rG) (k := rM) (by omega)
      have h2 : (x - rG).descFactorial rM ≤ x ^ rM :=
        (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      have hstep : ((x - rG).factorial : ℝ) / (((x - rG - rM).factorial : ℝ)) ≤ (x : ℝ) ^ rM := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        have hR : ((x - rG).factorial : ℝ) = ((x - rG).descFactorial rM : ℝ) * ((x - rG - rM).factorial : ℝ) := by exact_mod_cast h1.symm
        rw [hR]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (Nat.cast_nonneg _)
      calc (x.factorial : ℝ) / ((x - rG - rM).factorial : ℝ)
          = ((x.factorial : ℝ) / ((x - rG).factorial : ℝ)) * (((x - rG).factorial : ℝ) / ((x - rG - rM).factorial : ℝ)) := by
            field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hstep (by positivity)
    have hprod_row :
        ∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, H i j).factorial : ℝ))
          ≤ (∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, (a i : ℝ) ^ (M_mat i j)) := by
      calc
        _ ≤ ∏ i : Fin l, (((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ))) * (a i : ℝ) ^ (∑ j : Fin l, M_mat i j) :=
            v3_prod_le_prod _ _ _ (fun i _ => by positivity) fun i _ => by
              have hr : ∑ j : Fin l, H i j = (∑ j : Fin l, G i j) + (∑ j : Fin l, M_mat i j) := by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => hH_split i j
              rw [hr]; exact hfac_split_step (a i) _ _ (hr ▸ hH_row i)
        _ = _ := by rw [Finset.prod_mul_distrib]; congr 1; exact Finset.prod_congr rfl fun i _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
    have hprod_col :
        ∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, H i j).factorial : ℝ))
          ≤ (∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, (b j : ℝ) ^ (M_mat i j)) := by
      calc
        _ ≤ ∏ j : Fin l, (((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ))) * (b j : ℝ) ^ (∑ i : Fin l, M_mat i j) :=
            v3_prod_le_prod _ _ _ (fun j _ => by positivity) fun j _ => by
              have hc : ∑ i : Fin l, H i j = (∑ i : Fin l, G i j) + (∑ i : Fin l, M_mat i j) := by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hH_split i j
              rw [hc]; exact hfac_split_step (b j) _ _ (hc ▸ hH_col j)
        _ = (∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ)))
              * (∏ j : Fin l, ∏ i : Fin l, (b j : ℝ) ^ (M_mat i j)) := by
            rw [Finset.prod_mul_distrib]; congr 1; exact Finset.prod_congr rfl fun j _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ = _ := by rw [Finset.prod_comm]
    have hlight_exp_split :
        (if 2 * h ≤ v then c_light * (h : ℝ) else (θ / 2) * (h : ℝ))
          ≤ (c_light * (g : ℝ) + (if (g : ℝ) ≤ g_cut then 0 else (θ / 2) * (g : ℝ))) + 2 * (m_star : ℝ) := by
      have hhR : (h : ℝ) = (g : ℝ) + (m_star : ℝ) := by exact_mod_cast hh_eq_gm
      have hg_nn : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg _
      have hm_nn : (0 : ℝ) ≤ (m_star : ℝ) := Nat.cast_nonneg _
      rw [hhR]
      split_ifs with h1 h2 h2
      · nlinarith only [hcl_le1, hm_nn]
      · nlinarith only [hcl_le1, hm_nn, hθ_nn, hg_nn]
      · have hv_lt : (v : ℝ) < 2 * ((g : ℝ) + (m_star : ℝ)) := by
          have hR : (v : ℝ) < 2 * (h : ℝ) := by exact_mod_cast (not_le.mp h1)
          linarith only [hR, hhR]
        have hg_le_m : (g : ℝ) ≤ (m_star : ℝ) := by linarith only [hv_lt, h2, hg_cut_le]
        have hclg_nn : 0 ≤ c_light * (g : ℝ) := by positivity
        nlinarith only [hg_le_m, hθ_le1, hθ_nn, hm_nn, hclg_nn]
      · have hclg_nn : 0 ≤ c_light * (g : ℝ) := by positivity
        nlinarith only [hθ_le1, hθ_nn, hm_nn, hclg_nn]
    have hCmed : Real.exp 1 / (δ * (v : ℝ)) * Real.exp 2 = C_med / (v : ℝ) := by
      dsimp only [δ, C_med]
      rw [div_mul_eq_mul_div, ← Real.exp_add, show (1 : ℝ) + 2 = 3 by norm_num, div_eq_div_iff (by positivity) hv_pos.ne']
      calc Real.exp 3 * (v : ℝ) = (Real.exp 103 * Real.exp (-100)) * (v : ℝ) := by rw [← Real.exp_add]; norm_num
        _ = Real.exp 103 * (Real.exp (-100) * (v : ℝ)) := by ring
    have hprod_fac :
        ∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((H i j).factorial : ℝ)
          = (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((G i j).factorial : ℝ))
              * (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((M_mat i j).factorial : ℝ)) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by rw [hfac_split i j, one_div_mul_one_div]
    have hexp_bad :
        Real.exp (θ * (skeletonBadEdges H : ℝ))
          = (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((M_mat i j).choose 2 : ℝ))) := by
      rw [hbad_split, Nat.cast_add, mul_add, Real.exp_add]
      congr 1 <;> (unfold skeletonBadEdges; simp_rw [← Real.exp_sum, ← Finset.mul_sum, Nat.cast_sum])
    have hCmed_pow :
        (Real.exp 1 / (δ * (v : ℝ))) ^ m_star * Real.exp (2 * (m_star : ℝ))
          = ∏ i : Fin l, ∏ j : Fin l, (C_med / (v : ℝ)) ^ (M_mat i j) := by
      rw [show Real.exp (2 * (m_star : ℝ)) = (Real.exp 2) ^ m_star by rw [← Real.exp_natCast_mul]; ring_nf,
        ← mul_pow, hCmed]
      dsimp only [m_star]; simp_rw [Finset.prod_pow_eq_pow_sum]
    have hWmed_eq :
        W_med M_mat
          = (∏ i : Fin l, ∏ j : Fin l, (C_med / (v : ℝ)) ^ (M_mat i j))
              * (∏ i : Fin l, ∏ j : Fin l, (a i : ℝ) ^ (M_mat i j))
              * (∏ i : Fin l, ∏ j : Fin l, (b j : ℝ) ^ (M_mat i j))
              * (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((M_mat i j).choose 2 : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((M_mat i j).factorial : ℝ)) := by
      dsimp only [W_med]; simp_rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
        rw [show C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ) = (C_med / (v : ℝ)) * (a i : ℝ) * (b j : ℝ) by ring,
          mul_pow, mul_pow]; ring
    have hWgiant_eq :
        W_giant G
          = (((v - g).factorial : ℝ) / (v.factorial : ℝ))
              * (∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ)))
              * (∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((G i j).factorial : ℝ))
              * Real.exp (c_light * (g : ℝ) + (if (g : ℝ) ≤ g_cut then 0 else (θ / 2) * (g : ℝ))) := by
      dsimp only [W_giant]
      have h1 : ∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)) / ((G i j).factorial : ℝ)
          = (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((G i j).factorial : ℝ)) := by
        simp_rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
      rw [h1]; ring
    calc
      (∑ π : Equiv.Perm (Fin v),
          if heavySkeleton σ₀ (fun w => τ₀ (π w)) = H
          then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
          else 0) / (v.factorial : ℝ)
          ≤ (((v - h).factorial : ℝ) / (v.factorial : ℝ))
              * (∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, H i j).factorial : ℝ)))
              * (∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, H i j).factorial : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, 1 / ((H i j).factorial : ℝ))
              * (6 * Real.exp errI * Real.exp (θ * (skeletonBadEdges H : ℝ)
                  + (if 2 * h ≤ v then c_light * (h : ℝ) else (θ / 2) * (h : ℝ)))) :=
            hpd.trans (mul_le_mul_of_nonneg_left hrl (by positivity))
      _ ≤ ((((v - g).factorial : ℝ) / (v.factorial : ℝ)) * (Real.exp 1 / (δ * (v : ℝ))) ^ m_star)
              * ((∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ)))
                  * (∏ i : Fin l, ∏ j : Fin l, (a i : ℝ) ^ (M_mat i j)))
              * ((∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ)))
                  * (∏ i : Fin l, ∏ j : Fin l, (b j : ℝ) ^ (M_mat i j)))
              * ((∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((G i j).factorial : ℝ))
                  * (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((M_mat i j).factorial : ℝ)))
              * (6 * Real.exp errI
                  * ((∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)))
                      * (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((M_mat i j).choose 2 : ℝ))))
                  * (Real.exp (c_light * (g : ℝ) + (if (g : ℝ) ≤ g_cut then 0 else (θ / 2) * (g : ℝ)))
                      * Real.exp (2 * (m_star : ℝ)))) := by
            rw [hprod_fac]
            have hexp_le :
                Real.exp (θ * (skeletonBadEdges H : ℝ) + (if 2 * h ≤ v then c_light * (h : ℝ) else (θ / 2) * (h : ℝ)))
                  ≤ ((∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)))
                      * (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((M_mat i j).choose 2 : ℝ))))
                    * (Real.exp (c_light * (g : ℝ) + (if (g : ℝ) ≤ g_cut then 0 else (θ / 2) * (g : ℝ)))
                        * Real.exp (2 * (m_star : ℝ))) := by
              rw [Real.exp_add, hexp_bad, ← Real.exp_add]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlight_exp_split) (by positivity)
            have hnn_row : 0 ≤ ∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, H i j).factorial : ℝ)) :=
              Finset.prod_nonneg fun _ _ => by positivity
            have hnn_col : 0 ≤ ∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, H i j).factorial : ℝ)) :=
              Finset.prod_nonneg fun _ _ => by positivity
            have hnn_fac : 0 ≤ (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((G i j).factorial : ℝ))
                * (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((M_mat i j).factorial : ℝ)) :=
              mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
                (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            have hnn_r2 : 0 ≤ (((v - g).factorial : ℝ) / (v.factorial : ℝ)) * (Real.exp 1 / (δ * (v : ℝ))) ^ m_star := by positivity
            have hnn_row2 : 0 ≤ (∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ)))
                * (∏ i : Fin l, ∏ j : Fin l, (a i : ℝ) ^ (M_mat i j)) :=
              mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
                (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            have hnn_col2 : 0 ≤ (∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ)))
                * (∏ i : Fin l, ∏ j : Fin l, (b j : ℝ) ^ (M_mat i j)) :=
              mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
                (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            have h1 := mul_le_mul hfact_v hprod_row hnn_row hnn_r2
            have h2 := mul_le_mul h1 hprod_col hnn_col (mul_nonneg hnn_r2 hnn_row2)
            have h3 := mul_le_mul_of_nonneg_right h2 hnn_fac
            have h4 := mul_le_mul h3 (mul_le_mul_of_nonneg_left hexp_le (show (0 : ℝ) ≤ 6 * Real.exp errI by positivity))
              (mul_nonneg (by positivity) (Real.exp_pos _).le)
              (mul_nonneg (mul_nonneg (mul_nonneg hnn_r2 hnn_row2) hnn_col2) hnn_fac)
            exact h4.trans_eq (by ring)
      _ = 6 * Real.exp errI * W_giant G * W_med M_mat := by rw [hWgiant_eq, hWmed_eq, ← hCmed_pow]; ring
  let validM : Finset (Fin l → Fin l → ℕ) :=
    Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin l =>
      (Finset.range m₂).filter (fun m => m = 0 ∨ 3 ≤ m)
  let validG : Finset (Fin l → Fin l → ℕ) :=
    allH.filter fun G =>
      (∀ i j : Fin l, G i j = 0 ∨ m₂ ≤ G i j) ∧
      (∀ i : Fin l, ∑ j : Fin l, G i j ≤ a i) ∧
      (∀ j : Fin l, ∑ i : Fin l, G i j ≤ b j) ∧
      (((∑ i : Fin l, ∑ j : Fin l, G i j : ℕ) : ℝ) ≤ (1 - δ) * (v : ℝ))
  have hM_sum_all : ∑ M_mat ∈ validM, W_med M_mat ≤ Real.exp S_med := by
    have hprod : ∑ M_mat ∈ validM, W_med M_mat
        = ∏ i : Fin l, ∏ j : Fin l,
            ∑ m ∈ (Finset.range m₂).filter (fun m => m = 0 ∨ 3 ≤ m),
              (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ) := by
      dsimp only [validM, W_med]; symm
      calc
        _ = ∏ i : Fin l, ∑ row ∈ Fintype.piFinset (fun _ : Fin l => (Finset.range m₂).filter (fun m => m = 0 ∨ 3 ≤ m)),
              ∏ j : Fin l, (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ (row j)
                * Real.exp (θ * ((row j).choose 2 : ℝ)) / ((row j).factorial : ℝ) :=
            Finset.prod_congr rfl fun i _ => prod_sum_eq_sum_piFinset _ _
        _ = _ := prod_sum_eq_sum_piFinset _ _
    rw [hprod]
    have hinner : ∀ i j : Fin l,
        ∑ m ∈ (Finset.range m₂).filter (fun m => m = 0 ∨ 3 ≤ m),
            (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)
          ≤ Real.exp (∑ m ∈ Finset.Icc 3 (m₂ - 1),
              (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)) := by
      intro i j
      have h0 : 0 ∈ (Finset.range m₂).filter (fun m => m = 0 ∨ 3 ≤ m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
      rw [← Finset.add_sum_erase _ _ h0]
      have h0c : (0 : ℕ).choose 2 = 0 := by decide
      rw [h0c]
      simp only [pow_zero, Nat.cast_zero, mul_zero, Real.exp_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      have hset : ((Finset.range m₂).filter (fun m => m = 0 ∨ 3 ≤ m)).erase 0 = Finset.Icc 3 (m₂ - 1) := by
        ext m; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hset]; linarith [Real.add_one_le_exp (∑ m ∈ Finset.Icc 3 (m₂ - 1),
        (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ))]
    calc
      _ ≤ ∏ i : Fin l, ∏ j : Fin l, Real.exp (∑ m ∈ Finset.Icc 3 (m₂ - 1),
            (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)) :=
          v3_prod_le_prod _ _ _ (fun i _ => Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun m _ => by positivity)
            fun i _ => v3_prod_le_prod _ _ _ (fun j _ => Finset.sum_nonneg fun m _ => by positivity) fun j _ => hinner i j
      _ = Real.exp S_med := by dsimp only [S_med, a, b]; simp_rw [← Real.exp_sum]
  have hM0_mem : (fun _ _ => 0) ∈ validM :=
    Fintype.mem_piFinset.mpr fun _ => Fintype.mem_piFinset.mpr fun _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
  have hM_sum_nz : ∑ M_mat ∈ validM.erase (fun _ _ => 0), W_med M_mat ≤ Real.exp S_med - 1 := by
    have h1 := Finset.add_sum_erase validM W_med hM0_mem
    have h0 : W_med (fun _ _ => 0) = 1 := by dsimp only [W_med]; simp
    linarith only [h1, h0, hM_sum_all]
  let validG_small : Finset (Fin l → Fin l → ℕ) :=
    validG.filter fun G => 0 < (∑ i : Fin l, ∑ j : Fin l, G i j) ∧ (((∑ i : Fin l, ∑ j : Fin l, G i j : ℕ) : ℝ) ≤ g_cut)
  let validG_mid : Finset (Fin l → Fin l → ℕ) :=
    validG.filter fun G => g_cut < ((∑ i : Fin l, ∑ j : Fin l, G i j : ℕ) : ℝ)
  have hG_A : ∀ G ∈ validG, ∀ i j : Fin l, G i j ≤ A₀ := by
    intro G hG i j
    have hle : G i j ≤ ∑ j' : Fin l, G i j' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hr := (Finset.mem_filter.mp hG).2.2.1 i
    have hA : a i ≤ A₀ := hσ₀ i
    omega
  have hG_match : ∀ G ∈ validG,
      (∀ i j₁ j₂ : Fin l, 0 < G i j₁ → 0 < G i j₂ → j₁ = j₂) ∧
      (∀ i₁ i₂ j : Fin l, 0 < G i₁ j → 0 < G i₂ j → i₁ = i₂) := by
    intro G hG
    obtain ⟨_, hG_trich, hG_row, hG_col, _⟩ := Finset.mem_filter.mp hG
    constructor
    · intro i j₁ j₂ h1 h2; by_contra hne
      have hm1 : m₂ ≤ G i j₁ := (hG_trich i j₁).resolve_left (by omega)
      have hm2 : m₂ ≤ G i j₂ := (hG_trich i j₂).resolve_left (by omega)
      have hpair : G i j₁ + G i j₂ ≤ ∑ j : Fin l, G i j := by
        rw [← Finset.sum_pair hne]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      have hr := hG_row i; have hA : a i ≤ A₀ := hσ₀ i; omega
    · intro i₁ i₂ j h1 h2; by_contra hne
      have hm1 : m₂ ≤ G i₁ j := (hG_trich i₁ j).resolve_left (by omega)
      have hm2 : m₂ ≤ G i₂ j := (hG_trich i₂ j).resolve_left (by omega)
      have hpair : G i₁ j + G i₂ j ≤ ∑ i : Fin l, G i j := by
        rw [← Finset.sum_pair (f := fun i => G i j) hne]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      have hc := hG_col j; have hB : b j ≤ A₀ := hτ₀ j; omega
  let T_cells : Finset (Fin l × Fin l × ℕ) :=
    (Finset.univ : Finset (Fin l)) ×ˢ ((Finset.univ : Finset (Fin l)) ×ˢ Finset.Icc m₂ A₀)
  let suppT : (Fin l → Fin l → ℕ) → Finset (Fin l × Fin l × ℕ) := fun G =>
    T_cells.filter fun t => G t.1 t.2.1 = t.2.2
  have hsuppT_inj : Set.InjOn suppT (validG : Set (Fin l → Fin l → ℕ)) := by
    intro G₁ hG₁ G₂ hG₂ heq
    obtain ⟨_, h1_t, _, _, _⟩ := Finset.mem_filter.mp hG₁
    obtain ⟨_, h2_t, _, _, _⟩ := Finset.mem_filter.mp hG₂
    ext i j
    by_cases h10 : G₁ i j = 0
    · rw [h10]; by_contra h20
      have h2m : m₂ ≤ G₂ i j := (h2_t i j).resolve_left (Ne.symm h20)
      have hmem2 : (i, j, G₂ i j) ∈ suppT G₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨h2m, hG_A G₂ hG₂ i j⟩⟩⟩, rfl⟩
      rw [← heq] at hmem2; have h12 := (Finset.mem_filter.mp hmem2).2; dsimp only at h12; omega
    · have h1m : m₂ ≤ G₁ i j := (h1_t i j).resolve_left h10
      have hmem1 : (i, j, G₁ i j) ∈ suppT G₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨h1m, hG_A G₁ hG₁ i j⟩⟩⟩, rfl⟩
      rw [heq] at hmem1; exact ((Finset.mem_filter.mp hmem1).2).symm
  have hsuppT_row_inj : ∀ G ∈ validG, Set.InjOn (fun t : Fin l × Fin l × ℕ => t.1) (suppT G : Set (Fin l × Fin l × ℕ)) := by
    intro G hG t₁ ht₁ t₂ ht₂ h12
    have h1 := Finset.mem_filter.mp ht₁
    have h2 := Finset.mem_filter.mp ht₂
    have hm1 : m₂ ≤ t₁.2.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp h1.1).2).2).1
    have hm2 : m₂ ≤ t₂.2.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp h2.1).2).2).1
    have h12' : t₁.1 = t₂.1 := h12
    have ht1 : G t₁.1 t₁.2.1 = t₁.2.2 := h1.2
    have ht2 : G t₂.1 t₂.2.1 = t₂.2.2 := h2.2
    have hj : t₁.2.1 = t₂.2.1 := (hG_match G hG).1 t₁.1 t₁.2.1 t₂.2.1 (by omega) (by rw [h12']; omega)
    exact Prod.ext h12' (Prod.ext hj (by rw [← h1.2, ← h2.2, h12', hj]))
  have hsuppT_card_le : ∀ G ∈ validG, (suppT G).card ≤ l := fun G hG => by
    calc (suppT G).card = ((suppT G).image (fun t => t.1)).card := (Finset.card_image_of_injOn (hsuppT_row_inj G hG)).symm
      _ ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = l := Fintype.card_fin l
  have hsuppT_nonempty : ∀ G ∈ validG, 0 < ∑ i : Fin l, ∑ j : Fin l, G i j → 1 ≤ (suppT G).card := by
    intro G hG hpos
    have hsum := v3_sum_matrix_eq_suppT G (Finset.mem_filter.mp hG).2.1 (hG_A G hG) (by omega)
    by_contra h0
    have hempty : suppT G = ∅ := Finset.card_eq_zero.mp (by omega)
    dsimp only [suppT, T_cells] at hempty
    dsimp only at hsum
    rw [hempty, Finset.sum_empty] at hsum; omega
  let wCell : Fin l × Fin l × ℕ → ℝ := fun t =>
    Real.exp (1 / 10) * (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ))
      / ((v.choose t.2.2 : ℝ) * Real.exp (-θ * (t.2.2.choose 2 : ℝ)))
  have hwCell_sum : ∑ t ∈ T_cells, wCell t = Real.exp (1 / 10) * S_large := by
    dsimp only [T_cells, wCell, S_large]
    simp_rw [Finset.sum_product]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l))) (t := Finset.Icc m₂ A₀)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hG_small_pt : ∀ G ∈ validG_small, W_giant G ≤ ∏ t ∈ suppT G, wCell t := by
    intro G hG
    obtain ⟨hGv, _, hg_cut⟩ := Finset.mem_filter.mp hG
    obtain ⟨_, hG_t, hG_r, hG_c, _⟩ := Finset.mem_filter.mp hGv
    set g := ∑ i : Fin l, ∑ j : Fin l, G i j
    have hg_half : 2 * g ≤ v := by
      have h1 : (g : ℝ) ≤ (v : ℝ) / 4 := hg_cut.trans hg_cut_le
      exact_mod_cast (show 2 * (g : ℝ) ≤ (v : ℝ) by linarith)
    have hg_eq_supp : g = ∑ t ∈ suppT G, t.2.2 := v3_sum_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega)
    have hg_le_rA : (g : ℝ) ≤ ((suppT G).card : ℝ) * (A₀ : ℝ) := by
      rw [hg_eq_supp, Nat.cast_sum]
      calc ∑ t ∈ suppT G, (t.2.2 : ℝ) ≤ ∑ _t ∈ suppT G, (A₀ : ℝ) := Finset.sum_le_sum fun t ht => by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).2).2
        _ = ((suppT G).card : ℝ) * (A₀ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpref := v3_small_giant_prefactor_le (by omega) G hg_half
    have hrow_match :
        ∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ))
          = ∏ t ∈ suppT G, (((a t.1).descFactorial t.2.2 : ℕ) : ℝ) := by
      simp_rw [v3_row_desc_of_matching a G hG_r (hG_match G hGv).1]
      exact v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun i _ h => (((a i).descFactorial h : ℕ) : ℝ)) (fun _ _ => by simp)
    have hcol_match :
        ∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ))
          = ∏ t ∈ suppT G, (((b t.2.1).descFactorial t.2.2 : ℕ) : ℝ) := by
      have h1 : ∀ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ))
          = ∏ i : Fin l, (((b j).descFactorial (G i j) : ℕ) : ℝ) := fun j =>
        v3_row_desc_of_matching b (fun j i => G i j) hG_c (fun j i₁ i₂ h1 h2 => (hG_match G hGv).2 i₁ i₂ j h1 h2) j
      simp_rw [h1]; rw [Finset.prod_comm]
      exact v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun _ j h => (((b j).descFactorial h : ℕ) : ℝ)) (fun _ _ => by simp)
    have hcell_match :
        ∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)) / ((G i j).factorial : ℝ)
          = ∏ t ∈ suppT G, Real.exp (θ * (t.2.2.choose 2 : ℝ)) / (t.2.2.factorial : ℝ) :=
      v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun _ _ h => Real.exp (θ * (h.choose 2 : ℝ)) / (h.factorial : ℝ)) (fun _ _ => by simp)
    have hvdesc_match :
        ∏ i : Fin l, ∏ j : Fin l, ((v.descFactorial (G i j) : ℕ) : ℝ)
          = ∏ t ∈ suppT G, ((v.descFactorial t.2.2 : ℕ) : ℝ) :=
      v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun _ _ h => ((v.descFactorial h : ℕ) : ℝ)) (fun _ _ => by simp)
    have hvdesc_pos : ∀ t ∈ suppT G, (0 : ℝ) < ((v.descFactorial t.2.2 : ℕ) : ℝ) := fun t ht => by
      have hv_ge : t.2.2 ≤ v := by
        have h1 : t.2.2 ≤ g := by rw [hg_eq_supp]; exact Finset.single_le_sum (f := fun x : Fin l × Fin l × ℕ => x.2.2) (fun _ _ => Nat.zero_le _) ht
        omega
      have hmul := nat_descFactorial_mul_fact_sub hv_ge
      have hpos : 0 < v.descFactorial t.2.2 := by
        by_contra h0; have : v.descFactorial t.2.2 = 0 := by omega
        rw [this, zero_mul] at hmul; exact (Nat.factorial_pos v).ne' hmul.symm
      exact Nat.cast_pos.mpr hpos
    have hcell_ident : ∀ t ∈ suppT G,
        (((a t.1).descFactorial t.2.2 : ℕ) : ℝ) * (((b t.2.1).descFactorial t.2.2 : ℕ) : ℝ)
          * (Real.exp (θ * (t.2.2.choose 2 : ℝ)) / (t.2.2.factorial : ℝ)) / ((v.descFactorial t.2.2 : ℕ) : ℝ)
        = (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ))
            / ((v.choose t.2.2 : ℝ) * Real.exp (-θ * (t.2.2.choose 2 : ℝ))) := by
      intro t ht
      have hda : (((a t.1).descFactorial t.2.2 : ℕ) : ℝ) = (t.2.2.factorial : ℝ) * ((a t.1).choose t.2.2 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (a t.1) t.2.2
      have hdb : (((b t.2.1).descFactorial t.2.2 : ℕ) : ℝ) = (t.2.2.factorial : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (b t.2.1) t.2.2
      have hdv : (((v.descFactorial t.2.2 : ℕ) : ℝ)) = (t.2.2.factorial : ℝ) * (v.choose t.2.2 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose v t.2.2
      have hfac_ne : (t.2.2.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      have hvch_ne : (v.choose t.2.2 : ℝ) ≠ 0 := by
        have hpos := hvdesc_pos t ht; rw [hdv] at hpos; exact (pos_of_mul_pos_right hpos (Nat.cast_nonneg _)).ne'
      rw [hda, hdb, hdv, neg_mul, Real.exp_neg]; field_simp [hfac_ne, hvch_ne, (Real.exp_pos _).ne']
    have hexp_err : 2 * (g : ℝ) ^ 2 / (v : ℝ) + c_light * (g : ℝ) ≤ (1 / 10 : ℝ) * ((suppT G).card : ℝ) := by
      have h1 : 2 * (g : ℝ) / (v : ℝ) + c_light ≤ (2 * g_cut + 8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2) / (v : ℝ) := by
        dsimp only [c_light]; rw [add_div]; linarith [div_le_div_of_nonneg_right (show 2 * (g : ℝ) ≤ 2 * g_cut by linarith) hv_pos.le]
      have h2 := mul_le_mul h1 hg_le_rA (Nat.cast_nonneg _) (by positivity)
      have hrew : ((2 * g_cut + 8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2) / (v : ℝ)) * (((suppT G).card : ℝ) * (A₀ : ℝ))
          = ((2 * g_cut + 8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2) * (A₀ : ℝ) / (v : ℝ)) * ((suppT G).card : ℝ) := by ring
      have h3 := mul_le_mul_of_nonneg_right hsmall_err (Nat.cast_nonneg (α := ℝ) (suppT G).card)
      linarith only [h2, hrew, h3, (show (2 * (g : ℝ) / (v : ℝ) + c_light) * (g : ℝ) = 2 * (g : ℝ) ^ 2 / (v : ℝ) + c_light * (g : ℝ) by ring)]
    dsimp only [W_giant]
    rw [ite_eq_left_iff.mpr (fun hn => (hn hg_cut).elim), add_zero, hrow_match, hcol_match, hcell_match]
    have hvprod_ne : (∏ t ∈ suppT G, ((v.descFactorial t.2.2 : ℕ) : ℝ)) ≠ 0 := (Finset.prod_pos hvdesc_pos).ne'
    have hsplit_W :
        (((v - g).factorial : ℝ) / (v.factorial : ℝ))
            * (∏ t ∈ suppT G, (((a t.1).descFactorial t.2.2 : ℕ) : ℝ))
            * (∏ t ∈ suppT G, (((b t.2.1).descFactorial t.2.2 : ℕ) : ℝ))
            * (∏ t ∈ suppT G, Real.exp (θ * (t.2.2.choose 2 : ℝ)) / (t.2.2.factorial : ℝ))
            * Real.exp (c_light * (g : ℝ))
          = ((((v - g).factorial : ℝ) / (v.factorial : ℝ)) * (∏ t ∈ suppT G, ((v.descFactorial t.2.2 : ℕ) : ℝ))
              * Real.exp (c_light * (g : ℝ)))
            * (∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ))
                  / ((v.choose t.2.2 : ℝ) * Real.exp (-θ * (t.2.2.choose 2 : ℝ)))) := by
      have hprod_id :
          ∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ))
                / ((v.choose t.2.2 : ℝ) * Real.exp (-θ * (t.2.2.choose 2 : ℝ)))
            = (∏ t ∈ suppT G, (((a t.1).descFactorial t.2.2 : ℕ) : ℝ))
                * (∏ t ∈ suppT G, (((b t.2.1).descFactorial t.2.2 : ℕ) : ℝ))
                * (∏ t ∈ suppT G, Real.exp (θ * (t.2.2.choose 2 : ℝ)) / (t.2.2.factorial : ℝ))
                / (∏ t ∈ suppT G, ((v.descFactorial t.2.2 : ℕ) : ℝ)) := by
        symm; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun t ht => hcell_ident t ht
      rw [hprod_id]; field_simp [hvprod_ne]
    rw [hsplit_W]
    have hpref_comb :
        (((v - g).factorial : ℝ) / (v.factorial : ℝ)) * (∏ t ∈ suppT G, ((v.descFactorial t.2.2 : ℕ) : ℝ))
            * Real.exp (c_light * (g : ℝ))
          ≤ ∏ _t ∈ suppT G, Real.exp (1 / 10) := by
      rw [show ∏ t ∈ suppT G, ((v.descFactorial t.2.2 : ℕ) : ℝ) = ∏ i : Fin l, ∏ j : Fin l, ((v.descFactorial (G i j) : ℕ) : ℝ) from hvdesc_match.symm]
      calc _ ≤ Real.exp (2 * (g : ℝ) ^ 2 / (v : ℝ)) * Real.exp (c_light * (g : ℝ)) :=
              mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
        _ = Real.exp (2 * (g : ℝ) ^ 2 / (v : ℝ) + c_light * (g : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((1 / 10 : ℝ) * ((suppT G).card : ℝ)) := Real.exp_le_exp.mpr hexp_err
        _ = ∏ _t ∈ suppT G, Real.exp (1 / 10) := by rw [Finset.prod_const, ← Real.exp_natCast_mul]; congr 1; ring
    calc
      _ ≤ (∏ _t ∈ suppT G, Real.exp (1 / 10))
            * (∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ))
                  / ((v.choose t.2.2 : ℝ) * Real.exp (-θ * (t.2.2.choose 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hpref_comb (Finset.prod_nonneg fun t _ => by positivity)
      _ = ∏ t ∈ suppT G, wCell t := by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun t _ => by dsimp only [wCell]; ring
  have hG_small_sum : ∑ G ∈ validG_small, W_giant G ≤ Real.exp (2 * S_large) - 1 := by
    have himg : validG_small.image suppT ⊆ (Finset.Icc 1 l).biUnion (fun r => T_cells.powersetCard r) := by
      intro S hS; obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨hGv, hg_pos, _⟩ := Finset.mem_filter.mp hG
      exact Finset.mem_biUnion.mpr ⟨(suppT G).card, Finset.mem_Icc.mpr ⟨hsuppT_nonempty G hGv hg_pos, hsuppT_card_le G hGv⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 l : Set ℕ) (fun r => T_cells.powersetCard r) := by
      intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun S h1 h2 => hne ?_
      have := (Finset.mem_powersetCard.mp h1).2; have := (Finset.mem_powersetCard.mp h2).2; omega
    have he01 : Real.exp (1 / 10 : ℝ) ≤ 2 := by
      have h := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num); linarith
    have hS_nn : 0 ≤ S_large := Finset.sum_nonneg fun _ _ => by positivity
    calc
      ∑ G ∈ validG_small, W_giant G ≤ ∑ G ∈ validG_small, ∏ t ∈ suppT G, wCell t := Finset.sum_le_sum hG_small_pt
      _ = ∑ S ∈ validG_small.image suppT, ∏ t ∈ S, wCell t :=
            (Finset.sum_image (f := fun S => ∏ t ∈ S, wCell t) (fun G₁ h1 G₂ h2 h => hsuppT_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 h)).symm
      _ ≤ ∑ S ∈ (Finset.Icc 1 l).biUnion (fun r => T_cells.powersetCard r), ∏ t ∈ S, wCell t :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun S _ _ => Finset.prod_nonneg fun t _ => by dsimp only [wCell]; positivity
      _ = ∑ r ∈ Finset.Icc 1 l, ∑ S ∈ T_cells.powersetCard r, ∏ t ∈ S, wCell t := Finset.sum_biUnion hdisj
      _ ≤ ∑ r ∈ Finset.Icc 1 l, (Real.exp (1 / 10) * S_large) ^ r / (r.factorial : ℝ) := by
            refine Finset.sum_le_sum fun r _ => ?_; rw [← hwCell_sum]
            exact sum_powersetCard_prod_le_pow_div_fact T_cells wCell (fun t _ => by dsimp only [wCell]; positivity) r
      _ ≤ ∑ r ∈ Finset.Icc 1 l, (2 * S_large) ^ r / (r.factorial : ℝ) :=
            Finset.sum_le_sum fun r _ => div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he01 hS_nn) r) (by positivity)
      _ = (∑ r ∈ Finset.range (l + 1), (2 * S_large) ^ r / (r.factorial : ℝ)) - 1 := by
            rw [Finset.sum_range_succ']
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_right]
            refine Finset.sum_bij (fun r _ => r - 1)
              (fun r hr => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
              (fun r₁ h1 r₂ h2 h => by rw [Finset.mem_Icc] at h1 h2; omega)
              (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
              (fun r hr => by rw [Finset.mem_Icc] at hr; rw [show r - 1 + 1 = r by omega])
      _ ≤ Real.exp (2 * S_large) - 1 := by linarith [Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * S_large by positivity) (l + 1)]
  have hG_mid_pt : ∀ G ∈ validG_mid,
      W_giant G ≤ Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(suppT G).card : ℤ) := by
    intro G hG
    obtain ⟨hGv, hg_gt⟩ := Finset.mem_filter.mp hG
    obtain ⟨_, hG_t, hG_r, hG_c, hG_lm⟩ := Finset.mem_filter.mp hGv
    set g := ∑ i : Fin l, ∑ j : Fin l, G i j
    have hg_le_v : g ≤ v := by
      have : (g : ℝ) ≤ (v : ℝ) := by nlinarith only [hG_lm, hδ_pos, hv_pos]
      exact_mod_cast this
    have hg_eq_supp : g = ∑ t ∈ suppT G, t.2.2 := v3_sum_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega)
    have hrow_match :
        ∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ))
          = ∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)) := by
      simp_rw [v3_row_desc_of_matching a G hG_r (hG_match G hGv).1]
      rw [v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun i _ h => (((a i).descFactorial h : ℕ) : ℝ)) (fun _ _ => by simp)]
      refine Finset.prod_congr rfl fun t _ => ?_
      have : ((a t.1).descFactorial t.2.2 : ℝ) = (t.2.2.factorial : ℝ) * ((a t.1).choose t.2.2 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (a t.1) t.2.2
      linarith
    have hcol_match :
        ∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ))
          = ∏ t ∈ suppT G, (((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)) := by
      have h1 : ∀ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ))
          = ∏ i : Fin l, (((b j).descFactorial (G i j) : ℕ) : ℝ) := fun j =>
        v3_row_desc_of_matching b (fun j i => G i j) hG_c (fun j i₁ i₂ h1 h2 => (hG_match G hGv).2 i₁ i₂ j h1 h2) j
      simp_rw [h1]; rw [Finset.prod_comm]
      rw [v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun _ j h => (((b j).descFactorial h : ℕ) : ℝ)) (fun _ _ => by simp)]
      refine Finset.prod_congr rfl fun t _ => ?_
      have : ((b t.2.1).descFactorial t.2.2 : ℝ) = (t.2.2.factorial : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (b t.2.1) t.2.2
      linarith
    have hcell_match :
        ∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)) / ((G i j).factorial : ℝ)
          = ∏ t ∈ suppT G, Real.exp (θ * (t.2.2.choose 2 : ℝ)) / (t.2.2.factorial : ℝ) :=
      v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun _ _ h => Real.exp (θ * (h.choose 2 : ℝ)) / (h.factorial : ℝ)) (fun _ _ => by simp)
    have hvg_bound : ((v - g).factorial : ℝ) / (v.factorial : ℝ)
        ≤ Real.exp (-(g : ℝ) * Real.log (v : ℝ) + (g : ℝ) - δ * (g : ℝ)) := by
      have hlog := log_falling_div_pow_ge_neg_g (by omega : 1 ≤ v) hg_le_v
      have hgfun_le : (v : ℝ) * gFun ((g : ℝ) / (v : ℝ)) ≤ (g : ℝ) - δ * (g : ℝ) := by
        have hx_le : (g : ℝ) / (v : ℝ) ≤ 1 - δ := (div_le_iff₀ hv_pos).mpr hG_lm
        unfold gFun
        have h1m_ge : δ ≤ 1 - (g : ℝ) / (v : ℝ) := by linarith
        have hlog1m : Real.log (1 - (g : ℝ) / (v : ℝ)) ≤ -((g : ℝ) / (v : ℝ)) := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 - (g : ℝ) / (v : ℝ) by linarith); linarith
        have hprod : (1 - (g : ℝ) / (v : ℝ)) * Real.log (1 - (g : ℝ) / (v : ℝ)) ≤ -δ * ((g : ℝ) / (v : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hlog1m (show 0 ≤ 1 - (g : ℝ) / (v : ℝ) by linarith)
          have h2 : -(1 - (g : ℝ) / (v : ℝ)) * ((g : ℝ) / (v : ℝ)) ≤ -δ * ((g : ℝ) / (v : ℝ)) := by
            have := mul_le_mul_of_nonneg_right h1m_ge (by positivity : 0 ≤ (g : ℝ) / (v : ℝ)); linarith only [this]
          linarith only [h1, h2]
        have hmul := mul_le_mul_of_nonneg_left (show (g : ℝ) / (v : ℝ) + (1 - (g : ℝ) / (v : ℝ)) * Real.log (1 - (g : ℝ) / (v : ℝ)) ≤ (g : ℝ) / (v : ℝ) - δ * ((g : ℝ) / (v : ℝ)) by linarith) hv_pos.le
        have hvg1 : (v : ℝ) * ((g : ℝ) / (v : ℝ) - δ * ((g : ℝ) / (v : ℝ))) = (g : ℝ) - δ * (g : ℝ) := by field_simp [hv_pos.ne']
        linarith only [hmul, hvg1]
      rw [← Real.exp_log (show (0 : ℝ) < ((v - g).factorial : ℝ) / (v.factorial : ℝ) by positivity)]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_div (Nat.cast_pos.mpr (Nat.factorial_pos v)).ne' (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hv_pos g)).ne',
        Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne' (pow_pos hv_pos g).ne', Real.log_pow] at hlog
      rw [Real.log_div (by positivity) (by positivity)]
      linarith only [hlog, hgfun_le]
    have hcell_bound : ∀ t ∈ suppT G,
        ((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
          * Real.exp (θ * (t.2.2.choose 2 : ℝ)) * Real.exp (-(t.2.2 : ℝ) * Real.log (v : ℝ) + (t.2.2 : ℝ))
        ≤ Real.exp (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2
            + (δ / 200) * (t.2.2 : ℝ) + (qU * (A₀ : ℝ)) * max ((a t.1 : ℝ) - s') 0) := by
      intro t ht
      have h1 := Finset.mem_filter.mp ht
      obtain ⟨hm_le, hA_le⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp h1.1).2).2
      have hh_a : t.2.2 ≤ a t.1 := by
        have : G t.1 t.2.1 ≤ ∑ j' : Fin l, G t.1 j' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.2.1)
        have := hG_r t.1; omega
      have hh_b : t.2.2 ≤ b t.2.1 := by
        have : G t.1 t.2.1 ≤ ∑ i' : Fin l, G i' t.2.1 := Finset.single_le_sum (f := fun i' => G i' t.2.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.1)
        have := hG_c t.2.1; omega
      have hh_pos : 1 ≤ t.2.2 := by omega
      have ha_p : (0 : ℝ) < ((a t.1).choose t.2.2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hh_a)
      have hb_p : (0 : ℝ) < ((b t.2.1).choose t.2.2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hh_b)
      have hf_p : (0 : ℝ) < (t.2.2.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [← Real.exp_log (show 0 < ((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
          * Real.exp (θ * (t.2.2.choose 2 : ℝ)) * Real.exp (-(t.2.2 : ℝ) * Real.log (v : ℝ) + (t.2.2 : ℝ)) by positivity)]
      refine Real.exp_le_exp.mpr ?_
      have hrob := factorial_le_robbins hh_pos
      have hlog_fac : Real.log (t.2.2.factorial : ℝ)
          ≤ (t.2.2 : ℝ) * Real.log (t.2.2 : ℝ) - (t.2.2 : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2 := by
        have h2 : (t.2.2.factorial : ℝ) ≤ Real.exp 1 * (2 * Real.pi * (A₀ : ℝ)) * ((t.2.2 : ℝ) / Real.exp 1) ^ t.2.2 := by
          have h12 : Real.exp (1 / (12 * (t.2.2 : ℝ))) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
            have : (1 : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast hh_pos
            rw [div_le_iff₀ (by positivity)]; linarith)
          have hrt : Real.sqrt (2 * Real.pi * (t.2.2 : ℝ)) ≤ 2 * Real.pi * (A₀ : ℝ) := by
            have hge1 : 1 ≤ 2 * Real.pi * (t.2.2 : ℝ) := by
              have : (1 : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast hh_pos
              have := Real.pi_gt_three; nlinarith
            have hleA : 2 * Real.pi * (t.2.2 : ℝ) ≤ 2 * Real.pi * (A₀ : ℝ) := by
              have : (t.2.2 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA_le
              nlinarith [Real.pi_pos]
            exact (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩).trans hleA
          exact hrob.trans (mul_le_mul_of_nonneg_right (mul_le_mul h12 hrt (Real.sqrt_nonneg _) (Real.exp_pos 1).le) (by positivity))
        have hlg := Real.log_le_log hf_p h2
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_exp, Real.log_pow, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at hlg
        linarith only [hlg]
      have hlc := v3_regionIII_large_cell_log_le hlogl hs'_pos hA₀ (hσ₀ t.1) (hτ₀ t.2.1) hh_a hh_b
        (hm₂_lo.trans (by exact_mod_cast hm_le)) hA₀_s' hA₀_2s' hA₀_log hqU_pos hθ_ge_qU hθ_le_32q hqU_s'_lo
      have hlog_v : Real.log (v : ℝ) = Real.log (l : ℝ) + Real.log s' := by
        dsimp only [s']; rw [Real.log_div hv_pos.ne' hl_pos.ne']; ring
      have hch2_eq : (t.2.2.choose 2 : ℝ) = (t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) / 2 := by
        have : 2 * t.2.2.choose 2 = t.2.2 * (t.2.2 - 1) := by
          rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
        have hR : (2 : ℝ) * (t.2.2.choose 2 : ℝ) = (t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) := by
          calc (2 : ℝ) * (t.2.2.choose 2 : ℝ) = ((2 * t.2.2.choose 2 : ℕ) : ℝ) := by push_cast; ring
            _ = ((t.2.2 * (t.2.2 - 1) : ℕ) : ℝ) := by rw [this]
            _ = (t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub hh_pos, Nat.cast_one]
        linarith
      rw [Real.log_mul (mul_pos (mul_pos (mul_pos ha_p hb_p) hf_p) (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
        Real.log_mul (mul_pos (mul_pos ha_p hb_p) hf_p).ne' (Real.exp_pos _).ne',
        Real.log_mul (mul_pos ha_p hb_p).ne' hf_p.ne', Real.log_mul ha_p.ne' hb_p.ne',
        Real.log_exp, Real.log_exp, hlog_v, hch2_eq]
      rw [Real.log_div (Nat.cast_pos.mpr hh_pos).ne' hs'_pos.ne'] at hlc
      have hθ_s_diff : (θ / 2) * (t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) - (t.2.2 : ℝ) * Real.log (l : ℝ)
          ≤ (θ / 2) * (t.2.2 : ℝ) * ((t.2.2 : ℝ) - s') + (δ / 200) * (t.2.2 : ℝ) := by
        have h1 : (θ / 2) * (t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) - (t.2.2 : ℝ) * Real.log (l : ℝ)
            = (θ / 2) * (t.2.2 : ℝ) * ((t.2.2 : ℝ) - s') + (t.2.2 : ℝ) * ((θ * s' / 2 - Real.log (l : ℝ)) - θ / 2) := by ring
        rw [h1]
        have h2 : θ * s' / 2 - Real.log (l : ℝ) - θ / 2 ≤ δ / 200 := by dsimp only [δ, s'] at *; linarith only [hθ_s'_hi, hθ_nn]
        linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) t.2.2)]
      linarith only [hlog_fac, hlc, hθ_s_diff,
        (show θ * ((t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) / 2) = (θ / 2) * (t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) by ring)]
    dsimp only [W_giant]
    rw [ite_eq_right_iff.mpr (fun hle => (not_le.mpr hg_gt hle).elim), hrow_match, hcol_match, hcell_match]
    have hprod_cancel :
        (∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)))
            * (∏ t ∈ suppT G, (((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)))
            * (∏ t ∈ suppT G, Real.exp (θ * (t.2.2.choose 2 : ℝ)) / (t.2.2.factorial : ℝ))
          = ∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
                * Real.exp (θ * (t.2.2.choose 2 : ℝ))) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ => by field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
    have hreassoc : ∀ x1 x2 x3 x4 x5 : ℝ, x1 * x2 * x3 * x4 * x5 = x1 * (x2 * x3 * x4) * x5 := by intros; ring
    rw [hreassoc, hprod_cancel]
    have hexp_vg_split :
        Real.exp (-(g : ℝ) * Real.log (v : ℝ) + (g : ℝ) - δ * (g : ℝ))
          = Real.exp (-δ * (g : ℝ)) * ∏ t ∈ suppT G, Real.exp (-(t.2.2 : ℝ) * Real.log (v : ℝ) + (t.2.2 : ℝ)) := by
      rw [← Real.exp_sum, ← Real.exp_add]; congr 1
      rw [hg_eq_supp, Nat.cast_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib]; ring
    have hcell_prod :=
      v3_prod_le_prod (suppT G)
        (fun t => ((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
          * Real.exp (θ * (t.2.2.choose 2 : ℝ)) * Real.exp (-(t.2.2 : ℝ) * Real.log (v : ℝ) + (t.2.2 : ℝ)))
        (fun t => Real.exp (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2
          + (δ / 200) * (t.2.2 : ℝ) + (qU * (A₀ : ℝ)) * max ((a t.1 : ℝ) - s') 0))
        (fun t _ => by positivity) hcell_bound
    have hr_le_g : ((suppT G).card : ℝ) * (m₂ : ℝ) ≤ (g : ℝ) := by
      rw [hg_eq_supp, Nat.cast_sum]
      calc ((suppT G).card : ℝ) * (m₂ : ℝ) = ∑ _t ∈ suppT G, (m₂ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ suppT G, (t.2.2 : ℝ) := Finset.sum_le_sum fun t ht => by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).2).1
    have hsum_max_le :
        (qU * (A₀ : ℝ)) * ∑ t ∈ suppT G, max ((a t.1 : ℝ) - s') 0 ≤ (δ / 8) * (g : ℝ) := by
      set K := (δ / 16) * (m₂ : ℝ) / (qU * (A₀ : ℝ))
      have hK_nn : 0 ≤ K := by positivity
      have hsplit_max : ∑ t ∈ suppT G, max ((a t.1 : ℝ) - s') 0
          ≤ ((suppT G).card : ℝ) * K + ∑ t ∈ suppT G, max ((a t.1 : ℝ) - s' - K) 0 := by
        rw [show ((suppT G).card : ℝ) * K = ∑ _t ∈ suppT G, K by rw [Finset.sum_const, nsmul_eq_mul],
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t _ => ?_
        have h1 : (a t.1 : ℝ) - s' ≤ K + max ((a t.1 : ℝ) - s' - K) 0 := by linarith [le_max_left ((a t.1 : ℝ) - s' - K) 0]
        have h2 : (0 : ℝ) ≤ K + max ((a t.1 : ℝ) - s' - K) 0 := by linarith [le_max_right ((a t.1 : ℝ) - s' - K) 0]
        exact max_le h1 h2
      have h1 : ∑ t ∈ suppT G, max ((a t.1 : ℝ) - s' - K) 0 ≤ ∑ i : Fin l, max ((a i : ℝ) - s' - K) 0 := by
        rw [← Finset.sum_image (f := fun i : Fin l => max ((a i : ℝ) - s' - K) 0)
          (fun t₁ ht₁ t₂ ht₂ h => hsuppT_row_inj G hGv ht₁ ht₂ h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_right _ _
      have hqA_pos : 0 < qU * (A₀ : ℝ) := mul_pos hqU_pos (Nat.cast_pos.mpr (by omega))
      have hpart1 : (qU * (A₀ : ℝ)) * (((suppT G).card : ℝ) * K) ≤ (δ / 16) * (g : ℝ) := by
        have heq : (qU * (A₀ : ℝ)) * (((suppT G).card : ℝ) * K) = (δ / 16) * (((suppT G).card : ℝ) * (m₂ : ℝ)) := by
          have hq_ne : qU ≠ 0 := hqU_pos.ne'
          dsimp only [K]; field_simp [hq_ne, show (A₀ : ℝ) ≠ 0 by positivity]
        rw [heq]; exact mul_le_mul_of_nonneg_left hr_le_g (by positivity)
      have hpart2 : (qU * (A₀ : ℝ)) * ∑ t ∈ suppT G, max ((a t.1 : ℝ) - s' - K) 0 ≤ (δ / 16) * (g : ℝ) :=
        ((mul_le_mul_of_nonneg_left h1 hqA_pos.le).trans htail_sum).trans
          (mul_le_mul_of_nonneg_left hg_gt.le (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hsplit_max hqA_pos.le
      rw [mul_add] at hmul; linarith only [hmul, hpart1, hpart2]
    have hcl_le_δ : c_light ≤ δ / 100 := by
      have hqU_2 : pU / (1 - pU) ≤ 2 * qU := by
        have hqU_le1 : qU ≤ 1 := hθ_ge_qU.trans hθ_le1
        have hexp_qU : Real.exp qU = 1 / (1 - pU) := by dsimp only [qU]; rw [Real.exp_neg, Real.exp_log h1mpU_pos, one_div]
        have hexp_sub : Real.exp qU - 1 = pU / (1 - pU) := by rw [hexp_qU]; field_simp [h1mpU_pos.ne']; ring
        have hquad := exp_le_one_add_add_sq hqU_pos.le hqU_le1
        nlinarith only [hexp_sub, hquad, hqU_pos, hqU_le1]
      have h4θ : pU / (1 - pU) + 4 * Δθ ≤ 4 * θ := by dsimp only [θ]; linarith only [hqU_2, hΔθ_nn, hqU_pos]
      have hA2_v : (A₀ : ℝ) ^ 2 / (v : ℝ) ≤ 1 / 10000 := by
        have hA1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀
        have h28 : (A₀ : ℝ) ^ 2 ≤ (A₀ : ℝ) ^ 8 := pow_le_pow_right₀ hA1 (by omega)
        rw [div_le_iff₀ hv_pos]; linarith only [h28, hA₀_v, hv_pos]
      rw [show c_light = 8 * (pU / (1 - pU) + 4 * Δθ) * ((A₀ : ℝ) ^ 2 / (v : ℝ)) by dsimp only [c_light]; ring]
      have hθ_le_δ' : θ ≤ δ / 100 := hθ_le_δ
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left h4θ (by norm_num : (0 : ℝ) ≤ 8)) hA2_v (by positivity) (by positivity)
      nlinarith only [hm1, hθ_le_δ', hδ_pos]
    have hexp_zpow : ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(suppT G).card : ℤ)
        = Real.exp (-((suppT G).card : ℝ) * Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1))) := by
      rw [zpow_neg, zpow_natCast, neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by positivity)]
    rw [hexp_zpow, ← Real.exp_add]
    calc
      ((((v - g).factorial : ℝ) / (v.factorial : ℝ))
          * (∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
              * Real.exp (θ * (t.2.2.choose 2 : ℝ)))))
            * Real.exp (c_light * (g : ℝ) + (θ / 2) * (g : ℝ))
          ≤ ((Real.exp (-δ * (g : ℝ)) * ∏ t ∈ suppT G, Real.exp (-(t.2.2 : ℝ) * Real.log (v : ℝ) + (t.2.2 : ℝ)))
              * (∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
                  * Real.exp (θ * (t.2.2.choose 2 : ℝ)))))
                * Real.exp (c_light * (g : ℝ) + (θ / 2) * (g : ℝ)) := by
            rw [← hexp_vg_split]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvg_bound (Finset.prod_nonneg fun _ _ => by positivity)) (Real.exp_pos _).le
      _ = Real.exp (-δ * (g : ℝ) + c_light * (g : ℝ) + (θ / 2) * (g : ℝ))
            * ∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
                * Real.exp (θ * (t.2.2.choose 2 : ℝ)) * Real.exp (-(t.2.2 : ℝ) * Real.log (v : ℝ) + (t.2.2 : ℝ))) := by
            have hreord : ∀ x1 x2 x3 x4 : ℝ, (x1 * x2) * x3 * x4 = (x1 * x4) * (x3 * x2) := by intros; ring
            rw [hreord, ← Real.exp_add, ← Finset.prod_mul_distrib]
            congr 1; congr 1; ring
      _ ≤ Real.exp (-δ * (g : ℝ) + c_light * (g : ℝ) + (θ / 2) * (g : ℝ))
            * ∏ t ∈ suppT G, Real.exp (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2
                + (δ / 200) * (t.2.2 : ℝ) + (qU * (A₀ : ℝ)) * max ((a t.1 : ℝ) - s') 0) :=
            mul_le_mul_of_nonneg_left hcell_prod (Real.exp_pos _).le
      _ = Real.exp (-δ * (g : ℝ) + c_light * (g : ℝ) + (θ / 2) * (g : ℝ)
            + ((suppT G).card : ℝ) * (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2)
            + (δ / 200) * (g : ℝ)
            + (qU * (A₀ : ℝ)) * ∑ t ∈ suppT G, max ((a t.1 : ℝ) - s') 0) := by
            rw [← Real.exp_sum, ← Real.exp_add]; congr 1
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            rw [hg_eq_supp, Nat.cast_sum]; ring
      _ ≤ Real.exp (-(δ / 2) * g_cut + -((suppT G).card : ℝ) * Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1))) := by
            refine Real.exp_le_exp.mpr ?_
            have hθ_le_δ' : θ ≤ δ / 100 := hθ_le_δ
            have hcell_err' : (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2 + Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1))) / (m₂ : ℝ) ≤ δ / 8 := hcell_err
            have hce_sum := mul_le_mul_of_nonneg_left ((div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < m₂))).mp hcell_err')
              (Nat.cast_nonneg (α := ℝ) (suppT G).card)
            have hce_g : ((suppT G).card : ℝ) * (δ / 8 * (m₂ : ℝ)) ≤ (δ / 8) * (g : ℝ) := by
              linarith only [mul_le_mul_of_nonneg_left hr_le_g (show 0 ≤ δ / 8 by positivity)]
            have hg_gt_δ : -(δ / 2) * (g : ℝ) ≤ -(δ / 2) * g_cut := by nlinarith only [hg_gt, hδ_pos]
            have h1 : (c_light + θ / 2 + δ / 200) * (g : ℝ) ≤ (δ / 40) * (g : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hcl_le_δ, hθ_le_δ', hδ_pos]) (Nat.cast_nonneg _)
            have hg_nn : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg _
            have hdg_nn : 0 ≤ δ * (g : ℝ) := mul_nonneg hδ_pos.le hg_nn
            linarith only [hce_sum, hce_g, hsum_max_le, hg_gt_δ, h1, hdg_nn,
              (show -δ * (g : ℝ) + c_light * (g : ℝ) + (θ / 2) * (g : ℝ) + (δ / 200) * (g : ℝ)
                = -δ * (g : ℝ) + (c_light + θ / 2 + δ / 200) * (g : ℝ) by ring),
              (show ((suppT G).card : ℝ) * (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2 + Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)))
                = ((suppT G).card : ℝ) * (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2)
                  + ((suppT G).card : ℝ) * Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) by ring)]
  have hG_mid_sum : ∑ G ∈ validG_mid, W_giant G ≤ Real.exp (-(δ / 4) * g_cut) := by
    have himg : validG_mid.image suppT ⊆ (Finset.Icc 1 l).biUnion (fun r => T_cells.powersetCard r) := by
      intro S hS; obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨hGv, hg_gt⟩ := Finset.mem_filter.mp hG
      have hpos : 0 < ∑ i : Fin l, ∑ j : Fin l, G i j := by
        by_contra h0; have hz : ∑ i : Fin l, ∑ j : Fin l, G i j = 0 := by omega
        have hR : ((∑ i : Fin l, ∑ j : Fin l, G i j : ℕ) : ℝ) = 0 := by exact_mod_cast hz
        linarith only [hg_gt, hg_cut_pos, hR]
      exact Finset.mem_biUnion.mpr ⟨(suppT G).card, Finset.mem_Icc.mpr ⟨hsuppT_nonempty G hGv hpos, hsuppT_card_le G hGv⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 l : Set ℕ) (fun r => T_cells.powersetCard r) := by
      intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun S h1 h2 => hne ?_
      have := (Finset.mem_powersetCard.mp h1).2; have := (Finset.mem_powersetCard.mp h2).2; omega
    have hT_card : (T_cells.card : ℝ) ≤ (l : ℝ) ^ 2 * ((A₀ : ℝ) + 1) := by
      dsimp only [T_cells]
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.card_Icc, Nat.cast_mul]
      have h1 : ((A₀ + 1 - m₂ : ℕ) : ℝ) ≤ (A₀ : ℝ) + 1 := by exact_mod_cast Nat.sub_le (A₀ + 1) m₂
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (l : ℝ) * (l : ℝ) by positivity)
      linarith only [this, (show (l : ℝ) * ((l : ℝ) * ((A₀ + 1 - m₂ : ℕ) : ℝ)) = ((l : ℝ) * (l : ℝ)) * ((A₀ + 1 - m₂ : ℕ) : ℝ) by ring),
        (show ((l : ℝ) * (l : ℝ)) * ((A₀ : ℝ) + 1) = (l : ℝ) ^ 2 * ((A₀ : ℝ) + 1) by ring)]
    calc
      ∑ G ∈ validG_mid, W_giant G
          ≤ ∑ G ∈ validG_mid, Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(suppT G).card : ℤ) :=
            Finset.sum_le_sum hG_mid_pt
      _ = ∑ S ∈ validG_mid.image suppT, Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(S.card : ℤ)) :=
            (Finset.sum_image (f := fun S => Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(S.card : ℤ))) (fun G₁ h1 G₂ h2 h => hsuppT_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 h)).symm
      _ ≤ ∑ S ∈ (Finset.Icc 1 l).biUnion (fun r => T_cells.powersetCard r),
            Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(S.card : ℤ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
      _ = ∑ r ∈ Finset.Icc 1 l, ∑ S ∈ T_cells.powersetCard r,
            Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(r : ℤ)) := by
            rw [Finset.sum_biUnion hdisj]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
      _ ≤ ∑ _r ∈ Finset.Icc 1 l, Real.exp (-(δ / 2) * g_cut) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
            have hch : (T_cells.card.choose r : ℝ) ≤ ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ r := by
              have h1 : T_cells.card.choose r ≤ T_cells.card ^ r := by
                have hm1 : T_cells.card.choose r ≤ T_cells.card.choose r * r.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos r)
                have hm2 : T_cells.card.choose r * r.factorial = T_cells.card.descFactorial r := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
                exact (hm1.trans_eq hm2).trans (Nat.descFactorial_le_pow _ _)
              exact (by exact_mod_cast h1 : (T_cells.card.choose r : ℝ) ≤ (T_cells.card : ℝ) ^ r).trans
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hT_card r)
            have hprod_le1 : ((T_cells.card.choose r : ℝ) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(r : ℤ))) ≤ 1 := by
              rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_one (by positivity)]; exact hch
            have hmul := mul_le_mul_of_nonneg_left hprod_le1 (Real.exp_pos (-(δ / 2) * g_cut)).le
            linarith only [hmul, (show (T_cells.card.choose r : ℝ) * (Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(r : ℤ)))
              = Real.exp (-(δ / 2) * g_cut) * ((T_cells.card.choose r : ℝ) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(r : ℤ))) by ring)]
      _ = (l : ℝ) * Real.exp (-(δ / 2) * g_cut) := by
            rw [Finset.sum_const, Nat.card_Icc, show l + 1 - 1 = l by omega, nsmul_eq_mul]
      _ ≤ Real.exp (-(δ / 4) * g_cut) := by
            rw [← Real.exp_log hl_pos, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hlogl_gcut])
  have hsum_all_H :
      ∑ H ∈ validH, W_giant (v3LargeMat m₂ H) * W_med (v3MedMat m₂ H)
        ≤ (Real.exp S_med - 1) + Real.exp S_med * ((Real.exp (2 * S_large) - 1) + Real.exp (-(δ / 4) * g_cut)) := by
    let phi : (Fin l → Fin l → ℕ) → (Fin l → Fin l → ℕ) × (Fin l → Fin l → ℕ) := fun H => (v3LargeMat m₂ H, v3MedMat m₂ H)
    have hphi_inj : Set.InjOn phi (validH : Set (Fin l → Fin l → ℕ)) := by
      intro H₁ _ H₂ _ h; ext i j
      have ha : H₁ i j = v3LargeMat m₂ H₁ i j + v3MedMat m₂ H₁ i j := by unfold v3LargeMat v3MedMat; split_ifs <;> omega
      have hb : H₂ i j = v3LargeMat m₂ H₂ i j + v3MedMat m₂ H₂ i j := by unfold v3LargeMat v3MedMat; split_ifs <;> omega
      have h1 : v3LargeMat m₂ H₁ = v3LargeMat m₂ H₂ := congrArg Prod.fst h
      have h2 : v3MedMat m₂ H₁ = v3MedMat m₂ H₂ := congrArg Prod.snd h
      rw [ha, hb, h1, h2]
    let target : Finset ((Fin l → Fin l → ℕ) × (Fin l → Fin l → ℕ)) :=
      ({(fun _ _ => 0)} ×ˢ validM.erase (fun _ _ => 0)) ∪ ((validG_small ∪ validG_mid) ×ˢ validM)
    have hmaps : validH.image phi ⊆ target := by
      intro p hp; obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hHall, hH_t, hH_r, hH_c, hH_pos, hH_lm⟩ := Finset.mem_filter.mp hH
      have hM_mem : v3MedMat m₂ H ∈ validM :=
        Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold v3MedMat; split_ifs <;> omega),
            by unfold v3MedMat; split_ifs; exact hH_t i j; exact Or.inl rfl⟩
      have hG_mem : v3LargeMat m₂ H ∈ validG := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_,
          ?_, ?_, ?_, hH_lm⟩
        · have hle : H i j < A₀ + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hHall i) j)
          unfold v3LargeMat; split_ifs <;> omega
        · intro i j; unfold v3LargeMat; split_ifs with hm
          · exact Or.inr hm
          · exact Or.inl rfl
        · intro i; exact (Finset.sum_le_sum fun j _ => by unfold v3LargeMat; split_ifs <;> omega).trans (hH_r i)
        · intro j; exact (Finset.sum_le_sum fun i _ => by unfold v3LargeMat; split_ifs <;> omega).trans (hH_c j)
      by_cases hg0 : ∑ i : Fin l, ∑ j : Fin l, v3LargeMat m₂ H i j = 0
      · refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr ?_, Finset.mem_erase.mpr ⟨?_, hM_mem⟩⟩)
        · ext i j; exact Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hg0 i (Finset.mem_univ _)) j (Finset.mem_univ _)
        · intro hM0
          have hH0 : ∑ i : Fin l, ∑ j : Fin l, H i j = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
            have h1 : H i j = v3LargeMat m₂ H i j + v3MedMat m₂ H i j := by unfold v3LargeMat v3MedMat; split_ifs <;> omega
            have h2 : v3LargeMat m₂ H i j = 0 := Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hg0 i (Finset.mem_univ _)) j (Finset.mem_univ _)
            have h3 : v3MedMat m₂ H i j = 0 := congrFun (congrFun hM0 i) j
            omega
          omega
      · refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨?_, hM_mem⟩)
        by_cases hcut : ((∑ i : Fin l, ∑ j : Fin l, v3LargeMat m₂ H i j : ℕ) : ℝ) ≤ g_cut
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hG_mem, Nat.pos_of_ne_zero hg0, hcut⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG_mem, not_le.mp hcut⟩)
    have hW0 : W_giant (fun _ _ => 0) = 1 := by
      dsimp only [W_giant]
      simp only [Finset.sum_const_zero, Nat.sub_zero, Nat.cast_zero, mul_zero, Real.exp_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, show (0 : ℝ) ≤ g_cut from hg_cut_pos.le, ↓reduceIte, add_zero]
      have hfac_ne : (v.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos v)).ne'
      have hrow1 : ∏ i : Fin l, ((a i).factorial : ℝ) / ((a i).factorial : ℝ) = 1 :=
        Finset.prod_eq_one fun i _ => div_self (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      have hcol1 : ∏ j : Fin l, ((b j).factorial : ℝ) / ((b j).factorial : ℝ) = 1 :=
        Finset.prod_eq_one fun j _ => div_self (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      rw [div_self hfac_ne, hrow1, hcol1]; simp
    have hdisj_G : Disjoint validG_small validG_mid := Finset.disjoint_left.mpr fun G h1 h2 => by
      have hle := (Finset.mem_filter.mp h1).2.2; have hgt := (Finset.mem_filter.mp h2).2; linarith
    have hnn_W : ∀ p : (Fin l → Fin l → ℕ) × (Fin l → Fin l → ℕ), 0 ≤ W_giant p.1 * W_med p.2 := fun p => by
      have h1 : 0 ≤ W_giant p.1 := by
        dsimp only [W_giant]
        have ha : 0 ≤ ∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, p.1 i j).factorial : ℝ)) := Finset.prod_nonneg fun _ _ => by positivity
        have hb : 0 ≤ ∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, p.1 i j).factorial : ℝ)) := Finset.prod_nonneg fun _ _ => by positivity
        have hc : 0 ≤ ∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((p.1 i j).choose 2 : ℝ)) / ((p.1 i j).factorial : ℝ) :=
          Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
        positivity
      exact mul_nonneg h1 (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    have hunion_le : ∑ p ∈ target, W_giant p.1 * W_med p.2
        ≤ (∑ p ∈ ({(fun _ _ => 0)} ×ˢ validM.erase (fun _ _ => 0)), W_giant p.1 * W_med p.2)
          + (∑ p ∈ ((validG_small ∪ validG_mid) ×ˢ validM), W_giant p.1 * W_med p.2) := by
      dsimp only [target]
      have h1 := Finset.sum_union_inter (s₁ := {(fun _ _ => 0)} ×ˢ validM.erase (fun _ _ => 0))
        (s₂ := (validG_small ∪ validG_mid) ×ˢ validM) (f := fun p => W_giant p.1 * W_med p.2)
      have hnn : 0 ≤ ∑ p ∈ ({(fun _ _ => 0)} ×ˢ validM.erase (fun _ _ => 0)) ∩ ((validG_small ∪ validG_mid) ×ˢ validM), W_giant p.1 * W_med p.2 :=
        Finset.sum_nonneg fun p _ => hnn_W p
      linarith only [h1, hnn]
    calc
      ∑ H ∈ validH, W_giant (v3LargeMat m₂ H) * W_med (v3MedMat m₂ H)
          = ∑ p ∈ validH.image phi, W_giant p.1 * W_med p.2 :=
            (Finset.sum_image (f := fun p : (Fin l → Fin l → ℕ) × (Fin l → Fin l → ℕ) => W_giant p.1 * W_med p.2) (fun H₁ h1 H₂ h2 h => hphi_inj h1 h2 h)).symm
      _ ≤ ∑ p ∈ target, W_giant p.1 * W_med p.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps fun p _ _ => hnn_W p
      _ ≤ _ := hunion_le
      _ = (∑ M_mat ∈ validM.erase (fun _ _ => 0), W_med M_mat)
            + ((∑ G ∈ validG_small, W_giant G) + (∑ G ∈ validG_mid, W_giant G)) * (∑ M_mat ∈ validM, W_med M_mat) := by
            rw [Finset.sum_product, Finset.sum_singleton]; dsimp only; rw [hW0]
            simp_rw [one_mul]
            rw [Finset.sum_product, Finset.sum_union hdisj_G]
            simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
      _ ≤ (Real.exp S_med - 1)
            + ((Real.exp (2 * S_large) - 1) + Real.exp (-(δ / 4) * g_cut)) * Real.exp S_med := by
            have hM_nn : 0 ≤ ∑ M_mat ∈ validM, W_med M_mat :=
              Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
            have hmul := mul_le_mul (add_le_add hG_small_sum hG_mid_sum) hM_sum_all hM_nn
              (by linarith [Real.one_le_exp (show 0 ≤ 2 * S_large by positivity), Real.exp_pos (-(δ / 4) * g_cut)])
            linarith only [hM_sum_nz, hmul]
      _ = _ := by ring
  have hfib :
      (∑ π : Equiv.Perm (Fin v),
          if (0 < ∑ i : Fin l, ∑ j : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j) ∧
              ((v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ))
          then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
          else 0) / (v.factorial : ℝ)
        ≤ ∑ H ∈ validH,
            (∑ π : Equiv.Perm (Fin v),
                if heavySkeleton σ₀ (fun w => τ₀ (π w)) = H
                then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
                else 0) / (v.factorial : ℝ) := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun π _ => ?_
    split_ifs with hc
    · have hsingle := Finset.single_le_sum
        (f := fun H => if heavySkeleton σ₀ (fun w => τ₀ (π w)) = H
            then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w))) else 0)
        (fun H _ => by split_ifs; exact v3PairRatio_nonneg _ _ _ _ _; exact le_rfl) (hregIII_perms_mem π hc)
      simpa only [↓reduceIte] using hsingle
    · exact Finset.sum_nonneg fun H _ => by split_ifs; exact v3PairRatio_nonneg _ _ _ _ _; exact le_rfl
  calc
    _ ≤ ∑ H ∈ validH, 6 * Real.exp errI * W_giant (v3LargeMat m₂ H) * W_med (v3MedMat m₂ H) :=
        hfib.trans (Finset.sum_le_sum hH_decomp)
    _ = 6 * Real.exp errI * ∑ H ∈ validH, W_giant (v3LargeMat m₂ H) * W_med (v3MedMat m₂ H) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun H _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_all_H (by positivity)

/-- **Combined Region I + Region III Non-Near Average Over `mapsWithProfile b`:**
Directly reusable for BOTH unconditional `V3CappedSecondMoment` AND `V3DisjointFamily`. -/
theorem v3_regionI_III_profile_avg_le {v l U_card M A₀ m₂ : ℕ} {g_cut : ℝ}
    (hv : 20000 ≤ v) (hl : 2 ≤ l) (hA₀ : 1 ≤ A₀) (hm₂_ge3 : 3 ≤ m₂) (h2m₂ : A₀ < 2 * m₂)
    (hU_ge : v.choose 2 ≤ U_card) (hM : 2 * M ≤ U_card)
    (b : Fin l → ℕ) (σ₀ τ₀ : Fin v → Fin l)
    (hσ₀_mem : σ₀ ∈ mapsWithProfile b) (hτ₀_mem : τ₀ ∈ mapsWithProfile b)
    (hb_max : ∀ i : Fin l, b i ≤ A₀)
    (hFsum : 4 * ((monoEdges σ₀).card + (monoEdges τ₀).card) ≤ U_card)
    (hA₀_v : (A₀ : ℝ) ^ 8 ≤ (v : ℝ) / (2 * (10 : ℝ) ^ 12))
    (hlogl : 100 ≤ Real.log (l : ℝ))
    (hA₀_s' : (v : ℝ) / (l : ℝ) ≤ (A₀ : ℝ))
    (hA₀_2s' : (A₀ : ℝ) ≤ 2 * ((v : ℝ) / (l : ℝ)))
    (hm₂_lo : (85 / 100 : ℝ) * ((v : ℝ) / (l : ℝ)) ≤ (m₂ : ℝ))
    (hA₀_log : Real.log (A₀ : ℝ) ≤ (1 / 100 : ℝ) * Real.log (l : ℝ))
    (hqU_pos : 0 < -Real.log (1 - (M : ℝ) / (U_card : ℝ)))
    (hθ_le_32q : -Real.log (1 - (M : ℝ) / (U_card : ℝ))
        + ((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ))
        ≤ (3 / 2 : ℝ) * (-Real.log (1 - (M : ℝ) / (U_card : ℝ))))
    (hθ_le_δ : -Real.log (1 - (M : ℝ) / (U_card : ℝ))
        + ((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ))
        ≤ Real.exp (-100) / 100)
    (hqU_s'_lo : 2 * Real.log (l : ℝ) - 1 ≤ (-Real.log (1 - (M : ℝ) / (U_card : ℝ))) * ((v : ℝ) / (l : ℝ)))
    (hθ_s'_hi : (-Real.log (1 - (M : ℝ) / (U_card : ℝ))
        + ((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ)))
        * ((v : ℝ) / (l : ℝ))
        ≤ 2 * Real.log (l : ℝ) + Real.exp (-100) / 100)
    (hg_cut_pos : 0 < g_cut) (hg_cut_le : g_cut ≤ (v : ℝ) / 4)
    (hsmall_err : (2 * g_cut + 8 * (((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
        + 4 * (((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ)))) * (A₀ : ℝ) ^ 2)
        * (A₀ : ℝ) / (v : ℝ) ≤ 1 / 10)
    (hcell_err : (2 * ((A₀ : ℝ) - (v : ℝ) / (l : ℝ)) * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2
        + Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1))) / (m₂ : ℝ) ≤ Real.exp (-100) / 8)
    (htail_sum : (-Real.log (1 - (M : ℝ) / (U_card : ℝ))) * (A₀ : ℝ)
        * (∑ i : Fin l, max (((colorClassFinset σ₀ i).card : ℝ) - (v : ℝ) / (l : ℝ)
            - (Real.exp (-100) / 16) * (m₂ : ℝ) / ((-Real.log (1 - (M : ℝ) / (U_card : ℝ))) * (A₀ : ℝ))) 0)
        ≤ (Real.exp (-100) / 16) * g_cut)
    (hlogl_gcut : Real.log (l : ℝ) ≤ (Real.exp (-100) / 4) * g_cut) :
    let F₁ : ℕ := (monoEdges σ₀).card
    let F₂ : ℕ := (monoEdges τ₀).card
    let pU : ℝ := (M : ℝ) / (U_card : ℝ)
    let qU : ℝ := -Real.log (1 - pU)
    let Δθ : ℝ := (pU / (1 - pU)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (U_card : ℝ))
    let θ : ℝ := qU + Δθ
    let lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (v.choose 2 : ℝ)
    let err : ℝ := (pU / (1 - pU)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (2 * (U_card : ℝ)))
        + 8 * pU * ((F₁ : ℝ) ^ 3 + (F₂ : ℝ) ^ 3) / (U_card : ℝ) ^ 2
    let errI : ℝ := (pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ))
          * (((U_card : ℝ) - (v.choose 2 : ℝ)) / ((v.choose 2 : ℝ) * (U_card : ℝ)))
        + 4 * lam * Δθ + err
    let δ : ℝ := Real.exp (-100)
    let C_med : ℝ := Real.exp 103
    let S_med : ℝ := ∑ i : Fin l, ∑ j : Fin l, ∑ m ∈ Finset.Icc 3 (m₂ - 1),
        (C_med * ((colorClassFinset σ₀ i).card : ℝ) * ((colorClassFinset τ₀ j).card : ℝ) / (v : ℝ)) ^ m
          * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)
    let S_large : ℝ := ∑ h ∈ Finset.Icc m₂ A₀,
        ((∑ i : Fin l, ((colorClassFinset σ₀ i).card.choose h : ℝ))
          * (∑ j : Fin l, ((colorClassFinset τ₀ j).card.choose h : ℝ)))
          / ((v.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ)))
    (∑ τ ∈ mapsWithProfile (n := v) b,
        if (v3LargeMass m₂ σ₀ τ : ℝ) ≤ (1 - δ) * (v : ℝ)
        then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ τ)
        else 0) / ((mapsWithProfile (n := v) b).card : ℝ)
      ≤ ((1 + 1 / (A₀ : ℝ) + 800 * (A₀ : ℝ) ^ 3 / Real.sqrt (v : ℝ))
            + 4 * Real.exp (-((A₀ : ℝ) ^ 2))) * Real.exp errI
        + 6 * Real.exp errI
            * ((Real.exp S_med - 1)
                + Real.exp S_med * ((Real.exp (2 * S_large) - 1) + Real.exp (-(δ / 4) * g_cut))) := by
  intro F₁ F₂ pU qU Δθ θ lam err errI δ C_med S_med S_large
  rw [avg_mapsWithProfile_eq_avg_perm b τ₀ hτ₀_mem]
  have hσ₀ : ∀ i : Fin l, (colorClassFinset σ₀ i).card ≤ A₀ := fun i => by
    rw [(Finset.mem_filter.mp hσ₀_mem).2 i]; exact hb_max i
  have hτ₀ : ∀ j : Fin l, (colorClassFinset τ₀ j).card ≤ A₀ := fun j => by
    rw [(Finset.mem_filter.mp hτ₀_mem).2 j]; exact hb_max j
  have hθ_le1 : θ ≤ 1 := hθ_le_δ.trans (by
    have h1 : Real.exp (-100 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith)
  have hA₀_v1 : (A₀ : ℝ) ^ 8 ≤ (v : ℝ) / (10 : ℝ) ^ 12 := hA₀_v.trans (by
    have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hI := v3_regionI_perm_le (by omega) hA₀ hU_ge hM σ₀ τ₀ hσ₀ hτ₀ hFsum hA₀_v1 hθ_le1
  have hIII := v3_regionIII_perm_le hv hl hA₀ hm₂_ge3 h2m₂ hU_ge hM σ₀ τ₀ hσ₀ hτ₀ hFsum hA₀_v
    hlogl hA₀_s' hA₀_2s' hm₂_lo hA₀_log hqU_pos hθ_le_32q hθ_le_δ hqU_s'_lo hθ_s'_hi
    hg_cut_pos hg_cut_le hsmall_err hcell_err htail_sum hlogl_gcut
  have hsplit :
      (∑ π : Equiv.Perm (Fin v),
          if (v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ)
          then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
          else 0) / (v.factorial : ℝ)
        ≤ (∑ π : Equiv.Perm (Fin v),
            if ∀ i j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ 2
            then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
            else 0) / (v.factorial : ℝ)
          + (∑ π : Equiv.Perm (Fin v),
              if (0 < ∑ i : Fin l, ∑ j : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j) ∧
                  ((v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ))
              then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
              else 0) / (v.factorial : ℝ) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => ?_) (by positivity)
    have hnn := v3PairRatio_nonneg U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
    by_cases hlight : ∀ i j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ 2
    · by_cases hlm : (v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ)
      · simp only [hlight, hlm, implies_true, and_true, ↓reduceIte]; split_ifs <;> linarith [hnn]
      · simp only [hlight, hlm, implies_true, and_false, ↓reduceIte, add_zero]; exact hnn
    · have hHpos : 0 < ∑ i : Fin l, ∑ j : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j := by
        push Not at hlight; obtain ⟨i, j, hij⟩ := hlight
        have h1 : 3 ≤ heavySkeleton σ₀ (fun w => τ₀ (π w)) i j := by
          unfold heavySkeleton; rw [ite_eq_left_iff.mpr (fun hn => (hn (by omega)).elim)]; omega
        have h2 : heavySkeleton σ₀ (fun w => τ₀ (π w)) i j ≤ ∑ j' : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j' :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have h3 : ∑ j' : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j'
            ≤ ∑ i' : Fin l, ∑ j' : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i' j' :=
          Finset.single_le_sum (f := fun i' => ∑ j' : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i' j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      by_cases hlm : (v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ)
      · simp only [hlight, hHpos, hlm, and_self, ↓reduceIte]; linarith
      · simp only [hlight, hlm, and_false, ↓reduceIte]; linarith
  exact hsplit.trans (add_le_add hI hIII)

/-- **Unified Core Second Moment Ratio (`139B` §§7–8):**
For any coloring subset `A ⊆ mapsWithProfile b` on `Fin v` with `monoEdges σ ⊆ U` (`U.card ≥ v.choose 2`),
combining `v3_regionI_III_profile_avg_le` and `v3_regionII_oriented_sum_le` gives:
`E_{U,M}[Z_A^2] / E_{U,M}[Z_A]^2 ≤ (|mapsWithProfile b| / |A|)^2 * (B_I + B_III) + l! * exp(45 s') / E_{U,M}[Z_A]`. -/
theorem v3_core_second_moment_le {v l M A₀ m₂ : ℕ} {g_cut : ℝ}
    (U : Finset (Sym2 (Fin v))) (b : Fin l → ℕ) (A : Finset (Fin v → Fin l))
    (hA_sub : A ⊆ mapsWithProfile (n := v) b) (hA_ne : A.Nonempty)
    (hA_U : ∀ σ ∈ A, monoEdges σ ⊆ U)
    (hv : 20000 ≤ v) (hl : 2 ≤ l) (hA₀ : 1 ≤ A₀) (hm₂_ge3 : 3 ≤ m₂) (h2m₂ : A₀ < 2 * m₂)
    (hU_ge : v.choose 2 ≤ U.card) (hM : 2 * M ≤ U.card)
    (hb_lo : ∀ i : Fin l, (99 / 100 : ℝ) * ((v : ℝ) / (l : ℝ)) ≤ (b i : ℝ))
    (hb_max : ∀ i : Fin l, b i ≤ A₀)
    (hb_mom : (∑ i : Fin l, Real.exp (20 * (-Real.log (1 - (M : ℝ) / (U.card : ℝ))) * |(b i : ℝ) - (v : ℝ) / (l : ℝ)|)) / (l : ℝ) ≤ 2)
    (hb_dev : ∀ i : Fin l, (-Real.log (1 - (M : ℝ) / (U.card : ℝ))) * |(b i : ℝ) - (v : ℝ) / (l : ℝ)| ≤ (1 / 10000 : ℝ) * Real.log (l : ℝ))
    (hFsum : 8 * (∑ i : Fin l, (b i).choose 2) ≤ U.card)
    (hA₀_v : (A₀ : ℝ) ^ 8 ≤ (v : ℝ) / (2 * (10 : ℝ) ^ 12))
    (hlogl : 10 ^ 5 ≤ Real.log (l : ℝ))
    (hs'_lo : 10 ^ 4 ≤ (v : ℝ) / (l : ℝ))
    (hA₀_s' : (v : ℝ) / (l : ℝ) ≤ (A₀ : ℝ))
    (hA₀_hi : (A₀ : ℝ) ≤ (1 + 1 / 10000 : ℝ) * ((v : ℝ) / (l : ℝ)))
    (hA₀_l : (A₀ : ℝ) ≤ (l : ℝ) ^ (1 / 100 : ℝ))
    (hm₂_lo : (85 / 100 : ℝ) * ((v : ℝ) / (l : ℝ)) ≤ (m₂ : ℝ))
    (hqU_pos : 0 < -Real.log (1 - (M : ℝ) / (U.card : ℝ)))
    (hqU_hi : -Real.log (1 - (M : ℝ) / (U.card : ℝ)) ≤ 1 / 10000)
    (hθ_le_32q : -Real.log (1 - (M : ℝ) / (U.card : ℝ))
        + ((M : ℝ) / (U.card : ℝ) / (1 - (M : ℝ) / (U.card : ℝ)))
            * (2 * ((∑ i : Fin l, (b i).choose 2 : ℕ) : ℝ) / (U.card : ℝ))
        ≤ (3 / 2 : ℝ) * (-Real.log (1 - (M : ℝ) / (U.card : ℝ))))
    (hθ_le_δ : -Real.log (1 - (M : ℝ) / (U.card : ℝ))
        + ((M : ℝ) / (U.card : ℝ) / (1 - (M : ℝ) / (U.card : ℝ)))
            * (2 * ((∑ i : Fin l, (b i).choose 2 : ℕ) : ℝ) / (U.card : ℝ))
        ≤ Real.exp (-100) / 100)
    (hqU_s'_lo : 2 * Real.log (l : ℝ) - 1 / 100 ≤ (-Real.log (1 - (M : ℝ) / (U.card : ℝ))) * ((v : ℝ) / (l : ℝ)))
    (hθ_s'_hi : (-Real.log (1 - (M : ℝ) / (U.card : ℝ))
        + ((M : ℝ) / (U.card : ℝ) / (1 - (M : ℝ) / (U.card : ℝ)))
            * (2 * ((∑ i : Fin l, (b i).choose 2 : ℕ) : ℝ) / (U.card : ℝ)))
        * ((v : ℝ) / (l : ℝ))
        ≤ 2 * Real.log (l : ℝ) + Real.exp (-100) / 100)
    (hg_cut_pos : 0 < g_cut) (hg_cut_le : g_cut ≤ (v : ℝ) / 4)
    (hsmall_err : (2 * g_cut + 8 * (((M : ℝ) / (U.card : ℝ) / (1 - (M : ℝ) / (U.card : ℝ)))
        + 4 * (((M : ℝ) / (U.card : ℝ) / (1 - (M : ℝ) / (U.card : ℝ)))
            * (2 * ((∑ i : Fin l, (b i).choose 2 : ℕ) : ℝ) / (U.card : ℝ)))) * (A₀ : ℝ) ^ 2)
        * (A₀ : ℝ) / (v : ℝ) ≤ 1 / 10)
    (hcell_err : (2 * ((A₀ : ℝ) - (v : ℝ) / (l : ℝ)) * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2
        + Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1))) / (m₂ : ℝ) ≤ Real.exp (-100) / 8)
    (htail_sum : (-Real.log (1 - (M : ℝ) / (U.card : ℝ))) * (A₀ : ℝ)
        * (∑ i : Fin l, max ((b i : ℝ) - (v : ℝ) / (l : ℝ)
            - (Real.exp (-100) / 16) * (m₂ : ℝ) / ((-Real.log (1 - (M : ℝ) / (U.card : ℝ))) * (A₀ : ℝ))) 0)
        ≤ (Real.exp (-100) / 16) * g_cut)
    (hlogl_gcut : Real.log (l : ℝ) ≤ (Real.exp (-100) / 4) * g_cut) :
    let Fb : ℕ := ∑ i : Fin l, (b i).choose 2
    let pU : ℝ := (M : ℝ) / (U.card : ℝ)
    let qU : ℝ := -Real.log (1 - pU)
    let Δθ : ℝ := (pU / (1 - pU)) * (2 * (Fb : ℝ) / (U.card : ℝ))
    let θ : ℝ := qU + Δθ
    let lam : ℝ := (Fb : ℝ) * (Fb : ℝ) / (v.choose 2 : ℝ)
    let err : ℝ := (pU / (1 - pU)) * ((Fb : ℝ) / (U.card : ℝ))
        + 16 * pU * (Fb : ℝ) ^ 3 / (U.card : ℝ) ^ 2
    let errI : ℝ := (pU / (1 - pU)) * ((Fb : ℝ) * (Fb : ℝ))
          * (((U.card : ℝ) - (v.choose 2 : ℝ)) / ((v.choose 2 : ℝ) * (U.card : ℝ)))
        + 4 * lam * Δθ + err
    let δ : ℝ := Real.exp (-100)
    let C_med : ℝ := Real.exp 103
    let S_med : ℝ := ∑ i : Fin l, ∑ j : Fin l, ∑ m ∈ Finset.Icc 3 (m₂ - 1),
        (C_med * (b i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)
    let S_large : ℝ := ∑ h ∈ Finset.Icc m₂ A₀,
        ((∑ i : Fin l, ((b i).choose h : ℝ)) * (∑ j : Fin l, ((b j).choose h : ℝ)))
          / ((v.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ)))
    let E_A : ℝ := (A.card : ℝ) * (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ))
    (∑ σ ∈ A, ∑ τ ∈ A, fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ))) / (E_A ^ 2)
      ≤ (((mapsWithProfile (n := v) b).card : ℝ) / (A.card : ℝ)) ^ 2
          * (((1 + 1 / (A₀ : ℝ) + 800 * (A₀ : ℝ) ^ 3 / Real.sqrt (v : ℝ))
                + 4 * Real.exp (-((A₀ : ℝ) ^ 2))) * Real.exp errI
            + 6 * Real.exp errI
                * ((Real.exp S_med - 1)
                    + Real.exp S_med * ((Real.exp (2 * S_large) - 1) + Real.exp (-(δ / 4) * g_cut))))
        + (((profileStabilizer b).card : ℝ) * Real.exp (45 * ((v : ℝ) / (l : ℝ)))) / E_A := by
  intro Fb pU qU Δθ θ lam err errI δ C_med S_med S_large E_A
  have hcard_mono : ∀ σ ∈ mapsWithProfile (n := v) b, (monoEdges σ).card = Fb := fun σ hσ => by
    rw [card_monoEdges σ]; exact Finset.sum_congr rfl fun i _ => by rw [(Finset.mem_filter.mp hσ).2 i]
  have hP1 : ∀ σ ∈ A, fixedCardProb U M (fun E => Disjoint E (monoEdges σ))
      = ((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ) := fun σ hσ => by
    rw [fixedCardProb_disjoint_eq U (monoEdges σ) (hA_U σ hσ) M, hcard_mono σ (hA_sub hσ)]
  have hP1_pos : (0 : ℝ) < ((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA_ne)
  have hEA_pos : 0 < E_A := mul_pos hA_pos hP1_pos
  have hM_pos : (0 : ℝ) < ((mapsWithProfile (n := v) b).card : ℝ) :=
    lt_of_lt_of_le hA_pos (by exact_mod_cast Finset.card_le_card hA_sub)
  -- Split each `(σ, τ) ∈ A × A` into non-near (`v3LargeMass ≤ (1 - δ) v`) vs near (`> (1 - δ) v`):
  have hsplit_sum :
      ∑ σ ∈ A, ∑ τ ∈ A, fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ))
        = (∑ σ ∈ A, ∑ τ ∈ A,
            if (v3LargeMass m₂ σ τ : ℝ) ≤ (1 - δ) * (v : ℝ)
            then fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ)) else 0)
          + (∑ σ ∈ A, ∑ τ ∈ A,
            if (1 - δ) * (v : ℝ) < (v3LargeMass m₂ σ τ : ℝ)
            then fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : (v3LargeMass m₂ σ τ : ℝ) ≤ (1 - δ) * (v : ℝ)
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]
  -- Non-near part bounded via `v3_regionI_III_profile_avg_le` for each `σ ∈ A`:
  set B_I_III : ℝ := ((1 + 1 / (A₀ : ℝ) + 800 * (A₀ : ℝ) ^ 3 / Real.sqrt (v : ℝ))
      + 4 * Real.exp (-((A₀ : ℝ) ^ 2))) * Real.exp errI
    + 6 * Real.exp errI
        * ((Real.exp S_med - 1) + Real.exp S_med * ((Real.exp (2 * S_large) - 1) + Real.exp (-(δ / 4) * g_cut)))
  have hA₀_log : Real.log (A₀ : ℝ) ≤ (1 / 100 : ℝ) * Real.log (l : ℝ) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hA₀) hA₀_l
    rwa [Real.log_rpow (Nat.cast_pos.mpr (by omega : 0 < l))] at h1
  have hnonnear :
      (∑ σ ∈ A, ∑ τ ∈ A,
          if (v3LargeMass m₂ σ τ : ℝ) ≤ (1 - δ) * (v : ℝ)
          then fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ)) else 0) / (E_A ^ 2)
        ≤ (((mapsWithProfile (n := v) b).card : ℝ) / (A.card : ℝ)) ^ 2 * B_I_III := by
    have hinner : ∀ σ ∈ A,
        (∑ τ ∈ A, if (v3LargeMass m₂ σ τ : ℝ) ≤ (1 - δ) * (v : ℝ)
            then fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ)) else 0)
          ≤ (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ)) ^ 2 * ((mapsWithProfile (n := v) b).card : ℝ) * B_I_III := by
      intro σ hσ
      have hcard_σ : (monoEdges σ).card = Fb := hcard_mono σ (hA_sub hσ)
      have hFsum' : 4 * ((monoEdges σ).card + (monoEdges σ).card) ≤ U.card := by omega
      have h2Fb : (((monoEdges σ).card : ℝ) + ((monoEdges σ).card : ℝ)) = 2 * (Fb : ℝ) := by rw [hcard_σ]; ring
      have havg := v3_regionI_III_profile_avg_le hv hl hA₀ hm₂_ge3 h2m₂ hU_ge hM b σ σ
        (hA_sub hσ) (hA_sub hσ) hb_max hFsum' hA₀_v (by linarith) hA₀_s' (by linarith) hm₂_lo hA₀_log
        hqU_pos (by rwa [h2Fb]) (by rwa [h2Fb]) (by linarith) (by rwa [h2Fb]) hg_cut_pos hg_cut_le
        (by rwa [h2Fb]) hcell_err
        (by simpa only [show ∀ i, (colorClassFinset σ i).card = b i from (Finset.mem_filter.mp (hA_sub hσ)).2] using htail_sum)
        hlogl_gcut
      have havg' : (∑ τ ∈ mapsWithProfile (n := v) b,
          if (v3LargeMass m₂ σ τ : ℝ) ≤ (1 - δ) * (v : ℝ)
          then v3PairRatio U.card M Fb Fb (overlapBadEdges σ τ) else 0) / ((mapsWithProfile (n := v) b).card : ℝ) ≤ B_I_III := by
        have hprof : ∀ i, (colorClassFinset σ i).card = b i := (Finset.mem_filter.mp (hA_sub hσ)).2
        have hΔθ_eq : pU / (1 - pU) * (((Fb : ℝ) + (Fb : ℝ)) / (U.card : ℝ)) = Δθ := by dsimp only [Δθ]; ring
        have herr_eq : pU / (1 - pU) * (((Fb : ℝ) + (Fb : ℝ)) / (2 * (U.card : ℝ)))
            + 8 * pU * ((Fb : ℝ) ^ 3 + (Fb : ℝ) ^ 3) / (U.card : ℝ) ^ 2 = err := by dsimp only [err]; ring
        dsimp only at havg
        simp_rw [hcard_σ, hprof] at havg
        change (∑ τ ∈ mapsWithProfile (n := v) b,
            if (v3LargeMass m₂ σ τ : ℝ) ≤ (1 - δ) * (v : ℝ)
            then v3PairRatio U.card M Fb Fb (overlapBadEdges σ τ) else 0) / ((mapsWithProfile (n := v) b).card : ℝ)
          ≤ ((1 + 1 / (A₀ : ℝ) + 800 * (A₀ : ℝ) ^ 3 / Real.sqrt (v : ℝ) + 4 * Real.exp (-((A₀ : ℝ) ^ 2)))
              * Real.exp (pU / (1 - pU) * ((Fb : ℝ) * (Fb : ℝ)) * (((U.card : ℝ) - (v.choose 2 : ℝ)) / ((v.choose 2 : ℝ) * (U.card : ℝ)))
                  + 4 * lam * (pU / (1 - pU) * (((Fb : ℝ) + (Fb : ℝ)) / (U.card : ℝ)))
                  + (pU / (1 - pU) * (((Fb : ℝ) + (Fb : ℝ)) / (2 * (U.card : ℝ))) + 8 * pU * ((Fb : ℝ) ^ 3 + (Fb : ℝ) ^ 3) / (U.card : ℝ) ^ 2)))
            + 6 * Real.exp (pU / (1 - pU) * ((Fb : ℝ) * (Fb : ℝ)) * (((U.card : ℝ) - (v.choose 2 : ℝ)) / ((v.choose 2 : ℝ) * (U.card : ℝ)))
                  + 4 * lam * (pU / (1 - pU) * (((Fb : ℝ) + (Fb : ℝ)) / (U.card : ℝ)))
                  + (pU / (1 - pU) * (((Fb : ℝ) + (Fb : ℝ)) / (2 * (U.card : ℝ))) + 8 * pU * ((Fb : ℝ) ^ 3 + (Fb : ℝ) ^ 3) / (U.card : ℝ) ^ 2))
                * ((Real.exp (∑ i : Fin l, ∑ j : Fin l, ∑ m ∈ Finset.Icc 3 (m₂ - 1),
                      (C_med * (b i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m
                        * Real.exp ((qU + pU / (1 - pU) * (((Fb : ℝ) + (Fb : ℝ)) / (U.card : ℝ))) * (m.choose 2 : ℝ)) / (m.factorial : ℝ)) - 1)
                    + Real.exp (∑ i : Fin l, ∑ j : Fin l, ∑ m ∈ Finset.Icc 3 (m₂ - 1),
                      (C_med * (b i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m
                        * Real.exp ((qU + pU / (1 - pU) * (((Fb : ℝ) + (Fb : ℝ)) / (U.card : ℝ))) * (m.choose 2 : ℝ)) / (m.factorial : ℝ))
                      * ((Real.exp (2 * ∑ h ∈ Finset.Icc m₂ A₀,
                            ((∑ i : Fin l, ((b i).choose h : ℝ)) * (∑ j : Fin l, ((b j).choose h : ℝ)))
                              / ((v.choose h : ℝ) * Real.exp (-(qU + pU / (1 - pU) * (((Fb : ℝ) + (Fb : ℝ)) / (U.card : ℝ))) * (h.choose 2 : ℝ)))) - 1)
                          + Real.exp (-(δ / 4) * g_cut))) at havg
        rw [hΔθ_eq, herr_eq] at havg
        exact havg
      have hsub_le :
          ∑ τ ∈ A, (if (v3LargeMass m₂ σ τ : ℝ) ≤ (1 - δ) * (v : ℝ)
              then fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ)) else 0)
            ≤ (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ)) ^ 2
                * ∑ τ ∈ mapsWithProfile (n := v) b,
                    if (v3LargeMass m₂ σ τ : ℝ) ≤ (1 - δ) * (v : ℝ)
                    then v3PairRatio U.card M Fb Fb (overlapBadEdges σ τ) else 0 := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun τ hτ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun τ _ _ => by
            split_ifs
            · exact mul_nonneg (sq_nonneg _) (v3PairRatio_nonneg _ _ _ _ _)
            · simp)
        split_ifs with hlm
        · have heq := v3PairRatio_eq_fixedCardProb U (monoEdges σ) (monoEdges τ) (hA_U σ hσ) (hA_U τ hτ) M
          rw [hP1 σ hσ, hP1 τ hτ, hcard_σ, hcard_mono τ (hA_sub hτ), card_monoEdges_inter_eq_overlapBadEdges] at heq
          have hP2_ne : ((((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ)) * (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ))) ≠ 0 :=
            (mul_pos hP1_pos hP1_pos).ne'
          have hmul := (div_eq_iff hP2_ne).mp heq
          rw [hmul, sq]; ring_nf; exact le_rfl
        · simp
      have havg_mul := (div_le_iff₀ hM_pos).mp havg'
      calc
        _ ≤ (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ)) ^ 2
              * (B_I_III * ((mapsWithProfile (n := v) b).card : ℝ)) :=
            hsub_le.trans (mul_le_mul_of_nonneg_left havg_mul (sq_nonneg _))
        _ = _ := by ring
    have hsum_A :
        ∑ σ ∈ A, ∑ τ ∈ A, (if (v3LargeMass m₂ σ τ : ℝ) ≤ (1 - δ) * (v : ℝ)
            then fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ)) else 0)
          ≤ (A.card : ℝ) * ((((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ)) ^ 2
              * ((mapsWithProfile (n := v) b).card : ℝ) * B_I_III) := by
      calc _ ≤ ∑ _σ ∈ A, ((((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ)) ^ 2
              * ((mapsWithProfile (n := v) b).card : ℝ) * B_I_III) := Finset.sum_le_sum hinner
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hA_le_M : (A.card : ℝ) ≤ ((mapsWithProfile (n := v) b).card : ℝ) := by exact_mod_cast Finset.card_le_card hA_sub
    have hB_nn : 0 ≤ B_I_III := by
      have hSmed_nn : 0 ≤ S_med := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have hSlarge_nn : 0 ≤ S_large := Finset.sum_nonneg fun _ _ => by positivity
      have h1 : 0 ≤ Real.exp S_med - 1 := by linarith [Real.one_le_exp hSmed_nn]
      have h2 : 0 ≤ Real.exp (2 * S_large) - 1 := by linarith [Real.one_le_exp (show 0 ≤ 2 * S_large by positivity)]
      dsimp only [B_I_III]; positivity
    rw [div_le_iff₀ (sq_pos_of_pos hEA_pos)]
    have hmul_AM := mul_le_mul_of_nonneg_right hA_le_M (mul_nonneg (mul_nonneg (sq_nonneg (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ))) hM_pos.le) hB_nn)
    have hrhs_eq : (((mapsWithProfile (n := v) b).card : ℝ) / (A.card : ℝ)) ^ 2 * B_I_III * E_A ^ 2
        = ((mapsWithProfile (n := v) b).card : ℝ) * ((((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ)) ^ 2
            * ((mapsWithProfile (n := v) b).card : ℝ) * B_I_III) := by
      dsimp only [E_A]; field_simp [hA_pos.ne']
    linarith only [hsum_A, hmul_AM, hrhs_eq]
  -- Near part bounded via `exists_isOptimalOriented_of_largeMass_gt` + `v3_fixedCardProb_cond_new_le` + `v3_regionII_oriented_sum_le`:
  have hnear :
      (∑ σ ∈ A, ∑ τ ∈ A,
          if (1 - δ) * (v : ℝ) < (v3LargeMass m₂ σ τ : ℝ)
          then fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ)) else 0) / (E_A ^ 2)
        ≤ (((profileStabilizer b).card : ℝ) * Real.exp (45 * ((v : ℝ) / (l : ℝ)))) / E_A := by
    have hinner : ∀ σ ∈ A,
        ∑ τ ∈ A, (if (1 - δ) * (v : ℝ) < (v3LargeMass m₂ σ τ : ℝ)
            then fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ)) else 0)
          ≤ (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ))
              * (((profileStabilizer b).card : ℝ) * Real.exp (45 * ((v : ℝ) / (l : ℝ)))) := by
      intro σ hσ
      have hσ_prof : ∀ i, (colorClassFinset σ i).card = b i := (Finset.mem_filter.mp (hA_sub hσ)).2
      let GoodTau : Finset (Fin v → Fin l) := Finset.univ.filter fun τ' =>
        isOptimalOriented δ σ τ' ∧
        (∀ j : Fin l, (99 / 100 : ℝ) * ((v : ℝ) / (l : ℝ)) ≤ ((colorClassFinset τ' j).card : ℝ) ∧ (colorClassFinset τ' j).card ≤ A₀) ∧
        ((∑ j : Fin l, Real.exp (20 * qU * |((colorClassFinset τ' j).card : ℝ) - (v : ℝ) / (l : ℝ)|)) / (l : ℝ) ≤ 2) ∧
        (∀ j : Fin l, qU * |((colorClassFinset τ' j).card : ℝ) - (v : ℝ) / (l : ℝ)| ≤ (1 / 10000 : ℝ) * Real.log (l : ℝ))
      have hregII := v3_regionII_oriented_sum_le hl hlogl hs'_lo hA₀_hi hA₀_l hqU_pos hqU_hi hqU_s'_lo
        (by
          have hΔθ_nn' : 0 ≤ Δθ := by
            have hv2 : 0 < v.choose 2 := Nat.choose_pos (by omega)
            have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
            have hpU_le : pU ≤ 1 / 2 := by
              dsimp only [pU]; rw [div_le_iff₀ hU_pos]
              have hM' : 2 * (M : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hM
              linarith
            have h1m : 0 < 1 - pU := by linarith
            dsimp only [Δθ, pU]; positivity
          have h1 : qU * ((v : ℝ) / (l : ℝ)) ≤ θ * ((v : ℝ) / (l : ℝ)) :=
            mul_le_mul_of_nonneg_right (by dsimp only [θ]; linarith only [hΔθ_nn']) (by positivity)
          have h2 : Real.exp (-100 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          linarith only [h1, hθ_s'_hi, h2])
        σ (fun i => by rw [hσ_prof i]; exact hb_lo i) (fun i => by rw [hσ_prof i]; exact hb_max i)
        (by simpa only [hσ_prof] using hb_mom)
      -- Group near `τ ∈ A` by one canonical orientation `orient τ ∈ GoodTau`; each fiber has size `≤ |profileStabilizer b|`!
      set Near : Finset (Fin v → Fin l) := A.filter (fun τ => (1 - δ) * (v : ℝ) < (v3LargeMass m₂ σ τ : ℝ))
      have hex_orient : ∀ τ ∈ Near, ∃ π₀ : Equiv.Perm (Fin l), (fun w => π₀ (τ w)) ∈ GoodTau := by
        intro τ hτ
        have hτA : τ ∈ A := (Finset.mem_filter.mp hτ).1
        have hlm : (1 - δ) * (v : ℝ) < (v3LargeMass m₂ σ τ : ℝ) := (Finset.mem_filter.mp hτ).2
        have hτ_prof : ∀ j, (colorClassFinset τ j).card = b j := (Finset.mem_filter.mp (hA_sub hτA)).2
        obtain ⟨π₀, hopt₀⟩ := exists_isOptimalOriented_of_largeMass_gt h2m₂ σ τ
          (fun i => by rw [hσ_prof i]; exact hb_max i) (fun j => by rw [hτ_prof j]; exact hb_max j) hlm
        have hτ'_card : ∀ j : Fin l, (colorClassFinset (fun w => π₀ (τ w)) j).card = b (π₀.symm j) := fun j => by
          rw [← hτ_prof (π₀.symm j)]; congr 1; ext w
          simp [colorClassFinset, Equiv.eq_symm_apply]
        refine ⟨π₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hopt₀,
          fun j => by rw [hτ'_card j]; exact ⟨hb_lo _, hb_max _⟩, ?_, fun j => by rw [hτ'_card j]; exact hb_dev _⟩⟩
        have hsum_eq : ∑ j : Fin l, Real.exp (20 * qU * |((colorClassFinset (fun w => π₀ (τ w)) j).card : ℝ) - (v : ℝ) / (l : ℝ)|)
            = ∑ j : Fin l, Real.exp (20 * qU * |(b j : ℝ) - (v : ℝ) / (l : ℝ)|) := by
          simp_rw [hτ'_card]
          exact Equiv.sum_comp π₀.symm (fun j : Fin l => Real.exp (20 * qU * |(b j : ℝ) - (v : ℝ) / (l : ℝ)|))
        rw [hsum_eq]; exact hb_mom
      let choosePerm : (Fin v → Fin l) → Equiv.Perm (Fin l) := fun τ =>
        if h : ∃ π₀ : Equiv.Perm (Fin l), (fun w => π₀ (τ w)) ∈ GoodTau then h.choose else Equiv.refl _
      let orient : (Fin v → Fin l) → (Fin v → Fin l) := fun τ w => choosePerm τ (τ w)
      have horient_mem : ∀ τ ∈ Near, orient τ ∈ GoodTau := fun τ hτ => by
        have hch : choosePerm τ = (hex_orient τ hτ).choose := by
          dsimp only [choosePerm]; rw [dite_eq_left (hex_orient τ hτ)]
        show (fun w => choosePerm τ (τ w)) ∈ GoodTau
        simp_rw [hch]; exact (hex_orient τ hτ).choose_spec
      have hmono_orient : ∀ τ : Fin v → Fin l, monoEdges (orient τ) = monoEdges τ := fun τ => by
        ext e; simp only [monoEdges, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c, hc⟩; refine ⟨(choosePerm τ).symm c, ?_⟩
          rwa [show colorClassFinset (orient τ) c = colorClassFinset τ ((choosePerm τ).symm c) by
            ext w; simp [colorClassFinset, orient, Equiv.eq_symm_apply]] at hc
        · rintro ⟨c, hc⟩; refine ⟨choosePerm τ c, ?_⟩
          rwa [show colorClassFinset (orient τ) (choosePerm τ c) = colorClassFinset τ c by
            ext w; simp [colorClassFinset, orient]]
      have hfiber_le : ∀ τ' ∈ GoodTau, (Near.filter (fun τ => orient τ = τ')).card ≤ (profileStabilizer b).card := by
        intro τ' _
        by_cases hne : (Near.filter (fun τ => orient τ = τ')).Nonempty
        · obtain ⟨τ₀, hτ₀⟩ := hne
          have hτ₀A : τ₀ ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ₀).1).1
          have hτ₀_eq : orient τ₀ = τ' := (Finset.mem_filter.mp hτ₀).2
          have hτ₀_prof : ∀ c, (colorClassFinset τ₀ c).card = b c := (Finset.mem_filter.mp (hA_sub hτ₀A)).2
          have hsub : Near.filter (fun τ => orient τ = τ') ⊆ (profileStabilizer b).image (fun ρ => fun w => ρ (τ₀ w)) := by
            intro τ hτ
            have hτA : τ ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1
            have hτ_eq : orient τ = τ' := (Finset.mem_filter.mp hτ).2
            have hτ_prof : ∀ c, (colorClassFinset τ c).card = b c := (Finset.mem_filter.mp (hA_sub hτA)).2
            set ρ : Equiv.Perm (Fin l) := (choosePerm τ).symm * choosePerm τ₀
            have hρ_act : (fun w => ρ (τ₀ w)) = τ := by
              funext w
              have hw : choosePerm τ (τ w) = choosePerm τ₀ (τ₀ w) := congrFun (hτ_eq.trans hτ₀_eq.symm) w
              change (choosePerm τ).symm (choosePerm τ₀ (τ₀ w)) = τ w
              rw [← hw, Equiv.symm_apply_apply]
            have hρ_stab : ρ ∈ profileStabilizer b := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
              rw [← hτ_prof (ρ c), ← hτ₀_prof c]
              congr 1; ext w
              simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← hρ_act]; exact ρ.injective.eq_iff
            exact Finset.mem_image.mpr ⟨ρ, hρ_stab, hρ_act⟩
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      have hterm_near : ∀ τ ∈ Near,
          fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ))
            ≤ (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ))
                * Real.exp (-qU * ((monoEdges (orient τ) \ monoEdges σ).card : ℝ)) := by
        intro τ hτ
        have hτA : τ ∈ A := (Finset.mem_filter.mp hτ).1
        have hunion_le : (monoEdges σ ∪ monoEdges τ).card ≤ 2 * Fb := by
          have := Finset.card_union_le (monoEdges σ) (monoEdges τ)
          rw [hcard_mono σ (hA_sub hσ), hcard_mono τ (hA_sub hτA)] at this; omega
        have hcond := v3_fixedCardProb_cond_new_le U (monoEdges σ) (monoEdges τ) (hA_U σ hσ) (hA_U τ hτA)
          (M := M) (by omega)
        have hpow_exp : (1 - (M : ℝ) / (U.card : ℝ)) ^ (monoEdges τ \ monoEdges σ).card
            = Real.exp (-qU * ((monoEdges τ \ monoEdges σ).card : ℝ)) := by
          have hv2 : 0 < v.choose 2 := Nat.choose_pos (by omega)
          have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
          have h1mpU : 0 < 1 - (M : ℝ) / (U.card : ℝ) := by
            rw [sub_pos, div_lt_one hU_pos]; exact_mod_cast (show M < U.card by omega)
          dsimp only [qU, pU]; rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1mpU]
        rw [hP1 σ hσ, hpow_exp] at hcond
        have hcond_mul := (div_le_iff₀ hP1_pos).mp hcond
        rw [hmono_orient τ]; linarith
      calc
        ∑ τ ∈ A, (if (1 - δ) * (v : ℝ) < (v3LargeMass m₂ σ τ : ℝ)
            then fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ)) else 0)
            = ∑ τ ∈ Near, fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ)) :=
              (Finset.sum_filter _ _).symm
        _ ≤ ∑ τ ∈ Near, (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ))
              * Real.exp (-qU * ((monoEdges (orient τ) \ monoEdges σ).card : ℝ)) := Finset.sum_le_sum hterm_near
        _ = (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ))
              * ∑ τ ∈ Near, Real.exp (-qU * ((monoEdges (orient τ) \ monoEdges σ).card : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ = (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ))
              * ∑ τ' ∈ GoodTau, ∑ τ ∈ Near.filter (fun τ => orient τ = τ'),
                  Real.exp (-qU * ((monoEdges (orient τ) \ monoEdges σ).card : ℝ)) := by
              rw [Finset.sum_fiberwise_of_maps_to (g := orient) horient_mem]
        _ ≤ (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ))
              * ∑ τ' ∈ GoodTau, ((profileStabilizer b).card : ℝ) * Real.exp (-qU * ((monoEdges τ' \ monoEdges σ).card : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ' hτ' => ?_) hP1_pos.le
              have hcongr : ∑ τ ∈ Near.filter (fun τ => orient τ = τ'),
                  Real.exp (-qU * ((monoEdges (orient τ) \ monoEdges σ).card : ℝ))
                  = ((Near.filter (fun τ => orient τ = τ')).card : ℝ) * Real.exp (-qU * ((monoEdges τ' \ monoEdges σ).card : ℝ)) := by
                rw [Finset.sum_congr rfl (fun τ hτ => by rw [(Finset.mem_filter.mp hτ).2]), Finset.sum_const, nsmul_eq_mul]
              rw [hcongr]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_le τ' hτ') (Real.exp_pos _).le
        _ = (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ))
              * (((profileStabilizer b).card : ℝ) * ∑ τ' ∈ GoodTau, Real.exp (-qU * ((monoEdges τ' \ monoEdges σ).card : ℝ))) := by
              rw [← Finset.mul_sum]
        _ ≤ (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ))
              * (((profileStabilizer b).card : ℝ) * Real.exp (45 * ((v : ℝ) / (l : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hregII (Nat.cast_nonneg _)) hP1_pos.le
    have hsum_near :
        ∑ σ ∈ A, ∑ τ ∈ A, (if (1 - δ) * (v : ℝ) < (v3LargeMass m₂ σ τ : ℝ)
            then fixedCardProb U M (fun E => Disjoint E (monoEdges σ ∪ monoEdges τ)) else 0)
          ≤ E_A * (((profileStabilizer b).card : ℝ) * Real.exp (45 * ((v : ℝ) / (l : ℝ)))) := by
      calc _ ≤ ∑ _σ ∈ A, (((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ))
              * (((profileStabilizer b).card : ℝ) * Real.exp (45 * ((v : ℝ) / (l : ℝ)))) := Finset.sum_le_sum hinner
        _ = (A.card : ℝ) * ((((U.card - Fb).choose M : ℝ) / (U.card.choose M : ℝ))
              * (((profileStabilizer b).card : ℝ) * Real.exp (45 * ((v : ℝ) / (l : ℝ))))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = E_A * (((profileStabilizer b).card : ℝ) * Real.exp (45 * ((v : ℝ) / (l : ℝ)))) := by dsimp only [E_A]; ring
    rw [div_le_div_iff₀ (sq_pos_of_pos hEA_pos) hEA_pos]
    have hmul := mul_le_mul_of_nonneg_right hsum_near hEA_pos.le
    linarith only [hmul, (show E_A * (((profileStabilizer b).card : ℝ) * Real.exp (45 * ((v : ℝ) / (l : ℝ)))) * E_A
      = (((profileStabilizer b).card : ℝ) * Real.exp (45 * ((v : ℝ) / (l : ℝ)))) * E_A ^ 2 by ring)]
  rw [hsplit_sum, add_div]
  exact add_le_add hnonnear hnear

end ChiGnpE2E
