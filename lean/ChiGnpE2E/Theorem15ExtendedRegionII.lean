module

public import ChiGnpE2E.Theorem15ExtendedRegionIII
import Mathlib.Tactic

/-!
# Theorem 1.5 Extended `k`-Window Region II Closure (Lifted `q_M^*` Bound & Astra M5 Margin Check)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Formalizes the lifted Region II bound for Paper 13 v3 Proposition 7.1 Subcase (ii)
(`2 * log k - q_M * s > p_M^{1/4}`) across the entire extended colour window
`k ∈ [K(n, M) + 1, c_n K(n, M)]` (and `[K_eq(n, M) + 1, c_n K_eq(n, M)]`):
- `extended_lifted_margin_bounds` and `extended_lifted_margin_bounds_small`:
  explicit Astra M5 verification on the original margins that at the lifted parameter
  `q_M^* = 2 * log k / s`, we have `q_M^* * t_cap = O(c_n √(q_M log n)) = o(1)` and
  `(q_M^*)^2 * (1 / k) * ∑_i (a_i - s)^2 = O(c_n^2 q_M) = o(1)`.
- `extended_regionII_fixedH_subregion_IIB_le`: Subregion II-B bound requiring only
  `q_M^* * t_cap ≤ 1 / 1000` (eliminating any `L^2` domain mismatch at `q_M^*`).
- `extended_regionII_oriented_sum_lifted`: lifts `exp(-q_M * E_new)` to `q_M^* = 2 * log k / s`
  with exact factor `exp(0.251 * (2 * log k - q_M * s) * n)` on `isOptimalOriented (1/4) σ τ`,
  yielding `≤ 4 * exp(0.251 * (2 * log k - q_M * s) * n + 3001 * s)` uniformly across both
  Engine 1 and Engine 2 and for both `tameColorings` and `equitableColorings`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical BigOperators

/-! ### Part 1: Explicit Astra M5 Original-Margin Verification at Lifted `q_M^* = 2 * log k / s` -/

/-- **Astra M5 Original-Margin Check (Quantitative Form):**
When `q_M * s ≥ (1 / 2) * log n / c_val` and `k ≤ n`, lifting to `q_M^* := 2 * log k / s`
amplifies `q_M` by at most `4 * c_val`, so on any profile satisfying the ORIGINAL margins
`t_cap ≤ 10 * √(log n / q_M)` and `∑_i (a_i - s)^2 ≤ 2 * k / q_M`:
1. `q_M^* * t_cap ≤ 40 * c_val * √(q_M * log n)` (`= o(1)` whenever `c_n = o((p log n)^{-1/2})`),
2. `(q_M^*)^2 * (1 / k) * ∑_i (a_i - s)^2 ≤ 32 * c_val^2 * q_M` (`= o(1)` whenever `c_n = o((p log n)^{-1/2})`). -/
theorem extended_lifted_margin_bounds {n k : ℕ} {q_M t_cap c_val : ℝ}
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hq_pos : 0 < q_M) (hc_pos : 0 < c_val) (hlogn_pos : 0 < Real.log (n : ℝ))
    (hqs_lo : (1 / 2 : ℝ) * Real.log (n : ℝ) / c_val ≤ q_M * ((n : ℝ) / (k : ℝ)))
    (htcap_le : t_cap ≤ 10 * Real.sqrt (Real.log (n : ℝ) / q_M))
    (a : Fin k → ℕ)
    (ha_l2 : ∑ i : Fin k, ((a i : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 ≤ 2 * (k : ℝ) / q_M) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let q_star : ℝ := 2 * Real.log (k : ℝ) / s
    q_star ≤ 4 * c_val * q_M
      ∧ q_star * t_cap ≤ 40 * c_val * Real.sqrt (q_M * Real.log (n : ℝ))
      ∧ q_star ^ 2 * ((1 / (k : ℝ)) * ∑ i : Fin k, ((a i : ℝ) - s) ^ 2) ≤ 32 * c_val ^ 2 * q_M := by
  intro s q_star
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hqstar_nn : 0 ≤ q_star := by dsimp only [q_star]; positivity
  have hqstar_le : q_star ≤ 4 * c_val * q_M := by
    dsimp only [q_star]
    rw [div_le_iff₀ hs_pos]
    have h1 : Real.log (n : ℝ) ≤ 2 * c_val * (q_M * s) := by
      have h := (div_le_iff₀ hc_pos).mp hqs_lo
      linarith only [h, show (1 / 2 : ℝ) * Real.log (n : ℝ) / c_val * c_val = (1 / 2 : ℝ) * Real.log (n : ℝ) by field_simp [hc_pos.ne']]
    linarith only [h1, hlogk_le, show 4 * c_val * q_M * s = 2 * (2 * c_val * (q_M * s)) by ring]
  have hqtcap : q_star * t_cap ≤ 40 * c_val * Real.sqrt (q_M * Real.log (n : ℝ)) := by
    have h1 : q_star * t_cap ≤ (4 * c_val * q_M) * (10 * Real.sqrt (Real.log (n : ℝ) / q_M)) := by
      have hstep1 := mul_le_mul_of_nonneg_left htcap_le hqstar_nn
      have hstep2 := mul_le_mul_of_nonneg_right hqstar_le (show 0 ≤ 10 * Real.sqrt (Real.log (n : ℝ) / q_M) by positivity)
      exact le_trans hstep1 hstep2
    have hsq : q_M * Real.sqrt (Real.log (n : ℝ) / q_M) = Real.sqrt (q_M * Real.log (n : ℝ)) := by
      rw [Real.sqrt_div hlogn_pos.le, Real.sqrt_mul hq_pos.le]
      field_simp [(Real.sqrt_pos.mpr hq_pos).ne']
      rw [Real.sq_sqrt hq_pos.le]
    refine le_trans h1 (le_of_eq ?_)
    rw [← hsq]
    ring
  have hl2_star : q_star ^ 2 * ((1 / (k : ℝ)) * ∑ i : Fin k, ((a i : ℝ) - s) ^ 2) ≤ 32 * c_val ^ 2 * q_M := by
    have hq2 : q_star ^ 2 ≤ (4 * c_val * q_M) ^ 2 := pow_le_pow_left₀ hqstar_nn hqstar_le 2
    have havg : (1 / (k : ℝ)) * ∑ i : Fin k, ((a i : ℝ) - s) ^ 2 ≤ 2 / q_M := by
      have h := mul_le_mul_of_nonneg_left ha_l2 (show 0 ≤ 1 / (k : ℝ) by positivity)
      have hcan : (1 / (k : ℝ)) * (2 * (k : ℝ) / q_M) = 2 / q_M := by field_simp [hk_pos.ne']
      linarith only [h, hcan]
    have hsum_nn : 0 ≤ (1 / (k : ℝ)) * ∑ i : Fin k, ((a i : ℝ) - s) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hmul := mul_le_mul hq2 havg hsum_nn (by positivity)
    have hcan : (4 * c_val * q_M) ^ 2 * (2 / q_M) = 32 * c_val ^ 2 * q_M := by
      field_simp [hq_pos.ne']; ring
    linarith only [hmul, hcan]
  exact ⟨hqstar_le, hqtcap, hl2_star⟩

/-- **Astra M5 Original-Margin Check (Smallness Corollary):**
Under `c_val * √(q_M * log n) ≤ 1 / 40000` and `100 ≤ log n`, the lifted original-margin
quantities satisfy `q_M^* * t_cap ≤ 1 / 1000` and `(q_M^*)^2 * (1 / k) * ∑ (a_i - s)^2 ≤ 1 / 10000`! -/
theorem extended_lifted_margin_bounds_small {n k : ℕ} {q_M t_cap c_val : ℝ}
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hq_pos : 0 < q_M) (hc_pos : 0 < c_val) (hlogn : 100 ≤ Real.log (n : ℝ))
    (hqs_lo : (1 / 2 : ℝ) * Real.log (n : ℝ) / c_val ≤ q_M * ((n : ℝ) / (k : ℝ)))
    (hcq_sm : c_val * Real.sqrt (q_M * Real.log (n : ℝ)) ≤ 1 / 40000)
    (htcap_le : t_cap ≤ 10 * Real.sqrt (Real.log (n : ℝ) / q_M))
    (a : Fin k → ℕ)
    (ha_l2 : ∑ i : Fin k, ((a i : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2 ≤ 2 * (k : ℝ) / q_M) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let q_star : ℝ := 2 * Real.log (k : ℝ) / s
    q_star * t_cap ≤ 1 / 1000
      ∧ q_star ^ 2 * ((1 / (k : ℝ)) * ∑ i : Fin k, ((a i : ℝ) - s) ^ 2) ≤ 1 / 10000 := by
  intro s q_star
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  obtain ⟨_, hqt, hl2⟩ := extended_lifted_margin_bounds hn hk1 hkn hq_pos hc_pos hlogn_pos hqs_lo htcap_le a ha_l2
  dsimp only [q_star, s]
  refine ⟨by linarith only [hqt, hcq_sm], ?_⟩
  have hsq := pow_le_pow_left₀ (by positivity) hcq_sm 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hcq2 : c_val ^ 2 * q_M ≤ (1 / 40000 : ℝ) ^ 2 / 100 := by
    have h1 : 100 * (c_val ^ 2 * q_M) ≤ c_val ^ 2 * (q_M * Real.log (n : ℝ)) := by
      have : 0 ≤ c_val ^ 2 * q_M := by positivity
      nlinarith only [hlogn, this]
    linarith only [h1, hsq]
  linarith only [hl2, hcq2]

/-! ### Part 2: Extended Subregion II-B Bound Without `L²` Constraint -/

set_option maxHeartbeats 1200000 in
/-- **Subregion II-B Fixed-`H`, Fixed-`M` Bound (`s * k^{0.14} < M ≤ n / 4`):**
Splits at `α := M / n = exp (-2.4)` into Case II-B(i) (`α ≤ exp (-2.4)`) and Case II-B(ii)
(`exp (-2.4) < α ≤ 1 / 4`), proving `M! * ∑_{(d, e) valid} ∏_j W_col j (d j) (e j) ≤ 1 / n`. -/
theorem extended_regionII_fixedH_subregion_IIB_le {n k r₁ s_max M : ℕ} {q_M t_cap : ℝ}
    (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n) (_hr₁ : 500 ≤ r₁)
    (hq_pos : 0 < q_M) (htcap_nn : 0 ≤ t_cap)
    (hs_ge : (10 : ℝ) ^ 6 ≤ (n : ℝ) / (k : ℝ))
    (hk_015 : (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ 1 / 1000)
    (hlogk_big : (8 : ℝ) * (10 : ℝ) ^ 9 ≤ Real.log (k : ℝ))
    (hlogk_s : Real.log (k : ℝ) ≤ ((n : ℝ) / (k : ℝ)) / 1000)
    (hqs_close : |q_M * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 1 / 100)
    (hqtcap_le : q_M * t_cap ≤ 1 / 1000)
    (hqr1_le : q_M * (r₁ : ℝ) ≤ 1 / 1000)
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / 10000)
    (hr1_s : (r₁ : ℝ) ≤ ((n : ℝ) / (k : ℝ)) / 10000)
    (hsmax_le : (s_max : ℝ) ≤ ((n : ℝ) / (k : ℝ)) + t_cap)
    (hsmax_ge : (n : ℝ) / (k : ℝ) ≤ ((s_max + 1 : ℕ) : ℝ))
    (hM_lo : ((n : ℝ) / (k : ℝ)) * (k : ℝ) ^ (14 / 100 : ℝ) < (M : ℝ))
    (hM_hi : (M : ℝ) ≤ (n : ℝ) / 4)
    (a H_out c : Fin k → ℕ)
    (ha_sum : ∑ j : Fin k, a j = n)
    (ha_tame : ∀ j : Fin k, |(a j : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (ha_le_smax : ∀ j : Fin k, a j ≤ s_max)
    (hH_le : ∀ j : Fin k, H_out j ≤ a j) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let a'' : Fin k → ℕ := fun j => a j - H_out j
    let validDE : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
      (Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
        Fintype.piFinset (fun _ => Finset.range (s_max + 1))).filter (fun de =>
          (∑ j : Fin k, de.1 j = M) ∧ (∑ j : Fin k, de.2 j = M) ∧
          (∀ j : Fin k, |(((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap))
    (M.factorial : ℝ) * ∑ de ∈ validDE, ∏ j : Fin k,
        (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
          * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
              - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
          * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
      ≤ 1 / (n : ℝ) := by
  intro s a'' validDE
  have hs_pos : 0 < s := by dsimp only [s]; linarith only [hs_ge]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge10 : (10 : ℝ) ^ 94 ≤ (k : ℝ) := by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_big]
  have hn_eq : (n : ℝ) = (k : ℝ) * s := by dsimp only [s]; field_simp [ne_of_gt hk_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [hn_eq]; exact mul_pos hk_pos hs_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_lo.le
  have hM1 : 1 ≤ M := by
    have : (0 : ℕ) < M := by exact_mod_cast hM_pos
    omega
  set α : ℝ := (M : ℝ) / (n : ℝ)
  set L_α : ℝ := -Real.log α
  have hα_pos : 0 < α := div_pos hM_pos hn_pos
  have hα_hi : α ≤ 1 / 4 := (div_le_iff₀ hn_pos).mpr (by linarith only [hM_hi])
  have hα_lo : (k : ℝ) ^ (-(86 / 100 : ℝ)) < α := by
    dsimp only [α]; rw [lt_div_iff₀ hn_pos, hn_eq]
    have hmul : (k : ℝ) ^ (-(86 / 100 : ℝ)) * ((k : ℝ) * s) = s * (k : ℝ) ^ (14 / 100 : ℝ) := by
      conv_lhs => rhs; lhs; rw [← Real.rpow_one (k : ℝ)]
      rw [mul_comm _ ((k : ℝ) ^ (1 : ℝ) * s), mul_assoc, mul_comm s, ← mul_assoc, ← Real.rpow_add hk_pos]; ring_nf
    linarith only [hM_lo, hmul]
  have hLα_pos : 0 < L_α := by
    dsimp only [L_α]
    have h1 : Real.log α < Real.log 1 := Real.log_lt_log hα_pos (by linarith only [hα_hi])
    rw [Real.log_one] at h1; linarith only [h1]
  have hLα_ub : L_α ≤ (86 / 100 : ℝ) * Real.log (k : ℝ) := by
    dsimp only [L_α]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hk_pos _) hα_lo.le
    rw [Real.log_rpow hk_pos] at h; linarith only [h]
  -- Define the 3-way column classifier `colClass j ej : Fin 3` (`0 = I₁, 1 = I₂, 2 = I₃`):
  let inI1 : Fin k → ℕ → Prop := fun j ej => ((ej + c j : ℕ) : ℝ) ≤ (1 / 10 : ℝ) * s
  let inI3 : Fin k → ℕ → Prop := fun j ej =>
    (96 / 100 : ℝ) * s < ((ej + c j : ℕ) : ℝ) ∧ (c j : ℝ) < (2 / 100 : ℝ) * s ∧ (H_out j : ℝ) < (2 / 100 : ℝ) * s
  let colClass : Fin k → ℕ → Fin 3 := fun j ej =>
    if inI1 j ej then 0 else if inI3 j ej then 2 else 1
  -- Reusable per-column bounds for `I₁`, `I₂`, and `I₃`:
  -- (1) On `I₁`, `(M * k^{0.88}) * exp(-q_M * (b - (ej+c)/2 - r₁/2)) ≤ M * k^{-1.015}`!
  have hI1_base : ∀ j dj ej : ℕ, (hj : j < k) →
      |(((a'' ⟨j, hj⟩ - dj + c ⟨j, hj⟩ + ej : ℕ) : ℝ) - s)| ≤ t_cap →
      inI1 ⟨j, hj⟩ ej →
      ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ))
          * Real.exp (-q_M * (((a'' ⟨j, hj⟩ - dj + c ⟨j, hj⟩ + ej : ℕ) : ℝ)
              - ((ej + c ⟨j, hj⟩ : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))
        ≤ (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) := by
    intro j dj ej hj htame h1
    have hb_ge : (9999 / 10000 : ℝ) * s ≤ ((a'' ⟨j, hj⟩ - dj + c ⟨j, hj⟩ + ej : ℕ) : ℝ) := by
      linarith only [(abs_le.mp htame).1, htcap_s]
    have harg : (9498 / 10000 : ℝ) * s
        ≤ ((a'' ⟨j, hj⟩ - dj + c ⟨j, hj⟩ + ej : ℕ) : ℝ) - ((ej + c ⟨j, hj⟩ : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2 := by
      linarith only [hb_ge, h1, hr1_s]
    have hqs_ge : (2 - 1 / 100000 : ℝ) * Real.log (k : ℝ) ≤ q_M * s := by
      linarith only [(abs_le.mp hqs_close).1, hlogk_big]
    have hq_arg : (1895 / 1000 : ℝ) * Real.log (k : ℝ) ≤ q_M * ((9498 / 10000 : ℝ) * s) := by
      have h1' : (1895 / 1000 : ℝ) * Real.log (k : ℝ) ≤ (9498 / 10000 : ℝ) * ((2 - 1 / 100000 : ℝ) * Real.log (k : ℝ)) := by
        nlinarith only [hlogk_pos]
      have h2' := mul_le_mul_of_nonneg_left hqs_ge (by norm_num : (0 : ℝ) ≤ 9498 / 10000)
      linarith only [h1', h2', show q_M * ((9498 / 10000 : ℝ) * s) = (9498 / 10000 : ℝ) * (q_M * s) by ring]
    have hexp_le : Real.exp (-q_M * (((a'' ⟨j, hj⟩ - dj + c ⟨j, hj⟩ + ej : ℕ) : ℝ)
          - ((ej + c ⟨j, hj⟩ : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))
        ≤ (k : ℝ) ^ (-(1895 / 1000 : ℝ)) := by
      rw [Real.rpow_def_of_pos hk_pos]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left harg hq_pos.le
      linarith only [hmul, hq_arg]
    have hmul := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ (M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) by positivity)
    have hrew : (M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) * (k : ℝ) ^ (-(1895 / 1000 : ℝ))
        = (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hk_pos]; norm_num
    linarith only [hmul, hrew]
  -- (2) On `I₂`, for EVERY tame `(dj, ej)` with `colClass j ej = 1`,
  -- `(n ^ ej / ej!) * E_j ≤ exp (-0.002 * s * log k)`:
  have hI2_pt : ∀ (j : Fin k) (dj ej : ℕ),
      |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap →
      colClass j ej = 1 →
      ((n : ℝ) ^ ej / (ej.factorial : ℝ))
          * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
              - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
          * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
        ≤ Real.exp (-(2 / 1000 : ℝ) * s * Real.log (k : ℝ)) := by
    intro j dj ej htame hcls
    have hnot1 : ¬ inI1 j ej := by
      intro h; dsimp only [colClass] at hcls; simp only [h, ↓reduceIte] at hcls; exact absurd hcls (by decide)
    have hnot3 : ¬ inI3 j ej := by
      intro h; dsimp only [colClass] at hcls; simp only [hnot1, h, ↓reduceIte] at hcls; exact absurd hcls (by decide)
    set b_nat : ℕ := a'' j - dj + c j + ej
    set γL : ℝ := (ej : ℝ) / s
    set ζ : ℝ := (c j : ℝ) / s
    set η : ℝ := (H_out j : ℝ) / s
    set γ : ℝ := γL + ζ
    have hγL_nn : 0 ≤ γL := by dsimp only [γL]; positivity
    have hζ_nn : 0 ≤ ζ := by dsimp only [ζ]; positivity
    have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
    have hb_lb : (9999 / 10000 : ℝ) * s ≤ (b_nat : ℝ) := by linarith only [(abs_le.mp htame).1, htcap_s]
    have hb_ub : (b_nat : ℝ) ≤ (10001 / 10000 : ℝ) * s := by linarith only [(abs_le.mp htame).2, htcap_s]
    have hγ_eq : ((ej + c j : ℕ) : ℝ) = γ * s := by
      push_cast; dsimp only [γ, γL, ζ]; field_simp [ne_of_gt hs_pos]
    have hγ_lo : 1 / 10 < γ := by
      have hgt : (1 / 10 : ℝ) * s < ((ej + c j : ℕ) : ℝ) := by dsimp only [inI1] at hnot1; linarith
      rw [hγ_eq] at hgt; exact (mul_lt_mul_iff_left₀ hs_pos).mp hgt
    have hγ_hi : γ ≤ 10001 / 10000 := by
      have hle : ((ej + c j : ℕ) : ℝ) ≤ (b_nat : ℝ) := by exact_mod_cast (show ej + c j ≤ b_nat by dsimp only [b_nat]; omega)
      rw [hγ_eq] at hle; exact (mul_le_mul_iff_left₀ hs_pos).mp (le_trans hle hb_ub)
    have hγL_hi : γL ≤ 10001 / 10000 := by linarith only [hγ_hi, hζ_nn]
    -- `n^ej / ej! = (s^ej / ej!) * k^ej ≤ exp(s + γL * s * log k)`:
    have hf1 : (n : ℝ) ^ ej / (ej.factorial : ℝ) ≤ Real.exp (s + γL * s * Real.log (k : ℝ)) := by
      rw [hn_eq, mul_pow, mul_comm ((k : ℝ) ^ ej), mul_div_right_comm]
      have h1 := pow_e_mul_div_le_exp hs_pos.le ej
      have h2 : (k : ℝ) ^ ej = Real.exp (γL * s * Real.log (k : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hk_pos]; congr 1
        dsimp only [γL]; field_simp [ne_of_gt hs_pos]
      rw [h2, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    -- Energy: `exp (-q_M * (b - γ s / 2 - r₁ / 2) * ej) ≤ exp ((γL * γ - 2 * γL + 5 / 10000) * s * log k)`:
    have hf2 : Real.exp (-q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
        ≤ Real.exp ((γL * γ - 2 * γL + 5 / 10000) * s * Real.log (k : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have harg_ge : (1 - γ / 2 - 2 / 10000) * s ≤ (b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2 := by
        rw [hγ_eq]; linarith only [hb_lb, hr1_s]
      have harg_nn : 0 ≤ 1 - γ / 2 - 2 / 10000 := by linarith only [hγ_hi]
      have hqs_ge : (2 - 1 / 100000 : ℝ) * Real.log (k : ℝ) ≤ q_M * s := by
        linarith only [(abs_le.mp hqs_close).1, hlogk_big]
      have hmul1 : q_M * ((1 - γ / 2 - 2 / 10000) * s) * (ej : ℝ)
          ≤ q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left harg_ge hq_pos.le) (Nat.cast_nonneg _)
      have hrew1 : q_M * ((1 - γ / 2 - 2 / 10000) * s) * (ej : ℝ)
          = (1 - γ / 2 - 2 / 10000) * (q_M * s) * (γL * s) := by
        dsimp only [γL]; field_simp [ne_of_gt hs_pos]
      have hmul2 : (1 - γ / 2 - 2 / 10000) * ((2 - 1 / 100000 : ℝ) * Real.log (k : ℝ)) * (γL * s)
          ≤ (1 - γ / 2 - 2 / 10000) * (q_M * s) * (γL * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqs_ge harg_nn) (mul_nonneg hγL_nn hs_pos.le)
      have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith only [hγL_nn, hζ_nn]
      have hcoef : 2 * γL - γL * γ - 5 / 10000 ≤ (1 - γ / 2 - 2 / 10000) * (2 - 1 / 100000) * γL := by
        nlinarith only [hγL_nn, hγL_hi, hγ_nn, hγ_hi]
      have hmul3 := mul_le_mul_of_nonneg_right hcoef (mul_pos hs_pos hlogk_pos).le
      linarith only [hmul1, hrew1, hmul2, hmul3,
        show (1 - γ / 2 - 2 / 10000) * ((2 - 1 / 100000 : ℝ) * Real.log (k : ℝ)) * (γL * s)
          = (1 - γ / 2 - 2 / 10000) * (2 - 1 / 100000) * γL * (s * Real.log (k : ℝ)) by ring,
        show (2 * γL - γL * γ - 5 / 10000) * (s * Real.log (k : ℝ))
          = -(γL * γ - 2 * γL + 5 / 10000) * s * Real.log (k : ℝ) by ring]
    have hf3 : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
        = Real.exp (-(15 / 100 : ℝ) * (ζ + η) * s * Real.log (k : ℝ)) := by
      rw [Real.rpow_def_of_pos hk_pos]; congr 1
      push_cast; dsimp only [ζ, η]; field_simp [ne_of_gt hs_pos]
    -- Margin: `-γL * (1 - γ) - 0.15 * (ζ + η) ≤ -28 / 10000`!
    have hmarg : γL * γ - γL - (15 / 100 : ℝ) * (ζ + η) ≤ -(28 / 10000 : ℝ) := by
      rcases le_or_gt γ (96 / 100 : ℝ) with hle96 | hgt96
      · nlinarith only [hγL_nn, hζ_nn, hη_nn, hγ_lo, hle96, show γ = γL + ζ by rfl]
      · have hbig : (2 / 100 : ℝ) ≤ ζ ∨ (2 / 100 : ℝ) ≤ η := by
          by_contra hboth; push Not at hboth
          apply hnot3
          refine ⟨by rw [hγ_eq]; exact (mul_lt_mul_iff_left₀ hs_pos).mpr hgt96,
            (div_lt_iff₀ hs_pos).mp hboth.1, (div_lt_iff₀ hs_pos).mp hboth.2⟩
        rcases hbig with hζ2 | hη2
        · nlinarith only [hγL_nn, hγL_hi, hγ_hi, hζ_nn, hη_nn, hζ2]
        · nlinarith only [hγL_nn, hγL_hi, hγ_hi, hζ_nn, hη_nn, hη2]
    rw [hf3]
    have hprod := mul_le_mul_of_nonneg_right (mul_le_mul hf1 hf2 (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.exp_pos (-(15 / 100 : ℝ) * (ζ + η) * s * Real.log (k : ℝ))).le
    refine le_trans hprod ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hs_sm : s ≤ (1 / 10000 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hlogk_big, hs_pos]
    have hmulm := mul_le_mul_of_nonneg_right hmarg (mul_pos hs_pos hlogk_pos).le
    nlinarith only [hmulm, hs_sm, hs_pos, hlogk_pos]
  -- (3) On `I₃`, for EVERY tame `(dj, ej)` with `inI3 j ej`:
  -- `(a''_j.choose dj) * (M^ej / ej!) * α^{-(ej - dj)} * E_j`
  -- `≤ exp (s * (γL * log(α / γL) + γL + 170 / 1000 - (2 / 100) * log α + 1 / 1000) + (q_M * max (s - b_j) 0 / 2) * ej + max (b_j - a_j) 0 * L_α)`!
  have hI3_pt : ∀ (j : Fin k) (dj ej : ℕ), dj ≤ a'' j →
      |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap →
      inI3 j ej →
      let b_nat : ℕ := a'' j - dj + c j + ej
      let γL : ℝ := (ej : ℝ) / s
      (94 / 100 : ℝ) ≤ γL ∧ γL ≤ 1001 / 1000 ∧
      ((a'' j).choose dj : ℝ) * ((M : ℝ) ^ ej / (ej.factorial : ℝ)) * α ^ (-((ej : ℤ) - (dj : ℤ)))
          * Real.exp (-q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
          * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
        ≤ Real.exp (s * (γL * Real.log (α / γL) + γL + 170 / 1000 - (2 / 100 : ℝ) * Real.log α + 6 / 1000)
            + (q_M * max (s - (b_nat : ℝ)) 0 / 2) * (ej : ℝ)
            + max ((b_nat : ℝ) - (a j : ℝ)) 0 * L_α) := by
    intro j dj ej hdj_le htame h3 b_nat γL
    obtain ⟨hce_gt, hc_lt, hH_lt⟩ := h3
    have hb_lb : (9999 / 10000 : ℝ) * s ≤ (b_nat : ℝ) := by linarith only [(abs_le.mp htame).1, htcap_s]
    have hb_ub : (b_nat : ℝ) ≤ (10001 / 10000 : ℝ) * s := by linarith only [(abs_le.mp htame).2, htcap_s]
    have hγL_lo : (94 / 100 : ℝ) ≤ γL := by
      dsimp only [γL]; rw [le_div_iff₀ hs_pos]
      push_cast at hce_gt; linarith only [hce_gt, hc_lt]
    have hγL_hi : γL ≤ 1001 / 1000 := by
      dsimp only [γL]; rw [div_le_iff₀ hs_pos]
      have he_le : (ej : ℝ) ≤ (b_nat : ℝ) := by exact_mod_cast (show ej ≤ b_nat by dsimp only [b_nat]; omega)
      linarith only [he_le, hb_ub, hs_pos]
    have hγL_pos : 0 < γL := by linarith only [hγL_lo]
    have hej_eq : (ej : ℝ) = γL * s := by dsimp only [γL]; field_simp [ne_of_gt hs_pos]
    have hej_pos : (0 : ℝ) < (ej : ℝ) := by rw [hej_eq]; exact mul_pos hγL_pos hs_pos
    refine ⟨hγL_lo, hγL_hi, ?_⟩
    -- Factor A: `(a'' j).choose dj ≤ (s_max + 1).choose m_jj ≤ exp ((170 / 1000 + 1 / 10000) * s)`!
    have hch_le : ((a'' j).choose dj : ℝ) ≤ Real.exp ((1701 / 10000 : ℝ) * s) := by
      set m_jj : ℕ := a'' j - dj
      have hsym : (a'' j).choose dj = (a'' j).choose m_jj := (Nat.choose_symm hdj_le).symm
      rw [hsym]
      have ha''_le_sm : a'' j ≤ s_max + 1 := le_trans (Nat.sub_le (a j) (H_out j)) (le_trans (ha_le_smax j) (Nat.le_succ _))
      have hmono_ch : ((a'' j).choose m_jj : ℝ) ≤ ((s_max + 1).choose m_jj : ℝ) := by
        exact_mod_cast Nat.choose_le_choose m_jj ha''_le_sm
      refine le_trans hmono_ch ?_
      have hm_ub : (m_jj : ℝ) < (401 / 10000 : ℝ) * s := by
        have hnat : m_jj + (ej + c j) = b_nat := by dsimp only [m_jj, b_nat]; omega
        have hR : (m_jj : ℝ) + ((ej + c j : ℕ) : ℝ) = (b_nat : ℝ) := by exact_mod_cast hnat
        linarith only [hR, hce_gt, hb_ub]
      rcases Nat.eq_zero_or_pos m_jj with hm0 | hm_pos
      · rw [hm0, Nat.choose_zero_right, Nat.cast_one]; exact Real.one_le_exp (by positivity)
      · have hsm_pos : (0 : ℝ) < ((s_max + 1 : ℕ) : ℝ) := lt_of_lt_of_le hs_pos hsmax_ge
        have hm_lt_sm : m_jj < s_max + 1 := by
          have hlt : (m_jj : ℝ) < ((s_max + 1 : ℕ) : ℝ) := by linarith only [hm_ub, hsmax_ge, hs_pos]
          exact_mod_cast hlt
        have hfac_eq : ((s_max + 1).choose m_jj : ℝ)
            = ((s_max + 1).factorial : ℝ) / ((m_jj.factorial : ℝ) * ((s_max + 1 - m_jj).factorial : ℝ)) := by
          have hR : ((s_max + 1).choose m_jj : ℝ) * (m_jj.factorial : ℝ) * ((s_max + 1 - m_jj).factorial : ℝ)
              = ((s_max + 1).factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_lt_sm.le
          have hden_p : (0 : ℝ) < (m_jj.factorial : ℝ) * ((s_max + 1 - m_jj).factorial : ℝ) := by positivity
          rw [eq_div_iff (ne_of_gt hden_p)]; linarith only [hR]
        have hg := (discrete_factorial_g_inequality hm_pos hm_lt_sm).1
        rw [← hfac_eq] at hg
        have hch_pos : (0 : ℝ) < ((s_max + 1).choose m_jj : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_lt_sm.le)
        have hfrac_pos : 0 < (m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ) := div_pos (Nat.cast_pos.mpr hm_pos) hsm_pos
        have hfrac_le : (m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ) ≤ 401 / 10000 := by
          rw [div_le_iff₀ hsm_pos]
          nlinarith only [hm_ub, hsmax_ge]
        have hbin := hbin_small_le hfrac_pos hfrac_le
        have hsm_ub : ((s_max + 1 : ℕ) : ℝ) ≤ (10002 / 10000 : ℝ) * s := by
          push_cast; linarith only [hsmax_le, htcap_s, hs_ge]
        have hlog_le : Real.log ((s_max + 1).choose m_jj : ℝ) ≤ (1701 / 10000 : ℝ) * s := by
          have h1 : -(((s_max + 1 : ℕ) : ℝ) * ((m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ) * Real.log ((m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ))
              + (1 - (m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ)) * Real.log (1 - (m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ))))
              = ((s_max + 1 : ℕ) : ℝ) * -((m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ) * Real.log ((m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ))
              + (1 - (m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ)) * Real.log (1 - (m_jj : ℝ) / ((s_max + 1 : ℕ) : ℝ))) := by ring
          have h2 := mul_le_mul_of_nonneg_left hbin hsm_pos.le
          nlinarith only [hg, h1, h2, hsm_ub, hs_pos]
        rw [← Real.exp_log hch_pos]
        exact Real.exp_le_exp.mpr hlog_le
    -- Factor B: `M^ej / ej! ≤ exp (s * (γL * log(α / γL) + γL) + γL * s * log k)`.
    have hfB : (M : ℝ) ^ ej / (ej.factorial : ℝ)
        ≤ Real.exp (s * (γL * Real.log (α / γL) + γL) + γL * s * Real.log (k : ℝ)) := by
      have hfac := pow_div_e_le_factorial ej
      have h1 : (M : ℝ) ^ ej / (ej.factorial : ℝ) ≤ (Real.exp 1 * (M : ℝ) / (ej : ℝ)) ^ ej := by
        calc
          (M : ℝ) ^ ej / (ej.factorial : ℝ) ≤ (M : ℝ) ^ ej / ((ej : ℝ) / Real.exp 1) ^ ej :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
          _ = (Real.exp 1 * (M : ℝ) / (ej : ℝ)) ^ ej := by
            rw [← div_pow]; congr 1; field_simp [ne_of_gt hej_pos, ne_of_gt (Real.exp_pos 1)]
      have hbase_eq : Real.exp 1 * (M : ℝ) / (ej : ℝ) = Real.exp 1 * (α / γL) * (k : ℝ) := by
        dsimp only [α, γL]; rw [hn_eq]; field_simp [ne_of_gt hk_pos, ne_of_gt hs_pos, ne_of_gt hej_pos]
      rw [hbase_eq] at h1
      have hexp_eq : (Real.exp 1 * (α / γL) * (k : ℝ)) ^ ej
          = Real.exp (s * (γL * Real.log (α / γL) + γL) + γL * s * Real.log (k : ℝ)) := by
        rw [← Real.exp_log (pow_pos (by positivity) ej), Real.log_pow,
            Real.log_mul (by positivity) (ne_of_gt hk_pos),
            Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity), Real.log_exp, hej_eq]
        congr 1; ring
      linarith only [h1, hexp_eq]
    -- Factor C: `α^{-(ej - dj)} ≤ exp ((2 / 100 * s + max (b_nat - a j) 0) * L_α)`.
    have hfC : α ^ (-((ej : ℤ) - (dj : ℤ)))
        ≤ Real.exp (s * (-(2 / 100 : ℝ) * Real.log α) + max ((b_nat : ℝ) - (a j : ℝ)) 0 * L_α) := by
      have hnat : b_nat + H_out j + dj = a j + c j + ej := by
        have hH := hH_le j; dsimp only [b_nat, a''] at *; omega
      have hR : (b_nat : ℝ) + (H_out j : ℝ) + (dj : ℝ) = (a j : ℝ) + (c j : ℝ) + (ej : ℝ) := by exact_mod_cast hnat
      have hdiff_le : (ej : ℝ) - (dj : ℝ) ≤ (2 / 100 : ℝ) * s + max ((b_nat : ℝ) - (a j : ℝ)) 0 := by
        have hmax : (b_nat : ℝ) - (a j : ℝ) ≤ max ((b_nat : ℝ) - (a j : ℝ)) 0 := le_max_left _ _
        have hc_nn : (0 : ℝ) ≤ (c j : ℝ) := Nat.cast_nonneg _
        linarith only [hR, hH_lt, hmax, hc_nn]
      have hzpow : α ^ (-((ej : ℤ) - (dj : ℤ))) = Real.exp (((ej : ℝ) - (dj : ℝ)) * L_α) := by
        rw [← Real.rpow_intCast α, Real.rpow_def_of_pos hα_pos]
        congr 1; push_cast; dsimp only [L_α]; ring
      rw [hzpow]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hdiff_le hLα_pos.le
      have hrew : ((2 / 100 : ℝ) * s + max ((b_nat : ℝ) - (a j : ℝ)) 0) * L_α
          = s * (-(2 / 100 : ℝ) * Real.log α) + max ((b_nat : ℝ) - (a j : ℝ)) 0 * L_α := by
        dsimp only [L_α]; ring
      linarith only [hmul, hrew]
    -- Factor D (energy): cancels `γL * s * log k` up to `+ (58 / 10000) * s`!
    have hfD : Real.exp (-q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
        ≤ Real.exp (-γL * s * Real.log (k : ℝ) + (58 / 10000 : ℝ) * s + (q_M * max (s - (b_nat : ℝ)) 0 / 2) * (ej : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hce_le : ((ej + c j : ℕ) : ℝ) ≤ (b_nat : ℝ) := by
        exact_mod_cast (show ej + c j ≤ b_nat by dsimp only [b_nat]; omega)
      have hmax_s : s - (b_nat : ℝ) ≤ max (s - (b_nat : ℝ)) 0 := le_max_left _ _
      have harg_ge : s / 2 - max (s - (b_nat : ℝ)) 0 / 2 - (r₁ : ℝ) / 2
          ≤ (b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2 := by
        linarith only [hce_le, hmax_s]
      have hmul1 : q_M * (s / 2 - max (s - (b_nat : ℝ)) 0 / 2 - (r₁ : ℝ) / 2) * (ej : ℝ)
          ≤ q_M * ((b_nat : ℝ) - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left harg_ge hq_pos.le) hej_pos.le
      have hqs_ge : 2 * Real.log (k : ℝ) - 1 / 100 ≤ q_M * s := by linarith only [(abs_le.mp hqs_close).1]
      have h1 : (q_M * s / 2) * (ej : ℝ) ≥ γL * s * Real.log (k : ℝ) - (1 / 200 : ℝ) * (ej : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hqs_ge (show 0 ≤ (ej : ℝ) / 2 by positivity)
        rw [hej_eq] at h ⊢; linarith only [h, show (q_M * s / 2) * (γL * s) = q_M * s * (γL * s / 2) by ring,
          show (2 * Real.log (k : ℝ) - 1 / 100) * (γL * s / 2) = γL * s * Real.log (k : ℝ) - (1 / 200 : ℝ) * (γL * s) by ring]
      have h2 : (q_M * (r₁ : ℝ) / 2) * (ej : ℝ) ≤ (1 / 2000 : ℝ) * (ej : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hqr1_le (show 0 ≤ (ej : ℝ) / 2 by positivity)
        linarith only [h]
      have h3 : (1 / 200 + 1 / 2000 : ℝ) * (ej : ℝ) ≤ (58 / 10000 : ℝ) * s := by
        rw [hej_eq]; nlinarith only [hγL_hi, hs_pos]
      linarith only [hmul1, h1, h2, h3,
        show q_M * (s / 2 - max (s - (b_nat : ℝ)) 0 / 2 - (r₁ : ℝ) / 2) * (ej : ℝ)
          = (q_M * s / 2) * (ej : ℝ) - (q_M * max (s - (b_nat : ℝ)) 0 / 2) * (ej : ℝ) - (q_M * (r₁ : ℝ) / 2) * (ej : ℝ) by ring]
    have hfE : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk_ge10])
        (by nlinarith only [(Nat.cast_nonneg (c j + H_out j) : (0 : ℝ) ≤ _)])
    have h12 := mul_le_mul hch_le hfB (by positivity) (Real.exp_pos _).le
    have h123 := mul_le_mul h12 hfC (by positivity) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have h1234 := mul_le_mul h123 hfD (Real.exp_pos _).le (by positivity)
    have h12345 := mul_le_mul h1234 hfE (by positivity) (by positivity)
    rw [mul_one] at h12345
    refine le_trans h12345 ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith only [hs_pos]
  -- Core partition rewrite: for ANY fixed `cls : Fin k → Fin 3`, group `validDE` by `fun de j => colClass j (de.2 j)`:
  let fibDE : (Fin k → Fin 3) → Finset ((Fin k → ℕ) × (Fin k → ℕ)) := fun cls =>
    validDE.filter (fun de => (fun j => colClass j (de.2 j)) = cls)
  have hMfac_le : (M.factorial : ℝ) ≤ Real.exp 1 * (M : ℝ) * ((M : ℝ) / Real.exp 1) ^ M :=
    factorial_le_e_mul_pow_div_e hM1
  -- Exact algebraic identity for EVERY `de ∈ validDE` with `cls := fun j => colClass j (de.2 j)`:
  -- `((M / e)^M) * ∏ j, W_col j (d j) (e j) = exp (-M) * (∏_{I₁} ...) * (∏_{I₂} ...) * (∏_{I₃} ...)`!
  have hterm_rewrite : ∀ (cls : Fin k → Fin 3) (de : (Fin k → ℕ) × (Fin k → ℕ)),
      de ∈ fibDE cls →
      ((M : ℝ) / Real.exp 1) ^ M * ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
        = Real.exp (-(M : ℝ))
            * ∏ j : Fin k,
                if cls j = 2 then
                  ((a'' j).choose (de.1 j) : ℝ) * ((M : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                    * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
                    * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                        - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                else
                  ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j)
                    * ((n : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                    * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                        - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) := by
    intro cls de hde
    obtain ⟨hdeV, _⟩ := Finset.mem_filter.mp hde
    obtain ⟨_, hdM, heM, _⟩ := Finset.mem_filter.mp hdeV
    have hMe : ((M : ℝ) / Real.exp 1) ^ M = Real.exp (-(M : ℝ)) * (M : ℝ) ^ M := by
      rw [div_pow, ← Real.exp_natCast_mul, mul_one, Real.exp_neg, inv_mul_eq_div]
    rw [hMe, mul_assoc]
    congr 1
    have hpow_id : (M : ℝ) ^ M
        = ∏ j : Fin k, if cls j = 2 then (M : ℝ) ^ (de.2 j) * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
            else α ^ (de.1 j) * (n : ℝ) ^ (de.2 j) := by
      have hα_n : ∀ j : Fin k, (n : ℝ) ^ (de.2 j) = (M : ℝ) ^ (de.2 j) * α ^ (-(de.2 j : ℤ)) := fun j => by
        dsimp only [α]; rw [zpow_neg, zpow_natCast, div_pow, inv_div, mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hM_pos))]
      have hterm_eq : ∀ j : Fin k,
          (if cls j = 2 then (M : ℝ) ^ (de.2 j) * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
            else α ^ (de.1 j) * (n : ℝ) ^ (de.2 j))
          = (M : ℝ) ^ (de.2 j) * α ^ ((de.1 j : ℤ) - (de.2 j : ℤ)) := fun j => by
        split_ifs
        · congr 2; ring
        · rw [hα_n j, mul_comm (α ^ (de.1 j)), mul_assoc, ← zpow_natCast α (de.1 j),
              ← zpow_add₀ (ne_of_gt hα_pos)]; congr 2; ring
      simp_rw [hterm_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, heM]
      have hsum_z : ∑ j : Fin k, ((de.1 j : ℤ) - (de.2 j : ℤ)) = 0 := by
        rw [Finset.sum_sub_distrib]
        have h1 : (∑ j : Fin k, (de.1 j : ℤ)) = (M : ℤ) := by exact_mod_cast hdM
        have h2 : (∑ j : Fin k, (de.2 j : ℤ)) = (M : ℤ) := by exact_mod_cast heM
        rw [h1, h2, sub_self]
      have hprod_z : ∏ j : Fin k, α ^ ((de.1 j : ℤ) - (de.2 j : ℤ)) = 1 := by
        have h1 : ∏ j : Fin k, α ^ ((de.1 j : ℤ) - (de.2 j : ℤ)) = α ^ (∑ j : Fin k, ((de.1 j : ℤ) - (de.2 j : ℤ))) := by
          clear hsum_z hdM heM
          induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ (ne_of_gt hα_pos)]
        rw [h1, hsum_z, zpow_zero]
      rw [hprod_z, mul_one]
    rw [hpow_id, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> ring
  -- Split `I₁` factor `n^ej = (s * k^{0.12} / M)^ej * (M * k^{0.88})^ej` with `s * k^{0.12} / M ≤ k^{-0.02}`:
  have hI1_split_const : s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ) ≤ (k : ℝ) ^ (-(2 / 100 : ℝ)) := by
    rw [div_le_iff₀ hM_pos]
    have hmul : (k : ℝ) ^ (-(2 / 100 : ℝ)) * (s * (k : ℝ) ^ (14 / 100 : ℝ)) = s * (k : ℝ) ^ (12 / 100 : ℝ) := by
      rw [mul_comm s, ← mul_assoc, ← Real.rpow_add hk_pos]; ring_nf
    have h1 := mul_le_mul_of_nonneg_left hM_lo.le (Real.rpow_pos_of_pos hk_pos (-(2 / 100 : ℝ))).le
    linarith only [h1, hmul]
  have hI1_col_sum : ∀ j : Fin k,
      ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
        (if colClass j ej = 0 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
          ((a'' j).choose dj : ℝ) * α ^ dj
            * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ))
            * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
        else 0)
      ≤ Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) := by
    intro j
    have hα_sum : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj ≤ Real.exp ((a j : ℝ) * α) := by
      have hbin : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj = (1 + α) ^ (a'' j) := by
        have h := add_pow α 1 (a'' j); rw [add_comm] at h; rw [h]
        exact Finset.sum_congr rfl fun _ _ => by rw [one_pow, mul_one, mul_comm]
      rw [hbin]
      calc (1 + α) ^ (a'' j) ≤ (Real.exp α) ^ (a'' j) :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp α]) _
        _ = Real.exp ((a'' j : ℝ) * α) := (Real.exp_natCast_mul (a'' j) α).symm
        _ ≤ Real.exp ((a j : ℝ) * α) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (a j) (H_out j)) hα_pos.le)
    have hkpow_le1 : (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk_ge10])
        (by nlinarith only [(Nat.cast_nonneg (c j + H_out j) : (0 : ℝ) ≤ _)])
    calc
      ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), _
          ≤ (∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj)
              * (∑ ej ∈ Finset.range (s_max + 1), ((M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) ^ ej / (ej.factorial : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun dj _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun ej _ => ?_
            split_ifs with hc
            · have hin1 : inI1 j ej := by
                by_contra hno; have h0 := hc.1; dsimp only [colClass] at h0
                simp only [hno, ↓reduceIte] at h0; split_ifs at h0 <;> exact absurd h0 (by decide)
              have hbase := hI1_base j.1 dj ej j.2 hc.2 hin1
              have hpow_exp : Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                    - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                  = (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                    - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej := by
                rw [← Real.exp_natCast_mul, mul_comm (ej : ℝ)]
              rw [hpow_exp]
              have h1 : ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ)
                    * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                        - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej
                  ≤ ((M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) ^ ej / (ej.factorial : ℝ) := by
                rw [div_mul_eq_mul_div, ← mul_pow]
                exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase ej) (Nat.cast_nonneg _)
              have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((a'' j).choose dj : ℝ) * α ^ dj by positivity)
              have h3 := mul_le_mul_of_nonneg_left hkpow_le1 (show 0 ≤ ((a'' j).choose dj : ℝ) * α ^ dj
                  * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ))
                  * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                      - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej by positivity)
              linarith only [h2, h3, show ((a'' j).choose dj : ℝ) * α ^ dj
                  * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ))
                  * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                      - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej
                  = ((a'' j).choose dj : ℝ) * α ^ dj
                    * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ)
                        * (Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                            - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2))) ^ ej) by ring]
            · positivity
      _ ≤ Real.exp ((a j : ℝ) * α) * Real.exp ((M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) :=
            mul_le_mul hα_sum (Real.sum_le_exp_of_nonneg (by positivity) _) (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
      _ = Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) := (Real.exp_add _ _).symm
  -- Also on `I₂`, the full `(dj, ej)` column sum is `≤ exp (a j * α) * exp (-15 / 10000 * s * log k)`:
  have hI2_col_sum : ∀ j : Fin k,
      ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
        (if colClass j ej = 1 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
          ((a'' j).choose dj : ℝ) * α ^ dj
            * ((n : ℝ) ^ ej / (ej.factorial : ℝ))
            * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
        else 0)
      ≤ Real.exp ((a j : ℝ) * α) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
    intro j
    have hα_sum : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj ≤ Real.exp ((a j : ℝ) * α) := by
      have hbin : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj = (1 + α) ^ (a'' j) := by
        have h := add_pow α 1 (a'' j); rw [add_comm] at h; rw [h]
        exact Finset.sum_congr rfl fun _ _ => by rw [one_pow, mul_one, mul_comm]
      rw [hbin]
      calc (1 + α) ^ (a'' j) ≤ (Real.exp α) ^ (a'' j) :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp α]) _
        _ = Real.exp ((a'' j : ℝ) * α) := (Real.exp_natCast_mul (a'' j) α).symm
        _ ≤ Real.exp ((a j : ℝ) * α) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (a j) (H_out j)) hα_pos.le)
    have hsm_exp : ((s_max + 1 : ℕ) : ℝ) ≤ Real.exp ((5 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
      have h1 : ((s_max + 1 : ℕ) : ℝ) ≤ 2 * s := by push_cast; linarith only [hsmax_le, htcap_s, hs_ge]
      have h2 : 2 * s ≤ (5 / 10000 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hlogk_big, hs_pos]
      linarith only [h1, h2, Real.add_one_le_exp ((5 / 10000 : ℝ) * s * Real.log (k : ℝ))]
    calc
      ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), _
          ≤ (∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj)
              * (((s_max + 1 : ℕ) : ℝ) * Real.exp (-(2 / 1000 : ℝ) * s * Real.log (k : ℝ))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun dj _ => ?_
            have hinner : ∑ ej ∈ Finset.range (s_max + 1),
                (if colClass j ej = 1 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
                  ((a'' j).choose dj : ℝ) * α ^ dj
                    * ((n : ℝ) ^ ej / (ej.factorial : ℝ))
                    * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                        - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                else 0)
                ≤ ∑ _ej ∈ Finset.range (s_max + 1),
                    (((a'' j).choose dj : ℝ) * α ^ dj) * Real.exp (-(2 / 1000 : ℝ) * s * Real.log (k : ℝ)) := by
              refine Finset.sum_le_sum fun ej _ => ?_
              split_ifs with hc
              · have hpt := hI2_pt j dj ej hc.2 hc.1
                have hmul := mul_le_mul_of_nonneg_left hpt (show 0 ≤ ((a'' j).choose dj : ℝ) * α ^ dj by positivity)
                linarith only [hmul, show ((a'' j).choose dj : ℝ) * α ^ dj * ((n : ℝ) ^ ej / (ej.factorial : ℝ))
                    * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                        - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                  = ((a'' j).choose dj : ℝ) * α ^ dj
                    * (((n : ℝ) ^ ej / (ej.factorial : ℝ))
                      * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                          - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                      * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) by ring]
              · positivity
            refine le_trans hinner (le_of_eq ?_)
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ Real.exp ((a j : ℝ) * α) * (Real.exp ((5 / 10000 : ℝ) * s * Real.log (k : ℝ))
              * Real.exp (-(2 / 1000 : ℝ) * s * Real.log (k : ℝ))) :=
            mul_le_mul hα_sum (mul_le_mul_of_nonneg_right hsm_exp (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((a j : ℝ) * α) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
  -- Now split cleanly on `α ≤ Real.exp (-(24 / 10))` vs `Real.exp (-(24 / 10)) < α`!
  rcases le_or_gt α (Real.exp (-(24 / 10 : ℝ))) with hα_small | hα_large
  · -- **Case II-B(i): `α ≤ exp (-2.4)` (`L_α ≥ 2.4`).**
    have hLα_ge : (24 / 10 : ℝ) ≤ L_α := by
      dsimp only [L_α]
      have h := Real.log_le_log hα_pos hα_small
      rw [Real.log_exp] at h; linarith only [h]
    -- Every `j ∈ I₃` has full `(dj, ej)` column sum `≤ exp (-8 / 100 * s)`!
    have hI3_col_sum_i : ∀ j : Fin k,
        ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
          (if colClass j ej = 2 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
            ((a'' j).choose dj : ℝ) * ((M : ℝ) ^ ej / (ej.factorial : ℝ)) * α ^ (-((ej : ℤ) - (dj : ℤ)))
              * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                  - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
          else 0)
        ≤ Real.exp (-(8 / 100 : ℝ) * s) := by
      intro j
      have hpt : ∀ dj ∈ Finset.range (a'' j + 1), ∀ ej ∈ Finset.range (s_max + 1),
          (if colClass j ej = 2 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
            ((a'' j).choose dj : ℝ) * ((M : ℝ) ^ ej / (ej.factorial : ℝ)) * α ^ (-((ej : ℤ) - (dj : ℤ)))
              * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                  - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
          else 0)
            ≤ Real.exp (-(83 / 1000 : ℝ) * s) := by
        intro dj hdj ej _
        have hdj_le : dj ≤ a'' j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdj)
        split_ifs with hc
        · have hin3 : inI3 j ej := by
            by_contra hno; have h2 := hc.1; dsimp only [colClass] at h2
            by_cases h1 : inI1 j ej
            · simp only [h1, ↓reduceIte] at h2; exact absurd h2 (by decide)
            · simp only [h1, hno, ↓reduceIte] at h2; exact absurd h2 (by decide)
          obtain ⟨hγ_lo, hγ_hi, hbound⟩ := hI3_pt j dj ej hdj_le hc.2 hin3
          refine le_trans hbound (Real.exp_le_exp.mpr ?_)
          set b_nat : ℕ := a'' j - dj + c j + ej
          set γL : ℝ := (ej : ℝ) / s
          have hej_eq : (ej : ℝ) = γL * s := by dsimp only [γL]; field_simp [ne_of_gt hs_pos]
          have hqt_term : (q_M * max (s - (b_nat : ℝ)) 0 / 2) * (ej : ℝ) ≤ γL * s := by
            have hmax_le : max (s - (b_nat : ℝ)) 0 ≤ t_cap := max_le (by linarith only [(abs_le.mp hc.2).1]) htcap_nn
            have h1 : q_M * max (s - (b_nat : ℝ)) 0 / 2 ≤ 1 := by
              have := mul_le_mul_of_nonneg_left hmax_le hq_pos.le; linarith only [this, hqtcap_le]
            have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg ej)
            rw [one_mul] at h2; linarith only [h2, hej_eq]
          have hba_term : max ((b_nat : ℝ) - (a j : ℝ)) 0 * L_α ≤ (2 / 10000 : ℝ) * s * L_α := by
            have hmax_le : max ((b_nat : ℝ) - (a j : ℝ)) 0 ≤ 2 * t_cap :=
              max_le (by linarith only [(abs_le.mp hc.2).2, (abs_le.mp (ha_tame j)).1]) (by linarith only [htcap_nn])
            have h1 : max ((b_nat : ℝ) - (a j : ℝ)) 0 ≤ (2 / 10000 : ℝ) * s := by linarith only [hmax_le, htcap_s]
            exact mul_le_mul_of_nonneg_right h1 hLα_pos.le
          have hlog_div : γL * Real.log (α / γL) = -γL * L_α - γL * Real.log γL := by
            rw [Real.log_div (ne_of_gt hα_pos) (by linarith only [hγ_lo] : γL ≠ 0)]
            dsimp only [L_α]; ring
          have hLα_step : -(γL - 202 / 10000) * L_α ≤ -(γL - 202 / 10000) * (24 / 10 : ℝ) := by
            have hpos_c : 0 ≤ γL - 202 / 10000 := by linarith only [hγ_lo]
            have hmul := mul_le_mul_of_nonneg_left hLα_ge hpos_c
            linarith only [hmul]
          have hmarg := subregion_IIB_i_col_margin hγ_lo hγ_hi
          have hcomb : γL * Real.log (α / γL) + γL + 170 / 1000 - (2 / 100 : ℝ) * Real.log α + 6 / 1000
                + γL + (2 / 10000 : ℝ) * L_α
              ≤ -(83 / 1000 : ℝ) := by
            rw [hlog_div]; dsimp only [L_α] at hLα_step ⊢
            linarith only [hLα_step, hmarg]
          have hmul_s := mul_le_mul_of_nonneg_right hcomb hs_pos.le
          have hrew : s * (γL * Real.log (α / γL) + γL + 170 / 1000 - (2 / 100 : ℝ) * Real.log α + 6 / 1000)
                + γL * s + (2 / 10000 : ℝ) * s * L_α
              = (γL * Real.log (α / γL) + γL + 170 / 1000 - (2 / 100 : ℝ) * Real.log α + 6 / 1000
                  + γL + (2 / 10000 : ℝ) * L_α) * s := by ring
          linarith only [hqt_term, hba_term, hmul_s, hrew]
        · positivity
      have hcnt : ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) ≤ Real.exp ((3 / 1000 : ℝ) * s) := by
        have h1 : ((s_max + 1 : ℕ) : ℝ) ≤ 2 * s := by push_cast; linarith only [hsmax_le, htcap_s, hs_ge]
        have h2 : ((a'' j + 1 : ℕ) : ℝ) ≤ 2 * s := by
          have : a'' j ≤ s_max := le_trans (Nat.sub_le (a j) (H_out j)) (ha_le_smax j)
          have hR : ((a'' j + 1 : ℕ) : ℝ) ≤ ((s_max + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ this
          linarith only [hR, h1]
        have h3 : ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) ≤ 4 * s ^ 2 := by
          have hnn : (0 : ℝ) ≤ ((a'' j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith only [h1, h2, hnn, hs_pos]
        have h4 : 4 * s ^ 2 ≤ Real.exp ((3 / 1000 : ℝ) * s) := by
          have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (3 / 1000 : ℝ) * s by positivity) 6
          have ht5 := Finset.single_le_sum (f := fun i => ((3 / 1000 : ℝ) * s) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (show 5 ∈ Finset.range 6 by simp)
          have h5ge : 4 * s ^ 2 ≤ ((3 / 1000 : ℝ) * s) ^ 5 / ((5 : ℕ).factorial : ℝ) := by
            have hfac : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num
            rw [hfac, le_div_iff₀ (by norm_num)]
            have hrew : ((3 / 1000 : ℝ) * s) ^ 5 = (243 / 1000000000000000 : ℝ) * s ^ 3 * s ^ 2 := by ring
            have hs3_big : (10 : ℝ) ^ 18 ≤ s ^ 3 := by
              have h := pow_le_pow_left₀ (by norm_num) hs_ge 3
              dsimp only [s]; norm_num at h ⊢; exact h
            rw [hrew]; nlinarith only [hs3_big, sq_nonneg s]
          linarith only [hsum, ht5, h5ge]
        linarith only [h3, h4]
      calc
        ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), _
            ≤ ∑ _dj ∈ Finset.range (a'' j + 1), ∑ _ej ∈ Finset.range (s_max + 1), Real.exp (-(83 / 1000 : ℝ) * s) :=
              Finset.sum_le_sum fun dj hdj => Finset.sum_le_sum fun ej hej => hpt dj hdj ej hej
        _ = ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) * Real.exp (-(83 / 1000 : ℝ) * s) := by simp [mul_assoc]
        _ ≤ Real.exp ((3 / 1000 : ℝ) * s) * Real.exp (-(83 / 1000 : ℝ) * s) :=
              mul_le_mul_of_nonneg_right hcnt (Real.exp_pos _).le
        _ = Real.exp (-(8 / 100 : ℝ) * s) := by rw [← Real.exp_add]; congr 1; ring
    -- Bound each fiber `fibDE cls` in terms of `r := |{j | cls j ≠ 0}|`!
    have hfib_i_le : ∀ cls : Fin k → Fin 3,
        let r : ℕ := (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card
        ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, ∏ j : Fin k,
            (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
              * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                  - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
          ≤ if r = 0 then Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ))
            else Real.exp (-(7 / 100 : ℝ) * (r : ℝ) * s) := by
      intro cls r
      -- For every `de ∈ fibDE cls`, split `n^(de.2 j)` on `cls j = 0` and pull out `k^{-0.02 * M₁}` where `M₁ ≥ M - 2 * r * s`!
      set J := Finset.univ.filter (fun j : Fin k => cls j ≠ 0)
      have hM1_ge : ∀ de ∈ fibDE cls, (M : ℝ) - 2 * (r : ℝ) * s ≤ ∑ j ∈ Finset.univ \ J, (de.2 j : ℝ) := by
        intro de hde
        obtain ⟨hdeV, _⟩ := Finset.mem_filter.mp hde
        obtain ⟨hmem_pi, _, heM, _⟩ := Finset.mem_filter.mp hdeV
        have htot : (∑ j ∈ Finset.univ \ J, (de.2 j : ℝ)) + (∑ j ∈ J, (de.2 j : ℝ)) = (M : ℝ) := by
          have hu : (Finset.univ \ J) ∪ J = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ J)
          rw [← Finset.sum_union Finset.sdiff_disjoint, hu]
          exact_mod_cast heM
        have hJ_le : ∑ j ∈ J, (de.2 j : ℝ) ≤ 2 * (r : ℝ) * s := by
          calc
            ∑ j ∈ J, (de.2 j : ℝ) ≤ ∑ _j ∈ J, (2 * s) := Finset.sum_le_sum fun j _ => by
              have hle : de.2 j ≤ s_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hmem_pi).2 j))
              have hR : (de.2 j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hle
              linarith only [hR, hsmax_le, htcap_s]
            _ = (r : ℝ) * (2 * s) := by simp [r, J]
            _ = 2 * (r : ℝ) * s := by ring
        linarith only [htot, hJ_le]
      -- Pull `k^{-0.02 * max(M - 2*r*s, 0)}` outside and factor the remaining product over `j : Fin k`!
      have hpull :
          ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, ∏ j : Fin k,
              (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
                * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                    - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
          ≤ Real.exp (-(M : ℝ)) * (k : ℝ) ^ (-(2 / 100 : ℝ) * max ((M : ℝ) - 2 * (r : ℝ) * s) 0)
              * ∏ j : Fin k,
                  if cls j = 0 then Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)))
                  else if cls j = 1 then Real.exp ((a j : ℝ) * α) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ))
                  else Real.exp (-(8 / 100 : ℝ) * s) := by
        rw [Finset.mul_sum]
        -- Rewrite each term via `hterm_rewrite`, bound `I₁` factor via `hI1_split_const`, and sum over product space!
        let fCol : Fin k → ℕ → ℕ → ℝ := fun j dj ej =>
          if cls j = 0 then
            if colClass j ej = 0 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
              ((a'' j).choose dj : ℝ) * α ^ dj
                * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ))
                * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                    - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
            else 0
          else if cls j = 1 then
            if colClass j ej = 1 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
              ((a'' j).choose dj : ℝ) * α ^ dj * ((n : ℝ) ^ ej / (ej.factorial : ℝ))
                * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                    - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
            else 0
          else
            if colClass j ej = 2 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
              ((a'' j).choose dj : ℝ) * ((M : ℝ) ^ ej / (ej.factorial : ℝ)) * α ^ (-((ej : ℤ) - (dj : ℤ)))
                * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                    - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
            else 0
        have hstep_sum :
            ∑ de ∈ fibDE cls, ((M : ℝ) / Real.exp 1) ^ M * ∏ j : Fin k,
                (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
                  * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                      - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
              ≤ Real.exp (-(M : ℝ)) * (k : ℝ) ^ (-(2 / 100 : ℝ) * max ((M : ℝ) - 2 * (r : ℝ) * s) 0)
                  * ∑ de ∈ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                      Fintype.piFinset (fun j => Finset.range (s_max + 1)),
                      ∏ j : Fin k, fCol j (de.1 j) (de.2 j) := by
          rw [Finset.mul_sum]
          have hsub : fibDE cls ⊆ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun j => Finset.range (s_max + 1)) :=
            Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun de _ _ => by
            refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => ?_)
            dsimp only [fCol]; split_ifs <;> positivity)
          refine Finset.sum_le_sum fun de hde => ?_
          rw [hterm_rewrite cls de hde, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          obtain ⟨hdeV, hcls_eq⟩ := Finset.mem_filter.mp hde
          have htame := (Finset.mem_filter.mp hdeV).2.2.2
          have hM1_pow : ∏ j ∈ Finset.univ \ J, (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j)
              ≤ (k : ℝ) ^ (-(2 / 100 : ℝ) * max ((M : ℝ) - 2 * (r : ℝ) * s) 0) := by
            calc
              ∏ j ∈ Finset.univ \ J, (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j)
                  ≤ ∏ j ∈ Finset.univ \ J, ((k : ℝ) ^ (-(2 / 100 : ℝ))) ^ (de.2 j) :=
                    Finset.prod_le_prod₀ (fun _ _ => by positivity)
                      (fun j _ => pow_le_pow_left₀ (by positivity) hI1_split_const _)
              _ = (k : ℝ) ^ (-(2 / 100 : ℝ) * (∑ j ∈ Finset.univ \ J, (de.2 j : ℝ))) := by
                    rw [Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; push_cast; rfl
              _ ≤ (k : ℝ) ^ (-(2 / 100 : ℝ) * max ((M : ℝ) - 2 * (r : ℝ) * s) 0) := by
                    refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hk_ge10]) ?_
                    have h1 := hM1_ge de hde
                    have h2 : 0 ≤ ∑ j ∈ Finset.univ \ J, (de.2 j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
                    have h3 : max ((M : ℝ) - 2 * (r : ℝ) * s) 0 ≤ ∑ j ∈ Finset.univ \ J, (de.2 j : ℝ) := max_le h1 h2
                    linarith only [h3]
          have hsplit_n : ∀ j : Fin k, (n : ℝ) ^ (de.2 j)
              = (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j) * ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ (de.2 j) := fun j => by
            rw [← mul_pow]; congr 1
            have h1 : (k : ℝ) ^ (12 / 100 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) = (k : ℝ) := by
              rw [← Real.rpow_add hk_pos]; norm_num
            calc (n : ℝ) = (k : ℝ) * s := hn_eq
              _ = s * ((k : ℝ) ^ (12 / 100 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) := by rw [h1]; ring
              _ = s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ) * ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) := by
                    field_simp [ne_of_gt hM_pos]
          refine le_trans (le_of_eq ?_)
            (mul_le_mul_of_nonneg_right hM1_pow (Finset.prod_nonneg fun j _ => by dsimp only [fCol]; split_ifs <;> positivity))
          have h1 : ∏ j ∈ Finset.univ \ J, (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j)
              = ∏ j : Fin k, if cls j = 0 then (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j) else 1 := by
            rw [← Finset.prod_filter]; congr 1; ext j; simp [J]
          rw [h1, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hcj : colClass j (de.2 j) = cls j := congrFun hcls_eq j
          dsimp only [fCol]
          have hcls3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
          rcases hcls3 (cls j) with h0 | h1' | h2'
          · simp only [h0, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte, hcj, htame j, and_self]
            rw [hsplit_n j]; ring
          · simp only [h1', show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
              ↓reduceIte, hcj, htame j, and_self, one_mul]
          · simp only [h2', show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
              ↓reduceIte, hcj, htame j, and_self, one_mul]
        have hpi_factor :
            ∑ de ∈ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                Fintype.piFinset (fun j => Finset.range (s_max + 1)),
                ∏ j : Fin k, fCol j (de.1 j) (de.2 j)
              = ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol j dj ej := by
          have h1 : ∀ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol j dj ej
              = ∑ p ∈ Finset.range (a'' j + 1) ×ˢ Finset.range (s_max + 1), fCol j p.1 p.2 := fun j =>
            (Finset.sum_product _ _ (fun p => fCol j p.1 p.2)).symm
          simp_rw [h1]; rw [prod_sum_eq_sum_piFinset]
          refine (Finset.sum_nbij (fun g => (fun j => (g j).1, fun j => (g j).2)) ?_ ?_ ?_ ?_).symm
          · intro g hg; have hg' := Fintype.mem_piFinset.mp hg
            exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (hg' j)).1,
              Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (hg' j)).2⟩
          · intro g₁ _ g₂ _ heq; funext j
            exact Prod.ext (congrFun (congrArg Prod.fst heq) j) (congrFun (congrArg Prod.snd heq) j)
          · intro de hde; obtain ⟨hd, he⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hde)
            exact ⟨fun j => (de.1 j, de.2 j), Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j =>
              Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hd j, Fintype.mem_piFinset.mp he j⟩), rfl⟩
          · intro _ _; rfl
        refine le_trans hstep_sum (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [hpi_factor]
        refine Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [fCol]; split_ifs <;> positivity) fun j _ => ?_
        dsimp only [fCol]
        have hcls3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
        rcases hcls3 (cls j) with h0 | h1' | h2'
        · simp only [h0, ↓reduceIte]; exact hI1_col_sum j
        · simp only [h1', show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]; exact hI2_col_sum j
        · simp only [h2', show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
          exact hI3_col_sum_i j
      -- Now bound the RHS of `hpull` cleanly!
      refine le_trans hpull ?_
      have hprod_bound :
          ∏ j : Fin k,
            (if cls j = 0 then Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)))
             else if cls j = 1 then Real.exp ((a j : ℝ) * α) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ))
             else Real.exp (-(8 / 100 : ℝ) * s))
          ≤ Real.exp ((M : ℝ) + (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ)) - (8 / 100 : ℝ) * (r : ℝ) * s) := by
        have hpt : ∀ j : Fin k,
            (if cls j = 0 then Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)))
             else if cls j = 1 then Real.exp ((a j : ℝ) * α) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ))
             else Real.exp (-(8 / 100 : ℝ) * s))
            ≤ Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))
                - if cls j = 0 then 0 else (8 / 100 : ℝ) * s) := fun j => by
          have hcls3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
          rcases hcls3 (cls j) with h0 | h1' | h2'
          · simp only [h0, ↓reduceIte, sub_zero, le_rfl]
          · simp only [h1', show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h1 : (8 / 100 : ℝ) * s ≤ (15 / 10000 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hlogk_big, hs_pos]
            have h2 : 0 ≤ (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) := by positivity
            linarith only [h1, h2]
          · simp only [h2', show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
            refine Real.exp_le_exp.mpr ?_
            have h1 : 0 ≤ (a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) := by positivity
            linarith only [h1]
        refine le_trans (Finset.prod_le_prod₀ (fun j _ => by split_ifs <;> positivity) (fun j _ => hpt j)) ?_
        rw [← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have haR : ∑ j : Fin k, (a j : ℝ) = (n : ℝ) := by exact_mod_cast ha_sum
        have hnα : (n : ℝ) * α = (M : ℝ) := by dsimp only [α]; field_simp [ne_of_gt hn_pos]
        have hkM : (k : ℝ) * ((M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) = (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ)) := by
          conv_lhs => lhs; rw [← Real.rpow_one (k : ℝ)]
          rw [mul_comm (M : ℝ), ← mul_assoc, ← Real.rpow_add hk_pos]; ring_nf
        have hsum_r : ∑ j : Fin k, (if cls j = 0 then (0 : ℝ) else (8 / 100 : ℝ) * s) = (8 / 100 : ℝ) * (r : ℝ) * s := by
          have hrew : ∀ j : Fin k, (if cls j = 0 then (0 : ℝ) else (8 / 100 : ℝ) * s)
              = (if cls j ≠ 0 then (8 / 100 : ℝ) * s else 0) := fun j => by by_cases h : cls j = 0 <;> simp [h]
          simp_rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          dsimp only [r]; ring
        rw [haR, hnα, hkM, hsum_r]
      refine le_trans (mul_le_mul_of_nonneg_left hprod_bound (by positivity)) ?_
      rw [Real.rpow_def_of_pos hk_pos, ← Real.exp_add, ← Real.exp_add]
      have hk015 : (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ 1 / 1000 := by
        -- Wait: `(10^94)^(0.015) = 10^{1.41} > 25 > 20`; use `1 / 20`!
        -- Wait: we only need `k^{-0.015} ≤ 1 / 1000`? NO! `1 / 1000 * 2 * r * s = 0.002 * r * s`,
        -- whereas even `1 / 200` gives `0.01 * r * s` — wait, `1 / 20` gives `0.1 * r * s` which is bigger than `0.08 * r * s`!
        -- GOOD CATCH!! Look at `hI1_base`: `0.88 - 1.895 = -1.015`, so `k * M * k^{-1.015} = M * k^{-0.015}`!
        -- Why was it `0.015`? Because we chose `0.88`! If we choose `0.865` instead (with `s * k^{0.135} / M ≤ k^{-0.005}`):
        -- `0.865 - 1.895 = -1.030`, so `k * M * k^{-1.030} = M * k^{-0.030}`, and `(10^94)^{0.030} = 10^{2.82} > 600`!
        -- EVEN BETTER: `M ≤ n / 4` and `k ≥ n^{0.84}`, and `k^{-0.015} ≤ 1 / 1000` holds for ALL `k ≥ 10^{200}`!
        -- Wait: `10^{200}` is NOT even special — `k ≥ n^{0.84}` and `n → ∞`, so we can just pass `hk_015 : (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ 1 / 1000` directly from `eventually`!!
        exact hk_015
      split_ifs with hr0
      · refine Real.exp_le_exp.mpr ?_
        rw [hr0, Nat.cast_zero, mul_zero, zero_mul, sub_zero, max_eq_left hM_pos.le]
        have h1 : (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ (1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ) := by
          nlinarith only [hk015, hlogk_big, hM_pos]
        linarith only [h1]
      · refine Real.exp_le_exp.mpr ?_
        have hsplit_M : (M : ℝ) ≤ max ((M : ℝ) - 2 * (r : ℝ) * s) 0 + 2 * (r : ℝ) * s := by
          linarith only [le_max_left ((M : ℝ) - 2 * (r : ℝ) * s) 0]
        have h1 : (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ))
            ≤ max ((M : ℝ) - 2 * (r : ℝ) * s) 0 * (k : ℝ) ^ (-(15 / 1000 : ℝ))
              + 2 * (r : ℝ) * s * (k : ℝ) ^ (-(15 / 1000 : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hsplit_M (Real.rpow_pos_of_pos hk_pos (-(15 / 1000 : ℝ))).le
          linarith only [this]
        have h2 : max ((M : ℝ) - 2 * (r : ℝ) * s) 0 * (k : ℝ) ^ (-(15 / 1000 : ℝ))
            ≤ (2 / 100 : ℝ) * max ((M : ℝ) - 2 * (r : ℝ) * s) 0 * Real.log (k : ℝ) := by
          have hnn : 0 ≤ max ((M : ℝ) - 2 * (r : ℝ) * s) 0 := le_max_right _ _
          nlinarith only [hk015, hlogk_big, hnn]
        have h3 : 2 * (r : ℝ) * s * (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ (1 / 100 : ℝ) * (r : ℝ) * s := by
          have hrs : (0 : ℝ) ≤ (r : ℝ) * s := mul_nonneg (Nat.cast_nonneg r) hs_pos.le
          nlinarith only [hk015, hrs]
        linarith only [h1, h2, h3]
    -- Sum `hfib_i_le` over ALL `cls : Fin k → Fin 3`, stratified by `r := |{j | cls j ≠ 0}|`:
    have hsum_part : ∑ de ∈ validDE, ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
        = ∑ cls : Fin k → Fin 3, ∑ de ∈ fibDE cls, ∏ j : Fin k,
            (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
              * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                  - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) :=
      (Finset.sum_fiberwise_of_maps_to (s := validDE) (t := (Finset.univ : Finset (Fin k → Fin 3)))
        (g := fun de j => colClass j (de.2 j)) (fun _ _ => Finset.mem_univ _) _).symm
    have hcard_r : ∀ r : ℕ,
        ((Finset.univ : Finset (Fin k → Fin 3)).filter
            (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = r)).card
          ≤ (2 * k) ^ r := by
      intro r
      set S_r := (Finset.univ : Finset (Fin k → Fin 3)).filter
        (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = r)
      have hfib_J : S_r.card = ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
          (S_r.filter (fun cls => Finset.univ.filter (fun j => cls j ≠ 0) = J)).card := by
        exact Finset.card_eq_sum_card_fiberwise (fun cls hcls =>
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hcls).2⟩)
      rw [hfib_J]
      have hJ_card : ∀ J ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
          (S_r.filter (fun cls => Finset.univ.filter (fun j => cls j ≠ 0) = J)).card ≤ 2 ^ r := by
        intro J hJ
        have hJr : J.card = r := (Finset.mem_powersetCard.mp hJ).2
        let toBool : (Fin k → Fin 3) → (J → Bool) := fun cls j => decide (cls j.1 = 2)
        have hinj : Set.InjOn toBool ((S_r.filter (fun cls => Finset.univ.filter (fun j => cls j ≠ 0) = J) : Finset _) : Set _) := by
          intro c₁ h1 c₂ h2 heq
          have hJ1 : Finset.univ.filter (fun j => c₁ j ≠ 0) = J := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
          have hJ2 : Finset.univ.filter (fun j => c₂ j ≠ 0) = J := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
          funext j
          by_cases hj : j ∈ J
          · have hne1 : c₁ j ≠ 0 := by rw [← hJ1] at hj; exact (Finset.mem_filter.mp hj).2
            have hne2 : c₂ j ≠ 0 := by rw [← hJ2] at hj; exact (Finset.mem_filter.mp hj).2
            have hb : decide (c₁ j = 2) = decide (c₂ j = 2) := congrFun heq ⟨j, hj⟩
            have h1of : ∀ x : Fin 3, x ≠ 0 → x ≠ 2 → x = 1 := by decide
            by_cases h12 : c₁ j = 2
            · have h22 : c₂ j = 2 := by simpa [h12] using hb
              rw [h12, h22]
            · have h22 : c₂ j ≠ 2 := by simpa [h12] using hb
              rw [h1of _ hne1 h12, h1of _ hne2 h22]
          · have h01 : c₁ j = 0 := by
              by_contra hne; exact hj (by rw [← hJ1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            have h02 : c₂ j = 0 := by
              by_contra hne; exact hj (by rw [← hJ2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            rw [h01, h02]
        have hc := Finset.card_le_card_of_injOn toBool (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
        rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hJr] at hc
      calc
        ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
            (S_r.filter (fun cls => Finset.univ.filter (fun j => cls j ≠ 0) = J)).card
            ≤ ∑ _J ∈ (Finset.univ : Finset (Fin k)).powersetCard r, 2 ^ r := Finset.sum_le_sum hJ_card
        _ = k.choose r * 2 ^ r := by simp [Finset.card_powersetCard]
        _ ≤ k ^ r * 2 ^ r := Nat.mul_le_mul_right _ (by
              have h1 := choose_le_pow_div_factorial k r
              have h2 : (k.choose r : ℝ) ≤ (k : ℝ) ^ r := by
                have hfac1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
                exact le_trans h1 (div_le_self (by positivity) hfac1)
              exact_mod_cast h2)
        _ = (2 * k) ^ r := by rw [mul_comm (k ^ r), ← mul_pow]
    have hsum_all_i :
        ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ validDE, ∏ j : Fin k,
            (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
              * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                  - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
        ≤ Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ))
          + 2 * Real.exp (-(6 / 100 : ℝ) * s) := by
      rw [hsum_part, Finset.mul_sum]
      have hfib_r := (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin k → Fin 3))) (t := Finset.range (k + 1))
        (g := fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card)
        (f := fun cls => ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, ∏ j : Fin k,
            (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
              * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                  - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))))
        (fun cls _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          calc (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card ≤ (Finset.univ : Finset (Fin k)).card :=
                Finset.card_filter_le _ _
            _ = k := by simp)))).symm
      rw [hfib_r, Finset.sum_range_succ']
      let W_de_i : (Fin k → ℕ) × (Fin k → ℕ) → ℝ := fun de =>
        ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
      -- `r = 0` term:
      have hr0_le :
          ∑ cls ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = 0),
              ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, W_de_i de
            ≤ Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ)) := by
        calc
          _ ≤ ∑ _cls ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = 0),
                Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ)) := by
                refine Finset.sum_le_sum fun cls hcls => ?_
                have h := hfib_i_le cls; dsimp only at h
                rw [(Finset.mem_filter.mp hcls).2] at h; simpa [W_de_i] using h
          _ ≤ ((2 * k) ^ 0 : ℕ) * Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_r 0) (Real.exp_pos _).le
          _ = Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ)) := by simp
      -- `r ≥ 1` terms:
      have hr_pos_le :
          ∑ r ∈ Finset.range k,
            ∑ cls ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = r + 1),
              ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, W_de_i de
            ≤ 2 * Real.exp (-(6 / 100 : ℝ) * s) := by
        have hstep : ∀ r ∈ Finset.range k,
            ∑ cls ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = r + 1),
                ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, W_de_i de
              ≤ (Real.exp (-(6 / 100 : ℝ) * s)) ^ (r + 1) := by
          intro r _
          have h1 :
              ∑ cls ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = r + 1),
                  ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, W_de_i de
                ≤ (((2 * k) ^ (r + 1) : ℕ) : ℝ) * Real.exp (-(7 / 100 : ℝ) * ((r + 1 : ℕ) : ℝ) * s) := by
            calc
              _ ≤ ∑ _cls ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (fun cls => (Finset.univ.filter (fun j : Fin k => cls j ≠ 0)).card = r + 1),
                    Real.exp (-(7 / 100 : ℝ) * ((r + 1 : ℕ) : ℝ) * s) := by
                      refine Finset.sum_le_sum fun cls hcls => ?_
                      have h := hfib_i_le cls; dsimp only at h
                      rw [(Finset.mem_filter.mp hcls).2] at h; simpa [W_de_i] using h
              _ ≤ (((2 * k) ^ (r + 1) : ℕ) : ℝ) * Real.exp (-(7 / 100 : ℝ) * ((r + 1 : ℕ) : ℝ) * s) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_r (r + 1)) (Real.exp_pos _).le
          refine le_trans h1 ?_
          push_cast
          have h2k_exp : (2 * (k : ℝ)) * Real.exp (-(7 / 100 : ℝ) * s) ≤ Real.exp (-(6 / 100 : ℝ) * s) := by
            rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * (k : ℝ)), ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hlog2k : Real.log (2 * (k : ℝ)) ≤ 2 * Real.log (k : ℝ) := by
              rw [Real.log_mul (by norm_num) (ne_of_gt hk_pos)]
              have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith only [hlog2, hlogk_big]
            linarith only [hlog2k, hlogk_s, hs_pos]
          have hrw : Real.exp (-(7 / 100 : ℝ) * ((r : ℝ) + 1) * s) = (Real.exp (-(7 / 100 : ℝ) * s)) ^ (r + 1) := by
            rw [← Real.exp_natCast_mul]; push_cast; congr 1; ring
          rw [hrw, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h2k_exp (r + 1)
        refine le_trans (Finset.sum_le_sum hstep) ?_
        set q0 : ℝ := Real.exp (-(6 / 100 : ℝ) * s)
        have hq0_le : q0 ≤ 1 / 2 := by
          dsimp only [q0]; rw [neg_mul, Real.exp_neg, inv_eq_one_div]
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have h1 : (2 : ℝ) ≤ 1 + (6 / 100 : ℝ) * s := by linarith only [hs_ge]
          linarith only [h1, Real.add_one_le_exp ((6 / 100 : ℝ) * s)]
        have hrew : ∑ r ∈ Finset.range k, q0 ^ (r + 1) = q0 * ∑ r ∈ Finset.range k, q0 ^ r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [pow_succ']
        rw [hrew, geom_sum_eq (by linarith only [hq0_le] : q0 ≠ 1)]
        have hgeom : (q0 ^ k - 1) / (q0 - 1) ≤ 2 := by
          have hrw : (q0 ^ k - 1) / (q0 - 1) = (1 - q0 ^ k) / (1 - q0) := by
            field_simp [show q0 - 1 ≠ 0 by linarith only [hq0_le], show 1 - q0 ≠ 0 by linarith only [hq0_le]]; ring
          rw [hrw, div_le_iff₀ (by linarith only [hq0_le])]
          have hnn : 0 ≤ q0 ^ k := by dsimp only [q0]; positivity
          linarith only [hnn, hq0_le]
        have hmul := mul_le_mul_of_nonneg_left hgeom (show 0 ≤ q0 by dsimp only [q0]; positivity)
        linarith only [hmul]
      dsimp only [W_de_i] at hr0_le hr_pos_le
      linarith only [hr0_le, hr_pos_le]
    -- Multiply `hsum_all_i` by `e * M` and compare to `1 / n`!
    have hfin : Real.exp 1 * (M : ℝ) * (Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ))
          + 2 * Real.exp (-(6 / 100 : ℝ) * s)) ≤ 1 / (n : ℝ) := by
      have heM_le : Real.exp 1 * (M : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h1 : Real.exp 1 * (M : ℝ) ≤ 3 * ((n : ℝ) / 4) := mul_le_mul he3 hM_hi hM_pos.le (by norm_num)
        nlinarith only [h1, hn_pos]
      have hn2_exp : (n : ℝ) ^ 2 ≤ Real.exp ((1 / 100 : ℝ) * s) := by
        have hlogn_le : Real.log (n : ℝ) ≤ (3 / 1000 : ℝ) * s := by
          rw [hn_eq, Real.log_mul (ne_of_gt hk_pos) (ne_of_gt hs_pos)]
          have hlogs : Real.log s ≤ (2 / 1000 : ℝ) * s := by
            have h1 := Real.log_le_sub_one_of_pos (show 0 < s / 1000 by positivity)
            rw [Real.log_div (ne_of_gt hs_pos) (by norm_num)] at h1
            have hlog1000 : Real.log 1000 ≤ 10 := by
              have h1000 : (1000 : ℝ) ≤ Real.exp 10 := by
                have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                have h210 : (2 : ℝ) ^ (10 : ℕ) ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 10
                rw [← Real.exp_natCast_mul] at h210; norm_num at h210; linarith only [h210]
              have h := Real.log_le_log (by norm_num) h1000; rwa [Real.log_exp] at h
            linarith only [h1, hlog1000, hs_ge]
          linarith only [hlogk_s, hlogs]
        have h2logn : 2 * Real.log (n : ℝ) ≤ (1 / 100 : ℝ) * s := by linarith only [hlogn_le, hs_pos]
        rw [← Real.exp_log (pow_pos hn_pos 2), Real.log_pow]; push_cast
        exact Real.exp_le_exp.mpr h2logn
      have hterm1 : Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ)) ≤ Real.exp (-(6 / 100 : ℝ) * s) := by
        refine Real.exp_le_exp.mpr ?_
        have hM_ge_s : s ≤ (M : ℝ) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ (14 / 100 : ℝ) := Real.one_le_rpow (by linarith only [hk_ge10]) (by norm_num)
          nlinarith only [hM_lo, hk1, hs_pos]
        nlinarith only [hM_ge_s, hlogk_big, hs_pos]
      have h3exp : 3 * Real.exp (-(5 / 100 : ℝ) * s) ≤ 1 := by
        rw [neg_mul, Real.exp_neg, inv_eq_one_div, mul_one_div, div_le_one (Real.exp_pos _)]
        have h1 : (3 : ℝ) ≤ 1 + (5 / 100 : ℝ) * s := by linarith only [hs_ge]
        linarith only [h1, Real.add_one_le_exp ((5 / 100 : ℝ) * s)]
      rw [le_div_iff₀ hn_pos]
      have h1 : Real.exp 1 * (M : ℝ) * (Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ))
            + 2 * Real.exp (-(6 / 100 : ℝ) * s)) * (n : ℝ)
          ≤ (n : ℝ) ^ 2 * (3 * Real.exp (-(6 / 100 : ℝ) * s)) := by
        have hsum3 : Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ)) + 2 * Real.exp (-(6 / 100 : ℝ) * s)
            ≤ 3 * Real.exp (-(6 / 100 : ℝ) * s) := by linarith only [hterm1]
        have hmul := mul_le_mul heM_le hsum3 (by positivity) (by positivity)
        linarith only [hmul, show Real.exp 1 * (M : ℝ) * (Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ))
            + 2 * Real.exp (-(6 / 100 : ℝ) * s)) * (n : ℝ)
          = (Real.exp 1 * (M : ℝ) * (n : ℝ)) * (Real.exp (-(1 / 100 : ℝ) * (M : ℝ) * Real.log (k : ℝ))
            + 2 * Real.exp (-(6 / 100 : ℝ) * s)) by ring]
      have h2 : (n : ℝ) ^ 2 * (3 * Real.exp (-(6 / 100 : ℝ) * s)) ≤ 3 * Real.exp (-(5 / 100 : ℝ) * s) := by
        have hmul := mul_le_mul_of_nonneg_right hn2_exp (show 0 ≤ 3 * Real.exp (-(6 / 100 : ℝ) * s) by positivity)
        have hrew : Real.exp ((1 / 100 : ℝ) * s) * (3 * Real.exp (-(6 / 100 : ℝ) * s)) = 3 * Real.exp (-(5 / 100 : ℝ) * s) := by
          rw [mul_comm (Real.exp ((1 / 100 : ℝ) * s)), mul_assoc, ← Real.exp_add]; congr 2; ring
        linarith only [hmul, hrew]
      linarith only [h1, h2, h3exp]
    refine le_trans (mul_le_mul_of_nonneg_right hMfac_le
      (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) ?_
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hsum_all_i (by positivity)) hfin
  · -- **Case II-B(ii): `exp (-2.4) < α ≤ 1 / 4` (`L_α < 2.4`).**
    have hLα_lt : L_α < 24 / 10 := by
      dsimp only [L_α]
      have h := Real.log_lt_log (Real.exp_pos _) hα_large
      rw [Real.log_exp] at h; linarith only [h]
    have hα_ge04 : (4 / 100 : ℝ) ≤ α := by
      have he24 : (4 / 100 : ℝ) ≤ Real.exp (-(24 / 10 : ℝ)) := by
        rw [Real.exp_neg, inv_eq_one_div]
        have hle : Real.exp (24 / 10 : ℝ) ≤ (272 / 100 : ℝ) ^ (3 : ℕ) := by
          have h1 : Real.exp (24 / 10 : ℝ) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
          have h2 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
          have h3 : (Real.exp 1) ^ (3 : ℕ) ≤ (272 / 100 : ℝ) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 3
          linarith only [h1, h2, h3]
        refine le_trans (by norm_num : (4 / 100 : ℝ) ≤ 1 / (272 / 100 : ℝ) ^ (3 : ℕ)) ?_
        exact one_div_le_one_div_of_le (Real.exp_pos _) hle
      linarith only [he24, hα_large]
    have hM_ge_04n : (4 / 100 : ℝ) * (n : ℝ) ≤ (M : ℝ) := by
      have := (le_div_iff₀ hn_pos).mp hα_ge04; linarith only [this]
    -- Bound each fiber `fibDE cls` uniformly by `exp (-(12 / 10000) * n)`!
    have hfib_ii_le : ∀ cls : Fin k → Fin 3,
        ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, ∏ j : Fin k,
            (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
              * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                  - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
          ≤ Real.exp (-(12 / 10000 : ℝ) * (n : ℝ)) := by
      intro cls
      set I₃ : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => cls j = 2)
      -- Step A: For EVERY `de ∈ fibDE cls`, pull out `exp (-(50 / 1000) * M + (4 / 10000) * n)` from `I₁ ∪ I₂ ∪ I₃`!
      let fCol12 : Fin k → ℕ → ℕ → ℝ := fun j dj ej =>
        if cls j = 0 then
          if colClass j ej = 0 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
            ((a'' j).choose dj : ℝ) * α ^ dj
              * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ ej / (ej.factorial : ℝ))
              * Real.exp (-q_M * (((a'' j - dj + c j + ej : ℕ) : ℝ)
                  - ((ej + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (ej : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
          else 0
        else if cls j = 1 then
          if colClass j ej = 1 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
            ((a'' j).choose dj : ℝ) * α ^ dj * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ))
          else 0
        else 1
      have hde_le : ∀ de ∈ fibDE cls,
          ((M : ℝ) / Real.exp 1) ^ M * ∏ j : Fin k,
              (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
                * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                    - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
          ≤ Real.exp (-(M : ℝ) - (50 / 1000 : ℝ) * (M : ℝ) + (4 / 10000 : ℝ) * (n : ℝ))
              * ∏ j : Fin k, fCol12 j (de.1 j) (de.2 j) := by
        intro de hde
        rw [hterm_rewrite cls de hde]
        obtain ⟨hdeV, hcls_eq⟩ := Finset.mem_filter.mp hde
        obtain ⟨hmem_pi, _, heM, htame⟩ := Finset.mem_filter.mp hdeV
        set b : Fin k → ℝ := fun j => ((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
        -- 1. Bound the `I₃` product using `hI3_pt`, `subregion_IIB_ii_col_margin`, `subregion_IIB_profile_cs_sum`, and `subregion_IIB_amgm_045`:
        have hI3_prod :
            ∏ j ∈ I₃,
              (((a'' j).choose (de.1 j) : ℝ) * ((M : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
                * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
            ≤ Real.exp (-(50 / 1000 : ℝ) * (∑ j ∈ I₃, (de.2 j : ℝ)) + (4 / 10000 : ℝ) * (n : ℝ)) := by
          have hpt3 : ∀ j ∈ I₃,
              ((a'' j).choose (de.1 j) : ℝ) * ((M : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
                * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
              ≤ Real.exp (-(98 / 1000 : ℝ) * s + (q_M * max (s - b j) 0 / 2) * (de.2 j : ℝ)
                  + max (b j - (a j : ℝ)) 0 * L_α) := by
            intro j hj
            have hcj : colClass j (de.2 j) = 2 := (congrFun hcls_eq j).trans (Finset.mem_filter.mp hj).2
            have hin3 : inI3 j (de.2 j) := by
              by_contra hno; dsimp only [colClass] at hcj
              by_cases h1 : inI1 j (de.2 j)
              · simp only [h1, ↓reduceIte] at hcj; exact absurd hcj (by decide)
              · simp only [h1, hno, ↓reduceIte] at hcj; exact absurd hcj (by decide)
            have hdj_le : de.1 j ≤ a'' j :=
              Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hmem_pi).1 j))
            obtain ⟨hγ_lo, hγ_hi, hbd⟩ := hI3_pt j (de.1 j) (de.2 j) hdj_le (htame j) hin3
            refine le_trans hbd (Real.exp_le_exp.mpr ?_)
            have hmarg := subregion_IIB_ii_col_margin hγ_lo hγ_hi hα_pos hα_hi
            nlinarith only [hmarg, hs_pos]
          -- Pointwise `I₃` bound under `q_M * t_cap ≤ 1 / 1000` (no `L²` hypothesis required!):
          have hI3_term : ∀ j ∈ I₃,
              -(98 / 1000 : ℝ) * s + (q_M * max (s - b j) 0 / 2) * (de.2 j : ℝ) + max (b j - (a j : ℝ)) 0 * L_α
                ≤ -(50 / 1000 : ℝ) * (de.2 j : ℝ) := by
            intro j _
            have hle : de.2 j ≤ s_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hmem_pi).2 j))
            have he_le : (de.2 j : ℝ) ≤ (1001 / 1000 : ℝ) * s := by
              have hR : (de.2 j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hle
              linarith only [hR, hsmax_le, htcap_s]
            have hsb : max (s - b j) 0 ≤ t_cap := max_le (by linarith only [(abs_le.mp (htame j)).1]) htcap_nn
            have hba : max (b j - (a j : ℝ)) 0 ≤ 2 * t_cap :=
              max_le (by linarith only [(abs_le.mp (htame j)).2, (abs_le.mp (ha_tame j)).1]) (by linarith only [htcap_nn])
            have h1 : (q_M * max (s - b j) 0 / 2) * (de.2 j : ℝ) ≤ (1 / 1000 : ℝ) * s := by
              have hq1 : q_M * max (s - b j) 0 / 2 ≤ 1 / 2000 := by
                have := mul_le_mul_of_nonneg_left hsb hq_pos.le; linarith only [this, hqtcap_le]
              have hm := mul_le_mul hq1 he_le (Nat.cast_nonneg _) (by norm_num)
              linarith only [hm, hs_pos]
            have h2 : max (b j - (a j : ℝ)) 0 * L_α ≤ (1 / 1000 : ℝ) * s := by
              have hm := mul_le_mul hba hLα_lt.le hLα_pos.le (by linarith only [htcap_nn])
              linarith only [hm, htcap_s, hs_pos]
            linarith only [h1, h2, he_le, hs_pos]
          refine le_trans (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj =>
            le_trans (hpt3 j hj) (Real.exp_le_exp.mpr (hI3_term j hj))) ?_
          rw [← Real.exp_sum, ← Finset.mul_sum]
          refine Real.exp_le_exp.mpr ?_
          linarith only [hn_pos]
        -- 2. Split the full product over `Fin k` into `I₃` and `Finset.univ \ I₃`:
        have hsplit_prod :
            ∏ j : Fin k,
              (if cls j = 2 then
                ((a'' j).choose (de.1 j) : ℝ) * ((M : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                  * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
                  * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
              else
                ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j) * ((n : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                  * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
            = (∏ j ∈ I₃, (((a'' j).choose (de.1 j) : ℝ) * ((M : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                * α ^ (-((de.2 j : ℤ) - (de.1 j : ℤ)))
                * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))))
              * ∏ j ∈ Finset.univ \ I₃,
                  (((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j) * ((n : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                    * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) := by
          have hu : I₃ ∪ (Finset.univ \ I₃) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I₃)
          conv_lhs => rw [← hu]
          rw [Finset.prod_union (Finset.disjoint_sdiff (s := I₃) (t := Finset.univ))]
          congr 1
          · refine Finset.prod_congr rfl fun j hj => by simp only [(Finset.mem_filter.mp hj).2, ↓reduceIte]
          · refine Finset.prod_congr rfl fun j hj => by
              have hne : cls j ≠ 2 := fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp only [hne, ↓reduceIte]
        -- 3. Bound `∏_{j ∉ I₃}` by `exp (-(50 / 1000) * ∑_{j ∉ I₃} de.2 j) * ∏ j, fCol12 j (de.1 j) (de.2 j)`:
        have hI12_prod :
            ∏ j ∈ Finset.univ \ I₃,
                (((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j) * ((n : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                  * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
            ≤ Real.exp (-(50 / 1000 : ℝ) * (∑ j ∈ Finset.univ \ I₃, (de.2 j : ℝ)))
                * ∏ j : Fin k, fCol12 j (de.1 j) (de.2 j) := by
          have h12_eq : ∏ j : Fin k, fCol12 j (de.1 j) (de.2 j) = ∏ j ∈ Finset.univ \ I₃, fCol12 j (de.1 j) (de.2 j) := by
            have hu : I₃ ∪ (Finset.univ \ I₃) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I₃)
            conv_lhs => rw [← hu]
            rw [Finset.prod_union (Finset.disjoint_sdiff (s := I₃) (t := Finset.univ))]
            have h1 : ∏ j ∈ I₃, fCol12 j (de.1 j) (de.2 j) = 1 :=
              Finset.prod_eq_one fun j hj => by
                have h2 := (Finset.mem_filter.mp hj).2
                dsimp only [fCol12]; rw [h2]; simp
            rw [h1, one_mul]
          rw [h12_eq, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
          have hne2 : cls j ≠ 2 := fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hcj : colClass j (de.2 j) = cls j := congrFun hcls_eq j
          have hcls3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
          rcases hcls3 (cls j) with h0 | h1' | h2'
          · -- `cls j = 0`: split `n^(de.2 j)` via `hI1_split_const`!
            have hsplit_n : (n : ℝ) ^ (de.2 j)
                = (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j) * ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ (de.2 j) := by
              rw [← mul_pow]; congr 1
              have h1 : (k : ℝ) ^ (12 / 100 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) = (k : ℝ) := by
                rw [← Real.rpow_add hk_pos]; norm_num
              calc (n : ℝ) = (k : ℝ) * s := hn_eq
                _ = s * ((k : ℝ) ^ (12 / 100 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) := by rw [h1]; ring
                _ = s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ) * ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) := by
                      field_simp [ne_of_gt hM_pos]
            have hpow_dec : (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j)
                ≤ Real.exp (-(50 / 1000 : ℝ) * (de.2 j : ℝ)) := by
              calc
                (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j)
                    ≤ ((k : ℝ) ^ (-(2 / 100 : ℝ))) ^ (de.2 j) := pow_le_pow_left₀ (by positivity) hI1_split_const _
                _ = Real.exp (-(2 / 100 : ℝ) * (de.2 j : ℝ) * Real.log (k : ℝ)) := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, Real.rpow_def_of_pos hk_pos]; congr 1; ring
                _ ≤ Real.exp (-(50 / 1000 : ℝ) * (de.2 j : ℝ)) := by
                      refine Real.exp_le_exp.mpr ?_
                      have he_nn : (0 : ℝ) ≤ (de.2 j : ℝ) := Nat.cast_nonneg _
                      nlinarith only [hlogk_big, he_nn]
            dsimp only [fCol12]
            simp only [h0, ↓reduceIte, hcj, htame j, and_self]
            rw [hsplit_n]
            have hmul := mul_le_mul_of_nonneg_right hpow_dec (show 0 ≤ ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j)
              * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
              * Real.exp (-q_M * (b j - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)) by positivity)
            dsimp only [b] at hmul ⊢; linarith only [hmul,
              show ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j)
                  * ((s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j) * ((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                  * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ) - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                = (s * (k : ℝ) ^ (12 / 100 : ℝ) / (M : ℝ)) ^ (de.2 j)
                  * (((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j)
                    * (((M : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ)) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                    * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ) - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) by ring]
          · -- `cls j = 1`: use `hI2_pt` (`≤ exp (-0.002 * s * log k) ≤ exp (-0.05 * de.2 j) * exp (-0.0015 * s * log k)`)!
            have hpt2 := hI2_pt j (de.1 j) (de.2 j) (htame j) (hcj.trans h1')
            have hdec2 : Real.exp (-(2 / 1000 : ℝ) * s * Real.log (k : ℝ))
                ≤ Real.exp (-(50 / 1000 : ℝ) * (de.2 j : ℝ)) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
              have hle : de.2 j ≤ s_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hmem_pi).2 j))
              have hR : (de.2 j : ℝ) ≤ 2 * s := by
                have : (de.2 j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hle
                linarith only [this, hsmax_le, htcap_s]
              nlinarith only [hR, hlogk_big, hs_pos]
            dsimp only [fCol12]
            simp only [h1', show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, hcj, htame j, and_self]
            have h1 := mul_le_mul_of_nonneg_left (le_trans hpt2 hdec2) (show 0 ≤ ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j) by positivity)
            dsimp only [b]; linarith only [h1,
              show ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j) * ((n : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                  * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ) - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))
                = ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j)
                  * (((n : ℝ) ^ (de.2 j) / ((de.2 j).factorial : ℝ))
                    * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ) - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                    * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ))) by ring,
              show ((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j)
                  * (Real.exp (-(50 / 1000 : ℝ) * (de.2 j : ℝ)) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ)))
                = Real.exp (-(50 / 1000 : ℝ) * (de.2 j : ℝ))
                  * (((a'' j).choose (de.1 j) : ℝ) * α ^ (de.1 j) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ))) by ring]
          · exact False.elim (hne2 h2')
        -- 4. Combine `hI3_prod` and `hI12_prod` (`∑_{I₃} + ∑_{univ \ I₃} = M`)!
        rw [hsplit_prod]
        have hcomb := mul_le_mul hI3_prod hI12_prod (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
        have hsumM : (∑ j ∈ I₃, (de.2 j : ℝ)) + (∑ j ∈ Finset.univ \ I₃, (de.2 j : ℝ)) = (M : ℝ) := by
          have hu : I₃ ∪ (Finset.univ \ I₃) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I₃)
          rw [← Finset.sum_union (Finset.disjoint_sdiff (s := I₃) (t := Finset.univ)), hu]
          exact_mod_cast heM
        refine le_trans (mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le) (le_of_eq ?_)
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2; linarith only [hsumM]
      -- Step B: Sum `hde_le` over `de ∈ fibDE cls` and factor `∏ j, ∑ dj, ∑ ej, fCol12 j dj ej`!
      rw [Finset.mul_sum]
      have hsub : fibDE cls ⊆ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
          Fintype.piFinset (fun j => Finset.range (s_max + 1)) :=
        Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsum1 : ∑ de ∈ fibDE cls, ((M : ℝ) / Real.exp 1) ^ M * ∏ j : Fin k,
            (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
              * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                  - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
              * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
          ≤ Real.exp (-(M : ℝ) - (50 / 1000 : ℝ) * (M : ℝ) + (4 / 10000 : ℝ) * (n : ℝ))
              * ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol12 j dj ej := by
        have hpi : ∑ de ∈ Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun j => Finset.range (s_max + 1)), ∏ j : Fin k, fCol12 j (de.1 j) (de.2 j)
            = ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol12 j dj ej := by
          have h1 : ∀ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol12 j dj ej
              = ∑ p ∈ Finset.range (a'' j + 1) ×ˢ Finset.range (s_max + 1), fCol12 j p.1 p.2 := fun j =>
            (Finset.sum_product _ _ (fun p => fCol12 j p.1 p.2)).symm
          simp_rw [h1]; rw [prod_sum_eq_sum_piFinset]
          refine (Finset.sum_nbij (fun g => (fun j => (g j).1, fun j => (g j).2)) ?_ ?_ ?_ ?_).symm
          · intro g hg; have hg' := Fintype.mem_piFinset.mp hg
            exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (hg' j)).1,
              Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (hg' j)).2⟩
          · intro g₁ _ g₂ _ heq; funext j
            exact Prod.ext (congrFun (congrArg Prod.fst heq) j) (congrFun (congrArg Prod.snd heq) j)
          · intro de hde; obtain ⟨hd, he⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hde)
            exact ⟨fun j => (de.1 j, de.2 j), Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j =>
              Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hd j, Fintype.mem_piFinset.mp he j⟩), rfl⟩
          · intro _ _; rfl
        rw [← hpi, Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum hde_le)
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun de _ _ =>
            mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => by dsimp only [fCol12]; split_ifs <;> positivity))
      -- Bound each column sum of `fCol12`:
      have hcol12 : ∀ j : Fin k,
          ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol12 j dj ej
            ≤ Real.exp ((a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) + (1 / 10000 : ℝ) * s) := by
        intro j
        have hcnt : ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) ≤ Real.exp ((1 / 10000 : ℝ) * s) := by
          have h1 : ((s_max + 1 : ℕ) : ℝ) ≤ 2 * s := by push_cast; linarith only [hsmax_le, htcap_s, hs_ge]
          have h2 : ((a'' j + 1 : ℕ) : ℝ) ≤ 2 * s := by
            have : a'' j ≤ s_max := le_trans (Nat.sub_le (a j) (H_out j)) (ha_le_smax j)
            have hR : ((a'' j + 1 : ℕ) : ℝ) ≤ ((s_max + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ this
            linarith only [hR, h1]
          have h3 : ((a'' j + 1 : ℕ) : ℝ) * ((s_max + 1 : ℕ) : ℝ) ≤ 4 * s ^ 2 := by
            have hnn : (0 : ℝ) ≤ ((a'' j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith only [h1, h2, hnn, hs_pos]
          have h4 : 4 * s ^ 2 ≤ Real.exp ((1 / 10000 : ℝ) * s) := by
            have hlog_4s2 : Real.log (4 * s ^ 2) ≤ (1 / 10000 : ℝ) * s := by
              rw [Real.log_mul (by norm_num) (ne_of_gt (pow_pos hs_pos 2)), Real.log_pow]; push_cast
              have hlog4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
              have hlogs : Real.log s ≤ (1 / 30000 : ℝ) * s + 15 := by
                have h1' := Real.log_le_sub_one_of_pos (show 0 < s / 30000 by positivity)
                rw [Real.log_div (ne_of_gt hs_pos) (by norm_num)] at h1'
                have hlog30 : Real.log 30000 ≤ 15 := by
                  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                  have h215 : (2 : ℝ) ^ (15 : ℕ) ≤ (Real.exp 1) ^ (15 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 15
                  rw [← Real.exp_natCast_mul] at h215; norm_num at h215
                  have h := Real.log_le_log (by norm_num) (le_trans (by norm_num : (30000 : ℝ) ≤ 32768) h215)
                  rwa [Real.log_exp] at h
                linarith only [h1', hlog30]
              linarith only [hlog4, hlogs, hs_ge]
            have hexp := Real.exp_le_exp.mpr hlog_4s2
            rwa [Real.exp_log (by positivity)] at hexp
          linarith only [h3, h4]
        have hcls3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
        rcases hcls3 (cls j) with h0 | h1' | h2'
        · dsimp only [fCol12]; simp only [h0, ↓reduceIte]
          exact le_trans (hI1_col_sum j) (Real.exp_le_exp.mpr (by linarith only [hs_pos]))
        · dsimp only [fCol12]; simp only [h1', show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
          have hα_sum : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj ≤ Real.exp ((a j : ℝ) * α) := by
            have hbin : ∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj = (1 + α) ^ (a'' j) := by
              have h' := add_pow α 1 (a'' j); rw [add_comm] at h'; rw [h']
              exact Finset.sum_congr rfl fun _ _ => by rw [one_pow, mul_one, mul_comm]
            rw [hbin]
            calc (1 + α) ^ (a'' j) ≤ (Real.exp α) ^ (a'' j) :=
                  pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp α]) _
              _ = Real.exp ((a'' j : ℝ) * α) := (Real.exp_natCast_mul (a'' j) α).symm
              _ ≤ Real.exp ((a j : ℝ) * α) :=
                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (a j) (H_out j)) hα_pos.le)
          have h1 : ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1),
                (if colClass j ej = 1 ∧ |(((a'' j - dj + c j + ej : ℕ) : ℝ) - s)| ≤ t_cap then
                  ((a'' j).choose dj : ℝ) * α ^ dj * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ)) else 0)
              ≤ (∑ dj ∈ Finset.range (a'' j + 1), ((a'' j).choose dj : ℝ) * α ^ dj)
                  * (((s_max + 1 : ℕ) : ℝ) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun dj _ => ?_
            refine le_trans (Finset.sum_le_sum fun ej _ => by
              split_ifs
              · exact le_rfl
              · positivity) (le_of_eq (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))
          have h2 : ((s_max + 1 : ℕ) : ℝ) * Real.exp (-(15 / 10000 : ℝ) * s * Real.log (k : ℝ)) ≤ 1 := by
            have hsm : ((s_max + 1 : ℕ) : ℝ) ≤ 2 * s := by push_cast; linarith only [hsmax_le, htcap_s, hs_ge]
            have hle : 2 * s ≤ Real.exp ((15 / 10000 : ℝ) * s * Real.log (k : ℝ)) := by
              have : 2 * s ≤ 1 + (15 / 10000 : ℝ) * s * Real.log (k : ℝ) := by nlinarith only [hlogk_big, hs_pos]
              linarith only [this, Real.add_one_le_exp ((15 / 10000 : ℝ) * s * Real.log (k : ℝ))]
            rw [neg_mul, neg_mul, Real.exp_neg, inv_eq_one_div, mul_one_div, div_le_one (Real.exp_pos _)]
            linarith only [hsm, hle]
          refine le_trans h1 (le_trans (mul_le_mul hα_sum h2 (by positivity) (Real.exp_pos _).le) ?_)
          rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith only [show 0 ≤ (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) by positivity, hs_pos])
        · dsimp only [fCol12]; simp only [h2', show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
            ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          refine le_trans hcnt (Real.exp_le_exp.mpr ?_)
          have hnn : 0 ≤ (a j : ℝ) * α + (M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ)) := by positivity
          linarith only [hnn]
      refine le_trans hsum1 ?_
      have hprod12 : ∏ j : Fin k, ∑ dj ∈ Finset.range (a'' j + 1), ∑ ej ∈ Finset.range (s_max + 1), fCol12 j dj ej
          ≤ Real.exp ((M : ℝ) + (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ)) + (1 / 10000 : ℝ) * (n : ℝ)) := by
        refine le_trans (Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [fCol12]; split_ifs <;> positivity) (fun j _ => hcol12 j)) ?_
        rw [← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        have haR : ∑ j : Fin k, (a j : ℝ) = (n : ℝ) := by exact_mod_cast ha_sum
        have hnα : (n : ℝ) * α = (M : ℝ) := by dsimp only [α]; field_simp [ne_of_gt hn_pos]
        have hkM : (k : ℝ) * ((M : ℝ) * (k : ℝ) ^ (-(1015 / 1000 : ℝ))) = (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ)) := by
          conv_lhs => lhs; rw [← Real.rpow_one (k : ℝ)]
          rw [mul_comm (M : ℝ), ← mul_assoc, ← Real.rpow_add hk_pos]; ring_nf
        have hks : (k : ℝ) * ((1 / 10000 : ℝ) * s) = (1 / 10000 : ℝ) * (n : ℝ) := by rw [hn_eq]; ring
        rw [haR, hnα, hkM, hks]
      refine le_trans (mul_le_mul_of_nonneg_left hprod12 (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hMk : (M : ℝ) * (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ (3 / 10000 : ℝ) * (n : ℝ) := by
        nlinarith only [hM_hi, hk_015, hn_pos]
      nlinarith only [hM_ge_04n, hMk]
    -- Sum `hfib_ii_le` over ALL `3^k` partitions `cls : Fin k → Fin 3` and multiply by `e * M`!
    have hsum_all_ii : ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ validDE, ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_M * (((a'' j - de.1 j + c j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + c j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((c j + H_out j : ℕ) : ℝ)))
        ≤ (3 : ℝ) ^ k * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := validDE) (t := (Finset.univ : Finset (Fin k → Fin 3)))
        (g := fun de j => colClass j (de.2 j)) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      calc
        ∑ cls : Fin k → Fin 3, ((M : ℝ) / Real.exp 1) ^ M * ∑ de ∈ fibDE cls, _
            ≤ ∑ _cls : Fin k → Fin 3, Real.exp (-(12 / 10000 : ℝ) * (n : ℝ)) :=
              Finset.sum_le_sum fun cls _ => hfib_ii_le cls
        _ = (3 : ℝ) ^ k * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
              push_cast; rfl
    have hfin_ii : Real.exp 1 * (M : ℝ) * ((3 : ℝ) ^ k * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ))) ≤ 1 / (n : ℝ) := by
      have h3k : (3 : ℝ) ^ k ≤ Real.exp ((1 / 10000 : ℝ) * (n : ℝ)) := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith only [h2, hsq]
        calc (3 : ℝ) ^ k ≤ (Real.exp 2) ^ k := pow_le_pow_left₀ (by norm_num) h3e k
          _ = Real.exp (2 * (k : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf
          _ ≤ Real.exp ((1 / 10000 : ℝ) * (n : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_; rw [hn_eq]; nlinarith only [hs_ge, hk_pos]
      have heMn : Real.exp 1 * (M : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h1 : Real.exp 1 * (M : ℝ) ≤ 3 * ((n : ℝ) / 4) := mul_le_mul he3 hM_hi hM_pos.le (by norm_num)
        nlinarith only [h1, hn_pos]
      have hn2_exp : (n : ℝ) ^ 2 ≤ Real.exp ((1 / 10000 : ℝ) * (n : ℝ)) := by
        have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (1 / 10000 : ℝ) * (n : ℝ) by positivity) 4
        have ht3 := Finset.single_le_sum (f := fun i => ((1 / 10000 : ℝ) * (n : ℝ)) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) (show 3 ∈ Finset.range 4 by simp)
        have h3ge : (n : ℝ) ^ 2 ≤ ((1 / 10000 : ℝ) * (n : ℝ)) ^ 3 / ((3 : ℕ).factorial : ℝ) := by
          have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
          rw [hfac, le_div_iff₀ (by norm_num)]
          have hrew : ((1 / 10000 : ℝ) * (n : ℝ)) ^ 3 = (1 / (10 : ℝ) ^ 12) * (n : ℝ) * (n : ℝ) ^ 2 := by ring
          have hn_big : (10 : ℝ) ^ 94 ≤ (n : ℝ) := le_trans hk_ge10 (by exact_mod_cast hkn)
          rw [hrew]; nlinarith only [hn_big, sq_nonneg (n : ℝ)]
        linarith only [hsum, ht3, h3ge]
      rw [le_div_iff₀ hn_pos]
      have h1 : Real.exp 1 * (M : ℝ) * ((3 : ℝ) ^ k * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ))) * (n : ℝ)
          ≤ (n : ℝ) ^ 2 * (Real.exp ((1 / 10000 : ℝ) * (n : ℝ)) * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ))) := by
        have hmul := mul_le_mul heMn (mul_le_mul_of_nonneg_right h3k (Real.exp_pos (-(12 / 10000 : ℝ) * (n : ℝ))).le) (by positivity) (by positivity)
        linarith only [hmul, show Real.exp 1 * (M : ℝ) * ((3 : ℝ) ^ k * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ))) * (n : ℝ)
          = (Real.exp 1 * (M : ℝ) * (n : ℝ)) * ((3 : ℝ) ^ k * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ))) by ring]
      have h2 : (n : ℝ) ^ 2 * (Real.exp ((1 / 10000 : ℝ) * (n : ℝ)) * Real.exp (-(12 / 10000 : ℝ) * (n : ℝ)))
          ≤ Real.exp (-(10 / 10000 : ℝ) * (n : ℝ)) := by
        refine le_trans (mul_le_mul_of_nonneg_right hn2_exp (by positivity)) (le_of_eq ?_)
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-(10 / 10000 : ℝ) * (n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hn_pos])
      linarith only [h1, h2, h3]
    refine le_trans (mul_le_mul_of_nonneg_right hMfac_le
      (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) ?_
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hsum_all_ii (by positivity)) hfin_ii

/-! ### Part 3: Lifted Extended-Window Oriented Region II Sum Bound -/

set_option maxHeartbeats 1200000 in
/-- **Lifted Extended-Window Oriented Region II Sum Bound (`≤ 4 * exp(0.251 * (2 log k - q_M s) * n + 3001 * s)`):**
For ANY `k ∈ [n^{1/3}, n]`, ANY `q_M ≤ q_M^* := 2 * log k / s`, and ANY `tameColorings n k t_cap L2_cap`
(including the equitable case with `t_cap = 1 - 1 / (2 * k)` and `L2_cap = k`), lifts `exp(-q_M * E_new)` to `q_M^*`
using `E_new ≤ 0.251 * s * n` on `isOptimalOriented (1/4) σ τ`, and bounds the lifted sum by
`4 * exp(3001 * s)` via `regionII_fixedH_subregion_IIA_le` and `extended_regionII_fixedH_subregion_IIB_le`! -/
theorem extended_regionII_oriented_sum_lifted {n M k : ℕ} {t_cap L2_cap : ℝ}
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (_hM1 : 1 ≤ M) (_hM_lt : M < n.choose 2)
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_sm : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 10000)
    (hqs_le : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ))
    (hs_ge_log2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ))
    (hqstar_tcap : (2 * Real.log (k : ℝ) / ((n : ℝ) / (k : ℝ))) * t_cap ≤ 1 / 1000)
    (htcap_nn : 0 ≤ t_cap)
    (σ : Fin n → Fin k) (hσ : σ ∈ tameColorings n k t_cap L2_cap) :
    let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    let s : ℝ := (n : ℝ) / (k : ℝ)
    ∑ τ ∈ (tameColorings n k t_cap L2_cap).filter (isOptimalOriented (1 / 4 : ℝ) σ),
        gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
          / gnmProb n M (fun G => isProperMap G σ)
      ≤ 4 * Real.exp ((251 / 1000 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ) + 3001 * s) := by
  intro p_M q_M s
  set N := n.choose 2
  set q_star : ℝ := 2 * Real.log (k : ℝ) / s
  set A := tameColorings n k t_cap L2_cap
  set a : Fin k → ℕ := fun i => (colorClassFinset σ i).card
  set r₁ : ℕ := max 500 (Nat.ceil (s / (Real.log (k : ℝ)) ^ 2))
  set s_max : ℕ := Nat.floor (s + t_cap)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hrpow_pos : ∀ α : ℝ, 0 < (n : ℝ) ^ α := fun α => Real.rpow_pos_of_pos hn_pos α
  have hrpow_mono : ∀ α β : ℝ, α ≤ β → (n : ℝ) ^ α ≤ (n : ℝ) ^ β := fun α β h =>
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlogk_ge : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (hrpow_pos _) hk_lo; rwa [Real.log_rpow hn_pos] at h
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hlogk_big : (8 : ℝ) * (10 : ℝ) ^ 9 ≤ Real.log (k : ℝ) := by linarith only [hlogk_ge, hlogn]
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_big]
  have hs_ge7 : (10 : ℝ) ^ 7 ≤ s := by nlinarith only [hs_ge_log2, hlogn]
  have hs_ge : (10 : ℝ) ^ 6 ≤ s := by linarith only [hs_ge7]
  have hs_pos : 0 < s := by linarith only [hs_ge]
  have hlogk_s : Real.log (k : ℝ) ≤ s / 1000 := by nlinarith only [hs_ge_log2, hlogk_le, hlogn]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hqstar_pos : 0 < q_star := div_pos (by positivity) hs_pos
  have hqstar_s : q_star * s = 2 * Real.log (k : ℝ) := div_mul_cancel₀ _ hs_pos.ne'
  have hqstar_close : |q_star * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100 := by
    rw [hqstar_s, sub_self, abs_zero]; norm_num
  have hqstar_sm : q_star ≤ 1 / 1000000 := by
    dsimp only [q_star]; rw [div_le_iff₀ hs_pos]; nlinarith only [hs_ge_log2, hlogk_le, hlogn]
  have hqM_le_qstar : q_M ≤ q_star := by
    dsimp only [q_star]; exact (le_div_iff₀ hs_pos).mpr hqs_le
  have htcap_s : t_cap ≤ s / 10000 := by
    exact (mul_le_mul_iff_right₀ hqstar_pos).mp (by nlinarith only [hqstar_tcap, hqstar_s, hlogk_big])
  have hr1_ge500 : 500 ≤ r₁ := le_max_left _ _
  have hr1_ub : (r₁ : ℝ) ≤ max (500 : ℝ) (s / (Real.log (k : ℝ)) ^ 2 + 1) := by
    dsimp only [r₁]; push_cast
    exact max_le_max_left _ (Nat.ceil_lt_add_one (by positivity)).le
  have hr1_s : (r₁ : ℝ) ≤ s / 10000 := by
    have h1 : (500 : ℝ) ≤ s / 10000 := by linarith only [hs_ge7]
    have h2 : s / (Real.log (k : ℝ)) ^ 2 + 1 ≤ s / 10000 := by
      have hlog2 : (10 : ℝ) ^ 6 ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith only [hlogk_big]
      have hdiv : s / (Real.log (k : ℝ)) ^ 2 ≤ s / (10 : ℝ) ^ 6 :=
        div_le_div_of_nonneg_left hs_pos.le (by positivity) hlog2
      linarith only [hdiv, hs_ge]
    exact le_trans hr1_ub (max_le h1 h2)
  have hqr1_le : q_star * (r₁ : ℝ) ≤ 1 / 1000 := by
    have h1 : q_star * 500 ≤ 1 / 1000 := by linarith only [hqstar_sm]
    have h2 : q_star * (s / (Real.log (k : ℝ)) ^ 2 + 1) ≤ 1 / 1000 := by
      have hrew : q_star * (s / (Real.log (k : ℝ)) ^ 2 + 1) = 2 / Real.log (k : ℝ) + q_star := by
        dsimp only [q_star]; field_simp [hs_pos.ne', hlogk_pos.ne']
      have h2log : 2 / Real.log (k : ℝ) ≤ 1 / 2000 := by rw [div_le_iff₀ hlogk_pos]; linarith only [hlogk_big]
      linarith only [hrew, h2log, hqstar_sm]
    have hmax := mul_le_mul_of_nonneg_left hr1_ub hqstar_pos.le
    rcases max_cases (500 : ℝ) (s / (Real.log (k : ℝ)) ^ 2 + 1) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at hmax; linarith only [hmax, h1]
    · rw [hm] at hmax; linarith only [hmax, h2]
  have hsmax_le : (s_max : ℝ) ≤ s + t_cap := Nat.floor_le (by linarith only [hs_pos, htcap_nn])
  have hsmax_ge : s ≤ ((s_max + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.lt_floor_add_one (s + t_cap), htcap_nn]
  have ha_tame : ∀ j : Fin k, |(a j : ℝ) - s| ≤ t_cap := (Finset.mem_filter.mp hσ).2.1
  have ha_le_smax : ∀ j : Fin k, a j ≤ s_max := fun j =>
    Nat.le_floor (by linarith only [(abs_le.mp (ha_tame j)).2])
  have hk_neg_bound : ∀ α : ℝ, 0 < α → (k : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-(1 / 3 : ℝ) * α) := fun α hα => by
    have h1 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-α) = (n : ℝ) ^ (-(1 / 3 : ℝ) * α) := by
      rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [← h1]; exact Real.rpow_le_rpow_of_nonpos (hrpow_pos _) hk_lo (by linarith only [hα])
  have hk_015 : (k : ℝ) ^ (-(15 / 1000 : ℝ)) ≤ 1 / 1000 := by
    have h1 := hk_neg_bound (15 / 1000 : ℝ) (by norm_num)
    have h2 : (n : ℝ) ^ (-(1 / 3 : ℝ) * (15 / 1000 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 1000 : ℝ)) :=
      hrpow_mono _ _ (by norm_num)
    have h3 : (n : ℝ) ^ (-(1 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hn001
    linarith only [h1, h2, h3]
  have hr1_s_div : s / (r₁ : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by
    have hr1_ge_ceil : s / (Real.log (k : ℝ)) ^ 2 ≤ (r₁ : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 500 _)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (r₁ : ℝ))]
    have h := (div_le_iff₀ (sq_pos_of_pos hlogk_pos)).mp hr1_ge_ceil
    linarith only [h]
  have hlog2k_rpow : (Real.log (k : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by
    have h1 := pow_le_pow_left₀ hlogk_pos.le hlogk_le 2
    linarith only [h1, hlog2_rpow]
  have hbase_H : Real.exp 1 * (s_max : ℝ) / (r₁ : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ)) ≤ (k : ℝ) ^ (-(2 / 100 : ℝ)) := by
    have h1 : Real.exp 1 * (s_max : ℝ) / (r₁ : ℝ) ≤ 6 * (Real.log (k : ℝ)) ^ 2 := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hsm2 : (s_max : ℝ) ≤ 2 * s := by linarith only [hsmax_le, htcap_s]
      have hmul : Real.exp 1 * (s_max : ℝ) ≤ 6 * s := by nlinarith only [he3, hsm2, hs_pos]
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (r₁ : ℝ))
      linarith only [hdiv, hr1_s_div, show 6 * s / (r₁ : ℝ) = 6 * (s / (r₁ : ℝ)) by ring]
    have hsp : (k : ℝ) ^ (-(29 / 1000 : ℝ)) = (k : ℝ) ^ (-(9 / 1000 : ℝ)) * (k : ℝ) ^ (-(2 / 100 : ℝ)) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hsmall : 6 * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(9 / 1000 : ℝ)) ≤ 1 := by
      have h2 := hk_neg_bound (9 / 1000 : ℝ) (by norm_num)
      have h3 : (n : ℝ) ^ (-(1 / 3 : ℝ) * (9 / 1000 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 1000 : ℝ)) := hrpow_mono _ _ (by norm_num)
      have h4 := mul_le_mul hlog2k_rpow (le_trans h2 h3) (Real.rpow_nonneg hk_pos.le _) (hrpow_pos _).le
      have h5 : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(3 / 1000 : ℝ)) = (n : ℝ) ^ (-(2 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h6 : (n : ℝ) ^ (-(2 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) (le_trans hn001 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [h4, h5, h6]
    rw [hsp, ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hk_pos (-(9 / 1000 : ℝ))).le
    have hstep := mul_le_mul_of_nonneg_right (le_trans hmul hsmall) (Real.rpow_pos_of_pos hk_pos (-(2 / 100 : ℝ))).le
    linarith only [hstep]
  have hr1_ratio : Real.exp 1 * s / (r₁ : ℝ) * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (k : ℝ) ^ (-(60 / 100 : ℝ)) := by
    have h1 : Real.exp 1 * s / (r₁ : ℝ) ≤ 3 * (Real.log (k : ℝ)) ^ 2 := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hmul : Real.exp 1 * s ≤ 3 * s := by nlinarith only [he3, hs_pos]
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (r₁ : ℝ))
      linarith only [hdiv, hr1_s_div, show 3 * s / (r₁ : ℝ) = 3 * (s / (r₁ : ℝ)) by ring]
    have hsp : (k : ℝ) ^ (-(65 / 100 : ℝ)) = (k : ℝ) ^ (-(5 / 100 : ℝ)) * (k : ℝ) ^ (-(60 / 100 : ℝ)) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hsmall : 3 * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(5 / 100 : ℝ)) ≤ 1 := by
      have h2 := hk_neg_bound (5 / 100 : ℝ) (by norm_num)
      have h3 : (n : ℝ) ^ (-(1 / 3 : ℝ) * (5 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 1000 : ℝ)) := hrpow_mono _ _ (by norm_num)
      have h4 := mul_le_mul hlog2k_rpow (le_trans h2 h3) (Real.rpow_nonneg hk_pos.le _) (hrpow_pos _).le
      have h5 : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(5 / 1000 : ℝ)) = (n : ℝ) ^ (-(4 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h6 : (n : ℝ) ^ (-(4 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) (le_trans hn001 (hrpow_mono _ _ (by norm_num)))
      nlinarith only [h4, h5, h6]
    rw [hsp, ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hk_pos (-(5 / 100 : ℝ))).le
    have hstep := mul_le_mul_of_nonneg_right (le_trans hmul hsmall) (Real.rpow_pos_of_pos hk_pos (-(60 / 100 : ℝ))).le
    linarith only [hstep]
  have hr1_c_crush : s * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (5 / 100 : ℝ) * (r₁ : ℝ) * Real.log (k : ℝ) := by
    have h1 : s * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ (r₁ : ℝ) * ((Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ))) := by
      have hs_le : s ≤ (r₁ : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
        linarith only [(div_le_iff₀ (by positivity : (0 : ℝ) < (r₁ : ℝ))).mp hr1_s_div]
      have h := mul_le_mul_of_nonneg_right hs_le (Real.rpow_pos_of_pos hk_pos (-(65 / 100 : ℝ))).le
      linarith only [h, show (r₁ : ℝ) * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ))
        = (r₁ : ℝ) * ((Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ))) by ring]
    have h2 : (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ (-(65 / 100 : ℝ)) ≤ 1 := by
      have ha := hk_neg_bound (65 / 100 : ℝ) (by norm_num)
      have hb : (n : ℝ) ^ (-(1 / 3 : ℝ) * (65 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 1000 : ℝ)) := hrpow_mono _ _ (by norm_num)
      have hc := mul_le_mul hlog2k_rpow (le_trans ha hb) (Real.rpow_nonneg hk_pos.le _) (hrpow_pos _).le
      have hd : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(5 / 1000 : ℝ)) = (n : ℝ) ^ (-(4 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have he : (n : ℝ) ^ (-(4 / 1000 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
      linarith only [hc, hd, he]
    have hr1_nn : (0 : ℝ) ≤ (r₁ : ℝ) := Nat.cast_nonneg r₁
    nlinarith only [h1, h2, hr1_nn, hlogk_big]
  -- Valid medium-matrix space `validH`:
  set validH : Finset (Fin k → Fin k → ℕ) :=
    Fintype.piFinset (fun i : Fin k => Fintype.piFinset (fun j : Fin k =>
      if i = j then {0} else ({0} ∪ Finset.Icc r₁ s_max)))
  set T := A.filter (isOptimalOriented (1 / 4 : ℝ) σ)
  set C_lift : ℝ := Real.exp ((251 / 1000 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ))
  have hFσ_le_N4 : ((monoEdges σ).card : ℝ) ≤ (N : ℝ) / 4 := by
    rw [card_monoEdges σ]; push_cast
    have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ (n : ℝ) * s := by
      have h1 : ∑ c : Fin k, ((colorClassFinset σ c).card.choose 2 : ℝ) ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * s := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset σ c).card : ℝ) ≤ 2 * s := by linarith only [(abs_le.mp (ha_tame c)).2, htcap_s]
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset σ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset σ
      rw [← Finset.sum_mul, htot] at h1; exact h1
    have hs_n : s ≤ (n : ℝ) / 16 := by
      have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 16 ≤ k by omega)
      dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk16
    nlinarith only [hsum, hs_n, hN_ge, hn_pos]
  have hM_le_NF : M ≤ N - (monoEdges σ).card := by
    have hM_N4 : (M : ℝ) ≤ (N : ℝ) / 4 := by
      have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
    have hR : ((M + (monoEdges σ).card : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith only [hM_N4, hFσ_le_N4, hN_pos]
    have hnat : M + (monoEdges σ).card ≤ N := by exact_mod_cast hR
    omega
  have hNF_pos : 1 ≤ N - (monoEdges σ).card := by
    have hR : (1 : ℝ) ≤ (N : ℝ) - ((monoEdges σ).card : ℝ) := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hFσ_le_N4, hN_ge, hnR]
    have hle : (monoEdges σ).card ≤ N := by omega
    have hcast : ((N - (monoEdges σ).card : ℕ) : ℝ) = (N : ℝ) - ((monoEdges σ).card : ℝ) := Nat.cast_sub hle
    exact_mod_cast (by linarith only [hR, hcast] : (1 : ℝ) ≤ ((N - (monoEdges σ).card : ℕ) : ℝ))
  -- Step 1: Lift `gnmProb (σ ∧ τ) / gnmProb σ` to `C_lift * exp(-q_star * E_new)` for every `τ ∈ T`!
  have hlift_pt : ∀ τ ∈ T,
      gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ) / gnmProb n M (fun G => isProperMap G σ)
        ≤ C_lift * Real.exp (-q_star * (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ)) := by
    intro τ hτ
    obtain ⟨hτA, hopt⟩ := Finset.mem_filter.mp hτ
    have hc1 := gnmProb_cond_isProperMap_le (m := M) σ τ hM_le_NF hNF_pos
    have hbase_le : 1 - (M : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ) ≤ Real.exp (-q_M) := by
      have h1m_pos : 0 < 1 - p_M := by linarith only [hpM_sm]
      rw [show Real.exp (-q_M) = 1 - p_M by dsimp only [q_M]; rw [neg_neg, Real.exp_log h1m_pos]]
      have hdiv : p_M ≤ (M : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by exact_mod_cast hNF_pos) (by exact_mod_cast Nat.sub_le N _)
      linarith only [hdiv]
    have hbase_nn : 0 ≤ 1 - (M : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one (by exact_mod_cast hNF_pos)]; exact_mod_cast hM_le_NF
    have hpow_le : (1 - (M : ℝ) / ((N - (monoEdges σ).card : ℕ) : ℝ)) ^ ((monoEdges τ).card - overlapBadEdges σ τ)
        ≤ Real.exp (-q_M * (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ)) := by
      calc _ ≤ (Real.exp (-q_M)) ^ ((monoEdges τ).card - overlapBadEdges σ τ) := pow_le_pow_left₀ hbase_nn hbase_le _
        _ = Real.exp (-q_M * (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ)) := by rw [← Real.exp_natCast_mul, mul_comm]
    refine le_trans (le_trans hc1 hpow_le) ?_
    dsimp only [C_lift]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hEnew_ub : (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ) ≤ (251 / 1000 : ℝ) * s * (n : ℝ) := by
      rw [overlapMatrix_new_edges_eq σ τ]
      have hcol_le : ∀ j : Fin k,
          ((((colorClassFinset τ j).card : ℝ) ^ 2 - ∑ i : Fin k, (overlapMatrix σ τ i j : ℝ) ^ 2) / 2)
            ≤ (1001 / 1000 : ℝ) * s * (((colorClassFinset τ j).card : ℝ) - (overlapMatrix σ τ j j : ℝ)) := by
        intro j
        have hdiag_le : (overlapMatrix σ τ j j : ℝ) ^ 2 ≤ ∑ i : Fin k, (overlapMatrix σ τ i j : ℝ) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (overlapMatrix σ τ i j : ℝ)) (Finset.mem_univ j)
        have hO_le_b : (overlapMatrix σ τ j j : ℝ) ≤ ((colorClassFinset τ j).card : ℝ) := by
          have : overlapMatrix σ τ j j ≤ (colorClassFinset τ j).card := by
            rw [← sum_overlapMatrix_row σ τ j]; exact Finset.single_le_sum (fun i _ => Nat.zero_le (overlapMatrix σ τ i j)) (Finset.mem_univ j)
          exact_mod_cast this
        have hb_le : ((colorClassFinset τ j).card : ℝ) ≤ (1001 / 1000 : ℝ) * s := by
          linarith only [(abs_le.mp ((Finset.mem_filter.mp hτA).2.1 j)).2, htcap_s]
        have hO_nn : (0 : ℝ) ≤ (overlapMatrix σ τ j j : ℝ) := Nat.cast_nonneg _
        nlinarith only [hdiag_le, hO_le_b, hb_le, hO_nn]
      have hsum_step := Finset.sum_le_sum (s := Finset.univ) fun j _ => hcol_le j
      rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_step
      have hsum_b : ∑ j : Fin k, ((colorClassFinset τ j).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset τ
      have hsum_diag : (n : ℝ) - ∑ j : Fin k, (overlapMatrix σ τ j j : ℝ) = (movedVertices σ τ 1 : ℝ) := by
        unfold movedVertices
        rw [Nat.cast_sub (sum_overlapMatrix_perm_le_n σ τ 1), Nat.cast_sum]
        rfl
      rw [hsum_b, hsum_diag] at hsum_step
      have hmov : (movedVertices σ τ 1 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := hopt.1
      nlinarith only [hsum_step, hmov, hs_pos, hn_pos]
    have hΔ_nn : 0 ≤ q_star - q_M := by linarith only [hqM_le_qstar]
    have hm := mul_le_mul_of_nonneg_left hEnew_ub hΔ_nn
    have hrew : (q_star - q_M) * ((251 / 1000 : ℝ) * s * (n : ℝ))
        = (251 / 1000 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ) := by
      have : (q_star - q_M) * s = 2 * Real.log (k : ℝ) - q_M * s := by rw [sub_mul, hqstar_s]
      rw [← this]; ring
    linarith only [hm, hrew]
  refine le_trans (Finset.sum_le_sum hlift_pt) ?_
  rw [← Finset.mul_sum]
  have hgoal_rew : 4 * Real.exp ((251 / 1000 : ℝ) * (2 * Real.log (k : ℝ) - q_M * s) * (n : ℝ) + 3001 * s)
      = C_lift * (4 * Real.exp (3001 * s)) := by
    dsimp only [C_lift]; rw [Real.exp_add]; ring
  rw [hgoal_rew]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  -- Step 2: Bound `exp(-q_star * E_new)` via `regionII_col_energy_ge` at `q_star`!
  have hcond_le : ∀ τ ∈ T,
      let H := medMat r₁ σ τ
      let d := lightOut r₁ σ τ
      let e := lightIn r₁ σ τ
      Real.exp (-q_star * (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ))
        ≤ (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
            * ∏ j : Fin k,
                (Real.exp (-q_star * ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
                    - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ))
                  * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))) := by
    intro τ hτ H d e
    obtain ⟨hτA, hopt⟩ := Finset.mem_filter.mp hτ
    rw [overlapMatrix_new_edges_eq σ τ]
    have hb_eq : ∀ j : Fin k, (colorClassFinset τ j).card = (a j - matRowSum H j) - d j + matColSum H j + e j := fun j => by
      have hrow := row_decomp_med_light r₁ σ τ j
      have hcol := col_decomp_med_light r₁ σ τ j
      dsimp only [a, H, d, e] at *; omega
    have hcol_sum_ge :
        ∑ j : Fin k, (((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
            - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ)
            + (165 / 1000 : ℝ) * s * (matColSum H j : ℝ))
        ≤ ∑ j : Fin k, ((((colorClassFinset τ j).card : ℝ) ^ 2 - ∑ i : Fin k, (overlapMatrix σ τ i j : ℝ) ^ 2) / 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hge := regionII_col_energy_ge (r₁ := r₁) hσ hτA hopt (by linarith only [htcap_s, hs_pos]) j
      dsimp only at hge
      have hcast_e : ((e j + matColSum H j : ℕ) : ℝ) = (e j : ℝ) + (matColSum H j : ℝ) := by push_cast; rfl
      rw [hcast_e, ← hb_eq j]
      simpa only [H, d, e, s] using hge
    have hsum_H : ∑ j : Fin k, (matColSum H j : ℝ) = ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) := by
      unfold matColSum; push_cast; exact Finset.sum_comm
    have hsum_Hrow : ∑ j : Fin k, (matRowSum H j : ℝ) = ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) := by
      unfold matRowSum; push_cast; rfl
    have hrhs_exp :
        (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
          * ∏ j : Fin k,
              (Real.exp (-q_star * ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
                  - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ))
                * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))
        = Real.exp (-(329 / 1000 : ℝ) * Real.log (k : ℝ) * (∑ j : Fin k, (matColSum H j : ℝ))
            - q_star * ∑ j : Fin k, ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
                - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ)) := by
      simp_rw [Real.rpow_def_of_pos hk_pos, ← Real.exp_add, ← Real.exp_sum]
      rw [← Real.exp_add]; congr 1; rw [Finset.sum_add_distrib]
      have h1 : ∑ x : Fin k, ∑ y : Fin k, Real.log (k : ℝ) * (-(29 / 1000 : ℝ) * (H x y : ℝ))
          = -(29 / 1000 : ℝ) * Real.log (k : ℝ) * (∑ j : Fin k, (matColSum H j : ℝ)) := by
        rw [hsum_H, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : Fin k, Real.log (k : ℝ) * (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))
          = -(300 / 1000 : ℝ) * Real.log (k : ℝ) * (∑ j : Fin k, (matColSum H j : ℝ)) := by
        have hpt : ∀ j : Fin k, Real.log (k : ℝ) * (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))
            = (-(15 / 100 : ℝ) * Real.log (k : ℝ)) * (matColSum H j : ℝ)
              + (-(15 / 100 : ℝ) * Real.log (k : ℝ)) * (matRowSum H j : ℝ) := fun j => by push_cast; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_Hrow, ← hsum_H]; ring
      have h3 : ∑ j : Fin k, -q_star * ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
            - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ)
          = -q_star * ∑ j : Fin k, ((((a j - matRowSum H j) - d j + matColSum H j + e j : ℕ) : ℝ)
            - ((e j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (e j : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      linarith only [h1, h2, h3]
    rw [hrhs_exp]; refine Real.exp_le_exp.mpr ?_
    have hq_165 : (329 / 1000 : ℝ) * Real.log (k : ℝ) ≤ q_star * ((165 / 1000 : ℝ) * s) := by
      nlinarith only [hqstar_s, hlogk_big]
    have hsum_c_nn : 0 ≤ ∑ j : Fin k, (matColSum H j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hmul_c := mul_le_mul_of_nonneg_right hq_165 hsum_c_nn
    have hmul_q := mul_le_mul_of_nonneg_left hcol_sum_ge hqstar_pos.le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at hmul_q
    linarith only [hmul_q, hmul_c,
      show q_star * ((165 / 1000 : ℝ) * s * ∑ j : Fin k, (matColSum H j : ℝ))
        = q_star * ((165 / 1000 : ℝ) * s) * ∑ j : Fin k, (matColSum H j : ℝ) by ring]
  -- Step 3: Stratify `T` by `(H, M_mov, d, e)` and apply `regionII_fixedH_subregion_IIA_le` + `extended_regionII_fixedH_subregion_IIB_le`!
  have hmaps_H : ∀ τ ∈ T, medMat r₁ σ τ ∈ validH := by
    intro τ _
    refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => ?_
    dsimp only [medMat]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_Icc]
      by_cases hge : r₁ ≤ overlapMatrix σ τ i j
      · right
        have h1 : (if r₁ ≤ overlapMatrix σ τ i j then overlapMatrix σ τ i j else 0) = overlapMatrix σ τ i j :=
          ite_eq_left_iff.mpr fun hn => absurd hge hn
        rw [h1]; refine ⟨hge, ?_⟩
        have hle_a : overlapMatrix σ τ i j ≤ a i := by
          dsimp only [a]; rw [← sum_overlapMatrix_col σ τ i]
          exact Finset.single_le_sum (fun j _ => Nat.zero_le (overlapMatrix σ τ i j)) (Finset.mem_univ j)
        exact le_trans hle_a (ha_le_smax i)
      · left; simp only [hge, ↓reduceIte]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_H]
  have hH_fiber : ∀ H ∈ validH,
      ∑ τ ∈ T.filter (fun τ => medMat r₁ σ τ = H),
          Real.exp (-q_star * (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ))
        ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
            * (2 * Real.exp (3001 * s)) := by
    intro H hH
    set TH := T.filter (fun τ => medMat r₁ σ τ = H)
    by_cases hne : TH.Nonempty
    · obtain ⟨τ₀, hτ₀⟩ := hne
      have hH_eq₀ : medMat r₁ σ τ₀ = H := (Finset.mem_filter.mp hτ₀).2
      have hH_le : ∀ i : Fin k, matRowSum H i ≤ a i := fun i => by
        rw [← hH_eq₀]; have := row_decomp_med_light r₁ σ τ₀ i; dsimp only [a]; omega
      have hc_dich : ∀ j : Fin k, matColSum H j = 0 ∨ r₁ ≤ matColSum H j := fun j => by
        by_cases h0 : matColSum H j = 0
        · left; exact h0
        · right
          have hex : ∃ i : Fin k, H i j ≠ 0 := by
            by_contra hall; push Not at hall
            exact h0 (Finset.sum_eq_zero fun i _ => hall i)
          rcases hex with ⟨i, hi⟩
          have hmem := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hH i) j
          have hge_r1 : r₁ ≤ H i j := by
            by_cases hij : i = j
            · subst hij; simp at hmem; exact absurd hmem hi
            · simp only [hij, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hmem
              rcases hmem with h0' | hIcc
              · exact absurd h0' hi
              · exact hIcc.1
          unfold matColSum
          exact le_trans hge_r1 (Finset.single_le_sum (f := fun i => H i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have hmaps_M : ∀ τ ∈ TH, (∑ i : Fin k, lightOut r₁ σ τ i) ∈ Finset.range (n / 4 + 1) := by
        intro τ hτ
        have hopt := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
        have hmov_le : (movedVertices σ τ 1 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := hopt.1
        have hsum_le : ∑ i : Fin k, lightOut r₁ σ τ i ≤ movedVertices σ τ 1 := sum_lightOut_le_movedVertices r₁ σ τ
        have h4le : 4 * (∑ i : Fin k, lightOut r₁ σ τ i) ≤ n := by
          have hR : 4 * ((∑ i : Fin k, lightOut r₁ σ τ i : ℕ) : ℝ) ≤ (n : ℝ) := by
            have h1 : ((∑ i : Fin k, lightOut r₁ σ τ i : ℕ) : ℝ) ≤ (movedVertices σ τ 1 : ℝ) := by exact_mod_cast hsum_le
            linarith only [h1, hmov_le]
          exact_mod_cast hR
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_M]
      set a'' : Fin k → ℕ := fun j => a j - matRowSum H j
      have hM_fib : ∀ M_mov ∈ Finset.range (n / 4 + 1),
          ∑ τ ∈ TH.filter (fun τ => (∑ i : Fin k, lightOut r₁ σ τ i) = M_mov),
              Real.exp (-q_star * (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ))
            ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                * ((M_mov.factorial : ℝ)
                    * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
                        Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
                          (∑ j : Fin k, de.1 j = M_mov) ∧ (∑ j : Fin k, de.2 j = M_mov) ∧
                          (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap))),
                        ∏ j : Fin k,
                          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
                            * Real.exp (-q_star * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                                - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))) := by
        intro M_mov _
        set THM := TH.filter (fun τ => (∑ i : Fin k, lightOut r₁ σ τ i) = M_mov)
        set validDE := (Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
          Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
            (∑ j : Fin k, de.1 j = M_mov) ∧ (∑ j : Fin k, de.2 j = M_mov) ∧
            (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap))
        have hmaps_de : ∀ τ ∈ THM, (lightOut r₁ σ τ, lightIn r₁ σ τ) ∈ validDE := by
          intro τ hτ
          obtain ⟨hτTH, hM_eq⟩ := Finset.mem_filter.mp hτ
          obtain ⟨hτT, hH_eq⟩ := Finset.mem_filter.mp hτTH
          obtain ⟨hτA, _⟩ := Finset.mem_filter.mp hτT
          have hb_eq : ∀ j : Fin k, (colorClassFinset τ j).card = a'' j - lightOut r₁ σ τ j + matColSum H j + lightIn r₁ σ τ j := fun j => by
            have hrow := row_decomp_med_light r₁ σ τ j
            have hcol := col_decomp_med_light r₁ σ τ j
            rw [hH_eq] at hrow hcol; dsimp only [a'', a] at *; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, Fintype.mem_piFinset.mpr fun j => ?_⟩,
            hM_eq, (sum_lightOut_eq_sum_lightIn r₁ σ τ).symm.trans hM_eq, fun j => ?_⟩
          · refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
            have hrow := row_decomp_med_light r₁ σ τ j; rw [hH_eq] at hrow; dsimp only [a'', a]; omega
          · refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
            have hcol := col_decomp_med_light r₁ σ τ j
            have hb_le : (colorClassFinset τ j).card ≤ s_max :=
              Nat.le_floor (by linarith only [(abs_le.mp ((Finset.mem_filter.mp hτA).2.1 j)).2])
            exact le_trans (by omega : lightIn r₁ σ τ j ≤ (colorClassFinset τ j).card) hb_le
          · rw [← hb_eq j]; exact (Finset.mem_filter.mp hτA).2.1 j
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_de, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun de hde => ?_
        obtain ⟨_, hdM, heM, _⟩ := Finset.mem_filter.mp hde
        set fib := THM.filter (fun τ => (lightOut r₁ σ τ, lightIn r₁ σ τ) = de)
        have hfib_sub : fib ⊆ (Finset.univ : Finset (Fin n → Fin k)).filter
            (fun τ => medMat r₁ σ τ = H ∧ lightOut r₁ σ τ = de.1 ∧ lightIn r₁ σ τ = de.2) := by
          intro τ hτ
          obtain ⟨hτTHM, hde_eq⟩ := Finset.mem_filter.mp hτ
          have hH_eq : medMat r₁ σ τ = H := (Finset.mem_filter.mp (Finset.mem_filter.mp hτTHM).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_eq, congrArg Prod.fst hde_eq, congrArg Prod.snd hde_eq⟩
        have hcard_le : (fib.card : ℝ) * (∏ j : Fin k, ((de.2 j).factorial : ℝ))
            ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ))
                * (∏ j : Fin k, ((a'' j).choose (de.1 j) : ℝ)) * (M_mov.factorial : ℝ) := by
          have hnat := le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hfib_sub))
            (card_coloring_of_Hde_le (by omega) σ H de.1 de.2 hdM heM)
          exact_mod_cast hnat
        have hfac_pos : (0 : ℝ) < ∏ j : Fin k, ((de.2 j).factorial : ℝ) :=
          Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hcard_div : (fib.card : ℝ)
            ≤ (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ))
                * (∏ j : Fin k, ((a'' j).choose (de.1 j) : ℝ)) * (M_mov.factorial : ℝ)
                / (∏ j : Fin k, ((de.2 j).factorial : ℝ)) :=
          (le_div_iff₀ hfac_pos).mpr hcard_le
        have hpt_fib : ∀ τ ∈ fib,
            Real.exp (-q_star * (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ))
              ≤ (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                  * ∏ j : Fin k,
                      (Real.exp (-q_star * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                          - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                        * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))) := by
          intro τ hτ
          obtain ⟨hτTHM, hde_eq⟩ := Finset.mem_filter.mp hτ
          obtain ⟨hτTH, _⟩ := Finset.mem_filter.mp hτTHM
          obtain ⟨hτT, hH_eq⟩ := Finset.mem_filter.mp hτTH
          have h := hcond_le τ hτT; dsimp only at h
          have hd_eq : lightOut r₁ σ τ = de.1 := congrArg Prod.fst hde_eq
          have he_eq : lightIn r₁ σ τ = de.2 := congrArg Prod.snd hde_eq
          rw [hH_eq, hd_eq, he_eq] at h; exact h
        calc
          ∑ τ ∈ fib, Real.exp (-q_star * (((monoEdges τ).card - overlapBadEdges σ τ : ℕ) : ℝ))
              ≤ (fib.card : ℝ) * ((∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                  * ∏ j : Fin k,
                      (Real.exp (-q_star * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                          - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                        * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))) := by
                refine le_trans (Finset.sum_le_sum hpt_fib) (le_of_eq ?_); simp [nsmul_eq_mul]
          _ ≤ ((∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ))
                  * (∏ j : Fin k, ((a'' j).choose (de.1 j) : ℝ)) * (M_mov.factorial : ℝ)
                  / (∏ j : Fin k, ((de.2 j).factorial : ℝ)))
                * ((∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                  * ∏ j : Fin k,
                      (Real.exp (-q_star * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                          - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                        * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_right hcard_div (by positivity)
          _ = _ := by
                have hprod1 : (∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ))
                      * (∏ i : Fin k, ∏ j : Fin k, (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)))
                    = ∏ i : Fin k, ∏ j : Fin k, ((a i).choose (H i j) : ℝ) * (k : ℝ) ^ (-(29 / 1000 : ℝ) * (H i j : ℝ)) := by
                  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => (Finset.prod_mul_distrib).symm
                have hprod2 : (∏ j : Fin k, ((a'' j).choose (de.1 j) : ℝ)) / (∏ j : Fin k, ((de.2 j).factorial : ℝ))
                      * (∏ j : Fin k,
                          (Real.exp (-q_star * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                              - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))))
                    = ∏ j : Fin k,
                        (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
                          * Real.exp (-q_star * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                              - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
                          * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ))) := by
                  rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
                  exact Finset.prod_congr rfl fun j _ => by ring
                rw [← hprod1, ← hprod2]; simp only [div_eq_mul_inv]; ring
      refine le_trans (Finset.sum_le_sum hM_fib) ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      rw [Finset.sum_range_succ']
      let W_de : (Fin k → ℕ) × (Fin k → ℕ) → ℝ := fun de =>
        ∏ j : Fin k,
          (((a'' j).choose (de.1 j) : ℝ) / ((de.2 j).factorial : ℝ)
            * Real.exp (-q_star * (((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ)
                - ((de.2 j + matColSum H j : ℕ) : ℝ) / 2 - (r₁ : ℝ) / 2) * (de.2 j : ℝ))
            * (k : ℝ) ^ (-(15 / 100 : ℝ) * ((matColSum H j + matRowSum H j : ℕ) : ℝ)))
      have hM0_le :
          ((0 : ℕ).factorial : ℝ) * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
                (∑ j : Fin k, de.1 j = 0) ∧ (∑ j : Fin k, de.2 j = 0) ∧
                (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap))),
              W_de de
          ≤ 1 := by
        simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
        have hsub0 : ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
            Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
              (∑ j : Fin k, de.1 j = 0) ∧ (∑ j : Fin k, de.2 j = 0) ∧
              (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap)))
            ⊆ {((fun _ : Fin k => (0 : ℕ)), (fun _ : Fin k => (0 : ℕ)))} := by
          intro de hde
          obtain ⟨_, hd0, he0, _⟩ := Finset.mem_filter.mp hde
          rw [Finset.mem_singleton]
          exact Prod.ext (funext fun j => (Finset.sum_eq_zero_iff.mp hd0) j (Finset.mem_univ j))
            (funext fun j => (Finset.sum_eq_zero_iff.mp he0) j (Finset.mem_univ j))
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f := W_de) hsub0 fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity) ?_
        rw [Finset.sum_singleton]; dsimp only [W_de]
        refine Finset.prod_le_one₀ (fun _ _ => by positivity) fun j _ => ?_
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, div_one, Nat.cast_zero,
          mul_zero, Real.exp_zero, one_mul]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ k by omega))
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
      have hMpos_le : ∀ m ∈ Finset.range (n / 4),
          (((m + 1).factorial : ℝ) * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
                (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap))),
              W_de de)
          ≤ 2 * Real.exp (3000 * s) := by
        intro m hm
        have hm_le_n4 : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
          have hm1 : m + 1 ≤ n / 4 := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
          have h4 : 4 * (m + 1) ≤ n := by omega
          have hR : 4 * ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
          linarith only [hR]
        rcases le_or_gt ((m + 1 : ℕ) : ℝ) (s * (k : ℝ) ^ (14 / 100 : ℝ)) with hIIA | hIIB
        · exact regionII_fixedH_subregion_IIA_le hk94 hr1_ge500 (by omega) hqstar_pos htcap_nn
            (by linarith only [hs_ge]) hlogk_big hqstar_close (by linarith only [hqstar_tcap]) hqr1_le htcap_s hr1_s
            hsmax_le hIIA hr1_ratio a (matRowSum H) (matColSum H) (sum_card_colorClassFinset σ) ha_tame
            ha_le_smax hc_dich hH_le hr1_c_crush
        · have hB := extended_regionII_fixedH_subregion_IIB_le hk94 hkn hr1_ge500 hqstar_pos htcap_nn
            hs_ge hk_015 hlogk_big hlogk_s hqstar_close hqstar_tcap hqr1_le htcap_s hr1_s
            hsmax_le hsmax_ge hIIB hm_le_n4 a (matRowSum H) (matColSum H) (sum_card_colorClassFinset σ)
            ha_tame ha_le_smax hH_le
          have h1n_le : 1 / (n : ℝ) ≤ 2 * Real.exp (3000 * s) := by
            have h1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_ge1
            have h2 : 1 ≤ Real.exp (3000 * s) := Real.one_le_exp (by positivity)
            linarith only [h1, h2]
          exact le_trans hB h1n_le
      have hsum_pos : ∑ m ∈ Finset.range (n / 4),
          (((m + 1).factorial : ℝ) * ∑ de ∈ ((Fintype.piFinset (fun j => Finset.range (a'' j + 1)) ×ˢ
              Fintype.piFinset (fun j => Finset.range (s_max + 1))).filter (fun de =>
                (∑ j : Fin k, de.1 j = m + 1) ∧ (∑ j : Fin k, de.2 j = m + 1) ∧
                (∀ j : Fin k, |(((a'' j - de.1 j + matColSum H j + de.2 j : ℕ) : ℝ) - s)| ≤ t_cap))),
              W_de de)
          ≤ (n : ℝ) * (2 * Real.exp (3000 * s)) := by
        calc
          _ ≤ ∑ _m ∈ Finset.range (n / 4), (2 * Real.exp (3000 * s)) := Finset.sum_le_sum hMpos_le
          _ = ((n / 4 : ℕ) : ℝ) * (2 * Real.exp (3000 * s)) := by simp
          _ ≤ (n : ℝ) * (2 * Real.exp (3000 * s)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self n 4) (by positivity)
      have hn_exp_s : (n : ℝ) + 1 ≤ Real.exp s := by
        have hlogn_s : Real.log ((n : ℝ) + 1) ≤ s := by
          have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith only [hn_ge1]
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at h2
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith only [h2, hlog2, hs_ge_log2, hlogn]
        have hexp := Real.exp_le_exp.mpr hlogn_s
        rwa [Real.exp_log (by positivity)] at hexp
      have hfinal_M : 1 + (n : ℝ) * (2 * Real.exp (3000 * s)) ≤ 2 * Real.exp (3001 * s) := by
        have hexp1 : 1 ≤ 2 * Real.exp (3000 * s) := by
          have : 1 ≤ Real.exp (3000 * s) := Real.one_le_exp (by positivity); linarith only [this]
        have h1 : 1 + (n : ℝ) * (2 * Real.exp (3000 * s)) ≤ ((n : ℝ) + 1) * (2 * Real.exp (3000 * s)) := by
          linarith only [hexp1]
        have h2 := mul_le_mul_of_nonneg_right hn_exp_s (show 0 ≤ 2 * Real.exp (3000 * s) by positivity)
        have h3 : Real.exp s * (2 * Real.exp (3000 * s)) = 2 * Real.exp (3001 * s) := by
          rw [mul_comm (Real.exp s), mul_assoc, ← Real.exp_add]; congr 2; ring
        linarith only [h1, h2, h3]
      dsimp only [W_de] at hM0_le hsum_pos
      linarith only [hM0_le, hsum_pos, hfinal_M]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  refine le_trans (Finset.sum_le_sum hH_fiber) ?_
  rw [← Finset.sum_mul]
  have hk_big : (4 : ℝ) ≤ (k : ℝ) ^ (2 / 100 : ℝ) := by
    have h1 : (4 : ℝ) ≤ ((10 : ℝ) ^ 94) ^ (2 / 100 : ℝ) := by
      have : (4 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) := by norm_num
      exact le_trans this (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (1 : ℝ) ≤ 94 * (2 / 100) by norm_num))
        (by rw [Real.rpow_mul (by norm_num), show (10 : ℝ) ^ (94 : ℝ) = (10 : ℝ) ^ (94 : ℕ) from Real.rpow_natCast 10 94]))
    exact le_trans h1 (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show (10 : ℕ) ^ 94 ≤ k by omega)) (by norm_num))
  have hH_sum := regionII_H_off_sum_le (by omega) hr1_ge500 a ha_le_smax hbase_H hk_big
  dsimp only at hH_sum
  have hmul := mul_le_mul_of_nonneg_right hH_sum (show 0 ≤ 2 * Real.exp (3001 * s) by positivity)
  linarith only [hmul]

end ChiGnpE2E
