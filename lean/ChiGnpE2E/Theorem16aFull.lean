module

public import ChiGnpE2E.V3Window52
public import ChiGnpE2E.V3Unexposed
public import ChiGnpE2E.Theorem17aAttainment
import Mathlib.Tactic

/-!
# Theorem 1.6(a) in Full: Unconditional Trichotomy and Concentration Criterion for `1 ≤ p ln n ≤ 4`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Closes the unformalized middle supply band `√n / (ln n)^4 < μ ≤ n / (ln n)^50` of Theorem 1.6(a)
in Paper 13 v4 — and in fact proves the FULL, UNCONDITIONAL Theorem 1.6(a) across ALL supplies `μ`
with one common deterministic centre `z_n` for both `G(n, p)` and `G(n, ⌊p N⌋)`:

1. When `H = 1 / (-ln(1 - p)) > (ln n) / 2`, we have `T_a = O((ln n)^{-5/2})`, so `R_a = T_a² / μ → 0`
   and `σ_n → 0` unconditionally, and `v3_unexposed_two_point` yields two-point concentration on
   `{⌊v3Z0 + 1/2⌋, ⌊v3Z0 + 1/2⌋ + 1}` in both models.
2. When `H ≤ (ln n) / 2`, the two-layer engine (`V3Window52`, `V3GaussianZkRk`) applies with ZERO
   restriction on `μ`, and `p ln n ≤ 4` forces `σ_tot² - σ_n² = O((ln n)^{-9/2}) → 0`, so `σ_tot`
   and `σ_n` have identical limits (and ratio `→ 1` when diverging).

Exported flagship theorems:
- `main_thm_1_6a_full_trichotomy`: complete trichotomy for all `1 ≤ p ln n ≤ 4` and all subsequences `φ`
  (no condition on `μ`).
- `main_thm_1_6a_full_concentration_iff`: bounded-support concentration iff `σ_n → 0` in both models
  (no condition on `μ`).
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical

/-! ### Part 1: Elementary helper lemmas -/

/-- `stdNormalCDF` is strictly increasing: if `a < b`, then `stdNormalCDF a < stdNormalCDF b`. -/
lemma stdNormalCDF_strictMono {a b : ℝ} (hab : a < b) : stdNormalCDF a < stdNormalCDF b := by
  rw [stdNormalCDF_eq_gaussianReal, stdNormalCDF_eq_gaussianReal]
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by linarith [Set.mem_Iic.mp h1, Set.mem_Ioc.mp h2]
  have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab.le
  have hfin : (ProbabilityTheory.gaussianReal 0 1) (Set.Iic b) ≠ ⊤ := measure_ne_top _ _
  have hpos : 0 < (ProbabilityTheory.gaussianReal 0 1) (Set.Ioc a b) := by
    by_contra h0
    push Not at h0
    have heq0 : (ProbabilityTheory.gaussianReal 0 1) (Set.Ioc a b) = 0 := nonpos_iff_eq_zero.mp h0
    have hvol := ProbabilityTheory.gaussianReal_absolutelyContinuous' 0
      (one_ne_zero : (1 : NNReal) ≠ 0) heq0
    rw [Real.volume_Ioc] at hvol
    have hba : 0 < b - a := sub_pos.mpr hab
    exact (ENNReal.ofReal_pos.mpr hba).ne' hvol
  have hlt : (ProbabilityTheory.gaussianReal 0 1) (Set.Iic a)
      < (ProbabilityTheory.gaussianReal 0 1) (Set.Iic b) := by
    rw [← hunion, measure_union hdisj measurableSet_Ioc]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
  exact ENNReal.toReal_strict_mono hfin hlt

/-- Any sequence `1 ≤ p n * log n ≤ 4` lies in `V3Range p`. -/
lemma v3Range_of_narrow {p : ℕ → ℝ}
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4) : V3Range p := by
  refine ⟨hp_lo, ?_⟩
  have hL : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogL : Tendsto (fun n => Real.log (v3L n)) atTop atTop := Real.tendsto_log_atTop.comp hL
  refine squeeze_zero' ?_ ?_ (v3_loglog_div_log.const_mul 4 |>.trans (by rw [mul_zero]))
  · filter_upwards [hp_lo, hL.eventually_gt_atTop 0, hlogL.eventually_gt_atTop 0] with n h1 h2 h3
    have hp0 : 0 ≤ p n := by
      by_contra h; push Not at h
      have : p n * Real.log (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le h2.le
      linarith
    exact mul_nonneg hp0 h3.le
  · filter_upwards [hp_hi, hL.eventually_gt_atTop 0, hlogL.eventually_gt_atTop 0] with n h1 h2 h3
    have hp4 : p n ≤ 4 / Real.log (n : ℝ) := (le_div_iff₀ h2).mpr h1
    have hmul := mul_le_mul_of_nonneg_right hp4 h3.le
    refine hmul.trans_eq ?_
    change 4 / Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) = 4 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
    ring

/-- Splitting convergence along `A` and `Aᶜ`: to prove `Tendsto f atTop (𝓝 L)`, it suffices
to prove convergence along every strictly increasing subsequence staying inside `A`, and every
strictly increasing subsequence staying inside `Aᶜ`. -/
lemma tendsto_of_split_strictMono {f : ℕ → ℝ} (A : Set ℕ) {L : ℝ}
    (hA : ∀ ψ : ℕ → ℕ, StrictMono ψ → (∀ k, ψ k ∈ A) → Tendsto (fun k => f (ψ k)) atTop (𝓝 L))
    (hAc : ∀ ψ : ℕ → ℕ, StrictMono ψ → (∀ k, ψ k ∉ A) → Tendsto (fun k => f (ψ k)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hcon
  have hbad : ∀ M : ℕ, ∃ n : ℕ, M < n ∧ ε ≤ dist (f n) L := by
    intro M
    by_contra hall; push Not at hall
    apply hcon
    filter_upwards [eventually_gt_atTop M] with n hn using hall n hn
  let ψ : ℕ → ℕ := Nat.rec (hbad 0).choose (fun _ prev => (hbad prev).choose)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k => (hbad (ψ k)).choose_spec.1
  have hψ_far : ∀ k, ε ≤ dist (f (ψ k)) L := by
    intro k; cases k with
    | zero => exact (hbad 0).choose_spec.2
    | succ k => exact (hbad (ψ k)).choose_spec.2
  by_cases hinf : ∀ K : ℕ, ∃ k ≥ K, ψ k ∈ A
  · let χ : ℕ → ℕ := Nat.rec (hinf 0).choose (fun _ prev => (hinf (prev + 1)).choose)
    have hχ_mono : StrictMono χ := strictMono_nat_of_lt_succ fun m => by
      change χ m < (hinf (χ m + 1)).choose
      have := (hinf (χ m + 1)).choose_spec.1; omega
    have hχ_A : ∀ m, ψ (χ m) ∈ A := by
      intro m; cases m with
      | zero => exact (hinf 0).choose_spec.2
      | succ m => exact (hinf (χ m + 1)).choose_spec.2
    have hlim := Metric.tendsto_nhds.mp (hA (ψ ∘ χ) (hψ_mono.comp hχ_mono) hχ_A) ε hε
    obtain ⟨m, hm⟩ := hlim.exists
    dsimp only [Function.comp_apply] at hm
    linarith [hψ_far (χ m), hm]
  · push Not at hinf
    obtain ⟨K, hK⟩ := hinf
    have hshift : StrictMono (fun m => m + K) := fun _ _ hab => Nat.add_lt_add_right hab K
    have hlim := Metric.tendsto_nhds.mp
      (hAc (fun m => ψ (m + K)) (hψ_mono.comp hshift) (fun m => hK (m + K) (Nat.le_add_left K m)))
      ε hε
    obtain ⟨m, hm⟩ := hlim.exists
    linarith [hψ_far (m + K), hm]

/-- Rounded normal CDF integral equals `stdNormalCDF ((i - u) / t)`. -/
lemma integral_rounded_eq_stdNormalCDF {t : ℝ} (ht : 0 < t) (u : ℝ) (i : ℤ) :
    ∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x = stdNormalCDF (((i : ℝ) - u) / t) := by
  unfold stdNormalCDF
  have hset : ({x : ℝ | ⌈u + t * x⌉ ≤ i} : Set ℝ) = Set.Iic (((i : ℝ) - u) / t) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · intro h
      have h1 : u + t * x ≤ (i : ℝ) := Int.ceil_le.mp h
      rw [le_div_iff₀ ht]; linarith
    · intro h
      rw [le_div_iff₀ ht] at h
      exact Int.ceil_le.mpr (by linarith)
  rw [hset]

/-! ### Part 2: Analytic Comparison of `σ_tot` vs `σ_n` and Behaviour When `H > L / 2` -/

/-- For `1 ≤ p ln n ≤ 4`, `0 ≤ v3TwoLayerSigma n (p n) - v3Sigma n (p n) → 0`. -/
theorem v3_narrow_sigmaTot_sub_sigmaOne_zero {p : ℕ → ℝ}
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4) :
    (∀ᶠ n : ℕ in atTop, v3Sigma n (p n) ≤ v3TwoLayerSigma n (p n)) ∧
    Tendsto (fun n => v3TwoLayerSigma n (p n) - v3Sigma n (p n)) atTop (𝓝 0) := by
  have hR := v3Range_of_narrow hp_lo hp_hi
  have hL : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hle : ∀ᶠ n : ℕ in atTop, v3Sigma n (p n) ≤ v3TwoLayerSigma n (p n) := by
    filter_upwards [hR.facts.1] with n ⟨hL110, hp0, hp1, hHlo, hHhi, hLn⟩
    have hL4 : (10 ^ 4 : ℝ) ≤ v3L n := le_trans (by norm_num) hL110
    have hLpos : 0 < v3L n := by linarith
    have hHlo' : 100 * Real.log (v3L n) ≤ v3H (p n) := (le_max_right _ _).trans hHlo
    have hloc := v3ACut_location_bounds hL4 hp0 hp1 hHlo' (by linarith) hLn
    have hsb := v3S0_and_v3D_bounds hL4 hp0 hp1 hHlo' (by linarith)
    have hlogLpos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
    have hμa_pos : 0 < v3Mu n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) hloc.2.1.1
    have hTpos : 0 < v3TwoLayerT n (p n) := by
      unfold v3TwoLayerT
      have := lt_of_lt_of_le (by positivity : (0 : ℝ) < 100 * (v3L n) ^ 4) hLn
      have := v3H_pos hp0 (by linarith)
      positivity
    have hTa_pos : 0 < v3TProxy n (p n) (v3ACut n (p n)) :=
      lt_of_lt_of_le (by positivity) (hloc.2.2.2.2.1 (v3ACut n (p n)) (by simp)).1
    have hDpos : 0 < v3D n (p n) := by
      linarith [(v3_s0_D_pos_of_norm hL4 hp0 hp1 hHlo' (by linarith)).2.2.1]
    have hlog1p : 0 ≤ Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n))) :=
      Real.log_nonneg (by linarith [div_pos hTa_pos hμa_pos])
    unfold v3Sigma v3RhoProxy v3TwoLayerSigma v3TwoLayerA
    refine div_le_div_of_nonneg_right ?_ hDpos.le
    have hrew : Real.sqrt (v3Mu n (p n) (v3ACut n (p n)))
          * Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)))
        = Real.sqrt (v3Mu n (p n) (v3ACut n (p n))
          * (Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)))) ^ 2) := by
      rw [Real.sqrt_mul hμa_pos.le, Real.sqrt_sq hlog1p]
    rw [hrew]
    refine Real.sqrt_le_sqrt ?_
    have hnn : 0 ≤ v3Mu n (p n) (v3ACut n (p n) - 1) *
        (Real.log (1 + v3TProxy n (p n) (v3ACut n (p n) - 1)
          / v3Mu n (p n) (v3ACut n (p n) - 1))) ^ 2 :=
      mul_nonneg (v3Mu_nonneg _ _ (by linarith)) (sq_nonneg _)
    linarith
  refine ⟨hle, ?_⟩
  -- Bound `v3TwoLayerSigma - v3Sigma ≤ √(termB) / D ≤ O(1 / L)`
  have hzero : Tendsto (fun n => 5 * Real.exp 10 / v3L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · filter_upwards [hle] with n hn; linarith
  · filter_upwards [hR.facts.1, hp_hi] with n ⟨hL110, hp0, hp1, hHlo, hHhi, hLn⟩ hp4
    have hL4 : (10 ^ 4 : ℝ) ≤ v3L n := le_trans (by norm_num) hL110
    have hLpos : 0 < v3L n := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
    have hHlo' : 100 * Real.log (v3L n) ≤ v3H (p n) := (le_max_right _ _).trans hHlo
    have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
    have hloc := v3ACut_location_bounds hL4 hp0 hp1 hHlo' (by linarith) hLn
    have hsb := v3S0_and_v3D_bounds hL4 hp0 hp1 hHlo' (by linarith)
    have hlogLpos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
    have hμa_pos : 0 < v3Mu n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) hloc.2.1.1
    have hs0_pos : 0 < v3S0 n (p n) := by linarith [(v3_s0_D_pos_of_norm hL4 hp0 hp1 hHlo' (by linarith)).2.1]
    have hμb_pos : 0 < v3Mu n (p n) (v3ACut n (p n) - 1) := lt_of_lt_of_le (by positivity) hloc.2.2.1.1
    have hTpos : 0 < v3TwoLayerT n (p n) := by unfold v3TwoLayerT; positivity
    have hTa_pos : 0 < v3TProxy n (p n) (v3ACut n (p n)) :=
      lt_of_lt_of_le (by positivity) (hloc.2.2.2.2.1 (v3ACut n (p n)) (by simp)).1
    have hTb_bds := hloc.2.2.2.2.1 (v3ACut n (p n) - 1) (by simp)
    have hTb_pos : 0 < v3TProxy n (p n) (v3ACut n (p n) - 1) := lt_of_lt_of_le (by positivity) hTb_bds.1
    -- `H ≥ L / 5` and `4 H ≥ L - 8` since `p ≤ 4 / L`
    have hq_ub : v3q (p n) ≤ 4 / v3L n + 16 / (v3L n) ^ 2 := by
      have hp_le : p n ≤ 4 / v3L n := (le_div_iff₀ hLpos).mpr hp4
      have h1 := v3q_le_p_add_sq hp0.le hp1
      have h2 : (p n) ^ 2 ≤ (4 / v3L n) ^ 2 := pow_le_pow_left₀ hp0.le hp_le 2
      rw [div_pow] at h2; norm_num at h2; linarith
    have h4H_ge : v3L n - 8 ≤ 4 * v3H (p n) := by
      have hq_pos := v3q_pos hp0 (by linarith)
      have hqH : v3q (p n) * v3H (p n) = 1 := by unfold v3H; field_simp [hq_pos.ne']
      have h1 : (v3L n - 8) * (4 / v3L n + 16 / (v3L n) ^ 2) ≤ 4 := by
        have hrew : (v3L n - 8) * (4 / v3L n + 16 / (v3L n) ^ 2)
            = 4 - 16 / v3L n - 128 / (v3L n) ^ 2 := by field_simp [hLpos.ne']; ring
        rw [hrew]; linarith [div_pos (by norm_num : (0 : ℝ) < 16) hLpos,
          div_pos (by norm_num : (0 : ℝ) < 128) (pow_pos hLpos 2)]
      have h2 : (v3L n - 8) * v3q (p n) ≤ 4 :=
        (mul_le_mul_of_nonneg_left hq_ub (by linarith)).trans h1
      have h3 := mul_le_mul_of_nonneg_right h2 hHpos.le
      rw [mul_assoc, hqH, mul_one] at h3; exact h3
    have hH_ge : v3L n / 5 ≤ v3H (p n) := by linarith
    have hD_ge : (1 / 5 : ℝ) * (v3L n) ^ 3 ≤ v3D n (p n) := by
      have hlog_sm : Real.log (v3L n) ≤ v3L n / 100 := by
        have := Real.log_le_sub_one_of_pos (show 0 < v3L n / 1000 by positivity)
        have h1000 : Real.log 1000 ≤ 7 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [h7]; calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
            _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
        have heq : Real.log (v3L n) = Real.log (v3L n / 1000) + Real.log 1000 := by
          rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
        linarith
      have h1 : (9 / 10 : ℝ) * v3L n ≤ v3L n - 3 * Real.log (v3L n) := by linarith
      have h2 : (81 / 100 : ℝ) * (v3L n) ^ 2 ≤ (v3L n - 3 * Real.log (v3L n)) ^ 2 := by nlinarith
      nlinarith [hsb.2.2.2.2.1]
    have hDpos : 0 < v3D n (p n) := lt_of_lt_of_le (by positivity) hD_ge
    -- `√(termA + termB) - √(termA) ≤ √(termB)`
    set termA := v3Mu n (p n) (v3ACut n (p n))
      * (Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)))) ^ 2
    set termB := v3Mu n (p n) (v3ACut n (p n) - 1)
      * (Real.log (1 + v3TProxy n (p n) (v3ACut n (p n) - 1) / v3Mu n (p n) (v3ACut n (p n) - 1))) ^ 2
    have htermA_nn : 0 ≤ termA := by positivity
    have htermB_nn : 0 ≤ termB := by positivity
    have hsqrt_sub : Real.sqrt (termA + termB) - Real.sqrt termA ≤ Real.sqrt termB := by
      have h1 : Real.sqrt (termA + termB) ≤ Real.sqrt termA + Real.sqrt termB := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt htermA_nn, Real.sq_sqrt htermB_nn]
        nlinarith [Real.sqrt_nonneg termA, Real.sqrt_nonneg termB]
      linarith
    have hsig_eq : v3TwoLayerSigma n (p n) - v3Sigma n (p n)
        = (Real.sqrt (termA + termB) - Real.sqrt termA) / v3D n (p n) := by
      unfold v3TwoLayerSigma v3TwoLayerA v3Sigma v3RhoProxy
      have hlog1p : 0 ≤ Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n))) :=
        Real.log_nonneg (by linarith [div_pos hTa_pos hμa_pos])
      have hrew : Real.sqrt (v3Mu n (p n) (v3ACut n (p n)))
            * Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)))
          = Real.sqrt termA := by
        dsimp only [termA]; rw [Real.sqrt_mul hμa_pos.le, Real.sqrt_sq hlog1p]
      rw [hrew, sub_div]
    rw [hsig_eq]
    -- Bound `termB ≤ e^12 * T * (T_b / μ_b) ≤ e^12 * (n e^{-2H} / L) * (L^4 e^{-2H}) = e^12 * n e^{-4H} * L^3 ≤ e^20 * L^3`
    have hB_ub : termB ≤ Real.exp 20 * (v3L n) ^ 3 := by
      have h1 : termB ≤ (v3TProxy n (p n) (v3ACut n (p n) - 1)) ^ 2 / v3Mu n (p n) (v3ACut n (p n) - 1) :=
        mu_sq_log_one_add_le_sq_div hμb_pos hTb_pos.le
      have h2 : (v3TProxy n (p n) (v3ACut n (p n) - 1)) ^ 2 / v3Mu n (p n) (v3ACut n (p n) - 1)
          = v3TProxy n (p n) (v3ACut n (p n) - 1)
            * (v3TProxy n (p n) (v3ACut n (p n) - 1) / v3Mu n (p n) (v3ACut n (p n) - 1)) := by ring
      rw [h2] at h1
      have h3 : v3TProxy n (p n) (v3ACut n (p n) - 1) ≤ Real.exp 12 * ((n : ℝ) * Real.exp (-2 * v3H (p n)) / v3L n) := by
        refine hTb_bds.2.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        unfold v3TwoLayerT
        have hH1 : 1 ≤ (v3H (p n)) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        rw [div_le_div_iff₀ (by positivity) hLpos]
        have hmul := mul_le_mul_of_nonneg_left hH1 (mul_pos (mul_pos hn_pos (Real.exp_pos (-2 * v3H (p n)))) hLpos).le
        linarith [show (n : ℝ) * Real.exp (-2 * v3H (p n)) * v3L n * (v3H (p n)) ^ (3 / 2 : ℝ)
            = (n : ℝ) * Real.exp (-2 * v3H (p n)) * (v3L n * (v3H (p n)) ^ (3 / 2 : ℝ)) by ring]
      have h4 := mul_le_mul h3 hloc.2.2.2.2.2 (by positivity) (by positivity)
      have hne4H : (n : ℝ) * Real.exp (-4 * v3H (p n)) ≤ Real.exp 8 := by
        rw [show (n : ℝ) = Real.exp (v3L n) from (Real.exp_log hn_pos).symm, ← Real.exp_add, Real.exp_le_exp]
        linarith
      have hprod : Real.exp 12 * ((n : ℝ) * Real.exp (-2 * v3H (p n)) / v3L n) * ((v3L n) ^ 4 * Real.exp (-2 * v3H (p n)))
          = Real.exp 12 * ((n : ℝ) * Real.exp (-4 * v3H (p n))) * (v3L n) ^ 3 := by
        have hex : Real.exp (-2 * v3H (p n)) * Real.exp (-2 * v3H (p n)) = Real.exp (-4 * v3H (p n)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hrew : Real.exp 12 * ((n : ℝ) * Real.exp (-2 * v3H (p n)) / v3L n) * ((v3L n) ^ 4 * Real.exp (-2 * v3H (p n)))
            = Real.exp 12 * ((n : ℝ) * (Real.exp (-2 * v3H (p n)) * Real.exp (-2 * v3H (p n)))) * ((v3L n) ^ 4 / v3L n) := by ring
        rw [hrew, hex]
        field_simp [hLpos.ne']
      calc termB ≤ _ := h1
        _ ≤ Real.exp 12 * ((n : ℝ) * Real.exp (-2 * v3H (p n)) / v3L n) * ((v3L n) ^ 4 * Real.exp (-2 * v3H (p n))) := h4
        _ = Real.exp 12 * ((n : ℝ) * Real.exp (-4 * v3H (p n))) * (v3L n) ^ 3 := hprod
        _ ≤ Real.exp 12 * Real.exp 8 * (v3L n) ^ 3 := by gcongr
        _ = Real.exp 20 * (v3L n) ^ 3 := by rw [← Real.exp_add]; norm_num
    -- So `√termB / D ≤ e^10 * L^{3/2} / (L^3 / 5) = 5 e^10 / L^{3/2} ≤ e^10 / L`
    have hsqrtB : Real.sqrt termB ≤ Real.exp 10 * (v3L n) ^ 2 := by
      refine (Real.sqrt_le_sqrt hB_ub).trans ?_
      rw [Real.sqrt_mul (Real.exp_pos _).le]
      have h1 : Real.sqrt (Real.exp 20) = Real.exp 10 := by
        rw [show Real.exp 20 = (Real.exp 10) ^ 2 by rw [← Real.exp_natCast_mul]; norm_num,
          Real.sqrt_sq (Real.exp_pos _).le]
      have h2 : Real.sqrt ((v3L n) ^ 3) ≤ (v3L n) ^ 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        have h3 : (v3L n) ^ 3 ≤ (v3L n) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        nlinarith [show ((v3L n) ^ 2) ^ 2 = (v3L n) ^ 4 by ring]
      rw [h1]; exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    calc (Real.sqrt (termA + termB) - Real.sqrt termA) / v3D n (p n)
        ≤ Real.sqrt termB / v3D n (p n) := div_le_div_of_nonneg_right hsqrt_sub hDpos.le
      _ ≤ (Real.exp 10 * (v3L n) ^ 2) / ((1 / 5 : ℝ) * (v3L n) ^ 3) :=
          div_le_div₀ (by positivity) hsqrtB (by positivity) hD_ge
      _ = 5 * Real.exp 10 / v3L n := by field_simp [hLpos.ne']

/-- On `{n : v3L n / 2 < v3H (p n)}` with `1 ≤ p ln n ≤ 4`, both `R_a = T_a² / μ_a → 0` and
`σ_n → 0` unconditionally (no restriction on `μ`). -/
theorem v3_narrow_H_gt_half_Ra_and_sigma_zero {p : ℕ → ℝ}
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hHgt : ∀ᶠ n : ℕ in l, v3L n / 2 < v3H (p n)) :
    Tendsto (fun n => v3RProxy n (p n) (v3ACut n (p n))) l (𝓝 0) ∧
    Tendsto (fun n => v3Sigma n (p n)) l (𝓝 0) := by
  have hR := v3Range_of_narrow hp_lo hp_hi
  have hL : Tendsto v3L l atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left hl
  have hlogL_div_L : Tendsto (fun n => Real.log (v3L n) / v3L n) l (𝓝 0) :=
    tendsto_logL_div_L_atTop.mono_left hl
  have hRa_ub : ∀ᶠ n : ℕ in l, 0 ≤ v3RProxy n (p n) (v3ACut n (p n)) ∧
      v3RProxy n (p n) (v3ACut n (p n)) ≤ Real.exp 24 * (Real.log (v3L n) / v3L n) ∧
      0 ≤ v3Sigma n (p n) ∧
      v3Sigma n (p n) ≤ Real.exp 12 * (Real.log (v3L n) / v3L n) := by
    filter_upwards [hR.facts.1.filter_mono hl, hHgt] with n ⟨hL110, hp0, hp1, hHlo, hHhi, hLn⟩ hHbig
    have hL4 : (10 ^ 4 : ℝ) ≤ v3L n := le_trans (by norm_num) hL110
    have hLpos : 0 < v3L n := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
    have hHlo' : 100 * Real.log (v3L n) ≤ v3H (p n) := (le_max_right _ _).trans hHlo
    have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
    have hloc := v3ACut_location_bounds hL4 hp0 hp1 hHlo' (by linarith) hLn
    have hsb := v3S0_and_v3D_bounds hL4 hp0 hp1 hHlo' (by linarith)
    have hlogLpos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
    have hμ_pos : 0 < v3Mu n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) hloc.2.1.1
    have hTa_bds := hloc.2.2.2.2.1 (v3ACut n (p n)) (by simp)
    have hTpos : 0 < v3TwoLayerT n (p n) := by unfold v3TwoLayerT; positivity
    have hTa_pos : 0 < v3TProxy n (p n) (v3ACut n (p n)) := lt_of_lt_of_le (by positivity) hTa_bds.1
    -- Since `H > L / 2`, `n * exp(-2H) < 1`, so `T ≤ 1 / L` and `T_a ≤ e^{12} / L`
    have hne2H : (n : ℝ) * Real.exp (-2 * v3H (p n)) ≤ 1 := by
      rw [show (n : ℝ) = Real.exp (v3L n) from (Real.exp_log hn_pos).symm, ← Real.exp_add, Real.exp_le_one_iff]
      linarith
    have hTa_le : v3TProxy n (p n) (v3ACut n (p n)) ≤ Real.exp 12 / v3L n := by
      refine hTa_bds.2.trans ?_
      rw [show Real.exp 12 / v3L n = Real.exp 12 * (1 / v3L n) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      unfold v3TwoLayerT
      have hH1 : 1 ≤ (v3H (p n)) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      rw [div_le_div_iff₀ (by positivity) hLpos]
      nlinarith
    have hRa_le : v3RProxy n (p n) (v3ACut n (p n)) ≤ Real.exp 24 * (Real.log (v3L n) / v3L n) := by
      unfold v3RProxy
      have h1 : (v3TProxy n (p n) (v3ACut n (p n))) ^ 2 ≤ Real.exp 24 / (v3L n) ^ 2 := by
        have := pow_le_pow_left₀ hTa_pos.le hTa_le 2
        rw [div_pow, ← Real.exp_natCast_mul] at this
        simpa [show (2 : ℝ) * 12 = 24 by norm_num] using this
      have h2 : (v3TProxy n (p n) (v3ACut n (p n))) ^ 2 / v3Mu n (p n) (v3ACut n (p n))
          ≤ (Real.exp 24 / (v3L n) ^ 2) / (1 / Real.log (v3L n)) :=
        div_le_div₀ (by positivity) h1 (one_div_pos.mpr hlogLpos) hloc.2.1.1
      refine h2.trans ?_
      have heq : (Real.exp 24 / (v3L n) ^ 2) / (1 / Real.log (v3L n))
          = Real.exp 24 * (Real.log (v3L n) / (v3L n) ^ 2) := by field_simp [hLpos.ne', hlogLpos.ne']
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact div_le_div_of_nonneg_left hlogLpos.le hLpos (by nlinarith)
    have hD_ge1 : 1 ≤ v3D n (p n) := by
      have hlog_sm : Real.log (v3L n) ≤ v3L n / 100 := by
        have := Real.log_le_sub_one_of_pos (show 0 < v3L n / 1000 by positivity)
        have h1000 : Real.log 1000 ≤ 7 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [h7]; calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
            _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
        have heq : Real.log (v3L n) = Real.log (v3L n / 1000) + Real.log 1000 := by
          rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
        linarith
      nlinarith [hsb.2.2.2.2.1]
    have hsig_nn : 0 ≤ v3Sigma n (p n) := by
      unfold v3Sigma v3RhoProxy
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.log_nonneg (by linarith [div_pos hTa_pos hμ_pos]))) (by linarith)
    have hsig_le : v3Sigma n (p n) ≤ Real.exp 12 * (Real.log (v3L n) / v3L n) := by
      unfold v3Sigma v3RhoProxy
      have hlog : Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)))
          ≤ v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)) := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)) by positivity)]
      have h1 : Real.sqrt (v3Mu n (p n) (v3ACut n (p n)))
            * Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)))
            / v3D n (p n)
          ≤ Real.sqrt (v3RProxy n (p n) (v3ACut n (p n))) := by
        have hlog_nn : 0 ≤ Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n))) :=
          Real.log_nonneg (by linarith [div_pos hTa_pos hμ_pos])
        refine (div_le_self (mul_nonneg (Real.sqrt_nonneg _) hlog_nn) hD_ge1).trans ?_
        have hmul := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (v3Mu n (p n) (v3ACut n (p n))))
        refine hmul.trans (le_of_eq ?_)
        unfold v3RProxy
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hTa_pos.le]
        have hsp : Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
        field_simp [hsp, hμ_pos.ne']
        exact Real.sq_sqrt hμ_pos.le
      refine h1.trans ?_
      have hRa_le2 : v3RProxy n (p n) (v3ACut n (p n)) ≤ (Real.exp 12 * (Real.log (v3L n) / v3L n)) ^ 2 := by
        unfold v3RProxy
        have h1' : (v3TProxy n (p n) (v3ACut n (p n))) ^ 2 ≤ Real.exp 24 / (v3L n) ^ 2 := by
          have := pow_le_pow_left₀ hTa_pos.le hTa_le 2
          rw [div_pow, ← Real.exp_natCast_mul] at this
          simpa [show (2 : ℝ) * 12 = 24 by norm_num] using this
        have h2' : (v3TProxy n (p n) (v3ACut n (p n))) ^ 2 / v3Mu n (p n) (v3ACut n (p n))
            ≤ (Real.exp 24 / (v3L n) ^ 2) / (1 / Real.log (v3L n)) :=
          div_le_div₀ (by positivity) h1' (one_div_pos.mpr hlogLpos) hloc.2.1.1
        refine h2'.trans ?_
        have hlog1 : 1 ≤ Real.log (v3L n) := by rw [Real.le_log_iff_exp_le hLpos]; linarith [Real.exp_one_lt_d9]
        have heq1 : (Real.exp 24 / (v3L n) ^ 2) / (1 / Real.log (v3L n))
            = Real.exp 24 * Real.log (v3L n) / (v3L n) ^ 2 := by field_simp [hLpos.ne', hlogLpos.ne']
        have heq2 : (Real.exp 12 * (Real.log (v3L n) / v3L n)) ^ 2
            = Real.exp 24 * (Real.log (v3L n)) ^ 2 / (v3L n) ^ 2 := by
          rw [mul_pow, div_pow, ← Real.exp_natCast_mul]
          push_cast; norm_num; ring
        rw [heq1, heq2]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le) (sq_nonneg _)
      exact (Real.sqrt_le_sqrt hRa_le2).trans_eq (Real.sqrt_sq (by positivity))
    exact ⟨by unfold v3RProxy; positivity, hRa_le, hsig_nn, hsig_le⟩
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlogL_div_L.const_mul (Real.exp 24))
      (hRa_ub.mono fun _ h => h.1) (hRa_ub.mono fun _ h => h.2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlogL_div_L.const_mul (Real.exp 12))
      (hRa_ub.mono fun _ h => h.2.2.1) (hRa_ub.mono fun _ h => h.2.2.2)⟩

/-! ### Part 3: Full Unconditional Theorem 1.6(a) -/

/-- Canonical common deterministic centre for Theorem 1.6(a) across all `1 ≤ p ln n ≤ 4`. -/
noncomputable def v3FullCenter (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  if v3H (p n) ≤ v3L n / 2 then v3TLCenter n (p n) else v3Z0 n (p n)

/-- Canonical common two-point colour for Theorem 1.6(a) when `σ_n → 0`. -/
noncomputable def v3FullColor (p : ℕ → ℝ) (n : ℕ) : ℕ :=
  if v3H (p n) ≤ v3L n / 2 then Nat.floor (v3TLCenter n (p n) + 1 / 2)
  else (⌊v3Z0 n (p n) + 1 / 2⌋).toNat

/-- **Theorem 1.6(a), FULL UNCONDITIONAL TRICHOTOMY (no restriction on `μ`):**
For ANY sequence `p` with `1 ≤ p n * ln n ≤ 4`, there exist deterministic reals `z_n` (common to
both `G(n, p)` and `G(n, ⌊p N⌋)`) such that along EVERY subsequence `φ → ∞` (with NO condition
on `μ` — covering small, middle, and large supply simultaneously!):
1. If `σ_n → 0`, then `χ ∈ {k_j, k_j + 1}` whp in both models with the same `k_j`.
2. If `σ_n → t ∈ (0, ∞)` and `z_n - ⌊z_n⌋ → u`, then `χ - ⌊z_n⌋ ⇒ ⌈u + t Z⌉` in both models.
3. If `σ_n → ∞`, then `(χ - z_n) / σ_n ⇒ N(0, 1)` in both models. -/
theorem main_thm_1_6a_full_trichotomy (p : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4) :
    ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      (Tendsto (fun j => v3Sigma (φ j) (p (φ j))) atTop (𝓝 0) → ∃ k : ℕ → ℕ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
          atTop (𝓝 1) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
          atTop (𝓝 1)) ∧
      (∀ t u : ℝ, 0 < t → Tendsto (fun j => v3Sigma (φ j) (p (φ j))) atTop (𝓝 t) →
        Tendsto (fun j => z (φ j) - (⌊z (φ j)⌋ : ℝ)) atTop (𝓝 u) → ∀ i : ℤ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
          (𝓝 (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x)) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
          (𝓝 (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x))) ∧
      (Tendsto (fun j => v3Sigma (φ j) (p (φ j))) atTop atTop → ∀ x : ℝ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / v3Sigma (φ j) (p (φ j)) ≤ x)) atTop
          (𝓝 (stdNormalCDF x)) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / v3Sigma (φ j) (p (φ j)) ≤ x)) atTop
          (𝓝 (stdNormalCDF x))) := by
  have hR := v3Range_of_narrow hp_lo hp_hi
  have hp_nar : V3Narrow p := hp_lo.and hp_hi
  have hdiff := v3_narrow_sigmaTot_sub_sigmaOne_zero hp_lo hp_hi
  refine ⟨v3FullCenter p, fun φ hφ => ⟨?_, ?_, ?_⟩⟩
  · -- Branch 1: `σ_n → 0`
    intro hσ0
    refine ⟨fun j => v3FullColor p (φ j), ?_, ?_⟩
    · -- G(n, p)
      refine tendsto_of_split_strictMono {j : ℕ | v3H (p (φ j)) ≤ v3L (φ j) / 2} (fun ψ hψ hA => ?_) (fun ψ hψ hAc => ?_)
      · have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.comp hψ.tendsto_atTop
        have Q := hR.seq hφψ (Eventually.of_forall hA)
        have hσtot : Tendsto (fun m => v3TwoLayerSigma (φ (ψ m)) (p (φ (ψ m)))) atTop (𝓝 0) := by
          have h1 := (hσ0.comp hψ.tendsto_atTop).add (hdiff.2.comp hφψ)
          simpa using h1
        refine (v3_two_point_law Q hσtot V3Model.gnp).congr fun m => ?_
        have hcol : v3FullColor p (φ (ψ m)) = Nat.floor (v3TLCenter (φ (ψ m)) (p (φ (ψ m))) + 1 / 2) := by
          unfold v3FullColor; exact ite_eq_left (hA m)
        simp only [Function.comp_apply, v3Prob, hcol]
      · have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.comp hψ.tendsto_atTop
        have hHgt : ∀ᶠ n in Filter.map (φ ∘ ψ) atTop, v3L n / 2 < v3H (p n) :=
          eventually_map.mpr (Eventually.of_forall fun m => lt_of_not_ge (hAc m))
        have hRa := (v3_narrow_H_gt_half_Ra_and_sigma_zero hp_lo hp_hi hφψ hHgt).1
        have hun := tendsto_map'_iff.mp (v3_unexposed_two_point hp_nar hφψ hRa false)
        have h1 := hun.const_sub 1; rw [sub_zero] at h1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
        · filter_upwards [hφψ.eventually hR.facts.1] with m ⟨_, hp0, hp1, _, _, _⟩
          change 0 < p (φ (ψ m)) at hp0; change p (φ (ψ m)) ≤ 1 / 2 at hp1
          have hcol : v3FullColor p (φ (ψ m)) = (⌊v3Z0 (φ (ψ m)) (p (φ (ψ m))) + 1 / 2⌋).toNat := by
            unfold v3FullColor; exact ite_eq_right (hAc m)
          change 1 - gnpProb (φ (ψ m)) (p (φ (ψ m))) _ ≤ gnpProb (φ (ψ m)) (p (φ (ψ m))) _
          rw [← gnpProb_compl (p (φ (ψ m))), hcol]
          refine gnpProb_mono hp0.le (by linarith [hp1]) fun G hG => ?_
          have hc : ((G.chromaticNumber.toNat : ℕ) : ℕ∞) = G.chromaticNumber := v3ChiReal_coe G
          rw [← hc]
          unfold v3Chi at hG; dsimp only [Function.comp_apply] at hG
          have h2 : G.chromaticNumber.toNat = (⌊v3Z0 (φ (ψ m)) (p (φ (ψ m))) + 1 / 2⌋).toNat ∨
              G.chromaticNumber.toNat = (⌊v3Z0 (φ (ψ m)) (p (φ (ψ m))) + 1 / 2⌋).toNat + 1 := by omega
          exact h2.imp (congrArg _) (congrArg _)
        · filter_upwards [hφψ.eventually hR.facts.1] with m ⟨_, hp0, hp1, _, _, _⟩
          change 0 < p (φ (ψ m)) at hp0; change p (φ (ψ m)) ≤ 1 / 2 at hp1
          exact gnpProb_le_one hp0.le (by linarith [hp1]) _
    · -- G(n, m)
      refine tendsto_of_split_strictMono {j : ℕ | v3H (p (φ j)) ≤ v3L (φ j) / 2} (fun ψ hψ hA => ?_) (fun ψ hψ hAc => ?_)
      · have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.comp hψ.tendsto_atTop
        have Q := hR.seq hφψ (Eventually.of_forall hA)
        have hσtot : Tendsto (fun m => v3TwoLayerSigma (φ (ψ m)) (p (φ (ψ m)))) atTop (𝓝 0) := by
          have h1 := (hσ0.comp hψ.tendsto_atTop).add (hdiff.2.comp hφψ)
          simpa using h1
        refine (v3_two_point_law Q hσtot V3Model.gnm).congr fun m => ?_
        have hcol : v3FullColor p (φ (ψ m)) = Nat.floor (v3TLCenter (φ (ψ m)) (p (φ (ψ m))) + 1 / 2) := by
          unfold v3FullColor; exact ite_eq_left (hA m)
        simp only [Function.comp_apply, v3Prob, v3EdgeCount, hcol]
      · have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.comp hψ.tendsto_atTop
        have hHgt : ∀ᶠ n in Filter.map (φ ∘ ψ) atTop, v3L n / 2 < v3H (p n) :=
          eventually_map.mpr (Eventually.of_forall fun m => lt_of_not_ge (hAc m))
        have hRa := (v3_narrow_H_gt_half_Ra_and_sigma_zero hp_lo hp_hi hφψ hHgt).1
        have hun := tendsto_map'_iff.mp (v3_unexposed_two_point hp_nar hφψ hRa true)
        have h1 := hun.const_sub 1; rw [sub_zero] at h1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
        · filter_upwards [hφψ.eventually hR.facts.1] with m ⟨_, hp0, hp1, _, _, _⟩
          have hcol : v3FullColor p (φ (ψ m)) = (⌊v3Z0 (φ (ψ m)) (p (φ (ψ m))) + 1 / 2⌋).toNat := by
            unfold v3FullColor; exact ite_eq_right (hAc m)
          have hp1' : p (φ (ψ m)) ≤ 1 := by change p (φ (ψ m)) ≤ 1 / 2 at hp1; linarith
          have hfl : Nat.floor (p (φ (ψ m)) * ((φ (ψ m)).choose 2 : ℝ)) ≤ (φ (ψ m)).choose 2 :=
            Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hp1')
          change 1 - gnmProb (φ (ψ m)) (Nat.floor (p (φ (ψ m)) * ((φ (ψ m)).choose 2 : ℝ))) _
            ≤ gnmProb (φ (ψ m)) (Nat.floor (p (φ (ψ m)) * ((φ (ψ m)).choose 2 : ℝ))) _
          rw [← gnmProb_compl hfl, hcol]
          refine gnmProb_mono _ _ fun G hG => ?_
          have hc : ((G.chromaticNumber.toNat : ℕ) : ℕ∞) = G.chromaticNumber := v3ChiReal_coe G
          rw [← hc]
          unfold v3Chi at hG; dsimp only [Function.comp_apply] at hG
          have h2 : G.chromaticNumber.toNat = (⌊v3Z0 (φ (ψ m)) (p (φ (ψ m))) + 1 / 2⌋).toNat ∨
              G.chromaticNumber.toNat = (⌊v3Z0 (φ (ψ m)) (p (φ (ψ m))) + 1 / 2⌋).toNat + 1 := by omega
          exact h2.imp (congrArg _) (congrArg _)
        · filter_upwards [hφψ.eventually hR.facts.1] with m ⟨_, hp0, hp1, _, _, _⟩
          have hp1' : p (φ (ψ m)) ≤ 1 := by change p (φ (ψ m)) ≤ 1 / 2 at hp1; linarith
          exact gnmProb_le_one (Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hp1')) _
  · -- Branch 2: `σ_n → t > 0` and `fract z → u`
    intro t u ht hσt hu i
    -- Since `σ_n → t > 0`, eventually `H ≤ L / 2`!
    have hHle : ∀ᶠ j in atTop, v3H (p (φ j)) ≤ v3L (φ j) / 2 := by
      by_contra hnot
      have hfreq : ∀ M : ℕ, ∃ j ≥ M, v3L (φ j) / 2 < v3H (p (φ j)) := by
        intro M; by_contra hall; push Not at hall
        exact hnot (eventually_atTop.mpr ⟨M, hall⟩)
      let ψ : ℕ → ℕ := Nat.rec (hfreq 0).choose (fun _ prev => (hfreq (prev + 1)).choose)
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m => by
        change ψ m < (hfreq (ψ m + 1)).choose
        have := (hfreq (ψ m + 1)).choose_spec.1; omega
      have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.comp hψ_mono.tendsto_atTop
      have hHgt : ∀ᶠ n in Filter.map (φ ∘ ψ) atTop, v3L n / 2 < v3H (p n) :=
        eventually_map.mpr (Eventually.of_forall fun m => by
          cases m with
          | zero => exact (hfreq 0).choose_spec.2
          | succ m => exact (hfreq (ψ m + 1)).choose_spec.2)
      have hσ0 := tendsto_map'_iff.mp (v3_narrow_H_gt_half_Ra_and_sigma_zero hp_lo hp_hi hφψ hHgt).2
      have hσt' := hσt.comp hψ_mono.tendsto_atTop
      exact ht.ne' (tendsto_nhds_unique hσt' hσ0)
    have Q := hR.seq hφ hHle
    have hσtot : Tendsto (fun j => v3TwoLayerSigma (φ j) (p (φ j))) atTop (𝓝 t) := by
      have h1 := hσt.add (hdiff.2.comp hφ)
      simpa using h1
    have hu' : Tendsto (fun j => Int.fract (v3TLCenter (φ j) (p (φ j)))) atTop (𝓝 u) := by
      refine hu.congr' ?_
      filter_upwards [hHle] with j hj
      unfold v3FullCenter Int.fract; rw [ite_eq_left hj]
    rw [integral_rounded_eq_stdNormalCDF ht u i]
    constructor
    · refine (v3_rounded_law Q ht hσtot hu' V3Model.gnp i).congr' ?_
      filter_upwards [hHle] with j hj
      unfold v3FullCenter v3Prob; rw [ite_eq_left hj]
    · refine (v3_rounded_law Q ht hσtot hu' V3Model.gnm i).congr' ?_
      filter_upwards [hHle] with j hj
      unfold v3FullCenter v3Prob v3EdgeCount; rw [ite_eq_left hj]
  · -- Branch 3: `σ_n → ∞`
    intro hσinf x
    have hHle : ∀ᶠ j in atTop, v3H (p (φ j)) ≤ v3L (φ j) / 2 := by
      by_contra hnot
      have hfreq : ∀ M : ℕ, ∃ j ≥ M, v3L (φ j) / 2 < v3H (p (φ j)) := by
        intro M; by_contra hall; push Not at hall
        exact hnot (eventually_atTop.mpr ⟨M, hall⟩)
      let ψ : ℕ → ℕ := Nat.rec (hfreq 0).choose (fun _ prev => (hfreq (prev + 1)).choose)
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m => by
        change ψ m < (hfreq (ψ m + 1)).choose
        have := (hfreq (ψ m + 1)).choose_spec.1; omega
      have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.comp hψ_mono.tendsto_atTop
      have hHgt : ∀ᶠ n in Filter.map (φ ∘ ψ) atTop, v3L n / 2 < v3H (p n) :=
        eventually_map.mpr (Eventually.of_forall fun m => by
          cases m with
          | zero => exact (hfreq 0).choose_spec.2
          | succ m => exact (hfreq (ψ m + 1)).choose_spec.2)
      have hσ0 := tendsto_map'_iff.mp (v3_narrow_H_gt_half_Ra_and_sigma_zero hp_lo hp_hi hφψ hHgt).2
      obtain ⟨m, hm1, hm2⟩ := (((hσinf.comp hψ_mono.tendsto_atTop).eventually_ge_atTop 1).and
        (hσ0.eventually (Iio_mem_nhds one_pos))).exists
      simp only [Function.comp_apply] at hm1 hm2; linarith
    have Q := hR.seq hφ hHle
    have hσtot : Tendsto (fun j => v3TwoLayerSigma (φ j) (p (φ j))) atTop atTop :=
      tendsto_atTop_mono' atTop (hφ.eventually hdiff.1) hσinf
    -- `v3Sigma / v3TwoLayerSigma → 1`
    have hrat : Tendsto (fun j => v3Sigma (φ j) (p (φ j)) / v3TwoLayerSigma (φ j) (p (φ j))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun j => (v3TwoLayerSigma (φ j) (p (φ j)) - v3Sigma (φ j) (p (φ j)))
          / v3TwoLayerSigma (φ j) (p (φ j))) atTop (𝓝 0) :=
        (hdiff.2.comp hφ).div_atTop hσtot
      have h2 := h1.const_sub 1; rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [hσtot.eventually_gt_atTop 0] with j hj
      field_simp [hj.ne']; ring
    -- Transfer `v3_gaussian_law` from `σ_tot` to `σ_n` using 1-Lipschitzness `stdNormalCDF_sub_le_abs`
    have htrans : ∀ M : V3Model,
        Tendsto (fun j => v3Prob M (φ j) (p (φ j)) (fun G =>
          ((G.chromaticNumber.toNat : ℝ) - v3FullCenter p (φ j)) / v3Sigma (φ j) (p (φ j)) ≤ x))
          atTop (𝓝 (stdNormalCDF x)) := by
      intro M
      rw [Metric.tendsto_nhds]
      intro ε hε
      set δ := ε / 4
      have hδ : 0 < δ := by positivity
      have hlo := (v3_gaussian_law Q hσtot M (x - δ)).eventually (Metric.ball_mem_nhds _ hδ)
      have hhi := (v3_gaussian_law Q hσtot M (x + δ)).eventually (Metric.ball_mem_nhds _ hδ)
      have hx_rat : Tendsto (fun j => x * (v3Sigma (φ j) (p (φ j)) / v3TwoLayerSigma (φ j) (p (φ j)))) atTop (𝓝 x) := by
        simpa using hrat.const_mul x
      filter_upwards [hlo, hhi, hHle, hσinf.eventually_gt_atTop 0, hσtot.eventually_gt_atTop 0,
        Q.base, hx_rat.eventually (Ioo_mem_nhds (show x - δ < x by linarith) (show x < x + δ by linarith))]
        with j h1 h2 hjH hσ1p hσ2p B hxr
      have hzc : v3FullCenter p (φ j) = v3TLCenter (φ j) (p (φ j)) := by unfold v3FullCenter; exact ite_eq_left hjH
      have hband : (x - δ) * v3TwoLayerSigma (φ j) (p (φ j)) ≤ x * v3Sigma (φ j) (p (φ j)) ∧
          x * v3Sigma (φ j) (p (φ j)) ≤ (x + δ) * v3TwoLayerSigma (φ j) (p (φ j)) := by
        have hl := mul_le_mul_of_nonneg_right hxr.1.le hσ2p.le
        have hr := mul_le_mul_of_nonneg_right hxr.2.le hσ2p.le
        have heq : x * (v3Sigma (φ j) (p (φ j)) / v3TwoLayerSigma (φ j) (p (φ j))) * v3TwoLayerSigma (φ j) (p (φ j))
            = x * v3Sigma (φ j) (p (φ j)) := by field_simp [hσ2p.ne']
        exact ⟨by linarith, by linarith⟩
      have hmono_lo : v3Prob M (φ j) (p (φ j)) (fun G => v3ChiReal G ≤ v3TLCenter (φ j) (p (φ j)) + (x - δ) * v3TwoLayerSigma (φ j) (p (φ j)))
          ≤ v3Prob M (φ j) (p (φ j)) (fun G => ((G.chromaticNumber.toNat : ℝ) - v3FullCenter p (φ j)) / v3Sigma (φ j) (p (φ j)) ≤ x) := by
        refine v3Prob_mono M B.hp0.le (by linarith [B.hp1]) fun G hG => ?_
        rw [hzc, div_le_iff₀ hσ1p]; unfold v3ChiReal at hG; linarith
      have hmono_hi : v3Prob M (φ j) (p (φ j)) (fun G => ((G.chromaticNumber.toNat : ℝ) - v3FullCenter p (φ j)) / v3Sigma (φ j) (p (φ j)) ≤ x)
          ≤ v3Prob M (φ j) (p (φ j)) (fun G => v3ChiReal G ≤ v3TLCenter (φ j) (p (φ j)) + (x + δ) * v3TwoLayerSigma (φ j) (p (φ j))) := by
        refine v3Prob_mono M B.hp0.le (by linarith [B.hp1]) fun G hG => ?_
        rw [hzc, div_le_iff₀ hσ1p] at hG; unfold v3ChiReal; linarith
      have hL1 : |stdNormalCDF (x - δ) - stdNormalCDF x| ≤ δ := by
        have := stdNormalCDF_sub_le_abs (x - δ) x
        rwa [show x - δ - x = -δ by ring, abs_neg, abs_of_pos hδ] at this
      have hL2 : |stdNormalCDF (x + δ) - stdNormalCDF x| ≤ δ := by
        have := stdNormalCDF_sub_le_abs (x + δ) x
        rwa [show x + δ - x = δ by ring, abs_of_pos hδ] at this
      have h1' : |v3Prob M (φ j) (p (φ j)) (fun G => v3ChiReal G ≤ v3TLCenter (φ j) (p (φ j)) + (x - δ) * v3TwoLayerSigma (φ j) (p (φ j)))
          - stdNormalCDF (x - δ)| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using h1
      have h2' : |v3Prob M (φ j) (p (φ j)) (fun G => v3ChiReal G ≤ v3TLCenter (φ j) (p (φ j)) + (x + δ) * v3TwoLayerSigma (φ j) (p (φ j)))
          - stdNormalCDF (x + δ)| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using h2
      rw [Real.dist_eq, abs_lt]
      have h4δ : 4 * δ = ε := by dsimp [δ]; ring
      constructor <;> linarith [(abs_lt.mp h1').1, (abs_lt.mp h2').2, (abs_le.mp hL1).1, (abs_le.mp hL2).2,
        hmono_lo, hmono_hi, hδ, h4δ]
    exact ⟨htrans V3Model.gnp, htrans V3Model.gnm⟩

/-- **Theorem 1.6(a), FULL UNCONDITIONAL CONCENTRATION CRITERION (no restriction on `μ`):**
For ANY sequence `p` with `1 ≤ p n * ln n ≤ 4` and ANY subsequence `φ → ∞`,
`χ(G)` is concentrated on a bounded number of (arbitrary) integers iff `σ_n → 0`, in both models. -/
theorem main_thm_1_6a_full_concentration_iff (p : ℕ → ℝ) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop)
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4) :
    (Tendsto (fun j => v3Sigma (φ j) (p (φ j))) atTop (𝓝 0) ↔
      ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G => G.chromaticNumber.toNat ∈ S j))
          atTop (𝓝 1)) ∧
    (Tendsto (fun j => v3Sigma (φ j) (p (φ j))) atTop (𝓝 0) ↔
      ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ)))
          (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (𝓝 1)) := by
  have hR := v3Range_of_narrow hp_lo hp_hi
  obtain ⟨z, hz⟩ := main_thm_1_6a_full_trichotomy p hp_lo hp_hi
  have hdiff := v3_narrow_sigmaTot_sub_sigmaOne_zero hp_lo hp_hi
  -- Reverse direction for any model `M`: bounded concentration forces `σ_n → 0`
  have hrev : ∀ (M : V3Model) (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) →
      Tendsto (fun j => v3Prob M (φ j) (p (φ j)) (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (𝓝 1) →
      Tendsto (fun j => v3Sigma (φ j) (p (φ j))) atTop (𝓝 0) := by
    intro M B S hSB hconc
    by_contra hnot0
    -- Extract a subsequence `ψ` along which `s₀ ≤ v3Sigma (φ (ψ k))`
    have hex : ∃ s₀ > (0 : ℝ), ∀ K : ℕ, ∃ j ≥ K, s₀ ≤ v3Sigma (φ j) (p (φ j)) := by
      rw [Metric.tendsto_nhds] at hnot0
      push Not at hnot0
      obtain ⟨s₀, hs₀, hinf⟩ := hnot0
      refine ⟨s₀, hs₀, fun K => ?_⟩
      by_contra hall; push Not at hall
      have hev : ∀ᶠ j in atTop, dist (v3Sigma (φ j) (p (φ j))) 0 < s₀ := by
        filter_upwards [eventually_ge_atTop K, hφ.eventually hR.facts.1] with j hj ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩
        have hloc := v3ACut_location_bounds (le_trans (by norm_num) hL) hp0 hp1 ((le_max_right _ _).trans hHlo) (by linarith) hLn
        have hsb := v3S0_and_v3D_bounds (le_trans (by norm_num) hL) hp0 hp1 ((le_max_right _ _).trans hHlo) (by linarith)
        have hLpos : 0 < v3L (φ j) := by linarith
        have hHpos : 0 < v3H (p (φ j)) := v3H_pos hp0 (by linarith)
        have hμpos : 0 < v3Mu (φ j) (p (φ j)) (v3ACut (φ j) (p (φ j))) :=
          lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith))) hloc.2.1.1
        have hTapos : 0 < v3TProxy (φ j) (p (φ j)) (v3ACut (φ j) (p (φ j))) := by
          have hTpos : 0 < v3TwoLayerT (φ j) (p (φ j)) := by
            unfold v3TwoLayerT
            have := lt_of_lt_of_le (by positivity : (0 : ℝ) < 100 * (v3L (φ j)) ^ 4) hLn
            positivity
          exact lt_of_lt_of_le (by positivity) (hloc.2.2.2.2.1 (v3ACut (φ j) (p (φ j))) (by simp)).1
        have hDpos : 0 < v3D (φ j) (p (φ j)) := by
          linarith [(v3_s0_D_pos_of_norm (le_trans (by norm_num) hL) hp0 hp1 ((le_max_right _ _).trans hHlo) (by linarith)).2.2.1]
        have hsig_nn : 0 ≤ v3Sigma (φ j) (p (φ j)) := by
          unfold v3Sigma v3RhoProxy
          exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
            (Real.log_nonneg (by linarith [div_pos hTapos hμpos]))) hDpos.le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hsig_nn]
        exact hall j hj
      exact hinf (hev.mono fun j hj => not_le.mpr hj)
    obtain ⟨s₀, hs₀, hfreq⟩ := hex
    let ψ : ℕ → ℕ := Nat.rec (hfreq 0).choose (fun _ prev => (hfreq (prev + 1)).choose)
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k => by
      change ψ k < (hfreq (ψ k + 1)).choose
      have := (hfreq (ψ k + 1)).choose_spec.1; omega
    have hψ_ge : ∀ k, s₀ ≤ v3Sigma (φ (ψ k)) (p (φ (ψ k))) := by
      intro k; cases k with
      | zero => exact (hfreq 0).choose_spec.2
      | succ k => exact (hfreq (ψ k + 1)).choose_spec.2
    -- Compactness on `(1 / σ_n, fract (v3FullCenter p)) ∈ [0, 1/s₀] × [0, 1]`
    set v : ℕ → ℝ × ℝ := fun k => (1 / v3Sigma (φ (ψ k)) (p (φ (ψ k))), Int.fract (v3FullCenter p (φ (ψ k))))
    have hvmem : ∀ k, v k ∈ Set.Icc (0 : ℝ) (1 / s₀) ×ˢ Set.Icc (0 : ℝ) 1 := by
      intro k
      have hk := hψ_ge k
      exact ⟨⟨(one_div_pos.mpr (lt_of_lt_of_le hs₀ hk)).le, one_div_le_one_div_of_le hs₀ hk⟩,
        Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    obtain ⟨⟨w, u⟩, hwu, χs, hχs, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hvmem
    set ω : ℕ → ℕ := fun k => φ (ψ (χs k))
    have hωT : Tendsto ω atTop atTop := hφ.comp (hψ_mono.tendsto_atTop.comp hχs.tendsto_atTop)
    have hw : Tendsto (fun k => 1 / v3Sigma (ω k) (p (ω k))) atTop (𝓝 w) := (continuous_fst.tendsto _).comp hlim
    have hu : Tendsto (fun k => Int.fract (v3FullCenter p (ω k))) atTop (𝓝 u) := (continuous_snd.tendsto _).comp hlim
    have hconc_ω : Tendsto (fun k => v3Prob M (ω k) (p (ω k)) (fun G => G.chromaticNumber.toNat ∈ S (ψ (χs k))))
        atTop (𝓝 1) := hconc.comp (hψ_mono.tendsto_atTop.comp hχs.tendsto_atTop)
    -- `H ≤ L / 2` eventually along `ω`
    have hHle : ∀ᶠ k in atTop, v3H (p (ω k)) ≤ v3L (ω k) / 2 := by
      by_contra hnot
      have hf : ∀ K : ℕ, ∃ k ≥ K, v3L (ω k) / 2 < v3H (p (ω k)) := by
        intro K; by_contra hall; push Not at hall
        exact hnot (eventually_atTop.mpr ⟨K, hall⟩)
      let τ : ℕ → ℕ := Nat.rec (hf 0).choose (fun _ prev => (hf (prev + 1)).choose)
      have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun m => by
        change τ m < (hf (τ m + 1)).choose
        have := (hf (τ m + 1)).choose_spec.1; omega
      have hωτ : Tendsto (ω ∘ τ) atTop atTop := hωT.comp hτ_mono.tendsto_atTop
      have hHgt : ∀ᶠ n in Filter.map (ω ∘ τ) atTop, v3L n / 2 < v3H (p n) :=
        eventually_map.mpr (Eventually.of_forall fun m => by
          cases m with
          | zero => exact (hf 0).choose_spec.2
          | succ m => exact (hf (τ m + 1)).choose_spec.2)
      have hσ0 := tendsto_map'_iff.mp (v3_narrow_H_gt_half_Ra_and_sigma_zero hp_lo hp_hi hωτ hHgt).2
      obtain ⟨m, hm⟩ := (hσ0.eventually (Iio_mem_nhds hs₀)).exists
      dsimp only [Function.comp_apply] at hm
      linarith [hψ_ge (χs (τ m)), hm]
    have Q := hR.seq hωT hHle
    -- Split on `w = 0` (`σ → ∞`) vs `w > 0` (`σ → 1/w`)
    rcases hwu.1.1.eq_or_lt with h0 | h0
    · -- `σ → ∞`: every singleton has probability `≤ 1 / (2 (B + 1))` uniformly via `v3_interval_uniform`!
      have hσinf : Tendsto (fun k => v3Sigma (ω k) (p (ω k))) atTop atTop := by
        have h1 : Tendsto (fun k => 1 / v3Sigma (ω k) (p (ω k))) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨h0 ▸ hw, Eventually.of_forall fun k => one_div_pos.mpr (lt_of_lt_of_le hs₀ (hψ_ge (χs k)))⟩
        exact (Tendsto.inv_tendsto_nhdsGT_zero h1).congr fun k => by simp [one_div]
      have hσtot : Tendsto (fun k => v3TwoLayerSigma (ω k) (p (ω k))) atTop atTop :=
        tendsto_atTop_mono' atTop (hωT.eventually hdiff.1) hσinf
      have hanti := v3_interval_uniform Q hσtot M (ℓ := fun _ => (0 : ℝ))
        (by simp [zero_div]) (show (0 : ℝ) < 1 / (2 * ((B : ℝ) + 1)) by positivity)
      obtain ⟨k, h1, h2, B_base⟩ := (hanti.and ((hconc_ω.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and Q.base)).exists
      -- Bound `P(χ ∈ S) ≤ ∑ r ∈ S, P(χ = r) ≤ B / (2 (B + 1)) < 1 / 2`!
      have hsum_le : v3Prob M (ω k) (p (ω k)) (fun G => G.chromaticNumber.toNat ∈ S (ψ (χs k)))
          ≤ ∑ r ∈ S (ψ (χs k)), v3Prob M (ω k) (p (ω k)) (fun G => (r : ℝ) ≤ v3ChiReal G ∧ v3ChiReal G ≤ (r : ℝ) + 0) := by
        have hunion : ∀ T : Finset ℕ, v3Prob M (ω k) (p (ω k)) (fun G => G.chromaticNumber.toNat ∈ T)
            ≤ ∑ r ∈ T, v3Prob M (ω k) (p (ω k)) (fun G => (r : ℝ) ≤ v3ChiReal G ∧ v3ChiReal G ≤ (r : ℝ) + 0) := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            simp only [Finset.notMem_empty, Finset.sum_empty]
            cases M with
            | gnp => unfold v3Prob gnpProb; simp
            | gnm => unfold v3Prob gnmProb; simp
          | @insert r T hr ih =>
            rw [Finset.sum_insert hr]
            have hstep := v3Prob_le_add M B_base.hp0.le (by linarith [B_base.hp1])
              (A := fun G : SimpleGraph (Fin (ω k)) => (r : ℝ) ≤ v3ChiReal G ∧ v3ChiReal G ≤ (r : ℝ) + 0)
              (B := fun G => G.chromaticNumber.toNat ∈ T)
              (C := fun G => G.chromaticNumber.toNat ∈ insert r T) (fun G hG => by
                rcases Finset.mem_insert.mp hG with hEq | hT
                · left; unfold v3ChiReal; rw [hEq]; exact ⟨le_rfl, by linarith⟩
                · exact Or.inr hT)
            linarith [hstep, ih]
        exact hunion _
      have hcard_le : ∑ r ∈ S (ψ (χs k)), v3Prob M (ω k) (p (ω k)) (fun G => (r : ℝ) ≤ v3ChiReal G ∧ v3ChiReal G ≤ (r : ℝ) + 0)
          ≤ ((S (ψ (χs k))).card : ℝ) * (1 / (2 * ((B : ℝ) + 1))) := by
        refine (Finset.sum_le_card_nsmul (S (ψ (χs k)))
          (fun r : ℕ => v3Prob M (ω k) (p (ω k)) (fun G => (r : ℝ) ≤ v3ChiReal G ∧ v3ChiReal G ≤ (r : ℝ) + 0))
          (1 / (2 * ((B : ℝ) + 1))) (fun r _ => h1 (r : ℝ))).trans (le_of_eq (nsmul_eq_mul _ _))
      have hB_lt : ((S (ψ (χs k))).card : ℝ) * (1 / (2 * ((B : ℝ) + 1))) ≤ 1 / 2 := by
        have hSc : ((S (ψ (χs k))).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hSB (ψ (χs k))
        have hB1 : (0 : ℝ) < (B : ℝ) + 1 := by positivity
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith [h2, hsum_le, hcard_le, hB_lt]
    · -- `w > 0`: `σ → t := 1 / w > 0`! Pigeonhole on `B + 1` consecutive integers around `⌊z⌋`!
      have ht : 0 < 1 / w := one_div_pos.mpr h0
      set t := 1 / w
      have hσt : Tendsto (fun k => v3Sigma (ω k) (p (ω k))) atTop (𝓝 t) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).div hw h0.ne').congr fun k => by simp [one_div]
      have hσtot : Tendsto (fun k => v3TwoLayerSigma (ω k) (p (ω k))) atTop (𝓝 t) := by
        have h1 := hσt.add (hdiff.2.comp hωT); simpa using h1
      have hu' : Tendsto (fun k => Int.fract (v3TLCenter (ω k) (p (ω k)))) atTop (𝓝 u) := by
        refine hu.congr' ?_
        filter_upwards [hHle] with k hk
        unfold v3FullCenter; rw [ite_eq_left hk]
      -- For each `m ∈ range (B + 1)`, `P(χ = (⌊z⌋ + m).toNat) → Φ((m - u)/t) - Φ((m - 1 - u)/t) > 0`
      have hpt_mass : ∀ m : ℕ, ∃ δ_m > (0 : ℝ), ∀ᶠ k in atTop,
          δ_m ≤ v3Prob M (ω k) (p (ω k)) (fun G => G.chromaticNumber.toNat = (⌊v3TLCenter (ω k) (p (ω k))⌋ + (m : ℤ)).toNat) := by
        intro m
        have hlt_arg : ((((m : ℤ) - 1 : ℤ) : ℝ) - u) / t < ((m : ℝ) - u) / t := by
          apply div_lt_div_of_pos_right _ ht; push_cast; linarith
        set mass := stdNormalCDF (((m : ℝ) - u) / t) - stdNormalCDF (((((m : ℤ) - 1 : ℤ) : ℝ) - u) / t)
        have hmass_pos : 0 < mass := sub_pos.mpr (stdNormalCDF_strictMono hlt_arg)
        refine ⟨mass / 2, half_pos hmass_pos, ?_⟩
        have hl1 := v3_rounded_law Q ht hσtot hu' M (m : ℤ)
        have hl2 := v3_rounded_law Q ht hσtot hu' M ((m : ℤ) - 1)
        have hdiff_lim := hl1.sub hl2
        filter_upwards [hdiff_lim.eventually (Ioi_mem_nhds (half_lt_self hmass_pos)),
          Q.base] with k hk B_base
        have hfl_nn : 0 ≤ ⌊v3TLCenter (ω k) (p (ω k))⌋ := Int.floor_nonneg.mpr (v3TLCenter_spec B_base).1
        have hadd := v3Prob_le_add M B_base.hp0.le (by linarith [B_base.hp1])
          (A := fun G : SimpleGraph (Fin (ω k)) => G.chromaticNumber.toNat = (⌊v3TLCenter (ω k) (p (ω k))⌋ + (m : ℤ)).toNat)
          (B := fun G => (G.chromaticNumber.toNat : ℤ) - ⌊v3TLCenter (ω k) (p (ω k))⌋ ≤ (m : ℤ) - 1)
          (C := fun G => (G.chromaticNumber.toNat : ℤ) - ⌊v3TLCenter (ω k) (p (ω k))⌋ ≤ (m : ℤ))
          (fun G hG => by
            by_cases heq : (G.chromaticNumber.toNat : ℤ) - ⌊v3TLCenter (ω k) (p (ω k))⌋ = (m : ℤ)
            · left; omega
            · right; omega)
        have hk' : mass / 2 < v3Prob M (ω k) (p (ω k))
              (fun G => (G.chromaticNumber.toNat : ℤ) - ⌊v3TLCenter (ω k) (p (ω k))⌋ ≤ (m : ℤ))
            - v3Prob M (ω k) (p (ω k))
              (fun G => (G.chromaticNumber.toNat : ℤ) - ⌊v3TLCenter (ω k) (p (ω k))⌋ ≤ (m : ℤ) - 1) := hk
        linarith [hadd, hk']
      -- Take `δ = min_{m ≤ B} δ_m > 0`
      choose δ_fn hδ_pos hδ_ev using hpt_mass
      set δ := ((Finset.range (B + 1)).image δ_fn).min' (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ B)⟩)
      have hδ0 : 0 < δ := by
        obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (Finset.min'_mem ((Finset.range (B + 1)).image δ_fn) _)
        dsimp only [δ]; rw [← hm]; exact hδ_pos m
      have hall_ev : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (B + 1),
          δ ≤ v3Prob M (ω k) (p (ω k)) (fun G => G.chromaticNumber.toNat = (⌊v3TLCenter (ω k) (p (ω k))⌋ + (m : ℤ)).toNat) := by
        rw [Filter.eventually_all_finset]
        intro m hm
        filter_upwards [hδ_ev m] with k hk
        exact (Finset.min'_le _ _ (Finset.mem_image_of_mem δ_fn hm)).trans hk
      obtain ⟨k, hall, hck, B_base⟩ :=
        (hall_ev.and ((hconc_ω.eventually (Ioi_mem_nhds (show 1 - δ < 1 by linarith))).and Q.base)).exists
      -- Pigeonhole: `Finset.image (fun m => (⌊z⌋ + m).toNat) (range (B + 1))` has cardinality `B + 1 > (S ...).card`
      have hfl_nn : 0 ≤ ⌊v3TLCenter (ω k) (p (ω k))⌋ := Int.floor_nonneg.mpr (v3TLCenter_spec B_base).1
      set T := (Finset.range (B + 1)).image (fun m : ℕ => (⌊v3TLCenter (ω k) (p (ω k))⌋ + (m : ℤ)).toNat)
      have hT_card : T.card = B + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
      have hlt_card : (S (ψ (χs k))).card < T.card := by rw [hT_card]; have := hSB (ψ (χs k)); omega
      obtain ⟨r, hrT, hrNotS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hrT
      have hdisj := (v3Prob_add_le M B_base.hp0.le (by linarith [B_base.hp1])
        (A := fun G : SimpleGraph (Fin (ω k)) => G.chromaticNumber.toNat ∈ S (ψ (χs k)))
        (B := fun G => G.chromaticNumber.toNat = (⌊v3TLCenter (ω k) (p (ω k))⌋ + (m : ℤ)).toNat)
        (C := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)
        (fun G hA hB => hrNotS (hB ▸ hA))).trans (v3Prob_le_one M B_base.hp0.le (by linarith [B_base.hp1]) _)
      linarith [hall m hm, hck]
  -- Forward direction from `main_thm_1_6a_full_trichotomy`
  have hmem : ∀ {N : ℕ} (k : ℕ) (G : SimpleGraph (Fin N)),
      (G.chromaticNumber = (k : ℕ∞) ∨ G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)) →
        G.chromaticNumber.toNat ∈ ({k, k + 1} : Finset ℕ) := by
    rintro N k G (hG | hG) <;> rw [hG] <;> simp
  refine ⟨⟨fun hσ0 => ?_, fun ⟨B, S, hSB, h⟩ => hrev V3Model.gnp B S hSB h⟩,
    ⟨fun hσ0 => ?_, fun ⟨B, S, hSB, h⟩ => hrev V3Model.gnm B S hSB h⟩⟩
  · obtain ⟨k, hk, -⟩ := (hz φ hφ).1 hσ0
    refine ⟨2, fun j => {k j, k j + 1}, fun _ => Finset.card_le_two, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hk tendsto_const_nhds ?_ ?_
    · filter_upwards [hφ.eventually hR.facts.1] with j ⟨_, hp0, hp1, _, _, _⟩
      exact gnpProb_mono hp0.le (by linarith) fun G hG => hmem (k j) G hG
    · filter_upwards [hφ.eventually hR.facts.1] with j ⟨_, hp0, hp1, _, _, _⟩
      exact gnpProb_le_one hp0.le (by linarith) _
  · obtain ⟨k, -, hk⟩ := (hz φ hφ).1 hσ0
    refine ⟨2, fun j => {k j, k j + 1}, fun _ => Finset.card_le_two, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hk tendsto_const_nhds ?_ ?_
    · filter_upwards [hφ.eventually hR.facts.1] with j ⟨_, hp0, hp1, _, _, _⟩
      exact gnmProb_mono _ _ fun G hG => hmem (k j) G hG
    · filter_upwards [hφ.eventually hR.facts.1] with j ⟨_, hp0, hp1, _, _, _⟩
      exact gnmProb_le_one (Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith))) _

end ChiGnpE2E
