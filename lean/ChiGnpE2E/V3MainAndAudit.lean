module

public import ChiGnpE2E.MainTheorem11
public import ChiGnpE2E.Theorem13Ext
public import ChiGnpE2E.FejerEquidistribution
public import ChiGnpE2E.Theorem14RegimeCEquidist
public import ChiGnpE2E.Theorem15Ext
public import ChiGnpE2E.Theorem15ExtendedWindow
public import ChiGnpE2E.ZeroGapAlonKrivelevich
public import ChiGnpE2E.ZeroSecondMomentAntiConc
public import ChiGnpE2E.EquitablePersistence
public import ChiGnpE2E.V3LargeSupplyTilt
public import ChiGnpE2E.V3Window17Unconditional
public import ChiGnpE2E.V3Window52
import Mathlib.Tactic

/-!
# Paper 13 v3.1: Merged Main Theorems (`V3MainAndAudit`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Endpoints assembled across the merged modules, stated without library-internal structures:

- Corollary 1.2: `main_cor_1_2_zero_gap`.
- Theorem 1.6(a), large-supply half (`μ > n / (ln n) ^ 50`):
  `main_thm_1_6a_large_supply_trichotomy`, `main_thm_1_6a_large_supply_concentration_iff`.
- Theorem 1.6(a), small-supply half (`μ ≤ √n / (ln n) ^ 4`):
  `main_thm_1_6a_small_supply_trichotomy`, `main_thm_1_6a_small_supply_concentration_iff`.
- Theorem 1.6(b), the law of `χ` in the critical window, with no condition on the supply:
  `main_thm_1_6b_below_17`, `main_thm_1_6b_two_point_at_two` (`p = 2 / ln n`),
  `main_thm_1_6b_at_17`, `main_thm_1_6b_above_17`, `main_thm_1_6b_density_one`.
- Theorem 1.6(b), the analytic cutoff `A = 17` for the width `σ_n`:
  `main_thm_1_6b_width_below_17`, `main_thm_1_6b_width_at_17`, `main_thm_1_6b_width_above_17`.
- Theorem 1.7(a): `main_thm_1_7a_gaussian_law`, `main_thm_1_7a_width_bounds`,
  `main_thm_1_7a_every_n`.
- Theorem 1.7(b): `main_thm_1_7b_limit_laws`, `main_thm_1_7b_width_at_52`,
  `main_thm_1_7b_width_above_52`, `main_thm_1_7b_cutoff_52`.

The remaining v3.1 endpoints are used directly from their own modules: Theorem 1.3(3)-(4)
(`Theorem13Ext`, `FejerEquidistribution`), Theorem 1.4(b) (`Theorem14RegimeCEquidist`),
Theorem 1.5 (`Theorem15Ext`, `Theorem15ExtendedPart1`, `Theorem15ExtendedWindow`),
Theorem 1.7(c) (`ZeroSecondMomentAntiConc`) and Theorem 1.8 (`EquitablePersistence`).

## Not proved here

- Theorem 1.6(a) in the middle band `√n / (ln n) ^ 4 < μ ≤ n / (ln n) ^ 50`. The two halves above
  stop at its ends, and the library has no statement about the law of `χ` inside it for general `p`.
  Theorem 1.6(b) does not need it: in the critical window `T² / μ → 0` above `√n / (ln n) ^ 4`,
  and the unexposed branch (`V3Unexposed`) gives two-point concentration there.
- Theorem 1.6(c).

The theorems `*_of_window_tests` in `V3Window17` assume `V3WindowTests`. That hypothesis is proved
in `V3WindowTestsDischarge`, and no theorem in this file assumes it.
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology MeasureTheory

/-! ### Corollary 1.2 -/

/-- **Corollary 1.2 (all sequences below `2 / ln n`).** For every `p : ℕ → ℝ` with
`0 ≤ p n ≤ (2 - ε) / ln n` eventually, both `χ(G(n, p n))` and `χ(G(n, ⌊p n * C(n, 2)⌋))` are
concentrated on two consecutive integers. Glues Alon–Krivelevich below `n ^ (-11/20)` to
Theorem 1.1(a) above it, pointwise in `n`, so arbitrary oscillating sequences are covered. -/
theorem main_cor_1_2_zero_gap {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (p : ℕ → ℝ)
    (hp0 : ∀ᶠ n : ℕ in atTop, 0 ≤ p n)
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ)) :
    (∃ k : ℕ → ℕ, Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1)) ∧
    (∃ k' : ℕ → ℕ, Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        G.chromaticNumber = (k' n : ℕ∞) ∨ G.chromaticNumber = ((k' n + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1)) := by
  let a : ℕ → ℝ := fun n => (n : ℝ) ^ (-(11 / 20 : ℝ))
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : ∀ r : ℝ, 0 < r → ∀ d : ℕ, ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ d ≤ (n : ℝ) ^ r := by
    intro r hr d
    have h := (isLittleO_log_rpow_rpow_atTop (d : ℝ) hr).bound one_pos
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with n hn hn1
    have h1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg h1 d),
      Real.norm_of_nonneg (by positivity), one_mul] at hn
    exact hn
  have ha_lo : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ a n := by
    filter_upwards [hratio (7 / 60) (by norm_num) 2, eventually_ge_atTop 1] with n hn hn1
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
    calc (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2
        ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (7 / 60 : ℝ) := by gcongr
      _ = a n := by rw [← Real.rpow_add hnp]; norm_num [a]
  have ha_hi : ∀ᶠ n : ℕ in atTop, a n ≤ (2 - ε) / Real.log (n : ℝ) := by
    have h2 : 0 < 2 - ε := by linarith
    have hdec : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(11 / 40 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 11 / 40 by norm_num)).comp
        tendsto_natCast_atTop_atTop
    filter_upwards [hratio (11 / 40) (by norm_num) 1, hlog.eventually_gt_atTop 0,
      eventually_ge_atTop 1, hdec.eventually_le_const h2] with n hn hL hn1 hsm
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [le_div_iff₀ hL]
    rw [pow_one] at hn
    calc a n * Real.log (n : ℝ) ≤ a n * (n : ℝ) ^ (11 / 40 : ℝ) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
      _ = (n : ℝ) ^ (-(11 / 40 : ℝ)) := by
          rw [show a n = (n : ℝ) ^ (-(11 / 20 : ℝ)) from rfl, ← Real.rpow_add hnp]; norm_num
      _ ≤ 2 - ε := hsm
  have hmin0 : ∀ᶠ n : ℕ in atTop, 0 ≤ min (p n) (a n) := by
    filter_upwards [hp0] with n hn
    exact le_min hn (by positivity)
  have hmin1 : ∀ᶠ n : ℕ in atTop, min (p n) (a n) ≤ (n : ℝ) ^ (-(11 / 20 : ℝ)) :=
    Eventually.of_forall fun n => min_le_right _ _
  obtain ⟨k₁, hk₁⟩ := alon_krivelevich_two_point_gnp (fun n => min (p n) (a n)) hmin0 hmin1
  obtain ⟨k₂, hk₂⟩ := alon_krivelevich_two_point_gnm (fun n => min (p n) (a n)) hmin0 hmin1
  obtain ⟨h₃, h₄⟩ := main_thm_1_1a_common_center hε0 hε2 (fun n => max (p n) (a n))
    (fun n => Real.log (Real.log (n : ℝ)))
    (by filter_upwards [ha_lo] with n hn using hn.trans (le_max_right _ _))
    (by filter_upwards [hp_hi, ha_hi] with n h1 h2 using max_le h1 h2)
    (Real.tendsto_log_atTop.comp hlog)
    (by filter_upwards [hlog.eventually_gt_atTop 0] with n hn
        linarith [Real.log_le_sub_one_of_pos hn])
  refine ⟨⟨fun n => if p n ≤ a n then k₁ n else
      K_gnm n (M_ceil n (max (p n) (a n)) (Real.log (Real.log (n : ℝ))))
        (1 / Real.log (Real.log (n : ℝ))), ?_⟩,
    ⟨fun n => if p n ≤ a n then k₂ n else
      K_gnm n (M_ceil n (max (p n) (a n)) (Real.log (Real.log (n : ℝ))))
        (1 / Real.log (Real.log (n : ℝ))), ?_⟩⟩
  · refine (Tendsto.if' (p := fun n => p n ≤ a n) hk₁ h₃).congr fun n => ?_
    by_cases h : p n ≤ a n
    · simp only [h, ite_true, min_eq_left]
    · simp only [h, ite_false, max_eq_left (le_of_not_ge h)]
  · refine (Tendsto.if' (p := fun n => p n ≤ a n) hk₂ h₄).congr fun n => ?_
    by_cases h : p n ≤ a n
    · simp only [h, ite_true, min_eq_left]
    · simp only [h, ite_false, max_eq_left (le_of_not_ge h)]

/-! ### Self-contained width parameters

`v3S0` and the centers `v3ZCenter`, `v3TLCenter` are defined by choice from existence proofs inside
the library. The definitions below state the same parameters with no reference to any proof, so
the Palomar challenge can restate them on Mathlib alone. The centers appear existentially. -/

/-- The saddle average class size `s₀`: the root in `(0, n)` of `s = 2 * H * ln (n / s)`. -/
noncomputable def v31S0 (n : ℕ) (p : ℝ) : ℝ :=
  if h : 2 ≤ n ∧ 0 < v3H p ∧ ∃ s : ℝ, 0 < s ∧ s < (n : ℝ) ∧ s = 2 * v3H p * Real.log ((n : ℝ) / s)
  then h.2.2.choose else 1

/-- `D = s₀ * ln (n / s₀)`. -/
noncomputable def v31D (n : ℕ) (p : ℝ) : ℝ := v31S0 n p * Real.log ((n : ℝ) / v31S0 n p)

/-- `T_j`: the number of classes of size `j` in a typical first-moment colouring. -/
noncomputable def v31T (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (n : ℝ) / (v31S0 n p * Real.sqrt (2 * Real.pi * v3H p))
    * Real.exp (-((j : ℝ) - v31S0 n p) ^ 2 / 2 * (1 / v3H p + 1 / v31S0 n p))

/-- `ρ = T_{α₊} / μ_{α₊}`. -/
noncomputable def v31Rho (n : ℕ) (p : ℝ) : ℝ := v31T n p (v3ACut n p) / v3Mu n p (v3ACut n p)

/-- The one-layer width `σ_n = √μ * ln (1 + ρ) / D`. -/
noncomputable def v31Sigma (n : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt (v3Mu n p (v3ACut n p)) * Real.log (1 + v31Rho n p) / v31D n p

/-- The two-layer width `σ_tot`. -/
noncomputable def v31SigmaTot (n : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt
    (v3Mu n p (v3ACut n p) * (Real.log (1 + v31T n p (v3ACut n p) / v3Mu n p (v3ACut n p))) ^ 2
      + v3Mu n p (v3ACut n p - 1)
        * (Real.log (1 + v31T n p (v3ACut n p - 1) / v3Mu n p (v3ACut n p - 1))) ^ 2) / v31D n p

theorem v31S0_eq : v31S0 = v3S0 := by
  funext n p
  by_cases h : 2 ≤ n ∧ 0 < v3H p
  · have hu := exists_unique_v3S0 h.1 h.2
    have h' : 2 ≤ n ∧ 0 < v3H p ∧
        ∃ s : ℝ, 0 < s ∧ s < (n : ℝ) ∧ s = 2 * v3H p * Real.log ((n : ℝ) / s) :=
      ⟨h.1, h.2, hu.exists⟩
    unfold v31S0 v3S0
    rw [dite_eq_left h, dite_eq_left h']
    exact hu.unique h'.2.2.choose_spec (exists_unique_v3S0 h.1 h.2).choose_spec.1
  · unfold v31S0 v3S0
    rw [dite_eq_right h, dite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]

theorem v31D_eq : v31D = v3D := by
  funext n p; unfold v31D v3D; rw [v31S0_eq]

theorem v31T_eq : v31T = v3TProxy := by
  funext n p j; unfold v31T v3TProxy; rw [v31S0_eq]

theorem v31Rho_eq : v31Rho = v3RhoProxy := by
  funext n p; unfold v31Rho v3RhoProxy; rw [v31T_eq]

theorem v31Sigma_eq : v31Sigma = v3Sigma := by
  funext n p; unfold v31Sigma v3Sigma; rw [v31Rho_eq, v31D_eq]

theorem v31SigmaTot_eq : v31SigmaTot = v3TwoLayerSigma := by
  funext n p; unfold v31SigmaTot v3TwoLayerSigma v3TwoLayerA; rw [v31T_eq, v31D_eq]

/-! ### Theorem 1.6(a), large supply, and the analytic cutoff `A = 17` -/

/-- **Theorem 1.6(a), large supply (`μ > n / (ln n) ^ 50`).** For `1 ≤ p ln n ≤ 4` there are reals
`z n`, common to `G(n, p)` and `G(n, m)`, such that along every subsequence with large supply:
`σ → 0` gives two consecutive values, `σ → t ∈ (0, ∞)` the rounded normal law, `σ → ∞` the
Gaussian law. -/
theorem main_thm_1_6a_large_supply_trichotomy (p : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4) :
    ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      (∀ᶠ j : ℕ in atTop, (φ j : ℝ) / (Real.log (φ j : ℝ)) ^ 50
        < v3Mu (φ j) (p (φ j)) (v3ACut (φ j) (p (φ j)))) →
      (Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop (nhds 0) → ∃ k : ℕ → ℕ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
          atTop (nhds 1) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
          atTop (nhds 1)) ∧
      (∀ t u : ℝ, 0 < t → Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop (nhds t) →
        Tendsto (fun j => z (φ j) - (⌊z (φ j)⌋ : ℝ)) atTop (nhds u) → ∀ i : ℤ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
          (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x)) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
          (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x))) ∧
      (Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop atTop → ∀ x : ℝ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / v31Sigma (φ j) (p (φ j)) ≤ x)) atTop
          (nhds (stdNormalCDF x)) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / v31Sigma (φ j) (p (φ j)) ≤ x)) atTop
          (nhds (stdNormalCDF x))) := by
  rw [v31Sigma_eq]
  refine ⟨fun n => v3ZCenter n (p n), fun φ hφ hs => ?_⟩
  exact v3_large_supply_trichotomy (ℓ := atTop) (n := φ) (p := fun j => p (φ j))
    ⟨hφ, hφ.eventually hp_lo, hφ.eventually hp_hi, hs⟩

/-- **Theorem 1.6(a), large supply, the criterion.** Along a subsequence with large supply, `χ` is
concentrated on a bounded number of integers if and only if `σ → 0`, in either model. -/
theorem main_thm_1_6a_large_supply_concentration_iff (p : ℕ → ℝ) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop)
    (hp_lo : ∀ᶠ j : ℕ in atTop, 1 ≤ p (φ j) * Real.log (φ j : ℝ))
    (hp_hi : ∀ᶠ j : ℕ in atTop, p (φ j) * Real.log (φ j : ℝ) ≤ 4)
    (hs : ∀ᶠ j : ℕ in atTop, (φ j : ℝ) / (Real.log (φ j : ℝ)) ^ 50
      < v3Mu (φ j) (p (φ j)) (v3ACut (φ j) (p (φ j)))) :
    (Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop (nhds 0) ↔
      ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G => G.chromaticNumber.toNat ∈ S j))
          atTop (nhds 1)) ∧
    (Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop (nhds 0) ↔
      ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ)))
          (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1)) := by
  rw [v31Sigma_eq]
  exact v3_large_supply_bounded_concentration_iff (ℓ := atTop) (n := φ) (p := fun j => p (φ j))
    ⟨hφ, hp_lo, hp_hi, hs⟩

/-- **Theorem 1.6(b), width below the cutoff.** At `p = (2 + A ln ln n / ln n) / ln n` with
`A < 17`, the width `σ_n` tends to `0` through all integers. -/
theorem main_thm_1_6b_width_below_17 {A : ℝ} (hA : A < 17) :
    Tendsto (fun n : ℕ => v31Sigma n (critP A n)) atTop (nhds 0) := by
  rw [v31Sigma_eq]; exact v3_crit_width_below hA

/-- **Theorem 1.6(b), width at the cutoff `A = 17`.** There is a unique maximiser `ϱ` of
`ln (1 + r) / √r` on `(0, ∞)`, `3.9215 < ϱ < 3.9216`, the limsup of `σ_n` equals
`e^{1/4} π^{-1/4} ln (1 + ϱ) / √ϱ`, and it is attained along a subsequence with `ρ → ϱ`. -/
theorem main_thm_1_6b_width_at_17 :
    ∃ ϱ : ℝ, (3.9215 : ℝ) < ϱ ∧ ϱ < 3.9216 ∧
      (∀ r : ℝ, 0 < r → Real.log (1 + r) / Real.sqrt r ≤ Real.log (1 + ϱ) / Real.sqrt ϱ) ∧
      limsup (fun n : ℕ => v31Sigma n (critP 17 n)) atTop
        = Real.exp (1 / 4 : ℝ) * (Real.log (1 + ϱ) / Real.sqrt ϱ) / Real.pi ^ (1 / 4 : ℝ) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j => v31Rho (φ j) (critP 17 (φ j))) atTop (nhds ϱ) ∧
        Tendsto (fun j => v31Sigma (φ j) (critP 17 (φ j))) atTop
          (nhds (Real.exp (1 / 4 : ℝ) * (Real.log (1 + ϱ) / Real.sqrt ϱ)
            / Real.pi ^ (1 / 4 : ℝ))) := by
  rw [v31Sigma_eq, v31Rho_eq]
  exact ⟨rhoStar, rhoStar_tight_bracket.1, rhoStar_tight_bracket.2,
    fun r hr => critWidthFactor_le_rhoStar hr, v3_crit_limsup_17, v3_at_17_attainment⟩

/-- **Theorem 1.6(b), width above the cutoff.** For `A > 17` there is a subsequence along which
`σ_n / (ln n) ^ ((A - 17) / 4)` converges to a positive constant, so `σ_n → ∞` along it. -/
theorem main_thm_1_6b_width_above_17 {A : ℝ} (hA : 17 < A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => v31Rho (φ j) (critP A (φ j))) atTop (nhds 1) ∧
      Tendsto (fun j => v31Sigma (φ j) (critP A (φ j))) atTop atTop ∧
      Tendsto (fun j => v31Sigma (φ j) (critP A (φ j))
          / Real.log (φ j : ℝ) ^ ((A - 17) / 4 : ℝ)) atTop
        (nhds (Real.exp (1 / 4 : ℝ) * (Real.log (1 + 1) / Real.sqrt 1)
          / Real.pi ^ (1 / 4 : ℝ))) := by
  rw [v31Sigma_eq, v31Rho_eq]; exact v3_above_17_attainment hA

/-! ### Theorem 1.6(a), small supply, and Theorem 1.6(b) for `χ`

These restate the exports of `V3Window17Unconditional` for `gnpProb`, `gnmProb` and
`SimpleGraph.chromaticNumber` directly. -/

private theorem v31_law_gnp (n : ℕ) (p : ℝ) (E : SimpleGraph (Fin n) → Prop) :
    v3GraphLaw false n p E = gnpProb n p E := by simp [v3GraphLaw]

private theorem v31_law_gnm (n : ℕ) (p : ℝ) (E : SimpleGraph (Fin n) → Prop) :
    v3GraphLaw true n p E = gnmProb n (Nat.floor (p * (n.choose 2 : ℝ))) E := by simp [v3GraphLaw]

private theorem v31_floor_le {n : ℕ} {p : ℝ} (h1 : p ≤ 1) :
    Nat.floor (p * (n.choose 2 : ℝ)) ≤ n.choose 2 :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) h1)

private theorem v31_law_compl {n : ℕ} {p : ℝ} (h1 : p ≤ 1) (fixed : Bool)
    (E : SimpleGraph (Fin n) → Prop) :
    v3GraphLaw fixed n p (fun G => ¬ E G) = 1 - v3GraphLaw fixed n p E := by
  cases fixed
  · rw [v31_law_gnp, v31_law_gnp, gnpProb_compl]
  · rw [v31_law_gnm, v31_law_gnm, gnmProb_compl (v31_floor_le h1)]

private theorem v31_law_mono {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (fixed : Bool)
    {E F : SimpleGraph (Fin n) → Prop} (h : ∀ G, E G → F G) :
    v3GraphLaw fixed n p E ≤ v3GraphLaw fixed n p F := by
  cases fixed
  · rw [v31_law_gnp, v31_law_gnp]; exact gnpProb_mono h0 h1 h
  · rw [v31_law_gnm, v31_law_gnm]; exact gnmProb_mono _ _ h

private theorem v31_law_le_one {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (fixed : Bool)
    (E : SimpleGraph (Fin n) → Prop) : v3GraphLaw fixed n p E ≤ 1 := by
  cases fixed
  · rw [v31_law_gnp]; exact gnpProb_le_one h0 h1 _
  · rw [v31_law_gnm]; exact gnmProb_le_one (v31_floor_le h1) _

private theorem v31_unit {p : ℕ → ℝ} {c₀ : ℝ} (h : V3Regime p c₀) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ p n ∧ p n ≤ 1 := by
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.2.1, hL.eventually_gt_atTop 0] with n hn h0
  exact ⟨(div_pos h.1 h0).le.trans hn.1, hn.2.trans (by norm_num)⟩

/-- A colour count within `{a, a + 1}` (over `ℤ`) is one of `a.toNat, a.toNat + 1`. -/
private theorem v31_two_values {n : ℕ} (G : SimpleGraph (Fin n)) {a : ℤ}
    (h : ¬ (v3Chi G ≠ a ∧ v3Chi G ≠ a + 1)) :
    G.chromaticNumber = (a.toNat : ℕ∞) ∨ G.chromaticNumber = ((a.toNat + 1 : ℕ) : ℕ∞) := by
  have hc : ((G.chromaticNumber.toNat : ℕ) : ℕ∞) = G.chromaticNumber :=
    ENat.natCast_toNat (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
      ⟨Fintype.card (Fin n), G.colorable_of_fintype⟩)
  rw [← hc]
  unfold v3Chi at h
  have h2 : G.chromaticNumber.toNat = a.toNat ∨ G.chromaticNumber.toNat = a.toNat + 1 := by omega
  exact h2.imp (congrArg _) (congrArg _)

/-- Failure probabilities tending to `0` for `{a, a + 1}` give success probabilities tending to `1`
for the same two colours, in both models. -/
private theorem v31_two_point {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → ℝ} {a : ι → ℤ}
    (hP : ∀ᶠ i in l, 0 ≤ P i ∧ P i ≤ 1)
    (h : ∀ fixed : Bool, Tendsto (fun i => v3GraphLaw fixed (N i) (P i) (fun G =>
      v3Chi G ≠ a i ∧ v3Chi G ≠ a i + 1)) l (nhds 0)) :
    Tendsto (fun i => gnpProb (N i) (P i) (fun G => G.chromaticNumber = ((a i).toNat : ℕ∞) ∨
      G.chromaticNumber = (((a i).toNat + 1 : ℕ) : ℕ∞))) l (nhds 1) ∧
    Tendsto (fun i => gnmProb (N i) (Nat.floor (P i * ((N i).choose 2 : ℝ))) (fun G =>
      G.chromaticNumber = ((a i).toNat : ℕ∞) ∨
      G.chromaticNumber = (((a i).toNat + 1 : ℕ) : ℕ∞))) l (nhds 1) := by
  have key : ∀ fixed : Bool, Tendsto (fun i => v3GraphLaw fixed (N i) (P i) (fun G =>
      G.chromaticNumber = ((a i).toNat : ℕ∞) ∨
      G.chromaticNumber = (((a i).toNat + 1 : ℕ) : ℕ∞))) l (nhds 1) := by
    intro fixed
    have h1 := (h fixed).const_sub 1
    rw [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [hP] with i hi
      rw [← v31_law_compl hi.2]
      exact v31_law_mono hi.1 hi.2 fixed fun G hG => v31_two_values G hG
    · filter_upwards [hP] with i hi using v31_law_le_one hi.1 hi.2 fixed _
  exact ⟨(key false).congr fun i => v31_law_gnp _ _ _, (key true).congr fun i => v31_law_gnm _ _ _⟩

/-- **Theorem 1.6(a), small supply (`μ ≤ √n / (ln n) ^ 4`).** For `1 ≤ p ln n ≤ 4` there are reals
`z n`, common to `G(n, p)` and `G(n, m)`, such that along every subsequence with small supply:
`σ → 0` gives two consecutive values, `σ → t ∈ (0, ∞)` the rounded normal law, `σ → ∞` the
Gaussian law. -/
theorem main_thm_1_6a_small_supply_trichotomy (p : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4) :
    ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      (∀ᶠ j : ℕ in atTop, v3Mu (φ j) (p (φ j)) (v3ACut (φ j) (p (φ j)))
        ≤ Real.sqrt (φ j : ℝ) / (Real.log (φ j : ℝ)) ^ 4) →
      (Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop (nhds 0) → ∃ k : ℕ → ℕ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
          atTop (nhds 1) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
          atTop (nhds 1)) ∧
      (∀ t u : ℝ, 0 < t → Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop (nhds t) →
        Tendsto (fun j => z (φ j) - (⌊z (φ j)⌋ : ℝ)) atTop (nhds u) → ∀ i : ℤ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
          (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x)) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
          (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x))) ∧
      (Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop atTop → ∀ x : ℝ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / v31Sigma (φ j) (p (φ j)) ≤ x)) atTop
          (nhds (stdNormalCDF x)) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / v31Sigma (φ j) (p (φ j)) ≤ x)) atTop
          (nhds (stdNormalCDF x))) := by
  rw [v31Sigma_eq]
  have hp := hp_lo.and hp_hi
  refine ⟨fun n => v3ZCenter n (p n), fun φ hφ hs => ?_⟩
  have hl : Filter.map φ atTop ≤ atTop := hφ
  have H := fun fixed => v3_theorem_1_6a_small_supply hp hl (eventually_map.mpr hs) fixed
  refine ⟨fun hσ => ⟨fun j => (v3FirstColor (φ j) (p (φ j))).toNat, ?_⟩,
    fun t u ht hσ hu i => ?_, fun hσ x => ?_⟩
  · exact v31_two_point (hφ.eventually (v31_unit (v3_regime_one_four hp)))
      fun fixed => tendsto_map'_iff.mp ((H fixed).1 (tendsto_map'_iff.mpr hσ))
  · rw [v3ls_rounded_normal ht u i]
    have h := fun fixed => tendsto_map'_iff.mp
      ((H fixed).2.1 t u ht (tendsto_map'_iff.mpr hσ) (tendsto_map'_iff.mpr hu) i)
    exact ⟨(h false).congr fun j => v31_law_gnp _ _ _, (h true).congr fun j => v31_law_gnm _ _ _⟩
  · have h := fun fixed => tendsto_map'_iff.mp
      ((H fixed).2.2.1 (tendsto_map'_iff.mpr hσ) x)
    exact ⟨(h false).congr fun j => v31_law_gnp _ _ _, (h true).congr fun j => v31_law_gnm _ _ _⟩

/-- Concentration on boundedly many colours along `φ` forces `σ → 0`, for covering sets indexed by
the position `j` in the subsequence. -/
private theorem v31_small_supply_width_zero {p : ℕ → ℝ}
    (hp : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ) ∧ p n * Real.log (n : ℝ) ≤ 4)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hs : ∀ᶠ j : ℕ in atTop, v3Mu (φ j) (p (φ j)) (v3ACut (φ j) (p (φ j)))
      ≤ Real.sqrt (φ j : ℝ) / (Real.log (φ j : ℝ)) ^ 4)
    (fixed : Bool) {B : ℕ} {S : ℕ → Finset ℕ} (hS : ∀ j, (S j).card ≤ B)
    (h : Tendsto (fun j => v3GraphLaw fixed (φ j) (p (φ j))
      (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1)) :
    Tendsto (fun j => v3Sigma (φ j) (p (φ j))) atTop (nhds 0) := by
  have h0 : Tendsto (fun j => v3GraphLaw fixed (φ j) (p (φ j))
      (fun G => ¬ G.chromaticNumber.toNat ∈ S j)) atTop (nhds 0) := by
    have h1 := h.const_sub 1
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [hφ.eventually (v31_unit (v3_regime_one_four hp))] with j hj
    exact (v31_law_compl hj.2 fixed _).symm
  -- choose one position for every vertex number in the range of `φ`
  have hex : ∃ c : ℕ → ℕ, ∀ j, φ (c (φ j)) = φ j := by
    refine ⟨fun n => if h : ∃ i, φ i = n then h.choose else 0, fun j => ?_⟩
    have hj : ∃ i, φ i = φ j := ⟨j, rfl⟩
    simp only [hj, dite_true]
    exact hj.choose_spec
  obtain ⟨c, hc⟩ := hex
  have hcT : Tendsto (fun j => c (φ j)) atTop atTop := by
    refine tendsto_atTop.2 fun J => ?_
    filter_upwards [hφ.eventually_gt_atTop ((Finset.range J).sup φ)] with j hj
    by_contra hlt
    have h1 := Finset.le_sup (f := φ) (Finset.mem_range.mpr (not_le.mp hlt))
    rw [hc j] at h1
    exact absurd h1 (not_le.mpr hj)
  refine tendsto_map'_iff.mp ((v3_theorem_1_6a_small_supply hp hφ (eventually_map.mpr hs) fixed).2.2.2.mp
    ⟨B, fun n => (S (c n)).map Nat.castEmbedding,
      Eventually.of_forall fun n => by rw [Finset.card_map]; exact hS _, tendsto_map'_iff.mpr ?_⟩)
  refine (h0.comp hcT).congr fun j => ?_
  have key : ∀ (T : Finset ℕ) (a b : ℕ), a = b →
      v3GraphLaw fixed a (p a) (fun G => ¬ G.chromaticNumber.toNat ∈ T)
        = v3GraphLaw fixed b (p b) (fun G => v3Chi G ∉ T.map Nat.castEmbedding) := by
    rintro T a _ rfl
    refine congrArg _ (funext fun G => propext (not_congr ?_))
    simp [v3Chi]
  exact key (S (c (φ j))) _ _ (hc j)

/-- **Theorem 1.6(a), small supply, the criterion.** Along a subsequence with small supply, `χ` is
concentrated on a bounded number of integers if and only if `σ → 0`, in either model. -/
theorem main_thm_1_6a_small_supply_concentration_iff (p : ℕ → ℝ) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop)
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4)
    (hs : ∀ᶠ j : ℕ in atTop, v3Mu (φ j) (p (φ j)) (v3ACut (φ j) (p (φ j)))
      ≤ Real.sqrt (φ j : ℝ) / (Real.log (φ j : ℝ)) ^ 4) :
    (Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop (nhds 0) ↔
      ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G => G.chromaticNumber.toNat ∈ S j))
          atTop (nhds 1)) ∧
    (Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop (nhds 0) ↔
      ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ)))
          (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1)) := by
  have hp := hp_lo.and hp_hi
  have hu := hφ.eventually (v31_unit (v3_regime_one_four hp))
  obtain ⟨z, hz⟩ := main_thm_1_6a_small_supply_trichotomy p hp_lo hp_hi
  have hmem : ∀ {N : ℕ} (k : ℕ) (G : SimpleGraph (Fin N)),
      (G.chromaticNumber = (k : ℕ∞) ∨ G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)) →
        G.chromaticNumber.toNat ∈ ({k, k + 1} : Finset ℕ) := by
    rintro N k G (hG | hG) <;> rw [hG] <;> simp
  refine ⟨⟨fun hσ => ?_, ?_⟩, ⟨fun hσ => ?_, ?_⟩⟩
  · obtain ⟨k, hk, -⟩ := (hz φ hφ hs).1 hσ
    refine ⟨2, fun j => {k j, k j + 1}, fun j => Finset.card_le_two, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hk tendsto_const_nhds ?_ ?_
    · exact hu.mono fun j hj => gnpProb_mono hj.1 hj.2 fun G hG => hmem (k j) G hG
    · exact hu.mono fun j hj => gnpProb_le_one hj.1 hj.2 _
  · rintro ⟨B, S, hS, h⟩
    rw [v31Sigma_eq]
    exact v31_small_supply_width_zero hp hφ hs false hS (h.congr fun j => (v31_law_gnp _ _ _).symm)
  · obtain ⟨k, -, hk⟩ := (hz φ hφ hs).1 hσ
    refine ⟨2, fun j => {k j, k j + 1}, fun j => Finset.card_le_two, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hk tendsto_const_nhds ?_ ?_
    · exact hu.mono fun j hj => gnmProb_mono _ _ fun G hG => hmem (k j) G hG
    · exact hu.mono fun j hj => gnmProb_le_one (v31_floor_le hj.2) _
  · rintro ⟨B, S, hS, h⟩
    rw [v31Sigma_eq]
    exact v31_small_supply_width_zero hp hφ hs true hS (h.congr fun j => (v31_law_gnm _ _ _).symm)

/-- **Theorem 1.6(b), `A < 17`.** At `p = (2 + A ln ln n / ln n) / ln n` with `A < 17`, `χ` is
concentrated on two consecutive integers as `n → ∞` through all integers, with the same two
integers in both models. -/
theorem main_thm_1_6b_below_17 {A : ℝ} (hA : A < 17) :
    ∃ k : ℕ → ℕ,
      Tendsto (fun n : ℕ => gnpProb n (critP A n) (fun G =>
        G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
        atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => gnmProb n (Nat.floor (critP A n * (n.choose 2 : ℝ))) (fun G =>
        G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
        atTop (nhds 1) :=
  ⟨fun n => (v3CritColor A n).toNat,
    v31_two_point (v31_unit (v3_crit_regime A)) (v3_theorem_1_6b_below hA)⟩

/-- **Theorem 1.6(b) at `p = 2 / ln n`.** Two consecutive integers for all `n`, in both models. -/
theorem main_thm_1_6b_two_point_at_two :
    ∃ k : ℕ → ℕ,
      Tendsto (fun n : ℕ => gnpProb n (2 / Real.log (n : ℝ)) (fun G =>
        G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
        atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => gnmProb n (Nat.floor (2 / Real.log (n : ℝ) * (n.choose 2 : ℝ)))
        (fun G => G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
        atTop (nhds 1) := by
  have h : ∀ n : ℕ, critP 0 n = 2 / Real.log (n : ℝ) := fun n => by
    unfold critP; rw [zero_mul, zero_div, add_zero]
  exact ⟨fun n => (v3CritColor 0 n).toNat,
    v31_two_point ((v31_unit (v3_crit_regime 0)).mono fun n hn => by rwa [h n] at hn)
      v3_two_point_at_two⟩

/-- **Theorem 1.6(b), `A = 17`.** Here `ϱ` maximises `ln (1 + r) / √r` and
`t = e^{1/4} π^{-1/4} ln (1 + ϱ) / √ϱ ∈ (0.7761, 0.7762)`. The limsup of `σ_n` is exactly `t`, and it
is attained along infinitely many `n` with `ρ → ϱ`, on which the fractional part of the centre
converges. Along every subsequence with `ρ → ϱ` and convergent fractional part, the rounded normal
law holds in both models. Along every subsequence with `ρ → ϱ`, and so along all `n`, `χ` is not
concentrated on any bounded number of integers. -/
theorem main_thm_1_6b_at_17 :
    ∃ ϱ t : ℝ, (3.9215 : ℝ) < ϱ ∧ ϱ < 3.9216 ∧
      (∀ r : ℝ, 0 < r → Real.log (1 + r) / Real.sqrt r ≤ Real.log (1 + ϱ) / Real.sqrt ϱ) ∧
      t = Real.exp (1 / 4 : ℝ) * (Real.log (1 + ϱ) / Real.sqrt ϱ) / Real.pi ^ (1 / 4 : ℝ) ∧
      (0.7761 : ℝ) < t ∧ t < 0.7762 ∧
      limsup (fun n : ℕ => v31Sigma n (critP 17 n)) atTop = t ∧
      ∃ z : ℕ → ℝ,
        (∃ φ : ℕ → ℕ, ∃ u : ℝ, StrictMono φ ∧
          Tendsto (fun j => v31Rho (φ j) (critP 17 (φ j))) atTop (nhds ϱ) ∧
          Tendsto (fun j => v31Sigma (φ j) (critP 17 (φ j))) atTop (nhds t) ∧
          Tendsto (fun j => z (φ j) - (⌊z (φ j)⌋ : ℝ)) atTop (nhds u)) ∧
        (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
          Tendsto (fun j => v31Rho (φ j) (critP 17 (φ j))) atTop (nhds ϱ) →
          (∀ u : ℝ, Tendsto (fun j => z (φ j) - (⌊z (φ j)⌋ : ℝ)) atTop (nhds u) → ∀ i : ℤ,
            Tendsto (fun j => gnpProb (φ j) (critP 17 (φ j)) (fun G =>
              (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
              (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x)) ∧
            Tendsto (fun j => gnmProb (φ j) (Nat.floor (critP 17 (φ j) * ((φ j).choose 2 : ℝ)))
              (fun G => (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
              (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x))) ∧
          (∀ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) →
            ¬ Tendsto (fun j => gnpProb (φ j) (critP 17 (φ j))
              (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1) ∧
            ¬ Tendsto (fun j => gnmProb (φ j) (Nat.floor (critP 17 (φ j) * ((φ j).choose 2 : ℝ)))
              (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1))) ∧
        (∀ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) →
          ¬ Tendsto (fun n : ℕ => gnpProb n (critP 17 n)
            (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (nhds 1) ∧
          ¬ Tendsto (fun n : ℕ => gnmProb n (Nat.floor (critP 17 n * (n.choose 2 : ℝ)))
            (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (nhds 1)) := by
  rw [v31Sigma_eq, v31Rho_eq]
  have ht0 : 0 < critWindowSigmaMax := by linarith only [v3_sigma_max_bounds.1]
  obtain ⟨hlim, ⟨φ₀, θ, hφ₀, -, -, hρ₀, hσ₀, hθ, -⟩, -⟩ := v3_theorem_1_6b_at_17
  have hno : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      Tendsto (fun j => v3RhoProxy (φ j) (critP 17 (φ j))) atTop (nhds rhoStar) →
      ∀ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) →
        ¬ Tendsto (fun j => gnpProb (φ j) (critP 17 (φ j))
          (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1) ∧
        ¬ Tendsto (fun j => gnmProb (φ j) (Nat.floor (critP 17 (φ j) * ((φ j).choose 2 : ℝ)))
          (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1) := by
    intro φ hφ hρ B S hS
    have hρ' : Tendsto (fun n => v3RhoProxy n (critP 17 n)) (Filter.map φ atTop) (nhds rhoStar) :=
      tendsto_map'_iff.mpr hρ
    have hs := eventually_map.mp (v3_crit_small_supply hφ rhoStar_pos hρ')
    have hσ := tendsto_map'_iff.mp (v3_crit_at_max hφ hρ')
    have hz := fun fixed h => ht0.ne' (tendsto_nhds_unique hσ
      (v31_small_supply_width_zero (v3_crit_narrow 17) hφ hs fixed hS h))
    exact ⟨fun h => hz false (h.congr fun j => (v31_law_gnp _ _ _).symm),
      fun h => hz true (h.congr fun j => (v31_law_gnm _ _ _).symm)⟩
  refine ⟨rhoStar, critWindowSigmaMax, rhoStar_tight_bracket.1, rhoStar_tight_bracket.2,
    fun r hr => critWidthFactor_le_rhoStar hr, rfl, v3_sigma_max_bounds.1, v3_sigma_max_bounds.2,
    hlim, fun n => v3ZCenter n (critP 17 n), ⟨φ₀, θ, hφ₀, hρ₀, hσ₀, hθ⟩,
    fun φ hφ hρ => ⟨fun u hu i => ?_, hno φ hφ hρ⟩, fun B S hS => ?_⟩
  · rw [v3ls_rounded_normal ht0 u i]
    have h := fun fixed => tendsto_map'_iff.mp (v3_rounded_at_17 (l := Filter.map φ atTop) hφ
      (tendsto_map'_iff.mpr hρ) (tendsto_map'_iff.mpr hu) fixed i)
    exact ⟨(h false).congr fun j => v31_law_gnp _ _ _, (h true).congr fun j => v31_law_gnm _ _ _⟩
  · have h := hno φ₀ hφ₀.tendsto_atTop hρ₀ B (fun j => S (φ₀ j)) fun j => hS _
    exact ⟨fun h1 => h.1 (h1.comp hφ₀.tendsto_atTop), fun h1 => h.2 (h1.comp hφ₀.tendsto_atTop)⟩

/-- **Theorem 1.6(b), `A > 17`.** Along infinitely many `n` with `ρ → 1`, the width `σ_n` is of
exact order `(ln n) ^ ((A - 17) / 4)` and tends to infinity. Along every subsequence with `ρ → 1`
the Gaussian law holds in both models with the same centres. Along all `n`, `χ` is not
concentrated on any bounded number of integers. -/
theorem main_thm_1_6b_above_17 {A : ℝ} (hA : 17 < A) :
    ∃ z : ℕ → ℝ,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j => v31Rho (φ j) (critP A (φ j))) atTop (nhds 1) ∧
        Tendsto (fun j => v31Sigma (φ j) (critP A (φ j))) atTop atTop ∧
        Tendsto (fun j => v31Sigma (φ j) (critP A (φ j))
            / Real.log (φ j : ℝ) ^ ((A - 17) / 4 : ℝ)) atTop
          (nhds (Real.exp (1 / 4 : ℝ) * (Real.log (1 + 1) / Real.sqrt 1)
            / Real.pi ^ (1 / 4 : ℝ)))) ∧
      (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
        Tendsto (fun j => v31Rho (φ j) (critP A (φ j))) atTop (nhds 1) → ∀ x : ℝ,
        Tendsto (fun j => gnpProb (φ j) (critP A (φ j)) (fun G =>
          ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / v31Sigma (φ j) (critP A (φ j)) ≤ x)) atTop
          (nhds (stdNormalCDF x)) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (critP A (φ j) * ((φ j).choose 2 : ℝ)))
          (fun G => ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / v31Sigma (φ j) (critP A (φ j)) ≤ x))
          atTop (nhds (stdNormalCDF x))) ∧
      (∀ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) →
        ¬ Tendsto (fun n : ℕ => gnpProb n (critP A n)
          (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (nhds 1) ∧
        ¬ Tendsto (fun n : ℕ => gnmProb n (Nat.floor (critP A n * (n.choose 2 : ℝ)))
          (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (nhds 1)) := by
  rw [v31Sigma_eq, v31Rho_eq]
  obtain ⟨φ₀, hφ₀, hρ₀, hσ₀, hC₀⟩ := v3_above_17_attainment hA
  refine ⟨fun n => v3ZCenter n (critP A n), ⟨φ₀, hφ₀, hρ₀, hσ₀, hC₀⟩, fun φ hφ hρ x => ?_,
    fun B S hS => ?_⟩
  · have h := fun fixed => tendsto_map'_iff.mp (v3_gaussian_above_17 hA (l := Filter.map φ atTop) hφ
      (tendsto_map'_iff.mpr hρ) fixed x)
    exact ⟨(h false).congr fun j => v31_law_gnp _ _ _, (h true).congr fun j => v31_law_gnm _ _ _⟩
  · have hT := hφ₀.tendsto_atTop
    have hs := eventually_map.mp (v3_crit_small_supply hT one_pos
      (tendsto_map'_iff.mpr hρ₀ : Tendsto (fun n => v3RhoProxy n (critP A n)) _ _))
    have hz := fun fixed h => not_tendsto_nhds_of_tendsto_atTop hσ₀ 0
      (v31_small_supply_width_zero (S := fun j => S (φ₀ j)) (v3_crit_narrow A) hT hs fixed
        (fun j => hS _) h)
    exact ⟨fun h => hz false ((h.comp hT).congr fun j => (v31_law_gnp _ _ _).symm),
      fun h => hz true ((h.comp hT).congr fun j => (v31_law_gnm _ _ _).symm)⟩

/-- **Theorem 1.6(b), natural density one.** For every fixed `A` there is a set of integers of
natural density `1` along which `χ` takes one of two consecutive values, the same two in both
models. -/
theorem main_thm_1_6b_density_one (A : ℝ) :
    ∃ (S : Set ℕ) (k : ℕ → ℕ),
      Tendsto (fun X : ℕ => (((Finset.range X).filter (fun n => n ∈ S)).card : ℝ) / (X : ℝ))
        atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => gnpProb n (critP A n) (fun G =>
        G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
        (atTop ⊓ Filter.principal S) (nhds 1) ∧
      Tendsto (fun n : ℕ => gnmProb n (Nat.floor (critP A n * (n.choose 2 : ℝ))) (fun G =>
        G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
        (atTop ⊓ Filter.principal S) (nhds 1) := by
  obtain ⟨S, hS, h⟩ := v3_theorem_1_6b_density_one A
  exact ⟨S, fun n => (v3CritColor A n).toNat, hS,
    v31_two_point ((v31_unit (v3_crit_regime A)).filter_mono inf_le_left) h⟩

/-! ### Theorem 1.7(a)-(b): the Gaussian law for every `n` and the exact window `A' = 52` -/

/-- **Theorem 1.7(a), Gaussian law along subsequences.** Let `p ln n ≥ 1` and `p ln ln n → 0`.
There are reals `z n`, common to both models, with `(χ - z) / σ_tot ⇒ N(0, 1)` along every
subsequence with `σ_tot → ∞`. -/
theorem main_thm_1_7a_gaussian_law (p : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : Tendsto (fun n : ℕ => p n * Real.log (Real.log (n : ℝ))) atTop (nhds 0)) :
    ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      Tendsto (fun j => v31SigmaTot (φ j) (p (φ j))) atTop atTop → ∀ x : ℝ,
      Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + x * v31SigmaTot (φ j) (p (φ j))))
        atTop (nhds (stdNormalCDF x)) ∧
      Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + x * v31SigmaTot (φ j) (p (φ j))))
        atTop (nhds (stdNormalCDF x)) := by
  rw [v31SigmaTot_eq]
  exact ⟨fun n => v3TLCenter n (p n), fun φ hφ hσ x =>
    ⟨thm17a_gaussian_gnp ⟨hp_lo, hp_hi⟩ hφ hσ x, thm17a_gaussian_gnm ⟨hp_lo, hp_hi⟩ hφ hσ x⟩⟩

/-- **Theorem 1.7(a), width bounds.** Here `H = 1 / (-ln (1 - p))`. -/
theorem main_thm_1_7a_width_bounds (p : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : Tendsto (fun n : ℕ => p n * Real.log (Real.log (n : ℝ))) atTop (nhds 0)) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ᶠ n : ℕ in atTop,
      v31SigmaTot n (p n) ≤ C₀ * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-v3H (p n))
        / (v3H (p n) ^ (7 / 4 : ℝ) * Real.log (n : ℝ) ^ (5 / 2 : ℝ)) ∧
      (v3H (p n) * Real.log (n : ℝ) ^ (1 / 2 : ℝ)
          ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * v3H (p n)) →
        c₀ * (n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-v3H (p n))
          / (v3H (p n) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) ^ (9 / 4 : ℝ)) ≤ v31SigmaTot n (p n)) := by
  rw [v31SigmaTot_eq]; exact thm17a_width_bounds ⟨hp_lo, hp_hi⟩

/-- **Theorem 1.7(a), every `n`.** If `p ln n ≥ 4 + A' ln ln n / ln n` with fixed `A' > 52` and
`p ln ln n → 0`, then `σ_tot → ∞` and the Gaussian law holds in both models as `n → ∞` through all
integers; every interval of length `o(σ_tot)` has probability `o(1)`, uniformly in position. -/
theorem main_thm_1_7a_every_n {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ)
    (hp_strip : ∀ᶠ n : ℕ in atTop, 4 + A' * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
      ≤ p n * Real.log (n : ℝ))
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : Tendsto (fun n : ℕ => p n * Real.log (Real.log (n : ℝ))) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => v31SigmaTot n (p n)) atTop atTop ∧
    ∃ z : ℕ → ℝ,
      (∀ x : ℝ, Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z n + x * v31SigmaTot n (p n)))
        atTop (nhds (stdNormalCDF x))) ∧
      (∀ x : ℝ, Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z n + x * v31SigmaTot n (p n)))
        atTop (nhds (stdNormalCDF x))) ∧
      (∀ ℓ : ℕ → ℝ, Tendsto (fun n : ℕ => ℓ n / v31SigmaTot n (p n)) atTop (nhds 0) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
          gnpProb n (p n) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
            (G.chromaticNumber.toNat : ℝ) ≤ y + ℓ n) ≤ ε ∧
          gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
            y ≤ (G.chromaticNumber.toNat : ℝ) ∧ (G.chromaticNumber.toNat : ℝ) ≤ y + ℓ n) ≤ ε) := by
  rw [v31SigmaTot_eq]
  exact ⟨thm17_width_above_52 hA ⟨hp_lo, hp_hi⟩ hp_strip, fun n => v3TLCenter n (p n),
    thm17_every_n_above_52 hA ⟨hp_lo, hp_hi⟩ hp_strip⟩

/-- **Theorem 1.7(b), the three limit laws.** Let `p = (4 + A'_n ln ln n / ln n) / ln n` with
`A'_n` bounded. There are reals `z n`, common to both models, such that along every subsequence:
`σ_tot → 0` gives the two values `⌊z + 1/2⌋, ⌊z + 1/2⌋ + 1`; `σ_tot → t ∈ (0, ∞)` gives the rounded
normal law; `σ_tot → ∞` gives the Gaussian law. -/
theorem main_thm_1_7b_limit_laws (A' : ℕ → ℝ)
    (hA' : ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ B) :
    ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      (Tendsto (fun j => v31SigmaTot (φ j) (win52PSeq A' (φ j))) atTop (nhds 0) →
        Tendsto (fun j => gnpProb (φ j) (win52PSeq A' (φ j)) (fun G =>
          G.chromaticNumber = ((Nat.floor (z (φ j) + 1 / 2) : ℕ) : ℕ∞) ∨
          G.chromaticNumber = ((Nat.floor (z (φ j) + 1 / 2) + 1 : ℕ) : ℕ∞))) atTop (nhds 1) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (win52PSeq A' (φ j) * ((φ j).choose 2 : ℝ)))
          (fun G => G.chromaticNumber = ((Nat.floor (z (φ j) + 1 / 2) : ℕ) : ℕ∞) ∨
          G.chromaticNumber = ((Nat.floor (z (φ j) + 1 / 2) + 1 : ℕ) : ℕ∞))) atTop (nhds 1)) ∧
      (∀ t u : ℝ, 0 < t →
        Tendsto (fun j => v31SigmaTot (φ j) (win52PSeq A' (φ j))) atTop (nhds t) →
        Tendsto (fun j => Int.fract (z (φ j))) atTop (nhds u) → ∀ i : ℤ,
        Tendsto (fun j => gnpProb (φ j) (win52PSeq A' (φ j)) (fun G =>
          (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
          (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x)) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (win52PSeq A' (φ j) * ((φ j).choose 2 : ℝ)))
          (fun G => (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
          (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x))) ∧
      (Tendsto (fun j => v31SigmaTot (φ j) (win52PSeq A' (φ j))) atTop atTop → ∀ x : ℝ,
        Tendsto (fun j => gnpProb (φ j) (win52PSeq A' (φ j)) (fun G =>
          (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + x * v31SigmaTot (φ j) (win52PSeq A' (φ j))))
          atTop (nhds (stdNormalCDF x)) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (win52PSeq A' (φ j) * ((φ j).choose 2 : ℝ)))
          (fun G =>
          (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + x * v31SigmaTot (φ j) (win52PSeq A' (φ j))))
          atTop (nhds (stdNormalCDF x))) := by
  rw [v31SigmaTot_eq]
  refine ⟨fun n => v3TLCenter n (win52PSeq A' n), fun φ hφ =>
    ⟨fun hσ => thm17b_two_point hA' hφ hσ, fun t u ht hσ hu i => ?_,
      fun hσ x => thm17b_gaussian hA' hφ hσ x⟩⟩
  rw [v3ls_rounded_normal ht u i, stdNormalCDF_rounded ht u i]
  exact thm17b_rounded_gaussian hA' hφ ht hσ hu i

/-- **Theorem 1.7(b), width at the cutoff `A' = 52`.** The liminf of `σ_tot` is
`√(2 √(16 e^{3/2} / π)) ∈ (3.0911, 3.0912)`, attained along a subsequence with
`μ_{α₊} / (ln n) ^ 4 → √(16 e^{3/2} / π) ∈ (4.7775, 4.7776)`. -/
theorem main_thm_1_7b_width_at_52 :
    let r : ℝ := Real.sqrt (16 * Real.exp (3 / 2 : ℝ) / Real.pi)
    let t : ℝ := Real.sqrt (2 * r)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, t - ε ≤ v31SigmaTot n (win52P 52 n)) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => v3Mu (φ j) (win52P 52 (φ j)) (v3ACut (φ j) (win52P 52 (φ j)))
        / Real.log (φ j : ℝ) ^ (4 : ℝ)) atTop (nhds r) ∧
      Tendsto (fun j => v31SigmaTot (φ j) (win52P 52 (φ j))) atTop (nhds t)) ∧
    ((3.0911 : ℝ) < t ∧ t < 3.0912) ∧ ((4.7775 : ℝ) < r ∧ r < 4.7776) := by
  rw [v31SigmaTot_eq]
  obtain ⟨h1, h2, _, h4, h5⟩ := thm17b_at_52_width
  exact ⟨h1, h2, h4, h5⟩

/-- **Theorem 1.7(b), width above the cutoff.** For fixed `A' > 52`,
`σ_tot = Ω((ln n) ^ ((A' - 52) / 16))` through all integers. -/
theorem main_thm_1_7b_width_above_52 {A' : ℝ} (hA : 52 < A') : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop,
      c * Real.log (n : ℝ) ^ ((A' - 52) / 16 : ℝ) ≤ v31SigmaTot n (win52P A' n) := by
  rw [v31SigmaTot_eq]; exact thm17b_above_52_width hA

/-- **Theorem 1.7(b), the exact cutoff `A' = 52`.** Below it, `χ` takes two consecutive values
along infinitely many `n`. At it, `χ` is not concentrated on any bounded interval, for any large
`n`. Above it, the Gaussian law holds through all integers. All in both models. -/
theorem main_thm_1_7b_cutoff_52 (A' : ℝ) :
    (A' < 52 → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k : ℕ → ℕ,
      Tendsto (fun j => gnpProb (φ j) (win52P A' (φ j)) (fun G =>
        G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
        atTop (nhds 1) ∧
      Tendsto (fun j => gnmProb (φ j) (Nat.floor (win52P A' (φ j) * ((φ j).choose 2 : ℝ)))
        (fun G => G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
        atTop (nhds 1)) ∧
    (A' = 52 → ∀ ℓ : ℕ, ∃ c : ℝ, c < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      gnpProb n (win52P A' n) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
        (G.chromaticNumber.toNat : ℝ) ≤ y + (ℓ : ℝ)) ≤ c ∧
      gnmProb n (Nat.floor (win52P A' n * (n.choose 2 : ℝ))) (fun G =>
        y ≤ (G.chromaticNumber.toNat : ℝ) ∧
        (G.chromaticNumber.toNat : ℝ) ≤ y + (ℓ : ℝ)) ≤ c) ∧
    (52 < A' → ∃ z : ℕ → ℝ, ∀ x : ℝ,
      Tendsto (fun n : ℕ => gnpProb n (win52P A' n) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z n + x * v31SigmaTot n (win52P A' n)))
        atTop (nhds (stdNormalCDF x)) ∧
      Tendsto (fun n : ℕ => gnmProb n (Nat.floor (win52P A' n * (n.choose 2 : ℝ))) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z n + x * v31SigmaTot n (win52P A' n)))
        atTop (nhds (stdNormalCDF x))) := by
  rw [v31SigmaTot_eq]
  obtain ⟨h1, h2, h3⟩ := thm17b_cutoff_52 A'
  exact ⟨h1, h2, fun hA => ⟨fun n => v3TLCenter n (win52P A' n), h3 hA⟩⟩

end ChiGnpE2E
