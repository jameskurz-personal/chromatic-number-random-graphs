module

public import ChiGnpE2E.V3MainAndAudit
public import ChiGnpE2E.V3CorrStar
public import ChiGnpE2E.V3CorrPhase
public import ChiGnpE2E.V3CorrMain
import Mathlib.Tactic

/-!
# Paper 13 v4.0: Main Theorems 1.9-1.12 (`V4MainAndAudit`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The statements of Theorems 1.9-1.12 without library-internal structures, over `SimpleGraph (Fin n)` and
`SimpleGraph.chromaticNumber`, for `G(n, p)` and for `G(n, m)` with `m = ⌊p N⌋`. The density range is the whole
strip `4 + A' log log n / log n ≤ p log n`, `p ≤ 1 - e^{-1/6}`, with any fixed `A' > 52`.

- Theorem 1.9: `main_thm_1_9_comparison`.
- Theorem 1.10: `main_thm_1_10_width_lower` (11), `main_thm_1_10_width_upper` (12).
- Theorem 1.11: `main_thm_1_11a_interior`, `main_thm_1_11b_every_n`, `main_thm_1_11b_below_two`,
  `main_thm_1_11c_bounded`.
- Theorem 1.12: `main_thm_1_12a_collapse`, `main_thm_1_12b_crowding`, `main_thm_1_12_threshold_two`.
- One centre for all of them: `main_thm_1_10_to_1_12_common_centre`.
- The hypotheses on the phase in Theorem 1.11(a) and (c) are met: `main_thm_1_11a_realized`,
  `main_thm_1_11c_realized`.

The range is split at `H^100 = log n`. Below, the corridor modules `V3Corr*` apply and the centre is the zero
`zStar` of `E_p[𝔉_z]`; above, the results of v3.1 apply with the centre `v3TLCenter`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology Corr
open scoped BigOperators Classical

/-! ### Part 1: Definitions used in the statements -/

/-- `𝔉_z(G)` for real `z`: the logarithm of the sum over all matchings `M` of at most `n / (s₀ H⁴)` pairwise
disjoint independent sets of sizes `α₊, α₊ - 1, α₊ - 2` of the saddle weights
`exp S₊(n - |⋃ M|, z - |M|)` with cap `α₊ - 3`. -/
noncomputable def v4MatchingSum (n : ℕ) (p z : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.log (∑ M ∈ matchingsIn ⌊(n : ℝ) / (v31S0 n p * v3H p ^ 4)⌋₊
      ((labels n (v3ACut n p)).filter (isIndepSet G)),
    Real.exp (SPlusR (v3ACut n p - 3) (v3q p) (n - (matchingVerts M).card) (z - M.card)))

/-- The phase `x_n = log μ_{α₊} / log n`. -/
noncomputable def v4Phase (n : ℕ) (p : ℝ) : ℝ := Real.log (v3Mu n p (v3ACut n p)) / Real.log (n : ℝ)

/-- The tilt with mean `s` on the sizes `1, …, A`. -/
noncomputable def v4Tilt (A : ℕ) (q s : ℝ) : ℝ :=
  if h : ∃ ν : ℝ, 0 < ν ∧ ∑ i ∈ Finset.Icc 1 A, (i : ℝ) * tiltedWeight ν q i
      = s * ∑ i ∈ Finset.Icc 1 A, tiltedWeight ν q i
  then h.choose else 1

/-- `π̂_u`: the saddle law on `1, …, α₊ - 1` with mean `n / z`, extrapolated to `u = α₊`. -/
noncomputable def v4PiHat (n : ℕ) (p z : ℝ) (u : ℕ) : ℝ :=
  tiltedWeight (v4Tilt (v3ACut n p - 1) (v3q p) ((n : ℝ) / z)) (v3q p) u
    / ∑ i ∈ Finset.Icc 1 (v3ACut n p - 1), tiltedWeight (v4Tilt (v3ACut n p - 1) (v3q p) ((n : ℝ) / z)) (v3q p) i

/-- The scale `σ̂` of Theorem 1.11(c), at the centre `z`. -/
noncomputable def v4SigmaHat (n : ℕ) (p z : ℝ) : ℝ :=
  Real.sqrt (∑ u ∈ {v3ACut n p, v3ACut n p - 1},
    v3Mu n p u * Real.log (1 + z * v4PiHat n p z u / v3Mu n p u) ^ 2) / v31D n p

/-- The density range: `4 + A' log log n / log n ≤ p log n` and `p ≤ 1 - e^{-1/6}`, for large `n`. -/
def V4Strip (A' : ℝ) (p : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, 4 + A' * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ p n * Real.log (n : ℝ) ∧
    p n ≤ 1 - Real.exp (-1 / 6)

/-- Normal limit of `(χ - z) / σ` along `φ`, in `G(n, p)` and in `G(n, ⌊pN⌋)`. -/
def V4Normal (p : ℕ → ℝ) (φ : ℕ → ℕ) (z σ : ℕ → ℝ) : Prop :=
  ∀ x : ℝ,
    Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
      (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + x * σ (φ j))) atTop (nhds (stdNormalCDF x)) ∧
    Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
      (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + x * σ (φ j))) atTop (nhds (stdNormalCDF x))

/-- `z_n` is the only zero of `z ↦ E_p[𝔉_z]` in the band, for all large `n` with `p ≥ c / log log n`. -/
def V4Root (p z : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, c / Real.log (Real.log (n : ℝ)) ≤ p n →
    0 < z n ∧ |(n : ℝ) / z n - v31S0 n (p n)| ≤ 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ∧
    gnpExp n (p n) (v4MatchingSum n (p n) (z n)) = 0 ∧
    ∀ y : ℝ, 0 < y → |(n : ℝ) / y - v31S0 n (p n)| ≤ 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) →
      gnpExp n (p n) (v4MatchingSum n (p n) y) = 0 → y = z n

/-- `P(|χ - z_n| > n^{ϖ_n + ε}) → 0` for every `ε > 0`, in both models. -/
def V4WidthUpper (p z : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
      (n : ℝ) ^ (varpi n (p n) + ε) < |(G.chromaticNumber.toNat : ℝ) - z n|)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
      (n : ℝ) ^ (varpi n (p n) + ε) < |(G.chromaticNumber.toNat : ℝ) - z n|)) atTop (nhds 0)

/-- `P = T u² / n`, with `T = n e^{-2H} / (H^{3/2} log n)`. -/
noncomputable def v4Pack (n : ℕ) (p : ℝ) (u : ℕ) : ℝ := v3TwoLayerT n p * (u : ℝ) ^ 2 / (n : ℝ)

/-- The window (15) along `φ`, for the sizes `u j ∈ {α₊, α₊ - 1}`, with `h_P = log P / P`. -/
def V4Window (p : ℕ → ℝ) (φ u : ℕ → ℕ) : Prop :=
  (∀ j, u j = v3ACut (φ j) (p (φ j)) ∨ u j = v3ACut (φ j) (p (φ j)) - 1) ∧
  Tendsto (fun j => v4Pack (φ j) (p (φ j)) (u j)) atTop atTop ∧
  Tendsto (fun j => v3Mu (φ j) (p (φ j)) (u j) / (v3TwoLayerT (φ j) (p (φ j))
    * (Real.log (v4Pack (φ j) (p (φ j)) (u j)) / v4Pack (φ j) (p (φ j)) (u j)))) atTop atTop ∧
  Tendsto (fun j => v3Mu (φ j) (p (φ j)) (u j)
    * Real.sqrt (Real.log (v4Pack (φ j) (p (φ j)) (u j)) / v4Pack (φ j) (p (φ j)) (u j))
    / v3TwoLayerT (φ j) (p (φ j))) atTop (nhds 0)

/-- Collapse along `φ` in both models: `(𝔉_{z_n} - E_p 𝔉_{z_n}) / (D σ_tot) → 0` and `(χ - z_n) / σ_tot → 0` in
probability. The mean of `𝔉` is always taken in `G(n, p)`. -/
def V4Collapse (p : ℕ → ℝ) (φ : ℕ → ℕ) (z : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    (Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
        η * (v31D (φ j) (p (φ j)) * v31SigmaTot (φ j) (p (φ j)))
          < |v4MatchingSum (φ j) (p (φ j)) (z (φ j)) G
            - gnpExp (φ j) (p (φ j)) (v4MatchingSum (φ j) (p (φ j)) (z (φ j)))|)) atTop (nhds 0) ∧
      Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
        η * (v31D (φ j) (p (φ j)) * v31SigmaTot (φ j) (p (φ j)))
          < |v4MatchingSum (φ j) (p (φ j)) (z (φ j)) G
            - gnpExp (φ j) (p (φ j)) (v4MatchingSum (φ j) (p (φ j)) (z (φ j)))|)) atTop (nhds 0)) ∧
    (Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
        η * v31SigmaTot (φ j) (p (φ j)) < |(G.chromaticNumber.toNat : ℝ) - z (φ j)|)) atTop (nhds 0) ∧
      Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
        η * v31SigmaTot (φ j) (p (φ j)) < |(G.chromaticNumber.toNat : ℝ) - z (φ j)|)) atTop (nhds 0))

/-! ### Part 2: The definitions agree with the library -/

theorem v4MatchingSum_eq : v4MatchingSum = FpR := by
  funext n p z G
  unfold v4MatchingSum FpR flZ mStar avail
  rw [v31S0_eq]; rfl

/-- The tilt with a given mean over nonempty sizes is unique. -/
theorem v4_tilt_unique {A : ℕ} (hA : 2 ≤ A) {q s ν₁ ν₂ : ℝ} (hs : 1 < s) (h1 : 0 < ν₁) (h2 : 0 < ν₂)
    (e1 : tiltedMp A ν₁ q = s * tiltedZp A ν₁ q) (e2 : tiltedMp A ν₂ q = s * tiltedZp A ν₂ q) : ν₁ = ν₂ := by
  have key : ∀ a b : ℝ, 0 < a → a < b → tiltedMp A a q = s * tiltedZp A a q →
      tiltedMp A b q = s * tiltedZp A b q → False := by
    intro a b ha hab ea eb
    have hb : 0 < b := ha.trans hab
    set t := b / a with ht
    have ht1 : 1 < t := (one_lt_div ha).mpr hab
    have ht0 : 0 < t := by linarith
    have hbt : b = t * a := by rw [ht]; field_simp
    have hw : ∀ i : ℕ, tiltedWeight b q i = t ^ i * tiltedWeight a q i := by
      intro i; unfold tiltedWeight; rw [hbt, mul_pow]; ring
    have ea' : ∑ i ∈ Finset.Icc 1 A, ((i : ℝ) - s) * tiltedWeight a q i = 0 := by
      unfold tiltedMp tiltedZp at ea
      rw [Finset.mul_sum] at ea
      rw [Finset.sum_congr rfl fun i _ => sub_mul _ _ _, Finset.sum_sub_distrib, ea, sub_self]
    have eb' : ∑ i ∈ Finset.Icc 1 A, ((i : ℝ) - s) * tiltedWeight b q i = 0 := by
      unfold tiltedMp tiltedZp at eb
      rw [Finset.mul_sum] at eb
      rw [Finset.sum_congr rfl fun i _ => sub_mul _ _ _, Finset.sum_sub_distrib, eb, sub_self]
    have hterm : ∀ i ∈ Finset.Icc 1 A, t ^ s * (((i : ℝ) - s) * tiltedWeight a q i)
        ≤ ((i : ℝ) - s) * tiltedWeight b q i := by
      intro i _
      have hwp := tiltedWeight_pos ha q i
      rw [hw i, ← Real.rpow_natCast t i]
      rcases le_total (i : ℝ) s with h | h
      · have := Real.rpow_le_rpow_of_exponent_le ht1.le h
        nlinarith [mul_nonneg (sub_nonneg.mpr h) hwp.le]
      · have := Real.rpow_le_rpow_of_exponent_le ht1.le h
        nlinarith [mul_nonneg (sub_nonneg.mpr h) hwp.le]
    have hstrict : t ^ s * (((1 : ℕ) : ℝ) - s) * tiltedWeight a q 1 < (((1 : ℕ) : ℝ) - s) * tiltedWeight b q 1 := by
      have hwp := tiltedWeight_pos ha q 1
      rw [hw 1, ← Real.rpow_natCast t 1]
      have h3 : t ^ (((1 : ℕ) : ℝ)) < t ^ s := Real.rpow_lt_rpow_of_exponent_lt ht1 (by push_cast; exact hs)
      have h4 : 0 < s - ((1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith [mul_pos h4 hwp]
    have hlt := Finset.sum_lt_sum hterm ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by linarith⟩
    rw [← Finset.mul_sum, ea', eb', mul_zero] at hlt
    exact lt_irrefl _ hlt
  rcases lt_trichotomy ν₁ ν₂ with h | h | h
  · exact (key _ _ h1 h e1 e2).elim
  · exact h
  · exact (key _ _ h2 h e2 e1).elim

theorem v4Tilt_eq {A : ℕ} (q : ℝ) {s : ℝ} (h1 : 1 < s) (h2 : s < (A : ℝ)) : v4Tilt A q s = plusNu A q s := by
  obtain ⟨p1, p2⟩ := plusNu_spec q h1 h2
  have hex : ∃ ν : ℝ, 0 < ν ∧ ∑ i ∈ Finset.Icc 1 A, (i : ℝ) * tiltedWeight ν q i
      = s * ∑ i ∈ Finset.Icc 1 A, tiltedWeight ν q i := ⟨_, p1, p2⟩
  unfold v4Tilt
  rw [dite_eq_left hex]
  have hA : 2 ≤ A := by
    have : (1 : ℝ) < A := h1.trans h2
    exact_mod_cast this
  exact v4_tilt_unique hA h1 hex.choose_spec.1 p1 hex.choose_spec.2 p2

theorem v4SigmaHat_eq {n : ℕ} {p z : ℝ} (h1 : 1 < (n : ℝ) / z) (h2 : (n : ℝ) / z < ((v3ACut n p - 1 : ℕ) : ℝ)) :
    v4SigmaHat n p z = sigHat n p z := by
  unfold v4SigmaHat sigHat v4PiHat piHat
  rw [v4Tilt_eq _ h1 h2, v31D_eq]; rfl

/-! ### Part 3: The two sides of the density range -/

/-- **The centre `z_n`.** -/
noncomputable def v4Centre (n : ℕ) (p : ℝ) : ℝ :=
  if v3H p ^ 100 ≤ v3L n then zStar n p else v3TLCenter n p

theorem v4_L_top : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Densities in the strip are positive and eventually in the corridor when `H^100 ≤ log n`. -/
theorem V4Strip.facts {A' : ℝ} (hA : 0 < A') {p : ℕ → ℝ} (hp : V4Strip A' p) :
    ∀ᶠ n : ℕ in atTop, 0 < p n ∧ p n ≤ 1 / 2 ∧ 6 ≤ v3H (p n) ∧ 1 ≤ p n * v3L n ∧
      (v3H (p n) ^ 100 ≤ v3L n → RG 3000 n (p n)) := by
  have hK : ∀ᶠ L : ℝ in atTop, 3000 * Real.log L / L + 1 / L ≤ 1 / Real.sqrt L := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := Real.tendsto_sqrt_atTop
    filter_upwards [(h1.comp h2).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 12000 by norm_num)),
      h2.eventually_ge_atTop 2, eventually_gt_atTop 0] with L h3 h4 h5
    have h3' : Real.log (Real.sqrt L) / Real.sqrt L < 1 / 12000 := h3
    have hs : 0 < Real.sqrt L := by linarith
    have hsq := Real.mul_self_sqrt h5.le
    rw [div_lt_iff₀ hs] at h3'
    have h6 : Real.log L = 2 * Real.log (Real.sqrt L) := by rw [Real.log_sqrt h5.le]; ring
    rw [← add_div, div_le_div_iff₀ h5 hs, one_mul, h6]
    calc (3000 * (2 * Real.log (Real.sqrt L)) + 1) * Real.sqrt L
        ≤ Real.sqrt L * Real.sqrt L := by gcongr; linarith
      _ = L := hsq
  filter_upwards [hp, v4_L_top.eventually_ge_atTop (Real.exp 1), v4_L_top.eventually hK] with n ⟨h1, h2⟩ h3 h4
  have hL : 0 < v3L n := (Real.exp_pos 1).trans_le h3
  have hl : 1 ≤ Real.log (v3L n) := by rw [Real.le_log_iff_exp_le hL]; exact h3
  have h1' : 4 + A' * Real.log (v3L n) / v3L n ≤ p n * v3L n := h1
  have h5 : 0 < A' * Real.log (v3L n) / v3L n := by positivity
  have hp0 : 0 < p n := by
    by_contra h
    have : p n * v3L n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hL.le
    linarith
  have hH := six_le_v3H hp0 h2
  have hp2 : p n ≤ 1 / 2 := by
    have h6 : 5 / 6 ≤ Real.exp (-1 / 6 : ℝ) := by
      have := Real.add_one_le_exp (-1 / 6 : ℝ); linarith
    linarith
  exact ⟨hp0, hp2, hH, by linarith, fun h => ⟨hp0, by linarith, hH, h, by norm_num, h4⟩⟩

/-- Replacement of the density at the indices of the corridor. -/
noncomputable def v4Fill (p : ℕ → ℝ) (n : ℕ) : ℝ := if v3H (p n) ^ 100 ≤ v3L n then 5 / v3L n else p n

/-- The filled sequence lies in the range of v3.1. -/
theorem V4Strip.fill {A' : ℝ} (hA : 52 < A') {p : ℕ → ℝ} (hp : V4Strip A' p) :
    V3Range (v4Fill p) ∧ ∀ᶠ n : ℕ in atTop, 4 + A' * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
      ≤ v4Fill p n * Real.log (n : ℝ) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hll := (h1.comp v4_L_top).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / A' by positivity))
  have hstrip : ∀ᶠ n : ℕ in atTop, 4 + A' * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
      ≤ v4Fill p n * Real.log (n : ℝ) := by
    filter_upwards [hp, hll, v4_L_top.eventually_ge_atTop 1] with n ⟨h2, _⟩ h3 h4
    unfold v4Fill
    split_ifs with h
    · have h3' : Real.log (v3L n) / v3L n < 1 / A' := h3
      have hL : 0 < v3L n := by linarith
      change 4 + A' * Real.log (v3L n) / v3L n ≤ 5 / v3L n * v3L n
      rw [div_mul_cancel₀ _ hL.ne', mul_div_assoc]
      rw [lt_div_iff₀ (by linarith)] at h3'
      linarith
    · exact h2
  refine ⟨⟨?_, ?_⟩, hstrip⟩
  · filter_upwards [hstrip, v4_L_top.eventually_ge_atTop (Real.exp 1)] with n h2 h3
    have hL : 0 < v3L n := (Real.exp_pos 1).trans_le h3
    have hl : 1 ≤ Real.log (v3L n) := by rw [Real.le_log_iff_exp_le hL]; exact h3
    have h5 : 0 < A' * Real.log (v3L n) / v3L n := by positivity
    have h2' : 4 + A' * Real.log (v3L n) / v3L n ≤ v4Fill p n * Real.log (n : ℝ) := h2
    linarith
  · -- `p log log n ≤ (L^{-1/100} + 5 / L) log L`
    have g1 : Tendsto (fun x : ℝ => Real.log x * x ^ (-(1 / 100 : ℝ)) + 5 * (Real.log x / x)) atTop (𝓝 0) := by
      have g2 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)
      have g3 := g2.tendsto_div_nhds_zero
      have g4 : Tendsto (fun x : ℝ => Real.log x * x ^ (-(1 / 100 : ℝ))) atTop (𝓝 0) := by
        refine g3.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        rw [Real.rpow_neg hx.le, div_eq_mul_inv]
      simpa using g4.add (h1.const_mul 5)
    refine squeeze_zero' ?_ ?_ (g1.comp v4_L_top)
    · filter_upwards [hp.facts (by linarith), v4_L_top.eventually_ge_atTop 1] with n ⟨h2, _⟩ h3
      have hl : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg h3
      have hL : 0 < v3L n := by linarith
      unfold v4Fill; split_ifs <;> positivity
    · filter_upwards [hp.facts (by linarith), v4_L_top.eventually_ge_atTop 1] with n ⟨h2, h2', h6, _⟩ h3
      have hL : 0 < v3L n := by linarith
      have hl : 0 ≤ Real.log (v3L n) := Real.log_nonneg h3
      have hr : 0 < v3L n ^ (-(1 / 100 : ℝ)) := Real.rpow_pos_of_pos hL _
      simp only [Function.comp]
      change v4Fill p n * Real.log (v3L n) ≤ _
      have hb : v4Fill p n ≤ v3L n ^ (-(1 / 100 : ℝ)) + 5 / v3L n := by
        unfold v4Fill
        split_ifs with h
        · linarith
        · have hH0 : 0 < v3H (p n) := by linarith
          have h7 : v3L n ^ (1 / 100 : ℝ) ≤ v3H (p n) := by
            have h8 := Real.rpow_le_rpow hL.le (not_le.mp h).le (show (0 : ℝ) ≤ 1 / 100 by norm_num)
            rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le] at h8
            norm_num at h8 ⊢; exact h8
          have h9 : p n ≤ 1 / v3H (p n) := by
            have h10 := v3q_ge_p (p := p n) (by linarith)
            unfold v3H; rwa [one_div_one_div]
          have h11 : 1 / v3H (p n) ≤ v3L n ^ (-(1 / 100 : ℝ)) := by
            rw [Real.rpow_neg hL.le, ← one_div]
            exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL _) h7
          have : 0 ≤ 5 / v3L n := by positivity
          linarith
      calc _ ≤ (v3L n ^ (-(1 / 100 : ℝ)) + 5 / v3L n) * Real.log (v3L n) := mul_le_mul_of_nonneg_right hb hl
        _ = _ := by ring

/-- `H → ∞` if `p → 0`. -/
theorem v4_H_top {p : ℕ → ℝ} (h0 : ∀ᶠ n : ℕ in atTop, 0 < p n ∧ p n ≤ 1 / 2) (hp : Tendsto p atTop (𝓝 0)) :
    Tendsto (fun n => v3H (p n)) atTop atTop := by
  have h1 : Tendsto (fun n => (2 * p n)⁻¹) atTop atTop := by
    refine Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨by simpa using hp.const_mul 2, ?_⟩)
    filter_upwards [h0] with n hn
    simp only [Set.mem_Ioi]; linarith [hn.1]
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [h0] with n hn
  have h2 := v3q_le_p_add_sq hn.1.le hn.2
  have h3 := v3q_pos hn.1 (by linarith [hn.2])
  unfold v3H
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le h3 (by nlinarith [hn.1, hn.2])

/-- **Two classes of indices.** A limit along `φ` follows from the limits along the subsequences inside and outside
the corridor. -/
theorem v4_by_classes {p : ℕ → ℝ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {f : ℕ → ℝ} {l : Filter ℝ}
    (h1 : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → (∀ j, v3H (p (φ (ψ j))) ^ 100 ≤ v3L (φ (ψ j))) →
      Tendsto (fun j => f (ψ j)) atTop l)
    (h2 : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → (∀ j, ¬ v3H (p (φ (ψ j))) ^ 100 ≤ v3L (φ (ψ j))) →
      Tendsto (fun j => f (ψ j)) atTop l) : Tendsto f atTop l := by
  have _ := hφ
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  by_cases h : ∃ᶠ j in atTop, v3H (p (φ (ns j))) ^ 100 ≤ v3L (φ (ns j))
  · obtain ⟨ms, hms, hc⟩ := extraction_of_frequently_atTop h
    exact ⟨ms, h1 (fun j => ns (ms j)) (hns.comp hms.tendsto_atTop) hc⟩
  · rw [Filter.not_frequently] at h
    obtain ⟨J, hJ⟩ := eventually_atTop.mp h
    exact ⟨fun j => j + J, h2 (fun j => ns (j + J)) (hns.comp (tendsto_add_atTop_nat J)) fun j => hJ _ (by omega)⟩

namespace V4Strip

variable {A' : ℝ} {p : ℕ → ℝ}

/-- Inside the corridor every sequence is an `RSeq` after a shift. -/
theorem inside (hA : 0 < A') (hp : V4Strip A' p) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hc : ∀ j, v3H (p (φ j)) ^ 100 ≤ v3L (φ j)) :
    ∃ J : ℕ, RSeq (fun j => φ (j + J)) (fun j => p (φ (j + J))) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hφ.eventually (hp.facts hA))
  exact ⟨J, fun j => (hJ (j + J) (by omega)).2.2.2.2 (hc _),
    (v4_L_top.comp hφ).comp (tendsto_add_atTop_nat J)⟩

/-- Outside the corridor the results of v3.1 apply. -/
theorem outside (hA : 52 < A') (hp : V4Strip A' p) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hc : ∀ j, ¬ v3H (p (φ j)) ^ 100 ≤ v3L (φ j)) :
    V3Seq φ (fun j => p (φ j)) ∧ Tendsto (fun j => v3TwoLayerSigma (φ j) (p (φ j))) atTop atTop := by
  obtain ⟨hr, hs⟩ := hp.fill hA
  have h1 := (thm17_width_above_52 hA hr hs).comp hφ
  have e : ∀ j, v4Fill p (φ j) = p (φ j) := fun j => by unfold v4Fill; rw [ite_eq_right (hc j)]
  have h2 : Tendsto (fun j => v3TwoLayerSigma (φ j) (v4Fill p (φ j))) atTop atTop := h1
  have h3 := hr.seq hφ (hr.half_of_width hφ (h2.eventually_ge_atTop _))
  simp only [e] at h2 h3
  exact ⟨h3, h2⟩

end V4Strip

theorem v4Centre_in {n : ℕ} {p : ℝ} (h : v3H p ^ 100 ≤ v3L n) : v4Centre n p = zStar n p := ite_eq_left h

theorem v4Centre_out {n : ℕ} {p : ℝ} (h : ¬ v3H p ^ 100 ≤ v3L n) : v4Centre n p = v3TLCenter n p :=
  ite_eq_right h

/-- Limits in both models from limits in `v3Prob`. -/
theorem v4_both {N : ℕ → ℕ} {P : ℕ → ℝ} {E : ∀ j, SimpleGraph (Fin (N j)) → Prop} {l : Filter ℝ}
    (h : ∀ M : V3Model, Tendsto (fun j => v3Prob M (N j) (P j) (E j)) atTop l) :
    Tendsto (fun j => gnpProb (N j) (P j) (E j)) atTop l ∧
      Tendsto (fun j => gnmProb (N j) (Nat.floor (P j * ((N j).choose 2 : ℝ))) (E j)) atTop l :=
  ⟨h V3Model.gnp, h V3Model.gnm⟩

/-- Normal limits from the two classes. -/
theorem v4_normal_of {A' : ℝ} (hA : 52 < A') {p : ℕ → ℝ} (hp : V4Strip A' p) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hin : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → RSeq (fun j => φ (ψ j)) (fun j => p (φ (ψ j))) →
      ∀ (M : V3Model) (x : ℝ), Tendsto (fun j => v3Prob M (φ (ψ j)) (p (φ (ψ j))) (fun G =>
        chiR G ≤ zStar (φ (ψ j)) (p (φ (ψ j))) + x * v3TwoLayerSigma (φ (ψ j)) (p (φ (ψ j)))))
        atTop (𝓝 (stdNormalCDF x))) :
    V4Normal p φ (fun n => v4Centre n (p n)) (fun n => v31SigmaTot n (p n)) := by
  intro x
  rw [v31SigmaTot_eq]
  refine v4_both (E := fun j G => (G.chromaticNumber.toNat : ℝ) ≤ v4Centre (φ j) (p (φ j))
    + x * v3TwoLayerSigma (φ j) (p (φ j))) fun M => ?_
  refine v4_by_classes (p := p) hφ (fun ψ hψ hc => ?_) (fun ψ hψ hc => ?_)
  · obtain ⟨J, Q⟩ := hp.inside (by linarith) (hφ.comp hψ) hc
    have h := hin (fun j => ψ (j + J)) (hψ.comp (tendsto_add_atTop_nat J)) Q M x
    rw [← tendsto_add_atTop_iff_nat J]
    refine h.congr fun j => ?_
    rw [v4Centre_in (hc (j + J))]; rfl
  · obtain ⟨Q, hσ⟩ := hp.outside hA (hφ.comp hψ) hc
    refine (v3_gaussian_law Q hσ M x).congr fun j => ?_
    rw [v4Centre_out (hc j)]; rfl

/-! ### Part 4: The properties of the common centre -/

section centre

variable {A' : ℝ} {p : ℕ → ℝ}

/-- For `p ≥ c / log log n` the index is in the corridor for large `n`. -/
theorem v4_corridor_ev (hA : 0 < A') (hp : V4Strip A' p) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, c / Real.log (Real.log (n : ℝ)) ≤ p n → v3H (p n) ^ 100 ≤ v3L n := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = c ^ 100 := ⟨_, rfl⟩
  have hC0 : 0 < C := hC ▸ pow_pos hc 100
  have h1 : ∀ᶠ L : ℝ in atTop, Real.log L ^ 200 / L ≤ C :=
    tendsto_logL_pow.eventually_le_const hC0
  filter_upwards [hp.facts hA, v4_L_top.eventually h1, v4_L_top.eventually_ge_atTop (Real.exp 1)]
    with n ⟨h2, h3, h4, _⟩ h5 h6 h7
  have hL : 0 < v3L n := (Real.exp_pos 1).trans_le h6
  have hl : 1 ≤ Real.log (v3L n) := by rw [Real.le_log_iff_exp_le hL]; exact h6
  have h7' : c / Real.log (v3L n) ≤ p n := h7
  have hH : v3H (p n) ≤ Real.log (v3L n) / c := by
    have h8 := v3q_ge_p (p := p n) (by linarith)
    unfold v3H
    have h9 : 1 / v3q (p n) ≤ 1 / (c / Real.log (v3L n)) :=
      one_div_le_one_div_of_le (by positivity) (h7'.trans h8)
    rwa [one_div_div] at h9
  have hH0 : 0 ≤ v3H (p n) := by linarith
  rw [div_le_iff₀ hL, hC] at h5
  calc v3H (p n) ^ 100 ≤ (Real.log (v3L n) / c) ^ 100 := pow_le_pow_left₀ hH0 hH _
    _ = Real.log (v3L n) ^ 100 / c ^ 100 := div_pow _ _ _
    _ ≤ Real.log (v3L n) ^ 200 / c ^ 100 :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ hl (by norm_num)) (by positivity)
    _ ≤ v3L n := by rw [div_le_iff₀ (by positivity)]; linarith

theorem v4_root (hA : 0 < A') (hp : V4Strip A' p) : V4Root p (fun n => v4Centre n (p n)) := by
  intro c hc
  filter_upwards [hp.facts hA, v4_corridor_ev hA hp hc] with n ⟨_, _, _, _, h5⟩ h6 h7
  have h8 := h6 h7
  obtain ⟨a1, a2, a3, a4, -⟩ := (h5 h8).zStar_spec
  rw [v31S0_eq, v4MatchingSum_eq]
  simp only [v4Centre_in h8]
  exact ⟨a1, a2, a3, a4⟩

theorem v4_part_a (hA : 52 < A') (hp : V4Strip A' p) (h0 : Tendsto p atTop (𝓝 0)) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    (hx : Tendsto (fun j => v4Phase (φ j) (p (φ j))) atTop (𝓝 x₀)) :
    V4Normal p φ (fun n => v4Centre n (p n)) (fun n => v31SigmaTot n (p n)) := by
  have hH := v4_H_top ((hp.facts (by linarith)).mono fun n h => ⟨h.1, h.2.1⟩) h0
  exact v4_normal_of hA hp hφ fun ψ hψ Q M x => Q.star_interior (hH.comp (hφ.comp hψ)) hx0 hx1 (hx.comp hψ) M x

theorem v4_part_b (hA : 52 < A') (hp : V4Strip A' p) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (h14 : Tendsto (fun j => 2 * v3H (p (φ j)) - Real.log (Real.log (φ j : ℝ)) - Real.log (v3H (p (φ j))) / 2)
      atTop atTop) :
    V4Normal p φ (fun n => v4Centre n (p n)) (fun n => v31SigmaTot n (p n)) :=
  v4_normal_of hA hp hφ fun _ hψ Q M x => Q.star_cheap (h14.comp hψ) M x

theorem v4_part_c (hA : 0 < A') (hp : V4Strip A' p) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hB : ∃ B : ℝ, ∀ᶠ j in atTop, v3H (p (φ j)) ≤ B) {x₀ : ℝ} (hx0 : 1 / 500 < x₀) (hx1 : x₀ < 1)
    (hx : Tendsto (fun j => v4Phase (φ j) (p (φ j))) atTop (𝓝 x₀)) :
    V4Normal p φ (fun n => v4Centre n (p n)) (fun n => v4SigmaHat n (p n) (v4Centre n (p n))) := by
  intro x
  obtain ⟨B, hB⟩ := hB
  have hcor : ∀ᶠ j in atTop, v3H (p (φ j)) ^ 100 ≤ v3L (φ j) := by
    filter_upwards [hB, hφ.eventually (hp.facts hA), (v4_L_top.comp hφ).eventually_ge_atTop (B ^ 100)]
      with j h1 ⟨_, _, h2, _⟩ h3
    exact (pow_le_pow_left₀ (by linarith) h1 100).trans h3
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hcor
  obtain ⟨J, Q⟩ := hp.inside hA (hφ.comp (tendsto_add_atTop_nat J₀)) (fun j => hJ₀ (j + J₀) (by omega))
  refine v4_both (E := fun j G => (G.chromaticNumber.toNat : ℝ) ≤ v4Centre (φ j) (p (φ j))
    + x * v4SigmaHat (φ j) (p (φ j)) (v4Centre (φ j) (p (φ j)))) fun M => ?_
  set c := min (min ((x₀ - 1 / 500) / 2) ((1 - x₀) / 2)) (1 / 100) with hc
  have hc0 : 0 < c := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have m1 : c ≤ (x₀ - 1 / 500) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : c ≤ (1 - x₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hsh : Tendsto (fun j => j + J + J₀) atTop atTop :=
    (tendsto_add_atTop_nat J₀).comp (tendsto_add_atTop_nat J)
  obtain ⟨a1, a2⟩ := Q.phase_ev (hx.comp hsh) (a := 1 / 500 + c) (b := 1 - c) (by linarith) (by linarith)
  have h := Q.chi_discrete_star hc0 (min_le_right _ _) a1 a2 M x
  rw [← tendsto_add_atTop_iff_nat (J + J₀)]
  refine h.congr fun j => ?_
  have R := Q.R j
  have S := R.sz_k0
  obtain ⟨z1, z2, -⟩ := R.zStar_spec
  have hb := abs_le.mp (z2.trans R.band_le)
  have e : j + (J + J₀) = j + J + J₀ := by omega
  have hin : v3H (p (φ (j + J + J₀))) ^ 100 ≤ v3L (φ (j + J + J₀)) := hJ₀ _ (by omega)
  simp only [Function.comp] at S z1 z2 hb ⊢
  rw [e, v4Centre_in hin, v4SigmaHat_eq (by linarith [S.s0_big]) ?_]
  · rfl
  · have ha := S.a_nat
    rw [Nat.cast_sub (by omega)]
    have := S.aCut_loc.1; have := S.hH
    push_cast; linarith

/-- Tightness from a normal limit. -/
theorem v4_tight {N : ℕ → ℕ} {P z σ d : ℕ → ℝ} {M : V3Model} (hP : ∀ᶠ j in atTop, 0 ≤ P j ∧ P j ≤ 1)
    (hN : ∀ x : ℝ, Tendsto (fun j => v3Prob M (N j) (P j) (fun G => chiR G ≤ z j + x * σ j)) atTop
      (𝓝 (stdNormalCDF x)))
    (hd : ∀ x : ℝ, ∀ᶠ j in atTop, |x| * σ j < d j) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G => d j < |chiR G - z j|)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro e he
  -- a point with small Gaussian tails
  obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, 0 < x ∧ stdNormalCDF (-x) < e / 4 := by
    have h1 : Tendsto stdNormalCDF atBot (𝓝 0) := by
      have h2 : stdNormalCDF = fun t => (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t) :=
        funext stdNormalCDF_eq_gaussianReal
      have h3 := ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)
      rw [h2]
      exact h3.congr fun t => ProbabilityTheory.cdf_eq_real _ t
    have h2 := (h1.eventually (Iio_mem_nhds (show (0 : ℝ) < e / 4 by positivity))).and (eventually_lt_atBot 0)
    obtain ⟨y, hy1, hy2⟩ := h2.exists
    exact ⟨-y, by linarith, by rw [neg_neg]; exact hy1⟩
  have h1 := (hN x).eventually (Metric.ball_mem_nhds _ (show 0 < e / 4 by positivity))
  have h2 := (hN (-x)).eventually (Metric.ball_mem_nhds _ (show 0 < e / 4 by positivity))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hP.and (h1.and (h2.and (hd x))))
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨⟨p0, p1⟩, a1, a2, a3⟩ := hJ j hj.le
  rw [Real.dist_eq] at a1 a2
  rw [abs_of_pos hx0] at a3
  have b1 := abs_lt.mp a1
  have b2 := abs_lt.mp a2
  have hs := stdNormalCDF_symm x
  have h3 := v3Prob_nonneg M (n := N j) p0 p1 (fun G => d j < |chiR G - z j|)
  have h4 : v3Prob M (N j) (P j) (fun G => d j < |chiR G - z j|)
      ≤ v3Prob M (N j) (P j) (fun G => ¬ chiR G ≤ z j + x * σ j)
        + v3Prob M (N j) (P j) (fun G => chiR G ≤ z j + -x * σ j) := by
    refine v3Prob_le_add M p0 p1 fun G hG => ?_
    rcases lt_abs.mp hG with h | h
    · left; intro h'; linarith
    · right; linarith
  have h5 : v3Prob M (N j) (P j) (fun G => ¬ chiR G ≤ z j + x * σ j)
      + v3Prob M (N j) (P j) (fun G => chiR G ≤ z j + x * σ j) ≤ 1 :=
    (v3Prob_add_le M p0 p1 (C := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ h h' => h h')).trans (v3Prob_le_one M p0 p1 _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h3]
  linarith

/-- `n^x = e^{x log n}`. -/
theorem v4_npow {n : ℕ} (hn : 0 < n) (x : ℝ) : (n : ℝ) ^ x = Real.exp (x * v3L n) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn), mul_comm]; rfl

theorem v4_width_upper (hA : 52 < A') (hp : V4Strip A' p) (h0 : Tendsto p atTop (𝓝 0)) :
    V4WidthUpper p (fun n => v4Centre n (p n)) := by
  intro ε hε
  have hH := v4_H_top ((hp.facts (by linarith)).mono fun n h => ⟨h.1, h.2.1⟩) h0
  have key : ∀ M : V3Model, Tendsto (fun n : ℕ => v3Prob M n (p n) (fun G =>
      Real.exp ((varpi n (p n) + ε) * v3L n) < |chiR G - v4Centre n (p n)|)) atTop (𝓝 0) := by
    intro M
    refine v4_by_classes (p := p) (φ := id) tendsto_id (fun ψ hψ hc => ?_) (fun ψ hψ hc => ?_)
    · obtain ⟨J, Q⟩ := hp.inside (by linarith) hψ hc
      rw [← tendsto_add_atTop_iff_nat J]
      refine (Q.star_width (hH.comp (hψ.comp (tendsto_add_atTop_nat J))) hε M).congr fun j => ?_
      have hj : v3H (p (ψ (j + J))) ^ 100 ≤ v3L (ψ (j + J)) := hc (j + J)
      rw [v4Centre_in hj]
    · obtain ⟨Q, hσ⟩ := hp.outside hA hψ hc
      have h1 := v4_tight (M := M) (z := fun j => v3TLCenter (ψ j) (p (ψ j)))
        (σ := fun j => v3TwoLayerSigma (ψ j) (p (ψ j)))
        (d := fun j => Real.exp ((varpi (ψ j) (p (ψ j)) + ε) * v3L (ψ j)))
        (Q.base.mono fun j B => ⟨B.hp0.le, by linarith [B.hp1]⟩) (fun x => v3_gaussian_law Q hσ M x) (fun x => ?_)
      · refine h1.congr fun j => ?_
        have hj : ¬ v3H (p (ψ j)) ^ 100 ≤ v3L (ψ j) := hc j
        rw [v4Centre_out hj]
      · -- `|x| σ < n^{ϖ + ε}`
        have h2 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have h3 := (h2.comp Q.L_top).eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 40 by positivity))
        filter_upwards [Q.base, h3, (Q.L_top.const_mul_atTop (show 0 < ε / 2 by positivity)).eventually_gt_atTop |x|]
          with j B g1 g2
        have hL := B.sizes.L_pos
        have g1' : Real.log (v3L (ψ j)) / v3L (ψ j) < ε / 40 := g1
        rw [div_lt_iff₀ hL] at g1'
        have hσ' := (sigma_varpi B).2
        have g3 : |x| < Real.exp (ε / 2 * v3L (ψ j)) := by
          have := Real.add_one_le_exp (ε / 2 * v3L (ψ j)); linarith
        calc |x| * v3TwoLayerSigma (ψ j) (p (ψ j))
            ≤ |x| * Real.exp (varpi (ψ j) (p (ψ j)) * v3L (ψ j) + 20 * Real.log (v3L (ψ j))) :=
              mul_le_mul_of_nonneg_left hσ' (abs_nonneg _)
          _ < Real.exp (ε / 2 * v3L (ψ j))
              * Real.exp (varpi (ψ j) (p (ψ j)) * v3L (ψ j) + 20 * Real.log (v3L (ψ j))) :=
              mul_lt_mul_of_pos_right g3 (Real.exp_pos _)
          _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h1 := v4_both (E := fun n G => Real.exp ((varpi n (p n) + ε) * v3L n) < |chiR G - v4Centre n (p n)|) key
  constructor
  · refine h1.1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [v4_npow hn]; rfl
  · refine h1.2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [v4_npow hn]; rfl

theorem v4_width_lower (hA : 52 < A') (hp : V4Strip A' p) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      gnpProb n (p n) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
        (G.chromaticNumber.toNat : ℝ) ≤ y + (n : ℝ) ^ (varpi n (p n) - ε)) ≤ δ ∧
      gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
        (G.chromaticNumber.toNat : ℝ) ≤ y + (n : ℝ) ^ (varpi n (p n) - ε)) ≤ δ := by
  obtain ⟨L₀, h0⟩ := chi_width_both ε δ hε hδ
  obtain ⟨hr, hs⟩ := hp.fill hA
  have hall := (thm17_every_n_above_52 hA hr hs).2.2 (fun n => Real.exp ((varpi n (v4Fill p n) - ε) * v3L n)) (by
    have hσ := thm17_width_above_52 hA hr hs
    have h3 := hr.seq tendsto_id (hr.half_of_width tendsto_id ((hσ.comp tendsto_id).eventually_ge_atTop _))
    have h2 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h4 := (h2.comp v4_L_top).eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 40 by positivity))
    refine squeeze_zero' ?_ ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (v4_L_top.const_mul_atTop (show 0 < ε / 2 by positivity)))
    · filter_upwards [h3.base] with n B
      exact div_nonneg (Real.exp_pos _).le ((Real.exp_pos _).le.trans (sigma_varpi B).1)
    · filter_upwards [h3.base, h4] with n B g1
      have hL : 0 < v3L n := B.sizes.L_pos
      have g1' : Real.log (v3L n) / v3L n < ε / 40 := g1
      rw [div_lt_iff₀ hL] at g1'
      have hσ' := (sigma_varpi B).1
      have hσ0 := (Real.exp_pos _).trans_le hσ'
      simp only [id] at hσ' hσ0
      rw [div_le_iff₀ hσ0]
      simp only [Function.comp]
      calc _ ≤ Real.exp (-(ε / 2 * v3L n))
            * Real.exp (varpi n (v4Fill p n) * v3L n - 20 * Real.log (v3L n)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left hσ' (Real.exp_pos _).le) δ hδ
  filter_upwards [hall, hp.facts (by linarith), v4_L_top.eventually_ge_atTop L₀, eventually_gt_atTop 0]
    with n h1 ⟨_, _, _, _, h2⟩ h3 hn y
  rw [v4_npow hn]
  by_cases hc : v3H (p n) ^ 100 ≤ v3L n
  · exact ⟨h0 n (p n) h3 (h2 hc) V3Model.gnp y, h0 n (p n) h3 (h2 hc) V3Model.gnm y⟩
  · have e : v4Fill p n = p n := by unfold v4Fill; rw [ite_eq_right hc]
    have := h1 y
    rw [e] at this
    exact this

theorem v4_part_d (hA : 0 < A') (hp : V4Strip A' p) (h0 : Tendsto p atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hcor : ∀ᶠ n : ℕ in atTop, c / Real.log (Real.log (n : ℝ)) ≤ p n) {φ u : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hw : V4Window p φ u) : V4Collapse p φ (fun n => v4Centre n (p n)) := by
  intro η hη
  obtain ⟨w1, w2, w3, w4⟩ := hw
  have hH := v4_H_top ((hp.facts hA).mono fun n h => ⟨h.1, h.2.1⟩) h0
  have hin := (hcor.and (v4_corridor_ev hA hp hc)).mono fun n h => h.2 h.1
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hφ.eventually hin)
  obtain ⟨J, Q⟩ := hp.inside hA (hφ.comp (tendsto_add_atTop_nat J₀)) (fun j => hJ₀ (j + J₀) (by omega))
  have hsh : Tendsto (fun j => j + J + J₀) atTop atTop :=
    (tendsto_add_atTop_nat J₀).comp (tendsto_add_atTop_nat J)
  have hH' := hH.comp (hφ.comp hsh)
  have hcol := fun (K : ℕ → ℕ) (QK : CSeq _ K _) (η : ℝ) (hη : 0 < η) =>
    QK.collapse (u := fun j => u (j + J + J₀)) (fun j => w1 _) (w2.comp hsh) (w3.comp hsh) (w4.comp hsh) hη
  have e : ∀ j, j + (J + J₀) = j + J + J₀ := fun j => by omega
  rw [v31SigmaTot_eq, v31D_eq, v4MatchingSum_eq]
  constructor
  · refine v4_both (E := fun j G => η * (v3D (φ j) (p (φ j)) * v3TwoLayerSigma (φ j) (p (φ j)))
      < |FpR (φ j) (p (φ j)) (v4Centre (φ j) (p (φ j))) G
        - gnpExp (φ j) (p (φ j)) (FpR (φ j) (p (φ j)) (v4Centre (φ j) (p (φ j))))|) fun M => ?_
    rw [← tendsto_add_atTop_iff_nat (J + J₀)]
    refine (Q.star_collapse_F hH' hcol M hη).congr fun j => ?_
    rw [e, v4Centre_in (hJ₀ _ (by omega))]; rfl
  · refine v4_both (E := fun j G => η * v3TwoLayerSigma (φ j) (p (φ j))
      < |(G.chromaticNumber.toNat : ℝ) - v4Centre (φ j) (p (φ j))|) fun M => ?_
    rw [← tendsto_add_atTop_iff_nat (J + J₀)]
    refine (Q.star_collapse_chi hH' hcol M hη).congr fun j => ?_
    rw [e, v4Centre_in (hJ₀ _ (by omega))]; rfl

end centre

/-! ### Part 5: Theorems 1.9-1.12 -/

/-- **Theorem 1.9 (comparison with a matching sum).** Uniformly over `c / log log n ≤ p ≤ 1 - e^{-1/6}` and over
all integers `k` in the band, both exceptional events have probability at most `ε`, and the two inequalities (9)
hold up to `ε`. -/
theorem main_thm_1_9_comparison (c K₀ ε : ℝ) (hc : 0 < c) (hK₀ : 0 < K₀) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, c / Real.log (Real.log (n : ℝ)) ≤ p → p ≤ 1 - Real.exp (-1 / 6) → ∀ k : ℕ, 1 ≤ k →
      |(n : ℝ) / (k : ℝ) - v31S0 n p| ≤ K₀ * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) →
      gnpProb n p (fun G => Real.log (n : ℝ) ^ 12 ≤ v4MatchingSum n p (k : ℝ) G
        ∧ ¬ G.chromaticNumber ≤ (k : ℕ∞)) ≤ ε ∧
      gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞)
        ∧ v4MatchingSum n p (k : ℝ) G < -Real.log (n : ℝ) ^ 12) ≤ ε ∧
      gnpProb n p (fun G => Real.log (n : ℝ) ^ 12 ≤ v4MatchingSum n p (k : ℝ) G) - ε
        ≤ gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞)) ∧
      gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞))
        ≤ gnpProb n p (fun G => -Real.log (n : ℝ) ^ 12 ≤ v4MatchingSum n p (k : ℝ) G) + ε := by
  obtain ⟨N₁, h1⟩ := stmtAEvents c hc K₀ hK₀ ε hε
  obtain ⟨N₂, h2⟩ := stmtAPlus c hc K₀ hK₀ ε hε
  obtain ⟨L₀, h3⟩ := reg_sz (1 / c) K₀ (by positivity) hK₀
  obtain ⟨N₃, h4⟩ := reg_of_range (K₀ := K₀) (L₀ := L₀) hc
  refine ⟨max N₁ (max N₂ N₃), fun n hn p hp0 hp1 k hk hb => ?_⟩
  rw [v31S0_eq] at hb
  have S := h3 n k p (h4 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn) p hp0 hp1 k hk hb)
  have e : v4MatchingSum n p (k : ℝ) = Fp n k p := by
    rw [v4MatchingSum_eq]; funext G; exact S.FpR_nat G
  rw [e]
  obtain ⟨a1, a2, -⟩ := h1 n ((le_max_left _ _).trans hn) p hp0 hp1 k hk hb
  obtain ⟨b1, b2⟩ := h2 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn) p hp0 hp1 k hk hb
  exact ⟨a1, a2, b1, b2⟩

/-- **Theorem 1.10, lower bound (11).** For every `n` large and uniformly in `y`, both models. Here
`ϖ_n = ½ max(min(x_n, 2 - 2 h_n - x_n), 1 - 2 h_n - x_n)` with `h_n = 2H / log n`. -/
theorem main_thm_1_10_width_lower {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : V4Strip A' p) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      gnpProb n (p n) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
        (G.chromaticNumber.toNat : ℝ) ≤ y + (n : ℝ) ^ (varpi n (p n) - ε)) ≤ δ ∧
      gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
        (G.chromaticNumber.toNat : ℝ) ≤ y + (n : ℝ) ^ (varpi n (p n) - ε)) ≤ δ :=
  v4_width_lower hA hp hε hδ

/-- **Theorem 1.10, upper bound (12).** If `p → 0`, there are reals `z_n`, the same for both models, with
`P(|χ - z_n| > n^{ϖ_n + ε}) → 0`. -/
theorem main_thm_1_10_width_upper {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : V4Strip A' p)
    (h0 : Tendsto p atTop (nhds 0)) : ∃ z : ℕ → ℝ, V4WidthUpper p z :=
  ⟨_, v4_width_upper hA hp h0⟩

/-- **Theorem 1.11(a), interior phases, `p → 0`.** -/
theorem main_thm_1_11a_interior {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : V4Strip A' p)
    (h0 : Tendsto p atTop (nhds 0)) :
    ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ x₀ : ℝ, 0 < x₀ → x₀ < 1 →
      Tendsto (fun j => v4Phase (φ j) (p (φ j))) atTop (nhds x₀) →
      V4Normal p φ z (fun n => v31SigmaTot n (p n)) :=
  ⟨_, fun _ hφ _ h1 h2 h3 => v4_part_a hA hp h0 hφ h1 h2 h3⟩

/-- **Theorem 1.11(b), every `n`.** If `2H - log log n - ½ log H → ∞`, the normal limit holds as `n → ∞` through
all integers. -/
theorem main_thm_1_11b_every_n {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : V4Strip A' p)
    (h14 : Tendsto (fun n : ℕ => 2 * v3H (p n) - Real.log (Real.log (n : ℝ)) - Real.log (v3H (p n)) / 2)
      atTop atTop) : ∃ z : ℕ → ℝ, V4Normal p (fun n => n) z (fun n => v31SigmaTot n (p n)) :=
  ⟨_, v4_part_b hA hp tendsto_id h14⟩

/-- **Theorem 1.11(b), densities below `2 / log log n`.** -/
theorem main_thm_1_11b_below_two {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : V4Strip A' p) {c₀ : ℝ} (hc : c₀ < 2)
    (hpc : ∀ᶠ n : ℕ in atTop, p n ≤ c₀ / Real.log (Real.log (n : ℝ))) :
    ∃ z : ℕ → ℝ, V4Normal p (fun n => n) z (fun n => v31SigmaTot n (p n)) := by
  have hf := hp.facts (show 0 < A' by linarith)
  have hl : Tendsto (fun n : ℕ => Real.log (v3L n)) atTop atTop := Real.tendsto_log_atTop.comp v4_L_top
  have hc0 : 0 < c₀ := by
    obtain ⟨n, h1, h2, h3⟩ := (hf.and (hpc.and (hl.eventually_gt_atTop 0))).exists
    by_contra h
    have : c₀ / Real.log (Real.log (n : ℝ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp h) h3.le
    linarith [h1.1]
  refine main_thm_1_11b_every_n hA p hp ?_
  -- `H ≥ 1/p - 1 ≥ ℓ / c₀ - 1` and `log H ≤ (2 - c₀) H`
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hHlo : ∀ᶠ n : ℕ in atTop, Real.log (v3L n) / c₀ - 1 ≤ v3H (p n) := by
    filter_upwards [hf, hpc, hl.eventually_gt_atTop 0] with n ⟨p0, p1, _, _, _⟩ h2 hl0
    have h2' : p n ≤ c₀ / Real.log (v3L n) := h2
    have hq := v3q_pos p0 (show p n < 1 by linarith)
    have q2 := v3q_le_p_add_sq p0.le p1
    have e1 : Real.log (v3L n) / c₀ ≤ 1 / p n := by
      rw [div_le_div_iff₀ hc0 p0]; rw [le_div_iff₀ hl0] at h2'; linarith
    refine (sub_le_sub_right e1 1).trans ?_
    unfold v3H
    rw [le_div_iff₀ hq, sub_mul, div_mul_eq_mul_div, one_mul, sub_le_iff_le_add, div_le_iff₀ p0]
    nlinarith [sq_nonneg (p n), mul_pos p0 hq, v3q_ge_p (p := p n) (by linarith)]
  have hHt : Tendsto (fun n => v3H (p n)) atTop atTop :=
    tendsto_atTop_mono' atTop hHlo (tendsto_atTop_add_const_right _ _ (hl.atTop_div_const hc0))
  have hb0 : 0 < 1 / c₀ - 1 / 2 := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hc0 hc
  have hlim : Tendsto (fun n : ℕ => (1 / c₀ - 1 / 2) * Real.log (v3L n) + (-2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (hl.const_mul_atTop hb0)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [hHlo, hf, (h1.comp hHt).eventually (Iio_mem_nhds (show (0 : ℝ) < 2 - c₀ by linarith))]
    with n h2 ⟨_, _, h3, _, _⟩ h4
  have hH0 : 0 < v3H (p n) := by linarith
  have h4' : Real.log (v3H (p n)) / v3H (p n) < 2 - c₀ := h4
  rw [div_lt_iff₀ hH0] at h4'
  change _ ≤ 2 * v3H (p n) - Real.log (v3L n) - Real.log (v3H (p n)) / 2
  have h5 : (1 + c₀ / 2) * (Real.log (v3L n) / c₀ - 1) ≤ (1 + c₀ / 2) * v3H (p n) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have e : (1 + c₀ / 2) * (Real.log (v3L n) / c₀ - 1)
      = (1 / c₀ + 1 / 2) * Real.log (v3L n) - (1 + c₀ / 2) := by field_simp
  rw [e] at h5
  linarith

/-- **Theorem 1.11(c), bounded `H`**, in particular constant density, with the scale `σ̂_n`. -/
theorem main_thm_1_11c_bounded {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : V4Strip A' p)
    (hB : ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, v3H (p n) ≤ B) :
    ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ x₀ : ℝ, (0.002 : ℝ) < x₀ → x₀ < 1 →
      Tendsto (fun j => v4Phase (φ j) (p (φ j))) atTop (nhds x₀) →
      V4Normal p φ z (fun n => v4SigmaHat n (p n) (z n)) := by
  obtain ⟨B, hB⟩ := hB
  exact ⟨fun n => v4Centre n (p n), fun _ hφ _ h1 h2 h3 =>
    v4_part_c (by linarith) hp hφ ⟨B, hφ.eventually hB⟩ (by norm_num at h1 ⊢; exact h1) h2 h3⟩

/-- The sequence `p = c₀ / log log n` lies in the strip. -/
theorem v4_strip_loglog {c₀ : ℝ} (hc : 0 < c₀) (A' : ℝ) :
    V4Strip A' (fun n => c₀ / Real.log (Real.log (n : ℝ))) ∧
      Tendsto (fun n : ℕ => c₀ / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log (v3L n)) atTop atTop := Real.tendsto_log_atTop.comp v4_L_top
  have h0 : Tendsto (fun n : ℕ => c₀ / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) := hl.const_div_atTop c₀
  refine ⟨?_, h0⟩
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hpos : 0 < 1 - Real.exp (-1 / 6 : ℝ) := by
    have : Real.exp (-1 / 6 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  filter_upwards [h0.eventually (Iic_mem_nhds hpos), hl.eventually_gt_atTop 0,
    (h1.comp v4_L_top).eventually (Iio_mem_nhds (show (0 : ℝ) < c₀ / (4 + |A'|) by positivity)),
    (h1.comp v4_L_top).eventually (Iio_mem_nhds one_pos), v4_L_top.eventually_gt_atTop 0] with n g1 g2 g3 g4 hL
  refine ⟨?_, g1⟩
  have g3' : Real.log (v3L n) / v3L n < c₀ / (4 + |A'|) := g3
  have g4' : Real.log (v3L n) / v3L n < 1 := g4
  change 4 + A' * Real.log (v3L n) / v3L n ≤ c₀ / Real.log (v3L n) * v3L n
  have h2 : 0 < Real.log (v3L n) / v3L n := div_pos g2 hL
  have h3 : A' * Real.log (v3L n) / v3L n ≤ |A'| := by
    rw [mul_div_assoc]
    calc _ ≤ |A'| * (Real.log (v3L n) / v3L n) := mul_le_mul_of_nonneg_right (le_abs_self _) h2.le
      _ ≤ |A'| * 1 := mul_le_mul_of_nonneg_left g4'.le (abs_nonneg _)
      _ = _ := mul_one _
  have h4 : 0 < 4 + |A'| := by positivity
  rw [lt_div_iff₀ h4] at g3'
  have h5 : c₀ / Real.log (v3L n) * v3L n = c₀ / (Real.log (v3L n) / v3L n) := by field_simp
  rw [h5]
  refine le_trans (by linarith) ((le_div_iff₀ h2).mpr (show (4 + |A'|) * (Real.log (v3L n) / v3L n) ≤ c₀ by linarith))

/-- `p → 0` and `p ≥ c / log log n` imply the strip condition. -/
theorem v4_strip_of_corridor {p : ℕ → ℝ} (h0 : Tendsto p atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hcor : ∀ᶠ n : ℕ in atTop, c / Real.log (Real.log (n : ℝ)) ≤ p n) (A' : ℝ) : V4Strip A' p := by
  have hpos : 0 < 1 - Real.exp (-1 / 6 : ℝ) := by
    have : Real.exp (-1 / 6 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  filter_upwards [(v4_strip_loglog hc A').1, hcor, h0.eventually (Iic_mem_nhds hpos),
    v4_L_top.eventually_ge_atTop 0] with n h1 h2 h3 h4
  exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right h2 h4), h3⟩

/-- **Theorem 1.12(a).** Let `p → 0` and `p ≥ c / log log n` for a fixed `c > 0`. With `z_n` the zero of `E_p[𝔉_z]`, the
centred matching sum and the centred chromatic number collapse in the window (15), in both models. -/
theorem main_thm_1_12a_collapse (p : ℕ → ℝ) (h0 : Tendsto p atTop (nhds 0)) {c : ℝ} (hc : 0 < c)
    (hcor : ∀ᶠ n : ℕ in atTop, c / Real.log (Real.log (n : ℝ)) ≤ p n) :
    ∃ z : ℕ → ℝ, V4Root p z ∧
      ∀ φ u : ℕ → ℕ, Tendsto φ atTop atTop → V4Window p φ u → V4Collapse p φ z :=
  have hp := v4_strip_of_corridor h0 hc hcor 53
  ⟨_, v4_root (by norm_num) hp, fun _ _ hφ hw => v4_part_d (by norm_num) hp h0 hc hcor hφ hw⟩

/-- **One centre for Theorems 1.10-1.12.** For every density sequence in the strip there is one sequence `z_n`
that has all the stated properties in both models: it is the zero of `E_p[𝔉_z]` wherever `p ≥ c / log log n`, and it
serves in the upper bound (12), in all three normal limits, and in the collapse. -/
theorem main_thm_1_10_to_1_12_common_centre {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : V4Strip A' p) :
    ∃ z : ℕ → ℝ, V4Root p z ∧
      (Tendsto p atTop (nhds 0) → V4WidthUpper p z) ∧
      (Tendsto p atTop (nhds 0) → ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ x₀ : ℝ, 0 < x₀ → x₀ < 1 →
        Tendsto (fun j => v4Phase (φ j) (p (φ j))) atTop (nhds x₀) →
        V4Normal p φ z (fun n => v31SigmaTot n (p n))) ∧
      (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
        Tendsto (fun j => 2 * v3H (p (φ j)) - Real.log (Real.log (φ j : ℝ)) - Real.log (v3H (p (φ j))) / 2)
          atTop atTop → V4Normal p φ z (fun n => v31SigmaTot n (p n))) ∧
      (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∃ B : ℝ, ∀ᶠ j in atTop, v3H (p (φ j)) ≤ B) →
        ∀ x₀ : ℝ, (0.002 : ℝ) < x₀ → x₀ < 1 → Tendsto (fun j => v4Phase (φ j) (p (φ j))) atTop (nhds x₀) →
        V4Normal p φ z (fun n => v4SigmaHat n (p n) (z n))) ∧
      (Tendsto p atTop (nhds 0) → ∀ c : ℝ, 0 < c →
        (∀ᶠ n : ℕ in atTop, c / Real.log (Real.log (n : ℝ)) ≤ p n) →
        ∀ φ u : ℕ → ℕ, Tendsto φ atTop atTop → V4Window p φ u → V4Collapse p φ z) :=
  have hA0 : 0 < A' := by linarith
  ⟨fun n => v4Centre n (p n), v4_root hA0 hp, v4_width_upper hA hp,
    fun h0 _ hφ _ h1 h2 h3 => v4_part_a hA hp h0 hφ h1 h2 h3,
    fun _ hφ h14 => v4_part_b hA hp hφ h14,
    fun _ hφ hB _ h1 h2 h3 => v4_part_c hA0 hp hφ hB (by norm_num at h1 ⊢; exact h1) h2 h3,
    fun h0 _ hc hcor _ _ hφ hw => v4_part_d hA0 hp h0 hc hcor hφ hw⟩

/-- Collapse on the scale `σ` excludes the normal limit. -/
theorem v4_collapse_not_normal {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (h : ∀ᶠ j in atTop, 1 ≤ f j + g j) :
    ¬ Tendsto g atTop (𝓝 (stdNormalCDF 1)) := by
  intro hg
  have h1 := hf.add hg
  rw [zero_add] at h1
  have h2 := ge_of_tendsto h1 h
  exact absurd h2 (not_le.mpr (stdNormalCDF_mem_Ioo 1).2)

/-- **Theorem 1.12(b).** Let `p = c₀ / log log n` with fixed `c₀ ≥ 2`. There is an infinite sequence of integers along
which the window (15) holds with `u = α₊`; along it `𝔉_{z_n}` and `χ` collapse on their scales in both models, and
`P((χ - z_n) / σ_tot ≤ 1)` does not converge to `Φ(1)` in either model. -/
theorem main_thm_1_12b_crowding {c₀ : ℝ} (hc : 2 ≤ c₀) :
    let p : ℕ → ℝ := fun n => c₀ / Real.log (Real.log (n : ℝ))
    ∃ z : ℕ → ℝ, V4Root p z ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ V4Window p φ (fun j => v3ACut (φ j) (p (φ j))) ∧
      V4Collapse p φ z ∧
      ¬ Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + 1 * v31SigmaTot (φ j) (p (φ j)))) atTop (nhds (stdNormalCDF 1)) ∧
      ¬ Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + 1 * v31SigmaTot (φ j) (p (φ j)))) atTop
          (nhds (stdNormalCDF 1)) := by
  intro p
  have hc0 : 0 < c₀ := by linarith
  obtain ⟨hs, h0⟩ := v4_strip_loglog hc0 53
  obtain ⟨φ, K, hφ, Q, -, w1, w2, w3⟩ := window_realized hc
  have hw : V4Window p φ (fun j => v3ACut (φ j) (p (φ j))) := ⟨fun j => Or.inl rfl, w1, w2, w3⟩
  have hcol := v4_part_d (by norm_num) hs h0 hc0 (Eventually.of_forall fun n => le_rfl) hφ.tendsto_atTop hw
  refine ⟨_, v4_root (by norm_num) hs, φ, hφ, hw, hcol, ?_, ?_⟩
  all_goals
    have hhalf := (hcol (1 / 2) (by norm_num)).2
    have hσ : ∀ j, 0 ≤ v31SigmaTot (φ j) (p (φ j)) := fun j => by
      have hD : 1 ≤ v3D (φ j) (p (φ j)) := (Q.S j).D_bounds.1
      rw [v31SigmaTot_eq]
      exact div_nonneg (Real.sqrt_nonneg _) (by linarith)
  · refine v4_collapse_not_normal hhalf.1 (Eventually.of_forall fun j => ?_)
    have hp0 := (Q.S j).hp0.le
    have hp1 := (Q.S j).hp1.le
    have h1 := gnpProb_mono (n := φ j) (p := p (φ j)) hp0 hp1
      (E₁ := fun G => ¬ (1 / 2 * v31SigmaTot (φ j) (p (φ j))
        < |(G.chromaticNumber.toNat : ℝ) - v4Centre (φ j) (p (φ j))|))
      (E₂ := fun G => (G.chromaticNumber.toNat : ℝ) ≤ v4Centre (φ j) (p (φ j)) + 1 * v31SigmaTot (φ j) (p (φ j)))
      fun G hG => by
        have := (le_abs_self _).trans (not_lt.mp hG); have := hσ j; linarith
    rw [gnpProb_compl] at h1
    linarith
  · refine v4_collapse_not_normal hhalf.2 (Eventually.of_forall fun j => ?_)
    have hp0 := (Q.S j).hp0.le
    have hp1 := (Q.S j).hp1.le
    have hm : Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ)) ≤ (φ j).choose 2 := by
      have h3 : (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ)) : ℝ) ≤ p (φ j) * ((φ j).choose 2 : ℝ) :=
        Nat.floor_le (mul_nonneg hp0 (Nat.cast_nonneg _))
      exact_mod_cast h3.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hp1)
    have h1 := gnmProb_mono (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ)))
      (E₁ := fun G => ¬ (1 / 2 * v31SigmaTot (φ j) (p (φ j))
        < |(G.chromaticNumber.toNat : ℝ) - v4Centre (φ j) (p (φ j))|))
      (E₂ := fun G => (G.chromaticNumber.toNat : ℝ) ≤ v4Centre (φ j) (p (φ j)) + 1 * v31SigmaTot (φ j) (p (φ j)))
      fun G hG => by
        have := (le_abs_self _).trans (not_lt.mp hG); have := hσ j; linarith
    rw [gnmProb_compl hm] at h1
    linarith

/-- **The change at `c₀ = 2`.** For `p = c₀ / log log n` with fixed `c₀ > 0` and with `z_n` the zero of `E_p[𝔉_z]`, the
normal limit on the scale `σ_tot` holds as `n → ∞` through all integers if and only if `c₀ < 2`, separately in
`G(n, p)` and in `G(n, ⌊pN⌋)`. -/
theorem main_thm_1_12_threshold_two {c₀ : ℝ} (hc : 0 < c₀) :
    let p : ℕ → ℝ := fun n => c₀ / Real.log (Real.log (n : ℝ))
    ∃ z : ℕ → ℝ, V4Root p z ∧
      ((∀ x : ℝ, Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z n + x * v31SigmaTot n (p n))) atTop (nhds (stdNormalCDF x))) ↔ c₀ < 2) ∧
      ((∀ x : ℝ, Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z n + x * v31SigmaTot n (p n))) atTop (nhds (stdNormalCDF x))) ↔
          c₀ < 2) := by
  intro p
  obtain ⟨hs, h0⟩ := v4_strip_loglog hc 53
  refine ⟨fun n => v4Centre n (p n), v4_root (by norm_num) hs, ?_⟩
  have hyes : c₀ < 2 → V4Normal p (fun n => n) (fun n => v4Centre n (p n)) (fun n => v31SigmaTot n (p n)) := by
    intro h2
    obtain ⟨M, hM⟩ := rg_fixed hc
    refine v4_part_b (by norm_num) hs tendsto_id ?_
    have h3 := cond14_fixed hc h2 hM
    rw [← tendsto_add_atTop_iff_nat M]
    exact h3
  have hno : 2 ≤ c₀ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ V4Collapse p φ (fun n => v4Centre n (p n)) ∧
      ∃ K, CSeq φ K (fun j => p (φ j)) := by
    intro h2
    obtain ⟨φ, K, hφ, Q, -, w1, w2, w3⟩ := window_realized h2
    exact ⟨φ, hφ, v4_part_d (by norm_num) hs h0 hc (Eventually.of_forall fun n => le_rfl) hφ.tendsto_atTop
      ⟨fun j => Or.inl rfl, w1, w2, w3⟩, K, Q⟩
  constructor
  · refine ⟨fun h => ?_, fun h x => (hyes h x).1⟩
    by_contra h2
    obtain ⟨φ, hφ, hcol, K, Q⟩ := hno (not_lt.mp h2)
    refine v4_collapse_not_normal (hcol (1 / 2) (by norm_num)).2.1 (Eventually.of_forall fun j => ?_)
      ((h 1).comp hφ.tendsto_atTop)
    have hp0 := (Q.S j).hp0.le
    have hp1 := (Q.S j).hp1.le
    have hσ : 0 ≤ v31SigmaTot (φ j) (p (φ j)) := by
      have hD : 1 ≤ v3D (φ j) (p (φ j)) := (Q.S j).D_bounds.1
      rw [v31SigmaTot_eq]; exact div_nonneg (Real.sqrt_nonneg _) (by linarith)
    have h1 := gnpProb_mono (n := φ j) (p := p (φ j)) hp0 hp1
      (E₁ := fun G => ¬ (1 / 2 * v31SigmaTot (φ j) (p (φ j))
        < |(G.chromaticNumber.toNat : ℝ) - v4Centre (φ j) (p (φ j))|))
      (E₂ := fun G => (G.chromaticNumber.toNat : ℝ) ≤ v4Centre (φ j) (p (φ j)) + 1 * v31SigmaTot (φ j) (p (φ j)))
      fun G hG => by have := (le_abs_self _).trans (not_lt.mp hG); linarith
    rw [gnpProb_compl] at h1
    simp only [Function.comp]
    linarith
  · refine ⟨fun h => ?_, fun h x => (hyes h x).2⟩
    by_contra h2
    obtain ⟨φ, hφ, hcol, K, Q⟩ := hno (not_lt.mp h2)
    refine v4_collapse_not_normal (hcol (1 / 2) (by norm_num)).2.2 (Eventually.of_forall fun j => ?_)
      ((h 1).comp hφ.tendsto_atTop)
    have hp0 := (Q.S j).hp0.le
    have hp1 := (Q.S j).hp1.le
    have hσ : 0 ≤ v31SigmaTot (φ j) (p (φ j)) := by
      have hD : 1 ≤ v3D (φ j) (p (φ j)) := (Q.S j).D_bounds.1
      rw [v31SigmaTot_eq]; exact div_nonneg (Real.sqrt_nonneg _) (by linarith)
    have hm : Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ)) ≤ (φ j).choose 2 := by
      have h3 : (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ)) : ℝ) ≤ p (φ j) * ((φ j).choose 2 : ℝ) :=
        Nat.floor_le (mul_nonneg hp0 (Nat.cast_nonneg _))
      exact_mod_cast h3.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hp1)
    have h1 := gnmProb_mono (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ)))
      (E₁ := fun G => ¬ (1 / 2 * v31SigmaTot (φ j) (p (φ j))
        < |(G.chromaticNumber.toNat : ℝ) - v4Centre (φ j) (p (φ j))|))
      (E₂ := fun G => (G.chromaticNumber.toNat : ℝ) ≤ v4Centre (φ j) (p (φ j)) + 1 * v31SigmaTot (φ j) (p (φ j)))
      fun G hG => by have := (le_abs_self _).trans (not_lt.mp hG); linarith
    rw [gnmProb_compl hm] at h1
    simp only [Function.comp]
    linarith

/-- **Theorem 1.11(a) is not vacuous.** For `p = c₀ / log log n` with fixed `c₀ ≥ 1` and every `x₀ ∈ (0, 1)` there is an
infinite sequence of integers whose phase tends to `x₀`, and the normal limit holds along it in both models. -/
theorem main_thm_1_11a_realized {c₀ : ℝ} (hc : 1 ≤ c₀) {x₀ : ℝ} (h1 : 0 < x₀) (h2 : x₀ < 1) :
    let p : ℕ → ℝ := fun n => c₀ / Real.log (Real.log (n : ℝ))
    ∃ z : ℕ → ℝ, V4Root p z ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => v4Phase (φ j) (p (φ j))) atTop (nhds x₀) ∧
      V4Normal p φ z (fun n => v31SigmaTot n (p n)) := by
  intro p
  obtain ⟨hs, h0⟩ := v4_strip_loglog (show 0 < c₀ by linarith) 53
  obtain ⟨φ, hφ, hx⟩ := phase_loglog hc h1 h2
  exact ⟨_, v4_root (by norm_num) hs, φ, hφ, hx, v4_part_a (by norm_num) hs h0 hφ.tendsto_atTop h1 h2 hx⟩

/-- A constant density `0 < p₀ ≤ 1 - e^{-1/6}` lies in the strip. -/
theorem v4_strip_const {p₀ : ℝ} (h0 : 0 < p₀) (h1 : p₀ ≤ 1 - Real.exp (-1 / 6)) (A' : ℝ) :
    V4Strip A' (fun _ => p₀) := by
  have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h3 : Tendsto (fun n : ℕ => 4 + A' * (Real.log (v3L n) / v3L n)) atTop (𝓝 4) := by
    simpa using ((h2.comp v4_L_top).const_mul A').const_add 4
  filter_upwards [h3.eventually (Iic_mem_nhds (show (4 : ℝ) < 5 by norm_num)),
    (v4_L_top.const_mul_atTop h0).eventually_ge_atTop 5] with n g1 g2
  refine ⟨?_, h1⟩
  have g1' : 4 + A' * (Real.log (v3L n) / v3L n) ≤ 5 := g1
  change 4 + A' * Real.log (v3L n) / v3L n ≤ p₀ * v3L n
  rw [mul_div_assoc]; linarith

/-- **Theorem 1.11(c) is not vacuous.** For every constant density `0 < p₀ ≤ 1 - e^{-1/6}` and every
`x₀ ∈ (0.002, 1)` there is an infinite sequence of integers whose phase tends to `x₀`, and the normal limit with the
scale `σ̂_n` holds along it in both models. -/
theorem main_thm_1_11c_realized {p₀ : ℝ} (h0 : 0 < p₀) (h1 : p₀ ≤ 1 - Real.exp (-1 / 6)) {x₀ : ℝ}
    (h2 : (0.002 : ℝ) < x₀) (h3 : x₀ < 1) :
    ∃ z : ℕ → ℝ, V4Root (fun _ => p₀) z ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => v4Phase (φ j) p₀) atTop (nhds x₀) ∧
      V4Normal (fun _ => p₀) φ z (fun n => v4SigmaHat n p₀ (z n)) := by
  have hs := v4_strip_const h0 h1 53
  have h2' : 1 / 500 < x₀ := by norm_num at h2 ⊢; exact h2
  obtain ⟨φ, hφ, hx⟩ := phase_fixed h0 h1 (show 0 < x₀ by linarith) h3
  exact ⟨fun n => v4Centre n p₀, v4_root (by norm_num) hs, φ, hφ, hx,
    v4_part_c (p := fun _ => p₀) (by norm_num) hs hφ.tendsto_atTop
      ⟨v3H p₀, Eventually.of_forall fun _ => le_rfl⟩ h2' h3 hx⟩

end ChiGnpE2E
