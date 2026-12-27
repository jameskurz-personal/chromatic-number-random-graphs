module

public import ChiGnpE2E.V3Janson
public import ChiGnpE2E.TiltedLocalCLT
public import ChiGnpE2E.Engine2Asymptotics
import Mathlib.Tactic

/-!
# Capped Tilted Saddle, Exact Fixed-Edge Center `z_n`, and Rounding (`V3Saddle`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Module Part 2A-2 for `ChiGnpE2E v3` (`139B` §4, `140A` B3, `140F` Item #5):
1. Core v3 parameters: `v3L`, `v3q`, `v3H`, `v3Mu`, `v3ACut`, `v3S0`, `v3D`, `v3TProxy`,
   `v3RProxy`, `v3RhoProxy`, `v3Sigma`, and fixed-edge quadratic correction `v3J0`.
2. Capped tilted saddle `v3SaddleNu`, variational Legendre potential `v3Legendre`, exact integer
   saddle potential `v3SInt`, and piecewise-linear continuation `v3Pwl`.
3. **Exact fixed-edge centers** `v3Z0` (unconditioned, cap `a`) and `v3ZCenter` (disjoint/tilted,
   cap `b = a - 1` with **exact tilted ratio** `v3TildeRhoInt`, subtracting `v3J0` — NEVER binomial!).
4. Exact digamma-free algebraic step identities along `k ↦ k + 1` (`139B` (6)) and along
   `(v, l) ↦ (v - a, l - 1)` (`139B` (7) and `140F` Item #5 exact quadratic expansion!).
5. Fixed-`M` forbidden-pair log-probability `(8)` (`v3_log_fixedM_avoid_bounds`).
6. Explicit integer histogram rounding lemma (`139B` §4: `exists_v3_rounded_histogram`) with exact
   vertex/class sums, floored non-central counts (giving `m_{A₀} = 0` whenever `l π_{A₀} < 1`),
   and explicit `Δ_band` central control.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Core v3 Parameters (`139B` §1) -/

/-- Natural logarithm `L = log n`. -/
noncomputable def v3L (n : ℕ) : ℝ := Real.log (n : ℝ)

/-- Edge non-probability rate `q = -log (1 - p)`. -/
noncomputable def v3q (p : ℝ) : ℝ := -Real.log (1 - p)

/-- Inverse rate `H = 1 / q`. -/
noncomputable def v3H (p : ℝ) : ℝ := 1 / v3q p

/-- Expected number of independent `j`-sets in `G(n, p)`: `μ_j = C(n, j) (1 - p)^{C(j, 2)}`. -/
noncomputable def v3Mu (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * (1 - p) ^ (j.choose 2)

theorem v3Mu_eq_gnpExp (n j : ℕ) (p : ℝ) :
    v3Mu n p j = gnpExp n p (fun G => (indepSetCount G j : ℝ)) :=
  (gnpExp_indepSetCount n j p).symm

theorem v3Mu_nonneg (n j : ℕ) {p : ℝ} (hp1 : p ≤ 1) : 0 ≤ v3Mu n p j := by
  unfold v3Mu
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem v3q_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < v3q p := by
  unfold v3q
  have : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
  linarith

theorem v3H_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < v3H p := by
  unfold v3H; exact one_div_pos.mpr (v3q_pos hp0 hp1)

theorem v3q_ge_p {p : ℝ} (hp1 : p < 1) : p ≤ v3q p := by
  unfold v3q
  have h := log_one_sub_le hp1
  linarith

theorem v3q_le_p_add_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    v3q p ≤ p + p ^ 2 := by
  unfold v3q
  have h := le_log_one_sub_quad hp0 hp1
  linarith

/-- The `139B` §1 size cutoff `a = max { j ≤ n : μ_j ≥ 1 / log (log n) }`. -/
noncomputable def v3ACut (n : ℕ) (p : ℝ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun j => 1 / Real.log (Real.log (n : ℝ)) ≤ v3Mu n p j)).sup id

/-- Existence and uniqueness of the saddle average class size `s₀ ∈ (0, n)` solving
`s₀ = 2 * H * log (n / s₀)` for `n ≥ 2` and `H > 0`. -/
theorem exists_unique_v3S0 {n : ℕ} (hn : 2 ≤ n) {H : ℝ} (hH : 0 < H) :
    ∃! s : ℝ, 0 < s ∧ s < (n : ℝ) ∧ s = 2 * H * Real.log ((n : ℝ) / s) := by
  let f : ℝ → ℝ := fun s => s - 2 * H * Real.log ((n : ℝ) / s)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hf_strict : StrictMonoOn f (Set.Ioi 0) := by
    intro x hx y hy hxy
    dsimp only [f]
    have hdiv : (n : ℝ) / y < (n : ℝ) / x := div_lt_div_of_pos_left hn_pos hx hxy
    have hlog : Real.log ((n : ℝ) / y) < Real.log ((n : ℝ) / x) :=
      Real.log_lt_log (div_pos hn_pos hy) hdiv
    nlinarith
  set s_lo := min ((n : ℝ) / 2) (H * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs_lo_pos : 0 < s_lo := lt_min (by positivity) (by positivity)
  have hs_lo_le_half : s_lo ≤ (n : ℝ) / 2 := min_le_left _ _
  have hs_lo_lt_n : s_lo < (n : ℝ) := by linarith
  have hf_lo : f s_lo ≤ 0 := by
    dsimp only [f]
    have hdiv_ge2 : (2 : ℝ) ≤ (n : ℝ) / s_lo := by
      rw [le_div_iff₀ hs_lo_pos]; linarith
    have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) / s_lo) := Real.log_le_log (by norm_num) hdiv_ge2
    have hs_le : s_lo ≤ H * Real.log 2 := min_le_right _ _
    nlinarith
  have hf_hi : 0 < f (n : ℝ) := by
    dsimp only [f]
    rw [div_self hn_pos.ne', Real.log_one, mul_zero, sub_zero]
    exact hn_pos
  have hf_cont : ContinuousOn f (Set.Icc s_lo (n : ℝ)) := by
    dsimp only [f]
    refine ContinuousOn.sub continuousOn_id (ContinuousOn.mul continuousOn_const ?_)
    refine ContinuousOn.log (ContinuousOn.div continuousOn_const continuousOn_id
      (fun x hx => ne_of_gt (lt_of_lt_of_le hs_lo_pos hx.1))) ?_
    intro x hx
    exact ne_of_gt (div_pos hn_pos (lt_of_lt_of_le hs_lo_pos hx.1))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f s_lo) (f (n : ℝ)) := ⟨hf_lo, hf_hi.le⟩
  rcases intermediate_value_Icc hs_lo_lt_n.le hf_cont h0_mem with ⟨s, hs_mem, hfs⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hs_lo_pos hs_mem.1
  have hs_lt_n : s < (n : ℝ) := by
    rcases lt_or_eq_of_le hs_mem.2 with hlt | rfl
    · exact hlt
    · linarith
  refine ⟨s, ⟨hs_pos, hs_lt_n, by dsimp only [f] at hfs; linarith⟩, ?_⟩
  rintro s' ⟨hs'0, _, hs'eq⟩
  have hfs' : f s' = 0 := by dsimp only [f]; linarith
  rcases lt_trichotomy s' s with hlt | rfl | hgt
  · linarith [hf_strict hs'0 hs_pos hlt]
  · rfl
  · linarith [hf_strict hs_pos hs'0 hgt]

/-- The saddle average class size `s₀` solving `s₀ = 2 * H * log (n / s₀)`. -/
noncomputable def v3S0 (n : ℕ) (p : ℝ) : ℝ :=
  if h : 2 ≤ n ∧ 0 < v3H p then
    (exists_unique_v3S0 h.1 h.2).choose
  else 1

theorem v3S0_spec {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < v3S0 n p ∧ v3S0 n p < (n : ℝ)
      ∧ v3S0 n p = 2 * v3H p * Real.log ((n : ℝ) / v3S0 n p) := by
  have hH : 0 < v3H p := v3H_pos hp0 hp1
  have hcond : 2 ≤ n ∧ 0 < v3H p := ⟨hn, hH⟩
  unfold v3S0
  simp only [hcond]
  exact (exists_unique_v3S0 hn hH).choose_spec.1

/-- Log-expectation increment per color `D = s₀ * log (n / s₀)`. -/
noncomputable def v3D (n : ℕ) (p : ℝ) : ℝ :=
  v3S0 n p * Real.log ((n : ℝ) / v3S0 n p)

/-- Proxy saddle demand `T_j` (`139B` §1). -/
noncomputable def v3TProxy (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (n : ℝ) / (v3S0 n p * Real.sqrt (2 * Real.pi * v3H p))
    * Real.exp (-((j : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / v3H p + 1 / v3S0 n p))

/-- Proxy second-moment ratio `R_j = T_j^2 / μ_j`. -/
noncomputable def v3RProxy (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (v3TProxy n p j) ^ 2 / v3Mu n p j

/-- Proxy demand-to-supply ratio `ρ = T_a / μ_a`. -/
noncomputable def v3RhoProxy (n : ℕ) (p : ℝ) : ℝ :=
  v3TProxy n p (v3ACut n p) / v3Mu n p (v3ACut n p)

/-- Chromatic width scale `σ = √μ_a * log (1 + ρ) / D`. -/
noncomputable def v3Sigma (n : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt (v3Mu n p (v3ACut n p)) * Real.log (1 + v3RhoProxy n p) / v3D n p

/-- Fixed-edge quadratic correction `J₀ = (p / (1 - p)) * (n s₀ / 2)^2 / (2 C(n, 2))`.
Subtracting `J₀ ~ D / 2` shifts the binomial saddle to the exact fixed-edge center (`140A` B3). -/
noncomputable def v3J0 (n : ℕ) (p : ℝ) : ℝ :=
  (p / (1 - p)) * ((n : ℝ) * v3S0 n p / 2) ^ 2 / (2 * (n.choose 2 : ℝ))

/-! ### Part 2: Capped Tilted Saddle, Convexity, and Exact Step Identities -/

/-- Exact derivative of `t ↦ Real.log (tiltedZ M (Real.exp t) q)` is `finMean M (tiltedPMF M (Real.exp t) q)`. -/
theorem hasDerivAt_log_tiltedZ_exp (M : ℕ) (q t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.log (tiltedZ M (Real.exp u) q))
      (finMean M (tiltedPMF M (Real.exp t) q)) t := by
  have hZ_deriv : HasDerivAt (fun u : ℝ => tiltedZ M (Real.exp u) q)
      (∑ a ∈ Finset.range (M + 1), (a : ℝ) * tiltedWeight (Real.exp t) q a) t := by
    have hfun : (fun u : ℝ => tiltedZ M (Real.exp u) q)
        = fun u => ∑ a ∈ Finset.range (M + 1), tiltedWeight (Real.exp u) q a := rfl
    rw [hfun]
    have hterm : ∀ a ∈ Finset.range (M + 1),
        HasDerivAt (fun u : ℝ => tiltedWeight (Real.exp u) q a)
          ((a : ℝ) * tiltedWeight (Real.exp t) q a) t := by
      intro a _
      unfold tiltedWeight
      have h1 : HasDerivAt (fun u : ℝ => (Real.exp u) ^ a) ((a : ℝ) * (Real.exp t) ^ a) t := by
        have hpow : (fun u : ℝ => (Real.exp u) ^ a) = fun u => Real.exp ((a : ℝ) * u) := by
          ext u; rw [Real.exp_natCast_mul]
        rw [hpow]
        have hlin : HasDerivAt (fun u : ℝ => (a : ℝ) * u) ((a : ℝ) * 1) t :=
          (hasDerivAt_id t).const_mul (a : ℝ)
        convert hlin.exp using 1
        rw [Real.exp_natCast_mul]; ring
      have h2 := (h1.div_const (a.factorial : ℝ)).mul_const (Real.exp (-q * (a.choose 2 : ℝ)))
      convert h2 using 1
      ring
    exact HasDerivAt.fun_sum hterm
  have hZ_pos : 0 < tiltedZ M (Real.exp t) q := tiltedZ_pos M (Real.exp_pos t) q
  have hlog := hZ_deriv.log hZ_pos.ne'
  convert hlog using 1
  unfold finMean tiltedPMF
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  simp [hle, mul_div_assoc]

/-- Exact derivative of `t ↦ finMean M (tiltedPMF M (Real.exp t) q)` is `finVariance M (tiltedPMF M (Real.exp t) q)`. -/
theorem hasDerivAt_finMean_tiltedPMF_exp (M : ℕ) (q t : ℝ) :
    HasDerivAt (fun u : ℝ => finMean M (tiltedPMF M (Real.exp u) q))
      (finVariance M (tiltedPMF M (Real.exp t) q)) t := by
  let Z : ℝ → ℝ := fun u => tiltedZ M (Real.exp u) q
  let S1 : ℝ → ℝ := fun u => ∑ a ∈ Finset.range (M + 1), (a : ℝ) * tiltedWeight (Real.exp u) q a
  let S2 : ℝ → ℝ := fun u => ∑ a ∈ Finset.range (M + 1), (a : ℝ) ^ 2 * tiltedWeight (Real.exp u) q a
  have hterm0 : ∀ a ∈ Finset.range (M + 1),
      HasDerivAt (fun u : ℝ => tiltedWeight (Real.exp u) q a)
        ((a : ℝ) * tiltedWeight (Real.exp t) q a) t := by
    intro a _
    unfold tiltedWeight
    have h1 : HasDerivAt (fun u : ℝ => (Real.exp u) ^ a) ((a : ℝ) * (Real.exp t) ^ a) t := by
      have hpow : (fun u : ℝ => (Real.exp u) ^ a) = fun u => Real.exp ((a : ℝ) * u) := by
        ext u; rw [Real.exp_natCast_mul]
      rw [hpow]
      have hlin : HasDerivAt (fun u : ℝ => (a : ℝ) * u) ((a : ℝ) * 1) t :=
        (hasDerivAt_id t).const_mul (a : ℝ)
      convert hlin.exp using 1
      rw [Real.exp_natCast_mul]; ring
    have h2 := (h1.div_const (a.factorial : ℝ)).mul_const (Real.exp (-q * (a.choose 2 : ℝ)))
    convert h2 using 1; ring
  have hZ : HasDerivAt Z (S1 t) t := HasDerivAt.fun_sum hterm0
  have hS1 : HasDerivAt S1 (S2 t) t := by
    refine HasDerivAt.fun_sum fun a ha => ?_
    have h := (hterm0 a ha).const_mul (a : ℝ)
    convert h using 1; ring
  have hZ_pos : 0 < Z t := tiltedZ_pos M (Real.exp_pos t) q
  have hdiv := hS1.div hZ hZ_pos.ne'
  have hfeq : (fun u : ℝ => finMean M (tiltedPMF M (Real.exp u) q)) = fun u => S1 u / Z u := by
    ext u
    dsimp only [S1, Z]
    unfold finMean tiltedPMF
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hle : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp [hle, mul_div_assoc]
  rw [hfeq]
  convert hdiv using 1
  set μ := finMean M (tiltedPMF M (Real.exp t) q)
  have hμ_eq : μ = S1 t / Z t := congrFun hfeq t
  have hsum1 : ∑ a ∈ Finset.range (M + 1), tiltedPMF M (Real.exp t) q a = 1 :=
    tiltedPMF_sum_eq_one M (Real.exp_pos t) q
  have hsum_a : ∑ a ∈ Finset.range (M + 1), (a : ℝ) * tiltedPMF M (Real.exp t) q a = μ := rfl
  have hsum_a2 : ∑ a ∈ Finset.range (M + 1), (a : ℝ) ^ 2 * tiltedPMF M (Real.exp t) q a = S2 t / Z t := by
    dsimp only [S2, Z]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hle : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp [tiltedPMF, hle, mul_div_assoc]
  have hvar_expand : finVariance M (tiltedPMF M (Real.exp t) q) = S2 t / Z t - μ ^ 2 := by
    unfold finVariance
    have hrew :
        ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - μ) ^ 2 * tiltedPMF M (Real.exp t) q a
          = (∑ a ∈ Finset.range (M + 1), (a : ℝ) ^ 2 * tiltedPMF M (Real.exp t) q a)
            - 2 * μ * (∑ a ∈ Finset.range (M + 1), (a : ℝ) * tiltedPMF M (Real.exp t) q a)
            + μ ^ 2 * (∑ a ∈ Finset.range (M + 1), tiltedPMF M (Real.exp t) q a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    change ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - μ) ^ 2 * tiltedPMF M (Real.exp t) q a = _
    rw [hrew, hsum_a2, hsum_a, hsum1]
    ring
  rw [hvar_expand, hμ_eq]
  field_simp [hZ_pos.ne']

/-- Positivity of `finVariance M (tiltedPMF M ν q)` for `M ≥ 1` and `ν > 0`. -/
theorem finVariance_tiltedPMF_pos {M : ℕ} (hM : 1 ≤ M) {ν : ℝ} (hν : 0 < ν) (q : ℝ) :
    0 < finVariance M (tiltedPMF M ν q) := by
  unfold finVariance
  set μ := finMean M (tiltedPMF M ν q)
  have h0_mem : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have h1_mem : 1 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have hp0 : 0 < tiltedPMF M ν q 0 := by
    simp [tiltedPMF, div_pos (tiltedWeight_pos hν q 0) (tiltedZ_pos M hν q)]
  have hp1 : 0 < tiltedPMF M ν q 1 := by
    simp [tiltedPMF, hM, div_pos (tiltedWeight_pos hν q 1) (tiltedZ_pos M hν q)]
  have hnn : ∀ a ∈ Finset.range (M + 1), 0 ≤ ((a : ℝ) - μ) ^ 2 * tiltedPMF M ν q a := fun a _ =>
    mul_nonneg (sq_nonneg _) (tiltedPMF_nonneg M hν q a)
  by_cases hμ0 : μ = 0
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn h1_mem)
    rw [hμ0]; norm_num; exact hp1
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn h0_mem)
    have : 0 < (((0 : ℕ) : ℝ) - μ) ^ 2 := by simpa using sq_pos_of_ne_zero (by simpa using hμ0 : (0 : ℝ) - μ ≠ 0)
    exact mul_pos this hp0

/-- **Global Variational Minimum Property of the Saddle Tilt:**
For any `M ≥ 1`, `v, l : ℝ` with `l > 0`, and `ν* > 0` with `finMean M (tiltedPMF M ν* q) = v / l`,
the function `ν ↦ l * log (tiltedZ M ν q) - v * log ν` attains its unique global minimum at `ν*`. -/
theorem tilted_legendre_min {M : ℕ} (hM : 1 ≤ M) (q : ℝ) {v l νstar ν : ℝ}
    (hl : 0 < l) (hνstar : 0 < νstar) (hν : 0 < ν)
    (hmean : finMean M (tiltedPMF M νstar q) = v / l) :
    l * Real.log (tiltedZ M νstar q) - v * Real.log νstar
      ≤ l * Real.log (tiltedZ M ν q) - v * Real.log ν := by
  let φ : ℝ → ℝ := fun t => l * Real.log (tiltedZ M (Real.exp t) q) - v * t
  let t0 := Real.log νstar
  let t1 := Real.log ν
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (l * finMean M (tiltedPMF M (Real.exp t) q) - v) t := by
    intro t
    have h1 := (hasDerivAt_log_tiltedZ_exp M q t).const_mul l
    have h2 : HasDerivAt (fun u : ℝ => v * u) v t := by simpa using (hasDerivAt_id t).const_mul v
    exact h1.sub h2
  have hmean_mono : Monotone (fun t : ℝ => finMean M (tiltedPMF M (Real.exp t) q)) := by
    refine monotone_of_deriv_nonneg (fun t => (hasDerivAt_finMean_tiltedPMF_exp M q t).differentiableAt) ?_
    intro t
    rw [(hasDerivAt_finMean_tiltedPMF_exp M q t).deriv]
    exact (finVariance_tiltedPMF_pos hM (Real.exp_pos t) q).le
  have hcrit : l * finMean M (tiltedPMF M (Real.exp t0) q) - v = 0 := by
    dsimp only [t0]
    rw [Real.exp_log hνstar, hmean]
    field_simp [hl.ne']
    ring
  have hgoal : φ t0 ≤ φ t1 := by
    rcases le_total t0 t1 with hle | hle
    · have hmono : MonotoneOn φ (Set.Ici t0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici t0)
          (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [interior_Ici] at ht
        rw [(hφ_deriv t).deriv]
        have hm := hmean_mono (le_of_lt ht)
        nlinarith
      exact hmono (show t0 ∈ Set.Ici t0 from le_rfl) hle hle
    · have hanti : AntitoneOn φ (Set.Iic t0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic t0)
          (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [interior_Iic] at ht
        rw [(hφ_deriv t).deriv]
        have hm := hmean_mono (le_of_lt ht)
        nlinarith
      exact hanti hle (show t0 ∈ Set.Iic t0 from le_rfl) hle
  simpa only [φ, t0, t1, Real.exp_log hνstar, Real.exp_log hν] using hgoal

/-- Mean-matched tilt `ν > 0` for cap `A₀`, rate `q`, and target mean `s`. -/
noncomputable def v3SaddleNu (A₀ : ℕ) (q s : ℝ) : ℝ :=
  if h : 1 ≤ A₀ ∧ 0 < s ∧ s < (A₀ : ℝ) then
    (exists_tiltedMean_eq h.1 q h.2.1 h.2.2).choose
  else 1

theorem v3SaddleNu_spec {A₀ : ℕ} (hA : 1 ≤ A₀) (q : ℝ) {s : ℝ}
    (hs0 : 0 < s) (hsA : s < (A₀ : ℝ)) :
    0 < v3SaddleNu A₀ q s ∧ finMean A₀ (tiltedPMF A₀ (v3SaddleNu A₀ q s) q) = s := by
  have h : 1 ≤ A₀ ∧ 0 < s ∧ s < (A₀ : ℝ) := ⟨hA, hs0, hsA⟩
  unfold v3SaddleNu
  simp only [h]
  exact (exists_tiltedMean_eq hA q hs0 hsA).choose_spec

/-- Legendre saddle term `l * log Z(ν*) - v * log ν*`. -/
noncomputable def v3Legendre (A₀ : ℕ) (q : ℝ) (v l : ℕ) : ℝ :=
  let ν := v3SaddleNu A₀ q ((v : ℝ) / (l : ℝ))
  (l : ℝ) * Real.log (tiltedZ A₀ ν q) - (v : ℝ) * Real.log ν

/-- Exact integer saddle potential `S(v, l) = log(v!) - log(l!) + l log Z(ν*) - v log ν*` (`139B` §4). -/
noncomputable def v3SInt (A₀ : ℕ) (q : ℝ) (v l : ℕ) : ℝ :=
  Real.log (v.factorial : ℝ) - Real.log (l.factorial : ℝ) + v3Legendre A₀ q v l

/-- Extrapolated tilted weight `π_a = tiltedWeight ν* q a / tiltedZ A₀ ν* q` (`139B` §4, `140F` Item #5). -/
noncomputable def v3PiExtrap (A₀ : ℕ) (q s : ℝ) (a : ℕ) : ℝ :=
  tiltedWeight (v3SaddleNu A₀ q s) q a / tiltedZ A₀ (v3SaddleNu A₀ q s) q

/-- Exact tilted demand ratio `tilde_rho(k) = k * π_a(k) / μ_a` (`140F` Item #5!). -/
noncomputable def v3TildeRhoInt (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * v3PiExtrap (v3ACut n p - 1) (v3q p) ((n : ℝ) / (k : ℝ)) (v3ACut n p)
    / v3Mu n p (v3ACut n p)

/-- **Unordered Capped First Moment Upper Bound (`139B` §4):**
`E_{G(n,p)}[truncatedColoringCount G k A₀] / k! ≤ exp(v3SInt A₀ (v3q p) n k)`. -/
theorem gnpExp_unordered_truncated_le_exp_v3SInt {n k A₀ : ℕ} {p : ℝ}
    (hp1 : p < 1) (hA : 1 ≤ A₀) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hsA : (n : ℝ) / (k : ℝ) < (A₀ : ℝ)) :
    gnpExp n p (fun G => (truncatedColoringCount G k A₀ : ℝ)) / (k.factorial : ℝ)
      ≤ Real.exp (v3SInt A₀ (v3q p) n k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hν_pos : 0 < v3SaddleNu A₀ (v3q p) ((n : ℝ) / (k : ℝ)) :=
    (v3SaddleNu_spec hA (v3q p) (div_pos hn_pos hk_pos) hsA).1
  set ν := v3SaddleNu A₀ (v3q p) ((n : ℝ) / (k : ℝ))
  have htilted := gnpExp_truncatedColoringCount_eq_tilted (n := n) (k := k) (M := A₀) hp1 hν_pos
  have hsum_le1 : sumProb A₀ k (tiltedPMF A₀ ν (v3q p)) n ≤ 1 := by
    unfold sumProb
    have hnn : ∀ α : Fin k → Fin (A₀ + 1), 0 ≤ ∏ i : Fin k, tiltedPMF A₀ ν (v3q p) (α i).1 := fun α =>
      Finset.prod_nonneg fun i _ => tiltedPMF_nonneg A₀ hν_pos (v3q p) (α i).1
    have hsub :
        ∑ α ∈ Finset.univ.filter (fun α : Fin k → Fin (A₀ + 1) => ∑ i : Fin k, (α i).1 = n),
            ∏ i : Fin k, tiltedPMF A₀ ν (v3q p) (α i).1
          ≤ ∑ α : Fin k → Fin (A₀ + 1), ∏ i : Fin k, tiltedPMF A₀ ν (v3q p) (α i).1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun α _ _ => hnn α
    have htot :
        ∑ α : Fin k → Fin (A₀ + 1), ∏ i : Fin k, tiltedPMF A₀ ν (v3q p) (α i).1 = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin k) (a : Fin (A₀ + 1)) => tiltedPMF A₀ ν (v3q p) a.1)]
      have h1 : ∑ a : Fin (A₀ + 1), tiltedPMF A₀ ν (v3q p) a.1 = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun a => tiltedPMF A₀ ν (v3q p) a)]
        exact tiltedPMF_sum_eq_one A₀ hν_pos (v3q p)
      simp [h1]
    exact hsub.trans htot.le
  have hZ_pos : 0 < tiltedZ A₀ ν (v3q p) := tiltedZ_pos A₀ hν_pos (v3q p)
  have hfac_n_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_k_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hrhs_eq :
      Real.exp (v3SInt A₀ (v3q p) n k)
        = (n.factorial : ℝ) / (k.factorial : ℝ) * (tiltedZ A₀ ν (v3q p)) ^ k / ν ^ n := by
    unfold v3SInt v3Legendre
    rw [Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hfac_n_pos, Real.exp_log hfac_k_pos,
      Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hZ_pos, Real.exp_log hν_pos]
    ring
  rw [hrhs_eq]
  change gnpExp n p (fun G => (truncatedColoringCount G k A₀ : ℝ)) / (k.factorial : ℝ) ≤ _
  rw [show gnpExp n p (fun G => (truncatedColoringCount G k A₀ : ℝ))
      = (n.factorial : ℝ) / ν ^ n * (tiltedZ A₀ ν (v3q p)) ^ k
          * sumProb A₀ k (tiltedPMF A₀ ν (v3q p)) n from htilted]
  have hpre_nn : 0 ≤ (n.factorial : ℝ) / ν ^ n * (tiltedZ A₀ ν (v3q p)) ^ k := by positivity
  calc
    (n.factorial : ℝ) / ν ^ n * (tiltedZ A₀ ν (v3q p)) ^ k
        * sumProb A₀ k (tiltedPMF A₀ ν (v3q p)) n / (k.factorial : ℝ)
        ≤ (n.factorial : ℝ) / ν ^ n * (tiltedZ A₀ ν (v3q p)) ^ k * 1 / (k.factorial : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le1 hpre_nn) hfac_k_pos.le
    _ = (n.factorial : ℝ) / (k.factorial : ℝ) * (tiltedZ A₀ ν (v3q p)) ^ k / ν ^ n := by ring

/-- **EXACT Digamma-Free Discrete Slope Identity (`139B` (6)):**
For any `v ≥ 1, k ≥ 1, A₀ ≥ 1` with `v / k < A₀`:
`log Z(ν_{k+1}) - log (k + 1) ≤ S(v, k + 1) - S(v, k) ≤ log Z(ν_k) - log (k + 1)`. -/
theorem v3SInt_step_k_bounds {A₀ v k : ℕ} (q : ℝ)
    (hA : 1 ≤ A₀) (hv : 1 ≤ v) (hk : 1 ≤ k) (hsA : (v : ℝ) / (k : ℝ) < (A₀ : ℝ)) :
    let νk := v3SaddleNu A₀ q ((v : ℝ) / (k : ℝ))
    let νk1 := v3SaddleNu A₀ q ((v : ℝ) / ((k + 1 : ℕ) : ℝ))
    Real.log (tiltedZ A₀ νk1 q) - Real.log ((k + 1 : ℕ) : ℝ)
      ≤ v3SInt A₀ q v (k + 1) - v3SInt A₀ q v k
    ∧ v3SInt A₀ q v (k + 1) - v3SInt A₀ q v k
      ≤ Real.log (tiltedZ A₀ νk q) - Real.log ((k + 1 : ℕ) : ℝ) := by
  intro νk νk1
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsA1 : (v : ℝ) / ((k + 1 : ℕ) : ℝ) < (A₀ : ℝ) :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left hv_pos.le hk_pos (by exact_mod_cast Nat.le_succ k)) hsA
  have hνk := v3SaddleNu_spec hA q (div_pos hv_pos hk_pos) hsA
  have hνk1 := v3SaddleNu_spec hA q (div_pos hv_pos hk1_pos) hsA1
  have hfac_diff : Real.log (((k + 1).factorial : ℝ)) - Real.log (k.factorial : ℝ)
      = Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul hk1_pos.ne' (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
    ring
  have hmin_k : v3Legendre A₀ q v k
      ≤ (k : ℝ) * Real.log (tiltedZ A₀ νk1 q) - (v : ℝ) * Real.log νk1 :=
    tilted_legendre_min hA q hk_pos hνk.1 hνk1.1 hνk.2
  have hmin_k1 : v3Legendre A₀ q v (k + 1)
      ≤ ((k + 1 : ℕ) : ℝ) * Real.log (tiltedZ A₀ νk q) - (v : ℝ) * Real.log νk :=
    tilted_legendre_min hA q hk1_pos hνk1.1 hνk.1 hνk1.2
  have hcast_k1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  unfold v3SInt v3Legendre at *
  dsimp only [νk, νk1] at hmin_k hmin_k1 ⊢
  rw [hcast_k1] at hfac_diff hmin_k hmin_k1 ⊢
  constructor <;> linarith only [hfac_diff, hmin_k, hmin_k1]

/-- **EXACT Digamma-Free Removal Step Identity (`139B` (7) & `140F` Item #5!):**
Removing one size-`a` set `(v, l) ↦ (v - a, l - 1)` changes `v3SInt` by EXACTLY `log (l * π_a / μ_a(v))`
sandwiched between the pre-step tilt `ν` and post-step tilt `ν'`:
- Upper bound: `S(v - a, l - 1) - S(v, l) ≤ log (l * π_a(ν) / μ_a(v))` (ZERO ERROR!)
- Lower bound: `log (l * π_a(ν') / μ_a(v)) ≤ S(v - a, l - 1) - S(v, l)` (ZERO ERROR!) -/
theorem v3SInt_remove_a_bounds {A₀ v l a : ℕ} {p : ℝ}
    (hp1 : p < 1) (hA : 1 ≤ A₀) (ha : a < v) (hl : 2 ≤ l)
    (hsA : (v : ℝ) / (l : ℝ) < (A₀ : ℝ))
    (hsA' : ((v - a : ℕ) : ℝ) / ((l - 1 : ℕ) : ℝ) < (A₀ : ℝ)) :
    let q := v3q p
    let s := (v : ℝ) / (l : ℝ)
    let s' := ((v - a : ℕ) : ℝ) / ((l - 1 : ℕ) : ℝ)
    Real.log ((l : ℝ) * v3PiExtrap A₀ q s' a / v3Mu v p a)
      ≤ v3SInt A₀ q (v - a) (l - 1) - v3SInt A₀ q v l
    ∧ v3SInt A₀ q (v - a) (l - 1) - v3SInt A₀ q v l
      ≤ Real.log ((l : ℝ) * v3PiExtrap A₀ q s a / v3Mu v p a) := by
  intro q s s'
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hva_pos : (0 : ℝ) < ((v - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl1_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hν := v3SaddleNu_spec hA q (div_pos hv_pos hl_pos) hsA
  have hν' := v3SaddleNu_spec hA q (div_pos hva_pos hl1_pos) hsA'
  set ν := v3SaddleNu A₀ q s
  set ν' := v3SaddleNu A₀ q s'
  have h1p_pos : 0 < 1 - p := by linarith
  have hid : ∀ u : ℝ, 0 < u →
      Real.log ((l : ℝ) * (tiltedWeight u q a / tiltedZ A₀ u q) / v3Mu v p a)
        = (Real.log (((v - a).factorial : ℝ)) - Real.log (v.factorial : ℝ))
          + Real.log (l : ℝ) - Real.log (tiltedZ A₀ u q) + (a : ℝ) * Real.log u := by
    intro u hu
    have hZ_pos : 0 < tiltedZ A₀ u q := tiltedZ_pos A₀ hu q
    have hfac_va_pos : (0 : ℝ) < ((v - a).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_v_pos : (0 : ℝ) < (v.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_a_pos : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hch_eq : (v.choose a : ℝ) * (a.factorial : ℝ) * ((v - a).factorial : ℝ) = (v.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (le_of_lt ha)
    have hpow_eq : Real.exp (-q * (a.choose 2 : ℝ)) = (1 - p) ^ (a.choose 2) := by
      dsimp only [q]; unfold v3q
      rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1p_pos]
    have hfrac_eq :
        (l : ℝ) * (tiltedWeight u q a / tiltedZ A₀ u q) / v3Mu v p a
          = (l : ℝ) * ((v - a).factorial : ℝ) * u ^ a / ((v.factorial : ℝ) * tiltedZ A₀ u q) := by
      unfold tiltedWeight v3Mu
      rw [hpow_eq]
      have h1p_ne : (1 - p) ^ (a.choose 2) ≠ 0 := (pow_pos h1p_pos _).ne'
      have hch_ne : (v.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (le_of_lt ha)).ne'
      field_simp [hZ_pos.ne', hfac_a_pos.ne', h1p_ne, hch_ne, hfac_v_pos.ne']
      linarith [hch_eq]
    rw [hfrac_eq,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul hl_pos.ne' hfac_va_pos.ne',
      Real.log_mul hfac_v_pos.ne' hZ_pos.ne',
      Real.log_pow]
    ring
  have hfac_l : Real.log (l.factorial : ℝ) - Real.log (((l - 1).factorial : ℝ)) = Real.log (l : ℝ) := by
    have hl_eq : l = (l - 1) + 1 := by omega
    conv_lhs => arg 1; arg 1; rw [hl_eq, Nat.factorial_succ]
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (show l - 1 + 1 ≠ 0 by omega))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne', show (((l - 1 + 1 : ℕ) : ℝ)) = (l : ℝ) by exact_mod_cast hl_eq.symm]
    ring
  have hmin1 : v3Legendre A₀ q (v - a) (l - 1)
      ≤ ((l - 1 : ℕ) : ℝ) * Real.log (tiltedZ A₀ ν q) - ((v - a : ℕ) : ℝ) * Real.log ν :=
    tilted_legendre_min hA q hl1_pos hν'.1 hν.1 hν'.2
  have hmin2 : v3Legendre A₀ q v l
      ≤ (l : ℝ) * Real.log (tiltedZ A₀ ν' q) - (v : ℝ) * Real.log ν' :=
    tilted_legendre_min hA q hl_pos hν.1 hν'.1 hν.2
  have hcast_v : ((v - a : ℕ) : ℝ) = (v : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt ha)
  have hcast_l : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by simpa using (Nat.cast_sub (show 1 ≤ l by omega) (R := ℝ))
  unfold v3SInt v3PiExtrap
  rw [hid ν' hν'.1, hid ν hν.1]
  unfold v3Legendre at *
  dsimp only [ν, ν', s, s'] at hmin1 hmin2 ⊢
  rw [hcast_v, hcast_l] at hmin1 hmin2 ⊢
  constructor <;> linarith only [hfac_l, hmin1, hmin2]

/-! ### Part 3: Piecewise-Linear Continuations & Fixed-Edge Centers `v3Z0`, `v3ZCenter` -/

/-- Piecewise-linear continuation of `f : ℕ → ℝ` on `[0, ∞)` agreeing with `f` at every `k : ℕ`. -/
noncomputable def v3Pwl (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  let k := Nat.floor x
  f k + (x - (k : ℝ)) * (f (k + 1) - f k)

theorem v3Pwl_nat (f : ℕ → ℝ) (k : ℕ) : v3Pwl f (k : ℝ) = f k := by
  unfold v3Pwl
  simp

theorem v3Pwl_continuousOn (f : ℕ → ℝ) : ContinuousOn (v3Pwl f) (Set.Ici 0) := by
  intro x hx
  have hIcc : ∀ k : ℕ, ContinuousOn (v3Pwl f) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro k
    have heq : Set.EqOn (v3Pwl f) (fun y => f k + (y - (k : ℝ)) * (f (k + 1) - f k))
        (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      intro y hy
      rcases lt_or_eq_of_le hy.2 with hlt | rfl
      · have hfl : Nat.floor y = k :=
          (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hy.1)).mpr ⟨hy.1, by simpa using hlt⟩
        simp [v3Pwl, hfl]
      · rw [v3Pwl_nat]; push_cast; ring
    exact ((by fun_prop : Continuous fun y : ℝ => f k + (y - (k : ℝ)) * (f (k + 1) - f k)).continuousOn).congr heq
  set k := Nat.floor x
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx
  have hx_lt : x < ((k + 1 : ℕ) : ℝ) := by simpa using Nat.lt_floor_add_one x
  rcases lt_or_eq_of_le hk_le with hgt | heq
  · have hnhds : Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ∈ 𝓝 x :=
      Icc_mem_nhds hgt hx_lt
    exact ((hIcc k).continuousAt hnhds).continuousWithinAt
  · rcases hk_eq : k with _ | m
    · have hx0 : x = 0 := by rw [hk_eq] at heq; simpa using heq.symm
      subst hx0
      have hnhds : Set.Icc ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ) ∈ 𝓝[Set.Ici (0 : ℝ)] 0 := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun y hy => ?_⟩
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici] at hy
        exact ⟨by simpa using hy.2, by simpa using hy.1.le⟩
      have h0 := hIcc 0 (0 : ℝ) ⟨by simp, by norm_num⟩
      exact h0.mono_of_mem_nhdsWithin hnhds
    · rw [hk_eq] at heq hx_lt
      have hlt_m : (m : ℝ) < x := by
        have hlt1 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
        linarith
      have hU : Set.Icc (m : ℝ) (((m + 1) + 1 : ℕ) : ℝ) ∈ 𝓝 x :=
        Icc_mem_nhds hlt_m hx_lt
      have hcont_U : ContinuousOn (v3Pwl f) (Set.Icc (m : ℝ) (((m + 1) + 1 : ℕ) : ℝ)) := by
        have hunion : Set.Icc (m : ℝ) (((m + 1) + 1 : ℕ) : ℝ)
            = Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ∪ Set.Icc ((m + 1 : ℕ) : ℝ) (((m + 1) + 1 : ℕ) : ℝ) := by
          ext y; simp only [Set.mem_Icc, Set.mem_union]
          have h1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          have h2 : ((m + 1 : ℕ) : ℝ) ≤ (((m + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
          constructor
          · intro ⟨hlo, hhi⟩
            rcases le_total y ((m + 1 : ℕ) : ℝ) with h | h
            · exact Or.inl ⟨hlo, h⟩
            · exact Or.inr ⟨h, hhi⟩
          · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩) <;> exact ⟨by linarith, by linarith⟩
        rw [hunion]
        exact (hIcc m).union_of_isClosed (hIcc (m + 1)) isClosed_Icc isClosed_Icc
      exact (hcont_U.continuousAt hU).continuousWithinAt

/-- Strict monotonicity & Lipschitz slope bounds for `v3Pwl f` on `[a, b]` when every integer step
`f (k + 1) - f k` lies in `[d_lo, d_hi]`. -/
theorem v3Pwl_slope_bounds (f : ℕ → ℝ) {a b : ℕ} {d_lo d_hi : ℝ}
    (hstep : ∀ k, a ≤ k → k < b → d_lo ≤ f (k + 1) - f k ∧ f (k + 1) - f k ≤ d_hi)
    {x y : ℝ} (hax : (a : ℝ) ≤ x) (hxy : x ≤ y) (hyb : y ≤ (b : ℝ)) :
    d_lo * (y - x) ≤ v3Pwl f y - v3Pwl f x ∧ v3Pwl f y - v3Pwl f x ≤ d_hi * (y - x) := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg a) hax
  have hy0 : 0 ≤ y := le_trans hx0 hxy
  set kx := Nat.floor x
  set ky := Nat.floor y
  have hkx_ge : a ≤ kx := Nat.le_floor hax
  have hkx_le_ky : kx ≤ ky := Nat.floor_mono hxy
  have hsingle : ∀ (k : ℕ), a ≤ k → k < b → ∀ (u v : ℝ),
      (k : ℝ) ≤ u → u ≤ v → v ≤ ((k + 1 : ℕ) : ℝ) →
      d_lo * (v - u) ≤ v3Pwl f v - v3Pwl f u ∧ v3Pwl f v - v3Pwl f u ≤ d_hi * (v - u) := by
    intro k hka hkb u v hku huv hvk1
    have hu_eq : v3Pwl f u = f k + (u - (k : ℝ)) * (f (k + 1) - f k) := by
      rcases lt_or_eq_of_le (huv.trans hvk1) with hlt | heq
      · have hfl : Nat.floor u = k :=
          (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hku)).mpr ⟨hku, by simpa using hlt⟩
        simp [v3Pwl, hfl]
      · rw [heq, v3Pwl_nat]; push_cast; ring
    have hv_eq : v3Pwl f v = f k + (v - (k : ℝ)) * (f (k + 1) - f k) := by
      rcases lt_or_eq_of_le hvk1 with hlt | rfl
      · have hfl : Nat.floor v = k :=
          (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) (hku.trans huv))).mpr
            ⟨hku.trans huv, by simpa using hlt⟩
        simp [v3Pwl, hfl]
      · rw [v3Pwl_nat]; push_cast; ring
    have hdiff : v3Pwl f v - v3Pwl f u = (v - u) * (f (k + 1) - f k) := by
      rw [hv_eq, hu_eq]; ring
    rw [hdiff]
    have hs := hstep k hka hkb
    have hvu : 0 ≤ v - u := by linarith
    constructor <;> nlinarith
  have hnat_chain : ∀ (m : ℕ), a ≤ m → m ≤ b → ∀ (r : ℕ), m + r ≤ b →
      d_lo * (r : ℝ) ≤ f (m + r) - f m ∧ f (m + r) - f m ≤ d_hi * (r : ℝ) := by
    intro m hma _ r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hle
      have hih := ih (by omega)
      have hs := hstep (m + r) (by omega) (by omega)
      have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      rw [hcast, ← add_assoc]
      constructor <;> linarith
  by_cases hsame : kx = ky
  · rcases lt_or_eq_of_le hyb with hylt | rfl
    · have hky_lt : ky < b := by
        have h1 : (ky : ℝ) ≤ y := Nat.floor_le hy0
        exact_mod_cast lt_of_le_of_lt h1 hylt
      exact hsingle kx hkx_ge (hsame ▸ hky_lt) x y (Nat.floor_le hx0) hxy
        (by simpa [hsame] using (Nat.lt_floor_add_one y).le)
    · have hky_eq : ky = b := Nat.floor_natCast b
      have hkx_eq : kx = b := hsame.trans hky_eq
      have hxy_eq : x = (b : ℝ) := le_antisymm (hxy.trans le_rfl) (by rw [← hkx_eq]; exact Nat.floor_le hx0)
      rw [hxy_eq]; simp
  · have hkx_lt_ky : kx < ky := lt_of_le_of_ne hkx_le_ky hsame
    have hky_le_b : ky ≤ b := Nat.floor_le_of_le hyb
    have hkx1_le_ky : kx + 1 ≤ ky := by omega
    have hseg1 := hsingle kx hkx_ge (by omega) x ((kx + 1 : ℕ) : ℝ)
      (Nat.floor_le hx0) (by simpa using (Nat.lt_floor_add_one x).le) le_rfl
    have hmid := hnat_chain (kx + 1) (by omega) (by omega) (ky - (kx + 1)) (by omega)
    have hmid_eq : kx + 1 + (ky - (kx + 1)) = ky := by omega
    rw [hmid_eq] at hmid
    rw [← v3Pwl_nat f (kx + 1), ← v3Pwl_nat f ky] at hmid
    have hcast_mid : ((ky - (kx + 1) : ℕ) : ℝ) = (ky : ℝ) - ((kx + 1 : ℕ) : ℝ) := by
      have h1 := Nat.cast_sub hkx1_le_ky (R := ℝ)
      simpa using h1
    rw [hcast_mid] at hmid
    by_cases hky_lt_b : ky < b
    · have hseg3 := hsingle ky (by omega) hky_lt_b (ky : ℝ) y le_rfl (Nat.floor_le hy0)
        (by simpa using (Nat.lt_floor_add_one y).le)
      constructor <;> linarith
    · have hky_eq_b : ky = b := by omega
      have hy_eq : y = (ky : ℝ) := le_antisymm (by simpa [hky_eq_b] using hyb) (Nat.floor_le hy0)
      rw [hy_eq]
      constructor <;> linarith

/-- Unconditioned fixed-edge potential `S(n, k) - J₀` (cap `a`, NEVER binomial!). -/
noncomputable def v3UncondPot (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  v3SInt (v3ACut n p) (v3q p) n k - v3J0 n p

/-- Tilted fixed-edge potential `S(n, k) - J₀ + μ * log (1 + tilde_rho(k))` (`140F` Item #5!). -/
noncomputable def v3TiltedPot (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  v3SInt (v3ACut n p - 1) (v3q p) n k - v3J0 n p
    + v3Mu n p (v3ACut n p) * Real.log (1 + v3TildeRhoInt n p k)

/-- Existence and uniqueness of a zero of `v3Pwl f` on `[k_lo, k_hi]` when `f k_lo ≤ 0 ≤ f k_hi`
and every integer increment is strictly positive. -/
theorem exists_unique_v3Pwl_zero (f : ℕ → ℝ) {k_lo k_hi : ℕ} (hle : k_lo ≤ k_hi)
    (hlo : f k_lo ≤ 0) (hhi : 0 ≤ f k_hi)
    (hinc : ∀ k, k_lo ≤ k → k < k_hi → 0 < f (k + 1) - f k) :
    ∃! z : ℝ, (k_lo : ℝ) ≤ z ∧ z ≤ (k_hi : ℝ) ∧ v3Pwl f z = 0 := by
  have hcont : ContinuousOn (v3Pwl f) (Set.Icc (k_lo : ℝ) (k_hi : ℝ)) :=
    (v3Pwl_continuousOn f).mono (fun x hx => le_trans (Nat.cast_nonneg k_lo) hx.1)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (v3Pwl f (k_lo : ℝ)) (v3Pwl f (k_hi : ℝ)) := by
    rw [v3Pwl_nat, v3Pwl_nat]; exact ⟨hlo, hhi⟩
  rcases intermediate_value_Icc (by exact_mod_cast hle) hcont h0_mem with ⟨z, hz_mem, hfz⟩
  refine ⟨z, ⟨hz_mem.1, hz_mem.2, hfz⟩, ?_⟩
  rintro z' ⟨hz'1, hz'2, hfz'⟩
  by_contra hne
  have hlt_ord : k_lo < k_hi := by
    rcases lt_or_eq_of_le hle with h | rfl
    · exact h
    · exact (hne (by linarith [hz_mem.1, hz_mem.2, hz'1, hz'2])).elim
  have hne_fin : (Finset.Ico k_lo k_hi).Nonempty := ⟨k_lo, Finset.mem_Ico.mpr ⟨le_rfl, hlt_ord⟩⟩
  set d_min := (Finset.Ico k_lo k_hi).inf' hne_fin (fun k => f (k + 1) - f k)
  set d_max := (Finset.Ico k_lo k_hi).sup' hne_fin (fun k => f (k + 1) - f k)
  have hd_pos : 0 < d_min := by
    rw [Finset.lt_inf'_iff]
    intro k hk
    exact hinc k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  have hstep : ∀ k, k_lo ≤ k → k < k_hi → d_min ≤ f (k + 1) - f k ∧ f (k + 1) - f k ≤ d_max :=
    fun k h1 h2 => ⟨Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨h1, h2⟩),
      Finset.le_sup' (fun k => f (k + 1) - f k) (Finset.mem_Ico.mpr ⟨h1, h2⟩)⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb := (v3Pwl_slope_bounds f hstep hz'1 hlt.le hz_mem.2).1
    nlinarith
  · have hb := (v3Pwl_slope_bounds f hstep hz_mem.1 hgt.le hz'2).1
    nlinarith

/-- Deterministic fixed-edge unconditioned center `z₀` in `[k_lo, k_hi]`. -/
noncomputable def v3Z0In (n : ℕ) (p : ℝ) (k_lo k_hi : ℕ) : ℝ :=
  if h : k_lo ≤ k_hi ∧ v3UncondPot n p k_lo ≤ 0 ∧ 0 ≤ v3UncondPot n p k_hi
      ∧ ∀ k, k_lo ≤ k → k < k_hi → 0 < v3UncondPot n p (k + 1) - v3UncondPot n p k then
    (exists_unique_v3Pwl_zero (v3UncondPot n p) h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else (k_lo : ℝ)

/-- Deterministic fixed-edge tilted center `z_n` (`140A` B3 + `140F` Item #5) in `[k_lo, k_hi]`. -/
noncomputable def v3ZCenterIn (n : ℕ) (p : ℝ) (k_lo k_hi : ℕ) : ℝ :=
  if h : k_lo ≤ k_hi ∧ v3TiltedPot n p k_lo ≤ 0 ∧ 0 ≤ v3TiltedPot n p k_hi
      ∧ ∀ k, k_lo ≤ k → k < k_hi → 0 < v3TiltedPot n p (k + 1) - v3TiltedPot n p k then
    (exists_unique_v3Pwl_zero (v3TiltedPot n p) h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else (k_lo : ℝ)

/-- Canonical search band `[k_lo, k_hi]` around `n / s₀` for `v3Z0` and `v3ZCenter`. -/
noncomputable def v3BandLo (n : ℕ) (p : ℝ) : ℕ :=
  Nat.floor ((n : ℝ) / (v3S0 n p + 1))

noncomputable def v3BandHi (n : ℕ) (p : ℝ) : ℕ :=
  Nat.ceil ((n : ℝ) / max 1 (v3S0 n p - 1))

/-- Canonical fixed-edge unconditioned center `z₀(n, p)`. -/
noncomputable def v3Z0 (n : ℕ) (p : ℝ) : ℝ :=
  v3Z0In n p (v3BandLo n p) (v3BandHi n p)

/-- Canonical fixed-edge tilted center `z_n(n, p)` (`140A` B3 + `140F` Item #5). -/
noncomputable def v3ZCenter (n : ℕ) (p : ℝ) : ℝ :=
  v3ZCenterIn n p (v3BandLo n p) (v3BandHi n p)

/-! ### Part 5: Explicit Integer Histogram Rounding Lemma (`139B` §4) -/

/-- **Explicit Integer Histogram Rounding Construction (`139B` §4):**
Given `v, l : ℕ`, cap `A₀`, band `[i_lo, A₀]` containing `{c₀, c₀ + 1}`, and any probability
distribution `π : ℕ → ℝ` on `{0, ..., A₀}` with mean `∑ i π i = v / l`, whenever the two central
means `l * π c₀` and `l * π (c₀ + 1)` exceed the rounding + tail margin `Δ_band`, there exists an
exact integer histogram `m : ℕ → ℕ` supported on `[i_lo, A₀]` such that:
1. `∑_{i ∈ [i_lo, A₀]} m i = l` and `∑_{i ∈ [i_lo, A₀]} i * m i = v` (EXACT!);
2. `m i = ⌊l * π i⌋₊` for every `i ∈ [i_lo, A₀] \ {c₀, c₀ + 1}` (so `m A₀ = 0` whenever `l * π A₀ < 1`!);
3. `|(m c₀ : ℝ) - l * π c₀| ≤ Δ_band` and `|(m (c₀ + 1) : ℝ) - l * π (c₀ + 1)| ≤ Δ_band`. -/
theorem exists_v3_rounded_histogram {v l i_lo A₀ c₀ : ℕ} {π : ℕ → ℝ}
    (hlo : i_lo ≤ c₀) (hhi : c₀ + 1 ≤ A₀)
    (hπ_nn : ∀ i ≤ A₀, 0 ≤ π i)
    (hπ_sum : ∑ i ∈ Finset.range (A₀ + 1), π i = 1)
    (hπ_mean : ∑ i ∈ Finset.range (A₀ + 1), (i : ℝ) * π i = (v : ℝ) / (l : ℝ))
    (hl : 1 ≤ l)
    {Δ_band : ℝ}
    (hΔ_ge : ((A₀ + 1 : ℕ) : ℝ) ^ 2
        + (l : ℝ) * (∑ i ∈ (Finset.range (A₀ + 1)) \ (Finset.Icc i_lo A₀), ((A₀ + 1 : ℕ) : ℝ) * π i)
        ≤ Δ_band)
    (hc0_big : Δ_band + 1 ≤ (l : ℝ) * π c₀)
    (hc1_big : Δ_band + 1 ≤ (l : ℝ) * π (c₀ + 1)) :
    ∃ m : ℕ → ℕ,
      (∀ i, m i ≠ 0 → i_lo ≤ i ∧ i ≤ A₀)
      ∧ (∑ i ∈ Finset.Icc i_lo A₀, m i = l)
      ∧ (∑ i ∈ Finset.Icc i_lo A₀, i * m i = v)
      ∧ (∀ i ∈ Finset.Icc i_lo A₀, i ≠ c₀ → i ≠ c₀ + 1 → m i = Nat.floor ((l : ℝ) * π i))
      ∧ |(m c₀ : ℝ) - (l : ℝ) * π c₀| ≤ Δ_band
      ∧ |(m (c₀ + 1) : ℝ) - (l : ℝ) * π (c₀ + 1)| ≤ Δ_band := by
  let B := Finset.Icc i_lo A₀
  let B_off := (B.erase c₀).erase (c₀ + 1)
  let m0 : ℕ → ℕ := fun i => Nat.floor ((l : ℝ) * π i)
  have hc0_mem : c₀ ∈ B := Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  have hc1_mem : c₀ + 1 ∈ B := Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  have hB_sub : B ⊆ Finset.range (A₀ + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  have hB_split : ∀ g : ℕ → ℝ,
      ∑ i ∈ B, g i = g c₀ + g (c₀ + 1) + ∑ i ∈ B_off, g i := by
    intro g
    have hc1_in : c₀ + 1 ∈ B.erase c₀ := Finset.mem_erase.mpr ⟨by omega, hc1_mem⟩
    rw [← Finset.add_sum_erase B g hc0_mem, ← Finset.add_sum_erase (B.erase c₀) g hc1_in]
    ring
  have hB_split_nat : ∀ g : ℕ → ℕ,
      ∑ i ∈ B, g i = g c₀ + g (c₀ + 1) + ∑ i ∈ B_off, g i := by
    intro g
    have hc1_in : c₀ + 1 ∈ B.erase c₀ := Finset.mem_erase.mpr ⟨by omega, hc1_mem⟩
    dsimp only [B_off]
    rw [← Finset.add_sum_erase B g hc0_mem, ← Finset.add_sum_erase (B.erase c₀) g hc1_in]
    omega
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  let tail := (Finset.range (A₀ + 1)) \ B
  have hrange_split : ∀ g : ℕ → ℝ,
      ∑ i ∈ Finset.range (A₀ + 1), g i = (∑ i ∈ B, g i) + (∑ i ∈ tail, g i) := fun g =>
    (Finset.sum_sdiff hB_sub).symm.trans (add_comm _ _)
  have hsum_lπ : ∑ i ∈ Finset.range (A₀ + 1), (l : ℝ) * π i = (l : ℝ) := by
    rw [← Finset.mul_sum, hπ_sum, mul_one]
  have hsum_ilπ : ∑ i ∈ Finset.range (A₀ + 1), (i : ℝ) * ((l : ℝ) * π i) = (v : ℝ) := by
    have h1 : ∑ i ∈ Finset.range (A₀ + 1), (i : ℝ) * ((l : ℝ) * π i)
        = (l : ℝ) * ∑ i ∈ Finset.range (A₀ + 1), (i : ℝ) * π i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hπ_mean]
    field_simp [hl_pos.ne']
  set S_off_0 : ℕ := ∑ i ∈ B_off, m0 i
  set S_off_1 : ℕ := ∑ i ∈ B_off, i * m0 i
  let r1 : ℝ := ((v : ℝ) - (S_off_1 : ℝ)) - (c₀ : ℝ) * ((l : ℝ) - (S_off_0 : ℝ))
  let r0 : ℝ := ((c₀ : ℝ) + 1) * ((l : ℝ) - (S_off_0 : ℝ)) - ((v : ℝ) - (S_off_1 : ℝ))
  have hv_eq : (v : ℝ) = (c₀ : ℝ) * ((l : ℝ) * π c₀) + ((c₀ : ℝ) + 1) * ((l : ℝ) * π (c₀ + 1))
      + (∑ i ∈ B_off, (i : ℝ) * ((l : ℝ) * π i))
      + (∑ i ∈ tail, (i : ℝ) * ((l : ℝ) * π i)) := by
    have h1 := hrange_split (fun i => (i : ℝ) * ((l : ℝ) * π i))
    have h2 := hB_split (fun i => (i : ℝ) * ((l : ℝ) * π i))
    have hcast : ((c₀ + 1 : ℕ) : ℝ) = (c₀ : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h2
    linarith only [hsum_ilπ, h1, h2]
  have hl_eq : (l : ℝ) = (l : ℝ) * π c₀ + (l : ℝ) * π (c₀ + 1)
      + (∑ i ∈ B_off, (l : ℝ) * π i)
      + (∑ i ∈ tail, (l : ℝ) * π i) := by
    have h1 := hrange_split (fun i => (l : ℝ) * π i)
    have h2 := hB_split (fun i => (l : ℝ) * π i)
    linarith [hsum_lπ, h1, h2]
  have hS0 : (S_off_0 : ℝ) = ∑ i ∈ B_off, (m0 i : ℝ) := by dsimp only [S_off_0]; push_cast; rfl
  have hS1 : (S_off_1 : ℝ) = ∑ i ∈ B_off, (i : ℝ) * (m0 i : ℝ) := by dsimp only [S_off_1]; push_cast; rfl
  have hr1_diff :
      r1 - (l : ℝ) * π (c₀ + 1)
        = (∑ i ∈ B_off, ((i : ℝ) - (c₀ : ℝ)) * ((l : ℝ) * π i - (m0 i : ℝ)))
          + (∑ i ∈ tail, ((i : ℝ) - (c₀ : ℝ)) * ((l : ℝ) * π i)) := by
    have hB_alg :
        (∑ i ∈ B_off, ((i : ℝ) - (c₀ : ℝ)) * ((l : ℝ) * π i - (m0 i : ℝ)))
          = (∑ i ∈ B_off, (i : ℝ) * ((l : ℝ) * π i))
            - (∑ i ∈ B_off, (i : ℝ) * (m0 i : ℝ))
            - (c₀ : ℝ) * (∑ i ∈ B_off, (l : ℝ) * π i)
            + (c₀ : ℝ) * (∑ i ∈ B_off, (m0 i : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have ht_alg :
        (∑ i ∈ tail, ((i : ℝ) - (c₀ : ℝ)) * ((l : ℝ) * π i))
          = (∑ i ∈ tail, (i : ℝ) * ((l : ℝ) * π i))
            - (c₀ : ℝ) * (∑ i ∈ tail, (l : ℝ) * π i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [r1]
    nlinarith [hv_eq, hl_eq, hS0, hS1, hB_alg, ht_alg]
  have hr0_diff :
      r0 - (l : ℝ) * π c₀
        = (∑ i ∈ B_off, (((c₀ : ℝ) + 1) - (i : ℝ)) * ((l : ℝ) * π i - (m0 i : ℝ)))
          + (∑ i ∈ tail, (((c₀ : ℝ) + 1) - (i : ℝ)) * ((l : ℝ) * π i)) := by
    have hB_alg :
        (∑ i ∈ B_off, (((c₀ : ℝ) + 1) - (i : ℝ)) * ((l : ℝ) * π i - (m0 i : ℝ)))
          = ((c₀ : ℝ) + 1) * (∑ i ∈ B_off, (l : ℝ) * π i)
            - ((c₀ : ℝ) + 1) * (∑ i ∈ B_off, (m0 i : ℝ))
            - (∑ i ∈ B_off, (i : ℝ) * ((l : ℝ) * π i))
            + (∑ i ∈ B_off, (i : ℝ) * (m0 i : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have ht_alg :
        (∑ i ∈ tail, (((c₀ : ℝ) + 1) - (i : ℝ)) * ((l : ℝ) * π i))
          = ((c₀ : ℝ) + 1) * (∑ i ∈ tail, (l : ℝ) * π i)
            - (∑ i ∈ tail, (i : ℝ) * ((l : ℝ) * π i)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [r0]
    nlinarith [hv_eq, hl_eq, hS0, hS1, hB_alg, ht_alg]
  have hBoff_card : (B_off.card : ℝ) ≤ ((A₀ + 1 : ℕ) : ℝ) := by
    have h1 : B_off ⊆ Finset.range (A₀ + 1) :=
      (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hB_sub)
    have h2 : B_off.card ≤ A₀ + 1 := (Finset.card_le_card h1).trans (by simp)
    exact_mod_cast h2
  have hfrac_bound : ∀ i ∈ B_off, |(l : ℝ) * π i - (m0 i : ℝ)| ≤ 1 := by
    intro i hi
    have hiA : i ≤ A₀ := (Finset.mem_Icc.mp ((Finset.erase_subset _ _) ((Finset.erase_subset _ _) hi))).2
    have hnn : 0 ≤ (l : ℝ) * π i := mul_nonneg hl_pos.le (hπ_nn i hiA)
    have h1 : (m0 i : ℝ) ≤ (l : ℝ) * π i := Nat.floor_le hnn
    have h2 : (l : ℝ) * π i < (m0 i : ℝ) + 1 := Nat.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound_aux : ∀ (w : ℕ → ℝ), (∀ i ≤ A₀, |w i| ≤ ((A₀ + 1 : ℕ) : ℝ)) →
      |(∑ i ∈ B_off, w i * ((l : ℝ) * π i - (m0 i : ℝ)))
        + (∑ i ∈ tail, w i * ((l : ℝ) * π i))| ≤ Δ_band := by
    intro w hw
    refine le_trans (abs_add_le _ _) ?_
    have h1 : |∑ i ∈ B_off, w i * ((l : ℝ) * π i - (m0 i : ℝ))| ≤ ((A₀ + 1 : ℕ) : ℝ) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ i ∈ B_off, |w i * ((l : ℝ) * π i - (m0 i : ℝ))|
            ≤ ∑ _i ∈ B_off, ((A₀ + 1 : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiA : i ≤ A₀ := (Finset.mem_Icc.mp ((Finset.erase_subset _ _) ((Finset.erase_subset _ _) hi))).2
              rw [abs_mul]
              calc
                |w i| * |(l : ℝ) * π i - (m0 i : ℝ)|
                    ≤ ((A₀ + 1 : ℕ) : ℝ) * 1 :=
                      mul_le_mul (hw i hiA) (hfrac_bound i hi) (abs_nonneg _) (by positivity)
                _ = ((A₀ + 1 : ℕ) : ℝ) := mul_one _
        _ = (B_off.card : ℝ) * ((A₀ + 1 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((A₀ + 1 : ℕ) : ℝ) * ((A₀ + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hBoff_card (by positivity)
        _ = ((A₀ + 1 : ℕ) : ℝ) ^ 2 := by ring
    have h2 : |∑ i ∈ tail, w i * ((l : ℝ) * π i)|
        ≤ (l : ℝ) * ∑ i ∈ tail, ((A₀ + 1 : ℕ) : ℝ) * π i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hiA : i ≤ A₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1)
      have hπi : 0 ≤ π i := hπ_nn i hiA
      rw [abs_mul, abs_of_nonneg (mul_nonneg hl_pos.le hπi)]
      have hmul := mul_le_mul_of_nonneg_right (hw i hiA) (mul_nonneg hl_pos.le hπi)
      linarith
    linarith
  have hr1_abs : |r1 - (l : ℝ) * π (c₀ + 1)| ≤ Δ_band := by
    rw [hr1_diff]
    refine hbound_aux (fun i => (i : ℝ) - (c₀ : ℝ)) fun i hiA => ?_
    have hi_le : (i : ℝ) ≤ ((A₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (show i ≤ A₀ + 1 by omega)
    have hc_le : (c₀ : ℝ) ≤ ((A₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (show c₀ ≤ A₀ + 1 by omega)
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i], by linarith [Nat.cast_nonneg (α := ℝ) c₀]⟩
  have hr0_abs : |r0 - (l : ℝ) * π c₀| ≤ Δ_band := by
    rw [hr0_diff]
    refine hbound_aux (fun i => ((c₀ : ℝ) + 1) - (i : ℝ)) fun i hiA => ?_
    have hi_le : (i : ℝ) ≤ ((A₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (show i ≤ A₀ + 1 by omega)
    have hc1_le : (c₀ : ℝ) + 1 ≤ ((A₀ + 1 : ℕ) : ℝ) := by
      have h1 : (c₀ : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast (show c₀ ≤ A₀ by omega)
      rw [Nat.cast_add, Nat.cast_one]; linarith
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) c₀], by linarith [Nat.cast_nonneg (α := ℝ) i]⟩
  have hr0_ge1 : 1 ≤ r0 := by linarith only [(abs_le.mp hr0_abs).1, hc0_big]
  have hr1_ge1 : 1 ≤ r1 := by linarith only [(abs_le.mp hr1_abs).1, hc1_big]
  have hr_sum : r0 + r1 = (l : ℝ) - (S_off_0 : ℝ) := by dsimp only [r0, r1]; ring
  have hS0_le : S_off_0 ≤ l := by
    have : (S_off_0 : ℝ) ≤ (l : ℝ) := by linarith only [hr0_ge1, hr1_ge1, hr_sum]
    exact_mod_cast this
  have hS1_le : S_off_1 ≤ v := by
    have hsum_v : (c₀ : ℝ) * r0 + ((c₀ : ℝ) + 1) * r1 = (v : ℝ) - (S_off_1 : ℝ) := by
      dsimp only [r0, r1]; ring
    have : (S_off_1 : ℝ) ≤ (v : ℝ) := by
      nlinarith only [hr0_ge1, hr1_ge1, hsum_v, Nat.cast_nonneg (α := ℝ) c₀]
    exact_mod_cast this
  set L_rem : ℕ := l - S_off_0
  set V_rem : ℕ := v - S_off_1
  have hL_rem_cast : (L_rem : ℝ) = (l : ℝ) - (S_off_0 : ℝ) := Nat.cast_sub hS0_le
  have hV_rem_cast : (V_rem : ℝ) = (v : ℝ) - (S_off_1 : ℝ) := Nat.cast_sub hS1_le
  have hcL_le_V : c₀ * L_rem ≤ V_rem := by
    have : (c₀ : ℝ) * (L_rem : ℝ) ≤ (V_rem : ℝ) := by
      rw [hL_rem_cast, hV_rem_cast]; dsimp only [r1] at hr1_ge1; linarith
    exact_mod_cast this
  have hV_le_c1L : V_rem ≤ (c₀ + 1) * L_rem := by
    have : (V_rem : ℝ) ≤ ((c₀ + 1 : ℕ) : ℝ) * (L_rem : ℝ) := by
      rw [hL_rem_cast, hV_rem_cast]; push_cast; dsimp only [r0] at hr0_ge1; linarith
    exact_mod_cast this
  set mc1 : ℕ := V_rem - c₀ * L_rem
  set mc0 : ℕ := (c₀ + 1) * L_rem - V_rem
  have hmc1_cast : (mc1 : ℝ) = r1 := by
    dsimp only [mc1, r1]
    rw [Nat.cast_sub hcL_le_V, Nat.cast_mul, hV_rem_cast, hL_rem_cast]
  have hmc0_cast : (mc0 : ℝ) = r0 := by
    dsimp only [mc0, r0]
    rw [Nat.cast_sub hV_le_c1L, Nat.cast_mul, hV_rem_cast, hL_rem_cast]
    push_cast; ring
  let m : ℕ → ℕ := fun i =>
    if i = c₀ then mc0
    else if i = c₀ + 1 then mc1
    else if i ∈ B then m0 i
    else 0
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h1 : i = c₀
    · subst h1; exact ⟨hlo, by omega⟩
    · by_cases h2 : i = c₀ + 1
      · subst h2; exact ⟨by omega, hhi⟩
      · by_cases h3 : i ∈ B
        · exact Finset.mem_Icc.mp h3
        · simp [m, h1, h2, h3] at hi
  · rw [hB_split_nat]
    have hmc0_val : m c₀ = mc0 := by simp [m]
    have hmc1_val : m (c₀ + 1) = mc1 := by simp [m]
    have hoff_val : ∑ i ∈ B_off, m i = S_off_0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne1 : i ≠ c₀ + 1 := (Finset.mem_erase.mp hi).1
      have hmem1 := (Finset.mem_erase.mp hi).2
      have hne0 : i ≠ c₀ := (Finset.mem_erase.mp hmem1).1
      have hmemB : i ∈ B := (Finset.mem_erase.mp hmem1).2
      simp [m, hne0, hne1, hmemB]
    rw [hmc0_val, hmc1_val, hoff_val]
    have hsum_mc : mc0 + mc1 = L_rem := by
      have hr : (mc0 : ℝ) + (mc1 : ℝ) = (L_rem : ℝ) := by
        rw [hmc0_cast, hmc1_cast, hL_rem_cast]; exact hr_sum
      exact_mod_cast hr
    omega
  · rw [hB_split_nat (fun i => i * m i)]
    have hmc0_val : c₀ * m c₀ = c₀ * mc0 := by simp [m]
    have hmc1_val : (c₀ + 1) * m (c₀ + 1) = (c₀ + 1) * mc1 := by simp [m]
    have hoff_val : ∑ i ∈ B_off, i * m i = S_off_1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne1 : i ≠ c₀ + 1 := (Finset.mem_erase.mp hi).1
      have hmem1 := (Finset.mem_erase.mp hi).2
      have hne0 : i ≠ c₀ := (Finset.mem_erase.mp hmem1).1
      have hmemB : i ∈ B := (Finset.mem_erase.mp hmem1).2
      simp [m, hne0, hne1, hmemB]
    rw [hmc0_val, hmc1_val, hoff_val]
    have hsum_v_nat : c₀ * mc0 + (c₀ + 1) * mc1 = V_rem := by
      have hr_eq : (c₀ : ℝ) * (mc0 : ℝ) + ((c₀ + 1 : ℕ) : ℝ) * (mc1 : ℝ) = (V_rem : ℝ) := by
        rw [hmc0_cast, hmc1_cast, hV_rem_cast]
        dsimp only [r0, r1]; push_cast; ring
      exact_mod_cast hr_eq
    omega
  · intro i hi hne0 hne1
    simp [m, hne0, hne1, show i ∈ B from hi, m0]
  · simpa [m, hmc0_cast] using hr0_abs
  · simpa [m, hmc1_cast] using hr1_abs

/-! ### Part 7A: Non-Asymptotic `v3S0`, `log v3Mu`, and `v3ACut` Bounds (`139B` §4, `140A` B1) -/

/-- The `139B` + `140A` B1 regime: `c₀ / log n ≤ p n ≤ 1 / 2` eventually and `H / log (log n) → ∞`.
Note `H / log L → ∞` automatically forces `q = 1 / H → 0` and `p n → 0`. -/
def V3Regime (p : ℕ → ℝ) (c₀ : ℝ) : Prop :=
  0 < c₀ ∧
  (∀ᶠ n in atTop, c₀ / v3L n ≤ p n ∧ p n ≤ 1 / 2) ∧
  Tendsto (fun n => v3H (p n) / Real.log (v3L n)) atTop atTop

/-- Explicit non-asymptotic two-sided sandwich for `v3S0 n p`. -/
theorem v3S0_explicit_bounds {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h2HL : 2 ≤ 2 * v3H p * v3L n)
    (hB_le : 4 * Real.log (2 * v3H p * v3L n) ≤ v3L n) :
    let H := v3H p
    let L := v3L n
    let B := Real.log (2 * H * L)
    2 * H * (L - B) < v3S0 n p ∧ v3S0 n p ≤ 2 * H * (L - B + 2 * B / L) := by
  intro H L B
  have hH_pos : 0 < H := v3H_pos hp0 hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hB_pos : 0 < B := Real.log_pos (by linarith)
  have hspec := v3S0_spec (by omega : 2 ≤ n) hp0 hp1
  set s₀ := v3S0 n p
  let f : ℝ → ℝ := fun s => s - 2 * H * Real.log ((n : ℝ) / s)
  have hf_mono : StrictMonoOn f (Set.Ioi 0) := by
    intro x hx y hy hxy
    dsimp only [f]
    have hdiv : (n : ℝ) / y < (n : ℝ) / x := div_lt_div_of_pos_left hn_pos hx hxy
    have hlog : Real.log ((n : ℝ) / y) < Real.log ((n : ℝ) / x) := Real.log_lt_log (div_pos hn_pos hy) hdiv
    nlinarith
  have hf_s0 : f s₀ = 0 := by dsimp only [f]; linarith [hspec.2.2]
  set s_lo := 2 * H * (L - B)
  have hs_lo_pos : 0 < s_lo := by dsimp only [s_lo]; nlinarith
  have hf_lo : f s_lo < 0 := by
    dsimp only [f]
    have h1 : 2 * H * (L - B) < 2 * H * L := by nlinarith
    have hlog_lt : Real.log (2 * H * (L - B)) < B := Real.log_lt_log hs_lo_pos h1
    rw [Real.log_div hn_pos.ne' hs_lo_pos.ne']
    have hL_eq : Real.log (n : ℝ) = L := rfl
    rw [hL_eq]
    dsimp only [s_lo]
    nlinarith
  have hlo : s_lo < s₀ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h | hlt
    · rw [h] at hf_s0; linarith
    · have := hf_mono hspec.1 hs_lo_pos hlt; linarith
  set s_hi := 2 * H * (L - B + 2 * B / L)
  have hs_hi_pos : 0 < s_hi := by
    have : 0 < 2 * B / L := by positivity
    dsimp only [s_hi]; nlinarith
  have hf_hi : 0 ≤ f s_hi := by
    dsimp only [f, s_hi]
    have hL_ge4 : 2 < L := by
      have hB_gt : (1 / 2 : ℝ) < B := by
        have : Real.exp (1 / 2 : ℝ) < 2 := by
          have := Real.exp_one_lt_d9
          have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
          _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) this
          _ ≤ B := Real.log_le_log (by norm_num) h2HL
      linarith
    set x := (B / L) * (1 - 2 / L)
    have hx_nn : 0 ≤ x := by
      have h1 : 2 / L ≤ 1 := (div_le_one hL_pos).mpr (by linarith)
      dsimp only [x]; exact mul_nonneg (by positivity) (by linarith)
    have hx_le : x ≤ 1 / 2 := by
      have h1 : B / L ≤ 1 / 4 := (div_le_iff₀ hL_pos).mpr (by linarith)
      have h2' : 0 ≤ 2 / L := by positivity
      have h2 : 1 - 2 / L ≤ 1 := by linarith
      have hBL_nn : 0 ≤ B / L := by positivity
      dsimp only [x]; nlinarith
    have h1mx : 1 - x = (L - B + 2 * B / L) / L := by
      dsimp only [x]; field_simp [hL_pos.ne']; ring
    have hfac : 2 * H * (L - B + 2 * B / L) = (2 * H * L) * (1 - x) := by
      rw [h1mx]; field_simp [hL_pos.ne']
    have hneglog : -Real.log (1 - x) ≤ 2 * x := by
      have h1mx_pos : 0 < 1 - x := by linarith
      have hexp : 1 ≤ Real.exp (2 * x) * (1 - x) := by
        have h2 := Real.add_one_le_exp (2 * x)
        nlinarith [Real.exp_pos (2 * x)]
      have hle' : Real.exp (-2 * x) ≤ 1 - x := by
        have hpos := Real.exp_pos (2 * x)
        rw [show Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
        rw [inv_le_iff_one_le_mul₀ hpos]; linarith
      have := Real.log_le_log (Real.exp_pos (-2 * x)) hle'
      rw [Real.log_exp] at this; linarith
    have h2x_le : 2 * x ≤ 2 * B / L := by
      have h2L : 0 ≤ 2 / L := by positivity
      have hBL : 0 ≤ B / L := by positivity
      have h1 : B / L * (1 - 2 / L) ≤ B / L := by nlinarith
      dsimp only [x]
      linarith [show 2 * (B / L) = 2 * B / L by ring]
    rw [Real.log_div hn_pos.ne' hs_hi_pos.ne']
    have hL_eq : Real.log (n : ℝ) = L := rfl
    rw [hL_eq]
    dsimp only [s_hi]
    rw [hfac, Real.log_mul (by positivity) (by linarith : (1 - x) ≠ 0)]
    have hB_eq : Real.log (2 * H * L) = B := rfl
    rw [hB_eq, ← hfac]
    nlinarith
  have hhi : s₀ ≤ s_hi := by
    by_contra hlt; push Not at hlt
    have := hf_mono hs_hi_pos hspec.1 hlt; linarith
  exact ⟨hlo, hhi⟩

/-- Basic asymptotic consequences of `V3Regime p c₀`:
`q → 0`, `H → ∞`, `H ≤ (2 / c₀) * L`, `s₀ / (2 H L) → 1`, `D / (2 H L^2) → 1`, `J₀ / D → 1/2`. -/
theorem v3Regime_basic_asymp {p : ℕ → ℝ} {c₀ : ℝ} (hreg : V3Regime p c₀) :
    Tendsto (fun n => v3q (p n)) atTop (𝓝 0)
    ∧ Tendsto (fun n => v3H (p n)) atTop atTop
    ∧ (∀ᶠ n in atTop, v3H (p n) ≤ (2 / c₀) * v3L n)
    ∧ Tendsto (fun n => v3S0 n (p n) / (2 * v3H (p n) * v3L n)) atTop (𝓝 1)
    ∧ Tendsto (fun n => v3D n (p n) / (2 * v3H (p n) * (v3L n) ^ 2)) atTop (𝓝 1)
    ∧ Tendsto (fun n => v3J0 n (p n) / v3D n (p n)) atTop (𝓝 (1 / 2)) := by
  rcases hreg with ⟨hc₀, hp_ev, hH_logL⟩
  have hL_top : Tendsto v3L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogL_top : Tendsto (fun n => Real.log (v3L n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hH_top : Tendsto (fun n => v3H (p n)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hH_logL
    filter_upwards [hlogL_top.eventually_ge_atTop 1, hH_logL.eventually_ge_atTop 0] with n h1 h2
    have hH0 : 0 ≤ v3H (p n) := by
      have := mul_nonneg h2 (by linarith : (0 : ℝ) ≤ Real.log (v3L n))
      rwa [div_mul_cancel₀ _ (by linarith)] at this
    exact div_le_self hH0 h1
  have hq_zero : Tendsto (fun n => v3q (p n)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n => (v3H (p n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hH_top
    refine hinv.congr' ?_
    filter_upwards [hp_ev, hL_top.eventually_gt_atTop 1] with n ⟨hlo, hhi⟩ hL1
    unfold v3H; rw [one_div, inv_inv]
  have hH_le : ∀ᶠ n in atTop, v3H (p n) ≤ (2 / c₀) * v3L n := by
    filter_upwards [hp_ev, hL_top.eventually_gt_atTop 1] with n ⟨hlo, hhi⟩ hL1
    have hp0 : 0 < p n := lt_of_lt_of_le (by positivity) hlo
    have hqp : p n ≤ v3q (p n) := v3q_ge_p (by linarith)
    have h1 : c₀ / v3L n ≤ v3q (p n) := hlo.trans hqp
    unfold v3H
    rw [div_le_iff₀ (v3q_pos hp0 (by linarith))]
    have h2 : c₀ ≤ v3q (p n) * v3L n := (div_le_iff₀ (by linarith)).mp h1
    have h3 : (2 / c₀) * v3L n * v3q (p n) = (2 / c₀) * (v3q (p n) * v3L n) := by ring
    rw [h3]
    have h4 : (2 / c₀) * c₀ = 2 := by field_simp [hc₀.ne']
    nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 / c₀ by positivity)]
  have hlog_ratio_zero : Tendsto (fun n => Real.log (2 * v3H (p n) * v3L n) / v3L n) atTop (𝓝 0) := by
    have htop : Tendsto (fun n => Real.log ((4 / c₀) * (v3L n) ^ 2) / v3L n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun x : ℝ => (Real.log (4 / c₀) + 2 * Real.log x) / x) atTop (𝓝 0) := by
        have hc : Tendsto (fun x : ℝ => Real.log (4 / c₀) / x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hl : Tendsto (fun x : ℝ => 2 * (Real.log x / x)) atTop (𝓝 0) := by
          simpa using h1.const_mul 2
        simpa [add_div, mul_div_assoc] using hc.add hl
      refine (h2.comp hL_top).congr' ?_
      filter_upwards [hL_top.eventually_gt_atTop 1] with n hL1
      dsimp only [Function.comp_def]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; rfl
    refine squeeze_zero' ?_ ?_ htop
    · filter_upwards [hH_top.eventually_ge_atTop 2, hL_top.eventually_ge_atTop 2] with n hH2 hL2
      exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
    · filter_upwards [hH_le, hH_top.eventually_ge_atTop 1, hL_top.eventually_gt_atTop 1] with n hHle hH1 hL1
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hHle (by linarith : (0 : ℝ) ≤ 2 * v3L n)
      linarith [show 2 / c₀ * v3L n * (2 * v3L n) = 4 / c₀ * v3L n ^ 2 by ring,
        show v3H (p n) * (2 * v3L n) = 2 * v3H (p n) * v3L n by ring]
  have hs0_ev : ∀ᶠ n in atTop,
      1 - Real.log (2 * v3H (p n) * v3L n) / v3L n < v3S0 n (p n) / (2 * v3H (p n) * v3L n)
      ∧ v3S0 n (p n) / (2 * v3H (p n) * v3L n)
          ≤ 1 - Real.log (2 * v3H (p n) * v3L n) / v3L n
            + 2 * Real.log (2 * v3H (p n) * v3L n) / (v3L n) ^ 2 := by
    filter_upwards [eventually_ge_atTop 3, hp_ev, hH_top.eventually_ge_atTop 2,
      hL_top.eventually_ge_atTop 4, hlog_ratio_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))]
      with n hn ⟨hlo, hhi⟩ hH2 hL4 hrat
    have hp0 : 0 < p n := lt_of_lt_of_le (by positivity) hlo
    have hB_le : 4 * Real.log (2 * v3H (p n) * v3L n) ≤ v3L n := by
      have := (div_lt_iff₀ (by linarith : 0 < v3L n)).mp hrat; linarith
    have hb := v3S0_explicit_bounds hn hp0 (by linarith) (by nlinarith) hB_le
    have hden : 0 < 2 * v3H (p n) * v3L n := by positivity
    constructor
    · rw [lt_div_iff₀ hden]
      calc (1 - Real.log (2 * v3H (p n) * v3L n) / v3L n) * (2 * v3H (p n) * v3L n)
            = 2 * v3H (p n) * (v3L n - Real.log (2 * v3H (p n) * v3L n)) := by field_simp [show v3L n ≠ 0 by linarith]
        _ < v3S0 n (p n) := hb.1
    · rw [div_le_iff₀ hden]
      calc v3S0 n (p n)
            ≤ 2 * v3H (p n) * (v3L n - Real.log (2 * v3H (p n) * v3L n)
                + 2 * Real.log (2 * v3H (p n) * v3L n) / v3L n) := hb.2
        _ = (1 - Real.log (2 * v3H (p n) * v3L n) / v3L n
              + 2 * Real.log (2 * v3H (p n) * v3L n) / (v3L n) ^ 2) * (2 * v3H (p n) * v3L n) := by
            field_simp [show v3L n ≠ 0 by linarith]
  have hs0_tend : Tendsto (fun n => v3S0 n (p n) / (2 * v3H (p n) * v3L n)) atTop (𝓝 1) := by
    have hlo_t : Tendsto (fun n => 1 - Real.log (2 * v3H (p n) * v3L n) / v3L n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hlog_ratio_zero
    have hhi_t : Tendsto (fun n => 1 - Real.log (2 * v3H (p n) * v3L n) / v3L n
        + 2 * Real.log (2 * v3H (p n) * v3L n) / (v3L n) ^ 2) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n => 2 * (Real.log (2 * v3H (p n) * v3L n) / v3L n) / v3L n) atTop (𝓝 0) :=
        (hlog_ratio_zero.const_mul 2).div_atTop hL_top
      have h2' : Tendsto (fun n => 2 * Real.log (2 * v3H (p n) * v3L n) / (v3L n) ^ 2) atTop (𝓝 0) :=
        h2.congr (fun n => by ring)
      simpa using hlo_t.add h2'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t
      (hs0_ev.mono fun n h => h.1.le) (hs0_ev.mono fun n h => h.2)
  have hD_tend : Tendsto (fun n => v3D n (p n) / (2 * v3H (p n) * (v3L n) ^ 2)) atTop (𝓝 1) := by
    have hsq : Tendsto (fun n => (v3S0 n (p n) / (2 * v3H (p n) * v3L n)) ^ 2) atTop (𝓝 1) := by
      simpa using hs0_tend.pow 2
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hp_ev, hH_top.eventually_ge_atTop 1, hL_top.eventually_ge_atTop 2]
      with n hn ⟨hlo, hhi⟩ hH1 hL2
    have hp0 : 0 < p n := lt_of_lt_of_le (by positivity) hlo
    have hspec := v3S0_spec hn hp0 (by linarith)
    unfold v3D
    have hlog_eq : Real.log ((n : ℝ) / v3S0 n (p n)) = v3S0 n (p n) / (2 * v3H (p n)) := by
      field_simp [show v3H (p n) ≠ 0 by linarith]; linarith [hspec.2.2]
    rw [hlog_eq]
    field_simp [show v3H (p n) ≠ 0 by linarith, show v3L n ≠ 0 by linarith]
  have hJ0_tend : Tendsto (fun n => v3J0 n (p n) / v3D n (p n)) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun n => (p n / ((1 - p n) * v3q (p n))) * ((n : ℝ) / ((n : ℝ) - 1)) * (1 / 2 : ℝ))
        atTop (𝓝 (1 * 1 * (1 / 2))) := by
      have hp_zero : Tendsto p atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ hq_zero
        · filter_upwards [hp_ev, hL_top.eventually_gt_atTop 1] with n ⟨hlo, _⟩ hL1; exact le_trans (by positivity) hlo
        · filter_upwards [hp_ev] with n ⟨_, hhi⟩; exact v3q_ge_p (by linarith)
      have hpq : Tendsto (fun n => p n / ((1 - p n) * v3q (p n))) atTop (𝓝 1) := by
        have hlo_t : Tendsto (fun n => 1 / ((1 - p n) * (1 + p n))) atTop (𝓝 1) := by
          have hlim : Tendsto (fun n => (1 - p n) * (1 + p n)) atTop (𝓝 1) := by
            simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_zero).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hp_zero)
          simpa [one_div] using hlim.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
        have hhi_t : Tendsto (fun n => 1 / (1 - p n)) atTop (𝓝 1) := by
          have hlim : Tendsto (fun n => 1 - p n) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_zero
          simpa [one_div] using hlim.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
        · filter_upwards [hp_ev, hL_top.eventually_gt_atTop 1] with n ⟨hlo, hhi⟩ hL1
          have hp0 : 0 < p n := lt_of_lt_of_le (by positivity) hlo
          have hqle := v3q_le_p_add_sq hp0.le hhi
          have hq0 := v3q_pos hp0 (by linarith)
          rw [div_le_div_iff₀ (by nlinarith) (mul_pos (by linarith) hq0)]
          nlinarith
        · filter_upwards [hp_ev, hL_top.eventually_gt_atTop 1] with n ⟨hlo, hhi⟩ hL1
          have hp0 : 0 < p n := lt_of_lt_of_le (by positivity) hlo
          have hqge := v3q_ge_p (by linarith : p n < 1)
          have hq0 := v3q_pos hp0 (by linarith)
          rw [div_le_div_iff₀ (mul_pos (by linarith) hq0) (by linarith)]
          nlinarith
      have hnn1 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ => 1 / (1 - 1 / (n : ℝ))) atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          have hlim : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
          simpa [one_div] using hlim.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hn0, hn1]
      exact (hpq.mul hnn1).mul tendsto_const_nhds
    have h1' : Tendsto (fun n => (p n / ((1 - p n) * v3q (p n))) * ((n : ℝ) / ((n : ℝ) - 1)) * (1 / 2 : ℝ))
        atTop (𝓝 (1 / 2)) := by simpa using h1
    refine h1'.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hp_ev, hL_top.eventually_gt_atTop 1] with n hn ⟨hlo, hhi⟩ hL1
    have hp0 : 0 < p n := lt_of_lt_of_le (by positivity) hlo
    have hspec := v3S0_spec (by omega : 2 ≤ n) hp0 (by linarith)
    have hq0 := v3q_pos hp0 (by linarith)
    have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have h1 : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      rw [Nat.cast_div h1 (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      norm_num
    unfold v3J0 v3D
    have hlog_eq : Real.log ((n : ℝ) / v3S0 n (p n)) = v3S0 n (p n) * v3q (p n) / 2 := by
      have hH_eq : v3H (p n) = 1 / v3q (p n) := rfl
      rw [hH_eq] at hspec
      field_simp [hq0.ne'] at hspec ⊢; linarith [hspec.2.2]
    rw [hch, hlog_eq]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hs0_ne : v3S0 n (p n) ≠ 0 := hspec.1.ne'
    have h1mp : 1 - p n ≠ 0 := by linarith
    field_simp [hn0, hn1, hs0_ne, hq0.ne', h1mp]
  exact ⟨hq_zero, hH_top, hH_le, hs0_tend, hD_tend, hJ0_tend⟩

/-- Exact non-asymptotic Robbins Stirling two-sided bound on `log (n.choose j)` for `1 ≤ j` and `2 * j ≤ n`. -/
theorem log_choose_robbins_bounds {n j : ℕ} (hj : 1 ≤ j) (h2j : 2 * j ≤ n) :
    |Real.log (n.choose j : ℝ)
        - ((j : ℝ) * (Real.log ((n : ℝ) / (j : ℝ)) + 1) - Real.log (2 * Real.pi * (j : ℝ)) / 2)|
      ≤ (j : ℝ) ^ 2 / (n : ℝ) + 1 / (j : ℝ) := by
  have hnj : 1 ≤ n - j := by omega
  have hn1 : 1 ≤ n := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_fac_lo : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + Real.log (2 * Real.pi * (m : ℝ)) / 2
        ≤ Real.log (m.factorial : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hst := Stirling.le_factorial_stirling m
    have hlog := Real.log_le_log (by positivity) hst
    have hrhs : Real.log (Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m)
        = (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + Real.log (2 * Real.pi * (m : ℝ)) / 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
        Real.log_pow, Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
      ring
    linarith
  have hlog_fac_hi : ∀ m : ℕ, 1 ≤ m →
      Real.log (m.factorial : ℝ)
        ≤ (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + Real.log (2 * Real.pi * (m : ℝ)) / 2
          + 1 / (12 * (m : ℝ)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h := log_factorial_le_robbins hm
    rw [Real.log_mul (by positivity) hm_pos.ne']
    linarith
  have hch_eq : Real.log (n.choose j : ℝ)
      = Real.log (n.factorial : ℝ) - Real.log (j.factorial : ℝ) - Real.log ((n - j).factorial : ℝ) := by
    have h1 : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show j ≤ n by omega)
    have hch_pos : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 := congrArg Real.log h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hch_pos.ne' (by positivity)] at h2
    linarith
  set x := (j : ℝ) / (n : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hx_le : x ≤ 1 / 2 := by
    dsimp only [x]; rw [div_le_iff₀ hn_pos]
    have : 2 * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2j
    linarith
  have h1mx_eq : 1 - x = ((n - j : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [x]; rw [Nat.cast_sub (show j ≤ n by omega)]; field_simp [hn_pos.ne']
  have hneglog_lo : x ≤ -Real.log (1 - x) := by
    have := log_one_sub_le (by linarith : x < 1); linarith
  have hneglog_hi : -Real.log (1 - x) ≤ x + x ^ 2 := by
    have := le_log_one_sub_quad hx_nn hx_le; linarith
  have halg :
      ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (2 * Real.pi * (n : ℝ)) / 2)
      - ((j : ℝ) * Real.log (j : ℝ) - (j : ℝ) + Real.log (2 * Real.pi * (j : ℝ)) / 2)
      - (((n - j : ℕ) : ℝ) * Real.log ((n - j : ℕ) : ℝ) - ((n - j : ℕ) : ℝ)
          + Real.log (2 * Real.pi * ((n - j : ℕ) : ℝ)) / 2)
      - ((j : ℝ) * (Real.log ((n : ℝ) / (j : ℝ)) + 1) - Real.log (2 * Real.pi * (j : ℝ)) / 2)
      = -((n - j : ℕ) : ℝ) * Real.log (1 - x) - (j : ℝ) - Real.log (1 - x) / 2 := by
    have hnj_sub : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (show j ≤ n by omega)
    have hlog_div1 : Real.log ((n : ℝ) / (j : ℝ)) = Real.log (n : ℝ) - Real.log (j : ℝ) :=
      Real.log_div hn_pos.ne' hj_pos.ne'
    have hlog_1mx : Real.log (1 - x) = Real.log ((n - j : ℕ) : ℝ) - Real.log (n : ℝ) := by
      rw [h1mx_eq, Real.log_div hnj_pos.ne' hn_pos.ne']
    have hlog_2pin : Real.log (2 * Real.pi * (n : ℝ)) = Real.log (2 * Real.pi) + Real.log (n : ℝ) :=
      Real.log_mul (by positivity) hn_pos.ne'
    have hlog_2pinj : Real.log (2 * Real.pi * ((n - j : ℕ) : ℝ))
        = Real.log (2 * Real.pi) + Real.log ((n - j : ℕ) : ℝ) :=
      Real.log_mul (by positivity) hnj_pos.ne'
    rw [hlog_div1, hlog_1mx, hlog_2pin, hlog_2pinj, hnj_sub]; ring
  have hterm_lo : -((j : ℝ) ^ 2 / (n : ℝ)) ≤ -((n - j : ℕ) : ℝ) * Real.log (1 - x) - (j : ℝ) := by
    have hnj_sub : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (show j ≤ n by omega)
    have h1 : ((n - j : ℕ) : ℝ) * x ≤ ((n - j : ℕ) : ℝ) * (-Real.log (1 - x)) :=
      mul_le_mul_of_nonneg_left hneglog_lo hnj_pos.le
    have h2 : ((n - j : ℕ) : ℝ) * x - (j : ℝ) = -((j : ℝ) ^ 2 / (n : ℝ)) := by
      rw [hnj_sub]; dsimp only [x]; field_simp [hn_pos.ne']; ring
    linarith
  have hterm_hi : -((n - j : ℕ) : ℝ) * Real.log (1 - x) - (j : ℝ) ≤ 0 := by
    have hnj_sub : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (show j ≤ n by omega)
    have h1 : ((n - j : ℕ) : ℝ) * (-Real.log (1 - x)) ≤ ((n - j : ℕ) : ℝ) * (x + x ^ 2) :=
      mul_le_mul_of_nonneg_left hneglog_hi hnj_pos.le
    have h2 : ((n - j : ℕ) : ℝ) * (x + x ^ 2) - (j : ℝ) = -((j : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
      rw [hnj_sub]; dsimp only [x]; field_simp [hn_pos.ne']; ring
    have h3 : (0 : ℝ) ≤ (j : ℝ) ^ 3 / (n : ℝ) ^ 2 := by positivity
    have hneg : -((n - j : ℕ) : ℝ) * Real.log (1 - x) = ((n - j : ℕ) : ℝ) * (-Real.log (1 - x)) := by ring
    linarith only [h1, h2, h3, hneg]
  have hhalf_lo : 0 ≤ -Real.log (1 - x) / 2 := by linarith
  have hhalf_hi : -Real.log (1 - x) / 2 ≤ (j : ℝ) / (n : ℝ) := by
    have h1 : x + x ^ 2 ≤ 2 * x := by nlinarith
    have h2 : -Real.log (1 - x) / 2 ≤ x := by linarith
    exact h2
  have hj_div_n : (j : ℝ) / (n : ℝ) ≤ (j : ℝ) ^ 2 / (n : ℝ) := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  have hrob_n : 1 / (12 * (n : ℝ)) ≤ 1 / (12 * (j : ℝ)) := by
    have hjn' : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show j ≤ n by omega)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hrob_nj : 1 / (12 * ((n - j : ℕ) : ℝ)) ≤ 1 / (12 * (j : ℝ)) := by
    have hjnj' : (j : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast (show j ≤ n - j by omega)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h1j_eq : 1 / (12 * (j : ℝ)) = (1 / 12 : ℝ) * (1 / (j : ℝ)) := by ring
  have h1j_pos : (0 : ℝ) < 1 / (j : ℝ) := by positivity
  have hlo_all := hlog_fac_lo n hn1
  have hhi_all := hlog_fac_hi n hn1
  have hlo_j := hlog_fac_lo j hj
  have hhi_j := hlog_fac_hi j hj
  have hlo_nj := hlog_fac_lo (n - j) hnj
  have hhi_nj := hlog_fac_hi (n - j) hnj
  rw [abs_le, hch_eq]
  constructor
  · linarith only [hlo_all, hhi_j, hhi_nj, halg, hterm_lo, hhalf_lo, hrob_nj, h1j_eq, h1j_pos]
  · linarith only [hhi_all, hlo_j, hlo_nj, halg, hterm_hi, hhalf_hi, hj_div_n, hrob_n, h1j_eq, h1j_pos]

/-- Exact non-asymptotic Robbins Stirling two-sided bound on `log (v3Mu n p j)`. -/
theorem log_v3Mu_bounds {n j : ℕ} (hj : 1 ≤ j) (h2j : 2 * j ≤ n) {p : ℝ} (_hp0 : 0 < p) (hp1 : p < 1) :
    |Real.log (v3Mu n p j)
        - ((j : ℝ) * (Real.log ((n : ℝ) / (j : ℝ)) + 1 - v3q p * ((j : ℝ) - 1) / 2)
            - Real.log (2 * Real.pi * (j : ℝ)) / 2)|
      ≤ (j : ℝ) ^ 2 / (n : ℝ) + 1 / (j : ℝ) := by
  have h1p_pos : 0 < 1 - p := by linarith
  have hch_pos : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hmu_log : Real.log (v3Mu n p j) = Real.log (n.choose j : ℝ) - v3q p * ((j : ℝ) * ((j : ℝ) - 1) / 2) := by
    unfold v3Mu v3q
    rw [Real.log_mul hch_pos.ne' (pow_pos h1p_pos _).ne', Real.log_pow]
    have hch2 : (j.choose 2 : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have h1 : 2 ∣ j * (j - 1) := Nat.even_mul_pred_self j |>.two_dvd
      rw [Nat.cast_div h1 (by norm_num), Nat.cast_mul, Nat.cast_sub hj, Nat.cast_one]
      norm_num
    rw [hch2]; ring
  have hrew : Real.log (v3Mu n p j)
      - ((j : ℝ) * (Real.log ((n : ℝ) / (j : ℝ)) + 1 - v3q p * ((j : ℝ) - 1) / 2)
          - Real.log (2 * Real.pi * (j : ℝ)) / 2)
      = Real.log (n.choose j : ℝ)
        - ((j : ℝ) * (Real.log ((n : ℝ) / (j : ℝ)) + 1) - Real.log (2 * Real.pi * (j : ℝ)) / 2) := by
    rw [hmu_log]; ring
  rw [hrew]
  exact log_choose_robbins_bounds hj h2j

set_option maxHeartbeats 1600000 in
/-- Asymptotic location and step-ratio bounds for `a = v3ACut n p` under `V3Regime p c₀`. -/
theorem v3ACut_bounds {p : ℕ → ℝ} {c₀ : ℝ} (hreg : V3Regime p c₀) :
    ∀ᶠ n in atTop,
      let a := v3ACut n (p n)
      1 / Real.log (v3L n) ≤ v3Mu n (p n) a
      ∧ v3Mu n (p n) (a + 1) < 1 / Real.log (v3L n)
      ∧ v3S0 n (p n) + 2 * v3H (p n) - 2 * v3H (p n) / v3L n - 8 ≤ (a : ℝ)
      ∧ (a : ℝ) ≤ v3S0 n (p n) + 2 * v3H (p n) + 4
      ∧ ((n : ℝ) / v3S0 n (p n)) * v3Mu n (p n) a ≤ v3Mu n (p n) (a - 1)
      ∧ v3RProxy n (p n) (a - 1) ≤ (100 * v3S0 n (p n) / (n : ℝ)) * v3RProxy n (p n) a := by
  have hbas := v3Regime_basic_asymp hreg
  rcases hreg with ⟨hc₀, hp_ev, hH_logL⟩
  rcases hbas with ⟨hq_zero, hH_top, hH_le, hs0_tend, _, _⟩
  have hL_top : Tendsto v3L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogL_top : Tendsto (fun n => Real.log (v3L n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hL4_div_n : Tendsto (fun n : ℕ => (v3L n) ^ 4 / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp tendsto_natCast_atTop_atTop
    refine h1.congr (fun n => by dsimp only [Function.comp_def, v3L]; ring_nf)
  have hlogL2_div_L : Tendsto (fun n : ℕ => Real.log ((5 / c₀) * (v3L n) ^ 2) / v3L n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ => (Real.log (5 / c₀) + 2 * Real.log x) / x) atTop (𝓝 0) := by
      have hc : Tendsto (fun x : ℝ => Real.log (5 / c₀) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hl : Tendsto (fun x : ℝ => 2 * (Real.log x / x)) atTop (𝓝 0) := by
        simpa using h1.const_mul 2
      simpa [add_div, mul_div_assoc] using hc.add hl
    refine (h2.comp hL_top).congr' ?_
    filter_upwards [hL_top.eventually_gt_atTop 1] with n hL1
    dsimp only [Function.comp_def]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
  filter_upwards [eventually_ge_atTop 1000, hp_ev, hH_top.eventually_ge_atTop 1000,
    hH_le, hL_top.eventually_ge_atTop 1000, hlogL_top.eventually_ge_atTop 5,
    hH_logL.eventually_ge_atTop 100,
    hs0_tend.eventually (Ioo_mem_nhds (by norm_num : (9 / 10 : ℝ) < 1) (by norm_num : (1 : ℝ) < 11 / 10)),
    hL4_div_n.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < c₀ ^ 2 / 10000)),
    hlogL2_div_L.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < c₀ / 100))]
    with n hn ⟨hp_lo, hp_hi⟩ hH1000 hHle hL1000 hlogL5 hH_ll hs0_ioo hL4n hlog5c
  intro a
  have hp0 : 0 < p n := lt_of_lt_of_le (by positivity) hp_lo
  have hp1 : p n < 1 := by linarith
  have hq0 : 0 < v3q (p n) := v3q_pos hp0 hp1
  have hH_pos : 0 < v3H (p n) := v3H_pos hp0 hp1
  have hqH : v3q (p n) * v3H (p n) = 1 := by unfold v3H; field_simp [hq0.ne']
  have hspec := v3S0_spec (by omega : 2 ≤ n) hp0 hp1
  set s₀ := v3S0 n (p n)
  set H := v3H (p n)
  set q := v3q (p n)
  set L := v3L n
  have hs0_lo : (9 / 10 : ℝ) * (2 * H * L) < s₀ := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * H * L)).mp hs0_ioo.1; linarith
  have hs0_hi : s₀ < (11 / 10 : ℝ) * (2 * H * L) := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * H * L)).mp hs0_ioo.2; linarith
  have hs0_le_L2 : s₀ ≤ (5 / c₀) * L ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hHle (by linarith : (0 : ℝ) ≤ 2 * L)
    have hnn : 0 ≤ L ^ 2 / c₀ := by positivity
    linarith [hs0_hi, hmul,
      show (2 / c₀) * L * (2 * L) = 4 * (L ^ 2 / c₀) by ring,
      show H * (2 * L) = 2 * H * L by ring,
      show (5 / c₀) * L ^ 2 = 5 * (L ^ 2 / c₀) by ring]
  have hq_s0 : q * s₀ = 2 * Real.log ((n : ℝ) / s₀) := by
    have := hspec.2.2
    have : q * s₀ = q * (2 * H * Real.log ((n : ℝ) / s₀)) := by rw [← this]
    rw [this]; linear_combination 2 * Real.log ((n : ℝ) / s₀) * hqH
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL2_div_n : (s₀ + 2 * H + 10) ^ 2 / (n : ℝ) ≤ 1 / 10 := by
    have h1 : s₀ + 2 * H + 10 ≤ (10 / c₀) * L ^ 2 := by
      have : L ≤ L ^ 2 := by nlinarith
      have h10 : 10 ≤ (1 / c₀) * L ^ 2 := by
        have hcL : c₀ ≤ L := by
          have := hp_lo.trans hp_hi; rw [div_le_iff₀ (by linarith)] at this; linarith
        rw [one_div_mul_eq_div, le_div_iff₀ hc₀]; nlinarith
      have hH_L2 : 2 * H ≤ (4 / c₀) * L ^ 2 := by
        have hL_le : L ≤ L ^ 2 := by nlinarith
        have h1' : (2 / c₀) * L ≤ (2 / c₀) * L ^ 2 := mul_le_mul_of_nonneg_left hL_le (by positivity)
        linarith [show (4 / c₀) * L ^ 2 = 2 * ((2 / c₀) * L ^ 2) by ring]
      linarith [show (5 / c₀) * L ^ 2 + (4 / c₀) * L ^ 2 + (1 / c₀) * L ^ 2 = (10 / c₀) * L ^ 2 by ring]
    have h2 : (s₀ + 2 * H + 10) ^ 2 ≤ (100 / c₀ ^ 2) * L ^ 4 := by
      have : (10 / c₀ * L ^ 2) ^ 2 = (100 / c₀ ^ 2) * L ^ 4 := by ring
      nlinarith [sq_nonneg (s₀ + 2 * H + 10)]
    have h3 : L ^ 4 < (c₀ ^ 2 / 10000) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hL4n
    rw [div_le_iff₀ hn_pos]
    have h4 : (100 / c₀ ^ 2) * (c₀ ^ 2 / 10000) = 1 / 100 := by field_simp [hc₀.ne']; norm_num
    nlinarith [mul_le_mul_of_nonneg_left h3.le (show (0 : ℝ) ≤ 100 / c₀ ^ 2 by positivity)]
  have hmu_step : ∀ j : ℕ, j < n →
      v3Mu n (p n) (j + 1) / v3Mu n (p n) j = (((n - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) * Real.exp (-q * (j : ℝ)) := by
    intro j hjn
    unfold v3Mu
    have h1p : 0 < 1 - p n := by linarith
    have hch_pos : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hch_step : ((n.choose (j + 1) : ℝ)) * ((j + 1 : ℕ) : ℝ) = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    have hpow_step : (1 - p n) ^ ((j + 1).choose 2) = (1 - p n) ^ (j.choose 2) * (1 - p n) ^ j := by
      rw [← pow_add, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hexp_eq : Real.exp (-q * (j : ℝ)) = (1 - p n) ^ j := by
      dsimp only [q]; unfold v3q; rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1p]
    rw [hpow_step, hexp_eq]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hch_pos.ne', (pow_pos h1p _).ne', hj1]
    linarith [hch_step]
  set j_lo := Nat.floor (s₀ + 2 * H - 2 * H / L - 7)
  set j_hi := Nat.ceil (s₀ + 2 * H + 3)
  have hj_lo_ge : s₀ + 2 * H - 2 * H / L - 8 ≤ (j_lo : ℝ) := by
    have := Nat.lt_floor_add_one (s₀ + 2 * H - 2 * H / L - 7); linarith
  have hj_lo_le : (j_lo : ℝ) ≤ s₀ + 2 * H - 2 * H / L - 7 := Nat.floor_le (by
    have : 2 * H / L ≤ 2 * H := by rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith)
  have hj_hi_ge : s₀ + 2 * H + 3 ≤ (j_hi : ℝ) := Nat.le_ceil _
  have hj_hi_le : (j_hi : ℝ) ≤ s₀ + 2 * H + 4 := by
    have hpos : (0 : ℝ) ≤ s₀ + 2 * H + 3 := by linarith [hspec.1, hH_pos]
    have := Nat.ceil_lt_add_one hpos; linarith
  have h2j_hi : 2 * j_hi ≤ n := by
    have h1 : (s₀ + 2 * H + 10) ^ 2 ≤ (n : ℝ) / 10 := by
      have := (div_le_iff₀ hn_pos).mp hL2_div_n; linarith
    have h2 : (j_hi : ℝ) ≤ s₀ + 2 * H + 10 := by linarith
    have h3 : (1000 : ℝ) ≤ s₀ + 2 * H + 10 := by nlinarith
    have h4 : 2 * (j_hi : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h4
  have hj_lo_ge_s0 : s₀ ≤ (j_lo : ℝ) := by
    have : 2 * H / L ≤ H := by rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  have hj_lo_pos : 1 ≤ j_lo := by
    have : (1 : ℝ) ≤ (j_lo : ℝ) := by nlinarith
    exact_mod_cast this
  have h2j_lo : 2 * j_lo ≤ n := by
    have h2HL_nn : 0 ≤ 2 * H / L := by positivity
    have : (j_lo : ℝ) ≤ (j_hi : ℝ) := by linarith only [hj_lo_le, hj_hi_ge, h2HL_nn]
    have : j_lo ≤ j_hi := by exact_mod_cast this
    omega
  have hlog_eval : ∀ j : ℕ, 1 ≤ j → 2 * j ≤ n → s₀ ≤ (j : ℝ) → (j : ℝ) ≤ s₀ + 2 * H + 5 →
      |Real.log (v3Mu n (p n) j)
        - ((j : ℝ) * (1 - q * ((j : ℝ) - s₀) / 2 + q / 2 - Real.log ((j : ℝ) / s₀))
            - Real.log (2 * Real.pi * (j : ℝ)) / 2)| ≤ 1 := by
    intro j hj1 h2j hge hle
    have hb := log_v3Mu_bounds hj1 h2j hp0 hp1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nj : Real.log ((n : ℝ) / (j : ℝ)) = q * s₀ / 2 - Real.log ((j : ℝ) / s₀) := by
      rw [Real.log_div hn_pos.ne' hj_pos.ne', Real.log_div hj_pos.ne' hspec.1.ne']
      have h1 : Real.log ((n : ℝ) / s₀) = Real.log (n : ℝ) - Real.log s₀ := Real.log_div hn_pos.ne' hspec.1.ne'
      linarith
    have hident : (j : ℝ) * (Real.log ((n : ℝ) / (j : ℝ)) + 1 - q * ((j : ℝ) - 1) / 2)
        = (j : ℝ) * (1 - q * ((j : ℝ) - s₀) / 2 + q / 2 - Real.log ((j : ℝ) / s₀)) := by
      rw [hlog_nj]; ring
    rw [hident] at hb
    have hj2_n : (j : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 10 := by
      have : (j : ℝ) ^ 2 ≤ (s₀ + 2 * H + 10) ^ 2 := by nlinarith
      exact (div_le_div_of_nonneg_right this hn_pos.le).trans hL2_div_n
    have h1j : 1 / (j : ℝ) ≤ 1 / 10 := by
      rw [div_le_iff₀ hj_pos]; nlinarith only [hge, hs0_lo, hH1000, hL1000]
    linarith only [hb, hj2_n, h1j]
  have hj_hi_pos : 1 ≤ j_hi := by
    have : (1 : ℝ) ≤ (j_hi : ℝ) := by linarith only [hj_hi_ge, hspec.1, hH_pos]
    exact_mod_cast this
  have hmu_hi_lt : v3Mu n (p n) j_hi < 1 / Real.log L := by
    have hev := hlog_eval j_hi hj_hi_pos h2j_hi (by linarith only [hj_hi_ge, hH_pos]) (by linarith only [hj_hi_le])
    have ht : 2 * H + 3 ≤ (j_hi : ℝ) - s₀ := by linarith
    have hqt : 1 + 3 * q / 2 ≤ q * ((j_hi : ℝ) - s₀) / 2 := by
      have := mul_le_mul_of_nonneg_left ht hq0.le
      have : q * (2 * H + 3) / 2 = 1 + 3 * q / 2 := by linear_combination hqH
      linarith
    have hlog_ge : 0 ≤ Real.log ((j_hi : ℝ) / s₀) :=
      Real.log_nonneg ((one_le_div hspec.1).mpr (by linarith))
    have hlog_2pi : 0 ≤ Real.log (2 * Real.pi * (j_hi : ℝ)) :=
      Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    have hq_jhi : L ≤ q * (j_hi : ℝ) := by
      have h1 : (9 / 10 : ℝ) * (2 * H * L) < (j_hi : ℝ) := by linarith only [hs0_lo, hj_hi_ge, hH_pos]
      have h2 := mul_le_mul_of_nonneg_left h1.le hq0.le
      have h3 : q * ((9 / 10 : ℝ) * (2 * H * L)) = (9 / 5 : ℝ) * L := by linear_combination (9 / 5 : ℝ) * L * hqH
      linarith only [h2, h3, hL1000]
    have hneg : Real.log (v3Mu n (p n) j_hi) ≤ -L / 2 := by
      have hbr : 1 - q * ((j_hi : ℝ) - s₀) / 2 + q / 2 - Real.log ((j_hi : ℝ) / s₀) ≤ -q := by linarith only [hqt, hlog_ge]
      have hmul := mul_le_mul_of_nonneg_left hbr (show (0 : ℝ) ≤ (j_hi : ℝ) by positivity)
      have hmain := (abs_le.mp hev).2
      have hnegq : (j_hi : ℝ) * (-q) = -(q * (j_hi : ℝ)) := by ring
      linarith only [hmain, hmul, hnegq, hq_jhi, hlog_2pi, hL1000]
    have hlog_inv : -L / 2 < Real.log (1 / Real.log L) := by
      rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub]
      have hll : Real.log (Real.log L) ≤ Real.log L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hl : Real.log L ≤ L / 4 := by
        have h8sub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L / 8 by linarith only [hL1000])
        have h8eq : Real.log L = Real.log (L / 8) + Real.log 8 := by
          rw [← Real.log_mul (by linarith only [hL1000]) (by norm_num)]; congr 1; ring
        have h8 : Real.log 8 ≤ 3 := by
          have h2 : Real.log 2 < 1 := by
            rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
          have : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
          linarith only [h2, this]
        linarith only [h8sub, h8eq, h8, hL1000]
      linarith
    have hmu_pos : 0 < v3Mu n (p n) j_hi := by
      unfold v3Mu; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos (by linarith) _)
    exact (Real.log_lt_log_iff hmu_pos (by positivity)).mp (lt_of_le_of_lt hneg hlog_inv)
  have hdec_hi : ∀ j : ℕ, j_hi ≤ j → j ≤ n → v3Mu n (p n) j < 1 / Real.log L := by
    intro j hj_ge hj_le
    induction j with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hj_ge with h | hlt
      · rw [← h]; exact hmu_hi_lt
      · have hm_ge : j_hi ≤ m := by omega
        have hstep := hmu_step m (by omega)
        have hm_pos : 0 < v3Mu n (p n) m := by
          unfold v3Mu; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos (by linarith) _)
        have hrat_lt1 : (((n - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-q * (m : ℝ)) < 1 := by
          have h1 : ((n - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) / s₀ := by
            have : s₀ ≤ ((m + 1 : ℕ) : ℝ) := by
              have : (j_hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
              push_cast; linarith
            calc ((n - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) / ((m + 1 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le n m) (by positivity)
              _ ≤ (n : ℝ) / s₀ := div_le_div_of_nonneg_left hn_pos.le hspec.1 this
          have h2 : Real.exp (-q * (m : ℝ)) < s₀ / (n : ℝ) := by
            rw [← Real.log_lt_log_iff (Real.exp_pos _) (div_pos hspec.1 hn_pos), Real.log_exp]
            have hlog_inv : Real.log (s₀ / (n : ℝ)) = -Real.log ((n : ℝ) / s₀) := by
              rw [Real.log_div hspec.1.ne' hn_pos.ne', Real.log_div hn_pos.ne' hspec.1.ne']; ring
            rw [hlog_inv]
            have hm_ge_s0 : s₀ ≤ (m : ℝ) := by
              have hjm : (j_hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
              linarith only [hjm, hj_hi_ge, hH_pos]
            have : q * s₀ ≤ q * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge_s0 hq0.le
            have hlog_pos : 0 < Real.log ((n : ℝ) / s₀) := by
              have : 0 < q * s₀ := mul_pos hq0 hspec.1; linarith
            linarith
          calc (((n - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * Real.exp (-q * (m : ℝ))
                < ((n : ℝ) / s₀) * (s₀ / (n : ℝ)) := by
                  have hlt' := mul_lt_mul_of_pos_left h2 (div_pos hn_pos hspec.1)
                  have hle' := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-q * (m : ℝ))).le
                  linarith
            _ = 1 := by field_simp [hn_pos.ne', hspec.1.ne']
        have hlt_m : v3Mu n (p n) (m + 1) < v3Mu n (p n) m :=
          (div_lt_one hm_pos).mp (hstep.trans_lt hrat_lt1)
        exact hlt_m.trans (ih hm_ge (by omega))
  have hmu_lo_ge : 1 / Real.log L ≤ v3Mu n (p n) j_lo := by
    have h2HL_nn0 : 0 ≤ 2 * H / L := by positivity
    have hev := hlog_eval j_lo hj_lo_pos h2j_lo hj_lo_ge_s0 (by linarith only [hj_lo_le, h2HL_nn0])
    have ht_le : (j_lo : ℝ) - s₀ ≤ 2 * H - 2 * H / L - 7 := by linarith
    have hqt_le : q * ((j_lo : ℝ) - s₀) / 2 ≤ 1 - 1 / L - 7 * q / 2 := by
      have h1 := mul_le_mul_of_nonneg_left ht_le hq0.le
      have h2 : q * (2 * H - 2 * H / L - 7) / 2 = 1 - 1 / L - 7 * q / 2 := by
        field_simp [show L ≠ 0 by linarith]; linear_combination 2 * (L - 1) * hqH
      linarith
    have hlog_ub : Real.log ((j_lo : ℝ) / s₀) ≤ ((j_lo : ℝ) - s₀) / s₀ := by
      have := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr (show 0 < j_lo by omega)) hspec.1)
      have hrew : (j_lo : ℝ) / s₀ - 1 = ((j_lo : ℝ) - s₀) / s₀ := by field_simp [hspec.1.ne']
      linarith
    have hexact_s0 : s₀ = 2 * H * (L - Real.log s₀) := by
      have := hspec.2.2; rw [Real.log_div hn_pos.ne' hspec.1.ne'] at this; exact this
    have hdiff_s0 : (2 * H) / s₀ - 1 / L = (2 * H * Real.log s₀) / (s₀ * L) := by
      field_simp [hspec.1.ne', show L ≠ 0 by linarith]; linarith [hexact_s0]
    have hlogs0_le : Real.log s₀ ≤ (c₀ / 100) * L := by
      have h1 : Real.log s₀ ≤ Real.log ((5 / c₀) * L ^ 2) := Real.log_le_log hspec.1 hs0_le_L2
      have h2 : Real.log ((5 / c₀) * L ^ 2) < (c₀ / 100) * L := (div_lt_iff₀ (by linarith)).mp hlog5c
      linarith
    have hjlo_ratio : (j_lo : ℝ) / s₀ ≤ 2 := by
      rw [div_le_iff₀ hspec.1]; nlinarith only [hj_lo_le, hs0_lo, hH1000, hL1000, h2HL_nn0]
    have h2H_L_logs0 : (j_lo : ℝ) * (((j_lo : ℝ) - s₀) / s₀ - 1 / L) ≤ L := by
      have h1 : ((j_lo : ℝ) - s₀) / s₀ - 1 / L ≤ (2 * H) / s₀ - 1 / L := by
        have : (j_lo : ℝ) - s₀ ≤ 2 * H := by
          have : 0 ≤ 2 * H / L := by positivity
          linarith
        linarith [div_le_div_of_nonneg_right this hspec.1.le]
      rw [hdiff_s0] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (j_lo : ℝ) by positivity)
      have hrew : (j_lo : ℝ) * ((2 * H * Real.log s₀) / (s₀ * L)) = ((j_lo : ℝ) / s₀) * (2 * H / L) * Real.log s₀ := by ring
      have h2HL : 2 * H / L ≤ 4 / c₀ := by
        rw [div_le_iff₀ (by linarith only [hL1000])]
        linarith only [hHle, show (4 / c₀) * L = 2 * ((2 / c₀) * L) by ring]
      have hlogs0_nn : 0 ≤ Real.log s₀ := Real.log_nonneg (by nlinarith only [hs0_lo, hH1000, hL1000])
      have hprod1 : ((j_lo : ℝ) / s₀) * (2 * H / L) ≤ 8 / c₀ :=
        (mul_le_mul hjlo_ratio h2HL (by positivity) (by norm_num)).trans_eq (by ring)
      have hprod2 : ((j_lo : ℝ) / s₀) * (2 * H / L) * Real.log s₀ ≤ (8 / c₀) * ((c₀ / 100) * L) :=
        mul_le_mul hprod1 hlogs0_le hlogs0_nn (by positivity)
      have h8c : (8 / c₀) * ((c₀ / 100) * L) = (2 / 25 : ℝ) * L := by field_simp [hc₀.ne']; ring
      linarith only [hmul, hrew, hprod2, h8c, hL1000]
    have hqjlo : 4 * q * (j_lo : ℝ) ≥ 7 * L := by
      have h1 : (9 / 10 : ℝ) * (2 * H * L) ≤ (j_lo : ℝ) := by linarith only [hs0_lo, hj_lo_ge_s0]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * q by positivity)
      have h3 : 4 * q * ((9 / 10 : ℝ) * (2 * H * L)) = (36 / 5 : ℝ) * L := by linear_combination (36 / 5 : ℝ) * L * hqH
      linarith only [h2, h3, hL1000]
    have hlog2pi_jlo : Real.log (2 * Real.pi * (j_lo : ℝ)) ≤ L := by
      have h1 : 2 * Real.pi * (j_lo : ℝ) ≤ (n : ℝ) := by
        have h2HL_nn : 0 ≤ 2 * H / L := by positivity
        have h2 : (j_lo : ℝ) ≤ (j_hi : ℝ) := by linarith only [hj_lo_le, hj_hi_ge, h2HL_nn]
        have h3 : (s₀ + 2 * H + 10) ^ 2 ≤ (n : ℝ) / 10 := by
          have := (div_le_iff₀ hn_pos).mp hL2_div_n; linarith only [this]
        have h4 : (1000 : ℝ) ≤ s₀ + 2 * H + 10 := by linarith only [hspec.1, hH1000]
        have hj_nn : (0 : ℝ) ≤ (j_lo : ℝ) := Nat.cast_nonneg _
        nlinarith only [h2, h3, h4, hj_hi_le, hj_nn, Real.pi_lt_four]
      exact Real.log_le_log (by positivity) h1
    have hlog_pos : 0 < Real.log (v3Mu n (p n) j_lo) := by
      have hmain := (abs_le.mp hev).1
      have hbr : (j_lo : ℝ) * (1 - q * ((j_lo : ℝ) - s₀) / 2 + q / 2 - Real.log ((j_lo : ℝ) / s₀))
          ≥ 4 * q * (j_lo : ℝ) - (j_lo : ℝ) * (((j_lo : ℝ) - s₀) / s₀ - 1 / L) := by
        have hsub : 4 * q - (((j_lo : ℝ) - s₀) / s₀ - 1 / L)
            ≤ 1 - q * ((j_lo : ℝ) - s₀) / 2 + q / 2 - Real.log ((j_lo : ℝ) / s₀) := by
          linarith only [hqt_le, hlog_ub]
        have hm := mul_le_mul_of_nonneg_left hsub (show (0 : ℝ) ≤ (j_lo : ℝ) by positivity)
        have hdist : (j_lo : ℝ) * (4 * q - (((j_lo : ℝ) - s₀) / s₀ - 1 / L))
            = 4 * q * (j_lo : ℝ) - (j_lo : ℝ) * (((j_lo : ℝ) - s₀) / s₀ - 1 / L) := by ring
        linarith only [hm, hdist]
      linarith only [hmain, hbr, hqjlo, h2H_L_logs0, hlog2pi_jlo, hL1000]
    have hmu_gt1 : 1 < v3Mu n (p n) j_lo := by
      have hmu_pos : 0 < v3Mu n (p n) j_lo := by
        unfold v3Mu; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos (by linarith) _)
      exact (Real.log_pos_iff hmu_pos.le).mp hlog_pos
    have hinv_le1 : 1 / Real.log L ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  set S := (Finset.range (n + 1)).filter (fun j => 1 / Real.log L ≤ v3Mu n (p n) j)
  have hjlo_mem : j_lo ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmu_lo_ge⟩
  have hSne : S.Nonempty := ⟨j_lo, hjlo_mem⟩
  have ha_mem : a ∈ S := by
    obtain ⟨b, hb, heq⟩ := Finset.exists_mem_eq_sup S hSne id
    change S.sup id ∈ S; rw [heq]; exact hb
  have ha_ge_jlo : j_lo ≤ a := Finset.le_sup (f := id) hjlo_mem
  have ha_lt_jhi : a < j_hi := by
    by_contra hge; push Not at hge
    have ha_le_n : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1)
    have hlt := hdec_hi a hge ha_le_n
    have hge' := (Finset.mem_filter.mp ha_mem).2
    linarith
  have ha_mu_ge : 1 / Real.log L ≤ v3Mu n (p n) a := (Finset.mem_filter.mp ha_mem).2
  have ha1_mu_lt : v3Mu n (p n) (a + 1) < 1 / Real.log L := by
    by_contra hge; push Not at hge
    have ha1_le_n : a + 1 ≤ n := by omega
    have hmem : a + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
    have := Finset.le_sup (f := id) hmem
    change a + 1 ≤ a at this; omega
  have ha_lo : s₀ + 2 * H - 2 * H / L - 8 ≤ (a : ℝ) := by
    have : (j_lo : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge_jlo
    linarith
  have ha_hi : (a : ℝ) ≤ s₀ + 2 * H + 4 := by
    have : (a : ℝ) ≤ (j_hi : ℝ) := by exact_mod_cast ha_lt_jhi.le
    linarith
  have hj_lo_ge2 : 2 ≤ j_lo := by
    have : (2 : ℝ) ≤ (j_lo : ℝ) := by nlinarith only [hj_lo_ge_s0, hs0_lo, hH1000, hL1000]
    exact_mod_cast this
  have ha_ge2 : 2 ≤ a := by omega
  have ha_sub_step : ((n : ℝ) / s₀) * v3Mu n (p n) a ≤ v3Mu n (p n) (a - 1) := by
    have hst := hmu_step (a - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at hst
    have hmu_a1_pos : 0 < v3Mu n (p n) (a - 1) := by
      unfold v3Mu; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos (by linarith) _)
    have hmu_a_eq : v3Mu n (p n) a = v3Mu n (p n) (a - 1)
        * ((((n - (a - 1) : ℕ) : ℝ) / (a : ℝ)) * Real.exp (-q * ((a - 1 : ℕ) : ℝ))) := by
      have := (div_eq_iff hmu_a1_pos.ne').mp hst; linarith
    have hrat_le : (((n - (a - 1) : ℕ) : ℝ) / (a : ℝ)) * Real.exp (-q * ((a - 1 : ℕ) : ℝ)) ≤ s₀ / (n : ℝ) := by
      have h1 : ((n - (a - 1) : ℕ) : ℝ) / (a : ℝ) ≤ (n : ℝ) / s₀ := by
        have has0 : s₀ ≤ (a : ℝ) := by
          have hja : (j_lo : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge_jlo
          linarith only [hj_lo_ge_s0, hja]
        calc ((n - (a - 1) : ℕ) : ℝ) / (a : ℝ) ≤ (n : ℝ) / (a : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le n (a - 1)) (by positivity)
          _ ≤ (n : ℝ) / s₀ := div_le_div_of_nonneg_left hn_pos.le hspec.1 has0
      have h2 : Real.exp (-q * ((a - 1 : ℕ) : ℝ)) ≤ (s₀ / (n : ℝ)) ^ 2 := by
        rw [← Real.log_le_log_iff (Real.exp_pos _) (pow_pos (div_pos hspec.1 hn_pos) 2), Real.log_exp, Real.log_pow]
        push_cast
        have hlog_inv : Real.log (s₀ / (n : ℝ)) = -Real.log ((n : ℝ) / s₀) := by
          rw [Real.log_div hspec.1.ne' hn_pos.ne', Real.log_div hn_pos.ne' hspec.1.ne']; ring
        rw [hlog_inv]
        have ha1_ge_s0 : s₀ ≤ ((a - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
          have h2HL_H : 2 * H / L ≤ H := by
            rw [div_le_iff₀ (by linarith only [hL1000])]; nlinarith only [hH1000, hL1000]
          linarith only [ha_lo, h2HL_H, hH1000]
        have := mul_le_mul_of_nonneg_left ha1_ge_s0 hq0.le
        linarith
      calc (((n - (a - 1) : ℕ) : ℝ) / (a : ℝ)) * Real.exp (-q * ((a - 1 : ℕ) : ℝ))
            ≤ ((n : ℝ) / s₀) * (s₀ / (n : ℝ)) ^ 2 :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (div_nonneg hn_pos.le hspec.1.le)
        _ = s₀ / (n : ℝ) := by field_simp [hn_pos.ne', hspec.1.ne']
    have hmul := mul_le_mul_of_nonneg_left hrat_le hmu_a1_pos.le
    rw [← hmu_a_eq] at hmul
    have := mul_le_mul_of_nonneg_left hmul (div_nonneg hn_pos.le hspec.1.le)
    have hcancel : (n : ℝ) / s₀ * (v3Mu n (p n) (a - 1) * (s₀ / (n : ℝ))) = v3Mu n (p n) (a - 1) := by
      field_simp [hn_pos.ne', hspec.1.ne']
    linarith
  have hR_step : v3RProxy n (p n) (a - 1) ≤ (100 * s₀ / (n : ℝ)) * v3RProxy n (p n) a := by
    unfold v3RProxy
    have hmu_a_pos : 0 < v3Mu n (p n) a := lt_of_lt_of_le (div_pos one_pos (by linarith only [hlogL5])) ha_mu_ge
    have hmu_a1_pos : 0 < v3Mu n (p n) (a - 1) :=
      lt_of_lt_of_le (mul_pos (div_pos hn_pos hspec.1) hmu_a_pos) ha_sub_step
    have hT_ratio : v3TProxy n (p n) (a - 1) ≤ 10 * v3TProxy n (p n) a := by
      unfold v3TProxy
      rw [show 10 * ((n : ℝ) / (s₀ * Real.sqrt (2 * Real.pi * H))
          * Real.exp (-((a : ℝ) - s₀) ^ 2 / 2 * (1 / H + 1 / s₀)))
        = (n : ℝ) / (s₀ * Real.sqrt (2 * Real.pi * H))
          * (10 * Real.exp (-((a : ℝ) - s₀) ^ 2 / 2 * (1 / H + 1 / s₀))) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hn_pos.le (mul_nonneg hspec.1.le (Real.sqrt_nonneg _)))
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 10), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
      have hdiff : -((a : ℝ) - 1 - s₀) ^ 2 / 2 * (1 / H + 1 / s₀)
          - (-((a : ℝ) - s₀) ^ 2 / 2 * (1 / H + 1 / s₀))
          = ((a : ℝ) - s₀ - 1 / 2) * (1 / H + 1 / s₀) := by ring
      have h1 : (a : ℝ) - s₀ - 1 / 2 ≤ 2 * H + 4 := by linarith only [ha_hi]
      have h2 : 1 / H + 1 / s₀ ≤ (1 + 1 / 100) / H := by
        have hs0_100 : 100 * H ≤ s₀ := by nlinarith only [hs0_lo, hH1000, hL1000]
        have hinv : 1 / s₀ ≤ 1 / (100 * H) := one_div_le_one_div_of_le (by linarith only [hH_pos]) hs0_100
        linarith only [hinv, show 1 / H + 1 / (100 * H) = (1 + 1 / 100) / H by ring]
      have h3 : ((a : ℝ) - s₀ - 1 / 2) * (1 / H + 1 / s₀) ≤ (2 * H + 4) * ((1 + 1 / 100) / H) :=
        mul_le_mul h1 h2 (add_nonneg (one_div_nonneg.mpr hH_pos.le) (one_div_nonneg.mpr hspec.1.le))
          (by linarith only [hH_pos])
      have h4 : (2 * H + 4) * ((1 + 1 / 100) / H) ≤ 21 / 10 := by
        rw [show (2 * H + 4) * ((1 + 1 / 100) / H) = (2 + 4 / H) * (1 + 1 / 100) by field_simp [hH_pos.ne']]
        have h4H : 4 / H ≤ 4 / 1000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hH1000
        linarith only [h4H]
      have hlog10 : (21 / 10 : ℝ) ≤ Real.log 10 := by
        have hexp : Real.exp (21 / 10 : ℝ) ≤ 10 := by
          have he3 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
          have he01 : Real.exp (1 / 10 : ℝ) ≤ 111 / 100 := by
            have := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1)
            linarith only [this]
          have hsq : Real.exp 1 * Real.exp 1 ≤ (272 / 100 : ℝ) * (272 / 100) :=
            mul_le_mul he3 he3 (Real.exp_pos 1).le (by norm_num)
          have hcube : Real.exp 1 * Real.exp 1 * Real.exp (1 / 10 : ℝ) ≤ (272 / 100 : ℝ) * (272 / 100) * (111 / 100) :=
            mul_le_mul hsq he01 (Real.exp_pos _).le (by norm_num)
          have ha' : Real.exp (21 / 10 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 10 : ℝ) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
          linarith only [ha', hcube]
        calc (21 / 10 : ℝ) = Real.log (Real.exp (21 / 10 : ℝ)) := (Real.log_exp _).symm
          _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos _) hexp
      linarith only [hdiff, h3, h4, hlog10]
    have hT_nn : 0 ≤ v3TProxy n (p n) (a - 1) := by
      unfold v3TProxy
      exact mul_nonneg (div_nonneg hn_pos.le (mul_nonneg hspec.1.le (Real.sqrt_nonneg _))) (Real.exp_pos _).le
    have hT_sq : (v3TProxy n (p n) (a - 1)) ^ 2 ≤ 100 * (v3TProxy n (p n) a) ^ 2 := by
      have hpow := pow_le_pow_left₀ hT_nn hT_ratio 2
      linarith only [hpow, show (10 * v3TProxy n (p n) a) ^ 2 = 100 * (v3TProxy n (p n) a) ^ 2 by ring]
    calc (v3TProxy n (p n) (a - 1)) ^ 2 / v3Mu n (p n) (a - 1)
          ≤ (100 * (v3TProxy n (p n) a) ^ 2) / (((n : ℝ) / s₀) * v3Mu n (p n) a) :=
            div_le_div₀ (mul_nonneg (by norm_num) (sq_nonneg _)) hT_sq (mul_pos (div_pos hn_pos hspec.1) hmu_a_pos) ha_sub_step
      _ = (100 * s₀ / (n : ℝ)) * ((v3TProxy n (p n) a) ^ 2 / v3Mu n (p n) a) := by
            field_simp [hn_pos.ne', hspec.1.ne', hmu_a_pos.ne']
  exact ⟨ha_mu_ge, ha1_mu_lt, ha_lo, ha_hi, ha_sub_step, hR_step⟩

/-! ### Part 7B: Exact Tilted Stein Identities and Discrete Gaussian Sum -/

/-- Exact 3-line Stein identity for the mean of `tiltedPMF A₀ ν q`:
`finMean A₀ (tiltedPMF A₀ ν q) = ν * ∑_{j < A₀} tiltedPMF A₀ ν q j * exp (-q * j)`. -/
theorem tiltedPMF_stein_mean_eq {A₀ : ℕ} (_hA : 1 ≤ A₀) {ν : ℝ} (hν : 0 < ν) (q : ℝ) :
    finMean A₀ (tiltedPMF A₀ ν q)
      = ν * ∑ j ∈ Finset.range A₀, tiltedPMF A₀ ν q j * Real.exp (-q * (j : ℝ)) := by
  have hstep : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * tiltedWeight ν q (j + 1)
      = ν * tiltedWeight ν q j * Real.exp (-q * (j : ℝ)) := by
    intro j
    unfold tiltedWeight
    have hch : ((j + 1).choose 2 : ℝ) = (j.choose 2 : ℝ) + (j : ℝ) := by
      exact_mod_cast (show (j + 1).choose 2 = j.choose 2 + j by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm])
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, hch]
    have hexp : Real.exp (-q * ((j.choose 2 : ℝ) + (j : ℝ)))
        = Real.exp (-q * (j.choose 2 : ℝ)) * Real.exp (-q * (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hj1, hfac]
  unfold finMean
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < A₀ := Finset.mem_range.mp hj
  unfold tiltedPMF
  simp only [show j + 1 ≤ A₀ by omega, show j ≤ A₀ by omega, ↓reduceIte]
  rw [mul_div_assoc', hstep j]
  ring

/-- Exact Stein identity for `∑ j * (j - s) * π(j)`. -/
theorem tiltedPMF_stein_second_eq {A₀ : ℕ} (_hA : 1 ≤ A₀) {ν : ℝ} (hν : 0 < ν) (q s : ℝ) :
    ∑ j ∈ Finset.range (A₀ + 1), (j : ℝ) * ((j : ℝ) - s) * tiltedPMF A₀ ν q j
      = ν * ∑ j ∈ Finset.range A₀, ((j : ℝ) + 1 - s) * Real.exp (-q * (j : ℝ)) * tiltedPMF A₀ ν q j := by
  have hstep : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * tiltedWeight ν q (j + 1)
      = ν * tiltedWeight ν q j * Real.exp (-q * (j : ℝ)) := by
    intro j; unfold tiltedWeight
    have hch : ((j + 1).choose 2 : ℝ) = (j.choose 2 : ℝ) + (j : ℝ) := by
      exact_mod_cast (show (j + 1).choose 2 = j.choose 2 + j by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm])
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, hch]
    have hexp : Real.exp (-q * ((j.choose 2 : ℝ) + (j : ℝ)))
        = Real.exp (-q * (j.choose 2 : ℝ)) * Real.exp (-q * (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hj1, hfac]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < A₀ := Finset.mem_range.mp hj
  unfold tiltedPMF
  simp only [show j + 1 ≤ A₀ by omega, show j ≤ A₀ by omega, ↓reduceIte]
  have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
  have h1 : ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - s) * (tiltedWeight ν q (j + 1) / tiltedZ A₀ ν q)
      = (((j + 1 : ℕ) : ℝ) - s) * (((j + 1 : ℕ) : ℝ) * tiltedWeight ν q (j + 1)) / tiltedZ A₀ ν q := by ring
  rw [h1, hstep j, hcast]; ring

/-- Exact discrete Gaussian sum approximation for ALL `α > 0` and ALL `R ≥ 1`:
`|(∑ u ∈ Icc (-R) R, exp (-α u^2 / 2)) - √(2 π / α)| ≤ 3 + 4 * exp (-α R^2 / 2) / (α * R)`. -/
theorem discrete_gaussian_sum_bounds {α : ℝ} (hα0 : 0 < α) {R : ℕ} (hR : 1 ≤ R) :
    |(∑ u ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), Real.exp (-α * ((u : ℝ) ^ 2) / 2))
        - Real.sqrt (2 * Real.pi / α)|
      ≤ 3 + 4 * Real.exp (-(α * (R : ℝ) ^ 2 / 2)) / (α * (R : ℝ)) := by
  have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℝ := fun x => Real.exp (-(α / 2) * x ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hg_anti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → g y ≤ g x := fun x y hx hxy => by
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hsym : ∑ u ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), Real.exp (-α * ((u : ℝ) ^ 2) / 2)
      = 1 + 2 * ∑ k ∈ Finset.Icc 1 R, g (k : ℝ) := by
    have hsplit : Finset.Icc (-(R : ℤ)) (R : ℤ)
        = {0} ∪ (Finset.Icc (1 : ℤ) (R : ℤ) ∪ Finset.Icc (-(R : ℤ)) (-1)) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj1 : Disjoint ({0} : Finset ℤ) (Finset.Icc (1 : ℤ) (R : ℤ) ∪ Finset.Icc (-(R : ℤ)) (-1)) := by
      rw [Finset.disjoint_singleton_left]; simp
    have hdisj2 : Disjoint (Finset.Icc (1 : ℤ) (R : ℤ)) (Finset.Icc (-(R : ℤ)) (-1)) := by
      rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
    have hneg_eq : ∑ u ∈ Finset.Icc (-(R : ℤ)) (-1), Real.exp (-α * ((u : ℝ) ^ 2) / 2)
        = ∑ u ∈ Finset.Icc (1 : ℤ) (R : ℤ), Real.exp (-α * ((u : ℝ) ^ 2) / 2) := by
      refine Finset.sum_bij (fun u _ => -u) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
      · intro u₁ _ u₂ _ h; omega
      · intro v hv; exact ⟨-v, by simp only [Finset.mem_Icc] at hv ⊢; omega, neg_neg v⟩
      · intro u _; push_cast; ring_nf
    have hnat_eq : ∑ u ∈ Finset.Icc (1 : ℤ) (R : ℤ), Real.exp (-α * ((u : ℝ) ^ 2) / 2)
        = ∑ k ∈ Finset.Icc 1 R, g (k : ℝ) := by
      refine Finset.sum_bij (fun u _ => u.toNat) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
      · intro u₁ h1 u₂ h2 h; simp only [Finset.mem_Icc] at h1 h2; omega
      · intro k hk; refine ⟨(k : ℤ), by simp only [Finset.mem_Icc] at hk ⊢; omega, by simp⟩
      · intro u hu; simp only [Finset.mem_Icc] at hu
        have : ((u.toNat : ℕ) : ℝ) = (u : ℝ) := by
          have : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [this]; dsimp only [g]; congr 1; ring
    rw [hneg_eq, hnat_eq]; simp; ring
  have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x
      = ∫ x in (0 : ℝ)..(m : ℝ), g x := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  have hsum_le_int : ∑ k ∈ Finset.Icc 1 R, g (k : ℝ) ≤ ∫ x in (0 : ℝ)..(R : ℝ), g x := by
    have hstep : ∀ k ∈ Finset.Icc 1 R, g (k : ℝ) ≤ ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), g x := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hcast : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hsub1 : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]; ring
      calc g (k : ℝ) = ∫ _ in ((k - 1 : ℕ) : ℝ)..(k : ℝ), g (k : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hsub1, one_mul]
        _ ≤ ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), g x :=
              intervalIntegral.integral_mono_on hcast intervalIntegrable_const
                (hg_cont.intervalIntegrable _ _) fun x hx => hg_anti x (k : ℝ) (le_trans (Nat.cast_nonneg _) hx.1) hx.2
    calc ∑ k ∈ Finset.Icc 1 R, g (k : ℝ)
          ≤ ∑ k ∈ Finset.Icc 1 R, ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), g x := Finset.sum_le_sum hstep
      _ = ∑ k ∈ Finset.range R, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x := by
            refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
            · intro k₁ h1 k₂ h2 h; simp only [Finset.mem_Icc] at h1 h2; omega
            · intro j hj; refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
            · intro k hk; have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; rw [Nat.sub_add_cancel hk1]
      _ = ∫ x in (0 : ℝ)..(R : ℝ), g x := htel R
  have hint_le_sum : ∫ x in (0 : ℝ)..(R : ℝ), g x ≤ 1 + ∑ k ∈ Finset.Icc 1 R, g (k : ℝ) := by
    have hstep : ∀ k ∈ Finset.range R, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x ≤ g (k : ℝ) := by
      intro k _
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsub1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      calc ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x
            ≤ ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), g (k : ℝ) :=
              intervalIntegral.integral_mono_on hle (hg_cont.intervalIntegrable _ _)
                intervalIntegrable_const fun x hx => hg_anti (k : ℝ) x (Nat.cast_nonneg _) hx.1
        _ = g (k : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul, hsub1, one_mul]
    rw [← htel R]
    calc ∑ k ∈ Finset.range R, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x
          ≤ ∑ k ∈ Finset.range R, g (k : ℝ) := Finset.sum_le_sum hstep
      _ ≤ g (0 : ℝ) + ∑ k ∈ Finset.Icc 1 R, g (k : ℝ) := by
            have hsub : Finset.range R ⊆ {0} ∪ Finset.Icc 1 R := by
              intro k hk; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hk ⊢; omega
            have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 R) := by
              rw [Finset.disjoint_singleton_left]; simp
            calc ∑ k ∈ Finset.range R, g (k : ℝ)
                  ≤ ∑ k ∈ {0} ∪ Finset.Icc 1 R, g (k : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
              _ = g (0 : ℝ) + ∑ k ∈ Finset.Icc 1 R, g (k : ℝ) := by
                    rw [Finset.sum_union hdisj, Finset.sum_singleton]; simp
      _ = 1 + ∑ k ∈ Finset.Icc 1 R, g (k : ℝ) := by simp [g]
  -- Split `∫_{Ioi 0} g = ∫_{0..R} g + ∫_{Ioi R} g`:
  have hint_full : ∫ x in Set.Ioi (0 : ℝ), g x = Real.sqrt (Real.pi / (2 * α)) := by
    dsimp only [g]
    rw [integral_gaussian_Ioi (α / 2)]
    have h1 : Real.pi / (α / 2) = 2 * Real.pi / α := by field_simp [hα0.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsq_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    nlinarith [h2]
  have h2sqrt : 2 * Real.sqrt (Real.pi / (2 * α)) = Real.sqrt (2 * Real.pi / α) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
    congr 1; field_simp [hα0.ne']; ring
  have hint_g_int : MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < α / 2)).integrableOn
  have hint_split : ∫ x in Set.Ioi (0 : ℝ), g x
      = (∫ x in (0 : ℝ)..(R : ℝ), g x) + ∫ x in Set.Ioi (R : ℝ), g x := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (R : ℝ) ∪ Set.Ioi (R : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi (Nat.cast_nonneg R)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (R : ℝ)) (Set.Ioi (R : ℝ)) := Set.Ioc_disjoint_Ioi le_rfl
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hint_g_int.mono_set Set.Ioc_subset_Ioi_self)
      (hint_g_int.mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg R))),
      intervalIntegral.integral_of_le (Nat.cast_nonneg R)]
  have htail_nn : 0 ≤ ∫ x in Set.Ioi (R : ℝ), g x :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  have htail_le : ∫ x in Set.Ioi (R : ℝ), g x
      ≤ 2 * Real.exp (-(α * (R : ℝ) ^ 2 / 2)) / (α * (R : ℝ)) := by
    have hdom : ∀ x ∈ Set.Ioi (R : ℝ), g x ≤ Real.exp (-(α * (R : ℝ) / 2) * x) := by
      intro x hx; rw [Set.mem_Ioi] at hx
      have hRx : (R : ℝ) * x ≤ x ^ 2 := by nlinarith
      dsimp only [g]; refine Real.exp_le_exp.mpr ?_; nlinarith
    have hint_e : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-(α * (R : ℝ) / 2) * x)) (Set.Ioi (R : ℝ)) := by
      simpa using integrableOn_exp_mul_Ioi (a := -(α * (R : ℝ) / 2)) (by nlinarith) (R : ℝ)
    have hle1 := MeasureTheory.setIntegral_mono_on
      (hint_g_int.mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg R))) hint_e measurableSet_Ioi hdom
    have hval := integral_exp_mul_Ioi (a := -(α * (R : ℝ) / 2)) (by nlinarith) (R : ℝ)
    have hrew : -Real.exp (-(α * (R : ℝ) / 2) * (R : ℝ)) / -(α * (R : ℝ) / 2)
        = 2 * Real.exp (-(α * (R : ℝ) ^ 2 / 2)) / (α * (R : ℝ)) := by
      rw [show -(α * (R : ℝ) / 2) * (R : ℝ) = -(α * (R : ℝ) ^ 2 / 2) by ring]
      field_simp [hα0.ne', hR_pos.ne']
    linarith
  have hT_nn : 0 ≤ 4 * Real.exp (-(α * (R : ℝ) ^ 2 / 2)) / (α * (R : ℝ)) := by positivity
  have h2T : 2 * (2 * Real.exp (-(α * (R : ℝ) ^ 2 / 2)) / (α * (R : ℝ)))
      = 4 * Real.exp (-(α * (R : ℝ) ^ 2 / 2)) / (α * (R : ℝ)) := by ring
  rw [hsym, abs_le]
  constructor <;> linarith [hsum_le_int, hint_le_sum, hint_full, h2sqrt, hint_split, htail_nn, htail_le, hT_nn, h2T]


/-! ### Part 7C: Profile Stabilizer, `S_med` / `S_large` Algebraic Bounds, and Sharp Tilted Asymptotics -/

/-- The subgroup of color permutations `π : Equiv.Perm (Fin l)` preserving a fixed profile `b : Fin l → ℕ`.
When bounding near-identical colorings in `mapsWithProfile b`, each optimal-oriented target `τ'` has
at most `(profileStabilizer b).card = ∏ i, (m i)!` preimages in `mapsWithProfile b`, matching the
exact symmetry factor of unordered colorings with histogram `m`. -/
noncomputable def profileStabilizer {l : ℕ} (b : Fin l → ℕ) : Finset (Equiv.Perm (Fin l)) :=
  Finset.univ.filter (fun π => ∀ j : Fin l, b (π j) = b j)

/-- Exact cardinality of `profileStabilizer b`: if `b` takes values in `B : Finset ℕ` with histogram
`m i = #{c : Fin l | b c = i}`, then `(profileStabilizer b).card = ∏ i ∈ B, (m i).factorial`. -/
theorem card_profileStabilizer_eq_prod_factorial {l : ℕ} (b : Fin l → ℕ) (B : Finset ℕ)
    (hB : ∀ c : Fin l, b c ∈ B) (m : ℕ → ℕ)
    (hm : ∀ i ∈ B, (Finset.univ.filter (fun c : Fin l => b c = i)).card = m i) :
    (profileStabilizer b).card = ∏ i ∈ B, (m i).factorial := by
  let fiber : (i : ℕ) → Finset (Fin l) := fun i => Finset.univ.filter (fun c : Fin l => b c = i)
  let Φ : (∀ i : B, Equiv.Perm {c : Fin l // c ∈ fiber i.1}) → Equiv.Perm (Fin l) := fun f =>
    { toFun := fun c => (f ⟨b c, hB c⟩ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩).1
      invFun := fun c => ((f ⟨b c, hB c⟩).symm ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩).1
      left_inv := fun c => by
        let y := f ⟨b c, hB c⟩ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩
        have hbc : b y.1 = b c := (Finset.mem_filter.mp y.2).2
        have hstep : ∀ (i₁ i₂ : B) (hi : i₁ = i₂) (x : {z : Fin l // z ∈ fiber i₁.1}) (x' : {z : Fin l // z ∈ fiber i₂.1}),
            x.1 = x'.1 → ((f i₁).symm x).1 = ((f i₂).symm x').1 := by
          rintro i₁ _ rfl x x' h; exact congrArg Subtype.val (congrArg (f i₁).symm (Subtype.ext h))
        change ((f ⟨b y.1, hB y.1⟩).symm ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, rfl⟩⟩).1 = c
        rw [hstep ⟨b y.1, hB y.1⟩ ⟨b c, hB c⟩ (Subtype.ext hbc) _ y rfl]
        exact congrArg Subtype.val ((f ⟨b c, hB c⟩).symm_apply_apply ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩)
      right_inv := fun c => by
        let y := (f ⟨b c, hB c⟩).symm ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩
        have hbc : b y.1 = b c := (Finset.mem_filter.mp y.2).2
        have hstep : ∀ (i₁ i₂ : B) (hi : i₁ = i₂) (x : {z : Fin l // z ∈ fiber i₁.1}) (x' : {z : Fin l // z ∈ fiber i₂.1}),
            x.1 = x'.1 → ((f i₁) x).1 = ((f i₂) x').1 := by
          rintro i₁ _ rfl x x' h; exact congrArg Subtype.val (congrArg (f i₁) (Subtype.ext h))
        change ((f ⟨b y.1, hB y.1⟩) ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, rfl⟩⟩).1 = c
        rw [hstep ⟨b y.1, hB y.1⟩ ⟨b c, hB c⟩ (Subtype.ext hbc) _ y rfl]
        exact congrArg Subtype.val ((f ⟨b c, hB c⟩).apply_symm_apply ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩) }
  have hΦ_mem : ∀ f, Φ f ∈ profileStabilizer b := fun f => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
    exact (Finset.mem_filter.mp (f ⟨b c, hB c⟩ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩).2).2
  have hΦ_inj : Function.Injective Φ := by
    intro f₁ f₂ heq
    funext ⟨i, hi⟩
    apply Equiv.ext; intro ⟨c, hc⟩; apply Subtype.ext
    have hbc : b c = i := (Finset.mem_filter.mp hc).2
    have hval := congrArg (fun π : Equiv.Perm (Fin l) => π c) heq
    dsimp only [Φ, Equiv.coe_fn_mk] at hval
    subst hbc
    exact hval
  have hΦ_surj : ∀ π ∈ profileStabilizer b, ∃ f, Φ f = π := by
    intro π hπ
    have hpres : ∀ c : Fin l, b (π c) = b c := (Finset.mem_filter.mp hπ).2
    have hpres_symm : ∀ c : Fin l, b (π.symm c) = b c := fun c => by
      have := hpres (π.symm c); simpa using this.symm
    refine ⟨fun ⟨i, _⟩ =>
      { toFun := fun ⟨c, hc⟩ => ⟨π c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpres c]; exact (Finset.mem_filter.mp hc).2⟩⟩
        invFun := fun ⟨c, hc⟩ => ⟨π.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpres_symm c]; exact (Finset.mem_filter.mp hc).2⟩⟩
        left_inv := fun ⟨c, _⟩ => Subtype.ext (π.symm_apply_apply c)
        right_inv := fun ⟨c, _⟩ => Subtype.ext (π.apply_symm_apply c) }, ?_⟩
    ext c; rfl
  have hcard_eq : (profileStabilizer b).card = Fintype.card (∀ i : B, Equiv.Perm {c : Fin l // c ∈ fiber i.1}) := by
    have himg : (Finset.univ : Finset (∀ i : B, Equiv.Perm {c : Fin l // c ∈ fiber i.1})).image Φ = profileStabilizer b := by
      ext π; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, rfl⟩; exact hΦ_mem f
      · intro hπ; exact hΦ_surj π hπ
    rw [← himg, Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ]
  rw [hcard_eq, Fintype.card_pi]
  calc ∏ i : B, Fintype.card (Equiv.Perm {c : Fin l // c ∈ fiber i.1})
        = ∏ i : B, (m i.1).factorial := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Fintype.card_perm, Fintype.card_coe, hm i.1 i.2]
    _ = ∏ i ∈ B, (m i).factorial := Finset.prod_coe_sort B (fun i => (m i).factorial)

/-- Clean convexity bound for `S_med` in `v3_core_second_moment_le`:
`S_med ≤ (l : ℝ) ^ (-(1 / 2 : ℝ))`. -/
theorem v3_S_med_le {v l A₀ m₂ : ℕ} {θ : ℝ} (b : Fin l → ℕ)
    (hl : 2 ≤ l) (hv : 1 ≤ v) (hA₀ : 1 ≤ A₀) (hm₂ : 3 ≤ m₂)
    (hb_max : ∀ i : Fin l, b i ≤ A₀)
    (hs'_le_A₀ : (v : ℝ) / (l : ℝ) ≤ (A₀ : ℝ))
    (hA₀_hi : (A₀ : ℝ) ≤ (1 + 1 / 10000 : ℝ) * ((v : ℝ) / (l : ℝ)))
    (hA₀_l : (A₀ : ℝ) ≤ (l : ℝ) ^ (1 / 100 : ℝ))
    (hm₂_hi : ((m₂ - 1 : ℕ) : ℝ) ≤ (87 / 100 : ℝ) * ((v : ℝ) / (l : ℝ)))
    (hlogl : 10 ^ 5 ≤ Real.log (l : ℝ))
    (hθ_nn : 0 ≤ θ) (hθ_le1 : θ ≤ 1)
    (hθ_s' : θ * ((v : ℝ) / (l : ℝ)) ≤ 2 * Real.log (l : ℝ) + 1) :
    let C_med : ℝ := Real.exp 103
    ∑ i : Fin l, ∑ j : Fin l, ∑ m ∈ Finset.Icc 3 (m₂ - 1),
        (C_med * (b i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)
      ≤ (l : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro C_med
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA₀_pos : (0 : ℝ) < (A₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  set s' := (v : ℝ) / (l : ℝ)
  have hA₀_log : Real.log (A₀ : ℝ) ≤ (1 / 100 : ℝ) * Real.log (l : ℝ) := by
    have h := Real.log_le_log hA₀_pos hA₀_l
    rwa [Real.log_rpow hl_pos] at h
  have hbase_le : ∀ i j : Fin l, C_med * (b i : ℝ) * (b j : ℝ) / (v : ℝ) ≤ 2 * C_med * (A₀ : ℝ) / (l : ℝ) := by
    intro i j
    have hbi : (b i : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hb_max i
    have hbj : (b j : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hb_max j
    have h1 : (b i : ℝ) * (b j : ℝ) ≤ (A₀ : ℝ) * ((1 + 1 / 10000 : ℝ) * s') :=
      mul_le_mul hbi (hbj.trans hA₀_hi) (Nat.cast_nonneg _) hA₀_pos.le
    have h2 : (A₀ : ℝ) * ((1 + 1 / 10000 : ℝ) * s') / (v : ℝ) = (1 + 1 / 10000 : ℝ) * ((A₀ : ℝ) / (l : ℝ)) := by
      dsimp only [s']; field_simp [hv_pos.ne', hl_pos.ne']
    have hCpos : 0 < C_med := Real.exp_pos 103
    have h3 : C_med * ((b i : ℝ) * (b j : ℝ)) / (v : ℝ) ≤ C_med * ((1 + 1 / 10000 : ℝ) * ((A₀ : ℝ) / (l : ℝ))) := by
      rw [← h2, mul_div_assoc C_med]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hv_pos.le) hCpos.le
    have h4 : (0 : ℝ) ≤ C_med * ((A₀ : ℝ) / (l : ℝ)) := by positivity
    linarith [show C_med * (b i : ℝ) * (b j : ℝ) / (v : ℝ) = C_med * ((b i : ℝ) * (b j : ℝ)) / (v : ℝ) by ring,
      show C_med * ((1 + 1 / 10000 : ℝ) * ((A₀ : ℝ) / (l : ℝ))) = (1 + 1 / 10000 : ℝ) * (C_med * ((A₀ : ℝ) / (l : ℝ))) by ring,
      show 2 * C_med * (A₀ : ℝ) / (l : ℝ) = 2 * (C_med * ((A₀ : ℝ) / (l : ℝ))) by ring]
  have hterm : ∀ m ∈ Finset.Icc 3 (m₂ - 1),
      (l : ℝ) ^ 2 * ((2 * C_med * (A₀ : ℝ) / (l : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ))
        ≤ Real.exp (-(6 / 10 : ℝ) * Real.log (l : ℝ)) := by
    intro m hm
    obtain ⟨hm3, hm_hi⟩ := Finset.mem_Icc.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac_ge1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hdiv1 : (2 * C_med * (A₀ : ℝ) / (l : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)
        ≤ (2 * C_med * (A₀ : ℝ) / (l : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) :=
      div_le_self (by positivity) hfac_ge1
    have hlhs_pos : 0 < (l : ℝ) ^ 2 * ((2 * C_med * (A₀ : ℝ) / (l : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ))) := by positivity
    refine (mul_le_mul_of_nonneg_left hdiv1 (by positivity)).trans ?_
    rw [← Real.exp_log hlhs_pos]
    refine Real.exp_le_exp.mpr ?_
    have hch2 : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have h1 : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
      rw [Nat.cast_div h1 (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; norm_num
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
      Real.log_div (by positivity) hl_pos.ne', Real.log_mul (by positivity) hA₀_pos.ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, hch2]
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have hm3_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    have hmhi_r : (m : ℝ) ≤ ((m₂ - 1 : ℕ) : ℝ) := by exact_mod_cast hm_hi
    have hquad_le : (m : ℝ) * (104 + (1 / 100 : ℝ) * Real.log (l : ℝ) - Real.log (l : ℝ) + θ * ((m : ℝ) - 1) / 2)
        ≤ max (3 * (104 - (99 / 100 : ℝ) * Real.log (l : ℝ) + θ))
              (((m₂ - 1 : ℕ) : ℝ) * (104 - (99 / 100 : ℝ) * Real.log (l : ℝ) + θ * (((m₂ - 1 : ℕ) : ℝ) - 1) / 2)) := by
      set x := (m : ℝ)
      set a := (3 : ℝ)
      set b' := ((m₂ - 1 : ℕ) : ℝ)
      set d := 104 - (99 / 100 : ℝ) * Real.log (l : ℝ)
      set c := θ / 2
      have hab : a ≤ b' := by linarith only [hm3_r, hmhi_r]
      rcases eq_or_lt_of_le hab with h_eq | h_lt
      · have hxa : x = a := by linarith only [hm3_r, hmhi_r, h_eq]
        rw [hxa]; refine le_max_iff.mpr (Or.inl ?_); dsimp only [a, d]; linarith
      · set t := (x - a) / (b' - a)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
        have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hx_eq : x = (1 - t) * a + t * b' := by dsimp only [t]; field_simp [show b' - a ≠ 0 by linarith]; ring
        have hconv : x * (d + c * (x - 1)) ≤ (1 - t) * (a * (d + c * (a - 1))) + t * (b' * (d + c * (b' - 1))) := by
          have hdiff : (1 - t) * (a * (d + c * (a - 1))) + t * (b' * (d + c * (b' - 1))) - x * (d + c * (x - 1))
              = c * t * (1 - t) * (b' - a) ^ 2 := by rw [hx_eq]; ring
          have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
          have h1mt_nn : 0 ≤ 1 - t := by linarith
          have hnn : 0 ≤ c * t * (1 - t) * (b' - a) ^ 2 := by positivity
          linarith only [hdiff, hnn]
        have hmax : (1 - t) * (a * (d + c * (a - 1))) + t * (b' * (d + c * (b' - 1)))
            ≤ max (a * (d + c * (a - 1))) (b' * (d + c * (b' - 1))) := by
          have h1 := mul_le_mul_of_nonneg_left (le_max_left (a * (d + c * (a - 1))) (b' * (d + c * (b' - 1)))) (by linarith : 0 ≤ 1 - t)
          have h2 := mul_le_mul_of_nonneg_left (le_max_right (a * (d + c * (a - 1))) (b' * (d + c * (b' - 1)))) ht0
          linarith only [h1, h2]
        have hrew : x * (104 + (1 / 100 : ℝ) * Real.log (l : ℝ) - Real.log (l : ℝ) + θ * (x - 1) / 2)
            = x * (d + c * (x - 1)) := by dsimp only [d, c]; ring
        have hrew_a : a * (d + c * (a - 1)) = 3 * (104 - (99 / 100 : ℝ) * Real.log (l : ℝ) + θ) := by dsimp only [a, d, c]; ring
        have hrew_b : b' * (d + c * (b' - 1)) = b' * (104 - (99 / 100 : ℝ) * Real.log (l : ℝ) + θ * (b' - 1) / 2) := by dsimp only [d, c]; ring
        rw [hrew, ← hrew_a, ← hrew_b]
        exact hconv.trans hmax
    have hend1 : 2 * Real.log (l : ℝ) + 3 * (104 - (99 / 100 : ℝ) * Real.log (l : ℝ) + θ)
        ≤ -(6 / 10 : ℝ) * Real.log (l : ℝ) := by linarith only [hlogl, hθ_le1]
    have hend2 : 2 * Real.log (l : ℝ)
        + ((m₂ - 1 : ℕ) : ℝ) * (104 - (99 / 100 : ℝ) * Real.log (l : ℝ) + θ * (((m₂ - 1 : ℕ) : ℝ) - 1) / 2)
        ≤ -(6 / 10 : ℝ) * Real.log (l : ℝ) := by
      by_cases h30 : ((m₂ - 1 : ℕ) : ℝ) ≤ 30
      · have hθ30 : θ * (((m₂ - 1 : ℕ) : ℝ) - 1) / 2 ≤ 15 := by nlinarith only [hθ_nn, hθ_le1, h30]
        have hbr30 : 104 - (99 / 100 : ℝ) * Real.log (l : ℝ) + θ * (((m₂ - 1 : ℕ) : ℝ) - 1) / 2
            ≤ -(9 / 10 : ℝ) * Real.log (l : ℝ) := by linarith only [hθ30, hlogl]
        have hm3' : (3 : ℝ) ≤ ((m₂ - 1 : ℕ) : ℝ) := by linarith only [hm3_r, hmhi_r]
        nlinarith only [hbr30, hm3', hlogl]
      · push Not at h30
        have hθm : θ * (((m₂ - 1 : ℕ) : ℝ) - 1) / 2 ≤ (87 / 100 : ℝ) * Real.log (l : ℝ) + 1 := by
          have h1 : ((m₂ - 1 : ℕ) : ℝ) - 1 ≤ (87 / 100 : ℝ) * s' := by linarith only [hm₂_hi]
          have h2 := mul_le_mul_of_nonneg_left h1 hθ_nn
          have h3 : θ * ((87 / 100 : ℝ) * s') = (87 / 100 : ℝ) * (θ * s') := by ring
          linarith only [h2, h3, hθ_s']
        have hbr : 104 - (99 / 100 : ℝ) * Real.log (l : ℝ) + θ * (((m₂ - 1 : ℕ) : ℝ) - 1) / 2
            ≤ -(1 / 10 : ℝ) * Real.log (l : ℝ) := by linarith only [hθm, hlogl]
        nlinarith only [hbr, h30, hlogl]
    have hmlog : (m : ℝ) * (Real.log 2 + 103 + Real.log (A₀ : ℝ) - Real.log (l : ℝ)) + θ * ((m : ℝ) * ((m : ℝ) - 1) / 2)
        ≤ (m : ℝ) * (104 + (1 / 100 : ℝ) * Real.log (l : ℝ) - Real.log (l : ℝ) + θ * ((m : ℝ) - 1) / 2) := by
      have h1 := mul_le_mul_of_nonneg_left (show Real.log 2 + 103 + Real.log (A₀ : ℝ) - Real.log (l : ℝ)
          ≤ 104 + (1 / 100 : ℝ) * Real.log (l : ℝ) - Real.log (l : ℝ) by linarith only [hlog2, hA₀_log]) hm_pos.le
      linarith only [h1, show (m : ℝ) * (104 + (1 / 100 : ℝ) * Real.log (l : ℝ) - Real.log (l : ℝ) + θ * ((m : ℝ) - 1) / 2)
        = (m : ℝ) * (104 + (1 / 100 : ℝ) * Real.log (l : ℝ) - Real.log (l : ℝ)) + θ * ((m : ℝ) * ((m : ℝ) - 1) / 2) by ring]
    have hmax_le : 2 * Real.log (l : ℝ)
        + max (3 * (104 - (99 / 100 : ℝ) * Real.log (l : ℝ) + θ))
              (((m₂ - 1 : ℕ) : ℝ) * (104 - (99 / 100 : ℝ) * Real.log (l : ℝ) + θ * (((m₂ - 1 : ℕ) : ℝ) - 1) / 2))
        ≤ -(6 / 10 : ℝ) * Real.log (l : ℝ) := by
      rcases le_total (3 * (104 - (99 / 100 : ℝ) * Real.log (l : ℝ) + θ))
          (((m₂ - 1 : ℕ) : ℝ) * (104 - (99 / 100 : ℝ) * Real.log (l : ℝ) + θ * (((m₂ - 1 : ℕ) : ℝ) - 1) / 2)) with h | h
      · rw [max_eq_right h]; exact hend2
      · rw [max_eq_left h]; exact hend1
    push_cast
    linarith only [hmlog, hquad_le, hmax_le]
  have hcard_Icc : ((Finset.Icc 3 (m₂ - 1)).card : ℝ) ≤ (l : ℝ) ^ (1 / 100 : ℝ) := by
    have h1 : (Finset.Icc 3 (m₂ - 1)).card ≤ m₂ - 1 := by simp only [Nat.card_Icc]; omega
    have h1r : ((Finset.Icc 3 (m₂ - 1)).card : ℝ) ≤ ((m₂ - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2 : ((m₂ - 1 : ℕ) : ℝ) ≤ (A₀ : ℝ) := by linarith only [hm₂_hi, hs'_le_A₀, show 0 < s' by positivity]
    exact (h1r.trans h2).trans hA₀_l
  calc ∑ i : Fin l, ∑ j : Fin l, ∑ m ∈ Finset.Icc 3 (m₂ - 1),
          (C_med * (b i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)
        ≤ ∑ _i : Fin l, ∑ _j : Fin l, ∑ m ∈ Finset.Icc 3 (m₂ - 1),
            (2 * C_med * (A₀ : ℝ) / (l : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => ?_
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hbase_le i j) m) (Real.exp_pos _).le)
            (Nat.cast_nonneg _)
    _ = ∑ m ∈ Finset.Icc 3 (m₂ - 1),
          (l : ℝ) ^ 2 * ((2 * C_med * (A₀ : ℝ) / (l : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          ring
    _ ≤ ∑ _m ∈ Finset.Icc 3 (m₂ - 1), Real.exp (-(6 / 10 : ℝ) * Real.log (l : ℝ)) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 3 (m₂ - 1)).card : ℝ) * Real.exp (-(6 / 10 : ℝ) * Real.log (l : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (l : ℝ) ^ (1 / 100 : ℝ) * Real.exp (-(6 / 10 : ℝ) * Real.log (l : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_Icc (Real.exp_pos _).le
    _ = Real.exp ((1 / 100 - 6 / 10 : ℝ) * Real.log (l : ℝ)) := by
          rw [Real.rpow_def_of_pos hl_pos, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (l : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hlogl])
    _ = (l : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_def_of_pos hl_pos]; congr 1; ring

/-- Clean universal algebraic bound for `S_large` in `v3_core_second_moment_le`!
For ANY profile `b : Fin l → ℕ` with histogram `m` supported on `[0, A₀]` (so `∀ i, b i ≤ A₀`),
let `μ_θ(h) := (v.choose h) * exp (-θ * C(h, 2))` and `R_θ(j) := (m j : ℝ)^2 / μ_θ(j)`.
Whenever every step `h ∈ [m₂, A₀ - 1]` satisfies `μ_θ(h + 1) / μ_θ(h) ≤ (v : ℝ)^(-(6/10))` and
`A₀^2 ≤ v^(1/10)`, then every `h ∈ [m₂, A₀]` has
`(∑ i, C(b i, h))^2 / μ_θ(h) ≤ (A₀ + 1) * ∑_{j ∈ Icc h A₀} R_θ(j) * v^(-(1/2) * (j - h))`,
and therefore `S_large ≤ 2 * (A₀ + 1) * ∑_{j ∈ Icc m₂ A₀} R_θ(j)` — and even sharper:
separating `h = A₀` (with ZERO extra factor!) from `h < A₀`:
`S_large ≤ R_θ(A₀) + 2 * (A₀ + 1) * (v^(-(1/2)) * R_θ(A₀) + ∑_{j ∈ Icc m₂ (A₀ - 1)} R_θ(j))`! -/
theorem v3_S_large_le {v l A₀ m₂ : ℕ} {θ : ℝ} (b : Fin l → ℕ) (m : ℕ → ℕ)
    (hv : 100 ≤ v) (hA₀ : 1 ≤ A₀) (hm₂ : 1 ≤ m₂) (hm₂_le : m₂ ≤ A₀) (hA₀_v : A₀ ≤ v)
    (hb_max : ∀ i : Fin l, b i ≤ A₀)
    (hm_eq : ∀ j ∈ Finset.Icc m₂ A₀, (Finset.univ.filter (fun i : Fin l => b i = j)).card = m j)
    (hstep_mu : ∀ h : ℕ, m₂ ≤ h → h < A₀ →
      (((v.choose (h + 1) : ℝ) * Real.exp (-θ * ((h + 1).choose 2 : ℝ)))
          / ((v.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ))))
        ≤ (v : ℝ) ^ (-(6 / 10 : ℝ)))
    (hA₀_sq : ((A₀ : ℝ) ^ 2) ≤ (v : ℝ) ^ (1 / 10 : ℝ)) :
    let μθ : ℕ → ℝ := fun h => (v.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ))
    let Rθ : ℕ → ℝ := fun j => (m j : ℝ) ^ 2 / μθ j
    ∑ h ∈ Finset.Icc m₂ A₀,
        ((∑ i : Fin l, ((b i).choose h : ℝ)) * (∑ j : Fin l, ((b j).choose h : ℝ))) / μθ h
      ≤ Rθ A₀ + 2 * ((A₀ + 1 : ℕ) : ℝ) * ((v : ℝ) ^ (-(1 / 2 : ℝ)) * Rθ A₀
          + ∑ j ∈ Finset.Icc m₂ (A₀ - 1), Rθ j) := by
  intro μθ Rθ
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ_pos : ∀ h ≤ A₀, 0 < μθ h := fun h hh => by
    dsimp only [μθ]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Real.exp_pos _)
  have hR_nn : ∀ j ≤ A₀, 0 ≤ Rθ j := fun j hj => div_nonneg (sq_nonneg _) (hμ_pos j hj).le
  -- Express `∑ i, C(b i, h) = ∑ j ∈ Icc h A₀, (m j) * C(j, h)` for any `h ∈ Icc m₂ A₀`:
  have hsum_hist : ∀ h ∈ Finset.Icc m₂ A₀,
      ∑ i : Fin l, ((b i).choose h : ℝ) = ∑ j ∈ Finset.Icc h A₀, (m j : ℝ) * (j.choose h : ℝ) := by
    intro h hh
    obtain ⟨hm₂_h, hh_A⟩ := Finset.mem_Icc.mp hh
    have hpart : ∑ i : Fin l, ((b i).choose h : ℝ)
        = ∑ j ∈ Finset.Icc 0 A₀, ∑ i ∈ Finset.univ.filter (fun i : Fin l => b i = j), ((b i).choose h : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := Finset.Icc 0 A₀)
        (fun i _ => Finset.mem_Icc.mpr ⟨Nat.zero_le _, hb_max i⟩)]
    rw [hpart]
    have hsplit : Finset.Icc 0 A₀ = Finset.range h ∪ Finset.Icc h A₀ := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_range]; omega
    have hdisj : Disjoint (Finset.range h) (Finset.Icc h A₀) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ j ∈ Finset.range h, ∑ i ∈ Finset.univ.filter (fun i : Fin l => b i = j), ((b i).choose h : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
      have hbj : b i = j := (Finset.mem_filter.mp hi).2
      have hlt : j < h := Finset.mem_range.mp hj
      rw [hbj, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_mem : j ∈ Finset.Icc m₂ A₀ := by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin l => b i = j), ((b i).choose h : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin l => b i = j), (j.choose h : ℝ) :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hconst, Finset.sum_const, hm_eq j hj_mem, nsmul_eq_mul]
  -- Ratio bound for `h ≤ j ≤ A₀`: `(j.choose h)^2 * (μθ j / μθ h) ≤ v^(-(1/2) * (j - h))`!
  have hratio : ∀ h j : ℕ, m₂ ≤ h → h ≤ j → j ≤ A₀ →
      ((j.choose h : ℝ) ^ 2) * (μθ j / μθ h) ≤ (v : ℝ) ^ (-(1 / 2 : ℝ) * ((j - h : ℕ) : ℝ)) := by
    intro h j hm₂_h hhj hjA
    set d := j - h
    have hj_eq : j = h + d := by omega
    -- Induction on `d`:
    have hind : ∀ d : ℕ, h + d ≤ A₀ →
        (((h + d).choose h : ℝ) ^ 2) * (μθ (h + d) / μθ h) ≤ (v : ℝ) ^ (-(1 / 2 : ℝ) * (d : ℝ)) := by
      intro d
      induction d with
      | zero => intro _; simp [div_self (hμ_pos h (by omega)).ne']
      | succ k ih =>
        intro hkA
        have hch_step : (((h + (k + 1)).choose h : ℝ)) ≤ (A₀ : ℝ) * (((h + k).choose h : ℝ)) := by
          have h1 : (h + k + 1).choose h * (k + 1) = (h + k).choose h * (h + k + 1) := by
            have heq1 : (h + k + 1).choose h = (h + k + 1).choose (k + 1) := by
              rw [← Nat.choose_symm (show h ≤ h + k + 1 by omega)]; congr 1; omega
            have heq2 : (h + k).choose h = (h + k).choose k := by
              rw [← Nat.choose_symm (show h ≤ h + k by omega)]; congr 1; omega
            rw [heq1, heq2]
            have hfac1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ h + k + 1 by omega)
            have hfac2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ h + k by omega)
            have hsub1 : h + k + 1 - (k + 1) = h := by omega
            have hsub2 : h + k - k = h := by omega
            rw [hsub1, Nat.factorial_succ (h + k), Nat.factorial_succ k] at hfac1
            rw [hsub2] at hfac2
            have hpos : 0 < k.factorial * h.factorial := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos h)
            have hmul : (h + k + 1).choose (k + 1) * (k + 1) * (k.factorial * h.factorial)
                = (h + k).choose k * (h + k + 1) * (k.factorial * h.factorial) := by
              calc _ = (h + k + 1).choose (k + 1) * ((k + 1) * k.factorial) * h.factorial := by ring
                _ = (h + k + 1) * (h + k).factorial := hfac1
                _ = (h + k + 1) * ((h + k).choose k * k.factorial * h.factorial) := by rw [← hfac2]
                _ = _ := by ring
            exact Nat.eq_of_mul_eq_mul_right hpos hmul
          have h1r : ((h + (k + 1)).choose h : ℝ) * ((k + 1 : ℕ) : ℝ)
              = ((h + k).choose h : ℝ) * ((h + k + 1 : ℕ) : ℝ) := by
            have hadd : h + (k + 1) = h + k + 1 := by omega
            rw [hadd]; exact_mod_cast h1
          have hle1 : ((h + k + 1 : ℕ) : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast (show h + k + 1 ≤ A₀ by omega)
          have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
          have hch_nn : (0 : ℝ) ≤ ((h + (k + 1)).choose h : ℝ) := Nat.cast_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg (α := ℝ) ((h + k).choose h))]
        have hch_sq : (((h + (k + 1)).choose h : ℝ) ^ 2)
            ≤ (A₀ : ℝ) ^ 2 * (((h + k).choose h : ℝ) ^ 2) := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hch_step 2
          rwa [mul_pow] at h1
        have hmu_st := hstep_mu (h + k) (by omega) (by omega)
        have hmu_eq : μθ (h + (k + 1)) / μθ h = (μθ (h + k) / μθ h) * (μθ (h + k + 1) / μθ (h + k)) := by
          have hadd : h + (k + 1) = h + k + 1 := by omega
          rw [hadd]; field_simp [(hμ_pos h (by omega)).ne', (hμ_pos (h + k) (by omega)).ne']
        rw [hmu_eq]
        have hstep_base : (A₀ : ℝ) ^ 2 * (v : ℝ) ^ (-(6 / 10 : ℝ)) ≤ (v : ℝ) ^ (-(1 / 2 : ℝ)) := by
          calc (A₀ : ℝ) ^ 2 * (v : ℝ) ^ (-(6 / 10 : ℝ))
                ≤ (v : ℝ) ^ (1 / 10 : ℝ) * (v : ℝ) ^ (-(6 / 10 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hA₀_sq (Real.rpow_nonneg hv_pos.le _)
            _ = (v : ℝ) ^ (1 / 10 + -(6 / 10) : ℝ) := (Real.rpow_add hv_pos _ _).symm
            _ = (v : ℝ) ^ (-(1 / 2 : ℝ)) := by congr 1; norm_num
        calc (((h + (k + 1)).choose h : ℝ) ^ 2) * ((μθ (h + k) / μθ h) * (μθ (h + k + 1) / μθ (h + k)))
              ≤ ((A₀ : ℝ) ^ 2 * (((h + k).choose h : ℝ) ^ 2)) * ((μθ (h + k) / μθ h) * (v : ℝ) ^ (-(6 / 10 : ℝ))) :=
                mul_le_mul hch_sq (mul_le_mul_of_nonneg_left hmu_st (div_nonneg (hμ_pos (h + k) (by omega)).le (hμ_pos h (by omega)).le))
                  (mul_nonneg (div_nonneg (hμ_pos (h + k) (by omega)).le (hμ_pos h (by omega)).le) (div_nonneg (hμ_pos (h + k + 1) (by omega)).le (hμ_pos (h + k) (by omega)).le))
                  (by positivity)
          _ = ((((h + k).choose h : ℝ) ^ 2) * (μθ (h + k) / μθ h)) * ((A₀ : ℝ) ^ 2 * (v : ℝ) ^ (-(6 / 10 : ℝ))) := by ring
          _ ≤ (v : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) * (v : ℝ) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul (ih (by omega)) hstep_base (by positivity) (Real.rpow_nonneg hv_pos.le _)
          _ = (v : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hv_pos _ _).symm
          _ = (v : ℝ) ^ (-(1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)) := by congr 1; push_cast; ring
    simpa [hj_eq] using hind d (by omega)
  -- Split `h = A₀` from `h ∈ Icc m₂ (A₀ - 1)`:
  have hsplit_top : Finset.Icc m₂ A₀ = insert A₀ (Finset.Icc m₂ (A₀ - 1)) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : A₀ ∉ Finset.Icc m₂ (A₀ - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit_top, Finset.sum_insert hnotmem]
  have htop_eq : ((∑ i : Fin l, ((b i).choose A₀ : ℝ)) * (∑ j : Fin l, ((b j).choose A₀ : ℝ))) / μθ A₀ = Rθ A₀ := by
    rw [hsum_hist A₀ (Finset.mem_Icc.mpr ⟨hm₂_le, le_rfl⟩), Finset.Icc_self, Finset.sum_singleton,
      Nat.choose_self, Nat.cast_one, mul_one]
    dsimp only [Rθ]; ring
  rw [htop_eq]
  refine add_le_add le_rfl ?_
  -- For each `h ∈ Icc m₂ (A₀ - 1)`, Cauchy-Schwarz over `j ∈ Icc h A₀` (at most `A₀ + 1` terms):
  have hlow_pt : ∀ h ∈ Finset.Icc m₂ (A₀ - 1),
      ((∑ i : Fin l, ((b i).choose h : ℝ)) * (∑ j : Fin l, ((b j).choose h : ℝ))) / μθ h
        ≤ ((A₀ + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc h A₀, Rθ j * (v : ℝ) ^ (-(1 / 2 : ℝ) * ((j - h : ℕ) : ℝ)) := by
    intro h hh
    obtain ⟨hm₂_h, hh_A1⟩ := Finset.mem_Icc.mp hh
    have hh_mem : h ∈ Finset.Icc m₂ A₀ := Finset.mem_Icc.mpr ⟨hm₂_h, by omega⟩
    rw [hsum_hist h hh_mem, ← sq]
    have hcs : (∑ j ∈ Finset.Icc h A₀, (m j : ℝ) * (j.choose h : ℝ)) ^ 2
        ≤ ((Finset.Icc h A₀).card : ℝ) * ∑ j ∈ Finset.Icc h A₀, ((m j : ℝ) * (j.choose h : ℝ)) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc h A₀) (fun _ => (1 : ℝ)) (fun j => (m j : ℝ) * (j.choose h : ℝ))
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using this
    have hcard_le : ((Finset.Icc h A₀).card : ℝ) ≤ ((A₀ + 1 : ℕ) : ℝ) := by
      have : (Finset.Icc h A₀).card ≤ A₀ + 1 := by simp only [Nat.card_Icc]; omega
      exact_mod_cast this
    calc (∑ j ∈ Finset.Icc h A₀, (m j : ℝ) * (j.choose h : ℝ)) ^ 2 / μθ h
          ≤ (((Finset.Icc h A₀).card : ℝ) * ∑ j ∈ Finset.Icc h A₀, ((m j : ℝ) * (j.choose h : ℝ)) ^ 2) / μθ h :=
            div_le_div_of_nonneg_right hcs (hμ_pos h (by omega)).le
      _ ≤ (((A₀ + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc h A₀, ((m j : ℝ) * (j.choose h : ℝ)) ^ 2) / μθ h :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hμ_pos h (by omega)).le
      _ = ((A₀ + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc h A₀, (((m j : ℝ) ^ 2 / μθ j) * (((j.choose h : ℝ) ^ 2) * (μθ j / μθ h))) := by
            rw [mul_div_assoc, Finset.sum_div]
            congr 1; refine Finset.sum_congr rfl fun j hj => ?_
            have hjA : j ≤ A₀ := (Finset.mem_Icc.mp hj).2
            field_simp [(hμ_pos h (by omega)).ne', (hμ_pos j hjA).ne']
      _ ≤ ((A₀ + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc h A₀, Rθ j * (v : ℝ) ^ (-(1 / 2 : ℝ) * ((j - h : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
            obtain ⟨hhj, hjA⟩ := Finset.mem_Icc.mp hj
            exact mul_le_mul_of_nonneg_left (hratio h j hm₂_h hhj hjA) (hR_nn j hjA)
  -- Swap sums over `h ∈ Icc m₂ (A₀ - 1)` and `j ∈ Icc h A₀`, then sum the geometric series `∑_{d} v^{-d/2} ≤ 2`!
  have hgeom : ∀ k : ℕ, ∑ d ∈ Finset.range k, ((v : ℝ) ^ (-(1 / 2 : ℝ))) ^ d ≤ 2 := by
    intro k
    have hr_pos : 0 < (v : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hv_pos _
    have hr_le : (v : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      have hv4 : (4 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 4 ≤ v by omega)
      have h1 : (v : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hv4 (by norm_num)
      have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
        norm_num
      linarith
    have hge := geom_sum_eq (by linarith : (v : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 1) k
    have hrew : (((v : ℝ) ^ (-(1 / 2 : ℝ))) ^ k - 1) / ((v : ℝ) ^ (-(1 / 2 : ℝ)) - 1)
        = (1 - ((v : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) / (1 - (v : ℝ) ^ (-(1 / 2 : ℝ))) := by
      have hne1 : (v : ℝ) ^ (-(1 / 2 : ℝ)) - 1 ≠ 0 := by linarith
      have hne2 : 1 - (v : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
    have h2 : 1 / (1 - (v : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : (1 - ((v : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) / (1 - (v : ℝ) ^ (-(1 / 2 : ℝ)))
        ≤ 1 / (1 - (v : ℝ) ^ (-(1 / 2 : ℝ))) :=
      div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le k]) (by linarith)
    linarith [hge, hrew, h2, h3]
  calc ∑ h ∈ Finset.Icc m₂ (A₀ - 1),
          ((∑ i : Fin l, ((b i).choose h : ℝ)) * (∑ j : Fin l, ((b j).choose h : ℝ))) / μθ h
        ≤ ∑ h ∈ Finset.Icc m₂ (A₀ - 1),
            ((A₀ + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc h A₀, Rθ j * (v : ℝ) ^ (-(1 / 2 : ℝ) * ((j - h : ℕ) : ℝ)) :=
          Finset.sum_le_sum hlow_pt
    _ = ((A₀ + 1 : ℕ) : ℝ) * ∑ h ∈ Finset.Icc m₂ (A₀ - 1),
            ∑ j ∈ Finset.Icc m₂ A₀, if h ≤ j then Rθ j * (v : ℝ) ^ (-(1 / 2 : ℝ) * ((j - h : ℕ) : ℝ)) else 0 := by
          rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun h hh => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hh; omega
    _ = ((A₀ + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc m₂ A₀,
            Rθ j * ∑ h ∈ (Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ j),
              (v : ℝ) ^ (-(1 / 2 : ℝ) * ((j - h : ℕ) : ℝ)) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
    _ ≤ ((A₀ + 1 : ℕ) : ℝ) * (2 * (v : ℝ) ^ (-(1 / 2 : ℝ)) * Rθ A₀
          + ∑ j ∈ Finset.Icc m₂ (A₀ - 1), 2 * Rθ j) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsplit_top, Finset.sum_insert hnotmem]
          refine add_le_add ?_ (Finset.sum_le_sum fun j hj => ?_)
          · -- `j = A₀`: every `h ∈ Icc m₂ (A₀ - 1)` has `A₀ - h ≥ 1`, so factor out `v^{-1/2}`!
            have hsum_A0 : ∑ h ∈ (Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ A₀),
                (v : ℝ) ^ (-(1 / 2 : ℝ) * ((A₀ - h : ℕ) : ℝ))
                ≤ (v : ℝ) ^ (-(1 / 2 : ℝ)) * 2 := by
              have hle_sum : ∑ h ∈ (Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ A₀),
                  (v : ℝ) ^ (-(1 / 2 : ℝ) * ((A₀ - h : ℕ) : ℝ))
                  ≤ ∑ d ∈ Finset.range A₀, (v : ℝ) ^ (-(1 / 2 : ℝ)) * ((v : ℝ) ^ (-(1 / 2 : ℝ))) ^ d := by
                have hinj : Set.InjOn (fun h => A₀ - h - 1) ((Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ A₀) : Set ℕ) := by
                  intro h₁ h1 h₂ h2 heq
                  dsimp only at heq
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
                have hsub : ((Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ A₀)).image (fun h => A₀ - h - 1) ⊆ Finset.range A₀ := by
                  intro d hd; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hd
                  simp only [Finset.mem_filter, Finset.mem_Icc] at hh; exact Finset.mem_range.mpr (by omega)
                have hrew : ∑ h ∈ (Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ A₀),
                    (v : ℝ) ^ (-(1 / 2 : ℝ) * ((A₀ - h : ℕ) : ℝ))
                    = ∑ h ∈ (Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ A₀),
                        (v : ℝ) ^ (-(1 / 2 : ℝ)) * ((v : ℝ) ^ (-(1 / 2 : ℝ))) ^ (A₀ - h - 1) := by
                  refine Finset.sum_congr rfl fun h hh => ?_
                  simp only [Finset.mem_filter, Finset.mem_Icc] at hh
                  have hsub1 : A₀ - h = (A₀ - h - 1) + 1 := by omega
                  rw [hsub1, ← Real.rpow_natCast, ← Real.rpow_mul hv_pos.le, ← Real.rpow_add hv_pos]
                  congr 1; push_cast; ring
                rw [hrew, ← Finset.sum_image (g := fun h => A₀ - h - 1)
                  (f := fun d => (v : ℝ) ^ (-(1 / 2 : ℝ)) * ((v : ℝ) ^ (-(1 / 2 : ℝ))) ^ d)
                  (fun h1 hh1 h2 hh2 heq => hinj hh1 hh2 heq)]
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
              rw [← Finset.mul_sum] at hle_sum
              exact hle_sum.trans (mul_le_mul_of_nonneg_left (hgeom A₀) (Real.rpow_nonneg hv_pos.le _))
            calc Rθ A₀ * ∑ h ∈ (Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ A₀),
                    (v : ℝ) ^ (-(1 / 2 : ℝ) * ((A₀ - h : ℕ) : ℝ))
                  ≤ Rθ A₀ * ((v : ℝ) ^ (-(1 / 2 : ℝ)) * 2) := mul_le_mul_of_nonneg_left hsum_A0 (hR_nn A₀ le_rfl)
              _ = 2 * (v : ℝ) ^ (-(1 / 2 : ℝ)) * Rθ A₀ := by ring
          · -- `j ∈ Icc m₂ (A₀ - 1)`: `∑_{h ≤ j} v^{-(j-h)/2} ≤ 2`!
            have hjA : j ≤ A₀ := by have := (Finset.mem_Icc.mp hj).2; omega
            have hsum_j : ∑ h ∈ (Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ j),
                (v : ℝ) ^ (-(1 / 2 : ℝ) * ((j - h : ℕ) : ℝ)) ≤ 2 := by
              have hinj : Set.InjOn (fun h => j - h) ((Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ j) : Set ℕ) := by
                intro h₁ h1 h₂ h2 heq
                dsimp only at heq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
              have hsub : ((Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ j)).image (fun h => j - h) ⊆ Finset.range (j + 1) := by
                intro d hd; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hd
                exact Finset.mem_range.mpr (by omega)
              have hrew : ∑ h ∈ (Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ j),
                  (v : ℝ) ^ (-(1 / 2 : ℝ) * ((j - h : ℕ) : ℝ))
                  = ∑ h ∈ (Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ j),
                      ((v : ℝ) ^ (-(1 / 2 : ℝ))) ^ (j - h) := by
                refine Finset.sum_congr rfl fun h _ => ?_
                rw [← Real.rpow_natCast, ← Real.rpow_mul hv_pos.le]
              rw [hrew, ← Finset.sum_image (g := fun h => j - h)
                (f := fun d => ((v : ℝ) ^ (-(1 / 2 : ℝ))) ^ d)
                (fun h1 hh1 h2 hh2 heq => hinj hh1 hh2 heq)]
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (hgeom (j + 1))
            calc Rθ j * ∑ h ∈ (Finset.Icc m₂ (A₀ - 1)).filter (fun h => h ≤ j),
                    (v : ℝ) ^ (-(1 / 2 : ℝ) * ((j - h : ℕ) : ℝ))
                  ≤ Rθ j * 2 := mul_le_mul_of_nonneg_left hsum_j (hR_nn j hjA)
              _ = 2 * Rθ j := mul_comm _ _
    _ = 2 * ((A₀ + 1 : ℕ) : ℝ) * ((v : ℝ) ^ (-(1 / 2 : ℝ)) * Rθ A₀
          + ∑ j ∈ Finset.Icc m₂ (A₀ - 1), Rθ j) := by rw [← Finset.mul_sum]; ring


/-! ### Part 7D: Universal `G(n, M) → G(n, p)` Edge-Window Transfer -/

/-- Universal edge-window transfer from `G(n, M)` to `G(n, p)`:
if `P n` is any graph event whose `G(n, M)` probabilities lie in `[a - ε, b + ε]` uniformly over the
typical edge-count window `|M - p n * C(n,2)| ≤ L * √(p n * C(n,2))`, and `p n * C(n,2) → ∞`,
then `G(n, p)` probabilities eventually lie in `[a - 2ε, b + 2ε]`!
Works simultaneously for two-point concentration (`a = b = 1`), anti-concentration (`b = 1 - δ`),
and Gaussian CDF convergence (`a = b = Φ(x)`), with the EXACT same center `z_n`! -/
theorem v3_gnpProb_sandwich_of_gnmProb_window (p : ℕ → ℝ) (P : ∀ n, SimpleGraph (Fin n) → Prop)
    (hp0 : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hmean : Tendsto (fun n => p n * (n.choose 2 : ℝ)) atTop atTop)
    {lo hi : ℝ} (hlo_le : lo ≤ hi) (hlo_nn : 0 ≤ lo) (hhi_le1 : hi ≤ 1)
    (hwin : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ M : ℕ,
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
      lo - ε ≤ gnmProb n M (P n) ∧ gnmProb n M (P n) ≤ hi + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      lo - ε ≤ gnpProb n (p n) (P n) ∧ gnpProb n (p n) (P n) ≤ hi + ε := by
  intro ε hε
  have hL_top : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwin_prob : Tendsto (fun n => gnpProb n (p n)
      (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ))))
      atTop (𝓝 1) := by
    have hcheb : ∀ᶠ n in atTop,
        1 - 1 / (v3L n) ^ 2
          ≤ gnpProb n (p n) (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
              ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ))) := by
      filter_upwards [hp0, hmean.eventually_gt_atTop 1, hL_top.eventually_gt_atTop 2] with n ⟨h0, h1⟩ hm1 hL2
      have hdev := gnpProb_edgeCard_dev_chebyshev (n := n) h0 h1
        (show 0 < v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) by positivity)
      have hcompl : gnpProb n (p n) (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
            ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)))
          = 1 - gnpProb n (p n) (fun G => ¬(|(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
            ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)))) := by
        have := gnpProb_compl (n := n) (p n) (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
            ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)))
        linarith
      have hmono : gnpProb n (p n) (fun G => ¬(|(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
            ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ))))
          ≤ gnpProb n (p n) (fun G => v3L n * Real.sqrt (p n * (n.choose 2 : ℝ))
            ≤ |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|) :=
        gnpProb_mono h0 h1 fun G h => le_of_not_ge h
      have hvar_le : p n * (1 - p n) * (n.choose 2 : ℝ) / (v3L n * Real.sqrt (p n * (n.choose 2 : ℝ))) ^ 2
          ≤ 1 / (v3L n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        have h1mp : 1 - p n ≤ 1 := by linarith
        have hden : 0 < (v3L n) ^ 2 * (p n * (n.choose 2 : ℝ)) := by positivity
        rw [div_le_div_iff₀ hden (by positivity)]
        have : p n * (1 - p n) * (n.choose 2 : ℝ) ≤ p n * (n.choose 2 : ℝ) := by nlinarith
        nlinarith [sq_nonneg (v3L n)]
      linarith
    have hlo_t : Tendsto (fun n => 1 - 1 / (v3L n) ^ 2) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n => 1 / (v3L n) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hL_top)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t tendsto_const_nhds hcheb ?_
    filter_upwards [hp0] with n ⟨h0, h1⟩; exact gnpProb_le_one h0 h1 _
  filter_upwards [hp0, hwin (ε / 2) (by linarith),
    hwin_prob.eventually (Ioi_mem_nhds (by linarith : 1 - ε / 2 < 1))] with n ⟨h0, h1⟩ hgnm hwp
  set W : Finset ℕ := (Finset.range (n.choose 2 + 1)).filter
    (fun M => |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)))
  have hsum_all : ∑ M ∈ Finset.range (n.choose 2 + 1),
      gnpProb n (p n) (fun G => G.edgeFinset.card = M) = 1 := by
    have := gnpProb_eq_sum_gnmProb n (p n) (fun _ => True)
    rw [gnpProb_univ] at this
    rw [this]; refine Finset.sum_congr rfl fun M hM => ?_
    have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
    rw [gnmProb_univ hM_le, mul_one]
  have hsum_W : ∑ M ∈ W, gnpProb n (p n) (fun G => G.edgeFinset.card = M)
      = gnpProb n (p n) (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
          ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ))) := by
    rw [gnpProb_eq_sum_gnmProb]
    have hrew : ∀ M ∈ Finset.range (n.choose 2 + 1),
        gnpProb n (p n) (fun G => G.edgeFinset.card = M)
          * gnmProb n M (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
              ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)))
        = if M ∈ W then gnpProb n (p n) (fun G => G.edgeFinset.card = M) else 0 := by
      intro M hM
      have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
      by_cases hMW : M ∈ W
      · have hcond : |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) :=
          (Finset.mem_filter.mp hMW).2
        have hg1 : gnmProb n M (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
            ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ))) = 1 := by
          unfold gnmProb
          rw [Finset.filter_true_of_mem (fun G hG => by rw [(Finset.mem_filter.mp hG).2]; exact hcond),
            card_graphsWithEdges, div_self (Nat.cast_pos.mpr (Nat.choose_pos hM_le)).ne']
        simp only [hMW, ↓reduceIte, hg1, mul_one]
      · have hcond : ¬(|(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ))) :=
          fun h => hMW (Finset.mem_filter.mpr ⟨hM, h⟩)
        have hg0 : gnmProb n M (fun G => |(G.edgeFinset.card : ℝ) - p n * (n.choose 2 : ℝ)|
            ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ))) = 0 := by
          unfold gnmProb
          rw [Finset.filter_false_of_mem (fun G hG => by rw [(Finset.mem_filter.mp hG).2]; exact hcond),
            Finset.card_empty, Nat.cast_zero, zero_div]
        simp only [hMW, ↓reduceIte, hg0, mul_zero]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext M; simp only [Finset.mem_filter, W]; tauto
  have hsum_compl : ∑ M ∈ Finset.range (n.choose 2 + 1) \ W,
      gnpProb n (p n) (fun G => G.edgeFinset.card = M) < ε / 2 := by
    have hsplit : ∑ M ∈ Finset.range (n.choose 2 + 1), gnpProb n (p n) (fun G => G.edgeFinset.card = M)
        = (∑ M ∈ W, gnpProb n (p n) (fun G => G.edgeFinset.card = M))
          + ∑ M ∈ Finset.range (n.choose 2 + 1) \ W, gnpProb n (p n) (fun G => G.edgeFinset.card = M) :=
      (Finset.sum_sdiff (Finset.filter_subset _ _)).symm.trans (add_comm _ _)
    linarith [hsum_all, hsum_W, hwp]
  have hdecomp : gnpProb n (p n) (P n)
      = (∑ M ∈ W, gnpProb n (p n) (fun G => G.edgeFinset.card = M) * gnmProb n M (P n))
        + ∑ M ∈ Finset.range (n.choose 2 + 1) \ W,
            gnpProb n (p n) (fun G => G.edgeFinset.card = M) * gnmProb n M (P n) := by
    rw [gnpProb_eq_sum_gnmProb]
    exact (Finset.sum_sdiff (Finset.filter_subset _ _)).symm.trans (add_comm _ _)
  have hW_nn : ∀ M, 0 ≤ gnpProb n (p n) (fun G => G.edgeFinset.card = M) := fun M => gnpProb_nonneg h0 h1 _
  have hgnm_nn : ∀ M, 0 ≤ gnmProb n M (P n) := fun M => gnmProb_nonneg n M (P n)
  rw [hdecomp]
  constructor
  · have h1_lo : (lo - ε / 2) * ∑ M ∈ W, gnpProb n (p n) (fun G => G.edgeFinset.card = M)
        ≤ ∑ M ∈ W, gnpProb n (p n) (fun G => G.edgeFinset.card = M) * gnmProb n M (P n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun M hM => ?_
      have hb := (hgnm M (Finset.mem_filter.mp hM).2).1
      rw [mul_comm (lo - ε / 2)]; exact mul_le_mul_of_nonneg_left hb (hW_nn M)
    have h2_lo : 0 ≤ ∑ M ∈ Finset.range (n.choose 2 + 1) \ W,
        gnpProb n (p n) (fun G => G.edgeFinset.card = M) * gnmProb n M (P n) :=
      Finset.sum_nonneg fun M _ => mul_nonneg (hW_nn M) (hgnm_nn M)
    have hW_le1 : ∑ M ∈ W, gnpProb n (p n) (fun G => G.edgeFinset.card = M) ≤ 1 := by
      rw [hsum_W]; exact gnpProb_le_one h0 h1 _
    have hprod_lo : lo - ε ≤ (lo - ε / 2) * ∑ M ∈ W, gnpProb n (p n) (fun G => G.edgeFinset.card = M) := by
      have hlo1 : lo ≤ 1 := hlo_le.trans hhi_le1
      rw [hsum_W] at *
      nlinarith
    linarith
  · have h1_hi : ∑ M ∈ W, gnpProb n (p n) (fun G => G.edgeFinset.card = M) * gnmProb n M (P n)
        ≤ (hi + ε / 2) * ∑ M ∈ W, gnpProb n (p n) (fun G => G.edgeFinset.card = M) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun M hM => ?_
      have hb := (hgnm M (Finset.mem_filter.mp hM).2).2
      rw [mul_comm (hi + ε / 2)]; exact mul_le_mul_of_nonneg_left hb (hW_nn M)
    have h2_hi : ∑ M ∈ Finset.range (n.choose 2 + 1) \ W,
        gnpProb n (p n) (fun G => G.edgeFinset.card = M) * gnmProb n M (P n) ≤ ε / 2 := by
      calc _ ≤ ∑ M ∈ Finset.range (n.choose 2 + 1) \ W,
              gnpProb n (p n) (fun G => G.edgeFinset.card = M) * 1 :=
            Finset.sum_le_sum fun M hM => by
              have hM_le : M ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp hM).1)
              exact mul_le_mul_of_nonneg_left (gnmProb_le_one hM_le (P n)) (hW_nn M)
        _ = ∑ M ∈ Finset.range (n.choose 2 + 1) \ W, gnpProb n (p n) (fun G => G.edgeFinset.card = M) := by
            simp only [mul_one]
        _ ≤ ε / 2 := hsum_compl.le
    have hW_le1 : ∑ M ∈ W, gnpProb n (p n) (fun G => G.edgeFinset.card = M) ≤ 1 := by
      rw [hsum_W]; exact gnpProb_le_one h0 h1 _
    have hhi_nn : 0 ≤ hi + ε / 2 := by linarith
    have hprod_hi : (hi + ε / 2) * ∑ M ∈ W, gnpProb n (p n) (fun G => G.edgeFinset.card = M) ≤ hi + ε / 2 := by
      nlinarith
    linarith


/-! ### Part 7E: Sharp Stein Tilt Expansion (`v3SaddleNu_stein_asymp`) -/

/-- Elementary Taylor remainder of `exp u` of order 2: `|exp u - 1 - u| ≤ u^2 * exp |u|` for all `u : ℝ`. -/
theorem v3_abs_exp_sub_one_sub_le (u : ℝ) : |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp t - 1 - t ∧ Real.exp t - 1 - t ≤ t ^ 2 * Real.exp t := by
    intro t ht
    constructor
    · linarith [Real.add_one_le_exp t]
    · let k : ℝ → ℝ := fun x => (1 + x) * Real.exp (-x) + x ^ 2 / 2 - 1
      have hk_deriv : ∀ x : ℝ, HasDerivAt k (x * (1 - Real.exp (-x))) x := fun x => by
        have h1' : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
        have h2' : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_id x).neg.exp
        have h3' : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
          convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
        have h4' := ((h1'.mul h2').add h3').sub_const 1
        convert h4' using 1; ring
      have hk_mono : MonotoneOn k (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hk_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hk_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hk_deriv x).deriv]
            have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
            have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            exact mul_nonneg hx0 (by linarith))
      have hk0 : k 0 ≤ k t := hk_mono (by simp) ht ht
      have hk0_eq : k 0 = 0 := by dsimp only [k]; simp
      have hmul := mul_le_mul_of_nonneg_right (show 0 ≤ k t by linarith) (Real.exp_pos t).le
      dsimp only [k] at hmul
      have hcancel : ((1 + t) * Real.exp (-t) + t ^ 2 / 2 - 1) * Real.exp t
          = 1 + t + t ^ 2 / 2 * Real.exp t - Real.exp t := by
        have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
        linear_combination (1 + t) * this
      have ht2_nn : 0 ≤ t ^ 2 * Real.exp t := by positivity
      linarith
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, abs_of_nonneg (h1 u hu).1]; exact (h1 u hu).2
  · push Not at hu
    set t := -u
    have ht : 0 ≤ t := by linarith
    rw [abs_of_neg hu]
    have hlo : 0 ≤ Real.exp (-t) - 1 + t := by linarith [Real.add_one_le_exp (-t)]
    have hhi : Real.exp (-t) - 1 + t ≤ t ^ 2 / 2 := by
      linarith [exp_neg_le_one_sub_add_sq_div_two ht]
    have h1et : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hrew : Real.exp u - 1 - u = Real.exp (-t) - 1 + t := by dsimp only [t]; ring_nf
    rw [hrew, abs_of_nonneg hlo]
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have hrew2 : (-u) ^ 2 = u ^ 2 := by ring
    dsimp only [t] at hhi ht2_nn h1et ⊢
    nlinarith [hhi, h1et, ht2_nn, hrew2]

/-- Elementary Taylor remainder of `exp u` of order 3: `|exp u - 1 - u - u^2/2| ≤ |u|^3 * exp |u|` for all `u : ℝ`. -/
theorem v3_abs_exp_sub_quad_le (u : ℝ) : |Real.exp u - 1 - u - u ^ 2 / 2| ≤ |u| ^ 3 * Real.exp |u| := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    let f : ℝ → ℝ := fun x => Real.exp x - 1 - x - x ^ 2 / 2
    let g : ℝ → ℝ := fun x => x ^ 3 * Real.exp x - f x
    have hf_d : ∀ x : ℝ, HasDerivAt f (Real.exp x - 1 - x) x := fun x => by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp x - 1 - x) (Real.exp x - 1) x :=
        ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      exact h1.sub h2
    have hf_nn : 0 ≤ f u := by
      have hm : MonotoneOn f (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hf_d x).continuousAt.continuousWithinAt)
          (fun x _ => (hf_d x).differentiableAt.differentiableWithinAt)
          (fun x _ => by rw [(hf_d x).deriv]; linarith [Real.add_one_le_exp x])
      have := hm (by simp) hu hu
      have hf0 : f 0 = 0 := by dsimp only [f]; simp
      linarith
    have hg_d : ∀ x : ℝ, HasDerivAt g ((x ^ 3 + 3 * x ^ 2) * Real.exp x - (Real.exp x - 1 - x)) x := fun x => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 3 * Real.exp x) ((x ^ 3 + 3 * x ^ 2) * Real.exp x) x := by
        have := (hasDerivAt_pow 3 x).mul (Real.hasDerivAt_exp x)
        convert this using 1; ring
      exact h1.sub (hf_d x)
    have hg_nn : 0 ≤ g u := by
      have hm : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hg_d x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_d x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hg_d x).deriv]
            have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
            have hab := v3_abs_exp_sub_one_sub_le x
            rw [abs_of_nonneg hx0, abs_of_nonneg (by linarith [Real.add_one_le_exp x])] at hab
            have h3 : 0 ≤ x ^ 3 * Real.exp x := by positivity
            have h2 : 0 ≤ x ^ 2 * Real.exp x := by positivity
            linarith)
      have := hm (by simp) hu hu
      have hg0 : g 0 = 0 := by dsimp only [g, f]; simp
      linarith
    rw [abs_of_nonneg hf_nn]; dsimp only [g, f] at hg_nn ⊢; linarith
  · push Not at hu
    set t := -u
    have ht : 0 ≤ t := by linarith
    rw [abs_of_neg hu]
    let h : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
    have hh_d : ∀ x : ℝ, HasDerivAt h (Real.exp (-x) - 1 + x) x := fun x => by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id x).const_sub 1
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by simpa using (hasDerivAt_id x).neg.exp
      convert (h1.add h2).sub h3 using 1; ring
    have hh_nn : 0 ≤ h t := by
      have hm : MonotoneOn h (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hh_d x).continuousAt.continuousWithinAt)
          (fun x _ => (hh_d x).differentiableAt.differentiableWithinAt)
          (fun x _ => by rw [(hh_d x).deriv]; linarith [Real.add_one_le_exp (-x)])
      have := hm (by simp) ht ht
      have h0 : h 0 = 0 := by dsimp only [h]; simp
      linarith
    let k : ℝ → ℝ := fun x => x ^ 3 / 6 - h x
    have hk_d : ∀ x : ℝ, HasDerivAt k (x ^ 2 / 2 - (Real.exp (-x) - 1 + x)) x := fun x => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (x ^ 2 / 2) x := by
        convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
      exact h1.sub (hh_d x)
    have hk_nn : 0 ≤ k t := by
      have hm : MonotoneOn k (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hk_d x).continuousAt.continuousWithinAt)
          (fun x _ => (hk_d x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hk_d x).deriv]
            have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
            linarith [exp_neg_le_one_sub_add_sq_div_two hx0])
      have := hm (by simp) ht ht
      have k0 : k 0 = 0 := by dsimp only [k, h]; simp
      linarith
    have hrew : Real.exp u - 1 - u - u ^ 2 / 2 = -h t := by dsimp only [h, t]; ring_nf
    rw [hrew, abs_neg, abs_of_nonneg hh_nn]
    have h1et : 1 ≤ Real.exp t := Real.one_le_exp ht
    have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht 3
    dsimp only [k] at hk_nn
    nlinarith [hk_nn, h1et, ht3_nn]

/-- Monotonicity of `ν ↦ finMean A₀ (tiltedPMF A₀ ν q)` on `(0, ∞)`. -/
theorem strictMonoOn_finMean_tiltedPMF {A₀ : ℕ} (hA : 1 ≤ A₀) (q : ℝ) :
    StrictMonoOn (fun ν : ℝ => finMean A₀ (tiltedPMF A₀ ν q)) (Set.Ioi 0) := by
  have hmono_exp : StrictMono (fun t : ℝ => finMean A₀ (tiltedPMF A₀ (Real.exp t) q)) :=
    strictMono_of_deriv_pos fun t => by
      rw [(hasDerivAt_finMean_tiltedPMF_exp A₀ q t).deriv]
      exact finVariance_tiltedPMF_pos hA (Real.exp_pos t) q
  intro ν₁ h₁ ν₂ h₂ hlt
  have hlog : Real.log ν₁ < Real.log ν₂ := Real.log_lt_log h₁ hlt
  have := hmono_exp hlog
  dsimp only at this ⊢; rwa [Real.exp_log h₁, Real.exp_log h₂] at this

/-- Direct mode localization for `ν = v3SaddleNu A₀ q s'` via `strictMonoOn_finMean_tiltedPMF`! -/
theorem exists_v3Saddle_mode_localized {A₀ : ℕ} (hA : 1 ≤ A₀) {q s' : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (hs'_lo : 200 / q ≤ s') (hs'_hi : s' + 300 / Real.sqrt q + 2 ≤ (A₀ : ℝ)) :
    let ν := v3SaddleNu A₀ q s'
    ∃ a₀ : ℕ, a₀ ≤ A₀
      ∧ (∀ j < a₀, tiltedWeight ν q j ≤ tiltedWeight ν q (j + 1))
      ∧ (∀ j, a₀ ≤ j → j < A₀ → tiltedWeight ν q (j + 1) ≤ tiltedWeight ν q j)
      ∧ 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ)
      ∧ a₀ + ⌊4 * (1 / Real.sqrt q)⌋₊ + 1 ≤ A₀
      ∧ |(a₀ : ℝ) - s'| ≤ 260 / Real.sqrt q := by
  intro ν
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq_le : Real.sqrt q ≤ 1 / 100 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
  have hinv_ge100 : (100 : ℝ) ≤ 1 / Real.sqrt q := by
    rw [le_div_iff₀ hsq_pos]; linarith
  have hinv_sq : (1 / Real.sqrt q) ^ 2 = 1 / q := by rw [div_pow, one_pow, Real.sq_sqrt hq0.le]
  have hs'_pos : 0 < s' := lt_of_lt_of_le (by positivity) hs'_lo
  have hs'_lt_A : s' < (A₀ : ℝ) := by linarith [div_pos (by norm_num : (0 : ℝ) < 300) hsq_pos]
  have hν_spec := v3SaddleNu_spec hA q hs'_pos hs'_lt_A
  have hν_pos : 0 < ν := hν_spec.1
  have hmode_exact : ∀ m : ℕ, 100 * (1 / Real.sqrt q) ^ 2 ≤ (m : ℝ) → m + ⌊4 * (1 / Real.sqrt q)⌋₊ + 1 ≤ A₀ →
      let νm := (m : ℝ) * Real.exp (q * (m : ℝ))
      0 < νm
      ∧ (∀ j < m, tiltedWeight νm q j ≤ tiltedWeight νm q (j + 1))
      ∧ (∀ j, m ≤ j → j < A₀ → tiltedWeight νm q (j + 1) ≤ tiltedWeight νm q j)
      ∧ |finMean A₀ (tiltedPMF A₀ νm q) - (m : ℝ)| ≤ 240 * (1 / Real.sqrt q) := by
    intro m hm_lo hm_hi νm
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lo
    have hνm_pos : 0 < νm := mul_pos hm_pos (Real.exp_pos _)
    have hstep_ratio : ∀ j : ℕ, tiltedWeight νm q (j + 1)
        = (((m : ℝ) / ((j + 1 : ℕ) : ℝ)) * Real.exp (q * ((m : ℝ) - (j : ℝ)))) * tiltedWeight νm q j := by
      intro j; unfold tiltedWeight
      have hch : ((j + 1).choose 2 : ℝ) = (j.choose 2 : ℝ) + (j : ℝ) := by
        exact_mod_cast (show (j + 1).choose 2 = j.choose 2 + j by rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm])
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, hch]
      have hexp : Real.exp (-q * ((j.choose 2 : ℝ) + (j : ℝ))) = Real.exp (-q * (j.choose 2 : ℝ)) * Real.exp (-q * (j : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (q * (m : ℝ)) * Real.exp (-q * (j : ℝ)) = Real.exp (q * ((m : ℝ) - (j : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; dsimp only [νm]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      calc νm ^ j * ((m : ℝ) * Real.exp (q * (m : ℝ))) / (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ))
              * (Real.exp (-q * (j.choose 2 : ℝ)) * Real.exp (-q * (j : ℝ)))
            = ((m : ℝ) / ((j + 1 : ℕ) : ℝ)) * (Real.exp (q * (m : ℝ)) * Real.exp (-q * (j : ℝ)))
                * (νm ^ j / (j.factorial : ℝ) * Real.exp (-q * (j.choose 2 : ℝ))) := by field_simp [hj1, hfac]
        _ = _ := by rw [hexp2]
    have hinc_m : ∀ j < m, tiltedWeight νm q j ≤ tiltedWeight νm q (j + 1) := by
      intro j hj
      rw [hstep_ratio j]
      have h1 : (1 : ℝ) ≤ (m : ℝ) / ((j + 1 : ℕ) : ℝ) :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast (show j + 1 ≤ m by omega))
      have h2 : (1 : ℝ) ≤ Real.exp (q * ((m : ℝ) - (j : ℝ))) :=
        Real.one_le_exp (mul_nonneg hq0.le (sub_nonneg.mpr (by exact_mod_cast hj.le)))
      have hprod : 1 ≤ ((m : ℝ) / ((j + 1 : ℕ) : ℝ)) * Real.exp (q * ((m : ℝ) - (j : ℝ))) := by nlinarith
      have hw : 0 ≤ tiltedWeight νm q j := (tiltedWeight_pos hνm_pos q j).le
      nlinarith
    have hdec_m : ∀ j, m ≤ j → j < A₀ → tiltedWeight νm q (j + 1) ≤ tiltedWeight νm q j := by
      intro j hj _
      rw [hstep_ratio j]
      have h1 : (m : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast (show m ≤ j + 1 by omega))
      have h2 : Real.exp (q * ((m : ℝ) - (j : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq0.le (sub_nonpos.mpr (by exact_mod_cast hj)))
      have hprod : ((m : ℝ) / ((j + 1 : ℕ) : ℝ)) * Real.exp (q * ((m : ℝ) - (j : ℝ))) ≤ 1 := by
        nlinarith [div_nonneg hm_pos.le (show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by positivity), Real.exp_pos (q * ((m : ℝ) - (j : ℝ)))]
      have hw : 0 ≤ tiltedWeight νm q j := (tiltedWeight_pos hνm_pos q j).le
      nlinarith
    have hfl1 : ⌊1 / Real.sqrt q⌋₊ ≤ ⌊4 * (1 / Real.sqrt q)⌋₊ := Nat.floor_mono (by linarith [div_pos one_pos hsq_pos])
    have hmom := tiltedPMF_moments_and_peak hνm_pos hq0 hq1 (by omega) hinc_m hdec_m hm_lo (by omega)
    exact ⟨hνm_pos, hinc_m, hdec_m, hmom.2.2.2.2.1⟩
  set m_lo := Nat.floor (s' - 250 / Real.sqrt q)
  set m_hi := Nat.ceil (s' + 250 / Real.sqrt q)
  have hm_lo_ge : s' - 250 / Real.sqrt q - 1 ≤ (m_lo : ℝ) := by linarith [Nat.lt_floor_add_one (s' - 250 / Real.sqrt q)]
  have hm_lo_le : (m_lo : ℝ) ≤ s' - 250 / Real.sqrt q := Nat.floor_le (by
    have : 250 / Real.sqrt q ≤ 200 / q := by
      rw [div_le_div_iff₀ hsq_pos hq0]; nlinarith [hsq_le, Real.sq_sqrt hq0.le]
    linarith)
  have hm_hi_ge : s' + 250 / Real.sqrt q ≤ (m_hi : ℝ) := Nat.le_ceil _
  have hm_hi_le : (m_hi : ℝ) ≤ s' + 250 / Real.sqrt q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hm_lo_100 : 100 * (1 / Real.sqrt q) ^ 2 ≤ (m_lo : ℝ) := by
    rw [hinv_sq]
    have h1 : 250 / Real.sqrt q + 1 ≤ 100 / q := by
      have ha : 250 / Real.sqrt q ≤ 50 / q := by
        rw [div_le_div_iff₀ hsq_pos hq0]; nlinarith [hsq_le, Real.sq_sqrt hq0.le]
      have hb : (1 : ℝ) ≤ 50 / q := by rw [le_div_iff₀ hq0]; linarith
      linarith [ha, hb, show 50 / q + 50 / q = 100 / q by ring]
    linarith [hs'_lo, hm_lo_ge, h1, show 100 * (1 / q) = 100 / q by ring, show 100 / q + 100 / q = 200 / q by ring]
  have hm_hi_100 : 100 * (1 / Real.sqrt q) ^ 2 ≤ (m_hi : ℝ) := by
    have : (m_lo : ℝ) ≤ (m_hi : ℝ) := by linarith [div_pos (by norm_num : (0 : ℝ) < 250) hsq_pos]
    linarith
  have hm_hi_A : m_hi + ⌊4 * (1 / Real.sqrt q)⌋₊ + 1 ≤ A₀ := by
    have hfl : (⌊4 * (1 / Real.sqrt q)⌋₊ : ℝ) ≤ 4 / Real.sqrt q := by
      calc (⌊4 * (1 / Real.sqrt q)⌋₊ : ℝ) ≤ 4 * (1 / Real.sqrt q) := Nat.floor_le (by positivity)
        _ = 4 / Real.sqrt q := by ring
    have hreal : (m_hi : ℝ) + (⌊4 * (1 / Real.sqrt q)⌋₊ : ℝ) + 1 ≤ (A₀ : ℝ) := by
      linarith [hs'_hi, hm_hi_le, hfl, hinv_ge100,
        show 250 / Real.sqrt q = 250 * (1 / Real.sqrt q) by ring,
        show 4 / Real.sqrt q = 4 * (1 / Real.sqrt q) by ring,
        show 300 / Real.sqrt q = 300 * (1 / Real.sqrt q) by ring]
    exact_mod_cast hreal
  have hm_lo_A : m_lo + ⌊4 * (1 / Real.sqrt q)⌋₊ + 1 ≤ A₀ := by
    have : m_lo ≤ m_hi := by exact_mod_cast (show (m_lo : ℝ) ≤ (m_hi : ℝ) by linarith [div_pos (by norm_num : (0 : ℝ) < 250) hsq_pos])
    omega
  have hlo_m := hmode_exact m_lo hm_lo_100 hm_lo_A
  have hhi_m := hmode_exact m_hi hm_hi_100 hm_hi_A
  set ν_lo := (m_lo : ℝ) * Real.exp (q * (m_lo : ℝ))
  set ν_hi := (m_hi : ℝ) * Real.exp (q * (m_hi : ℝ))
  have hν_gt_lo : ν_lo < ν := by
    have hfm_lt : finMean A₀ (tiltedPMF A₀ ν_lo q) < finMean A₀ (tiltedPMF A₀ ν q) := by
      rw [hν_spec.2]
      have h1 := (abs_le.mp hlo_m.2.2.2).2
      linarith [hm_lo_le, hinv_ge100, h1, show 250 / Real.sqrt q = 250 * (1 / Real.sqrt q) by ring]
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with h | hlt
    · rw [h] at hfm_lt; exact lt_irrefl _ hfm_lt
    · have := strictMonoOn_finMean_tiltedPMF hA q hν_pos hlo_m.1 hlt; linarith
  have hν_lt_hi : ν < ν_hi := by
    have hfm_lt : finMean A₀ (tiltedPMF A₀ ν q) < finMean A₀ (tiltedPMF A₀ ν_hi q) := by
      rw [hν_spec.2]
      have h1 := (abs_le.mp hhi_m.2.2.2).1
      linarith [hm_hi_ge, hinv_ge100, h1, show 250 / Real.sqrt q = 250 * (1 / Real.sqrt q) by ring]
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with h | hlt
    · rw [h] at hfm_lt; exact lt_irrefl _ hfm_lt
    · have := strictMonoOn_finMean_tiltedPMF hA q hhi_m.1 hν_pos hlt; linarith
  obtain ⟨a₀, ha₀_le, hinc, hdec⟩ := exists_tiltedMode A₀ hν_pos hq0.le
  have hstep_mono : ∀ {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂), u₁ < u₂ → ∀ j : ℕ,
      tiltedWeight u₁ q j ≤ tiltedWeight u₁ q (j + 1) → tiltedWeight u₂ q j < tiltedWeight u₂ q (j + 1) := by
    intro u₁ u₂ hu₁ hu₂ hlt j hle
    have hlog := log_tiltedWeight_step hu₁ q j
    have hlog2 := log_tiltedWeight_step hu₂ q j
    have hw1 : 0 < tiltedWeight u₁ q j := tiltedWeight_pos hu₁ q j
    have hw1' : 0 < tiltedWeight u₁ q (j + 1) := tiltedWeight_pos hu₁ q (j + 1)
    have hw2 : 0 < tiltedWeight u₂ q j := tiltedWeight_pos hu₂ q j
    have hw2' : 0 < tiltedWeight u₂ q (j + 1) := tiltedWeight_pos hu₂ q (j + 1)
    have h0 : 0 ≤ Real.log (tiltedWeight u₁ q (j + 1)) - Real.log (tiltedWeight u₁ q j) := by
      linarith [Real.log_le_log hw1 hle]
    have hlu : Real.log u₁ < Real.log u₂ := Real.log_lt_log hu₁ hlt
    exact (Real.log_lt_log_iff hw2 hw2').mp (by linarith)
  have hstep_anti : ∀ {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂), u₁ < u₂ → ∀ j : ℕ,
      tiltedWeight u₂ q (j + 1) ≤ tiltedWeight u₂ q j → tiltedWeight u₁ q (j + 1) < tiltedWeight u₁ q j := by
    intro u₁ u₂ hu₁ hu₂ hlt j hle
    have hlog := log_tiltedWeight_step hu₁ q j
    have hlog2 := log_tiltedWeight_step hu₂ q j
    have hw1 : 0 < tiltedWeight u₁ q j := tiltedWeight_pos hu₁ q j
    have hw1' : 0 < tiltedWeight u₁ q (j + 1) := tiltedWeight_pos hu₁ q (j + 1)
    have hw2 : 0 < tiltedWeight u₂ q j := tiltedWeight_pos hu₂ q j
    have hw2' : 0 < tiltedWeight u₂ q (j + 1) := tiltedWeight_pos hu₂ q (j + 1)
    have h0 : Real.log (tiltedWeight u₂ q (j + 1)) - Real.log (tiltedWeight u₂ q j) ≤ 0 := by
      linarith [Real.log_le_log hw2' hle]
    have hlu : Real.log u₁ < Real.log u₂ := Real.log_lt_log hu₁ hlt
    exact (Real.log_lt_log_iff hw1' hw1).mp (by linarith)
  have ha₀_ge_lo : m_lo ≤ a₀ := by
    by_contra hlt; push Not at hlt
    have h1 := hstep_mono hlo_m.1 hν_pos hν_gt_lo a₀ (hlo_m.2.1 a₀ hlt)
    have h2 := hdec a₀ le_rfl (by omega)
    linarith
  have ha₀_le_hi : a₀ ≤ m_hi := by
    by_contra hlt; push Not at hlt
    have h1 := hstep_anti hν_pos hhi_m.1 hν_lt_hi (a₀ - 1) (hhi_m.2.2.1 (a₀ - 1) (by omega) (by omega))
    have h2 := hinc (a₀ - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a₀)] at h1 h2
    linarith
  refine ⟨a₀, ha₀_le, hinc, hdec, ?_, by omega, ?_⟩
  · have : (m_lo : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀_ge_lo
    linarith [hm_lo_100]
  · have h1 : (m_lo : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀_ge_lo
    have h2 : (a₀ : ℝ) ≤ (m_hi : ℝ) := by exact_mod_cast ha₀_le_hi
    rw [abs_le]; constructor <;> linarith [hm_lo_ge, hm_hi_le, hinv_ge100,
      show 250 / Real.sqrt q = 250 * (1 / Real.sqrt q) by ring,
      show 260 / Real.sqrt q = 260 * (1 / Real.sqrt q) by ring]

/-- Elementary 2nd-order log bound: `|Real.log (1 + u) - u| ≤ u ^ 2` for `|u| ≤ 1 / 2`. -/
theorem abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ u ^ 2 := by
  have h1u_pos : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have hhi : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
  have hlo : u - u ^ 2 ≤ Real.log (1 + u) := by
    by_cases h0 : 0 ≤ u
    · have h1m : 1 - u / (1 + u) = 1 / (1 + u) := by field_simp [h1u_pos.ne']; ring
      have hge := log_one_sub_le (show u / (1 + u) < 1 by rw [div_lt_one h1u_pos]; linarith)
      rw [h1m, Real.log_div one_ne_zero h1u_pos.ne', Real.log_one, zero_sub] at hge
      have hsub : u - u ^ 2 ≤ u / (1 + u) := by rw [le_div_iff₀ h1u_pos]; nlinarith [sq_nonneg u]
      linarith
    · push Not at h0
      have h := le_log_one_sub_quad (show 0 ≤ -u by linarith) (by linarith [(abs_le.mp hu).1])
      rw [show 1 - (-u) = 1 + u by ring, neg_sq] at h
      linarith
  rw [abs_le]; constructor <;> linarith [sq_nonneg u]

set_option maxHeartbeats 1600000 in
/-- Sharp Stein expansion for the capped tilted saddle parameter `ν = v3SaddleNu A₀ q s'` and
tilted variance `finVariance A₀ (tiltedPMF A₀ ν q)`:
for `0 < q ≤ 10^{-16}`, `1000 / q ≤ s'`, `s' + 1 / q ≤ A₀`:
1. `|finVariance A₀ π - 1 / q| ≤ 10^10 / √q + 10^4 / (q^2 * s')`
2. `|Real.log ν - (q * s' + Real.log s' - q / 2)| ≤ 10^11 * (q * √q) + 10^5 / s'`! -/
theorem v3SaddleNu_stein_asymp {A₀ : ℕ} (hA : 1 ≤ A₀) {q s' : ℝ}
    (hq0 : 0 < q) (hq_hi : q ≤ (10 : ℝ) ^ (-16 : ℤ))
    (hs'_lo : 1000 / q ≤ s') (hs'_hi : s' + 1 / q ≤ (A₀ : ℝ)) :
    let ν := v3SaddleNu A₀ q s'
    let π := tiltedPMF A₀ ν q
    |finVariance A₀ π - 1 / q| ≤ (10 : ℝ) ^ 10 / Real.sqrt q + (10 : ℝ) ^ 4 / (q ^ 2 * s')
    ∧ |Real.log ν - (q * s' + Real.log s' - q / 2)|
        ≤ (10 : ℝ) ^ 11 * (q * Real.sqrt q) + (10 : ℝ) ^ 5 / s' := by
  intro ν π
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq_le : Real.sqrt q ≤ (10 : ℝ) ^ (-8 : ℤ) := by
    rw [Real.sqrt_le_iff]; constructor; · norm_num
    calc q ≤ (10 : ℝ) ^ (-16 : ℤ) := hq_hi
      _ = ((10 : ℝ) ^ (-8 : ℤ)) ^ 2 := by norm_num
  have hq_le10000 : q ≤ 1 / 10000 := hq_hi.trans (by norm_num)
  have hs'_pos : 0 < s' := lt_of_lt_of_le (by positivity) hs'_lo
  have hs'_hi300 : s' + 300 / Real.sqrt q + 2 ≤ (A₀ : ℝ) := by
    have h1 : 300 / Real.sqrt q + 2 ≤ 1 / q := by
      have h2 : 300 / Real.sqrt q ≤ 1 / (2 * q) := by
        have hsq8 : Real.sqrt q ≤ 1 / 10 ^ 8 := by simpa using hsq_le
        rw [div_le_div_iff₀ hsq_pos (by positivity)]; nlinarith [hsq8, Real.sq_sqrt hq0.le]
      have h3 : (2 : ℝ) ≤ 1 / (2 * q) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith [show 1 / (2 * q) + 1 / (2 * q) = 1 / q by ring]
    linarith
  have hs'_lt_A : s' < (A₀ : ℝ) := by linarith [div_pos (by norm_num : (0 : ℝ) < 1) hq0]
  have hν_spec := v3SaddleNu_spec hA q hs'_pos hs'_lt_A
  have hν_pos : 0 < ν := hν_spec.1
  have hmean_eq : finMean A₀ π = s' := hν_spec.2
  have hsum1 : ∑ j ∈ Finset.range (A₀ + 1), π j = 1 := tiltedPMF_sum_eq_one A₀ hν_pos q
  have hπ_nn : ∀ j, 0 ≤ π j := tiltedPMF_nonneg A₀ hν_pos q
  obtain ⟨a₀, ha₀_le, hinc, hdec, ha₀_lo, ha₀_hi, ha₀_dist⟩ :=
    exists_v3Saddle_mode_localized hA hq0 hq_le10000
      (by linarith [hs'_lo, show 1000 / q = 200 / q + 800 / q by ring, div_pos (by norm_num : (0 : ℝ) < 800) hq0]) hs'_hi300
  have hfl1 : ⌊1 / Real.sqrt q⌋₊ ≤ ⌊4 * (1 / Real.sqrt q)⌋₊ := Nat.floor_mono (by linarith [div_pos one_pos hsq_pos])
  have hmom := tiltedPMF_moments_and_peak hν_pos hq0 hq_le10000 ha₀_le hinc hdec ha₀_lo (by omega)
  have hmgf := tiltedPMF_exp_quad_mgf_le hν_pos hq0 hq_le10000 ha₀_le hinc hdec ha₀_lo (by omega)
  have hvar_nn : 0 ≤ finVariance A₀ π := Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hπ_nn j)
  have hvar_le : finVariance A₀ π ≤ 960 / q := by
    have h1 := hmom.2.2.2.2.2.1
    rwa [div_pow, one_pow, Real.sq_sqrt hq0.le, mul_one_div] at h1
  have hcent1 : ∑ j ∈ Finset.range (A₀ + 1), ((j : ℝ) - s') * π j = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one]
    change finMean A₀ π - s' = 0; linarith
  have hcent2 : ∑ j ∈ Finset.range (A₀ + 1), ((j : ℝ) - s') ^ 2 * π j = finVariance A₀ π := by
    unfold finVariance; rw [hmean_eq]
  have hcent_j2 : ∑ j ∈ Finset.range (A₀ + 1), (j : ℝ) * ((j : ℝ) - s') * π j = finVariance A₀ π := by
    rw [← hcent2]
    have hdiff : ∑ j ∈ Finset.range (A₀ + 1), (j : ℝ) * ((j : ℝ) - s') * π j
        - ∑ j ∈ Finset.range (A₀ + 1), ((j : ℝ) - s') ^ 2 * π j
        = s' * ∑ j ∈ Finset.range (A₀ + 1), ((j : ℝ) - s') * π j := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hcent1, mul_zero] at hdiff; linarith only [hdiff]
  have hq_abs_le : ∀ j : ℕ, q * |(j : ℝ) - s'| ≤ (q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2 + 1 := by
    intro j
    have htri : |(j : ℝ) - s'| ≤ |(j : ℝ) - (a₀ : ℝ)| + 260 / Real.sqrt q := by
      have := abs_add_le ((j : ℝ) - (a₀ : ℝ)) ((a₀ : ℝ) - s')
      rw [show (j : ℝ) - (a₀ : ℝ) + ((a₀ : ℝ) - s') = (j : ℝ) - s' by ring] at this; linarith
    have hq_260 : q * (260 / Real.sqrt q) = 260 * Real.sqrt q := by
      have : q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq0.le).symm
      field_simp [hsq_pos.ne']; linarith
    have ham : |(j : ℝ) - (a₀ : ℝ)| ≤ (1 / 8 : ℝ) * ((j : ℝ) - (a₀ : ℝ)) ^ 2 + 2 := by
      nlinarith only [sq_nonneg (|(j : ℝ) - (a₀ : ℝ)| - 4), sq_abs ((j : ℝ) - (a₀ : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left (htri.trans (by linarith : |(j : ℝ) - (a₀ : ℝ)| + 260 / Real.sqrt q
      ≤ (1 / 8 : ℝ) * ((j : ℝ) - (a₀ : ℝ)) ^ 2 + 2 + 260 / Real.sqrt q)) hq0.le
    have hsmall : 2 * q + 260 * Real.sqrt q ≤ 1 := by
      have hsq8 : Real.sqrt q ≤ 1 / 10 ^ 8 := by simpa using hsq_le
      linarith only [hq_le10000, hsq8]
    linarith [hmul, hq_260, hsmall]
  have hM2_le : ∑ j ∈ Finset.range (A₀ + 1), π j * ((q * ((j : ℝ) - s')) ^ 2 * Real.exp (q * |(j : ℝ) - s'|))
      ≤ 10 ^ 6 * q := by
    have hpt : ∀ j : ℕ, (q * ((j : ℝ) - s')) ^ 2 * Real.exp (q * |(j : ℝ) - s'|)
        ≤ 6 * 10 ^ 5 * q * Real.exp ((q / 4) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by
      intro j
      have htri : ((j : ℝ) - s') ^ 2 ≤ 2 * ((j : ℝ) - (a₀ : ℝ)) ^ 2 + 2 * (260 / Real.sqrt q) ^ 2 := by
        have h1 : ((j : ℝ) - s') ^ 2 ≤ (|(j : ℝ) - (a₀ : ℝ)| + 260 / Real.sqrt q) ^ 2 := by
          rw [← sq_abs ((j : ℝ) - s')]
          have habs : |(j : ℝ) - s'| ≤ |(j : ℝ) - (a₀ : ℝ)| + 260 / Real.sqrt q := by
            have := abs_add_le ((j : ℝ) - (a₀ : ℝ)) ((a₀ : ℝ) - s')
            rw [show (j : ℝ) - (a₀ : ℝ) + ((a₀ : ℝ) - s') = (j : ℝ) - s' by ring] at this; linarith
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have : 0 ≤ (|(j : ℝ) - (a₀ : ℝ)| - 260 / Real.sqrt q) ^ 2 := sq_nonneg _
        nlinarith [h1, this, sq_abs ((j : ℝ) - (a₀ : ℝ))]
      have hq_sq : q * ((j : ℝ) - s') ^ 2 ≤ 16 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) + 2 * 260 ^ 2 := by
        have h1 : (q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2 ≤ Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by
          linarith [Real.add_one_le_exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2)]
        have h2 : q * (260 / Real.sqrt q) ^ 2 = 260 ^ 2 := by
          rw [div_pow, Real.sq_sqrt hq0.le]; field_simp [hq0.ne']
        have hmul := mul_le_mul_of_nonneg_left htri hq0.le
        linarith
      have h1exp : 1 ≤ Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := Real.one_le_exp (by positivity)
      have hq_sq2 : (q * ((j : ℝ) - s')) ^ 2 ≤ 140000 * q * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by
        have h1 : q * ((j : ℝ) - s') ^ 2 ≤ 140000 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hq0.le
        linarith [show q * (q * ((j : ℝ) - s') ^ 2) = (q * ((j : ℝ) - s')) ^ 2 by ring,
          show q * (140000 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2))
            = 140000 * q * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) by ring]
      have hexp1 : Real.exp (q * |(j : ℝ) - s'|) ≤ 3 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by
        calc Real.exp (q * |(j : ℝ) - s'|)
              ≤ Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2 + 1) := Real.exp_le_exp.mpr (hq_abs_le j)
          _ = Real.exp 1 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by rw [Real.exp_add, mul_comm]
          _ ≤ 3 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le
      calc (q * ((j : ℝ) - s')) ^ 2 * Real.exp (q * |(j : ℝ) - s'|)
            ≤ (140000 * q * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2))
                * (3 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2)) :=
              mul_le_mul hq_sq2 hexp1 (Real.exp_pos _).le (by positivity)
        _ = 420000 * q * Real.exp ((q / 4) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by
              rw [show (140000 * q * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2)) * (3 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2))
                = 420000 * q * (Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2)) by ring,
                ← Real.exp_add]; congr 2; ring
        _ ≤ 6 * 10 ^ 5 * q * Real.exp ((q / 4) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by
              have hnn : 0 ≤ q * Real.exp ((q / 4) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by positivity
              linarith
    calc ∑ j ∈ Finset.range (A₀ + 1), π j * ((q * ((j : ℝ) - s')) ^ 2 * Real.exp (q * |(j : ℝ) - s'|))
          ≤ ∑ j ∈ Finset.range (A₀ + 1), π j * (6 * 10 ^ 5 * q * Real.exp ((q / 4) * ((j : ℝ) - (a₀ : ℝ)) ^ 2)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpt j) (hπ_nn j)
      _ = 6 * 10 ^ 5 * q * ∑ j ∈ Finset.range (A₀ + 1), π j * Real.exp ((q / 4) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 6 * 10 ^ 5 * q * (3 / 2) := mul_le_mul_of_nonneg_left hmgf (by positivity)
      _ ≤ 10 ^ 6 * q := by linarith
  have hM3_le : ∑ j ∈ Finset.range (A₀ + 1), π j * ((q * |(j : ℝ) - s'|) ^ 3 * Real.exp (q * |(j : ℝ) - s'|))
      ≤ 10 ^ 9 * (q * Real.sqrt q) := by
    have hpt : ∀ j : ℕ, (q * |(j : ℝ) - s'|) ^ 3 * Real.exp (q * |(j : ℝ) - s'|)
        ≤ 6 * 10 ^ 8 * (q * Real.sqrt q) * Real.exp ((q / 4) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by
      intro j
      set u := Real.sqrt q * |(j : ℝ) - (a₀ : ℝ)|
      have hu_nn : 0 ≤ u := by positivity
      have hu2 : u ^ 2 = q * ((j : ℝ) - (a₀ : ℝ)) ^ 2 := by
        dsimp only [u]; rw [mul_pow, Real.sq_sqrt hq0.le, sq_abs]
      have htri : Real.sqrt q * |(j : ℝ) - s'| ≤ u + 260 := by
        have habs : |(j : ℝ) - s'| ≤ |(j : ℝ) - (a₀ : ℝ)| + 260 / Real.sqrt q := by
          have := abs_add_le ((j : ℝ) - (a₀ : ℝ)) ((a₀ : ℝ) - s')
          rw [show (j : ℝ) - (a₀ : ℝ) + ((a₀ : ℝ) - s') = (j : ℝ) - s' by ring] at this; linarith
        have := mul_le_mul_of_nonneg_left habs hsq_pos.le
        have h260 : Real.sqrt q * (260 / Real.sqrt q) = 260 := by field_simp [hsq_pos.ne']
        dsimp only [u]; linarith
      have hcube : (u + 260) ^ 3 ≤ 4 * u ^ 3 + 4 * 260 ^ 3 := by
        have : 0 ≤ (u - 260) ^ 2 * (u + 260) := by positivity
        nlinarith [sq_nonneg u]
      have hu3 : u ^ 3 ≤ 256 * Real.exp (u ^ 2 / 8) + 1 := by
        have h1 : u ^ 3 ≤ u ^ 4 + 1 := by
          rcases le_total u 1 with h | h
          · nlinarith [pow_nonneg hu_nn 3, pow_nonneg hu_nn 4]
          · have : u ^ 3 ≤ u ^ 4 := by
              have : 0 ≤ u ^ 2 * u * (u - 1) := mul_nonneg (mul_nonneg (sq_nonneg u) hu_nn) (by linarith only [h])
              linarith only [this, show u ^ 4 - u ^ 3 = u ^ 2 * u * (u - 1) by ring]
            linarith only [this]
        have h2 : (u ^ 2 / 16) ^ 2 ≤ Real.exp (u ^ 2 / 8) := by
          have he : 1 + u ^ 2 / 16 ≤ Real.exp (u ^ 2 / 16) := by linarith [Real.add_one_le_exp (u ^ 2 / 16)]
          have hsq := pow_le_pow_left₀ (by positivity) he 2
          have hexp2 : (Real.exp (u ^ 2 / 16)) ^ 2 = Real.exp (u ^ 2 / 8) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          have hu4_nn : 0 ≤ u ^ 2 := sq_nonneg u
          nlinarith [hsq, hexp2, hu4_nn]
        linarith [h1, h2, show u ^ 4 = 256 * (u ^ 2 / 16) ^ 2 by ring]
      have h1exp : 1 ≤ Real.exp (u ^ 2 / 8) := Real.one_le_exp (by positivity)
      have h3_le : (Real.sqrt q * |(j : ℝ) - s'|) ^ 3 ≤ 10 ^ 8 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by
        have hpow := pow_le_pow_left₀ (by positivity) htri 3
        rw [show (q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2 = u ^ 2 / 8 by rw [hu2]; ring]
        linarith [hpow, hcube, hu3, h1exp]
      have hmul_q : (q * |(j : ℝ) - s'|) ^ 3 = (q * Real.sqrt q) * (Real.sqrt q * |(j : ℝ) - s'|) ^ 3 := by
        have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
        calc (q * |(j : ℝ) - s'|) ^ 3 = q ^ 3 * |(j : ℝ) - s'| ^ 3 := mul_pow _ _ _
          _ = (q * Real.sqrt q) * (Real.sqrt q ^ 3 * |(j : ℝ) - s'| ^ 3) := by
                have h4 : Real.sqrt q * Real.sqrt q ^ 3 = q ^ 2 := by
                  calc Real.sqrt q * Real.sqrt q ^ 3 = (Real.sqrt q ^ 2) ^ 2 := by ring
                    _ = q ^ 2 := by rw [hsq]
                linear_combination q * |(j : ℝ) - s'| ^ 3 * h4.symm
          _ = (q * Real.sqrt q) * (Real.sqrt q * |(j : ℝ) - s'|) ^ 3 := by rw [mul_pow]
      have hexp1 : Real.exp (q * |(j : ℝ) - s'|) ≤ 3 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by
        calc Real.exp (q * |(j : ℝ) - s'|)
              ≤ Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2 + 1) := Real.exp_le_exp.mpr (hq_abs_le j)
          _ = Real.exp 1 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by rw [Real.exp_add, mul_comm]
          _ ≤ 3 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le
      rw [hmul_q]
      calc (q * Real.sqrt q) * (Real.sqrt q * |(j : ℝ) - s'|) ^ 3 * Real.exp (q * |(j : ℝ) - s'|)
            ≤ ((q * Real.sqrt q) * (10 ^ 8 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2)))
                * (3 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h3_le (by positivity)) hexp1 (Real.exp_pos _).le (by positivity)
        _ = 3 * 10 ^ 8 * (q * Real.sqrt q) * Real.exp ((q / 4) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by
              rw [show (q * Real.sqrt q * (10 ^ 8 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2))) * (3 * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2))
                = 3 * 10 ^ 8 * (q * Real.sqrt q) * (Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) * Real.exp ((q / 8) * ((j : ℝ) - (a₀ : ℝ)) ^ 2)) by ring,
                ← Real.exp_add]; congr 2; ring
        _ ≤ 6 * 10 ^ 8 * (q * Real.sqrt q) * Real.exp ((q / 4) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by
              have hnn : 0 ≤ (q * Real.sqrt q) * Real.exp ((q / 4) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by positivity
              linarith
    calc ∑ j ∈ Finset.range (A₀ + 1), π j * ((q * |(j : ℝ) - s'|) ^ 3 * Real.exp (q * |(j : ℝ) - s'|))
          ≤ ∑ j ∈ Finset.range (A₀ + 1), π j * (6 * 10 ^ 8 * (q * Real.sqrt q) * Real.exp ((q / 4) * ((j : ℝ) - (a₀ : ℝ)) ^ 2)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpt j) (hπ_nn j)
      _ = 6 * 10 ^ 8 * (q * Real.sqrt q) * ∑ j ∈ Finset.range (A₀ + 1), π j * Real.exp ((q / 4) * ((j : ℝ) - (a₀ : ℝ)) ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 6 * 10 ^ 8 * (q * Real.sqrt q) * (3 / 2) := mul_le_mul_of_nonneg_left hmgf (by positivity)
      _ ≤ 10 ^ 9 * (q * Real.sqrt q) := by linarith [show 0 ≤ q * Real.sqrt q by positivity]
  -- Boundary atom `π A₀ ≤ q ^ 3` from `hs'_hi : s' + 1/q ≤ A₀`:
  have hpiA_le : π A₀ ≤ q ^ 3 := by
    set u₀ := A₀ - a₀
    have hu₀_ge : 1 / (2 * q) ≤ (u₀ : ℝ) := by
      have ha₀_le_s : (a₀ : ℝ) ≤ s' + 260 / Real.sqrt q := by linarith [(abs_le.mp ha₀_dist).2]
      have h260_le : 260 / Real.sqrt q ≤ 1 / (2 * q) := by
        have hsq8 : Real.sqrt q ≤ 1 / 10 ^ 8 := by simpa using hsq_le
        rw [div_le_div_iff₀ hsq_pos (by positivity)]; nlinarith [hsq8, Real.sq_sqrt hq0.le]
      have hcast : (u₀ : ℝ) = (A₀ : ℝ) - (a₀ : ℝ) := Nat.cast_sub ha₀_le
      linarith [hs'_hi, ha₀_le_s, h260_le, show 1 / (2 * q) + 1 / (2 * q) = 1 / q by ring]
    have hu₀_pos : 1 ≤ u₀ := by
      have : (1 : ℝ) ≤ 1 / (2 * q) := by rw [le_div_iff₀ (by positivity)]; linarith
      exact_mod_cast (show (1 : ℝ) ≤ (u₀ : ℝ) by linarith)
    have htail := tiltedPMF_tail_sum_le hν_pos hq0 hq_le10000 ha₀_le hinc hdec ha₀_lo (by omega) hu₀_pos
    have hmem : A₀ ∈ (Finset.range (A₀ + 1)).filter (fun a => a + u₀ ≤ a₀ ∨ a₀ + u₀ ≤ a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self A₀), Or.inr (by omega)⟩
    have hsingle : π A₀ ≤ 2 * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) :=
      (Finset.single_le_sum (fun j _ => hπ_nn j) hmem).trans htail
    have hexp_arg : 1 / (16 * q) ≤ (q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1) := by
      have h1 : 1 / (4 * q) ≤ (u₀ : ℝ) - 1 := by
        have : (1 : ℝ) ≤ 1 / (4 * q) := by rw [le_div_iff₀ (by positivity)]; linarith
        linarith [show 1 / (4 * q) + 1 / (4 * q) = 1 / (2 * q) by ring]
      have h2 := mul_le_mul hu₀_ge h1 (by positivity) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q / 2 by positivity)
      have hrew : (q / 2) * (1 / (2 * q) * (1 / (4 * q))) = 1 / (16 * q) := by field_simp [hq0.ne']; ring
      linarith [h3, hrew, show (q / 2) * ((u₀ : ℝ) * ((u₀ : ℝ) - 1)) = (q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1) by ring]
    have hexp_inv : 2 * Real.exp (-(1 / (16 * q))) ≤ q ^ 3 := by
      set x := 1 / (16 * q)
      have hx_pos : 0 < x := by positivity
      have hpow4 : (x / 4) ^ 4 ≤ Real.exp x := by
        have h1 : x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
        have h2 := pow_le_pow_left₀ (by positivity) h1 4
        have h3 : (Real.exp (x / 4)) ^ 4 = Real.exp x := by rw [← Real.exp_natCast_mul]; congr 1; ring
        linarith
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x)]
      have h2_le : 2 ≤ q ^ 3 * (x / 4) ^ 4 := by
        have hrew : q ^ 3 * (x / 4) ^ 4 = 1 / (64 ^ 4 * q) := by dsimp only [x]; field_simp [hq0.ne']; ring
        rw [hrew, le_div_iff₀ (by positivity)]
        have : q ≤ 1 / (2 * 64 ^ 4) := hq_hi.trans (by norm_num)
        linarith
      exact h2_le.trans (mul_le_mul_of_nonneg_left hpow4 (by positivity))
    exact hsingle.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)).trans hexp_inv)
  -- Pass 1 (Mean Stein identity): `S₁ := ∑_{j < A₀} π j * exp (-q * (j - s'))` satisfies `s' = ν * exp (-q s') * S₁`!
  set S₁ := ∑ j ∈ Finset.range A₀, π j * Real.exp (-q * ((j : ℝ) - s'))
  have hstein1 : s' = ν * Real.exp (-q * s') * S₁ := by
    have h1 := tiltedPMF_stein_mean_eq hA hν_pos q
    rw [hmean_eq] at h1
    have h2 : Real.exp (-q * s') * S₁ = ∑ j ∈ Finset.range A₀, π j * Real.exp (-q * (j : ℝ)) := by
      dsimp only [S₁]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show Real.exp (-q * s') * (π j * Real.exp (-q * ((j : ℝ) - s')))
        = π j * (Real.exp (-q * s') * Real.exp (-q * ((j : ℝ) - s'))) by ring, ← Real.exp_add]
      congr 2; ring
    rw [mul_assoc, h2]; exact h1
  have hS1_quad : |S₁ - (1 + (q ^ 2 / 2) * finVariance A₀ π)| ≤ 2 * 10 ^ 9 * (q * Real.sqrt q) := by
    set S₁_full := ∑ j ∈ Finset.range (A₀ + 1), π j * Real.exp (-q * ((j : ℝ) - s'))
    have hsplit : S₁_full = S₁ + π A₀ * Real.exp (-q * ((A₀ : ℝ) - s')) := Finset.sum_range_succ _ A₀
    have htail_bd : |π A₀ * Real.exp (-q * ((A₀ : ℝ) - s'))| ≤ q ^ 3 := by
      have hexp1 : Real.exp (-q * ((A₀ : ℝ) - s')) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [abs_of_nonneg (mul_nonneg (hπ_nn A₀) (Real.exp_pos _).le)]
      calc π A₀ * Real.exp (-q * ((A₀ : ℝ) - s')) ≤ π A₀ * 1 := mul_le_mul_of_nonneg_left hexp1 (hπ_nn A₀)
        _ = π A₀ := mul_one _
        _ ≤ q ^ 3 := hpiA_le
    have hfull_bd : |S₁_full - (1 + (q ^ 2 / 2) * finVariance A₀ π)| ≤ 10 ^ 9 * (q * Real.sqrt q) := by
      have hdiff_eq : S₁_full - (1 + (q ^ 2 / 2) * finVariance A₀ π)
          = ∑ j ∈ Finset.range (A₀ + 1),
              π j * (Real.exp (-q * ((j : ℝ) - s')) - 1 - (-q * ((j : ℝ) - s')) - (-q * ((j : ℝ) - s')) ^ 2 / 2) := by
        have hlin : ∑ j ∈ Finset.range (A₀ + 1), π j * (-q * ((j : ℝ) - s')) = 0 := by
          have : ∑ j ∈ Finset.range (A₀ + 1), π j * (-q * ((j : ℝ) - s'))
              = (-q) * ∑ j ∈ Finset.range (A₀ + 1), ((j : ℝ) - s') * π j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          rw [this, hcent1, mul_zero]
        have hsq : ∑ j ∈ Finset.range (A₀ + 1), π j * ((-q * ((j : ℝ) - s')) ^ 2 / 2)
            = (q ^ 2 / 2) * finVariance A₀ π := by
          rw [← hcent2, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        dsimp only [S₁_full]
        calc _ = ∑ j ∈ Finset.range (A₀ + 1), π j * Real.exp (-q * ((j : ℝ) - s'))
                  - ∑ j ∈ Finset.range (A₀ + 1), π j
                  - ∑ j ∈ Finset.range (A₀ + 1), π j * (-q * ((j : ℝ) - s'))
                  - ∑ j ∈ Finset.range (A₀ + 1), π j * ((-q * ((j : ℝ) - s')) ^ 2 / 2) := by
                rw [hsum1, hlin, hsq]; ring
          _ = _ := by
                simp_rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun j _ => by ring
      rw [hdiff_eq]
      calc |∑ j ∈ Finset.range (A₀ + 1), π j * (Real.exp (-q * ((j : ℝ) - s')) - 1 - (-q * ((j : ℝ) - s')) - (-q * ((j : ℝ) - s')) ^ 2 / 2)|
            ≤ ∑ j ∈ Finset.range (A₀ + 1), |π j * (Real.exp (-q * ((j : ℝ) - s')) - 1 - (-q * ((j : ℝ) - s')) - (-q * ((j : ℝ) - s')) ^ 2 / 2)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (A₀ + 1), π j * ((q * |(j : ℝ) - s'|) ^ 3 * Real.exp (q * |(j : ℝ) - s'|)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (hπ_nn j)]
              refine mul_le_mul_of_nonneg_left ?_ (hπ_nn j)
              have hab := v3_abs_exp_sub_quad_le (-q * ((j : ℝ) - s'))
              rwa [abs_mul, abs_neg, abs_of_pos hq0] at hab
        _ ≤ 10 ^ 9 * (q * Real.sqrt q) := hM3_le
    have hq3_le : q ^ 3 ≤ 10 ^ 9 * (q * Real.sqrt q) := by
      have hq1 : q ≤ 1 := hq_le10000.trans (by norm_num)
      have hq_sq : q ≤ Real.sqrt q := by nlinarith [Real.sq_sqrt hq0.le, hq1, hsq_pos]
      have h1 : q * q ≤ Real.sqrt q := by nlinarith [hq0, hq1, hq_sq]
      have h2 := mul_le_mul_of_nonneg_left h1 hq0.le
      nlinarith [show q * (q * q) = q ^ 3 by ring, show 0 ≤ q * Real.sqrt q by positivity]
    have htri := abs_add_le (S₁_full - (1 + (q ^ 2 / 2) * finVariance A₀ π)) (-(π A₀ * Real.exp (-q * ((A₀ : ℝ) - s'))))
    rw [abs_neg, show S₁_full - (1 + (q ^ 2 / 2) * finVariance A₀ π) + -(π A₀ * Real.exp (-q * ((A₀ : ℝ) - s')))
      = S₁ - (1 + (q ^ 2 / 2) * finVariance A₀ π) by linarith [hsplit]] at htri
    linarith [htri, hfull_bd, htail_bd, hq3_le]
  -- Crude bound on `S₁` and `α := ν * exp (-q s') / s' = 1 / S₁`:
  have hS1_crude : |S₁ - 1| ≤ 1000 * q := by
    have hvar_q : (q ^ 2 / 2) * finVariance A₀ π ≤ 480 * q := by
      have := mul_le_mul_of_nonneg_left hvar_le (show 0 ≤ q ^ 2 / 2 by positivity)
      have hrew : (q ^ 2 / 2) * (960 / q) = 480 * q := by field_simp [hq0.ne']; ring
      linarith
    have hq32 : 2 * 10 ^ 9 * (q * Real.sqrt q) ≤ 500 * q := by
      have := mul_le_mul_of_nonneg_left hsq_le hq0.le
      have h1 : 2 * 10 ^ 9 * (q * (10 : ℝ) ^ (-8 : ℤ)) = 20 * q := by norm_num; ring
      linarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 * 10 ^ 9 by norm_num)]
    rw [abs_le] at hS1_quad ⊢
    constructor <;> linarith [hS1_quad.1, hS1_quad.2, hvar_q, hq32, show 0 ≤ (q ^ 2 / 2) * finVariance A₀ π by positivity]
  have hS1_pos : 1 / 2 ≤ S₁ := by linarith [(abs_le.mp hS1_crude).1, hq_le10000]
  set α := ν * Real.exp (-q * s') / s'
  have hα_eq : α = 1 / S₁ := by
    dsimp only [α]; field_simp [hs'_pos.ne', show S₁ ≠ 0 by linarith only [hS1_pos]]; rw [← neg_mul]; exact hstein1.symm
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hα_crude : |α - 1| ≤ 2000 * q := by
    rw [hα_eq, show 1 / S₁ - 1 = (1 - S₁) / S₁ by field_simp [show S₁ ≠ 0 by linarith]]
    rw [abs_div, abs_of_pos (by linarith : 0 < S₁), div_le_iff₀ (by linarith : 0 < S₁)]
    rw [abs_sub_comm] at hS1_crude
    nlinarith [hS1_crude, hS1_pos]
  -- Pass 2 (Second-moment Stein identity): `Var / s' = α * S₂` where `S₂ = ∑_{j < A₀} (j + 1 - s') exp (-q (j - s')) π j`!
  set S₂ := ∑ j ∈ Finset.range A₀, ((j : ℝ) + 1 - s') * Real.exp (-q * ((j : ℝ) - s')) * π j
  have hstein2 : finVariance A₀ π / s' = α * S₂ := by
    have h1 := tiltedPMF_stein_second_eq hA hν_pos q s'
    rw [hcent_j2] at h1
    dsimp only [α, S₂]
    have h2 : ν * Real.exp (-q * s') * ∑ j ∈ Finset.range A₀, ((j : ℝ) + 1 - s') * Real.exp (-q * ((j : ℝ) - s')) * π j
        = ν * ∑ j ∈ Finset.range A₀, ((j : ℝ) + 1 - s') * Real.exp (-q * (j : ℝ)) * π j := by
      rw [mul_assoc, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show Real.exp (-q * s') * (((j : ℝ) + 1 - s') * Real.exp (-q * ((j : ℝ) - s')) * π j)
        = ((j : ℝ) + 1 - s') * (Real.exp (-q * s') * Real.exp (-q * ((j : ℝ) - s'))) * π j by ring, ← Real.exp_add]
      congr 3; ring
    rw [div_eq_iff hs'_pos.ne']
    calc finVariance A₀ π = ν * Real.exp (-q * s') * S₂ := h1.trans h2.symm
      _ = ν * Real.exp (-q * s') / s' * S₂ * s' := by field_simp [hs'_pos.ne']
  have hS2_approx : |S₂ - (1 - q * finVariance A₀ π)| ≤ 2 * 10 ^ 9 * Real.sqrt q := by
    set S₂_full := ∑ j ∈ Finset.range (A₀ + 1), ((j : ℝ) + 1 - s') * Real.exp (-q * ((j : ℝ) - s')) * π j
    have hsplit : S₂_full = S₂ + ((A₀ : ℝ) + 1 - s') * Real.exp (-q * ((A₀ : ℝ) - s')) * π A₀ :=
      Finset.sum_range_succ _ A₀
    have htail_bd : |((A₀ : ℝ) + 1 - s') * Real.exp (-q * ((A₀ : ℝ) - s')) * π A₀| ≤ 2 * q ^ 2 := by
      have hpos_t : 0 ≤ (A₀ : ℝ) - s' := by linarith
      have hx_exp : q * ((A₀ : ℝ) - s') * Real.exp (-q * ((A₀ : ℝ) - s')) ≤ 1 := by
        have h1 : 1 + q * ((A₀ : ℝ) - s') ≤ Real.exp (q * ((A₀ : ℝ) - s')) := by linarith [Real.add_one_le_exp (q * ((A₀ : ℝ) - s'))]
        rw [show -q * ((A₀ : ℝ) - s') = -(q * ((A₀ : ℝ) - s')) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
      have hbd1 : ((A₀ : ℝ) + 1 - s') * Real.exp (-q * ((A₀ : ℝ) - s')) ≤ 1 / q + 1 := by
        have h1 : ((A₀ : ℝ) - s') * Real.exp (-q * ((A₀ : ℝ) - s')) ≤ 1 / q := by
          rw [le_div_iff₀ hq0]; linarith
        have h2 : Real.exp (-q * ((A₀ : ℝ) - s')) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith [show ((A₀ : ℝ) + 1 - s') * Real.exp (-q * ((A₀ : ℝ) - s'))
          = ((A₀ : ℝ) - s') * Real.exp (-q * ((A₀ : ℝ) - s')) + Real.exp (-q * ((A₀ : ℝ) - s')) by ring]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (hπ_nn A₀))]
      calc ((A₀ : ℝ) + 1 - s') * Real.exp (-q * ((A₀ : ℝ) - s')) * π A₀
            ≤ (1 / q + 1) * q ^ 3 := mul_le_mul hbd1 hpiA_le (hπ_nn A₀) (by positivity)
        _ = q ^ 2 + q ^ 3 := by field_simp [hq0.ne']
        _ ≤ 2 * q ^ 2 := by nlinarith [hq_le10000, sq_nonneg q]
    have hfull_bd : |S₂_full - (1 - q * finVariance A₀ π)| ≤ 10 ^ 9 * Real.sqrt q + 10 ^ 6 * q := by
      have hdiff_eq : S₂_full - (1 - q * finVariance A₀ π)
          = ∑ j ∈ Finset.range (A₀ + 1),
              π j * (((j : ℝ) + 1 - s') * (Real.exp (-q * ((j : ℝ) - s')) - 1 - (-q * ((j : ℝ) - s')))) := by
        have h0 : ∑ j ∈ Finset.range (A₀ + 1), π j * (((j : ℝ) + 1 - s') * (1 - q * ((j : ℝ) - s')))
            = 1 - q * finVariance A₀ π := by
          have hexp : ∀ j : ℕ, π j * (((j : ℝ) + 1 - s') * (1 - q * ((j : ℝ) - s')))
              = π j + (1 - q) * (((j : ℝ) - s') * π j) - q * (((j : ℝ) - s') ^ 2 * π j) := fun j => by ring
          simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hsum1, hcent1, hcent2]; ring
        dsimp only [S₂_full]
        rw [← h0, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hdiff_eq]
      calc |∑ j ∈ Finset.range (A₀ + 1), π j * (((j : ℝ) + 1 - s') * (Real.exp (-q * ((j : ℝ) - s')) - 1 - (-q * ((j : ℝ) - s'))))|
            ≤ ∑ j ∈ Finset.range (A₀ + 1), |π j * (((j : ℝ) + 1 - s') * (Real.exp (-q * ((j : ℝ) - s')) - 1 - (-q * ((j : ℝ) - s'))))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (A₀ + 1),
              (π j * ((q * |(j : ℝ) - s'|) ^ 3 * Real.exp (q * |(j : ℝ) - s'|)) / q
                + π j * ((q * ((j : ℝ) - s')) ^ 2 * Real.exp (q * |(j : ℝ) - s'|))) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (hπ_nn j), abs_mul]
              have hab := v3_abs_exp_sub_one_sub_le (-q * ((j : ℝ) - s'))
              rw [show (-q * ((j : ℝ) - s')) ^ 2 = (q * ((j : ℝ) - s')) ^ 2 by ring,
                abs_mul, abs_neg, abs_of_pos hq0] at hab
              have htri : |(j : ℝ) + 1 - s'| ≤ |(j : ℝ) - s'| + 1 := by
                have := abs_add_le ((j : ℝ) - s') 1
                rw [show (j : ℝ) - s' + 1 = (j : ℝ) + 1 - s' by ring, abs_one] at this; exact this
              have hprod : |(j : ℝ) + 1 - s'| * |Real.exp (-q * ((j : ℝ) - s')) - 1 - -q * ((j : ℝ) - s')|
                  ≤ (|(j : ℝ) - s'| + 1) * ((q * ((j : ℝ) - s')) ^ 2 * Real.exp (q * |(j : ℝ) - s'|)) :=
                mul_le_mul htri hab (abs_nonneg _) (by positivity)
              have hmul := mul_le_mul_of_nonneg_left hprod (hπ_nn j)
              have hrew : π j * ((|(j : ℝ) - s'| + 1) * ((q * ((j : ℝ) - s')) ^ 2 * Real.exp (q * |(j : ℝ) - s'|)))
                  = π j * ((q * |(j : ℝ) - s'|) ^ 3 * Real.exp (q * |(j : ℝ) - s'|)) / q
                    + π j * ((q * ((j : ℝ) - s')) ^ 2 * Real.exp (q * |(j : ℝ) - s'|)) := by
                rw [show (q * ((j : ℝ) - s')) ^ 2 = (q * |(j : ℝ) - s'|) ^ 2 by rw [mul_pow, mul_pow, sq_abs]]
                field_simp [hq0.ne']
              linarith
        _ = (∑ j ∈ Finset.range (A₀ + 1), π j * ((q * |(j : ℝ) - s'|) ^ 3 * Real.exp (q * |(j : ℝ) - s'|))) / q
              + ∑ j ∈ Finset.range (A₀ + 1), π j * ((q * ((j : ℝ) - s')) ^ 2 * Real.exp (q * |(j : ℝ) - s'|)) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_div]
        _ ≤ (10 ^ 9 * (q * Real.sqrt q)) / q + 10 ^ 6 * q :=
              add_le_add (div_le_div_of_nonneg_right hM3_le hq0.le) hM2_le
        _ = 10 ^ 9 * Real.sqrt q + 10 ^ 6 * q := by field_simp [hq0.ne']
    have htri := abs_add_le (S₂_full - (1 - q * finVariance A₀ π))
      (-(((A₀ : ℝ) + 1 - s') * Real.exp (-q * ((A₀ : ℝ) - s')) * π A₀))
    rw [abs_neg, show S₂_full - (1 - q * finVariance A₀ π) + -(((A₀ : ℝ) + 1 - s') * Real.exp (-q * ((A₀ : ℝ) - s')) * π A₀)
      = S₂ - (1 - q * finVariance A₀ π) by linarith [hsplit]] at htri
    have hsmall : 10 ^ 6 * q + 2 * q ^ 2 ≤ 10 ^ 9 * Real.sqrt q := by
      have : q ≤ Real.sqrt q := by nlinarith [hq_le10000, hsq_le, Real.sq_sqrt hq0.le]
      have : q ^ 2 ≤ Real.sqrt q := by nlinarith [hq_le10000, this]
      linarith
    linarith [htri, hfull_bd, htail_bd, hsmall]
  -- Deduce `|q * finVariance A₀ π - 1| ≤ 3 * 10^9 * √q + 2000 / (q * s')`!
  have hqVar : |q * finVariance A₀ π - 1| ≤ 3 * 10 ^ 9 * Real.sqrt q + 2000 / (q * s') := by
    have hS2_le : |S₂| ≤ 2000 / (q * s') := by
      have hα_ge : 1 / 2 ≤ α := by linarith [(abs_le.mp hα_crude).1, hq_le10000]
      have h1 : |finVariance A₀ π / s'| ≤ 960 / (q * s') := by
        rw [abs_of_nonneg (div_nonneg hvar_nn hs'_pos.le)]
        calc finVariance A₀ π / s' ≤ (960 / q) / s' := div_le_div_of_nonneg_right hvar_le hs'_pos.le
          _ = 960 / (q * s') := div_div _ _ _
      rw [hstein2, abs_mul, abs_of_pos hα_pos] at h1
      have hinv_nn : 0 ≤ 1 / (q * s') := by positivity
      nlinarith [abs_nonneg S₂, h1, hα_ge, hinv_nn,
        show 960 / (q * s') = 960 * (1 / (q * s')) by ring,
        show 2000 / (q * s') = 2000 * (1 / (q * s')) by ring]
    have htri := abs_add_le (S₂ - (1 - q * finVariance A₀ π)) (-S₂)
    rw [abs_neg, show S₂ - (1 - q * finVariance A₀ π) + -S₂ = q * finVariance A₀ π - 1 by ring] at htri
    linarith [htri, hS2_approx, hS2_le, show 0 ≤ 10 ^ 9 * Real.sqrt q by positivity]
  have hVar_res : |finVariance A₀ π - 1 / q| ≤ 10 ^ 10 / Real.sqrt q + 10 ^ 4 / (q ^ 2 * s') := by
    have hrew : finVariance A₀ π - 1 / q = (q * finVariance A₀ π - 1) / q := by field_simp [hq0.ne']
    rw [hrew, abs_div, abs_of_pos hq0]
    calc |q * finVariance A₀ π - 1| / q
          ≤ (3 * 10 ^ 9 * Real.sqrt q + 2000 / (q * s')) / q := div_le_div_of_nonneg_right hqVar hq0.le
      _ = 3 * 10 ^ 9 / Real.sqrt q + 2000 / (q ^ 2 * s') := by
            rw [add_div, div_div]
            congr 1
            · have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
              calc 3 * 10 ^ 9 * Real.sqrt q / q
                    = 3 * 10 ^ 9 * Real.sqrt q / (Real.sqrt q * Real.sqrt q) := by rw [hsq]
                _ = 3 * 10 ^ 9 / Real.sqrt q := by field_simp [hsq_pos.ne']
            · ring
      _ ≤ 10 ^ 10 / Real.sqrt q + 10 ^ 4 / (q ^ 2 * s') := by
            have h1 : 0 ≤ 1 / Real.sqrt q := by positivity
            have h2 : 0 ≤ 1 / (q ^ 2 * s') := by positivity
            linarith [show 3 * 10 ^ 9 / Real.sqrt q = 3 * 10 ^ 9 * (1 / Real.sqrt q) by ring,
              show 10 ^ 10 / Real.sqrt q = 10 ^ 10 * (1 / Real.sqrt q) by ring,
              show 2000 / (q ^ 2 * s') = 2000 * (1 / (q ^ 2 * s')) by ring,
              show 10 ^ 4 / (q ^ 2 * s') = 10 ^ 4 * (1 / (q ^ 2 * s')) by ring]
  -- Pass 3: Combine `hS1_quad` and `hqVar` to get `|S₁ - (1 + q/2)| ≤ 4 * 10^9 * (q √q) + 1000 / s'`, then take `log`!
  have hS1_sharp : |S₁ - (1 + q / 2)| ≤ 4 * 10 ^ 9 * (q * Real.sqrt q) + 1000 / s' := by
    have h1 : |(q ^ 2 / 2) * finVariance A₀ π - q / 2| ≤ 2 * 10 ^ 9 * (q * Real.sqrt q) + 1000 / s' := by
      have hrew : (q ^ 2 / 2) * finVariance A₀ π - q / 2 = (q / 2) * (q * finVariance A₀ π - 1) := by ring
      rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < q / 2)]
      calc (q / 2) * |q * finVariance A₀ π - 1|
            ≤ (q / 2) * (3 * 10 ^ 9 * Real.sqrt q + 2000 / (q * s')) :=
              mul_le_mul_of_nonneg_left hqVar (by positivity)
        _ = (3 / 2 : ℝ) * 10 ^ 9 * (q * Real.sqrt q) + 1000 / s' := by field_simp [hq0.ne', hs'_pos.ne']; ring
        _ ≤ 2 * 10 ^ 9 * (q * Real.sqrt q) + 1000 / s' := by linarith [show 0 ≤ q * Real.sqrt q by positivity]
    have htri := abs_add_le (S₁ - (1 + (q ^ 2 / 2) * finVariance A₀ π)) ((q ^ 2 / 2) * finVariance A₀ π - q / 2)
    rw [show S₁ - (1 + (q ^ 2 / 2) * finVariance A₀ π) + ((q ^ 2 / 2) * finVariance A₀ π - q / 2)
      = S₁ - (1 + q / 2) by ring] at htri
    linarith [htri, hS1_quad, h1]
  -- Taking `log` of `ν * exp (-q s') / s' = 1 / S₁` ⇒ `log ν - (q s' + log s' - q/2) = q/2 - log S₁`!
  have hlog_nu : |Real.log ν - (q * s' + Real.log s' - q / 2)|
      ≤ 10 ^ 11 * (q * Real.sqrt q) + 10 ^ 5 / s' := by
    have hlog_id : Real.log ν - (q * s' + Real.log s' - q / 2) = q / 2 - Real.log S₁ := by
      have h1 := congrArg Real.log hstein1
      rw [Real.log_mul (by positivity) (by linarith : S₁ ≠ 0),
        Real.log_mul hν_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    rw [hlog_id]
    -- Use `|log(1 + u) - u| ≤ u^2` for `|u| ≤ 1/2` (`u = S₁ - 1`)!
    set u := S₁ - 1
    have hu_le : |u| ≤ 1 / 2 := hS1_crude.trans (by linarith)
    have hlog_u : |Real.log (1 + u) - u| ≤ u ^ 2 := abs_log_one_add_sub_le hu_le
    have hu_sq_le : u ^ 2 ≤ 10 ^ 6 * q ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg u) hS1_crude 2
      rw [sq_abs] at h1; linarith only [h1, show (1000 * q) ^ 2 = 10 ^ 6 * q ^ 2 by ring]
    have hq2_le : 10 ^ 6 * q ^ 2 ≤ 10 ^ 9 * (q * Real.sqrt q) := by
      have hq1 : q ≤ 1 := hq_le10000.trans (by norm_num)
      have hq_sq : q ≤ Real.sqrt q := by nlinarith only [Real.sq_sqrt hq0.le, hq1, hsq_pos]
      nlinarith only [hq0, hq_sq]
    have htri := abs_add_le (-(Real.log (1 + u) - u)) (q / 2 - u)
    have h1u_S : 1 + u = S₁ := by dsimp only [u]; ring
    rw [abs_neg, show -(Real.log (1 + u) - u) + (q / 2 - u) = q / 2 - Real.log S₁ by rw [h1u_S]; ring] at htri
    have hqu : |q / 2 - u| = |S₁ - (1 + q / 2)| := by
      dsimp only [u]; rw [← abs_neg]; congr 1; ring
    rw [hqu] at htri
    have hqsq_nn : 0 ≤ q * Real.sqrt q := mul_nonneg hq0.le hsq_pos.le
    have hs_nn : 0 ≤ 1 / s' := div_nonneg zero_le_one hs'_pos.le
    linarith only [htri, hlog_u, hu_sq_le, hq2_le, hS1_sharp, hqsq_nn, hs_nn,
      show 1000 / s' = 1000 * (1 / s') by ring, show (10 : ℝ) ^ 5 / s' = 10 ^ 5 * (1 / s') by ring]
  exact ⟨hVar_res, hlog_nu⟩


/-! ### Part 7F: Laplace Evaluation of `tiltedZ`, `v3PiExtrap`, `v3SInt`, and Band Localization -/

/-- Elementary 3rd-order log Taylor bound: `|log (1 + u) - (u - u^2 / 2)| ≤ |u|^3` for `|u| ≤ 1/2`. -/
theorem v3_abs_log_one_add_sub_quad_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ |u| ^ 3 := by
  have h1u : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_pos : 0 < 1 + u := by linarith
  by_cases h0 : 0 ≤ u
  · rw [abs_of_nonneg h0]
    let f : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2)
    have hf_d : ∀ x ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (x ^ 2 / (1 + x)) x := fun x hx => by
      have hx1 : (1 + x) ≠ 0 := by linarith [hx.1]
      have h1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
        simpa [one_div] using ((hasDerivAt_id x).const_add 1).log hx1
      have h2 : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) (1 - x) x := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
          convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
        exact (hasDerivAt_id x).sub hp
      convert h1.sub h2 using 1; field_simp [hx1]; ring
    have hf_nn : 0 ≤ f u := by
      have hm : MonotoneOn f (Set.Icc 0 u) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (fun x hx => (hf_d x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hf_d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hf_d x (interior_subset hx)).deriv]
            have hx0 : 0 ≤ x := (interior_subset hx).1
            exact div_nonneg (sq_nonneg x) (by linarith))
      have := hm ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
      have hf0 : f 0 = 0 := by dsimp only [f]; simp
      linarith
    let g : ℝ → ℝ := fun x => x ^ 3 - f x
    have hg_d : ∀ x ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (3 * x ^ 2 - x ^ 2 / (1 + x)) x := fun x hx => by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by convert hasDerivAt_pow 3 x using 1
      exact h1.sub (hf_d x hx)
    have hg_nn : 0 ≤ g u := by
      have hm : MonotoneOn g (Set.Icc 0 u) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (fun x hx => (hg_d x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hg_d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx' := interior_subset hx
            rw [(hg_d x hx').deriv]
            have hle : x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (sq_nonneg x) (by linarith [hx'.1])
            nlinarith [sq_nonneg x])
      have := hm ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
      have hg0 : g 0 = 0 := by dsimp only [g, f]; simp
      linarith
    rw [abs_of_nonneg hf_nn]; dsimp only [g, f] at hg_nn ⊢; linarith
  · push Not at h0
    set t := -u
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 / 2 := by linarith [(abs_le.mp hu).1]
    rw [abs_of_neg h0]
    let f : ℝ → ℝ := fun x => (-x - x ^ 2 / 2) - Real.log (1 - x)
    have hf_d : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (x ^ 2 / (1 - x)) x := fun x hx => by
      have hx1 : (1 - x) ≠ 0 := by linarith [hx.2]
      have h1 : HasDerivAt (fun y : ℝ => -y - y ^ 2 / 2) (-1 - x) x := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
          convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
        exact (hasDerivAt_id x).neg.sub hp
      have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x :=
        ((hasDerivAt_id x).const_sub 1).log hx1
      convert h1.sub h2 using 1; field_simp [hx1]; ring
    have hf_nn : 0 ≤ f t := by
      have hm : MonotoneOn f (Set.Icc 0 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun x hx => (hf_d x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hf_d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx' := interior_subset hx
            rw [(hf_d x hx').deriv]
            exact div_nonneg (sq_nonneg x) (by linarith [hx'.2]))
      have := hm ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
      have hf0 : f 0 = 0 := by dsimp only [f]; simp
      linarith
    let g : ℝ → ℝ := fun x => x ^ 3 - f x
    have hg_d : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (3 * x ^ 2 - x ^ 2 / (1 - x)) x := fun x hx => by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by convert hasDerivAt_pow 3 x using 1
      exact h1.sub (hf_d x hx)
    have hg_nn : 0 ≤ g t := by
      have hm : MonotoneOn g (Set.Icc 0 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun x hx => (hg_d x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hg_d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx' := interior_subset hx
            rw [(hg_d x hx').deriv]
            have h1x : 1 / 2 ≤ 1 - x := by linarith [hx'.2]
            have hle : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
              rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg x]
            nlinarith [sq_nonneg x])
      have := hm ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
      have hg0 : g 0 = 0 := by dsimp only [g, f]; simp
      linarith
    have hrew : Real.log (1 + u) - (u - u ^ 2 / 2) = -f t := by
      dsimp only [f, t]; ring_nf
    rw [hrew, abs_neg, abs_of_nonneg hf_nn]
    dsimp only [g, f, t] at hg_nn ⊢; linarith

/-- Pointwise Gaussian expansion of `Real.log (tiltedWeight ν q j)` around `s'`, for any `1 ≤ j` with
`|j - s'| ≤ s' / 2`, where `β = Real.log ν - (q * s' + Real.log s' - q / 2)`. -/
theorem v3_log_tiltedWeight_approx {ν q s' : ℝ} (hν : 0 < ν) (hs' : 1 ≤ s')
    {j : ℕ} (hj : 1 ≤ j) (hdist : |(j : ℝ) - s'| ≤ s' / 2) :
    let β := Real.log ν - (q * s' + Real.log s' - q / 2)
    |Real.log (tiltedWeight ν q j)
        - (((q / 2) * s' ^ 2 + s' + s' * β - (1 / 2) * Real.log (2 * Real.pi * s'))
            - ((q + 1 / s') / 2) * ((j : ℝ) - s') ^ 2)|
      ≤ 3 * |(j : ℝ) - s'| ^ 3 / s' ^ 2 + |(j : ℝ) - s'| / s' + |(j : ℝ) - s'| * |β| + 1 / (6 * s') := by
  intro β
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs'_pos : 0 < s' := by linarith
  have hj_ge_half : s' / 2 ≤ (j : ℝ) := by linarith [(abs_le.mp hdist).1]
  have hlog_w : Real.log (tiltedWeight ν q j)
      = (j : ℝ) * Real.log ν - Real.log (j.factorial : ℝ) - (q / 2) * (j : ℝ) * ((j : ℝ) - 1) := by
    unfold tiltedWeight
    have hch : (j.choose 2 : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
      have h2 := Nat.choose_two_right j
      have hmul : 2 * j.choose 2 = j * (j - 1) := by
        rw [h2]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd
      have hcast : (2 : ℝ) * (j.choose 2 : ℝ) = (j : ℝ) * ((j : ℝ) - 1) := by
        have : ((2 * j.choose 2 : ℕ) : ℝ) = ((j * (j - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
        push_cast [Nat.cast_sub hj] at this; exact this
      linarith
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_div (pow_pos hν j).ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),
      Real.log_pow, Real.log_exp, hch]; ring
  -- Robbins / Stirling for `log (j!)`:
  have hstirl : |Real.log (j.factorial : ℝ) - ((j : ℝ) * Real.log (j : ℝ) - (j : ℝ)
      + (1 / 2) * Real.log (2 * Real.pi * (j : ℝ)))| ≤ 1 / (6 * s') := by
    have hup := log_factorial_le_robbins hj
    have hlo_st := Stirling.le_factorial_stirling j
    have hlo : (j : ℝ) * Real.log (j : ℝ) - (j : ℝ) + (1 / 2) * Real.log (2 * Real.pi * (j : ℝ))
        ≤ Real.log (j.factorial : ℝ) := by
      have hpos_rhs : 0 < Real.sqrt (2 * Real.pi * (j : ℝ)) * ((j : ℝ) / Real.exp 1) ^ j := by positivity
      have hlg := Real.log_le_log hpos_rhs hlo_st
      rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
        Real.log_pow, Real.log_div hj_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlg
      linarith
    have hinv : 1 / (12 * (j : ℝ)) ≤ 1 / (6 * s') := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h2pij : Real.log (2 * Real.pi * (j : ℝ)) = Real.log (2 * Real.pi) + Real.log (j : ℝ) :=
      Real.log_mul (by positivity) hj_pos.ne'
    rw [abs_le]; constructor <;> linarith [hup, hlo, hinv, h2pij, show (0 : ℝ) ≤ 1 / (6 * s') by positivity]
  set δ := (j : ℝ) - s'
  set u := δ / s'
  have hu_le : |u| ≤ 1 / 2 := by
    dsimp only [u]; rw [abs_div, abs_of_pos hs'_pos, div_le_iff₀ hs'_pos]; linarith
  have h1u_eq : 1 + u = (j : ℝ) / s' := by dsimp only [u, δ]; field_simp [hs'_pos.ne']; ring
  have hlog_js : Real.log (j : ℝ) - Real.log s' = Real.log (1 + u) := by
    rw [h1u_eq, Real.log_div hj_pos.ne' hs'_pos.ne']
  have hlog_u := v3_abs_log_one_add_sub_quad_le hu_le
  have hlog_u1 : |Real.log (1 + u)| ≤ 2 * |u| := by
    have h1 := abs_add_le (Real.log (1 + u) - (u - u ^ 2 / 2)) (u - u ^ 2 / 2)
    have h2 : |u - u ^ 2 / 2| ≤ |u| + u ^ 2 / 2 := by
      have := abs_add_le u (-(u ^ 2 / 2))
      rw [← sub_eq_add_neg, abs_neg, abs_of_nonneg (show 0 ≤ u ^ 2 / 2 by positivity)] at this; exact this
    have h3 : |u| ^ 3 ≤ |u| / 4 := by
      have : |u| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg u, hu_le]
      nlinarith [abs_nonneg u, show |u| ^ 3 = |u| * |u| ^ 2 by ring]
    have h4 : u ^ 2 / 2 ≤ |u| / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg u, hu_le]
    have heq : Real.log (1 + u) - (u - u ^ 2 / 2) + (u - u ^ 2 / 2) = Real.log (1 + u) := by ring
    rw [heq] at h1; linarith [h1, h2, h3, h4, hlog_u, abs_nonneg u]
  -- Exact decomposition of the difference:
  have hdiff : Real.log (tiltedWeight ν q j)
      - (((q / 2) * s' ^ 2 + s' + s' * β - (1 / 2) * Real.log (2 * Real.pi * s'))
          - ((q + 1 / s') / 2) * δ ^ 2)
      = -(Real.log (j.factorial : ℝ) - ((j : ℝ) * Real.log (j : ℝ) - (j : ℝ) + (1 / 2) * Real.log (2 * Real.pi * (j : ℝ))))
        - (j : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2))
        + (δ ^ 3 / (2 * s' ^ 2))
        - (1 / 2) * Real.log (1 + u)
        + δ * β := by
    have hlog2pi : Real.log (2 * Real.pi * (j : ℝ)) - Real.log (2 * Real.pi * s') = Real.log (1 + u) := by
      rw [Real.log_mul (by positivity) hj_pos.ne', Real.log_mul (by positivity) hs'_pos.ne']; linarith [hlog_js]
    have hlog_nu : Real.log ν = q * s' + Real.log s' - q / 2 + β := by dsimp only [β]; ring
    have hj_eq : (j : ℝ) = s' + δ := by dsimp only [δ]; ring
    have hu_eq : u = δ / s' := rfl
    rw [hlog_w, hlog_nu, show Real.log (j : ℝ) = Real.log s' + Real.log (1 + u) by linarith [hlog_js],
      show Real.log (2 * Real.pi * (j : ℝ)) = Real.log (2 * Real.pi * s') + Real.log (1 + u) by linarith [hlog2pi],
      hj_eq, hu_eq]
    field_simp [hs'_pos.ne']; ring
  rw [hdiff]
  have hterm2 : |(j : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2))| ≤ (3 / 2) * |δ| ^ 3 / s' ^ 2 := by
    rw [abs_mul, abs_of_pos hj_pos]
    have hj_le : (j : ℝ) ≤ (3 / 2) * s' := by linarith [(abs_le.mp hdist).2]
    have hu3 : |u| ^ 3 = |δ| ^ 3 / s' ^ 3 := by dsimp only [u]; rw [abs_div, abs_of_pos hs'_pos, div_pow]
    calc (j : ℝ) * |Real.log (1 + u) - (u - u ^ 2 / 2)|
          ≤ ((3 / 2) * s') * |u| ^ 3 := mul_le_mul hj_le hlog_u (abs_nonneg _) (by positivity)
      _ = (3 / 2) * |δ| ^ 3 / s' ^ 2 := by rw [hu3]; field_simp [hs'_pos.ne']
  have hterm3 : |δ ^ 3 / (2 * s' ^ 2)| ≤ (1 / 2) * |δ| ^ 3 / s' ^ 2 := by
    rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < 2 * s' ^ 2)]
    exact le_of_eq (by ring)
  have hterm4 : |(1 / 2) * Real.log (1 + u)| ≤ |δ| / s' := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hu_eq : |u| = |δ| / s' := by dsimp only [u]; rw [abs_div, abs_of_pos hs'_pos]
    linarith [hlog_u1, hu_eq]
  have hterm5 : |δ * β| = |δ| * |β| := abs_mul δ β
  -- Combine via triangle inequality:
  have h1 := abs_add_le (-(Real.log (j.factorial : ℝ) - ((j : ℝ) * Real.log (j : ℝ) - (j : ℝ) + (1 / 2) * Real.log (2 * Real.pi * (j : ℝ))))
      - (j : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2)) + δ ^ 3 / (2 * s' ^ 2) - (1 / 2) * Real.log (1 + u)) (δ * β)
  have h2 := abs_add_le (-(Real.log (j.factorial : ℝ) - ((j : ℝ) * Real.log (j : ℝ) - (j : ℝ) + (1 / 2) * Real.log (2 * Real.pi * (j : ℝ))))
      - (j : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2)) + δ ^ 3 / (2 * s' ^ 2)) (-(1 / 2 * Real.log (1 + u)))
  have h3 := abs_add_le (-(Real.log (j.factorial : ℝ) - ((j : ℝ) * Real.log (j : ℝ) - (j : ℝ) + (1 / 2) * Real.log (2 * Real.pi * (j : ℝ))))
      - (j : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2))) (δ ^ 3 / (2 * s' ^ 2))
  have h4 := abs_add_le (-(Real.log (j.factorial : ℝ) - ((j : ℝ) * Real.log (j : ℝ) - (j : ℝ) + (1 / 2) * Real.log (2 * Real.pi * (j : ℝ)))))
      (-((j : ℝ) * (Real.log (1 + u) - (u - u ^ 2 / 2))))
  simp only [abs_neg, sub_eq_add_neg] at h1 h2 h3 h4 hstirl hterm2 ⊢
  linarith [h1, h2, h3, h4, hstirl, hterm2, hterm3, hterm4, hterm5,
    show (0 : ℝ) ≤ |δ| ^ 3 / s' ^ 2 by positivity,
    show (3 / 2 : ℝ) * |δ| ^ 3 / s' ^ 2 = (3 / 2) * (|δ| ^ 3 / s' ^ 2) by ring,
    show (1 / 2 : ℝ) * |δ| ^ 3 / s' ^ 2 = (1 / 2) * (|δ| ^ 3 / s' ^ 2) by ring,
    show 3 * |δ| ^ 3 / s' ^ 2 = 3 * (|δ| ^ 3 / s' ^ 2) by ring]

set_option maxHeartbeats 1600000 in
/-- **Laplace evaluation of `log tiltedZ` and `log v3PiExtrap`:**
for any `ε ∈ (0, 1/4)`, once `q` and `1 / (s' √q)` are small enough relative to `M = 280 + √(4 log(100/ε))`:
1. `|log (tiltedZ A₀ ν q) - ((q/2) s'^2 + s' + s' β - (1/2) log(q s'))| ≤ ε`,
2. For EVERY `1 ≤ j` with `|j - s'| ≤ s' / 2`,
   `|log (v3PiExtrap A₀ q s' j) - (-((q + 1/s')/2) (j - s')^2 - (1/2) log(2 π / q))|
     ≤ ε + 3 |j - s'|^3 / s'^2 + |j - s'| / s' + |j - s'| (10^11 q √q + 10^5 / s') + 1 / (6 s')`. -/
theorem v3TiltedZ_and_piExtrap_asymp {A₀ : ℕ} (hA : 1 ≤ A₀) {q s' ε : ℝ}
    (hq0 : 0 < q) (hq_hi : q ≤ (10 : ℝ) ^ (-16 : ℤ))
    (hs'_lo : 1000 / q ≤ s') (hs'_hi : s' + 1 / q ≤ (A₀ : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hM_q : (280 + Real.sqrt (4 * Real.log (100 / ε))) * Real.sqrt q ≤ ε / 100)
    (hM_s : (280 + Real.sqrt (4 * Real.log (100 / ε))) ^ 3 / (s' * Real.sqrt q) ≤ ε / (10 ^ 7))
    (hM_beta : (280 + Real.sqrt (4 * Real.log (100 / ε))) * (10 : ℝ) ^ 11 * q ≤ ε / 100)
    (hqs_inv : 1 / (q * s') ≤ ε / 20) :
    let ν := v3SaddleNu A₀ q s'
    let β := Real.log ν - (q * s' + Real.log s' - q / 2)
    |Real.log (tiltedZ A₀ ν q)
        - ((q / 2) * s' ^ 2 + s' + s' * β - (1 / 2) * Real.log (q * s'))| ≤ ε
    ∧ ∀ j : ℕ, 1 ≤ j → |(j : ℝ) - s'| ≤ s' / 2 →
      |Real.log (v3PiExtrap A₀ q s' j)
          - (-((q + 1 / s') / 2) * ((j : ℝ) - s') ^ 2 - (1 / 2) * Real.log (2 * Real.pi / q))|
        ≤ ε + 3 * |(j : ℝ) - s'| ^ 3 / s' ^ 2 + |(j : ℝ) - s'| / s'
            + |(j : ℝ) - s'| * ((10 : ℝ) ^ 11 * (q * Real.sqrt q) + (10 : ℝ) ^ 5 / s')
            + 1 / (6 * s') := by
  intro ν β
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hq_le10000 : q ≤ 1 / 10000 := hq_hi.trans (by norm_num)
  have hsq_le : Real.sqrt q ≤ 1 / 10 ^ 8 := by
    rw [Real.sqrt_le_iff]; constructor; · norm_num
    exact hq_hi.trans (by norm_num)
  have hs'_pos : 0 < s' := lt_of_lt_of_le (by positivity) hs'_lo
  have hs'_ge1 : 1 ≤ s' := by
    have : (1 : ℝ) ≤ 1000 / q := by rw [le_div_iff₀ hq0]; linarith
    linarith
  have hs'_lt_A : s' < (A₀ : ℝ) := by linarith [div_pos one_pos hq0]
  have hν_spec := v3SaddleNu_spec hA q hs'_pos hs'_lt_A
  have hν_pos : 0 < ν := hν_spec.1
  have hZ_pos : 0 < tiltedZ A₀ ν q := tiltedZ_pos A₀ hν_pos q
  have hstein := v3SaddleNu_stein_asymp hA hq0 hq_hi hs'_lo hs'_hi
  have hβ_bd : |β| ≤ (10 : ℝ) ^ 11 * (q * Real.sqrt q) + (10 : ℝ) ^ 5 / s' := hstein.2
  -- Mode localization for tail bound:
  have hs'_hi300 : s' + 300 / Real.sqrt q + 2 ≤ (A₀ : ℝ) := by
    have h1 : 300 / Real.sqrt q + 2 ≤ 1 / q := by
      have h2 : 300 / Real.sqrt q ≤ 1 / (2 * q) := by
        rw [div_le_div_iff₀ hsq_pos (by positivity)]; nlinarith [hsq_le, Real.sq_sqrt hq0.le]
      have h3 : (2 : ℝ) ≤ 1 / (2 * q) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith [show 1 / (2 * q) + 1 / (2 * q) = 1 / q by ring]
    linarith
  obtain ⟨a₀, ha₀_le, hinc, hdec, ha₀_lo, ha₀_hi, ha₀_dist⟩ :=
    exists_v3Saddle_mode_localized hA hq0 hq_le10000
      (by linarith [hs'_lo, show 1000 / q = 200 / q + 800 / q by ring, div_pos (by norm_num : (0 : ℝ) < 800) hq0])
      hs'_hi300
  have hfl1 : ⌊1 / Real.sqrt q⌋₊ ≤ ⌊4 * (1 / Real.sqrt q)⌋₊ := Nat.floor_mono (by linarith [div_pos one_pos hsq_pos])
  set M := 280 + Real.sqrt (4 * Real.log (100 / ε))
  have hlog100_pos : 0 < Real.log (100 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hM_ge280 : 280 ≤ M := by dsimp only [M]; linarith [Real.sqrt_nonneg (4 * Real.log (100 / ε))]
  set R := Nat.ceil (M / Real.sqrt q)
  have hR_ge : M / Real.sqrt q ≤ (R : ℝ) := Nat.le_ceil _
  have hR_le : (R : ℝ) ≤ M / Real.sqrt q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hR_ge1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ M / Real.sqrt q := by rw [le_div_iff₀ hsq_pos]; nlinarith [hM_ge280, hsq_le]
    exact_mod_cast (this.trans hR_ge)
  set m := Nat.floor s'
  have hm_le : (m : ℝ) ≤ s' := Nat.floor_le hs'_pos.le
  have hm_ge : s' - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one s']
  have hR_le_half_s : (R : ℝ) + 2 ≤ s' / 2 := by
    have hMq : M / Real.sqrt q ≤ 1 / (4 * q) := by
      rw [div_le_div_iff₀ hsq_pos (by positivity)]
      have h1 : M * Real.sqrt q ≤ 1 / 4 := by linarith
      nlinarith [h1, Real.sq_sqrt hq0.le]
    have h2 : (3 : ℝ) ≤ 1 / (4 * q) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : 1 / (2 * q) ≤ s' / 2 := by
      have : 1 / q ≤ s' := by linarith [hs'_lo, show 1000 / q = 1 / q + 999 / q by ring, div_pos (by norm_num : (0 : ℝ) < 999) hq0]
      linarith [show 1 / (2 * q) = (1 / q) / 2 by ring]
    linarith [hR_le, hMq, h2, h3, show 1 / (4 * q) + 1 / (4 * q) = 1 / (2 * q) by ring]
  have hm_ge_R : R + 1 ≤ m := by
    have : (R : ℝ) + 1 ≤ (m : ℝ) := by linarith [hm_ge, hR_le_half_s, hs'_ge1]
    exact_mod_cast this
  have hmR_le_A : m + R ≤ A₀ := by
    have hMq : M / Real.sqrt q + 2 ≤ 1 / q := by
      have h1 : M * Real.sqrt q ≤ 1 / 4 := by linarith
      have h2 : M / Real.sqrt q ≤ 1 / (4 * q) := by
        rw [div_le_div_iff₀ hsq_pos (by positivity)]; nlinarith [h1, Real.sq_sqrt hq0.le]
      have h3 : (2 : ℝ) ≤ 3 / (4 * q) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith [show 1 / (4 * q) + 3 / (4 * q) = 1 / q by ring]
    have : (m : ℝ) + (R : ℝ) ≤ (A₀ : ℝ) := by linarith [hm_le, hR_le, hMq, hs'_hi]
    exact_mod_cast this
  -- Tail probability of `tiltedPMF` outside `W := Icc (m - R) (m + R)` is `≤ ε / 10`:
  set W := Finset.Icc (m - R) (m + R)
  have hW_sub : W ⊆ Finset.range (A₀ + 1) := by
    intro j hj; rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hj).2; omega
  have hZ_tail : tiltedZ A₀ ν q - ∑ j ∈ W, tiltedWeight ν q j ≤ (ε / 10) * tiltedZ A₀ ν q := by
    set u₀ := Nat.floor ((Real.sqrt (4 * Real.log (100 / ε))) / Real.sqrt q)
    have hu₀_ge1 : 1 ≤ u₀ := by
      have h1 : 1 ≤ Real.sqrt (4 * Real.log (100 / ε)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : 1 ≤ Real.log (100 / ε) := by
          rw [Real.le_log_iff_exp_le (by positivity)]
          have : (400 : ℝ) ≤ 100 / ε := by rw [le_div_iff₀ hε0]; linarith
          linarith [Real.exp_one_lt_d9]
        linarith
      have h2 : (1 : ℝ) ≤ Real.sqrt (4 * Real.log (100 / ε)) / Real.sqrt q := by
        rw [le_div_iff₀ hsq_pos]; nlinarith [h1, hsq_le]
      exact Nat.le_floor (by simpa using h2)
    have hu₀_le_sub : ∀ j ∈ Finset.range (A₀ + 1), j ∉ W → j + u₀ ≤ a₀ ∨ a₀ + u₀ ≤ j := by
      intro j _ hjW
      have hu₀_le : (u₀ : ℝ) ≤ Real.sqrt (4 * Real.log (100 / ε)) / Real.sqrt q := Nat.floor_le (by positivity)
      have hgap : (a₀ : ℝ) - s' ≤ 260 / Real.sqrt q ∧ s' - (a₀ : ℝ) ≤ 260 / Real.sqrt q := by
        have := abs_le.mp ha₀_dist; constructor <;> linarith
      have hR_split : 280 / Real.sqrt q + Real.sqrt (4 * Real.log (100 / ε)) / Real.sqrt q ≤ (R : ℝ) := by
        have : M / Real.sqrt q = 280 / Real.sqrt q + Real.sqrt (4 * Real.log (100 / ε)) / Real.sqrt q := by
          dsimp only [M]; ring
        linarith [hR_ge, this]
      have h20_ge : (2 : ℝ) ≤ 20 / Real.sqrt q := by rw [le_div_iff₀ hsq_pos]; linarith
      have hnot : j < m - R ∨ m + R < j := by
        by_contra h; push Not at h; exact hjW (Finset.mem_Icc.mpr h)
      rcases hnot with hlt | hgt
      · left
        have hj_lt : (j : ℝ) < (m : ℝ) - (R : ℝ) := by
          have : j + R < m := by omega
          have : (j : ℝ) + (R : ℝ) < (m : ℝ) := by exact_mod_cast this
          linarith
        have : (j : ℝ) + (u₀ : ℝ) ≤ (a₀ : ℝ) := by
          linarith [hj_lt, hm_le, hu₀_le, hgap.2, hR_split, h20_ge,
            show 280 / Real.sqrt q = 260 / Real.sqrt q + 20 / Real.sqrt q by ring]
        exact_mod_cast this
      · right
        have hj_gt : (m : ℝ) + (R : ℝ) < (j : ℝ) := by exact_mod_cast hgt
        have : (a₀ : ℝ) + (u₀ : ℝ) ≤ (j : ℝ) := by
          linarith [hj_gt, hm_ge, hu₀_le, hgap.1, hR_split, h20_ge,
            show 280 / Real.sqrt q = 260 / Real.sqrt q + 20 / Real.sqrt q by ring]
        exact_mod_cast this
    have htail_pmf := tiltedPMF_tail_sum_le hν_pos hq0 hq_le10000 ha₀_le hinc hdec ha₀_lo (by omega) hu₀_ge1
    have hsub_tail : (Finset.range (A₀ + 1) \ W) ⊆ (Finset.range (A₀ + 1)).filter (fun a => a + u₀ ≤ a₀ ∨ a₀ + u₀ ≤ a) := by
      intro j hj; rw [Finset.mem_sdiff] at hj; exact Finset.mem_filter.mpr ⟨hj.1, hu₀_le_sub j hj.1 hj.2⟩
    have hsum_sdiff : ∑ j ∈ Finset.range (A₀ + 1) \ W, tiltedPMF A₀ ν q j
        ≤ 2 * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_tail fun j _ _ => tiltedPMF_nonneg A₀ hν_pos q j).trans htail_pmf
    -- Show `2 * exp (-(q/2) * u₀ * (u₀ - 1)) ≤ ε / 10`:
    have hu₀_sq : Real.log (100 / ε) ≤ (q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1) := by
      set B := Real.sqrt (4 * Real.log (100 / ε))
      have hB_ge1 : 1 ≤ B := by
        dsimp only [B]; rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : 1 ≤ Real.log (100 / ε) := by
          rw [Real.le_log_iff_exp_le (by positivity)]
          have : (400 : ℝ) ≤ 100 / ε := by rw [le_div_iff₀ hε0]; linarith
          linarith [Real.exp_one_lt_d9]
        linarith
      have hu₀_gt : B / Real.sqrt q - 1 < (u₀ : ℝ) := by linarith [Nat.lt_floor_add_one (B / Real.sqrt q)]
      have h1_le : 2 ≤ B / (4 * Real.sqrt q) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [hB_ge1, hsq_le]
      have hu1 : (3 / 4 : ℝ) * (B / Real.sqrt q) ≤ (u₀ : ℝ) - 1 := by
        linarith [hu₀_gt, h1_le, show B / (4 * Real.sqrt q) = (1 / 4) * (B / Real.sqrt q) by ring]
      have hu2 : (3 / 4 : ℝ) * (B / Real.sqrt q) ≤ (u₀ : ℝ) := by linarith
      have hmul := mul_le_mul hu2 hu1 (by positivity) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ q / 2 by positivity)
      have hB2 : B ^ 2 = 4 * Real.log (100 / ε) := Real.sq_sqrt (by positivity)
      have hrew : (q / 2) * ((3 / 4 : ℝ) * (B / Real.sqrt q) * ((3 / 4 : ℝ) * (B / Real.sqrt q)))
          = (9 / 8 : ℝ) * Real.log (100 / ε) := by
        have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
        have hB_sq : (B / Real.sqrt q) ^ 2 = 4 * Real.log (100 / ε) / q := by rw [div_pow, hB2, hsq]
        calc (q / 2) * ((3 / 4 : ℝ) * (B / Real.sqrt q) * ((3 / 4 : ℝ) * (B / Real.sqrt q)))
              = (q / 2) * (9 / 16) * (B / Real.sqrt q) ^ 2 := by ring
          _ = (q / 2) * (9 / 16) * (4 * Real.log (100 / ε) / q) := by rw [hB_sq]
          _ = (9 / 8 : ℝ) * Real.log (100 / ε) := by field_simp [hq0.ne']; ring
      linarith [hmul2, hrew, hlog100_pos,
        show (q / 2) * ((u₀ : ℝ) * ((u₀ : ℝ) - 1)) = (q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1) by ring]
    have h2exp : 2 * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1)) ≤ ε / 10 := by
      calc 2 * Real.exp (-(q / 2) * (u₀ : ℝ) * ((u₀ : ℝ) - 1))
            ≤ 2 * Real.exp (-Real.log (100 / ε)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        _ = 2 * (ε / 100) := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hε0.ne']
        _ ≤ ε / 10 := by linarith
    have hsum_eq : (tiltedZ A₀ ν q - ∑ j ∈ W, tiltedWeight ν q j) / tiltedZ A₀ ν q
        = ∑ j ∈ Finset.range (A₀ + 1) \ W, tiltedPMF A₀ ν q j := by
      have hcongr : ∑ j ∈ Finset.range (A₀ + 1) \ W, tiltedPMF A₀ ν q j
          = ∑ j ∈ Finset.range (A₀ + 1) \ W, tiltedWeight ν q j / tiltedZ A₀ ν q :=
        Finset.sum_congr rfl fun j hj => by
          unfold tiltedPMF
          exact ite_eq_left_iff.mpr fun h => (h (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1))).elim
      rw [hcongr, ← Finset.sum_div, Finset.sum_sdiff_eq_sub hW_sub]; rfl
    have hle := hsum_sdiff.trans h2exp
    rw [← hsum_eq, div_le_iff₀ hZ_pos] at hle; exact hle
  -- Now evaluate `∑ j ∈ W, tiltedWeight ν q j` via `v3_log_tiltedWeight_approx` + `discrete_gaussian_sum_bounds`:
  set C₀ := (q / 2) * s' ^ 2 + s' + s' * β - (1 / 2) * Real.log (2 * Real.pi * s')
  set α := q + 1 / s'
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 2 * q := by
    have : 1 / s' ≤ q := by
      rw [div_le_iff₀ hs'_pos]
      have : 1 / q ≤ s' := by linarith [hs'_lo, show 1000 / q = 1 / q + 999 / q by ring, div_pos (by norm_num : (0 : ℝ) < 999) hq0]
      nlinarith [hq0, (div_le_iff₀ hq0).mp this]
    dsimp only [α]; linarith
  have hpt_err : ∀ j ∈ W, |Real.log (tiltedWeight ν q j) - (C₀ - (α / 2) * ((j : ℝ) - (m : ℝ)) ^ 2)| ≤ ε / 4 := by
    intro j hj
    have hj_lo : m - R ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_hi : j ≤ m + R := (Finset.mem_Icc.mp hj).2
    have hj1 : 1 ≤ j := by omega
    have hjm_abs : |(j : ℝ) - (m : ℝ)| ≤ (R : ℝ) := by
      rw [abs_le]; constructor
      · have : (m : ℝ) - (R : ℝ) ≤ (j : ℝ) := by
          have : m ≤ j + R := by omega
          have : (m : ℝ) ≤ (j : ℝ) + (R : ℝ) := by exact_mod_cast this
          linarith
        linarith
      · have : (j : ℝ) ≤ (m : ℝ) + (R : ℝ) := by exact_mod_cast hj_hi
        linarith
    have hjs_abs : |(j : ℝ) - s'| ≤ (R : ℝ) + 1 := by
      have h1 := abs_add_le ((j : ℝ) - (m : ℝ)) ((m : ℝ) - s')
      have h2 : |(m : ℝ) - s'| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hm_le, hm_ge]
      rw [show (j : ℝ) - (m : ℝ) + ((m : ℝ) - s') = (j : ℝ) - s' by ring] at h1; linarith
    have hjs_half : |(j : ℝ) - s'| ≤ s' / 2 := by linarith [hjs_abs, hR_le_half_s]
    have hlw := v3_log_tiltedWeight_approx (q := q) hν_pos hs'_ge1 hj1 hjs_half
    -- Shift `(j - s')^2` to `(j - m)^2`: `|(j - s')^2 - (j - m)^2| ≤ 2 * (R + 1)`
    have hshift : |(α / 2) * ((j : ℝ) - s') ^ 2 - (α / 2) * ((j : ℝ) - (m : ℝ)) ^ 2| ≤ α * ((R : ℝ) + 1) := by
      have hfac : ((j : ℝ) - s') ^ 2 - ((j : ℝ) - (m : ℝ)) ^ 2
          = ((m : ℝ) - s') * (2 * ((j : ℝ) - (m : ℝ)) + ((m : ℝ) - s')) := by ring
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < α / 2), hfac, abs_mul]
      have hms : |(m : ℝ) - s'| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hm_le, hm_ge]
      have h2jm : |2 * ((j : ℝ) - (m : ℝ)) + ((m : ℝ) - s')| ≤ 2 * (R : ℝ) + 1 := by
        have := abs_add_le (2 * ((j : ℝ) - (m : ℝ))) ((m : ℝ) - s')
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this; linarith
      have hprod : |(m : ℝ) - s'| * |2 * ((j : ℝ) - (m : ℝ)) + ((m : ℝ) - s')| ≤ 2 * (R : ℝ) + 2 := by
        calc _ ≤ 1 * (2 * (R : ℝ) + 1) := mul_le_mul hms h2jm (abs_nonneg _) (by norm_num)
          _ ≤ 2 * (R : ℝ) + 2 := by linarith
      nlinarith [hα_pos]
    -- Bound every error piece by `ε / 20` using `hM_q, hM_s, hM_beta, hqs_inv`:
    have hR1_le : (R : ℝ) + 1 ≤ 2 * M / Real.sqrt q := by
      have h2_le : (2 : ℝ) ≤ M / Real.sqrt q := by rw [le_div_iff₀ hsq_pos]; nlinarith [hM_ge280, hsq_le]
      linarith [hR_le, show 2 * M / Real.sqrt q = M / Real.sqrt q + M / Real.sqrt q by ring]
    have hE1 : 3 * |(j : ℝ) - s'| ^ 3 / s' ^ 2 ≤ ε / 20 := by
      have hcub : |(j : ℝ) - s'| ^ 3 ≤ (2 * M / Real.sqrt q) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) (hjs_abs.trans hR1_le) 3
      have h1 : 3 * |(j : ℝ) - s'| ^ 3 / s' ^ 2 ≤ 24 * M ^ 3 / (s' ^ 2 * q * Real.sqrt q) := by
        have hrew : (2 * M / Real.sqrt q) ^ 3 = 8 * M ^ 3 / (q * Real.sqrt q) := by
          rw [div_pow, mul_pow]
          have : Real.sqrt q ^ 3 = q * Real.sqrt q := by
            calc Real.sqrt q ^ 3 = Real.sqrt q ^ 2 * Real.sqrt q := by ring
              _ = q * Real.sqrt q := by rw [Real.sq_sqrt hq0.le]
          rw [this]; ring
        calc 3 * |(j : ℝ) - s'| ^ 3 / s' ^ 2 ≤ 3 * (2 * M / Real.sqrt q) ^ 3 / s' ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcub (by norm_num)) (by positivity)
          _ = 24 * M ^ 3 / (s' ^ 2 * q * Real.sqrt q) := by rw [hrew]; field_simp [hs'_pos.ne', hq0.ne', hsq_pos.ne']; ring
      have hqs1 : 1 ≤ q * s' := by
        have : 1 / q ≤ s' := by linarith [hs'_lo, show 1000 / q = 1 / q + 999 / q by ring, div_pos (by norm_num : (0 : ℝ) < 999) hq0]
        linarith only [(div_le_iff₀ hq0).mp this, mul_comm q s']
      have h2 : 24 * M ^ 3 / (s' ^ 2 * q * Real.sqrt q) ≤ 24 * (M ^ 3 / (s' * Real.sqrt q)) := by
        rw [show 24 * (M ^ 3 / (s' * Real.sqrt q)) = 24 * M ^ 3 / (s' * Real.sqrt q) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hnn : 0 ≤ 24 * M ^ 3 * (s' * Real.sqrt q) := by positivity
        nlinarith [hqs1, show s' ^ 2 * q * Real.sqrt q = (q * s') * (s' * Real.sqrt q) by ring]
      linarith [h1, h2, hM_s]
    have hE2 : |(j : ℝ) - s'| / s' ≤ ε / 20 := by
      have h1 : |(j : ℝ) - s'| / s' ≤ 2 * M / (s' * Real.sqrt q) := by
        calc |(j : ℝ) - s'| / s' ≤ (2 * M / Real.sqrt q) / s' := div_le_div_of_nonneg_right (hjs_abs.trans hR1_le) hs'_pos.le
          _ = 2 * M / (s' * Real.sqrt q) := by field_simp [hs'_pos.ne', hsq_pos.ne']
      have hMle : M ≤ M ^ 3 := by
        have hnn : 0 ≤ M * (M - 1) * (M + 1) := mul_nonneg (mul_nonneg (by linarith only [hM_ge280]) (by linarith only [hM_ge280])) (by linarith only [hM_ge280])
        linarith only [hnn, show M ^ 3 - M = M * (M - 1) * (M + 1) by ring]
      have h2 : 2 * M / (s' * Real.sqrt q) ≤ 2 * (M ^ 3 / (s' * Real.sqrt q)) := by
        rw [show 2 * (M ^ 3 / (s' * Real.sqrt q)) = 2 * M ^ 3 / (s' * Real.sqrt q) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [h1, h2, hM_s]
    have hE3 : |(j : ℝ) - s'| * |β| ≤ ε / 20 := by
      have h1 : |(j : ℝ) - s'| * |β| ≤ (2 * M / Real.sqrt q) * ((10 : ℝ) ^ 11 * (q * Real.sqrt q) + (10 : ℝ) ^ 5 / s') :=
        mul_le_mul (hjs_abs.trans hR1_le) hβ_bd (abs_nonneg _) (by positivity)
      have hrew : (2 * M / Real.sqrt q) * ((10 : ℝ) ^ 11 * (q * Real.sqrt q) + (10 : ℝ) ^ 5 / s')
          = 2 * (M * (10 : ℝ) ^ 11 * q) + 2 * (10 : ℝ) ^ 5 * (M / (s' * Real.sqrt q)) := by
        field_simp [hsq_pos.ne', hs'_pos.ne']
      have hMle : M ≤ M ^ 3 := by
        have hnn : 0 ≤ M * (M - 1) * (M + 1) := mul_nonneg (mul_nonneg (by linarith only [hM_ge280]) (by linarith only [hM_ge280])) (by linarith only [hM_ge280])
        linarith only [hnn, show M ^ 3 - M = M * (M - 1) * (M + 1) by ring]
      have h2 : M / (s' * Real.sqrt q) ≤ M ^ 3 / (s' * Real.sqrt q) :=
        div_le_div_of_nonneg_right hMle (by positivity)
      linarith [h1, hrew, h2, hM_beta, hM_s]
    have hE4 : 1 / (6 * s') ≤ ε / 20 := by
      have h1 : 1 / (6 * s') ≤ 1 / (q * s') := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hq_le10000, hs'_pos]
      linarith [h1, hqs_inv]
    have hE5 : α * ((R : ℝ) + 1) ≤ ε / 20 := by
      calc α * ((R : ℝ) + 1) ≤ (2 * q) * (2 * M / Real.sqrt q) := mul_le_mul hα_le hR1_le (by positivity) (by positivity)
        _ = 4 * (M * Real.sqrt q) := by
              calc (2 * q) * (2 * M / Real.sqrt q)
                    = (2 * (Real.sqrt q * Real.sqrt q)) * (2 * M / Real.sqrt q) := by rw [Real.mul_self_sqrt hq0.le]
                _ = 4 * (M * Real.sqrt q) := by field_simp [hsq_pos.ne']; ring
        _ ≤ ε / 20 := by linarith [hM_q]
    have htri := abs_add_le
      (Real.log (tiltedWeight ν q j) - (C₀ - (α / 2) * ((j : ℝ) - s') ^ 2))
      ((α / 2) * ((j : ℝ) - (m : ℝ)) ^ 2 - (α / 2) * ((j : ℝ) - s') ^ 2)
    have hrew : Real.log (tiltedWeight ν q j) - (C₀ - (α / 2) * ((j : ℝ) - s') ^ 2)
        + ((α / 2) * ((j : ℝ) - (m : ℝ)) ^ 2 - (α / 2) * ((j : ℝ) - s') ^ 2)
        = Real.log (tiltedWeight ν q j) - (C₀ - (α / 2) * ((j : ℝ) - (m : ℝ)) ^ 2) := by ring
    rw [hrew, abs_sub_comm ((α / 2) * ((j : ℝ) - (m : ℝ)) ^ 2)] at htri
    dsimp only [C₀, α] at htri ⊢; linarith only [htri, hlw, hshift, hE1, hE2, hE3, hE4, hE5]
  -- Sum over `W` = `exp C₀ * exp(± ε/4) * ∑_{u ∈ Icc (-R) R} exp(-α u^2 / 2)`:
  set Gsum := ∑ u ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), Real.exp (-α * ((u : ℝ) ^ 2) / 2)
  have hGsum_eq : ∑ j ∈ W, Real.exp (C₀ - (α / 2) * ((j : ℝ) - (m : ℝ)) ^ 2) = Real.exp C₀ * Gsum := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => (j : ℤ) - (m : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro u hu; rw [Finset.mem_Icc] at hu
      refine ⟨(u + (m : ℤ)).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _
      rw [← Real.exp_add]; congr 1; push_cast; ring
  have hW_lo : Real.exp (-ε / 4) * (Real.exp C₀ * Gsum) ≤ ∑ j ∈ W, tiltedWeight ν q j := by
    rw [← hGsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Real.exp_add, ← Real.exp_log (tiltedWeight_pos hν_pos q j)]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hpt_err j hj)).1])
  have hW_hi : ∑ j ∈ W, tiltedWeight ν q j ≤ Real.exp (ε / 4) * (Real.exp C₀ * Gsum) := by
    rw [← hGsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Real.exp_add, ← Real.exp_log (tiltedWeight_pos hν_pos q j)]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hpt_err j hj)).2])
  -- Evaluate `Gsum` via `discrete_gaussian_sum_bounds`:
  have hG_bd := discrete_gaussian_sum_bounds hα_pos hR_ge1
  set S_gauss := Real.sqrt (2 * Real.pi / α)
  have hS_pos : 0 < S_gauss := Real.sqrt_pos.mpr (by positivity)
  have hS_ge : 1 / Real.sqrt q ≤ S_gauss := by
    dsimp only [S_gauss]
    rw [show 1 / Real.sqrt q = Real.sqrt (1 / q) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact Real.sqrt_le_sqrt (by rw [div_le_div_iff₀ hq0 hα_pos]; nlinarith [Real.pi_gt_three, hα_le])
  have hG_err : |Gsum - S_gauss| ≤ (ε / 10) * S_gauss := by
    have h3 : (3 : ℝ) ≤ (ε / 20) * S_gauss := by
      have h1 : 3 * Real.sqrt q ≤ ε / 20 := by nlinarith only [hM_q, hM_ge280, hsq_pos]
      have h2 : 3 ≤ (ε / 20) * (1 / Real.sqrt q) := by
        rw [show (ε / 20) * (1 / Real.sqrt q) = (ε / 20) / Real.sqrt q by ring, le_div_iff₀ hsq_pos]; linarith only [h1]
      exact h2.trans (mul_le_mul_of_nonneg_left hS_ge (by linarith only [hε0]))
    have htail_g : 4 * Real.exp (-(α * (R : ℝ) ^ 2 / 2)) / (α * (R : ℝ)) ≤ (ε / 20) * S_gauss := by
      have hαR_ge : 280 * Real.sqrt q ≤ α * (R : ℝ) := by
        have h1 : q * (M / Real.sqrt q) = M * Real.sqrt q := by
          calc q * (M / Real.sqrt q) = (Real.sqrt q * Real.sqrt q) * (M / Real.sqrt q) := by rw [Real.mul_self_sqrt hq0.le]
            _ = M * Real.sqrt q := by field_simp [hsq_pos.ne']
        have h2 : q * (M / Real.sqrt q) ≤ α * (R : ℝ) :=
          mul_le_mul (by dsimp only [α]; linarith [div_pos one_pos hs'_pos]) hR_ge (by positivity) hα_pos.le
        nlinarith only [h1, h2, hM_ge280, hsq_pos]
      have hαR2 : 2 * Real.log (100 / ε) ≤ α * (R : ℝ) ^ 2 / 2 := by
        have hR2 : (M / Real.sqrt q) ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hR_ge 2
        have hM2 : 4 * Real.log (100 / ε) ≤ M ^ 2 := by
          have h1 : Real.sqrt (4 * Real.log (100 / ε)) ≤ M := by dsimp only [M]; linarith
          calc 4 * Real.log (100 / ε) = (Real.sqrt (4 * Real.log (100 / ε))) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        have hqM2 : (q / 2) * (M / Real.sqrt q) ^ 2 = M ^ 2 / 2 := by
          rw [div_pow, Real.sq_sqrt hq0.le]; field_simp [hq0.ne']
        have h1 : (q / 2) * (M / Real.sqrt q) ^ 2 ≤ (α / 2) * (R : ℝ) ^ 2 :=
          mul_le_mul (by dsimp only [α]; linarith [div_pos one_pos hs'_pos]) hR2 (by positivity) (by positivity)
        linarith only [h1, hqM2, hM2, show (α / 2) * (R : ℝ) ^ 2 = α * (R : ℝ) ^ 2 / 2 by ring]
      have hexp_le : Real.exp (-(α * (R : ℝ) ^ 2 / 2)) ≤ (ε / 100) ^ 2 := by
        calc Real.exp (-(α * (R : ℝ) ^ 2 / 2)) ≤ Real.exp (-(2 * Real.log (100 / ε))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (-Real.log (100 / ε))) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; ring
          _ = (ε / 100) ^ 2 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hε0.ne']
      calc 4 * Real.exp (-(α * (R : ℝ) ^ 2 / 2)) / (α * (R : ℝ))
            ≤ 4 * (ε / 100) ^ 2 / (280 * Real.sqrt q) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity) hαR_ge
        _ = (ε / 700000) * ε * (1 / Real.sqrt q) := by field_simp [hsq_pos.ne']; ring
        _ ≤ (ε / 20) * (1 / Real.sqrt q) := by
              have hcoef : (ε / 700000) * ε ≤ ε / 20 := by nlinarith only [hε0, hε1]
              exact mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ ≤ (ε / 20) * S_gauss := mul_le_mul_of_nonneg_left hS_ge (by positivity)
    have hG_bd' : |Gsum - S_gauss| ≤ 3 + 4 * Real.exp (-(α * (R : ℝ) ^ 2 / 2)) / (α * (R : ℝ)) := hG_bd
    linarith only [hG_bd', h3, htail_g]
  -- Combine `hZ_tail`, `hW_lo`, `hW_hi`, `hG_err` to bound `|log Z - (C₀ + log S_gauss)|`:
  have hGsum_pos : 0 < Gsum := by nlinarith only [(abs_le.mp hG_err).1, hS_pos, hε1]
  have hW_le_Z : ∑ j ∈ W, tiltedWeight ν q j ≤ tiltedZ A₀ ν q :=
    Finset.sum_le_sum_of_subset_of_nonneg hW_sub fun j _ _ => (tiltedWeight_pos hν_pos q j).le
  have hZ_lo_mul : Real.exp (-ε / 4) * (1 - ε / 10) * (Real.exp C₀ * S_gauss) ≤ tiltedZ A₀ ν q := by
    have hG_lo : (1 - ε / 10) * S_gauss ≤ Gsum := by linarith only [(abs_le.mp hG_err).1]
    calc _ = Real.exp (-ε / 4) * (Real.exp C₀ * ((1 - ε / 10) * S_gauss)) := by ring
      _ ≤ Real.exp (-ε / 4) * (Real.exp C₀ * Gsum) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_lo (Real.exp_pos _).le) (Real.exp_pos _).le
      _ ≤ ∑ j ∈ W, tiltedWeight ν q j := hW_lo
      _ ≤ tiltedZ A₀ ν q := hW_le_Z
  have hZ_hi_mul : (1 - ε / 10) * tiltedZ A₀ ν q ≤ Real.exp (ε / 4) * (1 + ε / 10) * (Real.exp C₀ * S_gauss) := by
    have hG_hi : Gsum ≤ (1 + ε / 10) * S_gauss := by linarith only [(abs_le.mp hG_err).2]
    calc (1 - ε / 10) * tiltedZ A₀ ν q ≤ ∑ j ∈ W, tiltedWeight ν q j := by linarith only [hZ_tail]
      _ ≤ Real.exp (ε / 4) * (Real.exp C₀ * Gsum) := hW_hi
      _ ≤ Real.exp (ε / 4) * (Real.exp C₀ * ((1 + ε / 10) * S_gauss)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_hi (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = _ := by ring
  have hlog_Z_S : |Real.log (tiltedZ A₀ ν q) - (C₀ + Real.log S_gauss)| ≤ (3 / 4 : ℝ) * ε := by
    have h1m_pos : 0 < 1 - ε / 10 := by linarith
    have h1p_pos : 0 < 1 + ε / 10 := by linarith
    have hlog_1m : -ε / 5 ≤ Real.log (1 - ε / 10) := by
      have := le_log_one_sub_quad (show 0 ≤ ε / 10 by positivity) (by linarith)
      nlinarith [sq_nonneg ε, hε1]
    have hlog_1p : Real.log (1 + ε / 10) ≤ ε / 10 := by linarith [Real.log_le_sub_one_of_pos h1p_pos]
    have hlo : Real.log (Real.exp (-ε / 4) * (1 - ε / 10) * (Real.exp C₀ * S_gauss)) ≤ Real.log (tiltedZ A₀ ν q) :=
      Real.log_le_log (by positivity) hZ_lo_mul
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne' h1m_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp, Real.log_exp] at hlo
    have hhi : Real.log ((1 - ε / 10) * tiltedZ A₀ ν q)
        ≤ Real.log (Real.exp (ε / 4) * (1 + ε / 10) * (Real.exp C₀ * S_gauss)) :=
      Real.log_le_log (by positivity) hZ_hi_mul
    rw [Real.log_mul h1m_pos.ne' hZ_pos.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos _).ne' h1p_pos.ne', Real.log_mul (Real.exp_pos _).ne' hS_pos.ne',
      Real.log_exp, Real.log_exp] at hhi
    rw [abs_le]; constructor <;> linarith only [hlo, hhi, hlog_1m, hlog_1p]
  -- Compare `C₀ + log S_gauss` with `(q/2) s'^2 + s' + s' β - (1/2) log(q s')`:
  have hCS_diff : |(C₀ + Real.log S_gauss) - ((q / 2) * s' ^ 2 + s' + s' * β - (1 / 2) * Real.log (q * s'))| ≤ ε / 4 := by
    have hS_log : Real.log S_gauss = (1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log α := by
      dsimp only [S_gauss]
      rw [Real.log_sqrt (by positivity), Real.log_div (by positivity) hα_pos.ne']; ring
    have h2pis : Real.log (2 * Real.pi * s') = Real.log (2 * Real.pi) + Real.log s' :=
      Real.log_mul (by positivity) hs'_pos.ne'
    have hαs : α * s' = q * s' + 1 := by dsimp only [α]; field_simp [hs'_pos.ne']
    have hdiff_eq : (C₀ + Real.log S_gauss) - ((q / 2) * s' ^ 2 + s' + s' * β - (1 / 2) * Real.log (q * s'))
        = -(1 / 2) * Real.log (1 + 1 / (q * s')) := by
      dsimp only [C₀]
      rw [hS_log, h2pis]
      have h1 : Real.log (1 + 1 / (q * s')) = Real.log (q * s' + 1) - Real.log (q * s') := by
        rw [show 1 + 1 / (q * s') = (q * s' + 1) / (q * s') by field_simp [hq0.ne', hs'_pos.ne'],
          Real.log_div (by positivity) (by positivity)]
      have h2 : Real.log (q * s' + 1) = Real.log α + Real.log s' := by
        rw [← hαs, Real.log_mul hα_pos.ne' hs'_pos.ne']
      linarith
    rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (Real.log_nonneg (by linarith [div_pos one_pos (mul_pos hq0 hs'_pos)]))]
    have hlg : Real.log (1 + 1 / (q * s')) ≤ 1 / (q * s') := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (q * s') by positivity)]
    linarith only [hlg, hqs_inv, hε0]
  have hlogZ_res : |Real.log (tiltedZ A₀ ν q) - ((q / 2) * s' ^ 2 + s' + s' * β - (1 / 2) * Real.log (q * s'))| ≤ ε := by
    have htri := abs_add_le (Real.log (tiltedZ A₀ ν q) - (C₀ + Real.log S_gauss))
      ((C₀ + Real.log S_gauss) - ((q / 2) * s' ^ 2 + s' + s' * β - (1 / 2) * Real.log (q * s')))
    have hrew : Real.log (tiltedZ A₀ ν q) - (C₀ + Real.log S_gauss)
        + ((C₀ + Real.log S_gauss) - ((q / 2) * s' ^ 2 + s' + s' * β - (1 / 2) * Real.log (q * s')))
        = Real.log (tiltedZ A₀ ν q) - ((q / 2) * s' ^ 2 + s' + s' * β - (1 / 2) * Real.log (q * s')) := by ring
    rw [hrew] at htri; linarith only [htri, hlog_Z_S, hCS_diff]
  refine ⟨hlogZ_res, ?_⟩
  intro j hj1 hdist
  have hlw := v3_log_tiltedWeight_approx (q := q) hν_pos hs'_ge1 hj1 hdist
  have hpi_log : Real.log (v3PiExtrap A₀ q s' j)
      = Real.log (tiltedWeight ν q j) - Real.log (tiltedZ A₀ ν q) := by
    unfold v3PiExtrap; exact Real.log_div (tiltedWeight_pos hν_pos q j).ne' hZ_pos.ne'
  have hconst_id : C₀ - ((q / 2) * s' ^ 2 + s' + s' * β - (1 / 2) * Real.log (q * s'))
      = -(1 / 2) * Real.log (2 * Real.pi / q) := by
    dsimp only [C₀]
    rw [Real.log_mul (by positivity) hs'_pos.ne', Real.log_mul hq0.ne' hs'_pos.ne',
      Real.log_div (by positivity) hq0.ne']; ring
  have htri := abs_add_le
    (Real.log (tiltedWeight ν q j) - (C₀ - (α / 2) * ((j : ℝ) - s') ^ 2))
    (-(Real.log (tiltedZ A₀ ν q) - ((q / 2) * s' ^ 2 + s' + s' * β - (1 / 2) * Real.log (q * s'))))
  rw [abs_neg] at htri
  have hrew : Real.log (tiltedWeight ν q j) - (C₀ - (α / 2) * ((j : ℝ) - s') ^ 2)
      + -(Real.log (tiltedZ A₀ ν q) - ((q / 2) * s' ^ 2 + s' + s' * β - (1 / 2) * Real.log (q * s')))
      = Real.log (v3PiExtrap A₀ q s' j) - (-(α / 2) * ((j : ℝ) - s') ^ 2 - (1 / 2) * Real.log (2 * Real.pi / q)) := by
    rw [hpi_log]; linarith [hconst_id]
  rw [hrew] at htri
  have hβ_mul : |(j : ℝ) - s'| * |β| ≤ |(j : ℝ) - s'| * ((10 : ℝ) ^ 11 * (q * Real.sqrt q) + (10 : ℝ) ^ 5 / s') :=
    mul_le_mul_of_nonneg_left hβ_bd (abs_nonneg _)
  dsimp only [α] at htri ⊢; linarith only [htri, hlw, hlogZ_res, hβ_mul]


/-- Exact asymptotic formula for `v3SInt A₀ q v l` from `tiltedZ` Laplace evaluation:
`l * (s' * β) - v * β = 0` identically, so the `O(q √q)` tilt error cancels completely! -/
theorem v3SInt_asymp_of_tiltedZ {A₀ v l : ℕ} {q ε : ℝ}
    (hv : 1 ≤ v) (hl : 1 ≤ l) (hvl : l ≤ v) (_hq0 : 0 < q)
    (hZ : |Real.log (tiltedZ A₀ (v3SaddleNu A₀ q ((v : ℝ) / (l : ℝ))) q)
        - ((q / 2) * ((v : ℝ) / (l : ℝ)) ^ 2 + (v : ℝ) / (l : ℝ)
            + ((v : ℝ) / (l : ℝ)) * (Real.log (v3SaddleNu A₀ q ((v : ℝ) / (l : ℝ)))
                - (q * ((v : ℝ) / (l : ℝ)) + Real.log ((v : ℝ) / (l : ℝ)) - q / 2))
            - (1 / 2) * Real.log (q * ((v : ℝ) / (l : ℝ))))| ≤ ε) :
    let s' := (v : ℝ) / (l : ℝ)
    |v3SInt A₀ q v l
        - ((v : ℝ) * (Real.log (l : ℝ) - (q / 2) * (s' - 1))
            - (l : ℝ) * Real.log (l : ℝ) + (l : ℝ)
            - ((l : ℝ) / 2) * Real.log (q * s') + (1 / 2) * Real.log s')|
      ≤ (l : ℝ) * ε + 1 / (6 * (l : ℝ)) := by
  intro s'
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs'_pos : 0 < s' := div_pos hv_pos hl_pos
  have hstirl : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2) * Real.log (2 * Real.pi * (m : ℝ)) ≤ Real.log (m.factorial : ℝ)
      ∧ Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) - (m : ℝ)
          + (1 / 2) * Real.log (2 * Real.pi * (m : ℝ)) + 1 / (12 * (m : ℝ)) := fun m hm => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2pi : Real.log (2 * Real.pi * (m : ℝ)) = Real.log (2 * Real.pi) + Real.log (m : ℝ) :=
      Real.log_mul (by positivity) hm_pos.ne'
    constructor
    · have hlg := Real.log_le_log (by positivity : 0 < Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m)
        (Stirling.le_factorial_stirling m)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
        Real.log_pow, Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlg; linarith only [hlg]
    · linarith only [log_factorial_le_robbins hm, h2pi]
  have hsv := hstirl v hv; have hsl := hstirl l hl
  have hinv_le : 1 / (12 * (v : ℝ)) ≤ 1 / (12 * (l : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (l : ℝ) ≤ (v : ℝ) := by exact_mod_cast hvl
    linarith only [this]
  have hfac_diff : |(Real.log (v.factorial : ℝ) - Real.log (l.factorial : ℝ))
      - ((v : ℝ) * Real.log (l : ℝ) + (v : ℝ) * Real.log s' - (v : ℝ)
          - (l : ℝ) * Real.log (l : ℝ) + (l : ℝ) + (1 / 2) * Real.log s')| ≤ 1 / (6 * (l : ℝ)) := by
    have hlv : Real.log (v : ℝ) = Real.log (l : ℝ) + Real.log s' := by dsimp only [s']; rw [Real.log_div hv_pos.ne' hl_pos.ne']; ring
    have h2piv : Real.log (2 * Real.pi * (v : ℝ)) - Real.log (2 * Real.pi * (l : ℝ)) = Real.log s' := by
      rw [Real.log_mul (by positivity) hv_pos.ne', Real.log_mul (by positivity) hl_pos.ne']; linarith only [hlv]
    have hrew : ((v : ℝ) * Real.log (v : ℝ) - (v : ℝ) + (1 / 2) * Real.log (2 * Real.pi * (v : ℝ)))
        - ((l : ℝ) * Real.log (l : ℝ) - (l : ℝ) + (1 / 2) * Real.log (2 * Real.pi * (l : ℝ)))
        = (v : ℝ) * Real.log (l : ℝ) + (v : ℝ) * Real.log s' - (v : ℝ)
          - (l : ℝ) * Real.log (l : ℝ) + (l : ℝ) + (1 / 2) * Real.log s' := by rw [hlv]; linarith only [h2piv]
    have h12 : 1 / (12 * (l : ℝ)) ≤ 1 / (6 * (l : ℝ)) := by
      have : 0 ≤ 1 / (12 * (l : ℝ)) := by positivity
      linarith only [this, show 1 / (6 * (l : ℝ)) = 2 * (1 / (12 * (l : ℝ))) by ring]
    rw [abs_le]; constructor <;> linarith only [hsv.1, hsv.2, hsl.1, hsl.2, hinv_le, hrew, h12]
  have hleg_diff : |v3Legendre A₀ q v l
      - (-(q / 2) * (v : ℝ) * (s' - 1) + (v : ℝ) - (v : ℝ) * Real.log s'
          - ((l : ℝ) / 2) * Real.log (q * s'))| ≤ (l : ℝ) * ε := by
    set ν := v3SaddleNu A₀ q s'
    have hrew : v3Legendre A₀ q v l
        - (-(q / 2) * (v : ℝ) * (s' - 1) + (v : ℝ) - (v : ℝ) * Real.log s' - ((l : ℝ) / 2) * Real.log (q * s'))
        = (l : ℝ) * (Real.log (tiltedZ A₀ ν q)
            - ((q / 2) * s' ^ 2 + s' + s' * (Real.log ν - (q * s' + Real.log s' - q / 2))
                - (1 / 2) * Real.log (q * s'))) := by
      unfold v3Legendre
      have hv_eq : (v : ℝ) = (l : ℝ) * s' := by dsimp only [s']; field_simp [hl_pos.ne']
      change (l : ℝ) * Real.log (tiltedZ A₀ ν q) - (v : ℝ) * Real.log ν - _ = _
      rw [hv_eq]; ring
    rw [hrew, abs_mul, abs_of_pos hl_pos]; exact mul_le_mul_of_nonneg_left hZ hl_pos.le
  have htri := abs_add_le
    ((Real.log (v.factorial : ℝ) - Real.log (l.factorial : ℝ))
      - ((v : ℝ) * Real.log (l : ℝ) + (v : ℝ) * Real.log s' - (v : ℝ)
          - (l : ℝ) * Real.log (l : ℝ) + (l : ℝ) + (1 / 2) * Real.log s'))
    (v3Legendre A₀ q v l - (-(q / 2) * (v : ℝ) * (s' - 1) + (v : ℝ) - (v : ℝ) * Real.log s' - ((l : ℝ) / 2) * Real.log (q * s')))
  have hsum_eq : (Real.log (v.factorial : ℝ) - Real.log (l.factorial : ℝ))
      - ((v : ℝ) * Real.log (l : ℝ) + (v : ℝ) * Real.log s' - (v : ℝ)
          - (l : ℝ) * Real.log (l : ℝ) + (l : ℝ) + (1 / 2) * Real.log s')
      + (v3Legendre A₀ q v l - (-(q / 2) * (v : ℝ) * (s' - 1) + (v : ℝ) - (v : ℝ) * Real.log s' - ((l : ℝ) / 2) * Real.log (q * s')))
      = v3SInt A₀ q v l - ((v : ℝ) * (Real.log (l : ℝ) - (q / 2) * (s' - 1)) - (l : ℝ) * Real.log (l : ℝ) + (l : ℝ)
          - ((l : ℝ) / 2) * Real.log (q * s') + (1 / 2) * Real.log s') := by unfold v3SInt; ring
  rw [hsum_eq] at htri; linarith only [htri, hfac_diff, hleg_diff]

set_option maxHeartbeats 4800000 in
/-- **Master Saddle & Band Asymptotics under `V3Regime`:**
Eventually for all `n`: (1) `k_lo + 2 ≤ k_hi`, (2) discrete slope `v3SInt A₀ q n (k+1) - v3SInt A₀ q n k ∈ [(1-ε)D, (1+ε)D]`
for `A₀ ∈ {a, a-1}` and `k ∈ [k_lo, k_hi]`, (3) `v3UncondPot k_lo < 0 < v3UncondPot k_hi` with unique zero `v3Z0`
satisfying `|n / v3Z0 - s₀| ≤ 2 log L / L`, and (4) `k * v3PiExtrap A₀ q (n/k) j / v3TProxy n (p n) j ∈ [1-ε, 1+ε]`
uniformly for `|n/k - s₀| ≤ 4 log L / L` and `|j - s₀| ≤ 4 H`! -/
theorem v3Regime_saddle_band_asymp {p : ℕ → ℝ} {c₀ : ℝ} (hreg : V3Regime p c₀) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    ∀ᶠ n in atTop,
      let q := v3q (p n); let H := v3H (p n); let L := v3L n
      let s₀ := v3S0 n (p n); let D := v3D n (p n); let a := v3ACut n (p n)
      let k_lo := v3BandLo n (p n); let k_hi := v3BandHi n (p n)
      k_lo + 2 ≤ k_hi
      ∧ (∀ A₀ : ℕ, A₀ = a ∨ A₀ = a - 1 → ∀ k : ℕ, k_lo ≤ k → k ≤ k_hi →
          (1 - ε) * D ≤ v3SInt A₀ q n (k + 1) - v3SInt A₀ q n k
          ∧ v3SInt A₀ q n (k + 1) - v3SInt A₀ q n k ≤ (1 + ε) * D)
      ∧ v3UncondPot n (p n) k_lo < 0 ∧ 0 < v3UncondPot n (p n) k_hi
      ∧ ((k_lo : ℝ) ≤ v3Z0 n (p n) ∧ v3Z0 n (p n) ≤ (k_hi : ℝ)
          ∧ v3Pwl (v3UncondPot n (p n)) (v3Z0 n (p n)) = 0
          ∧ |(n : ℝ) / v3Z0 n (p n) - s₀| ≤ 2 * Real.log L / L)
      ∧ (∀ A₀ : ℕ, A₀ = a ∨ A₀ = a - 1 → ∀ k : ℕ, k_lo ≤ k → k ≤ k_hi →
          |(n : ℝ) / (k : ℝ) - s₀| ≤ 4 * Real.log L / L →
          ∀ j : ℕ, |(j : ℝ) - s₀| ≤ 4 * H →
            |(k : ℝ) * v3PiExtrap A₀ q ((n : ℝ) / (k : ℝ)) j / v3TProxy n (p n) j - 1| ≤ ε) := by
  intro ε hε0 hε1
  rcases v3Regime_basic_asymp hreg with ⟨hq_zero, hH_top, hH_le_ev, hs0_tend, hD_tend, _hJ0_tend⟩
  have ha_bd := v3ACut_bounds hreg
  have hc0 : 0 < c₀ := hreg.1
  set ε' := ε / 8; have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 / 4 := by dsimp only [ε']; linarith
  set M := 280 + Real.sqrt (4 * Real.log (100 / ε'))
  have hM_ge280 : 280 ≤ M := by dsimp only [M]; linarith [Real.sqrt_nonneg (4 * Real.log (100 / ε'))]
  have hM_pos : 0 < M := by linarith only [hM_ge280]
  have hM3_ge1 : 1 ≤ M ^ 3 := one_le_pow₀ (by linarith only [hM_ge280])
  have hL_top : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogL_L : Tendsto (fun n => Real.log (v3L n) / v3L n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL_top
  have hL5_n : Tendsto (fun n => (v3L n) ^ 5 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, v3L] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero).comp tendsto_natCast_atTop_atTop
  set q_bound : ℝ := min ((10 : ℝ) ^ (-16 : ℤ))
    (min (ε' / (100 * M * (10 : ℝ) ^ 11)) (min ((ε' / (100 * M)) ^ 2) ((ε' / (100 * (10 : ℝ) ^ 11)) ^ 2)))
  have hq_ev : ∀ᶠ n in atTop, v3q (p n) ≤ q_bound := by
    filter_upwards [hq_zero.eventually (Iio_mem_nhds (show 0 < q_bound by positivity))] with n hn; exact hn.le
  filter_upwards [eventually_ge_atTop (10 : ℕ), hreg.2.1, hH_top.eventually_ge_atTop 100, hH_le_ev,
    hs0_tend.eventually (Ioi_mem_nhds (by norm_num : (9 / 10 : ℝ) < 1)),
    hD_tend.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2)),
    ha_bd, hq_ev,
    hL_top.eventually_ge_atTop (max (10 ^ 6) (max (10 ^ 8 * M ^ 3 / ε') (10 ^ 6 / (c₀ * ε')))),
    hlogL_L.eventually (Iio_mem_nhds (show 0 < min (1 / 100) (ε / (1000 * (1 + 1 / c₀))) by positivity)),
    hL5_n.eventually (Iio_mem_nhds (show 0 < c₀ ^ 2 / 10 ^ 8 by positivity)),
    hreg.2.2.eventually_ge_atTop (max 1000 (10 ^ 4 / ε))] with n hn10 hreg_p hH_ge hH_le2 hs0_rat hD_rat han hq_sm hL_big hll_sm hL5_sm hH_logL
  rcases hreg_p with ⟨hp_lo, hp_hi⟩
  have hL1000 : 1000 ≤ v3L n := le_trans (by norm_num) (le_trans (le_max_left _ _) hL_big)
  have hp0 : 0 < p n := lt_of_lt_of_le (div_pos hc0 (by linarith only [hL1000])) hp_lo
  have hp1 : p n < 1 := by linarith only [hp_hi]
  have hH_le : v3H (p n) ≤ 2 * (v3L n / c₀) := by linarith only [hH_le2, show 2 / c₀ * v3L n = 2 * (v3L n / c₀) by ring]
  have hs0_lo : (9 / 10 : ℝ) * (2 * v3H (p n) * v3L n) ≤ v3S0 n (p n) := by
    have hden : 0 < 2 * v3H (p n) * v3L n := by nlinarith only [hH_ge, hL1000]
    exact ((lt_div_iff₀ hden).mp hs0_rat).le
  have hs0_hi : v3S0 n (p n) ≤ 2 * v3H (p n) * v3L n := by
    have hsp := v3S0_spec (n := n) (by omega) hp0 hp1
    have hs1 : 1 ≤ v3S0 n (p n) := by nlinarith only [hs0_lo, hH_ge, hL1000]
    have hlg : Real.log ((n : ℝ) / v3S0 n (p n)) ≤ v3L n := by
      unfold v3L; exact Real.log_le_log (by positivity) (div_le_self (by positivity) hs1)
    rw [hsp.2.2]; exact mul_le_mul_of_nonneg_left hlg (by linarith only [hH_ge])
  have hD_lo : v3H (p n) * (v3L n) ^ 2 ≤ v3D n (p n) := by
    have hden : 0 < 2 * v3H (p n) * (v3L n) ^ 2 := by positivity
    linarith only [((lt_div_iff₀ hden).mp hD_rat.1).le]
  have hD_hi : v3D n (p n) ≤ 3 * v3H (p n) * (v3L n) ^ 2 := by
    have hden : 0 < 2 * v3H (p n) * (v3L n) ^ 2 := by positivity
    linarith only [((div_lt_iff₀ hden).mp hD_rat.2).le]
  have ha_lo : v3S0 n (p n) + 2 * v3H (p n) - 2 * v3H (p n) / v3L n - 8 ≤ (v3ACut n (p n) : ℝ) := han.2.2.1
  set q := v3q (p n); set H := v3H (p n); set L := v3L n
  set s₀ := v3S0 n (p n); set D := v3D n (p n); set a := v3ACut n (p n)
  set k_lo := v3BandLo n (p n); set k_hi := v3BandHi n (p n)
  have hq0 : 0 < q := v3q_pos hp0 hp1; have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hH_pos : 0 < H := v3H_pos hp0 hp1; have hqH : q * H = 1 := mul_one_div_cancel hq0.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hspec := v3S0_spec (n := n) (by omega) hp0 hp1
  have hq_16 : q ≤ (10 : ℝ) ^ (-16 : ℤ) := le_trans hq_sm (min_le_left _ _)
  have hsq_le_eps : M * Real.sqrt q ≤ ε' / 100 := by
    have hsq_b : Real.sqrt q ≤ ε' / (100 * M) := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, le_trans hq_sm (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))⟩
    calc M * Real.sqrt q ≤ M * (ε' / (100 * M)) := mul_le_mul_of_nonneg_left hsq_b hM_pos.le
      _ = ε' / 100 := by field_simp [hM_pos.ne']
  have hM_beta : M * (10 : ℝ) ^ 11 * q ≤ ε' / 100 := by
    have hq_b := le_trans hq_sm (le_trans (min_le_right _ _) (min_le_left _ _))
    calc M * (10 : ℝ) ^ 11 * q ≤ M * (10 : ℝ) ^ 11 * (ε' / (100 * M * (10 : ℝ) ^ 11)) := mul_le_mul_of_nonneg_left hq_b (by positivity)
      _ = ε' / 100 := by field_simp [hM_pos.ne']
  have hlogL_ge5 : 5 ≤ Real.log L := (Real.le_log_iff_exp_le (by linarith only [hL1000])).mpr (by
    have : Real.exp 5 ≤ 3 ^ 5 := by
      calc Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 5
    linarith only [this, hL1000])
  have hs0_ge10 : 10 ≤ s₀ := by nlinarith only [hs0_lo, hH_ge, hL1000]
  have hD_pos : 0 < D := by nlinarith only [hD_lo, hH_ge, hL1000]
  have hqs0_eq : q * s₀ = 2 * Real.log ((n : ℝ) / s₀) := by
    have h1 := congrArg (q * ·) hspec.2.2
    have h2 : q * (2 * H * Real.log ((n : ℝ) / s₀)) = 2 * Real.log ((n : ℝ) / s₀) := by
      calc q * (2 * H * Real.log ((n : ℝ) / s₀)) = 2 * (q * H) * Real.log ((n : ℝ) / s₀) := by ring
        _ = 2 * Real.log ((n : ℝ) / s₀) := by rw [hqH]; ring
    exact h1.trans h2
  have hD_eq : (q / 2) * s₀ ^ 2 = D := by
    dsimp only [D, v3D]; calc (q / 2) * s₀ ^ 2 = s₀ * (q * s₀ / 2) := by ring
      _ = s₀ * Real.log ((n : ℝ) / s₀) := by rw [hqs0_eq]; ring
  have hqs0_lo : (9 / 10 : ℝ) * L ≤ q * s₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hs0_lo hq0.le
    have h2 : q * ((9 / 10 : ℝ) * (2 * H * L)) = (9 / 5 : ℝ) * L := by
      calc _ = (9 / 5 : ℝ) * (q * H) * L := by ring
        _ = (9 / 5 : ℝ) * L := by rw [hqH]; ring
    linarith only [h1, h2]
  have hL5_le : L ^ 5 ≤ c₀ ^ 2 * (n : ℝ) / 10 ^ 8 := by
    have := (div_lt_iff₀ hn_pos).mp hL5_sm
    linarith only [this, show c₀ ^ 2 / 10 ^ 8 * (n : ℝ) = c₀ ^ 2 * (n : ℝ) / 10 ^ 8 by ring]
  have hL4_le : L ^ 4 ≤ L ^ 5 := by
    have hL1 : 1 ≤ L := by linarith only [hL1000]
    calc L ^ 4 = L ^ 4 * 1 := (mul_one _).symm
      _ ≤ L ^ 4 * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = L ^ 5 := by ring
  have hs0_L : s₀ ≤ 4 * (L / c₀) * L := by nlinarith only [hs0_hi, hH_le, hL1000]
  have hs0_sq_L : s₀ ^ 2 ≤ 16 * L ^ 4 / c₀ ^ 2 := by
    calc s₀ ^ 2 ≤ (4 * (L / c₀) * L) ^ 2 := pow_le_pow_left₀ hspec.1.le hs0_L 2
      _ = 16 * L ^ 4 / c₀ ^ 2 := by field_simp [hc0.ne']; ring
  have hs0_le_n : s₀ ^ 2 ≤ (n : ℝ) / 100 := by
    have h1 : 16 * L ^ 4 / c₀ ^ 2 ≤ 16 * (n : ℝ) / 10 ^ 8 := by
      rw [div_le_iff₀ (pow_pos hc0 2)]; linarith only [hL4_le, hL5_le]
    linarith only [hs0_sq_L, h1, hn_pos]
  have hHs0_le : H * s₀ ≤ 8 * L ^ 3 / c₀ ^ 2 := by
    calc H * s₀ ≤ (2 * (L / c₀)) * (4 * (L / c₀) * L) := mul_le_mul hH_le hs0_L hspec.1.le (by positivity)
      _ = 8 * L ^ 3 / c₀ ^ 2 := by field_simp [hc0.ne']; ring
  -- 1. Band gap and `s' ∈ [s₀ - 2, s₀ + 2]`:
  have hk_band_gap : k_lo + 2 ≤ k_hi := by
    have h1 : (k_lo : ℝ) ≤ (n : ℝ) / (s₀ + 1) := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) / (s₀ - 1) ≤ (k_hi : ℝ) := by
      dsimp only [k_hi, v3BandHi]; rw [max_eq_right (by linarith only [hs0_ge10])]; exact Nat.le_ceil _
    have hdiff : (n : ℝ) / (s₀ - 1) - (n : ℝ) / (s₀ + 1) = 2 * (n : ℝ) / ((s₀ - 1) * (s₀ + 1)) := by
      field_simp [show s₀ - 1 ≠ 0 by linarith only [hs0_ge10], show s₀ + 1 ≠ 0 by linarith only [hs0_ge10]]; ring
    have hge4 : (4 : ℝ) ≤ 2 * (n : ℝ) / ((s₀ - 1) * (s₀ + 1)) := by
      rw [le_div_iff₀ (by nlinarith only [hs0_ge10])]; nlinarith only [hs0_le_n, hs0_ge10]
    exact_mod_cast (show (k_lo : ℝ) + 2 ≤ (k_hi : ℝ) by linarith only [h1, h2, hdiff, hge4])
  have hs'_band : ∀ k : ℕ, k_lo ≤ k → k ≤ k_hi + 1 →
      1 ≤ k ∧ s₀ - 2 ≤ (n : ℝ) / (k : ℝ) ∧ (n : ℝ) / (k : ℝ) ≤ s₀ + 2 := by
    intro k hk1 hk2
    have hk_lo_gt : (n : ℝ) / (s₀ + 1) - 1 < (k_lo : ℝ) := by
      dsimp only [k_lo, v3BandLo]; linarith only [Nat.lt_floor_add_one ((n : ℝ) / (s₀ + 1))]
    have hk_hi_lt : (k_hi : ℝ) ≤ (n : ℝ) / (s₀ - 1) + 1 := by
      dsimp only [k_hi, v3BandHi]; rw [max_eq_right (by linarith only [hs0_ge10])]
      exact (Nat.ceil_lt_add_one (div_nonneg hn_pos.le (by linarith only [hs0_ge10]))).le
    have hns1 : 20 ≤ (n : ℝ) / (s₀ + 1) := by rw [le_div_iff₀ (by linarith only [hs0_ge10])]; nlinarith only [hs0_le_n, hs0_ge10]
    have hk1_pos : 1 ≤ k := by
      have : 1 ≤ k_lo := by exact_mod_cast (show (1 : ℝ) ≤ (k_lo : ℝ) by linarith only [hk_lo_gt, hns1])
      omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_lo_le : (k_lo : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk_le_hi : (k : ℝ) ≤ (k_hi : ℝ) + 1 := by exact_mod_cast hk2
    refine ⟨hk1_pos, ?_, ?_⟩
    · rw [le_div_iff₀ hk_pos]
      have hrew : (s₀ - 2) * ((n : ℝ) / (s₀ - 1) + 2) = (n : ℝ) - (n : ℝ) / (s₀ - 1) + 2 * (s₀ - 2) := by
        field_simp [show s₀ - 1 ≠ 0 by linarith only [hs0_ge10]]; ring
      have h2 : 2 * (s₀ - 2) ≤ (n : ℝ) / (s₀ - 1) := by rw [le_div_iff₀ (by linarith only [hs0_ge10])]; nlinarith only [hs0_le_n, hs0_ge10]
      nlinarith only [hrew, h2, hk_le_hi, hk_hi_lt, hs0_ge10]
    · rw [div_le_iff₀ hk_pos]
      have hrew : (s₀ + 2) * ((n : ℝ) / (s₀ + 1) - 1) = (n : ℝ) + (n : ℝ) / (s₀ + 1) - (s₀ + 2) := by
        field_simp [show s₀ + 1 ≠ 0 by linarith only [hs0_ge10]]; ring
      have h2 : s₀ + 2 ≤ (n : ℝ) / (s₀ + 1) := by rw [le_div_iff₀ (by linarith only [hs0_ge10])]; nlinarith only [hs0_le_n, hs0_ge10]
      nlinarith only [hrew, h2, hk_lo_le, hk_lo_gt, hs0_ge10]
  -- Shared `A₀ ≥ s₀ + 3/2 * H` and Laplace bound `hlap`:
  have hA₀_ge_all : ∀ A₀ : ℕ, A₀ = a ∨ A₀ = a - 1 → s₀ + (3 / 2 : ℝ) * H ≤ (A₀ : ℝ) := fun A₀ hA₀ => by
    have hsub : 2 * H / L ≤ (1 / 4 : ℝ) * H := by
      rw [div_le_iff₀ (by linarith only [hL1000])]; nlinarith only [hH_ge, hL1000]
    have ha_ge1 : 1 ≤ a := by exact_mod_cast (show (1 : ℝ) ≤ (a : ℝ) by linarith only [ha_lo, hsub, hs0_ge10, hH_ge])
    have hA_cast : (a : ℝ) - 1 ≤ (A₀ : ℝ) := by
      rcases hA₀ with rfl | rfl; · exact sub_le_self _ zero_le_one
      · rw [Nat.cast_sub ha_ge1]; norm_num
    linarith only [hA_cast, ha_lo, hsub, hH_ge]
  have hlap : ∀ A₀ : ℕ, A₀ = a ∨ A₀ = a - 1 → ∀ s' : ℝ, s₀ - 2 ≤ s' → s' ≤ s₀ + 2 →
      1 ≤ A₀ ∧ s' < (A₀ : ℝ)
      ∧ |Real.log (tiltedZ A₀ (v3SaddleNu A₀ q s') q)
          - ((q / 2) * s' ^ 2 + s' + s' * (Real.log (v3SaddleNu A₀ q s') - (q * s' + Real.log s' - q / 2))
              - (1 / 2) * Real.log (q * s'))| ≤ ε'
      ∧ (∀ j : ℕ, 1 ≤ j → |(j : ℝ) - s'| ≤ s' / 2 →
          |Real.log (v3PiExtrap A₀ q s' j) - (-((q + 1 / s') / 2) * ((j : ℝ) - s') ^ 2 - (1 / 2) * Real.log (2 * Real.pi / q))|
            ≤ ε' + 3 * |(j : ℝ) - s'| ^ 3 / s' ^ 2 + |(j : ℝ) - s'| / s'
                + |(j : ℝ) - s'| * ((10 : ℝ) ^ 11 * (q * Real.sqrt q) + (10 : ℝ) ^ 5 / s') + 1 / (6 * s')) := by
    intro A₀ hA₀ s' hsl hsh
    have hA₀_ge := hA₀_ge_all A₀ hA₀
    have hA₀_ge1 : 1 ≤ A₀ := by exact_mod_cast (show (1 : ℝ) ≤ (A₀ : ℝ) by linarith only [hA₀_ge, hs0_ge10, hH_pos])
    have hs'_lo1000 : 1000 / q ≤ s' := by
      have h1 : 1000 / q = 1000 * H := by dsimp only [H, v3H]; ring
      nlinarith only [hs0_lo, hsl, hH_ge, hL1000, h1]
    have hs'_hi1q : s' + 1 / q ≤ (A₀ : ℝ) := by have : 1 / q = H := rfl; linarith only [hA₀_ge, hsh, hH_ge, this]
    have hs'_HL : H * L ≤ s' := by nlinarith only [hs0_lo, hsl, hH_ge, hL1000]
    have hL_M : 10 ^ 8 * M ^ 3 / ε' ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_big
    have hM_s' : M ^ 3 / (s' * Real.sqrt q) ≤ ε' / (10 ^ 7) := by
      have hsqH : 1 ≤ H * Real.sqrt q := by
        have h1 : H * Real.sqrt q = 1 / Real.sqrt q := by
          calc H * Real.sqrt q = (1 / (Real.sqrt q * Real.sqrt q)) * Real.sqrt q := by dsimp only [H, v3H]; rw [Real.mul_self_sqrt hq0.le]
            _ = 1 / Real.sqrt q := by field_simp [hsq_pos.ne']
        rw [h1, le_div_iff₀ hsq_pos]; nlinarith only [hsq_le_eps, hM_ge280, hε'1, hsq_pos]
      have hden : L ≤ s' * Real.sqrt q := by nlinarith only [hs'_HL, hsqH, hL1000, hsq_pos]
      calc M ^ 3 / (s' * Real.sqrt q) ≤ M ^ 3 / L := div_le_div_of_nonneg_left (by positivity) (by linarith only [hL1000]) hden
        _ ≤ M ^ 3 / (10 ^ 8 * M ^ 3 / ε') := div_le_div_of_nonneg_left (by positivity) (by positivity) hL_M
        _ = ε' / 10 ^ 8 := by field_simp [hM_pos.ne', hε'0.ne']
        _ ≤ ε' / 10 ^ 7 := by linarith only [hε'0]
    have hqs_inv' : 1 / (q * s') ≤ ε' / 20 := by
      have hqs_ge : L ≤ q * s' := by
        have h1 := mul_le_mul_of_nonneg_left hs'_HL hq0.le
        have h2 : q * (H * L) = L := by calc q * (H * L) = (q * H) * L := by ring
          _ = L := by rw [hqH, one_mul]
        linarith only [h1, h2]
      have hL_e : 20 / ε' ≤ L := le_trans (div_le_div_of_nonneg_right (by linarith only [hM3_ge1]) hε'0.le) hL_M
      calc 1 / (q * s') ≤ 1 / L := div_le_div_of_nonneg_left zero_le_one (by linarith only [hL1000]) hqs_ge
        _ ≤ 1 / (20 / ε') := div_le_div_of_nonneg_left zero_le_one (by positivity) hL_e
        _ = ε' / 20 := by field_simp [hε'0.ne']
    have htz := v3TiltedZ_and_piExtrap_asymp hA₀_ge1 hq0 hq_16 hs'_lo1000 hs'_hi1q hε'0 hε'1 hsq_le_eps hM_s' hM_beta hqs_inv'
    exact ⟨hA₀_ge1, by linarith only [hs'_hi1q, div_pos one_pos hq0], htz.1, htz.2⟩
  -- 2. Slope of `v3SInt A₀ q n k`:
  have hslope : ∀ A₀ : ℕ, A₀ = a ∨ A₀ = a - 1 → ∀ k : ℕ, k_lo ≤ k → k ≤ k_hi →
      (1 - ε) * D ≤ v3SInt A₀ q n (k + 1) - v3SInt A₀ q n k
      ∧ v3SInt A₀ q n (k + 1) - v3SInt A₀ q n k ≤ (1 + ε) * D := by
    intro A₀ hA₀ k hk1 hk2
    have hsk := hs'_band k hk1 (by omega); have hsk1 := hs'_band (k + 1) (by omega) (by omega)
    have hlap_k := hlap A₀ hA₀ ((n : ℝ) / (k : ℝ)) hsk.2.1 hsk.2.2
    have hstep := v3SInt_step_k_bounds (v := n) q hlap_k.1 (by omega) hsk.1 hlap_k.2.1
    have hlogZ_approx : ∀ s' : ℝ, s₀ - 2 ≤ s' → s' ≤ s₀ + 2 →
        |Real.log (tiltedZ A₀ (v3SaddleNu A₀ q s') q) - Real.log ((k + 1 : ℕ) : ℝ) - D| ≤ ε * D := by
      intro s' hsl hsh
      have hl_s := hlap A₀ hA₀ s' hsl hsh
      have hs'_pos : 0 < s' := by linarith only [hsl, hs0_ge10]
      have hstein := v3SaddleNu_stein_asymp (s' := s') hl_s.1 hq0 hq_16
        (by have h1 : 1000 / q = 1000 * H := by dsimp only [H, v3H]; ring
            nlinarith only [hs0_lo, hsl, hH_ge, hL1000, h1])
        (by have h1 : 1 / q = H := rfl; linarith only [hA₀_ge_all A₀ hA₀, hsh, hH_ge, h1])
      have hqs' : q * s' ≤ 3 * L := by
        have h1 := mul_le_mul_of_nonneg_left (show s' ≤ 2 * H * L + 2 by linarith only [hs0_hi, hsh]) hq0.le
        have h2 : q * (2 * H * L + 2) = 2 * L + 2 * q := by
          calc _ = 2 * (q * H) * L + 2 * q := by ring
            _ = 2 * L + 2 * q := by rw [hqH]; ring
        have hq1 : q ≤ 1 := hq_16.trans (by norm_num)
        linarith only [h1, h2, hq1, hL1000]
      have hqs2_diff : |(q / 2) * s' ^ 2 - D| ≤ 5 * L := by
        rw [← hD_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < q / 2),
          show s' ^ 2 - s₀ ^ 2 = (s' - s₀) * (s' + s₀) by ring, abs_mul]
        have h1 : |s' - s₀| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hsl, hsh]
        have h2 : |s' + s₀| ≤ 2 * s₀ + 2 := by rw [abs_of_pos (by linarith only [hsl, hs0_ge10])]; linarith only [hsh]
        have hqs0 : q * s₀ ≤ 2 * L := by
          have h1 := mul_le_mul_of_nonneg_left hs0_hi hq0.le
          have h2 : q * (2 * H * L) = 2 * L := by calc _ = 2 * (q * H) * L := by ring
            _ = 2 * L := by rw [hqH]; ring
          linarith only [h1, h2]
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) (show 0 ≤ q / 2 by positivity)
        linarith only [hmul, hqs0, show q ≤ 1 from hq_16.trans (by norm_num), hL1000]
      have hβ_term : |s' * (Real.log (v3SaddleNu A₀ q s') - (q * s' + Real.log s' - q / 2))| ≤ (10 : ℝ) ^ 5 + 3000 * L := by
        rw [abs_mul, abs_of_pos hs'_pos]
        have h1 := mul_le_mul_of_nonneg_left hstein.2 hs'_pos.le
        have hsq8 : Real.sqrt q ≤ 1 / 10 ^ 8 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num, hq_16.trans (by norm_num)⟩
        have h2 : s' * ((10 : ℝ) ^ 11 * (q * Real.sqrt q) + (10 : ℝ) ^ 5 / s')
            = (10 : ℝ) ^ 11 * Real.sqrt q * (q * s') + (10 : ℝ) ^ 5 := by field_simp [hs'_pos.ne']
        have : 0 ≤ q * s' := by positivity
        linarith only [h1, h2, mul_le_mul_of_nonneg_right hsq8 this, hqs']
      have hlog_k1 : |Real.log ((k + 1 : ℕ) : ℝ)| ≤ 2 * L := by
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := (one_le_div (Nat.cast_pos.mpr (by omega))).mp (by linarith only [hsk1.2.1, hs0_ge10])
        rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega)))]
        have hlg := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hk1_le
        change Real.log ((k + 1 : ℕ) : ℝ) ≤ L at hlg
        linarith only [hlg, hL1000]
      have hlog_qs : |(1 / 2 : ℝ) * Real.log (q * s')| ≤ 2 * L := by
        have hqs_ge1 : 1 ≤ q * s' := by
          have h1 := mul_le_mul_of_nonneg_left (show H * L ≤ s' by nlinarith only [hs0_lo, hsl, hH_ge, hL1000]) hq0.le
          have h2 : q * (H * L) = L := by calc _ = (q * H) * L := by ring
            _ = L := by rw [hqH, one_mul]
          linarith only [h1, h2, hL1000]
        rw [abs_of_nonneg (by linarith only [Real.log_nonneg hqs_ge1])]
        linarith only [Real.log_le_sub_one_of_pos (show 0 < q * s' by positivity), hqs', hL1000]
      have herr_D : ε' + 5 * L + s' + ((10 : ℝ) ^ 5 + 3000 * L) + 2 * L + 2 * L ≤ ε * D := by
        have hH_e : 10 ^ 4 / ε ≤ H := by
          have := (le_div_iff₀ (by linarith only [hlogL_ge5])).mp (le_trans (le_max_right 1000 _) hH_logL)
          nlinarith only [this, hlogL_ge5, show 0 < 10 ^ 4 / ε by positivity]
        have hD_e : 10 ^ 4 * L ^ 2 ≤ ε * D := by
          have h1 := mul_le_mul_of_nonneg_left hD_lo hε0.le
          have h2 : 10 ^ 4 ≤ ε * H := by have := (div_le_iff₀ hε0).mp hH_e; linarith only [this, mul_comm ε H]
          nlinarith only [h1, h2, sq_nonneg L]
        have hs'_le_eD : s' ≤ ε * D / 2 := by
          have hL_M : 10 ^ 8 * M ^ 3 / ε' ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_big
          have h8 : 8 / ε ≤ L := le_trans (by dsimp only [ε']; rw [div_le_div_iff₀ hε0 (by positivity)]; nlinarith only [hε0, hM3_ge1]) hL_M
          have h8' : 8 ≤ ε * L := by have := (div_le_iff₀ hε0).mp h8; linarith only [this, mul_comm ε L]
          have h1 : 4 * H * L ≤ ε * (H * L ^ 2) / 2 := by nlinarith only [h8', show 0 ≤ H * L by positivity]
          have h2 : ε * (H * L ^ 2) / 2 ≤ ε * D / 2 := by linarith only [mul_le_mul_of_nonneg_left hD_lo hε0.le]
          nlinarith only [hs0_hi, hsh, h1, h2, hH_ge, hL1000]
        nlinarith only [hD_e, hs'_le_eD, hL1000, hε'1]
      have hZ_b := hl_s.2.2.1
      rw [abs_le] at hZ_b hqs2_diff hβ_term hlog_k1 hlog_qs ⊢
      constructor <;> linarith only [hZ_b.1, hZ_b.2, hqs2_diff.1, hqs2_diff.2, hβ_term.1, hβ_term.2,
        hlog_k1.1, hlog_k1.2, hlog_qs.1, hlog_qs.2, herr_D, hs'_pos, hL1000]
    have hlo_b := hlogZ_approx ((n : ℝ) / ((k + 1 : ℕ) : ℝ)) hsk1.2.1 hsk1.2.2
    have hhi_b := hlogZ_approx ((n : ℝ) / (k : ℝ)) hsk.2.1 hsk.2.2
    rw [abs_le] at hlo_b hhi_b
    constructor <;> linarith only [hstep.1, hstep.2, hlo_b.1, hhi_b.2,
      show (1 - ε) * D = D - ε * D by ring, show (1 + ε) * D = D + ε * D by ring]
  -- 3. `v3UncondPot` evaluation, sign change, and `v3Z0` localization:
  have hpot_eval : ∀ k : ℕ, k_lo ≤ k → k ≤ k_hi →
      let s' := (n : ℝ) / (k : ℝ); let δ := s' - s₀
      |v3UncondPot n (p n) k - (k : ℝ) * (-(q * s₀ / 2 + 1) * δ + 1 - (1 / 2) * Real.log (q * s'))|
        ≤ (k : ℝ) * (2 * ε' + 2 * δ ^ 2 / s₀ + 2 * q * |δ|) + 4 * D := by
    intro k hk1 hk2 s' δ
    have hsk := hs'_band k hk1 (by omega)
    have hl_k := hlap a (Or.inl rfl) s' hsk.2.1 hsk.2.2
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hsk.1
    have hs'_pos : 0 < s' := by linarith only [hsk.2.1, hs0_ge10]
    have hk_le_n : k ≤ n := by
      have h1 : (k : ℝ) ≤ (n : ℝ) := (one_le_div hk_pos).mp (show (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) by linarith only [hsk.2.1, hs0_ge10])
      exact_mod_cast h1
    have hS := v3SInt_asymp_of_tiltedZ (by omega) hsk.1 hk_le_n hq0 hl_k.2.2.1
    have hn_eq : (n : ℝ) = (k : ℝ) * s' := by dsimp only [s']; field_simp [hk_pos.ne']
    have hlog_k : Real.log (k : ℝ) = (q / 2) * s₀ - Real.log (1 + δ / s₀) := by
      have h2 : 1 + δ / s₀ = s' / s₀ := by dsimp only [δ]; field_simp [hspec.1.ne']; ring
      have h3 : (n : ℝ) / s₀ / (s' / s₀) = (k : ℝ) := by dsimp only [s']; field_simp [hspec.1.ne', hk_pos.ne', hn_pos.ne']
      rw [show (q / 2) * s₀ = Real.log ((n : ℝ) / s₀) by linarith only [hqs0_eq], h2, ← Real.log_div (by positivity) (by positivity), h3]
    have hδ_le : |δ| ≤ 2 := by dsimp only [δ]; rw [abs_le]; constructor <;> linarith only [hsk.2.1, hsk.2.2]
    have hu_le : |δ / s₀| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hspec.1, div_le_iff₀ hspec.1]; linarith only [hδ_le, hs0_ge10]
    have hJ0_le : v3J0 n (p n) ≤ 2 * D := by
      unfold v3J0
      have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have hmul : 2 * n.choose 2 = n * (n - 1) := by rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
        have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          have : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
          push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at this; exact this
        linarith only [hcast]
      have hp1m : p n / (1 - p n) ≤ 2 * q := by rw [div_le_iff₀ (by linarith only [hp1])]; nlinarith only [hp_hi, v3q_ge_p hp1, hp0]
      have hn_sub : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
        have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        linarith only [h2n]
      rw [hch]
      calc (p n / (1 - p n)) * ((n : ℝ) * s₀ / 2) ^ 2 / (2 * ((n : ℝ) * ((n : ℝ) - 1) / 2))
            ≤ (2 * q) * ((n : ℝ) * s₀ / 2) ^ 2 / (2 * ((n : ℝ) * ((n : ℝ) / 2) / 2)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hp1m (sq_nonneg _)) (by positivity) (by nlinarith only [hn_sub, hn_pos])
        _ = q * s₀ ^ 2 := by field_simp [hn_pos.ne']
        _ = 2 * D := by linarith only [hD_eq]
    have hJ0_nn : 0 ≤ v3J0 n (p n) := by
      unfold v3J0
      have h1m : 0 < 1 - p n := by linarith only [hp1]
      positivity
    have hhalf_s' : |(1 / 2 : ℝ) * Real.log s'| ≤ D := by
      have hs'1 : 1 ≤ s' := by dsimp only [s']; linarith only [hsk.2.1, hs0_ge10]
      rw [abs_of_nonneg (by linarith only [Real.log_nonneg hs'1])]
      have hup : Real.log s' ≤ s' := (Real.log_le_sub_one_of_pos hs'_pos).trans (by linarith only [hs'_pos])
      have hs'_ub : s' ≤ 2 * H * L + 2 := by dsimp only [s']; linarith only [hs0_hi, hsk.2.2]
      have hh : 2 * L ≤ L ^ 2 := by nlinarith only [hL1000]
      linarith only [hup, hs'_ub, hD_lo, mul_le_mul_of_nonneg_left hh hH_pos.le,
        mul_le_mul_of_nonneg_left hL1000 hH_pos.le, hH_ge]
    have hmain_id : (n : ℝ) * (Real.log (k : ℝ) - (q / 2) * (s' - 1)) - (k : ℝ) * Real.log (k : ℝ)
        + (k : ℝ) - ((k : ℝ) / 2) * Real.log (q * s') - (k : ℝ) * (-(q * s₀ / 2 + 1) * δ + 1 - (1 / 2) * Real.log (q * s'))
        = (k : ℝ) * (-((s' - 1) * (Real.log (1 + δ / s₀) - δ / s₀)) - δ ^ 2 / s₀ + δ / s₀ - (q / 2) * δ ^ 2 + (q / 2) * δ) := by
      rw [hn_eq, hlog_k, show s' = s₀ + δ by dsimp only [δ]; ring]; field_simp [hspec.1.ne']; ring
    have herr_in : |-((s' - 1) * (Real.log (1 + δ / s₀) - δ / s₀)) - δ ^ 2 / s₀ + δ / s₀ - (q / 2) * δ ^ 2 + (q / 2) * δ|
        ≤ ε' + 2 * δ ^ 2 / s₀ + 2 * q * |δ| := by
      have h4s0 : 4 / s₀ ≤ ε' / 4 := by
        have hL_M : 10 ^ 8 * M ^ 3 / ε' ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_big
        have h16 : 16 / ε' ≤ L := le_trans (div_le_div_of_nonneg_right (by linarith only [hM3_ge1]) hε'0.le) hL_M
        have h16' : 16 ≤ ε' * L := by have := (div_le_iff₀ hε'0).mp h16; linarith only [this, mul_comm ε' L]
        rw [div_le_iff₀ hspec.1]; nlinarith only [h16', hs0_lo, hH_ge, hL1000, hε'0]
      have hδ2_le : δ ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith only [hδ_le, abs_nonneg δ]
      have ht1 : |(s' - 1) * (Real.log (1 + δ / s₀) - δ / s₀)| ≤ 8 / s₀ := by
        rw [abs_mul, abs_of_nonneg (by linarith only [hsk.2.1, hs0_ge10])]
        calc (s' - 1) * |Real.log (1 + δ / s₀) - δ / s₀|
              ≤ (2 * s₀) * (δ / s₀) ^ 2 := mul_le_mul (by linarith only [hsk.2.2, hs0_ge10]) (abs_log_one_add_sub_le hu_le) (abs_nonneg _) (by positivity)
          _ = 2 * δ ^ 2 / s₀ := by field_simp [hspec.1.ne']
          _ ≤ 8 / s₀ := div_le_div_of_nonneg_right (by linarith only [hδ2_le]) hspec.1.le
      have ht2 : |δ ^ 2 / s₀| + |δ / s₀| ≤ 6 / s₀ := by
        rw [abs_div, abs_of_nonneg (sq_nonneg δ), abs_of_pos hspec.1, abs_div, abs_of_pos hspec.1, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith only [hδ2_le, hδ_le]) hspec.1.le
      have hq_terms : |(q / 2) * δ ^ 2| + |(q / 2) * δ| ≤ 2 * q * |δ| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < q / 2), abs_of_nonneg (sq_nonneg δ), abs_mul, abs_of_pos (by positivity : 0 < q / 2)]
        have hsq : δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
        rw [hsq]
        linarith only [mul_le_mul_of_nonneg_left
          (show |δ| ^ 2 ≤ 3 * |δ| by nlinarith only [hδ_le, abs_nonneg δ]) hq0.le]
      have ha1 := abs_add_le (-((s' - 1) * (Real.log (1 + δ / s₀) - δ / s₀)) - δ ^ 2 / s₀ + δ / s₀ - (q / 2) * δ ^ 2) ((q / 2) * δ)
      have ha2 := abs_add_le (-((s' - 1) * (Real.log (1 + δ / s₀) - δ / s₀)) - δ ^ 2 / s₀ + δ / s₀) (-((q / 2) * δ ^ 2))
      have ha3 := abs_add_le (-((s' - 1) * (Real.log (1 + δ / s₀) - δ / s₀)) - δ ^ 2 / s₀) (δ / s₀)
      have ha4 := abs_add_le (-((s' - 1) * (Real.log (1 + δ / s₀) - δ / s₀))) (-(δ ^ 2 / s₀))
      simp only [abs_neg, sub_eq_add_neg] at ha1 ha2 ha3 ha4 ht1 ht2 hq_terms ⊢
      have h14 : 8 / s₀ + 6 / s₀ = 14 / s₀ := by ring
      have h14' : 14 / s₀ ≤ (7 / 2 : ℝ) * (4 / s₀) := by linarith only [show (7 / 2 : ℝ) * (4 / s₀) = 14 / s₀ by ring]
      linarith only [ha1, ha2, ha3, ha4, ht1, ht2, hq_terms, h4s0, h14, h14', show 0 ≤ 2 * δ ^ 2 / s₀ by positivity, hε'0]
    have hinv_D : 1 / (6 * (k : ℝ)) ≤ D := by
      have : 1 / (6 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hsk.1]
      nlinarith only [this, hD_lo, hH_ge, hL1000]
    unfold v3UncondPot; rw [abs_le] at hS hhalf_s' herr_in ⊢
    have hm1 := mul_le_mul_of_nonneg_left herr_in.1 hk_pos.le; have hm2 := mul_le_mul_of_nonneg_left herr_in.2 hk_pos.le
    constructor <;> linarith only [hS.1, hS.2, hmain_id, hm1, hm2, hJ0_le, hJ0_nn, hhalf_s'.1, hhalf_s'.2, hinv_D, hk_pos, hε'0]
  have hk_lo_ge : (n : ℝ) / (2 * s₀) ≤ (k_lo : ℝ) := by
    have h1 : (n : ℝ) / (s₀ + 1) - 1 < (k_lo : ℝ) := by dsimp only [k_lo, v3BandLo]; linarith only [Nat.lt_floor_add_one ((n : ℝ) / (s₀ + 1))]
    have hdiff : (n : ℝ) / (s₀ + 1) - (n : ℝ) / (2 * s₀) = (n : ℝ) * (s₀ - 1) / (2 * s₀ * (s₀ + 1)) := by
      field_simp [hspec.1.ne', show s₀ + 1 ≠ 0 by linarith only [hs0_ge10]]; ring
    have hge1 : 1 ≤ (n : ℝ) * (s₀ - 1) / (2 * s₀ * (s₀ + 1)) := by rw [le_div_iff₀ (by positivity)]; nlinarith only [hs0_le_n, hs0_ge10]
    linarith only [h1, hdiff, hge1]
  have h6D_le_klo : 6 * D ≤ (k_lo : ℝ) * (Real.log L / 4) := by
    have h1 : 6 * D ≤ 18 * H * L ^ 2 := by linarith only [hD_hi]
    have h2 : 18 * H * L ^ 2 ≤ (n : ℝ) / (2 * s₀) * (Real.log L / 4) := by
      rw [show (n : ℝ) / (2 * s₀) * (Real.log L / 4) = (n : ℝ) * Real.log L / (8 * s₀) by ring, le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hHs0_le (show 0 ≤ 144 * L ^ 2 by positivity)
      have h1152 : 1152 * L ^ 5 / c₀ ^ 2 ≤ (n : ℝ) := by rw [div_le_iff₀ (pow_pos hc0 2)]; linarith only [hL5_le, show 0 ≤ c₀ ^ 2 * (n : ℝ) by positivity]
      nlinarith only [hmul, h1152, hlogL_ge5, hn_pos,
        show H * s₀ * (144 * L ^ 2) = 18 * H * L ^ 2 * (8 * s₀) by ring,
        show 8 * L ^ 3 / c₀ ^ 2 * (144 * L ^ 2) = 1152 * L ^ 5 / c₀ ^ 2 by ring]
    nlinarith only [h1, h2, hk_lo_ge, hlogL_ge5]
  have hlogL_small : Real.log L ≤ L / 10 := by
    have := (div_lt_iff₀ (by linarith only [hL1000])).mp (lt_of_lt_of_le hll_sm (min_le_left _ _))
    linarith only [this, hL1000]
  have hpot_lo : v3UncondPot n (p n) k_lo < 0 := by
    have hev := hpot_eval k_lo le_rfl (by omega)
    have hsk := hs'_band k_lo le_rfl (by omega); have hk_pos : (0 : ℝ) < (k_lo : ℝ) := Nat.cast_pos.mpr hsk.1
    have hδ_lo : 1 ≤ (n : ℝ) / (k_lo : ℝ) - s₀ := by
      have hk1 : (k_lo : ℝ) ≤ (n : ℝ) / (s₀ + 1) := Nat.floor_le (by positivity)
      have h2 : s₀ + 1 ≤ (n : ℝ) / (k_lo : ℝ) := by
        rw [le_div_iff₀ hk_pos]; linarith only [(le_div_iff₀ (by linarith only [hs0_ge10])).mp hk1, mul_comm (k_lo : ℝ) (s₀ + 1)]
      linarith only [h2]
    have hδ_abs : |(n : ℝ) / (k_lo : ℝ) - s₀| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hsk.2.1, hsk.2.2]
    have hlog_qs_nn : 0 ≤ Real.log (q * ((n : ℝ) / (k_lo : ℝ))) := Real.log_nonneg (by
      have := mul_le_mul_of_nonneg_left (show s₀ ≤ (n : ℝ) / (k_lo : ℝ) by linarith only [hδ_lo]) hq0.le; linarith only [this, hqs0_lo, hL1000])
    have h4s0 : 2 * ((n : ℝ) / (k_lo : ℝ) - s₀) ^ 2 / s₀ ≤ 1 := by
      have hsq : ((n : ℝ) / (k_lo : ℝ) - s₀) ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith only [hδ_abs, abs_nonneg ((n : ℝ) / (k_lo : ℝ) - s₀)]
      rw [div_le_one hspec.1]; linarith only [hsq, hs0_ge10]
    have hprod : (9 / 10 : ℝ) * L ≤ (q * s₀ / 2 + 1) * ((n : ℝ) / (k_lo : ℝ) - s₀) := by nlinarith only [hqs0_lo, hδ_lo, hL1000]
    have hq1 : q ≤ 1 := hq_16.trans (by norm_num)
    have hbr : -(q * s₀ / 2 + 1) * ((n : ℝ) / (k_lo : ℝ) - s₀) + 1 - 1 / 2 * Real.log (q * ((n : ℝ) / (k_lo : ℝ)))
        + (2 * ε' + 2 * ((n : ℝ) / (k_lo : ℝ) - s₀) ^ 2 / s₀ + 2 * q * |(n : ℝ) / (k_lo : ℝ) - s₀|) ≤ -(1 / 2 : ℝ) * L := by
      nlinarith only [hprod, hlog_qs_nn, hε'1, h4s0, mul_le_mul_of_nonneg_left hδ_abs hq0.le, hq1, hL1000]
    have hmul_br := mul_le_mul_of_nonneg_left hbr hk_pos.le
    have hupper := (abs_le.mp hev).2
    nlinarith only [hupper, hmul_br, h6D_le_klo, hlogL_small, hk_pos, hD_pos, hL1000]
  have hpot_hi : 0 < v3UncondPot n (p n) k_hi := by
    have hev := hpot_eval k_hi (by omega) le_rfl
    have hsk := hs'_band k_hi (by omega) (by omega); have hk_pos : (0 : ℝ) < (k_hi : ℝ) := Nat.cast_pos.mpr hsk.1
    have hδ_hi : (n : ℝ) / (k_hi : ℝ) - s₀ ≤ -1 := by
      have hk1 : (n : ℝ) / (s₀ - 1) ≤ (k_hi : ℝ) := by dsimp only [k_hi, v3BandHi]; rw [max_eq_right (by linarith only [hs0_ge10])]; exact Nat.le_ceil _
      have h2 : (n : ℝ) / (k_hi : ℝ) ≤ s₀ - 1 := by
        rw [div_le_iff₀ hk_pos]; linarith only [(div_le_iff₀ (by linarith only [hs0_ge10])).mp hk1, mul_comm (k_hi : ℝ) (s₀ - 1)]
      linarith only [h2]
    have hδ_abs : |(n : ℝ) / (k_hi : ℝ) - s₀| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hsk.2.1, hsk.2.2]
    have hlog_qs_hi : Real.log (q * ((n : ℝ) / (k_hi : ℝ))) ≤ 2 * Real.log L + 2 := by
      have hqs_le : q * ((n : ℝ) / (k_hi : ℝ)) ≤ 2 * L := by
        have h1 := mul_le_mul_of_nonneg_left (show (n : ℝ) / (k_hi : ℝ) ≤ 2 * H * L by linarith only [hδ_hi, hs0_hi]) hq0.le
        have h2 : q * (2 * H * L) = 2 * L := by calc _ = 2 * (q * H) * L := by ring
          _ = 2 * L := by rw [hqH]; ring
        linarith only [h1, h2]
      have hlg := Real.log_le_log (mul_pos hq0 (by linarith only [hsk.2.1, hs0_ge10])) hqs_le
      rw [Real.log_mul (by norm_num) (show L ≠ 0 by linarith only [hL1000])] at hlg
      have hlog2 : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
      linarith only [hlg, hlog2, hlogL_ge5]
    have h4s0 : 2 * ((n : ℝ) / (k_hi : ℝ) - s₀) ^ 2 / s₀ ≤ 1 := by
      have hsq : ((n : ℝ) / (k_hi : ℝ) - s₀) ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith only [hδ_abs, abs_nonneg ((n : ℝ) / (k_hi : ℝ) - s₀)]
      rw [div_le_one hspec.1]; linarith only [hsq, hs0_ge10]
    have hprod : (9 / 10 : ℝ) * L ≤ -(q * s₀ / 2 + 1) * ((n : ℝ) / (k_hi : ℝ) - s₀) := by nlinarith only [hqs0_lo, hδ_hi, hL1000]
    have hk_le : (k_lo : ℝ) ≤ (k_hi : ℝ) := by exact_mod_cast (show k_lo ≤ k_hi by omega)
    have hq1 : q ≤ 1 := hq_16.trans (by norm_num)
    have hbr : (1 / 2 : ℝ) * L ≤ -(q * s₀ / 2 + 1) * ((n : ℝ) / (k_hi : ℝ) - s₀) + 1 - 1 / 2 * Real.log (q * ((n : ℝ) / (k_hi : ℝ)))
        - (2 * ε' + 2 * ((n : ℝ) / (k_hi : ℝ) - s₀) ^ 2 / s₀ + 2 * q * |(n : ℝ) / (k_hi : ℝ) - s₀|) := by
      nlinarith only [hprod, hlog_qs_hi, hlogL_small, hε'1, h4s0, mul_le_mul_of_nonneg_left hδ_abs hq0.le, hq1, hL1000]
    have hmul_br := mul_le_mul_of_nonneg_left hbr hk_pos.le
    have hlo_e := (abs_le.mp hev).1
    have h6D_khi : 6 * D ≤ (k_hi : ℝ) * (Real.log L / 4) := le_trans h6D_le_klo (mul_le_mul_of_nonneg_right hk_le (by linarith only [hlogL_ge5]))
    nlinarith only [hlo_e, hmul_br, h6D_khi, hlogL_small, hk_pos, hD_pos, hL1000]
  have hcond_z0 : k_lo ≤ k_hi ∧ v3UncondPot n (p n) k_lo ≤ 0 ∧ 0 ≤ v3UncondPot n (p n) k_hi
      ∧ ∀ k, k_lo ≤ k → k < k_hi → 0 < v3UncondPot n (p n) (k + 1) - v3UncondPot n (p n) k := by
    refine ⟨by omega, hpot_lo.le, hpot_hi.le, fun k hk1 hk2 => ?_⟩
    have hsl := (hslope a (Or.inl rfl) k hk1 (by omega)).1
    unfold v3UncondPot; rw [sub_sub_sub_cancel_right]; nlinarith only [hsl, hε1, hD_pos]
  have hz0_spec : (k_lo : ℝ) ≤ v3Z0 n (p n) ∧ v3Z0 n (p n) ≤ (k_hi : ℝ) ∧ v3Pwl (v3UncondPot n (p n)) (v3Z0 n (p n)) = 0 := by
    have hEq : v3Z0 n (p n) = (exists_unique_v3Pwl_zero (v3UncondPot n (p n)) hcond_z0.1 hcond_z0.2.1 hcond_z0.2.2.1 hcond_z0.2.2.2).choose := by
      unfold v3Z0 v3Z0In
      dsimp only
      rw [dite_eq_left hcond_z0]
    rw [hEq]
    exact (exists_unique_v3Pwl_zero (v3UncondPot n (p n)) hcond_z0.1 hcond_z0.2.1 hcond_z0.2.2.1 hcond_z0.2.2.2).choose_spec.1
  have hz0_loc : |(n : ℝ) / v3Z0 n (p n) - s₀| ≤ 2 * Real.log L / L := by
    set k₀ := Nat.floor (v3Z0 n (p n))
    have hk₀_ge : k_lo ≤ k₀ := Nat.le_floor hz0_spec.1
    have hk₀_le_z : (k₀ : ℝ) ≤ v3Z0 n (p n) := Nat.floor_le (le_trans (Nat.cast_nonneg _) hz0_spec.1)
    have hz_lt_k₀1 : v3Z0 n (p n) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk₀_le : k₀ ≤ k_hi := by exact_mod_cast (hk₀_le_z.trans hz0_spec.2.1)
    have hpot_k₀_abs : |v3UncondPot n (p n) k₀| ≤ 2 * D := by
      have hstep_b : ∀ k, k_lo ≤ k → k < k_hi →
          (1 - ε) * D ≤ v3UncondPot n (p n) (k + 1) - v3UncondPot n (p n) k
          ∧ v3UncondPot n (p n) (k + 1) - v3UncondPot n (p n) k ≤ (1 + ε) * D := fun k h1 h2 => by
        unfold v3UncondPot; simpa only [sub_sub_sub_cancel_right] using hslope a (Or.inl rfl) k h1 (by omega)
      have hsl_z := v3Pwl_slope_bounds (v3UncondPot n (p n)) hstep_b (by exact_mod_cast hk₀_ge) hk₀_le_z hz0_spec.2.1
      rw [v3Pwl_nat, hz0_spec.2.2] at hsl_z
      have hl := mul_nonneg (show 0 ≤ (1 - ε) * D from mul_nonneg (by linarith only [hε1]) hD_pos.le)
        (sub_nonneg.mpr hk₀_le_z)
      have hu := mul_le_mul_of_nonneg_left (show v3Z0 n (p n) - (k₀ : ℝ) ≤ 1 by linarith only [hz_lt_k₀1])
        (show 0 ≤ (1 + ε) * D by positivity)
      rw [abs_le]; constructor <;> linarith only [hsl_z.1, hsl_z.2, hl, hu, mul_le_mul_of_nonneg_right hε1 hD_pos.le, hD_pos]

    have hev := hpot_eval k₀ hk₀_ge hk₀_le; have hsk₀ := hs'_band k₀ hk₀_ge (by omega)
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hsk₀.1
    have hδ₀_abs : |(n : ℝ) / (k₀ : ℝ) - s₀| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hsk₀.2.1, hsk₀.2.2]
    have hlog_qs_abs : |Real.log (q * ((n : ℝ) / (k₀ : ℝ)))| ≤ (3 / 2 : ℝ) * Real.log L := by
      have hqs_ge : L ≤ q * ((n : ℝ) / (k₀ : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left (show H * L ≤ (n : ℝ) / (k₀ : ℝ) by nlinarith only [hs0_lo, hsk₀.2.1, hH_ge, hL1000]) hq0.le
        have h2 : q * (H * L) = L := by calc _ = (q * H) * L := by ring
          _ = L := by rw [hqH, one_mul]
        linarith only [h1, h2]
      have hqs_le : q * ((n : ℝ) / (k₀ : ℝ)) ≤ 3 * L := by
        have h1 := mul_le_mul_of_nonneg_left (show (n : ℝ) / (k₀ : ℝ) ≤ 2 * H * L + 2 by linarith only [hs0_hi, hsk₀.2.2]) hq0.le
        have h2 : q * (2 * H * L + 2) = 2 * L + 2 * q := by calc _ = 2 * (q * H) * L + 2 * q := by ring
          _ = 2 * L + 2 * q := by rw [hqH]; ring
        have hq1 : q ≤ 1 := hq_16.trans (by norm_num)
        linarith only [h1, h2, hq1, hL1000]
      rw [abs_of_nonneg (Real.log_nonneg (by linarith only [hqs_ge, hL1000]))]
      have hlg := Real.log_le_log (by linarith only [hqs_ge, hL1000]) hqs_le
      rw [Real.log_mul (by norm_num) (show L ≠ 0 by linarith only [hL1000])] at hlg
      have hlog3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
      linarith only [hlg, hlog3, hlogL_ge5]
    have hδ₀_bd : |(n : ℝ) / (k₀ : ℝ) - s₀| ≤ (3 / 2 : ℝ) * Real.log L / L := by
      have htri := abs_add_le
        (v3UncondPot n (p n) k₀ - (k₀ : ℝ) * (-(q * s₀ / 2 + 1) * ((n : ℝ) / (k₀ : ℝ) - s₀) + 1 - (1 / 2) * Real.log (q * ((n : ℝ) / (k₀ : ℝ)))))
        (-v3UncondPot n (p n) k₀)
      rw [abs_neg, show v3UncondPot n (p n) k₀ - (k₀ : ℝ) * (-(q * s₀ / 2 + 1) * ((n : ℝ) / (k₀ : ℝ) - s₀) + 1 - (1 / 2) * Real.log (q * ((n : ℝ) / (k₀ : ℝ))))
        + -v3UncondPot n (p n) k₀ = -((k₀ : ℝ) * (-(q * s₀ / 2 + 1) * ((n : ℝ) / (k₀ : ℝ) - s₀) + 1 - (1 / 2) * Real.log (q * ((n : ℝ) / (k₀ : ℝ))))) by ring,
        abs_neg, abs_mul, abs_of_pos hk₀_pos] at htri
      have h4s0 : 2 * ((n : ℝ) / (k₀ : ℝ) - s₀) ^ 2 / s₀ ≤ 1 / 4 := by
        have hsq : ((n : ℝ) / (k₀ : ℝ) - s₀) ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith only [hδ₀_abs, abs_nonneg ((n : ℝ) / (k₀ : ℝ) - s₀)]
        rw [div_le_iff₀ hspec.1]; nlinarith only [hsq, hs0_lo, hH_ge, hL1000]
      have hk_le : (k_lo : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge
      have hdiv_le : |-(q * s₀ / 2 + 1) * ((n : ℝ) / (k₀ : ℝ) - s₀) + 1 - (1 / 2) * Real.log (q * ((n : ℝ) / (k₀ : ℝ)))|
          ≤ Real.log L / 4 + 2 * ε' + 1 / 4 + 4 * q := le_of_mul_le_mul_left (by
        have h6D_k0 : 6 * D ≤ (k₀ : ℝ) * (Real.log L / 4) := le_trans h6D_le_klo (mul_le_mul_of_nonneg_right hk_le (by linarith only [hlogL_ge5]))
        have hqδ : 2 * q * |(n : ℝ) / (k₀ : ℝ) - s₀| ≤ 4 * q := by nlinarith only [hδ₀_abs, hq0]
        have herr_k : (k₀ : ℝ) * (2 * ε' + 2 * ((n : ℝ) / (k₀ : ℝ) - s₀) ^ 2 / s₀ + 2 * q * |(n : ℝ) / (k₀ : ℝ) - s₀|) ≤ (k₀ : ℝ) * (2 * ε' + 1 / 4 + 4 * q) :=
          mul_le_mul_of_nonneg_left (by linarith only [h4s0, hqδ]) hk₀_pos.le
        linarith only [htri, hev, hpot_k₀_abs, h6D_k0, herr_k,
          show (k₀ : ℝ) * (Real.log L / 4 + 2 * ε' + 1 / 4 + 4 * q) = (k₀ : ℝ) * (Real.log L / 4) + (k₀ : ℝ) * (2 * ε' + 1 / 4 + 4 * q) by ring]) hk₀_pos
      have htr2 := abs_add_le
        (-(q * s₀ / 2 + 1) * ((n : ℝ) / (k₀ : ℝ) - s₀) + 1 - (1 / 2) * Real.log (q * ((n : ℝ) / (k₀ : ℝ))))
        ((1 / 2) * Real.log (q * ((n : ℝ) / (k₀ : ℝ))) - 1)
      rw [show -(q * s₀ / 2 + 1) * ((n : ℝ) / (k₀ : ℝ) - s₀) + 1 - (1 / 2) * Real.log (q * ((n : ℝ) / (k₀ : ℝ)))
        + ((1 / 2) * Real.log (q * ((n : ℝ) / (k₀ : ℝ))) - 1) = -(q * s₀ / 2 + 1) * ((n : ℝ) / (k₀ : ℝ) - s₀) by ring,
        abs_mul, abs_neg, abs_of_pos (by positivity)] at htr2
      have hrem : |(1 / 2 : ℝ) * Real.log (q * ((n : ℝ) / (k₀ : ℝ))) - 1| ≤ (3 / 4 : ℝ) * Real.log L + 1 := by
        have h1 := abs_add_le ((1 / 2 : ℝ) * Real.log (q * ((n : ℝ) / (k₀ : ℝ)))) (-1)
        rw [← sub_eq_add_neg, abs_neg, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
        linarith only [h1, hlog_qs_abs]
      have hq1 : q ≤ 1 / 100 := hq_16.trans (by norm_num)
      have hprod_le : (q * s₀ / 2 + 1) * |(n : ℝ) / (k₀ : ℝ) - s₀| ≤ (13 / 10 : ℝ) * Real.log L := by
        linarith only [htr2, hdiv_le, hrem, show ε' ≤ 1/32 by unfold ε'; linarith only [hε1], hq1, hlogL_ge5]
      rw [le_div_iff₀ (by linarith only [hL1000])]
      nlinarith only [hprod_le, hqs0_lo, abs_nonneg ((n : ℝ) / (k₀ : ℝ) - s₀), hL1000, hlogL_ge5]
    have hz_k0_diff : |(n : ℝ) / v3Z0 n (p n) - (n : ℝ) / (k₀ : ℝ)| ≤ (1 / 2 : ℝ) * Real.log L / L := by
      have hz_pos : 0 < v3Z0 n (p n) := lt_of_lt_of_le hk₀_pos hk₀_le_z
      rw [show (n : ℝ) / v3Z0 n (p n) - (n : ℝ) / (k₀ : ℝ) = -(n : ℝ) * (v3Z0 n (p n) - (k₀ : ℝ)) / (v3Z0 n (p n) * (k₀ : ℝ)) by
          field_simp [hz_pos.ne', hk₀_pos.ne']; ring,
        abs_div, abs_mul, abs_neg, abs_of_pos hn_pos, abs_of_nonneg (by linarith only [hk₀_le_z]), abs_of_pos (mul_pos hz_pos hk₀_pos)]
      have hden : ((n : ℝ) / (2 * s₀)) ^ 2 ≤ v3Z0 n (p n) * (k₀ : ℝ) := by
        have hk_ge : (n : ℝ) / (2 * s₀) ≤ (k₀ : ℝ) := le_trans hk_lo_ge (by exact_mod_cast hk₀_ge)
        nlinarith only [hk_ge, hk₀_le_z, show 0 ≤ (n : ℝ) / (2 * s₀) by positivity]
      have h1 : (n : ℝ) * (v3Z0 n (p n) - (k₀ : ℝ)) / (v3Z0 n (p n) * (k₀ : ℝ)) ≤ 4 * s₀ ^ 2 / (n : ℝ) := by
        calc _ ≤ (n : ℝ) / (v3Z0 n (p n) * (k₀ : ℝ)) := div_le_div_of_nonneg_right (by nlinarith only [hz_lt_k₀1, hn_pos]) (by positivity)
          _ ≤ (n : ℝ) / ((n : ℝ) / (2 * s₀)) ^ 2 := div_le_div_of_nonneg_left hn_pos.le (by positivity) hden
          _ = 4 * s₀ ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne', hspec.1.ne']; ring
      have h2 : 4 * s₀ ^ 2 / (n : ℝ) ≤ (1 / 2 : ℝ) * Real.log L / L := by
        rw [div_le_div_iff₀ hn_pos (by linarith only [hL1000])]
        have h64 : 64 * L ^ 5 / c₀ ^ 2 ≤ (n : ℝ) / 2 := by rw [div_le_iff₀ (pow_pos hc0 2)]; linarith only [hL5_le, show 0 ≤ c₀ ^ 2 * (n : ℝ) by positivity]
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs0_sq_L (by norm_num : (0 : ℝ) ≤ 4)) (show 0 ≤ L by linarith only [hL1000])
        nlinarith only [hmul, h64, hlogL_ge5, hn_pos, show 4 * (16 * L ^ 4 / c₀ ^ 2) * L = 64 * L ^ 5 / c₀ ^ 2 by ring]
      exact h1.trans h2
    have htri := abs_add_le ((n : ℝ) / v3Z0 n (p n) - (n : ℝ) / (k₀ : ℝ)) ((n : ℝ) / (k₀ : ℝ) - s₀)
    rw [show (n : ℝ) / v3Z0 n (p n) - (n : ℝ) / (k₀ : ℝ) + ((n : ℝ) / (k₀ : ℝ) - s₀) = (n : ℝ) / v3Z0 n (p n) - s₀ by ring] at htri
    linarith only [htri, hz_k0_diff, hδ₀_bd, show (1 / 2 : ℝ) * Real.log L / L + (3 / 2 : ℝ) * Real.log L / L = 2 * Real.log L / L by ring]
  -- 4. Proxy ratio `k * v3PiExtrap A₀ q (n/k) j / v3TProxy n (p n) j → 1`:
  have hpi_ratio : ∀ A₀ : ℕ, A₀ = a ∨ A₀ = a - 1 → ∀ k : ℕ, k_lo ≤ k → k ≤ k_hi →
      |(n : ℝ) / (k : ℝ) - s₀| ≤ 4 * Real.log L / L →
      ∀ j : ℕ, |(j : ℝ) - s₀| ≤ 4 * H →
        |(k : ℝ) * v3PiExtrap A₀ q ((n : ℝ) / (k : ℝ)) j / v3TProxy n (p n) j - 1| ≤ ε := by
    intro A₀ hA₀ k hk1 hk2 hδ_sm j hj_sm
    set s' := (n : ℝ) / (k : ℝ); have hsk := hs'_band k hk1 (by omega)
    have hl_k := hlap A₀ hA₀ s' hsk.2.1 hsk.2.2
    have hs'_pos : 0 < s' := by linarith only [hsk.2.1, hs0_ge10]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hsk.1
    have hδ_le1 : |s' - s₀| ≤ 1 := by
      linarith only [hδ_sm, lt_of_lt_of_le hll_sm (min_le_left _ _), show 4 * Real.log L / L = 4 * (Real.log L / L) by ring]
    have hj_s' : |(j : ℝ) - s'| ≤ 5 * H := by
      have h1 := abs_add_le ((j : ℝ) - s₀) (s₀ - s')
      rw [show (j : ℝ) - s₀ + (s₀ - s') = (j : ℝ) - s' by ring, abs_sub_comm s₀ s'] at h1; linarith only [h1, hj_sm, hδ_le1, hH_ge]
    have hj_half : |(j : ℝ) - s'| ≤ s' / 2 := by nlinarith only [hj_s', hs0_lo, hsk.2.1, hH_ge, hL1000]
    have hj1 : 1 ≤ j := by exact_mod_cast (show (1 : ℝ) ≤ (j : ℝ) by linarith only [(abs_le.mp hj_half).1, hsk.2.1, hs0_ge10])
    have hpi_bd := hl_k.2.2.2 j hj1 hj_half
    have hT_pos : 0 < v3TProxy n (p n) j := by unfold v3TProxy; positivity
    have hpi_pos : 0 < v3PiExtrap A₀ q s' j := by
      unfold v3PiExtrap; have hν := (v3SaddleNu_spec hl_k.1 q hs'_pos hl_k.2.1).1
      exact div_pos (tiltedWeight_pos hν q j) (tiltedZ_pos A₀ hν q)
    have hlog_rat : |Real.log ((k : ℝ) * v3PiExtrap A₀ q s' j / v3TProxy n (p n) j)| ≤ ε / 2 := by
      have hlog_T : Real.log (v3TProxy n (p n) j) = Real.log (n : ℝ) - Real.log s₀ - (1 / 2) * Real.log (2 * Real.pi / q)
          - ((q + 1 / s₀) / 2) * ((j : ℝ) - s₀) ^ 2 := by
        unfold v3TProxy
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div (by positivity) (by positivity),
          Real.log_mul hspec.1.ne' (by positivity), Real.log_sqrt (by positivity), Real.log_exp]
        have hH_eq : v3H (p n) = 1 / q := rfl
        rw [hH_eq, show 2 * Real.pi * (1 / q) = 2 * Real.pi / q by ring, show 1 / (1 / q) = q by simp]; ring
      have hlog_k : Real.log (k : ℝ) = Real.log (n : ℝ) - Real.log s' := by dsimp only [s']; rw [Real.log_div hn_pos.ne' hk_pos.ne']; ring
      rw [Real.log_div (by positivity) hT_pos.ne', Real.log_mul hk_pos.ne' hpi_pos.ne', hlog_k, hlog_T]
      have hs'_HL : H * L ≤ s' := by nlinarith only [hs0_lo, hsk.2.1, hH_ge, hL1000]
      have hs0_HL : H * L ≤ s₀ := by nlinarith only [hs0_lo, hH_ge, hL1000]
      have hlog_ss : |Real.log s' - Real.log s₀| ≤ 2 * |s' - s₀| / s₀ := by
        have hu : |(s' - s₀) / s₀| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hspec.1, div_le_iff₀ hspec.1]; linarith only [hδ_le1, hs0_ge10]
        rw [← Real.log_div hs'_pos.ne' hspec.1.ne', show s' / s₀ = 1 + (s' - s₀) / s₀ by field_simp [hspec.1.ne']; ring]
        have htri := abs_add_le (Real.log (1 + (s' - s₀) / s₀) - (s' - s₀) / s₀) ((s' - s₀) / s₀)
        rw [sub_add_cancel] at htri
        have hsq : ((s' - s₀) / s₀) ^ 2 ≤ |(s' - s₀) / s₀| := by rw [← sq_abs]; nlinarith only [hu, abs_nonneg ((s' - s₀) / s₀)]
        rw [mul_div_assoc]; linarith only [htri, abs_log_one_add_sub_le hu, hsq, show |(s' - s₀) / s₀| = |s' - s₀| / s₀ by rw [abs_div, abs_of_pos hspec.1]]
      have h2j : |2 * ((j : ℝ) - s₀) + (s₀ - s')| ≤ 9 * H := by
        have := abs_add_le (2 * ((j : ℝ) - s₀)) (s₀ - s')
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm s₀ s'] at this; linarith only [this, hj_sm, hδ_le1, hH_ge]
      have hq_exp_diff : |(q / 2) * ((j : ℝ) - s') ^ 2 - (q / 2) * ((j : ℝ) - s₀) ^ 2| ≤ 5 * |s' - s₀| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < q / 2),
          show ((j : ℝ) - s') ^ 2 - ((j : ℝ) - s₀) ^ 2 = (s₀ - s') * (2 * ((j : ℝ) - s₀) + (s₀ - s')) by ring, abs_mul, abs_sub_comm s₀ s']
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2j (abs_nonneg (s' - s₀))) (show 0 ≤ q / 2 by positivity)
        linarith only [hm, show (q / 2) * (|s' - s₀| * (9 * H)) = (9 / 2) * |s' - s₀| by linear_combination (9 / 2) * |s' - s₀| * hqH, abs_nonneg (s' - s₀)]
      have hs_exp_diff : |(1 / (2 * s')) * ((j : ℝ) - s') ^ 2 - (1 / (2 * s₀)) * ((j : ℝ) - s₀) ^ 2| ≤ 25 / (c₀ * L) + 5 / L := by
        rw [show (1 / (2 * s')) * ((j : ℝ) - s') ^ 2 - (1 / (2 * s₀)) * ((j : ℝ) - s₀) ^ 2
          = (s₀ - s') / (2 * s' * s₀) * ((j : ℝ) - s') ^ 2 + (1 / (2 * s₀)) * ((s₀ - s') * (2 * ((j : ℝ) - s₀) + (s₀ - s'))) by
            field_simp [hs'_pos.ne', hspec.1.ne']; ring]
        have h1 : |(s₀ - s') / (2 * s' * s₀) * ((j : ℝ) - s') ^ 2| ≤ 25 / (c₀ * L) := by
          rw [abs_mul, abs_div, abs_sub_comm s₀ s', abs_of_pos (by positivity : 0 < 2 * s' * s₀), abs_of_nonneg (sq_nonneg ((j : ℝ) - s'))]
          have hsq : ((j : ℝ) - s') ^ 2 ≤ 25 * H ^ 2 := by
            rw [← sq_abs]; calc |(j : ℝ) - s'| ^ 2 ≤ (5 * H) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hj_s' 2
              _ = 25 * H ^ 2 := by ring
          have hcL : c₀ ≤ L := by
            have h1 : 100 * c₀ ≤ 2 * L := by
              have := mul_le_mul_of_nonneg_left (le_trans hH_ge hH_le) hc0.le
              have hr : c₀ * (2 * (L / c₀)) = 2 * L := by field_simp [hc0.ne']
              linarith only [this, hr]
            linarith only [h1, hL1000, hc0]
          calc _ ≤ 1 / (2 * (H * L) * (H * L)) * (25 * H ^ 2) :=
                mul_le_mul (div_le_div₀ (by positivity) hδ_le1 (by positivity) (by gcongr)) hsq (sq_nonneg _) (by positivity)
            _ = (25 / 2) / L ^ 2 := by field_simp [hH_pos.ne', show L ≠ 0 by linarith only [hL1000]]
            _ ≤ 25 / (c₀ * L) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hcL, hL1000, hc0]
        have h2 : |(1 / (2 * s₀)) * ((s₀ - s') * (2 * ((j : ℝ) - s₀) + (s₀ - s')))| ≤ 5 / L := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * s₀)), abs_mul, abs_sub_comm s₀ s']
          calc _ ≤ (1 / (2 * (H * L))) * (1 * (9 * H)) :=
                mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hs0_HL]))
                  (mul_le_mul hδ_le1 h2j (abs_nonneg _) zero_le_one) (by positivity) (by positivity)
            _ = (9 / 2) / L := by field_simp [hH_pos.ne', show L ≠ 0 by linarith only [hL1000]]
            _ ≤ 5 / L := div_le_div_of_nonneg_right (by norm_num) (by linarith only [hL1000])
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hL_c0_inv : 1 / (c₀ * L) ≤ ε' / 10 ^ 6 := by
        have h1 : 10 ^ 6 / (c₀ * ε') ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_big
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [(div_le_iff₀ (by positivity : 0 < c₀ * ε')).mp h1, show c₀ * ε' * L = ε' * (c₀ * L) by ring]
      have hL_inv : 1 / L ≤ ε' / 10 ^ 6 := by
        have h1 : 10 ^ 8 * M ^ 3 / ε' ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_big
        rw [div_le_div_iff₀ (by linarith only [hL1000]) (by positivity)]
        nlinarith only [(div_le_iff₀ hε'0).mp h1, hM3_ge1, hε'0]
      have hP1 : 3 * |(j : ℝ) - s'| ^ 3 / s' ^ 2 ≤ 750 / (c₀ * L) := by
        have h3 : |(j : ℝ) - s'| ^ 3 ≤ 125 * H ^ 3 := by
          calc |(j : ℝ) - s'| ^ 3 ≤ (5 * H) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hj_s' 3
            _ = 125 * H ^ 3 := by ring
        calc _ ≤ 3 * (125 * H ^ 3) / (H * L) ^ 2 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by positivity) (pow_le_pow_left₀ (by positivity) hs'_HL 2)
          _ = 375 * H / L ^ 2 := by field_simp [hH_pos.ne', show L ≠ 0 by linarith only [hL1000]]; ring
          _ ≤ 375 * (2 * (L / c₀)) / L ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_le (by norm_num)) (sq_nonneg L)
          _ = 750 / (c₀ * L) := by field_simp [hc0.ne', show L ≠ 0 by linarith only [hL1000]]; ring
      have hP2 : |(j : ℝ) - s'| / s' ≤ 5 / L := by
        calc _ ≤ (5 * H) / (H * L) := div_le_div₀ (by positivity) hj_s' (by positivity) hs'_HL
          _ = 5 / L := by field_simp [hH_pos.ne']
      have hP3 : |(j : ℝ) - s'| * ((10 : ℝ) ^ 11 * (q * Real.sqrt q) + (10 : ℝ) ^ 5 / s') ≤ ε / 20 + 5 * (10 : ℝ) ^ 5 / L := by
        have hsq_b : Real.sqrt q ≤ ε' / (100 * (10 : ℝ) ^ 11) := by
          rw [Real.sqrt_le_iff]; exact ⟨by positivity, le_trans hq_sm (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))⟩
        have hP3a : 5 * (10 : ℝ) ^ 11 * Real.sqrt q ≤ ε / 20 := by
          have hm := mul_le_mul_of_nonneg_left hsq_b (show (0 : ℝ) ≤ 5 * (10 : ℝ) ^ 11 by positivity)
          have hr : 5 * (10 : ℝ) ^ 11 * (ε' / (100 * (10 : ℝ) ^ 11)) = ε' / 20 := by field_simp; ring
          dsimp only [ε'] at hm hr; linarith only [hm, hr, hε0]
        calc _ ≤ (5 * H) * ((10 : ℝ) ^ 11 * (q * Real.sqrt q) + (10 : ℝ) ^ 5 / (H * L)) :=
              mul_le_mul hj_s' (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity) hs'_HL)) (by positivity) (by positivity)
          _ = 5 * (10 : ℝ) ^ 11 * Real.sqrt q * (q * H) + 5 * (10 : ℝ) ^ 5 / L := by field_simp [hH_pos.ne', show L ≠ 0 by linarith only [hL1000]]
          _ ≤ ε / 20 + 5 * (10 : ℝ) ^ 5 / L := by rw [hqH, mul_one]; linarith only [hP3a]
      have hP4 : 1 / (6 * s') ≤ 1 / L := by rw [div_le_div_iff₀ (by positivity) (by linarith only [hL1000])]; nlinarith only [hs'_HL, hH_ge, hL1000]
      have hδ_eps : 5 * |s' - s₀| ≤ ε / 20 := by
        have hll_e2 : Real.log L / L ≤ ε / 1000 := le_trans (lt_of_lt_of_le hll_sm (min_le_right _ _)).le
          (div_le_div_of_nonneg_left hε0.le (by norm_num) (by linarith only [div_pos one_pos hc0]))
        linarith only [hε0, hδ_sm, hll_e2, show 4 * Real.log L / L = 4 * (Real.log L / L) by ring]
      have hss_eps : 2 * |s' - s₀| / s₀ ≤ ε / 20 := le_trans (div_le_self (by positivity) (by linarith only [hs0_ge10])) (by linarith only [hδ_eps, abs_nonneg (s' - s₀)])
      rw [show Real.log (n : ℝ) - Real.log s' + Real.log (v3PiExtrap A₀ q s' j)
          - (Real.log (n : ℝ) - Real.log s₀ - 1 / 2 * Real.log (2 * Real.pi / q) - (q + 1 / s₀) / 2 * ((j : ℝ) - s₀) ^ 2)
          = (Real.log (v3PiExtrap A₀ q s' j) - (-((q + 1 / s') / 2) * ((j : ℝ) - s') ^ 2 - (1 / 2) * Real.log (2 * Real.pi / q)))
            - (Real.log s' - Real.log s₀) - ((q / 2) * ((j : ℝ) - s') ^ 2 - (q / 2) * ((j : ℝ) - s₀) ^ 2)
            - ((1 / (2 * s')) * ((j : ℝ) - s') ^ 2 - (1 / (2 * s₀)) * ((j : ℝ) - s₀) ^ 2) by ring]
      have ht1 := abs_add_le ((Real.log (v3PiExtrap A₀ q s' j) - (-((q + 1 / s') / 2) * ((j : ℝ) - s') ^ 2 - (1 / 2) * Real.log (2 * Real.pi / q)))
          - (Real.log s' - Real.log s₀) - ((q / 2) * ((j : ℝ) - s') ^ 2 - (q / 2) * ((j : ℝ) - s₀) ^ 2))
        (-((1 / (2 * s')) * ((j : ℝ) - s') ^ 2 - (1 / (2 * s₀)) * ((j : ℝ) - s₀) ^ 2))
      have ht2 := abs_add_le ((Real.log (v3PiExtrap A₀ q s' j) - (-((q + 1 / s') / 2) * ((j : ℝ) - s') ^ 2 - (1 / 2) * Real.log (2 * Real.pi / q)))
          - (Real.log s' - Real.log s₀)) (-((q / 2) * ((j : ℝ) - s') ^ 2 - (q / 2) * ((j : ℝ) - s₀) ^ 2))
      have ht3 := abs_add_le (Real.log (v3PiExtrap A₀ q s' j) - (-((q + 1 / s') / 2) * ((j : ℝ) - s') ^ 2 - (1 / 2) * Real.log (2 * Real.pi / q)))
        (-(Real.log s' - Real.log s₀))
      simp only [abs_neg, sub_eq_add_neg] at ht1 ht2 ht3 hpi_bd hlog_ss hq_exp_diff hs_exp_diff hP1 hP2 hP3 hδ_eps hss_eps ⊢
      dsimp only [ε'] at hL_c0_inv hL_inv hpi_bd
      linarith only [ht1, ht2, ht3, hpi_bd, hlog_ss, hq_exp_diff, hs_exp_diff, hP1, hP2, hP3, hP4, hδ_eps, hss_eps, hL_c0_inv, hL_inv, hε0,
        show 750 / (c₀ * L) + 25 / (c₀ * L) = 775 * (1 / (c₀ * L)) by ring,
        show 5 * (10 : ℝ) ^ 5 / L + 5 / L + 5 / L + 1 / L = (5 * 10 ^ 5 + 11) * (1 / L) by ring]
    have hexp_b := v3_abs_exp_sub_one_sub_le (Real.log ((k : ℝ) * v3PiExtrap A₀ q s' j / v3TProxy n (p n) j))
    rw [Real.exp_log (by positivity)] at hexp_b
    have htri := abs_add_le ((k : ℝ) * v3PiExtrap A₀ q s' j / v3TProxy n (p n) j - 1 - Real.log ((k : ℝ) * v3PiExtrap A₀ q s' j / v3TProxy n (p n) j))
      (Real.log ((k : ℝ) * v3PiExtrap A₀ q s' j / v3TProxy n (p n) j))
    rw [sub_add_cancel] at htri
    have hexp_le2 : Real.exp |Real.log ((k : ℝ) * v3PiExtrap A₀ q s' j / v3TProxy n (p n) j)| ≤ 2 := by
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
        nlinarith only [hsq, Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.exp_le_exp.mpr (hlog_rat.trans (by linarith only [hε1]))).trans h2
    have hsq_le : Real.log ((k : ℝ) * v3PiExtrap A₀ q s' j / v3TProxy n (p n) j) ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlog_rat 2
    nlinarith only [htri, hexp_b, hexp_le2, hsq_le, hlog_rat, hε0, hε1]
  exact ⟨hk_band_gap, hslope, hpot_lo, hpot_hi, ⟨hz0_spec.1, hz0_spec.2.1, hz0_spec.2.2, hz0_loc⟩, hpi_ratio⟩

end ChiGnpE2E
