module

public import ChiGnpE2E.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Exact Second Critical Window `A' = 52` Analytic Backbone (`Window52Analytic`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Complete analytic and constant backbone over Mathlib `Real` and native `SimpleGraph (Fin n)` for
the second critical window `p(n) = (4 + A' * log (log n) / log n) / log n` (Paper 13 v3,
Theorem 1.7 / Section 12.6):

1. **Exact Constants, AM–GM Global Minimum, and Certified Numerical Brackets:**
   - `win52K := 16 * exp (3 / 2) / π`, `win52RStar := √win52K`,
     `win52MinSigmaSq := 2 * win52RStar`, `win52MinSigma := √win52MinSigmaSq`.
   - `win52Profile_ge_min` & `win52Profile_eq_min_iff`: exact global minimum
     `r + win52K / r ≥ win52MinSigmaSq` on `(0, ∞)` with equality iff `r = win52RStar`.
   - `win52K_bounds`, `win52RStar_bounds`, `win52MinSigmaSq_bounds`, `win52MinSigma_bounds`:
     pure rational certified brackets (`22.825 < win52K < 22.826`, `4.7775 < win52RStar < 4.7776`,
     `9.5551 < win52MinSigmaSq < 9.5552`, `3.0911 < win52MinSigma < 3.0912`).
2. **Exact Second-Window Parameters & Asymptotics for Bounded `A'_n`:**
   - Exact `H_n = 1 / (-log (1 - p_n))`, exact saddle root `s_0 = 2 H log (n / s_0)`,
     `D = q s_0^2 / 2 = s_0 log (n / s_0)`, exact `μ_j = C(n, j) (1 - p)^{C(j, 2)} = E[I_j]`,
     exact threshold `a = α_+ = max {j ≤ n : μ_j ≥ 1 / log (log n)}`, `b = a - 1`,
     exact demands `T_a, T_b`, and exact two-layer width `σ_tot`.
   - `win52HSeq_asymp`, `win52S0Seq_div_sq_log_tendsto`, `win52DSeq_div_cube_log_tendsto`,
     `win52MuBSeq_asymp`, `win52TBSeq_bounds_all_phases`, and exact trough limit `T_b / (√n L^{d'}) → 4 e^{7/4} / √(2 π)`.
3. **Exact Trough Limit, Uniform Lower Bound for `A' ≥ 20`, & Sharp `A' = 52` Trichotomy:**
   - `win52SigmaTotSq_trough_limit`: for `d' = A'/8 - 5/2 ≥ 0` and `μ / L^{d'} → r ∈ (0, ∞)`,
     `σ_tot^2 / L^{d' - 4} → r + win52K / r`.
   - `win52SigmaTot_uniform_lower_bound`: for `A' ≥ 20`, `σ_tot ≥ c * L^{(A' - 52) / 16}` uniformly
     across ALL phases `μ`.
   - `win52SigmaTot_at_52_liminf_ge`: at `A' = 52`, `liminf σ_tot ≥ win52MinSigma > 3.0911` across
     ALL integers `n`.
   - `exists_tuned_trough_subseq_window52`: rigorous discrete-crossing construction of strictly
     increasing integer subsequences attaining `μ_a / L^{d'} → r` (for `d' ≥ 0`, any `r > 0`) and
     `μ_a → 1` (for `d' < 0`).
   - `window52_cutoff_trichotomy`: complete sharp `A' > 52` / `A' = 52` / `A' < 52` trichotomy.
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Part 1: Exact Constants, AM–GM Global Minimum, and Certified Numerical Brackets -/

/-- Exact trough constant `K_{52} := 16 * e^{3/2} / π ≈ 22.8250550...`. -/
noncomputable def win52K : ℝ := 16 * Real.exp (3 / 2 : ℝ) / Real.pi

/-- Unique positive trough minimizer `r* := √(16 * e^{3/2} / π) ≈ 4.7775574...`. -/
noncomputable def win52RStar : ℝ := Real.sqrt win52K

/-- Exact minimum limiting variance `min σ^2 := 2 * r* ≈ 9.5551148...` at `A' = 52`. -/
noncomputable def win52MinSigmaSq : ℝ := 2 * win52RStar

/-- Exact minimum limiting standard deviation `min σ := √(2 * r*) ≈ 3.0911348...` at `A' = 52`. -/
noncomputable def win52MinSigma : ℝ := Real.sqrt win52MinSigmaSq

/-- Trough profile function `r ↦ r + K_{52} / r` on `(0, ∞)`. -/
noncomputable def win52Profile (r : ℝ) : ℝ := r + win52K / r

/-- Exponent `d'(A') := A' / 8 - 5 / 2` governing `T_b = Θ(√n * L^{d'})`. -/
noncomputable def win52DPrime (A' : ℝ) : ℝ := A' / 8 - 5 / 2

/-- Exact leading constant `4 * e^{7/4} / √(2 * π)` in `T_b ~ win52TbConst * √n * L^{d'}`. -/
noncomputable def win52TbConst : ℝ := 4 * Real.exp (7 / 4 : ℝ) / Real.sqrt (2 * Real.pi)

theorem win52K_pos : 0 < win52K := by unfold win52K; exact div_pos (mul_pos (by norm_num) (Real.exp_pos _)) Real.pi_pos

theorem win52RStar_pos : 0 < win52RStar := Real.sqrt_pos.mpr win52K_pos

theorem win52MinSigmaSq_pos : 0 < win52MinSigmaSq := by unfold win52MinSigmaSq; exact mul_pos (by norm_num) win52RStar_pos

theorem win52MinSigma_pos : 0 < win52MinSigma := Real.sqrt_pos.mpr win52MinSigmaSq_pos

theorem win52TbConst_pos : 0 < win52TbConst := by
  unfold win52TbConst
  exact div_pos (mul_pos (by norm_num) (Real.exp_pos _))
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos))

/-- Exact square-completion identity `r + win52K / r - win52MinSigmaSq = (r - win52RStar)^2 / r`. -/
theorem win52Profile_sub_min {r : ℝ} (hr : 0 < r) :
    win52Profile r - win52MinSigmaSq = (r - win52RStar) ^ 2 / r := by
  unfold win52Profile win52MinSigmaSq; have hsq : win52RStar ^ 2 = win52K := Real.sq_sqrt win52K_pos.le; field_simp [hr.ne']; nlinarith only [hsq]

/-- **Exact AM–GM Global Minimum:** `r + win52K / r ≥ win52MinSigmaSq` for all `r > 0`. -/
theorem win52Profile_ge_min {r : ℝ} (hr : 0 < r) :
    win52MinSigmaSq ≤ win52Profile r := by
  have hdiff := win52Profile_sub_min hr; have hnn : 0 ≤ (r - win52RStar) ^ 2 / r := div_nonneg (sq_nonneg _) hr.le; linarith only [hdiff, hnn]

/-- **Exact Equality Characterization:** for `r > 0`, `r + win52K / r = win52MinSigmaSq ↔ r = win52RStar`. -/
theorem win52Profile_eq_min_iff {r : ℝ} (hr : 0 < r) :
    win52Profile r = win52MinSigmaSq ↔ r = win52RStar := by
  constructor
  · intro heq
    have hdiff := win52Profile_sub_min hr; rw [heq, sub_self] at hdiff
    have hsq0 : (r - win52RStar) ^ 2 = 0 := (div_eq_zero_iff.mp hdiff.symm).resolve_right hr.ne'; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro heq
    rw [heq]; have hdiff := win52Profile_sub_min win52RStar_pos; rw [sub_self, zero_pow two_ne_zero, zero_div] at hdiff; linarith only [hdiff]

theorem win52Profile_at_rStar : win52Profile win52RStar = win52MinSigmaSq := (win52Profile_eq_min_iff win52RStar_pos).mpr rfl

/-- Tight intermediate rational bracket `22.82504 < win52K < 22.82507` proved purely from
Mathlib's `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`, `Real.pi_gt_d6`, `Real.pi_lt_d6`. -/
lemma win52K_tight_bracket : (22.82504 : ℝ) < win52K ∧ win52K < 22.82507 := by
  have hsq : win52K ^ 2 = 256 * (Real.exp 1) ^ 3 / Real.pi ^ 2 := by
    unfold win52K
    have hexp : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1; norm_num
    rw [div_pow, mul_pow, hexp]; norm_num
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9; have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6; have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6; have hpi_sq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos; constructor
  · have hsq_lt : (22.82504 : ℝ) ^ 2 < win52K ^ 2 := by
      rw [hsq, lt_div_iff₀ hpi_sq_pos]
      have he3 : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := (by gcongr); have hpi2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by gcongr
      have hnum : (22.82504 : ℝ) ^ 2 * (3.141593 : ℝ) ^ 2 < 256 * (2.7182818283 : ℝ) ^ 3 := by norm_num
      have hleft : (22.82504 : ℝ) ^ 2 * Real.pi ^ 2 < (22.82504 : ℝ) ^ 2 * (3.141593 : ℝ) ^ 2 := mul_lt_mul_of_pos_left hpi2 (by norm_num); linarith only [hleft, hnum, he3]
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ win52K_pos.le hle 2; linarith only [hsq_lt, this]
  · have hsq_lt : win52K ^ 2 < (22.82507 : ℝ) ^ 2 := by
      rw [hsq, div_lt_iff₀ hpi_sq_pos]
      have he3 : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 := (by gcongr); have hpi2 : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by gcongr
      have hnum : 256 * (2.7182818286 : ℝ) ^ 3 < (22.82507 : ℝ) ^ 2 * (3.141592 : ℝ) ^ 2 := by norm_num
      have hright : (22.82507 : ℝ) ^ 2 * (3.141592 : ℝ) ^ 2 < (22.82507 : ℝ) ^ 2 * Real.pi ^ 2 := mul_lt_mul_of_pos_left hpi2 (by norm_num); linarith only [he3, hnum, hright]
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 22.82507) hge 2; linarith only [hsq_lt, this]

/-- **Certified numerical bracket:** `22.825 < win52K < 22.826`. -/
theorem win52K_bounds : (22.825 : ℝ) < win52K ∧ win52K < 22.826 := by
  have h := win52K_tight_bracket
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- **Certified numerical bracket:** `4.7775 < win52RStar < 4.7776`. -/
theorem win52RStar_bounds : (4.7775 : ℝ) < win52RStar ∧ win52RStar < 4.7776 := by
  have h := win52K_tight_bracket; constructor
  · unfold win52RStar
    rw [Real.lt_sqrt (by norm_num)]
    have hnum : (4.7775 : ℝ) ^ 2 < 22.82504 := (by norm_num); linarith only [hnum, h.1]
  · unfold win52RStar
    rw [Real.sqrt_lt' (by norm_num)]
    have hnum : (22.82507 : ℝ) < 4.7776 ^ 2 := (by norm_num); linarith only [hnum, h.2]

/-- **Certified numerical bracket:** `9.5551 < win52MinSigmaSq < 9.5552`. -/
theorem win52MinSigmaSq_bounds : (9.5551 : ℝ) < win52MinSigmaSq ∧ win52MinSigmaSq < 9.5552 := by
  have h := win52K_tight_bracket
  have hr_lo : (4.77755 : ℝ) < win52RStar := by
    unfold win52RStar; rw [Real.lt_sqrt (by norm_num)]
    have hnum : (4.77755 : ℝ) ^ 2 < 22.82504 := (by norm_num); linarith only [hnum, h.1]
  have hr_hi : win52RStar < (4.77757 : ℝ) := by
    unfold win52RStar; rw [Real.sqrt_lt' (by norm_num)]
    have hnum : (22.82507 : ℝ) < 4.77757 ^ 2 := (by norm_num); linarith only [hnum, h.2]
  unfold win52MinSigmaSq
  exact ⟨by linarith only [hr_lo], by linarith only [hr_hi]⟩

/-- **Certified numerical bracket:** `3.0911 < win52MinSigma < 3.0912`. -/
theorem win52MinSigma_bounds : (3.0911 : ℝ) < win52MinSigma ∧ win52MinSigma < 3.0912 := by
  have h := win52MinSigmaSq_bounds; constructor
  · unfold win52MinSigma
    rw [Real.lt_sqrt (by norm_num)]
    have hnum : (3.0911 : ℝ) ^ 2 < 9.5551 := (by norm_num); linarith only [hnum, h.1]
  · unfold win52MinSigma
    rw [Real.sqrt_lt' (by norm_num)]
    have hnum : (9.5552 : ℝ) < 3.0912 ^ 2 := (by norm_num); linarith only [hnum, h.2]

/-- Bundled exact AM–GM global minimum and certified numerical brackets for all `A' = 52` constants. -/
theorem win52_constants_summary :
    (∀ r : ℝ, 0 < r → win52MinSigmaSq ≤ win52Profile r ∧ (win52Profile r = win52MinSigmaSq ↔ r = win52RStar)) ∧
    ((22.825 : ℝ) < win52K ∧ win52K < 22.826) ∧
    ((4.7775 : ℝ) < win52RStar ∧ win52RStar < 4.7776) ∧
    ((9.5551 : ℝ) < win52MinSigmaSq ∧ win52MinSigmaSq < 9.5552) ∧
    ((3.0911 : ℝ) < win52MinSigma ∧ win52MinSigma < 3.0912) :=
  ⟨fun _ hr => ⟨win52Profile_ge_min hr, win52Profile_eq_min_iff hr⟩,
    win52K_bounds, win52RStar_bounds, win52MinSigmaSq_bounds, win52MinSigma_bounds⟩

/-! ### Part 2: Exact Second-Window Definitions and Asymptotics for Bounded `A'_n` -/

/-- Second-critical-window edge probability for a (possibly `n`-dependent) sequence `A'`:
`p(A', n) := (4 + A' n * log (log n) / log n) / log n`. -/
noncomputable def win52PSeq (A' : ℕ → ℝ) (n : ℕ) : ℝ := (4 + A' n * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) / Real.log (n : ℝ)

/-- Constant-`A'` specialization `win52P A' n := (4 + A' * log (log n) / log n) / log n`. -/
noncomputable def win52P (A' : ℝ) (n : ℕ) : ℝ := win52PSeq (fun _ => A') n

/-- Log-nonedge rate `q(A', n) := -log (1 - p(A', n))`. -/
noncomputable def win52QSeq (A' : ℕ → ℝ) (n : ℕ) : ℝ := -Real.log (1 - win52PSeq A' n)
noncomputable def win52Q (A' : ℝ) (n : ℕ) : ℝ := win52QSeq (fun _ => A') n

/-- Inverse log-nonedge parameter `H(A', n) := 1 / q(A', n)`. -/
noncomputable def win52HSeq (A' : ℕ → ℝ) (n : ℕ) : ℝ := 1 / win52QSeq A' n
noncomputable def win52H (A' : ℝ) (n : ℕ) : ℝ := win52HSeq (fun _ => A') n

/-- Existence and uniqueness of the saddle class-size root `s_0 > 0` solving
`s_0 = 2 * H * log (n / s_0)` whenever `H > 0` and `n ≥ 2`. -/
theorem saddleS0_exists_unique {H : ℝ} {n : ℕ} (hH : 0 < H) (hn : 2 ≤ n) :
    ∃! s : ℝ, 0 < s ∧ s = 2 * H * Real.log ((n : ℝ) / s) := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := (by exact_mod_cast (by omega : 1 < n)); have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let g : ℝ → ℝ := fun s => s - 2 * H * Real.log ((n : ℝ) / s)
  have hg_strict : StrictMonoOn g (Set.Ioi 0) := by intro x hx y hy hxy; dsimp only [g]; have hlog : Real.log ((n : ℝ) / y) < Real.log ((n : ℝ) / x) := Real.log_lt_log (div_pos hn_pos hy) (div_lt_div_of_pos_left hn_pos hx hxy); nlinarith only [hxy, hlog, hH]
  set s_lo : ℝ := Real.exp (-(1 / (2 * H))); have hs_lo_pos : 0 < s_lo := Real.exp_pos _
  have hs_lo_lt1 : s_lo < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < 1 / (2 * H) := by positivity
    linarith only [this])
  have hs_lo_le_n : s_lo ≤ (n : ℝ) := by linarith only [hs_lo_lt1, hn_gt1]
  have hg_lo : g s_lo < 0 := by
    dsimp only [g]; rw [Real.log_div hn_pos.ne' hs_lo_pos.ne', Real.log_exp]; have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hmul : 2 * H * (Real.log (n : ℝ) - -(1 / (2 * H))) = 2 * H * Real.log (n : ℝ) + 1 := (by field_simp [hH.ne']; ring); rw [hmul]; nlinarith only [hs_lo_lt1, hH, hlogn]
  have hg_hi : 0 < g (n : ℝ) := by dsimp only [g]; rw [div_self hn_pos.ne', Real.log_one, mul_zero, sub_zero]; exact hn_pos
  have hg_cont : ContinuousOn g (Set.Icc s_lo (n : ℝ)) := by
    intro s hs; have hs_pos : 0 < s := lt_of_lt_of_le hs_lo_pos hs.1; have h1 : ContinuousAt (fun x : ℝ => (n : ℝ) / x) s := continuousAt_const.div continuousAt_id hs_pos.ne'
    have h2 : ContinuousAt (fun x : ℝ => Real.log ((n : ℝ) / x)) s := (Real.continuousAt_log (div_pos hn_pos hs_pos).ne').comp h1; exact (continuousAt_id.sub (continuousAt_const.mul h2)).continuousWithinAt
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc hs_lo_le_n hg_cont ⟨hg_lo.le, hg_hi.le⟩; have hs₀_pos : 0 < s₀ := lt_of_lt_of_le hs_lo_pos hs₀_mem.1
  have hs₀_root : s₀ = 2 * H * Real.log ((n : ℝ) / s₀) := by dsimp only [g] at hs₀_eq; linarith
  refine ⟨s₀, ⟨hs₀_pos, hs₀_root⟩, ?_⟩
  intro s ⟨hs_pos, hs_eq⟩
  have hgs : g s = 0 := by dsimp only [g]; linarith
  rcases lt_trichotomy s s₀ with hlt | heq | hgt
  · have := hg_strict hs_pos hs₀_pos hlt; linarith only [this, hgs, hs₀_eq]
  · exact heq
  · have := hg_strict hs₀_pos hs_pos hgt; linarith only [this, hgs, hs₀_eq]

/-- Exact saddle root `s_0(H, n)` solving `s_0 = 2 * H * log (n / s_0)` (or `0` when degenerate). -/
noncomputable def saddleS0 (H : ℝ) (n : ℕ) : ℝ :=
  if h : ∃ s : ℝ, 0 < s ∧ s = 2 * H * Real.log ((n : ℝ) / s) then Classical.choose h else 0

theorem saddleS0_spec {H : ℝ} {n : ℕ} (hH : 0 < H) (hn : 2 ≤ n) :
    0 < saddleS0 H n ∧ saddleS0 H n = 2 * H * Real.log ((n : ℝ) / saddleS0 H n) := by
  have hex : ∃ s : ℝ, 0 < s ∧ s = 2 * H * Real.log ((n : ℝ) / s) := (saddleS0_exists_unique hH hn).exists; simp only [saddleS0, hex, ↓reduceDIte]; exact Classical.choose_spec hex

theorem saddleS0_unique_bracket {H : ℝ} {n : ℕ} (hH : 0 < H) (hn : 2 ≤ n)
    {a b : ℝ} (ha : 0 < a) (hga : a < 2 * H * Real.log ((n : ℝ) / a))
    (hb : 0 < b) (hgb : 2 * H * Real.log ((n : ℝ) / b) < b) :
    a < saddleS0 H n ∧ saddleS0 H n < b := by
  obtain ⟨hs_pos, hs_eq⟩ := saddleS0_spec hH hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  constructor
  · by_contra hle; push Not at hle
    have hlog : Real.log ((n : ℝ) / a) ≤ Real.log ((n : ℝ) / saddleS0 H n) := Real.log_le_log (div_pos hn_pos ha) (div_le_div_of_nonneg_left hn_pos.le hs_pos hle); nlinarith only [hle, hga, hs_eq, hlog, hH]
  · by_contra hge; push Not at hge
    have hlog : Real.log ((n : ℝ) / saddleS0 H n) ≤ Real.log ((n : ℝ) / b) := Real.log_le_log (div_pos hn_pos hs_pos) (div_le_div_of_nonneg_left hn_pos.le hb hge); nlinarith only [hge, hgb, hs_eq, hlog, hH]

/-- Exact saddle class size `s_0(A', n)` along the second critical window. -/
noncomputable def win52S0Seq (A' : ℕ → ℝ) (n : ℕ) : ℝ := saddleS0 (win52HSeq A' n) n
noncomputable def win52S0 (A' : ℝ) (n : ℕ) : ℝ := win52S0Seq (fun _ => A') n

/-- Exact colour-step gain `D(A', n) := q * s_0^2 / 2` (equals `s_0 * log (n / s_0)`). -/
noncomputable def win52DSeq (A' : ℕ → ℝ) (n : ℕ) : ℝ := win52QSeq A' n * (win52S0Seq A' n) ^ 2 / 2
noncomputable def win52D (A' : ℝ) (n : ℕ) : ℝ := win52DSeq (fun _ => A') n

theorem win52DSeq_eq_s0_mul_log {A' : ℕ → ℝ} {n : ℕ}
    (hQ : 0 < win52QSeq A' n) (hn : 2 ≤ n) :
    win52DSeq A' n = win52S0Seq A' n * Real.log ((n : ℝ) / win52S0Seq A' n) := by
  have hH : 0 < win52HSeq A' n := (by unfold win52HSeq; exact one_div_pos.mpr hQ); have hspec := (saddleS0_spec hH hn).2; unfold win52DSeq win52S0Seq
  have hQH : win52QSeq A' n * win52HSeq A' n = 1 := by unfold win52HSeq; field_simp [hQ.ne']
  calc win52QSeq A' n * saddleS0 (win52HSeq A' n) n ^ 2 / 2 = saddleS0 (win52HSeq A' n) n * (win52QSeq A' n * saddleS0 (win52HSeq A' n) n / 2) := by ring
    _ = saddleS0 (win52HSeq A' n) n * (win52QSeq A' n * (2 * win52HSeq A' n * Real.log ((n : ℝ) / saddleS0 (win52HSeq A' n) n)) / 2) := by rw [← hspec]
    _ = saddleS0 (win52HSeq A' n) n * ((win52QSeq A' n * win52HSeq A' n) * Real.log ((n : ℝ) / saddleS0 (win52HSeq A' n) n)) := by ring
    _ = saddleS0 (win52HSeq A' n) n * Real.log ((n : ℝ) / saddleS0 (win52HSeq A' n) n) := by rw [hQH, one_mul]

/-- Expected number of independent `j`-sets `μ_j(n) = C(n, j) * (1 - p)^{C(j, 2)}`. -/
noncomputable def win52MuSeq (A' : ℕ → ℝ) (n j : ℕ) : ℝ := (n.choose j : ℝ) * (1 - win52PSeq A' n) ^ (j.choose 2)
noncomputable def win52Mu (A' : ℝ) (n j : ℕ) : ℝ := win52MuSeq (fun _ => A') n j

/-- Exact bridge to native `SimpleGraph (Fin n)`: `win52MuSeq A' n j = E_{G(n, p)}[I_j]`. -/
theorem win52MuSeq_eq_gnpExp (A' : ℕ → ℝ) (n j : ℕ) :
    win52MuSeq A' n j = gnpExp n (win52PSeq A' n) (fun G => (indepSetCount G j : ℝ)) :=
  (gnpExp_indepSetCount n j (win52PSeq A' n)).symm

/-- Exact upper independence threshold `α_+(A', n) := max {j ≤ n : μ_j(n) ≥ 1 / log (log n)}`. -/
noncomputable def win52AlphaPlusSeq (A' : ℕ → ℝ) (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => 1 / Real.log (Real.log (n : ℝ)) ≤ win52MuSeq A' n j)).sup id
noncomputable def win52AlphaPlus (A' : ℝ) (n : ℕ) : ℕ := win52AlphaPlusSeq (fun _ => A') n

/-- Second-layer class size `b := α_+ - 1`. -/
noncomputable def win52BSeq (A' : ℕ → ℝ) (n : ℕ) : ℕ := win52AlphaPlusSeq A' n - 1
noncomputable def win52B (A' : ℝ) (n : ℕ) : ℕ := win52AlphaPlus A' n - 1

/-- Top-layer supply `μ_a := μ_{α_+}` and second-layer supply `μ_b := μ_{α_+ - 1}`. -/
noncomputable def win52MuASeq (A' : ℕ → ℝ) (n : ℕ) : ℝ := win52MuSeq A' n (win52AlphaPlusSeq A' n)
noncomputable def win52MuA (A' : ℝ) (n : ℕ) : ℝ := win52Mu A' n (win52AlphaPlus A' n)
noncomputable def win52MuBSeq (A' : ℕ → ℝ) (n : ℕ) : ℝ := win52MuSeq A' n (win52BSeq A' n)
noncomputable def win52MuB (A' : ℝ) (n : ℕ) : ℝ := win52Mu A' n (win52B A' n)

/-- Exact first-moment demand `T_j` (Paper 13 v3 Eq. `(eq:v3-defs)`):
`T_j = n / (s_0 * √(2 π H)) * exp (-(j - s_0)^2 / 2 * (q + 1 / s_0))`. -/
noncomputable def win52TSeq (A' : ℕ → ℝ) (n j : ℕ) : ℝ := (n : ℝ) / (win52S0Seq A' n * Real.sqrt (2 * Real.pi * win52HSeq A' n)) * Real.exp (-((j : ℝ) - win52S0Seq A' n) ^ 2 / 2 * (win52QSeq A' n + 1 / win52S0Seq A' n))
noncomputable def win52T (A' : ℝ) (n j : ℕ) : ℝ := win52TSeq (fun _ => A') n j
noncomputable def win52TASeq (A' : ℕ → ℝ) (n : ℕ) : ℝ := win52TSeq A' n (win52AlphaPlusSeq A' n)
noncomputable def win52TA (A' : ℝ) (n : ℕ) : ℝ := win52T A' n (win52AlphaPlus A' n)
noncomputable def win52TBSeq (A' : ℕ → ℝ) (n : ℕ) : ℝ := win52TSeq A' n (win52BSeq A' n)
noncomputable def win52TB (A' : ℝ) (n : ℕ) : ℝ := win52T A' n (win52B A' n)

/-- Exact two-layer log-normalizer variance `A_n^2 = μ_a log^2(1 + T_a/μ_a) + μ_b log^2(1 + T_b/μ_b)`. -/
noncomputable def win52ASqSeq (A' : ℕ → ℝ) (n : ℕ) : ℝ :=
  win52MuASeq A' n * (Real.log (1 + win52TASeq A' n / win52MuASeq A' n)) ^ 2
  + win52MuBSeq A' n * (Real.log (1 + win52TBSeq A' n / win52MuBSeq A' n)) ^ 2

noncomputable def win52ASq (A' : ℝ) (n : ℕ) : ℝ := win52ASqSeq (fun _ => A') n

/-- Exact two-layer squared chromatic scale `σ_tot^2 = A_n^2 / D^2`. -/
noncomputable def win52SigmaTotSqSeq (A' : ℕ → ℝ) (n : ℕ) : ℝ := win52ASqSeq A' n / (win52DSeq A' n) ^ 2
noncomputable def win52SigmaTotSq (A' : ℝ) (n : ℕ) : ℝ := win52SigmaTotSqSeq (fun _ => A') n

/-- Exact two-layer chromatic fluctuation scale `σ_tot = √(σ_tot^2)` (Paper 13 v3 Eq. `(eq:v3-sigmatot)`). -/
noncomputable def win52SigmaTotSeq (A' : ℕ → ℝ) (n : ℕ) : ℝ := Real.sqrt (win52SigmaTotSqSeq A' n)
noncomputable def win52SigmaTot (A' : ℝ) (n : ℕ) : ℝ := win52SigmaTotSeq (fun _ => A') n

/-! #### Elementary Helpers for `log (log n) / log n` and Binomial Ratios -/

private lemma tendsto_loglog_div_log_win52 :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 1 one_ne_zero
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _
    simp
  exact h1.comp tendsto_log_nat_atTop

private lemma tendsto_loglog_sq_div_log_win52 :
    Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 2 one_ne_zero
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _
    simp
  exact h1.comp tendsto_log_nat_atTop

private lemma choose_succ_mul_eq (n j : ℕ) (hjn : j + 1 ≤ n) :
    (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
  have hnat : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hjn; have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_succ_le hjn)
    have hsub : n - j = (n - (j + 1)) + 1 := by omega
    rw [Nat.factorial_succ] at h1; rw [hsub, Nat.factorial_succ] at h2; have hfac_pos : 0 < j.factorial * (n - (j + 1)).factorial := Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos _)
    have heq : (n.choose (j + 1) * (j + 1)) * (j.factorial * (n - (j + 1)).factorial) = (n.choose j * (n - j)) * (j.factorial * (n - (j + 1)).factorial) := by
      rw [hsub]
      calc (n.choose (j + 1) * (j + 1)) * (j.factorial * (n - (j + 1)).factorial) = n.choose (j + 1) * ((j + 1) * j.factorial) * (n - (j + 1)).factorial := by ring
        _ = n.factorial := h1
        _ = n.choose j * j.factorial * ((n - (j + 1) + 1) * (n - (j + 1)).factorial) := h2.symm
        _ = (n.choose j * (n - (j + 1) + 1)) * (j.factorial * (n - (j + 1)).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hfac_pos heq
  exact_mod_cast hnat

/-- Exact consecutive supply ratio `μ_j / μ_{j+1} = ((j + 1) / (n - j)) * exp (q * j)` whenever
`j + 1 ≤ n` and `p < 1`. -/
theorem win52MuSeq_ratio {A' : ℕ → ℝ} {n j : ℕ} (hjn : j + 1 ≤ n)
    (hp : win52PSeq A' n < 1) :
    win52MuSeq A' n j / win52MuSeq A' n (j + 1)
      = ((j + 1 : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) * Real.exp (win52QSeq A' n * (j : ℝ)) := by
  have h1p : 0 < 1 - win52PSeq A' n := by linarith
  have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  have hch_pos : (0 : ℝ) < (n.choose (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
  have hchoose_add : (j + 1).choose 2 = j.choose 2 + j := by rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have hexp_q : Real.exp (win52QSeq A' n * (j : ℝ)) = ((1 - win52PSeq A' n) ^ j)⁻¹ := by unfold win52QSeq; rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1p]
  have hrat : (n.choose j : ℝ) / (n.choose (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) := by rw [div_eq_div_iff hch_pos.ne' hnj_pos.ne', mul_comm ((j + 1 : ℕ) : ℝ)]; exact (choose_succ_mul_eq n j hjn).symm
  unfold win52MuSeq; rw [hchoose_add, pow_add, hexp_q]; have hp1 : (1 - win52PSeq A' n) ^ (j.choose 2) ≠ 0 := (pow_pos h1p _).ne'; have hp2 : (1 - win52PSeq A' n) ^ j ≠ 0 := (pow_pos h1p _).ne'
  rw [mul_div_mul_comm, hrat, div_mul_eq_div_div, div_self hp1, one_div]

/-! #### Exact Asymptotics of `H`, `q`, `s_0`, and `D` for Bounded `A'_n` -/

/-- **Exact `H` Expansion Along the Second Critical Window (Bounded `A'_n`):**
For every bounded sequence `A' : ℕ → ℝ`,
`H(A', n) - (log n / 4 - (A' n / 16) * log (log n) - 1 / 2) → 0` as `n → ∞`. -/
theorem win52HSeq_asymp {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    Tendsto (fun n : ℕ =>
      win52HSeq A' n - (Real.log (n : ℝ) / 4 - (A' n / 16) * Real.log (Real.log (n : ℝ)) - 1 / 2))
      atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := hA'; set B : ℝ := max M 0; have hB_nn : 0 ≤ B := le_max_right _ _
  have hA'_le : ∀ᶠ n : ℕ in atTop, |A' n| ≤ B := by filter_upwards [hM] with n hn; exact le_trans hn (le_max_left _ _)
  have hll0 := tendsto_loglog_div_log_win52; have hll20 := tendsto_loglog_sq_div_log_win52; have hL_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := tendsto_log_nat_atTop
  have hbound_zero : Tendsto (fun n : ℕ =>
      (B ^ 2 + 4 * B + 16) * ((Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ))
        + 80 / Real.log (n : ℝ)) atTop (nhds 0) := by
    have h1 := hll20.const_mul (B ^ 2 + 4 * B + 16); have h2 : Tendsto (fun n : ℕ => 80 / Real.log (n : ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop hL_top
    simpa using h1.add h2
  rw [Metric.tendsto_atTop]
  intro ε hε; have hsm := hbound_zero.eventually (Iio_mem_nhds hε); have hL_big : ∀ᶠ n : ℕ in atTop, (200 : ℝ) ≤ Real.log (n : ℝ) := hL_top.eventually_ge_atTop 200
  have hll_sm : ∀ᶠ n : ℕ in atTop, B * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤ 1 / 2 := by
    have h1 := (hll0.const_mul B).eventually (Iic_mem_nhds (by norm_num : B * 0 < (1 / 2 : ℝ)))
    filter_upwards [h1] with n hn; exact hn
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hsm.and (hL_big.and (hll_sm.and hA'_le)))
  refine ⟨N₁, fun n hn => ?_⟩
  rcases hN₁ n hn with ⟨hbd, hL200, hBll, hAn⟩; set L := Real.log (n : ℝ); set p := win52PSeq A' n; set q := win52QSeq A' n
  have hL_pos : 0 < L := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  set δ : ℝ := A' n * Real.log L / L
  have hδ_abs : |δ| ≤ 1 / 2 := by
    dsimp only [δ]
    rw [abs_div, abs_mul, abs_of_pos hL_pos, abs_of_pos (show 0 < Real.log L by linarith only [hlogL_ge1]), mul_div_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right hAn (by positivity)) hBll
  have hp_eq : p = (4 + δ) / L := rfl
  have hp_lo : 2 / L ≤ p := by rw [hp_eq]; exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hδ_abs).1]) hL_pos.le
  have hp_hi : p ≤ 5 / L := by rw [hp_eq]; exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hδ_abs).2]) hL_pos.le
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  have hp_sm : p ≤ 1 / 20 := le_trans hp_hi (by
    rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith only [hL200])
  have h1p_pos : 0 < 1 - p := by linarith
  -- Sharp cubic bracket `p + p^2 / 2 ≤ q ≤ p + p^2 / 2 + p^3`:
  have hq_lo : p + p ^ 2 / 2 ≤ q := by have h := log_one_sub_le_quad hp_pos.le (by linarith); dsimp only [q, win52QSeq] at *; linarith only [h]
  have hq_hi : q ≤ p + p ^ 2 / 2 + p ^ 3 := by
    set y := p + p ^ 2 / 2 + p ^ 3
    have hy_nn : 0 ≤ y := (by positivity); have hs := Real.sum_le_exp_of_nonneg hy_nn 4; simp [Finset.sum_range_succ, Nat.factorial] at hs
    have hpoly : 1 ≤ (1 - p) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by
      dsimp only [y]
      have h1 : (1 - p) * (1 + (p + p ^ 2 / 2 + p ^ 3) + (p + p ^ 2 / 2 + p ^ 3) ^ 2 / 2 + (p + p ^ 2 / 2 + p ^ 3) ^ 3 / 6) - 1
          = p ^ 3 * (2 / 3 - (7 / 24) * p - (1 / 4) * p ^ 2 - (5 / 48) * p ^ 3 - (19 / 48) * p ^ 4 - (3 / 8) * p ^ 5 - (1 / 12) * p ^ 6 - (1 / 6) * p ^ 7) := by ring
      have hbr : 0 ≤ 2 / 3 - (7 / 24) * p - (1 / 4) * p ^ 2 - (5 / 48) * p ^ 3 - (19 / 48) * p ^ 4 - (3 / 8) * p ^ 5 - (1 / 12) * p ^ 6 - (1 / 6) * p ^ 7 := by
        have h2 : p ^ 2 ≤ p := (by nlinarith only [hp_pos, hp_sm]); have h3 : p ^ 3 ≤ p := by nlinarith only [h2, hp_pos, hp_sm]
        have h4 : p ^ 4 ≤ p := (by nlinarith only [h3, hp_pos, hp_sm]); have h5 : p ^ 5 ≤ p := by nlinarith only [h4, hp_pos, hp_sm]
        have h6 : p ^ 6 ≤ p := (by nlinarith only [h5, hp_pos, hp_sm]); have h7 : p ^ 7 ≤ p := by nlinarith only [h6, hp_pos, hp_sm]
        linarith only [hp_sm, h2, h3, h4, h5, h6, h7]
      have hprod := mul_nonneg (pow_nonneg hp_pos.le 3) hbr; linarith only [h1, hprod]
    have h1 := le_trans hpoly
      (mul_le_mul_of_nonneg_left (by linarith only [hs] : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y) h1p_pos.le)
    have hlog := Real.log_le_log one_pos h1; rw [Real.log_one, Real.log_mul h1p_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog; dsimp only [q, win52QSeq, y] at hlog ⊢; linarith only [hlog]
  have hq_pos : 0 < q := (by linarith only [hq_lo, hp_pos, sq_nonneg p]); set target := L / 4 - (A' n / 16) * Real.log L - 1 / 2
  have htarget_eq : target = L / 4 * (1 - δ / 4) - 1 / 2 := by dsimp only [target, δ]; field_simp [hL_pos.ne']; ring
  have hH_eq : win52HSeq A' n - target = (1 - q * target) / q := (by have hH : win52HSeq A' n = 1 / q := rfl; rw [hH]; field_simp [hq_pos.ne']); set r := q - (p + p ^ 2 / 2)
  have hr0 : 0 ≤ r := (by dsimp only [r]; linarith only [hq_lo]); have hr_le : r ≤ p ^ 3 := by dsimp only [r]; linarith only [hq_hi]
  have halg : 1 - q * target = δ ^ 2 / 16 + (δ ^ 2 / 8 + δ ^ 3 / 32) / L + (16 + 8 * δ + δ ^ 2) / (4 * L ^ 2) - r * target := by
    have hq_eq : q = p + p ^ 2 / 2 + r := (by dsimp only [r]; ring); rw [hq_eq, hp_eq, htarget_eq]; field_simp [hL_pos.ne']; ring
  have hnum_abs : |1 - q * target| ≤ (B ^ 2 + 4 * B + 16) * ((Real.log L) ^ 2 / L ^ 2) + 160 / L ^ 2 := by
    rw [halg]; have h1 := abs_sub (δ ^ 2 / 16 + (δ ^ 2 / 8 + δ ^ 3 / 32) / L + (16 + 8 * δ + δ ^ 2) / (4 * L ^ 2)) (r * target)
    have h2 := abs_add_le (δ ^ 2 / 16 + (δ ^ 2 / 8 + δ ^ 3 / 32) / L) ((16 + 8 * δ + δ ^ 2) / (4 * L ^ 2)); have h3 := abs_add_le (δ ^ 2 / 16) ((δ ^ 2 / 8 + δ ^ 3 / 32) / L)
    have hδ_le_B : |δ| ≤ B * Real.log L / L := by
      dsimp only [δ]
      rw [abs_div, abs_mul, abs_of_pos hL_pos, abs_of_pos (show 0 < Real.log L by linarith only [hlogL_ge1])]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAn (by linarith)) hL_pos.le
    have hδ2 : |δ ^ 2 / 16| ≤ (B ^ 2 / 16) * ((Real.log L) ^ 2 / L ^ 2) := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; have hsq := pow_le_pow_left₀ (abs_nonneg δ) hδ_le_B 2
      have hrew : (B * Real.log L / L) ^ 2 / 16 = (B ^ 2 / 16) * ((Real.log L) ^ 2 / L ^ 2) := by ring
      linarith only [div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 16), hrew]
    have ht2 : |(δ ^ 2 / 8 + δ ^ 3 / 32) / L| ≤ B * ((Real.log L) ^ 2 / L ^ 2) := by
      rw [abs_div, abs_of_pos hL_pos]
      have ha : |δ ^ 2 / 8 + δ ^ 3 / 32| ≤ |δ| := by
        have h1' := abs_add_le (δ ^ 2 / 8) (δ ^ 3 / 32)
        have hsq : |δ ^ 2 / 8| = |δ| ^ 2 / 8 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have hcu : |δ ^ 3 / 32| = |δ| ^ 3 / 32 := (by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 32)]); rw [hsq, hcu] at h1'; nlinarith only [h1', hδ_abs, abs_nonneg δ]
      have hdiv := div_le_div_of_nonneg_right (le_trans ha hδ_le_B) hL_pos.le
      have hlogL_le_sq : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith only [hlogL_ge1]
      calc |δ ^ 2 / 8 + δ ^ 3 / 32| / L ≤ (B * Real.log L / L) / L := hdiv
        _ = B * (Real.log L / L ^ 2) := by ring
        _ ≤ B * ((Real.log L) ^ 2 / L ^ 2) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogL_le_sq (sq_nonneg L)) hB_nn
    have ht3 : |(16 + 8 * δ + δ ^ 2) / (4 * L ^ 2)| ≤ 10 / L ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * L ^ 2)]
      have hpos_p : 0 ≤ 16 + 8 * δ + δ ^ 2 := (by nlinarith only [(abs_le.mp hδ_abs).1, (abs_le.mp hδ_abs).2]); rw [abs_of_nonneg hpos_p]
      have hub : 16 + 8 * δ + δ ^ 2 ≤ 40 := by nlinarith only [(abs_le.mp hδ_abs).1, (abs_le.mp hδ_abs).2]
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hL_pos)]; nlinarith only [hub, sq_pos_of_pos hL_pos]
    have ht4 : |r * target| ≤ 150 / L ^ 2 := by
      have ht_nn : 0 ≤ target := by rw [htarget_eq]; nlinarith only [(abs_le.mp hδ_abs).2, hL200]
      have ht_le : target ≤ L := (by rw [htarget_eq]; nlinarith only [(abs_le.mp hδ_abs).1, hL200]); rw [abs_of_nonneg (mul_nonneg hr0 ht_nn)]
      have hr_ub : r ≤ 125 / L ^ 3 := by
        calc r ≤ p ^ 3 := hr_le
          _ ≤ (5 / L) ^ 3 := pow_le_pow_left₀ hp_pos.le hp_hi 3
          _ = 125 / L ^ 3 := by ring
      calc r * target ≤ (125 / L ^ 3) * L := mul_le_mul hr_ub ht_le ht_nn (by positivity)
        _ = 125 / L ^ 2 := by field_simp [hL_pos.ne']
        _ ≤ 150 / L ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg L)
    have hnn_ll : 0 ≤ (Real.log L) ^ 2 / L ^ 2 := by positivity
    have hrew_sum : (B ^ 2 / 16) * ((Real.log L) ^ 2 / L ^ 2) + B * ((Real.log L) ^ 2 / L ^ 2) ≤ (B ^ 2 + 4 * B + 16) * ((Real.log L) ^ 2 / L ^ 2) := by nlinarith only [hnn_ll, sq_nonneg B, hB_nn]
    have hrew_c : 10 / L ^ 2 + 150 / L ^ 2 = 160 / L ^ 2 := (by ring); linarith only [h1, h2, h3, hδ2, ht2, ht3, ht4, hrew_sum, hrew_c]
  rw [Real.dist_eq, sub_zero, hH_eq, abs_div, abs_of_pos hq_pos]; have hq_ge : 2 / L ≤ q := le_trans hp_lo (by linarith only [hq_lo, sq_nonneg p])
  have hdiv_le : |1 - q * target| / q ≤ |1 - q * target| * (L / 2) := by
    have := div_le_div_of_nonneg_left (abs_nonneg (1 - q * target)) (by positivity : 0 < 2 / L) hq_ge
    simpa [div_div_eq_mul_div, mul_div_assoc] using this
  have hmul := mul_le_mul_of_nonneg_right hnum_abs (by linarith : (0 : ℝ) ≤ L / 2)
  have hrew : ((B ^ 2 + 4 * B + 16) * ((Real.log L) ^ 2 / L ^ 2) + 160 / L ^ 2) * (L / 2) = ((B ^ 2 + 4 * B + 16) / 2) * ((Real.log L) ^ 2 / L) + 80 / L := by field_simp [hL_pos.ne']; ring
  have hcmp : ((B ^ 2 + 4 * B + 16) / 2) * ((Real.log L) ^ 2 / L) + 80 / L ≤ (B ^ 2 + 4 * B + 16) * ((Real.log L) ^ 2 / L) + 80 / L := by
    have hnn : 0 ≤ (Real.log L) ^ 2 / L := (by positivity); nlinarith only [hnn, sq_nonneg B, hB_nn]
  exact lt_of_le_of_lt (le_trans hdiv_le (by linarith only [hmul, hrew, hcmp])) hbd

/-- Constant-`A'` specialization of `win52HSeq_asymp`. -/
theorem win52H_asymp (A' : ℝ) :
    Tendsto (fun n : ℕ =>
      win52H A' n - (Real.log (n : ℝ) / 4 - (A' / 16) * Real.log (Real.log (n : ℝ)) - 1 / 2))
      atTop (nhds 0) :=
  win52HSeq_asymp ⟨|A'|, Eventually.of_forall (fun _ => le_rfl)⟩

/-- `H(A', n) / log n → 1 / 4` for every bounded sequence `A'`. -/
theorem win52HSeq_div_log_tendsto {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    Tendsto (fun n : ℕ => win52HSeq A' n / Real.log (n : ℝ)) atTop (nhds (1 / 4 : ℝ)) := by
  obtain ⟨M, hM⟩ := hA'; have hH := win52HSeq_asymp ⟨M, hM⟩; have hL_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := tendsto_log_nat_atTop
  have h1 : Tendsto (fun n : ℕ =>
      (win52HSeq A' n - (Real.log (n : ℝ) / 4 - (A' n / 16) * Real.log (Real.log (n : ℝ)) - 1 / 2)) / Real.log (n : ℝ)) atTop (nhds 0) := hH.div_atTop hL_top
  have h2 : Tendsto (fun n : ℕ =>
      (A' n / 16) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_loglog_div_log_win52.const_mul (max M 0 / 16))
    filter_upwards [hM, hL_top.eventually_gt_atTop 3] with n hn hL
    have hL_pos : 0 < Real.log (n : ℝ) := by linarith
    have hlogL_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith); rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_pos (div_pos hlogL_pos hL_pos)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_trans hn (le_max_left _ _)) (by norm_num)) (by positivity)
  have h3 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop hL_top
  have hcomb : Tendsto (fun n : ℕ =>
      (win52HSeq A' n - (Real.log (n : ℝ) / 4 - (A' n / 16) * Real.log (Real.log (n : ℝ)) - 1 / 2)) / Real.log (n : ℝ)
      + (1 / 4 : ℝ) - (A' n / 16) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      - (1 / 2 : ℝ) / Real.log (n : ℝ)) atTop (nhds (1 / 4 : ℝ)) := by
    simpa using ((h1.add tendsto_const_nhds).sub h2).sub h3
  refine hcomb.congr' ?_
  filter_upwards [hL_top.eventually_gt_atTop 1] with n hL
  have hL_ne : Real.log (n : ℝ) ≠ 0 := (by linarith); field_simp [hL_ne]; ring

/-- `q(A', n) * log n → 4` for every bounded sequence `A'`. -/
theorem win52QSeq_mul_log_tendsto {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    Tendsto (fun n : ℕ => win52QSeq A' n * Real.log (n : ℝ)) atTop (nhds 4) := by
  have hH := win52HSeq_div_log_tendsto hA'; have hinv := hH.inv₀ (by norm_num : (1 / 4 : ℝ) ≠ 0)
  rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hinv
  refine hinv.congr' ?_
  filter_upwards [hH.eventually (Ioi_mem_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4)), tendsto_log_nat_atTop.eventually_gt_atTop 1] with n hHpos hL
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have hH_pos : 0 < win52HSeq A' n := by have : 0 < win52HSeq A' n / Real.log (n : ℝ) := lt_trans (by norm_num) hHpos; exact (div_pos_iff_of_pos_right hL_pos).mp this
  have hQ_ne : win52QSeq A' n ≠ 0 := (by intro h0; unfold win52HSeq at hH_pos; rw [h0, div_zero] at hH_pos; exact lt_irrefl 0 hH_pos); unfold win52HSeq; field_simp [hQ_ne, hL_pos.ne']

/-- Eventual positivity and bounds on `p, q, H` for bounded `A'`. -/
lemma win52_pqH_eventually {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 100 ≤ Real.log (n : ℝ) ∧
      0 < win52PSeq A' n ∧ win52PSeq A' n < 1 / 2 ∧
      0 < win52QSeq A' n ∧ 0 < win52HSeq A' n ∧
      Real.log (n : ℝ) / 5 ≤ win52HSeq A' n ∧ win52HSeq A' n ≤ Real.log (n : ℝ) / 3 := by
  obtain ⟨M, hM⟩ := hA'; have hH := win52HSeq_div_log_tendsto ⟨M, hM⟩; have hL_top := tendsto_log_nat_atTop
  have hll_sm : ∀ᶠ n : ℕ in atTop,
      max M 0 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤ 1 := by
    have h1 := (tendsto_loglog_div_log_win52.const_mul (max M 0)).eventually
      (Iic_mem_nhds (by norm_num : max M 0 * 0 < (1 : ℝ)))
    filter_upwards [h1] with n hn; exact hn
  filter_upwards [Filter.eventually_ge_atTop 2, hL_top.eventually_ge_atTop 100, hH.eventually (Ioo_mem_nhds (by norm_num : (1 / 5 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 3)),
    hM, hll_sm] with n hn2 hL100 hH_ioo hAn hMll
  have hL_pos : 0 < Real.log (n : ℝ) := (by linarith); have hlogL_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
  have hδ_le : |A' n * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)| ≤ 1 := by rw [abs_div, abs_mul, abs_of_pos hL_pos, abs_of_pos hlogL_pos, mul_div_assoc]; exact le_trans (mul_le_mul_of_nonneg_right (le_trans hAn (le_max_left _ _)) (by positivity)) hMll
  have hp_pos : 0 < win52PSeq A' n := by unfold win52PSeq; exact div_pos (by linarith [(abs_le.mp hδ_le).1]) hL_pos
  have hp_lt : win52PSeq A' n < 1 / 2 := by unfold win52PSeq; rw [div_lt_iff₀ hL_pos]; linarith [(abs_le.mp hδ_le).2, hL100]
  have hq_pos : 0 < win52QSeq A' n := by unfold win52QSeq; have hlog : Real.log (1 - win52PSeq A' n) < 0 := Real.log_neg (by linarith) (by linarith); linarith
  have hH_pos : 0 < win52HSeq A' n := by unfold win52HSeq; exact one_div_pos.mpr hq_pos
  have hH_lo : Real.log (n : ℝ) / 5 ≤ win52HSeq A' n := by have := (lt_div_iff₀ hL_pos).mp hH_ioo.1; linarith
  have hH_hi : win52HSeq A' n ≤ Real.log (n : ℝ) / 3 := (by have := (div_lt_iff₀ hL_pos).mp hH_ioo.2; linarith); exact ⟨hn2, hL100, hp_pos, hp_lt, hq_pos, hH_pos, hH_lo, hH_hi⟩

/-- Sharp eventual bracket `2 H (L - 3 log L) < s_0 < 2 H L` for the exact saddle root `s_0`. -/
lemma win52S0Seq_bracket {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      2 * win52HSeq A' n * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) < win52S0Seq A' n ∧
      win52S0Seq A' n < 2 * win52HSeq A' n * Real.log (n : ℝ) := by
  have hll0 := tendsto_loglog_div_log_win52
  filter_upwards [win52_pqH_eventually hA', hll0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with n hbase hll
  rcases hbase with ⟨hn2, hL100, _, _, _, hH_pos, hH_lo, hH_hi⟩; set L := Real.log (n : ℝ); set l := Real.log L; set H := win52HSeq A' n
  have hL_pos : 0 < L := (by linarith); have hl_pos : 0 < l := Real.log_pos (by linarith)
  have h3l_lt : 3 * l < L / 2 := (by have := (div_lt_iff₀ hL_pos).mp hll; linarith); set a : ℝ := 2 * H * (L - 3 * l); set b : ℝ := 2 * H * L
  have ha_pos : 0 < a := by
    dsimp only [a]; have : 0 < L - 3 * l := by linarith
    positivity
  have hb_pos : 0 < b := (by dsimp only [b]; positivity); have ha_le_L2 : a ≤ L ^ 2 := by dsimp only [a]; nlinarith only [hH_hi, hH_pos, hl_pos, hL100, h3l_lt]
  have hga : a < 2 * H * Real.log ((n : ℝ) / a) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast (by omega : 0 < n)); rw [Real.log_div hn_pos.ne' ha_pos.ne']
    have hloga : Real.log a ≤ 2 * l := by
      have := Real.log_le_log ha_pos ha_le_L2; rw [Real.log_pow] at this
      simpa only [Nat.cast_ofNat] using this
    dsimp only [a]; nlinarith only [hH_pos, hloga, hl_pos]
  have hgb : 2 * H * Real.log ((n : ℝ) / b) < b := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast (by omega : 0 < n)); rw [Real.log_div hn_pos.ne' hb_pos.ne']
    have hb_gt1 : 1 < b := (by dsimp only [b]; nlinarith only [hH_lo, hL100]); have hlogb : 0 < Real.log b := Real.log_pos hb_gt1; dsimp only [b]; nlinarith only [hH_pos, hlogb]
  exact saddleS0_unique_bracket hH_pos hn2 ha_pos hga hb_pos hgb

/-- `s_0(A', n) / (log n)^2 → 1 / 2` for every bounded sequence `A'`. -/
theorem win52S0Seq_div_sq_log_tendsto {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    Tendsto (fun n : ℕ => win52S0Seq A' n / (Real.log (n : ℝ)) ^ 2) atTop (nhds (1 / 2 : ℝ)) := by
  have hH := win52HSeq_div_log_tendsto hA'; have hll := tendsto_loglog_div_log_win52
  have hlo : Tendsto (fun n : ℕ =>
      2 * (win52HSeq A' n / Real.log (n : ℝ))
        * (1 - 3 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))) atTop (nhds (1 / 2 : ℝ)) := by
    have h1 := (hH.const_mul 2).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hll.const_mul 3)); norm_num at h1; exact h1
  have hhi : Tendsto (fun n : ℕ => 2 * (win52HSeq A' n / Real.log (n : ℝ))) atTop (nhds (1 / 2 : ℝ)) := by have h1 := hH.const_mul 2; norm_num at h1; exact h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [win52S0Seq_bracket hA', tendsto_log_nat_atTop.eventually_gt_atTop 1] with n hbr hL
    have hL_pos : 0 < Real.log (n : ℝ) := by linarith
    have hrew : 2 * (win52HSeq A' n / Real.log (n : ℝ)) * (1 - 3 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
        = (2 * win52HSeq A' n * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))))
            / (Real.log (n : ℝ)) ^ 2 := by
      field_simp [hL_pos.ne']
    rw [hrew]; exact div_le_div_of_nonneg_right hbr.1.le (sq_nonneg _)
  · filter_upwards [win52S0Seq_bracket hA', tendsto_log_nat_atTop.eventually_gt_atTop 1] with n hbr hL
    have hL_pos : 0 < Real.log (n : ℝ) := by linarith
    have hrew : 2 * (win52HSeq A' n / Real.log (n : ℝ)) = (2 * win52HSeq A' n * Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2 := by field_simp [hL_pos.ne']
    rw [hrew]; exact div_le_div_of_nonneg_right hbr.2.le (sq_nonneg _)

/-- `D(A', n) / (log n)^3 → 1 / 2` for every bounded sequence `A'`. -/
theorem win52DSeq_div_cube_log_tendsto {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    Tendsto (fun n : ℕ => win52DSeq A' n / (Real.log (n : ℝ)) ^ 3) atTop (nhds (1 / 2 : ℝ)) := by
  have hQ := win52QSeq_mul_log_tendsto hA'; have hS := win52S0Seq_div_sq_log_tendsto hA'
  have hcomb : Tendsto (fun n : ℕ =>
      (win52QSeq A' n * Real.log (n : ℝ)) * (win52S0Seq A' n / (Real.log (n : ℝ)) ^ 2) ^ 2 / 2)
      atTop (nhds (1 / 2 : ℝ)) := by
    have h1 := (hQ.mul (hS.pow 2)).div_const (2 : ℝ); norm_num at h1; exact h1
  refine hcomb.congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 1] with n hL
  have hL_ne : Real.log (n : ℝ) ≠ 0 := (by linarith); unfold win52DSeq; field_simp [hL_ne]

/-! #### Exact Location of `α_+`, `b - s_0`, `μ_b`, `T_b`, and `T_a` (Bounded `A'_n`) -/

private lemma win52QSeq_mul_HSeq {A' : ℕ → ℝ} {n : ℕ} (hq : 0 < win52QSeq A' n) :
    win52QSeq A' n * win52HSeq A' n = 1 := by
  unfold win52HSeq; exact mul_one_div_cancel hq.ne'

private lemma win52QSeq_eq_inv_HSeq (A' : ℕ → ℝ) (n : ℕ) :
    win52QSeq A' n = 1 / win52HSeq A' n := by
  unfold win52HSeq; rw [one_div_one_div]

private lemma exp_le_one_add_two_mul {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 4) :
    Real.exp δ ≤ 1 + 2 * δ := by
  have h3 := Real.add_one_le_exp (-δ)
  have h5 : (1 - δ) * Real.exp δ ≤ 1 := by have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos δ).le; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this; linarith
  have h6 : 1 ≤ (1 - δ) * (1 + 2 * δ) := (by nlinarith); nlinarith

private lemma log_ge_four_of_ge_100 {L : ℝ} (hL : 100 ≤ L) : (4 : ℝ) ≤ Real.log L := by
  have he4 : Real.exp 4 < 100 := by
    have he1 : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num); rw [← Real.exp_natCast_mul] at hpow; norm_num at hpow; linarith
  have := Real.log_le_log (Real.exp_pos 4) (le_trans he4.le hL); rwa [Real.log_exp] at this

private lemma tendsto_log_pow_div_nat_zero_win52 (k : ℕ) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ k / (n : ℝ)) atTop (nhds 0) := by
  have h := tendsto_log_pow_div_rpow_zero k (α := (1 : ℝ)) zero_lt_one
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  simp [Real.rpow_one]

/-- Exact characterization of `win52AlphaPlusSeq A' n` for large `n`. -/
lemma win52AlphaPlusSeq_spec {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      win52AlphaPlusSeq A' n ≤ n ∧
      1 / Real.log (Real.log (n : ℝ)) ≤ win52MuASeq A' n ∧
      (∀ j : ℕ, win52AlphaPlusSeq A' n < j → win52MuSeq A' n j < 1 / Real.log (Real.log (n : ℝ))) := by
  filter_upwards [win52_pqH_eventually hA'] with n hbase
  have hl_ge4 : (4 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := log_ge_four_of_ge_100 hbase.2.1
  have hl_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  let S : Finset ℕ := (Finset.range (n + 1)).filter
    (fun j => 1 / Real.log (Real.log (n : ℝ)) ≤ win52MuSeq A' n j)
  have h0_mem : (0 : ℕ) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
    unfold win52MuSeq
    simp only [Nat.choose_zero_right, Nat.cast_one, show Nat.choose 0 2 = 0 by decide, pow_zero, mul_one]
    exact div_le_one_of_le₀ (show (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) by linarith only [hl_ge4]) hl_pos.le
  obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup S ⟨0, h0_mem⟩ id; have hm_filt := Finset.mem_filter.mp hm_mem
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_filt.1); have ha_eq : win52AlphaPlusSeq A' n = m := hm_eq
  refine ⟨ha_eq ▸ hm_le, ?_, ?_⟩
  · unfold win52MuASeq; rw [ha_eq]; exact hm_filt.2
  · intro j hj
    by_cases hjn : j ≤ n
    · by_contra hge; push Not at hge
      have hj_le : j ≤ win52AlphaPlusSeq A' n := Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjn), hge⟩); omega
    · unfold win52MuSeq
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]; exact one_div_pos.mpr hl_pos

/-- Exact logarithm formula `log (win52MuSeq A' n j) = log C(n, j) - q * j * (j - 1) / 2`. -/
lemma log_win52MuSeq {A' : ℕ → ℝ} {n j : ℕ} (hjn : j ≤ n) (hp : win52PSeq A' n < 1) :
    Real.log (win52MuSeq A' n j)
      = Real.log (n.choose j : ℝ) - win52QSeq A' n * ((j : ℝ) * ((j : ℝ) - 1) / 2) := by
  have h1p : 0 < 1 - win52PSeq A' n := by linarith
  have hch_pos : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn); unfold win52MuSeq win52QSeq; rw [Real.log_mul hch_pos.ne' (pow_pos h1p _).ne', Real.log_pow, choose_two_cast]; ring

/-- Coarse location `L^2 / 5 ≤ α_+ ≤ L^2` (and `2 ≤ α_+`, `α_+ + 1 < n`) for bounded `A'`. -/
lemma win52AlphaPlusSeq_coarse_bounds {A' : ℕ → ℝ}
    (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ 2 / 5 ≤ (win52AlphaPlusSeq A' n : ℝ) ∧
      (win52AlphaPlusSeq A' n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 ∧
      2 ≤ win52AlphaPlusSeq A' n ∧
      win52AlphaPlusSeq A' n + 1 < n := by
  have hQ := win52QSeq_mul_log_tendsto hA'; have hll0 := tendsto_loglog_div_log_win52; have hL4n := tendsto_log_pow_div_nat_zero_win52 4
  filter_upwards [win52_pqH_eventually hA', win52AlphaPlusSeq_spec hA', hQ.eventually (Ioo_mem_nhds (by norm_num : (3.5 : ℝ) < 4) (by norm_num : (4 : ℝ) < 4.5)),
    hll0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20)),
    hL4n.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))] with n hbase hspec hQ_ioo hll hL4
  rcases hbase with ⟨hn2, hL100, _, hp_lt, hq_pos, _, _, _⟩; let L := Real.log (n : ℝ); let l := Real.log L; let q := win52QSeq A' n
  have hL_pos : 0 < L := (by linarith); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); have hl_ge4 : (4 : ℝ) ≤ l := log_ge_four_of_ge_100 hL100
  have hl_lt : l < L / 20 := (by have := (div_lt_iff₀ hL_pos).mp hll; linarith); have hL2_ge : (10000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL100]
  have hL4_ge : 10000 * L ^ 2 ≤ L ^ 4 := (by nlinarith only [hL2_ge, sq_nonneg L]); have hL4_lt_n : 100 * L ^ 4 < (n : ℝ) := by have := (div_lt_iff₀ hn_pos).mp hL4; linarith
  have hL2_lt_halfn : 2 * L ^ 2 < (n : ℝ) := by nlinarith only [hL4_lt_n, hL4_ge, hL2_ge]
  have hq_lo : 3.5 / L < q := (div_lt_iff₀ hL_pos).mpr hQ_ioo.1; have hq_hi : q < 4.5 / L := (lt_div_iff₀ hL_pos).mpr hQ_ioo.2
  -- Lower bound via `j₀ = ⌊L^2 / 4⌋`:
  let j₀ : ℕ := Nat.floor (L ^ 2 / 4); have hj₀_le : (j₀ : ℝ) ≤ L ^ 2 / 4 := Nat.floor_le (by positivity); have hj₀_gt : L ^ 2 / 4 - 1 < (j₀ : ℝ) := Nat.sub_one_lt_floor _
  have hj₀_ge_L25 : L ^ 2 / 5 ≤ (j₀ : ℝ) := (by nlinarith); have hj₀_ge1 : 1 ≤ j₀ := by exact_mod_cast (show (1 : ℝ) ≤ (j₀ : ℝ) by nlinarith)
  have hj₀_lt_n : j₀ < n := by exact_mod_cast (show (j₀ : ℝ) < (n : ℝ) by nlinarith)
  have hmu_j₀_ge : 1 / l ≤ win52MuSeq A' n j₀ := by
    have hlog_eq := log_win52MuSeq (A' := A') hj₀_lt_n.le (by linarith); have hrob := le_log_choose_robbins hj₀_ge1 hj₀_lt_n
    have hnj_ge : (n : ℝ) / 2 ≤ ((n - j₀ : ℕ) : ℝ) := by rw [Nat.cast_sub hj₀_lt_n.le]; nlinarith
    have hlog_nj : L - Real.log 2 ≤ Real.log ((n - j₀ : ℕ) : ℝ) := by have h := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) / 2) hnj_ge; rwa [Real.log_div hn_pos.ne' (by norm_num)] at h
    have hlog_j₀ : Real.log (j₀ : ℝ) ≤ 2 * l := by
      have h := Real.log_le_log (Nat.cast_pos.mpr (by omega)) (show (j₀ : ℝ) ≤ L ^ 2 by nlinarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hlog_2pi : Real.log (2 * Real.pi * (j₀ : ℝ)) ≤ 3 * l := by
      have hpi : Real.pi < 4 := (by linarith [Real.pi_lt_d4]); have h := Real.log_le_log (by positivity) (show 2 * Real.pi * (j₀ : ℝ) ≤ L ^ 3 by nlinarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hq_term : q * ((j₀ : ℝ) - 1) / 2 ≤ (4.5 / 8) * L := by
      have h1 : q * ((j₀ : ℝ) - 1) ≤ (4.5 / L) * (L ^ 2 / 4) := mul_le_mul hq_hi.le (by linarith) (by exact_mod_cast (by omega : 0 ≤ (j₀ : ℤ) - 1)) (by positivity)
      have h2 : (4.5 / L) * (L ^ 2 / 4) / 2 = (4.5 / 8) * L := (by field_simp [hL_pos.ne']; ring); linarith
    have h12 : 1 / (12 * (j₀ : ℝ)) ≤ 1 := by
      have hj1 : (1 : ℝ) ≤ (j₀ : ℝ) := (by exact_mod_cast hj₀_ge1); rw [div_le_one (by positivity)]; linarith only [hj1]
    have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlog_mu_pos : 0 ≤ Real.log (win52MuSeq A' n j₀) := by
      have hbr : L / 4 ≤ Real.log ((n - j₀ : ℕ) : ℝ) - Real.log (j₀ : ℝ) + 1 - q * ((j₀ : ℝ) - 1) / 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hbr (show (0 : ℝ) ≤ (j₀ : ℝ) by positivity)
      have hbig : 3 * l / 2 + 1 ≤ (j₀ : ℝ) * (L / 4) := by nlinarith
      have hrew : (j₀ : ℝ) * (Real.log ((n - j₀ : ℕ) : ℝ) - Real.log (j₀ : ℝ) + 1) - q * ((j₀ : ℝ) * ((j₀ : ℝ) - 1) / 2)
          = (j₀ : ℝ) * (Real.log ((n - j₀ : ℕ) : ℝ) - Real.log (j₀ : ℝ) + 1 - q * ((j₀ : ℝ) - 1) / 2) := by ring
      linarith
    have hpos : 0 < win52MuSeq A' n j₀ := by unfold win52MuSeq; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj₀_lt_n.le)) (pow_pos (by linarith) _)
    have hge1 : 1 ≤ win52MuSeq A' n j₀ := by have := Real.exp_le_exp.mpr hlog_mu_pos; rwa [Real.exp_zero, Real.exp_log hpos] at this
    exact le_trans (div_le_one_of_le₀ (by linarith) (by linarith)) hge1
  have hj₀_le_a : j₀ ≤ win52AlphaPlusSeq A' n := by by_contra hlt; push Not at hlt; linarith [hspec.2.2 j₀ hlt]
  have ha_ge_L25 : L ^ 2 / 5 ≤ (win52AlphaPlusSeq A' n : ℝ) := le_trans hj₀_ge_L25 (Nat.cast_le.mpr hj₀_le_a)
  -- Upper bound `α_+ ≤ L^2`:
  have ha_le_L2 : (win52AlphaPlusSeq A' n : ℝ) ≤ L ^ 2 := by
    by_contra hgt; push Not at hgt
    let a := win52AlphaPlusSeq A' n
    have ha_ge1 : 1 ≤ a := by exact_mod_cast (show (1 : ℝ) ≤ (a : ℝ) by nlinarith only [hgt, hL100])
    have hlog_eq := log_win52MuSeq (A' := A') hspec.1 (by linarith only [hp_lt]); have hst := log_choose_le_stirling ha_ge1 hspec.1
    have hq_term : (3.5 / 2) * L - 1 ≤ q * ((a : ℝ) - 1) / 2 := by
      have h1 : (3.5 / L) * (L ^ 2 - 1) ≤ q * ((a : ℝ) - 1) := mul_le_mul hq_lo.le (by linarith only [hgt]) (by nlinarith only [hL100]) hq_pos.le
      have h2 : (3.5 / L) * (L ^ 2 - 1) / 2 = (3.5 / 2) * L - 3.5 / (2 * L) := by field_simp [hL_pos.ne']
      have h3 : 3.5 / (2 * L) ≤ 1 := (by rw [div_le_one (by positivity)]; linarith only [hL100]); linarith only [h1, h2, h3]
    have hlog_a_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha_ge1)
    have hlog_2pi_nn : 0 ≤ Real.log (2 * Real.pi * (a : ℝ)) := by
      apply Real.log_nonneg
      have hpi : (3 : ℝ) < Real.pi := (by linarith [Real.pi_gt_d2]); have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge1
      nlinarith only [hpi, ha1]
    have hbr : L - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2 ≤ -(1 / 2) * L := by linarith
    have hlog_mu_le : Real.log (win52MuASeq A' n) ≤ -L ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hbr (show (0 : ℝ) ≤ (a : ℝ) by positivity)
      have hbig : (a : ℝ) * (-(1 / 2) * L) ≤ -L ^ 2 := by nlinarith only [hgt, hL100]
      have hrew : (a : ℝ) * (L - Real.log (a : ℝ) + 1) - q * ((a : ℝ) * ((a : ℝ) - 1) / 2) = (a : ℝ) * (L - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2) := by ring
      unfold win52MuASeq; linarith only [hlog_eq, hst, hlog_2pi_nn, hmul, hbig, hrew]
    have hlog_inv : -Real.log l ≤ Real.log (win52MuASeq A' n) := by have h := Real.log_le_log (one_div_pos.mpr (by linarith only [hl_ge4])) hspec.2.1; rwa [Real.log_div one_ne_zero (by linarith only [hl_ge4]), Real.log_one, zero_sub] at h
    have hlogl_lt : Real.log l ≤ l := le_trans (Real.log_le_sub_one_of_pos (by linarith only [hl_ge4])) (by linarith only [hl_ge4]); nlinarith only [hlog_mu_le, hlog_inv, hlogl_lt, hl_lt, hL100]
  refine ⟨ha_ge_L25, ha_le_L2, ?_, ?_⟩
  · exact_mod_cast (show (2 : ℝ) ≤ (win52AlphaPlusSeq A' n : ℝ) by nlinarith only [ha_ge_L25, hL100])
  · exact_mod_cast (show ((win52AlphaPlusSeq A' n + 1 : ℕ) : ℝ) < (n : ℝ) by push_cast; nlinarith only [ha_le_L2, hL2_lt_halfn, hL100])

/-- Two-sided Stirling/Robbins estimate on `log μ_j(n)` for `j ∈ [L^2 / 5, L^2 + 1]`. -/
lemma win52_log_mu_two_sided {A' : ℕ → ℝ} {n j : ℕ}
    (hL100 : 100 ≤ Real.log (n : ℝ)) (h4L4 : 4 * (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ))
    (hp_lt : win52PSeq A' n < 1 / 2)
    (hj_lo : (Real.log (n : ℝ)) ^ 2 / 5 ≤ (j : ℝ))
    (hj_hi : (j : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 + 1) :
    |Real.log (win52MuSeq A' n j) - (j : ℝ) * (Real.log ((n : ℝ) / (j : ℝ)) + 1 - win52QSeq A' n * ((j : ℝ) - 1) / 2)|
      ≤ 3 * Real.log (Real.log (n : ℝ)) := by
  set L := Real.log (n : ℝ); set l := Real.log L; set q := win52QSeq A' n
  have hL_pos : 0 < L := (by linarith only [hL100]); have hL2_ge : (10000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL100]
  have hL4_ge : 10000 * L ^ 2 ≤ L ^ 4 := (by nlinarith only [hL2_ge, sq_nonneg L]); have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith only [h4L4, hL4_ge, hL2_ge]
  have hj_pos : (0 : ℝ) < (j : ℝ) := (by nlinarith only [hj_lo, hL2_ge]); have hj_ge1 : 1 ≤ j := by exact_mod_cast (show (1 : ℝ) ≤ (j : ℝ) by nlinarith only [hj_lo, hL2_ge])
  have h2j_le_n : 2 * (j : ℝ) ≤ (n : ℝ) := by nlinarith only [hj_hi, h4L4, hL4_ge, hL2_ge]
  have hj_lt_n : j < n := by exact_mod_cast (show (j : ℝ) < (n : ℝ) by linarith only [h2j_le_n, hj_pos])
  have hl_ge4 : (4 : ℝ) ≤ l := log_ge_four_of_ge_100 hL100; have hlog_eq := log_win52MuSeq (A' := A') hj_lt_n.le (by linarith only [hp_lt]); rw [Real.log_div hn_pos.ne' hj_pos.ne', abs_le]
  have halg : (j : ℝ) * (L - Real.log (j : ℝ) + 1) - q * ((j : ℝ) * ((j : ℝ) - 1) / 2) = (j : ℝ) * (L - Real.log (j : ℝ) + 1 - q * ((j : ℝ) - 1) / 2) := by ring
  constructor
  · have hrob := le_log_choose_robbins hj_ge1 hj_lt_n
    have hjn_le : (j : ℝ) / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith only [h2j_le_n]); have hquad := le_log_one_sub_quad (x := (j : ℝ) / (n : ℝ)) (by positivity) hjn_le
    have hsub_eq : 1 - (j : ℝ) / (n : ℝ) = ((n - j : ℕ) : ℝ) / (n : ℝ) := by rw [Nat.cast_sub hj_lt_n.le]; field_simp [hn_pos.ne']
    rw [hsub_eq, Real.log_div (Nat.cast_pos.mpr (by omega)).ne' hn_pos.ne'] at hquad
    have hdiff_log : L - Real.log ((n - j : ℕ) : ℝ) ≤ 2 * (j : ℝ) / (n : ℝ) := by
      have hsq : ((j : ℝ) / (n : ℝ)) ^ 2 ≤ (j : ℝ) / (n : ℝ) := by nlinarith only [hjn_le, show (0 : ℝ) ≤ (j : ℝ) / (n : ℝ) by positivity]
      have h2eq : (j : ℝ) / (n : ℝ) + (j : ℝ) / (n : ℝ) = 2 * (j : ℝ) / (n : ℝ) := (by ring); linarith only [hquad, hsq, h2eq]
    have hj_diff : (j : ℝ) * (L - Real.log ((n - j : ℕ) : ℝ)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hdiff_log hj_pos.le
      have h2 : (j : ℝ) * (2 * (j : ℝ) / (n : ℝ)) = 2 * (j : ℝ) ^ 2 / (n : ℝ) := by ring
      have h3 : 2 * (j : ℝ) ^ 2 ≤ (n : ℝ) := by
        have hj2 : (j : ℝ) ^ 2 ≤ (L ^ 2 + 1) ^ 2 := pow_le_pow_left₀ hj_pos.le hj_hi 2
        have hsq : (L ^ 2 + 1) ^ 2 ≤ 2 * L ^ 4 := (by nlinarith only [hL2_ge, hL4_ge]); linarith only [hj2, hsq, h4L4]
      have h4 : 2 * (j : ℝ) ^ 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr h3; linarith only [h1, h2, h4]
    have hlog_2pi : Real.log (2 * Real.pi * (j : ℝ)) / 2 ≤ 2 * l := by
      have hpi : Real.pi < 4 := (by linarith [Real.pi_lt_d4]); have h2pi_le : 2 * Real.pi * (j : ℝ) ≤ L ^ 4 := by nlinarith only [hpi, hj_hi, hL2_ge, hL4_ge]
      have h := Real.log_le_log (by positivity) h2pi_le; rw [Real.log_pow, Nat.cast_ofNat] at h; linarith only [h]
    have h12 : 1 / (12 * (j : ℝ)) ≤ 1 := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := (by exact_mod_cast hj_ge1); rw [div_le_one (by positivity)]; linarith only [hj1]
    have hrew : (j : ℝ) * (Real.log ((n - j : ℕ) : ℝ) - Real.log (j : ℝ) + 1) = (j : ℝ) * (L - Real.log (j : ℝ) + 1) - (j : ℝ) * (L - Real.log ((n - j : ℕ) : ℝ)) := by ring
    linarith only [hlog_eq, hrob, hj_diff, hlog_2pi, h12, hrew, halg, hl_ge4]
  · have hst := log_choose_le_stirling hj_ge1 hj_lt_n.le
    have hlog_2pi_nn : 0 ≤ Real.log (2 * Real.pi * (j : ℝ)) := by
      apply Real.log_nonneg
      have hpi : (3 : ℝ) < Real.pi := (by linarith [Real.pi_gt_d2]); have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge1
      nlinarith only [hpi, hj1]
    linarith only [hlog_eq, hst, hlog_2pi_nn, halg, hl_ge4]

/-- Helper: rewriting `2 * H * (log(n/x) + 1 ± err) - s0` via `s0 = 2 * H * log(n/s0)`. -/
private lemma twoH_log_sub_s0 {H s0 x nR err : ℝ} (hn : 0 < nR) (hx : 0 < x) (hs0 : 0 < s0)
    (hs0_eq : s0 = 2 * H * Real.log (nR / s0)) :
    2 * H * (Real.log (nR / x) + 1 + err) - s0
      = 2 * H - 2 * H * Real.log (x / s0) + 2 * H * err := by
  have hlog : Real.log (nR / x) - Real.log (nR / s0) = -Real.log (x / s0) := by rw [Real.log_div hn.ne' hx.ne', Real.log_div hn.ne' hs0.ne', Real.log_div hx.ne' hs0.ne']; ring
  calc 2 * H * (Real.log (nR / x) + 1 + err) - s0 = 2 * H * (Real.log (nR / x) + 1 + err) - 2 * H * Real.log (nR / s0) := by rw [← hs0_eq]
    _ = 2 * H + 2 * H * (Real.log (nR / x) - Real.log (nR / s0)) + 2 * H * err := by ring
    _ = 2 * H - 2 * H * Real.log (x / s0) + 2 * H * err := by rw [hlog]; ring

/-- Core algebraic inequalities for `b - s_0` and `a - s_0` (helper for `win52BSeq_sub_s0_bounds`). -/
private lemma win52BSeq_sub_s0_core {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      0 < win52S0Seq A' n ∧ win52S0Seq A' n ≤ (win52AlphaPlusSeq A' n : ℝ) ∧
      (win52BSeq A' n : ℝ) - win52S0Seq A' n
        ≤ 2 * win52HSeq A' n - 2 * win52HSeq A' n * Real.log ((win52AlphaPlusSeq A' n : ℝ) / win52S0Seq A' n) + 8 * win52HSeq A' n * Real.log (Real.log (n : ℝ)) / (win52AlphaPlusSeq A' n : ℝ) ∧
      2 * win52HSeq A' n - 2 * win52HSeq A' n * Real.log (((win52AlphaPlusSeq A' n : ℝ) + 1) / win52S0Seq A' n) - 6 * win52HSeq A' n * Real.log (Real.log (n : ℝ)) / ((win52AlphaPlusSeq A' n : ℝ) + 1)
        ≤ (win52AlphaPlusSeq A' n : ℝ) - win52S0Seq A' n ∧
      (∀ C : ℝ, 0 ≤ C → win52MuASeq A' n ≤ (Real.log (n : ℝ)) ^ C → 2 * win52HSeq A' n - 2 * win52HSeq A' n * Real.log ((win52AlphaPlusSeq A' n : ℝ) / win52S0Seq A' n)
            - 2 * win52HSeq A' n * (C + 3) * Real.log (Real.log (n : ℝ)) / (win52AlphaPlusSeq A' n : ℝ)
          ≤ (win52BSeq A' n : ℝ) - win52S0Seq A' n) := by
  have hS0_div := win52S0Seq_div_sq_log_tendsto hA'; have hll0 := tendsto_loglog_div_log_win52; have hL4n := tendsto_log_pow_div_nat_zero_win52 4
  filter_upwards [win52_pqH_eventually hA', win52AlphaPlusSeq_spec hA', win52AlphaPlusSeq_coarse_bounds hA', hS0_div.eventually (Ioo_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2 / 3)),
    hll0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
    hL4n.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))] with n hbase hspec hcoarse hS0_ioo hll hL4
  rcases hbase with ⟨hn2, hL100, _, hp_lt, hq_pos, hH_pos, hH_lo, hH_hi⟩
  rcases hcoarse with ⟨ha_lo, ha_hi, ha_ge2, ha1_lt_n⟩; set L := Real.log (n : ℝ); set l := Real.log L; set H := win52HSeq A' n; set s0 := win52S0Seq A' n; set a := win52AlphaPlusSeq A' n
  have hL_pos : 0 < L := (by linarith only [hL100]); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); have hl_ge4 : (4 : ℝ) ≤ l := log_ge_four_of_ge_100 hL100
  have h4L4 : 4 * L ^ 4 ≤ (n : ℝ) := by have := (div_lt_iff₀ hn_pos).mp hL4; linarith only [this, hn_pos]
  obtain ⟨hs0_pos, hs0_eq⟩ := saddleS0_spec hH_pos hn2; have hs0_pos' : 0 < s0 := hs0_pos; have hs0_eq' : s0 = 2 * H * Real.log ((n : ℝ) / s0) := hs0_eq
  have hs0_lo : L ^ 2 / 3 < s0 := (by have := (lt_div_iff₀ (sq_pos_of_pos hL_pos)).mp hS0_ioo.1; linarith only [this]); have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_cast : (win52BSeq A' n : ℝ) = (a : ℝ) - 1 := by unfold win52BSeq; rw [Nat.cast_sub (by omega : 1 ≤ a)]; simp
  have hQH : win52QSeq A' n * H = 1 := win52QSeq_mul_HSeq hq_pos; have h2s_a := win52_log_mu_two_sided (A' := A') (n := n) (j := a) hL100 h4L4 hp_lt ha_lo (by linarith only [ha_hi])
  have h2s_a1 := win52_log_mu_two_sided (A' := A') (n := n) (j := a + 1) hL100 h4L4 hp_lt
    (by push_cast; linarith only [ha_lo]) (by push_cast; linarith only [ha_hi])
  have hub_b : (win52BSeq A' n : ℝ) - s0 ≤ 2 * H - 2 * H * Real.log ((a : ℝ) / s0) + 8 * H * l / (a : ℝ) := by
    have hlog_ge : -l ≤ Real.log (win52MuASeq A' n) := by
      have h := Real.log_le_log (one_div_pos.mpr (by linarith only [hl_ge4])) hspec.2.1; rw [Real.log_div one_ne_zero (by linarith only [hl_ge4]), Real.log_one, zero_sub] at h
      have hll' : Real.log l ≤ l := le_trans (Real.log_le_sub_one_of_pos (by linarith only [hl_ge4])) (by linarith only [hl_ge4]); linarith only [h, hll']
    have h1 : -(4 * l) ≤ (a : ℝ) * (Real.log ((n : ℝ) / (a : ℝ)) + 1 - win52QSeq A' n * ((a : ℝ) - 1) / 2) := by unfold win52MuASeq at hlog_ge; linarith only [hlog_ge, (abs_le.mp h2s_a).2]
    have h2 : win52QSeq A' n * ((a : ℝ) - 1) / 2 ≤ Real.log ((n : ℝ) / (a : ℝ)) + 1 + 4 * l / (a : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right h1 ha_pos.le
      rw [mul_div_cancel_left₀ _ ha_pos.ne'] at hdiv; linarith only [hdiv, show -(4 * l) / (a : ℝ) = -(4 * l / (a : ℝ)) by ring]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * H by positivity)
    have hlhs : 2 * H * (win52QSeq A' n * ((a : ℝ) - 1) / 2) = (a : ℝ) - 1 := by linear_combination ((a : ℝ) - 1) * hQH
    have hsub := twoH_log_sub_s0 hn_pos ha_pos hs0_pos' hs0_eq' (err := 4 * l / (a : ℝ))
    rw [hb_cast]; linarith only [h3, hlhs, hsub, show 2 * H * (4 * l / (a : ℝ)) = 8 * H * l / (a : ℝ) by ring]
  have hlb_a : 2 * H - 2 * H * Real.log (((a : ℝ) + 1) / s0) - 6 * H * l / ((a : ℝ) + 1) ≤ (a : ℝ) - s0 := by
    have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos a)
    have hmu_a1_lt1 : win52MuSeq A' n (a + 1) < 1 := lt_of_lt_of_le (hspec.2.2 (a + 1) (Nat.lt_succ_self a)) (div_le_one_of_le₀ (by linarith only [hl_ge4]) (by linarith only [hl_ge4]))
    have hmu_a1_pos : 0 < win52MuSeq A' n (a + 1) := by unfold win52MuSeq; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos (by linarith only [hp_lt]) _)
    have hlog_neg : Real.log (win52MuSeq A' n (a + 1)) < 0 := Real.log_neg hmu_a1_pos hmu_a1_lt1
    have h1 : ((a + 1 : ℕ) : ℝ) * (Real.log ((n : ℝ) / ((a + 1 : ℕ) : ℝ)) + 1 - win52QSeq A' n * (((a + 1 : ℕ) : ℝ) - 1) / 2) ≤ 3 * l := by linarith only [hlog_neg, (abs_le.mp h2s_a1).1]
    have h2 : Real.log ((n : ℝ) / ((a : ℝ) + 1)) + 1 + (-(3 * l / ((a : ℝ) + 1))) ≤ win52QSeq A' n * (a : ℝ) / 2 := by have hdiv := div_le_div_of_nonneg_right h1 ha1_pos.le; rw [mul_div_cancel_left₀ _ ha1_pos.ne'] at hdiv; push_cast at hdiv; linarith only [hdiv]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * H by positivity)
    have hrhs : 2 * H * (win52QSeq A' n * (a : ℝ) / 2) = (a : ℝ) := by linear_combination (a : ℝ) * hQH
    have hsub := twoH_log_sub_s0 hn_pos (show 0 < (a : ℝ) + 1 by positivity) hs0_pos' hs0_eq' (err := -(3 * l / ((a : ℝ) + 1)))
    linarith only [h3, hrhs, hsub, show 2 * H * -(3 * l / ((a : ℝ) + 1)) = -(6 * H * l / ((a : ℝ) + 1)) by ring]
  have hs0_le_a : s0 ≤ (a : ℝ) := by
    by_contra hlt; push Not at hlt
    have hlog_le : Real.log (((a : ℝ) + 1) / s0) ≤ 1 / s0 := by
      rw [show ((a : ℝ) + 1) / s0 = 1 + ((a : ℝ) + 1 - s0) / s0 by field_simp [hs0_pos'.ne']; ring]
      have h1 := log_one_add_le (x := ((a : ℝ) + 1 - s0) / s0) (by
        rw [lt_div_iff₀ hs0_pos']; linarith only [ha_pos, hs0_pos'])
      exact le_trans h1 (div_le_div_of_nonneg_right (by linarith only [hlt]) hs0_pos'.le)
    have hterm1 : 2 * H * Real.log (((a : ℝ) + 1) / s0) ≤ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 2 * H by positivity)
      have h2 : 2 * H * (1 / s0) ≤ 2 := (by rw [mul_one_div, div_le_iff₀ hs0_pos']; nlinarith only [hH_hi, hs0_lo, hL100]); linarith only [h1, h2]
    have hterm2 : 6 * H * l / ((a : ℝ) + 1) ≤ 1 := by
      have hl_lt : l < L / 100 := by have := (div_lt_iff₀ hL_pos).mp hll; linarith only [this]
      rw [div_le_one (by positivity)]; nlinarith only [hH_hi, hH_pos, hl_lt, hl_ge4, ha_lo, hL100]
    linarith only [hlb_a, hterm1, hterm2, hH_lo, hL100, hlt]
  have hcond : ∀ C : ℝ, 0 ≤ C → win52MuASeq A' n ≤ L ^ C →
      2 * H - 2 * H * Real.log ((a : ℝ) / s0) - 2 * H * (C + 3) * l / (a : ℝ) ≤ (win52BSeq A' n : ℝ) - s0 := by
    intro C hC hmu_le; have hmu_pos : 0 < win52MuASeq A' n := lt_of_lt_of_le (one_div_pos.mpr (by linarith only [hl_ge4])) hspec.2.1
    have hlog_le : Real.log (win52MuASeq A' n) ≤ C * l := by have h := Real.log_le_log hmu_pos hmu_le; rwa [Real.log_rpow hL_pos] at h
    have h1 : (a : ℝ) * (Real.log ((n : ℝ) / (a : ℝ)) + 1 - win52QSeq A' n * ((a : ℝ) - 1) / 2) ≤ (C + 3) * l := by unfold win52MuASeq at hlog_le; linarith only [hlog_le, (abs_le.mp h2s_a).1]
    have h2 : Real.log ((n : ℝ) / (a : ℝ)) + 1 + (-((C + 3) * l / (a : ℝ))) ≤ win52QSeq A' n * ((a : ℝ) - 1) / 2 := by have hdiv := div_le_div_of_nonneg_right h1 ha_pos.le; rw [mul_div_cancel_left₀ _ ha_pos.ne'] at hdiv; linarith only [hdiv]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * H by positivity)
    have hrhs : 2 * H * (win52QSeq A' n * ((a : ℝ) - 1) / 2) = (a : ℝ) - 1 := by linear_combination ((a : ℝ) - 1) * hQH
    have hsub := twoH_log_sub_s0 hn_pos ha_pos hs0_pos' hs0_eq' (err := -((C + 3) * l / (a : ℝ)))
    rw [hb_cast]; linarith only [h3, hrhs, hsub, show 2 * H * -((C + 3) * l / (a : ℝ)) = -(2 * H * (C + 3) * l / (a : ℝ)) by ring]
  exact ⟨hs0_pos', hs0_le_a, hub_b, hlb_a, hcond⟩

/-- **Sharp Universal & Conditional Location of `b - s_0` (Bounded `A'_n`):**
1. Universally across ALL `n`: for every `ε > 0`, eventually
   `2 * H - 3 / 2 - ε ≤ b - s_0 ≤ 2 * H - 1 / 2 + ε`.
2. Conditionally whenever `μ_a ≤ L^C` (`C ≥ 0`): for every `ε > 0`, eventually
   `μ_a ≤ L^C → |(b : ℝ) - s_0 - (2 * H - 1 / 2)| ≤ ε`. -/
theorem win52BSeq_sub_s0_bounds {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 2 * win52HSeq A' n - 3 / 2 - ε ≤ (win52BSeq A' n : ℝ) - win52S0Seq A' n ∧ (win52BSeq A' n : ℝ) - win52S0Seq A' n ≤ 2 * win52HSeq A' n - 1 / 2 + ε) ∧
    (∀ C : ℝ, 0 ≤ C → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, win52MuASeq A' n ≤ (Real.log (n : ℝ)) ^ C →
        |(win52BSeq A' n : ℝ) - win52S0Seq A' n - (2 * win52HSeq A' n - 1 / 2)| ≤ ε) := by
  have hH_div := win52HSeq_div_log_tendsto hA'; have hS0_div := win52S0Seq_div_sq_log_tendsto hA'; have hll0 := tendsto_loglog_div_log_win52; have hL_top := tendsto_log_nat_atTop
  have hcore := win52BSeq_sub_s0_core hA'
  have ha_sub_s0_rough : ∀ᶠ n : ℕ in atTop,
      2 * win52HSeq A' n - 4 ≤ (win52AlphaPlusSeq A' n : ℝ) - win52S0Seq A' n ∧
      (win52AlphaPlusSeq A' n : ℝ) - win52S0Seq A' n ≤ 2 * win52HSeq A' n + 2 := by
    filter_upwards [hcore, win52_pqH_eventually hA', win52AlphaPlusSeq_coarse_bounds hA', hS0_div.eventually (Ioo_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2 / 3)),
      hll0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))] with n hc hbase hcoarse hS0_ioo hll
    rcases hc with ⟨hs0_pos, hs0_le_a, hub_b, hlb_a, _⟩
    rcases hbase with ⟨_, hL100, _, _, _, hH_pos, _, hH_hi⟩; let L := Real.log (n : ℝ); let l := Real.log L
    have hL_pos : 0 < L := (by linarith); have hs0_lo : L ^ 2 / 3 < win52S0Seq A' n := by have := (lt_div_iff₀ (sq_pos_of_pos hL_pos)).mp hS0_ioo.1; linarith
    have hl_lt : l < L / 100 := by have := (div_lt_iff₀ hL_pos).mp hll; linarith
    have hb_cast : (win52BSeq A' n : ℝ) = (win52AlphaPlusSeq A' n : ℝ) - 1 := by unfold win52BSeq; rw [Nat.cast_sub (by omega : 1 ≤ win52AlphaPlusSeq A' n)]; simp
    have hlog_nn : 0 ≤ Real.log ((win52AlphaPlusSeq A' n : ℝ) / win52S0Seq A' n) := Real.log_nonneg ((one_le_div hs0_pos).mpr hs0_le_a)
    have herr1 : 8 * win52HSeq A' n * l / (win52AlphaPlusSeq A' n : ℝ) ≤ 1 := by rw [div_le_one (by nlinarith [hcoarse.1])]; nlinarith [hcoarse.1]
    have hub : (win52AlphaPlusSeq A' n : ℝ) - win52S0Seq A' n ≤ 2 * win52HSeq A' n + 2 := by rw [hb_cast] at hub_b; nlinarith
    have hlog_a1 : 2 * win52HSeq A' n * Real.log (((win52AlphaPlusSeq A' n : ℝ) + 1) / win52S0Seq A' n) ≤ 3 := by
      rw [show ((win52AlphaPlusSeq A' n : ℝ) + 1) / win52S0Seq A' n = 1 + ((win52AlphaPlusSeq A' n : ℝ) + 1 - win52S0Seq A' n) / win52S0Seq A' n by field_simp [hs0_pos.ne']; ring]
      have h1 := log_one_add_le (x := ((win52AlphaPlusSeq A' n : ℝ) + 1 - win52S0Seq A' n) / win52S0Seq A' n)
        (by rw [lt_div_iff₀ hs0_pos]; linarith)
      have h2 : 2 * win52HSeq A' n * (((win52AlphaPlusSeq A' n : ℝ) + 1 - win52S0Seq A' n) / win52S0Seq A' n) ≤ 3 := by rw [mul_div_assoc', div_le_iff₀ hs0_pos]; nlinarith
      linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * win52HSeq A' n by positivity)]
    have herr2 : 6 * win52HSeq A' n * l / ((win52AlphaPlusSeq A' n : ℝ) + 1) ≤ 1 := (by rw [div_le_one (by nlinarith [hcoarse.1])]; nlinarith [hcoarse.1]); exact ⟨by linarith, hub⟩
  have hlog_lim : ∀ c : ℝ, 0 ≤ c →
      Tendsto (fun n : ℕ => 2 * win52HSeq A' n * Real.log (((win52AlphaPlusSeq A' n : ℝ) + c) / win52S0Seq A' n))
        atTop (nhds (1 / 2 : ℝ)) := by
    intro c hc
    have h4H2 : Tendsto (fun n : ℕ => 4 * (win52HSeq A' n) ^ 2 / win52S0Seq A' n) atTop (nhds (1 / 2 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => 4 * (win52HSeq A' n / Real.log (n : ℝ)) ^ 2 / (win52S0Seq A' n / (Real.log (n : ℝ)) ^ 2)) atTop (nhds (1 / 2 : ℝ)) := by have h := ((hH_div.pow 2).const_mul 4).div hS0_div (by norm_num); norm_num at h; exact h
      refine h1.congr' ?_
      filter_upwards [hL_top.eventually_gt_atTop 1] with n hL
      field_simp [(show Real.log (n : ℝ) ≠ 0 by linarith)]
    have hdiff0 : Tendsto (fun n : ℕ =>
        2 * win52HSeq A' n * Real.log (((win52AlphaPlusSeq A' n : ℝ) + c) / win52S0Seq A' n)
        - 4 * (win52HSeq A' n) ^ 2 / win52S0Seq A' n) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (tendsto_const_nhds (x := (2 * c + 20 : ℝ))).div_atTop hL_top)
      filter_upwards [ha_sub_s0_rough, hcore, win52_pqH_eventually hA', hS0_div.eventually (Ioo_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2 / 3)),
        hL_top.eventually_ge_atTop (c + 100)] with n hr hco hbase hS0_ioo hLc
      rcases hbase with ⟨_, hL100, _, _, _, hH_pos, _, hH_hi⟩; let L := Real.log (n : ℝ); let H := win52HSeq A' n; let s0 := win52S0Seq A' n
      have hL_pos : 0 < L := (by linarith); have hs0_pos : 0 < s0 := hco.1
      have hs0_lo : L ^ 2 / 3 < s0 := by have := (lt_div_iff₀ (sq_pos_of_pos hL_pos)).mp hS0_ioo.1; linarith
      let x := ((win52AlphaPlusSeq A' n : ℝ) + c - s0) / s0; have hx_nn : 0 ≤ x := div_nonneg (by linarith [hco.2.1]) hs0_pos.le
      have h1x : ((win52AlphaPlusSeq A' n : ℝ) + c) / s0 = 1 + x := (by dsimp only [x]; field_simp [hs0_pos.ne']; ring); rw [Real.norm_eq_abs, h1x]
      have hlog_err : |2 * H * Real.log (1 + x) - 2 * H * x| ≤ H * x ^ 2 := by
        rw [abs_le]
        have hlo := mul_le_mul_of_nonneg_left (le_log_one_add_quad hx_nn) (show 0 ≤ 2 * H by positivity)
        have hhi := mul_le_mul_of_nonneg_left (log_one_add_le (x := x) (by linarith only [hx_nn])) (show 0 ≤ 2 * H by positivity)
        have hHx2_nn : 0 ≤ H * x ^ 2 := (by positivity); exact ⟨by linarith only [hlo], by linarith only [hhi, hHx2_nn]⟩
      have hx_ub : x ≤ 5 / L := by dsimp only [x]; rw [div_le_div_iff₀ hs0_pos hL_pos]; nlinarith only [hr.2, hH_hi, hs0_lo, hLc, hL100]
      have hHx2 : H * x ^ 2 ≤ 10 / L := by
        have h1 : H * x ^ 2 ≤ (L / 3) * (5 / L) ^ 2 := mul_le_mul hH_hi (pow_le_pow_left₀ hx_nn hx_ub 2) (sq_nonneg x) (by positivity)
        have h2 : (L / 3) * (5 / L) ^ 2 = (25 / 3) / L := by field_simp [hL_pos.ne']; ring
        have h3 : (25 / 3 : ℝ) / L ≤ 10 / L := div_le_div_of_nonneg_right (by norm_num) hL_pos.le; linarith only [h1, h2, h3]
      have hlin_err : |2 * H * x - 4 * H ^ 2 / s0| ≤ (2 * c + 8) / L := by
        have hrew : 2 * H * x - 4 * H ^ 2 / s0 = (2 * H / s0) * (((win52AlphaPlusSeq A' n : ℝ) - s0 - 2 * H) + c) := by dsimp only [x]; field_simp [hs0_pos.ne']; ring
        rw [hrew, abs_mul, abs_of_pos (by positivity)]
        have habs : |((win52AlphaPlusSeq A' n : ℝ) - s0 - 2 * H) + c| ≤ c + 4 := by rw [abs_le]; constructor <;> linarith only [hr.1, hr.2, hc]
        have hfrac : 2 * H / s0 ≤ 2 / L := by rw [div_le_div_iff₀ hs0_pos hL_pos]; nlinarith only [hH_hi, hs0_lo, hL100]
        calc (2 * H / s0) * |((win52AlphaPlusSeq A' n : ℝ) - s0 - 2 * H) + c| ≤ (2 / L) * (c + 4) := mul_le_mul hfrac habs (abs_nonneg _) (by positivity)
          _ = (2 * c + 8) / L := by ring
      have htri := abs_add_le (2 * H * Real.log (1 + x) - 2 * H * x) (2 * H * x - 4 * H ^ 2 / s0)
      have hsum : (2 * H * Real.log (1 + x) - 2 * H * x) + (2 * H * x - 4 * H ^ 2 / s0) = 2 * H * Real.log (1 + x) - 4 * H ^ 2 / s0 := (by ring); rw [hsum] at htri
      have hadd : 10 / L + (2 * c + 8) / L ≤ (2 * c + 20) / L := by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hc]) hL_pos.le
      linarith only [htri, hlog_err, hHx2, hlin_err, hadd]
    simpa using hdiff0.add h4H2
  have herr_zero : ∀ K : ℝ, 0 ≤ K →
      Tendsto (fun n : ℕ => K * win52HSeq A' n * Real.log (Real.log (n : ℝ)) / (win52AlphaPlusSeq A' n : ℝ))
        atTop (nhds 0) := by
    intro K hK
    refine squeeze_zero_norm' ?_ (by simpa using hll0.const_mul (2 * K))
    filter_upwards [win52_pqH_eventually hA', win52AlphaPlusSeq_coarse_bounds hA'] with n hbase hcoarse
    rcases hbase with ⟨_, hL100, _, _, _, hH_pos, _, hH_hi⟩; set L := Real.log (n : ℝ); set l := Real.log L
    have hL_pos : 0 < L := (by linarith only [hL100]); have hl_pos : 0 < l := Real.log_pos (by linarith only [hL100])
    have ha_pos : (0 : ℝ) < (win52AlphaPlusSeq A' n : ℝ) := by nlinarith only [hcoarse.1, hL100]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ ha_pos]; have h1 : K * win52HSeq A' n * l ≤ K * (L / 3) * l := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_hi hK) hl_pos.le
    have h2 : 2 * K * (l / L) * (win52AlphaPlusSeq A' n : ℝ) = (2 * K * l) * ((win52AlphaPlusSeq A' n : ℝ) / L) := by ring
    have ha_div : L / 5 ≤ (win52AlphaPlusSeq A' n : ℝ) / L := (le_div_iff₀ hL_pos).mpr (by nlinarith only [hcoarse.1])
    have h3 := mul_le_mul_of_nonneg_left ha_div (show 0 ≤ 2 * K * l by positivity)
    have hKlL : 0 ≤ K * l * L := by positivity
    linarith only [h1, h2, h3, hKlL, show K * (L / 3) * l = (1 / 3 : ℝ) * (K * l * L) by ring, show 2 * K * l * (L / 5) = (2 / 5 : ℝ) * (K * l * L) by ring]
  have hlog0 : Tendsto (fun n : ℕ => 2 * win52HSeq A' n * Real.log ((win52AlphaPlusSeq A' n : ℝ) / win52S0Seq A' n)) atTop (nhds (1 / 2 : ℝ)) := by simpa using hlog_lim 0 le_rfl
  have hlog1 := hlog_lim 1 zero_le_one; constructor
  · intro ε hε
    filter_upwards [hcore, win52AlphaPlusSeq_coarse_bounds hA', hlog0.eventually (Ioo_mem_nhds (show 1 / 2 - ε / 2 < 1 / 2 by linarith) (show 1 / 2 < 1 / 2 + ε / 2 by linarith)),
      hlog1.eventually (Ioo_mem_nhds (show 1 / 2 - ε / 2 < 1 / 2 by linarith) (show 1 / 2 < 1 / 2 + ε / 2 by linarith)),
      (herr_zero 8 (by norm_num)).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)),
      (herr_zero 6 (by norm_num)).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)),
      win52_pqH_eventually hA'] with n hc hcoarse hl0 hl1 he8 he6 hbase
    have ha_ge2 := hcoarse.2.2.1
    have hb_cast : (win52BSeq A' n : ℝ) = (win52AlphaPlusSeq A' n : ℝ) - 1 := by unfold win52BSeq; rw [Nat.cast_sub (by omega : 1 ≤ win52AlphaPlusSeq A' n)]; simp
    have hnum_nn : 0 ≤ 6 * win52HSeq A' n * Real.log (Real.log (n : ℝ)) := by have : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith [hbase.2.1]); have := hbase.2.2.2.2.2.1; positivity
    have he6' : 6 * win52HSeq A' n * Real.log (Real.log (n : ℝ)) / ((win52AlphaPlusSeq A' n : ℝ) + 1) ≤ ε / 2 := le_trans (div_le_div_of_nonneg_left hnum_nn (Nat.cast_pos.mpr (by omega)) (by linarith)) he6.le
    exact ⟨by rw [hb_cast]; linarith [hc.2.2.2.1, hl1.2], by linarith [hc.2.2.1, hl0.1]⟩
  · intro C hC ε hε
    filter_upwards [hcore, hlog0.eventually (Ioo_mem_nhds (show 1 / 2 - ε / 2 < 1 / 2 by linarith) (show 1 / 2 < 1 / 2 + ε / 2 by linarith)),
      (herr_zero 8 (by norm_num)).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)),
      (herr_zero (2 * (C + 3)) (by linarith)).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with n hc hl0 he8 heC hmu
    have hlb_b := hc.2.2.2.2 C hC hmu
    have hrew : 2 * win52HSeq A' n * (C + 3) * Real.log (Real.log (n : ℝ)) / (win52AlphaPlusSeq A' n : ℝ) = (2 * (C + 3)) * win52HSeq A' n * Real.log (Real.log (n : ℝ)) / (win52AlphaPlusSeq A' n : ℝ) := by ring
    rw [abs_le]; exact ⟨by linarith [hlb_b, hl0.2, heC, hrew], by linarith [hc.2.2.1, hl0.1, he8]⟩

/-- **Exact Second-Layer Supply Ratio (`μ_b ~ 2 e^2 n μ_a / L^2`) Across ALL Phases (Bounded `A'_n`):** -/
theorem win52MuBSeq_asymp {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    Tendsto (fun n : ℕ =>
      win52MuBSeq A' n / ((n : ℝ) * win52MuASeq A' n / (Real.log (n : ℝ)) ^ 2))
      atTop (nhds (2 * Real.exp 2)) := by
  have hS0 := win52S0Seq_div_sq_log_tendsto hA'; have hL_top := tendsto_log_nat_atTop
  have hqb_lim : Tendsto (fun n : ℕ =>
      win52QSeq A' n * (win52BSeq A' n : ℝ) - (2 * Real.log ((n : ℝ) / win52S0Seq A' n) + 2))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_const_nhds (x := (20 : ℝ))).div_atTop hL_top)
    filter_upwards [win52_pqH_eventually hA', (win52BSeq_sub_s0_bounds hA').1 1 zero_lt_one] with n hbase hb_bd
    rcases hbase with ⟨hn2, hL100, _, _, hq_pos, hH_pos, hH_lo, _⟩; have hQH := win52QSeq_mul_HSeq hq_pos; have hs0_eq := (saddleS0_spec hH_pos hn2).2
    have hqs0 : win52QSeq A' n * win52S0Seq A' n = 2 * Real.log ((n : ℝ) / win52S0Seq A' n) := by unfold win52S0Seq; nth_rw 1 [hs0_eq]; linear_combination (2 * Real.log ((n : ℝ) / saddleS0 (win52HSeq A' n) n)) * hQH
    have hdiff : win52QSeq A' n * (win52BSeq A' n : ℝ) - (2 * Real.log ((n : ℝ) / win52S0Seq A' n) + 2) = win52QSeq A' n * (((win52BSeq A' n : ℝ) - win52S0Seq A' n) - 2 * win52HSeq A' n) := by linear_combination hqs0 + 2 * hQH
    rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos hq_pos]
    have habs : |((win52BSeq A' n : ℝ) - win52S0Seq A' n) - 2 * win52HSeq A' n| ≤ 3 := by rw [abs_le]; constructor <;> linarith only [hb_bd.1, hb_bd.2]
    have hq_le : win52QSeq A' n ≤ 5 / Real.log (n : ℝ) := by rw [win52QSeq_eq_inv_HSeq A' n, div_le_div_iff₀ hH_pos (by linarith only [hL100])]; linarith only [hH_lo]
    have h1 := mul_le_mul hq_le habs (abs_nonneg _) (by positivity)
    have h2 : 5 / Real.log (n : ℝ) * 3 ≤ 20 / Real.log (n : ℝ) := by
      rw [show 5 / Real.log (n : ℝ) * 3 = 15 / Real.log (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
    linarith
  have hexp_qb : Tendsto (fun n : ℕ =>
      Real.exp (win52QSeq A' n * (win52BSeq A' n : ℝ) - (2 * Real.log ((n : ℝ) / win52S0Seq A' n) + 2)))
      atTop (nhds 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hqb_lim; rwa [Real.exp_zero] at h
  have ha_div_s0 : Tendsto (fun n : ℕ => (win52AlphaPlusSeq A' n : ℝ) / win52S0Seq A' n) atTop (nhds 1) := by
    have hdiff : Tendsto (fun n : ℕ => ((win52AlphaPlusSeq A' n : ℝ) - win52S0Seq A' n) / win52S0Seq A' n) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (tendsto_const_nhds (x := (4 : ℝ))).div_atTop hL_top)
      filter_upwards [win52_pqH_eventually hA', (win52BSeq_sub_s0_bounds hA').1 1 zero_lt_one, win52AlphaPlusSeq_coarse_bounds hA',
        hS0.eventually (Ioo_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2 / 3))] with n hbase hb_bd hcoarse hS0_ioo
      rcases hbase with ⟨hn2, hL100, _, _, _, hH_pos, hH_lo, hH_hi⟩
      have hL_pos : 0 < Real.log (n : ℝ) := (by linarith); have hs0_pos : 0 < win52S0Seq A' n := (saddleS0_spec hH_pos hn2).1
      have hs0_lo : (Real.log (n : ℝ)) ^ 2 / 3 < win52S0Seq A' n := by have := (lt_div_iff₀ (sq_pos_of_pos hL_pos)).mp hS0_ioo.1; linarith
      have hb_cast : (win52BSeq A' n : ℝ) = (win52AlphaPlusSeq A' n : ℝ) - 1 := by have ha2 := hcoarse.2.2.1; unfold win52BSeq; rw [Nat.cast_sub (by omega : 1 ≤ win52AlphaPlusSeq A' n)]; simp
      rw [hb_cast] at hb_bd; rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by nlinarith) hs0_pos.le), div_le_div_iff₀ hs0_pos hL_pos]; nlinarith
    have h1 := hdiff.add (tendsto_const_nhds (x := (1 : ℝ))); rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [win52_pqH_eventually hA'] with n hbase
    have hs0_ne : win52S0Seq A' n ≠ 0 := (saddleS0_spec hbase.2.2.2.2.2.1 hbase.1).1.ne'; field_simp [hs0_ne]; ring
  have hnb_div_n : Tendsto (fun n : ℕ => ((n - win52BSeq A' n : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have hdiff : Tendsto (fun n : ℕ => (win52BSeq A' n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_log_pow_div_nat_zero_win52 2)
      filter_upwards [win52AlphaPlusSeq_coarse_bounds hA', Filter.eventually_ge_atTop 2] with n hcoarse hn2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hb_le : (win52BSeq A' n : ℝ) ≤ (win52AlphaPlusSeq A' n : ℝ) := by unfold win52BSeq; exact_mod_cast Nat.sub_le _ _
      exact div_le_div_of_nonneg_right (le_trans hb_le hcoarse.2.1) (Nat.cast_nonneg n)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff; rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [win52AlphaPlusSeq_coarse_bounds hA', Filter.eventually_ge_atTop 2] with n hcoarse hn2
    have hb_le : win52BSeq A' n ≤ n := (by unfold win52BSeq; omega); rw [Nat.cast_sub hb_le]; field_simp [(Nat.cast_pos.mpr (by omega : 0 < n)).ne']
  have hcomb : Tendsto (fun n : ℕ =>
      ((win52AlphaPlusSeq A' n : ℝ) / win52S0Seq A' n) / (((n - win52BSeq A' n : ℕ) : ℝ) / (n : ℝ)) / (win52S0Seq A' n / (Real.log (n : ℝ)) ^ 2) * Real.exp 2
        * Real.exp (win52QSeq A' n * (win52BSeq A' n : ℝ) - (2 * Real.log ((n : ℝ) / win52S0Seq A' n) + 2)))
      atTop (nhds (2 * Real.exp 2)) := by
    have h1 := (((ha_div_s0.div hnb_div_n one_ne_zero).div hS0 (by norm_num)).mul_const (Real.exp 2)).mul hexp_qb; norm_num at h1; exact h1
  refine hcomb.congr' ?_
  filter_upwards [win52_pqH_eventually hA', win52AlphaPlusSeq_spec hA', win52AlphaPlusSeq_coarse_bounds hA'] with n hbase hspec hcoarse
  rcases hbase with ⟨hn2, hL100, _, hp_lt, _, hH_pos, _, _⟩
  rcases hcoarse with ⟨_, _, ha_ge2, ha1_lt_n⟩
  have hL_pos : 0 < Real.log (n : ℝ) := (by linarith); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); have hs0_pos : 0 < win52S0Seq A' n := (saddleS0_spec hH_pos hn2).1
  have hb1 : win52BSeq A' n + 1 = win52AlphaPlusSeq A' n := by unfold win52BSeq; omega
  have hrat := win52MuSeq_ratio (A' := A') (n := n) (j := win52BSeq A' n) (by omega) (by linarith); rw [hb1] at hrat
  have hmu_a_pos : 0 < win52MuASeq A' n := lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith))) hspec.2.1
  have hexp_split : Real.exp (win52QSeq A' n * (win52BSeq A' n : ℝ))
      = ((n : ℝ) / win52S0Seq A' n) ^ 2 * Real.exp 2
        * Real.exp (win52QSeq A' n * (win52BSeq A' n : ℝ) - (2 * Real.log ((n : ℝ) / win52S0Seq A' n) + 2)) := by
    have hpow : ((n : ℝ) / win52S0Seq A' n) ^ 2 = Real.exp (2 * Real.log ((n : ℝ) / win52S0Seq A' n)) := by rw [show (2 : ℝ) * Real.log ((n : ℝ) / win52S0Seq A' n) = ((2 : ℕ) : ℝ) * Real.log ((n : ℝ) / win52S0Seq A' n) by norm_num, Real.exp_natCast_mul, Real.exp_log (div_pos hn_pos hs0_pos)]
    rw [hpow, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hnb_pos : (0 : ℝ) < ((n - win52BSeq A' n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmu_div : win52MuBSeq A' n / ((n : ℝ) * win52MuASeq A' n / (Real.log (n : ℝ)) ^ 2) = (win52MuSeq A' n (win52BSeq A' n) / win52MuSeq A' n (win52AlphaPlusSeq A' n)) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by unfold win52MuBSeq win52MuASeq; field_simp [hmu_a_pos.ne', hn_pos.ne', hL_pos.ne']
  rw [hmu_div, hrat, hexp_split]; field_simp [hs0_pos.ne', hn_pos.ne', hnb_pos.ne', hL_pos.ne']

/-- Eventual upper bound `μ_a ≤ 3 e^2 n / (L^2 * log L)` across ALL phases (Bounded `A'_n`). -/
theorem win52MuASeq_upper_bound {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      win52MuASeq A' n ≤ 3 * Real.exp 2 * (n : ℝ) / ((Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ))) := by
  have hMuB := win52MuBSeq_asymp hA'; have hQ := win52QSeq_mul_log_tendsto hA'
  filter_upwards [win52_pqH_eventually hA', win52AlphaPlusSeq_spec hA', win52AlphaPlusSeq_coarse_bounds hA', hMuB.eventually (Iio_mem_nhds (by linarith [Real.exp_pos 2] : 2 * Real.exp 2 < 2.5 * Real.exp 2)),
    hQ.eventually (Iio_mem_nhds (by norm_num : (4 : ℝ) < 5))] with n hbase hspec hcoarse hMuB_lt hQ_lt
  rcases hbase with ⟨hn2, hL100, _, hp_lt, hq_pos, _, _, _⟩
  rcases hcoarse with ⟨ha_lo, ha_hi, ha_ge2, ha1_lt_n⟩; let L := Real.log (n : ℝ); let l := Real.log L; let a := win52AlphaPlusSeq A' n; let b := win52BSeq A' n
  have hL_pos : 0 < L := (by linarith); have hl_pos : 0 < l := Real.log_pos (by linarith); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1 : b + 1 = a := by unfold b win52BSeq; omega
  have hrat_a := win52MuSeq_ratio (A' := A') (n := n) (j := a) (by omega) (by linarith); have hrat_b := win52MuSeq_ratio (A' := A') (n := n) (j := b) (by omega) (by linarith)
  rw [hb1] at hrat_b; have hmu_a_pos : 0 < win52MuASeq A' n := lt_of_lt_of_le (one_div_pos.mpr hl_pos) hspec.2.1
  have hmu_a1_pos : 0 < win52MuSeq A' n (a + 1) := by unfold win52MuSeq; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos (by linarith) _)
  have hexp_q : Real.exp (win52QSeq A' n) ≤ 1.1 := by
    have hq_le : win52QSeq A' n ≤ 0.05 := by have h1 : win52QSeq A' n ≤ 5 / L := ((lt_div_iff₀ hL_pos).mpr hQ_lt).le; exact le_trans h1 (by rw [div_le_iff₀ hL_pos]; linarith)
    exact le_trans (Real.exp_le_exp.mpr hq_le) (le_trans (exp_le_one_add_two_mul (by norm_num) (by norm_num)) (by norm_num))
  have ha_ge100 : (100 : ℝ) ≤ (a : ℝ) := by nlinarith
  have hna_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); have hnb_pos : (0 : ℝ) < ((n - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha1_div : ((a + 1 : ℕ) : ℝ) / (a : ℝ) ≤ 1.02 := by push_cast; rw [div_le_iff₀ (by linarith)]; linarith
  have hnb_div : ((n - b : ℕ) : ℝ) / ((n - a : ℕ) : ℝ) ≤ 1.05 := by
    have hna_ge : (100 : ℝ) ≤ ((n - a : ℕ) : ℝ) := by
      have he : Real.exp L = (n : ℝ) := Real.exp_log hn_pos; have hpow := Real.sum_le_exp_of_nonneg hL_pos.le 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hpow; rw [Nat.cast_sub (by omega : a ≤ n)]; nlinarith
    have hnb_eq : ((n - b : ℕ) : ℝ) = ((n - a : ℕ) : ℝ) + 1 := (by exact_mod_cast (by omega : n - b = (n - a) + 1)); rw [hnb_eq, div_le_iff₀ hna_pos]; linarith
  have hrat_cmp : win52MuSeq A' n a / win52MuSeq A' n (a + 1) ≤ 1.2 * (win52MuSeq A' n b / win52MuSeq A' n a) := by
    rw [hrat_a, hrat_b]
    have hexp_split : Real.exp (win52QSeq A' n * (a : ℝ)) = Real.exp (win52QSeq A' n * (b : ℝ)) * Real.exp (win52QSeq A' n) := by
      rw [← Real.exp_add]; congr 1
      have ha_eq : (a : ℝ) = (b : ℝ) + 1 := (by exact_mod_cast hb1.symm); rw [ha_eq]; ring
    rw [hexp_split]
    have hrew : ((a + 1 : ℕ) : ℝ) / ((n - a : ℕ) : ℝ) * (Real.exp (win52QSeq A' n * (b : ℝ)) * Real.exp (win52QSeq A' n))
        = ((((a + 1 : ℕ) : ℝ) / (a : ℝ)) * (((n - b : ℕ) : ℝ) / ((n - a : ℕ) : ℝ)) * Real.exp (win52QSeq A' n))
          * ((a : ℝ) / ((n - b : ℕ) : ℝ) * Real.exp (win52QSeq A' n * (b : ℝ))) := by
      field_simp [hna_pos.ne', hnb_pos.ne', show (a : ℝ) ≠ 0 by linarith]
    rw [hrew]
    have hprod_le : (((a + 1 : ℕ) : ℝ) / (a : ℝ)) * (((n - b : ℕ) : ℝ) / ((n - a : ℕ) : ℝ)) * Real.exp (win52QSeq A' n) ≤ 1.2 := by have h1 := mul_le_mul ha1_div hnb_div (by positivity) (by norm_num); have h2 := mul_le_mul h1 hexp_q (Real.exp_pos _).le (by norm_num); linarith
    exact mul_le_mul_of_nonneg_right hprod_le (by positivity)
  have hmuB_ub : win52MuSeq A' n b / win52MuSeq A' n a ≤ 2.5 * Real.exp 2 * (n : ℝ) / L ^ 2 := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) * win52MuASeq A' n / L ^ 2)).mp hMuB_lt; unfold win52MuBSeq win52MuASeq at h1 hmu_a_pos; rw [div_le_iff₀ hmu_a_pos]
    linarith only [h1, show 2.5 * Real.exp 2 * (n : ℝ) / L ^ 2 * win52MuSeq A' n a = 2.5 * Real.exp 2 * ((n : ℝ) * win52MuSeq A' n a / L ^ 2) by ring]
  have hmu_a1_lt : win52MuSeq A' n (a + 1) < 1 / l := hspec.2.2 (a + 1) (Nat.lt_succ_self a)
  have h1 : win52MuSeq A' n a / win52MuSeq A' n (a + 1) ≤ 3 * Real.exp 2 * (n : ℝ) / L ^ 2 := by
    have h2 := le_trans hrat_cmp (mul_le_mul_of_nonneg_left hmuB_ub (by norm_num))
    linarith only [h2, show 1.2 * (2.5 * Real.exp 2 * (n : ℝ) / L ^ 2) = 3 * Real.exp 2 * (n : ℝ) / L ^ 2 by ring]
  have hmu_eq : win52MuASeq A' n = (win52MuSeq A' n a / win52MuSeq A' n (a + 1)) * win52MuSeq A' n (a + 1) := by unfold win52MuASeq; exact (div_mul_cancel₀ _ hmu_a1_pos.ne').symm
  rw [hmu_eq]
  calc (win52MuSeq A' n a / win52MuSeq A' n (a + 1)) * win52MuSeq A' n (a + 1) ≤ (3 * Real.exp 2 * (n : ℝ) / L ^ 2) * (1 / l) := mul_le_mul h1 hmu_a1_lt.le hmu_a1_pos.le (by positivity)
    _ = 3 * Real.exp 2 * (n : ℝ) / (L ^ 2 * l) := by ring

/-- **Exact `T_b` and `T_a` Asymptotics Across ALL Phases and at the Trough (Bounded `A'_n`):**
1. Universally across ALL `n`: for every `ε > 0`, eventually
   `(1 - ε) * win52TbConst ≤ T_b / (√n * L^{d'(A' n)}) ≤ (exp 2 + ε) * win52TbConst`.
2. Conditionally whenever `μ_a ≤ L^C` (`C ≥ 0`): for every `ε > 0`, eventually
   `μ_a ≤ L^C → |T_b / (√n * L^{d'(A' n)}) - win52TbConst| ≤ ε`.
3. Universally across ALL `n`: `T_a / T_b → exp (-2)`. -/
theorem win52TBSeq_asymp {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (1 - ε) * win52TbConst ≤ win52TBSeq A' n / (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (win52DPrime (A' n))) ∧
      win52TBSeq A' n / (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (win52DPrime (A' n))) ≤ (Real.exp 2 + ε) * win52TbConst) ∧
    (∀ C : ℝ, 0 ≤ C → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, win52MuASeq A' n ≤ (Real.log (n : ℝ)) ^ C →
        |win52TBSeq A' n / (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (win52DPrime (A' n))) - win52TbConst| ≤ ε) ∧
    Tendsto (fun n : ℕ => win52TASeq A' n / win52TBSeq A' n) atTop (nhds (Real.exp (-2 : ℝ))) := by
  have hH_asymp := win52HSeq_asymp hA'; have hH_div := win52HSeq_div_log_tendsto hA'; have hS0_div := win52S0Seq_div_sq_log_tendsto hA'; have hL_top := tendsto_log_nat_atTop
  have hpref : Tendsto (fun n : ℕ =>
      (1 / (2 * (win52S0Seq A' n / (Real.log (n : ℝ)) ^ 2)))
        * (1 / Real.sqrt (4 * (win52HSeq A' n / Real.log (n : ℝ))))) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 2 * (win52S0Seq A' n / (Real.log (n : ℝ)) ^ 2)) atTop (nhds 1) := by have h := hS0_div.const_mul 2; norm_num at h; exact h
    have h2 : Tendsto (fun n : ℕ => Real.sqrt (4 * (win52HSeq A' n / Real.log (n : ℝ)))) atTop (nhds 1) := by have h := (Real.continuous_sqrt.tendsto 1).comp (by have := hH_div.const_mul 4; norm_num at this; exact this); rwa [Real.sqrt_one] at h
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).div h1 one_ne_zero).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).div h2 one_ne_zero)
    simpa using h
  have hfac : ∀ᶠ n : ℕ in atTop,
      win52TBSeq A' n / (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (win52DPrime (A' n)))
        = win52TbConst * ((1 / (2 * (win52S0Seq A' n / (Real.log (n : ℝ)) ^ 2))) * (1 / Real.sqrt (4 * (win52HSeq A' n / Real.log (n : ℝ)))))
          * Real.exp (-( (((win52BSeq A' n : ℝ) - win52S0Seq A' n) ^ 2 / 2 * (win52QSeq A' n + 1 / win52S0Seq A' n) - (2 * win52HSeq A' n - 3 / 4))
              + 2 * (win52HSeq A' n - (Real.log (n : ℝ) / 4 - (A' n / 16) * Real.log (Real.log (n : ℝ)) - 1 / 2)))) := by
    filter_upwards [win52_pqH_eventually hA'] with n hbase
    rcases hbase with ⟨hn2, hL100, _, _, _, hH_pos, _, _⟩; set L := Real.log (n : ℝ); set H := win52HSeq A' n; set s0 := win52S0Seq A' n
    have hL_pos : 0 < L := (by linarith only [hL100]); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); have hs0_pos : 0 < s0 := (saddleS0_spec hH_pos hn2).1
    have hL_rpow : L ^ (win52DPrime (A' n)) = L ^ (A' n / 8 : ℝ) / (L ^ 2 * Real.sqrt L) := by unfold win52DPrime; rw [Real.sqrt_eq_rpow, show L ^ (2 : ℕ) = L ^ (2 : ℝ) from (Real.rpow_natCast L 2).symm, ← Real.rpow_add hL_pos, ← Real.rpow_sub hL_pos]; congr 1; ring
    have hsqH : Real.sqrt (2 * Real.pi * H) = (Real.sqrt (2 * Real.pi) / 2) * Real.sqrt L * Real.sqrt (4 * (H / L)) := by
      have h1 : 2 * Real.pi * H = (2 * Real.pi / 4) * L * (4 * (H / L)) := by field_simp [hL_pos.ne']
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num]
    have hexp_comb : Real.exp (7 / 4 : ℝ) * Real.exp (-( (((win52BSeq A' n : ℝ) - s0) ^ 2 / 2 * (win52QSeq A' n + 1 / s0) - (2 * H - 3 / 4)) + 2 * (H - (L / 4 - (A' n / 16) * Real.log L - 1 / 2))))
        = (Real.sqrt (n : ℝ) / L ^ (A' n / 8 : ℝ))
          * Real.exp (-((win52BSeq A' n : ℝ) - s0) ^ 2 / 2 * (win52QSeq A' n + 1 / s0)) := by
      have hsqn_exp : Real.sqrt (n : ℝ) = Real.exp (L / 2) := by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]; congr 1; dsimp only [L]; ring
      rw [hsqn_exp, Real.rpow_def_of_pos hL_pos, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    unfold win52TBSeq win52TSeq win52TbConst; have hLA_ne : L ^ (A' n / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
    have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'; have hsqL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    have hsq2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'; have hsq4H_ne : Real.sqrt (4 * (H / L)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'; rw [hL_rpow, hsqH]
    have hrhs_eq : 4 * Real.exp (7 / 4 : ℝ) / Real.sqrt (2 * Real.pi) * (1 / (2 * (s0 / L ^ 2)) * (1 / Real.sqrt (4 * (H / L))))
          * Real.exp (-((((win52BSeq A' n : ℝ) - s0) ^ 2 / 2 * (win52QSeq A' n + 1 / s0) - (2 * H - 3 / 4)) + 2 * (H - (L / 4 - (A' n / 16) * Real.log L - 1 / 2))))
        = (4 / Real.sqrt (2 * Real.pi)) * (1 / (2 * (s0 / L ^ 2)) * (1 / Real.sqrt (4 * (H / L))))
          * (Real.exp (7 / 4 : ℝ) * Real.exp (-((((win52BSeq A' n : ℝ) - s0) ^ 2 / 2 * (win52QSeq A' n + 1 / s0) - (2 * H - 3 / 4)) + 2 * (H - (L / 4 - (A' n / 16) * Real.log L - 1 / 2))))) := by ring
    rw [hrhs_eq, hexp_comb]
    change (n : ℝ) / (s0 * (Real.sqrt (2 * Real.pi) / 2 * Real.sqrt L * Real.sqrt (4 * (H / L)))) * Real.exp (-((win52BSeq A' n : ℝ) - s0) ^ 2 / 2 * (win52QSeq A' n + 1 / s0))
        / (Real.sqrt (n : ℝ) * (L ^ (A' n / 8 : ℝ) / (L ^ 2 * Real.sqrt L)))
      = 4 / Real.sqrt (2 * Real.pi) * (1 / (2 * (s0 / L ^ 2)) * (1 / Real.sqrt (4 * (H / L)))) * (Real.sqrt (n : ℝ) / L ^ (A' n / 8 : ℝ) * Real.exp (-((win52BSeq A' n : ℝ) - s0) ^ 2 / 2 * (win52QSeq A' n + 1 / s0)))
    field_simp [hL_pos.ne', hs0_pos.ne', hLA_ne, hsqn_ne, hsqL_ne, hsq2pi_ne, hsq4H_ne]; rw [Real.sq_sqrt hn_pos.le]; ring
  have hexp_dev : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      |(((win52BSeq A' n : ℝ) - win52S0Seq A' n) ^ 2 / 2 * (win52QSeq A' n + 1 / win52S0Seq A' n) - (2 * win52HSeq A' n - 3 / 4))
        - 2 * (((win52BSeq A' n : ℝ) - win52S0Seq A' n) - (2 * win52HSeq A' n - 1 / 2))| ≤ δ := by
    intro δ hδ
    have h2H2s0 : Tendsto (fun n : ℕ => 2 * (win52HSeq A' n) ^ 2 / win52S0Seq A' n) atTop (nhds (1 / 4 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => 2 * (win52HSeq A' n / Real.log (n : ℝ)) ^ 2 / (win52S0Seq A' n / (Real.log (n : ℝ)) ^ 2)) atTop (nhds (1 / 4 : ℝ)) := by have h := ((hH_div.pow 2).const_mul 2).div hS0_div (by norm_num); norm_num at h; exact h
      refine h1.congr' ?_
      filter_upwards [hL_top.eventually_gt_atTop 1] with n hL
      field_simp [(show Real.log (n : ℝ) ≠ 0 by linarith)]
    let m := min (δ / 3) (1 / 4 : ℝ); have hm_pos : 0 < m := lt_min (by linarith) (by norm_num)
    filter_upwards [win52_pqH_eventually hA', (win52BSeq_sub_s0_bounds hA').1 1 zero_lt_one, h2H2s0.eventually (Ioo_mem_nhds (by linarith : 1 / 4 - m < 1 / 4) (by linarith : 1 / 4 < 1 / 4 + m)),
      hL_top.eventually_ge_atTop (max 100 (100 / δ))] with n hbase hb_bd h2H2 hLbig
    rcases hbase with ⟨hn2, hL100, _, _, hq_pos, hH_pos, hH_lo, _⟩; set H := win52HSeq A' n; set s0 := win52S0Seq A' n; set η := ((win52BSeq A' n : ℝ) - s0) - (2 * H - 1 / 2)
    have hs0_pos : 0 < s0 := (saddleS0_spec hH_pos hn2).1
    have hη_abs : |η| ≤ 2 := by dsimp only [η]; rw [abs_le]; constructor <;> linarith only [hb_bd.1, hb_bd.2]
    have hq_part : ((win52BSeq A' n : ℝ) - s0) ^ 2 / 2 * win52QSeq A' n - (2 * H - 1 + 2 * η) = (η - 1 / 2) ^ 2 / (2 * H) := by
      have hb_eq : (win52BSeq A' n : ℝ) - s0 = 2 * H - 1 / 2 + η := by dsimp only [η]; ring
      have hq_inv : win52QSeq A' n = 1 / H := win52QSeq_eq_inv_HSeq A' n; rw [hb_eq, hq_inv]; field_simp [hH_pos.ne']; ring
    have hs0_part : ((win52BSeq A' n : ℝ) - s0) ^ 2 / 2 * (1 / s0) - 2 * H ^ 2 / s0 = (2 * H ^ 2 / s0) * ((η - 1 / 2) / H + (η - 1 / 2) ^ 2 / (4 * H ^ 2)) := by
      have hb_eq : (win52BSeq A' n : ℝ) - s0 = 2 * H - 1 / 2 + η := (by dsimp only [η]; ring); rw [hb_eq]; field_simp [hs0_pos.ne', hH_pos.ne']; ring
    have hcomb : (((win52BSeq A' n : ℝ) - s0) ^ 2 / 2 * (win52QSeq A' n + 1 / s0) - (2 * H - 3 / 4)) - 2 * η
        = (η - 1 / 2) ^ 2 / (2 * H) + (2 * H ^ 2 / s0 - 1 / 4)
          + (2 * H ^ 2 / s0) * ((η - 1 / 2) / H + (η - 1 / 2) ^ 2 / (4 * H ^ 2)) := by
      linear_combination hq_part + hs0_part
    rw [hcomb]; have hL_ge : 100 / δ ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hLbig
    have hdiv5 : (100 / δ) / 5 = 20 / δ := (by ring); have hH_ge : 20 / δ ≤ H := by linarith only [hH_lo, hL_ge, hdiv5]
    have h2H_ge : 40 ≤ δ * (2 * H) := by have := (div_le_iff₀ hδ).mp hH_ge; linarith only [this]
    have hsq : (η - 1 / 2) ^ 2 ≤ 7 := by nlinarith only [(abs_le.mp hη_abs).1, (abs_le.mp hη_abs).2]
    have h1 : |(η - 1 / 2) ^ 2 / (2 * H)| ≤ δ / 3 := by rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; linarith only [hsq, h2H_ge]
    have h2 : |2 * H ^ 2 / s0 - 1 / 4| ≤ δ / 3 := by have hm1 : m ≤ δ / 3 := min_le_left _ _; rw [abs_le]; constructor <;> linarith only [h2H2.1, h2H2.2, hm1]
    have h3 : |(2 * H ^ 2 / s0) * ((η - 1 / 2) / H + (η - 1 / 2) ^ 2 / (4 * H ^ 2))| ≤ δ / 3 := by
      have hm2 : m ≤ 1 / 4 := min_le_right _ _
      have h2H2_le : 2 * H ^ 2 / s0 ≤ 1 := (by linarith only [h2H2.2, hm2]); rw [abs_mul, abs_of_nonneg (by positivity)]
      have ha1 : |(η - 1 / 2) / H| ≤ 3 / H := by
        rw [abs_div, abs_of_pos hH_pos]
        exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [(abs_le.mp hη_abs).1], by linarith only [(abs_le.mp hη_abs).2]⟩) hH_pos.le
      have ha2 : |(η - 1 / 2) ^ 2 / (4 * H ^ 2)| ≤ 1 / H := by
        rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hH_pos]
        have hH20 : (20 : ℝ) ≤ H := (by linarith only [hH_lo, hL100]); nlinarith only [hsq, hH20, hH_pos]
      have h4H : 4 / H ≤ δ / 3 := (by rw [div_le_div_iff₀ hH_pos (by norm_num)]; linarith only [h2H_ge]); have hsum31 : 3 / H + 1 / H = 4 / H := by ring
      have hbr : |(η - 1 / 2) / H + (η - 1 / 2) ^ 2 / (4 * H ^ 2)| ≤ δ / 3 := le_trans (abs_add_le _ _) (by linarith only [ha1, ha2, h4H, hsum31])
      have hmul := mul_le_mul h2H2_le hbr (abs_nonneg _) (by norm_num); linarith only [hmul]
    have htri : |((η - 1 / 2) ^ 2 / (2 * H) + (2 * H ^ 2 / s0 - 1 / 4)) + (2 * H ^ 2 / s0) * ((η - 1 / 2) / H + (η - 1 / 2) ^ 2 / (4 * H ^ 2))|
        ≤ |(η - 1 / 2) ^ 2 / (2 * H)| + |2 * H ^ 2 / s0 - 1 / 4| + |(2 * H ^ 2 / s0) * ((η - 1 / 2) / H + (η - 1 / 2) ^ 2 / (4 * H ^ 2))| :=
      le_trans (abs_add_le _ _) (add_le_add_left (abs_add_le _ _) _)
    linarith only [htri, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    let δ : ℝ := min (1 / 4) (ε / (10 * Real.exp 2)); have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le14 : δ ≤ 1 / 4 := min_le_left _ _; have hδ_le : δ ≤ ε / (10 * Real.exp 2) := min_le_right _ _
    filter_upwards [hfac, hexp_dev (δ / 4) (by linarith only [hδ_pos]), (win52BSeq_sub_s0_bounds hA').1 (δ / 8) (by linarith only [hδ_pos]),
      hH_asymp.eventually (Ioo_mem_nhds (by linarith only [hδ_pos] : -(δ / 8) < 0) (by linarith only [hδ_pos] : (0 : ℝ) < δ / 8)),
      hpref.eventually (Ioo_mem_nhds (by linarith only [hδ_pos] : 1 - δ / 2 < 1) (by linarith only [hδ_pos] : (1 : ℝ) < 1 + δ / 2))] with n hfeq hdev hb_bd hH_sm hpr
    rw [hfeq]; set P := (1 / (2 * (win52S0Seq A' n / (Real.log (n : ℝ)) ^ 2))) * (1 / Real.sqrt (4 * (win52HSeq A' n / Real.log (n : ℝ))))
    set E := (((win52BSeq A' n : ℝ) - win52S0Seq A' n) ^ 2 / 2 * (win52QSeq A' n + 1 / win52S0Seq A' n) - (2 * win52HSeq A' n - 3 / 4))
        + 2 * (win52HSeq A' n - (Real.log (n : ℝ) / 4 - (A' n / 16) * Real.log (Real.log (n : ℝ)) - 1 / 2))
    have hE_hi : E ≤ δ := by dsimp only [E]; linarith only [(abs_le.mp hdev).2, hb_bd.2, hH_sm.2, hδ_pos]
    have hE_lo : -(2 + δ) ≤ E := by dsimp only [E]; linarith only [(abs_le.mp hdev).1, hb_bd.1, hH_sm.1, hδ_pos]
    have hexp_lo : 1 - δ ≤ Real.exp (-E) := le_trans (b := Real.exp (-δ)) (by linarith only [Real.add_one_le_exp (-δ)]) (Real.exp_le_exp.mpr (by linarith only [hE_hi]))
    have hexp_hi : Real.exp (-E) ≤ Real.exp 2 * (1 + 2 * δ) := by
      calc Real.exp (-E) ≤ Real.exp (2 + δ) := Real.exp_le_exp.mpr (by linarith only [hE_lo])
        _ = Real.exp 2 * Real.exp δ := Real.exp_add 2 δ
        _ ≤ Real.exp 2 * (1 + 2 * δ) := mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul hδ_pos.le hδ_le14) (Real.exp_pos 2).le
    have hδe2 : δ * Real.exp 2 ≤ ε / 10 := by have := (le_div_iff₀ (by positivity : 0 < 10 * Real.exp 2)).mp hδ_le; linarith only [this]
    have he2_ge1 : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    constructor
    · have hprod : 1 - ε ≤ P * Real.exp (-E) := by
        have h1 := mul_le_mul hpr.1.le hexp_lo (by linarith only [hδ_le14]) (by linarith only [hpr.1, hδ_le14]); nlinarith only [h1, hδe2, he2_ge1, hδ_pos, hδ_le14]
      nlinarith only [mul_le_mul_of_nonneg_left hprod win52TbConst_pos.le]
    · have hprod : P * Real.exp (-E) ≤ Real.exp 2 + ε := by
        have h1 := mul_le_mul hpr.2.le hexp_hi (Real.exp_pos _).le (by linarith only [hδ_pos])
        have h2 : (1 + δ / 2) * (1 + 2 * δ) ≤ 1 + 3 * δ := by nlinarith only [hδ_pos, hδ_le14]
        have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 2).le; nlinarith only [h1, h3, hδe2, hε]
      nlinarith only [mul_le_mul_of_nonneg_left hprod win52TbConst_pos.le]
  · intro C hC ε hε
    have hTb_pos := win52TbConst_pos; let δ : ℝ := min (1 / 4) (ε / (10 * win52TbConst)); have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity); have hδ_le14 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le : δ ≤ ε / (10 * win52TbConst) := min_le_right _ _
    filter_upwards [hfac, hexp_dev (δ / 4) (by linarith only [hδ_pos]), (win52BSeq_sub_s0_bounds hA').2 C hC (δ / 8) (by linarith only [hδ_pos]),
      hH_asymp.eventually (Ioo_mem_nhds (by linarith only [hδ_pos] : -(δ / 8) < 0) (by linarith only [hδ_pos] : (0 : ℝ) < δ / 8)),
      hpref.eventually (Ioo_mem_nhds (by linarith only [hδ_pos] : 1 - δ / 2 < 1) (by linarith only [hδ_pos] : (1 : ℝ) < 1 + δ / 2))] with n hfeq hdev hb_cond hH_sm hpr hmu
    have hb_abs := abs_le.mp (hb_cond hmu); rw [hfeq]; set P := (1 / (2 * (win52S0Seq A' n / (Real.log (n : ℝ)) ^ 2))) * (1 / Real.sqrt (4 * (win52HSeq A' n / Real.log (n : ℝ))))
    set E := (((win52BSeq A' n : ℝ) - win52S0Seq A' n) ^ 2 / 2 * (win52QSeq A' n + 1 / win52S0Seq A' n) - (2 * win52HSeq A' n - 3 / 4))
        + 2 * (win52HSeq A' n - (Real.log (n : ℝ) / 4 - (A' n / 16) * Real.log (Real.log (n : ℝ)) - 1 / 2))
    have hE_abs : |E| ≤ δ := by have h1 := abs_le.mp hdev; dsimp only [E]; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hb_abs.1, hb_abs.2, hH_sm.1, hH_sm.2]
    have hexp_lo : 1 - δ ≤ Real.exp (-E) := le_trans (b := Real.exp (-δ)) (by linarith only [Real.add_one_le_exp (-δ)]) (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hE_abs).2]))
    have hexp_hi : Real.exp (-E) ≤ 1 + 2 * δ := le_trans (b := Real.exp δ) (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hE_abs).1])) (exp_le_one_add_two_mul hδ_pos.le hδ_le14)
    have hP_lo := mul_le_mul hpr.1.le hexp_lo (by linarith only [hδ_le14]) (by linarith only [hpr.1, hδ_le14]); have hP_hi := mul_le_mul hpr.2.le hexp_hi (Real.exp_pos _).le (by linarith only [hδ_pos])
    have hδK : 4 * δ * win52TbConst ≤ ε := by have := (le_div_iff₀ (by positivity : 0 < 10 * win52TbConst)).mp hδ_le; linarith only [this, hε]
    have hdiff_abs : |P * Real.exp (-E) - 1| ≤ 4 * δ := by rw [abs_le]; constructor <;> nlinarith only [hP_lo, hP_hi, hδ_pos, hδ_le14]
    rw [show win52TbConst * P * Real.exp (-E) - win52TbConst = win52TbConst * (P * Real.exp (-E) - 1) by ring, abs_mul, abs_of_pos win52TbConst_pos]
    nlinarith only [hdiff_abs, hδK, win52TbConst_pos]
  · have hexp_diff : Tendsto (fun n : ℕ =>
        -((((win52AlphaPlusSeq A' n : ℝ) - win52S0Seq A' n) ^ 2 - ((win52BSeq A' n : ℝ) - win52S0Seq A' n) ^ 2) / 2 * (win52QSeq A' n + 1 / win52S0Seq A' n))) atTop (nhds (-2 : ℝ)) := by
      have hdiff0 : Tendsto (fun n : ℕ =>
          ((((win52AlphaPlusSeq A' n : ℝ) - win52S0Seq A' n) ^ 2 - ((win52BSeq A' n : ℝ) - win52S0Seq A' n) ^ 2) / 2 * (win52QSeq A' n + 1 / win52S0Seq A' n)) - 2) atTop (nhds 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using (tendsto_const_nhds (x := (40 : ℝ))).div_atTop hL_top)
        filter_upwards [win52_pqH_eventually hA', win52AlphaPlusSeq_coarse_bounds hA', (win52BSeq_sub_s0_bounds hA').1 1 zero_lt_one,
          hS0_div.eventually (Ioo_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2 / 3))] with n hbase hcoarse hb_bd hS0_ioo
        rcases hbase with ⟨hn2, hL100, _, _, hq_pos, hH_pos, hH_lo, hH_hi⟩; set L := Real.log (n : ℝ); set s0 := win52S0Seq A' n
        have hL_pos : 0 < L := (by linarith only [hL100]); have hs0_pos : 0 < s0 := (saddleS0_spec hH_pos hn2).1
        have hs0_lo : L ^ 2 / 3 < s0 := by have := (lt_div_iff₀ (sq_pos_of_pos hL_pos)).mp hS0_ioo.1; linarith only [this]
        have ha_eq : (win52AlphaPlusSeq A' n : ℝ) = (win52BSeq A' n : ℝ) + 1 := by have ha2 := hcoarse.2.2.1; unfold win52BSeq; rw [Nat.cast_sub (by omega : 1 ≤ win52AlphaPlusSeq A' n)]; ring
        set d := (win52BSeq A' n : ℝ) - s0
        have hd_diff : (((win52AlphaPlusSeq A' n : ℝ) - s0) ^ 2 - d ^ 2) / 2 = d + 1 / 2 := (by rw [ha_eq]; dsimp only [d]; ring); have hQH := win52QSeq_mul_HSeq hq_pos
        have hrew : (d + 1 / 2) * (win52QSeq A' n + 1 / s0) - 2 = (d + 1 / 2 - 2 * win52HSeq A' n) * win52QSeq A' n + (d + 1 / 2) / s0 := by linear_combination 2 * hQH
        rw [Real.norm_eq_abs, hd_diff, hrew]
        have h1 : |(d + 1 / 2 - 2 * win52HSeq A' n) * win52QSeq A' n| ≤ 20 / L := by
          rw [abs_mul, abs_of_pos hq_pos]
          have hd_abs : |d + 1 / 2 - 2 * win52HSeq A' n| ≤ 4 := by rw [abs_le]; constructor <;> linarith only [hb_bd.1, hb_bd.2]
          have hq_le : win52QSeq A' n ≤ 5 / L := by rw [win52QSeq_eq_inv_HSeq A' n, div_le_div_iff₀ hH_pos hL_pos]; linarith only [hH_lo]
          calc |d + 1 / 2 - 2 * win52HSeq A' n| * win52QSeq A' n ≤ 4 * (5 / L) :=
                mul_le_mul hd_abs hq_le hq_pos.le (by norm_num)
            _ = 20 / L := by ring
        have h2 : |(d + 1 / 2) / s0| ≤ 20 / L := by
          have hd_nn : 0 ≤ d + 1 / 2 := (by nlinarith only [hb_bd.1, hH_lo, hL100]); have hd_ub : d + 1 / 2 ≤ L := by nlinarith only [hb_bd.2, hH_hi, hL100]
          rw [abs_of_nonneg (div_nonneg hd_nn hs0_pos.le), div_le_div_iff₀ hs0_pos hL_pos]; nlinarith only [hd_ub, hs0_lo, hL100]
        have hsum : 20 / L + 20 / L = 40 / L := (by ring); linarith only [abs_add_le ((d + 1 / 2 - 2 * win52HSeq A' n) * win52QSeq A' n) ((d + 1 / 2) / s0), h1, h2, hsum]
      have h1 := (hdiff0.add (tendsto_const_nhds (x := (2 : ℝ)))).neg; rw [zero_add] at h1
      exact h1.congr (fun n => by ring)
    have hcomp := (Real.continuous_exp.tendsto (-2 : ℝ)).comp hexp_diff
    refine hcomp.congr' ?_
    filter_upwards [win52_pqH_eventually hA'] with n hbase
    rcases hbase with ⟨hn2, _, _, _, _, hH_pos, _, _⟩; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); have hs0_pos : 0 < win52S0Seq A' n := (saddleS0_spec hH_pos hn2).1
    have hpref_ne : (n : ℝ) / (win52S0Seq A' n * Real.sqrt (2 * Real.pi * win52HSeq A' n)) ≠ 0 := (div_pos hn_pos (mul_pos hs0_pos (Real.sqrt_pos.mpr (by positivity)))).ne'
    unfold win52TASeq win52TBSeq win52TSeq; simp only [Function.comp_apply]; rw [mul_div_mul_left _ _ hpref_ne, ← Real.exp_sub]
    congr 1; ring

/-! ### Part 3: Exact Trough Limit, Uniform Lower Bound (`A' ≥ 20`), Sharp `A' = 52` `liminf`, & `A' < 20` -/

private lemma tendsto_log_one_add_div_self {u : ℕ → ℝ} (hpos : ∀ᶠ k in atTop, 0 < u k)
    (h0 : Tendsto u atTop (nhds 0)) :
    Tendsto (fun k => Real.log (1 + u k) / u k) atTop (nhds 1) := by
  have hlo : Tendsto (fun k => 1 - u k / 2) atTop (nhds 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h0.div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos] with k hk
    rw [le_div_iff₀ hk]; have h := le_log_one_add_quad hk.le
    linarith only [h, show (1 - u k / 2) * u k = u k - u k ^ 2 / 2 by ring]
  · filter_upwards [hpos] with k hk
    rw [div_le_one hk]; exact log_one_add_le (by linarith only [hk])

private lemma am_gm_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Real.sqrt (x * y) ≤ x + y := by
  rw [Real.sqrt_mul hx]; have hsq : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _; nlinarith only [hsq, Real.sq_sqrt hx, Real.sq_sqrt hy]

private lemma win52TbConst_sq_div_const (r : ℝ) :
    win52TbConst ^ 2 / (2 * Real.exp 2 * r * (1 / 2 : ℝ) ^ 2) = win52K / r := by
  unfold win52TbConst win52K; have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (7 / 4 : ℝ) ^ 2 = Real.exp (3 / 2 : ℝ) * Real.exp 2 := (by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; norm_num); rw [div_pow, mul_pow, hsq, hexp]
  by_cases hr : r = 0
  · simp [hr]
  · field_simp [Real.pi_pos.ne', (Real.exp_pos 2).ne', hr]; ring

private lemma tendsto_log_rpow_div_rpow_zero (p α : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ p / (n : ℝ) ^ α) atTop (nhds 0) := by
  let k : ℕ := Nat.ceil (max p 0); have hpk : p ≤ (k : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
  refine squeeze_zero_norm' ?_ (tendsto_log_pow_div_rpow_zero k hα)
  filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1, Filter.eventually_ge_atTop 2] with n hL hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith only [hL]) _) (Real.rpow_nonneg hn_pos.le _))]
  have hpow : (Real.log (n : ℝ)) ^ p ≤ (Real.log (n : ℝ)) ^ k := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL hpk
  exact div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hn_pos.le _)

/-- **Exact Trough Variance Limit (`σ_tot^2 / L^{d' - 4} → r + win52K / r`) for Bounded `A'` (`A' ≥ 20`):** -/
theorem win52SigmaTotSq_trough_limit {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M)
    {ns : ℕ → ℕ} (hns : StrictMono ns) {r : ℝ} (hr : 0 < r)
    (h20 : ∀ᶠ k : ℕ in atTop, 20 ≤ A' (ns k))
    (hphase : Tendsto (fun k : ℕ =>
      win52MuASeq A' (ns k) / (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k)))) atTop (nhds r)) :
    Tendsto (fun k : ℕ =>
      win52SigmaTotSqSeq A' (ns k) / (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k)) - 4))
      atTop (nhds (win52Profile r)) := by
  obtain ⟨M, hM⟩ := hA'; have hns_top : Tendsto ns atTop atTop := hns.tendsto_atTop
  have hD_lim := (win52DSeq_div_cube_log_tendsto ⟨M, hM⟩).comp hns_top; have hMuB_lim := (win52MuBSeq_asymp ⟨M, hM⟩).comp hns_top
  have hTaTb_lim := (win52TBSeq_asymp ⟨M, hM⟩).2.2.comp hns_top; have hL_top := tendsto_log_nat_atTop.comp hns_top; let C : ℝ := max M 0 / 8 + 10
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hmu_le_LC : ∀ᶠ k : ℕ in atTop, win52MuASeq A' (ns k) ≤ (Real.log (ns k : ℝ)) ^ C := by
    filter_upwards [hns_top.eventually hM, hL_top.eventually_ge_atTop (max 10 (2 * r + 2)), hphase.eventually (Iio_mem_nhds (by linarith only [hr] : r < 2 * r))] with k hAk hL hph
    have hL10 : 10 ≤ Real.log (ns k : ℝ) := le_trans (le_max_left _ _) hL; have hL2r : 2 * r + 2 ≤ Real.log (ns k : ℝ) := le_trans (le_max_right _ _) hL
    have hL_pos : 0 < Real.log (ns k : ℝ) := by linarith only [hL10]
    have hmu_lt : win52MuASeq A' (ns k) < 2 * r * (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k))) := (div_lt_iff₀ (Real.rpow_pos_of_pos hL_pos _)).mp hph
    have hd_le : win52DPrime (A' (ns k)) + 1 ≤ C := by unfold win52DPrime; dsimp only [C]; have h1 : A' (ns k) ≤ max M 0 := le_trans (le_abs_self _) (le_trans hAk (le_max_left _ _)); linarith only [h1]
    calc win52MuASeq A' (ns k) ≤ (Real.log (ns k : ℝ)) ^ (1 : ℝ) * (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k))) := by
          rw [Real.rpow_one]; exact le_trans hmu_lt.le (mul_le_mul_of_nonneg_right (by linarith only [hL2r]) (Real.rpow_pos_of_pos hL_pos _).le)
      _ = (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k)) + 1) := by rw [← Real.rpow_add hL_pos, add_comm]
      _ ≤ (Real.log (ns k : ℝ)) ^ C := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10]) hd_le
  have hTb_lim : Tendsto (fun k : ℕ =>
      win52TBSeq A' (ns k) / (Real.sqrt (ns k : ℝ) * (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k)))))
      atTop (nhds win52TbConst) := by
    rw [Metric.tendsto_atTop]; intro ε hε; have hev := hns_top.eventually ((win52TBSeq_asymp ⟨M, hM⟩).2.1 C hC_nn (ε / 2) (by linarith only [hε]))
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hev.and hmu_le_LC)
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq]; exact lt_of_le_of_lt ((hK k hk).1 (hK k hk).2) (by linarith only [hε])
  have hlogTa_lim : Tendsto (fun k : ℕ =>
      Real.log (1 + win52TASeq A' (ns k) / win52MuASeq A' (ns k)) / Real.log (ns k : ℝ))
      atTop (nhds (1 / 2 : ℝ)) := by
    have hc_lim : Tendsto (fun k : ℕ =>
        (win52TASeq A' (ns k) / win52TBSeq A' (ns k))
        * (win52TBSeq A' (ns k) / (Real.sqrt (ns k : ℝ) * (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k)))))
        / (win52MuASeq A' (ns k) / (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k)))))
        atTop (nhds (Real.exp (-2 : ℝ) * win52TbConst / r)) :=
      (hTaTb_lim.mul hTb_lim).div hphase hr.ne'
    let c0 : ℝ := Real.exp (-2 : ℝ) * win52TbConst / r; have hc0_pos : 0 < c0 := div_pos (mul_pos (Real.exp_pos _) win52TbConst_pos) hr
    have hlo : Tendsto (fun k : ℕ => (1 / 2 : ℝ) + Real.log (c0 / 2) / Real.log (ns k : ℝ)) atTop (nhds (1 / 2 : ℝ)) := by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (tendsto_const_nhds.div_atTop hL_top)
    have hhi : Tendsto (fun k : ℕ => (1 / 2 : ℝ) + Real.log (2 * c0 + 1) / Real.log (ns k : ℝ)) atTop (nhds (1 / 2 : ℝ)) := by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (tendsto_const_nhds.div_atTop hL_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hc_lim.eventually (Ioi_mem_nhds (by linarith only [hc0_pos] : c0 / 2 < c0)), hns_top.eventually (win52_pqH_eventually ⟨M, hM⟩), hns_top.eventually (win52AlphaPlusSeq_spec ⟨M, hM⟩),
        hTb_lim.eventually (Ioi_mem_nhds (by linarith only [win52TbConst_pos] : win52TbConst / 2 < win52TbConst))] with k hck hbase hspec htb
      have hL_pos : 0 < Real.log (ns k : ℝ) := by linarith only [hbase.2.1]
      have hn_pos : (0 : ℝ) < (ns k : ℝ) := Nat.cast_pos.mpr (by omega); have hsqn_pos : 0 < Real.sqrt (ns k : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hmu_pos : 0 < win52MuASeq A' (ns k) := lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith only [hbase.2.1]))) hspec.2.1
      have hTb_pos : 0 < win52TBSeq A' (ns k) := by have h1 := (lt_div_iff₀ (mul_pos hsqn_pos (Real.rpow_pos_of_pos hL_pos _))).mp htb; exact lt_trans (mul_pos (div_pos win52TbConst_pos two_pos) (mul_pos hsqn_pos (Real.rpow_pos_of_pos hL_pos _))) h1
      have hrew : win52TASeq A' (ns k) / win52MuASeq A' (ns k)
          = ((win52TASeq A' (ns k) / win52TBSeq A' (ns k)) * (win52TBSeq A' (ns k) / (Real.sqrt (ns k : ℝ) * (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k)))))
              / (win52MuASeq A' (ns k) / (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k))))) * Real.sqrt (ns k : ℝ) := by
        field_simp [hmu_pos.ne', hTb_pos.ne', hsqn_pos.ne', (Real.rpow_pos_of_pos hL_pos _).ne']
      have hge : (c0 / 2) * Real.sqrt (ns k : ℝ) ≤ 1 + win52TASeq A' (ns k) / win52MuASeq A' (ns k) := by rw [hrew]; linarith only [mul_le_mul_of_nonneg_right hck.le hsqn_pos.le]
      have hlog := Real.log_le_log (by positivity) hge; rw [Real.log_mul (by positivity) hsqn_pos.ne', Real.log_sqrt hn_pos.le] at hlog; rw [le_div_iff₀ hL_pos]
      linarith only [hlog, show ((1 / 2 : ℝ) + Real.log (c0 / 2) / Real.log (ns k : ℝ)) * Real.log (ns k : ℝ) = Real.log (c0 / 2) + Real.log (ns k : ℝ) / 2 by field_simp [hL_pos.ne']; ring]
    · filter_upwards [hc_lim.eventually (Iio_mem_nhds (by linarith only [hc0_pos] : c0 < 2 * c0)), hns_top.eventually (win52_pqH_eventually ⟨M, hM⟩), hns_top.eventually (win52AlphaPlusSeq_spec ⟨M, hM⟩),
        hTb_lim.eventually (Ioi_mem_nhds (by linarith only [win52TbConst_pos] : win52TbConst / 2 < win52TbConst))] with k hck hbase hspec htb
      have hL_pos : 0 < Real.log (ns k : ℝ) := (by linarith only [hbase.2.1]); have hn_pos : (0 : ℝ) < (ns k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt (ns k : ℝ) := by rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast (by omega : 1 ≤ ns k)
      have hsqn_pos : 0 < Real.sqrt (ns k : ℝ) := by linarith only [hsqn_ge1]
      have hmu_pos : 0 < win52MuASeq A' (ns k) := lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith only [hbase.2.1]))) hspec.2.1
      have hTb_pos : 0 < win52TBSeq A' (ns k) := by have h1 := (lt_div_iff₀ (mul_pos hsqn_pos (Real.rpow_pos_of_pos hL_pos _))).mp htb; exact lt_trans (mul_pos (div_pos win52TbConst_pos two_pos) (mul_pos hsqn_pos (Real.rpow_pos_of_pos hL_pos _))) h1
      have hrew : win52TASeq A' (ns k) / win52MuASeq A' (ns k)
          = ((win52TASeq A' (ns k) / win52TBSeq A' (ns k)) * (win52TBSeq A' (ns k) / (Real.sqrt (ns k : ℝ) * (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k)))))
              / (win52MuASeq A' (ns k) / (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k))))) * Real.sqrt (ns k : ℝ) := by
        field_simp [hmu_pos.ne', hTb_pos.ne', hsqn_pos.ne', (Real.rpow_pos_of_pos hL_pos _).ne']
      have hle : 1 + win52TASeq A' (ns k) / win52MuASeq A' (ns k) ≤ (2 * c0 + 1) * Real.sqrt (ns k : ℝ) := by rw [hrew]; nlinarith only [mul_le_mul_of_nonneg_right hck.le hsqn_pos.le, hsqn_ge1]
      have hTa_nn : 0 ≤ win52TASeq A' (ns k) / win52MuASeq A' (ns k) := by
        apply div_nonneg _ hmu_pos.le; unfold win52TASeq win52TSeq
        have hs0_pos : 0 < win52S0Seq A' (ns k) := (saddleS0_spec hbase.2.2.2.2.2.1 hbase.1).1; have hH_pos : 0 < win52HSeq A' (ns k) := hbase.2.2.2.2.2.1; positivity
      have hlog := Real.log_le_log (by linarith only [hTa_nn]) hle; rw [Real.log_mul (by positivity) hsqn_pos.ne', Real.log_sqrt hn_pos.le] at hlog; rw [div_le_iff₀ hL_pos]
      linarith only [hlog, show ((1 / 2 : ℝ) + Real.log (2 * c0 + 1) / Real.log (ns k : ℝ)) * Real.log (ns k : ℝ) = Real.log (2 * c0 + 1) + Real.log (ns k : ℝ) / 2 by field_simp [hL_pos.ne']; ring]
  have hTbMuB_pos : ∀ᶠ k : ℕ in atTop, 0 < win52TBSeq A' (ns k) / win52MuBSeq A' (ns k) := by
    filter_upwards [hns_top.eventually (win52_pqH_eventually ⟨M, hM⟩), hns_top.eventually (win52AlphaPlusSeq_spec ⟨M, hM⟩), hMuB_lim.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) < 2 * Real.exp 2)),
      hTb_lim.eventually (Ioi_mem_nhds (by linarith only [win52TbConst_pos] : win52TbConst / 2 < win52TbConst))] with k hbase hspec hmub htb
    have hL_pos : 0 < Real.log (ns k : ℝ) := by linarith only [hbase.2.1]
    have hn_pos : (0 : ℝ) < (ns k : ℝ) := Nat.cast_pos.mpr (by omega); have hmu_pos : 0 < win52MuASeq A' (ns k) := lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith only [hbase.2.1]))) hspec.2.1
    have hTb_pos : 0 < win52TBSeq A' (ns k) := by
      have h1 := (lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hn_pos) (Real.rpow_pos_of_pos hL_pos _))).mp htb
      exact lt_trans (mul_pos (div_pos win52TbConst_pos two_pos) (mul_pos (Real.sqrt_pos.mpr hn_pos) (Real.rpow_pos_of_pos hL_pos _))) h1
    have hMuB_pos : 0 < win52MuBSeq A' (ns k) := (div_pos_iff_of_pos_right (by positivity : 0 < (ns k : ℝ) * win52MuASeq A' (ns k) / (Real.log (ns k : ℝ)) ^ 2)).mp hmub; exact div_pos hTb_pos hMuB_pos
  have hTbMuB_zero : Tendsto (fun k : ℕ => win52TBSeq A' (ns k) / win52MuBSeq A' (ns k)) atTop (nhds 0) := by
    have hL2_sqn : Tendsto (fun k : ℕ => (Real.log (ns k : ℝ)) ^ 2 / Real.sqrt (ns k : ℝ)) atTop (nhds 0) := by
      have h := (tendsto_log_pow_div_rpow_zero 2 (α := (1 / 2 : ℝ)) (by norm_num)).comp hns_top
      refine h.congr' ?_
      filter_upwards [hns_top.eventually_ge_atTop 1] with k _; simp [Real.sqrt_eq_rpow]
    have hprod := (hTb_lim.div (hMuB_lim.mul hphase) (by positivity)).mul hL2_sqn; rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hns_top.eventually (win52_pqH_eventually ⟨M, hM⟩), hns_top.eventually (win52AlphaPlusSeq_spec ⟨M, hM⟩)] with k hbase hspec
    have hL_pos : 0 < Real.log (ns k : ℝ) := by linarith only [hbase.2.1]
    have hn_pos : (0 : ℝ) < (ns k : ℝ) := Nat.cast_pos.mpr (by omega); have hmu_ne : win52MuASeq A' (ns k) ≠ 0 := (lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith only [hbase.2.1]))) hspec.2.1).ne'
    simp only [Pi.div_apply, Function.comp_apply]; field_simp [hL_pos.ne', hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne', hmu_ne, (Real.rpow_pos_of_pos hL_pos _).ne']; rw [Real.sq_sqrt hn_pos.le]
  have hlogTb_lim := tendsto_log_one_add_div_self hTbMuB_pos hTbMuB_zero
  have ht1_lim : Tendsto (fun k : ℕ =>
      (win52MuASeq A' (ns k) / (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k))))
      * ((Real.log (1 + win52TASeq A' (ns k) / win52MuASeq A' (ns k)) / Real.log (ns k : ℝ)) ^ 2 / (win52DSeq A' (ns k) / (Real.log (ns k : ℝ)) ^ 3) ^ 2)) atTop (nhds r) := by
    have h := hphase.mul ((hlogTa_lim.pow 2).div (hD_lim.pow 2) (by norm_num)); norm_num at h; exact h
  have ht2_lim : Tendsto (fun k : ℕ =>
      (Real.log (1 + win52TBSeq A' (ns k) / win52MuBSeq A' (ns k)) / (win52TBSeq A' (ns k) / win52MuBSeq A' (ns k))) ^ 2
      * (win52TBSeq A' (ns k) / (Real.sqrt (ns k : ℝ) * (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k))))) ^ 2
      / ((win52MuBSeq A' (ns k) / ((ns k : ℝ) * win52MuASeq A' (ns k) / (Real.log (ns k : ℝ)) ^ 2)) * (win52MuASeq A' (ns k) / (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k))))
        * (win52DSeq A' (ns k) / (Real.log (ns k : ℝ)) ^ 3) ^ 2))
      atTop (nhds (win52K / r)) := by
    have h := ((hlogTb_lim.pow 2).mul (hTb_lim.pow 2)).div ((hMuB_lim.mul hphase).mul (hD_lim.pow 2)) (by positivity); rw [one_pow, one_mul, win52TbConst_sq_div_const r] at h; exact h
  refine (ht1_lim.add ht2_lim).congr' ?_
  filter_upwards [hns_top.eventually (win52_pqH_eventually ⟨M, hM⟩), hns_top.eventually (win52AlphaPlusSeq_spec ⟨M, hM⟩), hTbMuB_pos, hD_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)),
    hMuB_lim.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) < 2 * Real.exp 2)), h20] with k hbase hspec htb_pos hDpos hmub _
  have hL_pos : 0 < Real.log (ns k : ℝ) := by linarith only [hbase.2.1]
  have hn_pos : (0 : ℝ) < (ns k : ℝ) := Nat.cast_pos.mpr (by omega); have hmu_pos : 0 < win52MuASeq A' (ns k) := lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith only [hbase.2.1]))) hspec.2.1
  have hmu_ne : win52MuASeq A' (ns k) ≠ 0 := hmu_pos.ne'
  have hMuB_pos : 0 < win52MuBSeq A' (ns k) := (div_pos_iff_of_pos_right (by positivity : 0 < (ns k : ℝ) * win52MuASeq A' (ns k) / (Real.log (ns k : ℝ)) ^ 2)).mp hmub
  have hTb_ne : win52TBSeq A' (ns k) ≠ 0 := fun h0 => by rw [h0, zero_div] at htb_pos; exact lt_irrefl 0 htb_pos
  have hD_ne : win52DSeq A' (ns k) ≠ 0 := ((div_pos_iff_of_pos_right (pow_pos hL_pos 3)).mp (lt_trans (by norm_num) hDpos)).ne'
  have hLd4 : (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k)) - 4) = (Real.log (ns k : ℝ)) ^ (win52DPrime (A' (ns k))) / (Real.log (ns k : ℝ)) ^ 4 := by rw [Real.rpow_sub hL_pos, show (Real.log (ns k : ℝ)) ^ (4 : ℝ) = (Real.log (ns k : ℝ)) ^ (4 : ℕ) from Real.rpow_natCast _ 4]
  unfold win52SigmaTotSqSeq win52ASqSeq; rw [hLd4]; field_simp [hL_pos.ne', hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne', hmu_ne, hMuB_pos.ne', hTb_ne, hD_ne, (Real.rpow_pos_of_pos hL_pos _).ne']
  rw [Real.sq_sqrt hn_pos.le]; ring

/-- Constant-`A'` specialization of `win52SigmaTotSq_trough_limit`. -/
theorem win52SigmaTotSq_trough_limit_const {A' : ℝ} (h20 : 20 ≤ A')
    {ns : ℕ → ℕ} (hns : StrictMono ns) {r : ℝ} (hr : 0 < r)
    (hphase : Tendsto (fun k : ℕ =>
      win52MuA A' (ns k) / (Real.log (ns k : ℝ)) ^ (win52DPrime A')) atTop (nhds r)) :
    Tendsto (fun k : ℕ =>
      win52SigmaTotSq A' (ns k) / (Real.log (ns k : ℝ)) ^ (win52DPrime A' - 4))
      atTop (nhds (win52Profile r)) :=
  win52SigmaTotSq_trough_limit ⟨|A'|, Eventually.of_forall (fun _ => le_rfl)⟩ hns hr
    (Eventually.of_forall (fun _ => h20)) hphase

/-- Shared large-`μ` lower bound: whenever `n^{1/4} < μ_a`, the first term alone gives
`σ_tot^2 ≥ min 1 c3 * L^{d' - 4} * log L` (diverging faster than `L^{d' - 4}`). -/
private lemma win52SigmaTotSq_large_mu_lower {A' : ℕ → ℝ}
    (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M)
    (h20 : ∀ᶠ n : ℕ in atTop, 20 ≤ A' n) :
    let c3 : ℝ := (Real.exp (-2 : ℝ) * win52TbConst) ^ 2 / (768 * Real.exp 2)
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 4 : ℝ) < win52MuASeq A' n →
      min 1 c3 * (Real.log (n : ℝ)) ^ (win52DPrime (A' n) - 4) * Real.log (Real.log (n : ℝ))
        ≤ win52SigmaTotSqSeq A' n := by
  intro c3
  obtain ⟨M, hM⟩ := hA'; let B : ℝ := max M 0 / 8 + 10; have hTbC := win52TbConst_pos; have hc3_pos : 0 < c3 := div_pos (sq_pos_of_pos (mul_pos (Real.exp_pos _) hTbC)) (by positivity)
  filter_upwards [win52_pqH_eventually ⟨M, hM⟩, win52AlphaPlusSeq_spec ⟨M, hM⟩, hM, h20, (win52TBSeq_asymp ⟨M, hM⟩).1 (1 / 2) (by norm_num), win52MuASeq_upper_bound ⟨M, hM⟩,
    (win52TBSeq_asymp ⟨M, hM⟩).2.2.eventually (Ioi_mem_nhds (by linarith [Real.exp_pos (-2 : ℝ)] : Real.exp (-2 : ℝ) / 2 < Real.exp (-2 : ℝ))),
    (win52DSeq_div_cube_log_tendsto ⟨M, hM⟩).eventually (Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)),
    (tendsto_log_rpow_div_rpow_zero (B + 7) (1 / 4 : ℝ) (by norm_num)).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with
    n hbase hspec hAn hA20 hTb hMuA hTa hD_ioo hLB4 hcase1
  rcases hbase with ⟨hn2, hL100, _, hp_lt, _, _, _, _⟩; set L := Real.log (n : ℝ); set l := Real.log L; set d' := win52DPrime (A' n)
  have hL_pos : 0 < L := by linarith only [hL100]
  have hl_ge4 : (4 : ℝ) ≤ l := log_ge_four_of_ge_100 hL100; have hl_leL : l ≤ L := le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith only [hL_pos])
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hd'_nn : 0 ≤ d' := by dsimp only [d', win52DPrime]; linarith only [hA20]
  have hd'_leB : d' ≤ B := by dsimp only [d', win52DPrime, B]; linarith only [le_trans (le_abs_self (A' n)) (le_trans hAn (le_max_left M 0))]
  have hmu_pos : 0 < win52MuASeq A' n := lt_of_lt_of_le (one_div_pos.mpr (by linarith only [hl_ge4])) hspec.2.1
  have hD_pos : 0 < win52DSeq A' n := (div_pos_iff_of_pos_right (pow_pos hL_pos 3)).mp (lt_trans (by norm_num) hD_ioo.1)
  have hD2_le : (win52DSeq A' n) ^ 2 ≤ L ^ 6 := by
    have hD_le : win52DSeq A' n ≤ L ^ 3 := by have := ((div_lt_iff₀ (pow_pos hL_pos 3)).mp hD_ioo.2).le; linarith only [this]
    have := pow_le_pow_left₀ hD_pos.le hD_le 2; rwa [← pow_mul] at this
  have hT2_nn : 0 ≤ win52MuBSeq A' n * (Real.log (1 + win52TBSeq A' n / win52MuBSeq A' n)) ^ 2 / (win52DSeq A' n) ^ 2 := by
    have hMuB_nn : 0 ≤ win52MuBSeq A' n := (by unfold win52MuBSeq win52MuSeq; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith only [hp_lt]) _)); positivity
  have hsig_eq : win52SigmaTotSqSeq A' n = win52MuASeq A' n * (Real.log (1 + win52TASeq A' n / win52MuASeq A' n)) ^ 2 / (win52DSeq A' n) ^ 2
      + win52MuBSeq A' n * (Real.log (1 + win52TBSeq A' n / win52MuBSeq A' n)) ^ 2 / (win52DSeq A' n) ^ 2 := by
    unfold win52SigmaTotSqSeq win52ASqSeq; rw [add_div]
  rw [hsig_eq]
  by_cases hcase2 : win52MuASeq A' n ≤ win52TASeq A' n
  · have hlog2 : (1 / 2 : ℝ) ≤ Real.log (1 + win52TASeq A' n / win52MuASeq A' n) := by
      have h1 : (2 : ℝ) ≤ 1 + win52TASeq A' n / win52MuASeq A' n := by linarith only [(one_le_div hmu_pos).mpr hcase2]
      exact le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) h1)
    have hLB : 16 * L ^ (B + 7) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by have := (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))).mp hLB4; linarith only [this]
    have hLd7 : L ^ (d' - 4) * l * L ^ 6 ≤ L ^ (B + 7) := by
      have h1 : L ^ (d' - 4) * l * L ^ 6 ≤ L ^ (d' - 4) * L ^ 7 := by
        have h := mul_le_mul_of_nonneg_left hl_leL (show 0 ≤ L ^ (d' - 4) * L ^ 6 by positivity)
        linarith only [h, show L ^ (d' - 4) * l * L ^ 6 = L ^ (d' - 4) * L ^ 6 * l by ring, show L ^ (d' - 4) * L ^ 6 * L = L ^ (d' - 4) * L ^ 7 by ring]
      have h2 : L ^ (d' - 4) * L ^ 7 = L ^ (d' + 3) := by rw [← Real.rpow_natCast L 7, ← Real.rpow_add hL_pos]; congr 1; push_cast; ring
      exact le_trans h1 (h2 ▸ Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by linarith only [hd'_leB]))
    have ht1 : L ^ (d' - 4) * l ≤ win52MuASeq A' n * (Real.log (1 + win52TASeq A' n / win52MuASeq A' n)) ^ 2 / (win52DSeq A' n) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by norm_num) hlog2 2
      have hnum : L ^ (d' - 4) * l * L ^ 6 ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 2 := by
        have hnn : 0 ≤ L ^ (B + 7) := (by positivity); linarith only [hLB, hLd7, hnn]
      calc L ^ (d' - 4) * l = L ^ (d' - 4) * l * L ^ 6 / L ^ 6 := by field_simp [hL_pos.ne']
        _ ≤ ((n : ℝ) ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 2) / L ^ 6 := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ win52MuASeq A' n * (Real.log (1 + win52TASeq A' n / win52MuASeq A' n)) ^ 2 / L ^ 6 := div_le_div_of_nonneg_right (mul_le_mul hcase1.le hsq (by positivity) hmu_pos.le) (by positivity)
        _ ≤ win52MuASeq A' n * (Real.log (1 + win52TASeq A' n / win52MuASeq A' n)) ^ 2 / (win52DSeq A' n) ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hD_pos) hD2_le
    have hm1 : min 1 c3 ≤ 1 := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hm1 (show 0 ≤ L ^ (d' - 4) * l by positivity)
    rw [one_mul] at hmul; linarith only [ht1, hT2_nn, hmul, show min 1 c3 * L ^ (d' - 4) * l = min 1 c3 * (L ^ (d' - 4) * l) by ring]
  · push Not at hcase2
    have hTb_lo : (1 / 2 : ℝ) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d') ≤ win52TBSeq A' n := by have h := (le_div_iff₀ (mul_pos hsqn_pos (Real.rpow_pos_of_pos hL_pos d'))).mp hTb.1; linarith only [h]
    have hTb_pos : 0 < win52TBSeq A' n := lt_of_lt_of_le (by positivity) hTb_lo
    have hTa_lo : (Real.exp (-2 : ℝ) / 4) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d') ≤ win52TASeq A' n := by
      have h1 : (Real.exp (-2 : ℝ) / 2) * win52TBSeq A' n ≤ win52TASeq A' n := ((lt_div_iff₀ hTb_pos).mp hTa).le
      have h2 := mul_le_mul_of_nonneg_left hTb_lo (show 0 ≤ Real.exp (-2 : ℝ) / 2 by positivity)
      linarith only [h1, h2, show (Real.exp (-2 : ℝ) / 2) * ((1 / 2 : ℝ) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d')) = (Real.exp (-2 : ℝ) / 4) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d') by ring]
    have hTa_pos : 0 < win52TASeq A' n := lt_of_lt_of_le (by positivity) hTa_lo
    have hlogTa : (1 / 2 : ℝ) * (win52TASeq A' n / win52MuASeq A' n) ≤ Real.log (1 + win52TASeq A' n / win52MuASeq A' n) := by have hquad := le_log_one_add_quad (div_nonneg hTa_pos.le hmu_pos.le); nlinarith only [hquad, (div_le_one hmu_pos).mpr hcase2.le, div_nonneg hTa_pos.le hmu_pos.le]
    have hTa2 : (Real.exp (-2 : ℝ) * win52TbConst) ^ 2 / 16 * ((n : ℝ) * L ^ (2 * d')) ≤ (win52TASeq A' n) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hTa_lo 2
      have h2 : (Real.sqrt (n : ℝ) * L ^ d') ^ 2 = (n : ℝ) * L ^ (2 * d') := by rw [mul_pow, Real.sq_sqrt hn_pos.le, ← Real.rpow_natCast (L ^ d') 2, ← Real.rpow_mul hL_pos.le]; congr 2; push_cast; ring
      rw [show ((Real.exp (-2 : ℝ) / 4) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d')) ^ 2 = (Real.exp (-2 : ℝ) * win52TbConst) ^ 2 / 16 * (Real.sqrt (n : ℝ) * L ^ d') ^ 2 by ring, h2] at h1
      exact h1
    have hdiv : c3 * L ^ (2 * d' - 4) * l ≤ (1 / 4 : ℝ) * (win52TASeq A' n) ^ 2 / (win52MuASeq A' n * L ^ 6) := by
      rw [le_div_iff₀ (by positivity)]
      have hLd : L ^ (2 * d' - 4) = L ^ (2 * d') / L ^ 4 := (by rw [Real.rpow_sub hL_pos, show L ^ (4 : ℝ) = L ^ (4 : ℕ) from Real.rpow_natCast L 4]); rw [hLd]
      have hmul1 : c3 * (L ^ (2 * d') / L ^ 4) * l * (win52MuASeq A' n * L ^ 6) ≤ c3 * (L ^ (2 * d') / L ^ 4) * l * ((3 * Real.exp 2 * (n : ℝ) / (L ^ 2 * l)) * L ^ 6) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMuA (by positivity)) (by positivity)
      have hrew : c3 * (L ^ (2 * d') / L ^ 4) * l * ((3 * Real.exp 2 * (n : ℝ) / (L ^ 2 * l)) * L ^ 6) = (1 / 256 : ℝ) * (Real.exp (-2 : ℝ) * win52TbConst) ^ 2 * ((n : ℝ) * L ^ (2 * d')) := by dsimp only [c3]; field_simp [hL_pos.ne', (show l ≠ 0 by linarith only [hl_ge4]), (Real.exp_pos 2).ne']; ring
      have hmul2 := mul_le_mul_of_nonneg_left hTa2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith only [hmul1, hrew, hmul2, show (1 / 4 : ℝ) * ((Real.exp (-2 : ℝ) * win52TbConst) ^ 2 / 16 * ((n : ℝ) * L ^ (2 * d')))
          = (1 / 64 : ℝ) * (Real.exp (-2 : ℝ) * win52TbConst) ^ 2 * ((n : ℝ) * L ^ (2 * d')) by ring,
        show 0 ≤ (Real.exp (-2 : ℝ) * win52TbConst) ^ 2 * ((n : ℝ) * L ^ (2 * d')) by positivity]
    have hLd_cmp : L ^ (d' - 4) ≤ L ^ (2 * d' - 4) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by linarith only [hd'_nn])
    have ht1 : c3 * L ^ (d' - 4) * l ≤ win52MuASeq A' n * (Real.log (1 + win52TASeq A' n / win52MuASeq A' n)) ^ 2 / (win52DSeq A' n) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hlogTa 2
      calc c3 * L ^ (d' - 4) * l ≤ c3 * L ^ (2 * d' - 4) * l :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLd_cmp hc3_pos.le) (by linarith only [hl_ge4])
        _ ≤ (1 / 4 : ℝ) * (win52TASeq A' n) ^ 2 / (win52MuASeq A' n * L ^ 6) := hdiv
        _ = win52MuASeq A' n * ((1 / 2 : ℝ) * (win52TASeq A' n / win52MuASeq A' n)) ^ 2 / L ^ 6 := by field_simp [hmu_pos.ne', hL_pos.ne']; ring
        _ ≤ win52MuASeq A' n * (Real.log (1 + win52TASeq A' n / win52MuASeq A' n)) ^ 2 / L ^ 6 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hmu_pos.le) (by positivity)
        _ ≤ win52MuASeq A' n * (Real.log (1 + win52TASeq A' n / win52MuASeq A' n)) ^ 2 / (win52DSeq A' n) ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hD_pos) hD2_le
    have hm2 : min 1 c3 ≤ c3 := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hm2 (show 0 ≤ L ^ (d' - 4) * l by positivity)
    linarith only [ht1, hT2_nn, hmul, show min 1 c3 * L ^ (d' - 4) * l = min 1 c3 * (L ^ (d' - 4) * l) by ring, show c3 * L ^ (d' - 4) * l = c3 * (L ^ (d' - 4) * l) by ring]

/-- **Uniform Lower Bound Across ALL Phases for `A' ≥ 20` (Bounded `A'_n`):**
There exists `c > 0` such that eventually for ALL integers `n` (uniformly over every phase `μ`),
`c * (log n)^((A' n - 52) / 16) ≤ σ_tot(A', n)`. -/
theorem win52SigmaTot_uniform_lower_bound {A' : ℕ → ℝ}
    (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M)
    (h20 : ∀ᶠ n : ℕ in atTop, 20 ≤ A' n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (Real.log (n : ℝ)) ^ ((A' n - 52) / 16 : ℝ) ≤ win52SigmaTotSeq A' n := by
  obtain ⟨M, hM⟩ := hA'; let B : ℝ := max M 0 / 8 + 10; have hTbC := win52TbConst_pos; let c2 : ℝ := win52TbConst ^ 2 / (48 * Real.exp 2)
  let c3 : ℝ := (Real.exp (-2 : ℝ) * win52TbConst) ^ 2 / (768 * Real.exp 2); let c_sq : ℝ := min (2 * Real.sqrt ((1 / 25 : ℝ) * c2)) (min 1 c3)
  have hc2_pos : 0 < c2 := div_pos (sq_pos_of_pos hTbC) (by positivity); have hc3_pos : 0 < c3 := div_pos (sq_pos_of_pos (mul_pos (Real.exp_pos _) hTbC)) (by positivity)
  have hcsq_pos : 0 < c_sq := lt_min (by positivity) (lt_min one_pos hc3_pos)
  refine ⟨Real.sqrt c_sq, Real.sqrt_pos.mpr hcsq_pos, ?_⟩
  filter_upwards [win52_pqH_eventually ⟨M, hM⟩, win52AlphaPlusSeq_spec ⟨M, hM⟩, hM, h20, (win52TBSeq_asymp ⟨M, hM⟩).1 (1 / 2) (by norm_num), win52SigmaTotSq_large_mu_lower ⟨M, hM⟩ h20,
    (win52TBSeq_asymp ⟨M, hM⟩).2.2.eventually (Ioi_mem_nhds (by linarith [Real.exp_pos (-2 : ℝ)] : Real.exp (-2 : ℝ) / 2 < Real.exp (-2 : ℝ))),
    (win52MuBSeq_asymp ⟨M, hM⟩).eventually (Ioo_mem_nhds (by linarith [Real.add_one_le_exp (2 : ℝ)] : (1 : ℝ) < 2 * Real.exp 2) (by linarith [Real.exp_pos 2] : 2 * Real.exp 2 < 3 * Real.exp 2)),
    (win52DSeq_div_cube_log_tendsto ⟨M, hM⟩).eventually (Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)),
    (tendsto_log_rpow_div_rpow_zero (B + 4) (1 / 2 : ℝ) (by norm_num)).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (100 * (Real.exp 2 + 1) * win52TbConst))),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 / (Real.exp (-2 : ℝ) * win52TbConst))] with
    n hbase hspec hAn hA20 hTb hlarge hTa hMuB_ioo hD_ioo hLB2 hn20
  rcases hbase with ⟨hn2, hL100, _, _, _, _, _, _⟩; set L := Real.log (n : ℝ); set l := Real.log L; set d' := win52DPrime (A' n)
  have hL_pos : 0 < L := by linarith only [hL100]
  have hl_ge4 : (4 : ℝ) ≤ l := log_ge_four_of_ge_100 hL100; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hd'_nn : 0 ≤ d' := by dsimp only [d', win52DPrime]; linarith only [hA20]
  have hd'_leB : d' ≤ B := by dsimp only [d', win52DPrime, B]; linarith only [le_trans (le_abs_self (A' n)) (le_trans hAn (le_max_left M 0))]
  have hsq_bound : c_sq * L ^ (d' - 4) ≤ win52SigmaTotSqSeq A' n := by
    by_cases hcase1 : win52MuASeq A' n ≤ (n : ℝ) ^ (1 / 4 : ℝ)
    · have hmu_pos : 0 < win52MuASeq A' n := lt_of_lt_of_le (one_div_pos.mpr (by linarith only [hl_ge4])) hspec.2.1
      have hD_pos : 0 < win52DSeq A' n := (div_pos_iff_of_pos_right (pow_pos hL_pos 3)).mp (lt_trans (by norm_num) hD_ioo.1)
      have hD2_le : (win52DSeq A' n) ^ 2 ≤ L ^ 6 := by
        have hD_le : win52DSeq A' n ≤ L ^ 3 := by have := ((div_lt_iff₀ (pow_pos hL_pos 3)).mp hD_ioo.2).le; linarith only [this]
        have := pow_le_pow_left₀ hD_pos.le hD_le 2; rwa [← pow_mul] at this
      have hTb_lo : (1 / 2 : ℝ) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d') ≤ win52TBSeq A' n := by have h := (le_div_iff₀ (mul_pos hsqn_pos (Real.rpow_pos_of_pos hL_pos d'))).mp hTb.1; linarith only [h]
      have hTb_hi : win52TBSeq A' n ≤ (Real.exp 2 + 1 / 2) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d') := by have h := (div_le_iff₀ (mul_pos hsqn_pos (Real.rpow_pos_of_pos hL_pos d'))).mp hTb.2; linarith only [h]
      have hTb_pos : 0 < win52TBSeq A' n := lt_of_lt_of_le (by positivity) hTb_lo
      have hTa_lo : (Real.exp (-2 : ℝ) / 4) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d') ≤ win52TASeq A' n := by
        have h1 : (Real.exp (-2 : ℝ) / 2) * win52TBSeq A' n ≤ win52TASeq A' n := ((lt_div_iff₀ hTb_pos).mp hTa).le
        have h2 := mul_le_mul_of_nonneg_left hTb_lo (show 0 ≤ Real.exp (-2 : ℝ) / 2 by positivity)
        linarith only [h1, h2, show (Real.exp (-2 : ℝ) / 2) * ((1 / 2 : ℝ) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d')) = (Real.exp (-2 : ℝ) / 4) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d') by ring]
      have hMuB_pos : 0 < win52MuBSeq A' n := (div_pos_iff_of_pos_right (by positivity : 0 < (n : ℝ) * win52MuASeq A' n / L ^ 2)).mp (lt_trans zero_lt_one hMuB_ioo.1)
      have hMuB_hi : win52MuBSeq A' n ≤ 3 * Real.exp 2 * (n : ℝ) * win52MuASeq A' n / L ^ 2 := by
        have h := ((div_lt_iff₀ (by positivity : 0 < (n : ℝ) * win52MuASeq A' n / L ^ 2)).mp hMuB_ioo.2).le
        linarith only [h, show 3 * Real.exp 2 * ((n : ℝ) * win52MuASeq A' n / L ^ 2) = 3 * Real.exp 2 * (n : ℝ) * win52MuASeq A' n / L ^ 2 by ring]
      have hlogTa : L / 5 ≤ Real.log (1 + win52TASeq A' n / win52MuASeq A' n) := by
        have hrat : (n : ℝ) ^ (1 / 5 : ℝ) ≤ win52TASeq A' n / win52MuASeq A' n := by
          rw [le_div_iff₀ hmu_pos]; simp only [Function.comp_apply] at hn20
          have hn_split : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) = Real.sqrt (n : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; norm_num
          have h1 := mul_le_mul_of_nonneg_left hcase1 (Real.rpow_nonneg hn_pos.le (1 / 5 : ℝ))
          have h2 : 1 ≤ (Real.exp (-2 : ℝ) / 4) * win52TbConst * (n : ℝ) ^ (1 / 20 : ℝ) := by
            have := (div_le_iff₀ (show 0 < Real.exp (-2 : ℝ) * win52TbConst by positivity)).mp hn20
            linarith only [this, show (Real.exp (-2 : ℝ) / 4) * win52TbConst * (n : ℝ) ^ (1 / 20 : ℝ) = ((n : ℝ) ^ (1 / 20 : ℝ) * (Real.exp (-2 : ℝ) * win52TbConst)) / 4 by ring]
          have h3 : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (Real.exp (-2 : ℝ) / 4) * win52TbConst * Real.sqrt (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.rpow_nonneg hn_pos.le (1 / 5 : ℝ)) (Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ))); rw [mul_one] at this
            calc (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * ((Real.exp (-2 : ℝ) / 4) * win52TbConst * (n : ℝ) ^ (1 / 20 : ℝ)) := this
              _ = (Real.exp (-2 : ℝ) / 4) * win52TbConst * ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ)) := by ring
              _ = (Real.exp (-2 : ℝ) / 4) * win52TbConst * Real.sqrt (n : ℝ) := by rw [hn_split]
          have hLd1 : (1 : ℝ) ≤ L ^ d' := Real.one_le_rpow (by linarith only [hL100]) hd'_nn
          have h4 := mul_le_mul_of_nonneg_left hLd1 (show 0 ≤ (Real.exp (-2 : ℝ) / 4) * win52TbConst * Real.sqrt (n : ℝ) by positivity)
          linarith only [h1, h3, h4, hTa_lo, show (Real.exp (-2 : ℝ) / 4) * win52TbConst * Real.sqrt (n : ℝ) * L ^ d' = (Real.exp (-2 : ℝ) / 4) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d') by ring]
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _)
          (show (n : ℝ) ^ (1 / 5 : ℝ) ≤ 1 + win52TASeq A' n / win52MuASeq A' n by linarith only [hrat])
        rw [Real.log_rpow hn_pos] at hlog; dsimp only [L]; linarith only [hlog]
      have ht1 : (1 / 25 : ℝ) * win52MuASeq A' n / L ^ 4 ≤ win52MuASeq A' n * (Real.log (1 + win52TASeq A' n / win52MuASeq A' n)) ^ 2 / (win52DSeq A' n) ^ 2 := by
        calc (1 / 25 : ℝ) * win52MuASeq A' n / L ^ 4 = win52MuASeq A' n * (L / 5) ^ 2 / L ^ 6 := by field_simp [hL_pos.ne']; ring
          _ ≤ win52MuASeq A' n * (Real.log (1 + win52TASeq A' n / win52MuASeq A' n)) ^ 2 / L ^ 6 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogTa 2) hmu_pos.le) (by positivity)
          _ ≤ win52MuASeq A' n * (Real.log (1 + win52TASeq A' n / win52MuASeq A' n)) ^ 2 / (win52DSeq A' n) ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hD_pos) hD2_le
      have hTbMuB_le1 : win52TBSeq A' n / win52MuBSeq A' n ≤ 1 := by
        have hMuB_lo : (n : ℝ) / (L ^ 2 * l) ≤ win52MuBSeq A' n := by
          have h1 : (n : ℝ) * win52MuASeq A' n / L ^ 2 ≤ win52MuBSeq A' n := by have := ((lt_div_iff₀ (by positivity : 0 < (n : ℝ) * win52MuASeq A' n / L ^ 2)).mp hMuB_ioo.1).le; linarith only [this]
          have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hspec.2.1 hn_pos.le) (sq_nonneg L)
          linarith only [h1, h2, show (n : ℝ) * (1 / l) / L ^ 2 = (n : ℝ) / (L ^ 2 * l) by ring]
        rw [div_le_one hMuB_pos]; have hl_leL : l ≤ L := le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith only [hL_pos])
        have hLd3 : L ^ d' * L ^ 2 * l ≤ L ^ (B + 4) := by
          have h1 : L ^ d' * L ^ 2 * l ≤ L ^ d' * L ^ 3 := by
            have := mul_le_mul_of_nonneg_left hl_leL (show 0 ≤ L ^ d' * L ^ 2 by positivity)
            linarith only [this, show L ^ d' * L ^ 2 * L = L ^ d' * L ^ 3 by ring]
          have h3 : L ^ d' * L ^ 3 = L ^ (d' + 3) := by rw [← Real.rpow_natCast L 3, ← Real.rpow_add hL_pos]; push_cast; rfl
          exact le_trans h1 (h3 ▸ Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by linarith only [hd'_leB]))
        have hLB2' : (Real.exp 2 + 1) * win52TbConst * L ^ (B + 4) ≤ Real.sqrt (n : ℝ) := by
          have h1 : L ^ (B + 4) < (1 / (100 * (Real.exp 2 + 1) * win52TbConst)) * Real.sqrt (n : ℝ) := by have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ))).mp hLB2; rwa [← Real.sqrt_eq_rpow] at h
          have hposC : 0 < 100 * (Real.exp 2 + 1) * win52TbConst := by positivity
          have hrewC : (1 / (100 * (Real.exp 2 + 1) * win52TbConst)) * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) / (100 * (Real.exp 2 + 1) * win52TbConst) := by ring
          have h2 : 100 * (Real.exp 2 + 1) * win52TbConst * L ^ (B + 4) ≤ Real.sqrt (n : ℝ) := by
            have h1' : L ^ (B + 4) < Real.sqrt (n : ℝ) / (100 * (Real.exp 2 + 1) * win52TbConst) := (by linarith only [h1, hrewC]); have h1'' := (lt_div_iff₀ hposC).mp h1'
            linarith only [h1'', show L ^ (B + 4) * (100 * (Real.exp 2 + 1) * win52TbConst) = 100 * (Real.exp 2 + 1) * win52TbConst * L ^ (B + 4) by ring]
          have hnn : 0 ≤ (Real.exp 2 + 1) * win52TbConst * L ^ (B + 4) := (by positivity); linarith only [h2, hnn]
        have hstep : (Real.exp 2 + 1 / 2) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d') * (L ^ 2 * l) ≤ (n : ℝ) := by
          have h1 : (Real.exp 2 + 1 / 2) * win52TbConst * (L ^ d' * L ^ 2 * l) ≤ Real.sqrt (n : ℝ) := by
            have ha := mul_le_mul_of_nonneg_left hLd3 (show 0 ≤ (Real.exp 2 + 1 / 2) * win52TbConst by positivity)
            have hb : (Real.exp 2 + 1 / 2) * win52TbConst * L ^ (B + 4) ≤ (Real.exp 2 + 1) * win52TbConst * L ^ (B + 4) := by nlinarith only [hTbC, Real.rpow_pos_of_pos hL_pos (B + 4)]
            linarith only [ha, hb, hLB2']
          have h2 := mul_le_mul_of_nonneg_left h1 hsqn_pos.le; rw [Real.mul_self_sqrt hn_pos.le] at h2
          linarith only [h2, show (Real.exp 2 + 1 / 2) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d') * (L ^ 2 * l) = Real.sqrt (n : ℝ) * ((Real.exp 2 + 1 / 2) * win52TbConst * (L ^ d' * L ^ 2 * l)) by ring]
        exact le_trans hTb_hi (le_trans ((le_div_iff₀ (show 0 < L ^ 2 * l by positivity)).mpr hstep) hMuB_lo)
      have hlogTb : (1 / 2 : ℝ) * (win52TBSeq A' n / win52MuBSeq A' n) ≤ Real.log (1 + win52TBSeq A' n / win52MuBSeq A' n) := by have hquad := le_log_one_add_quad (div_nonneg hTb_pos.le hMuB_pos.le); nlinarith only [hquad, hTbMuB_le1, div_nonneg hTb_pos.le hMuB_pos.le]
      have ht2 : c2 * L ^ (2 * d' - 4) / win52MuASeq A' n ≤ win52MuBSeq A' n * (Real.log (1 + win52TBSeq A' n / win52MuBSeq A' n)) ^ 2 / (win52DSeq A' n) ^ 2 := by
        have hTb2 : (1 / 4 : ℝ) * win52TbConst ^ 2 * ((n : ℝ) * L ^ (2 * d')) ≤ (win52TBSeq A' n) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hTb_lo 2
          have h2 : (Real.sqrt (n : ℝ) * L ^ d') ^ 2 = (n : ℝ) * L ^ (2 * d') := by rw [mul_pow, Real.sq_sqrt hn_pos.le, ← Real.rpow_natCast (L ^ d') 2, ← Real.rpow_mul hL_pos.le]; congr 2; push_cast; ring
          rw [show ((1 / 2 : ℝ) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ d')) ^ 2 = (1 / 4 : ℝ) * win52TbConst ^ 2 * (Real.sqrt (n : ℝ) * L ^ d') ^ 2 by ring, h2] at h1
          exact h1
        have hdiv : c2 * L ^ (2 * d' - 4) / win52MuASeq A' n ≤ (1 / 4 : ℝ) * (win52TBSeq A' n) ^ 2 / (win52MuBSeq A' n * L ^ 6) := by
          rw [div_le_div_iff₀ hmu_pos (by positivity)]
          have hLd : L ^ (2 * d' - 4) = L ^ (2 * d') / L ^ 4 := (by rw [Real.rpow_sub hL_pos, show L ^ (4 : ℝ) = L ^ (4 : ℕ) from Real.rpow_natCast L 4]); rw [hLd]
          have hmul1 : c2 * (L ^ (2 * d') / L ^ 4) * (win52MuBSeq A' n * L ^ 6) ≤ c2 * (L ^ (2 * d') / L ^ 4) * ((3 * Real.exp 2 * (n : ℝ) * win52MuASeq A' n / L ^ 2) * L ^ 6) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMuB_hi (by positivity)) (by positivity)
          have hrew : c2 * (L ^ (2 * d') / L ^ 4) * ((3 * Real.exp 2 * (n : ℝ) * win52MuASeq A' n / L ^ 2) * L ^ 6) = (1 / 16 : ℝ) * win52TbConst ^ 2 * ((n : ℝ) * L ^ (2 * d')) * win52MuASeq A' n := by dsimp only [c2]; field_simp [hL_pos.ne', (Real.exp_pos 2).ne']; ring
          have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTb2 (by norm_num : (0 : ℝ) ≤ 1 / 4)) hmu_pos.le
          linarith only [hmul1, hrew, hmul2, show (1 / 4 : ℝ) * ((1 / 4 : ℝ) * win52TbConst ^ 2 * ((n : ℝ) * L ^ (2 * d'))) * win52MuASeq A' n
            = (1 / 16 : ℝ) * win52TbConst ^ 2 * ((n : ℝ) * L ^ (2 * d')) * win52MuASeq A' n by ring]
        calc c2 * L ^ (2 * d' - 4) / win52MuASeq A' n ≤ (1 / 4 : ℝ) * (win52TBSeq A' n) ^ 2 / (win52MuBSeq A' n * L ^ 6) := hdiv
          _ = win52MuBSeq A' n * ((1 / 2 : ℝ) * (win52TBSeq A' n / win52MuBSeq A' n)) ^ 2 / L ^ 6 := by field_simp [hMuB_pos.ne', hL_pos.ne']; ring
          _ ≤ win52MuBSeq A' n * (Real.log (1 + win52TBSeq A' n / win52MuBSeq A' n)) ^ 2 / L ^ 6 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogTb 2) hMuB_pos.le) (by positivity)
          _ ≤ win52MuBSeq A' n * (Real.log (1 + win52TBSeq A' n / win52MuBSeq A' n)) ^ 2 / (win52DSeq A' n) ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hD_pos) hD2_le
      have hamgm := am_gm_two (show 0 ≤ (1 / 25 : ℝ) * win52MuASeq A' n / L ^ 4 by positivity)
        (show 0 ≤ c2 * L ^ (2 * d' - 4) / win52MuASeq A' n by positivity)
      have hprod_eq : ((1 / 25 : ℝ) * win52MuASeq A' n / L ^ 4) * (c2 * L ^ (2 * d' - 4) / win52MuASeq A' n) = ((1 / 25 : ℝ) * c2) * (L ^ (d' - 4)) ^ 2 := by
        have hLpow : L ^ (2 * d' - 4) / L ^ 4 = (L ^ (d' - 4)) ^ 2 := by
          rw [← Real.rpow_natCast (L ^ (d' - 4)) 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_natCast L 4, ← Real.rpow_sub hL_pos]
          congr 1; push_cast; ring
        calc ((1 / 25 : ℝ) * win52MuASeq A' n / L ^ 4) * (c2 * L ^ (2 * d' - 4) / win52MuASeq A' n) = ((1 / 25 : ℝ) * c2) * (L ^ (2 * d' - 4) / L ^ 4) := by field_simp [hmu_pos.ne', hL_pos.ne']
          _ = ((1 / 25 : ℝ) * c2) * (L ^ (d' - 4)) ^ 2 := by rw [hLpow]
      rw [hprod_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_pos_of_pos hL_pos _).le] at hamgm
      have hsig_eq : win52SigmaTotSqSeq A' n = win52MuASeq A' n * (Real.log (1 + win52TASeq A' n / win52MuASeq A' n)) ^ 2 / (win52DSeq A' n) ^ 2
          + win52MuBSeq A' n * (Real.log (1 + win52TBSeq A' n / win52MuBSeq A' n)) ^ 2 / (win52DSeq A' n) ^ 2 := by
        unfold win52SigmaTotSqSeq win52ASqSeq; rw [add_div]
      have hmul := mul_le_mul_of_nonneg_right (min_le_left _ _ : c_sq ≤ 2 * Real.sqrt ((1 / 25 : ℝ) * c2))
        (Real.rpow_pos_of_pos hL_pos (d' - 4)).le
      rw [hsig_eq]
      linarith only [ht1, ht2, hamgm, hmul, show 2 * (Real.sqrt ((1 / 25 : ℝ) * c2) * L ^ (d' - 4)) = 2 * Real.sqrt ((1 / 25 : ℝ) * c2) * L ^ (d' - 4) by ring]
    · push Not at hcase1
      have hlg := hlarge hcase1; have h1 : c_sq * L ^ (d' - 4) ≤ min 1 c3 * L ^ (d' - 4) := mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos hL_pos _).le
      have h2 : min 1 c3 * L ^ (d' - 4) ≤ min 1 c3 * L ^ (d' - 4) * l := le_mul_of_one_le_right (by positivity) (by linarith only [hl_ge4]); exact le_trans (le_trans h1 h2) hlg
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  have hL_eq : Real.sqrt (c_sq * L ^ (d' - 4)) = Real.sqrt c_sq * L ^ ((A' n - 52) / 16 : ℝ) := by
    rw [Real.sqrt_mul hcsq_pos.le, Real.sqrt_eq_rpow (L ^ (d' - 4)), ← Real.rpow_mul hL_pos.le]
    congr 2; dsimp only [d', win52DPrime]; ring
  rw [hL_eq] at hsqrt; exact hsqrt

/-- **Exact Sharp `A' = 52` `liminf` Lower Bound Across ALL Integers `n`:**
For every `ε > 0`, eventually `win52MinSigma - ε ≤ win52SigmaTot 52 n` (so
`liminf σ_tot ≥ win52MinSigma > 3.0911 > 0` uniformly across ALL phases!). -/
theorem win52SigmaTot_at_52_liminf_ge :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, win52MinSigma - ε ≤ win52SigmaTot 52 n := by
  intro ε hε; let f52 : ℕ → ℝ := fun _ => (52 : ℝ)
  have hA52 : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |f52 n| ≤ M := ⟨52, Eventually.of_forall (fun _ => by dsimp only [f52]; norm_num)⟩
  have h20 : ∀ᶠ n : ℕ in atTop, (20 : ℝ) ≤ f52 n := Eventually.of_forall (fun _ => by dsimp only [f52]; norm_num)
  have hTbC := win52TbConst_pos; let η : ℝ := min (1 / 2) (ε / win52MinSigma); have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε win52MinSigma_pos); let δ : ℝ := min (1 / 16) (η / 16)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity); have hδ_le16 : δ ≤ 1 / 16 := min_le_left _ _
  have h1δ_pos : 0 < 1 - δ := (by linarith only [hδ_le16]); have hδ_leη : 8 * δ ≤ η := by have : δ ≤ η / 16 := min_le_right _ _; linarith only [this, hη_pos]
  let c3 : ℝ := (Real.exp (-2 : ℝ) * win52TbConst) ^ 2 / (768 * Real.exp 2); have hc3_pos : 0 < c3 := div_pos (sq_pos_of_pos (mul_pos (Real.exp_pos _) hTbC)) (by positivity)
  filter_upwards [win52_pqH_eventually hA52, win52AlphaPlusSeq_spec hA52, (win52TBSeq_asymp hA52).1 (1 / 2) (by norm_num), (win52TBSeq_asymp hA52).2.1 6 (by norm_num) (δ * win52TbConst) (by positivity),
    (win52TBSeq_asymp hA52).2.2.eventually (Ioi_mem_nhds (by linarith [Real.exp_pos (-2 : ℝ)] : Real.exp (-2 : ℝ) / 2 < Real.exp (-2 : ℝ))),
    (win52MuBSeq_asymp hA52).eventually (Ioo_mem_nhds (by linarith [Real.add_one_le_exp (2 : ℝ)] : (1 : ℝ) < 2 * Real.exp 2) (by nlinarith only [Real.exp_pos 2, hδ_pos] : 2 * Real.exp 2 < (1 + δ) * (2 * Real.exp 2))),
    (win52DSeq_div_cube_log_tendsto hA52).eventually (Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by linarith only [hδ_pos] : (1 / 2 : ℝ) < (1 + δ) / 2)),
    win52SigmaTotSq_large_mu_lower hA52 h20,
    (tendsto_log_rpow_div_rpow_zero 10 (1 / 2 : ℝ) (by norm_num)).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / (100 * (Real.exp 2 + 1) * win52TbConst))),
    tendsto_log_log_nat_atTop.eventually_ge_atTop (win52MinSigmaSq / min 1 c3 + 10),
    tendsto_log_nat_atTop.eventually_ge_atTop (max 200 (100 * (1 + |Real.log (Real.exp (-2 : ℝ) * win52TbConst / 4)|) / δ)),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 / (Real.exp (-2 : ℝ) * win52TbConst)),
    tendsto_loglog_div_log_win52.eventually (Iio_mem_nhds (by linarith only [hδ_pos] : (0 : ℝ) < δ / 8))] with
    n hbase hspec hTb_all hTb_tr hTa hMuB_ioo hD_ioo hlarge hL10n hl_big hL_big hn20 hll_sm
  rcases hbase with ⟨hn2, hL100, _, hp_lt, _, _, _, _⟩; set L := Real.log (n : ℝ); set l := Real.log L
  have hL_pos : 0 < L := by linarith only [hL100]
  have hl_ge4 : (4 : ℝ) ≤ l := log_ge_four_of_ge_100 hL100; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hd52 : win52DPrime (f52 n) = 4 := by dsimp only [f52, win52DPrime]; norm_num
  have hmu_pos : 0 < win52MuASeq f52 n := lt_of_lt_of_le (one_div_pos.mpr (by linarith only [hl_ge4])) hspec.2.1
  have hD_pos : 0 < win52DSeq f52 n := (div_pos_iff_of_pos_right (pow_pos hL_pos 3)).mp (lt_trans (by norm_num) hD_ioo.1)
  have hD_le : win52DSeq f52 n ≤ ((1 + δ) / 2) * L ^ 3 := ((div_lt_iff₀ (pow_pos hL_pos 3)).mp hD_ioo.2).le
  have hD_leL3 : win52DSeq f52 n ≤ L ^ 3 := le_trans hD_le (by nlinarith only [hδ_le16, pow_pos hL_pos 3])
  have hD2_le : (win52DSeq f52 n) ^ 2 ≤ ((1 + δ) ^ 2 / 4) * L ^ 6 := by
    have h := pow_le_pow_left₀ hD_pos.le hD_le 2
    linarith only [h, show (((1 + δ) / 2) * L ^ 3) ^ 2 = ((1 + δ) ^ 2 / 4) * L ^ 6 by ring]
  have hsig_eq : win52SigmaTotSqSeq f52 n = win52MuASeq f52 n * (Real.log (1 + win52TASeq f52 n / win52MuASeq f52 n)) ^ 2 / (win52DSeq f52 n) ^ 2
      + win52MuBSeq f52 n * (Real.log (1 + win52TBSeq f52 n / win52MuBSeq f52 n)) ^ 2 / (win52DSeq f52 n) ^ 2 := by
    unfold win52SigmaTotSqSeq win52ASqSeq; rw [add_div]
  have hsq_ge : (1 - η) * win52MinSigmaSq ≤ win52SigmaTotSqSeq f52 n := by
    by_cases hcase1 : win52MuASeq f52 n ≤ L ^ (6 : ℝ)
    · have hTb_abs := abs_le.mp (hTb_tr hcase1)
      have hTb_lo : (1 - δ) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ 4) ≤ win52TBSeq f52 n := by
        have h1 : (1 - δ) * win52TbConst ≤ win52TBSeq f52 n / (Real.sqrt (n : ℝ) * L ^ (4 : ℝ)) := by rw [hd52] at hTb_abs; linarith only [hTb_abs.1]
        rw [show L ^ (4 : ℝ) = L ^ (4 : ℕ) from Real.rpow_natCast L 4] at h1; exact (le_div_iff₀ (by positivity)).mp h1
      have hTb_pos : 0 < win52TBSeq f52 n := lt_of_lt_of_le (by positivity) hTb_lo
      have hTa_lo : (Real.exp (-2 : ℝ) * win52TbConst / 4) * Real.sqrt (n : ℝ) * L ^ 4 ≤ win52TASeq f52 n := by
        have h1 : (Real.exp (-2 : ℝ) / 2) * win52TBSeq f52 n ≤ win52TASeq f52 n := ((lt_div_iff₀ hTb_pos).mp hTa).le
        have h2 : (1 / 2 : ℝ) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ 4) ≤ win52TBSeq f52 n := by
          have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) * win52TbConst ≤ (1 - δ) * win52TbConst by nlinarith only [hδ_le16, hTbC])
            (show 0 ≤ Real.sqrt (n : ℝ) * L ^ 4 by positivity)
          linarith only [this, hTb_lo]
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.exp (-2 : ℝ) / 2 by positivity)
        linarith only [h1, h3, show (Real.exp (-2 : ℝ) / 2) * ((1 / 2 : ℝ) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ 4)) = (Real.exp (-2 : ℝ) * win52TbConst / 4) * Real.sqrt (n : ℝ) * L ^ 4 by ring]
      have hlogTa : (1 - δ) * (L / 2) ≤ Real.log (1 + win52TASeq f52 n / win52MuASeq f52 n) := by
        have hmu_le6 : win52MuASeq f52 n ≤ L ^ 6 := by rwa [show L ^ (6 : ℝ) = L ^ (6 : ℕ) from Real.rpow_natCast L 6] at hcase1
        have hrat : (Real.exp (-2 : ℝ) * win52TbConst / 4) * Real.sqrt (n : ℝ) / L ^ 2 ≤ win52TASeq f52 n / win52MuASeq f52 n := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) hmu_pos]
          have h1 := mul_le_mul_of_nonneg_left hmu_le6 (show 0 ≤ (Real.exp (-2 : ℝ) * win52TbConst / 4) * Real.sqrt (n : ℝ) by positivity)
          have h2 := mul_le_mul_of_nonneg_right hTa_lo (sq_nonneg L)
          linarith only [h1, h2, show (Real.exp (-2 : ℝ) * win52TbConst / 4) * Real.sqrt (n : ℝ) * L ^ 6 = (Real.exp (-2 : ℝ) * win52TbConst / 4) * Real.sqrt (n : ℝ) * L ^ 4 * L ^ 2 by ring]
        have hlog := Real.log_le_log (by positivity)
          (show (Real.exp (-2 : ℝ) * win52TbConst / 4) * Real.sqrt (n : ℝ) / L ^ 2 ≤ 1 + win52TASeq f52 n / win52MuASeq f52 n by linarith only [hrat])
        rw [Real.log_div (by positivity) (sq_pos_of_pos hL_pos).ne', Real.log_mul (by positivity) hsqn_pos.ne', Real.log_sqrt hn_pos.le, Real.log_pow] at hlog; simp only [Nat.cast_ofNat] at hlog
        have hL_ge : 100 * (1 + |Real.log (Real.exp (-2 : ℝ) * win52TbConst / 4)|) / δ ≤ L := le_trans (le_max_right _ _) hL_big
        have h1 : |Real.log (Real.exp (-2 : ℝ) * win52TbConst / 4)| ≤ (δ / 4) * L := by have := (div_le_iff₀ hδ_pos).mp hL_ge; nlinarith only [this, abs_nonneg (Real.log (Real.exp (-2 : ℝ) * win52TbConst / 4)), hδ_pos]
        have h2 : 2 * l ≤ (δ / 4) * L := by have := (div_lt_iff₀ hL_pos).mp hll_sm; linarith only [this]
        have hc_ge : -(δ / 4) * L ≤ Real.log (Real.exp (-2 : ℝ) * win52TbConst / 4) := (by linarith only [(abs_le.mp h1).1]); dsimp only [L] at hlog ⊢; linarith only [hlog, hc_ge, h2]
      have hMuB_pos : 0 < win52MuBSeq f52 n := (div_pos_iff_of_pos_right (by positivity : 0 < (n : ℝ) * win52MuASeq f52 n / L ^ 2)).mp (lt_trans zero_lt_one hMuB_ioo.1)
      have hMuB_hi : win52MuBSeq f52 n ≤ (1 + δ) * (2 * Real.exp 2) * ((n : ℝ) * win52MuASeq f52 n / L ^ 2) := ((div_lt_iff₀ (by positivity : 0 < (n : ℝ) * win52MuASeq f52 n / L ^ 2)).mp hMuB_ioo.2).le
      have hTbMuB_leδ : win52TBSeq f52 n / win52MuBSeq f52 n ≤ 2 * δ := by
        have hMuB_lo : (n : ℝ) / (L ^ 2 * l) ≤ win52MuBSeq f52 n := by
          have h1 : (n : ℝ) * win52MuASeq f52 n / L ^ 2 ≤ win52MuBSeq f52 n := by have := ((lt_div_iff₀ (by positivity : 0 < (n : ℝ) * win52MuASeq f52 n / L ^ 2)).mp hMuB_ioo.1).le; linarith only [this]
          have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hspec.2.1 hn_pos.le) (sq_nonneg L)
          linarith only [h1, h2, show (n : ℝ) * (1 / l) / L ^ 2 = (n : ℝ) / (L ^ 2 * l) by ring]
        have hTb_hi : win52TBSeq f52 n ≤ (Real.exp 2 + 1 / 2) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ 4) := by rw [hd52] at hTb_all; have h := (div_le_iff₀ (mul_pos hsqn_pos (Real.rpow_pos_of_pos hL_pos 4))).mp hTb_all.2; rw [show L ^ (4 : ℝ) = L ^ (4 : ℕ) from Real.rpow_natCast L 4] at h; exact h
        have hl_leL : l ≤ L := le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith only [hL_pos])
        have hL7 : L ^ 4 * L ^ 2 * l ≤ L ^ (10 : ℝ) := by
          have h1 : L ^ 4 * L ^ 2 * l ≤ L ^ 7 := by
            have := mul_le_mul_of_nonneg_left hl_leL (show 0 ≤ L ^ 4 * L ^ 2 by positivity)
            linarith only [this, show L ^ 4 * L ^ 2 * L = L ^ 7 by ring]
          have h2 : L ^ 7 ≤ L ^ 10 := pow_le_pow_right₀ (by linarith only [hL100]) (by norm_num); rw [show L ^ (10 : ℝ) = L ^ (10 : ℕ) from Real.rpow_natCast L 10]; linarith only [h1, h2]
        have hL10_bd : (Real.exp 2 + 1) * win52TbConst * L ^ (10 : ℝ) ≤ δ * Real.sqrt (n : ℝ) := by
          have h1 : L ^ (10 : ℝ) < (δ / (100 * (Real.exp 2 + 1) * win52TbConst)) * Real.sqrt (n : ℝ) := by have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ))).mp hL10n; rwa [← Real.sqrt_eq_rpow] at h
          have hposC : 0 < 100 * (Real.exp 2 + 1) * win52TbConst := by positivity
          have hrewC : (δ / (100 * (Real.exp 2 + 1) * win52TbConst)) * Real.sqrt (n : ℝ) = (δ * Real.sqrt (n : ℝ)) / (100 * (Real.exp 2 + 1) * win52TbConst) := by ring
          have h2 : 100 * (Real.exp 2 + 1) * win52TbConst * L ^ (10 : ℝ) ≤ δ * Real.sqrt (n : ℝ) := by
            have h1' : L ^ (10 : ℝ) < (δ * Real.sqrt (n : ℝ)) / (100 * (Real.exp 2 + 1) * win52TbConst) := (by linarith only [h1, hrewC]); have h1'' := (lt_div_iff₀ hposC).mp h1'
            linarith only [h1'', show L ^ (10 : ℝ) * (100 * (Real.exp 2 + 1) * win52TbConst) = 100 * (Real.exp 2 + 1) * win52TbConst * L ^ (10 : ℝ) by ring]
          have hnn : 0 ≤ (Real.exp 2 + 1) * win52TbConst * L ^ (10 : ℝ) := (by positivity); linarith only [h2, hnn]
        rw [div_le_iff₀ hMuB_pos]
        have hstep : (Real.exp 2 + 1 / 2) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ 4) * (L ^ 2 * l) ≤ 2 * δ * (n : ℝ) := by
          have h1 : (Real.exp 2 + 1 / 2) * win52TbConst * (L ^ 4 * L ^ 2 * l) ≤ δ * Real.sqrt (n : ℝ) := by
            have ha := mul_le_mul_of_nonneg_left hL7 (show 0 ≤ (Real.exp 2 + 1 / 2) * win52TbConst by positivity)
            have hb : (Real.exp 2 + 1 / 2) * win52TbConst * L ^ (10 : ℝ) ≤ (Real.exp 2 + 1) * win52TbConst * L ^ (10 : ℝ) := by nlinarith only [hTbC, Real.rpow_pos_of_pos hL_pos 10]
            linarith only [ha, hb, hL10_bd]
          have h2 := mul_le_mul_of_nonneg_left h1 hsqn_pos.le
          rw [show Real.sqrt (n : ℝ) * (δ * Real.sqrt (n : ℝ)) = δ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) by ring, Real.mul_self_sqrt hn_pos.le] at h2
          linarith only [h2, show (Real.exp 2 + 1 / 2) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ 4) * (L ^ 2 * l) = Real.sqrt (n : ℝ) * ((Real.exp 2 + 1 / 2) * win52TbConst * (L ^ 4 * L ^ 2 * l)) by ring,
            show 0 ≤ δ * (n : ℝ) by positivity]
        exact le_trans hTb_hi (le_trans ((le_div_iff₀ (show 0 < L ^ 2 * l by positivity)).mpr hstep) (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hMuB_lo (by positivity)))
      have hlogTb : (1 - δ) * (win52TBSeq f52 n / win52MuBSeq f52 n) ≤ Real.log (1 + win52TBSeq f52 n / win52MuBSeq f52 n) := by have hquad := le_log_one_add_quad (div_nonneg hTb_pos.le hMuB_pos.le); nlinarith only [hquad, hTbMuB_leδ, div_nonneg hTb_pos.le hMuB_pos.le]
      set r_n : ℝ := win52MuASeq f52 n / L ^ 4; have hrn_pos : 0 < r_n := div_pos hmu_pos (pow_pos hL_pos 4)
      have hfac1 : 1 - 8 * δ ≤ (1 - δ) ^ 2 / (1 + δ) ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith only [hδ_pos, hδ_le16, sq_nonneg δ]
      have hfac2 : 1 - 8 * δ ≤ (1 - δ) ^ 4 / (1 + δ) ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (1 + δ) ^ 3 ≤ 1 + 4 * δ := (by nlinarith only [hδ_pos, hδ_le16, sq_nonneg δ]); have h2 : (1 - 8 * δ) * (1 + 4 * δ) ≤ 1 - 4 * δ := by nlinarith only [hδ_pos, hδ_le16]
        have h3 : 1 - 4 * δ ≤ (1 - δ) ^ 4 := by
          have hsq : 1 - 2 * δ ≤ (1 - δ) ^ 2 := (by nlinarith only [sq_nonneg δ]); have h4 := pow_le_pow_left₀ (by linarith only [hδ_le16]) hsq 2
          nlinarith only [h4, sq_nonneg δ, show ((1 - δ) ^ 2) ^ 2 = (1 - δ) ^ 4 by ring]
        nlinarith only [h1, h2, h3, hδ_pos, hδ_le16]
      have ht1 : (1 - 8 * δ) * r_n ≤ win52MuASeq f52 n * (Real.log (1 + win52TASeq f52 n / win52MuASeq f52 n)) ^ 2 / (win52DSeq f52 n) ^ 2 := by
        calc (1 - 8 * δ) * r_n ≤ ((1 - δ) ^ 2 / (1 + δ) ^ 2) * r_n := mul_le_mul_of_nonneg_right hfac1 hrn_pos.le
          _ = win52MuASeq f52 n * ((1 - δ) * (L / 2)) ^ 2 / (((1 + δ) ^ 2 / 4) * L ^ 6) := by dsimp only [r_n]; field_simp [hL_pos.ne', (show 1 + δ ≠ 0 by linarith only [hδ_pos])]; ring
          _ ≤ win52MuASeq f52 n * (Real.log (1 + win52TASeq f52 n / win52MuASeq f52 n)) ^ 2 / (((1 + δ) ^ 2 / 4) * L ^ 6) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogTa 2) hmu_pos.le) (by positivity)
          _ ≤ win52MuASeq f52 n * (Real.log (1 + win52TASeq f52 n / win52MuASeq f52 n)) ^ 2 / (win52DSeq f52 n) ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hD_pos) hD2_le
      have ht2 : (1 - 8 * δ) * (win52K / r_n) ≤ win52MuBSeq f52 n * (Real.log (1 + win52TBSeq f52 n / win52MuBSeq f52 n)) ^ 2 / (win52DSeq f52 n) ^ 2 := by
        have hTb2 := pow_le_pow_left₀ (by positivity) hTb_lo 2; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le] at hTb2; have hKeq := win52TbConst_sq_div_const r_n
        have hstep1 : ((1 - δ) ^ 4 / (1 + δ) ^ 3) * (win52K / r_n) ≤ (1 - δ) ^ 2 * (win52TBSeq f52 n) ^ 2 / (win52MuBSeq f52 n * (((1 + δ) ^ 2 / 4) * L ^ 6)) := by
          rw [← hKeq, le_div_iff₀ (by positivity)]
          have hmul1 : ((1 - δ) ^ 4 / (1 + δ) ^ 3) * (win52TbConst ^ 2 / (2 * Real.exp 2 * r_n * (1 / 2 : ℝ) ^ 2)) * (win52MuBSeq f52 n * (((1 + δ) ^ 2 / 4) * L ^ 6))
              ≤ ((1 - δ) ^ 4 / (1 + δ) ^ 3) * (win52TbConst ^ 2 / (2 * Real.exp 2 * r_n * (1 / 2 : ℝ) ^ 2)) * (((1 + δ) * (2 * Real.exp 2) * ((n : ℝ) * win52MuASeq f52 n / L ^ 2)) * (((1 + δ) ^ 2 / 4) * L ^ 6)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMuB_hi (by positivity)) (by positivity)
          have hrew : ((1 - δ) ^ 4 / (1 + δ) ^ 3) * (win52TbConst ^ 2 / (2 * Real.exp 2 * r_n * (1 / 2 : ℝ) ^ 2)) * (((1 + δ) * (2 * Real.exp 2) * ((n : ℝ) * win52MuASeq f52 n / L ^ 2)) * (((1 + δ) ^ 2 / 4) * L ^ 6))
              = (1 - δ) ^ 2 * (((1 - δ) ^ 2 * win52TbConst ^ 2) * ((n : ℝ) * (L ^ 4) ^ 2)) := by
            dsimp only [r_n]; field_simp [hL_pos.ne', hmu_pos.ne', (Real.exp_pos 2).ne', (show 1 + δ ≠ 0 by linarith only [hδ_pos])]; ring
          have hmul2 := mul_le_mul_of_nonneg_left hTb2 (show 0 ≤ (1 - δ) ^ 2 by positivity)
          linarith only [hmul1, hrew, hmul2]
        calc (1 - 8 * δ) * (win52K / r_n) ≤ ((1 - δ) ^ 4 / (1 + δ) ^ 3) * (win52K / r_n) :=
              mul_le_mul_of_nonneg_right hfac2 (div_nonneg win52K_pos.le hrn_pos.le)
          _ ≤ (1 - δ) ^ 2 * (win52TBSeq f52 n) ^ 2 / (win52MuBSeq f52 n * (((1 + δ) ^ 2 / 4) * L ^ 6)) := hstep1
          _ = win52MuBSeq f52 n * ((1 - δ) * (win52TBSeq f52 n / win52MuBSeq f52 n)) ^ 2 / (((1 + δ) ^ 2 / 4) * L ^ 6) := by field_simp [hMuB_pos.ne', hL_pos.ne', (show 1 + δ ≠ 0 by linarith only [hδ_pos])]
          _ ≤ win52MuBSeq f52 n * (Real.log (1 + win52TBSeq f52 n / win52MuBSeq f52 n)) ^ 2 / (((1 + δ) ^ 2 / 4) * L ^ 6) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogTb 2) hMuB_pos.le) (by positivity)
          _ ≤ win52MuBSeq f52 n * (Real.log (1 + win52TBSeq f52 n / win52MuBSeq f52 n)) ^ 2 / (win52DSeq f52 n) ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hD_pos) hD2_le
      have hprof := win52Profile_ge_min hrn_pos; unfold win52Profile at hprof
      have h1 := mul_le_mul_of_nonneg_left hprof (show 0 ≤ 1 - 8 * δ by linarith only [hδ_le16])
      have h2 := mul_le_mul_of_nonneg_right (show 1 - η ≤ 1 - 8 * δ by linarith only [hδ_leη]) win52MinSigmaSq_pos.le
      rw [hsig_eq]; linarith only [ht1, ht2, h1, h2]
    · push Not at hcase1
      by_cases hcase2 : win52MuASeq f52 n ≤ (n : ℝ) ^ (1 / 4 : ℝ)
      · have hTb_lo : (1 / 2 : ℝ) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ 4) ≤ win52TBSeq f52 n := by
          rw [hd52] at hTb_all; have h := (le_div_iff₀ (mul_pos hsqn_pos (Real.rpow_pos_of_pos hL_pos 4))).mp hTb_all.1; rw [show L ^ (4 : ℝ) = L ^ (4 : ℕ) from Real.rpow_natCast L 4] at h; linarith only [h]
        have hTb_pos : 0 < win52TBSeq f52 n := lt_of_lt_of_le (by positivity) hTb_lo
        have hTa_lo : (Real.exp (-2 : ℝ) / 4) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ 4) ≤ win52TASeq f52 n := by
          have h1 : (Real.exp (-2 : ℝ) / 2) * win52TBSeq f52 n ≤ win52TASeq f52 n := ((lt_div_iff₀ hTb_pos).mp hTa).le
          have h2 := mul_le_mul_of_nonneg_left hTb_lo (show 0 ≤ Real.exp (-2 : ℝ) / 2 by positivity)
          linarith only [h1, h2, show (Real.exp (-2 : ℝ) / 2) * ((1 / 2 : ℝ) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ 4)) = (Real.exp (-2 : ℝ) / 4) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ 4) by ring]
        have hlogTa : L / 5 ≤ Real.log (1 + win52TASeq f52 n / win52MuASeq f52 n) := by
          have hrat : (n : ℝ) ^ (1 / 5 : ℝ) ≤ win52TASeq f52 n / win52MuASeq f52 n := by
            rw [le_div_iff₀ hmu_pos]; simp only [Function.comp_apply] at hn20
            have hn_split : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) = Real.sqrt (n : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; norm_num
            have h1 := mul_le_mul_of_nonneg_left hcase2 (Real.rpow_nonneg hn_pos.le (1 / 5 : ℝ))
            have h2 : 1 ≤ (Real.exp (-2 : ℝ) / 4) * win52TbConst * (n : ℝ) ^ (1 / 20 : ℝ) := by
              have := (div_le_iff₀ (show 0 < Real.exp (-2 : ℝ) * win52TbConst by positivity)).mp hn20
              linarith only [this, show (Real.exp (-2 : ℝ) / 4) * win52TbConst * (n : ℝ) ^ (1 / 20 : ℝ) = ((n : ℝ) ^ (1 / 20 : ℝ) * (Real.exp (-2 : ℝ) * win52TbConst)) / 4 by ring]
            have h3 : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (Real.exp (-2 : ℝ) / 4) * win52TbConst * Real.sqrt (n : ℝ) := by
              have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.rpow_nonneg hn_pos.le (1 / 5 : ℝ)) (Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ))); rw [mul_one] at this
              calc (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * ((Real.exp (-2 : ℝ) / 4) * win52TbConst * (n : ℝ) ^ (1 / 20 : ℝ)) := this
                _ = (Real.exp (-2 : ℝ) / 4) * win52TbConst * ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ)) := by ring
                _ = (Real.exp (-2 : ℝ) / 4) * win52TbConst * Real.sqrt (n : ℝ) := by rw [hn_split]
            have hL4_ge1 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL100])
            have h4 := mul_le_mul_of_nonneg_left hL4_ge1 (show 0 ≤ (Real.exp (-2 : ℝ) / 4) * win52TbConst * Real.sqrt (n : ℝ) by positivity)
            linarith only [h1, h3, h4, hTa_lo, show (Real.exp (-2 : ℝ) / 4) * win52TbConst * Real.sqrt (n : ℝ) * L ^ 4 = (Real.exp (-2 : ℝ) / 4) * win52TbConst * (Real.sqrt (n : ℝ) * L ^ 4) by ring]
          have hlog := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _)
            (show (n : ℝ) ^ (1 / 5 : ℝ) ≤ 1 + win52TASeq f52 n / win52MuASeq f52 n by linarith only [hrat])
          rw [Real.log_rpow hn_pos] at hlog; dsimp only [L]; linarith only [hlog]
        have hmu_gt6 : L ^ 6 < win52MuASeq f52 n := by rwa [show L ^ (6 : ℝ) = L ^ (6 : ℕ) from Real.rpow_natCast L 6] at hcase1
        have hD2_L6 : (win52DSeq f52 n) ^ 2 ≤ L ^ 6 := by have := pow_le_pow_left₀ hD_pos.le hD_leL3 2; rwa [← pow_mul] at this
        have hT2_nn : 0 ≤ win52MuBSeq f52 n * (Real.log (1 + win52TBSeq f52 n / win52MuBSeq f52 n)) ^ 2 / (win52DSeq f52 n) ^ 2 := by
          have hMuB_nn : 0 ≤ win52MuBSeq f52 n := (by unfold win52MuBSeq win52MuSeq; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith only [hp_lt]) _)); positivity
        have ht1 : L ^ 2 / 25 ≤ win52MuASeq f52 n * (Real.log (1 + win52TASeq f52 n / win52MuASeq f52 n)) ^ 2 / (win52DSeq f52 n) ^ 2 := by
          calc L ^ 2 / 25 = L ^ 6 * (L / 5) ^ 2 / L ^ 6 := by field_simp [hL_pos.ne']; ring
            _ ≤ win52MuASeq f52 n * (Real.log (1 + win52TASeq f52 n / win52MuASeq f52 n)) ^ 2 / L ^ 6 := div_le_div_of_nonneg_right (mul_le_mul hmu_gt6.le (pow_le_pow_left₀ (by positivity) hlogTa 2) (by positivity) hmu_pos.le) (by positivity)
            _ ≤ win52MuASeq f52 n * (Real.log (1 + win52TASeq f52 n / win52MuASeq f52 n)) ^ 2 / (win52DSeq f52 n) ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hD_pos) hD2_L6
        have hbig : win52MinSigmaSq ≤ L ^ 2 / 25 := by linarith only [win52MinSigmaSq_bounds.2, show (100 : ℝ) ^ 2 ≤ L ^ 2 by nlinarith only [hL100]]
        rw [hsig_eq]; nlinarith only [ht1, hT2_nn, hbig, hη_pos, win52MinSigmaSq_pos]
      · push Not at hcase2
        have hlg := hlarge hcase2; rw [hd52, sub_self, Real.rpow_zero, mul_one] at hlg; have hmin_pos : 0 < min 1 c3 := lt_min one_pos hc3_pos
        have hbig : win52MinSigmaSq ≤ min 1 c3 * l := by
          have := (div_le_iff₀ hmin_pos).mp (show win52MinSigmaSq / min 1 c3 ≤ l by linarith only [hl_big])
          linarith only [this, show l * min 1 c3 = min 1 c3 * l by ring]
        nlinarith only [hlg, hbig, hη_pos, win52MinSigmaSq_pos]
  by_cases hneg : win52MinSigma - ε ≤ 0
  · exact le_trans hneg (Real.sqrt_nonneg _)
  · push Not at hneg
    have hsq_le : (win52MinSigma - ε) ^ 2 ≤ (1 - η) * win52MinSigmaSq := by
      have hη_le : η ≤ ε / win52MinSigma := min_le_right _ _; have hηM : η * win52MinSigma ≤ ε := (le_div_iff₀ win52MinSigma_pos).mp hη_le
      have hMsq : win52MinSigma ^ 2 = win52MinSigmaSq := Real.sq_sqrt win52MinSigmaSq_pos.le
      have hηM_mul : η * win52MinSigmaSq ≤ ε * win52MinSigma := by
        have h := mul_le_mul_of_nonneg_right hηM win52MinSigma_pos.le
        rw [← hMsq]; linarith only [h, show η * win52MinSigma * win52MinSigma = η * win52MinSigma ^ 2 by ring]
      nlinarith only [hηM_mul, hMsq, hε, hneg]
    have hsqrt := Real.sqrt_le_sqrt (le_trans hsq_le hsq_ge); rwa [Real.sqrt_sq hneg.le] at hsqrt

/-- **Sub-`20` Vanishing Width (`A' < 20`, `d' < 0`):**
Along any strictly increasing subsequence `ns` with `win52MuA A' (ns k) → 1`,
`σ_tot^2 = O(L^{-4})` and `win52SigmaTot A' (ns k) → 0`. -/
theorem win52SigmaTot_sub20_tendsto_zero {A' : ℝ} (hA' : A' < 20)
    {ns : ℕ → ℕ} (hns : StrictMono ns)
    (hmu1 : Tendsto (fun k : ℕ => win52MuA A' (ns k)) atTop (nhds 1)) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, win52SigmaTotSq A' (ns k) ≤ C * (Real.log (ns k : ℝ)) ^ (-4 : ℝ)) ∧
    Tendsto (fun k : ℕ => win52SigmaTot A' (ns k)) atTop (nhds 0) := by
  let fA : ℕ → ℝ := fun _ => A'; have hAb : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |fA n| ≤ M := ⟨|A'|, Eventually.of_forall (fun _ => le_rfl)⟩; have hns_top := hns.tendsto_atTop; have hTbC := win52TbConst_pos
  have hd_neg : win52DPrime A' < 0 := (by unfold win52DPrime; linarith only [hA']); let C : ℝ := 32 + 32 * ((Real.exp 2 + 1) * win52TbConst) ^ 2
  have hC_pos : 0 < C := by positivity
  have hbd : ∀ᶠ k : ℕ in atTop, win52SigmaTotSqSeq fA (ns k) ≤ C * (Real.log (ns k : ℝ)) ^ (-4 : ℝ) := by
    filter_upwards [hns_top.eventually (win52_pqH_eventually hAb), hns_top.eventually ((win52TBSeq_asymp hAb).1 1 one_pos),
      hns_top.eventually ((win52TBSeq_asymp hAb).2.2.eventually (Iio_mem_nhds (Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)))),
      hns_top.eventually ((win52MuBSeq_asymp hAb).eventually (Ioi_mem_nhds (by linarith [Real.add_one_le_exp (2 : ℝ)] : (1 : ℝ) < 2 * Real.exp 2))),
      hns_top.eventually ((win52DSeq_div_cube_log_tendsto hAb).eventually (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))),
      hmu1.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      hns_top.eventually (tendsto_log_nat_atTop.eventually_ge_atTop (max 100 (4 * |Real.log (2 * (Real.exp 2 + 1) * win52TbConst + 2)|)))] with
      k hbase hTb hTa hMuB hD hmu hLbig
    rcases hbase with ⟨hn2, hL100, _, hp_lt, _, hH_pos, _, _⟩; set L := Real.log (ns k : ℝ)
    have hL_pos : 0 < L := by linarith only [hL100]
    have hn_pos : (0 : ℝ) < (ns k : ℝ) := Nat.cast_pos.mpr (by omega); have hs0_pos : 0 < win52S0Seq fA (ns k) := (saddleS0_spec hH_pos hn2).1
    have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt (ns k : ℝ) := by rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast (by omega : 1 ≤ ns k)
    have hsqn_pos : 0 < Real.sqrt (ns k : ℝ) := by linarith only [hsqn_ge1]
    have hLd_le1 : L ^ (win52DPrime A') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL100]) hd_neg.le; have hmu' : 1 / 2 < win52MuASeq fA (ns k) ∧ win52MuASeq fA (ns k) < 2 := hmu
    have hTb_hi : win52TBSeq fA (ns k) ≤ (Real.exp 2 + 1) * win52TbConst * Real.sqrt (ns k : ℝ) := by
      have h1 : win52TBSeq fA (ns k) ≤ (Real.exp 2 + 1) * win52TbConst * (Real.sqrt (ns k : ℝ) * L ^ (win52DPrime A')) := (div_le_iff₀ (mul_pos hsqn_pos (Real.rpow_pos_of_pos hL_pos _))).mp hTb.2
      have h2 := mul_le_mul_of_nonneg_left hLd_le1 (show 0 ≤ (Real.exp 2 + 1) * win52TbConst * Real.sqrt (ns k : ℝ) by positivity)
      linarith only [h1, h2, show (Real.exp 2 + 1) * win52TbConst * Real.sqrt (ns k : ℝ) * L ^ (win52DPrime A') = (Real.exp 2 + 1) * win52TbConst * (Real.sqrt (ns k : ℝ) * L ^ (win52DPrime A')) by ring]
    have hTb_pos : 0 < win52TBSeq fA (ns k) := (by unfold win52TBSeq win52TSeq; positivity); have hTa_nn : 0 ≤ win52TASeq fA (ns k) := by unfold win52TASeq win52TSeq; positivity
    have hTa_le : win52TASeq fA (ns k) ≤ win52TBSeq fA (ns k) := ((div_lt_one hTb_pos).mp hTa).le
    have hD_ge : L ^ 3 / 4 ≤ win52DSeq fA (ns k) := by have := ((lt_div_iff₀ (pow_pos hL_pos 3)).mp hD).le; linarith only [this]
    have hD2_ge : L ^ 6 / 16 ≤ (win52DSeq fA (ns k)) ^ 2 := by have h := pow_le_pow_left₀ (by positivity) hD_ge 2; linarith only [h, show (L ^ 3 / 4) ^ 2 = L ^ 6 / 16 by ring]
    have hlogTa_le : Real.log (1 + win52TASeq fA (ns k) / win52MuASeq fA (ns k)) ≤ L := by
      have hrat : 1 + win52TASeq fA (ns k) / win52MuASeq fA (ns k) ≤ (2 * (Real.exp 2 + 1) * win52TbConst + 2) * Real.sqrt (ns k : ℝ) := by
        have h1 : win52TASeq fA (ns k) / win52MuASeq fA (ns k) ≤ 2 * (Real.exp 2 + 1) * win52TbConst * Real.sqrt (ns k : ℝ) := by
          rw [div_le_iff₀ (by linarith only [hmu'.1])]
          nlinarith only [hTa_le, hTb_hi, hmu'.1, show 0 ≤ (Real.exp 2 + 1) * win52TbConst * Real.sqrt (ns k : ℝ) by positivity]
        nlinarith only [h1, hsqn_ge1]
      have hlog := Real.log_le_log (by linarith only [div_nonneg hTa_nn (by linarith only [hmu'.1] : 0 ≤ win52MuASeq fA (ns k))]) hrat
      rw [Real.log_mul (by positivity) hsqn_pos.ne', Real.log_sqrt hn_pos.le] at hlog; have hL_ge : 4 * |Real.log (2 * (Real.exp 2 + 1) * win52TbConst + 2)| ≤ L := le_trans (le_max_right _ _) hLbig
      have hc := (abs_le.mp (le_rfl : |Real.log (2 * (Real.exp 2 + 1) * win52TbConst + 2)| ≤ _)).2; dsimp only [L] at hlog hL_ge hL_pos ⊢; linarith only [hlog, hL_ge, hc, hL_pos]
    have hMuB_ge : (ns k : ℝ) / (2 * L ^ 2) ≤ win52MuBSeq fA (ns k) := by
      have hmu_pos : 0 < win52MuASeq fA (ns k) := by linarith only [hmu'.1]
      have h1 : (ns k : ℝ) * win52MuASeq fA (ns k) / L ^ 2 ≤ win52MuBSeq fA (ns k) := by have := ((lt_div_iff₀ (by positivity : 0 < (ns k : ℝ) * win52MuASeq fA (ns k) / L ^ 2)).mp hMuB).le; linarith only [this]
      have h2 : (ns k : ℝ) / (2 * L ^ 2) ≤ (ns k : ℝ) * win52MuASeq fA (ns k) / L ^ 2 := by
        rw [show (ns k : ℝ) / (2 * L ^ 2) = (ns k : ℝ) * (1 / 2) / L ^ 2 by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmu'.1.le hn_pos.le) (sq_nonneg L)
      exact le_trans h2 h1
    have hMuB_pos : 0 < win52MuBSeq fA (ns k) := lt_of_lt_of_le (by positivity) hMuB_ge
    have hterm1 : win52MuASeq fA (ns k) * (Real.log (1 + win52TASeq fA (ns k) / win52MuASeq fA (ns k))) ^ 2 ≤ 2 * L ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (1 + win52TASeq fA (ns k) / win52MuASeq fA (ns k)) := Real.log_nonneg (by linarith only [div_nonneg hTa_nn (by linarith only [hmu'.1] : 0 ≤ win52MuASeq fA (ns k))])
      exact mul_le_mul hmu'.2.le (pow_le_pow_left₀ hlog_nn hlogTa_le 2) (sq_nonneg _) (by norm_num)
    have hterm2 : win52MuBSeq fA (ns k) * (Real.log (1 + win52TBSeq fA (ns k) / win52MuBSeq fA (ns k))) ^ 2 ≤ 2 * ((Real.exp 2 + 1) * win52TbConst) ^ 2 * L ^ 2 := by
      have hlog_le : Real.log (1 + win52TBSeq fA (ns k) / win52MuBSeq fA (ns k)) ≤ win52TBSeq fA (ns k) / win52MuBSeq fA (ns k) := log_one_add_le (by linarith only [div_nonneg hTb_pos.le hMuB_pos.le])
      have hlog_nn : 0 ≤ Real.log (1 + win52TBSeq fA (ns k) / win52MuBSeq fA (ns k)) := Real.log_nonneg (by linarith only [div_nonneg hTb_pos.le hMuB_pos.le])
      have h1 : win52MuBSeq fA (ns k) * (Real.log (1 + win52TBSeq fA (ns k) / win52MuBSeq fA (ns k))) ^ 2 ≤ (win52TBSeq fA (ns k)) ^ 2 / win52MuBSeq fA (ns k) := by
        calc win52MuBSeq fA (ns k) * (Real.log (1 + win52TBSeq fA (ns k) / win52MuBSeq fA (ns k))) ^ 2
            ≤ win52MuBSeq fA (ns k) * (win52TBSeq fA (ns k) / win52MuBSeq fA (ns k)) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) hMuB_pos.le
          _ = (win52TBSeq fA (ns k)) ^ 2 / win52MuBSeq fA (ns k) := by field_simp [hMuB_pos.ne']
      have h2 : (win52TBSeq fA (ns k)) ^ 2 ≤ ((Real.exp 2 + 1) * win52TbConst) ^ 2 * (ns k : ℝ) := by have h := pow_le_pow_left₀ hTb_pos.le hTb_hi 2; rwa [mul_pow, Real.sq_sqrt hn_pos.le] at h
      calc win52MuBSeq fA (ns k) * (Real.log (1 + win52TBSeq fA (ns k) / win52MuBSeq fA (ns k))) ^ 2 ≤ (win52TBSeq fA (ns k)) ^ 2 / win52MuBSeq fA (ns k) := h1
        _ ≤ (((Real.exp 2 + 1) * win52TbConst) ^ 2 * (ns k : ℝ)) / ((ns k : ℝ) / (2 * L ^ 2)) := div_le_div₀ (by positivity) h2 (by positivity) hMuB_ge
        _ = 2 * ((Real.exp 2 + 1) * win52TbConst) ^ 2 * L ^ 2 := by field_simp [hn_pos.ne', hL_pos.ne']
    have hLneg4 : L ^ (-4 : ℝ) = 1 / L ^ 4 := by rw [Real.rpow_neg hL_pos.le, one_div, show L ^ (4 : ℝ) = L ^ (4 : ℕ) from Real.rpow_natCast L 4]
    unfold win52SigmaTotSqSeq win52ASqSeq; rw [hLneg4]
    calc (win52MuASeq fA (ns k) * (Real.log (1 + win52TASeq fA (ns k) / win52MuASeq fA (ns k))) ^ 2 + win52MuBSeq fA (ns k) * (Real.log (1 + win52TBSeq fA (ns k) / win52MuBSeq fA (ns k))) ^ 2) / (win52DSeq fA (ns k)) ^ 2
        ≤ (2 * L ^ 2 + 2 * ((Real.exp 2 + 1) * win52TbConst) ^ 2 * L ^ 2) / (L ^ 6 / 16) := div_le_div₀ (by positivity) (add_le_add hterm1 hterm2) (by positivity) hD2_ge
      _ = C * (1 / L ^ 4) := by dsimp only [C]; field_simp [hL_pos.ne']; ring
  refine ⟨⟨C, hC_pos, hbd⟩, ?_⟩
  have hsq0 : Tendsto (fun k : ℕ => win52SigmaTotSqSeq fA (ns k)) atTop (nhds 0) := by
    have hLneg0 : Tendsto (fun k : ℕ => C * (Real.log (ns k : ℝ)) ^ (-4 : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-4 : ℝ)) atTop (nhds 0) := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)).congr (fun x => by norm_num)
      simpa using (h1.comp (tendsto_log_nat_atTop.comp hns_top)).const_mul C
    refine squeeze_zero' ?_ hbd hLneg0
    filter_upwards [hns_top.eventually (win52_pqH_eventually hAb)] with k hbase
    unfold win52SigmaTotSqSeq win52ASqSeq
    have hMuA_nn : 0 ≤ win52MuASeq fA (ns k) := by unfold win52MuASeq win52MuSeq; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith only [hbase.2.2.2.1]) _)
    have hMuB_nn : 0 ≤ win52MuBSeq fA (ns k) := (by unfold win52MuBSeq win52MuSeq; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith only [hbase.2.2.2.1]) _)); positivity
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq0; rwa [Real.sqrt_zero] at h

/-! ### Part 4: Tuned Subsequence Phase Existence and Sharp `A' = 52` Cutoff Trichotomy -/

private lemma choose_pred_ratio {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n) :
    (n.choose j : ℝ) / ((n - 1).choose j : ℝ) = (n : ℝ) / ((n - j : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hkm : k + 1 ≤ m := by omega
  have hch_pos : (0 : ℝ) < (m.choose (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkm); have hmk_pos : (0 : ℝ) < ((m + 1 - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : m - k = m + 1 - (k + 1) := (by omega); have hrel := choose_succ_mul_eq m k hkm; rw [hsub] at hrel
  have hpas : ((m + 1).choose (k + 1) : ℝ) = (m.choose k : ℝ) + (m.choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_succ_succ m k
  have hnat : ((m + 1 - (k + 1) : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : (m + 1 - (k + 1)) + (k + 1) = m + 1)
  simp only [Nat.add_sub_cancel]; rw [div_eq_div_iff hch_pos.ne' hmk_pos.ne', hpas]; nlinarith only [hrel, hnat]

private lemma exp_ge_pow8_div {x : ℝ} (hx : 0 ≤ x) : x ^ 8 / 40320 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 9
  have hterm : x ^ 8 / (Nat.factorial 8 : ℝ) ≤ ∑ i ∈ Finset.range 9, x ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by norm_num))
  have hfac : (Nat.factorial 8 : ℝ) = 40320 := (by norm_num [Nat.factorial]); rw [hfac] at hterm; linarith only [hterm, hsum]

private lemma abs_log_sub_le_two_mul {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| := by
  have hle : ∀ x y : ℝ, 1 / 2 ≤ x → x ≤ y → Real.log y - Real.log x ≤ 2 * (y - x) := by
    intro x y hx hxy
    have hxpos : 0 < x := (by linarith only [hx]); have hypos : 0 < y := by linarith only [hx, hxy]
    rw [← Real.log_div hypos.ne' hxpos.ne', show y / x = 1 + (y - x) / x by field_simp [hxpos.ne']; ring]
    have h1 := log_one_add_le (show -1 < (y - x) / x by
      have : 0 ≤ (y - x) / x := div_nonneg (by linarith only [hxy]) hxpos.le; linarith only [this])
    have h2 : (y - x) / x ≤ 2 * (y - x) := (by rw [div_le_iff₀ hxpos]; nlinarith only [hx, hxy]); linarith only [h1, h2]
  rw [abs_le]
  rcases le_total a b with hab | hba
  · have h1 := hle a b ha hab
    have h2 : Real.log a ≤ Real.log b := Real.log_le_log (by linarith only [ha]) hab
    have habs : |a - b| = b - a := (by rw [abs_of_nonpos (by linarith only [hab])]; ring); rw [habs]; constructor <;> linarith only [h1, h2, hab]
  · have h1 := hle b a hb hba
    have h2 : Real.log b ≤ Real.log a := Real.log_le_log (by linarith only [hb]) hba; have habs : |a - b| = a - b := abs_of_nonneg (by linarith only [hba])
    rw [habs]; constructor <;> linarith only [h1, h2, hba]

private lemma win52_step_F_bound {A' γ r : ℝ} (hγ : 0 ≤ γ) {n j : ℕ}
    (hj1 : 1 ≤ j) (h2j : 2 * j ≤ n)
    (hL1 : 100 ≤ Real.log ((n - 1 : ℕ) : ℝ))
    (hp1 : win52P A' (n - 1) < 1 / 2) (hp2 : win52P A' n < 1 / 2) :
    |(Real.log (win52Mu A' n j) - γ * Real.log (Real.log (n : ℝ)) - Real.log r) - (Real.log (win52Mu A' (n - 1) j) - γ * Real.log (Real.log ((n - 1 : ℕ) : ℝ)) - Real.log r)|
      ≤ (20 + 12 * |A'| + 2 * γ) * (j : ℝ) ^ 2 / (n : ℝ) := by
  have hn_ge2 : 2 ≤ n := (by omega); have hjn : j + 1 ≤ n := by omega
  have hj_le_pred : j ≤ n - 1 := (by omega); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); have hnm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := (by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num); have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hj_le_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := (by nlinarith only [hj_ge1]); have h1_le_sq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith only [hj_ge1]
  set L1 := Real.log ((n - 1 : ℕ) : ℝ); set L2 := Real.log (n : ℝ); set l1 := Real.log L1; set l2 := Real.log L2
  have hL1_pos : 0 < L1 := (by linarith only [hL1]); have hL1_le_L2 : L1 ≤ L2 := Real.log_le_log hnm_pos (by exact_mod_cast (by omega : n - 1 ≤ n))
  have hL2_ge : 100 ≤ L2 := (by linarith only [hL1, hL1_le_L2]); have hL2_pos : 0 < L2 := by linarith only [hL2_ge]
  have hl1_pos : 0 < l1 := Real.log_pos (by linarith only [hL1]); have hl1_le_L1 : l1 ≤ L1 := le_trans (Real.log_le_sub_one_of_pos hL1_pos) (by linarith only [hL1_pos])
  have hL_diff_nn : 0 ≤ L2 - L1 := by linarith only [hL1_le_L2]
  have hL_diff : L2 - L1 ≤ 2 / (n : ℝ) := by
    have h1 : L2 - L1 = Real.log (1 + 1 / ((n - 1 : ℕ) : ℝ)) := by
      rw [← Real.log_div hn_pos.ne' hnm_pos.ne']; congr 1
      rw [hnm_eq]; field_simp [show (n : ℝ) - 1 ≠ 0 by linarith only [hnm_pos, hnm_eq]]; ring
    have h2 : Real.log (1 + 1 / ((n - 1 : ℕ) : ℝ)) ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < 1 / ((n - 1 : ℕ) : ℝ) := (by positivity); exact log_one_add_le (by linarith only [hpos])
    have h3 : 1 / ((n - 1 : ℕ) : ℝ) ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ hnm_pos hn_pos, hnm_eq]
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn_ge2); linarith only [hn2R]
    linarith only [h1, h2, h3]
  have hl_diff_nn : 0 ≤ l2 - l1 := by linarith only [Real.log_le_log hL1_pos hL1_le_L2]
  have hl_diff : l2 - l1 ≤ 2 / (n : ℝ) := by
    have h1 : l2 - l1 = Real.log (1 + (L2 - L1) / L1) := by rw [← Real.log_div hL2_pos.ne' hL1_pos.ne']; congr 1; field_simp [hL1_pos.ne']; ring
    have h2 : Real.log (1 + (L2 - L1) / L1) ≤ (L2 - L1) / L1 := log_one_add_le (by have : 0 ≤ (L2 - L1) / L1 := div_nonneg hL_diff_nn hL1_pos.le; linarith only [this])
    have h3 : (L2 - L1) / L1 ≤ L2 - L1 := div_le_self hL_diff_nn (by linarith only [hL1]); linarith only [h1, h2, h3, hL_diff]
  -- Term A: binomial difference
  have hA : |Real.log (n.choose j : ℝ) - Real.log ((n - 1).choose j : ℝ)| ≤ 2 * (j : ℝ) / (n : ℝ) := by
    have hch1 : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega)); have hch0 : (0 : ℝ) < ((n - 1).choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj_le_pred)
    have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); have hnj_eq : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
    have hsub : Real.log (n.choose j : ℝ) - Real.log ((n - 1).choose j : ℝ) = Real.log (1 + (j : ℝ) / ((n - j : ℕ) : ℝ)) := by
      rw [← Real.log_div hch1.ne' hch0.ne', choose_pred_ratio hj1 hjn]
      congr 1; rw [hnj_eq]; field_simp [show (n : ℝ) - (j : ℝ) ≠ 0 by linarith only [hnj_pos, hnj_eq]]; ring
    have hrat_nn : 0 ≤ (j : ℝ) / ((n - j : ℕ) : ℝ) := (by positivity); have hnn : 0 ≤ Real.log (1 + (j : ℝ) / ((n - j : ℕ) : ℝ)) := Real.log_nonneg (by linarith only [hrat_nn])
    have hup1 : Real.log (1 + (j : ℝ) / ((n - j : ℕ) : ℝ)) ≤ (j : ℝ) / ((n - j : ℕ) : ℝ) := log_one_add_le (by linarith only [hrat_nn])
    have hup2 : (j : ℝ) / ((n - j : ℕ) : ℝ) ≤ 2 * (j : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hnj_pos hn_pos, hnj_eq]
      have h2jR : 2 * (j : ℝ) ≤ (n : ℝ) := (by exact_mod_cast h2j); nlinarith only [h2jR, hj_ge1]
    rw [hsub, abs_of_nonneg hnn]; linarith only [hup1, hup2]
  -- Term B: q difference
  have hq_diff : |win52Q A' n - win52Q A' (n - 1)| ≤ (16 + 12 * |A'|) / (n : ℝ) := by
    have hp_diff : |win52P A' n - win52P A' (n - 1)| ≤ (8 + 6 * |A'|) / (n : ℝ) := by
      have hp_eq : win52P A' n - win52P A' (n - 1) = (4 / L2 - 4 / L1) + A' * (l2 / L2 ^ 2 - l1 / L1 ^ 2) := by unfold win52P win52PSeq; dsimp only [L1, L2, l1, l2]; ring
      have ht1 : |4 / L2 - 4 / L1| ≤ 8 / (n : ℝ) := by
        have hrew : 4 / L2 - 4 / L1 = -(4 * (L2 - L1) / (L1 * L2)) := by field_simp [hL1_pos.ne', hL2_pos.ne']; ring
        rw [hrew, abs_neg, abs_of_nonneg (by positivity)]; have h1 : 4 * (L2 - L1) / (L1 * L2) ≤ 4 * (L2 - L1) := div_le_self (by positivity) (by nlinarith only [hL1, hL2_ge])
        linarith only [h1, hL_diff, show 4 * (2 / (n : ℝ)) = 8 / (n : ℝ) by ring]
      have ht2 : |l2 / L2 ^ 2 - l1 / L1 ^ 2| ≤ 6 / (n : ℝ) := by
        have hrew : l2 / L2 ^ 2 - l1 / L1 ^ 2 = (l2 - l1) / L2 ^ 2 - l1 * ((L2 - L1) * (L2 + L1) / (L1 ^ 2 * L2 ^ 2)) := by field_simp [hL1_pos.ne', hL2_pos.ne']; ring
        rw [hrew]; have htri := abs_sub ((l2 - l1) / L2 ^ 2) (l1 * ((L2 - L1) * (L2 + L1) / (L1 ^ 2 * L2 ^ 2)))
        have ha1 : |(l2 - l1) / L2 ^ 2| ≤ 2 / (n : ℝ) := by rw [abs_of_nonneg (by positivity)]; exact le_trans (div_le_self hl_diff_nn (by nlinarith only [hL2_ge])) hl_diff
        have ha2 : |l1 * ((L2 - L1) * (L2 + L1) / (L1 ^ 2 * L2 ^ 2))| ≤ 4 / (n : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          have h1 : l1 * ((L2 - L1) * (L2 + L1) / (L1 ^ 2 * L2 ^ 2)) ≤ L1 * ((L2 - L1) * (2 * L2) / (L1 ^ 2 * L2 ^ 2)) := by
            have hnum : (L2 - L1) * (L2 + L1) ≤ (L2 - L1) * (2 * L2) := mul_le_mul_of_nonneg_left (by linarith only [hL1_le_L2]) hL_diff_nn
            exact mul_le_mul hl1_le_L1 (div_le_div_of_nonneg_right hnum (by positivity)) (by positivity) hL1_pos.le
          have h2 : L1 * ((L2 - L1) * (2 * L2) / (L1 ^ 2 * L2 ^ 2)) = 2 * (L2 - L1) / (L1 * L2) := by field_simp [hL1_pos.ne', hL2_pos.ne']
          have h3 : 2 * (L2 - L1) / (L1 * L2) ≤ 2 * (L2 - L1) := div_le_self (by positivity) (by nlinarith only [hL1, hL2_ge])
          linarith only [h1, h2, h3, hL_diff, show 2 * (2 / (n : ℝ)) = 4 / (n : ℝ) by ring]
        linarith only [htri, ha1, ha2, show 2 / (n : ℝ) + 4 / (n : ℝ) = 6 / (n : ℝ) by ring]
      rw [hp_eq]; have htri := abs_add_le (4 / L2 - 4 / L1) (A' * (l2 / L2 ^ 2 - l1 / L1 ^ 2)); rw [abs_mul] at htri; have hm := mul_le_mul_of_nonneg_left ht2 (abs_nonneg A')
      linarith only [htri, ht1, hm, show 8 / (n : ℝ) + |A'| * (6 / (n : ℝ)) = (8 + 6 * |A'|) / (n : ℝ) by ring]
    have hq_eq : win52Q A' n - win52Q A' (n - 1) = -(Real.log (1 - win52P A' n) - Real.log (1 - win52P A' (n - 1))) := (by unfold win52Q win52QSeq win52P; ring); rw [hq_eq, abs_neg]
    have hlogb := abs_log_sub_le_two_mul (show 1 / 2 ≤ 1 - win52P A' n by linarith only [hp2])
      (show 1 / 2 ≤ 1 - win52P A' (n - 1) by linarith only [hp1])
    have habs_eq : |(1 - win52P A' n) - (1 - win52P A' (n - 1))| = |win52P A' n - win52P A' (n - 1)| := by rw [show (1 - win52P A' n) - (1 - win52P A' (n - 1)) = -(win52P A' n - win52P A' (n - 1)) by ring, abs_neg]
    rw [habs_eq] at hlogb
    linarith only [hlogb, hp_diff, show 2 * ((8 + 6 * |A'|) / (n : ℝ)) = (16 + 12 * |A'|) / (n : ℝ) by ring]
  -- Combine Terms A, B, C
  have hlog2 := log_win52MuSeq (A' := fun _ => A') (n := n) (j := j) (by omega) (by unfold win52P at hp2; linarith only [hp2])
  have hlog1 := log_win52MuSeq (A' := fun _ => A') (n := n - 1) (j := j) hj_le_pred (by unfold win52P at hp1; linarith only [hp1])
  have hdiff_eq : (Real.log (win52Mu A' n j) - γ * l2 - Real.log r) - (Real.log (win52Mu A' (n - 1) j) - γ * l1 - Real.log r)
      = (Real.log (n.choose j : ℝ) - Real.log ((n - 1).choose j : ℝ)) - ((j : ℝ) * ((j : ℝ) - 1) / 2) * (win52Q A' n - win52Q A' (n - 1))
        - γ * (l2 - l1) := by
    change (Real.log (win52MuSeq (fun _ => A') n j) - γ * l2 - Real.log r) - (Real.log (win52MuSeq (fun _ => A') (n - 1) j) - γ * l1 - Real.log r) = _; rw [hlog2, hlog1]; unfold win52Q; ring
  have hB : |((j : ℝ) * ((j : ℝ) - 1) / 2) * (win52Q A' n - win52Q A' (n - 1))| ≤ (16 + 12 * |A'|) * (j : ℝ) ^ 2 / (n : ℝ) := by
    rw [abs_mul]
    have hcoeff_nn : 0 ≤ (j : ℝ) * ((j : ℝ) - 1) / 2 := (by nlinarith only [hj_ge1]); have hcoeff_le : (j : ℝ) * ((j : ℝ) - 1) / 2 ≤ (j : ℝ) ^ 2 := by nlinarith only [hj_ge1]
    rw [abs_of_nonneg hcoeff_nn]; have h1 := mul_le_mul hcoeff_le hq_diff (abs_nonneg _) (sq_nonneg (j : ℝ))
    linarith only [h1, show (j : ℝ) ^ 2 * ((16 + 12 * |A'|) / (n : ℝ)) = (16 + 12 * |A'|) * (j : ℝ) ^ 2 / (n : ℝ) by ring]
  have hC : |γ * (l2 - l1)| ≤ 2 * γ * (j : ℝ) ^ 2 / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg hγ, abs_of_nonneg hl_diff_nn]
    have h1 : γ * (l2 - l1) ≤ 2 * γ / (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hl_diff hγ
      linarith only [hm, show γ * (2 / (n : ℝ)) = 2 * γ / (n : ℝ) by ring]
    have h2 : 2 * γ / (n : ℝ) ≤ 2 * γ * (j : ℝ) ^ 2 / (n : ℝ) := (by rw [div_le_div_iff_of_pos_right hn_pos]; nlinarith only [hγ, h1_le_sq]); linarith only [h1, h2]
  have hA2 : 2 * (j : ℝ) / (n : ℝ) ≤ 2 * (j : ℝ) ^ 2 / (n : ℝ) := by rw [div_le_div_iff_of_pos_right hn_pos]; linarith only [hj_le_sq]
  have htri1 := abs_sub ((Real.log (n.choose j : ℝ) - Real.log ((n - 1).choose j : ℝ)) - ((j : ℝ) * ((j : ℝ) - 1) / 2) * (win52Q A' n - win52Q A' (n - 1))) (γ * (l2 - l1))
  have htri2 := abs_sub (Real.log (n.choose j : ℝ) - Real.log ((n - 1).choose j : ℝ))
    (((j : ℝ) * ((j : ℝ) - 1) / 2) * (win52Q A' n - win52Q A' (n - 1)))
  change |(Real.log (win52Mu A' n j) - γ * l2 - Real.log r) - (Real.log (win52Mu A' (n - 1) j) - γ * l1 - Real.log r)| ≤ _; rw [hdiff_eq]
  have hcomb : 2 * (j : ℝ) ^ 2 / (n : ℝ) + (16 + 12 * |A'|) * (j : ℝ) ^ 2 / (n : ℝ) + 2 * γ * (j : ℝ) ^ 2 / (n : ℝ) ≤ (20 + 12 * |A'| + 2 * γ) * (j : ℝ) ^ 2 / (n : ℝ) := by rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hn_pos]; nlinarith only [h1_le_sq]
  linarith only [htri1, htri2, hA, hA2, hB, hC, hcomb]

/-- **Subsequence Phase Existence (Paper 13 v3 Section 12.6 / Blueprint Section 3):**
For every `A' : ℝ`, `γ ≥ 0`, and `r > 0`, there exists a strictly increasing integer subsequence
`ns : ℕ → ℕ` attaining `μ_a(ns k) / (log (ns k))^γ → r`. -/
theorem exists_tuned_phase_subseq_window52 (A' : ℝ) {γ r : ℝ} (hγ : 0 ≤ γ) (hr : 0 < r) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun k : ℕ => win52MuA A' (ns k) / (Real.log (ns k : ℝ)) ^ γ) atTop (nhds r) := by
  let fA : ℕ → ℝ := fun _ => A'; have hAb : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |fA n| ≤ M := ⟨|A'|, Eventually.of_forall (fun _ => le_rfl)⟩
  let F : ℕ → ℕ → ℝ := fun j n => Real.log (win52Mu A' n j) - γ * Real.log (Real.log (n : ℝ)) - Real.log r; let nLo : ℕ → ℕ := fun j => Nat.floor (Real.exp ((11 / 10 : ℝ) * Real.sqrt (j : ℝ)))
  let nHi : ℕ → ℕ := fun j => Nat.ceil (Real.exp ((19 / 10 : ℝ) * Real.sqrt (j : ℝ)))
  -- Collect all eventual conditions in `n` above a single threshold `N0`
  have htail_n : ∀ᶠ n : ℕ in atTop,
      (2 ≤ n ∧ 100 ≤ Real.log (n : ℝ) ∧ 0 < win52PSeq fA n ∧ win52PSeq fA n < 1 / 2 ∧ 0 < win52QSeq fA n ∧ 0 < win52HSeq fA n ∧ Real.log (n : ℝ) / 5 ≤ win52HSeq fA n ∧ win52HSeq fA n ≤ Real.log (n : ℝ) / 3) ∧
      (3.9 < win52QSeq fA n * Real.log (n : ℝ) ∧ win52QSeq fA n * Real.log (n : ℝ) < 4.1) ∧
      (win52AlphaPlusSeq fA n ≤ n ∧ 1 / Real.log (Real.log (n : ℝ)) ≤ win52MuASeq fA n ∧ ∀ i : ℕ, win52AlphaPlusSeq fA n < i → win52MuSeq fA n i < 1 / Real.log (Real.log (n : ℝ))) ∧
      (1 / r + 1 ≤ Real.log (Real.log (n : ℝ))) ∧
      (r * Real.exp 1 * (Real.log (n : ℝ)) ^ (γ + 1) * Real.exp (-(Real.log (n : ℝ) / 2)) < 1) := by
    have hkill : Tendsto (fun n : ℕ => r * Real.exp 1 * (Real.log (n : ℝ)) ^ (γ + 1) * Real.exp (-(Real.log (n : ℝ) / 2))) atTop (nhds 0) := by
      have h0 := (tendsto_log_rpow_div_rpow_zero (γ + 1) (1 / 2 : ℝ) (by norm_num)).const_mul (r * Real.exp 1); rw [mul_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp : Real.exp (-(Real.log (n : ℝ) / 2)) = ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := (by rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]; congr 1; ring); rw [hexp, div_eq_mul_inv]; ring
    filter_upwards [win52_pqH_eventually hAb, (win52QSeq_mul_log_tendsto hAb).eventually (Ioo_mem_nhds (by norm_num : (3.9 : ℝ) < 4) (by norm_num : (4 : ℝ) < 4.1)), win52AlphaPlusSeq_spec hAb,
      tendsto_log_log_nat_atTop.eventually_ge_atTop (1 / r + 1),
      hkill.eventually (Iio_mem_nhds one_pos)] with n h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  rcases eventually_atTop.mp htail_n with ⟨N0, hN0⟩
  -- Choose `J0` large enough for all `j ≥ J0`
  let Cstep : ℝ := 20 + 12 * |A'| + 2 * γ; let J0 : ℕ := max 100000 (max (Nat.ceil (81000 * Cstep) + 1) (max (Nat.ceil (100 * (γ + |Real.log r| + 10)) + 1) (Nat.ceil (Real.log (N0 + 2 : ℝ)) ^ 2 + 10)))
  -- Key properties for every `j ≥ J0`
  have hmain : ∀ j : ℕ, J0 ≤ j →
      ∃ n : ℕ, nLo j + 1 ≤ n ∧ n ≤ nHi j ∧ j ≤ n ∧
        win52AlphaPlus A' n = j ∧
        0 ≤ F j n ∧ F j n ≤ 1 / (j : ℝ) := by
    intro j hj; have hj100k : 100000 ≤ j := le_trans (le_max_left _ _) hj
    have hjR : (100000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj100k
    have hsqj_ge : (300 : ℝ) ≤ Real.sqrt (j : ℝ) := by rw [Real.le_sqrt (by norm_num) (by linarith only [hjR])]; linarith only [hjR]
    have hsqj_pos : 0 < Real.sqrt (j : ℝ) := (by linarith only [hsqj_ge]); have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith only [hjR]
    have hexpLo_ge : (j : ℝ) ^ 4 / 40320 ≤ Real.exp ((11 / 10 : ℝ) * Real.sqrt (j : ℝ)) := by
      have h1 := exp_ge_pow8_div (show 0 ≤ (11 / 10 : ℝ) * Real.sqrt (j : ℝ) by positivity)
      have h2 : (j : ℝ) ^ 4 ≤ ((11 / 10 : ℝ) * Real.sqrt (j : ℝ)) ^ 8 := by
        have hsq : (Real.sqrt (j : ℝ)) ^ 8 = (j : ℝ) ^ 4 := by rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt hj_pos.le]
        rw [mul_pow, hsq]; have h11 : (1 : ℝ) ≤ (11 / 10 : ℝ) ^ 8 := one_le_pow₀ (by norm_num); nlinarith only [h11, pow_nonneg hj_pos.le 4]
      linarith only [h1, div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 40320)]
    have hj4_ge : (100000 : ℝ) ^ 2 * (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 4 := by
      have hj2 : (100000 : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := (by nlinarith only [hjR]); nlinarith only [hj2, sq_nonneg (j : ℝ), show (j : ℝ) ^ 4 = (j : ℝ) ^ 2 * (j : ℝ) ^ 2 by ring]
    have hexpLo_big : 2 ≤ Real.exp ((11 / 10 : ℝ) * Real.sqrt (j : ℝ)) := by
      have : (2 : ℝ) ≤ (j : ℝ) ^ 4 / 40320 := (by nlinarith only [hj4_ge, hjR]); linarith only [this, hexpLo_ge]
    have hnLo_ge_half : (1 / 2 : ℝ) * Real.exp ((11 / 10 : ℝ) * Real.sqrt (j : ℝ)) ≤ (nLo j : ℝ) := by have hfl := Nat.sub_one_lt_floor (Real.exp ((11 / 10 : ℝ) * Real.sqrt (j : ℝ))); dsimp only [nLo]; linarith only [hfl, hexpLo_big]
    have hnLo_ge_j4 : (j : ℝ) ^ 4 / 80640 ≤ (nLo j : ℝ) := by linarith only [hnLo_ge_half, hexpLo_ge]
    have hnLo_le : (nLo j : ℝ) ≤ Real.exp ((11 / 10 : ℝ) * Real.sqrt (j : ℝ)) := Nat.floor_le (Real.exp_pos _).le; have hnHi_ge : Real.exp ((19 / 10 : ℝ) * Real.sqrt (j : ℝ)) ≤ (nHi j : ℝ) := Nat.le_ceil _
    have hnHi_le : (nHi j : ℝ) ≤ 2 * Real.exp ((19 / 10 : ℝ) * Real.sqrt (j : ℝ)) := by
      have hce := Nat.ceil_lt_add_one (Real.exp_pos ((19 / 10 : ℝ) * Real.sqrt (j : ℝ))).le; have hge1 : 1 ≤ Real.exp ((19 / 10 : ℝ) * Real.sqrt (j : ℝ)) := Real.one_le_exp (by positivity)
      dsimp only [nHi]; linarith only [hce, hge1]
    have hnLo_ge_N0 : N0 + 1 ≤ nLo j := by
      have hJ : Nat.ceil (Real.log (N0 + 2 : ℝ)) ^ 2 + 10 ≤ j := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hj))
      have hlogN : Real.log (N0 + 2 : ℝ) ≤ Real.sqrt (j : ℝ) := by
        have hc := Nat.le_ceil (Real.log (N0 + 2 : ℝ)); have hnat : Nat.ceil (Real.log (N0 + 2 : ℝ)) ^ 2 ≤ j := le_trans (Nat.le_add_right _ 10) hJ
        have hc2 : (Nat.ceil (Real.log (N0 + 2 : ℝ)) : ℝ) ^ 2 ≤ (j : ℝ) := (by exact_mod_cast hnat); exact le_trans hc ((Real.le_sqrt (Nat.cast_nonneg _) hj_pos.le).mpr hc2)
      have hexpN : (N0 + 2 : ℝ) ≤ Real.exp (Real.sqrt (j : ℝ)) := by
        have hpos : (0 : ℝ) < (N0 + 2 : ℝ) := (by positivity); rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hlogN
      have h1 : (N0 + 2 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp ((11 / 10 : ℝ) * Real.sqrt (j : ℝ)) := by
        have hrat : (2 : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * Real.sqrt (j : ℝ)) := by have := Real.add_one_le_exp ((1 / 10 : ℝ) * Real.sqrt (j : ℝ)); linarith only [this, hsqj_ge]
        have hmul : 2 * Real.exp (Real.sqrt (j : ℝ)) ≤ Real.exp ((11 / 10 : ℝ) * Real.sqrt (j : ℝ)) := by
          rw [show (11 / 10 : ℝ) * Real.sqrt (j : ℝ) = (1 / 10 : ℝ) * Real.sqrt (j : ℝ) + Real.sqrt (j : ℝ) by ring, Real.exp_add]
          exact mul_le_mul_of_nonneg_right hrat (Real.exp_pos _).le
        linarith only [hexpN, hmul]
      exact_mod_cast (show ((N0 + 1 : ℕ) : ℝ) ≤ (nLo j : ℝ) by push_cast; linarith only [h1, hnLo_ge_half])
    have hnLo_lt_nHi : nLo j + 1 ≤ nHi j := by
      have hrat : (2 : ℝ) ≤ Real.exp ((8 / 10 : ℝ) * Real.sqrt (j : ℝ)) := by have := Real.add_one_le_exp ((8 / 10 : ℝ) * Real.sqrt (j : ℝ)); linarith only [this, hsqj_ge]
      have hmul : 2 * Real.exp ((11 / 10 : ℝ) * Real.sqrt (j : ℝ)) ≤ Real.exp ((19 / 10 : ℝ) * Real.sqrt (j : ℝ)) := by
        rw [show (19 / 10 : ℝ) * Real.sqrt (j : ℝ) = (8 / 10 : ℝ) * Real.sqrt (j : ℝ) + (11 / 10 : ℝ) * Real.sqrt (j : ℝ) by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hrat (Real.exp_pos _).le
      exact_mod_cast (show ((nLo j + 1 : ℕ) : ℝ) ≤ (nHi j : ℝ) by push_cast; linarith only [hnLo_le, hnHi_ge, hmul, hexpLo_big])
    -- Uniform log bounds on `[nLo j, nHi j]`
    have hlog_band : ∀ n : ℕ, nLo j ≤ n → n ≤ nHi j →
        (11 / 10 : ℝ) * Real.sqrt (j : ℝ) - 1 ≤ Real.log (n : ℝ) ∧
        Real.log (n : ℝ) ≤ (19 / 10 : ℝ) * Real.sqrt (j : ℝ) + 1 ∧
        (Real.log (n : ℝ)) ^ 2 / 5 ≤ (j : ℝ) ∧
        (j : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 + 1 ∧
        4 * (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) ∧
        2 * j ≤ n := by
      intro n hlo hhi
      have hnR_lo : (nLo j : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hlo); have hnR_hi : (n : ℝ) ≤ (nHi j : ℝ) := by exact_mod_cast hhi
      have hlog2_lt1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos two_pos; linarith only [this]
      have hL_lo : (11 / 10 : ℝ) * Real.sqrt (j : ℝ) - 1 ≤ Real.log (n : ℝ) := by
        have h1 := Real.log_le_log (by positivity : 0 < (1 / 2 : ℝ) * Real.exp ((11 / 10 : ℝ) * Real.sqrt (j : ℝ)))
          (le_trans hnLo_ge_half hnR_lo)
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at h1; linarith only [h1, hlog2_lt1]
      have hL_hi : Real.log (n : ℝ) ≤ (19 / 10 : ℝ) * Real.sqrt (j : ℝ) + 1 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR_lo, hnLo_ge_half, hexpLo_big]
        have h1 := Real.log_le_log hn_pos (le_trans hnR_hi hnHi_le); rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1; linarith only [h1, hlog2_lt1]
      have hL_lo' : (109 / 100 : ℝ) * Real.sqrt (j : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hL_lo, hsqj_ge]
      have hL_hi' : Real.log (n : ℝ) ≤ (191 / 100 : ℝ) * Real.sqrt (j : ℝ) := by linarith only [hL_hi, hsqj_ge]
      have hsq_eq : (Real.sqrt (j : ℝ)) ^ 2 = (j : ℝ) := Real.sq_sqrt hj_pos.le
      have hL2_ge : (j : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by have h := pow_le_pow_left₀ (by positivity) hL_lo' 2; rw [mul_pow, hsq_eq] at h; nlinarith only [h, hjR]
      have hL2_le : (Real.log (n : ℝ)) ^ 2 ≤ 4 * (j : ℝ) := by have h := pow_le_pow_left₀ (by linarith only [hL_lo', hsqj_ge]) hL_hi' 2; rw [mul_pow, hsq_eq] at h; nlinarith only [h, hjR]
      have h4L4 : 4 * (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) := by
        have hL4 : (Real.log (n : ℝ)) ^ 4 ≤ 16 * (j : ℝ) ^ 2 := by
          have h := pow_le_pow_left₀ (sq_nonneg _) hL2_le 2
          linarith only [h, show ((Real.log (n : ℝ)) ^ 2) ^ 2 = (Real.log (n : ℝ)) ^ 4 by ring, show (4 * (j : ℝ)) ^ 2 = 16 * (j : ℝ) ^ 2 by ring]
        have hj4_big : 64 * (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 4 / 80640 := by
          have : (64 * 80640 : ℝ) ≤ (j : ℝ) ^ 2 := (by nlinarith only [hjR]); have hmul := mul_le_mul_of_nonneg_right this (sq_nonneg (j : ℝ))
          linarith only [hmul, show (j : ℝ) ^ 2 * (j : ℝ) ^ 2 = (j : ℝ) ^ 4 by ring]
        linarith only [hL4, hj4_big, hnLo_ge_j4, hnR_lo]
      have h2j : 2 * j ≤ n := by
        exact_mod_cast (show (2 * (j : ℝ)) ≤ (n : ℝ) by
          have : 2 * (j : ℝ) ≤ (j : ℝ) ^ 4 / 80640 := by nlinarith only [hj4_ge, hjR]
          linarith only [this, hnLo_ge_j4, hnR_lo])
      exact ⟨hL_lo, hL_hi, by linarith only [hL2_le], by linarith only [hL2_ge], h4L4, h2j⟩
    -- Helper: `log j ≤ 0.2 * √j`
    have hlogj_le : Real.log (j : ℝ) ≤ (2 / 10 : ℝ) * Real.sqrt (j : ℝ) := by
      have h1 : Real.log (j : ℝ) = 2 * Real.log (Real.sqrt (j : ℝ)) := by rw [Real.log_sqrt hj_pos.le]; ring
      have h2 : Real.log (Real.sqrt (j : ℝ)) = Real.log 16 + Real.log (Real.sqrt (j : ℝ) / 16) := by rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
      have h3 : Real.log 16 ≤ 4 := by
        have h16 : (16 : ℝ) = 2 ^ (4 : ℕ) := (by norm_num); have hl2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos two_pos; linarith only [this]
        rw [h16, Real.log_pow]; push_cast; linarith only [hl2]
      have h4 : Real.log (Real.sqrt (j : ℝ) / 16) ≤ Real.sqrt (j : ℝ) / 16 - 1 := Real.log_le_sub_one_of_pos (by positivity); linarith only [h1, h2, h3, h4, hsqj_ge]
    -- Helper: `100 * (γ + |log r| + 10) ≤ j`
    have hj_param : 100 * (γ + |Real.log r| + 10) ≤ (j : ℝ) := by
      have hJ : Nat.ceil (100 * (γ + |Real.log r| + 10)) + 1 ≤ j := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hj))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil _ ≤ j))
    -- 1. Negative sign at `nLo j`
    have hF_lo : F j (nLo j) < 0 := by
      have hb := hlog_band (nLo j) le_rfl (by omega); have hn_tail := hN0 (nLo j) (by omega); set L := Real.log (nLo j : ℝ)
      have hL_pos : 0 < L := by linarith only [hn_tail.1.2.1]
      have hL_le_sq : L ≤ (11 / 10 : ℝ) * Real.sqrt (j : ℝ) := by
        have hpos : (0 : ℝ) < (nLo j : ℝ) := (by linarith only [hnLo_ge_half, hexpLo_big]); have := Real.log_le_log hpos hnLo_le; rwa [Real.log_exp] at this
      have htwo := win52_log_mu_two_sided (A' := fA) hn_tail.1.2.1 hb.2.2.2.2.1 hn_tail.1.2.2.2.1 hb.2.2.1 hb.2.2.2.1; rw [Real.log_div (Nat.cast_pos.mpr (by omega)).ne' hj_pos.ne', abs_le] at htwo
      have hq_lo : 3.9 / L < win52QSeq fA (nLo j) := (div_lt_iff₀ hL_pos).mpr hn_tail.2.1.1
      have hq_lo' : 3.9 / ((11 / 10 : ℝ) * Real.sqrt (j : ℝ)) ≤ win52QSeq fA (nLo j) := le_trans (div_le_div_of_nonneg_left (by norm_num) hL_pos hL_le_sq) hq_lo.le
      have hqj : 3.5 * Real.sqrt (j : ℝ) ≤ win52QSeq fA (nLo j) * ((j : ℝ) - 1) := by
        have h1 := mul_le_mul_of_nonneg_right hq_lo' (show 0 ≤ (j : ℝ) - 1 by linarith only [hjR])
        have h2 : 3.5 * Real.sqrt (j : ℝ) ≤ 3.9 / ((11 / 10 : ℝ) * Real.sqrt (j : ℝ)) * ((j : ℝ) - 1) := by rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; have hsq : Real.sqrt (j : ℝ) * Real.sqrt (j : ℝ) = (j : ℝ) := Real.mul_self_sqrt hj_pos.le; nlinarith only [hsq, hjR]
        linarith only [h1, h2]
      have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by linarith only [hjR])
      have hbr : L - Real.log (j : ℝ) + 1 - win52QSeq fA (nLo j) * ((j : ℝ) - 1) / 2 ≤ -(1 / 2 : ℝ) * Real.sqrt (j : ℝ) := by linarith only [hL_le_sq, hlogj_nn, hqj, hsqj_ge]
      have hmu_up : Real.log (win52Mu A' (nLo j) j) ≤ -(1 / 2 : ℝ) * (j : ℝ) * Real.sqrt (j : ℝ) + 3 * L := by
        have hl_le : Real.log L ≤ L := le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith only [hL_pos]); have hm := mul_le_mul_of_nonneg_left hbr hj_pos.le
        change Real.log (win52MuSeq fA (nLo j) j) ≤ _; nlinarith only [htwo.2, hm, hl_le]
      have hl_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hn_tail.1.2.1]); have hgam_nn : 0 ≤ γ * Real.log L := mul_nonneg hγ hl_nn
      have hr_bd : -Real.log r ≤ |Real.log r| := neg_le_abs _; dsimp only [F]; change Real.log (win52Mu A' (nLo j) j) - γ * Real.log L - Real.log r < 0
      nlinarith only [hmu_up, hL_le_sq, hgam_nn, hr_bd, hj_param, hsqj_ge, hjR, hγ]
    -- 2. Positive sign at `nHi j`
    have hF_hi : 0 < F j (nHi j) := by
      have hb := hlog_band (nHi j) (by omega) le_rfl; have hn_tail := hN0 (nHi j) (by omega); set L := Real.log (nHi j : ℝ)
      have hL_pos : 0 < L := by linarith only [hn_tail.1.2.1]
      have hL_ge_sq : (19 / 10 : ℝ) * Real.sqrt (j : ℝ) ≤ L := by have := Real.log_le_log (Real.exp_pos _) hnHi_ge; rwa [Real.log_exp] at this
      have htwo := win52_log_mu_two_sided (A' := fA) hn_tail.1.2.1 hb.2.2.2.2.1 hn_tail.1.2.2.2.1 hb.2.2.1 hb.2.2.2.1; rw [Real.log_div (Nat.cast_pos.mpr (by omega)).ne' hj_pos.ne', abs_le] at htwo
      have hq_hi : win52QSeq fA (nHi j) < 4.1 / L := (lt_div_iff₀ hL_pos).mpr hn_tail.2.1.2
      have hq_hi' : win52QSeq fA (nHi j) ≤ 4.1 / ((19 / 10 : ℝ) * Real.sqrt (j : ℝ)) := le_trans hq_hi.le (div_le_div_of_nonneg_left (by norm_num) (by positivity) hL_ge_sq)
      have hqj : win52QSeq fA (nHi j) * ((j : ℝ) - 1) ≤ 2.2 * Real.sqrt (j : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hq_hi' (show 0 ≤ (j : ℝ) - 1 by linarith only [hjR])
        have h2 : 4.1 / ((19 / 10 : ℝ) * Real.sqrt (j : ℝ)) * ((j : ℝ) - 1) ≤ 2.2 * Real.sqrt (j : ℝ) := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; have hsq : Real.sqrt (j : ℝ) * Real.sqrt (j : ℝ) = (j : ℝ) := Real.mul_self_sqrt hj_pos.le; nlinarith only [hsq, hjR]
        linarith only [h1, h2]
      have hbr : (1 / 2 : ℝ) * Real.sqrt (j : ℝ) ≤ L - Real.log (j : ℝ) + 1 - win52QSeq fA (nHi j) * ((j : ℝ) - 1) / 2 := by linarith only [hL_ge_sq, hlogj_le, hqj, hsqj_ge]
      have hl_le : Real.log L ≤ L := le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith only [hL_pos])
      have hmu_lo : (1 / 2 : ℝ) * (j : ℝ) * Real.sqrt (j : ℝ) - 3 * L ≤ Real.log (win52Mu A' (nHi j) j) := by have hm := mul_le_mul_of_nonneg_left hbr hj_pos.le; change _ ≤ Real.log (win52MuSeq fA (nHi j) j); nlinarith only [htwo.1, hm, hl_le]
      have hgam_le : γ * Real.log L ≤ γ * L := mul_le_mul_of_nonneg_left hl_le hγ; have hr_bd : Real.log r ≤ |Real.log r| := le_abs_self _
      have hL_up : L ≤ 2 * Real.sqrt (j : ℝ) := (by linarith only [hb.2.1, hsqj_ge]); have hgam_up : γ * L ≤ γ * (2 * Real.sqrt (j : ℝ)) := mul_le_mul_of_nonneg_left hL_up hγ
      have hγ_le : γ ≤ (j : ℝ) / 100 := by linarith only [hj_param, abs_nonneg (Real.log r)]
      have hγ_mul : γ * (2 * Real.sqrt (j : ℝ)) ≤ (2 / 100 : ℝ) * (j : ℝ) * Real.sqrt (j : ℝ) := by nlinarith only [hγ_le, hsqj_pos]
      dsimp only [F]; change 0 < Real.log (win52Mu A' (nHi j) j) - γ * Real.log L - Real.log r; nlinarith only [hmu_lo, hgam_le, hgam_up, hγ_mul, hr_bd, hL_up, hj_param, hsqj_ge, hjR, hγ]
    -- 3. Discrete crossing on `[nLo j + 1, nHi j]`
    let S : Finset ℕ := (Finset.Icc (nLo j + 1) (nHi j)).filter (fun n => 0 ≤ F j n); have hS_ne : S.Nonempty := ⟨nHi j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnLo_lt_nHi, le_rfl⟩, hF_hi.le⟩⟩
    let nStar : ℕ := S.min' hS_ne; have hnStar_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
    have hnStar_lo : nLo j + 1 ≤ nStar := (Finset.mem_Icc.mp hnStar_mem.1).1; have hnStar_hi : nStar ≤ nHi j := (Finset.mem_Icc.mp hnStar_mem.1).2; have hF_nn : 0 ≤ F j nStar := hnStar_mem.2
    have hF_pred_neg : F j (nStar - 1) < 0 := by
      by_cases heq : nStar - 1 = nLo j
      · rwa [heq]
      · have hnot : nStar - 1 ∉ S := fun hm => by have := Finset.min'_le S _ hm; omega
        by_contra hge; push Not at hge
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩)
    -- 4. Step-size bound at `nStar` gives `F j nStar ≤ 1 / j`
    have hF_le : F j nStar ≤ 1 / (j : ℝ) := by
      have hb := hlog_band nStar (by omega) hnStar_hi; have htail1 := hN0 (nStar - 1) (by omega); have htail2 := hN0 nStar (by omega)
      have hstep := win52_step_F_bound (A' := A') (r := r) hγ (by omega) hb.2.2.2.2.2
        htail1.1.2.1 htail1.1.2.2.2.1 htail2.1.2.2.2.1
      have hstep_le : Cstep * (j : ℝ) ^ 2 / (nStar : ℝ) ≤ 1 / (j : ℝ) := by
        have hJ : Nat.ceil (81000 * Cstep) + 1 ≤ j := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hj)
        have hCj : 81000 * Cstep ≤ (j : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil _ ≤ j))
        have hnS_ge : (j : ℝ) ^ 4 / 80640 ≤ (nStar : ℝ) := le_trans hnLo_ge_j4 (by exact_mod_cast (by omega : nLo j ≤ nStar)); have hnS_pos : (0 : ℝ) < (nStar : ℝ) := lt_of_lt_of_le (by positivity) hnS_ge
        rw [div_le_div_iff₀ hnS_pos hj_pos]
        have hCnn : 0 ≤ Cstep := by dsimp only [Cstep]; positivity
        nlinarith only [hCj, hnS_ge, hCnn, hjR, show (j : ℝ) ^ 2 * (j : ℝ) = (j : ℝ) ^ 3 by ring, show (j : ℝ) ^ 3 * (j : ℝ) = (j : ℝ) ^ 4 by ring]
      have habs := (abs_le.mp hstep).2; dsimp only [F, Cstep] at hF_pred_neg hstep_le ⊢; linarith only [habs, hF_pred_neg, hstep_le]
    -- 5. Identify `win52AlphaPlus A' nStar = j`
    have halpha_eq : win52AlphaPlus A' nStar = j := by
      have hb := hlog_band nStar (by omega) hnStar_hi; have htail := hN0 nStar (by omega); set L := Real.log (nStar : ℝ); set l := Real.log L
      have hL_pos : 0 < L := (by linarith only [htail.1.2.1]); have hl_ge4 : (4 : ℝ) ≤ l := log_ge_four_of_ge_100 htail.1.2.1
      have hl_pos : 0 < l := by linarith only [hl_ge4]
      have hmu_pos : 0 < win52Mu A' nStar j := by unfold win52Mu win52MuSeq; have hch : (0 : ℝ) < (nStar.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega)); exact mul_pos hch (pow_pos (by linarith only [htail.1.2.2.2.1]) _)
      have hmu_eq : win52Mu A' nStar j = r * L ^ γ * Real.exp (F j nStar) := by
        have h1 : Real.log (win52Mu A' nStar j) = Real.log r + γ * Real.log L + F j nStar := by dsimp only [F]; ring
        rw [← Real.exp_log hmu_pos, h1, Real.exp_add, Real.exp_add, Real.exp_log hr]; rw [Real.rpow_def_of_pos hL_pos, mul_comm γ]
      -- Lower bound: `1 / l ≤ win52Mu A' nStar j`
      have hmu_ge : 1 / l ≤ win52Mu A' nStar j := by
        have h1 : 1 / l ≤ r := by
          rw [div_le_iff₀ hl_pos]
          have := (div_le_iff₀ hr).mp (show 1 / r ≤ l by linarith only [htail.2.2.2.1])
          linarith only [this, show l * r = r * l by ring]
        have h2 : (1 : ℝ) ≤ L ^ γ := Real.one_le_rpow (by linarith only [htail.1.2.1]) hγ; have h3 : (1 : ℝ) ≤ Real.exp (F j nStar) := Real.one_le_exp hF_nn
        have h12 : r ≤ r * L ^ γ := le_mul_of_one_le_right hr.le h2; have h123 : r * L ^ γ ≤ r * L ^ γ * Real.exp (F j nStar) := le_mul_of_one_le_right (by positivity) h3
        rw [hmu_eq]; linarith only [h1, h12, h123]
      -- Upper bound for all `i > j`: `win52Mu A' nStar i < 1 / l`
      have hqj_ge : (3 / 2 : ℝ) * L ≤ win52QSeq fA nStar * (j : ℝ) := by
        have htwo := win52_log_mu_two_sided (A' := fA) htail.1.2.1 hb.2.2.2.2.1 htail.1.2.2.2.1 hb.2.2.1 hb.2.2.2.1; rw [Real.log_div (Nat.cast_pos.mpr (by omega)).ne' hj_pos.ne', abs_le] at htwo
        have hlog_up : Real.log (win52MuSeq fA nStar j) ≤ |Real.log r| + γ * L + 1 := by
          have hl_le : l ≤ L := le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith only [hL_pos]); have h1j : 1 / (j : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith only [hjR]) hj_pos.le
          have h1 : Real.log (win52Mu A' nStar j) ≤ Real.log r + γ * l + 1 / (j : ℝ) := by dsimp only [F] at hF_le; linarith only [hF_le]
          have h2 : Real.log r ≤ |Real.log r| := le_abs_self _; have h3 : γ * l ≤ γ * L := mul_le_mul_of_nonneg_left hl_le hγ; change Real.log (win52Mu A' nStar j) ≤ _; linarith only [h1, h2, h3, h1j]
        have hqj_sub : (j : ℝ) * (L - Real.log (j : ℝ) + 1) - 3 * l - (|Real.log r| + γ * L + 1) ≤ (j : ℝ) * (win52QSeq fA nStar * ((j : ℝ) - 1) / 2) := by have := htwo.1; nlinarith only [this, hlog_up]
        have hq_nn : 0 ≤ win52QSeq fA nStar := htail.1.2.2.2.2.1.le
        have hqj_mon : (j : ℝ) * (win52QSeq fA nStar * ((j : ℝ) - 1) / 2) ≤ (j : ℝ) * (win52QSeq fA nStar * (j : ℝ) / 2) := by nlinarith only [hq_nn, hj_pos]
        have hL_ge_sq : Real.sqrt (j : ℝ) ≤ L := (by linarith only [hb.1, hsqj_ge]); have hL_le_sq : L ≤ 2 * Real.sqrt (j : ℝ) := by linarith only [hb.2.1, hsqj_ge]
        have hl_le : l ≤ L := le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith only [hL_pos])
        have herr_le : 3 * l + (|Real.log r| + γ * L + 1) ≤ (1 / 20 : ℝ) * (j : ℝ) * L := by
          have h1 : γ * L ≤ (1 / 100 : ℝ) * (j : ℝ) * L := by
            have : γ ≤ (1 / 100 : ℝ) * (j : ℝ) := (by linarith only [hj_param, abs_nonneg (Real.log r)]); exact mul_le_mul_of_nonneg_right this hL_pos.le
          have h2 : |Real.log r| + 1 ≤ (1 / 100 : ℝ) * (j : ℝ) := (by linarith only [hj_param, hγ]); nlinarith only [h1, h2, hl_le, htail.1.2.1, hjR]
        nlinarith only [hqj_sub, hqj_mon, hlogj_le, hL_ge_sq, herr_le, hj_pos]
      have hgt_lt : ∀ i : ℕ, j < i → win52MuSeq fA nStar i < 1 / l := by
        intro i hi
        by_cases hin : i ≤ nStar
        · have hstep_dec : ∀ m : ℕ, j + m + 1 ≤ nStar →
              win52MuSeq fA nStar (j + m + 1) ≤ win52MuSeq fA nStar j * Real.exp (-(L / 2)) := by
            intro m
            induction m with
            | zero =>
              intro hle; have hrat := win52MuSeq_ratio (A' := fA) hle (by linarith only [htail.1.2.2.2.1])
              have hmu_next_pos : 0 < win52MuSeq fA nStar (j + 1) := by unfold win52MuSeq; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hle)) (pow_pos (by linarith only [htail.1.2.2.2.1]) _)
              have hrew : win52MuSeq fA nStar (j + 1) = win52MuSeq fA nStar j * (((nStar - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) * Real.exp (-(win52QSeq fA nStar * (j : ℝ)))) := by
                have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                have hne2 : ((nStar - j : ℕ) : ℝ) ≠ 0 := Nat.cast_pos.mpr (by omega) |>.ne'; rw [div_eq_iff hmu_next_pos.ne'] at hrat
                rw [Real.exp_neg]; field_simp [hne, hne2, (Real.exp_pos _).ne'] at hrat ⊢; linarith only [hrat]
              have hfac : ((nStar - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) * Real.exp (-(win52QSeq fA nStar * (j : ℝ))) ≤ Real.exp (-(L / 2)) := by
                have h1 : ((nStar - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ (nStar : ℝ) := by
                  have hle1 : ((nStar - j : ℕ) : ℝ) ≤ (nStar : ℝ) := by exact_mod_cast Nat.sub_le nStar j
                  exact le_trans (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ j + 1))) hle1
                have h2 : (nStar : ℝ) * Real.exp (-(win52QSeq fA nStar * (j : ℝ))) = Real.exp (L - win52QSeq fA nStar * (j : ℝ)) := by rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.mpr (by omega)), Real.exp_neg, div_eq_mul_inv]
                exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
                  (h2 ▸ Real.exp_le_exp.mpr (by linarith only [hqj_ge]))
              rw [hrew]; exact mul_le_mul_of_nonneg_left hfac hmu_pos.le
            | succ m ih =>
              intro hle; have hprev := ih (by omega); have hrat := win52MuSeq_ratio (A' := fA) (j := j + m + 1) hle (by linarith only [htail.1.2.2.2.1])
              have hmu_next_pos : 0 < win52MuSeq fA nStar (j + m + 1 + 1) := by unfold win52MuSeq; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hle)) (pow_pos (by linarith only [htail.1.2.2.2.1]) _)
              have hmu_cur_nn : 0 ≤ win52MuSeq fA nStar (j + m + 1) := by unfold win52MuSeq; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith only [htail.1.2.2.2.1]) _)
              have hrew : win52MuSeq fA nStar (j + m + 1 + 1)
                  = win52MuSeq fA nStar (j + m + 1) *
                    (((nStar - (j + m + 1) : ℕ) : ℝ) / ((j + m + 1 + 1 : ℕ) : ℝ) * Real.exp (-(win52QSeq fA nStar * ((j + m + 1 : ℕ) : ℝ)))) := by
                have hne : ((j + m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                have hne2 : ((nStar - (j + m + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_pos.mpr (by omega) |>.ne'; rw [div_eq_iff hmu_next_pos.ne'] at hrat
                rw [Real.exp_neg]; field_simp [hne, hne2, (Real.exp_pos _).ne'] at hrat ⊢; linarith only [hrat]
              have hfac1 : ((nStar - (j + m + 1) : ℕ) : ℝ) / ((j + m + 1 + 1 : ℕ) : ℝ) * Real.exp (-(win52QSeq fA nStar * ((j + m + 1 : ℕ) : ℝ))) ≤ 1 := by
                have h1 : ((nStar - (j + m + 1) : ℕ) : ℝ) / ((j + m + 1 + 1 : ℕ) : ℝ) ≤ (nStar : ℝ) := le_trans (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ j + m + 2))) (by exact_mod_cast Nat.sub_le nStar _)
                have h2 : (nStar : ℝ) * Real.exp (-(win52QSeq fA nStar * ((j + m + 1 : ℕ) : ℝ))) = Real.exp (L - win52QSeq fA nStar * ((j + m + 1 : ℕ) : ℝ)) := by rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.mpr (by omega)), Real.exp_neg, div_eq_mul_inv]
                have hq_mon : win52QSeq fA nStar * (j : ℝ) ≤ win52QSeq fA nStar * ((j + m + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : j ≤ j + m + 1)) htail.1.2.2.2.2.1.le
                exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
                  (h2 ▸ Real.exp_le_one_iff.mpr (by linarith only [hqj_ge, hq_mon, hL_pos]))
              have hcur : win52MuSeq fA nStar (j + m + 1 + 1) ≤ win52MuSeq fA nStar (j + m + 1) := by rw [hrew]; exact mul_le_of_le_one_right hmu_cur_nn hfac1
              exact le_trans hcur hprev
          obtain ⟨m, rfl⟩ : ∃ m, i = j + m + 1 := ⟨i - j - 1, by omega⟩
          have hdec := hstep_dec m hin
          have hmu_up : win52MuSeq fA nStar j ≤ r * Real.exp 1 * L ^ γ := by
            have h1j : F j nStar ≤ 1 := le_trans hF_le (div_le_one_of_le₀ (by linarith only [hjR]) hj_pos.le); have hexp1 : Real.exp (F j nStar) ≤ Real.exp 1 := Real.exp_le_exp.mpr h1j
            change win52Mu A' nStar j ≤ _; rw [hmu_eq]
            have := mul_le_mul_of_nonneg_left hexp1 (show 0 ≤ r * L ^ γ by positivity)
            linarith only [this, show r * L ^ γ * Real.exp 1 = r * Real.exp 1 * L ^ γ by ring]
          have hkill : r * Real.exp 1 * L ^ γ * Real.exp (-(L / 2)) < 1 / l := by
            have hL_pow : L ^ (γ + 1) = L ^ γ * L := by rw [Real.rpow_add hL_pos, Real.rpow_one]
            have hlt : r * Real.exp 1 * L ^ γ * Real.exp (-(L / 2)) < 1 / L := by
              rw [lt_div_iff₀ hL_pos]; have hk := htail.2.2.2.2
              rw [hL_pow] at hk; linarith only [hk, show r * Real.exp 1 * L ^ γ * Real.exp (-(L / 2)) * L = r * Real.exp 1 * (L ^ γ * L) * Real.exp (-(L / 2)) by ring]
            have hl_le : l ≤ L := le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith only [hL_pos]); exact lt_of_lt_of_le hlt (one_div_le_one_div_of_le hl_pos hl_le)
          exact lt_of_le_of_lt (le_trans hdec (mul_le_mul_of_nonneg_right hmu_up (Real.exp_pos _).le)) hkill
        · unfold win52MuSeq
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]; exact one_div_pos.mpr hl_pos
      -- Deduce `win52AlphaPlusSeq fA nStar = j` from `htail.2.2.1`
      change win52AlphaPlusSeq fA nStar = j
      rcases lt_trichotomy (win52AlphaPlusSeq fA nStar) j with hlt | heq | hgt
      · exfalso; exact absurd hmu_ge (not_le.mpr (htail.2.2.1.2.2 j hlt))
      · exact heq
      · exfalso; exact absurd htail.2.2.1.2.1 (not_le.mpr (hgt_lt _ hgt))
    have hj_le_nStar : j ≤ nStar := (by have := (hlog_band nStar (by omega) hnStar_hi).2.2.2.2.2; omega); exact ⟨nStar, hnStar_lo, hnStar_hi, hj_le_nStar, halpha_eq, hF_nn, hF_le⟩
  -- Build a rapidly growing sequence `jSeq` so `nHi (jSeq k) < nLo (jSeq (k + 1))`
  let jSeq : ℕ → ℕ := Nat.rec J0 (fun _ prev => 4 * prev + 100)
  have hjSeq_ge : ∀ k : ℕ, J0 + k ≤ jSeq k := by
    intro k; induction k with
    | zero => simp [jSeq]
    | succ k ih => change J0 + (k + 1) ≤ 4 * jSeq k + 100; omega
  have hjSeq_ge_J0 : ∀ k : ℕ, J0 ≤ jSeq k := fun k => by have := hjSeq_ge k; omega
  choose ns hns_spec using fun k => hmain (jSeq k) (hjSeq_ge_J0 k)
  have hns_mono : StrictMono ns := strictMono_nat_of_lt_succ fun k => by
    have hk := hns_spec k; have hk1 := hns_spec (k + 1)
    have hj_big : (100000 : ℝ) ≤ (jSeq k : ℝ) := by have := hjSeq_ge k; have : 100000 ≤ J0 := le_max_left _ _; exact_mod_cast (by omega : 100000 ≤ jSeq k)
    have hsq_ge : (300 : ℝ) ≤ Real.sqrt (jSeq k : ℝ) := by rw [Real.le_sqrt (by norm_num) (by linarith only [hj_big])]; linarith only [hj_big]
    have hsq_next : 2 * Real.sqrt (jSeq k : ℝ) ≤ Real.sqrt (jSeq (k + 1) : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _), mul_pow, Real.sq_sqrt (by linarith only [hj_big])]
      have : 4 * jSeq k ≤ jSeq (k + 1) := by change 4 * jSeq k ≤ 4 * jSeq k + 100; omega
      exact_mod_cast this
    have hgap : (19 / 10 : ℝ) * Real.sqrt (jSeq k : ℝ) + 2 ≤ (11 / 10 : ℝ) * Real.sqrt (jSeq (k + 1) : ℝ) := by linarith only [hsq_next, hsq_ge]
    have hexp_gap : 4 * Real.exp ((19 / 10 : ℝ) * Real.sqrt (jSeq k : ℝ)) ≤ Real.exp ((11 / 10 : ℝ) * Real.sqrt (jSeq (k + 1) : ℝ)) := by
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := (by linarith [Real.add_one_le_exp (1 : ℝ)]); have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith only [h1]
        rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at h2
      calc 4 * Real.exp ((19 / 10 : ℝ) * Real.sqrt (jSeq k : ℝ)) ≤ Real.exp 2 * Real.exp ((19 / 10 : ℝ) * Real.sqrt (jSeq k : ℝ)) := mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le
        _ = Real.exp ((19 / 10 : ℝ) * Real.sqrt (jSeq k : ℝ) + 2) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((11 / 10 : ℝ) * Real.sqrt (jSeq (k + 1) : ℝ)) := Real.exp_le_exp.mpr hgap
    have hnHi_lt : (nHi (jSeq k) : ℝ) ≤ 2 * Real.exp ((19 / 10 : ℝ) * Real.sqrt (jSeq k : ℝ)) := by
      have hce := Nat.ceil_lt_add_one (Real.exp_pos ((19 / 10 : ℝ) * Real.sqrt (jSeq k : ℝ))).le; have hge1 : 1 ≤ Real.exp ((19 / 10 : ℝ) * Real.sqrt (jSeq k : ℝ)) := Real.one_le_exp (by positivity)
      dsimp only [nHi]; linarith only [hce, hge1]
    have hnLo_gt : (1 / 2 : ℝ) * Real.exp ((11 / 10 : ℝ) * Real.sqrt (jSeq (k + 1) : ℝ)) ≤ (nLo (jSeq (k + 1)) : ℝ) := by
      have hfl := Nat.sub_one_lt_floor (Real.exp ((11 / 10 : ℝ) * Real.sqrt (jSeq (k + 1) : ℝ)))
      have hge2 : (2 : ℝ) ≤ Real.exp ((11 / 10 : ℝ) * Real.sqrt (jSeq (k + 1) : ℝ)) := by have := Real.add_one_le_exp ((11 / 10 : ℝ) * Real.sqrt (jSeq (k + 1) : ℝ)); linarith only [this, hsq_next, hsq_ge]
      dsimp only [nLo]; linarith only [hfl, hge2]
    have hlt_R : (nHi (jSeq k) : ℝ) < (nLo (jSeq (k + 1)) : ℝ) + 1 := by have : 1 ≤ Real.exp ((19 / 10 : ℝ) * Real.sqrt (jSeq k : ℝ)) := Real.one_le_exp (by positivity); linarith only [hnHi_lt, hnLo_gt, hexp_gap, this]
    have hlt_N : nHi (jSeq k) < nLo (jSeq (k + 1)) + 1 := (by exact_mod_cast hlt_R); omega
  refine ⟨ns, hns_mono, ?_⟩
  have hF_zero : Tendsto (fun k : ℕ => F (jSeq k) (ns k)) atTop (nhds 0) := by
    have hj_nat : Tendsto jSeq atTop atTop := tendsto_atTop_mono (fun k => show id k ≤ jSeq k by dsimp; have := hjSeq_ge k; omega) tendsto_id
    have hj_top : Tendsto (fun k : ℕ => (Nat.cast (jSeq k) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hj_nat
    exact squeeze_zero (fun k => (hns_spec k).2.2.2.2.1) (fun k => (hns_spec k).2.2.2.2.2)
      (tendsto_const_nhds.div_atTop hj_top)
  have hexp_lim : Tendsto (fun k : ℕ => r * Real.exp (F (jSeq k) (ns k))) atTop (nhds r) := by simpa [Real.exp_zero] using ((Real.continuous_exp.tendsto 0).comp hF_zero).const_mul r
  refine hexp_lim.congr' ?_
  filter_upwards [hns_mono.tendsto_atTop.eventually (win52_pqH_eventually hAb)] with k hbase
  have hk := hns_spec k
  have hL_pos : 0 < Real.log (ns k : ℝ) := by linarith only [hbase.2.1]
  have hmu_pos : 0 < win52MuA A' (ns k) := by unfold win52MuA; rw [hk.2.2.2.1]; unfold win52Mu win52MuSeq; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk.2.2.1)) (pow_pos (by linarith only [hbase.2.2.2.1]) _)
  have hlog_eq : Real.log (win52MuA A' (ns k)) = Real.log r + γ * Real.log (Real.log (ns k : ℝ)) + F (jSeq k) (ns k) := by unfold win52MuA; rw [hk.2.2.2.1]; dsimp only [F]; ring
  rw [← Real.exp_log hmu_pos, hlog_eq, Real.exp_add, Real.exp_add, Real.exp_log hr, Real.rpow_def_of_pos hL_pos, mul_comm γ]; field_simp [(Real.exp_pos _).ne']

/-- **Tuned Trough Subsequence Existence (`A' ≥ 20` and `A' < 20`):**
Specializes `exists_tuned_phase_subseq_window52` to the exact trough scaling `μ_a / L^{d'} → r`
for `A' ≥ 20` (`d' ≥ 0`) and `μ_a → 1` for `A' < 20` (`d' < 0`). -/
theorem exists_tuned_trough_subseq_window52 (A' : ℝ) :
    (20 ≤ A' → ∀ r : ℝ, 0 < r → ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (fun k : ℕ => win52MuA A' (ns k) / (Real.log (ns k : ℝ)) ^ (win52DPrime A')) atTop (nhds r)) ∧
    (A' < 20 → ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (fun k : ℕ => win52MuA A' (ns k)) atTop (nhds 1)) := by
  refine ⟨fun h20 r hr => exists_tuned_phase_subseq_window52 A' (by unfold win52DPrime; linarith only [h20]) hr, fun _ => ?_⟩
  rcases exists_tuned_phase_subseq_window52 A' (le_refl (0 : ℝ)) one_pos with ⟨ns, hns, hlim⟩
  refine ⟨ns, hns, hlim.congr' ?_⟩
  filter_upwards [hns.tendsto_atTop.eventually (tendsto_log_nat_atTop.eventually_ge_atTop (1 : ℝ))] with k _
  simp [Real.rpow_zero]

/-- **Sharp `A' = 52` Second Critical Window Cutoff Trichotomy (Paper 13 v3 Theorem 1.7 / Section 12.6):**
Along `p_n = (4 + A' log(log n) / log n) / log n`:
1. **`A' > 52`:** `σ_tot(A', n) → ∞` along ALL integers `n` (uniformly over all phases).
2. **`A' = 52`:** `liminf σ_tot(52, n) ≥ win52MinSigma > 3.0911 > 0` along ALL integers `n`, AND
   attainment `σ_tot(52, ns k) → win52MinSigma` along a strictly increasing tuned trough subsequence
   with `μ_a(ns k) / (log (ns k))^4 → win52RStar`.
3. **`A' < 52`:** there exists a strictly increasing subsequence `ns` with `σ_tot(A', ns k) → 0`
   (both for `20 ≤ A' < 52` via `μ_a / L^{d'} → 1`, and for `A' < 20` via `μ_a → 1`). -/
theorem window52_cutoff_trichotomy (A' : ℝ) :
    (52 < A' → Tendsto (fun n : ℕ => win52SigmaTot A' n) atTop atTop) ∧
    (A' = 52 → (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, win52MinSigma - ε ≤ win52SigmaTot A' n) ∧
      (∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (fun k : ℕ => win52MuA A' (ns k) / (Real.log (ns k : ℝ)) ^ (4 : ℝ)) atTop (nhds win52RStar) ∧ Tendsto (fun k : ℕ => win52SigmaTot A' (ns k)) atTop (nhds win52MinSigma))) ∧
    (A' < 52 → ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (fun k : ℕ => win52SigmaTot A' (ns k)) atTop (nhds 0)) := by
  refine ⟨fun hgt => ?_, fun heq => ?_, fun hlt => ?_⟩
  · -- Case 1: `A' > 52`, uniform divergence along all `n`
    let fA : ℕ → ℝ := fun _ => A'; have hAb : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |fA n| ≤ M := ⟨|A'|, Eventually.of_forall (fun _ => le_rfl)⟩
    have h20 : ∀ᶠ n : ℕ in atTop, (20 : ℝ) ≤ fA n := Eventually.of_forall (fun _ => by dsimp only [fA]; linarith only [hgt])
    rcases win52SigmaTot_uniform_lower_bound hAb h20 with ⟨c, hc, hbd⟩
    have hpow : Tendsto (fun n : ℕ => c * (Real.log (n : ℝ)) ^ ((A' - 52) / 16)) atTop atTop := ((tendsto_rpow_atTop (show (0 : ℝ) < (A' - 52) / 16 by linarith only [hgt])).comp tendsto_log_nat_atTop).const_mul_atTop hc
    exact tendsto_atTop_mono' atTop hbd hpow
  · -- Case 2: `A' = 52`, universal `liminf ≥ win52MinSigma` AND attainment along tuned subsequence
    subst heq
    refine ⟨win52SigmaTot_at_52_liminf_ge, ?_⟩
    rcases (exists_tuned_trough_subseq_window52 52).1 (by norm_num) win52RStar win52RStar_pos with ⟨ns, hns, hphase⟩
    have hd52 : win52DPrime 52 = 4 := by unfold win52DPrime; norm_num
    rw [hd52] at hphase; have hsq := win52SigmaTotSq_trough_limit_const (A' := 52) (by norm_num) hns win52RStar_pos (by rwa [hd52]); rw [hd52, sub_self, win52Profile_at_rStar] at hsq
    have hsq' : Tendsto (fun k : ℕ => win52SigmaTotSq 52 (ns k)) atTop (nhds win52MinSigmaSq) := by
      refine hsq.congr' ?_
      filter_upwards [hns.tendsto_atTop.eventually (tendsto_log_nat_atTop.eventually_ge_atTop (1 : ℝ))] with k _
      simp [Real.rpow_zero]
    have hsig : Tendsto (fun k : ℕ => win52SigmaTot 52 (ns k)) atTop (nhds win52MinSigma) := (Real.continuous_sqrt.tendsto win52MinSigmaSq).comp hsq'; exact ⟨ns, hns, hphase, hsig⟩
  · -- Case 3: `A' < 52`, vanishing width along a tuned subsequence
    by_cases h20 : 20 ≤ A'
    · rcases (exists_tuned_trough_subseq_window52 A').1 h20 1 one_pos with ⟨ns, hns, hphase⟩
      have hsq := win52SigmaTotSq_trough_limit_const h20 hns one_pos hphase
      have hexp_neg : win52DPrime A' - 4 < 0 := by unfold win52DPrime; linarith only [hlt]
      have hLpow0 : Tendsto (fun k : ℕ => (Real.log (ns k : ℝ)) ^ (win52DPrime A' - 4)) atTop (nhds 0) :=
        ((tendsto_rpow_neg_atTop (show (0 : ℝ) < -(win52DPrime A' - 4) by linarith only [hexp_neg])).congr (fun x : ℝ => show x ^ (-( -(win52DPrime A' - 4))) = x ^ (win52DPrime A' - 4) by rw [neg_neg])).comp
          (tendsto_log_nat_atTop.comp hns.tendsto_atTop)
      have hprod := hsq.mul hLpow0; rw [mul_zero] at hprod
      have hsq0 : Tendsto (fun k : ℕ => win52SigmaTotSq A' (ns k)) atTop (nhds 0) := by
        refine hprod.congr' ?_
        filter_upwards [hns.tendsto_atTop.eventually (tendsto_log_nat_atTop.eventually_ge_atTop (10 : ℝ))] with k hL
        have hpos : 0 < (Real.log (ns k : ℝ)) ^ (win52DPrime A' - 4) := Real.rpow_pos_of_pos (by linarith only [hL]) _; exact div_mul_cancel₀ _ hpos.ne'
      have hsig0 : Tendsto (fun k : ℕ => win52SigmaTot A' (ns k)) atTop (nhds 0) := by have h := (Real.continuous_sqrt.tendsto 0).comp hsq0; rwa [Real.sqrt_zero] at h
      exact ⟨ns, hns, hsig0⟩
    · push Not at h20
      rcases (exists_tuned_trough_subseq_window52 A').2 h20 with ⟨ns, hns, hmu1⟩; exact ⟨ns, hns, (win52SigmaTot_sub20_tendsto_zero h20 hns hmu1).2⟩

end ChiGnpE2E
