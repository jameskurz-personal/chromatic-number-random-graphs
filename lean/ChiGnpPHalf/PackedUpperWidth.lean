module

public import ChiGnpPHalf.PackingPhase
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Packed-Phase Upper Width: Hypercontractivity, OGP Rate, and OU Interpolation

This module formalizes the core analytic and probabilistic theorems of `PACKED_PROOF.md`
(independently cleared by `REFEREE_PACKED_REPORT.md`):
1. **Boolean Noise Hypercontractivity** on `Fin m → Bool`:
   - One-bit inequality `E[f(σ) f(σ')] ≤ ‖f‖_{1+r}^2` via the 4-line second-derivative + Jensen proof;
   - Exact Walsh–Fourier diagonalization `boolNoiseForm m r f g = ∑ S, r^|S| f̂(S) ĝ(S)` and
     Cauchy–Schwarz for `r ≥ 0`;
   - Exact tensorization to `Fin m → Bool` (`boolean_noise_hypercontractivity`) and the
     equivalence-class sum bound `∑_C boolNoiseForm m r (f_C) (f_C) ≤ ∑_C m_C^{2/(1+r)} ≤ M^{1-ρ}`;
2. **Exact OGP Rate & Explicit `d < t / 20` Theorem** (`ogp_rate_neg_explicit`):
   `φ(u) + φ(v) - φ(y) < 0` for `|u - t|, |v - t| ≤ d < t / 20`, `y ∈ [t/4, 3t/4]`, `t ≤ 0.2`,
   plus transitivity of sharing `> 3 t k / 4` labels (`ogp_overlap_trans`);
3. **Exact Sign/Base Coupling Law** (`sign_base_coupling_law`) and
   **Chatterjee / Ornstein–Uhlenbeck `ρ`-Interpolation Variance Identity**
   (`ou_variance_interpolation` and `ou_variance_le_two_mul_half_integral`) on `Fin m → Bool`
   for arbitrary bias `p ∈ (0, 1)`.

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher.
License: MIT.
-/

@[expose] public section

namespace ChiGnpPHalf

open Real Set Filter Topology MeasureTheory

/-! ### Part 1: One-bit Boolean noise hypercontractivity (`E[f(σ)f(σ')] ≤ ‖f‖_{1+r}^2`) -/

/-- Auxiliary convexity of `x ↦ x ^ α` on `(0, ∞)` when `α ≤ 0` or `1 ≤ α`. -/
lemma rpow_two_pt_jensen {α x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hα : α ≤ 0 ∨ 1 ≤ α) :
    ((x + y) / 2) ^ α ≤ (x ^ α + y ^ α) / 2 := by
  have hconv : ConvexOn ℝ (Ioi 0) (fun t : ℝ => t ^ α) := by
    apply convexOn_of_deriv2_nonneg (convex_Ioi 0)
    · exact fun t ht => (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).continuousAt.continuousWithinAt
    · exact fun t ht => (Real.hasDerivAt_rpow_const (Or.inl (interior_subset ht).ne')).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have hd1 : deriv (fun w : ℝ => w ^ α) =ᶠ[𝓝 t] fun w => α * w ^ (α - 1) := by
        filter_upwards [Ioi_mem_nhds ht] with w hw
        exact (Real.hasDerivAt_rpow_const (Or.inl hw.ne')).deriv
      have hd2 : HasDerivAt (fun w : ℝ => α * w ^ (α - 1)) (α * ((α - 1) * t ^ (α - 1 - 1))) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul α
      exact (hd2.congr_of_eventuallyEq hd1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have hd1 : deriv (fun w : ℝ => w ^ α) =ᶠ[𝓝 t] fun w => α * w ^ (α - 1) := by
        filter_upwards [Ioi_mem_nhds ht] with w hw
        exact (Real.hasDerivAt_rpow_const (Or.inl hw.ne')).deriv
      have hd2 : HasDerivAt (fun w : ℝ => α * w ^ (α - 1)) (α * ((α - 1) * t ^ (α - 1 - 1))) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul α
      have hd2' := hd2.congr_of_eventuallyEq hd1
      change 0 ≤ deriv (deriv (fun w : ℝ => w ^ α)) t
      rw [hd2'.deriv]
      have hprod : 0 ≤ α * (α - 1) := by
        rcases hα with h | h
        · nlinarith
        · nlinarith
      have hpow : 0 ≤ t ^ (α - 1 - 1) := Real.rpow_nonneg ht.le _
      nlinarith
  have hmid := hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have h1 : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 := by ring
  have h2 : (1 / 2 : ℝ) * x ^ α + (1 / 2 : ℝ) * y ^ α = (x ^ α + y ^ α) / 2 := by ring
  rw [h1, h2] at hmid
  exact hmid

/-- **One-bit Boolean noise hypercontractivity:**
For all `r ∈ [0, 1]` (with `s = 1 + r`) and all `a, b ≥ 0`,
`((1 + r) / 4) * (a^2 + b^2) + ((1 - r) / 2) * (a * b) ≤ ((a^s + b^s) / 2)^(2 / s)`. -/
theorem one_bit_hypercontractivity {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 + r) / 4 * (a ^ 2 + b ^ 2) + (1 - r) / 2 * (a * b) ≤
      ((a ^ (1 + r) + b ^ (1 + r)) / 2) ^ (2 / (1 + r)) := by
  set s : ℝ := 1 + r
  have hs1 : 1 ≤ s := by linarith
  have hs2 : s ≤ 2 := by linarith
  have hs_pos : 0 < s := by linarith
  set u : ℝ := (a + b) / 2
  set v : ℝ := (a - b) / 2
  have hlhs : (1 + r) / 4 * (a ^ 2 + b ^ 2) + (1 - r) / 2 * (a * b) = u ^ 2 + r * v ^ 2 := by
    dsimp [u, v]; ring
  have hab_u : a = u + v ∧ b = u - v := ⟨by dsimp [u, v]; ring, by dsimp [u, v]; ring⟩
  rw [hlhs, hab_u.1, hab_u.2]
  -- Edge case u = 0 (forces a = b = 0, v = 0)
  rcases eq_or_lt_of_le (by linarith : 0 ≤ u) with hu0 | hu_pos
  · have hv0 : v = 0 := by dsimp [u, v] at hu0 ⊢; linarith
    rw [← hu0, hv0]
    simp [Real.zero_rpow hs_pos.ne', Real.zero_rpow (div_pos two_pos hs_pos).ne']
  -- Edge case r = 0 (s = 1): trivial equality u^2 = u^2
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp only [zero_mul, add_zero, s, Real.rpow_one, div_one]
    have h1 : (u + v + (u - v)) / 2 = u := by ring
    rw [h1, Real.rpow_two]
  -- Main case: u > 0 and 1 < s ≤ 2
  have hs_gt1 : 1 < s := by linarith
  let g : ℝ → ℝ := fun w => ((u + w) ^ s + (u - w) ^ s) / 2
  let φ : ℝ → ℝ := fun w => (g w) ^ (2 / s) - (u ^ 2 + r * w ^ 2)
  have hg_pos : ∀ w ∈ Ioo (-u) u, 0 < g w := fun w hw => by
    have h1 : 0 < (u + w) ^ s := Real.rpow_pos_of_pos (by linarith [hw.1]) s
    have h2 : 0 < (u - w) ^ s := Real.rpow_pos_of_pos (by linarith [hw.2]) s
    dsimp [g]; linarith
  have hg_deriv : ∀ w ∈ Ioo (-u) u,
      HasDerivAt g (s * ((u + w) ^ (s - 1) - (u - w) ^ (s - 1)) / 2) w := by
    intro w hw
    have d1 : HasDerivAt (fun t : ℝ => u + t) 1 w := by
      simpa using (hasDerivAt_const w u).fun_add (hasDerivAt_id w)
    have d2 : HasDerivAt (fun t : ℝ => u - t) (-1) w := by
      simpa using (hasDerivAt_const w u).fun_sub (hasDerivAt_id w)
    have dp1 : HasDerivAt (fun t => (u + t) ^ s) (s * (u + w) ^ (s - 1)) w := by
      have h := (Real.hasDerivAt_rpow_const (p := s) (Or.inl (by linarith [hw.1] : u + w ≠ 0))).comp w d1
      simpa [Function.comp_def] using h
    have dp2 : HasDerivAt (fun t => (u - t) ^ s) (-(s * (u - w) ^ (s - 1))) w := by
      have h := (Real.hasDerivAt_rpow_const (p := s) (Or.inl (by linarith [hw.2] : u - w ≠ 0))).comp w d2
      change HasDerivAt (fun t => (u - t) ^ s) (s * (u - w) ^ (s - 1) * (-1)) w at h
      convert h using 1; ring
    convert (dp1.fun_add dp2).div_const 2 using 1; ring
  have hg'_deriv : ∀ w ∈ Ioo (-u) u,
      HasDerivAt (fun t => s * ((u + t) ^ (s - 1) - (u - t) ^ (s - 1)) / 2)
        (s * (s - 1) * ((u + w) ^ (s - 2) + (u - w) ^ (s - 2)) / 2) w := by
    intro w hw
    have d1 : HasDerivAt (fun t : ℝ => u + t) 1 w := by
      simpa using (hasDerivAt_const w u).fun_add (hasDerivAt_id w)
    have d2 : HasDerivAt (fun t : ℝ => u - t) (-1) w := by
      simpa using (hasDerivAt_const w u).fun_sub (hasDerivAt_id w)
    have dp1 : HasDerivAt (fun t => (u + t) ^ (s - 1)) ((s - 1) * (u + w) ^ (s - 2)) w := by
      have h := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl (by linarith [hw.1] : u + w ≠ 0))).comp w d1
      change HasDerivAt (fun t => (u + t) ^ (s - 1)) ((s - 1) * (u + w) ^ (s - 1 - 1) * 1) w at h
      convert h using 1; ring_nf
    have dp2 : HasDerivAt (fun t => (u - t) ^ (s - 1)) (-((s - 1) * (u - w) ^ (s - 2))) w := by
      have h := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl (by linarith [hw.2] : u - w ≠ 0))).comp w d2
      change HasDerivAt (fun t => (u - t) ^ (s - 1)) ((s - 1) * (u - w) ^ (s - 1 - 1) * (-1)) w at h
      convert h using 1; ring_nf
    convert ((dp1.fun_sub dp2).const_mul s).div_const 2 using 1; ring
  let φ' : ℝ → ℝ := fun w =>
    (2 / s) * (g w) ^ (2 / s - 1) * (s * ((u + w) ^ (s - 1) - (u - w) ^ (s - 1)) / 2) - 2 * r * w
  have hφ_deriv : ∀ w ∈ Ioo (-u) u, HasDerivAt φ (φ' w) w := by
    intro w hw
    have dpow := (Real.hasDerivAt_rpow_const (p := 2 / s) (Or.inl (hg_pos w hw).ne')).comp w (hg_deriv w hw)
    change HasDerivAt (fun t => (g t) ^ (2 / s)) _ w at dpow
    have dquad : HasDerivAt (fun t : ℝ => u ^ 2 + r * t ^ 2) (2 * r * w) w := by
      have h1 := (hasDerivAt_pow 2 w).const_mul r
      convert (hasDerivAt_const w (u ^ 2)).fun_add h1 using 1; ring
    exact dpow.fun_sub dquad
  have hφ'_mono : MonotoneOn φ' (Ioo (-u) u) := by
    have hφ'_deriv : ∀ w ∈ Ioo (-u) u,
        HasDerivAt φ'
          ((2 / s) * (2 / s - 1) * (g w) ^ (2 / s - 2) *
              (s * ((u + w) ^ (s - 1) - (u - w) ^ (s - 1)) / 2) ^ 2 +
            (2 / s) * (g w) ^ (2 / s - 1) *
              (s * (s - 1) * ((u + w) ^ (s - 2) + (u - w) ^ (s - 2)) / 2) - 2 * r) w := by
      intro w hw
      have dgp : HasDerivAt (fun t => (g t) ^ (2 / s - 1))
          ((2 / s - 1) * (g w) ^ (2 / s - 2) * (s * ((u + w) ^ (s - 1) - (u - w) ^ (s - 1)) / 2)) w := by
        have h := (Real.hasDerivAt_rpow_const (p := 2 / s - 1) (Or.inl (hg_pos w hw).ne')).comp w (hg_deriv w hw)
        change HasDerivAt (fun t => (g t) ^ (2 / s - 1))
          ((2 / s - 1) * (g w) ^ (2 / s - 1 - 1) * (s * ((u + w) ^ (s - 1) - (u - w) ^ (s - 1)) / 2)) w at h
        convert h using 1; ring_nf
      have dmul := (dgp.const_mul (2 / s)).fun_mul (hg'_deriv w hw)
      have dlin : HasDerivAt (fun t : ℝ => 2 * r * t) (2 * r) w := by
        simpa using (hasDerivAt_id w).const_mul (2 * r)
      convert dmul.fun_sub dlin using 1; ring
    apply monotoneOn_of_deriv_nonneg (convex_Ioo (-u) u)
    · exact fun w hw => (hφ'_deriv w hw).continuousAt.continuousWithinAt
    · exact fun w hw => (hφ'_deriv w (interior_subset hw)).differentiableAt.differentiableWithinAt
    · intro w hw
      rw [interior_Ioo] at hw
      rw [(hφ'_deriv w hw).deriv]
      have hterm1 : 0 ≤ (2 / s) * (2 / s - 1) * (g w) ^ (2 / s - 2) *
          (s * ((u + w) ^ (s - 1) - (u - w) ^ (s - 1)) / 2) ^ 2 := by
        have h2s : 0 ≤ 2 / s - 1 := by
          have : 1 ≤ 2 / s := (one_le_div hs_pos).mpr hs2
          linarith
        have hgp : 0 ≤ (g w) ^ (2 / s - 2) := Real.rpow_nonneg (hg_pos w hw).le _
        positivity
      -- Apply Jensen twice on u+w > 0, u-w > 0
      have huw1 : 0 < u + w := by linarith [hw.1]
      have huw2 : 0 < u - w := by linarith [hw.2]
      have hmid : (u + w + (u - w)) / 2 = u := by ring
      have hj1 : u ^ s ≤ g w := by
        have h := rpow_two_pt_jensen huw1 huw2 (Or.inr hs1)
        rwa [hmid] at h
      have hj2 : u ^ (s - 2) ≤ ((u + w) ^ (s - 2) + (u - w) ^ (s - 2)) / 2 := by
        have h := rpow_two_pt_jensen (α := s - 2) huw1 huw2 (Or.inl (by linarith))
        rwa [hmid] at h
      have h2s_nn : 0 ≤ 2 / s - 1 := by
        have : 1 ≤ 2 / s := (one_le_div hs_pos).mpr hs2
        linarith
      have hj1' : u ^ (2 - s) ≤ (g w) ^ (2 / s - 1) := by
        have h1 : (u ^ s) ^ (2 / s - 1) ≤ (g w) ^ (2 / s - 1) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le s) hj1 h2s_nn
        rw [← Real.rpow_mul hu_pos.le] at h1
        have hexp : s * (2 / s - 1) = 2 - s := by field_simp [hs_pos.ne']
        rwa [hexp] at h1
      have hprod_ge1 : 1 ≤ (g w) ^ (2 / s - 1) * (((u + w) ^ (s - 2) + (u - w) ^ (s - 2)) / 2) := by
        have h1 : u ^ (2 - s) * u ^ (s - 2) ≤
            (g w) ^ (2 / s - 1) * (((u + w) ^ (s - 2) + (u - w) ^ (s - 2)) / 2) :=
          mul_le_mul hj1' hj2 (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg (hg_pos w hw).le _)
        rw [← Real.rpow_add hu_pos] at h1
        have h0 : (2 - s) + (s - 2) = 0 := by ring
        rw [h0, Real.rpow_zero] at h1
        exact h1
      have hterm2_eq : (2 / s) * (g w) ^ (2 / s - 1) *
          (s * (s - 1) * ((u + w) ^ (s - 2) + (u - w) ^ (s - 2)) / 2) =
          2 * r * ((g w) ^ (2 / s - 1) * (((u + w) ^ (s - 2) + (u - w) ^ (s - 2)) / 2)) := by
        dsimp [s]; field_simp [hs_pos.ne']; ring
      rw [hterm2_eq]
      nlinarith
  -- Deduce φ(w) ≥ 0 on (-u, u), then extend to [-u, u] by continuity
  have hφ0 : φ 0 = 0 := by
    dsimp [φ, g]
    have h1 : ((u + 0) ^ s + (u - 0) ^ s) / 2 = u ^ s := by simp only [add_zero, sub_zero]; ring
    rw [h1, ← Real.rpow_mul hu_pos.le]
    have h2 : s * (2 / s) = 2 := by field_simp [hs_pos.ne']
    rw [h2, Real.rpow_two]; ring
  have hφ'0 : φ' 0 = 0 := by simp [φ']
  have hφ_nn_open : ∀ w ∈ Ioo (-u) u, 0 ≤ φ w := by
    intro w hw
    rcases le_or_gt 0 w with hw0 | hw0
    · have hmono : MonotoneOn φ (Ico 0 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ico 0 u)
        · exact fun t ht => (hφ_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt
        · exact fun t ht => (hφ_deriv t ⟨by linarith [(interior_subset ht).1], (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ico] at ht
          rw [(hφ_deriv t ⟨by linarith [ht.1], ht.2⟩).deriv]
          have h := hφ'_mono ⟨by linarith, hu_pos⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1.le
          linarith
      have h := hmono ⟨le_rfl, hu_pos⟩ ⟨hw0, hw.2⟩ hw0
      linarith
    · have hanti : AntitoneOn φ (Ioc (-u) 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioc (-u) 0)
        · exact fun t ht => (hφ_deriv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
        · exact fun t ht => (hφ_deriv t ⟨(interior_subset ht).1, by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          rw [(hφ_deriv t ⟨ht.1, by linarith [ht.2]⟩).deriv]
          have h := hφ'_mono ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith, hu_pos⟩ ht.2.le
          linarith
      have h := hanti ⟨hw.1, hw0.le⟩ ⟨by linarith, le_rfl⟩ hw0.le
      linarith
  have hφ_cont : ContinuousOn φ (Icc (-u) u) := by
    have hg_cont : ContinuousOn g (Icc (-u) u) := by
      have h1 : ContinuousOn (fun w : ℝ => (u + w) ^ s) (Icc (-u) u) :=
        ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
          fun _ _ => Or.inr hs_pos.le
      have h2 : ContinuousOn (fun w : ℝ => (u - w) ^ s) (Icc (-u) u) :=
        ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
          fun _ _ => Or.inr hs_pos.le
      exact (h1.add h2).div_const 2
    have hpow_cont : ContinuousOn (fun w => (g w) ^ (2 / s)) (Icc (-u) u) :=
      hg_cont.rpow_const fun _ _ => Or.inr (div_nonneg (by norm_num) hs_pos.le)
    have hq_cont : ContinuousOn (fun w : ℝ => u ^ 2 + r * w ^ 2) (Icc (-u) u) :=
      (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn
    exact hpow_cont.sub hq_cont
  have hv_mem : v ∈ Icc (-u) u := ⟨by linarith [hab_u.1], by linarith [hab_u.2]⟩
  have hφ_v : 0 ≤ φ v := by
    -- Approximate v ∈ [-u, u] by t_n = (1 - 1/(n+2)) * v ∈ (-u, u)
    have hseq : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * v) atTop (𝓝 v) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * v) atTop (𝓝 ((1 - 0) * v)) :=
        (tendsto_const_nhds.sub h0).mul_const v
      simpa using h1
    have hmem_seq : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) * v ∈ Ioo (-u) u := by
      intro n
      have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith
      have hnn : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      constructor <;> nlinarith [hv_mem.1, hv_mem.2]
    have hwithin : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * v) atTop (𝓝[Icc (-u) u] v) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hmem_seq n))
    have hlim : Tendsto (fun n : ℕ => φ ((1 - 1 / ((n : ℝ) + 2)) * v)) atTop (𝓝 (φ v)) :=
      (hφ_cont v hv_mem).tendsto.comp hwithin
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => hφ_nn_open _ (hmem_seq n))
  dsimp [φ, g] at hφ_v
  linarith

/-! ### Part 2: Walsh–Fourier diagonalization and tensorized hypercontractivity on `Fin m → Bool` -/

/-- One-coordinate Boolean noise kernel for correlation `r`: `(1+r)/2` on match, `(1-r)/2` on flip. -/
noncomputable def noiseKernel (r : ℝ) (b₁ b₂ : Bool) : ℝ :=
  if b₁ = b₂ then (1 + r) / 2 else (1 - r) / 2

/-- Joint probability mass of `(x, y)` on `Fin m → Bool` under `r`-correlated uniform bits. -/
noncomputable def noiseProb (m : ℕ) (r : ℝ) (x y : Fin m → Bool) : ℝ :=
  (1 / 2 : ℝ) ^ m * ∏ i : Fin m, noiseKernel r (x i) (y i)

/-- The Boolean noise bilinear form `E[f(σ) g(σ')]` for `r`-correlated uniform `σ, σ' : Fin m → Bool`. -/
noncomputable def boolNoiseForm (m : ℕ) (r : ℝ) (f g : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ x : Fin m → Bool, ∑ y : Fin m → Bool, noiseProb m r x y * f x * g y

/-- Rademacher sign `±1` of a bit. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Walsh character `χ_S(x) = ∏_{i ∈ S} boolSign (x i)`. -/
def walshChi {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ i ∈ S, boolSign (x i)

/-- Walsh–Fourier coefficient `f̂(S) = 2^{-m} ∑_x f(x) χ_S(x)`. -/
noncomputable def walshHat {m : ℕ} (f : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  (1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, f x * walshChi S x

lemma noiseKernel_eq_sign (r : ℝ) (b₁ b₂ : Bool) :
    noiseKernel r b₁ b₂ = (1 + r * boolSign b₁ * boolSign b₂) / 2 := by
  cases b₁ <;> cases b₂ <;> simp [noiseKernel, boolSign] <;> ring

lemma prod_noiseKernel_eq_walsh (m : ℕ) (r : ℝ) (x y : Fin m → Bool) :
    (∏ i : Fin m, noiseKernel r (x i) (y i)) =
      (1 / 2 : ℝ) ^ m * ∑ S : Finset (Fin m), r ^ S.card * walshChi S x * walshChi S y := by
  have h1 : ∀ i : Fin m, noiseKernel r (x i) (y i) =
      (1 / 2 : ℝ) * (1 + r * (boolSign (x i) * boolSign (y i))) := by
    intro i; rw [noiseKernel_eq_sign]; ring
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
  unfold walshChi; ring

/-- Exact Walsh–Fourier diagonalization of `boolNoiseForm m r f g`. -/
theorem boolNoiseForm_eq_walsh (m : ℕ) (r : ℝ) (f g : (Fin m → Bool) → ℝ) :
    boolNoiseForm m r f g =
      ∑ S : Finset (Fin m), r ^ S.card * walshHat f S * walshHat g S := by
  unfold boolNoiseForm noiseProb
  simp_rw [prod_noiseKernel_eq_walsh]
  have hrew : ∀ x y : Fin m → Bool,
      (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m *
          ∑ S : Finset (Fin m), r ^ S.card * walshChi S x * walshChi S y) * f x * g y =
      ∑ S : Finset (Fin m), r ^ S.card *
        ((1 / 2 : ℝ) ^ m * (f x * walshChi S x)) * ((1 / 2 : ℝ) ^ m * (g y * walshChi S y)) := by
    intro x y
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  simp_rw [hrew]
  trans ∑ S : Finset (Fin m), ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
      r ^ S.card * ((1 / 2 : ℝ) ^ m * (f x * walshChi S x)) *
        ((1 / 2 : ℝ) ^ m * (g y * walshChi S y))
  · calc
      (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ∑ S : Finset (Fin m),
          r ^ S.card * ((1 / 2 : ℝ) ^ m * (f x * walshChi S x)) *
            ((1 / 2 : ℝ) ^ m * (g y * walshChi S y)))
          = ∑ x : Fin m → Bool, ∑ S : Finset (Fin m), ∑ y : Fin m → Bool,
              r ^ S.card * ((1 / 2 : ℝ) ^ m * (f x * walshChi S x)) *
                ((1 / 2 : ℝ) ^ m * (g y * walshChi S y)) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ S : Finset (Fin m), ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
            r ^ S.card * ((1 / 2 : ℝ) ^ m * (f x * walshChi S x)) *
              ((1 / 2 : ℝ) ^ m * (g y * walshChi S y)) := Finset.sum_comm
  · refine Finset.sum_congr rfl fun S _ => ?_
    unfold walshHat
    calc
      (∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
          r ^ S.card * ((1 / 2 : ℝ) ^ m * (f x * walshChi S x)) *
            ((1 / 2 : ℝ) ^ m * (g y * walshChi S y)))
          = ∑ x : Fin m → Bool, r ^ S.card * ((1 / 2 : ℝ) ^ m * (f x * walshChi S x)) *
              ∑ y : Fin m → Bool, ((1 / 2 : ℝ) ^ m * (g y * walshChi S y)) :=
            Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
      _ = (∑ x : Fin m → Bool, r ^ S.card * ((1 / 2 : ℝ) ^ m * (f x * walshChi S x))) *
            (∑ y : Fin m → Bool, ((1 / 2 : ℝ) ^ m * (g y * walshChi S y))) :=
            (Finset.sum_mul ..).symm
      _ = r ^ S.card * ((1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, f x * walshChi S x) *
            ((1 / 2 : ℝ) ^ m * ∑ y : Fin m → Bool, g y * walshChi S y) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Nonnegativity and Cauchy–Schwarz for `boolNoiseForm m r` when `0 ≤ r`. -/
theorem boolNoiseForm_nonneg {m : ℕ} {r : ℝ} (hr : 0 ≤ r) (f : (Fin m → Bool) → ℝ) :
    0 ≤ boolNoiseForm m r f f := by
  rw [boolNoiseForm_eq_walsh]
  refine Finset.sum_nonneg fun S _ => ?_
  have h1 : r ^ S.card * walshHat f S * walshHat f S = r ^ S.card * (walshHat f S) ^ 2 := by ring
  rw [h1]
  exact mul_nonneg (pow_nonneg hr _) (sq_nonneg _)

theorem boolNoiseForm_cauchy_schwarz {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (f g : (Fin m → Bool) → ℝ) :
    boolNoiseForm m r f g ≤
      Real.sqrt (boolNoiseForm m r f f) * Real.sqrt (boolNoiseForm m r g g) := by
  rw [boolNoiseForm_eq_walsh, boolNoiseForm_eq_walsh, boolNoiseForm_eq_walsh]
  set a : Finset (Fin m) → ℝ := fun S => Real.sqrt (r ^ S.card) * walshHat f S
  set b : Finset (Fin m) → ℝ := fun S => Real.sqrt (r ^ S.card) * walshHat g S
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset (Fin m))) a b
  have hab : ∑ S : Finset (Fin m), a S * b S =
      ∑ S : Finset (Fin m), r ^ S.card * walshHat f S * walshHat g S := by
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp [a, b]
    have hsq : Real.sqrt (r ^ S.card) * Real.sqrt (r ^ S.card) = r ^ S.card :=
      Real.mul_self_sqrt (pow_nonneg hr _)
    linear_combination walshHat f S * walshHat g S * hsq
  have haa : ∑ S : Finset (Fin m), a S ^ 2 =
      ∑ S : Finset (Fin m), r ^ S.card * walshHat f S * walshHat f S := by
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hr _)]; ring
  have hbb : ∑ S : Finset (Fin m), b S ^ 2 =
      ∑ S : Finset (Fin m), r ^ S.card * walshHat g S * walshHat g S := by
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hr _)]; ring
  rw [hab, haa, hbb] at hcs
  have h1 : 0 ≤ ∑ S : Finset (Fin m), r ^ S.card * walshHat f S * walshHat f S := by
    rw [← boolNoiseForm_eq_walsh]; exact boolNoiseForm_nonneg hr f
  have h2 : 0 ≤ ∑ S : Finset (Fin m), r ^ S.card * walshHat g S * walshHat g S := by
    rw [← boolNoiseForm_eq_walsh]; exact boolNoiseForm_nonneg hr g
  rw [← Real.sqrt_mul h1]
  exact Real.le_sqrt_of_sq_le hcs

/-- Conditioning split on the first coordinate `Fin (m + 1) → Bool ≃ Bool × (Fin m → Bool)`. -/
lemma sum_fin_succ_bool {m : ℕ} (h : (Fin (m + 1) → Bool) → ℝ) :
    (∑ x : Fin (m + 1) → Bool, h x) =
      (∑ z : Fin m → Bool, h (Fin.cons false z)) + ∑ z : Fin m → Bool, h (Fin.cons true z) := by
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun ⟨b, z⟩ => by simp [Fin.tail_cons]
      right_inv := fun x => by exact Fin.cons_self_tail x }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp [e, add_comm]

/-- **Tensorized Boolean Noise Hypercontractivity on `Fin m → Bool`:**
For every `m : ℕ`, `r ∈ [0, 1]`, and `f : (Fin m → Bool) → ℝ` with `∀ x, 0 ≤ f x`,
`boolNoiseForm m r f f ≤ ((1 / 2)^m * ∑ x, (f x)^(1 + r))^(2 / (1 + r))`. -/
theorem boolean_noise_hypercontractivity (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {f : (Fin m → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    boolNoiseForm m r f f ≤
      ((1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, (f x) ^ (1 + r)) ^ (2 / (1 + r)) := by
  induction m with
  | zero =>
    have huniq : ∀ x : Fin 0 → Bool, x = Fin.elim0 := fun x => funext fun i => i.elim0
    have hsum1 : ∑ x : Fin 0 → Bool, (f x) ^ (1 + r) = (f Fin.elim0) ^ (1 + r) :=
      Fintype.sum_eq_single Fin.elim0 fun x hx => absurd (huniq x) hx
    have hQ : boolNoiseForm 0 r f f = (f Fin.elim0) ^ 2 := by
      unfold boolNoiseForm noiseProb
      rw [Fintype.sum_eq_single Fin.elim0 fun x hx => absurd (huniq x) hx,
          Fintype.sum_eq_single Fin.elim0 fun x hx => absurd (huniq x) hx]
      simp [sq]
    rw [hQ, hsum1, pow_zero, one_mul, ← Real.rpow_mul (hf Fin.elim0)]
    have hs : (1 + r) * (2 / (1 + r)) = 2 := by
      have : 1 + r ≠ 0 := by linarith
      field_simp [this]
    rw [hs, Real.rpow_two]
  | succ m ih =>
    set f₀ : (Fin m → Bool) → ℝ := fun z => f (Fin.cons false z)
    set f₁ : (Fin m → Bool) → ℝ := fun z => f (Fin.cons true z)
    have hf₀ : ∀ z, 0 ≤ f₀ z := fun z => hf _
    have hf₁ : ∀ z, 0 ≤ f₁ z := fun z => hf _
    -- Split boolNoiseForm (m + 1) by first bit
    have hQ_split : boolNoiseForm (m + 1) r f f =
        (1 + r) / 4 * (boolNoiseForm m r f₀ f₀ + boolNoiseForm m r f₁ f₁) +
          (1 - r) / 2 * boolNoiseForm m r f₀ f₁ := by
      conv_lhs => unfold boolNoiseForm
      rw [sum_fin_succ_bool]
      simp_rw [sum_fin_succ_bool]
      have hnp : ∀ (b₁ b₂ : Bool) (z w : Fin m → Bool),
          noiseProb (m + 1) r (Fin.cons b₁ z) (Fin.cons b₂ w) =
            (1 / 2 : ℝ) * noiseKernel r b₁ b₂ * noiseProb m r z w := by
        intro b₁ b₂ z w
        unfold noiseProb
        rw [pow_succ', Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      simp_rw [hnp]
      have hsym : ∑ z : Fin m → Bool, ∑ w : Fin m → Bool,
          (1 / 2 : ℝ) * noiseKernel r true false * noiseProb m r z w * f₁ z * f₀ w =
          (1 / 2 : ℝ) * noiseKernel r false true * boolNoiseForm m r f₀ f₁ := by
        unfold boolNoiseForm
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hk : noiseKernel r true false = noiseKernel r false true := by simp [noiseKernel]
        have hnp_sym : noiseProb m r w z = noiseProb m r z w := by
          unfold noiseProb
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          cases w i <;> cases z i <;> simp [noiseKernel]
        rw [hk, hnp_sym]; ring
      have hfactor : ∀ (c : ℝ) (g₁ g₂ : (Fin m → Bool) → ℝ),
          ∑ z : Fin m → Bool, ∑ w : Fin m → Bool, c * noiseProb m r z w * g₁ z * g₂ w =
            c * boolNoiseForm m r g₁ g₂ := by
        intro c g₁ g₂
        unfold boolNoiseForm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      simp only [Finset.sum_add_distrib]
      change (∑ z, ∑ w, (1 / 2 : ℝ) * noiseKernel r false false * noiseProb m r z w * f₀ z * f₀ w) +
          (∑ z, ∑ w, (1 / 2 : ℝ) * noiseKernel r false true * noiseProb m r z w * f₀ z * f₁ w) +
          ((∑ z, ∑ w, (1 / 2 : ℝ) * noiseKernel r true false * noiseProb m r z w * f₁ z * f₀ w) +
          (∑ z, ∑ w, (1 / 2 : ℝ) * noiseKernel r true true * noiseProb m r z w * f₁ z * f₁ w)) = _
      rw [hsym, hfactor, hfactor, hfactor]
      simp [noiseKernel]; ring
    -- Apply Cauchy-Schwarz, IH, and one_bit_hypercontractivity
    set s : ℝ := 1 + r
    have hs_pos : 0 < s := by linarith
    set A₀ : ℝ := ((1 / 2 : ℝ) ^ m * ∑ z : Fin m → Bool, (f₀ z) ^ s) ^ (1 / s)
    set A₁ : ℝ := ((1 / 2 : ℝ) ^ m * ∑ z : Fin m → Bool, (f₁ z) ^ s) ^ (1 / s)
    have hA₀_nn : 0 ≤ A₀ := Real.rpow_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hf₀ z) s)) _
    have hA₁_nn : 0 ≤ A₁ := Real.rpow_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hf₁ z) s)) _
    have hA₀_sq : A₀ ^ 2 = ((1 / 2 : ℝ) ^ m * ∑ z : Fin m → Bool, (f₀ z) ^ s) ^ (2 / s) := by
      dsimp [A₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hf₀ z) s))]
      congr 1; push_cast; ring
    have hA₁_sq : A₁ ^ 2 = ((1 / 2 : ℝ) ^ m * ∑ z : Fin m → Bool, (f₁ z) ^ s) ^ (2 / s) := by
      dsimp [A₁]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hf₁ z) s))]
      congr 1; push_cast; ring
    have hih₀ : boolNoiseForm m r f₀ f₀ ≤ A₀ ^ 2 := by rw [hA₀_sq]; exact ih hf₀
    have hih₁ : boolNoiseForm m r f₁ f₁ ≤ A₁ ^ 2 := by rw [hA₁_sq]; exact ih hf₁
    have hcs : boolNoiseForm m r f₀ f₁ ≤ A₀ * A₁ := by
      calc
        boolNoiseForm m r f₀ f₁
            ≤ Real.sqrt (boolNoiseForm m r f₀ f₀) * Real.sqrt (boolNoiseForm m r f₁ f₁) :=
              boolNoiseForm_cauchy_schwarz hr0 f₀ f₁
        _ ≤ Real.sqrt (A₀ ^ 2) * Real.sqrt (A₁ ^ 2) :=
              mul_le_mul (Real.sqrt_le_sqrt hih₀) (Real.sqrt_le_sqrt hih₁)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = A₀ * A₁ := by rw [Real.sqrt_sq hA₀_nn, Real.sqrt_sq hA₁_nn]
    have hstep1 : boolNoiseForm (m + 1) r f f ≤
        (1 + r) / 4 * (A₀ ^ 2 + A₁ ^ 2) + (1 - r) / 2 * (A₀ * A₁) := by
      rw [hQ_split]
      have h1 : 0 ≤ (1 + r) / 4 := by linarith
      have h2 : 0 ≤ (1 - r) / 2 := by linarith
      nlinarith
    have hstep2 := one_bit_hypercontractivity hr0 hr1 hA₀_nn hA₁_nn
    have hA₀_s : A₀ ^ s = (1 / 2 : ℝ) ^ m * ∑ z : Fin m → Bool, (f₀ z) ^ s := by
      dsimp [A₀]
      rw [← Real.rpow_mul (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hf₀ z) s)),
        one_div_mul_cancel hs_pos.ne', Real.rpow_one]
    have hA₁_s : A₁ ^ s = (1 / 2 : ℝ) ^ m * ∑ z : Fin m → Bool, (f₁ z) ^ s := by
      dsimp [A₁]
      rw [← Real.rpow_mul (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hf₁ z) s)),
        one_div_mul_cancel hs_pos.ne', Real.rpow_one]
    have hrhs : (A₀ ^ s + A₁ ^ s) / 2 =
        (1 / 2 : ℝ) ^ (m + 1) * ∑ x : Fin (m + 1) → Bool, (f x) ^ s := by
      rw [hA₀_s, hA₁_s, sum_fin_succ_bool, pow_succ']
      dsimp [f₀, f₁]; ring
    rw [hrhs] at hstep2
    exact hstep1.trans hstep2

/-- **Equivalence-Class Hypercontractive Sum Bound (`PACKED_PROOF.md` line 64):**
If `{f_C}` (`C ∈ ι`) satisfies `0 ≤ f_C x ≤ 1`, `m_C = E[f_C] ≤ M ≤ 1`, and `∑_C m_C ≤ 1`,
then for `ρ ∈ [1/2, 1]` and `r = 2 ρ - 1`:
`∑_C boolNoiseForm m r (f_C) (f_C) ≤ ∑_C m_C^{2/(1+r)} ≤ M^{1-ρ}`. -/
theorem hypercontractive_class_sum_bound {ι : Type*} (S : Finset ι)
    (m : ℕ) {ρ M : ℝ} (hρ_lo : 1 / 2 ≤ ρ) (hρ_hi : ρ ≤ 1)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (f : ι → (Fin m → Bool) → ℝ)
    (hf0 : ∀ C x, 0 ≤ f C x) (hf1 : ∀ C x, f C x ≤ 1)
    (hm_le : ∀ C ∈ S, (1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, f C x ≤ M)
    (hsum_le : ∑ C ∈ S, (1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, f C x ≤ 1) :
    let r := 2 * ρ - 1
    (∑ C ∈ S, boolNoiseForm m r (f C) (f C)) ≤
      ∑ C ∈ S, ((1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, f C x) ^ (2 / (1 + r)) ∧
    (∑ C ∈ S, ((1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, f C x) ^ (2 / (1 + r))) ≤
      M ^ (1 - ρ) := by
  intro r
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hs1 : 1 ≤ 1 + r := by linarith
  have hs_pos : 0 < 1 + r := by linarith
  constructor
  · refine Finset.sum_le_sum fun C _ => ?_
    have hhyp := boolean_noise_hypercontractivity m hr0 hr1 (hf0 C)
    have hfs : (1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, (f C x) ^ (1 + r) ≤
        (1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, f C x := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun x _ => ?_
      exact Real.rpow_le_self_of_le_one (hf0 C x) (hf1 C x) hs1
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hf0 C x) (1 + r)))
      hfs (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs_pos.le)
    exact hhyp.trans hpow
  · have hexp_eq : 2 / (1 + r) = (1 - r) / (1 + r) + 1 := by field_simp [hs_pos.ne']; ring
    have hexp_nn : 0 ≤ (1 - r) / (1 + r) := div_nonneg (by linarith) hs_pos.le
    have hterm : ∀ C ∈ S,
        ((1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, f C x) ^ (2 / (1 + r)) ≤
          M ^ ((1 - r) / (1 + r)) * ((1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, f C x) := by
      intro C hC
      set mC := (1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, f C x
      have hmC_nn : 0 ≤ mC := mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hf0 C x)
      rcases eq_or_lt_of_le hmC_nn with hm0 | hm_pos
      · rw [← hm0, Real.zero_rpow (div_pos two_pos hs_pos).ne', mul_zero]
      · rw [hexp_eq, Real.rpow_add hm_pos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hmC_nn (hm_le C hC) hexp_nn) hmC_nn
    have h1 : ∑ C ∈ S, ((1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, f C x) ^ (2 / (1 + r)) ≤
        M ^ ((1 - r) / (1 + r)) * ∑ C ∈ S, ((1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, f C x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have h2 : M ^ ((1 - r) / (1 + r)) * ∑ C ∈ S, ((1 / 2 : ℝ) ^ m * ∑ x : Fin m → Bool, f C x) ≤
        M ^ ((1 - r) / (1 + r)) := by
      have hMpow_nn : 0 ≤ M ^ ((1 - r) / (1 + r)) := Real.rpow_nonneg hM0 _
      nlinarith
    have hexp_ge : 1 - ρ ≤ (1 - r) / (1 + r) := by
      have hρne : ρ ≠ 0 := by linarith
      have heq : (1 - r) / (1 + r) = (1 - ρ) / ρ := by
        dsimp [r]; field_simp [hρne]; ring
      rw [heq]
      exact (le_div_iff₀ (by linarith : 0 < ρ)).mpr (by nlinarith)
    have h3 : M ^ ((1 - r) / (1 + r)) ≤ M ^ (1 - ρ) := by
      rcases eq_or_lt_of_le hM0 with rfl | hM_pos
      · rcases eq_or_lt_of_le hρ_hi with rfl | hρ_lt
        · norm_num [r]
        · have h1ρ : 0 < 1 - ρ := by linarith
          have hfr : 0 < (1 - r) / (1 + r) := lt_of_lt_of_le h1ρ hexp_ge
          rw [Real.zero_rpow hfr.ne', Real.zero_rpow h1ρ.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hM_pos hM1 hexp_ge
    exact h1.trans (h2.trans h3)

/-! ### Part 3: Exact OGP Rate, Explicit `d < t / 20` Theorem, and Equivalence Transitivity -/

/-- The single-layer packing rate functional `φ(u) = x u / A - I(u)`. -/
noncomputable def ogpPhi (A x u : ℝ) : ℝ := x * u / A - packI u

/-- Linear upper bound near `t`: if `packJ A t = x`, then for `|u - t| ≤ d` (`u ∈ [0, 1)`),
`ogpPhi A x u ≤ d * t / (2 * (1 - t))`. -/
theorem ogpPhi_le_near_t {A x t u d : ℝ} (hA : 0 < A) (ht0 : 0 < t) (ht1 : t < 1)
    (hJ : packJ A t = x) (hu0 : 0 ≤ u) (hu1 : u < 1) (hud : |u - t| ≤ d) :
    ogpPhi A x u ≤ d * t / (2 * (1 - t)) := by
  have hφt : ogpPhi A x t = 0 := by
    unfold ogpPhi
    rw [← hJ]; unfold packJ; field_simp [hA.ne', ht0.ne']; ring
  have hderiv : ∀ w ∈ Ico (0 : ℝ) 1, HasDerivAt (ogpPhi A x) (x / A + Real.log (1 - w)) w := by
    intro w hw
    have hid : HasDerivAt (fun v : ℝ => v) 1 w := hasDerivAt_id w
    have d1 : HasDerivAt (fun v : ℝ => x * v / A) (x / A) w := by
      simpa using (hid.const_mul x).div_const A
    have d2 := hasDerivAt_packI hw.2
    have hsub : HasDerivAt (fun v : ℝ => x * v / A - packI v) (x / A - -Real.log (1 - w)) w :=
      d1.fun_sub d2
    unfold ogpPhi
    convert hsub using 1; ring
  have hconc : ∀ w ∈ Ico (0 : ℝ) 1,
      ogpPhi A x w ≤ ogpPhi A x t + (x / A + Real.log (1 - t)) * (w - t) := by
    -- g(w) = ogpPhi(t) + φ'(t) (w - t) - ogpPhi(w) has g'(w) = log(1-t) - log(1-w)
    intro w hw
    let g : ℝ → ℝ := fun v => ogpPhi A x t + (x / A + Real.log (1 - t)) * (v - t) - ogpPhi A x v
    have hg : ∀ v ∈ Ico (0 : ℝ) 1, HasDerivAt g (Real.log (1 - t) - Real.log (1 - v)) v := by
      intro v hv
      have d1 : HasDerivAt (fun y : ℝ => ogpPhi A x t + (x / A + Real.log (1 - t)) * (y - t))
          (x / A + Real.log (1 - t)) v := by
        have ds : HasDerivAt (fun y : ℝ => y - t) 1 v := by
          simpa using (hasDerivAt_id v).fun_sub (hasDerivAt_const v t)
        simpa using (hasDerivAt_const v (ogpPhi A x t)).fun_add (ds.const_mul _)
      convert d1.fun_sub (hderiv v hv) using 1; ring
    have hgt : g t = 0 := by simp [g]
    rcases le_or_gt t w with htw | hwt
    · have hmono : MonotoneOn g (Ico t 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ico t 1)
        · exact fun v hv => (hg v ⟨ht0.le.trans hv.1, hv.2⟩).continuousAt.continuousWithinAt
        · exact fun v hv => (hg v ⟨ht0.le.trans (interior_subset hv).1, (interior_subset hv).2⟩).differentiableAt.differentiableWithinAt
        · intro v hv
          rw [interior_Ico] at hv
          rw [(hg v ⟨ht0.le.trans hv.1.le, hv.2⟩).deriv]
          have hlog : Real.log (1 - v) ≤ Real.log (1 - t) :=
            Real.log_le_log (by linarith [hv.2]) (by linarith [hv.1])
          linarith
      have h := hmono ⟨le_rfl, ht1⟩ ⟨htw, hw.2⟩ htw
      rw [hgt] at h; dsimp [g] at h; linarith
    · have hanti : AntitoneOn g (Icc 0 t) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        · exact fun v hv => (hg v ⟨hv.1, hv.2.trans_lt ht1⟩).continuousAt.continuousWithinAt
        · exact fun v hv => (hg v ⟨(interior_subset hv).1, (interior_subset hv).2.trans_lt ht1⟩).differentiableAt.differentiableWithinAt
        · intro v hv
          rw [interior_Icc] at hv
          rw [(hg v ⟨hv.1.le, hv.2.le.trans_lt ht1⟩).deriv]
          have hlog : Real.log (1 - t) ≤ Real.log (1 - v) :=
            Real.log_le_log (by linarith) (by linarith [hv.2])
          linarith
      have h := hanti ⟨hw.1, hwt.le⟩ ⟨ht0.le, le_rfl⟩ hwt.le
      rw [hgt] at h; dsimp [g] at h; linarith
  have h1 := hconc u ⟨hu0, hu1⟩
  rw [hφt, zero_add] at h1
  -- Bound |x/A + log(1-t)| ≤ t / (2 * (1 - t)) via neg_t_sub_log_le_sq_div
  have hsl : x / A + Real.log (1 - t) = (t + Real.log (1 - t)) / t := by
    rw [← hJ]; unfold packJ packI; field_simp [hA.ne', ht0.ne']; ring
  have hpos := neg_t_sub_log_one_sub_pos ht0 ht1
  have hle := neg_t_sub_log_le_sq_div ht0.le ht1
  have habs_sl : |x / A + Real.log (1 - t)| ≤ t / (2 * (1 - t)) := by
    rw [hsl, abs_of_neg (div_neg_of_neg_of_pos (by linarith) ht0), ← neg_div]
    calc
      -(t + Real.log (1 - t)) / t = (-t - Real.log (1 - t)) / t := by ring
      _ ≤ (t ^ 2 / (2 * (1 - t))) / t := div_le_div_of_nonneg_right hle ht0.le
      _ = t / (2 * (1 - t)) := by field_simp [ht0.ne', (by linarith : 1 - t ≠ 0)]
  have hprod : (x / A + Real.log (1 - t)) * (u - t) ≤ d * t / (2 * (1 - t)) := by
    calc
      (x / A + Real.log (1 - t)) * (u - t)
          ≤ |(x / A + Real.log (1 - t)) * (u - t)| := le_abs_self _
      _ = |x / A + Real.log (1 - t)| * |u - t| := abs_mul _ _
      _ ≤ (t / (2 * (1 - t))) * d :=
            mul_le_mul habs_sl hud (abs_nonneg _) (by positivity)
      _ = d * t / (2 * (1 - t)) := by ring
  linarith

/-- Quadratic lower bound on `[0, t]`: `y * (t - y) / 2 ≤ ogpPhi A x y`. -/
theorem ogpPhi_ge_quad {A x t y : ℝ} (hA : 0 < A) (ht0 : 0 < t) (ht1 : t < 1)
    (hJ : packJ A t = x) (hy0 : 0 ≤ y) (hyt : y ≤ t) :
    y * (t - y) / 2 ≤ ogpPhi A x y := by
  let g : ℝ → ℝ := fun u => ogpPhi A x u - u * (t - u) / 2
  have hg0 : g 0 = 0 := by simp [g, ogpPhi, packI]
  have hgt : g t = 0 := by
    dsimp [g, ogpPhi]; rw [← hJ]; unfold packJ; field_simp [hA.ne', ht0.ne']; ring
  have hderiv : ∀ u ∈ Icc (0 : ℝ) t,
      HasDerivAt g (x / A + Real.log (1 - u) - (t / 2 - u)) u := by
    intro u hu
    have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
    have d1 : HasDerivAt (fun v : ℝ => x * v / A) (x / A) u := by
      simpa using (hid.const_mul x).div_const A
    have d2 := hasDerivAt_packI (hu.2.trans_lt ht1)
    have d3 : HasDerivAt (fun v : ℝ => v * (t - v) / 2) (t / 2 - u) u := by
      have ds : HasDerivAt (fun v : ℝ => t - v) (-1) u := by
        simpa using (hasDerivAt_const u t).fun_sub hid
      have dm : HasDerivAt (fun v : ℝ => v * (t - v) / 2) ((1 * (t - u) + u * (-1)) / 2) u :=
        (hid.fun_mul ds).div_const 2
      convert dm using 1; ring
    have hall : HasDerivAt (fun v : ℝ => x * v / A - packI v - v * (t - v) / 2)
        (x / A - -Real.log (1 - u) - (t / 2 - u)) u := (d1.fun_sub d2).fun_sub d3
    dsimp [g, ogpPhi]
    convert hall using 1; ring
  have hconc : ConcaveOn ℝ (Icc 0 t) g := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc 0 t)
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hd1 : deriv g =ᶠ[𝓝 u] fun v => x / A + Real.log (1 - v) - (t / 2 - v) := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
        exact (hderiv v ⟨hv.1.le, hv.2.le⟩).deriv
      have ds : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      have dlog : HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((-1) / (1 - u)) u := by
        have h := (Real.hasDerivAt_log (by linarith [hu.2] : 1 - u ≠ 0)).comp u ds
        change HasDerivAt (fun v => Real.log (1 - v)) ((1 - u)⁻¹ * (-1)) u at h
        convert h using 1; ring
      have dlin : HasDerivAt (fun v : ℝ => t / 2 - v) (-1) u := by
        simpa using (hasDerivAt_const u (t / 2)).fun_sub (hasDerivAt_id u)
      have hd2 := ((hasDerivAt_const u (x / A)).fun_add dlog).fun_sub dlin
      exact (hd2.congr_of_eventuallyEq hd1).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hd1 : deriv g =ᶠ[𝓝 u] fun v => x / A + Real.log (1 - v) - (t / 2 - v) := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
        exact (hderiv v ⟨hv.1.le, hv.2.le⟩).deriv
      have ds : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      have dlog : HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((-1) / (1 - u)) u := by
        have h := (Real.hasDerivAt_log (by linarith [hu.2] : 1 - u ≠ 0)).comp u ds
        change HasDerivAt (fun v => Real.log (1 - v)) ((1 - u)⁻¹ * (-1)) u at h
        convert h using 1; ring
      have dlin : HasDerivAt (fun v : ℝ => t / 2 - v) (-1) u := by
        simpa using (hasDerivAt_const u (t / 2)).fun_sub (hasDerivAt_id u)
      have hd2 := (((hasDerivAt_const u (x / A)).fun_add dlog).fun_sub dlin).congr_of_eventuallyEq hd1
      change deriv (deriv g) u ≤ 0
      rw [hd2.deriv]
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have heq : 0 + (-1) / (1 - u) - (-1) = -u / (1 - u) := by field_simp [h1u.ne']; ring
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) h1u.le
  have hcomb := hconc.2 ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩
    (div_nonneg (by linarith : 0 ≤ t - y) ht0.le) (div_nonneg hy0 ht0.le)
    (by field_simp [ht0.ne']; ring)
  simp only [smul_eq_mul] at hcomb
  have harg : (t - y) / t * 0 + y / t * t = y := by field_simp [ht0.ne']; ring
  rw [harg, hg0, hgt, mul_zero, mul_zero, add_zero] at hcomb
  dsimp [g] at hcomb
  linarith

/-- **Explicit OGP Rate Theorem (`REFEREE_PACKED_REPORT.md` §3, `d < t / 20`):**
For every `A > 0`, `t ∈ (0, 7 / 15)` (covering all `t ≤ ν < 0.153`), `x = packJ A t`,
`0 < d < t / 20`, `u, v ∈ [0, 1)` with `|u - t| ≤ d` and `|v - t| ≤ d`, and
`y ∈ [t / 4, 3 * t / 4]`, the overlap-gap pair rate is strictly negative:
`ogpPhi A x u + ogpPhi A x v - ogpPhi A x y < 0`. -/
theorem ogp_rate_neg_explicit {A x t d u v y : ℝ}
    (hA : 0 < A) (ht0 : 0 < t) (ht_hi : t < 7 / 15)
    (hJ : packJ A t = x) (hd : d < t / 20)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hud : |u - t| ≤ d)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hvd : |v - t| ≤ d)
    (hy_lo : t / 4 ≤ y) (hy_hi : y ≤ 3 * t / 4) :
    ogpPhi A x u + ogpPhi A x v - ogpPhi A x y < 0 := by
  have ht1 : t < 1 := by linarith
  have h1 := ogpPhi_le_near_t hA ht0 ht1 hJ hu0 hu1 hud
  have h2 := ogpPhi_le_near_t hA ht0 ht1 hJ hv0 hv1 hvd
  have h3 := ogpPhi_ge_quad (y := y) hA ht0 ht1 hJ (by linarith) (by linarith)
  have hy_quad : 3 * t ^ 2 / 32 ≤ y * (t - y) / 2 := by
    have hdiff : y * (t - y) / 2 - 3 * t ^ 2 / 32 = (y - t / 4) * (3 * t / 4 - y) / 2 := by ring
    have hnn : 0 ≤ (y - t / 4) * (3 * t / 4 - y) / 2 := by nlinarith
    linarith
  have hdt : d * t / (1 - t) < 3 * t ^ 2 / 32 := by
    rw [div_lt_iff₀ (by linarith : 0 < 1 - t)]
    have hlt1 : d * t < t ^ 2 / 20 := by nlinarith
    have hlt2 : t ^ 2 / 20 < 3 * t ^ 2 / 32 * (1 - t) := by
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
      nlinarith
    linarith
  have hsum_dt : d * t / (2 * (1 - t)) + d * t / (2 * (1 - t)) = d * t / (1 - t) := by
    have h1t : 1 - t ≠ 0 := by linarith
    field_simp [h1t]; ring
  linarith

/-- **OGP Transitivity Lemma (`PACKED_PROOF.md` line 58):**
If near-maximal sets `S₁, S₂, S₃` have sizes `≤ (t + d) k` with `d < t / 4` and no pair
has intersection in `[t k / 4, 3 t k / 4]`, then `|S₁ ∩ S₂| > 3 t k / 4` and
`|S₂ ∩ S₃| > 3 t k / 4` imply `|S₁ ∩ S₃| > 3 t k / 4`. -/
theorem ogp_overlap_trans {α : Type*} [DecidableEq α]
    {S₁ S₂ S₃ : Finset α} {t d k : ℝ} (hk : 0 < k) (hd : d < t / 4)
    (hS₂ : (S₂.card : ℝ) ≤ (t + d) * k)
    (h12 : 3 * t * k / 4 < ((S₁ ∩ S₂).card : ℝ))
    (h23 : 3 * t * k / 4 < ((S₂ ∩ S₃).card : ℝ))
    (hforbid : ¬ (t * k / 4 ≤ ((S₁ ∩ S₃).card : ℝ) ∧ ((S₁ ∩ S₃).card : ℝ) ≤ 3 * t * k / 4)) :
    3 * t * k / 4 < ((S₁ ∩ S₃).card : ℝ) := by
  have hcard_union : ((S₁ ∩ S₂) ∪ (S₂ ∩ S₃)).card ≤ S₂.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left)
  have hcard_inter : ((S₁ ∩ S₂) ∩ (S₂ ∩ S₃)).card ≤ (S₁ ∩ S₃).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_inter] at hx ⊢
    exact ⟨hx.1.1, hx.2.2⟩
  have hie := Finset.card_union_add_card_inter (S₁ ∩ S₂) (S₂ ∩ S₃)
  have h13_gt : t * k / 4 < ((S₁ ∩ S₃).card : ℝ) := by
    have hnat : (S₁ ∩ S₂).card + (S₂ ∩ S₃).card ≤ S₂.card + (S₁ ∩ S₃).card := by omega
    have hreal : ((S₁ ∩ S₂).card : ℝ) + ((S₂ ∩ S₃).card : ℝ) ≤
        (S₂.card : ℝ) + ((S₁ ∩ S₃).card : ℝ) := by exact_mod_cast hnat
    nlinarith
  by_contra hle
  push Not at hle
  exact hforbid ⟨h13_gt.le, hle⟩

/-! ### Part 4: Exact Sign/Base Coupling Law and Chatterjee / OU `ρ`-Interpolation -/

/-- **Exact Sign/Base Coupling Law (`PACKED_PROOF.md` line 47):**
Generating `(X, Y)` from two independent `Bernoulli(p)` base bits by choosing bit `σ` and `σ'`
with `r = 2 ρ - 1`-correlated fair signs produces the exact `ρ`-copy/refresh joint distribution. -/
theorem sign_base_coupling_law (p ρ : ℝ) :
    let r := 2 * ρ - 1
    let p11 := (1 + r) / 2 * p + (1 - r) / 2 * (p * p)
    let p10 := (1 - r) / 2 * (p * (1 - p))
    let p01 := (1 - r) / 2 * ((1 - p) * p)
    let p00 := (1 + r) / 2 * (1 - p) + (1 - r) / 2 * ((1 - p) * (1 - p))
    p11 = ρ * p + (1 - ρ) * p ^ 2 ∧
    p10 = (1 - ρ) * p * (1 - p) ∧
    p01 = (1 - ρ) * p * (1 - p) ∧
    p00 = ρ * (1 - p) + (1 - ρ) * (1 - p) ^ 2 ∧
    p11 + p10 + p01 + p00 = 1 := by
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- `p`-biased single-bit probability mass. -/
def pBitProb (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- `p`-biased product probability on `Fin m → Bool`. -/
def pProdProb (m : ℕ) (p : ℝ) (x : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, pBitProb p (x i)

/-- `p`-biased `ρ`-copy/refresh single-bit joint probability. -/
def pNoiseKernel (p ρ : ℝ) (b₁ b₂ : Bool) : ℝ :=
  ρ * (if b₁ = b₂ then pBitProb p b₁ else 0) + (1 - ρ) * pBitProb p b₁ * pBitProb p b₂

/-- `p`-biased `ρ`-correlated joint distribution on `(Fin m → Bool)^2`. -/
def pNoiseProb (m : ℕ) (p ρ : ℝ) (x y : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, pNoiseKernel p ρ (x i) (y i)

/-- `p`-biased Ornstein–Uhlenbeck covariance form `E[F(X) G(Y)]` at correlation `ρ`. -/
def pNoiseForm (m : ℕ) (p ρ : ℝ) (F G : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ x : Fin m → Bool, ∑ y : Fin m → Bool, pNoiseProb m p ρ x y * F x * G y

/-- `p`-biased standardized bit `ξ_p(b) = (1_{b} - p) / √(p (1 - p))`. -/
noncomputable def pBitStd (p : ℝ) (b : Bool) : ℝ :=
  ((if b then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p))

/-- `p`-biased orthonormal product basis character `ξ_S(x)`. -/
noncomputable def pBasis {m : ℕ} (p : ℝ) (S : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ i ∈ S, pBitStd p (x i)

/-- `p`-biased Fourier coefficient `F̂_p(S) = E_p[F(X) ξ_S(X)]`. -/
noncomputable def pHat {m : ℕ} (p : ℝ) (F : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  ∑ x : Fin m → Bool, pProdProb m p x * F x * pBasis p S x

/-- Discrete coordinate difference `Δ_i F(x) = F(x^{i=1}) - F(x^{i=0})`. -/
def coordDiff {m : ℕ} (F : (Fin m → Bool) → ℝ) (i : Fin m) (x : Fin m → Bool) : ℝ :=
  F (Function.update x i true) - F (Function.update x i false)

lemma pNoiseKernel_eq_basis {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (b₁ b₂ : Bool) :
    pNoiseKernel p ρ b₁ b₂ =
      pBitProb p b₁ * pBitProb p b₂ * (1 + ρ * (pBitStd p b₁ * pBitStd p b₂)) := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hsq : Real.sqrt (p * (1 - p)) * Real.sqrt (p * (1 - p)) = p * (1 - p) :=
    Real.mul_self_sqrt hpq.le
  cases b₁ <;> cases b₂ <;> simp only [pNoiseKernel, pBitProb, pBitStd, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false]
  · field_simp [Real.sqrt_pos.mpr hpq |>.ne']; rw [Real.sq_sqrt hpq.le]; ring
  · field_simp [Real.sqrt_pos.mpr hpq |>.ne']; rw [Real.sq_sqrt hpq.le]; ring
  · field_simp [Real.sqrt_pos.mpr hpq |>.ne']; rw [Real.sq_sqrt hpq.le]; ring
  · field_simp [Real.sqrt_pos.mpr hpq |>.ne']; rw [Real.sq_sqrt hpq.le]; ring

/-- Exact `p`-biased Fourier diagonalization of `pNoiseForm m p ρ F G`. -/
theorem pNoiseForm_eq_fourier {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    (F G : (Fin m → Bool) → ℝ) :
    pNoiseForm m p ρ F G = ∑ S : Finset (Fin m), ρ ^ S.card * pHat p F S * pHat p G S := by
  unfold pNoiseForm pNoiseProb
  have hprod : ∀ x y : Fin m → Bool,
      (∏ i : Fin m, pNoiseKernel p ρ (x i) (y i)) =
        pProdProb m p x * pProdProb m p y *
          ∑ S : Finset (Fin m), ρ ^ S.card * pBasis p S x * pBasis p S y := by
    intro x y
    simp_rw [pNoiseKernel_eq_basis hp0 hp1, Finset.prod_mul_distrib]
    unfold pProdProb
    congr 1
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    unfold pBasis; ring
  simp_rw [hprod]
  have hrew : ∀ x y : Fin m → Bool,
      pProdProb m p x * pProdProb m p y *
          (∑ S : Finset (Fin m), ρ ^ S.card * pBasis p S x * pBasis p S y) * F x * G y =
      ∑ S : Finset (Fin m), ρ ^ S.card *
        (pProdProb m p x * F x * pBasis p S x) * (pProdProb m p y * G y * pBasis p S y) := by
    intro x y
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  simp_rw [hrew]
  trans ∑ S : Finset (Fin m), ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
      ρ ^ S.card * (pProdProb m p x * F x * pBasis p S x) * (pProdProb m p y * G y * pBasis p S y)
  · calc
      (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ∑ S : Finset (Fin m),
          ρ ^ S.card * (pProdProb m p x * F x * pBasis p S x) * (pProdProb m p y * G y * pBasis p S y))
          = ∑ x : Fin m → Bool, ∑ S : Finset (Fin m), ∑ y : Fin m → Bool,
              ρ ^ S.card * (pProdProb m p x * F x * pBasis p S x) * (pProdProb m p y * G y * pBasis p S y) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ S : Finset (Fin m), ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
            ρ ^ S.card * (pProdProb m p x * F x * pBasis p S x) * (pProdProb m p y * G y * pBasis p S y) :=
            Finset.sum_comm
  · refine Finset.sum_congr rfl fun S _ => ?_
    unfold pHat
    calc
      (∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
          ρ ^ S.card * (pProdProb m p x * F x * pBasis p S x) * (pProdProb m p y * G y * pBasis p S y))
          = ∑ x : Fin m → Bool, ρ ^ S.card * (pProdProb m p x * F x * pBasis p S x) *
              ∑ y : Fin m → Bool, (pProdProb m p y * G y * pBasis p S y) :=
            Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
      _ = (∑ x : Fin m → Bool, ρ ^ S.card * (pProdProb m p x * F x * pBasis p S x)) *
            (∑ y : Fin m → Bool, (pProdProb m p y * G y * pBasis p S y)) :=
            (Finset.sum_mul ..).symm
      _ = ρ ^ S.card * (∑ x : Fin m → Bool, pProdProb m p x * F x * pBasis p S x) *
            (∑ y : Fin m → Bool, pProdProb m p y * G y * pBasis p S y) := by
            rw [← Finset.mul_sum]

/-- Fourier coefficient of the discrete derivative `coordDiff F i`:
`√(p(1-p)) * (Δ_i F)^_p(T) = F̂_p(insert i T)` if `i ∉ T`, and `0` if `i ∈ T`. -/
lemma pHat_coordDiff {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (F : (Fin m → Bool) → ℝ) (i : Fin m) (T : Finset (Fin m)) :
    Real.sqrt (p * (1 - p)) * pHat p (coordDiff F i) T =
      if i ∈ T then 0 else pHat p F (insert i T) := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hsq : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hpq).ne'
  -- Partition Fin m → Bool by x i = false vs x i = true using Function.update equivalence
  let e : Bool × ({j : Fin m // j ≠ i} → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun q j => if h : j = i then q.1 else q.2 ⟨j, h⟩
      invFun := fun x => (x i, fun j => x j.1)
      left_inv := fun ⟨b, z⟩ => by
        ext
        · simp
        · rename_i j; simp [j.2]
      right_inv := fun x => by
        funext j; by_cases h : j = i <;> simp [h] }
  have hsplit : ∀ h : (Fin m → Bool) → ℝ,
      ∑ x : Fin m → Bool, h x =
        ∑ z : {j : Fin m // j ≠ i} → Bool, (h (e (false, z)) + h (e (true, z))) := by
    intro h
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun z _ => by rw [Fintype.sum_bool, add_comm]
  have hupd_f : ∀ (b : Bool) (z : {j : Fin m // j ≠ i} → Bool),
      Function.update (e (b, z)) i false = e (false, z) := by
    intro b z; funext j; by_cases h : j = i <;> simp [e, h]
  have hupd_t : ∀ (b : Bool) (z : {j : Fin m // j ≠ i} → Bool),
      Function.update (e (b, z)) i true = e (true, z) := by
    intro b z; funext j; by_cases h : j = i <;> simp [e, h]
  have hprod_split : ∀ (b : Bool) (z : {j : Fin m // j ≠ i} → Bool),
      pProdProb m p (e (b, z)) =
        pBitProb p b * ∏ j ∈ Finset.univ.erase i, pBitProb p (e (false, z) j) := by
    intro b z
    unfold pProdProb
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [e]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [e, hne]
  unfold pHat
  rw [hsplit, Finset.mul_sum]
  by_cases hi : i ∈ T
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hi hn)]
    refine Finset.sum_eq_zero fun z _ => ?_
    have hcd_eq : coordDiff F i (e (false, z)) = coordDiff F i (e (true, z)) := by
      simp [coordDiff, hupd_f, hupd_t]
    have hbas : ∀ b : Bool, pBasis p T (e (b, z)) =
        pBitStd p b * ∏ j ∈ T.erase i, pBitStd p (e (false, z) j) := by
      intro b
      unfold pBasis
      rw [← Finset.mul_prod_erase _ _ hi]
      congr 1
      · simp [e]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        simp [e, hne]
    rw [hprod_split false z, hprod_split true z, hbas false, hbas true, hcd_eq]
    have hcancel : pBitProb p false * pBitStd p false + pBitProb p true * pBitStd p true = 0 := by
      simp [pBitProb, pBitStd]; ring
    linear_combination Real.sqrt (p * (1 - p)) *
      (∏ j ∈ Finset.univ.erase i, pBitProb p (e (false, z) j)) *
      coordDiff F i (e (true, z)) * (∏ j ∈ T.erase i, pBitStd p (e (false, z) j)) * hcancel
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
    rw [hsplit]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hbasT : ∀ b : Bool, pBasis p T (e (b, z)) = pBasis p T (e (false, z)) := by
      intro b; unfold pBasis
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [e, hne]
    have hbasIns : ∀ b : Bool, pBasis p (insert i T) (e (b, z)) =
        pBitStd p b * pBasis p T (e (false, z)) := by
      intro b; unfold pBasis
      rw [Finset.prod_insert hi]
      congr 1
      · simp [e]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := fun h => hi (h ▸ hj)
        simp [e, hne]
    rw [hprod_split false z, hprod_split true z, hbasT false, hbasT true,
      hbasIns false, hbasIns true]
    simp only [coordDiff, hupd_f, hupd_t]
    have hc1 : Real.sqrt (p * (1 - p)) * (pBitProb p false + pBitProb p true) =
        Real.sqrt (p * (1 - p)) := by simp [pBitProb]
    have ht1 : pBitProb p true * pBitStd p true = Real.sqrt (p * (1 - p)) := by
      simp only [pBitProb, pBitStd, ↓reduceIte]
      rw [← mul_div_assoc, div_eq_iff hsq, Real.mul_self_sqrt hpq.le]
    have hf1 : pBitProb p false * pBitStd p false = -Real.sqrt (p * (1 - p)) := by
      simp only [pBitProb, pBitStd, Bool.false_eq_true, ↓reduceIte]
      rw [← mul_div_assoc, div_eq_iff hsq]
      have hms := Real.mul_self_sqrt hpq.le
      nlinarith
    set P := ∏ j ∈ Finset.univ.erase i, pBitProb p (e (false, z) j)
    set B := pBasis p T (e (false, z))
    set Ft := F (e (true, z))
    set Ff := F (e (false, z))
    calc
      Real.sqrt (p * (1 - p)) * (pBitProb p false * P * (Ft - Ff) * B + pBitProb p true * P * (Ft - Ff) * B)
          = (Real.sqrt (p * (1 - p)) * (pBitProb p false + pBitProb p true)) * P * (Ft - Ff) * B := by ring
      _ = Real.sqrt (p * (1 - p)) * P * (Ft - Ff) * B := by rw [hc1]
      _ = (-Real.sqrt (p * (1 - p))) * P * Ff * B + Real.sqrt (p * (1 - p)) * P * Ft * B := by ring
      _ = (pBitProb p false * pBitStd p false) * P * Ff * B + (pBitProb p true * pBitStd p true) * P * Ft * B := by
            rw [hf1, ht1]
      _ = pBitProb p false * P * Ff * (pBitStd p false * B) +
            pBitProb p true * P * Ft * (pBitStd p true * B) := by ring

/-- Exact derivative of the `p`-biased noise form in `ρ`:
`d/dρ pNoiseForm m p ρ F F = p (1 - p) ∑_i pNoiseForm m p ρ (Δ_i F) (Δ_i F)`. -/
theorem hasDerivAt_pNoiseForm {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (F : (Fin m → Bool) → ℝ) (ρ : ℝ) :
    HasDerivAt (fun t => pNoiseForm m p t F F)
      (p * (1 - p) * ∑ i : Fin m, pNoiseForm m p ρ (coordDiff F i) (coordDiff F i)) ρ := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hfun : (fun t => pNoiseForm m p t F F) =
      fun t => ∑ S : Finset (Fin m), t ^ S.card * (pHat p F S) ^ 2 := by
    funext t; rw [pNoiseForm_eq_fourier hp0 hp1]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hfun]
  have hd : HasDerivAt (fun t => ∑ S : Finset (Fin m), t ^ S.card * (pHat p F S) ^ 2)
      (∑ S : Finset (Fin m), (S.card : ℝ) * ρ ^ (S.card - 1) * (pHat p F S) ^ 2) ρ :=
    HasDerivAt.fun_sum fun S _ => (hasDerivAt_pow S.card ρ).mul_const _
  convert hd using 1
  -- Show RHS = ∑ S, |S| * ρ^(|S|-1) * F̂(S)^2
  simp_rw [pNoiseForm_eq_fourier hp0 hp1]
  rw [Finset.mul_sum]
  have hterm : ∀ i : Fin m,
      p * (1 - p) * ∑ T : Finset (Fin m), ρ ^ T.card * pHat p (coordDiff F i) T * pHat p (coordDiff F i) T =
      ∑ T : Finset (Fin m), if i ∈ T then 0 else ρ ^ T.card * (pHat p F (insert i T)) ^ 2 := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hcd := pHat_coordDiff hp0 hp1 F i T
    have hsq : p * (1 - p) * (pHat p (coordDiff F i) T * pHat p (coordDiff F i) T) =
        (Real.sqrt (p * (1 - p)) * pHat p (coordDiff F i) T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpq.le]; ring
    have heq : p * (1 - p) * (ρ ^ T.card * pHat p (coordDiff F i) T * pHat p (coordDiff F i) T) =
        ρ ^ T.card * (Real.sqrt (p * (1 - p)) * pHat p (coordDiff F i) T) ^ 2 := by
      linear_combination ρ ^ T.card * hsq
    rw [heq, hcd]
    split_ifs <;> ring
  simp_rw [hterm]
  -- Biject {(i, T) | i ∉ T} with {(i, S) | i ∈ S} via S = insert i T, T = S.erase i
  have hbij : ∀ i : Fin m,
      (∑ T : Finset (Fin m), if i ∈ T then 0 else ρ ^ T.card * (pHat p F (insert i T)) ^ 2) =
      ∑ S : Finset (Fin m), if i ∈ S then ρ ^ (S.card - 1) * (pHat p F S) ^ 2 else 0 := by
    intro i
    have hflip : (∑ T : Finset (Fin m), if i ∈ T then 0 else ρ ^ T.card * (pHat p F (insert i T)) ^ 2) =
        ∑ T : Finset (Fin m), if i ∉ T then ρ ^ T.card * (pHat p F (insert i T)) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun T _ => by split_ifs <;> rfl
    rw [hflip, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun T => insert i T) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact Finset.mem_insert_self i T
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
      dsimp only at heq
      have h1 : (insert i T₁).erase i = T₁ := Finset.erase_insert hT₁
      have h2 : (insert i T₂).erase i = T₂ := Finset.erase_insert hT₂
      rw [← h1, ← h2, heq]
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact ⟨S.erase i, by simp, Finset.insert_erase hS⟩
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rw [Finset.card_insert_of_notMem hT, Nat.add_sub_cancel]
  simp_rw [hbij]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.univ.filter (fun i : Fin m => i ∈ S)).card = S.card := by
    congr 1; ext i; simp
  rw [hfilt]; ring

private lemma continuous_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Chatterjee / Ornstein–Uhlenbeck `ρ`-Interpolation Variance Identity (`PACKED_PROOF.md` eq. (1)):**
For EVERY `p ∈ (0, 1)` and EVERY `F : (Fin m → Bool) → ℝ`,
`Var_p(F) = p (1 - p) ∫_0^1 ∑_i E[Δ_i F(X_ρ) Δ_i F(Y_ρ)] dρ ≤ 2 p (1 - p) ∫_{1/2}^1 ∑_i E[Δ_i F(X_ρ) Δ_i F(Y_ρ)] dρ`. -/
theorem ou_variance_interpolation {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (F : (Fin m → Bool) → ℝ) :
    pNoiseForm m p 1 F F - pNoiseForm m p 0 F F =
      p * (1 - p) * ∫ ρ in (0 : ℝ)..1,
        ∑ i : Fin m, pNoiseForm m p ρ (coordDiff F i) (coordDiff F i) := by
  let g : ℝ → ℝ := fun ρ => p * (1 - p) * ∑ i : Fin m, pNoiseForm m p ρ (coordDiff F i) (coordDiff F i)
  have hcont : Continuous g := by
    have heq : g = fun ρ => ∑ S : Finset (Fin m), (S.card : ℝ) * ρ ^ (S.card - 1) * (pHat p F S) ^ 2 := by
      funext ρ
      have h1 := hasDerivAt_pNoiseForm hp0 hp1 F ρ
      have hfun : (fun t => pNoiseForm m p t F F) =
          fun t => ∑ S : Finset (Fin m), t ^ S.card * (pHat p F S) ^ 2 := by
        funext t; rw [pNoiseForm_eq_fourier hp0 hp1]
        refine Finset.sum_congr rfl fun S _ => by ring
      rw [hfun] at h1
      have h2 : HasDerivAt (fun t => ∑ S : Finset (Fin m), t ^ S.card * (pHat p F S) ^ 2)
          (∑ S : Finset (Fin m), (S.card : ℝ) * ρ ^ (S.card - 1) * (pHat p F S) ^ 2) ρ :=
        HasDerivAt.fun_sum fun S _ => (hasDerivAt_pow S.card ρ).mul_const _
      exact h1.unique h2
    rw [heq]
    exact continuous_sum_finset _ _ fun S _ =>
      (continuous_const.mul (continuous_pow _)).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ρ _ => hasDerivAt_pNoiseForm hp0 hp1 F ρ) (hcont.intervalIntegrable 0 1)
  rw [← hftc, intervalIntegral.integral_const_mul]

/-- Monotonicity of the OU integrand implies the variance is at most twice the integral over `[1/2, 1]`. -/
theorem ou_variance_le_two_mul_half_integral {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (F : (Fin m → Bool) → ℝ) :
    pNoiseForm m p 1 F F - pNoiseForm m p 0 F F ≤
      2 * p * (1 - p) * ∫ ρ in (1 / 2 : ℝ)..1,
        ∑ i : Fin m, pNoiseForm m p ρ (coordDiff F i) (coordDiff F i) := by
  let h : ℝ → ℝ := fun ρ => ∑ i : Fin m, pNoiseForm m p ρ (coordDiff F i) (coordDiff F i)
  have hh_cont : Continuous h := by
    have hrew : h = fun ρ => ∑ i : Fin m, ∑ S : Finset (Fin m),
        ρ ^ S.card * (pHat p (coordDiff F i) S) ^ 2 := by
      funext ρ; dsimp [h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pNoiseForm_eq_fourier hp0 hp1]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hrew]
    exact continuous_sum_finset _ _ fun i _ =>
      continuous_sum_finset _ _ fun S _ => (continuous_pow _).mul continuous_const
  have hh_mono : MonotoneOn h (Ici 0) := by
    intro a ha b hb hab
    dsimp [h]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pNoiseForm_eq_fourier hp0 hp1, pNoiseForm_eq_fourier hp0 hp1]
    refine Finset.sum_le_sum fun S _ => ?_
    have h1 : a ^ S.card * pHat p (coordDiff F i) S * pHat p (coordDiff F i) S =
        a ^ S.card * (pHat p (coordDiff F i) S) ^ 2 := by ring
    have h2 : b ^ S.card * pHat p (coordDiff F i) S * pHat p (coordDiff F i) S =
        b ^ S.card * (pHat p (coordDiff F i) S) ^ 2 := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab _) (sq_nonneg _)
  -- Compare ∫_0^{1/2} h(ρ) dρ ≤ ∫_{1/2}^1 h(ρ) dρ by shifting u = ρ + 1/2
  have hshift : ∫ ρ in (0 : ℝ)..(1 / 2), h ρ ≤ ∫ ρ in (1 / 2 : ℝ)..1, h ρ := by
    have heq : (∫ ρ in (1 / 2 : ℝ)..1, h ρ) = ∫ ρ in (0 : ℝ)..(1 / 2), h (ρ + 1 / 2) := by
      have h1 := intervalIntegral.integral_comp_add_right h (1 / 2 : ℝ) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      rw [show (0 : ℝ) + 1 / 2 = 1 / 2 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h1
      exact h1.symm
    rw [heq]
    exact intervalIntegral.integral_mono_on (by norm_num) (hh_cont.intervalIntegrable 0 (1 / 2))
      ((hh_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (1 / 2))
      fun ρ hρ => hh_mono hρ.1 (by linarith [hρ.1] : (0 : ℝ) ≤ ρ + 1 / 2) (by linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hh_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
    (hh_cont.intervalIntegrable (μ := volume) (1 / 2) 1)
  rw [ou_variance_interpolation hp0 hp1 F]
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (by linarith)
  have hint : (∫ ρ in (0 : ℝ)..1, h ρ) ≤ 2 * ∫ ρ in (1 / 2 : ℝ)..1, h ρ := by linarith
  nlinarith

end ChiGnpPHalf
