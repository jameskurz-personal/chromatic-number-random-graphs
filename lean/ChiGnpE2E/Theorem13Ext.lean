module

public import ChiGnpE2E.Theorem15Part1LLNAndCLT
public import ChiGnpE2E.Theorem13Complete
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Theorem 1.3(3)–(4) Full Exact Palomar-Ready Exports & Exact `alpha0Seq` Equidistribution (`Theorem13Ext`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Closes Section 9.1 Seam 3 cleanly on top of `ChiGnpE2E.Theorem13EndToEnd`, `ChiGnpE2E.Theorem13Complete`,
and `ChiGnpE2E.Theorem15Part1LLNAndCLT`:
- Full two-sided exponent bounds for Theorem 1.3(3) (including `0 < c < 2` where `N_{α_+} → 0`
  and `c > 2` where `N_{α_+} → ∞`).
- Exact equidistribution of `Int.fract (alpha0Seq c n)` in `[0, 1)` (exact natural density `v - u`
  on every interval `[u, v] ⊆ [0, 1]`).
- Full exact variance-ratio lower bounds for Theorem 1.3(4) (`c > 2`), polynomial divergence
  `Var / E^2 → ∞` for `c > 4`, and explicit exact natural-density `2 - 4 / c - δ` subsequence
  divergence for `2 < c ≤ 4`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical BigOperators

/-! ### Part 4: Theorem 1.3(3)–(4) Full Exact Palomar-Ready Exports & Exact `alpha0Seq` Equidistribution -/

/-- **Theorem 1.3(3) Below `c* = 2` — Full Two-Sided Exponent Bounds & Zero Limit:**
For any `0 < c < 2` and `k n = K_all_gnp c n + O(1)`, the expected number `N_{α_+}` of size-`α_+`
color classes in `Z_all(k)` satisfies BOTH lower and upper polynomial exponent bounds
`n^{-(2/c - 1) - δ} ≤ N_{α_+} ≤ n^{-(2/c - 1) + δ}` eventually for every `δ > 0`, and `N_{α_+} → 0`. -/
theorem main_thm_1_3_part3_below_two_sided {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2)
    {C_off : ℕ} {k : ℕ → ℕ}
    (hk_near : ∀ᶠ n : ℕ in atTop,
      K_all_gnp c n ≤ k n + C_off ∧ k n ≤ K_all_gnp c n + C_off) :
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(2 / c - 1) - δ)
          ≤ expectedClassCount n (k n) n (alphaPlus c n) (c / Real.log (n : ℝ))
        ∧ expectedClassCount n (k n) n (alphaPlus c n) (c / Real.log (n : ℝ))
          ≤ (n : ℝ) ^ (-(2 / c - 1) + δ))
    ∧ Tendsto (fun n : ℕ => expectedClassCount n (k n) n (alphaPlus c n) (c / Real.log (n : ℝ)))
        atTop (nhds 0) := by
  have hk_ex : ∀ᶠ n : ℕ in atTop,
      ∃ k₀ : ℕ, K_all_gnp c n ≤ k₀ ∧ k₀ ≤ K_trunc_gnp c n ∧ k₀ ≤ k n + C_off ∧ k n ≤ k₀ + C_off := by
    filter_upwards [K_thresholds_asymptotics_eventually hc0, hk_near] with n hK hn
    exact ⟨K_all_gnp c n, le_rfl, hK.2.2.2.2.2.1, hn.1, hn.2⟩
  have hM_rng : ∀ᶠ n : ℕ in atTop, alphaPlus c n ≤ n ∧ n ≤ n := by
    filter_upwards [alphaPlus_asymptotics_eventually hc0] with n ha
    exact ⟨by omega, le_rfl⟩
  refine ⟨fun δ hδ => ?_, (main_thm_1_3_part3_below hc0 hc2 hk_near).2⟩
  filter_upwards [expectedClassCount_alphaPlus_bounds_eventually hc0 hδ hk_ex hM_rng] with n h
  have hlo : 1 - 2 / c - δ = -(2 / c - 1) - δ := by ring
  have hhi : 1 - 2 / c + δ = -(2 / c - 1) + δ := by ring
  exact ⟨by simpa [hlo] using h.1, by simpa [hhi] using h.2⟩

/-- **Theorem 1.3(3) Unified Full Two-Sided Phase-Transition Export (`c ≠ 2`):**
Combines the full two-sided exponent bounds and sharp `0` vs `+∞` dichotomy across `c* = 2`. -/
theorem main_thm_1_3_part3_full {c : ℝ} (hc0 : 0 < c) (_hc_ne : c ≠ 2)
    {C_off : ℕ} {k_all k_trunc : ℕ → ℕ}
    (hk_all : ∀ᶠ n : ℕ in atTop,
      K_all_gnp c n ≤ k_all n + C_off ∧ k_all n ≤ K_all_gnp c n + C_off)
    (hk_trunc : ∀ᶠ n : ℕ in atTop,
      K_trunc_gnp c n ≤ k_trunc n + C_off ∧ k_trunc n ≤ K_trunc_gnp c n + C_off) :
    (c < 2 →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (-(2 / c - 1) - δ)
            ≤ expectedClassCount n (k_all n) n (alphaPlus c n) (c / Real.log (n : ℝ))
          ∧ expectedClassCount n (k_all n) n (alphaPlus c n) (c / Real.log (n : ℝ))
            ≤ (n : ℝ) ^ (-(2 / c - 1) + δ))
      ∧ Tendsto (fun n : ℕ => expectedClassCount n (k_all n) n (alphaPlus c n) (c / Real.log (n : ℝ)))
          atTop (nhds 0))
    ∧ (2 < c →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (1 - 2 / c - δ)
            ≤ expectedClassCount n (k_trunc n) (alphaPlus c n) (alphaPlus c n) (c / Real.log (n : ℝ))
          ∧ expectedClassCount n (k_trunc n) (alphaPlus c n) (alphaPlus c n) (c / Real.log (n : ℝ))
            ≤ (n : ℝ) ^ (1 - 2 / c + δ))
      ∧ Tendsto (fun n : ℕ =>
          expectedClassCount n (k_trunc n) (alphaPlus c n) (alphaPlus c n) (c / Real.log (n : ℝ)))
          atTop atTop) :=
  ⟨fun hc2 => main_thm_1_3_part3_below_two_sided hc0 hc2 hk_all,
   fun hc2 => main_thm_1_3_part3_above hc2 hk_trunc⟩

/-- **Theorem 1.3(4) Exact Variance-Ratio Lower Bound (`c > 2`) and Every-`n` Divergence (`c > 4`):**
Palomar-ready export of both exact Harris–FKG variance-ratio lower bounds for all `c > 2`
together with every-`n` polynomial variance-ratio divergence `gnpVar / gnpExp^2 → ∞` for `c > 4`. -/
theorem main_thm_1_3_part4_ratio_and_gt_four_gnp {c : ℝ} (hc2 : 2 < c)
    {C_off : ℕ} {k : ℕ → ℕ}
    (hk_near : ∀ᶠ n : ℕ in atTop,
      K_trunc_gnp c n ≤ k n + C_off ∧ k n ≤ K_trunc_gnp c n + C_off) :
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      let p := c / Real.log (n : ℝ)
      let Z := fun G : SimpleGraph (Fin n) =>
        (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
      let N := expectedClassCount n (k n) (alphaPlus c n) (alphaPlus c n) p
      (1 - δ) * N ^ 2 / gnpExp n p (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
        ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2)
    ∧ (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      let p := c / Real.log (n : ℝ)
      let Z := fun G : SimpleGraph (Fin n) =>
        (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
      (n : ℝ) ^ (2 - 4 / c - δ) / gnpExp n p (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
        ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2)
    ∧ (4 < c →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
        let p := c / Real.log (n : ℝ)
        let Z := fun G : SimpleGraph (Fin n) =>
          (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
        (n : ℝ) ^ (1 - 4 / c - δ) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2)
      ∧ Tendsto (fun n : ℕ =>
          let p := c / Real.log (n : ℝ)
          let Z := fun G : SimpleGraph (Fin n) =>
            (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
          gnpVar n p Z / (gnpExp n p Z) ^ 2) atTop atTop) :=
  ⟨(main_thm_1_3_part4_ratio_gnp hc2 hk_near).1,
   (main_thm_1_3_part4_ratio_gnp hc2 hk_near).2,
   fun hc4 => main_thm_1_3_part4_gt_four_gnp hc4 hk_near⟩

/-! #### Exact Equidistribution of `alpha0Seq c` in `[0, 1)` -/

/-- Exact derivative of `alpha0OfLog c` for `L ≥ max (4 * c) 10`. -/
private lemma alpha0OfLog_hasDerivAt_ext {c L : ℝ} (hc : 0 < c) (hL : max (4 * c) 10 ≤ L) :
    let q := -Real.log (1 - c / L)
    let C₀ := Real.log (2 / c) - 1 + c / 2
    let g := L - Real.log ((2 / c) * L ^ 2) + 1 + (2 * Real.log L + C₀) / L
    let g' := 1 - 2 / L + (2 - 2 * Real.log L - C₀) / L ^ 2
    let q' := -(c / (L ^ 2 * (1 - c / L)))
    HasDerivAt (alpha0OfLog c) ((2 / q) * g' - (2 * q' / q ^ 2) * g) L := by
  intro q C₀ g g' q'
  have hL_pos : 0 < L := by linarith [le_max_right (4 * c) 10]
  have h1cL_pos : 0 < 1 - c / L := by
    have : c / L < 1 := (div_lt_one hL_pos).mpr (by linarith [le_max_left (4 * c) 10])
    linarith
  have hq_pos : 0 < q := by
    dsimp only [q]
    linarith [Real.log_neg h1cL_pos (by linarith [div_pos hc hL_pos])]
  have hd_cL : HasDerivAt (fun x => 1 - c / x) (c / L ^ 2) L := by
    have h1 : HasDerivAt (fun x => c / x) (-c / L ^ 2) L := by
      simpa [div_eq_mul_inv, neg_mul] using (hasDerivAt_inv hL_pos.ne').const_mul c
    convert (hasDerivAt_const L (1 : ℝ)).sub h1 using 1; ring
  have hd_q : HasDerivAt (fun x => -Real.log (1 - c / x)) q' L := by
    convert (hd_cL.log h1cL_pos.ne').neg using 1
    dsimp only [q']; field_simp [hL_pos.ne', h1cL_pos.ne']
  have hd_2q : HasDerivAt (fun x => 2 / (-Real.log (1 - c / x))) (-(2 * q' / q ^ 2)) L := by
    convert (hasDerivAt_const L (2 : ℝ)).div hd_q hq_pos.ne' using 1
    dsimp only [q]; ring
  have hd_logL : HasDerivAt Real.log (1 / L) L := by simpa [one_div] using Real.hasDerivAt_log hL_pos.ne'
  have hd_log_quad : HasDerivAt (fun x => Real.log ((2 / c) * x ^ 2)) (2 / L) L := by
    have hpow : HasDerivAt (fun x => (2 / c) * x ^ 2) ((2 / c) * (2 * L)) L := by
      simpa using (hasDerivAt_pow 2 L).const_mul (2 / c)
    convert hpow.log (by positivity : (2 / c) * L ^ 2 ≠ 0) using 1
    field_simp [hc.ne', hL_pos.ne']
  have hd_tail : HasDerivAt (fun x => (2 * Real.log x + C₀) / x) ((2 - 2 * Real.log L - C₀) / L ^ 2) L := by
    have hnum : HasDerivAt (fun x => 2 * Real.log x + C₀) (2 / L) L := by
      convert (hd_logL.const_mul 2).add_const C₀ using 1; ring
    have h1 : HasDerivAt (fun x => (2 * Real.log x + C₀) / x)
        ((2 / L * L - (2 * Real.log L + C₀) * 1) / L ^ 2) L :=
      hnum.div (hasDerivAt_id L) hL_pos.ne'
    convert h1 using 1; field_simp [hL_pos.ne']; ring
  have hd_g : HasDerivAt (fun x => x - Real.log ((2 / c) * x ^ 2) + 1 + (2 * Real.log x + C₀) / x) g' L :=
    (((hasDerivAt_id L).sub hd_log_quad).add_const 1).add hd_tail
  have hfn : alpha0OfLog c = fun x => (2 / (-Real.log (1 - c / x)))
      * (x - Real.log ((2 / c) * x ^ 2) + 1 + (2 * Real.log x + C₀) / x) + 1 := by
    funext x; dsimp only [alpha0OfLog, C₀]; ring
  rw [hfn]; convert (hd_2q.mul hd_g).add_const 1 using 1; ring

/-- Exact asymptotic step size of `alpha0Seq c`: for any `c > 0` and `0 < η ≤ 1 / 4`, eventually
`alpha0Seq c (n + 1) - alpha0Seq c n ∈ [(1 - η) * 4 log n / (c n), (1 + η) * 4 log n / (c n)]`. -/
theorem alpha0Seq_step_bounds_eventually {c η : ℝ} (hc : 0 < c) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    ∀ᶠ n : ℕ in atTop,
      (1 - η) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) ≤ alpha0Seq c (n + 1) - alpha0Seq c n ∧
      alpha0Seq c (n + 1) - alpha0Seq c n ≤ (1 + η) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) := by
  set C₀ := Real.log (2 / c) - 1 + c / 2
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog_big : ∀ᶠ n : ℕ in atTop,
      max (max (4 * c) 10) (max (100 * c / η) (100 * (|Real.log (2 / c)| + |C₀| + 10) / η)) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hlogL_sm : ∀ᶠ n : ℕ in atTop, Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) < η / 100 :=
    (hlog_div.comp tendsto_log_nat_atTop).eventually (Iio_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (max 100 (Nat.ceil (100 / η))), hlog_big, hlogL_sm] with n hn hLbig hll
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := le_trans (le_max_left _ _) hn; omega)
  have hL_ge : max (4 * c) 10 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hLbig
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith [le_max_right (4 * c) 10]
  have hL_lt : Real.log (n : ℝ) < Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_lt_log hn_pos (by push_cast; linarith)
  have hcont : ContinuousOn (alpha0OfLog c) (Set.Icc (Real.log (n : ℝ)) (Real.log ((n + 1 : ℕ) : ℝ))) :=
    fun x hx => (alpha0OfLog_hasDerivAt_ext hc (le_trans hL_ge hx.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (alpha0OfLog c) (Set.Ioo (Real.log (n : ℝ)) (Real.log ((n + 1 : ℕ) : ℝ))) :=
    fun x hx => (alpha0OfLog_hasDerivAt_ext hc (le_trans hL_ge hx.1.le)).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (alpha0OfLog c)
    (fun x =>
      let q := -Real.log (1 - c / x)
      let g := x - Real.log ((2 / c) * x ^ 2) + 1 + (2 * Real.log x + C₀) / x
      let g' := 1 - 2 / x + (2 - 2 * Real.log x - C₀) / x ^ 2
      let q' := -(c / (x ^ 2 * (1 - c / x)))
      (2 / q) * g' - (2 * q' / q ^ 2) * g)
    hL_lt hcont (fun x hx => alpha0OfLog_hasDerivAt_ext hc (le_trans hL_ge hx.1.le))
  set pξ := c / ξ
  set qξ := -Real.log (1 - pξ)
  set gξ := ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ
  set g'ξ := 1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2
  set q'ξ := -(c / (ξ ^ 2 * (1 - pξ)))
  have hξ_ge : Real.log (n : ℝ) ≤ ξ := hξ_mem.1.le
  have hξ_pos : 0 < ξ := lt_of_lt_of_le hL_pos hξ_ge
  have hξ_big : max (100 * c / η) (100 * (|Real.log (2 / c)| + |C₀| + 10) / η) ≤ ξ :=
    le_trans (le_trans (le_max_right _ _) hLbig) hξ_ge
  have hpξ_pos : 0 < pξ := div_pos hc hξ_pos
  have hpξ_sm : pξ ≤ η / 100 := by
    have h1 : 100 * c / η ≤ ξ := le_trans (le_max_left _ _) hξ_big
    dsimp only [pξ]; rw [div_le_iff₀ hξ_pos]
    have h2 : 100 * c ≤ ξ * η := (div_le_iff₀ hη0).mp h1
    linarith
  have h1pξ_pos : 0 < 1 - pξ := by linarith
  have hqξ_lo : pξ ≤ qξ := by dsimp only [qξ]; linarith only [log_one_sub_le (show pξ < 1 by linarith)]
  have hqξ_hi : qξ ≤ pξ * (1 + η / 50) := by
    have h1 := le_log_one_sub_quad hpξ_pos.le (by linarith : pξ ≤ 1 / 2)
    dsimp only [qξ]; nlinarith only [h1, hpξ_pos, hpξ_sm, hη1]
  have hqξ_pos : 0 < qξ := lt_of_lt_of_le hpξ_pos hqξ_lo
  -- Bound `log ξ / ξ ≤ η / 100` (since `x ↦ log x / x` decreases for `x ≥ e` and `ξ ≥ log n ≥ 10`):
  have hlogξ_div : Real.log ξ / ξ ≤ η / 100 := by
    have h1 : Real.log ξ / ξ ≤ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      have hlogL1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
        have : Real.exp 1 ≤ Real.log (n : ℝ) := by linarith [Real.exp_one_lt_d9, le_max_right (4 * c) 10]
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
      rw [div_le_div_iff₀ hξ_pos hL_pos]
      have ha : Real.log (ξ / Real.log (n : ℝ)) ≤ ξ / Real.log (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hξ_pos hL_pos)
      rw [Real.log_div hξ_pos.ne' hL_pos.ne'] at ha
      have hb := mul_le_mul_of_nonneg_left ha hL_pos.le
      have hcan : Real.log (n : ℝ) * (ξ / Real.log (n : ℝ) - 1) = ξ - Real.log (n : ℝ) := by field_simp [hL_pos.ne']
      nlinarith only [hb, hcan, hlogL1, hξ_ge, hL_pos]
    exact le_trans h1 hll.le
  have hC_div : (|Real.log (2 / c)| + |C₀| + 10) / ξ ≤ η / 100 := by
    have h1 : 100 * (|Real.log (2 / c)| + |C₀| + 10) / η ≤ ξ := le_trans (le_max_right _ _) hξ_big
    rw [div_le_iff₀ hξ_pos]; have h2 := (div_le_iff₀ hη0).mp h1; linarith
  -- Bound `|gξ / ξ - 1| ≤ η / 10` and `|g'ξ - 1| ≤ η / 10`:
  have hg_close : (1 - η / 10) * ξ ≤ gξ ∧ gξ ≤ (1 + η / 10) * ξ := by
    have hlogq : Real.log ((2 / c) * ξ ^ 2) = Real.log (2 / c) + 2 * Real.log ξ := by
      rw [Real.log_mul (by positivity) (pow_pos hξ_pos 2).ne', Real.log_pow]; push_cast; ring
    have hξ10 : 10 ≤ ξ := le_trans (le_max_right (4 * c) 10) (le_trans hL_ge hξ_ge)
    have hlogξ_nn : 0 ≤ Real.log ξ := Real.log_nonneg (by linarith)
    have hrem_abs : |-Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ| ≤ (η / 10) * ξ := by
      rw [hlogq]
      have ha : |Real.log (2 / c)| ≤ (η / 100) * ξ := by
        have := (div_le_iff₀ hξ_pos).mp hC_div; linarith [abs_nonneg C₀]
      have hb : 2 * Real.log ξ ≤ (η / 50) * ξ := by
        have := (div_le_iff₀ hξ_pos).mp hlogξ_div; linarith
      have hc1 : (1 : ℝ) ≤ (η / 100) * ξ := by
        have := (div_le_iff₀ hξ_pos).mp hC_div; linarith [abs_nonneg (Real.log (2 / c)), abs_nonneg C₀]
      have hd : |(2 * Real.log ξ + C₀) / ξ| ≤ (η / 25) * ξ := by
        rw [abs_div, abs_of_pos hξ_pos, div_le_iff₀ hξ_pos]
        have htr := abs_add_le (2 * Real.log ξ) C₀
        rw [abs_of_nonneg (show 0 ≤ 2 * Real.log ξ by linarith only [hlogξ_nn])] at htr
        have hC0 : |C₀| ≤ (η / 100) * ξ := by have := (div_le_iff₀ hξ_pos).mp hC_div; linarith [abs_nonneg (Real.log (2 / c))]
        have hξ2 : ξ ≤ ξ * ξ := by nlinarith only [hξ10]
        nlinarith only [htr, hb, hC0, hξ2, hη0]
      have htr1 := abs_add_le (-(Real.log (2 / c) + 2 * Real.log ξ) + 1) ((2 * Real.log ξ + C₀) / ξ)
      have htr2 := abs_add_le (-(Real.log (2 / c) + 2 * Real.log ξ)) 1
      have htr3 := abs_add_le (Real.log (2 / c)) (2 * Real.log ξ)
      rw [abs_neg] at htr2; rw [abs_of_pos one_pos] at htr2
      rw [abs_of_nonneg (show 0 ≤ 2 * Real.log ξ by linarith only [hlogξ_nn])] at htr3
      linarith only [htr1, htr2, htr3, ha, hb, hc1, hd, hξ_pos, hη0]
    have hrew : gξ - ξ = -Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ := by dsimp only [gξ]; ring
    rw [← hrew, abs_le] at hrem_abs; constructor <;> linarith only [hrem_abs.1, hrem_abs.2]
  have hg'_close : 1 - η / 10 ≤ g'ξ ∧ g'ξ ≤ 1 + η / 10 := by
    have hξ10 : 10 ≤ ξ := le_trans (le_max_right (4 * c) 10) (le_trans hL_ge hξ_ge)
    have hlogξ_nn : 0 ≤ Real.log ξ := Real.log_nonneg (by linarith)
    have h2ξ : 2 / ξ ≤ η / 50 := by
      have := (div_le_iff₀ hξ_pos).mp hC_div
      rw [div_le_iff₀ hξ_pos]; linarith [abs_nonneg (Real.log (2 / c)), abs_nonneg C₀]
    have htail : |(2 - 2 * Real.log ξ - C₀) / ξ ^ 2| ≤ η / 25 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hξ_pos), div_le_iff₀ (sq_pos_of_pos hξ_pos)]
      have htr1 := abs_sub (2 - 2 * Real.log ξ) C₀
      have htr2 := abs_sub (2 : ℝ) (2 * Real.log ξ)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (show 0 ≤ 2 * Real.log ξ by linarith only [hlogξ_nn])] at htr2
      have h1 := (div_le_iff₀ hξ_pos).mp hC_div
      have h2 := (div_le_iff₀ hξ_pos).mp hlogξ_div
      have hξ2 : ξ ≤ ξ ^ 2 := by nlinarith only [hξ10]
      nlinarith only [htr1, htr2, h1, h2, hξ2, hη0, abs_nonneg (Real.log (2 / c)), abs_nonneg C₀]
    have hrew : g'ξ - 1 = -2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2 := by dsimp only [g'ξ]; ring
    have htr := abs_add_le (-2 / ξ) ((2 - 2 * Real.log ξ - C₀) / ξ ^ 2)
    rw [← hrew] at htr; rw [show -2 / ξ = -(2 / ξ) by ring, abs_neg, abs_of_pos (show 0 < 2 / ξ by positivity)] at htr
    have hab := abs_le.mp (le_trans htr
      (show 2 / ξ + |(2 - 2 * Real.log ξ - C₀) / ξ ^ 2| ≤ η / 10 by linarith only [h2ξ, htail, hη0]))
    constructor <;> linarith only [hab.1, hab.2, hη0]
  -- Bound derivative `(2/qξ)*g'ξ - (2*q'ξ/qξ^2)*gξ ∈ [(1 - η/2)*(4/c)*ξ, (1 + η/2)*(4/c)*ξ]`:
  have hderiv_bounds : (1 - η / 2) * ((4 / c) * ξ) ≤ (2 / qξ) * g'ξ - (2 * q'ξ / qξ ^ 2) * gξ ∧
      (2 / qξ) * g'ξ - (2 * q'ξ / qξ ^ 2) * gξ ≤ (1 + η / 2) * ((4 / c) * ξ) := by
    have h2q_lo : (1 - η / 50) * ((2 / c) * ξ) ≤ 2 / qξ := by
      have h1 : 2 / (pξ * (1 + η / 50)) ≤ 2 / qξ := div_le_div_of_nonneg_left (by norm_num) hqξ_pos hqξ_hi
      have h2 : 2 / (pξ * (1 + η / 50)) = (1 / (1 + η / 50)) * ((2 / c) * ξ) := by
        dsimp only [pξ]; field_simp [hc.ne', hξ_pos.ne', (show 1 + η / 50 ≠ 0 by positivity)]
      have h3 : 1 - η / 50 ≤ 1 / (1 + η / 50) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith only [sq_nonneg η]
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (2 / c) * ξ by positivity)
      linarith only [h1, h2, h4]
    have h2q_hi : 2 / qξ ≤ (2 / c) * ξ := by
      have h1 : 2 / qξ ≤ 2 / pξ := div_le_div_of_nonneg_left (by norm_num) hpξ_pos hqξ_lo
      have h2 : 2 / pξ = (2 / c) * ξ := by dsimp only [pξ]; field_simp [hc.ne', hξ_pos.ne']
      linarith only [h1, h2]
    have hneg_q' : -(2 * q'ξ / qξ ^ 2) = 2 * c / (ξ ^ 2 * (1 - pξ) * qξ ^ 2) := by
      dsimp only [q'ξ]; field_simp [hξ_pos.ne', h1pξ_pos.ne', hqξ_pos.ne']
    have h2q'_lo : (1 - η / 20) * (2 / c) ≤ -(2 * q'ξ / qξ ^ 2) := by
      rw [hneg_q']
      have hden : ξ ^ 2 * (1 - pξ) * qξ ^ 2 ≤ c ^ 2 * (1 + η / 50) ^ 2 := by
        have hq2 : qξ ^ 2 ≤ (pξ * (1 + η / 50)) ^ 2 := pow_le_pow_left₀ hqξ_pos.le hqξ_hi 2
        have h1 : ξ ^ 2 * (1 - pξ) ≤ ξ ^ 2 := by nlinarith only [sq_nonneg ξ, hpξ_pos]
        have h2 := mul_le_mul h1 hq2 (sq_nonneg qξ) (sq_nonneg ξ)
        have hrw : ξ ^ 2 * (pξ * (1 + η / 50)) ^ 2 = c ^ 2 * (1 + η / 50) ^ 2 := by
          dsimp only [pξ]; field_simp [hξ_pos.ne']
        linarith only [h2, hrw]
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * c)
        (by positivity : 0 < ξ ^ 2 * (1 - pξ) * qξ ^ 2) hden
      have hrw : 2 * c / (c ^ 2 * (1 + η / 50) ^ 2) = (1 / (1 + η / 50) ^ 2) * (2 / c) := by
        field_simp [hc.ne', (show 1 + η / 50 ≠ 0 by positivity)]
      have h2 : 1 - η / 20 ≤ 1 / (1 + η / 50) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : η ^ 2 ≤ η / 4 := by nlinarith only [hη0, hη1]
        have hcb : η ^ 3 ≤ η / 16 := by nlinarith only [hsq, hη0, hη1]
        nlinarith only [hη0, hη1, hsq, hcb]
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 / c by positivity)
      linarith only [h1, hrw, h3]
    have h2q'_hi : -(2 * q'ξ / qξ ^ 2) ≤ (1 + η / 50) * (2 / c) := by
      rw [hneg_q']
      have hden : c ^ 2 * (1 - η / 100) ≤ ξ ^ 2 * (1 - pξ) * qξ ^ 2 := by
        have hq2 : pξ ^ 2 ≤ qξ ^ 2 := pow_le_pow_left₀ hpξ_pos.le hqξ_lo 2
        have h1 : 1 - η / 100 ≤ 1 - pξ := by linarith only [hpξ_sm]
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg ξ)) hq2 (sq_nonneg pξ) (by positivity)
        have hrw : ξ ^ 2 * (1 - η / 100) * pξ ^ 2 = c ^ 2 * (1 - η / 100) := by
          dsimp only [pξ]; field_simp [hξ_pos.ne']
        linarith only [h2, hrw]
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * c)
        (mul_pos (sq_pos_of_pos hc) (by linarith only [hη1] : 0 < 1 - η / 100)) hden
      have hrw : 2 * c / (c ^ 2 * (1 - η / 100)) = (1 / (1 - η / 100)) * (2 / c) := by
        field_simp [hc.ne', (show 1 - η / 100 ≠ 0 by linarith only [hη1])]
      have h2 : 1 / (1 - η / 100) ≤ 1 + η / 50 := by
        rw [div_le_iff₀ (by linarith only [hη1])]; nlinarith only [hη0, hη1]
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 / c by positivity)
      linarith only [h1, hrw, h3]
    have hterm1_lo := mul_le_mul h2q_lo hg'_close.1 (by linarith only [hη1]) (by positivity)
    have hterm1_hi := mul_le_mul h2q_hi hg'_close.2 (by linarith only [hg'_close.1, hη1]) (by positivity)
    have hg_nn : 0 ≤ gξ := le_trans (mul_nonneg (by linarith only [hη1]) hξ_pos.le) hg_close.1
    have hterm2_lo := mul_le_mul h2q'_lo hg_close.1
      (mul_nonneg (by linarith only [hη1]) hξ_pos.le)
      (le_trans (mul_nonneg (by linarith only [hη1]) (by positivity)) h2q'_lo)
    have hterm2_hi := mul_le_mul h2q'_hi hg_close.2 hg_nn (by positivity)
    have hrew : (2 / qξ) * g'ξ - (2 * q'ξ / qξ ^ 2) * gξ = (2 / qξ) * g'ξ + (-(2 * q'ξ / qξ ^ 2)) * gξ := by ring
    rw [hrew]
    constructor
    · have hcoef : 2 * (1 - η / 2) ≤ (1 - η / 50) * (1 - η / 10) + (1 - η / 20) * (1 - η / 10) := by
        nlinarith only [hη0, hη1]
      have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (2 / c) * ξ by positivity)
      linarith only [hm, hterm1_lo, hterm2_lo,
        show 2 * (1 - η / 2) * ((2 / c) * ξ) = (1 - η / 2) * ((4 / c) * ξ) by ring,
        show ((1 - η / 50) * (1 - η / 10) + (1 - η / 20) * (1 - η / 10)) * ((2 / c) * ξ)
          = (1 - η / 50) * ((2 / c) * ξ) * (1 - η / 10) + (1 - η / 20) * (2 / c) * ((1 - η / 10) * ξ) by ring]
    · have hcoef : (1 + η / 10) + (1 + η / 50) * (1 + η / 10) ≤ 2 * (1 + η / 2) := by
        nlinarith only [hη0, hη1]
      have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (2 / c) * ξ by positivity)
      linarith only [hm, hterm1_hi, hterm2_hi,
        show 2 * (1 + η / 2) * ((2 / c) * ξ) = (1 + η / 2) * ((4 / c) * ξ) by ring,
        show ((1 + η / 10) + (1 + η / 50) * (1 + η / 10)) * ((2 / c) * ξ)
          = (2 / c) * ξ * (1 + η / 10) + (1 + η / 50) * (2 / c) * ((1 + η / 10) * ξ) by ring]
  -- Combine `alpha0Seq c (n+1) - alpha0Seq c n = deriv(ξ) * (log(n+1) - log n)` with bounds on `ξ` and `log(n+1) - log n`:
  have hstep_eq : alpha0Seq c (n + 1) - alpha0Seq c n
      = ((2 / qξ) * g'ξ - (2 * q'ξ / qξ ^ 2) * gξ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
    have hne : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≠ 0 := (sub_pos.mpr hL_lt).ne'
    dsimp only [alpha0Seq]; exact ((eq_div_iff hne).mp hξ_eq).symm
  have hdL_bounds : 1 / ((n : ℝ) + 1) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ∧
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos (show 0 < ((n + 1 : ℕ) : ℝ) by positivity))
      rw [Real.log_div hn_pos.ne' (by positivity)] at h1
      have h2 : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; field_simp; ring
      linarith only [h1, h2]
    · rw [← Real.log_div (by positivity) hn_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos (show 0 < ((n + 1 : ℕ) : ℝ) by positivity) hn_pos)
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp [hn_pos.ne']; ring
      linarith only [h1, h2]
  have hn_big : 100 / η ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have h1n_sm : 1 / (n : ℝ) ≤ η / 100 := by
    rw [div_le_iff₀ hn_pos]; have := (div_le_iff₀ hη0).mp hn_big; linarith
  have hξ_hi : ξ ≤ (1 + η / 100) * Real.log (n : ℝ) := by
    have h1 : ξ ≤ Real.log (n : ℝ) + 1 / (n : ℝ) := by linarith only [hξ_mem.2, hdL_bounds.2]
    have hL1 : 1 ≤ Real.log (n : ℝ) := by linarith [le_max_right (4 * c) 10]
    have h1n_L : 1 / (n : ℝ) ≤ (η / 100) * Real.log (n : ℝ) := by nlinarith only [h1n_sm, hL1, hη0]
    linarith only [h1, h1n_L]
  have hdl_lo : (1 - η / 100) / (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
    refine le_trans ?_ hdL_bounds.1
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    have h2 : 100 ≤ (n : ℝ) * η := (div_le_iff₀ hη0).mp hn_big
    nlinarith only [h2, hη0, hη1, hn_pos]
  rw [hstep_eq]
  have hmain_pos : 0 < 4 * Real.log (n : ℝ) / (c * (n : ℝ)) := by positivity
  constructor
  · have h1 := mul_le_mul (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ_ge (by positivity)) (by linarith only [hη1])) hderiv_bounds.1)
      hdl_lo (div_nonneg (by linarith only [hη1]) hn_pos.le)
      (le_trans (mul_nonneg (by linarith only [hη1]) (by positivity)) hderiv_bounds.1)
    have hrw : (1 - η / 2) * ((4 / c) * Real.log (n : ℝ)) * ((1 - η / 100) / (n : ℝ))
        = (1 - η / 2) * (1 - η / 100) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) := by field_simp [hc.ne', hn_pos.ne']
    rw [hrw] at h1
    have hcoef : 1 - η ≤ (1 - η / 2) * (1 - η / 100) := by nlinarith only [hη0, hη1]
    exact le_trans (mul_le_mul_of_nonneg_right hcoef hmain_pos.le) h1
  · have h1 := mul_le_mul (le_trans hderiv_bounds.2 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ_hi (by positivity)) (by positivity)))
      hdL_bounds.2 (by linarith only [hdL_bounds.1, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) (by positivity)
    have hrw : (1 + η / 2) * ((4 / c) * ((1 + η / 100) * Real.log (n : ℝ))) * (1 / (n : ℝ))
        = (1 + η / 2) * (1 + η / 100) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) := by field_simp [hc.ne', hn_pos.ne']
    rw [hrw] at h1
    have hcoef : (1 + η / 2) * (1 + η / 100) ≤ 1 + η := by nlinarith only [hη0, hη1]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcoef hmain_pos.le)

/-- Monotone step-counting block lower bound for fractional parts `Int.fract (a n) ∈ [u, v]`. -/
private lemma monotone_step_fract_block_count_ext {a : ℕ → ℝ} {L R : ℕ} {d_min d_max u v : ℝ}
    (hLR : L ≤ R) (hd_pos : 0 < d_min) (hd_le : d_min ≤ d_max)
    (hu0 : 0 ≤ u) (_huv : u ≤ v) (hv1 : v < 1) (hd_vu : d_max ≤ v - u)
    (hstep : ∀ n, L ≤ n → n < R → d_min ≤ a (n + 1) - a n ∧ a (n + 1) - a n ≤ d_max) :
    (a R - a L - 2) * ((v - u) / d_max - 1)
      ≤ (((Finset.Ico L R).filter (fun n => u ≤ Int.fract (a n) ∧ Int.fract (a n) ≤ v)).card : ℝ) := by
  have hdmax_pos : 0 < d_max := lt_of_lt_of_le hd_pos hd_le
  have hfac_nn : 0 ≤ (v - u) / d_max - 1 := by linarith [(one_le_div hdmax_pos).mpr hd_vu]
  have ha_mono : ∀ i j, L ≤ i → i ≤ j → j ≤ R → a i ≤ a j := by
    intro i j hi hij hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega) (by omega); have h2 := (hstep (i + d) (by omega) (by omega)).1
      rw [show i + (d + 1) = (i + d) + 1 by omega]; linarith
  have ha_lip : ∀ i j, L ≤ i → i ≤ j → j ≤ R → a j - a i ≤ ((j - i : ℕ) : ℝ) * d_max := by
    intro i j hi hij hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega) (by omega); have h2 := (hstep (i + d) (by omega) (by omega)).2
      rw [show i + (d + 1) - i = d + 1 by omega]; rw [show i + d - i = d by omega] at h1
      rw [show i + (d + 1) = (i + d) + 1 by omega]; push_cast; linarith
  set m_lo : ℤ := ⌈a L⌉; set m_hi : ℤ := ⌊a R⌋
  by_cases hcross : m_lo < m_hi
  · set K_int : ℕ := Int.toNat (m_hi - m_lo)
    have hK_ge : a R - a L - 2 ≤ (K_int : ℝ) := by
      have hK_eq : (K_int : ℝ) = ((m_hi - m_lo : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hK_eq, Int.cast_sub]; linarith [Int.ceil_lt_add_one (a L), Int.sub_one_lt_floor (a R)]
    set B : ℕ → Finset ℕ := fun j =>
      (Finset.Ico L R).filter (fun n => ((m_lo + (j : ℤ) : ℤ) : ℝ) + u ≤ a n ∧ a n ≤ ((m_lo + (j : ℤ) : ℤ) : ℝ) + v)
    have hB_sub : ∀ j ∈ Finset.range K_int,
        B j ⊆ (Finset.Ico L R).filter (fun n => u ≤ Int.fract (a n) ∧ Int.fract (a n) ≤ v) := by
      intro j _ n hn; rcases Finset.mem_filter.mp hn with ⟨hIco, hlo, hhi⟩
      refine Finset.mem_filter.mpr ⟨hIco, ?_⟩
      have hfl : ⌊a n⌋ = m_lo + (j : ℤ) := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      unfold Int.fract; rw [hfl]; constructor <;> linarith
    have hB_disj : Set.PairwiseDisjoint (Finset.range K_int : Set ℕ) B := by
      intro j₁ _ j₂ _ hne; refine Finset.disjoint_left.mpr fun n h1 h2 => hne ?_
      rcases Finset.mem_filter.mp h1 with ⟨_, hlo1, hhi1⟩
      rcases Finset.mem_filter.mp h2 with ⟨_, hlo2, hhi2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((m_lo + (j₁ : ℤ) : ℤ) : ℝ) + 1 ≤ ((m_lo + (j₂ : ℤ) : ℤ) : ℝ) := by exact_mod_cast (show m_lo + (j₁ : ℤ) + 1 ≤ m_lo + (j₂ : ℤ) by omega)
        linarith
      · have : ((m_lo + (j₂ : ℤ) : ℤ) : ℝ) + 1 ≤ ((m_lo + (j₁ : ℤ) : ℤ) : ℝ) := by exact_mod_cast (show m_lo + (j₂ : ℤ) + 1 ≤ m_lo + (j₁ : ℤ) by omega)
        linarith
    have hB_card : ∀ j ∈ Finset.range K_int, (v - u) / d_max - 1 ≤ ((B j).card : ℝ) := by
      intro j hj; have hj_lt : j < K_int := Finset.mem_range.mp hj
      set m : ℤ := m_lo + (j : ℤ)
      have haL_le : a L ≤ (m : ℝ) + u := by
        have : (m_lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show m_lo ≤ m by omega)
        linarith [Int.le_ceil (a L)]
      have haR_ge : (m : ℝ) + v < a R := by
        have : (m : ℝ) + 1 ≤ (m_hi : ℝ) := by exact_mod_cast (show m + 1 ≤ m_hi by dsimp only [m, K_int] at *; omega)
        linarith [Int.floor_le (a R)]
      have hex1 : ∃ d : ℕ, L + d ≤ R ∧ (m : ℝ) + u ≤ a (L + d) := ⟨R - L, by omega, by rw [Nat.add_sub_cancel' hLR]; linarith⟩
      have hex2 : ∃ d : ℕ, L + d ≤ R ∧ (m : ℝ) + v < a (L + d) := ⟨R - L, by omega, by rw [Nat.add_sub_cancel' hLR]; exact haR_ge⟩
      set d₁ := Nat.find hex1; set d₂ := Nat.find hex2
      have hd₁_spec := Nat.find_spec hex1; have hd₂_spec := Nat.find_spec hex2
      have hd₁_le_d₂ : d₁ ≤ d₂ := Nat.find_min' hex1 ⟨hd₂_spec.1, by linarith [hd₂_spec.2]⟩
      have hIco_sub : Finset.Ico (L + d₁) (L + d₂) ⊆ B j := by
        intro n hn; rcases Finset.mem_Ico.mp hn with ⟨hn1, hn2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          le_trans hd₁_spec.2 (ha_mono (L + d₁) n (by omega) hn1 (by omega)), ?_⟩
        by_contra hgt; push Not at hgt
        exact Nat.find_min hex2 (show n - L < d₂ by omega) ⟨by omega, by rwa [Nat.add_sub_cancel' (by omega : L ≤ n)]⟩
      have ha1_le : a (L + d₁) ≤ (m : ℝ) + u + d_max := by
        by_cases h0 : d₁ = 0
        · rw [h0, Nat.add_zero]; linarith
        · have hlt : a (L + (d₁ - 1)) < (m : ℝ) + u := by
            by_contra hge; push Not at hge; exact Nat.find_min hex1 (show d₁ - 1 < d₁ by omega) ⟨by omega, hge⟩
          have hst := (hstep (L + (d₁ - 1)) (by omega) (by omega)).2
          rw [show L + (d₁ - 1) + 1 = L + d₁ by omega] at hst; linarith
      have hlip := ha_lip (L + d₁) (L + d₂) (by omega) (by omega) hd₂_spec.1
      rw [show L + d₂ - (L + d₁) = d₂ - d₁ by omega] at hlip
      have hd21_ge : (v - u) / d_max - 1 ≤ ((d₂ - d₁ : ℕ) : ℝ) := by
        rw [show (v - u) / d_max - 1 = (v - u - d_max) / d_max by field_simp [hdmax_pos.ne'], div_le_iff₀ hdmax_pos]
        linarith [hd₂_spec.2, ha1_le, hlip]
      have hcard_ge : d₂ - d₁ ≤ (B j).card := by
        have h1 := Finset.card_le_card hIco_sub; rw [Nat.card_Ico] at h1; omega
      exact le_trans hd21_ge (by exact_mod_cast hcard_ge)
    have hcard_tot : (∑ j ∈ Finset.range K_int, ((B j).card : ℝ))
        ≤ (((Finset.Ico L R).filter (fun n => u ≤ Int.fract (a n) ∧ Int.fract (a n) ≤ v)).card : ℝ) := by
      have hnat : ∑ j ∈ Finset.range K_int, (B j).card
          ≤ ((Finset.Ico L R).filter (fun n => u ≤ Int.fract (a n) ∧ Int.fract (a n) ≤ v)).card := by
        rw [← Finset.card_biUnion hB_disj]; exact Finset.card_le_card (Finset.biUnion_subset.mpr hB_sub)
      exact_mod_cast hnat
    have hsum_ge : (K_int : ℝ) * ((v - u) / d_max - 1) ≤ ∑ j ∈ Finset.range K_int, ((B j).card : ℝ) := by
      calc (K_int : ℝ) * ((v - u) / d_max - 1) = ∑ _j ∈ Finset.range K_int, ((v - u) / d_max - 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range K_int, ((B j).card : ℝ) := Finset.sum_le_sum hB_card
    linarith [mul_le_mul_of_nonneg_right hK_ge hfac_nn, hsum_ge, hcard_tot]
  · push Not at hcross
    have hle2 : a R - a L - 2 ≤ 0 := by
      have : (m_hi : ℝ) ≤ (m_lo : ℝ) := by exact_mod_cast hcross
      linarith [Int.ceil_lt_add_one (a L), Int.sub_one_lt_floor (a R)]
    linarith [mul_nonpos_of_nonpos_of_nonneg hle2 hfac_nn,
      Nat.cast_nonneg (α := ℝ) (((Finset.Ico L R).filter (fun n => u ≤ Int.fract (a n) ∧ Int.fract (a n) ≤ v)).card)]

/-- Natural density lower bound for `Int.fract (alpha0Seq c n) ∈ [u, v]` (`0 ≤ u < v < 1`). -/
theorem alpha0Seq_fract_density_lower_pub {c u v η : ℝ}
    (hc : 0 < c) (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v < 1) (hη0 : 0 < η) :
    ∀ᶠ N₀ : ℕ in atTop,
      v - u - η ≤ (((Finset.Icc 1 N₀).filter (fun n =>
        u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card : ℝ) / (N₀ : ℝ) := by
  set γ : ℝ := min (1 / 16 : ℝ) (min (η / 32) ((v - u) / 16))
  have hγ0 : 0 < γ := lt_min (by norm_num) (lt_min (by positivity) (by linarith))
  have hγ_16 : γ ≤ 1 / 16 := min_le_left _ _
  have hγ_η : 32 * γ ≤ η := by
    have := le_trans (min_le_right (1 / 16 : ℝ) _) (min_le_left (η / 32) ((v - u) / 16)); linarith
  have hγ_vu : 16 * γ ≤ v - u := by
    have := le_trans (min_le_right (1 / 16 : ℝ) _) (min_le_right (η / 32) ((v - u) / 16)); linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (alpha0Seq_step_bounds_eventually hc hγ0 (by linarith))
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hL0_top : Tendsto (fun N₀ : ℕ => γ * (N₀ : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hγ0 tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max (⌈(max (N₁ : ℝ) 10000) / γ⌉₊ + 1) (⌈1000 / γ ^ 2⌉₊ + 1)),
    (Real.tendsto_log_atTop.comp hL0_top).eventually_ge_atTop (max 100 (100 * c / γ ^ 3)),
    (hlog_div.comp hL0_top).eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < c * γ * (v - u) / 16))]
    with N₀ hN₀_ge hlogL0 hld
  dsimp only [Function.comp_apply] at hlogL0 hld
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by have := le_trans (le_max_left _ _) hN₀_ge; omega)
  set L₀ : ℕ := ⌈γ * (N₀ : ℝ)⌉₊
  set W : ℕ := ⌊γ ^ 2 * (N₀ : ℝ)⌋₊
  have hL₀_ge_γN : γ * (N₀ : ℝ) ≤ (L₀ : ℝ) := Nat.le_ceil _
  have hL₀_ge_N1 : N₁ ≤ L₀ := by
    have h1 : (max (N₁ : ℝ) 10000) / γ ≤ (N₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈(max (N₁ : ℝ) 10000) / γ⌉₊ ≤ N₀ by have := le_trans (le_max_left _ _) hN₀_ge; omega))
    have h2 : max (N₁ : ℝ) 10000 ≤ γ * (N₀ : ℝ) := by linarith [(div_le_iff₀ hγ0).mp h1]
    exact_mod_cast le_trans (le_trans (le_max_left (N₁ : ℝ) 10000) h2) hL₀_ge_γN
  have hL₀_ge10000 : 10000 ≤ L₀ := by
    have h1 : (max (N₁ : ℝ) 10000) / γ ≤ (N₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈(max (N₁ : ℝ) 10000) / γ⌉₊ ≤ N₀ by have := le_trans (le_max_left _ _) hN₀_ge; omega))
    have h2 : max (N₁ : ℝ) 10000 ≤ γ * (N₀ : ℝ) := by linarith [(div_le_iff₀ hγ0).mp h1]
    exact_mod_cast le_trans (le_trans (le_max_right (N₁ : ℝ) 10000) h2) hL₀_ge_γN
  have hW_ge500 : 500 ≤ W := by
    have h1 : 1000 / γ ^ 2 ≤ (N₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈1000 / γ ^ 2⌉₊ ≤ N₀ by have := le_trans (le_max_right _ _) hN₀_ge; omega))
    have h2 : 1000 ≤ γ ^ 2 * (N₀ : ℝ) := by linarith [(div_le_iff₀ (pow_pos hγ0 2)).mp h1]
    exact_mod_cast (show (500 : ℝ) ≤ (W : ℝ) by linarith [Nat.lt_floor_add_one (γ ^ 2 * (N₀ : ℝ))])
  have hW_le_γL0 : (W : ℝ) ≤ γ * (L₀ : ℝ) := by
    have h1 : (W : ℝ) ≤ γ ^ 2 * (N₀ : ℝ) := Nat.floor_le (by positivity)
    nlinarith only [h1, hL₀_ge_γN, hγ0]
  have hL₀_le_N0 : L₀ ≤ N₀ := by
    have h1 : (L₀ : ℝ) < γ * (N₀ : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1000 : ℝ) ≤ (N₀ : ℝ) := by
      have h1' : 1000 / γ ^ 2 ≤ (N₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈1000 / γ ^ 2⌉₊ ≤ N₀ by have := le_trans (le_max_right _ _) hN₀_ge; omega))
      have h2' : (1 : ℝ) ≤ 1 / γ ^ 2 := (one_le_div (pow_pos hγ0 2)).mpr (by nlinarith only [hγ_16, hγ0])
      nlinarith only [h1', h2', show (1000 : ℝ) / γ ^ 2 = 1000 * (1 / γ ^ 2) by ring]
    exact_mod_cast (show (L₀ : ℝ) ≤ (N₀ : ℝ) by nlinarith only [h1, h2, hγ_16])
  set K_blk : ℕ := (N₀ - L₀) / W
  have hblk_hit : ∀ j ∈ Finset.range K_blk,
      (v - u - 16 * γ) * (W : ℝ)
        ≤ (((Finset.Ico (L₀ + j * W) (L₀ + j * W + W)).filter
            (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card : ℝ) := by
    intro j hj; have hj_lt : j < K_blk := Finset.mem_range.mp hj
    set M := L₀ + j * W
    have hM_ge_L0 : L₀ ≤ M := Nat.le_add_right _ _
    have hM_ge_N1 : N₁ ≤ M := le_trans hL₀_ge_N1 hM_ge_L0
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hW_le_γM : (W : ℝ) ≤ γ * (M : ℝ) := le_trans hW_le_γL0 (mul_le_mul_of_nonneg_left (by exact_mod_cast hM_ge_L0) hγ0.le)
    have hlogM_ge : max 100 (100 * c / γ ^ 3) ≤ Real.log (M : ℝ) :=
      le_trans hlogL0 (Real.log_le_log (by positivity) (le_trans hL₀_ge_γN (by exact_mod_cast hM_ge_L0)))
    have hlogM_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hlogM_ge)
    set d_min : ℝ := (1 - γ) * (4 * Real.log (M : ℝ) / (c * ((M + W : ℕ) : ℝ)))
    set d_max : ℝ := (1 + γ) * (4 * Real.log ((M + W : ℕ) : ℝ) / (c * (M : ℝ)))
    have hd_min_pos : 0 < d_min := mul_pos (by linarith only [hγ_16]) (by positivity)
    have hd_le : d_min ≤ d_max := by
      dsimp only [d_min, d_max]; refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
      have hleR : (M : ℝ) ≤ ((M + W : ℕ) : ℝ) := by exact_mod_cast (show M ≤ M + W by omega)
      exact div_le_div₀ (by positivity) (by linarith [Real.log_le_log hM_pos hleR]) (by positivity) (mul_le_mul_of_nonneg_left hleR hc.le)
    have hstep_blk : ∀ n, M ≤ n → n < M + W →
        d_min ≤ alpha0Seq c (n + 1) - alpha0Seq c n ∧ alpha0Seq c (n + 1) - alpha0Seq c n ≤ d_max := by
      intro n hn1 hn2; have hsn := hN₁ n (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hMnR : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hnMWR : (n : ℝ) ≤ ((M + W : ℕ) : ℝ) := by exact_mod_cast hn2.le
      exact ⟨le_trans (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (by linarith [Real.log_le_log hM_pos hMnR]) (by positivity) (mul_le_mul_of_nonneg_left hnMWR hc.le)) (by linarith)) hsn.1,
        le_trans hsn.2 (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (by linarith [Real.log_le_log hn_pos hnMWR]) (by positivity) (mul_le_mul_of_nonneg_left hMnR hc.le)) (by positivity))⟩
    have hlogMW_le : Real.log ((M + W : ℕ) : ℝ) ≤ (1 + γ) * Real.log (M : ℝ) := by
      have h1 : ((M + W : ℕ) : ℝ) ≤ (1 + γ) * (M : ℝ) := by push_cast; linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by positivity) hM_pos.ne'] at h2
      have h3 : Real.log (1 + γ) ≤ γ := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + γ by positivity)]
      have h4 : 1 ≤ Real.log (M : ℝ) := by linarith [le_max_left 100 (100 * c / γ ^ 3), hlogM_ge]
      nlinarith only [h2, h3, h4, hγ0]
    have hd_max_sm : d_max ≤ γ * (v - u) := by
      have hlog_dec : Real.log (M : ℝ) / (M : ℝ) ≤ Real.log (γ * (N₀ : ℝ)) / (γ * (N₀ : ℝ)) := by
        set x := γ * (N₀ : ℝ); have hx_pos : 0 < x := by positivity
        have hx_le : x ≤ (M : ℝ) := le_trans hL₀_ge_γN (by exact_mod_cast hM_ge_L0)
        have hlogx1 : 1 ≤ Real.log x := by linarith [le_max_left 100 (100 * c / γ ^ 3), hlogL0]
        rw [div_le_div_iff₀ hM_pos hx_pos]
        have h1 : Real.log ((M : ℝ) / x) ≤ (M : ℝ) / x - 1 := Real.log_le_sub_one_of_pos (div_pos hM_pos hx_pos)
        rw [Real.log_div hM_pos.ne' hx_pos.ne'] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hx_pos.le
        have hcan : x * ((M : ℝ) / x - 1) = (M : ℝ) - x := by field_simp [hx_pos.ne']
        nlinarith only [h2, hcan, hlogx1, hx_le, hx_pos]
      have hld_lt : Real.log (γ * (N₀ : ℝ)) / (γ * (N₀ : ℝ)) < c * γ * (v - u) / 16 := by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by linarith [le_max_left 100 (100 * c / γ ^ 3), hlogL0]) (by positivity))] at hld
      dsimp only [d_max]
      have h1 : 4 * Real.log ((M + W : ℕ) : ℝ) / (c * (M : ℝ)) ≤ (4 * (1 + γ) / c) * (Real.log (M : ℝ) / (M : ℝ)) := by
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogMW_le (by norm_num : (0 : ℝ) ≤ 4)) (by positivity : 0 ≤ c * (M : ℝ))
        linarith [show 4 * ((1 + γ) * Real.log (M : ℝ)) / (c * (M : ℝ)) = (4 * (1 + γ) / c) * (Real.log (M : ℝ) / (M : ℝ)) by ring]
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans hlog_dec hld_lt.le) (by positivity : 0 ≤ 4 * (1 + γ) / c)) (by positivity : 0 ≤ 1 + γ)
      have hcan : (1 + γ) * ((4 * (1 + γ) / c) * (c * γ * (v - u) / 16)) = ((1 + γ) ^ 2 / 4) * (γ * (v - u)) := by field_simp [hc.ne']; ring
      have hsq1 : (1 + γ) ^ 2 / 4 ≤ 1 := by nlinarith only [hγ_16, hγ0]
      nlinarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + γ), h2, hcan, mul_le_mul_of_nonneg_right hsq1 (by positivity : 0 ≤ γ * (v - u))]
    have hcnt := monotone_step_fract_block_count_ext (a := alpha0Seq c) (L := M) (R := M + W)
      (by omega) hd_min_pos hd_le hu0 huv.le hv1 (by nlinarith only [hd_max_sm, hγ_16, huv]) hstep_blk
    have hspan_ge : (W : ℝ) * d_min ≤ alpha0Seq c (M + W) - alpha0Seq c M := by
      have hind : ∀ r : ℕ, r ≤ W → (r : ℝ) * d_min ≤ alpha0Seq c (M + r) - alpha0Seq c M := by
        intro r; induction r with
        | zero => intro _; simp
        | succ r ih => intro hr; have h1 := ih (by omega); have h2 := (hstep_blk (M + r) (by omega) (by omega)).1; rw [show M + (r + 1) = (M + r) + 1 by omega]; push_cast; linarith
      exact hind W le_rfl
    have hdmax_pos : 0 < d_max := lt_of_lt_of_le hd_min_pos hd_le
    have hratio_d : 1 - 6 * γ ≤ d_min / d_max := by
      rw [le_div_iff₀ hdmax_pos]; dsimp only [d_min, d_max]
      have hMW_le : ((M + W : ℕ) : ℝ) ≤ (1 + γ) * (M : ℝ) := by push_cast; linarith
      have h1 : (1 + γ) * (4 * Real.log ((M + W : ℕ) : ℝ) / (c * (M : ℝ))) ≤ (1 + γ) ^ 2 * (4 * Real.log (M : ℝ) / (c * (M : ℝ))) := by
        have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogMW_le (by norm_num : (0 : ℝ) ≤ 4)) (by positivity : 0 ≤ c * (M : ℝ))
        have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + γ)
        linarith [show (1 + γ) * (4 * ((1 + γ) * Real.log (M : ℝ)) / (c * (M : ℝ))) = (1 + γ) ^ 2 * (4 * Real.log (M : ℝ) / (c * (M : ℝ))) by ring]
      have h2 : (1 - γ) / (1 + γ) * (4 * Real.log (M : ℝ) / (c * (M : ℝ))) ≤ (1 - γ) * (4 * Real.log (M : ℝ) / (c * ((M + W : ℕ) : ℝ))) := by
        have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * Real.log (M : ℝ)) (by positivity : 0 < c * ((M + W : ℕ) : ℝ)) (mul_le_mul_of_nonneg_left hMW_le hc.le)
        have hm := mul_le_mul_of_nonneg_left h (by linarith only [hγ_16] : 0 ≤ 1 - γ)
        have hrw : (1 - γ) * (4 * Real.log (M : ℝ) / (c * ((1 + γ) * (M : ℝ)))) = (1 - γ) / (1 + γ) * (4 * Real.log (M : ℝ) / (c * (M : ℝ))) := by
          field_simp [hc.ne', hM_pos.ne', (show 0 < 1 + γ by positivity).ne']
        linarith only [hm, hrw]
      have h3 : (1 - 6 * γ) * (1 + γ) ^ 2 ≤ (1 - γ) / (1 + γ) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : (1 + γ) ^ 2 ≤ 1 + 3 * γ := by nlinarith only [hγ0, hγ_16]
        have hcb : (1 + γ) ^ 2 * (1 + γ) ≤ 1 + 5 * γ := by nlinarith only [hsq, hγ0, hγ_16]
        have hm := mul_le_mul_of_nonneg_left hcb (by linarith only [hγ_16] : 0 ≤ 1 - 6 * γ)
        nlinarith only [hm, hγ0, hγ_16]
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 4 * Real.log (M : ℝ) / (c * (M : ℝ)) by positivity)
      have h5 := mul_le_mul_of_nonneg_left h1 (by linarith only [hγ_16] : 0 ≤ 1 - 6 * γ)
      linarith only [h2, h4, h5, show (1 - 6 * γ) * ((1 + γ) ^ 2 * (4 * Real.log (M : ℝ) / (c * (M : ℝ)))) = (1 - 6 * γ) * (1 + γ) ^ 2 * (4 * Real.log (M : ℝ) / (c * (M : ℝ))) by ring]
    have h2_sm : 2 ≤ γ * ((W : ℝ) * d_min) := by
      have hW_lo : (1 / 2 : ℝ) * γ ^ 2 * (N₀ : ℝ) ≤ (W : ℝ) := by
        have hfl := Nat.lt_floor_add_one (γ ^ 2 * (N₀ : ℝ))
        have hW500 : (500 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_ge500
        linarith only [hfl, hW500]
      have hMW_le : ((M + W : ℕ) : ℝ) ≤ 2 * (N₀ : ℝ) := by
        have h1 : (j + 1) * W ≤ K_blk * W := Nat.mul_le_mul_right W hj_lt
        have h2 : K_blk * W ≤ N₀ - L₀ := Nat.div_mul_le_self (N₀ - L₀) W
        have h3 : M + W ≤ N₀ := by
          dsimp only [M]
          have hjw : j * W + W ≤ N₀ - L₀ := by simpa [Nat.succ_mul] using le_trans h1 h2
          omega
        have : ((M + W : ℕ) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast h3
        linarith only [this, hN₀_pos]
      have hdmin_lo : (1 / 2 : ℝ) * (4 * Real.log (M : ℝ) / (c * (2 * (N₀ : ℝ)))) ≤ d_min := by
        dsimp only [d_min]
        exact mul_le_mul (by linarith only [hγ_16])
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hMW_le hc.le)) (by positivity) (by linarith only [hγ_16])
      have hlog_ge : 100 * c / γ ^ 3 ≤ Real.log (M : ℝ) := le_trans (le_max_right _ _) hlogM_ge
      have hmul := mul_le_mul hW_lo hdmin_lo (by positivity) (by positivity)
      have hrw : (1 / 2 : ℝ) * γ ^ 2 * (N₀ : ℝ) * ((1 / 2 : ℝ) * (4 * Real.log (M : ℝ) / (c * (2 * (N₀ : ℝ)))))
          = (1 / 2 : ℝ) * γ ^ 2 * Real.log (M : ℝ) / c := by field_simp [hc.ne', hN₀_pos.ne']; ring
      rw [hrw] at hmul
      have h3 := mul_le_mul_of_nonneg_left hmul hγ0.le
      have h4 : γ * ((1 / 2 : ℝ) * γ ^ 2 * Real.log (M : ℝ) / c) ≥ 50 := by
        have ha : 100 * c ≤ Real.log (M : ℝ) * γ ^ 3 := (div_le_iff₀ (pow_pos hγ0 3)).mp hlog_ge
        have hrw2 : γ * ((1 / 2 : ℝ) * γ ^ 2 * Real.log (M : ℝ) / c) = (Real.log (M : ℝ) * γ ^ 3) / (2 * c) := by ring
        rw [hrw2, ge_iff_le, le_div_iff₀ (by positivity)]; linarith only [ha]
      linarith only [h3, h4]
    have hfac1 : (1 - γ) * ((W : ℝ) * d_min) ≤ alpha0Seq c (M + W) - alpha0Seq c M - 2 := by linarith only [hspan_ge, h2_sm]
    have hfac2 : (1 - γ) * ((v - u) / d_max) ≤ (v - u) / d_max - 1 := by
      have : 1 ≤ γ * ((v - u) / d_max) := by
        rw [mul_div_assoc', one_le_div hdmax_pos]; exact hd_max_sm
      linarith only [this]
    have hprod := mul_le_mul hfac1 hfac2
      (mul_nonneg (by linarith only [hγ_16]) (div_nonneg (by linarith only [huv]) hdmax_pos.le))
      (le_trans (mul_nonneg (by linarith only [hγ_16]) (mul_nonneg (Nat.cast_nonneg W) hd_min_pos.le)) hfac1)
    have hrw : (1 - γ) * ((W : ℝ) * d_min) * ((1 - γ) * ((v - u) / d_max))
        = (1 - γ) ^ 2 * (d_min / d_max) * (v - u) * (W : ℝ) := by field_simp [hdmax_pos.ne']
    rw [hrw] at hprod
    have hcoef : v - u - 16 * γ ≤ (1 - γ) ^ 2 * (d_min / d_max) * (v - u) := by
      have h1 : (1 - γ) ^ 2 * (1 - 6 * γ) ≥ 1 - 10 * γ := by
        have hsq : 1 - 2 * γ ≤ (1 - γ) ^ 2 := by nlinarith only [sq_nonneg γ]
        nlinarith only [hsq, hγ0, hγ_16]
      have h2 := mul_le_mul_of_nonneg_left hratio_d (sq_nonneg (1 - γ))
      have h3 : (1 - 10 * γ) * (v - u) ≤ (1 - γ) ^ 2 * (d_min / d_max) * (v - u) :=
        mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) (by linarith only [huv])
      nlinarith only [h3, hv1, hu0, hγ0]
    exact le_trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg W)) (le_trans hprod hcnt)
  set Blk : ℕ → Finset ℕ := fun j =>
    (Finset.Ico (L₀ + j * W) (L₀ + j * W + W)).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)
  have hBlk_disj : Set.PairwiseDisjoint (Finset.range K_blk : Set ℕ) Blk := by
    intro j₁ _ j₂ _ hne; refine Finset.disjoint_left.mpr fun n h1 h2 => hne ?_
    have hi1 := Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1
    have hi2 := Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : j₁ * W + W ≤ j₂ * W := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right W hlt
      omega
    · have : j₂ * W + W ≤ j₁ * W := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right W hgt
      omega
  have hBlk_sub : (Finset.range K_blk).biUnion Blk
      ⊆ (Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v) := by
    refine Finset.biUnion_subset.mpr fun j hj n hn => ?_
    have hj_lt : j < K_blk := Finset.mem_range.mp hj
    rcases Finset.mem_filter.mp hn with ⟨hIco, hfr⟩
    have hi := Finset.mem_Ico.mp hIco
    have h1 : (j + 1) * W ≤ N₀ - L₀ := le_trans (Nat.mul_le_mul_right W hj_lt) (Nat.div_mul_le_self (N₀ - L₀) W)
    have h2 : L₀ + j * W + W ≤ N₀ := by
      have hjw : j * W + W ≤ N₀ - L₀ := by simpa [Nat.succ_mul] using h1
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hfr⟩
  have htot_ge : (K_blk : ℝ) * ((v - u - 16 * γ) * (W : ℝ))
      ≤ (((Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card : ℝ) := by
    have hnat : ∑ j ∈ Finset.range K_blk, (Blk j).card
        ≤ ((Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card := by
      rw [← Finset.card_biUnion hBlk_disj]; exact Finset.card_le_card hBlk_sub
    have hsum : (K_blk : ℝ) * ((v - u - 16 * γ) * (W : ℝ)) ≤ ∑ j ∈ Finset.range K_blk, ((Blk j).card : ℝ) := by
      calc (K_blk : ℝ) * ((v - u - 16 * γ) * (W : ℝ)) = ∑ _j ∈ Finset.range K_blk, ((v - u - 16 * γ) * (W : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range K_blk, ((Blk j).card : ℝ) := Finset.sum_le_sum hblk_hit
    exact le_trans hsum (by exact_mod_cast hnat)
  have hKW_ge : (1 - 3 * γ) * (N₀ : ℝ) ≤ (K_blk : ℝ) * (W : ℝ) := by
    have hdiv : N₀ - L₀ < K_blk * W + W := by
      have hdm := Nat.div_add_mod (N₀ - L₀) W
      have hml := Nat.mod_lt (N₀ - L₀) (show 0 < W by omega)
      rw [Nat.mul_comm] at hdm
      dsimp only [K_blk]
      omega
    have hdivR : ((N₀ - L₀ : ℕ) : ℝ) < (K_blk : ℝ) * (W : ℝ) + (W : ℝ) := by exact_mod_cast hdiv
    rw [Nat.cast_sub hL₀_le_N0] at hdivR
    have hL₀_hi : (L₀ : ℝ) ≤ γ * (N₀ : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hW_hi : (W : ℝ) ≤ γ ^ 2 * (N₀ : ℝ) := Nat.floor_le (by positivity)
    have h1_sm : (1 : ℝ) ≤ γ * (N₀ : ℝ) := by
      have h10k : (10000 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL₀_ge10000
      linarith only [h10k, hL₀_hi]
    nlinarith only [hdivR, hL₀_hi, hW_hi, h1_sm, hγ0, hγ_16, hN₀_pos]
  rw [le_div_iff₀ hN₀_pos]
  have h1 : (1 - 3 * γ) * (v - u - 16 * γ) * (N₀ : ℝ) ≤ (K_blk : ℝ) * ((v - u - 16 * γ) * (W : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right hKW_ge (by linarith only [hγ_vu] : 0 ≤ v - u - 16 * γ)
    linarith only [hm, show (1 - 3 * γ) * (N₀ : ℝ) * (v - u - 16 * γ) = (1 - 3 * γ) * (v - u - 16 * γ) * (N₀ : ℝ) by ring,
      show (K_blk : ℝ) * (W : ℝ) * (v - u - 16 * γ) = (K_blk : ℝ) * ((v - u - 16 * γ) * (W : ℝ)) by ring]
  have h2 : v - u - η ≤ (1 - 3 * γ) * (v - u - 16 * γ) := by nlinarith only [hγ_η, hγ_vu, hv1, hu0, hγ0]
  exact le_trans (mul_le_mul_of_nonneg_right h2 hN₀_pos.le) (le_trans h1 htot_ge)

/-- **EXACT EQUIDISTRIBUTION OF `alpha0Seq c` IN `[0, 1)` (Seam 3 Closed):**
For every `c > 0` and every `0 ≤ u ≤ v ≤ 1`, the fractional parts `Int.fract (alpha0Seq c n)`
visit `[u, v]` (and `(u, v)` and `[u, v)`) with **exact natural density `v - u`**! -/
theorem alpha0Seq_fract_equidistribution {c u v : ℝ} (hc : 0 < c)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    Tendsto (fun N₀ : ℕ =>
      (((Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card : ℝ)
        / (N₀ : ℝ)) atTop (nhds (v - u)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  set δ : ℝ := min (η / 8) (1 / 8 : ℝ)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ8 : 8 * δ ≤ η := by have := min_le_left (η / 8) (1 / 8 : ℝ); linarith
  -- Lower bound `v - u - η < card / N₀`:
  have hlo_ev : ∀ᶠ N₀ : ℕ in atTop,
      v - u - η < (((Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card : ℝ) / (N₀ : ℝ) := by
    by_cases hgap : 2 * δ < v - u
    · set v' := min v (1 - δ)
      have huv' : u < v' := lt_min (by linarith) (by linarith)
      have hv'1 : v' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      filter_upwards [alpha0Seq_fract_density_lower_pub hc hu0 huv' hv'1 hδ0, eventually_ge_atTop 1] with N₀ hN₀ hN1
      have hsub : ((Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v')).card
          ≤ ((Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card :=
        Finset.card_le_card fun n hn => by
          rcases Finset.mem_filter.mp hn with ⟨h1, h2, h3⟩
          exact Finset.mem_filter.mpr ⟨h1, h2, le_trans h3 (min_le_left _ _)⟩
      have hdiv : (((Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v')).card : ℝ) / (N₀ : ℝ)
          ≤ (((Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card : ℝ) / (N₀ : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsub) (Nat.cast_nonneg N₀)
      have hv'_ge : v - δ ≤ v' := le_min (by linarith) (by linarith)
      linarith only [hN₀, hdiv, hv'_ge, hδ8, hδ0]
    · filter_upwards [eventually_ge_atTop 1] with N₀ _
      have hnn : 0 ≤ (((Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card : ℝ) / (N₀ : ℝ) := by positivity
      linarith only [hnn, hgap, hδ8, hδ0]
  -- Upper bound `card / N₀ < v - u + η` via complement subintervals `[0, u - δ]` and `[v + δ, 1 - δ]`:
  have hcomp1 : ∀ᶠ N₀ : ℕ in atTop,
      u - 2 * δ ≤ (((Finset.Icc 1 N₀).filter (fun n => Int.fract (alpha0Seq c n) < u)).card : ℝ) / (N₀ : ℝ) := by
    by_cases hu : δ < u
    · filter_upwards [alpha0Seq_fract_density_lower_pub hc le_rfl (show (0 : ℝ) < u - δ by linarith) (by linarith) hδ0] with N₀ hN₀
      have hsub : ((Finset.Icc 1 N₀).filter (fun n => 0 ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ u - δ)).card
          ≤ ((Finset.Icc 1 N₀).filter (fun n => Int.fract (alpha0Seq c n) < u)).card :=
        Finset.card_le_card fun n hn => by
          rcases Finset.mem_filter.mp hn with ⟨h1, _, h3⟩
          exact Finset.mem_filter.mpr ⟨h1, by linarith⟩
      have hdiv := div_le_div_of_nonneg_right (show (((Finset.Icc 1 N₀).filter (fun n => 0 ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ u - δ)).card : ℝ)
        ≤ (((Finset.Icc 1 N₀).filter (fun n => Int.fract (alpha0Seq c n) < u)).card : ℝ) by exact_mod_cast hsub) (Nat.cast_nonneg N₀)
      linarith only [hN₀, hdiv]
    · filter_upwards [eventually_ge_atTop 1] with N₀ _
      have hnn : 0 ≤ (((Finset.Icc 1 N₀).filter (fun n => Int.fract (alpha0Seq c n) < u)).card : ℝ) / (N₀ : ℝ) := by positivity
      linarith only [hnn, hu, hδ0]
  have hcomp2 : ∀ᶠ N₀ : ℕ in atTop,
      1 - v - 3 * δ ≤ (((Finset.Icc 1 N₀).filter (fun n => v < Int.fract (alpha0Seq c n))).card : ℝ) / (N₀ : ℝ) := by
    by_cases hv : v + 2 * δ < 1
    · filter_upwards [alpha0Seq_fract_density_lower_pub hc (by linarith : 0 ≤ v + δ) (by linarith : v + δ < 1 - δ) (by linarith) hδ0] with N₀ hN₀
      have hsub : ((Finset.Icc 1 N₀).filter (fun n => v + δ ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ 1 - δ)).card
          ≤ ((Finset.Icc 1 N₀).filter (fun n => v < Int.fract (alpha0Seq c n))).card :=
        Finset.card_le_card fun n hn => by
          rcases Finset.mem_filter.mp hn with ⟨h1, h2, _⟩
          exact Finset.mem_filter.mpr ⟨h1, by linarith⟩
      have hdiv := div_le_div_of_nonneg_right (show (((Finset.Icc 1 N₀).filter (fun n => v + δ ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ 1 - δ)).card : ℝ)
        ≤ (((Finset.Icc 1 N₀).filter (fun n => v < Int.fract (alpha0Seq c n))).card : ℝ) by exact_mod_cast hsub) (Nat.cast_nonneg N₀)
      linarith only [hN₀, hdiv]
    · filter_upwards [eventually_ge_atTop 1] with N₀ _
      have hnn : 0 ≤ (((Finset.Icc 1 N₀).filter (fun n => v < Int.fract (alpha0Seq c n))).card : ℝ) / (N₀ : ℝ) := by positivity
      linarith only [hnn, hv, hδ0]
  have hall : ∀ᶠ N₀ : ℕ in atTop,
      dist ((((Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card : ℝ) / (N₀ : ℝ)) (v - u) < η := by
    filter_upwards [eventually_ge_atTop 1, hlo_ev, hcomp1, hcomp2] with N₀ hN1 hlo hc1 hc2
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN1
    set A := (Finset.Icc 1 N₀).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)
    set B := (Finset.Icc 1 N₀).filter (fun n => Int.fract (alpha0Seq c n) < u)
    set C := (Finset.Icc 1 N₀).filter (fun n => v < Int.fract (alpha0Seq c n))
    have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr fun n h1 h2 => by
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; linarith
    have hdisj_ABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun n h1 h2 => by
      have hc' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hA | hB
      · linarith [(Finset.mem_filter.mp hA).2.2]
      · linarith [(Finset.mem_filter.mp hB).2, huv]
    have hsub_tot : (A ∪ B) ∪ C ⊆ Finset.Icc 1 N₀ :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hcard_sum : A.card + B.card + C.card ≤ N₀ := by
      have h1 := Finset.card_le_card hsub_tot
      rw [Finset.card_union_of_disjoint hdisj_ABC, Finset.card_union_of_disjoint hdisj_AB, Nat.card_Icc] at h1
      omega
    have hsum_le1 : (A.card : ℝ) / (N₀ : ℝ) + (B.card : ℝ) / (N₀ : ℝ) + (C.card : ℝ) / (N₀ : ℝ) ≤ 1 := by
      rw [← add_div, ← add_div, div_le_one hN₀_pos]; exact_mod_cast hcard_sum
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hlo, hc1, hc2, hsum_le1, hδ8, hδ0]
  exact Filter.eventually_atTop.mp hall

/-- Stirling two-sided log-expectation bounds for `E[I_b]` in `G(n, p)` (`10 ≤ b ≤ n / 2`). -/
private lemma gnpExp_indepSet_log_stirling_bounds {n b : ℕ} {p : ℝ}
    (hn100 : 100 ≤ n) (hb10 : 10 ≤ b) (hbn2 : b ≤ n / 2) (hp_lt : p < 1) :
    let L := Real.log (n : ℝ)
    let q := -Real.log (1 - p)
    (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) - (b : ℝ) ^ 2 / (n : ℝ) - Real.log (4 * (b : ℝ)) - 2
      ≤ Real.log (gnpExp n p (fun G => (indepSetCount G b : ℝ))) ∧
    Real.log (gnpExp n p (fun G => (indepSetCount G b : ℝ)))
      ≤ (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) + 2 := by
  intro L q
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1p_pos : 0 < 1 - p := by linarith
  have hbn : b ≤ n := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnb_pos : (0 : ℝ) < ((n - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [gnpExp_indepSetCount, Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos hbn)).ne' (pow_pos h1p_pos _).ne',
    Real.log_pow, choose_two_cast]
  have hq_term : ((b : ℝ) * ((b : ℝ) - 1) / 2) * Real.log (1 - p) = -(b : ℝ) * (q * ((b : ℝ) - 1) / 2) := by
    dsimp only [q]; ring
  rw [hq_term]
  have hch_eq : (n.choose b : ℝ) = (n.factorial : ℝ) / ((b.factorial : ℝ) * ((n - b).factorial : ℝ)) := by
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hbn
  rw [hch_eq, Real.log_div (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne' (by positivity),
    Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos b)).ne' (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
  have hsn := log_factorial_stirling_bounds (show 1 ≤ n by omega)
  have hsb := log_factorial_stirling_bounds (show 1 ≤ b by omega)
  have hsnb := log_factorial_stirling_bounds (show 1 ≤ n - b by omega)
  have hnb_cast : ((n - b : ℕ) : ℝ) = (n : ℝ) - (b : ℝ) := Nat.cast_sub hbn
  have hx_le_half : (b : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    have h2b : 2 * b ≤ n := by omega
    have h2bR : (2 : ℝ) * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2b
    linarith
  have h1mx : 1 - (b : ℝ) / (n : ℝ) = ((n - b : ℕ) : ℝ) / (n : ℝ) := by rw [hnb_cast]; field_simp [hn_pos.ne']
  have hlog_nb : Real.log ((n - b : ℕ) : ℝ) = L + Real.log (1 - (b : ℝ) / (n : ℝ)) := by
    rw [h1mx, Real.log_div hnb_pos.ne' hn_pos.ne']; dsimp only [L]; ring
  have hlog1mx_lo : -((b : ℝ) / (n : ℝ) + ((b : ℝ) / (n : ℝ)) ^ 2) ≤ Real.log (1 - (b : ℝ) / (n : ℝ)) := by
    have := le_log_one_sub_quad (by positivity : 0 ≤ (b : ℝ) / (n : ℝ)) hx_le_half; linarith
  have hlog1mx_hi : Real.log (1 - (b : ℝ) / (n : ℝ)) ≤ -((b : ℝ) / (n : ℝ)) := by
    linarith [log_one_sub_le (show (b : ℝ) / (n : ℝ) < 1 by linarith)]
  have hmain_id : (n : ℝ) * L - (n : ℝ) - ((b : ℝ) * Real.log (b : ℝ) - (b : ℝ))
      - (((n - b : ℕ) : ℝ) * Real.log ((n - b : ℕ) : ℝ) - ((n - b : ℕ) : ℝ))
      = (b : ℝ) * (L - Real.log (b : ℝ) + 1) - ((n - b : ℕ) : ℝ) * Real.log (1 - (b : ℝ) / (n : ℝ)) - (b : ℝ) := by
    rw [hlog_nb, hnb_cast]; ring
  have hnb_log_lo : (b : ℝ) - (b : ℝ) ^ 2 / (n : ℝ) ≤ -((n - b : ℕ) : ℝ) * Real.log (1 - (b : ℝ) / (n : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left (show (b : ℝ) / (n : ℝ) ≤ -Real.log (1 - (b : ℝ) / (n : ℝ)) by linarith) hnb_pos.le
    rw [hnb_cast] at hm ⊢
    have hrw : ((n : ℝ) - (b : ℝ)) * ((b : ℝ) / (n : ℝ)) = (b : ℝ) - (b : ℝ) ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
    linarith only [hm, hrw]
  have hnb_log_hi : -((n - b : ℕ) : ℝ) * Real.log (1 - (b : ℝ) / (n : ℝ)) ≤ (b : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left (show -Real.log (1 - (b : ℝ) / (n : ℝ)) ≤ (b : ℝ) / (n : ℝ) + ((b : ℝ) / (n : ℝ)) ^ 2 by linarith) hnb_pos.le
    rw [hnb_cast] at hm ⊢
    have hrw : ((n : ℝ) - (b : ℝ)) * ((b : ℝ) / (n : ℝ) + ((b : ℝ) / (n : ℝ)) ^ 2) = (b : ℝ) - (b : ℝ) ^ 3 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring
    linarith only [hm, hrw, show 0 ≤ (b : ℝ) ^ 3 / (n : ℝ) ^ 2 by positivity]
  have hpi_term : -Real.log (4 * (b : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ))
        - (1 / 2 : ℝ) * Real.log (2 * Real.pi * (b : ℝ)) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((n - b : ℕ) : ℝ)) ∧
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ))
        - (1 / 2 : ℝ) * Real.log (2 * Real.pi * (b : ℝ)) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((n - b : ℕ) : ℝ)) ≤ 0 := by
    have hrew : (1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ)) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * (b : ℝ))
        - (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((n - b : ℕ) : ℝ))
        = (1 / 2 : ℝ) * Real.log ((n : ℝ) / (2 * Real.pi * (b : ℝ) * ((n - b : ℕ) : ℝ))) := by
      have hpi := Real.pi_pos
      rw [Real.log_div hn_pos.ne' (by positivity),
        Real.log_mul (by positivity : 2 * Real.pi * (b : ℝ) ≠ 0) hnb_pos.ne',
        Real.log_mul (by positivity : 2 * Real.pi ≠ 0) hn_pos.ne',
        Real.log_mul (by positivity : 2 * Real.pi ≠ 0) hnb_pos.ne']
      ring
    rw [hrew]; constructor
    · have h1 : 1 / (4 * (b : ℝ)) ^ 2 ≤ (n : ℝ) / (2 * Real.pi * (b : ℝ) * ((n - b : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hnb_le : ((n - b : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n b
        have hb10R : (10 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb10
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have h1' : 2 * Real.pi * (b : ℝ) ≤ 16 * (b : ℝ) ^ 2 := by nlinarith only [hpi4, hb10R, hb_pos]
        have h2' := mul_le_mul h1' hnb_le hnb_pos.le (by positivity)
        linarith only [h2', show 16 * (b : ℝ) ^ 2 * (n : ℝ) = (n : ℝ) * (4 * (b : ℝ)) ^ 2 by ring]
      have h2 := Real.log_le_log (by positivity) h1
      rw [one_div, Real.log_inv, Real.log_pow] at h2; push_cast at h2; linarith only [h2]
    · have h1 : (n : ℝ) / (2 * Real.pi * (b : ℝ) * ((n - b : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hnb_half : (n : ℝ) / 2 ≤ ((n - b : ℕ) : ℝ) := by
          rw [hnb_cast]
          have hb_half : (b : ℝ) ≤ (n : ℝ) / 2 := by have := (div_le_iff₀ hn_pos).mp hx_le_half; linarith
          linarith
        have hb10R : (10 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb10
        have h1' : (2 : ℝ) ≤ 2 * Real.pi * (b : ℝ) := by nlinarith only [Real.pi_gt_three, hb10R]
        have h2' := mul_le_mul h1' hnb_half (by positivity) (by positivity)
        linarith only [h2']
      have := Real.log_nonpos (by positivity) h1; linarith
  have hr_le : 1 / (12 * (n : ℝ)) ≤ 1 ∧ 1 / (12 * (b : ℝ)) ≤ 1 ∧ 1 / (12 * ((n - b : ℕ) : ℝ)) ≤ 1 := by
    refine ⟨(div_le_one (by positivity)).mpr (by linarith [show (100 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn100]),
      (div_le_one (by positivity)).mpr (by linarith [show (10 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb10]),
      (div_le_one (by positivity)).mpr (by linarith [show (1 : ℝ) ≤ ((n - b : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ n - b by omega)])⟩
  dsimp only [L] at hsn hmain_id ⊢
  constructor <;> linarith only [hsn.1, hsn.2, hsb.1, hsb.2, hsnb.1, hsnb.2, hmain_id, hnb_log_lo, hnb_log_hi, hpi_term.1, hpi_term.2, hr_le.1, hr_le.2.1, hr_le.2.2]

set_option maxHeartbeats 600000 in
/-- Analytic balance estimates for `alpha0Seq c n`: shows `L - log a0 + 1 - q * (a0 - 1) / 2 = O(ε_f c / L)`
and `q * a0 / 2 = (1 ± ε_f / 4) L` for `1 ≤ c ≤ 4`. -/
private lemma alpha0Seq_balance_estimates {c ε_f : ℝ}
    (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hεf0 : 0 < ε_f) (hεf_le : ε_f ≤ 1 / 4) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log (n : ℝ)
      let p := c / L
      let q := -Real.log (1 - p)
      let A1 := (2 / c) * L ^ 2
      let a0 := alpha0Seq c n
      1000 ≤ L ∧
      p ≤ 1 / 1000 ∧
      p ≤ q ∧
      q ≤ p + p ^ 2 ∧
      (3 / 4 : ℝ) * A1 ≤ a0 ∧
      a0 ≤ (5 / 4 : ℝ) * A1 ∧
      |L - Real.log a0 + 1 - q * (a0 - 1) / 2| ≤ ε_f * c / (10 * L) ∧
      |q * a0 / 2 - L| ≤ ε_f * L / 4 ∧
      Real.log L / L ≤ ε_f / 1000 ∧
      (20 : ℝ) / L ≤ ε_f / 1000 := by
  have hc0 : 0 < c := by linarith
  set C₀ : ℝ := Real.log (2 / c) - 1 + c / 2
  have hll2 : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 2 one_ne_zero
    exact h1.comp tendsto_log_nat_atTop
  have hL_big : ∀ᶠ n : ℕ in atTop,
      max (max (1000 * c) 1000) (max (40000 * (|C₀| + |Real.log (2 / c)| + c + 20) / ε_f) (800 * C₀ ^ 2 / ε_f)) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  filter_upwards [hL_big, hll2.eventually (Iio_mem_nhds (by positivity : 0 < ε_f / 20000))] with n hLbig hll2n
  set L := Real.log (n : ℝ); set p := c / L; set q := -Real.log (1 - p)
  set A1 := (2 / c) * L ^ 2; set a0 := alpha0Seq c n
  have hL1000 : 1000 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLbig)
  have hL_1000c : 1000 * c ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLbig)
  have hL_ε : 40000 * (|C₀| + |Real.log (2 / c)| + c + 20) / ε_f ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hLbig)
  have hL_C0sq : 800 * C₀ ^ 2 / ε_f ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLbig)
  have hL_pos : 0 < L := by linarith
  have hp_pos : 0 < p := div_pos hc0 hL_pos
  have hp_sm : p ≤ 1 / 1000 := (div_le_iff₀ hL_pos).mpr (by linarith)
  have h1p_pos : 0 < 1 - p := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith only [log_one_sub_le (show p < 1 by linarith)]
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  have hq_hi : q ≤ p + p ^ 2 := by
    have := le_log_one_sub_quad hp_pos.le (by linarith : p ≤ 1 / 2)
    dsimp only [q]; linarith only [this]
  have hq_tight : p + p ^ 2 / 2 ≤ q ∧ q ≤ p + p ^ 2 / 2 + p ^ 3 := by
    constructor
    · set y := p + p ^ 2 / 2
      have hy_nn : 0 ≤ y := by positivity
      have hexp : Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 3 := by
        have hb := abs_le.mp (Real.exp_bound (x := y) (n := 3) (by rw [abs_of_nonneg hy_nn]; dsimp only [y]; nlinarith only [hp_sm, hp_pos]) (by norm_num))
        simp [Finset.sum_range_succ, Nat.factorial] at hb
        rw [abs_of_nonneg hy_nn] at hb; linarith only [hb.2, pow_nonneg hy_nn 3]
      have hpoly : (1 + y + y ^ 2 / 2 + y ^ 3 / 3) * (1 - p) ≤ 1 := by dsimp only [y]; nlinarith only [hp_pos, hp_sm, sq_nonneg p]
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) h1p_pos) (le_trans (mul_le_mul_of_nonneg_right hexp h1p_pos.le) hpoly)
      rw [Real.log_one, Real.log_mul (Real.exp_pos _).ne' h1p_pos.ne', Real.log_exp] at hlog; dsimp only [q]; linarith only [hlog]
    · set y := p + p ^ 2 / 2 + p ^ 3
      have hy_nn : 0 ≤ y := by positivity
      have hexp : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
        have hs := Real.sum_le_exp_of_nonneg hy_nn 4; simp [Finset.sum_range_succ, Nat.factorial] at hs; linarith only [hs]
      have hpoly : 1 ≤ (1 - p) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by
        have h1 : (1 - p) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) - 1
            = p ^ 3 * (2 / 3 - (7 / 24) * p - (1 / 4) * p ^ 2 - (5 / 48) * p ^ 3
              - (19 / 48) * p ^ 4 - (3 / 8) * p ^ 5 - (1 / 12) * p ^ 6 - (1 / 6) * p ^ 7) := by dsimp only [y]; ring
        have h2 : p ^ 2 ≤ p := by nlinarith only [hp_pos, hp_sm]
        have h3 : p ^ 3 ≤ p := by nlinarith only [h2, hp_pos, hp_sm]
        have h4 : p ^ 4 ≤ p := by nlinarith only [h3, hp_pos, hp_sm]
        have h5 : p ^ 5 ≤ p := by nlinarith only [h4, hp_pos, hp_sm]
        have h6 : p ^ 6 ≤ p := by nlinarith only [h5, hp_pos, hp_sm]
        have h7 : p ^ 7 ≤ p := by nlinarith only [h6, hp_pos, hp_sm]
        linarith only [h1, mul_nonneg (pow_nonneg hp_pos.le 3) (show 0 ≤ 2 / 3 - (7 / 24) * p - (1 / 4) * p ^ 2 - (5 / 48) * p ^ 3 - (19 / 48) * p ^ 4 - (3 / 8) * p ^ 5 - (1 / 12) * p ^ 6 - (1 / 6) * p ^ 7 by linarith only [hp_sm, h2, h3, h4, h5, h6, h7])]
      have hlog := Real.log_le_log one_pos (le_trans hpoly (mul_le_mul_of_nonneg_left hexp h1p_pos.le))
      rw [Real.log_one, Real.log_mul h1p_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog; dsimp only [q, y] at hlog ⊢; linarith only [hlog]
  have h2q_err : |2 / q - ((2 / c) * L - 1)| ≤ 4 * c / L := by
    set r := q - (p + p ^ 2 / 2)
    have hr0 : 0 ≤ r := by dsimp only [r]; linarith only [hq_tight.1]
    have hr_le : r ≤ p ^ 3 := by dsimp only [r]; linarith only [hq_tight.2]
    have hid : 2 - q * ((2 / c) * L - 1) = p ^ 2 / 2 - r * ((2 / c) * L - 1) := by
      have hq_eq : q = p + p ^ 2 / 2 + r := by dsimp only [r]; ring
      rw [hq_eq]; dsimp only [p]; field_simp [hc0.ne', hL_pos.ne']; ring
    have hpos_f : 0 ≤ (2 / c) * L - 1 := by
      have : 1 ≤ (2 / c) * L := by rw [show (2 / c) * L = 2 * L / c by ring, le_div_iff₀ hc0]; linarith
      linarith
    have hnum : |2 - q * ((2 / c) * L - 1)| ≤ 3 * c ^ 2 / L ^ 2 := by
      rw [hid]
      have h1 : r * ((2 / c) * L - 1) ≤ 2 * p ^ 2 := by
        calc r * ((2 / c) * L - 1) ≤ p ^ 3 * ((2 / c) * L) := mul_le_mul hr_le (by linarith) hpos_f (by positivity)
          _ = 2 * p ^ 2 := by dsimp only [p]; field_simp [hc0.ne', hL_pos.ne']
      have h2 := abs_sub (p ^ 2 / 2) (r * ((2 / c) * L - 1))
      rw [abs_of_nonneg (by positivity : 0 ≤ p ^ 2 / 2), abs_of_nonneg (mul_nonneg hr0 hpos_f)] at h2
      have h3 : p ^ 2 / 2 + 2 * p ^ 2 = (5 / 2 : ℝ) * (c ^ 2 / L ^ 2) := by dsimp only [p]; rw [div_pow]; ring
      linarith only [h1, h2, h3, show 0 ≤ c ^ 2 / L ^ 2 by positivity, show 3 * c ^ 2 / L ^ 2 = 3 * (c ^ 2 / L ^ 2) by ring]
    rw [show 2 / q - ((2 / c) * L - 1) = (2 - q * ((2 / c) * L - 1)) / q by field_simp [hq_pos.ne'], abs_div, abs_of_pos hq_pos]
    calc |2 - q * ((2 / c) * L - 1)| / q ≤ (3 * c ^ 2 / L ^ 2) / p := div_le_div₀ (by positivity) hnum hp_pos hq_lo
      _ = 3 * c / L := by dsimp only [p]; field_simp [hc0.ne', hL_pos.ne']
      _ ≤ 4 * c / L := div_le_div_of_nonneg_right (by linarith) hL_pos.le
  have hA1_pos : 0 < A1 := by positivity
  set δ_a : ℝ := (2 * Real.log L + C₀) / L
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlogL_div : Real.log L / L ≤ ε_f / 1000 := by
    have h1 : 1 ≤ Real.log L := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ L by linarith [Real.exp_one_lt_d9])
    have h2 : Real.log L / L ≤ (Real.log L) ^ 2 / L := div_le_div_of_nonneg_right (by nlinarith only [h1]) hL_pos.le
    linarith only [h2, hll2n, hεf0]
  have hC0_L : (|C₀| + |Real.log (2 / c)| + c + 20) / L ≤ ε_f / 1000 := by
    rw [div_le_iff₀ hL_pos]; linarith [(div_le_iff₀ hεf0).mp hL_ε, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0]
  have hδa_abs : |δ_a| ≤ ε_f / 20 := by
    dsimp only [δ_a]; rw [abs_div, abs_of_pos hL_pos]
    have h1 := abs_add_le (2 * Real.log L) C₀
    rw [abs_of_nonneg (show 0 ≤ 2 * Real.log L by linarith only [hlogL_pos])] at h1
    have h2 : |C₀| / L ≤ ε_f / 1000 := le_trans (div_le_div_of_nonneg_right (by linarith [abs_nonneg (Real.log (2 / c)), hc0]) hL_pos.le) hC0_L
    have h3 : (2 * Real.log L + |C₀|) / L = 2 * (Real.log L / L) + |C₀| / L := by ring
    linarith only [div_le_div_of_nonneg_right h1 hL_pos.le, h3, hlogL_div, h2, hεf0]
  have ha0_eq : a0 - 1 = (2 / q) * (L - Real.log A1 + 1 + δ_a) := by dsimp only [a0, alpha0Seq, alpha0OfLog, A1, δ_a, C₀, q, p]; ring
  have hqa0_id : q * (a0 - 1) / 2 = L - Real.log A1 + 1 + δ_a := by rw [ha0_eq]; field_simp [hq_pos.ne']
  have hlogA1 : Real.log A1 = Real.log (2 / c) + 2 * Real.log L := by
    dsimp only [A1]; rw [Real.log_mul (by positivity) (pow_pos hL_pos 2).ne', Real.log_pow]; push_cast; ring
  have ha0_rat : |a0 / A1 - (1 - δ_a)| ≤ ε_f / (20 * L) := by
    have h1 : (a0 - 1) / A1 - (1 - δ_a)
        = (2 / q - ((2 / c) * L - 1)) * (L - Real.log A1 + 1 + δ_a) / A1
          + (((2 / c) * L - 1) * (L - Real.log A1 + 1 + δ_a) / A1 - (1 - δ_a)) := by rw [ha0_eq]; ring
    have h2 : ((2 / c) * L - 1) * (L - Real.log A1 + 1 + δ_a) / A1 - (1 - δ_a)
        = (Real.log (2 / c) + 2 * Real.log L - 1 - δ_a) / A1 + δ_a / L := by
      rw [hlogA1]; dsimp only [A1, δ_a, C₀]; field_simp [hc0.ne', hL_pos.ne']; ring
    have hfac_abs : |L - Real.log A1 + 1 + δ_a| ≤ 2 * L := by
      rw [hlogA1]; have htr := abs_add_le (L - (Real.log (2 / c) + 2 * Real.log L) + 1) δ_a
      have hC := (div_le_iff₀ hL_pos).mp hC0_L; have hll := (div_le_iff₀ hL_pos).mp hlogL_div
      have hlo' : 0 ≤ L - (Real.log (2 / c) + 2 * Real.log L) + 1 := by
        have := le_abs_self (Real.log (2 / c))
        nlinarith only [hC, hll, hL1000, hεf_le, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0, this]
      have hhi' : L - (Real.log (2 / c) + 2 * Real.log L) + 1 ≤ (3 / 2 : ℝ) * L := by
        have := neg_le_abs (Real.log (2 / c))
        nlinarith only [hC, hll, hL1000, hεf_le, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0, this, hlogL_pos]
      rw [abs_of_nonneg hlo'] at htr; linarith only [htr, hhi', hδa_abs, hεf_le, hL1000]
    have hT1 : |(2 / q - ((2 / c) * L - 1)) * (L - Real.log A1 + 1 + δ_a) / A1| ≤ 4 * c ^ 2 / L ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos hA1_pos]
      have hm := mul_le_mul h2q_err hfac_abs (abs_nonneg _) (by positivity)
      have hd := div_le_div_of_nonneg_right hm hA1_pos.le
      have hrw : 4 * c / L * (2 * L) / A1 = 4 * c ^ 2 / L ^ 2 := by dsimp only [A1]; field_simp [hc0.ne', hL_pos.ne']
      linarith only [hd, hrw]
    have hT2 : |(Real.log (2 / c) + 2 * Real.log L - 1 - δ_a) / A1| ≤ ε_f / (100 * L) := by
      rw [abs_div, abs_of_pos hA1_pos, div_le_iff₀ hA1_pos]
      have hC := (div_le_iff₀ hL_pos).mp hC0_L; have hll := (div_le_iff₀ hL_pos).mp hlogL_div
      have htr1 := abs_sub (Real.log (2 / c) + 2 * Real.log L - 1) δ_a
      have htr2 := abs_sub (Real.log (2 / c) + 2 * Real.log L) 1
      have htr3 := abs_add_le (Real.log (2 / c)) (2 * Real.log L)
      rw [abs_of_pos one_pos] at htr2; rw [abs_of_pos (by positivity : 0 < 2 * Real.log L)] at htr3
      have hbound : |Real.log (2 / c) + 2 * Real.log L - 1 - δ_a| ≤ ε_f * L / 200 := by
        nlinarith only [htr1, htr2, htr3, hC, hll, hδa_abs, hεf0, hL1000, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0]
      have h2c : (1 / 2 : ℝ) * L ≤ (2 / c) * L := by
        have : 1 / 2 ≤ 2 / c := (le_div_iff₀ hc0).mpr (by linarith); nlinarith only [this, hL_pos]
      have hrw : ε_f / (100 * L) * A1 = (ε_f / 100) * ((2 / c) * L) := by dsimp only [A1]; field_simp [hL_pos.ne']
      have hm := mul_le_mul_of_nonneg_left h2c (show 0 ≤ ε_f / 100 by positivity)
      rw [hrw]; linarith only [hbound, hm]
    have hT3 : |δ_a / L| ≤ ε_f / (100 * L) := by
      rw [abs_div, abs_of_pos hL_pos]
      have hC := (div_le_iff₀ hL_pos).mp hC0_L
      dsimp only [δ_a]; rw [abs_div, abs_of_pos hL_pos, div_div, div_le_div_iff₀ (mul_pos hL_pos hL_pos) (by positivity)]
      have htr := abs_add_le (2 * Real.log L) C₀; rw [abs_of_pos (by positivity : 0 < 2 * Real.log L)] at htr
      have h1 : Real.log L ≤ (ε_f / 1000) * L := (div_le_iff₀ hL_pos).mp hlogL_div
      have hnum : |2 * Real.log L + C₀| ≤ ε_f * L / 200 := by
        nlinarith only [htr, h1, hC, hεf0, hL1000, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0]
      nlinarith only [hnum, hL_pos, hεf0]
    have hT4 : 1 / A1 ≤ ε_f / (100 * L) := by
      have hC := (div_le_iff₀ hL_pos).mp hC0_L
      have hεL : 20000 ≤ ε_f * L := by linarith only [hC, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0]
      dsimp only [A1]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2c : 1 / 2 ≤ 2 / c := (le_div_iff₀ hc0).mpr (by linarith)
      have h2cL : (1 / 2 : ℝ) * L ^ 2 ≤ (2 / c) * L ^ 2 := mul_le_mul_of_nonneg_right h2c (sq_nonneg L)
      have hm := mul_le_mul_of_nonneg_left h2cL hεf0.le
      nlinarith only [hm, hεL, hL_pos]
    have h4c2 : 4 * c ^ 2 / L ^ 2 ≤ ε_f / (100 * L) := by
      have hC := (div_le_iff₀ hL_pos).mp hC0_L
      have hεL : 20000 ≤ ε_f * L := by linarith only [hC, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0]
      have hc2 : 4 * c ^ 2 ≤ 64 := by nlinarith only [hc1, hc4]
      rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) (by positivity)]
      nlinarith only [hεL, hc2, hL_pos]
    have hsplit : a0 / A1 - (1 - δ_a) = ((a0 - 1) / A1 - (1 - δ_a)) + 1 / A1 := by ring
    rw [hsplit]
    have htr1 := abs_add_le ((a0 - 1) / A1 - (1 - δ_a)) (1 / A1)
    rw [h1, h2] at htr1
    have htr2 := abs_add_le ((2 / q - ((2 / c) * L - 1)) * (L - Real.log A1 + 1 + δ_a) / A1)
      ((Real.log (2 / c) + 2 * Real.log L - 1 - δ_a) / A1 + δ_a / L)
    have htr3 := abs_add_le ((Real.log (2 / c) + 2 * Real.log L - 1 - δ_a) / A1) (δ_a / L)
    rw [abs_of_pos (one_div_pos.mpr hA1_pos)] at htr1
    rw [h1, h2]
    linarith only [htr1, htr2, htr3, hT1, hT2, hT3, hT4, h4c2, show (0 : ℝ) < ε_f / L by positivity,
      show ε_f / (100 * L) = (1 / 100 : ℝ) * (ε_f / L) by ring,
      show ε_f / (20 * L) = (1 / 20 : ℝ) * (ε_f / L) by ring]
  have ha0_bounds : (3 / 4 : ℝ) * A1 ≤ a0 ∧ a0 ≤ (5 / 4 : ℝ) * A1 := by
    have hab := abs_le.mp ha0_rat; have hδ := abs_le.mp hδa_abs
    have h1 : 3 / 4 ≤ a0 / A1 := by linarith only [hab.1, hδ.2, hεf_le, show ε_f / (20 * L) ≤ ε_f / 20 from div_le_div_of_nonneg_left hεf0.le (by norm_num) (by linarith only [hL1000])]
    have h2 : a0 / A1 ≤ 5 / 4 := by linarith only [hab.2, hδ.1, hεf_le, show ε_f / (20 * L) ≤ ε_f / 20 from div_le_div_of_nonneg_left hεf0.le (by norm_num) (by linarith only [hL1000])]
    exact ⟨(le_div_iff₀ hA1_pos).mp h1, (div_le_iff₀ hA1_pos).mp h2⟩
  have ha0_pos : 0 < a0 := lt_of_lt_of_le (by positivity) ha0_bounds.1
  have hlog_err : |L - Real.log a0 + 1 - q * (a0 - 1) / 2| ≤ ε_f * c / (10 * L) := by
    have hrew : L - Real.log a0 + 1 - q * (a0 - 1) / 2 = -(Real.log (a0 / A1) + δ_a) := by
      rw [hqa0_id, Real.log_div ha0_pos.ne' hA1_pos.ne']; ring
    rw [hrew, abs_neg]
    set x := a0 / A1 - 1
    have hx_abs : |x| ≤ 1 / 4 := by
      rw [abs_le]; dsimp only [x]
      exact ⟨by linarith [(le_div_iff₀ hA1_pos).mpr ha0_bounds.1], by linarith [(div_le_iff₀ hA1_pos).mpr ha0_bounds.2]⟩
    have hlogx : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
      have h1 : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith [(abs_le.mp hx_abs).1])]
      have h2 : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
        have hpos : 0 < 1 + x := by linarith [(abs_le.mp hx_abs).1]
        have ha : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
        rw [Real.log_inv] at ha
        have hb : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos.ne']; ring
        have hc' : x - 2 * x ^ 2 ≤ x / (1 + x) := by
          rw [le_div_iff₀ hpos]
          have hprod : 0 ≤ x ^ 2 * (1 + 2 * x) := mul_nonneg (sq_nonneg x) (by linarith [(abs_le.mp hx_abs).1])
          linarith only [hprod, show x - (x - 2 * x ^ 2) * (1 + x) = x ^ 2 * (1 + 2 * x) by ring]
        linarith only [ha, hb, hc']
      rw [abs_le]; exact ⟨by linarith only [h2], by linarith only [h1, sq_nonneg x]⟩
    have h1px : 1 + x = a0 / A1 := by dsimp only [x]; ring
    rw [h1px] at hlogx
    have hx_plus : x + δ_a = a0 / A1 - (1 - δ_a) := by dsimp only [x]; ring
    have hx2 : 2 * x ^ 2 ≤ ε_f / (20 * L) := by
      have hx_le : |x| ≤ |δ_a| + ε_f / (20 * L) := by
        have htr := abs_add_le (x + δ_a) (-δ_a); rw [add_neg_cancel_right, abs_neg, hx_plus] at htr
        linarith only [htr, ha0_rat]
      have hδ_le : |δ_a| ≤ 2 * Real.log L / L + |C₀| / L := by
        dsimp only [δ_a]; rw [abs_div, abs_of_pos hL_pos]
        have htr := abs_add_le (2 * Real.log L) C₀; rw [abs_of_pos (by positivity : 0 < 2 * Real.log L)] at htr
        have := div_le_div_of_nonneg_right htr hL_pos.le; linarith only [this, show (2 * Real.log L + |C₀|) / L = 2 * Real.log L / L + |C₀| / L by ring]
      have hδ2 : |δ_a| ^ 2 ≤ ε_f / (200 * L) := by
        have h1 : |δ_a| ^ 2 ≤ 8 * (Real.log L) ^ 2 / L ^ 2 + 2 * C₀ ^ 2 / L ^ 2 := by
          have ha := pow_le_pow_left₀ (abs_nonneg _) hδ_le 2
          have hb : (2 * Real.log L / L + |C₀| / L) ^ 2 ≤ 2 * ((2 * Real.log L / L) ^ 2 + (|C₀| / L) ^ 2) := by
            nlinarith only [sq_nonneg (2 * Real.log L / L - |C₀| / L)]
          have hc' : 2 * ((2 * Real.log L / L) ^ 2 + (|C₀| / L) ^ 2) = 8 * (Real.log L) ^ 2 / L ^ 2 + 2 * C₀ ^ 2 / L ^ 2 := by rw [div_pow, div_pow, sq_abs]; ring
          linarith only [ha, hb, hc']
        have ha : 8 * (Real.log L) ^ 2 / L ^ 2 ≤ ε_f / (400 * L) := by
          have := div_le_div_of_nonneg_right hll2n.le hL_pos.le
          have hrw1 : (Real.log L) ^ 2 / L / L = (Real.log L) ^ 2 / L ^ 2 := by ring
          have hrw2 : ε_f / 20000 / L = (1 / 20000 : ℝ) * (ε_f / L) := by ring
          rw [hrw1, hrw2] at this
          linarith only [this, show (0 : ℝ) < ε_f / L by positivity,
            show 8 * (Real.log L) ^ 2 / L ^ 2 = 8 * ((Real.log L) ^ 2 / L ^ 2) by ring,
            show ε_f / (400 * L) = (1 / 400 : ℝ) * (ε_f / L) by ring]
        have hb : 2 * C₀ ^ 2 / L ^ 2 ≤ ε_f / (400 * L) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) (by positivity)]
          have h1 : 800 * C₀ ^ 2 ≤ ε_f * L := by linarith [(div_le_iff₀ hεf0).mp hL_C0sq]
          have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
          nlinarith only [h2, hL_pos]
        linarith only [h1, ha, hb, show ε_f / (200 * L) = ε_f / (400 * L) + ε_f / (400 * L) by ring]
      have htr := pow_le_pow_left₀ (abs_nonneg x) hx_le 2
      have h2 : (|δ_a| + ε_f / (20 * L)) ^ 2 ≤ 2 * (|δ_a| ^ 2 + (ε_f / (20 * L)) ^ 2) := by
        nlinarith only [sq_nonneg (|δ_a| - ε_f / (20 * L))]
      have h3 : (ε_f / (20 * L)) ^ 2 ≤ ε_f / (400 * L) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hε2 : ε_f ^ 2 ≤ ε_f := by nlinarith only [hεf_le, hεf0]
        have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1000]
        have hm := mul_le_mul hε2 hL2 hL_pos.le hεf0.le
        linarith only [hm, show ε_f ^ 2 * (400 * L) = 400 * (ε_f ^ 2 * L) by ring,
          show ε_f * (20 * L) ^ 2 = 400 * (ε_f * L ^ 2) by ring]
      rw [sq_abs] at htr
      linarith only [htr, h2, hδ2, h3, show (0 : ℝ) < ε_f / L by positivity,
        show ε_f / (200 * L) = (1 / 200 : ℝ) * (ε_f / L) by ring,
        show ε_f / (400 * L) = (1 / 400 : ℝ) * (ε_f / L) by ring,
        show ε_f / (20 * L) = (1 / 20 : ℝ) * (ε_f / L) by ring]
    have htr := abs_add_le (Real.log (a0 / A1) - x) (x + δ_a)
    rw [show Real.log (a0 / A1) - x + (x + δ_a) = Real.log (a0 / A1) + δ_a by ring, hx_plus] at htr
    have hsum : 2 * x ^ 2 + ε_f / (20 * L) ≤ ε_f * c / (10 * L) := by
      have h1 : ε_f / (10 * L) ≤ ε_f * c / (10 * L) := div_le_div_of_nonneg_right (by nlinarith only [hc1, hεf0]) (by positivity)
      linarith only [hx2, h1, show ε_f / (20 * L) + ε_f / (20 * L) = ε_f / (10 * L) by ring]
    linarith only [htr, hlogx, ha0_rat, hsum]
  have hqa0_close : |q * a0 / 2 - L| ≤ ε_f * L / 4 := by
    have hrew : q * a0 / 2 - L = q / 2 - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a := by rw [← hlogA1]; linarith only [hqa0_id]
    rw [hrew]
    have hC := (div_le_iff₀ hL_pos).mp hC0_L; have hll := (div_le_iff₀ hL_pos).mp hlogL_div
    have hq2 : q / 2 ≤ 1 := by nlinarith only [hq_hi, hp_pos, hp_sm]
    have htr1 := abs_add_le (q / 2 - (Real.log (2 / c) + 2 * Real.log L) + 1) δ_a
    have htr2 := abs_add_le (q / 2 - (Real.log (2 / c) + 2 * Real.log L)) 1
    have htr3 := abs_sub (q / 2) (Real.log (2 / c) + 2 * Real.log L)
    have htr4 := abs_add_le (Real.log (2 / c)) (2 * Real.log L)
    rw [abs_of_pos one_pos] at htr2; rw [abs_of_pos (by positivity : 0 < q / 2)] at htr3; rw [abs_of_pos (by positivity : 0 < 2 * Real.log L)] at htr4
    nlinarith only [htr1, htr2, htr3, htr4, hq2, hC, hll, hδa_abs, hL1000, hεf0, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0]
  have h20_L : (20 : ℝ) / L ≤ ε_f / 1000 :=
    le_trans (div_le_div_of_nonneg_right (by linarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0]) hL_pos.le) hC0_L
  exact ⟨hL1000, hp_sm, hq_lo, hq_hi, ha0_bounds.1, ha0_bounds.2, hlog_err, hqa0_close, hlogL_div, h20_L⟩

/-- **Exact Upper Bound on `E[I_{α_+}]` Along an `alpha0Seq` Fractional-Part Window:**
For `1 ≤ c ≤ 4`, `0 < u < v < 1`, and `γ > 0`, eventually whenever `Int.fract (alpha0Seq c n) ∈ [u, v]`,
we have `alphaPlus c n = ⌊alpha0Seq c n⌋₊` and `E[I_{α_+}] ≤ n^(v + γ)`. -/
private lemma alpha0Seq_indepSet_exp_upper {c u v γ : ℝ}
    (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hu0 : 0 < u) (huv : u < v) (hv1 : v < 1) (hγ0 : 0 < γ) :
    ∀ᶠ n : ℕ in atTop,
      u ≤ Int.fract (alpha0Seq c n) → Int.fract (alpha0Seq c n) ≤ v →
      gnpExp n (c / Real.log (n : ℝ)) (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
        ≤ (n : ℝ) ^ (v + γ) := by
  have hc0 : 0 < c := by linarith
  set ε_f : ℝ := min (min (u / 4) ((1 - v) / 4)) (γ / 4)
  have hεf0 : 0 < ε_f := by positivity
  have hεf_le : ε_f ≤ 1 / 4 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith only [huv, hv1]))
  have hlog6 : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 6 one_ne_zero).comp tendsto_natCast_atTop_atTop
    filter_upwards [h1.eventually (Iio_mem_nhds one_pos), eventually_ge_atTop 2] with n hlt hn2
    exact ((div_lt_one (Nat.cast_pos.mpr (by omega : 0 < n))).mp (by simpa using hlt)).le
  filter_upwards [eventually_ge_atTop 100, alpha0Seq_balance_estimates hc1 hc4 hεf0 hεf_le,
    hlog6, alphaPlus_spec_eventually hc0, alphaPlus_asymptotics_eventually hc0,
    (tendsto_omegaSeq_atTop hc0).eventually_gt_atTop 2]
    with n hn100 hbal hlog6n hspec hasym hω2 hf_lo hf_hi
  rcases hbal with ⟨hL1000, hp_sm, hq_lo, hq_hi, ha0_lo, ha0_hi, hlog_err, hqa0_close, hlogL_div, h20_L⟩
  set L := Real.log (n : ℝ); set p := c / L; set q := -Real.log (1 - p)
  set A1 := (2 / c) * L ^ 2; set a0 := alpha0Seq c n; set a := Nat.floor a0; set f := Int.fract a0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := by linarith
  have hp_pos : 0 < p := div_pos hc0 hL_pos
  have h1p_pos : 0 < 1 - p := by linarith
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  have hA1_pos : 0 < A1 := by positivity
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have ha0_pos : 0 < a0 := lt_of_lt_of_le (by positivity) ha0_lo
  have ha_ge10 : 10 ≤ a := by
    have h1 : (20 : ℝ) ≤ A1 := by
      have h2c : 1 / 2 ≤ 2 / c := (le_div_iff₀ hc0).mpr (by linarith)
      have hL2 : (1000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1000]
      dsimp only [A1]; nlinarith only [h2c, hL2]
    exact_mod_cast (show (10 : ℝ) ≤ (a : ℝ) by linarith only [Nat.lt_floor_add_one a0, ha0_lo, h1])
  have ha1_le_half : a + 1 ≤ n / 2 := by
    have h1 : ((a + 1 : ℕ) : ℝ) ≤ 4 * L ^ 2 := by
      have h2c : 2 / c ≤ 2 := (div_le_iff₀ hc0).mpr (by linarith)
      have hL2 : (1000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1000]
      have ha_le : (a : ℝ) ≤ a0 := Nat.floor_le ha0_pos.le
      push_cast; dsimp only [A1] at ha0_hi; nlinarith only [ha_le, ha0_hi, h2c, hL2]
    have h2 : 4 * L ^ 2 ≤ (n : ℝ) / 4 := by
      have hL2 : (1000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1000]
      have hL4 : (16 : ℝ) ≤ L ^ 4 := by nlinarith only [hL2, show L ^ 4 = (L ^ 2) ^ 2 by ring]
      nlinarith only [hlog6n, hL4, show L ^ 6 = L ^ 2 * L ^ 4 by ring]
    have h3 : ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := le_trans h1 h2
    have h4 : (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod n 2; have hmod := Nat.mod_lt n (by norm_num : 0 < 2)
      have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      have hR : 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdm
      have hmR : ((n % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hmod
      linarith only [hR, hmR, hnR]
    exact_mod_cast le_trans h3 h4
  have hlog_EI : ∀ b : ℕ, 10 ≤ b → b ≤ a + 1 →
      (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) - (b : ℝ) ^ 2 / (n : ℝ) - Real.log (4 * (b : ℝ)) - 2
        ≤ Real.log (gnpExp n p (fun G => (indepSetCount G b : ℝ))) ∧
      Real.log (gnpExp n p (fun G => (indepSetCount G b : ℝ)))
        ≤ (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) + 2 :=
    fun b hb10 hb_le => gnpExp_indepSet_log_stirling_bounds hn100 hb10 (le_trans hb_le ha1_le_half) (by linarith only [hp_sm])
  have hf_eq : (a : ℝ) = a0 - f := by
    have hfl : (a : ℝ) = ((⌊a0⌋ : ℤ) : ℝ) := by exact_mod_cast (Int.natCast_floor_eq_floor ha0_pos.le)
    dsimp only [f, Int.fract]; linarith only [hfl]
  have ha_ub : (a : ℝ) ≤ (5 / 4 : ℝ) * A1 := le_trans (Nat.floor_le ha0_pos.le) ha0_hi
  have ha1_ub : ((a + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A1 := by
    have h1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * A1 := by
      dsimp only [A1]
      have h2c : 1 / 2 ≤ 2 / c := (le_div_iff₀ hc0).mpr (by linarith)
      have hL2 : (1000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1000]
      nlinarith only [h2c, hL2]
    push_cast; linarith only [ha_ub, h1]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have h20_le : (20 : ℝ) ≤ ε_f * L / 1000 := by
    have := (div_le_iff₀ hL_pos).mp h20_L; linarith only [this]
  have hEI_a_ge1 : 1 ≤ gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
    have hlo := (hlog_EI a ha_ge10 (Nat.le_succ a)).1
    have hlog_ge : Real.log (a : ℝ) ≤ Real.log a0 := Real.log_le_log ha_pos (Nat.floor_le ha0_pos.le)
    have hbr_ge : q * f / 2 - ε_f * c / (10 * L) ≤ L - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2 := by
      have h1 := (abs_le.mp hlog_err).1
      have h2 : q * (a0 - 1) / 2 - q * ((a : ℝ) - 1) / 2 = q * f / 2 := by rw [hf_eq]; ring
      linarith only [h1, h2, hlog_ge]
    have hqa_ge : (1 - ε_f / 2) * L ≤ (a : ℝ) * q / 2 := by
      have h1 := (abs_le.mp hqa0_close).1
      have hq2 : q / 2 ≤ ε_f * L / 4 := by
        have : q / 2 ≤ 1 := by nlinarith only [hq_hi, hp_pos, hp_sm]
        linarith only [h20_le, this]
      nlinarith only [Nat.lt_floor_add_one a0, hq_pos, h1, hq2]
    have ha_qf : (u - ε_f) * L ≤ (a : ℝ) * (q * f / 2) := by
      have hm := mul_le_mul hqa_ge hf_lo hu0.le (by positivity)
      nlinarith only [hm, show (a : ℝ) * q / 2 * f = (a : ℝ) * (q * f / 2) by ring, show u ≤ 1 by linarith, show 0 ≤ ε_f * L by positivity]
    have ha_err : (a : ℝ) * (ε_f * c / (10 * L)) ≤ ε_f * L / 2 := by
      have hm := mul_le_mul_of_nonneg_right ha_ub (by positivity : 0 ≤ ε_f * c / (10 * L))
      have hcan : (5 / 4 : ℝ) * A1 * (ε_f * c / (10 * L)) = (1 / 4 : ℝ) * (ε_f * L) := by dsimp only [A1]; field_simp [hc0.ne', hL_pos.ne']; norm_num
      linarith only [hm, hcan, show 0 ≤ ε_f * L by positivity]
    have ha2_n : (a : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have h1 : (a : ℝ) ≤ 3 * L ^ 2 := by have : 2 / c ≤ 2 := (div_le_iff₀ hc0).mpr (by linarith); dsimp only [A1] at ha_ub; nlinarith only [ha_ub, this, pow_pos hL_pos 2]
      have h2 : (a : ℝ) ^ 2 ≤ 9 * L ^ 4 := by nlinarith only [h1, Nat.cast_nonneg (α := ℝ) a]
      have hL2 : (9 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1000]
      have h3 : 9 * L ^ 4 ≤ L ^ 6 := by nlinarith only [hL2, pow_pos hL_pos 4, show L ^ 6 = L ^ 4 * L ^ 2 by ring]
      linarith only [h2, h3, hlog6n]
    have hlog4a : Real.log (4 * (a : ℝ)) + 3 ≤ ε_f * L / 2 := by
      have h1 : 4 * (a : ℝ) ≤ 10 * L ^ 2 := by have : 2 / c ≤ 2 := (div_le_iff₀ hc0).mpr (by linarith); dsimp only [A1] at ha_ub; nlinarith only [ha_ub, this, pow_pos hL_pos 2]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (pow_pos hL_pos 2).ne', Real.log_pow] at h2; push_cast at h2
      have hlog10 : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
      have hll := (div_le_iff₀ hL_pos).mp hlogL_div
      linarith only [h2, hlog10, h20_le, hll, show 0 ≤ ε_f * L by positivity]
    have hε_u : 3 * ε_f ≤ u := by
      have h1 : ε_f ≤ u / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith only [h1, hεf0]
    have hlog_nn : 0 ≤ Real.log (gnpExp n p (fun G => (indepSetCount G a : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_left hbr_ge (Nat.cast_nonneg a)
      rw [mul_sub] at hm
      have h0 : 0 ≤ (u - 2 * ε_f) * L := mul_nonneg (by linarith only [hε_u, hεf0]) hL_pos.le
      linarith only [hlo, hm, ha_qf, ha_err, ha2_n, hlog4a, h0]
    have hEI_pos : 0 < gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
      rw [gnpExp_indepSetCount]
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (le_trans (Nat.le_succ a) (le_trans ha1_le_half (Nat.div_le_self n 2))))) (pow_pos h1p_pos _)
    rw [← Real.exp_log hEI_pos]; exact Real.one_le_exp hlog_nn
  have hEI_a1_lt : gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ)) < (omegaSeq c n)⁻¹ := by
    have hhi := (hlog_EI (a + 1) (le_trans ha_ge10 (Nat.le_succ a)) le_rfl).2
    have hlog_le : Real.log a0 ≤ Real.log ((a + 1 : ℕ) : ℝ) := Real.log_le_log ha0_pos (by push_cast; exact (Nat.lt_floor_add_one a0).le)
    have hbr_le : L - Real.log ((a + 1 : ℕ) : ℝ) + 1 - q * (((a + 1 : ℕ) : ℝ) - 1) / 2 ≤ -q * (1 - f) / 2 + ε_f * c / (10 * L) := by
      have h1 := (abs_le.mp hlog_err).2
      have h2 : q * (((a + 1 : ℕ) : ℝ) - 1) / 2 - q * (a0 - 1) / 2 = q * (1 - f) / 2 := by push_cast; rw [hf_eq]; ring
      linarith only [h1, h2, hlog_le]
    have hqa1_ge : (1 - ε_f / 2) * L ≤ ((a + 1 : ℕ) : ℝ) * q / 2 := by
      have h1 := (abs_le.mp hqa0_close).1
      have h2 : a0 ≤ ((a + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one a0).le
      nlinarith only [h1, h2, hq_pos, show 0 ≤ ε_f * L by positivity]
    have ha1_qf : ((1 - v) - ε_f) * L ≤ ((a + 1 : ℕ) : ℝ) * (q * (1 - f) / 2) := by
      have hm := mul_le_mul hqa1_ge (show 1 - v ≤ 1 - f by linarith only [hf_hi]) (by linarith only [hv1]) (by positivity)
      nlinarith only [hm, show ((a + 1 : ℕ) : ℝ) * q / 2 * (1 - f) = ((a + 1 : ℕ) : ℝ) * (q * (1 - f) / 2) by ring, show 1 - v ≤ 1 by linarith only [hu0, huv], show 0 ≤ ε_f * L by positivity]
    have ha1_err : ((a + 1 : ℕ) : ℝ) * (ε_f * c / (10 * L)) ≤ ε_f * L / 2 := by
      have hm := mul_le_mul_of_nonneg_right ha1_ub (by positivity : 0 ≤ ε_f * c / (10 * L))
      have hcan : (3 / 2 : ℝ) * A1 * (ε_f * c / (10 * L)) = (3 / 10 : ℝ) * (ε_f * L) := by dsimp only [A1]; field_simp [hc0.ne', hL_pos.ne']
      linarith only [hm, hcan, show 0 ≤ ε_f * L by positivity]
    have hε_1v : 4 * ε_f ≤ 1 - v := by
      have h1 : ε_f ≤ (1 - v) / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith only [h1]
    have h2_sm : (2 : ℝ) ≤ ε_f * L / 4 := by linarith only [h20_le]
    have hlog_neg : Real.log (gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ))) ≤ -((1 - v) / 4) * L := by
      have hm := mul_le_mul_of_nonneg_left hbr_le (Nat.cast_nonneg (a + 1))
      rw [show ((a + 1 : ℕ) : ℝ) * (-q * (1 - f) / 2 + ε_f * c / (10 * L))
        = -(((a + 1 : ℕ) : ℝ) * (q * (1 - f) / 2)) + ((a + 1 : ℕ) : ℝ) * (ε_f * c / (10 * L)) by ring] at hm
      have h0 : ((1 - v) / 4) * L ≤ ((1 - v) - 2 * ε_f) * L := mul_le_mul_of_nonneg_right (by linarith only [hε_1v, hεf0]) hL_pos.le
      linarith only [hhi, hm, ha1_qf, ha1_err, h2_sm, h0]
    have hlogω_lt : Real.log (omegaSeq c n) < ((1 - v) / 4) * L := by
      have hω_le : omegaSeq c n ≤ Real.log L := by
        unfold omegaSeq; exact min_le_left _ _
      have h1 : Real.log (omegaSeq c n) ≤ Real.log L :=
        le_trans (Real.log_le_log (by linarith only [hω2]) hω_le) (by linarith only [Real.log_le_sub_one_of_pos hlogL_pos])
      have hll := (div_le_iff₀ hL_pos).mp hlogL_div
      have h2 : ε_f * L ≤ ((1 - v) / 4) * L := mul_le_mul_of_nonneg_right (by linarith only [hε_1v]) hL_pos.le
      linarith only [h1, hll, h2, show 0 < ε_f * L by positivity]
    have hEI1_pos : 0 < gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ)) := by
      rw [gnpExp_indepSetCount]
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (le_trans ha1_le_half (Nat.div_le_self n 2)))) (pow_pos h1p_pos _)
    rw [← Real.exp_log hEI1_pos, ← Real.exp_log (inv_pos.mpr (by linarith only [hω2] : 0 < omegaSeq c n)), Real.log_inv]
    exact Real.exp_lt_exp.mpr (by linarith only [hlog_neg, hlogω_lt])
  -- Monotonicity of `E[I_b]` for `q * b ≥ 1.5 * L` forces `alphaPlus c n = a`:
  have hdec : ∀ b : ℕ, (1.5 : ℝ) * L ≤ q * (b : ℝ) → b + 1 ≤ n →
      gnpExp n p (fun G => (indepSetCount G (b + 1) : ℝ)) ≤ gnpExp n p (fun G => (indepSetCount G b : ℝ)) := by
    intro b hqb hbn; rw [gnpExp_indepSetCount, gnpExp_indepSetCount]
    have hch : (n.choose (b + 1) : ℝ) = ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (n.choose b : ℝ) := by
      have hR : ((n.choose (b + 1) : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) = ((n.choose b : ℕ) : ℝ) * ((n - b : ℕ) : ℝ) := by
        exact_mod_cast (by linarith only [Nat.choose_succ_right_eq n b] : n.choose (b + 1) * (b + 1) = n.choose b * (n - b))
      field_simp [show ((b + 1 : ℕ) : ℝ) ≠ 0 by positivity]; linarith only [hR]
    have hpow : (1 - p) ^ ((b + 1).choose 2) = (1 - p) ^ b * (1 - p) ^ (b.choose 2) := by
      rw [show (b + 1).choose 2 = b + b.choose 2 by simpa [Nat.choose_one_right] using Nat.choose_succ_succ b 1, pow_add]
    rw [hch, hpow]
    have hfac1 : ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b ≤ 1 := by
      have h1 : ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le b)
        nlinarith only [show ((n - b : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.sub_le n b, this]
      have h2 : (1 - p) ^ b ≤ 1 / (n : ℝ) := by
        rw [← Real.exp_log (pow_pos h1p_pos b), Real.log_pow, show (b : ℝ) * Real.log (1 - p) = -q * (b : ℝ) by dsimp only [q]; ring]
        calc Real.exp (-q * (b : ℝ)) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith only [hqb, hL_pos])
          _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
      calc ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul h1 h2 (pow_nonneg h1p_pos.le _) hn_pos.le
        _ = 1 := by field_simp [hn_pos.ne']
    have hnn : 0 ≤ (n.choose b : ℝ) * (1 - p) ^ (b.choose 2) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1p_pos.le _)
    calc ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (n.choose b : ℝ) * ((1 - p) ^ b * (1 - p) ^ (b.choose 2))
        = (((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b) * ((n.choose b : ℝ) * (1 - p) ^ (b.choose 2)) := by ring
      _ ≤ 1 * ((n.choose b : ℝ) * (1 - p) ^ (b.choose 2)) := mul_le_mul_of_nonneg_right hfac1 hnn
      _ = (n.choose b : ℝ) * (1 - p) ^ (b.choose 2) := one_mul _
  have hdec_chain : ∀ b₁ b₂ : ℕ, (1.5 : ℝ) * L ≤ q * (b₁ : ℝ) → b₁ ≤ b₂ → b₂ ≤ n →
      gnpExp n p (fun G => (indepSetCount G b₂ : ℝ)) ≤ gnpExp n p (fun G => (indepSetCount G b₁ : ℝ)) := by
    intro b₁ b₂ hq1 h12 h2n; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    induction d with
    | zero => simp
    | succ d ih =>
      have hqb : (1.5 : ℝ) * L ≤ q * ((b₁ + d : ℕ) : ℝ) := by
        nlinarith only [hq1, show (b₁ : ℝ) ≤ ((b₁ + d : ℕ) : ℝ) by exact_mod_cast Nat.le_add_right b₁ d, hq_pos]
      have hstep_le : b₁ + d + 1 ≤ n := by simpa [Nat.add_assoc] using h2n
      exact le_trans (hdec (b₁ + d) hqb hstep_le) (ih (Nat.le_add_right b₁ d) (Nat.le_of_succ_le hstep_le))
  have hap_eq : alphaPlus c n = a := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      have hqa1 : (1.5 : ℝ) * L ≤ q * ((a + 1 : ℕ) : ℝ) := by
        have h1 := (abs_le.mp hqa0_close).1
        have h2 : a0 ≤ ((a + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one a0).le
        nlinarith only [h1, h2, hq_pos, hεf_le, hL_pos]
      linarith only [hdec_chain (a + 1) (alphaPlus c n) hqa1 hgt hspec.1, hspec.2.1, hEI_a1_lt]
    · by_contra hlt; push Not at hlt
      have hqp_ap : (1.5 : ℝ) * L ≤ q * ((alphaPlus c n + 1 : ℕ) : ℝ) := by
        have h1 : (1.8 : ℝ) * L ≤ q * (alphaPlus c n : ℝ) := hasym.2.2.2.2.1
        nlinarith only [h1, show (alphaPlus c n : ℝ) ≤ ((alphaPlus c n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ _, hq_pos, hL_pos]
      have hω1 : (omegaSeq c n)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by linarith only [hω2])]; linarith only [hω2]
      linarith only [hdec_chain (alphaPlus c n + 1) a hqp_ap hlt (le_trans (Nat.le_succ a) (le_trans ha1_le_half (Nat.div_le_self n 2))), hEI_a_ge1, hspec.2.2, hω1]
  rw [hap_eq]
  have hhi := (hlog_EI a ha_ge10 (Nat.le_succ a)).2
  have hEI_pos : 0 < gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
    rw [gnpExp_indepSetCount]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (le_trans (Nat.le_succ a) (le_trans ha1_le_half (Nat.div_le_self n 2))))) (pow_pos h1p_pos _)
  rw [← Real.exp_log hEI_pos, Real.rpow_def_of_pos hn_pos]
  refine Real.exp_le_exp.mpr ?_
  have hlog_diff : Real.log a0 - Real.log (a : ℝ) ≤ 2 / (a : ℝ) := by
    rw [← Real.log_div ha0_pos.ne' ha_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha0_pos ha_pos)
    have h2 : a0 / (a : ℝ) - 1 = f / (a : ℝ) := by
      have hfa : a0 - (a : ℝ) = f := by linarith only [hf_eq]
      field_simp [ha_pos.ne']; linarith only [hfa]
    linarith only [h1, h2, div_le_div_of_nonneg_right (show f ≤ 2 by linarith only [hf_hi, hv1]) (Nat.cast_nonneg a)]
  have hbr_ub : L - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2 ≤ q * f / 2 + 2 / (a : ℝ) + ε_f * c / (10 * L) := by
    have h1 := (abs_le.mp hlog_err).2
    have h2 : q * (a0 - 1) / 2 - q * ((a : ℝ) - 1) / 2 = q * f / 2 := by rw [hf_eq]; ring
    linarith only [h1, h2, hlog_diff]
  have ha_qf_ub : (a : ℝ) * (q * f / 2) ≤ (v + ε_f / 4) * L := by
    have hqa_le : (a : ℝ) * q / 2 ≤ (1 + ε_f / 4) * L := by
      have h1 := (abs_le.mp hqa0_close).2
      nlinarith only [Nat.floor_le ha0_pos.le, hq_pos, h1]
    have hm := mul_le_mul hqa_le hf_hi (by linarith only [hu0, hf_lo]) (by positivity)
    nlinarith only [hm, show (a : ℝ) * q / 2 * f = (a : ℝ) * (q * f / 2) by ring, hv1, show 0 ≤ ε_f * L by positivity]
  have ha_err : (a : ℝ) * (ε_f * c / (10 * L)) ≤ ε_f * L / 2 := by
    have hm := mul_le_mul_of_nonneg_right ha_ub (by positivity : 0 ≤ ε_f * c / (10 * L))
    have hcan : (5 / 4 : ℝ) * A1 * (ε_f * c / (10 * L)) = (1 / 4 : ℝ) * (ε_f * L) := by dsimp only [A1]; field_simp [hc0.ne', hL_pos.ne']; norm_num
    linarith only [hm, hcan, show 0 ≤ ε_f * L by positivity]
  have h4_le : (4 : ℝ) ≤ ε_f * L / 4 := by linarith only [h20_le]
  have hε_γ : 4 * ε_f ≤ γ := by
    have h1 : ε_f ≤ γ / 4 := min_le_right _ _
    linarith only [h1]
  have hm := mul_le_mul_of_nonneg_left hbr_ub (Nat.cast_nonneg a)
  have ha_2a : (a : ℝ) * (2 / (a : ℝ)) = 2 := by field_simp [ha_pos.ne']
  have hrew : (a : ℝ) * (q * f / 2 + 2 / (a : ℝ) + ε_f * c / (10 * L)) = (a : ℝ) * (q * f / 2) + (a : ℝ) * (2 / (a : ℝ)) + (a : ℝ) * (ε_f * c / (10 * L)) := by ring
  have hεL : 4 * ε_f * L ≤ γ * L := mul_le_mul_of_nonneg_right hε_γ hL_pos.le
  dsimp only [L] at hhi ha_qf_ub ha_err h4_le hεL hL_pos ⊢
  linarith only [hhi, hm, hrew, ha_qf_ub, ha_2a, ha_err, h4_le, hεL]

/-- **Theorem 1.3(4) Exact Natural-Density `2 - 4 / c - δ` Variance-Ratio Divergence for `2 < c ≤ 4`:**
Using exact equidistribution of `alpha0Seq c`, for every `c ∈ (2, 4]` and `0 < δ < 2 - 4 / c`,
the explicit phase set `S n := (δ / 2) ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ 2 - 4 / c - δ / 2`
has **exact natural density `2 - 4 / c - δ`**, and along `S` the variance ratio
`gnpVar / gnpExp^2` of `Z_{≤ α_+}` exceeds `n^(δ / 8)` and diverges to `+∞`. -/
theorem main_thm_1_3_part4_explicit_exact_density_gnp {c δ : ℝ} (hc2 : 2 < c) (hc4 : c ≤ 4)
    (hδ0 : 0 < δ) (hδ_lt : δ < 2 - 4 / c)
    {C_off : ℕ} {k : ℕ → ℕ}
    (hk_near : ∀ᶠ n : ℕ in atTop,
      K_trunc_gnp c n ≤ k n + C_off ∧ k n ≤ K_trunc_gnp c n + C_off) :
    let S : ℕ → Prop := fun n =>
      δ / 2 ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ 2 - 4 / c - δ / 2
    Tendsto (fun N₀ : ℕ => (((Finset.Icc 1 N₀).filter S).card : ℝ) / (N₀ : ℝ))
      atTop (nhds (2 - 4 / c - δ)) ∧
    (∀ᶠ n : ℕ in atTop,
      S n →
      let p := c / Real.log (n : ℝ)
      let Z := fun G : SimpleGraph (Fin n) =>
        (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
      (n : ℝ) ^ (δ / 8) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2) ∧
    (∀ B : ℝ, ∀ᶠ n : ℕ in atTop,
      S n →
      let p := c / Real.log (n : ℝ)
      let Z := fun G : SimpleGraph (Fin n) =>
        (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
      B ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2) := by
  intro S
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  set u : ℝ := δ / 2
  set v : ℝ := 2 - 4 / c - δ / 2
  have hu0 : 0 < u := by positivity
  have huv : u < v := by dsimp only [u, v]; linarith
  have hv1 : v < 1 := by
    have h4c : 1 ≤ 4 / c := (one_le_div hc0).mpr hc4
    dsimp only [v]; linarith
  have hdens : Tendsto (fun N₀ : ℕ => (((Finset.Icc 1 N₀).filter S).card : ℝ) / (N₀ : ℝ))
      atTop (nhds (2 - 4 / c - δ)) := by
    have h := alpha0Seq_fract_equidistribution hc0 hu0.le huv.le hv1.le
    rw [show v - u = 2 - 4 / c - δ by dsimp only [u, v]; ring] at h
    exact h
  have hpoly : ∀ᶠ n : ℕ in atTop,
      S n →
      let p := c / Real.log (n : ℝ)
      let Z := fun G : SimpleGraph (Fin n) =>
        (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
      (n : ℝ) ^ (δ / 8) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2 := by
    have hpart4 := (main_thm_1_3_part4_ratio_gnp hc2 hk_near).2 (δ / 8) (by positivity)
    have hEI := alpha0Seq_indepSet_exp_upper hc1 hc4 hu0 huv hv1 (show 0 < δ / 4 by positivity)
    filter_upwards [hpart4, hEI, alphaPlus_spec_eventually hc0,
      (tendsto_omegaSeq_atTop hc0).eventually_gt_atTop 2, eventually_ge_atTop 2]
      with n h4 hE hspec hω2 hn2 hSn
    dsimp only at h4 ⊢
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hEa_pos : 0 < gnpExp n (c / Real.log (n : ℝ)) (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) :=
      lt_of_lt_of_le (inv_pos.mpr (by linarith)) hspec.2.1
    have hEa_le : gnpExp n (c / Real.log (n : ℝ)) (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
        ≤ (n : ℝ) ^ (v + δ / 4) := hE hSn.1 hSn.2
    have hstep : (n : ℝ) ^ (δ / 8)
        ≤ (n : ℝ) ^ (2 - 4 / c - δ / 8)
            / gnpExp n (c / Real.log (n : ℝ)) (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) := by
      calc (n : ℝ) ^ (δ / 8)
          = (n : ℝ) ^ (2 - 4 / c - δ / 8) / (n : ℝ) ^ (v + δ / 4) := by
              rw [← Real.rpow_sub hn_pos]; congr 1; dsimp only [v]; ring
        _ ≤ (n : ℝ) ^ (2 - 4 / c - δ / 8)
              / gnpExp n (c / Real.log (n : ℝ)) (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hEa_pos hEa_le
    exact le_trans hstep h4
  refine ⟨hdens, hpoly, fun B => ?_⟩
  have htop : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ / 8)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < δ / 8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpoly, htop.eventually_ge_atTop B] with n hn hBn hSn
  exact le_trans hBn (hn hSn)

end ChiGnpE2E
