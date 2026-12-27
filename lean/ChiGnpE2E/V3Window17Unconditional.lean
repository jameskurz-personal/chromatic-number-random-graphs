module

public import ChiGnpE2E.V3Unexposed
public import ChiGnpE2E.V3PhaseDensity
import Mathlib.Tactic

/-!
# Theorem 1.6(a) (small supply) and Theorem 1.6(b), without test hypotheses

Every statement here is about the chromatic number of the actual random graph.
`v3GraphLaw false n p` is the law of `G(n, p)`, and `v3GraphLaw true n p` is the
law of `G(n, ⌊p * n.choose 2⌋)`. The centre `v3ZCenter n p`, the scale
`v3Sigma n p` and all the colour sequences below do not depend on the model.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Theorem 1.6(a), small supply -/

/-- The one-layer law with the common linear centre. -/
theorem v3_one_layer_law {p : ℕ → ℝ} (hp : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log n ∧ p n * Real.log n ≤ 4)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n : ℕ in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / Real.log n ^ 4)
    (fixed : Bool) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => v3GraphLaw fixed n (p n) (V3LayerMiss (p n) ε)) l (𝓝 0) :=
  v3_layer_of_window_tests (v3_regime_one_four hp) hl hμ (v3_window_tests hp hl hμ) fixed ε hε

/-- **Theorem 1.6(a), the small-supply half.** Let `1 ≤ p ln n ≤ 4`, and let `l` be any
subsequence filter along which `μ ≤ √n / (ln n)⁴`. In both models, with the same centre:
`σ → 0` gives two consecutive colours, `σ → t` gives the rounded normal law, `σ → ∞`
gives the Gaussian law, and concentration on boundedly many integers holds iff `σ → 0`. -/
theorem v3_theorem_1_6a_small_supply {p : ℕ → ℝ}
    (hp : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log n ∧ p n * Real.log n ≤ 4)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n : ℕ in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / Real.log n ^ 4) (fixed : Bool) :
    (Tendsto (fun n => v3Sigma n (p n)) l (𝓝 0) →
      Tendsto (fun n => v3GraphLaw fixed n (p n) (fun G =>
        v3Chi G ≠ v3FirstColor n (p n) ∧ v3Chi G ≠ v3FirstColor n (p n) + 1)) l (𝓝 0)) ∧
    (∀ t u : ℝ, 0 < t → Tendsto (fun n => v3Sigma n (p n)) l (𝓝 t) →
      Tendsto (fun n => v3ZCenter n (p n) - (⌊v3ZCenter n (p n)⌋ : ℤ)) l (𝓝 u) → ∀ j : ℤ,
      Tendsto (fun n => v3GraphLaw fixed n (p n) (fun G => v3Chi G - ⌊v3ZCenter n (p n)⌋ ≤ j)) l
        (𝓝 (stdNormalCDF ((j - u) / t)))) ∧
    (Tendsto (fun n => v3Sigma n (p n)) l atTop → ∀ x : ℝ,
      Tendsto (fun n => v3GraphLaw fixed n (p n)
        (fun G => ((v3Chi G : ℝ) - v3ZCenter n (p n)) / v3Sigma n (p n) ≤ x)) l (𝓝 (stdNormalCDF x))) ∧
    ((∃ k : ℕ, ∃ S : ℕ → Finset ℤ, (∀ᶠ n in l, (S n).card ≤ k) ∧
      Tendsto (fun n => v3GraphLaw fixed n (p n) (fun G => v3Chi G ∉ S n)) l (𝓝 0)) ↔
      Tendsto (fun n => v3Sigma n (p n)) l (𝓝 0)) := by
  have hr := v3_regime_one_four hp
  have ht : V3WindowTests p l := v3_window_tests hp hl hμ
  exact ⟨fun hs => v3_two_point_of_window_tests hr hl hμ ht hs fixed,
    fun t u h0 hs hu j => v3_rounded_of_window_tests hr hl hμ ht h0 hs hu fixed j,
    fun hs x => v3_gaussian_of_window_tests hr hl hμ ht hs fixed x,
    v3_bounded_iff_of_window_tests hr hl hμ ht fixed⟩

/-- No concentration on boundedly many integers when `σ` stays away from zero. -/
theorem v3_no_bounded_concentration_small_supply {p : ℕ → ℝ}
    (hp : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log n ∧ p n * Real.log n ≤ 4)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (hμ : ∀ᶠ n : ℕ in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / Real.log n ^ 4)
    {d : ℝ} (hd : 0 < d) (hw : ∀ᶠ n in l, d ≤ v3Sigma n (p n)) (fixed : Bool) :
    ¬ ∃ k : ℕ, ∃ S : ℕ → Finset ℤ, (∀ᶠ n in l, (S n).card ≤ k) ∧
      Tendsto (fun n => v3GraphLaw fixed n (p n) (fun G => v3Chi G ∉ S n)) l (𝓝 0) := by
  rintro ⟨k, S, hS, h⟩
  exact v3_unbounded_of_window_tests (v3_regime_one_four hp) hl hμ (v3_window_tests hp hl hμ) hd hw fixed k S hS h

/-! ### The critical window -/

theorem v3_crit_narrow (A : ℝ) : ∀ᶠ n : ℕ in atTop, 1 ≤ critP A n * Real.log n ∧ critP A n * Real.log n ≤ 4 := by
  have hLL : Tendsto (fun n => Real.log (v3L n) / v3L n) atTop (𝓝 0) := by
    simpa [Function.comp_def, v3L] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_nat_atTop
  have h := (hLL.const_mul A).const_add 2
  rw [mul_zero, add_zero] at h
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := tendsto_log_nat_atTop
  filter_upwards [h.eventually (Icc_mem_nhds (show (1 : ℝ) < 2 by norm_num) (show (2 : ℝ) < 4 by norm_num)),
    hL.eventually_gt_atTop 0] with n hn h0
  have : critP A n * Real.log n = 2 + A * (Real.log (v3L n) / v3L n) := by
    unfold critP v3L
    rw [div_mul_cancel₀ _ h0.ne', mul_div_assoc]
  rw [this]; exact hn

/-- The first of the two colours in the critical window, common to both models. -/
noncomputable def v3CritColor (A : ℝ) (n : ℕ) : ℤ :=
  if v3Mu n (critP A n) (v3ACut n (critP A n)) ≤ Real.sqrt n / v3L n ^ 4 then v3FirstColor n (critP A n)
  else ⌊v3Z0 n (critP A n) + 1 / 2⌋

/-- Two-point concentration in the critical window along every filter on which `σ → 0`,
with no condition on the supply. -/
theorem v3_crit_two_point {A : ℝ} {l : Filter ℕ} (hl : l ≤ atTop)
    (hs : Tendsto (fun n => v3Sigma n (critP A n)) l (𝓝 0)) (fixed : Bool) :
    Tendsto (fun n => v3GraphLaw fixed n (critP A n) (fun G =>
      v3Chi G ≠ v3CritColor A n ∧ v3Chi G ≠ v3CritColor A n + 1)) l (𝓝 0) := by
  have hp : V3Narrow (critP A) := v3_crit_narrow A
  let W : Set ℕ := {n | v3Mu n (critP A n) (v3ACut n (critP A n)) ≤ Real.sqrt n / v3L n ^ 4}
  have h1 : Tendsto (fun n => v3GraphLaw fixed n (critP A n) (fun G =>
      v3Chi G ≠ v3CritColor A n ∧ v3Chi G ≠ v3CritColor A n + 1)) (l ⊓ 𝓟 W) (𝓝 0) := by
    have hle : l ⊓ 𝓟 W ≤ l := inf_le_left
    have hW : ∀ᶠ n in l ⊓ 𝓟 W, n ∈ W := eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
    refine (v3_two_point_of_window_tests (v3_crit_regime A) (hle.trans hl) hW
      (v3_window_tests hp (hle.trans hl) hW) (hs.mono_left hle) fixed).congr' ?_
    filter_upwards [hW] with n hn
    have : v3CritColor A n = v3FirstColor n (critP A n) := ite_eq_left hn
    rw [this]
  have h2 : Tendsto (fun n => v3GraphLaw fixed n (critP A n) (fun G =>
      v3Chi G ≠ v3CritColor A n ∧ v3Chi G ≠ v3CritColor A n + 1)) (l ⊓ 𝓟 Wᶜ) (𝓝 0) := by
    have hle : l ⊓ 𝓟 Wᶜ ≤ l := inf_le_left
    have hW : ∀ᶠ n in l ⊓ 𝓟 Wᶜ, n ∉ W := eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
    refine (v3_unexposed_two_point hp (hle.trans hl)
      (v3_crit_Ra_zero (hle.trans hl) (hW.mono fun n h => lt_of_not_ge h)) fixed).congr' ?_
    filter_upwards [hW] with n hn
    have : v3CritColor A n = ⌊v3Z0 n (critP A n) + 1 / 2⌋ := ite_eq_right hn
    rw [this]
  have h3 := h1.sup h2
  rwa [← inf_sup_left, sup_principal, Set.union_compl_self, principal_univ, inf_top_eq] at h3

/-- **Theorem 1.6(b), `A < 17`.** Two consecutive colours for all `n`, in both models. -/
theorem v3_theorem_1_6b_below {A : ℝ} (hA : A < 17) (fixed : Bool) :
    Tendsto (fun n => v3GraphLaw fixed n (critP A n) (fun G =>
      v3Chi G ≠ v3CritColor A n ∧ v3Chi G ≠ v3CritColor A n + 1)) atTop (𝓝 0) :=
  v3_crit_two_point le_rfl (v3_crit_width_below hA) fixed

/-- The case `p = 2 / ln n`. -/
theorem v3_two_point_at_two (fixed : Bool) :
    Tendsto (fun n : ℕ => v3GraphLaw fixed n (2 / Real.log n) (fun G =>
      v3Chi G ≠ v3CritColor 0 n ∧ v3Chi G ≠ v3CritColor 0 n + 1)) atTop (𝓝 0) := by
  refine (v3_theorem_1_6b_below (show (0 : ℝ) < 17 by norm_num) fixed).congr fun n => ?_
  have : critP 0 n = 2 / Real.log n := by unfold critP; rw [zero_mul, zero_div, add_zero]
  rw [this]

private theorem v3_map_law {f : ℕ → ℝ} {u : ℕ → ℕ} {x : ℝ} (h : Tendsto f (Filter.map u atTop) (𝓝 x)) :
    Tendsto (fun i => f (u i)) atTop (𝓝 x) := tendsto_map'_iff.mp h

/-- Two-sided numerical bounds for the maximal width `e^{1/4} π^{-1/4} max ln(1+ρ)/√ρ`. -/
theorem v3_sigma_max_bounds : (0.7761 : ℝ) < critWindowSigmaMax ∧ critWindowSigmaMax < 0.7762 := by
  refine ⟨critWindowSigmaMax_gt.1, ?_⟩
  obtain ⟨b1, b2⟩ := rhoStar_tight_bracket
  have hr0 := rhoStar_pos
  have hpi := Real.pi_pos
  have hsq : Real.sqrt rhoStar ^ 2 = rhoStar := Real.sq_sqrt hr0.le
  have hs0 : 0 < Real.sqrt rhoStar := Real.sqrt_pos.mpr hr0
  have he4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
  have hp4 : (Real.pi ^ (1 / 4 : ℝ)) ^ 4 = Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]; norm_num
  have hs4 : Real.sqrt rhoStar ^ 4 = rhoStar ^ 2 := by
    rw [show Real.sqrt rhoStar ^ 4 = (Real.sqrt rhoStar ^ 2) ^ 2 by ring, hsq]
  have h4 : critWindowSigmaMax ^ 4 = Real.exp 1 * (16 * rhoStar ^ 2 / (1 + rhoStar) ^ 4) / Real.pi := by
    unfold critWindowSigmaMax critWidthFactor
    rw [← rhoStar_eq, div_pow, mul_pow, div_pow, div_pow, he4, hp4, hs4]
    field_simp
    ring
  have hfrac : 16 * rhoStar ^ 2 / (1 + rhoStar) ^ 4 ≤ 0.41943 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : rhoStar ^ 2 ≤ 3.9216 ^ 2 := pow_le_pow_left₀ hr0.le b2.le 2
    have h2 : (4.9215 : ℝ) ^ 4 ≤ (1 + rhoStar) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith only [b1]) 4
    norm_num at h1 h2 ⊢
    linarith only [h1, h2]
  have hlt : critWindowSigmaMax ^ 4 < 0.7762 ^ 4 := by
    rw [h4, div_lt_iff₀ hpi]
    have h1 := mul_le_mul Real.exp_one_lt_d9.le hfrac (by positivity) (by norm_num)
    have h2 := Real.pi_gt_d6
    norm_num at h1 h2 ⊢
    linarith only [h1, h2]
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hlt

/-- **Theorem 1.6(b), `A = 17`.** The limsup of the width is exactly `critWindowSigmaMax`.
On a subsequence with `ρ → ρ*` it is attained, the centres have a convergent fractional part,
and both models satisfy the same rounded normal law. No bounded number of integers suffices,
along that subsequence or along all `n`. -/
theorem v3_theorem_1_6b_at_17 :
    limsup (fun n => v3Sigma n (critP 17 n)) atTop = critWindowSigmaMax ∧
    (∃ u : ℕ → ℕ, ∃ θ : ℝ, StrictMono u ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      Tendsto (fun i => v3RhoProxy (u i) (critP 17 (u i))) atTop (𝓝 rhoStar) ∧
      Tendsto (fun i => v3Sigma (u i) (critP 17 (u i))) atTop (𝓝 critWindowSigmaMax) ∧
      Tendsto (fun i => v3ZCenter (u i) (critP 17 (u i)) - (⌊v3ZCenter (u i) (critP 17 (u i))⌋ : ℤ)) atTop (𝓝 θ) ∧
      ∀ (fixed : Bool),
        (∀ j : ℤ, Tendsto (fun i => v3GraphLaw fixed (u i) (critP 17 (u i))
          (fun G => v3Chi G - ⌊v3ZCenter (u i) (critP 17 (u i))⌋ ≤ j)) atTop
            (𝓝 (stdNormalCDF ((j - θ) / critWindowSigmaMax)))) ∧
        ¬ ∃ k : ℕ, ∃ S : ℕ → Finset ℤ, (∀ i, (S i).card ≤ k) ∧
          Tendsto (fun i => v3GraphLaw fixed (u i) (critP 17 (u i)) (fun G => v3Chi G ∉ S i)) atTop (𝓝 0)) ∧
    (∀ fixed : Bool, ¬ ∃ k : ℕ, ∃ S : ℕ → Finset ℤ, (∀ᶠ n in atTop, (S n).card ≤ k) ∧
      Tendsto (fun n => v3GraphLaw fixed n (critP 17 n) (fun G => v3Chi G ∉ S n)) atTop (𝓝 0)) := by
  obtain ⟨u₀, hu₀, hρ₀, hσ₀⟩ := v3_at_17_attainment
  have hfr : ∀ i, v3ZCenter (u₀ i) (critP 17 (u₀ i)) - (⌊v3ZCenter (u₀ i) (critP 17 (u₀ i))⌋ : ℤ) ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨sub_nonneg.mpr (Int.floor_le _), by linarith only [Int.lt_floor_add_one (v3ZCenter (u₀ i) (critP 17 (u₀ i)))]⟩
  obtain ⟨θ, hθ, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hfr
  have hσpos : 0 < critWindowSigmaMax := by linarith only [critWindowSigmaMax_gt]
  have hu : StrictMono (u₀ ∘ φ) := hu₀.comp hφ
  have hl : Filter.map (u₀ ∘ φ) atTop ≤ atTop := hu.tendsto_atTop
  have hρ : Tendsto (fun n => v3RhoProxy n (critP 17 n)) (Filter.map (u₀ ∘ φ) atTop) (𝓝 rhoStar) :=
    tendsto_map'_iff.mpr (hρ₀.comp hφ.tendsto_atTop)
  have hp : V3Narrow (critP 17) := v3_crit_narrow 17
  have hμ := v3_crit_small_supply hl rhoStar_pos hρ
  have hσ := v3_crit_at_max hl hρ
  have hw := hσ.eventually (Ici_mem_nhds (half_lt_self hσpos))
  have hno := fun fixed => v3_no_bounded_concentration_small_supply (v3_crit_narrow 17) hl hμ (half_pos hσpos) hw fixed
  refine ⟨v3_crit_limsup_17, ⟨u₀ ∘ φ, θ, hu, hθ.1, hθ.2, hρ₀.comp hφ.tendsto_atTop, hσ₀.comp hφ.tendsto_atTop, hlim, fun fixed => ⟨fun j => ?_, ?_⟩⟩, ?_⟩
  · exact v3_map_law (u := u₀ ∘ φ) (f := fun n => v3GraphLaw fixed n (critP 17 n) (fun G => v3Chi G - ⌊v3ZCenter n (critP 17 n)⌋ ≤ j))
      (v3_17_rounded_of_window_tests hl hρ (v3_window_tests hp hl hμ) (tendsto_map'_iff.mpr hlim) fixed j)
  · rintro ⟨k, S, hS, h⟩
    -- index the covering sets by the vertex number
    let S' : ℕ → Finset ℤ := fun n => if h : ∃ i, (u₀ ∘ φ) i = n then S h.choose else ∅
    have hS' : ∀ i, S' ((u₀ ∘ φ) i) = S i := by
      intro i
      have h1 : ∃ i', (u₀ ∘ φ) i' = (u₀ ∘ φ) i := ⟨i, rfl⟩
      change (if h : ∃ i', (u₀ ∘ φ) i' = (u₀ ∘ φ) i then S h.choose else ∅) = S i
      rw [dite_eq_left h1, hu.injective h1.choose_spec]
    refine hno fixed ⟨k, S', eventually_map.mpr (Eventually.of_forall fun i => by rw [hS']; exact hS i), tendsto_map'_iff.mpr ?_⟩
    refine h.congr fun i => ?_
    change _ = v3GraphLaw fixed ((u₀ ∘ φ) i) (critP 17 ((u₀ ∘ φ) i)) (fun G => v3Chi G ∉ S' ((u₀ ∘ φ) i))
    rw [hS' i]
  · rintro fixed ⟨k, S, hS, h⟩
    exact hno fixed ⟨k, S, hS.filter_mono hl, h.mono_left hl⟩

/-- **Theorem 1.6(b), `A > 17`.** On a subsequence the width is of exact order
`(ln n)^((A - 17) / 4)`, tends to infinity, and both models satisfy the Gaussian law with the
same centre. No bounded number of integers suffices along all `n`. -/
theorem v3_theorem_1_6b_above {A : ℝ} (hA : 17 < A) :
    (∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun i => v3Sigma (u i) (critP A (u i))) atTop atTop ∧
      (∃ C : ℝ, 0 < C ∧ Tendsto (fun i => v3Sigma (u i) (critP A (u i)) / Real.log (u i) ^ ((A - 17) / 4 : ℝ)) atTop (𝓝 C)) ∧
      ∀ (fixed : Bool) (x : ℝ), Tendsto (fun i => v3GraphLaw fixed (u i) (critP A (u i))
        (fun G => ((v3Chi G : ℝ) - v3ZCenter (u i) (critP A (u i))) / v3Sigma (u i) (critP A (u i)) ≤ x))
          atTop (𝓝 (stdNormalCDF x))) ∧
    (∀ fixed : Bool, ¬ ∃ k : ℕ, ∃ S : ℕ → Finset ℤ, (∀ᶠ n in atTop, (S n).card ≤ k) ∧
      Tendsto (fun n => v3GraphLaw fixed n (critP A n) (fun G => v3Chi G ∉ S n)) atTop (𝓝 0)) := by
  obtain ⟨u, hu, hρ', hσ', hC⟩ := v3_above_17_attainment hA
  have hl : Filter.map u atTop ≤ atTop := hu.tendsto_atTop
  have hρ : Tendsto (fun n => v3RhoProxy n (critP A n)) (Filter.map u atTop) (𝓝 1) := tendsto_map'_iff.mpr hρ'
  have hp : V3Narrow (critP A) := v3_crit_narrow A
  have hμ := v3_crit_small_supply hl one_pos hρ
  refine ⟨⟨u, hu, hσ', ⟨_, ?_, hC⟩, fun fixed x => ?_⟩, ?_⟩
  · have : 0 < critWidthFactor 1 := div_pos (Real.log_pos (by norm_num)) (Real.sqrt_pos.mpr one_pos)
    have := Real.pi_pos
    positivity
  · exact v3_map_law (u := u) (f := fun n => v3GraphLaw fixed n (critP A n)
      (fun G => ((v3Chi G : ℝ) - v3ZCenter n (critP A n)) / v3Sigma n (critP A n) ≤ x))
      (v3_above_17_gaussian_of_window_tests hA hl hρ (v3_window_tests hp hl hμ) fixed x)
  · rintro fixed ⟨k, S, hS, h⟩
    exact v3_no_bounded_concentration_small_supply (v3_crit_narrow A) hl hμ one_pos
      ((v3_crit_above hA hl hρ).eventually_ge_atTop 1) fixed ⟨k, S, hS.filter_mono hl, h.mono_left hl⟩

/-- The rounded normal law at `A = 17` along every subsequence with `ρ → ρ*` on which the
fractional part of the centre converges. -/
theorem v3_rounded_at_17 {l : Filter ℕ} (hl : l ≤ atTop)
    (hρ : Tendsto (fun n => v3RhoProxy n (critP 17 n)) l (𝓝 rhoStar)) {u : ℝ}
    (hu : Tendsto (fun n => v3ZCenter n (critP 17 n) - (⌊v3ZCenter n (critP 17 n)⌋ : ℤ)) l (𝓝 u))
    (fixed : Bool) (j : ℤ) :
    Tendsto (fun n => v3GraphLaw fixed n (critP 17 n) (fun G => v3Chi G - ⌊v3ZCenter n (critP 17 n)⌋ ≤ j)) l
      (𝓝 (stdNormalCDF ((j - u) / critWindowSigmaMax))) :=
  v3_17_rounded_of_window_tests hl hρ
    (v3_window_tests (v3_crit_narrow 17) hl (v3_crit_small_supply hl rhoStar_pos hρ)) hu fixed j

/-- The Gaussian law for `A > 17` along every subsequence with `ρ → 1`. -/
theorem v3_gaussian_above_17 {A : ℝ} (hA : 17 < A) {l : Filter ℕ} (hl : l ≤ atTop)
    (hρ : Tendsto (fun n => v3RhoProxy n (critP A n)) l (𝓝 1)) (fixed : Bool) (x : ℝ) :
    Tendsto (fun n => v3GraphLaw fixed n (critP A n)
      (fun G => ((v3Chi G : ℝ) - v3ZCenter n (critP A n)) / v3Sigma n (critP A n) ≤ x)) l (𝓝 (stdNormalCDF x)) :=
  v3_above_17_gaussian_of_window_tests hA hl hρ
    (v3_window_tests (v3_crit_narrow A) hl (v3_crit_small_supply hl one_pos hρ)) fixed x

/-! ### Density one -/

/-- Off the rare set the width tends to zero, for every fixed `A`. -/
theorem v3_width_off_rare (A : ℝ) :
    Tendsto (fun n => v3Sigma n (critP A n)) (atTop ⊓ 𝓟 {n | ¬ V3Rare A (|A| + 1) n}) (𝓝 0) := by
  set l := (atTop : Filter ℕ) ⊓ 𝓟 {n | ¬ V3Rare A (|A| + 1) n} with hldef
  have hl : l ≤ atTop := inf_le_left
  have hoff : ∀ᶠ n in l, ¬ V3Rare A (|A| + 1) n := eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have hLt : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set C := Real.exp (1 / 2 : ℝ) / Real.sqrt Real.pi
  have hC : 0 < C := by have := Real.pi_pos; positivity
  have hT := (critWindow_TProxy_limit A).eventually (Iio_mem_nhds (show C < C + 1 by linarith only))
  have hlim : Tendsto (fun n => 2 * Real.exp 21 * (C + 1) * (v3L n) ^ (-3 : ℝ)) l (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 by norm_num)).comp hLt).const_mul (2 * Real.exp 21 * (C + 1))
    rw [mul_zero] at this
    exact this.mono_left hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    ((v3_sigma_nonneg (v3_crit_regime A)).filter_mono hl) ?_
  filter_upwards [hoff, hT.filter_mono hl, (v3_crit_comparison A).filter_mono hl, (hLt.eventually_ge_atTop 2).filter_mono hl,
    ((v3Regime_basic_asymp (v3_crit_regime A)).2.1.eventually_ge_atTop 1).filter_mono hl] with n hr ht hc hL hH
  obtain ⟨hm, hT0, htc, hb, hdc, hdb⟩ := hc
  have hL0 : 0 < v3L n := by linarith only [hL]
  set μ := v3Mu n (critP A n) (v3ACut n (critP A n)) with hμdef
  set T := v3TProxy n (critP A n) (v3ACut n (critP A n)) with hTdef
  have hs := Real.sqrt_pos.mpr hm
  have hD : 1 ≤ v3D n (critP A n) := by
    have h := (le_div_iff₀ hdc).mp hdb
    change 1 / 2 * (2 * critH A n * v3L n ^ 2) ≤ v3D n (critP A n) at h
    change 1 ≤ critH A n at hH
    nlinarith only [h, hH, hL, mul_le_mul_of_nonneg_right hH (sq_nonneg (v3L n))]
  -- the width is at most `T / √μ`
  have h1 : v3Sigma n (critP A n) ≤ T / Real.sqrt μ := by
    change Real.sqrt μ * Real.log (1 + T / μ) / v3D n (critP A n) ≤ _
    have h2 : Real.log (1 + T / μ) ≤ T / μ := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + T / μ by positivity)
      linarith only [this]
    refine (div_le_self (mul_nonneg hs.le (Real.log_nonneg (by have : 0 < T / μ := by positivity
                                                               linarith only [this]))) hD).trans ?_
    refine (mul_le_mul_of_nonneg_left h2 hs.le).trans (le_of_eq ?_)
    rw [mul_div_assoc', div_eq_div_iff hm.ne' hs.ne', mul_right_comm, Real.mul_self_sqrt hm.le, mul_comm]
  have h2 : T ≤ 2 * Real.exp 21 * ((C + 1) * v3L n ^ ((A - 5) / 2 : ℝ)) := by
    have hp : 0 < v3L n ^ ((A - 5) / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have h3 := (div_lt_iff₀ hp).mp ht
    exact ((div_le_iff₀ htc).mp hb).trans (mul_le_mul_of_nonneg_left h3.le (by positivity))
  have h3 : v3L n ^ ((|A| + 1) / 2 : ℝ) ≤ Real.sqrt μ := by
    unfold V3Rare at hr
    have h4 := lt_of_not_ge hr
    rw [Real.rpow_def_of_pos hL0]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_natCast_mul, ← Real.le_log_iff_exp_le hm]
    push_cast
    refine le_trans (le_of_eq (by ring)) h4.le
  refine h1.trans ?_
  have hp1 : 0 < v3L n ^ ((|A| + 1) / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
  refine (div_le_div₀ (by positivity) h2 hp1 h3).trans ?_
  have h5 : v3L n ^ ((A - 5) / 2 : ℝ) / v3L n ^ ((|A| + 1) / 2 : ℝ) ≤ v3L n ^ (-3 : ℝ) := by
    rw [← Real.rpow_sub hL0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL]) (by linarith only [le_abs_self A])
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * Real.exp 21 * (C + 1) by positivity)
  refine le_trans (le_of_eq ?_) h6
  ring

/-- **Theorem 1.6(b), density one.** For every fixed `A` there is a set of integers of natural
density one along which both models are concentrated on the same two consecutive integers. -/
theorem v3_theorem_1_6b_density_one (A : ℝ) : ∃ S : Set ℕ,
    Tendsto (fun X : ℕ => (((range X).filter (· ∈ S)).card : ℝ) / X) atTop (𝓝 1) ∧
    ∀ fixed : Bool, Tendsto (fun n => v3GraphLaw fixed n (critP A n) (fun G =>
      v3Chi G ≠ v3CritColor A n ∧ v3Chi G ≠ v3CritColor A n + 1)) (atTop ⊓ 𝓟 S) (𝓝 0) := by
  refine ⟨{n | ¬ V3Rare A (|A| + 1) n}, ?_, fun fixed => v3_crit_two_point inf_le_left (v3_width_off_rare A) fixed⟩
  have h := (v3_rare_density A (K := |A| + 1) (by linarith only [abs_nonneg A])).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hc := card_filter_add_card_filter_not (s := range X) (V3Rare A (|A| + 1))
  rw [card_range] at hc
  have hc' : (((range X).filter (V3Rare A (|A| + 1))).card : ℝ) + ((range X).filter (fun n => ¬ V3Rare A (|A| + 1) n)).card = X := by
    exact_mod_cast hc
  have h2 : 1 - (((range X).filter (V3Rare A (|A| + 1))).card : ℝ) / X = (((range X).filter (fun n => ¬ V3Rare A (|A| + 1) n)).card : ℝ) / X := by
    rw [eq_div_iff hX0.ne', sub_mul, div_mul_cancel₀ _ hX0.ne', one_mul]
    linarith only [hc']
  refine Eq.trans ?_ (h2.trans ?_)
  · congr!
  · congr!

end ChiGnpE2E
