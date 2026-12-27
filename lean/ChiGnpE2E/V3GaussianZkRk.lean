module

public import ChiGnpE2E.V3TwoLayerLimit
import Mathlib.Tactic

/-!
# Theorem 1.7(a): the Gaussian Law Above `4 / log n` for Every `n` (`V3GaussianZkRk`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Endpoints of Theorem 1.7(a) of Paper 13 v3 for the native `SimpleGraph.chromaticNumber`, in
`G(n, p)` (`gnpProb`) and in `G(n, m)` with `m = ⌊p N⌋` (`gnmProb`), with the same deterministic
centre `z_n = v3TLCenter n (p n)` and width `σ_tot = v3TwoLayerSigma n (p n)`.

* `thm17a_gaussian_gnp`, `thm17a_gaussian_gnm`: along every sequence of integers with
  `σ_tot → ∞`, `P(χ ≤ z_n + x σ_tot) → Φ(x)`. The proof through frozen reference weights compares the
  two models at identical integers, so `G(n, m)` needs no extra hypothesis; the version of the paper,
  under `σ_tot / (log n)² → ∞`, is `thm17a_gaussian_gnm_of_sq`.
* `thm17a_width_bounds`: the two-sided bounds for `σ_tot`.
* `thm17a_strip_width`, `thm17a_every_n`: for `p log n ≥ 4 + 100 (log log n) / log n` one has
  `σ_tot / (log n)² → ∞`, the law holds through all integers in both models, and every interval of
  length `o(σ_tot)` has probability `o(1)`, uniformly in its position.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Real thresholds and elementary probability in both models -/

/-- `χ(G)` as a real number (`χ` is finite on finite graphs). -/
noncomputable def v3ChiReal {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ((G.chromaticNumber.toNat : ℕ) : ℝ)

theorem v3ChiReal_coe {n : ℕ} (G : SimpleGraph (Fin n)) :
    ((G.chromaticNumber.toNat : ℕ) : ℕ∞) = G.chromaticNumber :=
  ENat.natCast_toNat (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
    ⟨_, G.colorable_of_fintype⟩)

theorem v3ChiReal_le_nat_iff {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    v3ChiReal G ≤ (k : ℝ) ↔ G.chromaticNumber ≤ (k : ℕ∞) := by
  unfold v3ChiReal
  rw [Nat.cast_le]
  conv_rhs => rw [← v3ChiReal_coe G]
  exact Nat.cast_le.symm

theorem v3ChiReal_le_iff {n : ℕ} (G : SimpleGraph (Fin n)) {y : ℝ} (hy : 0 ≤ y) :
    v3ChiReal G ≤ y ↔ G.chromaticNumber ≤ ((Nat.floor y : ℕ) : ℕ∞) := by
  rw [← v3ChiReal_le_nat_iff]
  unfold v3ChiReal
  rw [Nat.cast_le, Nat.le_floor_iff hy]

theorem v3Prob_nonneg (M : V3Model) {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (E : SimpleGraph (Fin n) → Prop) : 0 ≤ v3Prob M n p E := by
  cases M with
  | gnp => exact gnpProb_nonneg h0 h1 E
  | gnm => exact gnmProb_nonneg _ _ E

theorem v3Prob_mono (M : V3Model) {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {E₁ E₂ : SimpleGraph (Fin n) → Prop} (h : ∀ G, E₁ G → E₂ G) :
    v3Prob M n p E₁ ≤ v3Prob M n p E₂ := by
  cases M with
  | gnp => exact gnpProb_mono h0 h1 h
  | gnm => exact gnmProb_mono _ _ h

/-- Disjoint events inside `C` have total probability at most `P(C)`. -/
theorem v3Prob_add_le (M : V3Model) {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {A B C : SimpleGraph (Fin n) → Prop} (hA : ∀ G, A G → C G) (hB : ∀ G, B G → C G)
    (hAB : ∀ G, A G → ¬ B G) : v3Prob M n p A + v3Prob M n p B ≤ v3Prob M n p C := by
  cases M with
  | gnp =>
    change gnpProb n p A + gnpProb n p B ≤ gnpProb n p C
    rw [gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator, ← gnpExp_add]
    refine gnpExp_mono h0 h1 fun G => ?_
    by_cases a : A G
    · simp [a, hA G a, hAB G a]
    · by_cases b : B G
      · simp [a, b, hB G b]
      · by_cases c : C G <;> simp [a, b, c]
  | gnm =>
    change gnmProb n _ A + gnmProb n _ B ≤ gnmProb n _ C
    unfold gnmProb
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Nat.cast_add, Nat.cast_le, ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun G hG => ?_
      rcases Finset.mem_union.mp hG with h | h
      · obtain ⟨h2, h3⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨h2, hA G h3⟩
      · obtain ⟨h2, h3⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨h2, hB G h3⟩
    · rw [Finset.disjoint_left]
      intro G h2 h3
      exact hAB G (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h3).2

theorem v3Prob_le_one (M : V3Model) {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (E : SimpleGraph (Fin n) → Prop) : v3Prob M n p E ≤ 1 := by
  cases M with
  | gnp => exact gnpProb_le_one h0 h1 E
  | gnm =>
    change gnmProb n _ E ≤ 1
    unfold gnmProb
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    rw [← card_graphsWithEdges, Nat.cast_le]
    exact Finset.card_filter_le _ _

/-! ### Part 2: Sequences of densities -/

/-- The density range of Theorem 1.7(a): `p log n ≥ 1` eventually and `p log log n → 0`. -/
structure V3Range (p : ℕ → ℝ) : Prop where
  lower : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ)
  upper : Tendsto (fun n : ℕ => p n * Real.log (Real.log (n : ℝ))) atTop (𝓝 0)

/-- Elementary consequences of `V3Range` for large `n`. -/
theorem V3Range.facts {p : ℕ → ℝ} (h : V3Range p) :
    (∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 110 ≤ v3L n ∧ 0 < p n ∧ p n ≤ 1 / 2 ∧
      max (10 ^ 100 : ℝ) (100 * Real.log (v3L n)) ≤ v3H (p n) ∧ v3H (p n) ≤ v3L n ∧
      100 * (v3L n) ^ 4 ≤ (n : ℝ)) ∧
    Tendsto (fun n : ℕ => v3H (p n) / Real.log (v3L n)) atTop atTop := by
  have hL : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogL : Tendsto (fun n : ℕ => Real.log (v3L n)) atTop atTop := Real.tendsto_log_atTop.comp hL
  have hbasic : ∀ᶠ n : ℕ in atTop, 0 < p n ∧ p n ≤ 1 / 2 ∧ 1 ≤ Real.log (v3L n) ∧ 1 ≤ v3L n ∧
      1 ≤ p n * v3L n := by
    filter_upwards [h.lower, h.upper.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hL.eventually_ge_atTop 1, hlogL.eventually_ge_atTop 1] with n h1 h2 h3 h4
    have hp : 0 < p n := by
      by_contra hc
      have h5 : p n * v3L n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (by linarith only [h3])
      have h6 : 1 ≤ p n * v3L n := h1
      linarith only [h5, h6]
    refine ⟨hp, ?_, h4, h3, h1⟩
    have h7 : p n * 1 ≤ p n * Real.log (v3L n) := mul_le_mul_of_nonneg_left h4 hp.le
    have h8 : p n * Real.log (v3L n) < 1 / 2 := h2
    linarith only [h7, h8]
  -- `H ≥ 1 / (2p)` and `H ≤ 1 / p`
  have hHlo : ∀ᶠ n : ℕ in atTop, 1 / (2 * p n) ≤ v3H (p n) ∧ v3H (p n) ≤ 1 / p n := by
    filter_upwards [hbasic] with n ⟨hp, hp2, _, _, _⟩
    have hq := v3q_pos hp (by linarith only [hp2])
    have h1 := v3q_le_p_add_sq hp.le hp2
    have h2 := v3q_ge_p (p := p n) (by linarith only [hp2])
    unfold v3H
    exact ⟨one_div_le_one_div_of_le hq (by nlinarith only [h1, hp, hp2]),
      one_div_le_one_div_of_le hp h2⟩
  have hratio : Tendsto (fun n : ℕ => v3H (p n) / Real.log (v3L n)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (p n * Real.log (v3L n))⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      refine tendsto_nhdsWithin_iff.mpr ⟨h.upper, ?_⟩
      filter_upwards [hbasic] with n ⟨hp, _, h4, _, _⟩
      exact mul_pos hp (by linarith only [h4])
    refine tendsto_atTop_mono' atTop ?_ (h1.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hbasic, hHlo] with n ⟨hp, _, h4, _, _⟩ ⟨h5, _⟩
    have hl : 0 < Real.log (v3L n) := by linarith only [h4]
    rw [le_div_iff₀ hl]
    refine le_trans (le_of_eq ?_) h5
    field_simp
  refine ⟨?_, hratio⟩
  have hn : ∀ᶠ n : ℕ in atTop, 100 * (v3L n) ^ 4 ≤ (n : ℝ) := by
    have h1 : Tendsto (fun x : ℝ => x ^ 4 * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
    filter_upwards [(h1.comp hL).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
      eventually_gt_atTop 0] with n h2 h3
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h3
    have h4 : (v3L n) ^ 4 * Real.exp (-v3L n) < 1 / 100 := h2
    have h5 : Real.exp (-v3L n) = 1 / (n : ℝ) := by
      unfold v3L; rw [Real.exp_neg, Real.exp_log hnpos, one_div]
    rw [h5, mul_one_div, div_lt_iff₀ hnpos] at h4
    linarith only [h4]
  filter_upwards [hbasic, hHlo, hL.eventually_ge_atTop ((10 : ℝ) ^ 110), hn,
    hratio.eventually_ge_atTop ((10 : ℝ) ^ 100)] with n ⟨hp, hp2, h4, h3, h5⟩ ⟨_, h7⟩ h8 h9 h10
  refine ⟨h8, hp, hp2, max_le ?_ ?_, ?_, h9⟩
  · have h11 := (le_div_iff₀ (by linarith only [h4])).mp h10
    have h12 : (10 : ℝ) ^ 100 * 1 ≤ 10 ^ 100 * Real.log (v3L n) :=
      mul_le_mul_of_nonneg_left h4 (by norm_num)
    linarith only [h11, h12]
  · have h11 := (le_div_iff₀ (by linarith only [h4])).mp h10
    refine le_trans ?_ h11
    exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [h4])
  · refine h7.trans ?_
    rw [div_le_iff₀ hp, mul_comm]
    exact h5

/-- A sequence of parameters in the range with `H ≤ L / 2` satisfies `V3Seq`. -/
theorem V3Range.seq {p : ℕ → ℝ} (h : V3Range p) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hH : ∀ᶠ j in atTop, v3H (p (φ j)) ≤ v3L (φ j) / 2) : V3Seq φ (fun j => p (φ j)) := by
  refine ⟨?_, hφ, h.facts.2.comp hφ⟩
  filter_upwards [hφ.eventually h.facts.1, hH] with j ⟨h1, h2, h3, h4, _, h6⟩ h7
  exact ⟨h1, h2, h3, h4, h7, h6⟩

/-- Large width forces `H ≤ L / 2`. -/
theorem V3Range.half_of_width {p : ℕ → ℝ} (h : V3Range p) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hσ : ∀ᶠ j in atTop, (10 : ℝ) ^ 4 ≤ v3TwoLayerSigma (φ j) (p (φ j))) :
    ∀ᶠ j in atTop, v3H (p (φ j)) ≤ v3L (φ j) / 2 := by
  filter_upwards [hφ.eventually h.facts.1, hσ] with j ⟨h1, h2, h3, h4, h5, h6⟩ h7
  have hL1 : (1 : ℝ) < v3L (φ j) := lt_of_lt_of_le (by norm_num) h1
  have h8 := v3TwoLayerSigma_large_imp_H_le (le_trans (by norm_num) h1) h2 h3
    ((le_max_right _ _).trans h4) (by linarith only [h5, hL1]) h6 h7
  linarith only [h8, Real.log_pos hL1]

/-- `σ_tot L⁷ ≤ m_cap ≤ z_n` and `z_n ≥ 1`. -/
theorem v3_sigma_vs_center {n : ℕ} {p : ℝ} (B : V3Base n p) :
    0 ≤ v3TwoLayerSigma n p ∧
    v3TwoLayerSigma n p * (v3L n) ^ 7 ≤ (v3TwoLayerMCap n p : ℝ) ∧
    (v3TwoLayerMCap n p : ℝ) ≤ v3TLCenter n p := by
  have S := B.sizes
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hn := S.n_pos
  have hm1 : (v3L n) ^ 99 ≤ (v3TwoLayerMCap n p : ℝ) := S.m_lo
  refine ⟨?_, ?_, ?_⟩
  · unfold v3TwoLayerSigma v3TwoLayerA
    exact div_nonneg (Real.sqrt_nonneg _) (v3_sigma_facts B).1.le
  · have h1 := (v3TwoLayerSigma_bounds (le_trans (by norm_num) S.L_big) B.hp0 B.hp1 S.logL_le_H
      (by linarith only [S.H_le, hL_pos]) B.hL_n).1
    set e := Real.exp (-v3H p) with he
    set y := (n : ℝ) ^ (1 / 2 : ℝ) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos hn _
    have hyy : y * y = (n : ℝ) := by
      rw [hy, ← Real.rpow_add hn]; norm_num
    have h2 : v3TwoLayerSigma n p ≤ 10 ^ 4 * y * e := by
      refine h1.trans (div_le_self (by positivity) ?_)
      have h3 : (1 : ℝ) ≤ (v3H p) ^ (7 / 4 : ℝ) := Real.one_le_rpow hH1 (by norm_num)
      have h4 : (1 : ℝ) ≤ (v3L n) ^ (5 / 2 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      nlinarith only [h3, h4]
    have h5 : (n : ℝ) * e ≤ 2 * (v3TwoLayerMCap n p : ℝ) := by
      have h6 : (n : ℝ) * e < (v3TwoLayerMCap n p : ℝ) + 1 := Nat.lt_floor_add_one _
      have h7 : (1 : ℝ) ≤ (v3TwoLayerMCap n p : ℝ) := (one_le_pow₀ hL1).trans hm1
      linarith only [h6, h7]
    have h8 : 2 * 10 ^ 4 * (v3L n) ^ 7 ≤ y := by
      have h9 : (2 * 10 ^ 4 * (v3L n) ^ 7) ^ 2 ≤ y ^ 2 := by
        rw [sq y, hyy]
        refine le_trans ?_ S.n_ge
        calc (2 * 10 ^ 4 * (v3L n) ^ 7) ^ 2 = 4 * 10 ^ 8 * (v3L n) ^ 14 := by ring
          _ ≤ v3L n * (v3L n) ^ 14 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) S.L_big) (by positivity)
          _ = (v3L n) ^ 15 := by ring
          _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)
      exact le_of_sq_le_sq h9 hy0.le
    calc v3TwoLayerSigma n p * (v3L n) ^ 7 ≤ 10 ^ 4 * y * e * (v3L n) ^ 7 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 * 10 ^ 4 * (v3L n) ^ 7) * (y * e) / 2 := by ring
      _ ≤ y * (y * e) / 2 := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (by positivity))
            (by norm_num)
      _ = (n : ℝ) * e / 2 := by rw [← hyy]; ring
      _ ≤ _ := by linarith only [h5]
  · have hz0 := (v3TLCenter_spec B).1
    set k := Nat.ceil (v3TLCenter n p) with hk
    have hk1 : v3TLCenter n p ≤ (k : ℝ) := Nat.le_ceil _
    have hk2 : (k : ℝ) < v3TLCenter n p + 1 := Nat.ceil_lt_add_one hz0
    have hnear : |(k : ℝ) - v3TLCenter n p| * (v3L n) ^ 5 ≤ (v3TwoLayerMCap n p : ℝ) := by
      rw [abs_of_nonneg (by linarith only [hk1])]
      calc _ ≤ 1 * (v3L n) ^ 5 := mul_le_mul_of_nonneg_right (by linarith only [hk2]) (by positivity)
        _ = (v3L n) ^ 5 := one_mul _
        _ ≤ _ := (pow_le_pow_right₀ hL1 (by norm_num)).trans hm1
    obtain ⟨R, -, -⟩ := v3_near_facts B hnear
    have h1 := R.k_facts.2.2.2.2.1
    have h2 : 2 * (v3TwoLayerMCap n p : ℝ) ≤ (v3L n) ^ 97 * (v3TwoLayerMCap n p : ℝ) :=
      mul_le_mul_of_nonneg_right ((show (2 : ℝ) ≤ v3L n by linarith only [hL100]).trans
        (le_self_pow₀ hL1 (by norm_num))) (Nat.cast_nonneg _)
    have h3 : (1 : ℝ) ≤ (v3TwoLayerMCap n p : ℝ) := (one_le_pow₀ hL1).trans hm1
    linarith only [h1, h2, h3, hk2]

/-- Thresholds `⌊z_n + x_j σ_j + c_j⌋` with bounded `x_j`, `c_j` are near the centre. -/
theorem v3_near_of_bounded {N K : ℕ → ℕ} {P : ℕ → ℝ} (Q : V3Seq N P) {C : ℝ}
    (hK : ∀ᶠ j in atTop, |(K j : ℝ) - v3TLCenter (N j) (P j)|
      ≤ C * v3TwoLayerSigma (N j) (P j) + C) : V3Near N K P := by
  filter_upwards [Q.base, hK, Q.L_top.eventually_ge_atTop (2 * |C|), Q.L_top.eventually_ge_atTop 1]
    with j B h1 h2 h3
  obtain ⟨hs0, hs1, -⟩ := v3_sigma_vs_center B
  have S := B.sizes
  have hC : C ≤ v3L (N j) / 2 := by linarith only [h2, le_abs_self C]
  have h4 : |(K j : ℝ) - v3TLCenter (N j) (P j)|
      ≤ v3L (N j) / 2 * v3TwoLayerSigma (N j) (P j) + v3L (N j) / 2 :=
    h1.trans (add_le_add (mul_le_mul_of_nonneg_right hC hs0) hC)
  calc _ ≤ (v3L (N j) / 2 * v3TwoLayerSigma (N j) (P j) + v3L (N j) / 2) * v3L (N j) ^ 5 :=
        mul_le_mul_of_nonneg_right h4 (by have := S.L_pos; positivity)
    _ = (v3TwoLayerSigma (N j) (P j) * v3L (N j) ^ 6 + v3L (N j) ^ 6) / 2 := by ring
    _ ≤ ((v3TwoLayerMCap (N j) (P j) : ℝ) + (v3TwoLayerMCap (N j) (P j) : ℝ)) / 2 := by
        refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)
        · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (by norm_num)) hs0).trans hs1
        · exact (pow_le_pow_right₀ h3 (by norm_num)).trans S.m_lo
    _ = _ := by ring

/-! ### Part 3: The Gaussian law -/

/-- **Gaussian law along a parameter sequence, both models.** -/
theorem v3_gaussian_law {N : ℕ → ℕ} {P : ℕ → ℝ} (Q : V3Seq N P)
    (hσ : Tendsto (fun j => v3TwoLayerSigma (N j) (P j)) atTop atTop) (M : V3Model) (x : ℝ) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G =>
      v3ChiReal G ≤ v3TLCenter (N j) (P j) + x * v3TwoLayerSigma (N j) (P j)))
      atTop (𝓝 (stdNormalCDF x)) := by
  set K : ℕ → ℕ := fun j => Nat.floor (v3TLCenter (N j) (P j) + x * v3TwoLayerSigma (N j) (P j))
    with hK
  have hpos : ∀ᶠ j in atTop, 0 ≤ v3TLCenter (N j) (P j) + x * v3TwoLayerSigma (N j) (P j) := by
    filter_upwards [Q.base, Q.L_top.eventually_ge_atTop |x|, Q.L_top.eventually_ge_atTop 1]
      with j B h1 h2
    obtain ⟨hs0, hs1, hs2⟩ := v3_sigma_vs_center B
    have h3 : |x| * v3TwoLayerSigma (N j) (P j) ≤ v3TLCenter (N j) (P j) := by
      refine le_trans ?_ hs2
      refine le_trans ?_ hs1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (h1.trans (le_self_pow₀ h2 (by norm_num))) hs0
    have h4 := mul_le_mul_of_nonneg_right (neg_abs_le x) hs0
    linarith only [h3, h4]
  have hdiff : ∀ᶠ j in atTop, (K j : ℝ) - v3TLCenter (N j) (P j)
        ≤ x * v3TwoLayerSigma (N j) (P j) ∧
      x * v3TwoLayerSigma (N j) (P j) - 1 ≤ (K j : ℝ) - v3TLCenter (N j) (P j) := by
    filter_upwards [hpos] with j h1
    have h2 := Nat.floor_le h1
    have h3 := Nat.lt_floor_add_one (v3TLCenter (N j) (P j) + x * v3TwoLayerSigma (N j) (P j))
    constructor
    · change ((Nat.floor _ : ℕ) : ℝ) - _ ≤ _; linarith only [h2]
    · change _ ≤ ((Nat.floor _ : ℕ) : ℝ) - _; linarith only [h3]
  have hnear : V3Near N K P := by
    refine v3_near_of_bounded Q (C := |x| + 1) ?_
    filter_upwards [hdiff, Q.base] with j ⟨h1, h2⟩ B
    obtain ⟨hs0, -, -⟩ := v3_sigma_vs_center B
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self x) hs0
    have h4 := mul_le_mul_of_nonneg_right (neg_abs_le x) hs0
    have h5 := abs_nonneg x
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h3, h4, h5, hs0]
  have hx : Tendsto (fun j => ((K j : ℝ) - v3TLCenter (N j) (P j))
      / v3TwoLayerSigma (N j) (P j)) atTop (𝓝 x) := by
    have h1 : Tendsto (fun j => x - 1 / v3TwoLayerSigma (N j) (P j)) atTop (𝓝 x) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hσ).const_sub x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [hdiff, hσ.eventually_gt_atTop 0] with j ⟨_, h2⟩ h3
      rw [le_div_iff₀ h3, sub_mul, div_mul_cancel₀ _ h3.ne']; exact h2
    · filter_upwards [hdiff, hσ.eventually_gt_atTop 0] with j ⟨h2, _⟩ h3
      rw [div_le_iff₀ h3]; exact h2
  have hlim := v3_both_models Q hnear (fun P' hf => v3_gaussian_limit Q hnear hf zero_lt_one
    (hσ.eventually_ge_atTop 1) hx) M
  refine hlim.congr' ?_
  filter_upwards [hpos] with j h1
  congr 1
  funext G
  exact (propext (v3ChiReal_le_iff G h1)).symm

/-- **Theorem 1.7(a), `G(n, p)`:** along every sequence of integers with `σ_tot → ∞`,
`P(χ(G(n, p)) ≤ z_n + x σ_tot) → Φ(x)`. -/
theorem thm17a_gaussian_gnp {p : ℕ → ℝ} (hp : V3Range p) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hσ : Tendsto (fun j => v3TwoLayerSigma (φ j) (p (φ j))) atTop atTop) (x : ℝ) :
    Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
      ((G.chromaticNumber.toNat : ℕ) : ℝ)
        ≤ v3TLCenter (φ j) (p (φ j)) + x * v3TwoLayerSigma (φ j) (p (φ j))))
      atTop (𝓝 (stdNormalCDF x)) :=
  v3_gaussian_law (hp.seq hφ (hp.half_of_width hφ (hσ.eventually_ge_atTop _))) hσ V3Model.gnp x

/-- **Theorem 1.7(a), `G(n, m)` with `m = ⌊p N⌋`**, same centre and width. Only `σ_tot → ∞` is
needed. -/
theorem thm17a_gaussian_gnm {p : ℕ → ℝ} (hp : V3Range p) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hσ : Tendsto (fun j => v3TwoLayerSigma (φ j) (p (φ j))) atTop atTop) (x : ℝ) :
    Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
      ((G.chromaticNumber.toNat : ℕ) : ℝ)
        ≤ v3TLCenter (φ j) (p (φ j)) + x * v3TwoLayerSigma (φ j) (p (φ j))))
      atTop (𝓝 (stdNormalCDF x)) :=
  v3_gaussian_law (hp.seq hφ (hp.half_of_width hφ (hσ.eventually_ge_atTop _))) hσ V3Model.gnm x

/-- **Theorem 1.7(a), `G(n, m)`, hypothesis of the paper:** `σ_tot / (log n)² → ∞`. -/
theorem thm17a_gaussian_gnm_of_sq {p : ℕ → ℝ} (hp : V3Range p) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hσ : Tendsto (fun j => v3TwoLayerSigma (φ j) (p (φ j)) / Real.log (φ j : ℝ) ^ 2) atTop atTop)
    (x : ℝ) :
    Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
      ((G.chromaticNumber.toNat : ℕ) : ℝ)
        ≤ v3TLCenter (φ j) (p (φ j)) + x * v3TwoLayerSigma (φ j) (p (φ j))))
      atTop (𝓝 (stdNormalCDF x)) := by
  refine thm17a_gaussian_gnm hp hφ ?_ x
  have hL : Tendsto (fun j => Real.log (φ j : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hφ)
  refine tendsto_atTop_mono' atTop ?_ hσ
  filter_upwards [hL.eventually_ge_atTop 1, hσ.eventually_ge_atTop 0] with j h1 h2
  have h3 : (1 : ℝ) ≤ Real.log (φ j : ℝ) ^ 2 := one_le_pow₀ h1
  have h4 : 0 ≤ v3TwoLayerSigma (φ j) (p (φ j)) := by
    have := (le_div_iff₀ (by linarith only [h3])).mp h2
    linarith only [this]
  exact div_le_self h4 h3

/-- **Theorem 1.7(a), size of the width.** -/
theorem thm17a_width_bounds {p : ℕ → ℝ} (hp : V3Range p) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ᶠ n : ℕ in atTop,
      v3TwoLayerSigma n (p n) ≤ C₀ * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-v3H (p n))
        / (v3H (p n) ^ (7 / 4 : ℝ) * Real.log (n : ℝ) ^ (5 / 2 : ℝ)) ∧
      (v3H (p n) * Real.log (n : ℝ) ^ (1 / 2 : ℝ)
          ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * v3H (p n)) →
        c₀ * (n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-v3H (p n))
          / (v3H (p n) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) ^ (9 / 4 : ℝ)) ≤ v3TwoLayerSigma n (p n)) := by
  refine ⟨10 ^ (-15 : ℤ), 10 ^ 4, by positivity, by positivity, ?_⟩
  filter_upwards [hp.facts.1] with n ⟨h1, h2, h3, h4, h5, h6⟩
  have hL : (0 : ℝ) < v3L n := lt_of_lt_of_le (by norm_num) h1
  exact v3TwoLayerSigma_bounds (le_trans (by norm_num) h1) h2 h3 ((le_max_right _ _).trans h4)
    (by linarith only [h5, hL]) h6

/-- **Theorem 1.7(a), strip check:** `p log n ≥ 4 + 100 (log log n) / log n` implies
`σ_tot / (log n)² → ∞`. -/
theorem thm17a_strip_width {p : ℕ → ℝ} (hp : V3Range p)
    (hstrip : ∀ᶠ n : ℕ in atTop, 4 + 100 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
      ≤ p n * Real.log (n : ℝ)) :
    Tendsto (fun n : ℕ => v3TwoLayerSigma n (p n) / Real.log (n : ℝ) ^ 2) atTop atTop := by
  have hL : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (10 : ℝ) ^ (-15 : ℤ) * v3L n ^ (1 / 4 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hL).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [hp.facts.1, hstrip] with n ⟨h1, h2, h3, h4, _, h6⟩ h7
  have hLp : (0 : ℝ) < v3L n := lt_of_lt_of_le (by norm_num) h1
  have h8 := (v3TwoLayerSigma_strip_lower (le_trans (by norm_num) h1) h2 h3
    ((le_max_right _ _).trans h4) h7 h6).2.2
  change _ ≤ v3TwoLayerSigma n (p n) / v3L n ^ 2
  rw [le_div_iff₀ (pow_pos hLp 2)]
  refine le_trans (le_of_eq ?_) h8
  rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hLp]
  norm_num

/-! ### Part 4: Uniform anti-concentration on intervals -/

/-- **Intervals of length `o(σ)` have probability `o(1)`, uniformly in their position.** -/
theorem v3_interval_uniform {N : ℕ → ℕ} {P : ℕ → ℝ} (Q : V3Seq N P)
    (hσ : Tendsto (fun j => v3TwoLayerSigma (N j) (P j)) atTop atTop) (M : V3Model) {ℓ : ℕ → ℝ}
    (hℓ : Tendsto (fun j => ℓ j / v3TwoLayerSigma (N j) (P j)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ y : ℝ,
      v3Prob M (N j) (P j) (fun G => y ≤ v3ChiReal G ∧ v3ChiReal G ≤ y + ℓ j) ≤ ε := by
  set δ := min (ε / 16) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith only [hε]) one_pos
  have hδε : δ ≤ ε / 16 := min_le_left _ _
  set R := max 1 (16 / ε) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRε : 1 / R ≤ ε / 16 := by
    have h1 : 16 / ε ≤ R := le_max_right _ _
    rw [div_le_iff₀ (by linarith only [hR1])]
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hε] : 0 ≤ ε / 16)
    have h3 : ε / 16 * (16 / ε) = 1 := by field_simp
    linarith only [h2, h3]
  set Mx := Nat.ceil ((2 * R + 2 * δ) / δ) + 3 with hMx
  set X : ℕ → ℝ := fun i => -R - δ + (i : ℝ) * δ with hX
  have hgrid : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (Mx + 1),
      |v3Prob M (N j) (P j) (fun G => v3ChiReal G ≤ v3TLCenter (N j) (P j)
        + X i * v3TwoLayerSigma (N j) (P j)) - stdNormalCDF (X i)| < ε / 16 := by
    rw [Filter.eventually_all_finset]
    intro i _
    have h := (v3_gaussian_law Q hσ M (X i)).eventually
      (Metric.ball_mem_nhds _ (by linarith only [hε] : 0 < ε / 16))
    filter_upwards [h] with j hj
    exact hj
  have hends : ∀ u : ℝ, ∀ᶠ j in atTop,
      |v3Prob M (N j) (P j) (fun G => v3ChiReal G ≤ v3TLCenter (N j) (P j)
        + u * v3TwoLayerSigma (N j) (P j)) - stdNormalCDF u| < ε / 16 := by
    intro u
    filter_upwards [(v3_gaussian_law Q hσ M u).eventually
      (Metric.ball_mem_nhds _ (by linarith only [hε] : 0 < ε / 16))] with j hj
    exact hj
  filter_upwards [hgrid, hends (-R + δ), hends R, Q.base, hσ.eventually_gt_atTop 0,
    hℓ.eventually (Iio_mem_nhds hδ0)] with j hg he1 he2 B hs hl y
  have hp0 := B.hp0.le
  have hp1 : P j ≤ 1 := by linarith only [B.hp1]
  set z := v3TLCenter (N j) (P j)
  set σ := v3TwoLayerSigma (N j) (P j)
  have hlσ : ℓ j < δ * σ := (div_lt_iff₀ hs).mp hl
  set u := (y - z) / σ with hu
  have hyu : y = z + u * σ := by rw [hu]; field_simp; ring
  have hLip : ∀ a b : ℝ, stdNormalCDF b - stdNormalCDF a ≤ |b - a| := fun a b =>
    (le_abs_self _).trans (stdNormalCDF_sub_le_abs b a)
  have htailR := stdNormalCDF_tail_le hR1
  rcases lt_or_ge u (-R) with h1 | h1
  · -- far left
    have h2 : v3Prob M (N j) (P j) (fun G => y ≤ v3ChiReal G ∧ v3ChiReal G ≤ y + ℓ j)
        ≤ v3Prob M (N j) (P j) (fun G => v3ChiReal G ≤ z + (-R + δ) * σ) := by
      refine v3Prob_mono M hp0 hp1 fun G hG => hG.2.trans ?_
      have h3 := mul_lt_mul_of_pos_right h1 hs
      rw [hyu]; linarith only [h3, hlσ]
    have h4 := hLip (-R) (-R + δ)
    rw [show -R + δ - -R = δ by ring, abs_of_pos hδ0] at h4
    linarith only [h2, (abs_lt.mp he1).2, h4, htailR, hRε, hδε, hε]
  · rcases lt_or_ge R u with h2 | h2
    · -- far right
      have h3 : v3Prob M (N j) (P j) (fun G => y ≤ v3ChiReal G ∧ v3ChiReal G ≤ y + ℓ j)
          + v3Prob M (N j) (P j) (fun G => v3ChiReal G ≤ z + R * σ) ≤ 1 := by
        refine (v3Prob_add_le M hp0 hp1 (C := fun _ => True) (fun _ _ => trivial)
          (fun _ _ => trivial) fun G hG hG' => ?_).trans (v3Prob_le_one M hp0 hp1 _)
        have h4 := mul_lt_mul_of_pos_right h2 hs
        have h5 := hG.1
        rw [hyu] at h5
        linarith only [h4, h5, hG']
      have h4 := stdNormalCDF_symm R
      linarith only [h3, (abs_lt.mp he2).1, h4, htailR, hRε, hε]
    · -- middle: compare with grid points
      set i := Nat.ceil ((u + R + δ) / δ) - 1 with hi
      have hq1 : 1 ≤ (u + R + δ) / δ := by
        rw [le_div_iff₀ hδ0]; linarith only [h1]
      have hc1 : 1 ≤ Nat.ceil ((u + R + δ) / δ) :=
        Nat.one_le_ceil_iff.mpr (by linarith only [hq1])
      have hicast : (i : ℝ) = (Nat.ceil ((u + R + δ) / δ) : ℝ) - 1 := by
        rw [hi, Nat.cast_sub hc1, Nat.cast_one]
      have hi1 : (i : ℝ) < (u + R + δ) / δ := by
        rw [hicast]
        have := Nat.ceil_lt_add_one (show 0 ≤ (u + R + δ) / δ by linarith only [hq1])
        linarith only [this]
      have hi2 : (u + R + δ) / δ ≤ (i : ℝ) + 1 := by
        rw [hicast]
        have := Nat.le_ceil ((u + R + δ) / δ)
        linarith only [this]
      have hXi : X i < u := by
        have := (lt_div_iff₀ hδ0).mp hi1
        rw [hX]; dsimp only; linarith only [this]
      have hXi2 : u + δ ≤ X (i + 2) := by
        have := (div_le_iff₀ hδ0).mp hi2
        rw [hX]; dsimp only; push_cast; linarith only [this]
      have hiM : i + 2 ≤ Mx := by
        have h5 : (u + R + δ) / δ ≤ (2 * R + 2 * δ) / δ :=
          div_le_div_of_nonneg_right (by linarith only [h2, hδ0]) hδ0.le
        have h6 := Nat.ceil_mono h5
        omega
      have g1 := hg i (Finset.mem_range.mpr (by omega))
      have g2 := hg (i + 2) (Finset.mem_range.mpr (by omega))
      have h3 : v3Prob M (N j) (P j) (fun G => y ≤ v3ChiReal G ∧ v3ChiReal G ≤ y + ℓ j)
          + v3Prob M (N j) (P j) (fun G => v3ChiReal G ≤ z + X i * σ)
          ≤ v3Prob M (N j) (P j) (fun G => v3ChiReal G ≤ z + X (i + 2) * σ) := by
        refine v3Prob_add_le M hp0 hp1 (fun G hG => ?_) (fun G hG => ?_) fun G hG hG' => ?_
        · have h4 := mul_le_mul_of_nonneg_right hXi2 hs.le
          have h5 := hG.2
          rw [hyu] at h5
          linarith only [h4, h5, hlσ]
        · have h4 : X i ≤ X (i + 2) := by linarith only [hXi, hXi2, hδ0]
          have h5 := mul_le_mul_of_nonneg_right h4 hs.le
          linarith only [h5, hG]
        · have h4 := mul_lt_mul_of_pos_right hXi hs
          have h5 := hG.1
          rw [hyu] at h5
          linarith only [h4, h5, hG']
      have h4 := hLip (X i) (X (i + 2))
      have h5 : X (i + 2) - X i = 2 * δ := by rw [hX]; dsimp only; push_cast; ring
      rw [h5, abs_of_pos (by linarith only [hδ0])] at h4
      linarith only [h3, (abs_lt.mp g1).1, (abs_lt.mp g2).2, h4, hδε, hε]

/-- The conclusions through all integers whenever `σ_tot → ∞` through all integers. -/
theorem thm17a_all_integers {p : ℕ → ℝ} (hp : V3Range p)
    (hσ : Tendsto (fun n => v3TwoLayerSigma n (p n)) atTop atTop) :
    (∀ x : ℝ, Tendsto (fun n => gnpProb n (p n) (fun G => ((G.chromaticNumber.toNat : ℕ) : ℝ)
        ≤ v3TLCenter n (p n) + x * v3TwoLayerSigma n (p n))) atTop (𝓝 (stdNormalCDF x))) ∧
    (∀ x : ℝ, Tendsto (fun n => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        ((G.chromaticNumber.toNat : ℕ) : ℝ)
          ≤ v3TLCenter n (p n) + x * v3TwoLayerSigma n (p n))) atTop (𝓝 (stdNormalCDF x))) ∧
    (∀ ℓ : ℕ → ℝ, Tendsto (fun n => ℓ n / v3TwoLayerSigma n (p n)) atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : ℝ,
        gnpProb n (p n) (fun G => y ≤ ((G.chromaticNumber.toNat : ℕ) : ℝ) ∧
          ((G.chromaticNumber.toNat : ℕ) : ℝ) ≤ y + ℓ n) ≤ ε ∧
        gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
          y ≤ ((G.chromaticNumber.toNat : ℕ) : ℝ) ∧
            ((G.chromaticNumber.toNat : ℕ) : ℝ) ≤ y + ℓ n) ≤ ε) := by
  have Q : V3Seq (fun n => n) p :=
    hp.seq tendsto_id (hp.half_of_width tendsto_id (hσ.eventually_ge_atTop _))
  refine ⟨fun x => v3_gaussian_law Q hσ V3Model.gnp x, fun x => v3_gaussian_law Q hσ V3Model.gnm x,
    fun ℓ hℓ ε hε => ?_⟩
  filter_upwards [v3_interval_uniform Q hσ V3Model.gnp hℓ hε,
    v3_interval_uniform Q hσ V3Model.gnm hℓ hε] with n h1 h2 y
  exact ⟨h1 y, h2 y⟩

/-- **Theorem 1.7(a), every `n`:** if `p log n ≥ 4 + 100 (log log n) / log n` and
`p log log n → 0`, then through all integers `n`, with the same centre and width in both models:
`P(χ ≤ z_n + x σ_tot) → Φ(x)`, and every interval of length `o(σ_tot)` has probability `o(1)`
uniformly in its position. -/
theorem thm17a_every_n {p : ℕ → ℝ} (hp : V3Range p)
    (hstrip : ∀ᶠ n : ℕ in atTop, 4 + 100 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
      ≤ p n * Real.log (n : ℝ)) :
    (∀ x : ℝ, Tendsto (fun n => gnpProb n (p n) (fun G => ((G.chromaticNumber.toNat : ℕ) : ℝ)
        ≤ v3TLCenter n (p n) + x * v3TwoLayerSigma n (p n))) atTop (𝓝 (stdNormalCDF x))) ∧
    (∀ x : ℝ, Tendsto (fun n => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        ((G.chromaticNumber.toNat : ℕ) : ℝ)
          ≤ v3TLCenter n (p n) + x * v3TwoLayerSigma n (p n))) atTop (𝓝 (stdNormalCDF x))) ∧
    (∀ ℓ : ℕ → ℝ, Tendsto (fun n => ℓ n / v3TwoLayerSigma n (p n)) atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : ℝ,
        gnpProb n (p n) (fun G => y ≤ ((G.chromaticNumber.toNat : ℕ) : ℝ) ∧
          ((G.chromaticNumber.toNat : ℕ) : ℝ) ≤ y + ℓ n) ≤ ε ∧
        gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
          y ≤ ((G.chromaticNumber.toNat : ℕ) : ℝ) ∧
            ((G.chromaticNumber.toNat : ℕ) : ℝ) ≤ y + ℓ n) ≤ ε) := by
  have hsq := thm17a_strip_width hp hstrip
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine thm17a_all_integers hp (tendsto_atTop_mono' atTop ?_ hsq)
  filter_upwards [hL.eventually_ge_atTop 1, hsq.eventually_ge_atTop 0] with n h1 h2
  have h3 : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := one_le_pow₀ h1
  have h4 := (le_div_iff₀ (by linarith only [h3])).mp h2
  exact div_le_self (by linarith only [h4]) h3

end ChiGnpE2E
