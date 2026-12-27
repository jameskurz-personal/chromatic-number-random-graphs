module

public import ChiGnpE2E.V3GaussianZkRk
public import ChiGnpE2E.Window52Analytic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# Theorem 1.7(b): the Second Critical Window at `4 / log n` and its Exact Cutoff `A' = 52`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

For `p = (4 + A'_n (log log n) / log n) / log n` with any bounded real sequence `A'_n`, in
`G(n, p)` and in `G(n, m)`, `m = ⌊p N⌋`, with the same centre `z_n = v3TLCenter n p` and at identical
integers (no loss in the transfer), along every sequence of integers:

* `thm17b_two_point`: if `σ_tot → 0`, then `χ ∈ {j_n, j_n + 1}` whp, `j_n = ⌊z_n + 1/2⌋`;
* `thm17b_rounded_gaussian`: if `σ_tot → t₀ ∈ (0, ∞)` and `fract z_n → u`, then
  `P(χ - ⌊z_n⌋ ≤ i) → P(⌈u + t₀ 𝒩⌉ ≤ i)` for every integer `i`;
* `thm17b_gaussian`: if `σ_tot → ∞`, then `P(χ ≤ z_n + x σ_tot) → Φ(x)`.

For fixed `A'` (`thm17b_cutoff_52`): two-point concentration along infinitely many `n` if `A' < 52`;
for `A' = 52`, `liminf σ_tot = (2 √(16 e^{3/2} / π))^{1/2} = 3.0911…`, attained along a sequence with
`μ_{α₊} / (log n)⁴ → √(16 e^{3/2} / π)`, and `χ` is not concentrated on any bounded number of integers
along any subsequence; the Gaussian law through all integers if `A' > 52`. `thm17_every_n_above_52`
is the every-`n` law for all `p log n ≥ 4 + A' (log log n) / log n`, `A' > 52`, `p log log n → 0`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical

/-! ### Part 1: Limit laws along general parameter sequences -/

/-- Union bound in both models. -/
theorem v3Prob_le_add (M : V3Model) {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {A B C : SimpleGraph (Fin n) → Prop} (h : ∀ G, C G → A G ∨ B G) :
    v3Prob M n p C ≤ v3Prob M n p A + v3Prob M n p B := by
  cases M with
  | gnp => exact (gnpProb_mono h0 h1 h).trans (gnpProb_union_le h0 h1 A B)
  | gnm =>
    change gnmProb n _ C ≤ gnmProb n _ A + gnmProb n _ B
    unfold gnmProb
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Nat.cast_add, Nat.cast_le]
    refine (Finset.card_le_card (t := (graphsWithEdges n (v3EdgeCount n p)).filter A
      ∪ (graphsWithEdges n (v3EdgeCount n p)).filter B) fun G hG => ?_).trans
      (Finset.card_union_le _ _)
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hG
    rcases h G h3 with h4 | h4
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h2, h4⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, h4⟩)

/-- The centre tends to infinity. -/
theorem v3_center_ge {n : ℕ} {p : ℝ} (B : V3Base n p) : v3L n ≤ v3TLCenter n p :=
  ((le_self_pow₀ (le_trans (by norm_num) B.sizes.L_big) (by norm_num)).trans B.sizes.m_lo).trans
    (v3_sigma_vs_center B).2.2

/-- **Vanishing width: two-point concentration in both models.** -/
theorem v3_two_point_law {N : ℕ → ℕ} {P : ℕ → ℝ} (Q : V3Seq N P)
    (hσ : Tendsto (fun j => v3TwoLayerSigma (N j) (P j)) atTop (𝓝 0)) (M : V3Model) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G =>
      G.chromaticNumber = ((Nat.floor (v3TLCenter (N j) (P j) + 1 / 2) : ℕ) : ℕ∞) ∨
      G.chromaticNumber = ((Nat.floor (v3TLCenter (N j) (P j) + 1 / 2) + 1 : ℕ) : ℕ∞)))
      atTop (𝓝 1) := by
  set J : ℕ → ℕ := fun j => Nat.floor (v3TLCenter (N j) (P j) + 1 / 2) with hJ
  have hJb : ∀ᶠ j in atTop, V3Base (N j) (P j) ∧ 1 ≤ J j ∧
      (J j : ℝ) ≤ v3TLCenter (N j) (P j) + 1 / 2 ∧ v3TLCenter (N j) (P j) - 1 / 2 < (J j : ℝ) := by
    filter_upwards [Q.base, Q.L_top.eventually_ge_atTop 2] with j B h2
    have h3 := v3_center_ge B
    have h4 : 0 ≤ v3TLCenter (N j) (P j) + 1 / 2 := by linarith only [h2, h3]
    refine ⟨B, Nat.le_floor (by push_cast; linarith only [h2, h3]), Nat.floor_le h4, ?_⟩
    have := Nat.lt_floor_add_one (v3TLCenter (N j) (P j) + 1 / 2)
    change _ < ((Nat.floor _ : ℕ) : ℝ)
    linarith only [this]
  have hnear : ∀ K : ℕ → ℕ, (∀ᶠ j in atTop, |(K j : ℝ) - v3TLCenter (N j) (P j)| ≤ 2) →
      V3Near N K P := by
    intro K hK
    refine v3_near_of_bounded Q (C := 2) ?_
    filter_upwards [hK, Q.base] with j h1 B
    linarith only [h1, (v3_sigma_vs_center B).1]
  -- the upper integer
  have hup : ∀ᶠ j in atTop, 1 / 2 ≤ ((J j + 1 : ℕ) : ℝ) - v3TLCenter (N j) (P j) ∧
      ((J j + 1 : ℕ) : ℝ) - v3TLCenter (N j) (P j) ≤ 2 := by
    filter_upwards [hJb] with j ⟨_, _, h3, h4⟩
    push_cast
    constructor <;> linarith only [h3, h4]
  have hlo : ∀ᶠ j in atTop, ((J j - 1 : ℕ) : ℝ) - v3TLCenter (N j) (P j) ≤ -(1 / 2) ∧
      -2 ≤ ((J j - 1 : ℕ) : ℝ) - v3TLCenter (N j) (P j) := by
    filter_upwards [hJb] with j ⟨_, h2, h3, h4⟩
    rw [Nat.cast_sub h2, Nat.cast_one]
    constructor <;> linarith only [h3, h4]
  have n1 : V3Near N (fun j => J j + 1) P := hnear _ (by
    filter_upwards [hup] with j ⟨h1, h2⟩
    rw [abs_le]; constructor <;> linarith only [h1, h2])
  have n2 : V3Near N (fun j => J j - 1) P := hnear _ (by
    filter_upwards [hlo] with j ⟨h1, h2⟩
    rw [abs_le]; constructor <;> linarith only [h1, h2])
  have l1 := v3_both_models Q n1 (fun P' hf => (v3_degenerate_limit Q n1 hf hσ).1 hup) M
  have l2 := v3_both_models Q n2 (fun P' hf => (v3_degenerate_limit Q n2 hf hσ).2 hlo) M
  have l3 := l1.sub l2
  rw [sub_zero] at l3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l3 tendsto_const_nhds ?_ ?_
  · filter_upwards [hJb] with j ⟨B, h2, _, _⟩
    have h5 := v3Prob_le_add M B.hp0.le (by linarith only [B.hp1] : P j ≤ 1)
      (A := fun G : SimpleGraph (Fin (N j)) => G.chromaticNumber = ((J j : ℕ) : ℕ∞) ∨
        G.chromaticNumber = ((J j + 1 : ℕ) : ℕ∞))
      (B := fun G => G.chromaticNumber ≤ ((J j - 1 : ℕ) : ℕ∞))
      (C := fun G => G.chromaticNumber ≤ ((J j + 1 : ℕ) : ℕ∞)) (fun G hG => by
        rw [← v3ChiReal_coe G] at hG ⊢
        rw [Nat.cast_le] at hG
        simp only [Nat.cast_le, Nat.cast_inj]
        omega)
    linarith only [h5]
  · filter_upwards [Q.base] with j B
    exact v3Prob_le_one M B.hp0.le (by linarith only [B.hp1]) _

/-- **Finite positive width: rounded normal law in both models.** -/
theorem v3_rounded_law {N : ℕ → ℕ} {P : ℕ → ℝ} (Q : V3Seq N P) {t₀ u : ℝ} (ht₀ : 0 < t₀)
    (hσ : Tendsto (fun j => v3TwoLayerSigma (N j) (P j)) atTop (𝓝 t₀))
    (hu : Tendsto (fun j => Int.fract (v3TLCenter (N j) (P j))) atTop (𝓝 u)) (M : V3Model) (i : ℤ) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G =>
      ((G.chromaticNumber.toNat : ℕ) : ℤ) - ⌊v3TLCenter (N j) (P j)⌋ ≤ i))
      atTop (𝓝 (stdNormalCDF (((i : ℝ) - u) / t₀))) := by
  set K : ℕ → ℕ := fun j => (⌊v3TLCenter (N j) (P j)⌋ + i).toNat with hK
  have hpos : ∀ᶠ j in atTop, 0 ≤ ⌊v3TLCenter (N j) (P j)⌋ + i := by
    filter_upwards [Q.base, Q.L_top.eventually_ge_atTop (|(i : ℝ)| + 1)] with j B h2
    have h3 := v3_center_ge B
    have h4 := Int.lt_floor_add_one (v3TLCenter (N j) (P j))
    have h5 := neg_abs_le (i : ℝ)
    have h6 : (0 : ℝ) ≤ ((⌊v3TLCenter (N j) (P j)⌋ + i : ℤ) : ℝ) := by
      push_cast; linarith only [h2, h3, h4, h5]
    exact_mod_cast h6
  have hKz : ∀ᶠ j in atTop, (K j : ℝ) - v3TLCenter (N j) (P j)
      = (i : ℝ) - Int.fract (v3TLCenter (N j) (P j)) := by
    filter_upwards [hpos] with j h1
    have h2 : ((K j : ℕ) : ℤ) = ⌊v3TLCenter (N j) (P j)⌋ + i := Int.toNat_of_nonneg h1
    have h3 : (K j : ℝ) = (⌊v3TLCenter (N j) (P j)⌋ : ℝ) + (i : ℝ) := by exact_mod_cast h2
    have h4 := Int.floor_add_fract (v3TLCenter (N j) (P j))
    linarith only [h3, h4]
  have hnear : V3Near N K P := by
    refine v3_near_of_bounded Q (C := |(i : ℝ)| + 1) ?_
    filter_upwards [hKz, Q.base] with j h1 B
    have h2 := (v3_sigma_vs_center B).1
    have h3 : 0 ≤ (|(i : ℝ)| + 1) * v3TwoLayerSigma (N j) (P j) :=
      mul_nonneg (by positivity) h2
    rw [h1]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_of_nonneg (Int.fract_nonneg (v3TLCenter (N j) (P j)))]
    linarith only [h3, (Int.fract_lt_one (v3TLCenter (N j) (P j))).le]
  have hx : Tendsto (fun j => ((K j : ℝ) - v3TLCenter (N j) (P j))
      / v3TwoLayerSigma (N j) (P j)) atTop (𝓝 (((i : ℝ) - u) / t₀)) := by
    refine ((hu.const_sub (i : ℝ)).div hσ ht₀.ne').congr' ?_
    filter_upwards [hKz] with j h1
    rw [h1]; rfl
  have hlim := v3_both_models Q hnear (fun P' hf => v3_gaussian_limit Q hnear hf (half_pos ht₀)
    (hσ.eventually (Ici_mem_nhds (by linarith only [ht₀] : t₀ / 2 < t₀))) hx) M
  refine hlim.congr' ?_
  filter_upwards [hpos] with j h1
  congr 1
  funext G
  have h2 : ((K j : ℕ) : ℤ) = ⌊v3TLCenter (N j) (P j)⌋ + i := Int.toNat_of_nonneg h1
  refine propext ?_
  rw [← v3ChiReal_le_nat_iff]
  unfold v3ChiReal
  rw [Nat.cast_le]
  omega

/-- `Φ` is the distribution function of the standard normal law. -/
theorem stdNormalCDF_eq_gaussianReal (t : ℝ) :
    stdNormalCDF t = (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t) := by
  rw [Measure.real, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ =>
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
  unfold stdNormalCDF
  refine setIntegral_congr_fun measurableSet_Iic fun x _ => ?_
  unfold stdNormalPDF ProbabilityTheory.gaussianPDFReal
  simp

/-- `Φ((i - u) / t₀) = P(⌈u + t₀ 𝒩⌉ ≤ i)`. -/
theorem stdNormalCDF_rounded {t₀ : ℝ} (ht₀ : 0 < t₀) (u : ℝ) (i : ℤ) :
    stdNormalCDF (((i : ℝ) - u) / t₀)
      = (ProbabilityTheory.gaussianReal 0 1).real {x : ℝ | ⌈u + t₀ * x⌉ ≤ i} := by
  rw [stdNormalCDF_eq_gaussianReal]
  congr 1
  ext x
  rw [Set.mem_Iic, Set.mem_ofPred_eq, Int.ceil_le, le_div_iff₀ ht₀]
  constructor <;> intro h <;> linarith only [h]

/-- `0 < Φ < 1`. -/
theorem stdNormalCDF_mem_Ioo (t : ℝ) : 0 < stdNormalCDF t ∧ stdNormalCDF t < 1 := by
  have hpos : ∀ s : ℝ, 0 < stdNormalCDF s := by
    intro s
    rw [stdNormalCDF_eq_gaussianReal]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro h
    have h1 := ProbabilityTheory.gaussianReal_absolutelyContinuous' 0
      (one_ne_zero : (1 : NNReal) ≠ 0) h
    rw [Real.volume_Iic] at h1
    exact ENNReal.top_ne_zero h1
  refine ⟨hpos t, ?_⟩
  linarith only [hpos (-t), stdNormalCDF_symm t]

/-- If the law puts limiting mass below `α_j` and above `β_j`, no interval of length
`≤ β_j - α_j` carries almost all the mass. -/
theorem v3_spread_bound {N : ℕ → ℕ} {P : ℕ → ℝ} (Q : V3Seq N P) (M : V3Model) {α β : ℕ → ℝ}
    {a b ℓ : ℝ} (ha : 0 < a) (hb : b < 1)
    (hα : Tendsto (fun j => v3Prob M (N j) (P j) (fun G => v3ChiReal G ≤ α j)) atTop (𝓝 a))
    (hβ : Tendsto (fun j => v3Prob M (N j) (P j) (fun G => v3ChiReal G ≤ β j)) atTop (𝓝 b))
    (hαβ : ∀ᶠ j in atTop, ℓ ≤ β j - α j) :
    ∃ c : ℝ, c < 1 ∧ ∀ᶠ j in atTop, ∀ y : ℝ,
      v3Prob M (N j) (P j) (fun G => y ≤ v3ChiReal G ∧ v3ChiReal G ≤ y + ℓ) ≤ c := by
  set η := min a (1 - b) / 2 with hη
  have hη0 : 0 < η := by
    have : 0 < min a (1 - b) := lt_min ha (by linarith only [hb])
    linarith only [hη, this]
  have hηa : 2 * η ≤ a := by rw [hη]; linarith only [min_le_left a (1 - b)]
  have hηb : 2 * η ≤ 1 - b := by rw [hη]; linarith only [min_le_right a (1 - b)]
  refine ⟨1 - η, by linarith only [hη0], ?_⟩
  filter_upwards [hα.eventually (Ioi_mem_nhds (by linarith only [hηa, hη0] : η < a)),
    hβ.eventually (Iio_mem_nhds (by linarith only [hηb, hη0] : b < 1 - η)), hαβ, Q.base]
    with j h1 h2 h3 B y
  have hp0 := B.hp0.le
  have hp1 : P j ≤ 1 := by linarith only [B.hp1]
  have h1' : η < v3Prob M (N j) (P j) (fun G => v3ChiReal G ≤ α j) := h1
  have h2' : v3Prob M (N j) (P j) (fun G => v3ChiReal G ≤ β j) < 1 - η := h2
  rcases le_or_gt y (α j) with hy | hy
  · -- the interval lies below `β`
    refine (v3Prob_mono M hp0 hp1 fun G hG => ?_).trans h2'.le
    linarith only [hG.2, hy, h3]
  · -- the interval avoids `{χ ≤ α}`
    have h4 := (v3Prob_add_le M hp0 hp1 (A := fun G : SimpleGraph (Fin (N j)) =>
        y ≤ v3ChiReal G ∧ v3ChiReal G ≤ y + ℓ) (B := fun G => v3ChiReal G ≤ α j) (C := fun _ => True)
        (fun _ _ => trivial) (fun _ _ => trivial) fun G hG hG' => by
          linarith only [hG.1, hG', hy]).trans (v3Prob_le_one M hp0 hp1 _)
    linarith only [h4, h1']

/-- **No concentration on boundedly many integers** when `σ_tot` stays bounded away from `0`. -/
theorem v3_no_bounded_concentration {N : ℕ → ℕ} {P : ℕ → ℝ} (Q : V3Seq N P) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hσ : ∀ᶠ j in atTop, s₀ ≤ v3TwoLayerSigma (N j) (P j)) (M : V3Model) (ℓ : ℕ) :
    ∃ c : ℝ, c < 1 ∧ ∀ᶠ j in atTop, ∀ y : ℝ,
      v3Prob M (N j) (P j) (fun G => y ≤ v3ChiReal G ∧ v3ChiReal G ≤ y + (ℓ : ℝ)) ≤ c := by
  by_contra hcon
  push Not at hcon
  -- extract a bad sequence
  have hfreq : ∀ i : ℕ, ∃ᶠ j in atTop, ∃ y : ℝ, 1 - 1 / ((i : ℝ) + 2)
      < v3Prob M (N j) (P j) (fun G => y ≤ v3ChiReal G ∧ v3ChiReal G ≤ y + (ℓ : ℝ)) := by
    intro i
    have h1 := hcon (1 - 1 / ((i : ℝ) + 2)) (by
      have : (0 : ℝ) < 1 / ((i : ℝ) + 2) := by positivity
      linarith only [this])
    exact h1
  obtain ⟨ψ, hψ, hbad⟩ := extraction_forall_of_frequently hfreq
  have hψT := hψ.tendsto_atTop
  -- compactness of `(1 / σ, fract z)`
  have hσψ := hψT.eventually hσ
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp hσψ
  set v : ℕ → ℝ × ℝ := fun i => (1 / v3TwoLayerSigma (N (ψ (i + i₀))) (P (ψ (i + i₀))),
    Int.fract (v3TLCenter (N (ψ (i + i₀))) (P (ψ (i + i₀))))) with hv
  have hvmem : ∀ i, v i ∈ Set.Icc (0 : ℝ) (1 / s₀) ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro i
    have h1 := hi₀ (i + i₀) (Nat.le_add_left _ _)
    refine ⟨⟨?_, one_div_le_one_div_of_le hs₀ h1⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    exact (one_div_pos.mpr (lt_of_lt_of_le hs₀ h1)).le
  obtain ⟨⟨w, u⟩, hwu, χs, hχs, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hvmem
  set ω : ℕ → ℕ := fun i => ψ (χs i + i₀) with hω
  have hωT : Tendsto ω atTop atTop :=
    hψT.comp ((tendsto_add_atTop_nat i₀).comp hχs.tendsto_atTop)
  have hw : Tendsto (fun i => 1 / v3TwoLayerSigma (N (ω i)) (P (ω i))) atTop (𝓝 w) :=
    (continuous_fst.tendsto _).comp hlim
  have hu : Tendsto (fun i => Int.fract (v3TLCenter (N (ω i)) (P (ω i)))) atTop (𝓝 u) :=
    (continuous_snd.tendsto _).comp hlim
  have Q' : V3Seq (fun i => N (ω i)) (fun i => P (ω i)) :=
    ⟨hωT.eventually Q.base, Q.hN.comp hωT, Q.hH.comp hωT⟩
  have hσω : ∀ᶠ i in atTop, s₀ ≤ v3TwoLayerSigma (N (ω i)) (P (ω i)) := hωT.eventually hσ
  have hspread : ∃ c : ℝ, c < 1 ∧ ∀ᶠ i in atTop, ∀ y : ℝ,
      v3Prob M (N (ω i)) (P (ω i)) (fun G => y ≤ v3ChiReal G ∧ v3ChiReal G ≤ y + (ℓ : ℝ)) ≤ c := by
    rcases hwu.1.1.eq_or_lt with h0 | h0
    · -- `σ → ∞`
      have hσT : Tendsto (fun i => v3TwoLayerSigma (N (ω i)) (P (ω i))) atTop atTop := by
        have h1 : Tendsto (fun i => 1 / v3TwoLayerSigma (N (ω i)) (P (ω i))) atTop (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨by
            have h0' : (0 : ℝ) = w := h0
            rw [h0']; exact hw, ?_⟩
          filter_upwards [hσω] with i h2
          exact one_div_pos.mpr (lt_of_lt_of_le hs₀ h2)
        refine (Tendsto.inv_tendsto_nhdsGT_zero h1).congr fun i => ?_
        rw [Pi.inv_apply, one_div, inv_inv]
      refine v3_spread_bound Q' M (stdNormalCDF_mem_Ioo (-1)).1 (stdNormalCDF_mem_Ioo 1).2
        (v3_gaussian_law Q' hσT M (-1)) (v3_gaussian_law Q' hσT M 1) ?_
      filter_upwards [hσT.eventually_ge_atTop (ℓ : ℝ)] with i h1
      have h2 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
      linarith only [h1, h2]
    · -- `σ → 1 / w`
      have h0' : 0 < w := h0
      have hσT : Tendsto (fun i => v3TwoLayerSigma (N (ω i)) (P (ω i))) atTop (𝓝 (1 / w)) := by
        refine ((tendsto_const_nhds (x := (1 : ℝ))).div hw h0'.ne').congr fun i => ?_
        rw [Pi.div_apply, one_div_one_div]
      have ht : 0 < 1 / w := one_div_pos.mpr h0'
      have hconv : ∀ i₁ : ℤ, Tendsto (fun i => v3Prob M (N (ω i)) (P (ω i)) (fun G => v3ChiReal G
          ≤ (⌊v3TLCenter (N (ω i)) (P (ω i))⌋ : ℝ) + (i₁ : ℝ))) atTop
          (𝓝 (stdNormalCDF (((i₁ : ℝ) - u) / (1 / w)))) := by
        intro i₁
        refine (v3_rounded_law Q' ht hσT hu M i₁).congr fun i => ?_
        congr 1
        funext G
        refine propext ?_
        unfold v3ChiReal
        constructor
        · intro h
          have h1 : ((G.chromaticNumber.toNat : ℕ) : ℤ)
              ≤ ⌊v3TLCenter (N (ω i)) (P (ω i))⌋ + i₁ := by linarith only [h]
          exact_mod_cast h1
        · intro h
          have h1 : ((G.chromaticNumber.toNat : ℕ) : ℤ)
              ≤ ⌊v3TLCenter (N (ω i)) (P (ω i))⌋ + i₁ := by exact_mod_cast h
          linarith only [h1]
      refine v3_spread_bound Q' M (stdNormalCDF_mem_Ioo _).1 (stdNormalCDF_mem_Ioo _).2
        (hconv (-(ℓ : ℤ))) (hconv (ℓ : ℤ)) ?_
      filter_upwards with i
      push_cast
      have h2 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
      linarith only [h2]
  obtain ⟨c, hc1, hc⟩ := hspread
  -- contradiction with the bad sequence
  have hsmall : Tendsto (fun i : ℕ => 1 / (((χs i + i₀ : ℕ) : ℝ) + 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp
      ((tendsto_add_atTop_nat i₀).comp hχs.tendsto_atTop))
  obtain ⟨i, h1, h2⟩ := (hc.and (hsmall.eventually (Iio_mem_nhds
    (by linarith only [hc1] : 0 < 1 - c)))).exists
  obtain ⟨y, hy⟩ := hbad (χs i + i₀)
  have h3 := h1 y
  have h4 : 1 / (((χs i + i₀ : ℕ) : ℝ) + 2) < 1 - c := h2
  have h5 : 1 - 1 / (((χs i + i₀ : ℕ) : ℝ) + 2)
      < v3Prob M (N (ω i)) (P (ω i)) (fun G => y ≤ v3ChiReal G ∧ v3ChiReal G ≤ y + (ℓ : ℝ)) := hy
  linarith only [h3, h4, h5]

/-! ### Part 2: The window `p = (4 + A'_n (log log n) / log n) / log n` -/

/-- `log log n / log n → 0`. -/
theorem v3_loglog_div_log : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
    atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 1 one_ne_zero
  exact h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- The window lies in the range of Theorem 1.7(a). -/
theorem win52_range {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    V3Range (win52PSeq A') := by
  obtain ⟨M, hM⟩ := hA'
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => A' n * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using v3_loglog_div_log.abs.const_mul M)
    filter_upwards [hM] with n h1
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hpL : ∀ᶠ n : ℕ in atTop, win52PSeq A' n * Real.log (n : ℝ)
      = 4 + A' n * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
    filter_upwards [hL.eventually_gt_atTop 0] with n h1
    unfold win52PSeq
    rw [div_mul_cancel₀ _ h1.ne', mul_div_assoc]
  constructor
  · filter_upwards [hpL, hsmall.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with n h1 h2
    have h3 : -1 < A' n * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := h2
    rw [h1]; linarith only [h3]
  · have h1 := (hsmall.const_add 4).mul v3_loglog_div_log
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hpL, hL.eventually_gt_atTop 0] with n h2 h3
    rw [← h2]
    field_simp

/-- Sequences of integers in the window satisfy `V3Seq`. -/
theorem win52_seq {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : V3Seq φ (fun j => win52PSeq A' (φ j)) := by
  refine (win52_range hA').seq hφ ?_
  filter_upwards [hφ.eventually (win52_pqH_eventually hA')] with j ⟨_, h2, _, _, _, _, _, h8⟩
  have h9 : v3H (win52PSeq A' (φ j)) ≤ v3L (φ j) / 3 := h8
  have h10 : (100 : ℝ) ≤ v3L (φ j) := h2
  linarith only [h9, h10]

/-- The width of the analytic backbone is the width of the limit laws. -/
theorem win52_sigma_eq {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) :
    ∀ᶠ n : ℕ in atTop, win52SigmaTotSeq A' n = v3TwoLayerSigma n (win52PSeq A' n) ∧
      win52MuASeq A' n = v3Mu n (win52PSeq A' n) (v3ACut n (win52PSeq A' n)) := by
  filter_upwards [win52_pqH_eventually hA', (win52_seq hA' tendsto_id).base]
    with n ⟨h1, _, h3, h4, h5, h6, _, _⟩ B
  have hB : V3Base n (win52PSeq A' n) := B
  set p := win52PSeq A' n with hp
  have hq : win52QSeq A' n = v3q p := rfl
  have hH : win52HSeq A' n = v3H p := rfl
  have hs : win52S0Seq A' n = v3S0 n p := by
    have e1 := saddleS0_spec (H := v3H p) (n := n) h6 h1
    have e2 := v3S0_spec h1 h3 (by linarith only [h4])
    exact (saddleS0_exists_unique h6 h1).unique e1 ⟨e2.1, e2.2.2⟩
  have hD : win52DSeq A' n = v3D n p := by
    rw [win52DSeq_eq_s0_mul_log h5 h1, hs]; rfl
  have hmu : ∀ j, win52MuSeq A' n j = v3Mu n p j := fun j => rfl
  have ha : win52AlphaPlusSeq A' n = v3ACut n p := rfl
  have hT : ∀ j, win52TSeq A' n j = v3TProxy n p j := by
    intro j
    unfold win52TSeq v3TProxy
    rw [hs, hH, hq]
    have : v3q p = 1 / v3H p := hB.sizes.q_eq
    rw [this]
  have hA : win52ASqSeq A' n = v3Mu n p (v3ACut n p)
        * (Real.log (1 + v3TProxy n p (v3ACut n p) / v3Mu n p (v3ACut n p))) ^ 2
      + v3Mu n p (v3ACut n p - 1)
        * (Real.log (1 + v3TProxy n p (v3ACut n p - 1) / v3Mu n p (v3ACut n p - 1))) ^ 2 := by
    unfold win52ASqSeq win52MuASeq win52MuBSeq win52TASeq win52TBSeq win52BSeq
    rw [hT, hT, hmu, hmu, ha]
  refine ⟨?_, by unfold win52MuASeq; rw [hmu, ha]⟩
  unfold win52SigmaTotSeq win52SigmaTotSqSeq v3TwoLayerSigma v3TwoLayerA
  rw [hA, hD, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (v3_sigma_facts hB).1.le]

/-- **Theorem 1.7(b), vanishing width.** With `j_n = ⌊z_n + 1/2⌋`: `χ ∈ {j_n, j_n + 1}` whp in both
models, along every sequence of integers with `σ_tot → 0`. -/
theorem thm17b_two_point {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hσ : Tendsto (fun j => v3TwoLayerSigma (φ j) (win52PSeq A' (φ j))) atTop (𝓝 0)) :
    Tendsto (fun j => gnpProb (φ j) (win52PSeq A' (φ j)) (fun G =>
      G.chromaticNumber = ((Nat.floor (v3TLCenter (φ j) (win52PSeq A' (φ j)) + 1 / 2) : ℕ) : ℕ∞) ∨
      G.chromaticNumber
        = ((Nat.floor (v3TLCenter (φ j) (win52PSeq A' (φ j)) + 1 / 2) + 1 : ℕ) : ℕ∞)))
      atTop (𝓝 1) ∧
    Tendsto (fun j => gnmProb (φ j) (Nat.floor (win52PSeq A' (φ j) * ((φ j).choose 2 : ℝ)))
      (fun G =>
      G.chromaticNumber = ((Nat.floor (v3TLCenter (φ j) (win52PSeq A' (φ j)) + 1 / 2) : ℕ) : ℕ∞) ∨
      G.chromaticNumber
        = ((Nat.floor (v3TLCenter (φ j) (win52PSeq A' (φ j)) + 1 / 2) + 1 : ℕ) : ℕ∞)))
      atTop (𝓝 1) :=
  ⟨v3_two_point_law (win52_seq hA' hφ) hσ V3Model.gnp,
    v3_two_point_law (win52_seq hA' hφ) hσ V3Model.gnm⟩

/-- **Theorem 1.7(b), positive finite width.** If `σ_tot → t₀ ∈ (0, ∞)` and `fract z_n → u`, then
`P(χ - ⌊z_n⌋ ≤ i) → P(⌈u + t₀ 𝒩⌉ ≤ i)` for every integer `i`, in both models. -/
theorem thm17b_rounded_gaussian {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {t₀ u : ℝ} (ht₀ : 0 < t₀)
    (hσ : Tendsto (fun j => v3TwoLayerSigma (φ j) (win52PSeq A' (φ j))) atTop (𝓝 t₀))
    (hu : Tendsto (fun j => Int.fract (v3TLCenter (φ j) (win52PSeq A' (φ j)))) atTop (𝓝 u)) (i : ℤ) :
    Tendsto (fun j => gnpProb (φ j) (win52PSeq A' (φ j)) (fun G =>
      ((G.chromaticNumber.toNat : ℕ) : ℤ) - ⌊v3TLCenter (φ j) (win52PSeq A' (φ j))⌋ ≤ i)) atTop
      (𝓝 ((ProbabilityTheory.gaussianReal 0 1).real {x : ℝ | ⌈u + t₀ * x⌉ ≤ i})) ∧
    Tendsto (fun j => gnmProb (φ j) (Nat.floor (win52PSeq A' (φ j) * ((φ j).choose 2 : ℝ)))
      (fun G =>
      ((G.chromaticNumber.toNat : ℕ) : ℤ) - ⌊v3TLCenter (φ j) (win52PSeq A' (φ j))⌋ ≤ i)) atTop
      (𝓝 ((ProbabilityTheory.gaussianReal 0 1).real {x : ℝ | ⌈u + t₀ * x⌉ ≤ i})) := by
  rw [← stdNormalCDF_rounded ht₀]
  exact ⟨v3_rounded_law (win52_seq hA' hφ) ht₀ hσ hu V3Model.gnp i,
    v3_rounded_law (win52_seq hA' hφ) ht₀ hσ hu V3Model.gnm i⟩

/-- **Theorem 1.7(b), diverging width.** -/
theorem thm17b_gaussian {A' : ℕ → ℝ} (hA' : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ M) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hσ : Tendsto (fun j => v3TwoLayerSigma (φ j) (win52PSeq A' (φ j))) atTop atTop) (x : ℝ) :
    Tendsto (fun j => gnpProb (φ j) (win52PSeq A' (φ j)) (fun G =>
      ((G.chromaticNumber.toNat : ℕ) : ℝ) ≤ v3TLCenter (φ j) (win52PSeq A' (φ j))
        + x * v3TwoLayerSigma (φ j) (win52PSeq A' (φ j)))) atTop (𝓝 (stdNormalCDF x)) ∧
    Tendsto (fun j => gnmProb (φ j) (Nat.floor (win52PSeq A' (φ j) * ((φ j).choose 2 : ℝ)))
      (fun G =>
      ((G.chromaticNumber.toNat : ℕ) : ℝ) ≤ v3TLCenter (φ j) (win52PSeq A' (φ j))
        + x * v3TwoLayerSigma (φ j) (win52PSeq A' (φ j)))) atTop (𝓝 (stdNormalCDF x)) :=
  ⟨thm17a_gaussian_gnp (win52_range hA') hφ hσ x, thm17a_gaussian_gnm (win52_range hA') hφ hσ x⟩

/-! ### Part 3: The exact cutoff `A' = 52` -/

theorem win52_const_bounded (A' : ℝ) : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |(fun _ : ℕ => A') n| ≤ M :=
  ⟨|A'|, Eventually.of_forall fun _ => le_rfl⟩

/-- Limits of the backbone width along sequences are limits of `σ_tot`. -/
theorem win52_sigma_tendsto (A' : ℝ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {l : Filter ℝ}
    (h : Tendsto (fun j => win52SigmaTot A' (φ j)) atTop l) :
    Tendsto (fun j => v3TwoLayerSigma (φ j) (win52P A' (φ j))) atTop l :=
  h.congr' ((hφ.eventually (win52_sigma_eq (win52_const_bounded A'))).mono fun _ h1 => h1.1)

/-- **`A' < 52`:** two-point concentration along infinitely many `n`, in both models. -/
theorem thm17b_below_52 {A' : ℝ} (hA : A' < 52) : ∃ ns : ℕ → ℕ, StrictMono ns ∧
    Tendsto (fun j => v3TwoLayerSigma (ns j) (win52P A' (ns j))) atTop (𝓝 0) ∧
    Tendsto (fun j => gnpProb (ns j) (win52P A' (ns j)) (fun G =>
      G.chromaticNumber = ((Nat.floor (v3TLCenter (ns j) (win52P A' (ns j)) + 1 / 2) : ℕ) : ℕ∞) ∨
      G.chromaticNumber
        = ((Nat.floor (v3TLCenter (ns j) (win52P A' (ns j)) + 1 / 2) + 1 : ℕ) : ℕ∞)))
      atTop (𝓝 1) ∧
    Tendsto (fun j => gnmProb (ns j) (Nat.floor (win52P A' (ns j) * ((ns j).choose 2 : ℝ)))
      (fun G =>
      G.chromaticNumber = ((Nat.floor (v3TLCenter (ns j) (win52P A' (ns j)) + 1 / 2) : ℕ) : ℕ∞) ∨
      G.chromaticNumber
        = ((Nat.floor (v3TLCenter (ns j) (win52P A' (ns j)) + 1 / 2) + 1 : ℕ) : ℕ∞)))
      atTop (𝓝 1) := by
  obtain ⟨ns, hns, h⟩ := (window52_cutoff_trichotomy A').2.2 hA
  have hσ := win52_sigma_tendsto A' hns.tendsto_atTop h
  exact ⟨ns, hns, hσ, thm17b_two_point (win52_const_bounded A') hns.tendsto_atTop hσ⟩

/-- **`A' = 52`, the width:** `liminf σ_tot = win52MinSigma = (2 √(16 e^{3/2} / π))^{1/2}`, attained
along a sequence with `μ_{α₊} / (log n)⁴ → win52RStar = √(16 e^{3/2} / π)`. -/
theorem thm17b_at_52_width :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, win52MinSigma - ε ≤ v3TwoLayerSigma n (win52P 52 n)) ∧
    (∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun j => v3Mu (ns j) (win52P 52 (ns j)) (v3ACut (ns j) (win52P 52 (ns j)))
        / Real.log (ns j : ℝ) ^ (4 : ℝ)) atTop (𝓝 win52RStar) ∧
      Tendsto (fun j => v3TwoLayerSigma (ns j) (win52P 52 (ns j))) atTop (𝓝 win52MinSigma)) ∧
    win52MinSigma = Real.sqrt (2 * Real.sqrt (16 * Real.exp (3 / 2) / Real.pi)) ∧
    ((3.0911 : ℝ) < win52MinSigma ∧ win52MinSigma < 3.0912) ∧
    ((4.7775 : ℝ) < win52RStar ∧ win52RStar < 4.7776) := by
  obtain ⟨h1, ns, hns, h2, h3⟩ := (window52_cutoff_trichotomy 52).2.1 rfl
  refine ⟨fun ε hε => ?_, ⟨ns, hns, ?_, win52_sigma_tendsto 52 hns.tendsto_atTop h3⟩, rfl,
    win52MinSigma_bounds, win52RStar_bounds⟩
  · filter_upwards [h1 ε hε, win52_sigma_eq (win52_const_bounded 52)] with n h4 h5
    exact h4.trans (le_of_eq h5.1)
  · refine h2.congr' ?_
    filter_upwards [hns.tendsto_atTop.eventually (win52_sigma_eq (win52_const_bounded 52))] with j h5
    have h6 : win52MuA 52 (ns j)
        = v3Mu (ns j) (win52P 52 (ns j)) (v3ACut (ns j) (win52P 52 (ns j))) := h5.2
    rw [h6]

/-- **`A' = 52`, no bounded concentration:** for every length `ℓ` there is `c < 1` such that for all
large `n` no interval of length `ℓ` has probability above `c`, in either model. In particular `χ`
is not concentrated on any bounded number of integers along any sequence of integers. -/
theorem thm17b_at_52_no_concentration (ℓ : ℕ) : ∃ c : ℝ, c < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
    gnpProb n (win52P 52 n) (fun G => y ≤ ((G.chromaticNumber.toNat : ℕ) : ℝ) ∧
      ((G.chromaticNumber.toNat : ℕ) : ℝ) ≤ y + (ℓ : ℝ)) ≤ c ∧
    gnmProb n (Nat.floor (win52P 52 n * (n.choose 2 : ℝ))) (fun G =>
      y ≤ ((G.chromaticNumber.toNat : ℕ) : ℝ) ∧
      ((G.chromaticNumber.toNat : ℕ) : ℝ) ≤ y + (ℓ : ℝ)) ≤ c := by
  have hσ : ∀ᶠ n : ℕ in atTop, (3 : ℝ) ≤ v3TwoLayerSigma n (win52P 52 n) := by
    filter_upwards [thm17b_at_52_width.1 (1 / 100) (by norm_num)] with n h1
    linarith only [h1, win52MinSigma_bounds.1]
  have Q := win52_seq (win52_const_bounded 52) tendsto_id
  obtain ⟨c₁, h1, h2⟩ := v3_no_bounded_concentration Q (by norm_num) hσ V3Model.gnp ℓ
  obtain ⟨c₂, h3, h4⟩ := v3_no_bounded_concentration Q (by norm_num) hσ V3Model.gnm ℓ
  refine ⟨max c₁ c₂, max_lt h1 h3, ?_⟩
  filter_upwards [h2, h4] with n h5 h6 y
  exact ⟨(h5 y).trans (le_max_left _ _), (h6 y).trans (le_max_right _ _)⟩

/-- **Width for every `n` above the cutoff:** `p log n ≥ 4 + A' (log log n) / log n` with fixed
`A' > 52` and `p log log n → 0` give `σ_tot → ∞` through all integers. -/
theorem thm17_width_above_52 {A' : ℝ} (hA : 52 < A') {p : ℕ → ℝ} (hp : V3Range p)
    (hstrip : ∀ᶠ n : ℕ in atTop, 4 + A' * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
      ≤ p n * Real.log (n : ℝ)) :
    Tendsto (fun n => v3TwoLayerSigma n (p n)) atTop atTop := by
  have hL : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set a₀ := min A' 100 with ha₀
  have ha₀1 : 52 < a₀ := lt_min hA (by norm_num)
  -- the parameter of `p` inside the window, truncated at `100`
  set b : ℕ → ℝ := fun n => (p n * Real.log (n : ℝ) - 4) * Real.log (n : ℝ)
    / Real.log (Real.log (n : ℝ)) with hb
  set B : ℕ → ℝ := fun n => max 52 (min (b n) 100) with hB
  have hBb : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |B n| ≤ M := by
    refine ⟨100, Eventually.of_forall fun n => ?_⟩
    have h1 : 52 ≤ B n := le_max_left _ _
    have h2 : B n ≤ 100 := max_le (by norm_num) (min_le_right _ _)
    rw [abs_of_nonneg (by linarith only [h1])]; exact h2
  obtain ⟨c, hc, hlow⟩ := win52SigmaTot_uniform_lower_bound hBb
    (Eventually.of_forall fun n => le_trans (by norm_num) (le_max_left _ _ : 52 ≤ B n))
  have hcmp : ∀ᶠ n : ℕ in atTop,
      min (c * v3L n ^ ((a₀ - 52) / 16)) ((10 : ℝ) ^ (-15 : ℤ) * v3L n ^ (9 / 4 : ℝ))
        ≤ v3TwoLayerSigma n (p n) := by
    filter_upwards [hp.facts.1, hstrip, hlow, win52_sigma_eq hBb,
      (Real.tendsto_log_atTop.comp hL).eventually_ge_atTop 1]
      with n ⟨h1, h2, h3, h4, _, h6⟩ h7 h8 h9 h10
    have hL1 : (1 : ℝ) < v3L n := lt_of_lt_of_le (by norm_num) h1
    have hL0 : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hL1
    have hl0 : 0 < Real.log (Real.log (n : ℝ)) := lt_of_lt_of_le zero_lt_one h10
    have hbA : A' ≤ b n := by
      rw [hb]; dsimp only
      rw [le_div_iff₀ hl0]
      have h11 : A' * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
          ≤ p n * Real.log (n : ℝ) - 4 := by linarith only [h7]
      exact (div_le_iff₀ hL0).mp h11
    rcases le_or_gt (b n) 100 with h12 | h12
    · -- inside the window: `p = win52PSeq B n`
      refine (min_le_left _ _).trans ?_
      have hBn : B n = b n := by
        rw [hB]; dsimp only
        rw [min_eq_left h12, max_eq_right (by linarith only [hA, hbA])]
      have hpB : win52PSeq B n = p n := by
        unfold win52PSeq
        rw [hBn, hb]; dsimp only
        field_simp
        ring
      rw [hpB] at h9
      rw [← h9.1]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) h8
      refine Real.rpow_le_rpow_of_exponent_le hL1.le ?_
      have h13 : a₀ ≤ B n := by rw [hBn]; exact (min_le_left _ _).trans hbA
      linarith only [h13]
    · -- above the window
      refine (min_le_right _ _).trans ?_
      refine (v3TwoLayerSigma_strip_lower (le_trans (by norm_num) h1) h2 h3
        ((le_max_right _ _).trans h4) ?_ h6).2.2
      have h13 : 100 * Real.log (Real.log (n : ℝ))
          ≤ (p n * Real.log (n : ℝ) - 4) * Real.log (n : ℝ) := (le_div_iff₀ hl0).mp h12.le
      have h14 : 100 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
          ≤ p n * Real.log (n : ℝ) - 4 := (div_le_iff₀ hL0).mpr h13
      change 4 + 100 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ p n * Real.log (n : ℝ)
      linarith only [h14]
  have t1 : Tendsto (fun n : ℕ => c * v3L n ^ ((a₀ - 52) / 16)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith only [ha₀1] : 0 < (a₀ - 52) / 16)).comp
      hL).const_mul_atTop hc
  have t2 : Tendsto (fun n : ℕ => (10 : ℝ) ^ (-15 : ℤ) * v3L n ^ (9 / 4 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 4)).comp hL).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop hcmp (tendsto_atTop.mpr fun M => ?_)
  filter_upwards [t1.eventually_ge_atTop M, t2.eventually_ge_atTop M] with n h1 h2
  exact le_min h1 h2

/-- **Theorem 1.7, every `n` above the cutoff:** for `p log n ≥ 4 + A' (log log n) / log n` with
any fixed `A' > 52` and `p log log n → 0`, the Gaussian law holds through all integers in both
models with the same centre and width, and intervals of length `o(σ_tot)` have probability `o(1)`
uniformly in their position. -/
theorem thm17_every_n_above_52 {A' : ℝ} (hA : 52 < A') {p : ℕ → ℝ} (hp : V3Range p)
    (hstrip : ∀ᶠ n : ℕ in atTop, 4 + A' * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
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
  exact thm17a_all_integers hp (thm17_width_above_52 hA hp hstrip)

/-- Along the line `A' > 52` the width is at least a constant times `(log n)^{(A' - 52) / 16}`. -/
theorem thm17b_above_52_width {A' : ℝ} (hA : 52 < A') : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * Real.log (n : ℝ) ^ ((A' - 52) / 16 : ℝ) ≤ v3TwoLayerSigma n (win52P A' n) := by
  obtain ⟨c, hc, h⟩ := win52SigmaTot_uniform_lower_bound (win52_const_bounded A')
    (Eventually.of_forall fun _ => by linarith only [hA])
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, win52_sigma_eq (win52_const_bounded A')] with n h1 h2
  exact h1.trans (le_of_eq h2.1)

/-- **Theorem 1.7(b), the exact cutoff `A' = 52`** (summary, both models). -/
theorem thm17b_cutoff_52 (A' : ℝ) :
    (A' < 52 → ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ j : ℕ → ℕ,
      Tendsto (fun i => gnpProb (ns i) (win52P A' (ns i)) (fun G =>
        G.chromaticNumber = (j i : ℕ∞) ∨ G.chromaticNumber = ((j i + 1 : ℕ) : ℕ∞))) atTop (𝓝 1) ∧
      Tendsto (fun i => gnmProb (ns i) (Nat.floor (win52P A' (ns i) * ((ns i).choose 2 : ℝ)))
        (fun G => G.chromaticNumber = (j i : ℕ∞) ∨ G.chromaticNumber = ((j i + 1 : ℕ) : ℕ∞)))
        atTop (𝓝 1)) ∧
    (A' = 52 → ∀ ℓ : ℕ, ∃ c : ℝ, c < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      gnpProb n (win52P A' n) (fun G => y ≤ ((G.chromaticNumber.toNat : ℕ) : ℝ) ∧
        ((G.chromaticNumber.toNat : ℕ) : ℝ) ≤ y + (ℓ : ℝ)) ≤ c ∧
      gnmProb n (Nat.floor (win52P A' n * (n.choose 2 : ℝ))) (fun G =>
        y ≤ ((G.chromaticNumber.toNat : ℕ) : ℝ) ∧
        ((G.chromaticNumber.toNat : ℕ) : ℝ) ≤ y + (ℓ : ℝ)) ≤ c) ∧
    (52 < A' → ∀ x : ℝ,
      Tendsto (fun n => gnpProb n (win52P A' n) (fun G => ((G.chromaticNumber.toNat : ℕ) : ℝ)
        ≤ v3TLCenter n (win52P A' n) + x * v3TwoLayerSigma n (win52P A' n)))
        atTop (𝓝 (stdNormalCDF x)) ∧
      Tendsto (fun n => gnmProb n (Nat.floor (win52P A' n * (n.choose 2 : ℝ))) (fun G =>
        ((G.chromaticNumber.toNat : ℕ) : ℝ)
          ≤ v3TLCenter n (win52P A' n) + x * v3TwoLayerSigma n (win52P A' n)))
        atTop (𝓝 (stdNormalCDF x))) := by
  refine ⟨fun h => ?_, fun h ℓ => ?_, fun h x => ?_⟩
  · obtain ⟨ns, h1, -, h3, h4⟩ := thm17b_below_52 h
    exact ⟨ns, h1, _, h3, h4⟩
  · subst h; exact thm17b_at_52_no_concentration ℓ
  · have hσ := win52_sigma_tendsto A' tendsto_id ((window52_cutoff_trichotomy A').1 h)
    exact thm17b_gaussian (win52_const_bounded A') tendsto_id hσ x

end ChiGnpE2E
