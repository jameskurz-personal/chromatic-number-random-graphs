module

public import ChiGnpE2E.V3CorrProd
public import ChiGnpE2E.Theorem15Part1LLNAndCLT
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-!
# Limit Laws on Finite Probability Spaces (`V3CorrDist`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Two standard tools, for sequences of finite weighted spaces.

* `slutsky`: a perturbation that tends to `0` in probability does not change a normal limit.
* `smooth_transfer`: a normal limit passes from one sequence to another if all test functions with two
  bounded derivatives are transferred with error `o(1)`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-- Expectation on a finite weighted space. -/
noncomputable def Ew {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) : ℝ := ∑ ω, w ω * f ω

/-- Probability of an event on a finite weighted space. -/
noncomputable def Pw {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (A : Ω → Prop) : ℝ :=
  ∑ ω ∈ Finset.univ.filter A, w ω

/-- Probability weights. -/
structure IsPW {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) : Prop where
  nn : ∀ ω, 0 ≤ w ω
  one : ∑ ω, w ω = 1

section basic

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

theorem Pw_eq (w : Ω → ℝ) (A : Ω → Prop) : Pw w A = Ew w (fun ω => if A ω then 1 else 0) := by
  unfold Pw Ew; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ω _ => by
    by_cases h : A ω <;> simp [h]

theorem Ew_mono (h : IsPW w) {f g : Ω → ℝ} (hfg : ∀ ω, f ω ≤ g ω) : Ew w f ≤ Ew w g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (h.nn ω)

theorem Pw_mono (h : IsPW w) {A B : Ω → Prop} (hAB : ∀ ω, A ω → B ω) : Pw w A ≤ Pw w B :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω => by
    rw [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, hAB ω hω.2⟩) fun ω _ _ => h.nn ω

theorem Pw_union (h : IsPW w) (A B : Ω → Prop) : Pw w (fun ω => A ω ∨ B ω) ≤ Pw w A + Pw w B := by
  rw [Pw_eq, Pw_eq, Pw_eq]
  have : Ew w (fun ω => (if A ω then (1 : ℝ) else 0) + (if B ω then 1 else 0))
      = Ew w (fun ω => if A ω then (1 : ℝ) else 0) + Ew w (fun ω => if B ω then (1 : ℝ) else 0) := by
    unfold Ew; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring
  rw [← this]
  refine Ew_mono h fun ω => ?_
  by_cases h1 : A ω <;> by_cases h2 : B ω <;> simp [h1, h2]

theorem Pw_nonneg (h : IsPW w) (A : Ω → Prop) : 0 ≤ Pw w A := Finset.sum_nonneg fun ω _ => h.nn ω

theorem Pw_le_one (h : IsPW w) (A : Ω → Prop) : Pw w A ≤ 1 := by
  rw [← h.one]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ => h.nn ω

/-- Markov's inequality for the second moment. -/
theorem Pw_cheb (h : IsPW w) (X : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    Pw w (fun ω => t < |X ω|) ≤ Ew w (fun ω => X ω ^ 2) / t ^ 2 := by
  rw [Pw_eq, le_div_iff₀ (by positivity)]
  have : Ew w (fun ω => if t < |X ω| then (1 : ℝ) else 0) * t ^ 2
      = Ew w (fun ω => t ^ 2 * (if t < |X ω| then (1 : ℝ) else 0)) := by
    unfold Ew; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ => by ring
  rw [this]
  refine Ew_mono h fun ω => ?_
  split_ifs with hc
  · rw [mul_one, ← sq_abs (X ω)]; exact pow_le_pow_left₀ ht.le hc.le 2
  · rw [mul_zero]; exact sq_nonneg _

theorem Pw_markov (h : IsPW w) (X : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    Pw w (fun ω => t < |X ω|) ≤ Ew w (fun ω => |X ω|) / t := by
  rw [Pw_eq, le_div_iff₀ ht]
  have : Ew w (fun ω => if t < |X ω| then (1 : ℝ) else 0) * t
      = Ew w (fun ω => t * (if t < |X ω| then (1 : ℝ) else 0)) := by
    unfold Ew; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ => by ring
  rw [this]
  refine Ew_mono h fun ω => ?_
  split_ifs with hc
  · rw [mul_one]; exact hc.le
  · rw [mul_zero]; exact abs_nonneg _

end basic

theorem continuous_stdNormalCDF : Continuous stdNormalCDF := by
  refine Metric.continuous_iff.mpr fun x e he => ⟨e, he, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact (stdNormalCDF_sub_le_abs y x).trans_lt hy

/-- A sandwich criterion for convergence to `Φ(x)`. -/
theorem tendsto_of_sandwich {a : ℕ → ℝ} {x : ℝ}
    (h : ∀ η > 0, ∃ lo hi : ℕ → ℝ, (∀ᶠ j in atTop, lo j ≤ a j ∧ a j ≤ hi j) ∧
      Tendsto lo atTop (𝓝 (stdNormalCDF (x - η))) ∧ Tendsto hi atTop (𝓝 (stdNormalCDF (x + η)))) :
    Tendsto a atTop (𝓝 (stdNormalCDF x)) := by
  rw [Metric.tendsto_atTop]
  intro e he
  have hc := Metric.continuousAt_iff.mp (continuous_stdNormalCDF.continuousAt (x := x)) (e / 2) (by linarith)
  obtain ⟨δ, hδ, hδ2⟩ := hc
  obtain ⟨lo, hi, h1, h2, h3⟩ := h (δ / 2) (by linarith)
  have c1 := hδ2 (x := x - δ / 2) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have c2 := hδ2 (x := x + δ / 2) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have e1 := h2.eventually (Metric.ball_mem_nhds _ (show 0 < e / 2 by linarith))
  have e2 := h3.eventually (Metric.ball_mem_nhds _ (show 0 < e / 2 by linarith))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (h1.and (e1.and e2))
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hJ j hj
  rw [Real.dist_eq, abs_lt] at b1 b2
  rw [Real.dist_eq, abs_lt] at c1 c2 ⊢
  constructor <;> linarith [c1.1, c2.2, b1.1, b2.2]

theorem slutsky {Ω : ℕ → Type*} [∀ j, Fintype (Ω j)] {w : ∀ j, Ω j → ℝ} (hw : ∀ j, IsPW (w j))
    {X Y : ∀ j, Ω j → ℝ} (hX : ∀ x, Tendsto (fun j => Pw (w j) (fun ω => X j ω ≤ x)) atTop
      (𝓝 (stdNormalCDF x)))
    (hXY : ∀ η > 0, Tendsto (fun j => Pw (w j) (fun ω => η < |X j ω - Y j ω|)) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun j => Pw (w j) (fun ω => Y j ω ≤ x)) atTop (𝓝 (stdNormalCDF x)) := by
  refine tendsto_of_sandwich fun η hη => ?_
  refine ⟨fun j => Pw (w j) (fun ω => X j ω ≤ x - η) - Pw (w j) (fun ω => η < |X j ω - Y j ω|),
    fun j => Pw (w j) (fun ω => X j ω ≤ x + η) + Pw (w j) (fun ω => η < |X j ω - Y j ω|),
    Filter.Eventually.of_forall fun j => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := (Pw_mono (hw j) (A := fun ω => X j ω ≤ x - η)
      (B := fun ω => Y j ω ≤ x ∨ η < |X j ω - Y j ω|) fun ω h => by
        by_cases hc : η < |X j ω - Y j ω|
        · exact Or.inr hc
        · left; have := (abs_le.mp (not_lt.mp hc)).1; linarith).trans (Pw_union (hw j) _ _)
    linarith
  · exact (Pw_mono (hw j) (A := fun ω => Y j ω ≤ x)
      (B := fun ω => X j ω ≤ x + η ∨ η < |X j ω - Y j ω|) fun ω h => by
        by_cases hc : η < |X j ω - Y j ω|
        · exact Or.inr hc
        · left; have := (abs_le.mp (not_lt.mp hc)).2; linarith).trans (Pw_union (hw j) _ _)
  · simpa using (hX (x - η)).sub (hXY η hη)
  · simpa using (hX (x + η)).add (hXY η hη)

/-- A smooth step with two bounded derivatives. -/
theorem exists_step (x : ℝ) {h : ℝ} (hh : 0 < h) : ∃ (g : ℝ → ℝ) (c : ℝ), ContDiff ℝ 2 g ∧
    (∀ z, |deriv g z| ≤ c) ∧ (∀ z, |deriv (deriv g) z| ≤ c) ∧ (∀ z, 0 ≤ g z ∧ g z ≤ 1) ∧
    (∀ z ≤ x, g z = 1) ∧ ∀ z, x + h ≤ z → g z = 0 := by
  let g : ℝ → ℝ := fun z => Real.smoothTransition ((x + h - z) / h)
  have hg : ContDiff ℝ 3 g := by
    refine Real.smoothTransition.contDiff.comp ?_
    fun_prop
  have hg2 : ContDiff ℝ 2 (deriv g) := ((contDiff_succ_iff_deriv (n := 2)).mp hg).2.2
  have hg3 : ContDiff ℝ 1 (deriv (deriv g)) := ((contDiff_succ_iff_deriv (n := 1)).mp hg2).2.2
  have h1 : ∀ z ≤ x, g z = 1 := fun z hz => Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ hh]; linarith)
  have h0 : ∀ z, x + h ≤ z → g z = 0 := fun z hz => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
  -- derivatives vanish outside `[x, x + h]`
  have d1 : ∀ z ∉ Set.Icc x (x + h), deriv g z = 0 := by
    intro z hz
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
    rcases hz with hz | hz
    · have : g =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds hz] with y hy; exact h1 y hy.le
      rw [this.deriv_eq]; simp
    · have : g =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hz] with y hy; exact h0 y hy.le
      rw [this.deriv_eq]; simp
  have d2 : ∀ z ∉ Set.Icc x (x + h), deriv (deriv g) z = 0 := by
    intro z hz
    have hopen : IsOpen (Set.Icc x (x + h))ᶜ := isClosed_Icc.isOpen_compl
    have : deriv g =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hz] with y hy; exact d1 y hy
    rw [this.deriv_eq]; simp
  obtain ⟨c1, hc1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc x (x + h))
    (f := deriv g) hg2.continuous.continuousOn
  obtain ⟨c2, hc2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc x (x + h))
    (f := deriv (deriv g)) hg3.continuous.continuousOn
  have hx : x ∈ Set.Icc x (x + h) := ⟨le_rfl, by linarith⟩
  refine ⟨g, max c1 c2, hg.of_le (by norm_num), fun z => ?_, fun z => ?_, fun z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, h1, h0⟩
  · by_cases hz : z ∈ Set.Icc x (x + h)
    · exact (hc1 z hz).trans (le_max_left _ _)
    · rw [d1 z hz, abs_zero]; exact ((norm_nonneg _).trans (hc1 x hx)).trans (le_max_left _ _)
  · by_cases hz : z ∈ Set.Icc x (x + h)
    · exact (hc2 z hz).trans (le_max_right _ _)
    · rw [d2 z hz, abs_zero]; exact ((norm_nonneg _).trans (hc2 x hx)).trans (le_max_right _ _)

/-- **Transfer of a normal limit by smooth test functions.** -/
theorem smooth_transfer {Ω Ω' : ℕ → Type*} [∀ j, Fintype (Ω j)] [∀ j, Fintype (Ω' j)]
    {w : ∀ j, Ω j → ℝ} {w' : ∀ j, Ω' j → ℝ} (hw : ∀ j, IsPW (w j)) (hw' : ∀ j, IsPW (w' j))
    {X : ∀ j, Ω j → ℝ} {X' : ∀ j, Ω' j → ℝ} {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hT : ∀ (g : ℝ → ℝ) (c : ℝ), ContDiff ℝ 2 g → (∀ z, |deriv g z| ≤ c) → (∀ z, |deriv (deriv g) z| ≤ c) →
      ∀ j, |Ew (w j) (fun ω => g (X j ω)) - Ew (w' j) (fun ω => g (X' j ω))| ≤ c * κ j)
    (hX : ∀ x, Tendsto (fun j => Pw (w' j) (fun ω => X' j ω ≤ x)) atTop (𝓝 (stdNormalCDF x))) (x : ℝ) :
    Tendsto (fun j => Pw (w j) (fun ω => X j ω ≤ x)) atTop (𝓝 (stdNormalCDF x)) := by
  refine tendsto_of_sandwich fun η hη => ?_
  obtain ⟨g, c, g1, g2, g3, g4, g5, g6⟩ := exists_step x hη
  obtain ⟨f, d, f1, f2, f3, f4, f5, f6⟩ := exists_step (x - η) hη
  refine ⟨fun j => Pw (w' j) (fun ω => X' j ω ≤ x - η) - d * κ j,
    fun j => Pw (w' j) (fun ω => X' j ω ≤ x + η) + c * κ j,
    Filter.Eventually.of_forall fun j => ⟨?_, ?_⟩, ?_, ?_⟩
  · have a := (abs_le.mp (hT f d f1 f2 f3 j)).1
    have b1 : Pw (w' j) (fun ω => X' j ω ≤ x - η) ≤ Ew (w' j) (fun ω => f (X' j ω)) := by
      rw [Pw_eq]; refine Ew_mono (hw' j) fun ω => ?_
      split_ifs with hc
      · rw [f5 _ hc]
      · exact (f4 _).1
    have b2 : Ew (w j) (fun ω => f (X j ω)) ≤ Pw (w j) (fun ω => X j ω ≤ x) := by
      rw [Pw_eq]; refine Ew_mono (hw j) fun ω => ?_
      split_ifs with hc
      · exact (f4 _).2
      · rw [f6 _ (by linarith [not_le.mp hc])]
    linarith
  · have a := (abs_le.mp (hT g c g1 g2 g3 j)).2
    have b1 : Pw (w j) (fun ω => X j ω ≤ x) ≤ Ew (w j) (fun ω => g (X j ω)) := by
      rw [Pw_eq]; refine Ew_mono (hw j) fun ω => ?_
      split_ifs with hc
      · rw [g5 _ hc]
      · exact (g4 _).1
    have b2 : Ew (w' j) (fun ω => g (X' j ω)) ≤ Pw (w' j) (fun ω => X' j ω ≤ x + η) := by
      rw [Pw_eq]; refine Ew_mono (hw' j) fun ω => ?_
      split_ifs with hc
      · exact (g4 _).2
      · rw [g6 _ (by linarith [not_le.mp hc])]
    linarith
  · simpa using (hX (x - η)).sub (hκ.const_mul d)
  · simpa using (hX (x + η)).add (hκ.const_mul c)

end ChiGnpE2E.Corr
