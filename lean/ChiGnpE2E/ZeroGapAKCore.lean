module

public import ChiGnpE2E.GraphProb
public import ChiGnpE2E.ColoringBridge
public import ChiGnpE2E.Asymptotics
import Mathlib.Tactic

/-!
# Zero-Gap Alon–Krivelevich Core Infrastructure (`ZeroGapAKCore`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Self-contained probabilistic and combinatorial infrastructure over native Mathlib
`SimpleGraph (Fin n)` and `SimpleGraph.chromaticNumber` for Alon–Krivelevich (1997) /
Łuczak (1991) two-point concentration across `0 ≤ p(n) ≤ n^{-0.55}` in both `G(n, p)`
and `G(n, m)`:

1. **Finite Hoeffding & Vertex-Exposure McDiarmid Inequality** on `SimpleGraph (Fin n)`.
2. **Minimum Deletion Set `minDelToColorable` & Threshold `akThreshold` (Lemma 2.3).**
3. **Degeneracy → List-Colorability (Choosability)** (`d`-degenerate → `(d + 1)`-choosable).
4. **Symmetric Lovász Local Lemma** on finite product spaces (`4 p D ≤ 1`).
5. **Pseudorandom Sparsity Bounds** in `G(n, p)`: small/medium subset edge density,
   maximum degree, independence/chromatic lower bound, codegree, and length-3 paths `P3`.
6. **Monotone `G(n, p)` → `G(n, m)` Two-Point Transfer** via binomial median/mode bounds.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Finite Hoeffding Lemma & Vertex-Exposure McDiarmid Inequality -/

private theorem hasDerivAt_cosh_aux (t : ℝ) : HasDerivAt Real.cosh (Real.sinh t) t := by
  have he1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
  have he2 : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-t)) t := by
    have h := (hasDerivAt_neg t).exp
    simpa using h
  have hsum := (he1.add he2).div_const 2
  convert hsum using 1
  · funext u; simp [Real.cosh_eq]
  · rw [Real.sinh_eq]; ring

private theorem hasDerivAt_sinh_aux (t : ℝ) : HasDerivAt Real.sinh (Real.cosh t) t := by
  have he1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
  have he2 : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-t)) t := by
    have h := (hasDerivAt_neg t).exp
    simpa using h
  have hsub := (he1.sub he2).div_const 2
  convert hsub using 1
  · funext u; simp [Real.sinh_eq]
  · rw [Real.cosh_eq]; ring

/-- Elementary inequality `sinh x ≤ x * cosh x` for `x ≥ 0`. -/
theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun u => u * Real.cosh u - Real.sinh u) (t * Real.sinh t) t := by
    intro t
    have h1 := (hasDerivAt_id t).mul (hasDerivAt_cosh_aux t)
    have h2 := hasDerivAt_sinh_aux t
    convert h1.sub h2 using 1
    · funext u; simp
    · simp
  have hmono : MonotoneOn (fun u => u * Real.cosh u - Real.sinh u) (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    · intro t _
      exact (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have hsinh_nn : 0 ≤ Real.sinh t := by
        rw [Real.sinh_eq]
        have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith [ht.1])
        linarith
      exact mul_nonneg ht.1.le hsinh_nn
  have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [zero_mul, Real.sinh_zero, sub_self] at hle
  linarith

/-- Elementary inequality `cosh θ ≤ exp (θ^2 / 2)` for all `θ : ℝ`. -/
theorem cosh_le_exp_sq_div_two (θ : ℝ) : Real.cosh θ ≤ Real.exp (θ ^ 2 / 2) := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 θ with h | h
    · exact hnonneg θ h
    · have h1 := hnonneg (-θ) (neg_nonneg.mpr h)
      simpa [Real.cosh_neg, neg_sq] using h1
  intro x hx
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u)
        (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t := by
    intro t
    have h1 : HasDerivAt (fun u => -(u ^ 2 / 2)) (-t) t := by
      have hp := ((hasDerivAt_pow 2 t).div_const 2).neg
      convert hp using 1
      ring
    convert h1.exp.mul (hasDerivAt_cosh_aux t) using 1
    ring
  have hanti : AntitoneOn (fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u) (Set.Icc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) ?_ ?_ ?_
    · exact ((Real.continuous_exp.comp (((continuous_pow 2).div_const 2).neg)).mul
        Real.continuous_cosh).continuousOn
    · intro t _
      exact (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have hs := sinh_le_mul_cosh ht.1.le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hle := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, Real.cosh_zero, mul_one] at hle
  calc
    Real.cosh x = Real.exp (x ^ 2 / 2) * (Real.exp (-(x ^ 2 / 2)) * Real.cosh x) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (x ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (x ^ 2 / 2) := mul_one _

/-- Convexity upper bound for `exp (θ z)` on `[-1, 1]`. -/
theorem exp_mul_le_linear_of_abs_le_one (θ : ℝ) {z : ℝ} (hzlo : -1 ≤ z) (hzhi : z ≤ 1) :
    Real.exp (θ * z) ≤ ((1 + z) / 2) * Real.exp θ + ((1 - z) / 2) * Real.exp (-θ) := by
  have hconv := convexOn_exp.2 (Set.mem_univ θ) (Set.mem_univ (-θ))
    (show 0 ≤ (1 + z) / 2 by linarith) (show 0 ≤ (1 - z) / 2 by linarith)
    (by ring : (1 + z) / 2 + (1 - z) / 2 = 1)
  simp only [smul_eq_mul] at hconv
  have harg : (1 + z) / 2 * θ + (1 - z) / 2 * -θ = θ * z := by ring
  rwa [harg] at hconv

/-- **Finite Hoeffding Lemma:** If `W` is a finite probability distribution on `s` and
`f` has oscillation at most `1` on `s`, then
`∑ x ∈ s, W x * exp (θ * (f x - μ)) ≤ exp (θ^2 / 2)`. -/
theorem hoeffding_finset_exp_le {ι : Type*} (s : Finset ι) (W f : ι → ℝ)
    (hW0 : ∀ x ∈ s, 0 ≤ W x) (hW1 : ∑ x ∈ s, W x = 1)
    (hosc : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ 1) (θ : ℝ) :
    ∑ x ∈ s, W x * Real.exp (θ * (f x - ∑ y ∈ s, W y * f y)) ≤ Real.exp (θ ^ 2 / 2) := by
  set μ := ∑ y ∈ s, W y * f y
  have hdiff : ∀ x ∈ s, -1 ≤ f x - μ ∧ f x - μ ≤ 1 := by
    intro x hx
    have h1 : f x - μ = ∑ y ∈ s, W y * (f x - f y) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW1, one_mul]
      rfl
    rw [h1]
    constructor
    · calc
        (-1 : ℝ) = ∑ y ∈ s, W y * (-1) := by rw [← Finset.sum_mul, hW1, one_mul]
        _ ≤ ∑ y ∈ s, W y * (f x - f y) := Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (abs_le.mp (hosc x hx y hy)).1 (hW0 y hy)
    · calc
        ∑ y ∈ s, W y * (f x - f y) ≤ ∑ y ∈ s, W y * 1 := Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (abs_le.mp (hosc x hx y hy)).2 (hW0 y hy)
        _ = 1 := by rw [← Finset.sum_mul, hW1, one_mul]
  have hmean0 : ∑ x ∈ s, W x * (f x - μ) = 0 := by
    have hsub : ∑ x ∈ s, W x * (f x - μ) = (∑ x ∈ s, W x * f x) - (∑ x ∈ s, W x) * μ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hsub, hW1, one_mul, sub_self]
  have hlin : ∑ x ∈ s, W x * (((1 + (f x - μ)) / 2) * Real.exp θ
        + ((1 - (f x - μ)) / 2) * Real.exp (-θ))
      = ((1 / 2 : ℝ) * (∑ x ∈ s, W x) + (1 / 2 : ℝ) * (∑ x ∈ s, W x * (f x - μ))) * Real.exp θ
        + ((1 / 2 : ℝ) * (∑ x ∈ s, W x) - (1 / 2 : ℝ) * (∑ x ∈ s, W x * (f x - μ))) * Real.exp (-θ) := by
    have hpt : ∀ x : ι,
        W x * (((1 + (f x - μ)) / 2) * Real.exp θ + ((1 - (f x - μ)) / 2) * Real.exp (-θ))
          = ((1 / 2 : ℝ) * Real.exp θ + (1 / 2 : ℝ) * Real.exp (-θ)) * W x
            + ((1 / 2 : ℝ) * Real.exp θ - (1 / 2 : ℝ) * Real.exp (-θ)) * (W x * (f x - μ)) := by
      intro x; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  calc
    ∑ x ∈ s, W x * Real.exp (θ * (f x - μ))
      ≤ ∑ x ∈ s, W x * (((1 + (f x - μ)) / 2) * Real.exp θ
          + ((1 - (f x - μ)) / 2) * Real.exp (-θ)) :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
          (exp_mul_le_linear_of_abs_le_one θ (hdiff x hx).1 (hdiff x hx).2) (hW0 x hx)
    _ = ((1 / 2 : ℝ) * (∑ x ∈ s, W x) + (1 / 2 : ℝ) * (∑ x ∈ s, W x * (f x - μ))) * Real.exp θ
        + ((1 / 2 : ℝ) * (∑ x ∈ s, W x) - (1 / 2 : ℝ) * (∑ x ∈ s, W x * (f x - μ))) * Real.exp (-θ) := hlin
    _ = Real.cosh θ := by rw [hW1, hmean0, Real.cosh_eq]; ring
    _ ≤ Real.exp (θ ^ 2 / 2) := cosh_le_exp_sq_div_two θ

/-- Exact product factorization of `powersetExp` over a disjoint union `A ∪ B`. -/
theorem powersetExp_union {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : Disjoint A B)
    (p : ℝ) (f : Finset α → ℝ) :
    powersetExp (A ∪ B) p f
      = powersetExp B p (fun T₂ => powersetExp A p (fun T₁ => f (T₁ ∪ T₂))) := by
  induction A using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.empty_union, powersetExp, Finset.powerset_empty, Finset.sum_singleton,
      bernoulliWeight, Finset.card_empty, Nat.sub_self, pow_zero, mul_one, one_mul]
  | @insert a A ha ih =>
    have haB : a ∉ B := fun h => Finset.disjoint_left.mp hAB (Finset.mem_insert_self a A) h
    have hAB' : Disjoint A B := hAB.mono_left (Finset.subset_insert a A)
    have haAB : a ∉ A ∪ B := by simp [ha, haB]
    rw [Finset.insert_union, powersetExp_insert haAB, ih hAB' f, ih hAB' (fun T => f (insert a T))]
    have hinner : ∀ T₂ : Finset α,
        powersetExp (insert a A) p (fun T₁ => f (T₁ ∪ T₂))
          = (1 - p) * powersetExp A p (fun T₁ => f (T₁ ∪ T₂))
            + p * powersetExp A p (fun T₁ => f (insert a (T₁ ∪ T₂))) := by
      intro T₂
      rw [powersetExp_insert ha]
      have hcongr : (fun T₁ => f (insert a T₁ ∪ T₂)) = (fun T₁ => f (insert a (T₁ ∪ T₂))) := by
        funext T₁; rw [Finset.insert_union]
      rw [hcongr]
    simp_rw [hinner]
    unfold powersetExp
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T₂ _ => by ring

theorem powersetExp_mono {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : Finset α → ℝ} (h : ∀ T ∈ S.powerset, f T ≤ g T) :
    powersetExp S p f ≤ powersetExp S p g :=
  Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (h T hT) (bernoulliWeight_nonneg S hp0 hp1 T)

theorem powersetExp_mul_const {α : Type*} [DecidableEq α] (S : Finset α) (p c : ℝ)
    (f : Finset α → ℝ) :
    powersetExp S p (fun T => c * f T) = c * powersetExp S p f := by
  unfold powersetExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => by ring

/-- **Block-Lipschitz McDiarmid MGF Bound on `powersetExp`.** -/
theorem powersetExp_exp_sub_le_of_blocks {α : Type*} [DecidableEq α] :
    ∀ (blocks : List (Finset α)),
      blocks.Pairwise Disjoint →
      ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      ∀ (f : Finset α → ℝ),
        (∀ B ∈ blocks, ∀ T₁ T₂ : Finset α,
          T₁ ⊆ blocks.foldr (· ∪ ·) ∅ → T₂ ⊆ blocks.foldr (· ∪ ·) ∅ →
          T₁ \ B = T₂ \ B → |f T₁ - f T₂| ≤ 1) →
        ∀ θ : ℝ,
          powersetExp (blocks.foldr (· ∪ ·) ∅) p
            (fun T => Real.exp (θ * (f T - powersetExp (blocks.foldr (· ∪ ·) ∅) p f)))
            ≤ Real.exp ((blocks.length : ℝ) * θ ^ 2 / 2)
  | [], _, p, _, _, f, _, θ => by
    simp only [List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul, zero_div, Real.exp_zero,
      powersetExp, Finset.powerset_empty, Finset.sum_singleton, bernoulliWeight, Finset.card_empty,
      Nat.sub_self, pow_zero, mul_one, one_mul, sub_self, mul_zero, le_refl]
  | B :: L, hpw, p, hp0, hp1, f, hlip, θ => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hB_disj, hL_pw⟩
    set S' := L.foldr (· ∪ ·) ∅
    have hdisj_BS' : Disjoint B S' := by
      have hsub : ∀ M : List (Finset α), (∀ C ∈ M, Disjoint B C) → Disjoint B (M.foldr (· ∪ ·) ∅) := by
        intro M hM
        induction M with
        | nil => exact Finset.disjoint_empty_right B
        | cons C M' ihM =>
          simp only [List.foldr_cons, Finset.disjoint_union_right]
          exact ⟨hM C (by simp), ihM fun D hD => hM D (by simp [hD])⟩
      exact hsub L hB_disj
    have hfold : (B :: L).foldr (· ∪ ·) ∅ = B ∪ S' := rfl
    set μ := powersetExp (B ∪ S') p f
    set g : Finset α → ℝ := fun T₂ => powersetExp B p (fun T₁ => f (T₁ ∪ T₂))
    have hμ_eq : powersetExp S' p g = μ := (powersetExp_union hdisj_BS' p f).symm
    have hg_lip : ∀ C ∈ L, ∀ T₁ T₂ : Finset α,
        T₁ ⊆ S' → T₂ ⊆ S' → T₁ \ C = T₂ \ C → |g T₁ - g T₂| ≤ 1 := by
      intro C hC T₁ T₂ hT₁ hT₂ hdiff
      have hdiff_exp : g T₁ - g T₂ = powersetExp B p (fun T_B => f (T_B ∪ T₁) - f (T_B ∪ T₂)) := by
        unfold g powersetExp
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun T_B _ => by ring
      rw [hdiff_exp]
      unfold powersetExp
      calc
        |∑ T_B ∈ B.powerset, bernoulliWeight B p T_B * (f (T_B ∪ T₁) - f (T_B ∪ T₂))|
          ≤ ∑ T_B ∈ B.powerset, |bernoulliWeight B p T_B * (f (T_B ∪ T₁) - f (T_B ∪ T₂))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ T_B ∈ B.powerset, bernoulliWeight B p T_B * 1 := by
            refine Finset.sum_le_sum fun T_B hTB => ?_
            rw [abs_mul, abs_of_nonneg (bernoulliWeight_nonneg B hp0 hp1 T_B)]
            refine mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg B hp0 hp1 T_B)
            have hTB_sub : T_B ⊆ B := Finset.mem_powerset.mp hTB
            refine hlip C (by simp [hC]) (T_B ∪ T₁) (T_B ∪ T₂)
              (Finset.union_subset_union hTB_sub hT₁) (Finset.union_subset_union hTB_sub hT₂) ?_
            rw [Finset.union_sdiff_distrib, Finset.union_sdiff_distrib, hdiff]
        _ = 1 := by rw [← Finset.sum_mul, sum_bernoulliWeight, one_mul]
    have ih := powersetExp_exp_sub_le_of_blocks L hL_pw hp0 hp1 g hg_lip θ
    rw [hfold, powersetExp_union hdisj_BS' p]
    have hinner : ∀ T₂ ∈ S'.powerset,
        powersetExp B p (fun T₁ => Real.exp (θ * (f (T₁ ∪ T₂) - μ)))
          ≤ Real.exp (θ ^ 2 / 2) * Real.exp (θ * (g T₂ - μ)) := by
      intro T₂ hT₂
      have hT₂_sub : T₂ ⊆ S' := Finset.mem_powerset.mp hT₂
      have hfac : powersetExp B p (fun T₁ => Real.exp (θ * (f (T₁ ∪ T₂) - μ)))
          = Real.exp (θ * (g T₂ - μ)) *
              powersetExp B p (fun T₁ => Real.exp (θ * (f (T₁ ∪ T₂) - g T₂))) := by
        rw [← powersetExp_mul_const]
        unfold powersetExp
        refine Finset.sum_congr rfl fun T₁ _ => ?_
        dsimp only
        rw [← Real.exp_add]
        congr 2; ring
      rw [hfac, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine hoeffding_finset_exp_le B.powerset (bernoulliWeight B p) (fun T₁ => f (T₁ ∪ T₂))
        (fun T₁ _ => bernoulliWeight_nonneg B hp0 hp1 T₁) (sum_bernoulliWeight B p) ?_ θ
      intro X hX Y hY
      have hX_sub : X ⊆ B := Finset.mem_powerset.mp hX
      have hY_sub : Y ⊆ B := Finset.mem_powerset.mp hY
      refine hlip B (by simp) (X ∪ T₂) (Y ∪ T₂)
        (Finset.union_subset_union hX_sub hT₂_sub) (Finset.union_subset_union hY_sub hT₂_sub) ?_
      have hXB : X \ B = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hX_sub
      have hYB : Y \ B = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hY_sub
      rw [Finset.union_sdiff_distrib, Finset.union_sdiff_distrib, hXB, hYB]
    calc
      powersetExp S' p (fun T₂ => powersetExp B p (fun T₁ => Real.exp (θ * (f (T₁ ∪ T₂) - μ))))
        ≤ powersetExp S' p (fun T₂ => Real.exp (θ ^ 2 / 2) * Real.exp (θ * (g T₂ - μ))) :=
          powersetExp_mono S' hp0 hp1 hinner
      _ = Real.exp (θ ^ 2 / 2) * powersetExp S' p (fun T₂ => Real.exp (θ * (g T₂ - powersetExp S' p g))) := by
          rw [powersetExp_mul_const, hμ_eq]
      _ ≤ Real.exp (θ ^ 2 / 2) * Real.exp ((L.length : ℝ) * θ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (((B :: L).length : ℝ) * θ ^ 2 / 2) := by
          rw [← Real.exp_add, List.length_cons, Nat.cast_add, Nat.cast_one]
          congr 1; ring

/-- Vertex-exposure edge block `k`: edges connecting vertex `k` to vertices `< k`. -/
noncomputable def vertexEdgeBlock (n k : ℕ) : Finset (Sym2 (Fin n)) :=
  (edgePairs n).filter (fun e => ∃ u v : Fin n, e = s(u, v) ∧ u.1 < k ∧ v.1 = k)

theorem vertexEdgeBlock_disjoint {n j k : ℕ} (hjk : j ≠ k) :
    Disjoint (vertexEdgeBlock n j) (vertexEdgeBlock n k) := by
  rw [Finset.disjoint_left]
  intro e hj hk
  rw [vertexEdgeBlock, Finset.mem_filter] at hj hk
  rcases hj.2 with ⟨u₁, v₁, rfl, hu₁, hv₁⟩
  rcases hk.2 with ⟨u₂, v₂, heq, hu₂, hv₂⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem foldr_vertexEdgeBlock_eq_edgePairs (n : ℕ) :
    ((List.range n).map (vertexEdgeBlock n)).foldr (· ∪ ·) ∅ = edgePairs n := by
  have hmem : ∀ (L : List (Finset (Sym2 (Fin n)))) (e : Sym2 (Fin n)),
      e ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, e ∈ B := by
    intro L e
    induction L with
    | nil => simp
    | cons B L' ih => simp [ih]
  ext e
  rw [hmem]
  constructor
  · rintro ⟨B, hBL, heB⟩
    rcases List.mem_map.mp hBL with ⟨k, _, rfl⟩
    exact (Finset.mem_filter.mp heB).1
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := by
        rw [mem_edgePairs_iff, Sym2.mk_isDiag_iff] at he
        exact he
      have hne_val : u.1 ≠ v.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · refine ⟨vertexEdgeBlock n v.1, List.mem_map.mpr ⟨v.1, List.mem_range.mpr v.2, rfl⟩, ?_⟩
        rw [vertexEdgeBlock, Finset.mem_filter]
        exact ⟨he, u, v, rfl, hlt, rfl⟩
      · refine ⟨vertexEdgeBlock n u.1, List.mem_map.mpr ⟨u.1, List.mem_range.mpr u.2, rfl⟩, ?_⟩
        rw [vertexEdgeBlock, Finset.mem_filter]
        exact ⟨he, v, u, Sym2.eq_swap, hgt, rfl⟩

/-- **Vertex-Exposure McDiarmid MGF Bound on `G(n, p)`.** -/
theorem gnpExp_vertex_lipschitz_mgf {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : SimpleGraph (Fin n) → ℝ)
    (hlip : ∀ (v : Fin n) (G₁ G₂ : SimpleGraph (Fin n)),
      (∀ x y : Fin n, x ≠ v → y ≠ v → (G₁.Adj x y ↔ G₂.Adj x y)) →
      |f G₁ - f G₂| ≤ 1) (θ : ℝ) :
    gnpExp n p (fun G => Real.exp (θ * (f G - gnpExp n p f)))
      ≤ Real.exp ((n : ℝ) * θ ^ 2 / 2) := by
  let blocks := (List.range n).map (vertexEdgeBlock n)
  have hfold : blocks.foldr (· ∪ ·) ∅ = edgePairs n := foldr_vertexEdgeBlock_eq_edgePairs n
  have hlen : blocks.length = n := by simp [blocks]
  have hpw : blocks.Pairwise Disjoint := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun hlt => vertexEdgeBlock_disjoint (Nat.ne_of_lt hlt)
  have hblk_lip : ∀ B ∈ blocks, ∀ T₁ T₂ : Finset (Sym2 (Fin n)),
      T₁ ⊆ blocks.foldr (· ∪ ·) ∅ → T₂ ⊆ blocks.foldr (· ∪ ·) ∅ →
      T₁ \ B = T₂ \ B → |f (graphOfFinset T₁) - f (graphOfFinset T₂)| ≤ 1 := by
    intro B hB T₁ T₂ _ _ hdiff
    rcases List.mem_map.mp hB with ⟨k, hk, rfl⟩
    have hkn : k < n := List.mem_range.mp hk
    refine hlip ⟨k, hkn⟩ (graphOfFinset T₁) (graphOfFinset T₂) ?_
    intro x y hx hy
    have hxy_not_blk : s(x, y) ∉ vertexEdgeBlock n k := by
      rw [vertexEdgeBlock, Finset.mem_filter]
      rintro ⟨_, u, v, heq, _, hv⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hy (Fin.ext hv)
      · exact hx (Fin.ext hv)
    have hiff_mem : s(x, y) ∈ T₁ ↔ s(x, y) ∈ T₂ := by
      have h1 : s(x, y) ∈ T₁ \ vertexEdgeBlock n k ↔ s(x, y) ∈ T₂ \ vertexEdgeBlock n k := by
        rw [hdiff]
      simpa [Finset.mem_sdiff, hxy_not_blk] using h1
    simp [graphOfFinset, hiff_mem]
  have hmgf := powersetExp_exp_sub_le_of_blocks blocks hpw hp0 hp1
    (fun T => f (graphOfFinset T)) hblk_lip θ
  rw [hfold, hlen] at hmgf
  rw [gnpExp_eq_powersetExp]
  have hμ : gnpExp n p f = powersetExp (edgePairs n) p (fun T => f (graphOfFinset T)) :=
    gnpExp_eq_powersetExp p f
  simpa [hμ] using hmgf

/-- **Vertex-Exposure McDiarmid Upper Tail.** -/
theorem gnpProb_vertex_lipschitz_upper {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : SimpleGraph (Fin n) → ℝ)
    (hlip : ∀ (v : Fin n) (G₁ G₂ : SimpleGraph (Fin n)),
      (∀ x y : Fin n, x ≠ v → y ≠ v → (G₁.Adj x y ↔ G₂.Adj x y)) →
      |f G₁ - f G₂| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    gnpProb n p (fun G => gnpExp n p f + t ≤ f G) ≤ Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) := by
  set θ : ℝ := t / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hθ_nn : 0 ≤ θ := div_nonneg ht hn_pos.le
  have hmono : gnpProb n p (fun G => gnpExp n p f + t ≤ f G)
      ≤ gnpProb n p (fun G => Real.exp (θ * t) ≤ Real.exp (θ * (f G - gnpExp n p f))) := by
    refine gnpProb_mono hp0 hp1 fun G hG => Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hθ_nn
  have hmk := gnpExp_markov (n := n) hp0 hp1 (Real.exp_pos (θ * t))
    (fun G => Real.exp (θ * (f G - gnpExp n p f))) (fun _ => (Real.exp_pos _).le)
  have hmgf := gnpExp_vertex_lipschitz_mgf hp0 hp1 f hlip θ
  calc
    gnpProb n p (fun G => gnpExp n p f + t ≤ f G)
      ≤ gnpExp n p (fun G => Real.exp (θ * (f G - gnpExp n p f))) / Real.exp (θ * t) :=
        le_trans hmono hmk
    _ ≤ Real.exp ((n : ℝ) * θ ^ 2 / 2) / Real.exp (θ * t) :=
        div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) := by
        rw [← Real.exp_sub]
        congr 1
        dsimp only [θ]
        field_simp [hn_pos.ne']
        ring

/-- **Vertex-Exposure McDiarmid Lower Tail.** -/
theorem gnpProb_vertex_lipschitz_lower {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : SimpleGraph (Fin n) → ℝ)
    (hlip : ∀ (v : Fin n) (G₁ G₂ : SimpleGraph (Fin n)),
      (∀ x y : Fin n, x ≠ v → y ≠ v → (G₁.Adj x y ↔ G₂.Adj x y)) →
      |f G₁ - f G₂| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    gnpProb n p (fun G => f G ≤ gnpExp n p f - t) ≤ Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) := by
  have hlip_neg : ∀ (v : Fin n) (G₁ G₂ : SimpleGraph (Fin n)),
      (∀ x y : Fin n, x ≠ v → y ≠ v → (G₁.Adj x y ↔ G₂.Adj x y)) →
      |-f G₁ - -f G₂| ≤ 1 := by
    intro v G₁ G₂ h
    rw [show -f G₁ - -f G₂ = -(f G₁ - f G₂) by ring, abs_neg]
    exact hlip v G₁ G₂ h
  have hneg := gnpProb_vertex_lipschitz_upper hn hp0 hp1 (fun G => -f G) hlip_neg ht
  have hμ : gnpExp n p (fun G => -f G) = -gnpExp n p f := by
    simpa [neg_one_mul] using gnpExp_mul_const p (-1) f
  rw [hμ] at hneg
  refine le_trans (gnpProb_mono hp0 hp1 fun G hG => ?_) hneg
  linarith

/-! ### Part 2: Induced Colorability, Minimum Deletion Set `minDelToColorable`, and Lemma 2.3 -/

/-- Proper coloring of the subgraph of `G` induced on a vertex subset `S`. -/
def isProperOn {n : ℕ} {α : Type*} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (φ : Fin n → α) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → φ u ≠ φ v

/-- `G[S]` is properly `k`-colorable (using colors `0, ..., k - 1`). -/
def isColorableOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ φ : Fin n → ℕ, (∀ v ∈ S, φ v < k) ∧ isProperOn G S φ

theorem isColorableOn_univ_iff {n k : ℕ} (G : SimpleGraph (Fin n)) :
    isColorableOn G Finset.univ k ↔ G.Colorable k := by
  constructor
  · rintro ⟨φ, hlt, hprop⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨φ v, hlt v (Finset.mem_univ v)⟩) ?_⟩
    intro u v hadj heq
    exact hprop u (Finset.mem_univ u) v (Finset.mem_univ v) hadj (congrArg Fin.val heq)
  · rintro ⟨C⟩
    exact ⟨fun v => (C v).1, fun v _ => (C v).2,
      fun u _ v _ hadj heq => C.valid hadj (Fin.ext heq)⟩

theorem isColorableOn_mono_subset {n k : ℕ} {G : SimpleGraph (Fin n)}
    {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) (h : isColorableOn G S₂ k) :
    isColorableOn G S₁ k := by
  rcases h with ⟨φ, hlt, hprop⟩
  exact ⟨φ, fun v hv => hlt v (hsub hv), fun u hu v hv hadj => hprop u (hsub hu) v (hsub hv) hadj⟩

theorem isColorableOn_empty {n k : ℕ} (G : SimpleGraph (Fin n)) :
    isColorableOn G ∅ k :=
  ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩

theorem exists_del_colorableOn {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) :
    ∃ k : ℕ, ∃ U : Finset (Fin n), U.card = k ∧ isColorableOn G (Finset.univ \ U) t :=
  ⟨n, Finset.univ, by simp, by simpa using isColorableOn_empty (k := t) G⟩

/-- Minimum number of vertices whose deletion makes `G` `t`-colorable. -/
noncomputable def minDelToColorable {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : ℕ :=
  Nat.find (exists_del_colorableOn G t)

theorem minDelToColorable_spec {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) :
    ∃ U : Finset (Fin n), U.card = minDelToColorable G t ∧
      isColorableOn G (Finset.univ \ U) t :=
  Nat.find_spec (exists_del_colorableOn G t)

theorem minDelToColorable_le {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ}
    {U : Finset (Fin n)} (hcol : isColorableOn G (Finset.univ \ U) t) :
    minDelToColorable G t ≤ U.card :=
  Nat.find_min' (exists_del_colorableOn G t) ⟨U, rfl, hcol⟩

theorem minDelToColorable_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) :
    minDelToColorable G t = 0 ↔ G.Colorable t := by
  constructor
  · intro h0
    rcases minDelToColorable_spec G t with ⟨U, hcard, hcol⟩
    rw [h0] at hcard
    have hU : U = ∅ := Finset.card_eq_zero.mp hcard
    rw [hU, Finset.sdiff_empty] at hcol
    exact (isColorableOn_univ_iff G).mp hcol
  · intro hcol
    have hle : minDelToColorable G t ≤ (∅ : Finset (Fin n)).card :=
      minDelToColorable_le (by simpa using (isColorableOn_univ_iff G).mpr hcol)
    simpa using hle

/-- `minDelToColorable` is `1`-Lipschitz under modifying all edges incident to a single vertex `v`. -/
theorem minDelToColorable_vertex_lipschitz {n : ℕ} (t : ℕ) (v : Fin n)
    (G₁ G₂ : SimpleGraph (Fin n))
    (hagree : ∀ x y : Fin n, x ≠ v → y ≠ v → (G₁.Adj x y ↔ G₂.Adj x y)) :
    |(minDelToColorable G₁ t : ℝ) - (minDelToColorable G₂ t : ℝ)| ≤ 1 := by
  have hstep : ∀ A B : SimpleGraph (Fin n),
      (∀ x y : Fin n, x ≠ v → y ≠ v → (A.Adj x y ↔ B.Adj x y)) →
      minDelToColorable B t ≤ minDelToColorable A t + 1 := by
    intro A B hab
    rcases minDelToColorable_spec A t with ⟨U, hcard, φ, hlt, hprop⟩
    have hcolB : isColorableOn B (Finset.univ \ insert v U) t := by
      refine ⟨φ, ?_, ?_⟩
      · intro x hx
        exact hlt x (by simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          true_and, not_or] at hx ⊢; exact hx.2)
      · intro x hx y hy hadj
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or] at hx hy
        have hadjA : A.Adj x y := (hab x y hx.1 hy.1).mpr hadj
        exact hprop x (by simp [hx.2]) y (by simp [hy.2]) hadjA
    calc
      minDelToColorable B t ≤ (insert v U).card := minDelToColorable_le hcolB
      _ ≤ U.card + 1 := Finset.card_insert_le v U
      _ = minDelToColorable A t + 1 := by rw [hcard]
  have h12 : (minDelToColorable G₂ t : ℝ) ≤ (minDelToColorable G₁ t : ℝ) + 1 := by
    exact_mod_cast hstep G₁ G₂ hagree
  have h21 : (minDelToColorable G₁ t : ℝ) ≤ (minDelToColorable G₂ t : ℝ) + 1 := by
    exact_mod_cast hstep G₂ G₁ (fun x y hx hy => (hagree x y hx hy).symm)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Every graph on `Fin n` is `n`-colorable. -/
theorem colorable_self (n : ℕ) (G : SimpleGraph (Fin n)) : G.Colorable n :=
  ⟨SimpleGraph.Coloring.mk id (fun hadj => G.ne_of_adj hadj)⟩

theorem exists_akThreshold (n : ℕ) {p ε : ℝ} (hε : ε ≤ 1) :
    ∃ r : ℕ, ε ≤ gnpProb n p (fun G => G.chromaticNumber ≤ (r : ℕ∞)) := by
  refine ⟨n, ?_⟩
  have huniv : gnpProb n p (fun G => G.chromaticNumber ≤ (n : ℕ∞)) = 1 := by
    rw [← gnpProb_univ n p]
    unfold gnpProb
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext G
    simp [(chromaticNumber_le_iff_colorable_bridge G).mpr (colorable_self n G)]
  rw [huniv]
  exact hε

/-- Alon–Krivelevich quantile threshold: smallest `t` with `P(χ(G(n, p)) ≤ t) ≥ ε`. -/
noncomputable def akThreshold (n : ℕ) (p ε : ℝ) : ℕ :=
  if h : ∃ r : ℕ, ε ≤ gnpProb n p (fun G => G.chromaticNumber ≤ (r : ℕ∞)) then
    Nat.find h
  else 0

theorem akThreshold_ge_prob {n : ℕ} {p ε : ℝ} (hε : ε ≤ 1) :
    ε ≤ gnpProb n p (fun G => G.chromaticNumber ≤ (akThreshold n p ε : ℕ∞)) := by
  have hex := exists_akThreshold n (p := p) hε
  simp only [akThreshold, hex, ↓reduceDIte]
  exact Nat.find_spec hex

theorem akThreshold_lt_prob {n : ℕ} {p ε : ℝ} (hε : ε ≤ 1)
    {r : ℕ} (hr : r < akThreshold n p ε) :
    gnpProb n p (fun G => G.chromaticNumber ≤ (r : ℕ∞)) < ε := by
  have hex := exists_akThreshold n (p := p) hε
  simp only [akThreshold, hex, ↓reduceDIte] at hr
  exact not_le.mp (Nat.find_min hex hr)

theorem akThreshold_pos {n : ℕ} (hn : 1 ≤ n) {p ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ akThreshold n p ε := by
  by_contra hlt
  have h0 : akThreshold n p ε = 0 := by omega
  have hprob := akThreshold_ge_prob (n := n) (p := p) hε1
  rw [h0] at hprob
  have hzero : gnpProb n p (fun G => G.chromaticNumber ≤ ((0 : ℕ) : ℕ∞)) = 0 := by
    rw [gnpProb_eq_exp_indicator]
    unfold gnpExp
    refine Finset.sum_eq_zero fun G _ => ?_
    have hnot : ¬ G.chromaticNumber ≤ ((0 : ℕ) : ℕ∞) := by
      intro hle
      rcases (chromaticNumber_le_iff_colorable_bridge G).mp hle with ⟨C⟩
      exact Fin.elim0 (C ⟨0, hn⟩)
    simp only [hnot, ↓reduceIte, mul_zero]
  linarith

theorem akThreshold_le_n {n : ℕ} {p ε : ℝ} (hε : ε ≤ 1) :
    akThreshold n p ε ≤ n := by
  have hex := exists_akThreshold n (p := p) hε
  simp only [akThreshold, hex, ↓reduceDIte]
  refine Nat.find_min' hex ?_
  have huniv : gnpProb n p (fun G => G.chromaticNumber ≤ (n : ℕ∞)) = 1 := by
    rw [← gnpProb_univ n p]
    unfold gnpProb
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext G
    simp [(chromaticNumber_le_iff_colorable_bridge G).mpr (colorable_self n G)]
  rw [huniv]
  exact hε

/-- **Alon–Krivelevich Lemma 2.3 (Łuczak–Frieze vertex-deletion concentration).** -/
theorem gnpProb_minDelToColorable_lt {n t : ℕ} (hn : 1 ≤ n) {p ε lam : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : 0 < lam)
    (hprob : ε ≤ gnpProb n p (fun G => G.chromaticNumber ≤ (t : ℕ∞)))
    (hexp : Real.exp (-(lam ^ 2 / 2)) < ε) :
    gnpProb n p (fun G => 2 * lam * Real.sqrt (n : ℝ) ≤ (minDelToColorable G t : ℝ))
      ≤ Real.exp (-(lam ^ 2 / 2)) := by
  set X : SimpleGraph (Fin n) → ℝ := fun G => (minDelToColorable G t : ℝ)
  set μ : ℝ := gnpExp n p X
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlip : ∀ (v : Fin n) (G₁ G₂ : SimpleGraph (Fin n)),
      (∀ x y : Fin n, x ≠ v → y ≠ v → (G₁.Adj x y ↔ G₂.Adj x y)) →
      |X G₁ - X G₂| ≤ 1 :=
    minDelToColorable_vertex_lipschitz t
  have hsqrt_nn : 0 ≤ lam * Real.sqrt (n : ℝ) := mul_nonneg hlam.le (Real.sqrt_nonneg _)
  have hexp_eq : (lam * Real.sqrt (n : ℝ)) ^ 2 / (2 * (n : ℝ)) = lam ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hμ_le : μ ≤ lam * Real.sqrt (n : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hlow := gnpProb_vertex_lipschitz_lower hn hp0 hp1 X hlip hsqrt_nn
    rw [hexp_eq] at hlow
    have h0_le : gnpProb n p (fun G => G.chromaticNumber ≤ (t : ℕ∞))
        ≤ gnpProb n p (fun G => X G ≤ μ - lam * Real.sqrt (n : ℝ)) := by
      refine gnpProb_mono hp0 hp1 fun G hG => ?_
      have hcol : G.Colorable t := (chromaticNumber_le_iff_colorable_bridge G).mp hG
      have hx0 : X G = 0 := by
        dsimp only [X]
        exact_mod_cast (minDelToColorable_eq_zero_iff G t).mpr hcol
      linarith
    linarith
  have hup := gnpProb_vertex_lipschitz_upper hn hp0 hp1 X hlip hsqrt_nn
  rw [hexp_eq] at hup
  refine le_trans (gnpProb_mono hp0 hp1 fun G hG => ?_) hup
  linarith

/-! ### Part 3: Induced Edge Count, Degeneracy, and List-Colorability (Choosability) -/

/-- Number of edges of `G` with both endpoints in `S`. -/
noncomputable def inducedEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card

theorem inducedEdgeCount_eq_inter_card {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    inducedEdgeCount G S = (G.edgeFinset ∩ indepEdges S).card := by
  unfold inducedEdgeCount
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_inter, mem_indepEdges_iff]
  constructor
  · rintro ⟨heG, hS⟩
    exact ⟨heG, (mem_edgePairs_iff.mp (edgeFinset_subset_edgePairs G heG)), hS⟩
  · rintro ⟨heG, _, hS⟩
    exact ⟨heG, hS⟩

/-- Handshaking identity on an induced subgraph `G[S]`:
`∑ v ∈ S, |N_G(v) ∩ S| = 2 * inducedEdgeCount G S`. -/
theorem sum_induced_deg_eq_two_mul_edges {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    ∑ v ∈ S, (S.filter (G.Adj v)).card = 2 * inducedEdgeCount G S := by
  set E := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)
  have h1 : ∑ v ∈ S, (S.filter (G.Adj v)).card
      = ∑ v ∈ S, ∑ e ∈ E, if v ∈ e then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_boole]
    norm_cast
    refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      rw [Finset.mem_filter]
      refine ⟨?_, Sym2.mem_mk_left v w⟩
      rw [Finset.mem_filter]
      refine ⟨SimpleGraph.mem_edgeFinset.mpr hw.2, ?_⟩
      intro x hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hv
      · exact hw.1
    · intro w₁ hw₁ w₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · exfalso
        rw [Finset.mem_filter] at hw₁
        exact G.ne_of_adj hw₁.2 h2.symm
    · intro e he
      rw [Finset.mem_filter] at he
      rcases he with ⟨heE, hve⟩
      rw [Finset.mem_filter] at heE
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at heE
        rw [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · refine ⟨b, ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨heE.2 b (Sym2.mem_mk_right _ _), heE.1⟩
        · refine ⟨a, ?_, Sym2.eq_swap⟩
          rw [Finset.mem_filter]
          exact ⟨heE.2 a (Sym2.mem_mk_left _ _), heE.1.symm⟩
  rw [h1, Finset.sum_comm]
  have h2 : ∑ e ∈ E, ∑ v ∈ S, (if v ∈ e then 1 else 0) = ∑ _e ∈ E, 2 := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he
      have hab : a ≠ b := G.ne_of_adj he.1
      have ha : a ∈ S := he.2 a (Sym2.mem_mk_left a b)
      have hb : b ∈ S := he.2 b (Sym2.mem_mk_right a b)
      rw [Finset.sum_boole]
      norm_cast
      have hfilt : S.filter (fun v => v ∈ s(a, b)) = {a, b} := by
        ext v
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨ha, Or.inl rfl⟩
          · exact ⟨hb, Or.inr rfl⟩
      rw [hfilt, Finset.card_pair hab]
  rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-- `G[U]` is `d`-degenerate: every nonempty subset `S ⊆ U` has a vertex of degree `≤ d` in `G[S]`. -/
def isDegenerateOn {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (d : ℕ) : Prop :=
  ∀ S ⊆ U, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ d

theorem isDegenerateOn_of_edge_bound {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (d : ℕ)
    (h : ∀ S ⊆ U, S.Nonempty → 2 * inducedEdgeCount G S < (d + 1) * S.card) :
    isDegenerateOn G U d := by
  intro S hSU hSne
  by_contra hall
  push Not at hall
  have hsum : (d + 1) * S.card ≤ ∑ v ∈ S, (S.filter (G.Adj v)).card := by
    calc
      (d + 1) * S.card = ∑ _v ∈ S, (d + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ S, (S.filter (G.Adj v)).card := Finset.sum_le_sum fun v hv => hall v hv
  rw [sum_induced_deg_eq_two_mul_edges] at hsum
  have hlt := h S hSU hSne
  omega

/-- **Proposition 2.1 (Alon–Krivelevich):** Every `d`-degenerate induced subgraph `G[U]`
is `(d + 1)`-choosable (list-colorable from any lists of size `≥ d + 1`). -/
theorem listColorable_of_isDegenerateOn {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    ∀ (U : Finset (Fin n)), isDegenerateOn G U d →
      ∀ (L : Fin n → Finset ℕ), (∀ v ∈ U, d + 1 ≤ (L v).card) →
      ∃ φ : Fin n → ℕ, (∀ v ∈ U, φ v ∈ L v) ∧ isProperOn G U φ := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind m ih =>
    intro hdeg L hL
    by_cases hU : U = ∅
    · subst hU
      exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    · have hne : U.Nonempty := Finset.ne_empty_iff_nonempty.mp hU
      rcases hdeg U Finset.Subset.rfl hne with ⟨v, hvU, hvdeg⟩
      set U' := U.erase v
      have hcard' : U'.card < m := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hvU
      have hdeg' : isDegenerateOn G U' d := fun S hS hSne =>
        hdeg S (hS.trans (Finset.erase_subset v U)) hSne
      obtain ⟨φ, hφL, hφprop⟩ := ih U'.card hcard' U' rfl hdeg' L
        (fun w hw => hL w (Finset.mem_of_mem_erase hw))
      set used := (U.filter (G.Adj v)).image φ
      have hused_le : used.card ≤ d := le_trans Finset.card_image_le hvdeg
      have hdiff_pos : 0 < (L v \ used).card := by
        have h1 := Finset.card_sdiff_add_card_inter (L v) used
        have h2 : (L v ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
        have h3 := hL v hvU
        omega
      rcases Finset.card_pos.mp hdiff_pos with ⟨c, hc⟩
      rw [Finset.mem_sdiff] at hc
      refine ⟨Function.update φ v c, ?_, ?_⟩
      · intro w hw
        by_cases hwv : w = v
        · subst hwv; simpa using hc.1
        · simp only [Function.update_of_ne hwv]
          exact hφL w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
      · intro x hx y hy hadj
        by_cases hxv : x = v
        · subst hxv
          have hyv : y ≠ x := (G.ne_of_adj hadj).symm
          simp only [Function.update_self, Function.update_of_ne hyv]
          intro heq
          apply hc.2
          exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hadj⟩, heq.symm⟩
        · by_cases hyv : y = v
          · subst hyv
            simp only [Function.update_self, Function.update_of_ne hxv]
            intro heq
            apply hc.2
            exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hadj.symm⟩, heq⟩
          · simp only [Function.update_of_ne hxv, Function.update_of_ne hyv]
            exact hφprop x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hadj

/-- Every `d`-degenerate induced subgraph `G[U]` is `(d + 1)`-colorable. -/
theorem colorableOn_of_isDegenerateOn {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (d : ℕ) (hdeg : isDegenerateOn G U d) :
    isColorableOn G U (d + 1) := by
  obtain ⟨φ, hmem, hprop⟩ := listColorable_of_isDegenerateOn G d U hdeg
    (fun _ => Finset.range (d + 1)) (fun _ _ => by simp)
  exact ⟨φ, fun v hv => Finset.mem_range.mp (hmem v hv), hprop⟩

/-- Every graph with maximum degree `≤ 1` is `2`-colorable. -/
theorem colorable_two_of_maxDeg_le_one {n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v : Fin n, (Finset.univ.filter (G.Adj v)).card ≤ 1) :
    G.Colorable 2 := by
  rw [← isColorableOn_univ_iff]
  refine colorableOn_of_isDegenerateOn G Finset.univ 1 ?_
  intro S _ hSne
  rcases hSne with ⟨v, hv⟩
  refine ⟨v, hv, le_trans (Finset.card_le_card ?_) (hdeg v)⟩
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩

/-! ### Part 4: Symmetric Lovász Local Lemma on Finite Product Spaces -/

/-- Uniform probability on a finite product space `Fin k → α` where each coordinate ranges
uniformly over a nonempty finite set `Ω : Finset α`. -/
noncomputable def prodProb {k : ℕ} {α : Type*} [DecidableEq α] (Ω : Finset α)
    (E : (Fin k → α) → Prop) : ℝ :=
  (((Fintype.piFinset (fun _ : Fin k => Ω)).filter E).card : ℝ) / ((Ω.card : ℝ) ^ k)

theorem card_piFinset_const {k : ℕ} {α : Type*} [DecidableEq α] (Ω : Finset α) :
    (Fintype.piFinset (fun _ : Fin k => Ω)).card = Ω.card ^ k := by
  simp

theorem prodProb_nonneg {k : ℕ} {α : Type*} [DecidableEq α] (Ω : Finset α)
    (E : (Fin k → α) → Prop) : 0 ≤ prodProb Ω E := by
  unfold prodProb; positivity

theorem prodProb_mono {k : ℕ} {α : Type*} [DecidableEq α] (Ω : Finset α)
    {E₁ E₂ : (Fin k → α) → Prop} (h : ∀ ω, E₁ ω → E₂ ω) :
    prodProb Ω E₁ ≤ prodProb Ω E₂ := by
  unfold prodProb
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Nat.cast_le.mpr (Finset.card_le_card fun ω hω => by
    simp only [Finset.mem_filter] at hω ⊢
    exact ⟨hω.1, h ω hω.2⟩)

theorem prodProb_univ (k : ℕ) {α : Type*} [DecidableEq α] {Ω : Finset α} (hΩ : Ω.Nonempty) :
    prodProb (k := k) Ω (fun _ => True) = 1 := by
  unfold prodProb
  have hpos : (0 : ℝ) < (Ω.card : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hΩ.card_pos) k
  simp only [Finset.filter_true, card_piFinset_const, Nat.cast_pow]
  exact div_self hpos.ne'

theorem prodProb_add_compl {k : ℕ} {α : Type*} [DecidableEq α] (Ω : Finset α)
    (A B : (Fin k → α) → Prop) :
    prodProb Ω (fun ω => A ω ∧ B ω) + prodProb Ω (fun ω => ¬ A ω ∧ B ω) = prodProb Ω B := by
  unfold prodProb
  rw [← add_div]
  congr 1
  norm_cast
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ω
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro ω h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2.1 h1.2.1

/-- Independence of events depending on disjoint coordinate sets in a uniform finite product space. -/
theorem prodProb_indep_disjoint_coords {k : ℕ} {α : Type*} [DecidableEq α]
    {Ω : Finset α} (hΩ : Ω.Nonempty)
    {S₁ S₂ : Finset (Fin k)} (hdisj : Disjoint S₁ S₂)
    {E₁ E₂ : (Fin k → α) → Prop}
    (hE₁ : ∀ ω ω', (∀ i ∈ S₁, ω i = ω' i) → (E₁ ω ↔ E₁ ω'))
    (hE₂ : ∀ ω ω', (∀ i ∈ S₂, ω i = ω' i) → (E₂ ω ↔ E₂ ω')) :
    prodProb Ω (fun ω => E₁ ω ∧ E₂ ω) = prodProb Ω E₁ * prodProb Ω E₂ := by
  rcases hΩ with ⟨a₀, ha₀⟩
  have hΩne : Ω.Nonempty := ⟨a₀, ha₀⟩
  have hΩpos : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr hΩne.card_pos
  have hden : ((Ω.card : ℝ) ^ k) ≠ 0 := (pow_pos hΩpos k).ne'
  set P := Fintype.piFinset (fun _ : Fin k => Ω)
  have hfactor : ∀ (S : Finset (Fin k)) (E : (Fin k → α) → Prop),
      (∀ ω ω', (∀ i ∈ S, ω i = ω' i) → (E ω ↔ E ω')) →
      ((P.filter E).card : ℝ) =
        (((Fintype.piFinset (fun _ : S => Ω)).filter
          (fun f => E (fun i => if hi : i ∈ S then f ⟨i, hi⟩ else a₀))).card : ℝ)
          * (Ω.card : ℝ) ^ (k - S.card) := by
    intro S E hE
    norm_cast
    set Q₁ := (Fintype.piFinset (fun _ : S => Ω)).filter
      (fun f => E (fun i => if hi : i ∈ S then f ⟨i, hi⟩ else a₀))
    set Q₂ := Fintype.piFinset (fun _ : (Finset.univ \ S : Finset (Fin k)) => Ω)
    have hcardQ₂ : Q₂.card = Ω.card ^ (k - S.card) := by
      dsimp only [Q₂]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    rw [← hcardQ₂, ← Finset.card_product]
    refine Finset.card_bij
      (fun ω _ => (fun i : S => ω i.1, fun i : (Finset.univ \ S : Finset (Fin k)) => ω i.1)) ?_ ?_ ?_
    · intro ω hω
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hω
      rw [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨⟨fun i => hω.1 i.1, ?_⟩, fun i => hω.1 i.1⟩
      exact (hE ω _ (fun i hi => by simp [hi])).mp hω.2
    · intro ω₁ _ ω₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      funext i
      by_cases hi : i ∈ S
      · exact congrFun h1 ⟨i, hi⟩
      · exact congrFun h2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
    · rintro ⟨f₁, f₂⟩ hf
      rw [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset] at hf
      let ω : Fin k → α := fun i =>
        if hi : i ∈ S then f₁ ⟨i, hi⟩
        else f₂ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      refine ⟨ω, ?_, ?_⟩
      · rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => by dsimp only [ω]; split_ifs with hi; exact hf.1.1 ⟨i, hi⟩; exact hf.2 _, ?_⟩
        exact (hE _ ω (fun i hi => by dsimp only [ω]; simp [hi])).mp hf.1.2
      · ext i
        · simp [ω, i.2]
        · have hi : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
          simp [ω, hi]
  have hE12 : ∀ ω ω', (∀ i ∈ S₁ ∪ S₂, ω i = ω' i) → ((E₁ ω ∧ E₂ ω) ↔ (E₁ ω' ∧ E₂ ω')) := by
    intro ω ω' h
    exact and_congr (hE₁ ω ω' fun i hi => h i (Finset.mem_union_left S₂ hi))
      (hE₂ ω ω' fun i hi => h i (Finset.mem_union_right S₁ hi))
  set Q₁ := (Fintype.piFinset (fun _ : S₁ => Ω)).filter
    (fun f => E₁ (fun i => if hi : i ∈ S₁ then f ⟨i, hi⟩ else a₀))
  set Q₂ := (Fintype.piFinset (fun _ : S₂ => Ω)).filter
    (fun f => E₂ (fun i => if hi : i ∈ S₂ then f ⟨i, hi⟩ else a₀))
  set Q12 := (Fintype.piFinset (fun _ : (S₁ ∪ S₂ : Finset (Fin k)) => Ω)).filter
    (fun f => E₁ (fun i => if hi : i ∈ S₁ ∪ S₂ then f ⟨i, hi⟩ else a₀) ∧
              E₂ (fun i => if hi : i ∈ S₁ ∪ S₂ then f ⟨i, hi⟩ else a₀))
  have hcard12 : Q12.card = Q₁.card * Q₂.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun f _ => (fun i : S₁ => f ⟨i.1, Finset.mem_union_left S₂ i.2⟩,
                   fun i : S₂ => f ⟨i.1, Finset.mem_union_right S₁ i.2⟩)) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hf
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨⟨fun i => hf.1 _, ?_⟩, ⟨fun i => hf.1 _, ?_⟩⟩
      · exact (hE₁ _ _ fun i hi => by simp [hi, Finset.mem_union_left S₂ hi]).mp hf.2.1
      · exact (hE₂ _ _ fun i hi => by simp [hi, Finset.mem_union_right S₁ hi]).mp hf.2.2
    · intro f₁ _ f₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      funext ⟨i, hi⟩
      rcases Finset.mem_union.mp hi with hi₁ | hi₂
      · exact congrFun h1 ⟨i, hi₁⟩
      · exact congrFun h2 ⟨i, hi₂⟩
    · rintro ⟨f₁, f₂⟩ hf
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Fintype.mem_piFinset, Fintype.mem_piFinset] at hf
      let g : (S₁ ∪ S₂ : Finset (Fin k)) → α := fun i =>
        if hi₁ : i.1 ∈ S₁ then f₁ ⟨i.1, hi₁⟩
        else f₂ ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hi₁⟩
      refine ⟨g, ?_, ?_⟩
      · rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => by dsimp only [g]; split_ifs with hi₁; exact hf.1.1 _; exact hf.2.1 _, ?_, ?_⟩
        · exact (hE₁ _ _ fun i hi => by dsimp only [g]; simp [hi, Finset.mem_union_left S₂ hi]).mp hf.1.2
        · refine (hE₂ _ _ fun i hi => ?_).mp hf.2.2
          have hi₁ : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
          dsimp only [g]; simp [hi, hi₁, Finset.mem_union_right S₁ hi]
      · ext i
        · simp [g, i.2]
        · have hi₁ : i.1 ∉ S₁ := Finset.disjoint_right.mp hdisj i.2
          simp [g, hi₁]
  have h1 : ((P.filter E₁).card : ℝ) = (Q₁.card : ℝ) * (Ω.card : ℝ) ^ (k - S₁.card) := by
    have hf := hfactor S₁ E₁ hE₁
    have hq : ((Fintype.piFinset (fun _ : S₁ => Ω)).filter
        (fun f => E₁ (fun i => if hi : i ∈ S₁ then f ⟨i, hi⟩ else a₀))).card = Q₁.card :=
      congrArg Finset.card (by ext f; simp [Q₁])
    rw [hq] at hf; exact hf
  have h2 : ((P.filter E₂).card : ℝ) = (Q₂.card : ℝ) * (Ω.card : ℝ) ^ (k - S₂.card) := by
    have hf := hfactor S₂ E₂ hE₂
    have hq : ((Fintype.piFinset (fun _ : S₂ => Ω)).filter
        (fun f => E₂ (fun i => if hi : i ∈ S₂ then f ⟨i, hi⟩ else a₀))).card = Q₂.card :=
      congrArg Finset.card (by ext f; simp [Q₂])
    rw [hq] at hf; exact hf
  have h12 : ((P.filter (fun ω => E₁ ω ∧ E₂ ω)).card : ℝ) = (Q12.card : ℝ) * (Ω.card : ℝ) ^ (k - (S₁ ∪ S₂).card) := by
    have hf := hfactor (S₁ ∪ S₂) (fun ω => E₁ ω ∧ E₂ ω) hE12
    convert hf using 2
    · exact congrArg Finset.card (by ext ω; simp)
    · exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext f; simp [Q12]))
  have hS1_le : S₁.card ≤ k := by simpa using Finset.card_le_univ S₁
  have hS2_le : S₂.card ≤ k := by simpa using Finset.card_le_univ S₂
  have hU_card : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
  have hU_le : S₁.card + S₂.card ≤ k := by
    rw [← hU_card]; simpa using Finset.card_le_univ (S₁ ∪ S₂)
  unfold prodProb
  have hR1 : (((Fintype.piFinset (fun _ : Fin k => Ω)).filter E₁).card : ℝ)
      = (Q₁.card : ℝ) * (Ω.card : ℝ) ^ (k - S₁.card) := by
    have hceq : ((Fintype.piFinset (fun _ : Fin k => Ω)).filter E₁).card = (P.filter E₁).card :=
      congrArg Finset.card (by ext ω; simp [P])
    rw [hceq]; exact h1
  have hR2 : (((Fintype.piFinset (fun _ : Fin k => Ω)).filter E₂).card : ℝ)
      = (Q₂.card : ℝ) * (Ω.card : ℝ) ^ (k - S₂.card) := by
    have hceq : ((Fintype.piFinset (fun _ : Fin k => Ω)).filter E₂).card = (P.filter E₂).card :=
      congrArg Finset.card (by ext ω; simp [P])
    rw [hceq]; exact h2
  have hGoalEq : ((Q12.card : ℝ) * (Ω.card : ℝ) ^ (k - (S₁ ∪ S₂).card)) / ((Ω.card : ℝ) ^ k)
      = ((Q₁.card : ℝ) * (Ω.card : ℝ) ^ (k - S₁.card)) / ((Ω.card : ℝ) ^ k)
        * (((Q₂.card : ℝ) * (Ω.card : ℝ) ^ (k - S₂.card)) / ((Ω.card : ℝ) ^ k)) := by
    rw [hcard12, Nat.cast_mul, hU_card]
    have hpow : (Ω.card : ℝ) ^ (k - S₁.card) * (Ω.card : ℝ) ^ (k - S₂.card)
        = (Ω.card : ℝ) ^ (k - (S₁.card + S₂.card)) * (Ω.card : ℝ) ^ k := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    field_simp [hden]
    calc
      (Q₁.card : ℝ) * (Q₂.card : ℝ) * (Ω.card : ℝ) ^ (k - (S₁.card + S₂.card)) * (Ω.card : ℝ) ^ k
        = (Q₁.card : ℝ) * (Q₂.card : ℝ) * ((Ω.card : ℝ) ^ (k - (S₁.card + S₂.card)) * (Ω.card : ℝ) ^ k) := by ring
      _ = (Q₁.card : ℝ) * (Q₂.card : ℝ) * ((Ω.card : ℝ) ^ (k - S₁.card) * (Ω.card : ℝ) ^ (k - S₂.card)) := by rw [hpow]
      _ = (Q₁.card : ℝ) * (Q₂.card : ℝ) * (Ω.card : ℝ) ^ (k - S₁.card) * (Ω.card : ℝ) ^ (k - S₂.card) := by ring
  rw [hR1, hR2, ← hGoalEq]
  congr 1
  convert h12 using 2
  exact congrArg Finset.card (by ext ω; simp [P])

/-- **Symmetric Lovász Local Lemma on a Uniform Finite Product Space.** -/
theorem symmetric_lll_product {k : ℕ} {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {Ω : Finset α} (hΩ : Ω.Nonempty)
    (I : Finset ι)
    (supp : ι → Finset (Fin k))
    (A : ι → (Fin k → α) → Prop)
    (hdep : ∀ e ∈ I, ∀ ω ω', (∀ i ∈ supp e, ω i = ω' i) → (A e ω ↔ A e ω'))
    {p₀ : ℝ} {D : ℕ} (hp0 : 0 ≤ p₀) (hD : 1 ≤ D)
    (hprob : ∀ e ∈ I, prodProb Ω (A e) ≤ p₀)
    (hdeg : ∀ e ∈ I, (I.filter (fun e' => e' ≠ e ∧ ¬ Disjoint (supp e) (supp e'))).card ≤ D)
    (hcond : 4 * p₀ * (D : ℝ) ≤ 1) :
    ∃ ω : Fin k → α, (∀ i, ω i ∈ Ω) ∧ ∀ e ∈ I, ¬ A e ω := by
  set α₀ : ℝ := 2 * p₀
  have hα0_nn : 0 ≤ α₀ := by linarith
  have hD_pos : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hα0_le_half : α₀ ≤ 1 / 2 := by
    have h1 : 4 * p₀ * 1 ≤ 4 * p₀ * (D : ℝ) :=
      mul_le_mul_of_nonneg_left hD_pos (by linarith)
    linarith
  have hpow_ge_half : (1 / 2 : ℝ) ≤ (1 - α₀) ^ D := by
    have hbern : 1 - (D : ℝ) * α₀ ≤ (1 - α₀) ^ D := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -α₀ by linarith) D
      simpa [sub_eq_add_neg, mul_neg] using h
    have h2 : (D : ℝ) * α₀ ≤ 1 / 2 := by
      have : 2 * ((D : ℝ) * α₀) = 4 * p₀ * (D : ℝ) := by dsimp only [α₀]; ring
      linarith
    linarith
  have hp0_le : p₀ ≤ α₀ * (1 - α₀) ^ D := by
    have h1 : α₀ * (1 / 2 : ℝ) ≤ α₀ * (1 - α₀) ^ D :=
      mul_le_mul_of_nonneg_left hpow_ge_half hα0_nn
    have h2 : α₀ * (1 / 2 : ℝ) = p₀ := by dsimp only [α₀]; ring
    linarith
  have h1mα_pos : 0 < 1 - α₀ := by linarith
  have hind : ∀ m : ℕ, ∀ S : Finset ι, S ⊆ I → S.card = m →
      (∀ e ∈ I, e ∉ S →
        prodProb Ω (fun ω => A e ω ∧ ∀ j ∈ S, ¬ A j ω)
          ≤ α₀ * prodProb Ω (fun ω => ∀ j ∈ S, ¬ A j ω)) ∧
      (1 - α₀) ^ S.card ≤ prodProb Ω (fun ω => ∀ j ∈ S, ¬ A j ω) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hSI hScard
      have hS_lower : (1 - α₀) ^ S.card ≤ prodProb Ω (fun ω => ∀ j ∈ S, ¬ A j ω) := by
        by_cases hSem : S = ∅
        · subst hSem
          simpa using (prodProb_univ k hΩ).ge
        · rcases Finset.ne_empty_iff_nonempty.mp hSem with ⟨e, heS⟩
          set S' := S.erase e
          have hS'_sub : S' ⊆ I := (Finset.erase_subset e S).trans hSI
          have hS'_card : S'.card < m := by rw [← hScard]; exact Finset.card_erase_lt_of_mem heS
          have ⟨hcond', hlow'⟩ := ih S'.card hS'_card S' hS'_sub rfl
          have heI : e ∈ I := hSI heS
          have henot : e ∉ S' := Finset.notMem_erase e S
          have hstep := hcond' e heI henot
          have hadd := prodProb_add_compl Ω (A e) (fun ω => ∀ j ∈ S', ¬ A j ω)
          have hcompl_eq : prodProb Ω (fun ω => ¬ A e ω ∧ ∀ j ∈ S', ¬ A j ω)
              = prodProb Ω (fun ω => ∀ j ∈ S, ¬ A j ω) := by
            unfold prodProb; congr 1
            refine congrArg (fun F : Finset (Fin k → α) => (F.card : ℝ)) ?_
            ext ω
            simp only [Finset.mem_filter, S', Finset.mem_erase]
            constructor
            · rintro ⟨hω, hne, hall⟩
              refine ⟨hω, fun j hj => ?_⟩
              by_cases hje : j = e
              · subst hje; exact hne
              · exact hall j ⟨hje, hj⟩
            · rintro ⟨hω, hall⟩
              exact ⟨hω, hall e heS, fun j hj => hall j hj.2⟩
          rw [hcompl_eq] at hadd
          have hge : (1 - α₀) * prodProb Ω (fun ω => ∀ j ∈ S', ¬ A j ω)
              ≤ prodProb Ω (fun ω => ∀ j ∈ S, ¬ A j ω) := by linarith
          have hSc : S.card = S'.card + 1 := (Finset.card_erase_add_one heS).symm
          rw [hSc, pow_succ']
          exact le_trans (mul_le_mul_of_nonneg_left hlow' h1mα_pos.le) hge
      refine ⟨?_, hS_lower⟩
      intro e heI henotS
      set S₁ := S.filter (fun j => ¬ Disjoint (supp e) (supp j))
      set S₂ := S.filter (fun j => Disjoint (supp e) (supp j))
      have hS₁_sub : S₁ ⊆ I.filter (fun e' => e' ≠ e ∧ ¬ Disjoint (supp e) (supp e')) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hSI hj.1, fun hje => henotS (hje ▸ hj.1), hj.2⟩
      have hS₁_card : S₁.card ≤ D := le_trans (Finset.card_le_card hS₁_sub) (hdeg e heI)
      have hS₂_sub_S : S₂ ⊆ S := Finset.filter_subset _ S
      have hdisj_supp : Disjoint (supp e) (S₂.biUnion supp) := by
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        exact (Finset.mem_filter.mp hj).2
      have hE2_dep : ∀ ω ω', (∀ i ∈ S₂.biUnion supp, ω i = ω' i) →
          ((∀ j ∈ S₂, ¬ A j ω) ↔ (∀ j ∈ S₂, ¬ A j ω')) := by
        intro ω ω' h
        refine forall₂_congr fun j hj => not_congr ?_
        exact hdep j (hSI (hS₂_sub_S hj)) ω ω' fun i hi =>
          h i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)
      have hindep := prodProb_indep_disjoint_coords hΩ hdisj_supp (hdep e heI) hE2_dep
      have hnum : prodProb Ω (fun ω => A e ω ∧ ∀ j ∈ S, ¬ A j ω)
          ≤ p₀ * prodProb Ω (fun ω => ∀ j ∈ S₂, ¬ A j ω) := by
        calc
          prodProb Ω (fun ω => A e ω ∧ ∀ j ∈ S, ¬ A j ω)
            ≤ prodProb Ω (fun ω => A e ω ∧ ∀ j ∈ S₂, ¬ A j ω) :=
              prodProb_mono Ω fun ω hω => ⟨hω.1, fun j hj => hω.2 j (hS₂_sub_S hj)⟩
          _ = prodProb Ω (A e) * prodProb Ω (fun ω => ∀ j ∈ S₂, ¬ A j ω) := hindep
          _ ≤ p₀ * prodProb Ω (fun ω => ∀ j ∈ S₂, ¬ A j ω) :=
              mul_le_mul_of_nonneg_right (hprob e heI) (prodProb_nonneg Ω _)
      have hpeel : ∀ (T : Finset ι), T ⊆ S₁ →
          (1 - α₀) ^ T.card * prodProb Ω (fun ω => ∀ j ∈ S₂, ¬ A j ω)
            ≤ prodProb Ω (fun ω => ∀ j ∈ T ∪ S₂, ¬ A j ω) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert a T ha ihT =>
          intro hTsub
          have haS₁ : a ∈ S₁ := hTsub (Finset.mem_insert_self a T)
          have hTsub' : T ⊆ S₁ := (Finset.subset_insert a T).trans hTsub
          have ha_not_S₂ : a ∉ S₂ := by
            intro haS₂
            exact (Finset.mem_filter.mp haS₁).2 (Finset.mem_filter.mp haS₂).2
          have ha_not_TS₂ : a ∉ T ∪ S₂ := by simp [ha, ha_not_S₂]
          have hTS₂_sub_S : T ∪ S₂ ⊆ S := Finset.union_subset
            (hTsub'.trans (Finset.filter_subset _ S)) hS₂_sub_S
          have haS : a ∈ S := (Finset.mem_filter.mp haS₁).1
          have hTS₂_card : (T ∪ S₂).card < m := by
            rw [← hScard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hTS₂_sub_S, fun heq => ha_not_TS₂ (heq ▸ haS)⟩)
          have hcond_a := (ih (T ∪ S₂).card hTS₂_card (T ∪ S₂) (hTS₂_sub_S.trans hSI) rfl).1
            a (hSI haS) ha_not_TS₂
          have hadd_a := prodProb_add_compl Ω (A a) (fun ω => ∀ j ∈ T ∪ S₂, ¬ A j ω)
          have hcompl_a : prodProb Ω (fun ω => ¬ A a ω ∧ ∀ j ∈ T ∪ S₂, ¬ A j ω)
              = prodProb Ω (fun ω => ∀ j ∈ insert a T ∪ S₂, ¬ A j ω) := by
            unfold prodProb; congr 1
            refine congrArg (fun F : Finset (Fin k → α) => (F.card : ℝ)) ?_
            ext ω
            simp only [Finset.mem_filter, Finset.insert_union, Finset.mem_insert]
            constructor
            · rintro ⟨hω, hna, hall⟩
              refine ⟨hω, fun j hj => ?_⟩
              rcases hj with rfl | hj'
              · exact hna
              · exact hall j hj'
            · rintro ⟨hω, hall⟩
              exact ⟨hω, hall a (Or.inl rfl), fun j hj => hall j (Or.inr hj)⟩
          rw [hcompl_a] at hadd_a
          have hge_a : (1 - α₀) * prodProb Ω (fun ω => ∀ j ∈ T ∪ S₂, ¬ A j ω)
              ≤ prodProb Ω (fun ω => ∀ j ∈ insert a T ∪ S₂, ¬ A j ω) := by linarith
          rw [Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]
          exact le_trans (mul_le_mul_of_nonneg_left (ihT hTsub') h1mα_pos.le) hge_a
      have hS_eq : S₁ ∪ S₂ = S := by
        ext j; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
      have hden_le : (1 - α₀) ^ D * prodProb Ω (fun ω => ∀ j ∈ S₂, ¬ A j ω)
          ≤ prodProb Ω (fun ω => ∀ j ∈ S, ¬ A j ω) := by
        have hp1 := hpeel S₁ Finset.Subset.rfl
        rw [hS_eq] at hp1
        have hpow_mono : (1 - α₀) ^ D ≤ (1 - α₀) ^ S₁.card :=
          pow_le_pow_of_le_one h1mα_pos.le (by linarith) hS₁_card
        exact le_trans (mul_le_mul_of_nonneg_right hpow_mono (prodProb_nonneg Ω _)) hp1
      calc
        prodProb Ω (fun ω => A e ω ∧ ∀ j ∈ S, ¬ A j ω)
          ≤ p₀ * prodProb Ω (fun ω => ∀ j ∈ S₂, ¬ A j ω) := hnum
        _ ≤ (α₀ * (1 - α₀) ^ D) * prodProb Ω (fun ω => ∀ j ∈ S₂, ¬ A j ω) :=
            mul_le_mul_of_nonneg_right hp0_le (prodProb_nonneg Ω _)
        _ = α₀ * ((1 - α₀) ^ D * prodProb Ω (fun ω => ∀ j ∈ S₂, ¬ A j ω)) := by ring
        _ ≤ α₀ * prodProb Ω (fun ω => ∀ j ∈ S, ¬ A j ω) :=
            mul_le_mul_of_nonneg_left hden_le hα0_nn
  have hpos : 0 < prodProb Ω (fun ω => ∀ j ∈ I, ¬ A j ω) :=
    lt_of_lt_of_le (pow_pos h1mα_pos I.card) (hind I.card I Finset.Subset.rfl rfl).2
  have hexists : ∀ (E : (Fin k → α) → Prop), 0 < prodProb Ω E → ∃ ω : Fin k → α, (∀ i, ω i ∈ Ω) ∧ E ω := by
    intro E hE
    unfold prodProb at hE
    have hcard_pos : 0 < ((Fintype.piFinset (fun _ : Fin k => Ω)).filter E).card := by
      by_contra h0
      have hz : ((Fintype.piFinset (fun _ : Fin k => Ω)).filter E).card = 0 := by omega
      rw [hz, Nat.cast_zero, zero_div] at hE
      exact lt_irrefl 0 hE
    rcases Finset.card_pos.mp hcard_pos with ⟨ω, hω⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hω
    exact ⟨ω, hω.1, hω.2⟩
  exact hexists (fun ω => ∀ j ∈ I, ¬ A j ω) hpos

/-! ### Part 5: Pseudorandom Sparsity, Degree, Independence, Codegree, and `P3` Bounds -/

/-- General finite union bound on `gnpProb`. -/
theorem gnpProb_exists_le_sum {n : ℕ} {ι : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset ι) (E : ι → SimpleGraph (Fin n) → Prop) :
    gnpProb n p (fun G => ∃ i ∈ I, E i G) ≤ ∑ i ∈ I, gnpProb n p (E i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    unfold gnpProb; simp
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha]
    have hsub : gnpProb n p (fun G => ∃ i ∈ insert a I, E i G)
        ≤ gnpProb n p (fun G => E a G ∨ ∃ i ∈ I, E i G) :=
      gnpProb_mono hp0 hp1 fun G ⟨i, hi, hE⟩ => by
        rcases Finset.mem_insert.mp hi with rfl | hiI
        · exact Or.inl hE
        · exact Or.inr ⟨i, hiI, hE⟩
    have hu := gnpProb_union_le hp0 hp1 (E a) (fun G => ∃ i ∈ I, E i G)
    linarith

/-- Exact probability that all edges in a subset `A ⊆ edgePairs n` are present in `G(n, p)`. -/
theorem gnpProb_edges_subset {n : ℕ} (p : ℝ) {A : Finset (Sym2 (Fin n))} (hA : A ⊆ edgePairs n) :
    gnpProb n p (fun G => A ⊆ G.edgeFinset) = p ^ A.card := by
  have h := gnpProb_sub_edges p A ∅ hA (Finset.empty_subset _) (Finset.disjoint_empty_right A)
  simp only [Finset.card_empty, pow_zero, mul_one, Finset.disjoint_empty_left, and_true] at h
  exact h

/-- Upper bound `P(inducedEdgeCount G S ≥ m) ≤ C(C(|S|, 2), m) * p^m`. -/
theorem gnpProb_inducedEdgeCount_ge_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) (m : ℕ) :
    gnpProb n p (fun G => m ≤ inducedEdgeCount G S)
      ≤ ((S.card.choose 2).choose m : ℝ) * p ^ m := by
  have hsub : gnpProb n p (fun G => m ≤ inducedEdgeCount G S)
      ≤ gnpProb n p (fun G => ∃ A ∈ (indepEdges S).powersetCard m, A ⊆ G.edgeFinset) := by
    refine gnpProb_mono hp0 hp1 fun G hG => ?_
    rw [inducedEdgeCount_eq_inter_card] at hG
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hG
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨hAsub.trans Finset.inter_subset_right, hAcard⟩,
      hAsub.trans Finset.inter_subset_left⟩
  have hsum := gnpProb_exists_le_sum hp0 hp1 ((indepEdges S).powersetCard m)
    (fun A G => A ⊆ G.edgeFinset)
  have heval : ∑ A ∈ (indepEdges S).powersetCard m, gnpProb n p (fun G => A ⊆ G.edgeFinset)
      = ((S.card.choose 2).choose m : ℝ) * p ^ m := by
    have hterm : ∀ A ∈ (indepEdges S).powersetCard m,
        gnpProb n p (fun G => A ⊆ G.edgeFinset) = p ^ m := by
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      rw [gnpProb_edges_subset p (hA.1.trans (indepEdges_subset_edgePairs S)), hA.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, card_indepEdges]
  rw [← heval]
  exact le_trans hsub hsum

/-- **General Dense-Subset Union Bound in `G(n, p)`.** -/
theorem gnpProb_exists_dense_subset_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : ℕ) (m : ℕ → ℕ) :
    gnpProb n p (fun G => ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ T ∧ m S.card ≤ inducedEdgeCount G S)
      ≤ ∑ s ∈ Finset.Icc 1 T, (n.choose s : ℝ) * ((s.choose 2).choose (m s) : ℝ) * p ^ (m s) := by
  have h1 : gnpProb n p (fun G => ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ T ∧ m S.card ≤ inducedEdgeCount G S)
      ≤ gnpProb n p (fun G => ∃ s ∈ Finset.Icc 1 T,
          ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, m s ≤ inducedEdgeCount G S) := by
    refine gnpProb_mono hp0 hp1 fun G ⟨S, h1, hT, hm⟩ =>
      ⟨S.card, Finset.mem_Icc.mpr ⟨h1, hT⟩, S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩, hm⟩
  refine le_trans (le_trans h1 (gnpProb_exists_le_sum hp0 hp1 (Finset.Icc 1 T) _)) ?_
  refine Finset.sum_le_sum fun s _ => ?_
  refine le_trans (gnpProb_exists_le_sum hp0 hp1 ((Finset.univ : Finset (Fin n)).powersetCard s) _) ?_
  calc
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        gnpProb n p (fun G => m s ≤ inducedEdgeCount G S)
      ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ((s.choose 2).choose (m s) : ℝ) * p ^ (m s) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hSc : S.card = s := (Finset.mem_powersetCard.mp hS).2
        simpa [hSc] using gnpProb_inducedEdgeCount_ge_le hp0 hp1 S (m s)
    _ = (n.choose s : ℝ) * ((s.choose 2).choose (m s) : ℝ) * p ^ (m s) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, mul_assoc]

/-- Elementary Stirling-based bound `C(n, a) ≤ (e * n / a)^a` for `a ≥ 1`. -/
theorem choose_le_e_div_pow (n : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (n.choose a : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (a : ℝ)) ^ a := by
  have hst := choose_le_stirling n ha
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (a : ℝ)) := by
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 * Real.pi * (a : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
  exact le_trans hst (div_le_self (by positivity) hsqrt)

/-- Elementary Stirling-based bound for one term `C(n, s) C(C(s, 2), m) p^m` when `s ≥ 1`, `m ≥ 1`. -/
theorem dense_subset_term_le {n s m : ℕ} {p : ℝ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hp0 : 0 ≤ p) :
    (n.choose s : ℝ) * ((s.choose 2).choose m : ℝ) * p ^ m
      ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s
          * (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (m : ℝ))) ^ m := by
  have hc1 : (n.choose s : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s :=
    choose_le_e_div_pow n hs
  have hc2 : ((s.choose 2).choose m : ℝ) ≤ (Real.exp 1 * (s.choose 2 : ℝ) / (m : ℝ)) ^ m :=
    choose_le_e_div_pow (s.choose 2) hm
  have hs2 : (s.choose 2 : ℝ) ≤ (s : ℝ) ^ 2 / 2 := by
    rw [choose_two_cast]
    have : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith
  have hc2' : ((s.choose 2).choose m : ℝ) * p ^ m
      ≤ (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (m : ℝ))) ^ m := by
    calc
      ((s.choose 2).choose m : ℝ) * p ^ m
        ≤ (Real.exp 1 * (s.choose 2 : ℝ) / (m : ℝ)) ^ m * p ^ m :=
          mul_le_mul_of_nonneg_right hc2 (pow_nonneg hp0 m)
      _ = (Real.exp 1 * (s.choose 2 : ℝ) * p / (m : ℝ)) ^ m := by
          rw [← mul_pow]; congr 1; ring
      _ ≤ (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (m : ℝ))) ^ m := by
          refine pow_le_pow_left₀ (by positivity) ?_ m
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
          calc
            Real.exp 1 * (s.choose 2 : ℝ) * p / (m : ℝ)
              ≤ Real.exp 1 * ((s : ℝ) ^ 2 / 2) * p / (m : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 he) hp0) hm_pos.le
            _ = Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * (m : ℝ)) := by ring
  rw [mul_assoc]
  exact mul_le_mul hc1 hc2' (by positivity) (by positivity)

/-- **Maximum-Degree Union Bound in `G(n, p)`.** -/
theorem gnpProb_exists_deg_ge_le {n D : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gnpProb n p (fun G => ∃ v : Fin n, D ≤ (Finset.univ.filter (G.Adj v)).card)
      ≤ (n : ℝ) * (n.choose D : ℝ) * p ^ D := by
  have h1 : gnpProb n p (fun G => ∃ v : Fin n, D ≤ (Finset.univ.filter (G.Adj v)).card)
      = gnpProb n p (fun G => ∃ v ∈ (Finset.univ : Finset (Fin n)),
          D ≤ (Finset.univ.filter (G.Adj v)).card) := by
    unfold gnpProb; congr 1; ext G; simp
  rw [h1]
  refine le_trans (gnpProb_exists_le_sum hp0 hp1 Finset.univ _) ?_
  calc
    ∑ v : Fin n, gnpProb n p (fun G => D ≤ (Finset.univ.filter (G.Adj v)).card)
      ≤ ∑ _v : Fin n, (n.choose D : ℝ) * p ^ D := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hsub : gnpProb n p (fun G => D ≤ (Finset.univ.filter (G.Adj v)).card)
            ≤ gnpProb n p (fun G => ∃ S ∈ ((Finset.univ : Finset (Fin n)).erase v).powersetCard D,
                S.image (fun w => s(v, w)) ⊆ G.edgeFinset) := by
          refine gnpProb_mono hp0 hp1 fun G hG => ?_
          have hsub_er : Finset.univ.filter (G.Adj v) ⊆ Finset.univ.erase v := by
            intro w hw
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm, Finset.mem_univ w⟩
          obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hG
          refine ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans hsub_er, hScard⟩, ?_⟩
          intro e he
          rcases Finset.mem_image.mp he with ⟨w, hwS, rfl⟩
          exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp (hSsub hwS)).2
        refine le_trans (le_trans hsub (gnpProb_exists_le_sum hp0 hp1 _ _)) ?_
        have hterm : ∀ S ∈ ((Finset.univ : Finset (Fin n)).erase v).powersetCard D,
            gnpProb n p (fun G => S.image (fun w => s(v, w)) ⊆ G.edgeFinset) = p ^ D := by
          intro S hS
          rw [Finset.mem_powersetCard] at hS
          have hsub_ep : S.image (fun w => s(v, w)) ⊆ edgePairs n := by
            intro e he
            rcases Finset.mem_image.mp he with ⟨w, hwS, rfl⟩
            have hne : w ≠ v := (Finset.mem_erase.mp (hS.1 hwS)).1
            rw [mem_edgePairs_iff, Sym2.mk_isDiag_iff]
            exact hne.symm
          have hinj : Set.InjOn (fun w : Fin n => s(v, w)) (S : Set (Fin n)) := by
            intro w₁ _ w₂ _ heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
            · exact h
            · exact h2.trans h1
          rw [gnpProb_edges_subset p hsub_ep, Finset.card_image_of_injOn hinj, hS.2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 D)
        exact Nat.cast_le.mpr (Nat.choose_le_choose D
          (le_trans (Finset.card_le_card (Finset.erase_subset v _)) (by simp)))
    _ = (n : ℝ) * (n.choose D : ℝ) * p ^ D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Independence-Number First-Moment Bound.** -/
theorem gnpProb_exists_indepSet_le {n a : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gnpProb n p (fun G => ∃ S : Finset (Fin n), S.card = a ∧ isIndepSet G S)
      ≤ (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) := by
  have h1 : gnpProb n p (fun G => ∃ S : Finset (Fin n), S.card = a ∧ isIndepSet G S)
      ≤ gnpProb n p (fun G => (1 : ℝ) ≤ (indepSetCount G a : ℝ)) := by
    refine gnpProb_mono hp0 hp1 fun G ⟨S, hSc, hS⟩ => ?_
    have hpos : 0 < indepSetCount G a := Finset.card_pos.mpr
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩, hS⟩⟩
    exact_mod_cast hpos
  have hmk := gnpExp_markov (n := n) hp0 hp1 (by norm_num : (0 : ℝ) < 1)
    (fun G => (indepSetCount G a : ℝ)) (fun _ => Nat.cast_nonneg _)
  rw [div_one, gnpExp_indepSetCount] at hmk
  exact le_trans h1 hmk

/-- **Common-Neighbors (Codegree) Bound.** -/
theorem gnpProb_exists_commonNbrs_ge_le {n c : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gnpProb n p (fun G => ∃ u v : Fin n, u ≠ v ∧
        c ≤ (Finset.univ.filter (fun z => G.Adj u z ∧ G.Adj v z)).card)
      ≤ (n : ℝ) ^ 2 * (n.choose c : ℝ) * p ^ (2 * c) := by
  set pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 ≠ q.2)
  have h1 : gnpProb n p (fun G => ∃ u v : Fin n, u ≠ v ∧
        c ≤ (Finset.univ.filter (fun z => G.Adj u z ∧ G.Adj v z)).card)
      ≤ gnpProb n p (fun G => ∃ q ∈ pairs,
        c ≤ (Finset.univ.filter (fun z => G.Adj q.1 z ∧ G.Adj q.2 z)).card) :=
    gnpProb_mono hp0 hp1 fun G ⟨u, v, huv, hc⟩ =>
      ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, hc⟩
  refine le_trans (le_trans h1 (gnpProb_exists_le_sum hp0 hp1 pairs _)) ?_
  have hpair_le : ∀ q ∈ pairs,
      gnpProb n p (fun G => c ≤ (Finset.univ.filter (fun z => G.Adj q.1 z ∧ G.Adj q.2 z)).card)
        ≤ (n.choose c : ℝ) * p ^ (2 * c) := by
    intro q hq
    have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
    set avail := (Finset.univ : Finset (Fin n)) \ {q.1, q.2}
    have hsub : gnpProb n p (fun G => c ≤ (Finset.univ.filter (fun z => G.Adj q.1 z ∧ G.Adj q.2 z)).card)
        ≤ gnpProb n p (fun G => ∃ S ∈ avail.powersetCard c,
            (S.image (fun z => s(q.1, z)) ∪ S.image (fun z => s(q.2, z))) ⊆ G.edgeFinset) := by
      refine gnpProb_mono hp0 hp1 fun G hG => ?_
      have hfilt_sub : Finset.univ.filter (fun z => G.Adj q.1 z ∧ G.Adj q.2 z) ⊆ avail := by
        intro z hz
        have hzz := (Finset.mem_filter.mp hz).2
        simp only [avail, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or]
        exact ⟨(G.ne_of_adj hzz.1).symm, (G.ne_of_adj hzz.2).symm⟩
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hG
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans hfilt_sub, hScard⟩, ?_⟩
      intro e he
      rcases Finset.mem_union.mp he with he1 | he2
      · rcases Finset.mem_image.mp he1 with ⟨z, hzS, rfl⟩
        exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp (hSsub hzS)).2.1
      · rcases Finset.mem_image.mp he2 with ⟨z, hzS, rfl⟩
        exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp (hSsub hzS)).2.2
    refine le_trans (le_trans hsub (gnpProb_exists_le_sum hp0 hp1 _ _)) ?_
    have hterm : ∀ S ∈ avail.powersetCard c,
        gnpProb n p (fun G =>
          (S.image (fun z => s(q.1, z)) ∪ S.image (fun z => s(q.2, z))) ⊆ G.edgeFinset)
          = p ^ (2 * c) := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hnot1 : ∀ z ∈ S, z ≠ q.1 ∧ z ≠ q.2 := by
        intro z hz
        have hza := hS.1 hz
        simp only [avail, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or] at hza
        exact hza
      have hsub_ep : S.image (fun z => s(q.1, z)) ∪ S.image (fun z => s(q.2, z)) ⊆ edgePairs n := by
        intro e he
        rcases Finset.mem_union.mp he with he1 | he2
        · rcases Finset.mem_image.mp he1 with ⟨z, hzS, rfl⟩
          rw [mem_edgePairs_iff, Sym2.mk_isDiag_iff]; exact (hnot1 z hzS).1.symm
        · rcases Finset.mem_image.mp he2 with ⟨z, hzS, rfl⟩
          rw [mem_edgePairs_iff, Sym2.mk_isDiag_iff]; exact (hnot1 z hzS).2.symm
      have hdisj : Disjoint (S.image (fun z => s(q.1, z))) (S.image (fun z => s(q.2, z))) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨z₁, hz₁, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨z₂, _, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h12, _⟩ | ⟨h12, _⟩
        · exact hne h12.symm
        · exact (hnot1 z₁ hz₁).2 h12.symm
      have hinj1 : Set.InjOn (fun z : Fin n => s(q.1, z)) (S : Set (Fin n)) := by
        intro z₁ _ z₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
      have hinj2 : Set.InjOn (fun z : Fin n => s(q.2, z)) (S : Set (Fin n)) := by
        intro z₁ _ z₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
      rw [gnpProb_edges_subset p hsub_ep, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2, hS.2, two_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 (2 * c))
    exact Nat.cast_le.mpr (Nat.choose_le_choose c (le_trans (Finset.card_le_card Finset.sdiff_subset) (by simp)))
  calc
    ∑ q ∈ pairs, gnpProb n p (fun G => c ≤ (Finset.univ.filter (fun z => G.Adj q.1 z ∧ G.Adj q.2 z)).card)
      ≤ ∑ _q ∈ pairs, (n.choose c : ℝ) * p ^ (2 * c) := Finset.sum_le_sum hpair_le
    _ = (pairs.card : ℝ) * ((n.choose c : ℝ) * p ^ (2 * c)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * ((n.choose c : ℝ) * p ^ (2 * c)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hpc : pairs.card ≤ n * n := by
          calc pairs.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = n * n := by simp
        have hpc' : (pairs.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hpc
        linarith [sq (n : ℝ)]
    _ = (n : ℝ) ^ 2 * (n.choose c : ℝ) * p ^ (2 * c) := by ring

/-- Ordered length-3 paths `(x, y)` from `u` to `v` avoiding trivial backtracks (`x ≠ v`, `y ≠ u`,
`u ~ x ~ y ~ v`). When `u = v`, this counts ordered pairs `(x, y)` forming a triangle with `u`. -/
noncomputable def P3 {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun q => q.1 ≠ v ∧ q.2 ≠ u ∧ G.Adj u q.1 ∧ G.Adj q.1 q.2 ∧ G.Adj q.2 v)

/-- The 3 edges of a length-3 path `u - x - y - v`. -/
def path3Edges {n : ℕ} (u v : Fin n) (q : Fin n × Fin n) : Finset (Sym2 (Fin n)) :=
  {s(u, q.1), s(q.1, q.2), s(q.2, v)}

/-- Predicate that a finset `T` of pairs consists of pairwise edge-disjoint valid 3-paths `u -> v`. -/
def goodDisjP3 {n : ℕ} (u v : Fin n) (T : Finset (Fin n × Fin n)) : Prop :=
  (∀ q ∈ T, (path3Edges u v q).card = 3 ∧ path3Edges u v q ⊆ edgePairs n) ∧
  (∀ q₁ ∈ T, ∀ q₂ ∈ T, q₁ ≠ q₂ → Disjoint (path3Edges u v q₁) (path3Edges u v q₂))

theorem card_path3Edges_of_mem_P3 {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {q : Fin n × Fin n} (hq : q ∈ P3 G u v) :
    (path3Edges u v q).card = 3 ∧ path3Edges u v q ⊆ edgePairs n ∧ path3Edges u v q ⊆ G.edgeFinset := by
  rw [P3, Finset.mem_filter] at hq
  rcases hq.2 with ⟨hx_ne_v, hy_ne_u, hux, hxy, hyv⟩
  have h1 : s(u, q.1) ≠ s(q.1, q.2) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨hux', _⟩ | ⟨huy, _⟩
    · exact G.ne_of_adj hux hux'
    · exact hy_ne_u huy.symm
  have h2 : s(u, q.1) ≠ s(q.2, v) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨huy, _⟩ | ⟨_, hxy'⟩
    · exact hy_ne_u huy.symm
    · exact G.ne_of_adj hxy hxy'
  have h3 : s(q.1, q.2) ≠ s(q.2, v) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨hxy', _⟩ | ⟨hxv, _⟩
    · exact G.ne_of_adj hxy hxy'
    · exact hx_ne_v hxv
  refine ⟨?_, ?_, ?_⟩
  · unfold path3Edges
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
  · intro e he
    simp only [path3Edges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rw [mem_edgePairs_iff, Sym2.mk_isDiag_iff]
    · exact G.ne_of_adj hux
    · exact G.ne_of_adj hxy
    · exact G.ne_of_adj hyv
  · intro e he
    simp only [path3Edges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact SimpleGraph.mem_edgeFinset.mpr (by assumption)

/-- Greedy maximal independent set lower bound on any finite set with bounded conflict degree. -/
theorem exists_disjoint_subset_card_ge {α : Type*} [DecidableEq α]
    (S : Finset α) (conflict : α → α → Prop)
    (hsym : ∀ a b, conflict a b → conflict b a)
    (D : ℕ)
    (hdeg : ∀ a ∈ S, (S.filter (fun b => b ≠ a ∧ conflict a b)).card ≤ D) :
    ∃ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ conflict a b) ∧ S.card ≤ (D + 1) * T.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hSem : S = ∅
    · subst hSem; exact ⟨∅, Finset.Subset.rfl, fun _ h => (Finset.notMem_empty _ h).elim, by simp [← hn]⟩
    · rcases Finset.ne_empty_iff_nonempty.mp hSem with ⟨a, haS⟩
      set bad := insert a (S.filter (fun b => b ≠ a ∧ conflict a b))
      set S' := S \ bad
      have hbad_card : bad.card ≤ D + 1 :=
        le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (hdeg a haS) 1)
      have ha_bad : a ∈ bad := Finset.mem_insert_self a _
      have hS'_lt : S'.card < m := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun heq => (Finset.mem_sdiff.mp (heq ▸ haS)).2 ha_bad⟩)
      have hdeg' : ∀ x ∈ S', (S'.filter (fun b => b ≠ x ∧ conflict x b)).card ≤ D := fun x hx =>
        le_trans (Finset.card_le_card fun b hb => by
          rw [Finset.mem_filter] at hb ⊢
          exact ⟨Finset.sdiff_subset hb.1, hb.2⟩) (hdeg x (Finset.sdiff_subset hx))
      obtain ⟨T', hT'sub, hT'ind, hT'card⟩ := ih S'.card hS'_lt S' hdeg' rfl
      have ha_not_T' : a ∉ T' := fun haT' => (Finset.mem_sdiff.mp (hT'sub haT')).2 ha_bad
      refine ⟨insert a T', Finset.insert_subset_iff.mpr ⟨haS, hT'sub.trans Finset.sdiff_subset⟩, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · intro hc
          have hyS' := hT'sub hy'
          exact (Finset.mem_sdiff.mp hyS').2
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hyS', hxy.symm, hc⟩))
        · intro hc
          have hxS' := hT'sub hx'
          exact (Finset.mem_sdiff.mp hxS').2
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hxS', hxy, hsym _ _ hc⟩))
        · exact hT'ind x hx' y hy' hxy
      · rw [Finset.card_insert_of_notMem ha_not_T', mul_add, mul_one]
        have hS_le : S.card ≤ S'.card + bad.card := by
          have h1 : S'.card + (S ∩ bad).card = S.card := Finset.card_sdiff_add_card_inter S bad
          have h2 : (S ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
          omega
        omega

/-- Helper: number of paths `q' ∈ P3 G u v` with fixed first vertex `q'.1 = x` is `≤ c₀`. -/
private theorem card_P3_fst_eq_le {n : ℕ} (G : SimpleGraph (Fin n)) (c₀ : ℕ)
    (hcodeg : ∀ a b : Fin n, a ≠ b → (Finset.univ.filter (fun z => G.Adj a z ∧ G.Adj b z)).card ≤ c₀)
    (u v x : Fin n) :
    ((P3 G u v).filter (fun q' => q'.1 = x)).card ≤ c₀ := by
  by_cases hxv : x = v
  · subst hxv
    have hem : (P3 G u x).filter (fun q' => q'.1 = x) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q' hq'
      rw [Finset.mem_filter, P3, Finset.mem_filter] at hq'
      exact hq'.1.2.1 hq'.2
    rw [hem, Finset.card_empty]; exact Nat.zero_le _
  · refine le_trans ?_ (hcodeg x v hxv)
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro q' hq'
      have hq'' := Finset.mem_coe.mp hq'
      rw [Finset.mem_filter, P3, Finset.mem_filter] at hq''
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
      · rw [← hq''.2]; exact hq''.1.2.2.2.2.1
      · exact hq''.1.2.2.2.2.2.symm
    · intro q₁ hq₁ q₂ hq₂ hsnd
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).2
      exact Prod.ext (h1.trans h2.symm) hsnd

/-- Helper: number of paths `q' ∈ P3 G u v` with fixed second vertex `q'.2 = y` is `≤ c₀`. -/
private theorem card_P3_snd_eq_le {n : ℕ} (G : SimpleGraph (Fin n)) (c₀ : ℕ)
    (hcodeg : ∀ a b : Fin n, a ≠ b → (Finset.univ.filter (fun z => G.Adj a z ∧ G.Adj b z)).card ≤ c₀)
    (u v y : Fin n) :
    ((P3 G u v).filter (fun q' => q'.2 = y)).card ≤ c₀ := by
  by_cases huy : u = y
  · subst huy
    have hem : (P3 G u v).filter (fun q' => q'.2 = u) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q' hq'
      rw [Finset.mem_filter, P3, Finset.mem_filter] at hq'
      exact hq'.1.2.2.1 hq'.2
    rw [hem, Finset.card_empty]; exact Nat.zero_le _
  · refine le_trans ?_ (hcodeg u y huy)
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro q' hq'
      have hq'' := Finset.mem_coe.mp hq'
      rw [Finset.mem_filter, P3, Finset.mem_filter] at hq''
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
      · exact hq''.1.2.2.2.1
      · rw [← hq''.2]; exact hq''.1.2.2.2.2.1.symm
    · intro q₁ hq₁ q₂ hq₂ hfst
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).2
      exact Prod.ext hfst (h1.trans h2.symm)

/-- Deterministic conflict-degree bound for `P3 G u v` under bounded codegree `c₀`:
every path `q ∈ P3 G u v` shares an edge with at most `4 * c₀ + 6` other paths in `P3 G u v`. -/
theorem P3_conflict_degree_le {n : ℕ} (G : SimpleGraph (Fin n)) (c₀ : ℕ)
    (hcodeg : ∀ a b : Fin n, a ≠ b → (Finset.univ.filter (fun z => G.Adj a z ∧ G.Adj b z)).card ≤ c₀)
    (u v : Fin n) (q : Fin n × Fin n) (hq : q ∈ P3 G u v) :
    ((P3 G u v).filter (fun q' => q' ≠ q ∧ ¬ Disjoint (path3Edges u v q) (path3Edges u v q'))).card
      ≤ 4 * c₀ + 6 := by
  have hedge_hit : ∀ a b : Fin n, a ≠ b →
      ((P3 G u v).filter (fun q' => s(a, b) ∈ path3Edges u v q')).card ≤
        (if a = u ∨ b = u then c₀ else 0) + (if a = v ∨ b = v then c₀ else 0) + 2 := by
    intro a b hab
    set S := (P3 G u v).filter (fun q' => s(a, b) ∈ path3Edges u v q')
    set S1 := (P3 G u v).filter (fun q' => s(u, q'.1) = s(a, b))
    set S2 := (P3 G u v).filter (fun q' => s(q'.1, q'.2) = s(a, b))
    set S3 := (P3 G u v).filter (fun q' => s(q'.2, v) = s(a, b))
    have hcov : S ⊆ S1 ∪ (S2 ∪ S3) := by
      intro q' hq'
      rw [Finset.mem_filter] at hq'
      simp only [path3Edges, Finset.mem_insert, Finset.mem_singleton] at hq'
      simp only [Finset.mem_union, S1, S2, S3, Finset.mem_filter]
      rcases hq'.2 with h | h | h
      · exact Or.inl ⟨hq'.1, h.symm⟩
      · exact Or.inr (Or.inl ⟨hq'.1, h.symm⟩)
      · exact Or.inr (Or.inr ⟨hq'.1, h.symm⟩)
    have hS2 : S2.card ≤ 2 := by
      have hsub : S2 ⊆ {(a, b), (b, a)} := by
        intro q' hq'
        have heq := (Finset.mem_filter.mp hq').2
        rw [Sym2.eq_iff] at heq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have hS1 : S1.card ≤ if a = u ∨ b = u then c₀ else 0 := by
      by_cases hu : a = u ∨ b = u
      · simp only [hu, ↓reduceIte]
        rcases hu with rfl | rfl
        · refine le_trans (Finset.card_le_card ?_) (card_P3_fst_eq_le G c₀ hcodeg a v b)
          intro q' hq'; rw [Finset.mem_filter] at hq' ⊢
          refine ⟨hq'.1, ?_⟩
          have heq := hq'.2; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · exact (hab h1).elim
        · refine le_trans (Finset.card_le_card ?_) (card_P3_fst_eq_le G c₀ hcodeg b v a)
          intro q' hq'; rw [Finset.mem_filter] at hq' ⊢
          refine ⟨hq'.1, ?_⟩
          have heq := hq'.2; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨_, h⟩
          · exact (hab h1.symm).elim
          · exact h
      · simp only [hu, ↓reduceIte]
        have hS1e : S1 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro q' hq'
          have heq := (Finset.mem_filter.mp hq').2; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hu (Or.inl h1.symm)
          · exact hu (Or.inr h1.symm)
        rw [hS1e, Finset.card_empty]
    have hS3 : S3.card ≤ if a = v ∨ b = v then c₀ else 0 := by
      by_cases hv : a = v ∨ b = v
      · simp only [hv, ↓reduceIte]
        rcases hv with rfl | rfl
        · refine le_trans (Finset.card_le_card ?_) (card_P3_snd_eq_le G c₀ hcodeg u a b)
          intro q' hq'; rw [Finset.mem_filter] at hq' ⊢
          refine ⟨hq'.1, ?_⟩
          have heq := hq'.2; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h1⟩ | ⟨h, _⟩
          · exact (hab h1).elim
          · exact h
        · refine le_trans (Finset.card_le_card ?_) (card_P3_snd_eq_le G c₀ hcodeg u b a)
          intro q' hq'; rw [Finset.mem_filter] at hq' ⊢
          refine ⟨hq'.1, ?_⟩
          have heq := hq'.2; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, h1⟩
          · exact h
          · exact (hab h1.symm).elim
      · simp only [hv, ↓reduceIte]
        have hS3e : S3 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro q' hq'
          have heq := (Finset.mem_filter.mp hq').2; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact hv (Or.inr h1.symm)
          · exact hv (Or.inl h1.symm)
        rw [hS3e, Finset.card_empty]
    calc
      S.card ≤ (S1 ∪ (S2 ∪ S3)).card := Finset.card_le_card hcov
      _ ≤ S1.card + (S2 ∪ S3).card := Finset.card_union_le _ _
      _ ≤ S1.card + (S2.card + S3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ (if a = u ∨ b = u then c₀ else 0) + (if a = v ∨ b = v then c₀ else 0) + 2 := by omega
  have hqP := (Finset.mem_filter.mp hq).2
  set F := (P3 G u v).filter (fun q' => q' ≠ q ∧ ¬ Disjoint (path3Edges u v q) (path3Edges u v q'))
  have hF_cov : F ⊆ ((P3 G u v).filter (fun q' => s(u, q.1) ∈ path3Edges u v q'))
      ∪ (((P3 G u v).filter (fun q' => s(q.1, q.2) ∈ path3Edges u v q'))
        ∪ ((P3 G u v).filter (fun q' => s(q.2, v) ∈ path3Edges u v q'))) := by
    intro q' hq'
    rw [Finset.mem_filter] at hq'
    have hnd := Finset.not_disjoint_iff.mp hq'.2.2
    rcases hnd with ⟨e, he1, he2⟩
    simp only [path3Edges, Finset.mem_insert, Finset.mem_singleton] at he1
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases he1 with rfl | rfl | rfl
    · exact Or.inl ⟨hq'.1, he2⟩
    · exact Or.inr (Or.inl ⟨hq'.1, he2⟩)
    · exact Or.inr (Or.inr ⟨hq'.1, he2⟩)
  have hb1 := hedge_hit u q.1 (G.ne_of_adj hqP.2.2.1)
  have hb2 := hedge_hit q.1 q.2 (G.ne_of_adj hqP.2.2.2.1)
  have hb3 := hedge_hit q.2 v (G.ne_of_adj hqP.2.2.2.2)
  have hq1_ne_u : q.1 ≠ u := (G.ne_of_adj hqP.2.2.1).symm
  have hq2_ne_v : q.2 ≠ v := G.ne_of_adj hqP.2.2.2.2
  have hmid_u : ¬ (q.1 = u ∨ q.2 = u) := not_or.mpr ⟨hq1_ne_u, hqP.2.1⟩
  have hmid_v : ¬ (q.1 = v ∨ q.2 = v) := not_or.mpr ⟨hqP.1, hq2_ne_v⟩
  simp only [hmid_u, hmid_v, ↓reduceIte] at hb2
  calc
    F.card ≤ ((P3 G u v).filter (fun q' => s(u, q.1) ∈ path3Edges u v q')).card
        + (((P3 G u v).filter (fun q' => s(q.1, q.2) ∈ path3Edges u v q')).card
          + ((P3 G u v).filter (fun q' => s(q.2, v) ∈ path3Edges u v q')).card) := by
      refine le_trans (Finset.card_le_card hF_cov) ?_
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ (c₀ + c₀ + 2) + (0 + 0 + 2 + (c₀ + c₀ + 2)) := by
      have hb1' : ((P3 G u v).filter (fun q' => s(u, q.1) ∈ path3Edges u v q')).card ≤ c₀ + c₀ + 2 := by
        split_ifs at hb1 <;> omega
      have hb3' : ((P3 G u v).filter (fun q' => s(q.2, v) ∈ path3Edges u v q')).card ≤ c₀ + c₀ + 2 := by
        split_ifs at hb3 <;> omega
      omega
    _ = 4 * c₀ + 6 := by omega

/-- Helper bound for a single `(u, v)` pair having `ℓ₀` edge-disjoint 3-paths in `G(n, p)`. -/
private theorem gnpProb_exists_goodDisjP3_le {n ℓ₀ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u v : Fin n) :
    gnpProb n p (fun G => ∃ T ∈ (Finset.univ : Finset (Fin n × Fin n)).powersetCard ℓ₀,
        goodDisjP3 u v T ∧ T.biUnion (path3Edges u v) ⊆ G.edgeFinset)
      ≤ ((n * n).choose ℓ₀ : ℝ) * p ^ (3 * ℓ₀) := by
  refine le_trans (gnpProb_exists_le_sum hp0 hp1 _ _) ?_
  calc
    ∑ T ∈ (Finset.univ : Finset (Fin n × Fin n)).powersetCard ℓ₀,
        gnpProb n p (fun G => goodDisjP3 u v T ∧ T.biUnion (path3Edges u v) ⊆ G.edgeFinset)
      ≤ ∑ _T ∈ (Finset.univ : Finset (Fin n × Fin n)).powersetCard ℓ₀, p ^ (3 * ℓ₀) := by
        refine Finset.sum_le_sum fun T hT => ?_
        by_cases hgood : goodDisjP3 u v T
        · have hsub_ep : T.biUnion (path3Edges u v) ⊆ edgePairs n := by
            intro e he; rcases Finset.mem_biUnion.mp he with ⟨q, hq, heq⟩
            exact (hgood.1 q hq).2 heq
          have hcard_bi : (T.biUnion (path3Edges u v)).card = 3 * ℓ₀ := by
            rw [Finset.card_biUnion (fun q₁ hq₁ q₂ hq₂ hne => hgood.2 q₁ hq₁ q₂ hq₂ hne)]
            rw [Finset.sum_congr rfl (fun q hq => (hgood.1 q hq).1), Finset.sum_const,
              smul_eq_mul, (Finset.mem_powersetCard.mp hT).2, mul_comm]
          have hle := gnpProb_mono hp0 hp1 (fun G (h : goodDisjP3 u v T ∧ T.biUnion (path3Edges u v) ⊆ G.edgeFinset) => h.2)
          rw [gnpProb_edges_subset p hsub_ep, hcard_bi] at hle
          exact hle
        · have h0 : gnpProb n p (fun G => goodDisjP3 u v T ∧ T.biUnion (path3Edges u v) ⊆ G.edgeFinset) = 0 := by
            rw [gnpProb_eq_exp_indicator]; unfold gnpExp
            refine Finset.sum_eq_zero fun G _ => by simp [hgood]
          rw [h0]; exact pow_nonneg hp0 (3 * ℓ₀)
    _ = ((n * n).choose ℓ₀ : ℝ) * p ^ (3 * ℓ₀) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin]

/-- **Length-3 Paths (`P3`) Union Bound in `G(n, p)`.** -/
theorem gnpProb_exists_P3_ge_le {n c₀ ℓ₀ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gnpProb n p (fun G => ∃ u v : Fin n, (4 * c₀ + 7) * ℓ₀ ≤ (P3 G u v).card)
      ≤ (n : ℝ) ^ 2 * (n.choose (c₀ + 1) : ℝ) * p ^ (2 * (c₀ + 1))
        + (n : ℝ) ^ 2 * ((n * n).choose ℓ₀ : ℝ) * p ^ (3 * ℓ₀) := by
  let BadCodeg : SimpleGraph (Fin n) → Prop :=
    fun G => ∃ a b : Fin n, a ≠ b ∧ c₀ + 1 ≤ (Finset.univ.filter (fun z => G.Adj a z ∧ G.Adj b z)).card
  let HasDisjPair : Fin n × Fin n → SimpleGraph (Fin n) → Prop :=
    fun uv G => ∃ T ∈ (Finset.univ : Finset (Fin n × Fin n)).powersetCard ℓ₀,
      goodDisjP3 uv.1 uv.2 T ∧ T.biUnion (path3Edges uv.1 uv.2) ⊆ G.edgeFinset
  let ManyDisj : SimpleGraph (Fin n) → Prop :=
    fun G => ∃ uv ∈ (Finset.univ : Finset (Fin n × Fin n)), HasDisjPair uv G
  have hsub : gnpProb n p (fun G => ∃ u v : Fin n, (4 * c₀ + 7) * ℓ₀ ≤ (P3 G u v).card)
      ≤ gnpProb n p (fun G => BadCodeg G ∨ ManyDisj G) := by
    refine gnpProb_mono hp0 hp1 fun G ⟨u, v, hP3⟩ => ?_
    by_cases hbc : BadCodeg G
    · exact Or.inl hbc
    · refine Or.inr ⟨(u, v), Finset.mem_univ _, ?_⟩
      have hcodeg : ∀ a b : Fin n, a ≠ b →
          (Finset.univ.filter (fun z => G.Adj a z ∧ G.Adj b z)).card ≤ c₀ := by
        intro a b hab
        by_contra hgt; push Not at hgt
        exact hbc ⟨a, b, hab, hgt⟩
      obtain ⟨T, hTsub, hTind, hTcard⟩ := exists_disjoint_subset_card_ge (P3 G u v)
        (fun q₁ q₂ => ¬ Disjoint (path3Edges u v q₁) (path3Edges u v q₂))
        (fun _ _ h hd => h hd.symm) (4 * c₀ + 6)
        (fun q hq => by
          have h := P3_conflict_degree_le G c₀ hcodeg u v q hq
          convert h using 2
          ext b; simp)
      have hℓ₀_le : ℓ₀ ≤ T.card := by
        have : (4 * c₀ + 7) * ℓ₀ ≤ (4 * c₀ + 7) * T.card := le_trans hP3 hTcard
        exact Nat.le_of_mul_le_mul_left this (by omega)
      obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hℓ₀_le
      refine ⟨T', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT'card⟩, ⟨?_, ?_⟩, ?_⟩
      · intro q hq
        have h := card_path3Edges_of_mem_P3 (hTsub (hT'sub hq))
        exact ⟨h.1, h.2.1⟩
      · intro q₁ hq₁ q₂ hq₂ hne
        exact not_not.mp (hTind q₁ (hT'sub hq₁) q₂ (hT'sub hq₂) hne)
      · intro e he
        rcases Finset.mem_biUnion.mp he with ⟨q, hq, heq⟩
        exact (card_path3Edges_of_mem_P3 (hTsub (hT'sub hq))).2.2 heq
  have hmd : gnpProb n p ManyDisj ≤ (n : ℝ) ^ 2 * ((n * n).choose ℓ₀ : ℝ) * p ^ (3 * ℓ₀) := by
    have hsum := gnpProb_exists_le_sum hp0 hp1 (Finset.univ : Finset (Fin n × Fin n)) HasDisjPair
    calc
      gnpProb n p ManyDisj ≤ ∑ uv : Fin n × Fin n, gnpProb n p (HasDisjPair uv) := hsum
      _ ≤ ∑ _uv : Fin n × Fin n, ((n * n).choose ℓ₀ : ℝ) * p ^ (3 * ℓ₀) :=
          Finset.sum_le_sum fun uv _ => gnpProb_exists_goodDisjP3_le hp0 hp1 uv.1 uv.2
      _ = (n : ℝ) ^ 2 * ((n * n).choose ℓ₀ : ℝ) * p ^ (3 * ℓ₀) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, ← sq, mul_assoc]
  have hbc : gnpProb n p BadCodeg ≤ (n : ℝ) ^ 2 * (n.choose (c₀ + 1) : ℝ) * p ^ (2 * (c₀ + 1)) :=
    gnpProb_exists_commonNbrs_ge_le hp0 hp1
  have hu := gnpProb_union_le hp0 hp1 BadCodeg ManyDisj
  linarith

/-! ### Part 6: Monotone `G(n, p)` → `G(n, m)` Two-Point Transfer -/

/-- One-step monotonicity of `gnmProb n m E` for decreasing graph events `E`. -/
theorem gnmProb_antitone_step {n m : ℕ} (hm : m + 1 ≤ n.choose 2)
    (E : SimpleGraph (Fin n) → Prop)
    (hE : ∀ G₁ G₂ : SimpleGraph (Fin n), G₁ ≤ G₂ → E G₂ → E G₁) :
    gnmProb n (m + 1) E ≤ gnmProb n m E := by
  set N := n.choose 2
  set A := (graphsWithEdges n (m + 1)).filter E
  set B := (graphsWithEdges n m).filter E
  set P := (B ×ˢ A).filter (fun q => q.1 ≤ q.2)
  have hP_ge : (m + 1) * A.card ≤ P.card := by
    have hfiber : ∀ G₂ ∈ A, m + 1 ≤ (P.filter (fun q => q.2 = G₂)).card := by
      intro G₂ hG₂
      have hG₂_mem := hG₂
      rw [Finset.mem_filter, graphsWithEdges, Finset.mem_filter] at hG₂
      have hcard2 : G₂.edgeFinset.card = m + 1 := hG₂.1.2
      rw [← hcard2]
      refine Finset.card_le_card_of_injOn (fun e => (graphOfFinset (G₂.edgeFinset.erase e), G₂)) ?_ ?_
      · intro e he
        have he' : e ∈ G₂.edgeFinset := Finset.mem_coe.mp he
        have hsub_er : G₂.edgeFinset.erase e ⊆ edgePairs n :=
          (Finset.erase_subset e _).trans (edgeFinset_subset_edgePairs G₂)
        have hG₁_le : graphOfFinset (G₂.edgeFinset.erase e) ≤ G₂ := by
          rw [← SimpleGraph.edgeFinset_subset_edgeFinset, edgeFinset_graphOfFinset hsub_er]
          exact Finset.erase_subset e _
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hG₂_mem⟩, hG₁_le⟩, rfl⟩)
        rw [Finset.mem_filter, graphsWithEdges, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, hE _ _ hG₁_le hG₂.2⟩
        rw [edgeFinset_graphOfFinset hsub_er, Finset.card_erase_of_mem he', hcard2]
        omega
      · intro e₁ he₁ e₂ he₂ heq
        have he₁' : e₁ ∈ G₂.edgeFinset := Finset.mem_coe.mp he₁
        have h1 : graphOfFinset (G₂.edgeFinset.erase e₁) = graphOfFinset (G₂.edgeFinset.erase e₂) :=
          congrArg Prod.fst heq
        have h2 := congrArg (fun G : SimpleGraph (Fin n) => G.edgeFinset) h1
        rw [edgeFinset_graphOfFinset ((Finset.erase_subset e₁ _).trans (edgeFinset_subset_edgePairs G₂)),
          edgeFinset_graphOfFinset ((Finset.erase_subset e₂ _).trans (edgeFinset_subset_edgePairs G₂))] at h2
        by_contra hne
        have hmem : e₁ ∈ G₂.edgeFinset.erase e₂ := Finset.mem_erase.mpr ⟨hne, he₁'⟩
        rw [← h2] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
    calc
      (m + 1) * A.card = ∑ _G₂ ∈ A, (m + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ G₂ ∈ A, (P.filter (fun q => q.2 = G₂)).card := Finset.sum_le_sum hfiber
      _ = P.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext q
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨G₂, _, hqP, _⟩; exact hqP
          · intro hqP; exact ⟨q.2, (Finset.mem_product.mp (Finset.mem_filter.mp hqP).1).2, hqP, rfl⟩
        · intro x _ y _ hxy
          change Disjoint (P.filter (fun q => q.2 = x)) (P.filter (fun q => q.2 = y))
          rw [Finset.disjoint_left]
          intro q h1 h2
          exact hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hP_le : P.card ≤ (N - m) * B.card := by
    have hfiber : ∀ G₁ ∈ B, (P.filter (fun q => q.1 = G₁)).card ≤ N - m := by
      intro G₁ hG₁
      rw [Finset.mem_filter, graphsWithEdges, Finset.mem_filter] at hG₁
      have hcard1 : G₁.edgeFinset.card = m := hG₁.1.2
      have hrem_card : (edgePairs n \ G₁.edgeFinset).card = N - m := by
        rw [Finset.card_sdiff_of_subset (edgeFinset_subset_edgePairs G₁), card_edgePairs, hcard1]
      have hrem_ne : (edgePairs n \ G₁.edgeFinset).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hrem_ne with ⟨e₀, _⟩
      rw [← hrem_card]
      refine Finset.card_le_card_of_injOn (fun q => (q.2.edgeFinset \ G₁.edgeFinset).toList.headD e₀) ?_ ?_
      · intro q hq
        have hq' := Finset.mem_coe.mp hq
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hq'
        rcases hq' with ⟨⟨⟨_, hA2⟩, hle⟩, hq1⟩
        have hsub12 : G₁.edgeFinset ⊆ q.2.edgeFinset :=
          SimpleGraph.edgeFinset_subset_edgeFinset.mpr (hq1 ▸ hle)
        have hcard2 : q.2.edgeFinset.card = m + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hA2).1).2
        have hdiff_card : (q.2.edgeFinset \ G₁.edgeFinset).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub12, hcard2, hcard1]; omega
        obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hmem_e : e ∈ q.2.edgeFinset \ G₁.edgeFinset := by rw [he_eq]; simp
        have hhead : (q.2.edgeFinset \ G₁.edgeFinset).toList.headD e₀ = e := by
          rw [he_eq, Finset.toList_singleton]; rfl
        refine Finset.mem_coe.mpr ?_
        dsimp only
        rw [hhead]
        rw [Finset.mem_sdiff] at hmem_e ⊢
        exact ⟨edgeFinset_subset_edgePairs q.2 hmem_e.1, hmem_e.2⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        have hq₁' := Finset.mem_coe.mp hq₁
        have hq₂' := Finset.mem_coe.mp hq₂
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hq₁' hq₂'
        have h1fst : q₁.1 = G₁ := hq₁'.2
        have h2fst : q₂.1 = G₁ := hq₂'.2
        have hsub1 : G₁.edgeFinset ⊆ q₁.2.edgeFinset :=
          SimpleGraph.edgeFinset_subset_edgeFinset.mpr (h1fst ▸ hq₁'.1.2)
        have hsub2 : G₁.edgeFinset ⊆ q₂.2.edgeFinset :=
          SimpleGraph.edgeFinset_subset_edgeFinset.mpr (h2fst ▸ hq₂'.1.2)
        have hcard1' : (q₁.2.edgeFinset \ G₁.edgeFinset).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub1,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁'.1.1.2).1).2, hcard1]; omega
        have hcard2' : (q₂.2.edgeFinset \ G₁.edgeFinset).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub2,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂'.1.1.2).1).2, hcard1]; omega
        obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp hcard1'
        obtain ⟨e₂, he₂⟩ := Finset.card_eq_one.mp hcard2'
        have hhead1 : (q₁.2.edgeFinset \ G₁.edgeFinset).toList.headD e₀ = e₁ := by
          rw [he₁, Finset.toList_singleton]; rfl
        have hhead2 : (q₂.2.edgeFinset \ G₁.edgeFinset).toList.headD e₀ = e₂ := by
          rw [he₂, Finset.toList_singleton]; rfl
        have he12 : e₁ = e₂ := by rw [← hhead1, ← hhead2]; exact heq
        have hedges : q₁.2.edgeFinset = q₂.2.edgeFinset := by
          calc
            q₁.2.edgeFinset = (q₁.2.edgeFinset \ G₁.edgeFinset) ∪ G₁.edgeFinset :=
              (Finset.sdiff_union_of_subset hsub1).symm
            _ = {e₁} ∪ G₁.edgeFinset := by rw [he₁]
            _ = {e₂} ∪ G₁.edgeFinset := by rw [he12]
            _ = (q₂.2.edgeFinset \ G₁.edgeFinset) ∪ G₁.edgeFinset := by rw [he₂]
            _ = q₂.2.edgeFinset := Finset.sdiff_union_of_subset hsub2
        exact Prod.ext (h1fst.trans h2fst.symm) (SimpleGraph.edgeFinset_inj.mp hedges)
    calc
      P.card = ∑ G₁ ∈ B, (P.filter (fun q => q.1 = G₁)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext q
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hqP; exact ⟨q.1, (Finset.mem_product.mp (Finset.mem_filter.mp hqP).1).1, hqP, rfl⟩
          · rintro ⟨G₁, _, hqP, _⟩; exact hqP
        · intro x _ y _ hxy
          change Disjoint (P.filter (fun q => q.1 = x)) (P.filter (fun q => q.1 = y))
          rw [Finset.disjoint_left]
          intro q h1 h2
          exact hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ ≤ ∑ _G₁ ∈ B, (N - m) := Finset.sum_le_sum hfiber
      _ = (N - m) * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hineq : (m + 1) * A.card ≤ (N - m) * B.card := le_trans hP_ge hP_le
  have hch_id : (m + 1) * N.choose (m + 1) = (N - m) * N.choose m := by
    have hsucc := Nat.choose_succ_right_eq N m
    linarith
  have hden1 : (0 : ℝ) < (N.choose (m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hden0 : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  unfold gnmProb
  change (A.card : ℝ) / (N.choose (m + 1) : ℝ) ≤ (B.card : ℝ) / (N.choose m : ℝ)
  rw [div_le_div_iff₀ hden1 hden0]
  have hineqR : ((m + 1 : ℕ) : ℝ) * (A.card : ℝ) ≤ ((N - m : ℕ) : ℝ) * (B.card : ℝ) := by
    exact_mod_cast hineq
  have hchR : ((m + 1 : ℕ) : ℝ) * (N.choose (m + 1) : ℝ) = ((N - m : ℕ) : ℝ) * (N.choose m : ℝ) := by
    exact_mod_cast hch_id
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by
    have : 0 < N - m := by omega
    exact_mod_cast this
  nlinarith

/-- Full monotonicity of `gnmProb n m E` in `m` for decreasing events `E`. -/
theorem gnmProb_antitone_m {n m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (hm₂ : m₂ ≤ n.choose 2)
    (E : SimpleGraph (Fin n) → Prop)
    (hE : ∀ G₁ G₂ : SimpleGraph (Fin n), G₁ ≤ G₂ → E G₂ → E G₁) :
    gnmProb n m₂ E ≤ gnmProb n m₁ E := by
  induction hle with
  | refl => exact le_refl _
  | @step k hk ih =>
    exact le_trans (gnmProb_antitone_step hm₂ E hE) (ih (by omega))

/-- Binomial point mass `b(N, m, k) = C(N, k) * (m/N)^k * (1 - m/N)^(N - k)`. -/
noncomputable def binomPmf (N m k : ℕ) : ℝ :=
  (N.choose k : ℝ) * ((m : ℝ) / (N : ℝ)) ^ k * (1 - (m : ℝ) / (N : ℝ)) ^ (N - k)

theorem binomPmf_nonneg {N m k : ℕ} (hm : m ≤ N) : 0 ≤ binomPmf N m k := by
  unfold binomPmf
  by_cases hN : N = 0
  · subst hN; simp; positivity
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hdiv_le : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hm)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
      (pow_nonneg (by linarith) _)

/-- Exact step ratio for `binomPmf N m (k + 1)` vs `binomPmf N m k`. -/
theorem binomPmf_succ_eq {N m k : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) (hk : k < N) :
    binomPmf N m (k + 1) * ((k + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ)
      = binomPmf N m k * ((N - k : ℕ) : ℝ) * (m : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNm_eq : (1 - (m : ℝ) / (N : ℝ)) = ((N - m : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hmN)]
    field_simp [hN_pos.ne']
  have hch : (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
    have h := Nat.choose_succ_right_eq N k; linarith
  have hchR : ((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ) = ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by
    exact_mod_cast hch
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hpow_sub : (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ (N - k)
      = (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ (N - (k + 1)) * (((N - m : ℕ) : ℝ) / (N : ℝ)) := by
    rw [hsub, pow_succ]
  unfold binomPmf
  rw [hNm_eq, pow_succ, hpow_sub]
  have h1 : (N.choose (k + 1) : ℝ) * (((m : ℝ) / (N : ℝ)) ^ k * ((m : ℝ) / (N : ℝ))) *
      (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ (N - (k + 1)) * ((k + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ)
      = (((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ)) * ((m : ℝ) / (N : ℝ)) ^ k *
        (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ (N - (k + 1)) * ((m : ℝ) / (N : ℝ)) * ((N - m : ℕ) : ℝ) := by ring
  rw [h1, hchR]
  field_simp [hN_pos.ne']

/-- **Exact Median Lower Bound:** For `1 ≤ m` and `2 * m ≤ N`,
`∑ k ∈ Icc m N, binomPmf N m k ≥ 1 / 2`. -/
theorem binom_ge_mean_ge_half {N m : ℕ} (hm1 : 1 ≤ m) (h2m : 2 * m ≤ N) :
    (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Icc m N, binomPmf N m k := by
  have hmN : m < N := by omega
  have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by
    have : 0 < N - m := by omega
    exact_mod_cast this
  have hpair : ∀ j : ℕ, j < m → binomPmf N m (m - 1 - j) ≤ binomPmf N m (m + j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.add_zero]
      have hstep := binomPmf_succ_eq (N := N) (m := m) (k := m - 1) hm1 hmN (by omega)
      have hm_eq : m - 1 + 1 = m := by omega
      have hNm_eq : N - (m - 1) = (N - m) + 1 := by omega
      rw [hm_eq, hNm_eq] at hstep
      have h1 : binomPmf N m m * (m : ℝ) * ((N - m : ℕ) : ℝ)
          = binomPmf N m (m - 1) * (((N - m : ℕ) : ℝ) + 1) * (m : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hstep
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hnn : 0 ≤ binomPmf N m (m - 1) := binomPmf_nonneg (le_of_lt hmN)
      have h1' : binomPmf N m m * ((N - m : ℕ) : ℝ) = binomPmf N m (m - 1) * (((N - m : ℕ) : ℝ) + 1) :=
        mul_right_cancel₀ hm_pos.ne' (by linarith :
          binomPmf N m m * ((N - m : ℕ) : ℝ) * (m : ℝ) = binomPmf N m (m - 1) * (((N - m : ℕ) : ℝ) + 1) * (m : ℝ))
      nlinarith
    | succ j ih =>
      intro hj1
      have hprev := ih (by omega)
      have hs_right := binomPmf_succ_eq (N := N) (m := m) (k := m + j) hm1 hmN (by omega)
      have hs_left := binomPmf_succ_eq (N := N) (m := m) (k := m - 1 - (j + 1)) hm1 hmN (by omega)
      have hleft_eq : m - 1 - (j + 1) + 1 = m - 1 - j := by omega
      rw [hleft_eq] at hs_left
      have hA_pos : (0 : ℝ) < ((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ) := by positivity
      have hB_pos : (0 : ℝ) < ((N - (m - 1 - (j + 1)) : ℕ) : ℝ) * (m : ℝ) := by
        have : 0 < N - (m - 1 - (j + 1)) := by omega
        positivity
      have hcross_nat : (m - 1 - j) * (m + j + 1) * (N - m) ^ 2
          ≤ (N - (m + j)) * (N - (m - 1 - (j + 1))) * m ^ 2 := by
        have h1 : N - (m - 1 - (j + 1)) = (N - m) + (j + 2) := by omega
        have h2 : N - (m + j) = (N - m) - j := by omega
        rw [h1, h2]
        have hsub1 : ((m - 1 - j : ℕ) : ℤ) = (m : ℤ) - 1 - (j : ℤ) := by omega
        have hsub2 : ((N - m - j : ℕ) : ℤ) = ((N - m : ℕ) : ℤ) - (j : ℤ) := by omega
        zify
        rw [hsub1, hsub2]
        have hm_le_Nm : (m : ℤ) ≤ ((N - m : ℕ) : ℤ) := by omega
        have hdiff_id : (((N - m : ℕ) : ℤ) - (j : ℤ)) * (((N - m : ℕ) : ℤ) + ((j : ℤ) + 2)) * (m : ℤ) ^ 2
            - ((m : ℤ) - 1 - (j : ℤ)) * ((m : ℤ) + (j : ℤ) + 1) * ((N - m : ℕ) : ℤ) ^ 2
            = 2 * ((N - m : ℕ) : ℤ) * (m : ℤ) ^ 2
              + ((j : ℤ) + 1) ^ 2 * (((N - m : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2) + (m : ℤ) ^ 2 := by ring
        have hsq_diff : (0 : ℤ) ≤ ((N - m : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2 := by nlinarith
        have hprod_nn : (0 : ℤ) ≤ ((j : ℤ) + 1) ^ 2 * (((N - m : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2) :=
          mul_nonneg (sq_nonneg _) hsq_diff
        have h2nm : (0 : ℤ) ≤ 2 * ((N - m : ℕ) : ℤ) * (m : ℤ) ^ 2 :=
          mul_nonneg (by omega) (sq_nonneg _)
        linarith [hdiff_id, hprod_nn, h2nm, sq_nonneg (m : ℤ)]
      have hcrossR : ((m - 1 - j : ℕ) : ℝ) * ((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ) ^ 2
          ≤ ((N - (m + j) : ℕ) : ℝ) * ((N - (m - 1 - (j + 1)) : ℕ) : ℝ) * (m : ℝ) ^ 2 := by
        exact_mod_cast hcross_nat
      have hp_nn : 0 ≤ binomPmf N m (m - 1 - j) := binomPmf_nonneg (le_of_lt hmN)
      have hmul : binomPmf N m (m - 1 - (j + 1)) * ((((N - (m - 1 - (j + 1)) : ℕ) : ℝ) * (m : ℝ))
            * (((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ)))
          ≤ binomPmf N m (m + j + 1) * ((((N - (m - 1 - (j + 1)) : ℕ) : ℝ) * (m : ℝ))
            * (((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ))) := by
        have hl : binomPmf N m (m - 1 - (j + 1)) * (((N - (m - 1 - (j + 1)) : ℕ) : ℝ) * (m : ℝ))
            = binomPmf N m (m - 1 - j) * (((m - 1 - j : ℕ) : ℝ) * ((N - m : ℕ) : ℝ)) := by
          linarith
        have hr : binomPmf N m (m + j + 1) * (((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ))
            = binomPmf N m (m + j) * (((N - (m + j) : ℕ) : ℝ) * (m : ℝ)) := by
          linarith
        calc
          binomPmf N m (m - 1 - (j + 1)) * ((((N - (m - 1 - (j + 1)) : ℕ) : ℝ) * (m : ℝ))
              * (((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ)))
            = (binomPmf N m (m - 1 - (j + 1)) * (((N - (m - 1 - (j + 1)) : ℕ) : ℝ) * (m : ℝ)))
              * (((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ)) := by ring
          _ = binomPmf N m (m - 1 - j) * (((m - 1 - j : ℕ) : ℝ) * ((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ) ^ 2) := by
              rw [hl]; ring
          _ ≤ binomPmf N m (m - 1 - j) * (((N - (m + j) : ℕ) : ℝ) * ((N - (m - 1 - (j + 1)) : ℕ) : ℝ) * (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hcrossR hp_nn
          _ ≤ binomPmf N m (m + j) * (((N - (m + j) : ℕ) : ℝ) * ((N - (m - 1 - (j + 1)) : ℕ) : ℝ) * (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hprev (by positivity)
          _ = (binomPmf N m (m + j) * (((N - (m + j) : ℕ) : ℝ) * (m : ℝ)))
              * (((N - (m - 1 - (j + 1)) : ℕ) : ℝ) * (m : ℝ)) := by ring
          _ = binomPmf N m (m + j + 1) * ((((N - (m - 1 - (j + 1)) : ℕ) : ℝ) * (m : ℝ))
              * (((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ))) := by rw [← hr]; ring
      have hres := le_of_mul_le_mul_right hmul (mul_pos hB_pos hA_pos)
      rwa [show m + j + 1 = m + (j + 1) by omega] at hres
  have hsum_all : ∑ k ∈ Finset.range (N + 1), binomPmf N m k = 1 := by
    have hb := add_pow ((m : ℝ) / (N : ℝ)) (1 - (m : ℝ) / (N : ℝ)) N
    rw [add_sub_cancel, one_pow] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold binomPmf; ring
  have hsplit : ∑ k ∈ Finset.range (N + 1), binomPmf N m k
      = (∑ k ∈ Finset.range m, binomPmf N m k) + (∑ k ∈ Finset.Icc m N, binomPmf N m k) := by
    rw [← Finset.sum_union]
    · congr 1; ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    · rw [Finset.disjoint_left]; intro k h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
  have hleft_le_right : ∑ k ∈ Finset.range m, binomPmf N m k
      ≤ ∑ k ∈ Finset.Icc m N, binomPmf N m k := by
    calc
      ∑ k ∈ Finset.range m, binomPmf N m k
        = ∑ j ∈ Finset.range m, binomPmf N m (m - 1 - j) := by
          refine Finset.sum_bij (fun k _ => m - 1 - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k hk; rw [Finset.mem_range] at hk; congr 1; omega
      _ ≤ ∑ j ∈ Finset.range m, binomPmf N m (m + j) :=
          Finset.sum_le_sum fun j hj => hpair j (Finset.mem_range.mp hj)
      _ = ∑ k ∈ Finset.Icc m (m + m - 1), binomPmf N m k := by
          refine Finset.sum_bij (fun j _ => m + j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
          · intro j₁ _ j₂ _ heq; omega
          · intro k hk; rw [Finset.mem_Icc] at hk
            exact ⟨k - m, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
      _ ≤ ∑ k ∈ Finset.Icc m N, binomPmf N m k :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega)
            (fun k _ _ => binomPmf_nonneg (le_of_lt hmN))
  linarith

/-- **Lower-Tail Constant Bound:** For `1 ≤ m` and `2 * m ≤ N`,
`∑ k ∈ Icc 0 m, binomPmf N m k ≥ exp (-32)`. -/
theorem binom_le_mean_ge_const {N m : ℕ} (hm1 : 1 ≤ m) (h2m : 2 * m ≤ N) :
    Real.exp (-32) ≤ ∑ k ∈ Finset.Icc 0 m, binomPmf N m k := by
  have hmN : m < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hm16 : m < 16
  · have h0_mem : (0 : ℕ) ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le m⟩
    have hle_sum : binomPmf N m 0 ≤ ∑ k ∈ Finset.Icc 0 m, binomPmf N m k :=
      Finset.single_le_sum (f := fun k => binomPmf N m k) (fun k _ => binomPmf_nonneg (le_of_lt hmN)) h0_mem
    have h0_eq : binomPmf N m 0 = (1 - (m : ℝ) / (N : ℝ)) ^ N := by
      unfold binomPmf; simp
    have hdiv_le : (m : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
      have h2m' : m * 2 ≤ 1 * N := by omega
      exact_mod_cast h2m'
    have hlog := le_log_one_sub_quad (x := (m : ℝ) / (N : ℝ)) (by positivity) hdiv_le
    have h1m_pos : 0 < 1 - (m : ℝ) / (N : ℝ) := by linarith
    have hpow : Real.exp (-2 * (m : ℝ)) ≤ (1 - (m : ℝ) / (N : ℝ)) ^ N := by
      rw [← Real.exp_log (pow_pos h1m_pos N), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (N : ℝ) * (-((m : ℝ) / (N : ℝ)) - ((m : ℝ) / (N : ℝ)) ^ 2)
          ≤ (N : ℝ) * Real.log (1 - (m : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog hN_pos.le
      have h2 : (N : ℝ) * (-((m : ℝ) / (N : ℝ)) - ((m : ℝ) / (N : ℝ)) ^ 2)
          = -(m : ℝ) - (m : ℝ) * ((m : ℝ) / (N : ℝ)) := by field_simp [hN_pos.ne']
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    have hm16R : (m : ℝ) ≤ 16 := by exact_mod_cast (le_of_lt hm16)
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) (le_trans hpow (h0_eq ▸ hle_sum))
  · push Not at hm16
    set J : ℕ := Nat.floor (2 * Real.sqrt (m : ℝ))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      calc (4 : ℝ) = Real.sqrt 16 := by norm_num
        _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm16)
    have hJ_le_R : (J : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := Nat.floor_le (by positivity)
    have hJ_lt_m : J < m := by
      have h1 : 2 * Real.sqrt (m : ℝ) < (m : ℝ) := by
        have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        nlinarith
      exact_mod_cast lt_of_le_of_lt hJ_le_R h1
    have hstep_ratio : ∀ j : ℕ, j ≤ J →
        (1 - ((j : ℝ) ^ 3 / (3 * (m : ℝ) ^ 2) + (j : ℝ) ^ 2 / (m : ℝ) ^ 2)) * binomPmf N m (m + j)
          ≤ Real.exp ((j : ℝ) / (m : ℝ)) * binomPmf N m (m - j) := by
      suffices hprod : ∀ j : ℕ, j ≤ J →
          (∏ k ∈ Finset.range j, (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (m : ℝ) ^ 2)) * binomPmf N m (m + j)
            ≤ Real.exp ((j : ℝ) / (m : ℝ)) * binomPmf N m (m - j) by
        intro j hj
        have hweier : ∀ (s : Finset ℕ) (a : ℕ → ℝ), (∀ x ∈ s, 0 ≤ a x ∧ a x ≤ 1) →
            1 - ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 - a x) := by
          intro s a ha
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hx ihs =>
            rw [Finset.sum_insert hx, Finset.prod_insert hx]
            have hx0 := (ha x (Finset.mem_insert_self x s)).1
            have hx1 := (ha x (Finset.mem_insert_self x s)).2
            have ih' := ihs (fun y hy => ha y (Finset.mem_insert_of_mem hy))
            have h1 := mul_le_mul_of_nonneg_left ih' (by linarith : 0 ≤ 1 - a x)
            have hsum_nn : 0 ≤ ∑ y ∈ s, a y := Finset.sum_nonneg fun y hy => (ha y (Finset.mem_insert_of_mem hy)).1
            nlinarith
        have hterm_bnd : ∀ k ∈ Finset.range j,
            0 ≤ ((k : ℝ) * ((k : ℝ) + 1)) / (m : ℝ) ^ 2 ∧ ((k : ℝ) * ((k : ℝ) + 1)) / (m : ℝ) ^ 2 ≤ 1 := by
          intro k hk
          have hkm : k < m := lt_of_lt_of_le (Finset.mem_range.mp hk) (le_trans hj (le_of_lt hJ_lt_m))
          have hkmR : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
          refine ⟨by positivity, (div_le_one (pow_pos hm_pos 2)).mpr (by nlinarith)⟩
        have hsum_le : ∑ k ∈ Finset.range j, ((k : ℝ) * ((k : ℝ) + 1)) / (m : ℝ) ^ 2
            ≤ (j : ℝ) ^ 3 / (3 * (m : ℝ) ^ 2) + (j : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
          have hsum_nat : ∀ r : ℕ, 3 * ∑ k ∈ Finset.range r, (k * (k + 1)) ≤ r ^ 3 + 3 * r ^ 2 := by
            intro r; induction r with
            | zero => simp
            | succ r ihr =>
              rw [Finset.sum_range_succ, mul_add]
              nlinarith
          have hsumR : 3 * ∑ k ∈ Finset.range j, ((k : ℝ) * ((k : ℝ) + 1))
              ≤ (j : ℝ) ^ 3 + 3 * (j : ℝ) ^ 2 := by
            have h := hsum_nat j
            exact_mod_cast h
          rw [← Finset.sum_div, div_le_iff₀ (pow_pos hm_pos 2)]
          have h3 : ((j : ℝ) ^ 3 / (3 * (m : ℝ) ^ 2) + (j : ℝ) ^ 2 / (m : ℝ) ^ 2) * (m : ℝ) ^ 2
              = ((j : ℝ) ^ 3 + 3 * (j : ℝ) ^ 2) / 3 := by field_simp [hm_pos.ne']
          rw [h3]
          linarith
        have h1 := hweier (Finset.range j) (fun k => ((k : ℝ) * ((k : ℝ) + 1)) / (m : ℝ) ^ 2) hterm_bnd
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (binomPmf_nonneg (le_of_lt hmN))) (hprod j hj)
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj1
        have hprev := ih (by omega)
        have hsR := binomPmf_succ_eq (N := N) (m := m) (k := m + j) hm1 hmN (by omega)
        have hsL := binomPmf_succ_eq (N := N) (m := m) (k := m - (j + 1)) hm1 hmN (by omega)
        have hL_eq : m - (j + 1) + 1 = m - j := by omega
        rw [hL_eq] at hsL
        have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by
          have : 0 < N - m := by omega
          exact_mod_cast this
        have hNm_ge_m : (m : ℝ) ≤ ((N - m : ℕ) : ℝ) := by exact_mod_cast (show m ≤ N - m by omega)
        have hnum_ge : (1 - ((j : ℝ) * ((j : ℝ) + 1)) / (m : ℝ) ^ 2) * (m : ℝ) ^ 2
            ≤ ((m - j : ℕ) : ℝ) * ((m + j + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_one]
          have h1 : (1 - ((j : ℝ) * ((j : ℝ) + 1)) / (m : ℝ) ^ 2) * (m : ℝ) ^ 2
              = (m : ℝ) ^ 2 - (j : ℝ) * ((j : ℝ) + 1) := by field_simp [hm_pos.ne']
          rw [h1]; nlinarith
        have hden_le : ((N - (m + j) : ℕ) : ℝ) * ((N - (m - (j + 1)) : ℕ) : ℝ)
            ≤ Real.exp (1 / (m : ℝ)) * ((N - m : ℕ) : ℝ) ^ 2 := by
          have h1 : N - (m + j) = (N - m) - j := by omega
          have h2 : N - (m - (j + 1)) = (N - m) + (j + 1) := by omega
          rw [h1, h2, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_one]
          have hexp1 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
            linarith [Real.add_one_le_exp (1 / (m : ℝ))]
          have h1m : 1 / ((N - m : ℕ) : ℝ) ≤ 1 / (m : ℝ) :=
            one_div_le_one_div_of_le hm_pos hNm_ge_m
          have hquad : (((N - m : ℕ) : ℝ) - (j : ℝ)) * (((N - m : ℕ) : ℝ) + ((j : ℝ) + 1))
              ≤ (1 + 1 / ((N - m : ℕ) : ℝ)) * ((N - m : ℕ) : ℝ) ^ 2 := by
            have heq : (1 + 1 / ((N - m : ℕ) : ℝ)) * ((N - m : ℕ) : ℝ) ^ 2
                = ((N - m : ℕ) : ℝ) ^ 2 + ((N - m : ℕ) : ℝ) := by field_simp [hNm_pos.ne']
            rw [heq]; nlinarith
          exact le_trans hquad (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
        have hstep_pos : (0 : ℝ) < ((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ)
            * (((N - (m - (j + 1)) : ℕ) : ℝ) * (m : ℝ)) := by
          have : 0 < N - (m - (j + 1)) := by omega
          positivity
        have hterm_nn : 0 ≤ 1 - ((j : ℝ) * ((j : ℝ) + 1)) / (m : ℝ) ^ 2 := by
          have hj_lt : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show j + 1 ≤ m by omega)
          have hdiv : ((j : ℝ) * ((j : ℝ) + 1)) / (m : ℝ) ^ 2 ≤ 1 :=
            (div_le_one (pow_pos hm_pos 2)).mpr (by nlinarith)
          linarith
        have hP_nn : 0 ≤ ∏ k ∈ Finset.range j, (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (m : ℝ) ^ 2) := by
          refine Finset.prod_nonneg fun k hk => ?_
          have hk_lt : (k : ℝ) + 1 ≤ (m : ℝ) := by
            exact_mod_cast (show k + 1 ≤ m by have := Finset.mem_range.mp hk; omega)
          have hdiv : ((k : ℝ) * ((k : ℝ) + 1)) / (m : ℝ) ^ 2 ≤ 1 :=
            (div_le_one (pow_pos hm_pos 2)).mpr (by nlinarith)
          linarith
        have hbig : (∏ k ∈ Finset.range (j + 1), (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (m : ℝ) ^ 2))
            * binomPmf N m (m + (j + 1))
            * (((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ) * (((N - (m - (j + 1)) : ℕ) : ℝ) * (m : ℝ)))
          ≤ Real.exp (((j + 1 : ℕ) : ℝ) / (m : ℝ)) * binomPmf N m (m - (j + 1))
            * (((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ) * (((N - (m - (j + 1)) : ℕ) : ℝ) * (m : ℝ))) := by
          rw [Finset.prod_range_succ]
          have hL1 : binomPmf N m (m + (j + 1)) * (((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ))
              = binomPmf N m (m + j) * (((N - (m + j) : ℕ) : ℝ) * (m : ℝ)) := by
            have : m + (j + 1) = m + j + 1 := by omega
            rw [this]; linarith
          have hR1 : binomPmf N m (m - (j + 1)) * (((N - (m - (j + 1)) : ℕ) : ℝ) * (m : ℝ))
              = binomPmf N m (m - j) * (((m - j : ℕ) : ℝ) * ((N - m : ℕ) : ℝ)) := by linarith
          have hexp_split : Real.exp (((j + 1 : ℕ) : ℝ) / (m : ℝ))
              = Real.exp (1 / (m : ℝ)) * Real.exp ((j : ℝ) / (m : ℝ)) := by
            rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]; congr 1; ring
          have hbm_nn : 0 ≤ binomPmf N m (m - j) := binomPmf_nonneg (le_of_lt hmN)
          calc
            (∏ k ∈ Finset.range j, (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (m : ℝ) ^ 2))
                * (1 - ((j : ℝ) * ((j : ℝ) + 1)) / (m : ℝ) ^ 2) * binomPmf N m (m + (j + 1))
                * (((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ) * (((N - (m - (j + 1)) : ℕ) : ℝ) * (m : ℝ)))
              = ((∏ k ∈ Finset.range j, (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (m : ℝ) ^ 2)) * binomPmf N m (m + j))
                * ((1 - ((j : ℝ) * ((j : ℝ) + 1)) / (m : ℝ) ^ 2) * (m : ℝ) ^ 2)
                * (((N - (m + j) : ℕ) : ℝ) * ((N - (m - (j + 1)) : ℕ) : ℝ)) := by
                linear_combination
                  (∏ k ∈ Finset.range j, (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (m : ℝ) ^ 2))
                    * (1 - ((j : ℝ) * ((j : ℝ) + 1)) / (m : ℝ) ^ 2)
                    * (((N - (m - (j + 1)) : ℕ) : ℝ) * (m : ℝ)) * hL1
            _ ≤ (Real.exp ((j : ℝ) / (m : ℝ)) * binomPmf N m (m - j))
                * (((m - j : ℕ) : ℝ) * ((m + j + 1 : ℕ) : ℝ))
                * (Real.exp (1 / (m : ℝ)) * ((N - m : ℕ) : ℝ) ^ 2) := by
                have ha1 := mul_le_mul hprev hnum_ge (mul_nonneg hterm_nn (sq_nonneg _))
                  (mul_nonneg (Real.exp_pos _).le hbm_nn)
                have hden_nn : 0 ≤ ((N - (m + j) : ℕ) : ℝ) * ((N - (m - (j + 1)) : ℕ) : ℝ) := by positivity
                exact mul_le_mul ha1 hden_le hden_nn
                  (mul_nonneg (mul_nonneg (Real.exp_pos _).le hbm_nn) (by positivity))
            _ = Real.exp (((j + 1 : ℕ) : ℝ) / (m : ℝ)) * binomPmf N m (m - (j + 1))
                * (((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ) * (((N - (m - (j + 1)) : ℕ) : ℝ) * (m : ℝ))) := by
                rw [hexp_split]
                linear_combination -Real.exp (1 / (m : ℝ)) * Real.exp ((j : ℝ) / (m : ℝ))
                  * (((m + j + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ)) * hR1
        exact le_of_mul_le_mul_right hbig hstep_pos
    have hcomp_j : ∀ j ≤ J, binomPmf N m (m + j) ≤ 24 * binomPmf N m (m - j) := by
      intro j hj
      have hjR : (j : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := le_trans (by exact_mod_cast hj) hJ_le_R
      have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      have h1 : (j : ℝ) ^ 3 / (3 * (m : ℝ) ^ 2) ≤ 2 / 3 := by
        rw [div_le_iff₀ (by positivity)]
        have hj3 : (j : ℝ) ^ 3 ≤ 8 * (m : ℝ) * Real.sqrt (m : ℝ) := by
          calc (j : ℝ) ^ 3 ≤ (2 * Real.sqrt (m : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg j) hjR 3
            _ = 8 * (Real.sqrt (m : ℝ) ^ 2) * Real.sqrt (m : ℝ) := by ring
            _ = 8 * (m : ℝ) * Real.sqrt (m : ℝ) := by rw [hsq]
        have hm_ge : 4 * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by nlinarith
        nlinarith
      have h2 : (j : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have hj2 : (j : ℝ) ^ 2 ≤ 4 * (m : ℝ) := by
          calc (j : ℝ) ^ 2 ≤ (2 * Real.sqrt (m : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg j) hjR 2
            _ = 4 * Real.sqrt (m : ℝ) ^ 2 := by ring
            _ = 4 * (m : ℝ) := by rw [hsq]
        have hm16R : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
        nlinarith
      have hexp_le2 : Real.exp ((j : ℝ) / (m : ℝ)) ≤ 2 := by
        have hjm : (j : ℝ) / (m : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hm_pos]
          nlinarith
        calc Real.exp ((j : ℝ) / (m : ℝ)) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hjm
          _ ≤ 2 := by
            have hsq2 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
              rw [← Real.exp_natCast_mul]; norm_num
              linarith [Real.exp_one_lt_d9]
            nlinarith [Real.exp_pos (1 / 2)]
      have hst := hstep_ratio j hj
      have hnnR : 0 ≤ binomPmf N m (m + j) := binomPmf_nonneg (le_of_lt hmN)
      have hnnL : 0 ≤ binomPmf N m (m - j) := binomPmf_nonneg (le_of_lt hmN)
      nlinarith
    have hcheb : ∑ k ∈ Finset.Icc (m + J + 1) N, binomPmf N m k ≤ 1 / 4 := by
      set p : ℝ := (m : ℝ) / (N : ℝ)
      have hvar := powersetExp_card_var (Finset.univ : Finset (Fin N)) p
      rw [Finset.card_univ, Fintype.card_fin] at hvar
      have hmean : p * (N : ℝ) = (m : ℝ) := div_mul_cancel₀ _ hN_pos.ne'
      rw [hmean] at hvar
      have hvar_eq : powersetExp (Finset.univ : Finset (Fin N)) p (fun T => ((T.card : ℝ) - (m : ℝ)) ^ 2)
          = ∑ k ∈ Finset.range (N + 1), binomPmf N m k * ((k : ℝ) - (m : ℝ)) ^ 2 := by
        unfold powersetExp
        have hpart : (Finset.univ : Finset (Fin N)).powerset
            = (Finset.range (N + 1)).biUnion (fun k => (Finset.univ : Finset (Fin N)).powersetCard k) := by
          ext T; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
          constructor
          · intro hT; exact ⟨T.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ T), hT, rfl⟩
          · rintro ⟨_, _, hT, _⟩; exact hT
        rw [hpart, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hterm : ∀ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
              bernoulliWeight (Finset.univ : Finset (Fin N)) p T * ((T.card : ℝ) - (m : ℝ)) ^ 2
                = p ^ k * (1 - p) ^ (N - k) * ((k : ℝ) - (m : ℝ)) ^ 2 := by
            intro T hT
            have hTc : T.card = k := (Finset.mem_powersetCard.mp hT).2
            simp [bernoulliWeight, hTc]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin]
          unfold binomPmf; dsimp only [p]; ring
        · intro k₁ _ k₂ _ hne
          change Disjoint ((Finset.univ : Finset (Fin N)).powersetCard k₁)
            ((Finset.univ : Finset (Fin N)).powersetCard k₂)
          rw [Finset.disjoint_left]
          intro T h1 h2
          exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      have htail_mul : 4 * (m : ℝ) * ∑ k ∈ Finset.Icc (m + J + 1) N, binomPmf N m k
          ≤ ∑ k ∈ Finset.range (N + 1), binomPmf N m k * ((k : ℝ) - (m : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        calc
          ∑ k ∈ Finset.Icc (m + J + 1) N, 4 * (m : ℝ) * binomPmf N m k
            ≤ ∑ k ∈ Finset.Icc (m + J + 1) N, binomPmf N m k * ((k : ℝ) - (m : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkm : m + J + 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hlt : 2 * Real.sqrt (m : ℝ) < (J : ℝ) + 1 := Nat.lt_floor_add_one _
              have hdiff : 2 * Real.sqrt (m : ℝ) ≤ (k : ℝ) - (m : ℝ) := by
                have hk' : (m : ℝ) + (J : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkm
                linarith
              have hsq : 4 * (m : ℝ) ≤ ((k : ℝ) - (m : ℝ)) ^ 2 := by
                have := pow_le_pow_left₀ (by positivity) hdiff 2
                rw [mul_pow, Real.sq_sqrt hm_pos.le] at this
                linarith
              nlinarith [binomPmf_nonneg (N := N) (m := m) (k := k) (le_of_lt hmN)]
          _ ≤ ∑ k ∈ Finset.range (N + 1), binomPmf N m k * ((k : ℝ) - (m : ℝ)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
                (fun k _ _ => mul_nonneg (binomPmf_nonneg (le_of_lt hmN)) (sq_nonneg _))
      have hvar_le_m : ∑ k ∈ Finset.range (N + 1), binomPmf N m k * ((k : ℝ) - (m : ℝ)) ^ 2 ≤ (m : ℝ) := by
        rw [← hvar_eq, hvar]
        have hp_nn : 0 ≤ p := by positivity
        have hEq : p * (1 - p) * (N : ℝ) = (m : ℝ) * (1 - p) := by
          calc p * (1 - p) * (N : ℝ) = (p * (N : ℝ)) * (1 - p) := by ring
            _ = (m : ℝ) * (1 - p) := by rw [hmean]
        rw [hEq]; nlinarith
      nlinarith
    have hge_half := binom_ge_mean_ge_half hm1 h2m
    have hsplit_right : ∑ k ∈ Finset.Icc m N, binomPmf N m k
        = (∑ k ∈ Finset.Icc m (m + J), binomPmf N m k)
          + (∑ k ∈ Finset.Icc (m + J + 1) N, binomPmf N m k) := by
      by_cases hJ_le : m + J ≤ N
      · rw [← Finset.sum_union]
        · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        · rw [Finset.disjoint_left]; intro k h1 h2
          rw [Finset.mem_Icc] at h1 h2; omega
      · have hempty : Finset.Icc (m + J + 1) N = ∅ := by
          ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty, add_zero]
        have hzero : ∀ k ∈ Finset.Icc m (m + J), k ∉ Finset.Icc m N → binomPmf N m k = 0 := by
          intro k hk hnot
          rw [Finset.mem_Icc] at hk hnot
          have hkgt : N < k := by omega
          unfold binomPmf
          rw [Nat.choose_eq_zero_of_lt hkgt]; simp
        exact Finset.sum_subset (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega) hzero
    have hmid_ge : (1 / 4 : ℝ) ≤ ∑ k ∈ Finset.Icc m (m + J), binomPmf N m k := by linarith
    have hmid_le : ∑ k ∈ Finset.Icc m (m + J), binomPmf N m k
        ≤ 24 * ∑ k ∈ Finset.Icc 0 m, binomPmf N m k := by
      calc
        ∑ k ∈ Finset.Icc m (m + J), binomPmf N m k
          = ∑ j ∈ Finset.range (J + 1), binomPmf N m (m + j) := by
            refine Finset.sum_bij (fun k _ => k - m) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
            · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨m + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
        _ ≤ ∑ j ∈ Finset.range (J + 1), 24 * binomPmf N m (m - j) :=
            Finset.sum_le_sum fun j hj => hcomp_j j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        _ = 24 * ∑ j ∈ Finset.range (J + 1), binomPmf N m (m - j) := by rw [← Finset.mul_sum]
        _ = 24 * ∑ k ∈ Finset.Icc (m - J) m, binomPmf N m k := by
            congr 1
            refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
            · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
            · intro k hk; rw [Finset.mem_Icc] at hk
              exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
        _ ≤ 24 * ∑ k ∈ Finset.Icc 0 m, binomPmf N m k :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega)
                (fun k _ _ => binomPmf_nonneg (le_of_lt hmN)))
              (by norm_num)
    have hexp32 : Real.exp (-32) ≤ 1 / 96 := by
      have h1 : (96 : ℝ) ≤ Real.exp 32 := by
        have h2 : (2 : ℝ) ^ 32 ≤ Real.exp 32 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
            (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1) 32
          simpa [← Real.exp_natCast_mul] using this
        linarith [show (96 : ℝ) ≤ (2 : ℝ) ^ 32 by norm_num]
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h1
    linarith

/-- **Monotone `G(n, p)` → `G(n, m)` Transfer for Decreasing Events.** -/
theorem gnmProb_transfer_of_decreasing {n m : ℕ} (hm1 : 1 ≤ m) (h2m : 2 * m ≤ n.choose 2)
    (E : SimpleGraph (Fin n) → Prop)
    (hE : ∀ G₁ G₂ : SimpleGraph (Fin n), G₁ ≤ G₂ → E G₂ → E G₁) :
    let p : ℝ := (m : ℝ) / (n.choose 2 : ℝ)
    gnmProb n m E ≤ Real.exp 32 * gnpProb n p E ∧
    1 - gnmProb n m E ≤ 2 * (1 - gnpProb n p E) := by
  set N := n.choose 2
  set p : ℝ := (m : ℝ) / (N : ℝ)
  have hmN : m ≤ N := by omega
  have hdecomp := gnpProb_eq_sum_gnmProb n p E
  have hpmf : ∀ k : ℕ, gnpProb n p (fun G => G.edgeFinset.card = k) = binomPmf N m k := by
    intro k; rw [gnpProb_edgeCard_eq]; rfl
  simp_rw [hpmf] at hdecomp
  constructor
  · have hlow : (∑ k ∈ Finset.Icc 0 m, binomPmf N m k) * gnmProb n m E ≤ gnpProb n p E := by
      rw [hdecomp, Finset.sum_mul]
      calc
        ∑ k ∈ Finset.Icc 0 m, binomPmf N m k * gnmProb n m E
          ≤ ∑ k ∈ Finset.Icc 0 m, binomPmf N m k * gnmProb n k E :=
            Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left
                (gnmProb_antitone_m (Finset.mem_Icc.mp hk).2 hmN E hE)
                (binomPmf_nonneg hmN)
        _ ≤ ∑ k ∈ Finset.range (N + 1), binomPmf N m k * gnmProb n k E :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
              (fun k _ _ => mul_nonneg (binomPmf_nonneg hmN) (gnmProb_nonneg n k E))
    have hc := binom_le_mean_ge_const hm1 h2m
    have hmul : Real.exp (-32) * gnmProb n m E ≤ gnpProb n p E :=
      le_trans (mul_le_mul_of_nonneg_right hc (gnmProb_nonneg n m E)) hlow
    calc
      gnmProb n m E = Real.exp 32 * (Real.exp (-32) * gnmProb n m E) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp 32 * gnpProb n p E := mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
  · have hsum_one : ∑ k ∈ Finset.range (N + 1), binomPmf N m k = 1 := by
      have hb := add_pow p (1 - p) N
      rw [add_sub_cancel, one_pow] at hb
      rw [hb]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold binomPmf; dsimp only [p]; ring
    have h1m : 1 - gnpProb n p E
        = ∑ k ∈ Finset.range (N + 1), binomPmf N m k * (1 - gnmProb n k E) := by
      rw [hdecomp]
      conv_lhs => rw [← hsum_one]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hlow : (∑ k ∈ Finset.Icc m N, binomPmf N m k) * (1 - gnmProb n m E) ≤ 1 - gnpProb n p E := by
      rw [h1m, Finset.sum_mul]
      calc
        ∑ k ∈ Finset.Icc m N, binomPmf N m k * (1 - gnmProb n m E)
          ≤ ∑ k ∈ Finset.Icc m N, binomPmf N m k * (1 - gnmProb n k E) :=
            Finset.sum_le_sum fun k hk => by
              have hanti := gnmProb_antitone_m (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 E hE
              exact mul_le_mul_of_nonneg_left (by linarith) (binomPmf_nonneg hmN)
        _ ≤ ∑ k ∈ Finset.range (N + 1), binomPmf N m k * (1 - gnmProb n k E) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
              (fun k hk _ => mul_nonneg (binomPmf_nonneg hmN)
                (by linarith [gnmProb_le_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) E]))
    have hge := binom_ge_mean_ge_half hm1 h2m
    have hnn : 0 ≤ 1 - gnmProb n m E := by linarith [gnmProb_le_one hmN E]
    nlinarith

end ChiGnpE2E
