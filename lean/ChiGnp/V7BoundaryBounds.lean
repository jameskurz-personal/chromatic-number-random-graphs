module

public import ChiGnp.PhaseDiagramAllP
public import ChiGnp.V62AllPBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic and combinatorial bounds for v7.0 (jammed CLT, collapse windows, and phase boundaries)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Formalizes deterministic algebraic, analytic, and combinatorial core bounds for Sections 30--33:
1. Lambert-W fixed point `w = exp (-d * w)`, uniqueness threshold `d <= exp 1 <-> d * w <= 1`,
   exact tree-martingale variance `v(d) = w - d * w^2 / 2`, strict excess `v(d) > w^2` on
   `(0, exp 1]`, failure of extrapolation `v(d) < 0` for `d > 2 * exp 2`, exact two-cycle
   construction for every `d > exp 1`, and the coupled-recursion integral identity.
2. Jammed and saturated ceiling lower bounds, score slope positivity `P_* > 0`, jammed-to-packed
   scale jump `1 / (1 - A)`, and global overlap rate negativity off `{0, t_-, 1}`.
3. Diverging-D bipartite component repair gain `u - v - l >= u / 3`, reveal-order Jensen loss
   `log (1 + p * v) - p * log (1 + v) <= p * v^2 / 2`, and the Lipschitz-ratio log inequality.
-/

@[expose] public section

namespace ChiGnp.V7BoundaryBounds

open Real Set MeasureTheory ChiGnp.PhaseDiagramAllP ChiGnp.V62AllPBounds

/-! ## 1. Lambert-W fixed point, variance law, and uniqueness threshold `d = e` -/

/-- The Lambert-W tree-martingale variance formula `v(d, w) = w - d * w^2 / 2`. -/
noncomputable def lambertVar (d w : ℝ) : ℝ := w - d * w ^ 2 / 2

/-- Helper: from `w = exp (-d * w)` we have `w * exp (d * w) = 1`. -/
private lemma mul_exp_eq_one_of_lambert {d w : ℝ} (hw : w = exp (-d * w)) :
    w * exp (d * w) = 1 := by
  calc w * exp (d * w) = exp (-d * w) * exp (d * w) := by rw [← hw]
    _ = exp (-d * w + d * w) := by rw [← exp_add]
    _ = 1 := by rw [neg_mul, neg_add_cancel, exp_zero]

/-- Helper: from `w = exp (-d * w)` we have `log w = -d * w`. -/
private lemma log_eq_of_lambert {d w : ℝ} (hw : w = exp (-d * w)) :
    log w = -d * w := by
  conv_lhs => rw [hw]
  rw [log_exp]

/-- For every `d ≥ 0`, there is a unique `w ∈ (0, 1]` satisfying `w = exp (-d * w)`. -/
theorem lambertFixed_existsUnique {d : ℝ} (hd : 0 ≤ d) :
    ∃! w : ℝ, w ∈ Ioc (0 : ℝ) 1 ∧ w = exp (-d * w) := by
  let f : ℝ → ℝ := fun w => w - exp (-d * w)
  have hf_cont : Continuous f := by fun_prop
  have hf_mono : StrictMono f := by
    intro x y hxy
    dsimp [f]
    have hexp : exp (-d * y) ≤ exp (-d * x) := exp_le_exp.mpr (by nlinarith)
    linarith
  have hf0 : f 0 ≤ 0 := by simp [f]
  have hf1 : 0 ≤ f 1 := by
    dsimp [f]
    have : exp (-d * 1) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  have hmem : (0 : ℝ) ∈ Icc (f 0) (f 1) := ⟨hf0, hf1⟩
  obtain ⟨w, hw_icc, hfw⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn hmem
  have hw_eq : w = exp (-d * w) := sub_eq_zero.mp hfw
  have hw_pos : 0 < w := by rw [hw_eq]; exact exp_pos _
  refine ⟨w, ⟨⟨hw_pos, hw_icc.2⟩, hw_eq⟩, ?_⟩
  intro w' ⟨_, hw'⟩
  exact hf_mono.injective (by dsimp [f]; linarith)

theorem lambertFixed_at_zero {w : ℝ} (hw : w = exp (-(0 : ℝ) * w)) : w = 1 := by
  simpa using hw

theorem lambertFixed_at_e {w : ℝ} (hw : w = exp (-(exp 1) * w)) : w = exp (-1) := by
  have huniq := lambertFixed_existsUnique (le_of_lt (exp_pos 1))
  have hw_pos : 0 < w := by rw [hw]; exact exp_pos _
  have hw_mem : w ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨hw_pos, ?_⟩
    conv_lhs => rw [hw]
    exact exp_le_one_iff.mpr (by nlinarith [exp_pos 1])
  have he_eq : exp (-1) = exp (-(exp 1) * exp (-1)) := by
    have hmul : exp 1 * exp (-1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [neg_mul, hmul]
  have he_mem : exp (-1) ∈ Ioc (0 : ℝ) 1 :=
    ⟨exp_pos (-1), exp_le_one_iff.mpr (by norm_num)⟩
  exact huniq.unique ⟨hw_mem, hw⟩ ⟨he_mem, he_eq⟩

/-- Auxiliary: `t * exp (-t) ≤ exp (-1)` for all `t : ℝ`. -/
theorem mul_exp_neg_le_exp_neg_one (t : ℝ) : t * exp (-t) ≤ exp (-1) := by
  have h : t - 1 ≤ exp (t - 1) - 1 := by linarith [add_one_le_exp (t - 1)]
  have h1 : t ≤ exp (t - 1) := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (exp_pos (-t)))
  have h3 : exp (t - 1) * exp (-t) = exp (-1) := by
    rw [← exp_add]; congr 1; ring
  linarith

/-- For `d > 0` and `w = exp (-d * w)`, the uniqueness regime `d ≤ e` is equivalent to `d * w ≤ 1`. -/
theorem lambertFixed_mul_le_one_iff {d w : ℝ} (hd : 0 < d) (hw : w = exp (-d * w)) :
    d * w ≤ 1 ↔ d ≤ exp 1 := by
  have hd_eq : d = (d * w) * exp (d * w) := by
    have hexp := mul_exp_eq_one_of_lambert hw
    calc d = d * (w * exp (d * w)) := by rw [hexp, mul_one]
      _ = (d * w) * exp (d * w) := by ring
  constructor
  · intro hdw
    rw [hd_eq]
    have h1 : exp (d * w) ≤ exp 1 := exp_le_exp.mpr hdw
    nlinarith [exp_pos (d * w)]
  · intro hde
    by_contra hlt
    push Not at hlt
    have h1 : exp 1 < exp (d * w) := exp_lt_exp.mpr hlt
    have h2 : exp 1 < (d * w) * exp (d * w) := by nlinarith [exp_pos 1]
    linarith

/-- Log form of the Lambert-W tree-martingale variance:
`w - d * w^2 / 2 = (log (1 / w) - (log (1 / w))^2 / 2) / d`. -/
theorem lambertVar_eq_log_form {d w : ℝ} (hd : 0 < d) (hw : w = exp (-d * w)) :
    lambertVar d w = (log (1 / w) - (log (1 / w)) ^ 2 / 2) / d := by
  have hlog : log (1 / w) = d * w := by
    rw [one_div, log_inv, log_eq_of_lambert hw]; ring
  rw [hlog, lambertVar]
  field_simp [hd.ne']

/-- Throughout the uniqueness window `0 < d ≤ e`, the tree-martingale variance `v(d) = w - d w^2 / 2`
strictly exceeds the count-only variance `w^2` and stays strictly below `w`. -/
theorem lambertVar_gt_sq {d w : ℝ} (hd : 0 < d) (hde : d ≤ exp 1) (hw : w = exp (-d * w)) :
    w ^ 2 < lambertVar d w ∧ lambertVar d w < w := by
  have hw_pos : 0 < w := by rw [hw]; exact exp_pos _
  have hdw_pos : 0 < d * w := mul_pos hd hw_pos
  have hdw_le : d * w ≤ 1 := (lambertFixed_mul_le_one_iff hd hw).mpr hde
  have hupper : lambertVar d w < w := by
    unfold lambertVar
    nlinarith [sq_pos_of_pos hw_pos]
  have hlower : w ^ 2 < lambertVar d w := by
    set t := d * w
    have ht_pos : 0 < t := hdw_pos
    have ht_le : t ≤ 1 := hdw_le
    have hexp_t : 1 + t + t ^ 2 / 2 < exp t := by
      have hsum := Real.sum_le_exp_of_nonneg (le_of_lt ht_pos) 4
      have h3 : 0 < t ^ 3 / (Nat.factorial 3 : ℝ) := by positivity
      have hsplit : ∑ i ∈ Finset.range 4, t ^ i / (i.factorial : ℝ) =
          (∑ i ∈ Finset.range 3, t ^ i / (i.factorial : ℝ)) + t ^ 3 / (Nat.factorial 3 : ℝ) := by
        rw [Finset.sum_range_succ]
      have h1 : ∑ i ∈ Finset.range 3, t ^ i / (i.factorial : ℝ) < exp t := by linarith
      simpa [Finset.sum_range_succ, Nat.factorial] using h1
    have hprod : 1 < (1 - t / 2) * exp t := by
      have hpoly : 1 < (1 - t / 2) * (1 + t + t ^ 2 / 2) := by
        have hdiff : (1 - t / 2) * (1 + t + t ^ 2 / 2) - 1 = t * (2 - t ^ 2) / 4 := by ring
        have hpos : 0 < t * (2 - t ^ 2) / 4 := by nlinarith
        linarith
      nlinarith
    have hwinv : exp (-t) < 1 - t / 2 := by
      have hmul : exp (-t) * exp t = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      have hexp_pos : 0 < exp t := exp_pos t
      nlinarith
    have hw_eq_exp : w = exp (-t) := by simpa [t, neg_mul] using hw
    have hw_lt : w < 1 - t / 2 := by linarith
    unfold lambertVar
    have htw : d * w ^ 2 = t * w := by dsimp [t]; ring
    rw [htw]
    nlinarith
  exact ⟨hlower, hupper⟩

/-- At the critical collision degree `d = e`, `w = e⁻¹` and `v(e) = e⁻¹ / 2 > e⁻² = w²`. -/
theorem lambertVar_at_e :
    lambertVar (exp 1) (exp (-1)) = exp (-1) / 2 ∧
    (exp (-1)) ^ 2 < lambertVar (exp 1) (exp (-1)) := by
  have hmul : exp 1 * exp (-1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hval : lambertVar (exp 1) (exp (-1)) = exp (-1) / 2 := by
    unfold lambertVar
    calc exp (-1) - exp 1 * exp (-1) ^ 2 / 2
        = exp (-1) - (exp 1 * exp (-1)) * exp (-1) / 2 := by ring
      _ = exp (-1) - 1 * exp (-1) / 2 := by rw [hmul]
      _ = exp (-1) / 2 := by ring
  refine ⟨hval, ?_⟩
  exact (lambertVar_gt_sq (exp_pos 1) le_rfl (by rw [neg_mul, hmul])).1

/-- Referee fix F2: the closed form `w - d w^2 / 2` must not be extrapolated above `e`;
in fact it becomes strictly negative for every `d > 2 * exp 2`. -/
theorem lambertVar_neg_above_two_exp_sq {d w : ℝ} (hd : 2 * exp 2 < d)
    (hw : w = exp (-d * w)) : lambertVar d w < 0 := by
  have hw_pos : 0 < w := by rw [hw]; exact exp_pos _
  have hdw_gt : 2 < d * w := by
    by_contra hle
    push Not at hle
    have hd_eq : d = (d * w) * exp (d * w) := by
      have hexp := mul_exp_eq_one_of_lambert hw
      calc d = d * (w * exp (d * w)) := by rw [hexp, mul_one]
        _ = (d * w) * exp (d * w) := by ring
    have hexp_le : exp (d * w) ≤ exp 2 := exp_le_exp.mpr hle
    nlinarith [exp_pos (d * w)]
  unfold lambertVar
  nlinarith

/-! ## 2. Exact two-cycle threshold above `d = e` -/

private lemma pos_from_zero {f g : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, 0 < x → 0 < g x)
    {z : ℝ} (hz : 0 < z) : 0 < f z := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g hz
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  rw [h0, sub_zero, sub_zero] at he
  have h := hg c hc.1
  rw [he, lt_div_iff₀ hz, zero_mul] at h
  exact h

/-- `sinh s > s` for `s > 0`. -/
theorem sinh_gt_self {s : ℝ} (hs : 0 < s) : s < sinh s := by
  have h : 0 < sinh s - s := by
    refine pos_from_zero (f := fun x => sinh x - x) (g := fun x => cosh x - 1)
      (by simp) ?_ ?_ hs
    · intro x
      exact (Real.hasDerivAt_sinh x).sub (hasDerivAt_id' x)
    · intro x hx
      have h1 : 1 < cosh x := by
        rw [cosh_eq]
        have hx1 : 1 < exp x := one_lt_exp_iff.mpr hx
        have hmul : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
        have hsq : 0 < (exp x - 1) ^ 2 := sq_pos_of_pos (by linarith)
        have hexp_pos : 0 < exp x := exp_pos x
        nlinarith
      linarith
  linarith

/-- The two-cycle threshold formula `log (s / sinh s) + s * cosh s / sinh s` is strictly greater
than `1` for every `s > 0`, so every nontrivial two-cycle occurs strictly above `d = e`. -/
theorem twoCycle_threshold_gt_one {s : ℝ} (hs : 0 < s) :
    1 < log (s / sinh s) + s * cosh s / sinh s := by
  let phi : ℝ → ℝ := fun x => log (x / sinh x) + x * cosh x / sinh x
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt phi (1 / x - x / (sinh x) ^ 2) x := by
    intro x hx
    have hsh : 0 < sinh x := sinh_pos_iff.mpr hx
    have ha : HasDerivAt log (1 / x) x := by
      simpa [one_div] using Real.hasDerivAt_log hx.ne'
    have hb : HasDerivAt (fun t => log (sinh t)) (cosh x / sinh x) x :=
      (Real.hasDerivAt_sinh x).log hsh.ne'
    have hc1 : HasDerivAt (fun t => t * cosh t) (1 * cosh x + x * sinh x) x :=
      (hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)
    have hc : HasDerivAt (fun t => t * cosh t / sinh t)
        (((1 * cosh x + x * sinh x) * sinh x - x * cosh x * cosh x) / (sinh x) ^ 2) x :=
      hc1.div (Real.hasDerivAt_sinh x) hsh.ne'
    have h1 := (ha.sub hb).add hc
    have heq : (fun t => log t - log (sinh t) + t * cosh t / sinh t) =ᶠ[nhds x] phi := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      have htsh : 0 < sinh t := sinh_pos_iff.mpr ht
      dsimp [phi]
      rw [log_div ht.ne' htsh.ne']
    have h2 := h1.congr_of_eventuallyEq heq.symm
    convert h2 using 1
    have hid : cosh x ^ 2 - sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    field_simp [hx.ne', hsh.ne']
    nlinarith
  have hmono : StrictMonoOn phi (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hderiv x hx).deriv]
      have hsh : x < sinh x := sinh_gt_self hx
      have hsh_pos : 0 < sinh x := sinh_pos_iff.mpr hx
      have hx_pos : 0 < x := hx
      rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hsh_pos) hx_pos]
      nlinarith
  have htend : Filter.Tendsto phi (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hratio : Filter.Tendsto (fun x => sinh x / x) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hd0 : HasDerivAt sinh (cosh 0) 0 := Real.hasDerivAt_sinh 0
      rw [cosh_zero, hasDerivAt_iff_tendsto_slope] at hd0
      have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx => ne_of_gt hx
      have h1 := hd0.mono_left (nhdsWithin_mono 0 hsub)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [slope, div_eq_inv_mul, sinh_zero]
    have hinv : Filter.Tendsto (fun x => x / sinh x) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have := hratio.inv₀ one_ne_zero
      refine (by simpa using this : Filter.Tendsto (fun x => (sinh x / x)⁻¹) _ (nhds 1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [inv_div]
    have hlog : Filter.Tendsto (fun x => log (x / sinh x)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hinv
      simpa [Function.comp_def, log_one] using hcomp
    have hcosh : Filter.Tendsto cosh (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hc0 : ContinuousAt cosh 0 := Real.continuous_cosh.continuousAt
      have h1 : Filter.Tendsto cosh (nhds 0) (nhds 1) := by simpa [cosh_zero] using hc0.tendsto
      exact h1.mono_left nhdsWithin_le_nhds
    have hprod : Filter.Tendsto (fun x => (x / sinh x) * cosh x) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      simpa using hinv.mul hcosh
    have hsum : Filter.Tendsto (fun x => log (x / sinh x) + (x / sinh x) * cosh x)
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      simpa using hlog.add hprod
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    dsimp [phi]; ring
  have hs2 : 0 < s / 2 := half_pos hs
  have hle : 1 ≤ phi (s / 2) := by
    apply le_of_tendsto htend
    filter_upwards [Ioo_mem_nhdsGT hs2] with x hx
    exact le_of_lt (hmono hx.1 hs2 hx.2)
  have hlt : phi (s / 2) < phi s := hmono hs2 hs (half_lt_self hs)
  linarith

/-- Explicit nontrivial two-cycle construction for every `s > 0` (covering every `d > e`). -/
theorem twoCycle_construct {s : ℝ} (hs : 0 < s) :
    let d := exp (log (s / sinh s) + s * cosh s / sinh s)
    let u := 2 * s / (d * (exp (2 * s) - 1))
    let v := u * exp (2 * s)
    exp 1 < d ∧ 0 < u ∧ u < v ∧ exp (-d * v) = u ∧ exp (-d * u) = v := by
  intro d u v
  have hsh_pos : 0 < sinh s := sinh_pos_iff.mpr hs
  have hd_gt : exp 1 < d := exp_lt_exp.mpr (twoCycle_threshold_gt_one hs)
  have hd_pos : 0 < d := (exp_pos 1).trans hd_gt
  have hexp2s : 1 < exp (2 * s) := one_lt_exp_iff.mpr (by linarith)
  have hden : 0 < exp (2 * s) - 1 := by linarith
  have hu_pos : 0 < u := div_pos (by linarith) (mul_pos hd_pos hden)
  have huv : u < v := by dsimp [v]; nlinarith
  have hdu : d * u = 2 * s / (exp (2 * s) - 1) := by
    dsimp [u]; field_simp [hd_pos.ne', hden.ne']
  have hdv : d * v = 2 * s * exp (2 * s) / (exp (2 * s) - 1) := by
    dsimp [v]; rw [← mul_assoc, hdu]; ring
  have hsum : d * u + d * v = 2 * s * cosh s / sinh s := by
    rw [hdu, hdv, cosh_eq, sinh_eq]
    have hmul : exp s * exp (-s) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have hsq : exp (2 * s) = exp s * exp s := by rw [← exp_add]; congr 1; ring
    have hsh2 : exp s - exp (-s) ≠ 0 := by
      have : exp (-s) < exp s := exp_lt_exp.mpr (by linarith)
      linarith
    field_simp [hden.ne', hsh2]
    rw [hsq]
    have hkey : (1 + exp s * exp s) * (exp s - exp (-s)) =
        (exp s * exp s - 1) * (exp s + exp (-s)) := by
      have h1 : exp s * exp s * exp (-s) = exp s := by
        calc exp s * exp s * exp (-s) = exp s * (exp s * exp (-s)) := by ring
          _ = exp s * 1 := by rw [hmul]
          _ = exp s := by ring
      linarith
    nlinarith [hkey]
  have hdiff : d * v - d * u = 2 * s := by
    rw [hdv, hdu]
    field_simp [hden.ne']
  have hdv_val : d * v = s * cosh s / sinh s + s := by
    have h2 : 2 * (d * v) = 2 * (s * cosh s / sinh s + s) := by
      have : 2 * s * cosh s / sinh s = 2 * (s * cosh s / sinh s) := by ring
      linarith
    linarith
  have hduv_prod : d = (s / sinh s) * exp (s * cosh s / sinh s) := by
    dsimp [d]
    rw [exp_add, exp_log (div_pos hs hsh_pos)]
  have hexp_dv : exp (-d * v) = u := by
    have h1 : exp (-d * v) = exp (-(s * cosh s / sinh s)) * exp (-s) := by
      rw [neg_mul, hdv_val, ← exp_add]; congr 1; ring
    have h2 : exp (s * cosh s / sinh s) * exp (-(s * cosh s / sinh s)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    have h3 : (exp (2 * s) - 1) * exp (-s) = 2 * sinh s := by
      rw [sinh_eq]
      have hsq : exp (2 * s) * exp (-s) = exp s := by rw [← exp_add]; congr 1; ring
      linarith
    have hd_mul : d * exp (-d * v) = 2 * s / (exp (2 * s) - 1) := by
      rw [h1, hduv_prod]
      have hrearr : s / sinh s * exp (s * cosh s / sinh s) *
          (exp (-(s * cosh s / sinh s)) * exp (-s)) = s / sinh s * exp (-s) := by
        calc s / sinh s * exp (s * cosh s / sinh s) * (exp (-(s * cosh s / sinh s)) * exp (-s))
            = s / sinh s * (exp (s * cosh s / sinh s) * exp (-(s * cosh s / sinh s))) * exp (-s) := by ring
          _ = s / sinh s * 1 * exp (-s) := by rw [h2]
          _ = s / sinh s * exp (-s) := by ring
      rw [hrearr]
      have h3' : exp (-s) = 2 * sinh s / (exp (2 * s) - 1) := by
        rw [eq_div_iff hden.ne']
        linarith [h3]
      rw [h3']
      field_simp [hsh_pos.ne', hden.ne']
    have hdu2 : d * exp (-d * v) = d * u := by rw [hd_mul, hdu]
    exact mul_left_cancel₀ hd_pos.ne' hdu2
  have hexp_du : exp (-d * u) = v := by
    have h1 : -d * u = -d * v + 2 * s := by linarith [hdiff]
    rw [h1, exp_add, hexp_dv]
  exact ⟨hd_gt, hu_pos, huv, hexp_dv, hexp_du⟩

/-! ## 3. Coupled fixed point and exact variance integral -/

/-- Exact antiderivative of the inverse coupled time `t(z) = log (z / w^2) / (d * z)`:
`d/dz [(log (z / w^2))^2 / (2 * d)] = log (z / w^2) / (d * z)`. -/
theorem hasDerivAt_invCoupledAntideriv {d w z : ℝ} (hd : 0 < d) (hw : 0 < w) (hz : 0 < z) :
    HasDerivAt (fun x => (log (x / w ^ 2)) ^ 2 / (2 * d))
      (log (z / w ^ 2) / (d * z)) z := by
  have hw2 : 0 < w ^ 2 := sq_pos_of_pos hw
  have h1 : HasDerivAt (fun x => x / w ^ 2) (1 / w ^ 2) z := by
    simpa [one_div] using (hasDerivAt_id' z).div_const (w ^ 2)
  have h2 : HasDerivAt (fun x => log (x / w ^ 2)) (1 / z) z := by
    have hraw := h1.log (div_pos hz hw2).ne'
    convert hraw using 1
    field_simp [hz.ne', hw2.ne']
  have h3 : HasDerivAt (fun x => (log (x / w ^ 2)) ^ 2) (2 * log (z / w ^ 2) * (1 / z)) z := by
    have hpow := h2.pow 2
    convert hpow using 1
    ring
  convert h3.div_const (2 * d) using 1
  field_simp [hd.ne', hz.ne']

/-- Exact integral of the inverse coupled time `t(z) = log (z / w^2) / (d * z)` over `[w^2, w]`:
`∫_{w^2}^w t(z) dz = d * w^2 / 2`, yielding `w - ∫_{w^2}^w t(z) dz = w - d * w^2 / 2 = v(d)`. -/
theorem integral_invCoupled_eq {d w : ℝ} (hd : 0 < d) (hw : w = exp (-d * w)) :
    (∫ z in w ^ 2..w, log (z / w ^ 2) / (d * z)) = d * w ^ 2 / 2 ∧
    w - (∫ z in w ^ 2..w, log (z / w ^ 2) / (d * z)) = lambertVar d w := by
  have hw_pos : 0 < w := by rw [hw]; exact exp_pos _
  have hw_le : w ≤ 1 := by
    conv_lhs => rw [hw]
    exact exp_le_one_iff.mpr (by nlinarith)
  have hw2_le : w ^ 2 ≤ w := by nlinarith
  have hw2_pos : 0 < w ^ 2 := sq_pos_of_pos hw_pos
  have hint : ∫ z in w ^ 2..w, log (z / w ^ 2) / (d * z) =
      (log (w / w ^ 2)) ^ 2 / (2 * d) - (log (w ^ 2 / w ^ 2)) ^ 2 / (2 * d) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => (log (x / w ^ 2)) ^ 2 / (2 * d))
      (f' := fun x => log (x / w ^ 2) / (d * x)) ?_ ?_
    · intro x hx
      rw [Set.uIcc_of_le hw2_le] at hx
      exact hasDerivAt_invCoupledAntideriv hd hw_pos (lt_of_lt_of_le hw2_pos hx.1)
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hw2_le]
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hw2_pos hx.1
      have hcont : ContinuousAt (fun y => log (y / w ^ 2) / (d * y)) x := by
        have hdiv_cont : ContinuousAt (fun y => y / w ^ 2) x := continuousAt_id.div_const (w ^ 2)
        have hlog_cont : ContinuousAt (fun y => log (y / w ^ 2)) x :=
          ContinuousAt.log hdiv_cont (div_pos hx_pos hw2_pos).ne'
        exact hlog_cont.div (continuousAt_const.mul continuousAt_id) (mul_pos hd hx_pos).ne'
      exact hcont.continuousWithinAt
  have hlog1 : log (w ^ 2 / w ^ 2) = 0 := by rw [div_self hw2_pos.ne', log_one]
  have hlog2 : log (w / w ^ 2) = d * w := by
    have hdiv : w / w ^ 2 = w⁻¹ := by field_simp [hw_pos.ne']
    rw [hdiv, log_inv, log_eq_of_lambert hw]; ring
  rw [hlog1, hlog2] at hint
  have hval : (∫ z in w ^ 2..w, log (z / w ^ 2) / (d * z)) = d * w ^ 2 / 2 := by
    rw [hint]
    field_simp [hd.ne']
    ring
  exact ⟨hval, by rw [hval]; rfl⟩

/-! ## 4. Jammed/saturated ceiling bounds, boundary score slope, and scale jump -/

/-- Exact jammed ceiling lower bound: if a proper `k`-colouring uses `i_a` classes of size `d + 2`,
`i_b` classes of size `d + 1`, and remaining classes of size at most `d`, with `2 i_a + i_b ≤ w*`,
then `n ≤ w* + d * k` (hence `k ≥ ⌈(n - w*) / d⌉`). -/
theorem jammed_ceiling_lower_bound {n d i_a i_b k wstar : ℕ}
    (hsum : i_a + i_b ≤ k) (hw : 2 * i_a + i_b ≤ wstar)
    (hcov : n ≤ (d + 2) * i_a + (d + 1) * i_b + d * (k - i_a - i_b)) :
    n ≤ wstar + d * k := by
  have hdecomp : (d + 2) * i_a + (d + 1) * i_b + d * (k - i_a - i_b) =
      (2 * i_a + i_b) + d * k := by
    have : d * i_a + d * i_b + d * (k - i_a - i_b) = d * k := by
      rw [← mul_add, ← mul_add]
      congr 1
      omega
    linarith
  linarith

/-- Exact saturated ceiling lower bound: if a proper `k`-colouring uses `i_a ≤ ν_a` classes of
size `b + 1` and remaining classes of size at most `b`, then `n ≤ ν_a + b * k`. -/
theorem saturated_ceiling_lower_bound {n b i_a k nu_a : ℕ}
    (hsum : i_a ≤ k) (hnu : i_a ≤ nu_a)
    (hcov : n ≤ (b + 1) * i_a + b * (k - i_a)) :
    n ≤ nu_a + b * k := by
  have hdecomp : (b + 1) * i_a + b * (k - i_a) = i_a + b * k := by
    have : b * i_a + b * (k - i_a) = b * k := by
      rw [← mul_add]
      congr 1
      omega
    linarith
  linarith

/-- In the jammed boundary strip at `x_-` (`0 < A < 1`, `K(A, t) = t`), the score slope
`P_* = A * t / ((1 - t) * (1 - A)) - 1` is strictly positive. -/
theorem jammed_score_slope_pos {A t : ℝ} (hA0 : 0 < A) (hA1 : A < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hK : priceK A t = t) :
    0 < A * t / ((1 - t) * (1 - A)) - 1 := by
  have h1mt : 0 < 1 - t := by linarith
  have h1mA : 0 < 1 - A := by linarith
  have hlog_lt : -log (1 - t) < t / (1 - t) := by
    have hinv : 1 < (1 - t)⁻¹ := (one_lt_inv₀ h1mt).mpr (by linarith)
    have hstrict := Real.log_lt_sub_one_of_pos (inv_pos.mpr h1mt) hinv.ne'
    rw [log_inv] at hstrict
    have heq : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [h1mt.ne']; ring
    linarith
  have hKeq : -A * log (1 - t) = t := by simpa [priceK] using hK
  have hAt : t < A * t / (1 - t) := by
    have := mul_lt_mul_of_pos_left hlog_lt hA0
    have hmul : A * (t / (1 - t)) = A * t / (1 - t) := by ring
    linarith
  have h1mt_lt_A : 1 - t < A := by
    rw [lt_div_iff₀ h1mt] at hAt
    nlinarith
  rw [sub_pos, one_lt_div (mul_pos h1mt h1mA)]
  nlinarith

/-- Referee fix F9: the exact jammed-to-packed standard-deviation jump factor at `x_-` is
`1 / (1 - A) > 1`. -/
theorem jammed_packed_scale_jump {A d : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (hd : 0 < d) :
    (1 / d) / ((1 - A) / d) = 1 / (1 - A) ∧ 1 < 1 / (1 - A) := by
  have h1mA : 0 < 1 - A := by linarith
  refine ⟨by field_simp [hd.ne', h1mA.ne'], ?_⟩
  rw [one_lt_div h1mA]
  linarith

/-- Global overlap rate in the jammed boundary strip (Section 33):
`R(y) = (1 - y) * log (1 - y) + ((1 - t) * y - max 0 (y - t)) / A` vanishes at `0` and `t`,
and is strictly negative for all `y ∈ (0, t) ∪ (t, 1)`. -/
theorem jammed_global_rate_le_zero {A t y : ℝ} (hA0 : 0 < A) (hA1 : A < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hK : priceK A t = t)
    (hy0 : 0 < y) (hy1 : y < 1) (hyt : y ≠ t) :
    (1 - y) * log (1 - y) + ((1 - t) * y - max 0 (y - t)) / A < 0 := by
  have hKeq : -A * log (1 - t) = t := by simpa [priceK] using hK
  have hlog_t : log (1 - t) = -t / A := by field_simp [hA0.ne']; linarith
  have hRt : (1 - t) * log (1 - t) + (1 - t) * t / A = 0 := by rw [hlog_t]; ring
  have hconv := packI_strictConvexOn
  rcases lt_or_gt_of_ne hyt with hlt | hgt
  · have hmax : max (0 : ℝ) (y - t) = 0 := max_eq_left (by linarith)
    rw [hmax, sub_zero]
    set θ := y / t
    have hθ0 : 0 < θ := div_pos hy0 ht0
    have hθ1 : θ < 1 := (div_lt_one ht0).mpr hlt
    have hlin : θ * t = y := by dsimp [θ]; field_simp [ht0.ne']
    have hstrict := hconv.2 (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Ico 0 1)
      (⟨le_of_lt ht0, ht1⟩ : t ∈ Ico 0 1) ht0.ne (by linarith) hθ0 (by ring : (1 - θ) + θ = 1)
    simp only [smul_eq_mul, packI_zero, mul_zero, zero_add] at hstrict
    rw [hlin] at hstrict
    unfold packI at hstrict
    have hlog_strict : (1 - y) * log (1 - y) < θ * ((1 - t) * log (1 - t)) := by nlinarith
    have hterm : (1 - t) * y / A = θ * ((1 - t) * t / A) := by
      dsimp [θ]; field_simp [ht0.ne']
    rw [hterm]
    nlinarith
  · have hmax : max (0 : ℝ) (y - t) = y - t := max_eq_right (by linarith)
    rw [hmax]
    have h1my : 0 < 1 - y := by linarith
    have hlog_lt : log (1 - y) < -t / A := by
      rw [← hlog_t]
      exact Real.log_lt_log h1my (by linarith)
    have hsimp : ((1 - t) * y - (y - t)) / A = (1 - y) * (t / A) := by ring
    rw [hsimp]
    have hneg : log (1 - y) + t / A < 0 := by
      have : -t / A = -(t / A) := neg_div A t
      linarith
    have hmul : (1 - y) * (log (1 - y) + t / A) < 0 := mul_neg_of_pos_of_neg h1my hneg
    linarith

/-! ## 5. Component repair, Jensen loss, and Lipschitz-ratio log bounds -/

/-- Section 31 bipartite component repair gain: if `v ≤ u / 2`, `l ≤ k'`, and `u > 6 * k'`,
then replacing the component gains at least `u / 3` labels. -/
theorem component_repair_gain {u v l k' : ℝ}
    (hv : v ≤ u / 2) (hl : l ≤ k') (hu : 6 * k' < u) :
    u / 3 ≤ u - v - l := by
  linarith

/-- Clean elementary bound: `log (1 + v) ≥ v - v^2 / 2` for `v ≥ 0`. -/
theorem log_one_add_ge_sub_half_sq {v : ℝ} (hv : 0 ≤ v) :
    v - v ^ 2 / 2 ≤ log (1 + v) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp
  · let f : ℝ → ℝ := fun x => log (1 + x) - (x - x ^ 2 / 2)
    let g : ℝ → ℝ := fun x => 1 / (1 + x) - (1 - x)
    have hcont : ContinuousOn f (Icc 0 v) := by
      intro x hx
      have h1x : 0 < 1 + x := by linarith [hx.1]
      exact (((Real.continuousAt_log h1x.ne').comp (continuousAt_const.add continuousAt_id)).sub
        (continuousAt_id.sub ((continuousAt_id.pow 2).div_const 2))).continuousWithinAt
    have hderiv : ∀ x ∈ Ioo 0 v, HasDerivAt f (g x) x := by
      intro x hx
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have ha : HasDerivAt (fun t => log (1 + t)) (1 / (1 + x)) x := by
        simpa [one_div] using ((hasDerivAt_id' x).const_add 1).log h1x.ne'
      have hb : HasDerivAt (fun t => t - t ^ 2 / 2) (1 - x) x := by
        have hsq : HasDerivAt (fun t => t ^ 2 / 2) x x := by
          convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1; ring
        exact (hasDerivAt_id' x).sub hsq
      exact ha.sub hb
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g hv_pos hcont hderiv
    have hf0 : f 0 = 0 := by simp [f]
    have hgc : 0 < g c := by
      dsimp [g]
      have h1c : 0 < 1 + c := by linarith [hc.1]
      rw [sub_pos, lt_div_iff₀ h1c]
      nlinarith [sq_pos_of_pos hc.1]
    rw [hf0, sub_zero, sub_zero] at he
    have hfv : 0 < f v := by
      have : 0 < f v / v := by rw [← he]; exact hgc
      exact (div_pos_iff_of_pos_right hv_pos).mp this
    dsimp [f] at hfv
    linarith

/-- Section 31 reveal-order Jensen loss bound:
for `p ∈ [0, 1]` and `v ≥ 0`, `log (1 + p * v) - p * log (1 + v) ≤ p * v^2 / 2`. -/
theorem jensen_loss_log_bound {p v : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (hv : 0 ≤ v) :
    log (1 + p * v) - p * log (1 + v) ≤ p * v ^ 2 / 2 := by
  have h1 : log (1 + p * v) ≤ p * v := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + p * v by nlinarith)
    linarith
  have h2 : v - v ^ 2 / 2 ≤ log (1 + v) := log_one_add_ge_sub_half_sq hv
  nlinarith

/-- Section 33 Lipschitz-ratio log inequality:
for `x ≥ 0` and `y ≥ 0`, `|log (1 + x * y) - log (1 + x)| ≤ |y - 1| * log (1 + x)`. -/
theorem abs_log_one_add_mul_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |log (1 + x * y) - log (1 + x)| ≤ |y - 1| * log (1 + x) := by
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t => log (1 + x * t)) := by
    refine ⟨convex_Ici 0, fun a ha b hb u v hu hv huv => ?_⟩
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 ≤ b := hb
    have ha' : (0 : ℝ) < 1 + x * a := by nlinarith
    have hb' : (0 : ℝ) < 1 + x * b := by nlinarith
    have hlog : u * log (1 + x * a) + v * log (1 + x * b) ≤ log (1 + x * (u * a + v * b)) := by
      set m := 1 + x * (u * a + v * b)
      have hm_eq : u * (1 + x * a) + v * (1 + x * b) = m := by dsimp [m]; nlinarith
      have hm : 0 < m := by
        dsimp [m]
        have h1 : 0 ≤ u * a + v * b := by positivity
        have h2 : 0 ≤ x * (u * a + v * b) := mul_nonneg hx h1
        linarith
      have hla := Real.log_le_sub_one_of_pos (div_pos ha' hm)
      have hlb := Real.log_le_sub_one_of_pos (div_pos hb' hm)
      rw [log_div ha'.ne' hm.ne'] at hla
      rw [log_div hb'.ne' hm.ne'] at hlb
      have hsum : u * (log (1 + x * a) - log m) + v * (log (1 + x * b) - log m) ≤
          u * ((1 + x * a) / m - 1) + v * ((1 + x * b) / m - 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hla hu) (mul_le_mul_of_nonneg_left hlb hv)
      have hrhs : u * ((1 + x * a) / m - 1) + v * ((1 + x * b) / m - 1) = 0 := by
        field_simp [hm.ne']
        nlinarith [hm_eq, huv]
      have hlhs : u * (log (1 + x * a) - log m) + v * (log (1 + x * b) - log m) =
          u * log (1 + x * a) + v * log (1 + x * b) - log m := by
        calc u * (log (1 + x * a) - log m) + v * (log (1 + x * b) - log m)
            = u * log (1 + x * a) + v * log (1 + x * b) - (u + v) * log m := by ring
          _ = u * log (1 + x * a) + v * log (1 + x * b) - log m := by rw [huv, one_mul]
      linarith
    simpa only [smul_eq_mul] using hlog
  rcases le_or_gt 1 y with hge | hlt
  · have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hge
    have hmono : log (1 + x) ≤ log (1 + x * y) :=
      Real.log_le_log (by linarith) (by nlinarith)
    have hcomb := hconc.2 (le_of_lt hy_pos : y ∈ Ici 0) (le_rfl : (0 : ℝ) ∈ Ici 0)
      (inv_nonneg.mpr hy_pos.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hge))
      (by ring : y⁻¹ + (1 - y⁻¹) = 1)
    simp only [smul_eq_mul, mul_zero, add_zero, log_one, inv_mul_cancel₀ hy_pos.ne', mul_one] at hcomb
    have hmul : log (1 + x * y) ≤ y * log (1 + x) := by
      have := mul_le_mul_of_nonneg_left hcomb hy_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul] at this
      exact this
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have hmono : log (1 + x * y) ≤ log (1 + x) :=
      Real.log_le_log (by nlinarith) (by nlinarith)
    have hcomb := hconc.2 (zero_le_one : (1 : ℝ) ∈ Ici 0) (le_rfl : (0 : ℝ) ∈ Ici 0)
      hy (by linarith : 0 ≤ 1 - y) (by ring : y + (1 - y) = 1)
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, log_one] at hcomb
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

end ChiGnp.V7BoundaryBounds
