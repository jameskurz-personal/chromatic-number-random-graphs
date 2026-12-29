module

public import ChiGnpPHalf.DiscreteGaussianConvexOrder

/-!
# Entropy Tensorization (§3.3), `θ`-Interpolation Transfer (§4.3), and Probe Obstruction (§7.3)

This module formalizes:
1. Section 3.3 entropy-tensorization elementary inequalities:
   `1 - exp(-d) ≥ d / (1 + d)`, `d_W ≤ (1 + B) p_W`, and `u - 1 + exp(-u) ≤ u^2` for `|u| ≤ 1`;
2. Section 4.3 `θ`-interpolation increment bound on any finite downward-closed matching
   system (`vW_increment_bound`) and the log-concavity increment inequality
   `log(1 + v₁) - log(1 + v₀) ≤ 2 P_W min(1, S)`;
3. Section 7.3 probe-convergence obstruction identity `B_ext = (1 - t) P_{A, m'(t)}(-1) = t / λ > t`
   for `0 < t < B(A, x)`, proving that normalized probe convergence to `1` is impossible on `(0, x_c)`.

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher.
License: MIT.
-/

@[expose] public section

namespace ChiGnpPHalf

open Real Set Filter Topology

/-! ### Section 3.3: Entropy-tensorization elementary inequalities -/

/-- For all `d ≥ 0`, `d / (1 + d) ≤ 1 - exp (-d)`. -/
theorem one_sub_exp_neg_ge {d : ℝ} (hd : 0 ≤ d) :
    d / (1 + d) ≤ 1 - Real.exp (-d) := by
  have h1d : 0 < 1 + d := by linarith
  have hexp : 1 + d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  have hinv : Real.exp (-d) ≤ (1 + d)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ h1d hexp
  have heq : 1 - (1 + d)⁻¹ = d / (1 + d) := by
    field_simp [h1d.ne']; ring
  linarith

/-- Section 3.3 coordinate-decrement bound: if `d_W = -log(1 - p) ≤ B`, then `d_W ≤ (1 + B) p`. -/
theorem coord_decrement_le_prob {p B : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hB : -Real.log (1 - p) ≤ B) :
    -Real.log (1 - p) ≤ (1 + B) * p := by
  set d : ℝ := -Real.log (1 - p)
  have hd : 0 ≤ d := by
    have hlog : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    linarith
  have hexp : 1 - Real.exp (-d) = p := by
    dsimp [d]
    rw [neg_neg, Real.exp_log (by linarith)]
    ring
  have hge := one_sub_exp_neg_ge hd
  rw [hexp] at hge
  have h1 : d ≤ p * (1 + d) := (div_le_iff₀ (by linarith)).mp hge
  have h2 : (1 + d) * p ≤ (1 + B) * p := mul_le_mul_of_nonneg_right (by linarith) hp0
  linarith

/-- Quadratic cumulant bound: `u - 1 + exp (-u) ≤ u^2` for all `|u| ≤ 1`. -/
theorem entropy_inc_le_quad {u : ℝ} (hu : |u| ≤ 1) :
    u - 1 + Real.exp (-u) ≤ u ^ 2 := by
  rw [abs_le] at hu
  rcases le_or_gt 0 u with hu0 | hu0
  · have ht := exp_neg_le_taylor4 hu0
    have h34 : u ^ 4 / 24 ≤ u ^ 3 / 6 := by
      have h3nn : 0 ≤ u ^ 3 := pow_nonneg hu0 3
      have h1 : u ^ 4 ≤ u ^ 3 := by nlinarith [pow_succ u 3]
      linarith
    have hsq : 0 ≤ u ^ 2 := sq_nonneg u
    linarith
  · set v : ℝ := -u
    have hv0 : 0 ≤ v := by linarith
    have hv1 : v ≤ 1 := by linarith
    have ht := exp_le_taylor4 hv0 (by linarith)
    have hv3 : v ^ 3 ≤ v ^ 2 := by nlinarith [sq_nonneg v]
    have hv4 : v ^ 4 ≤ v ^ 2 := by nlinarith [sq_nonneg v]
    have hu_eq : u = -v := by dsimp [v]; ring
    rw [hu_eq, neg_sq]
    linarith [sq_nonneg v]

/-! ### Section 4.3: Abstract downward-closed matching system and `θ`-interpolation -/

/-- A finite downward-closed family of valid matchings (independent sets in a conflict graph). -/
structure MatchingFamily (α : Type*) [DecidableEq α] where
  /-- The finite collection of valid matchings `S : Finset α`. -/
  matchings : Finset (Finset α)
  /-- The empty matching is always valid. -/
  empty_mem : ∅ ∈ matchings
  /-- Downward closure: every subset of a valid matching is valid. -/
  down_closed : ∀ ⦃S T : Finset α⦄, S ∈ matchings → T ⊆ S → T ∈ matchings

/-- Weighted partition function `Z(q) = ∑_{S ∈ M} ∏_{U ∈ S} q U`. -/
def matchingZ {α : Type*} [DecidableEq α] (M : MatchingFamily α) (q : α → ℝ) : ℝ :=
  ∑ S ∈ M.matchings, ∏ U ∈ S, q U

/-- Restricted partition function over matchings avoiding all `U` conflicting with `W`. -/
def matchingZAvoid {α : Type*} [DecidableEq α] (M : MatchingFamily α)
    (conflict : α → α → Prop) [DecidableRel conflict] (W : α) (q : α → ℝ) : ℝ :=
  ∑ S ∈ M.matchings.filter (fun S => ∀ U ∈ S, ¬ conflict U W), ∏ U ∈ S, q U

/-- Effective marginal ratio `v_W(q) = P W * Z_avoid(W, q) / Z(q)`. -/
noncomputable def matchingVW {α : Type*} [DecidableEq α] (M : MatchingFamily α)
    (conflict : α → α → Prop) [DecidableRel conflict] (P : α → ℝ) (W : α) (q : α → ℝ) : ℝ :=
  P W * matchingZAvoid M conflict W q / matchingZ M q

lemma matchingZ_ge_one {α : Type*} [DecidableEq α] (M : MatchingFamily α)
    {q : α → ℝ} (hq : ∀ U, 0 ≤ q U) : 1 ≤ matchingZ M q := by
  unfold matchingZ
  have h1 : (∏ U ∈ (∅ : Finset α), q U) ≤ ∑ S ∈ M.matchings, ∏ U ∈ S, q U :=
    Finset.single_le_sum (f := fun S : Finset α => ∏ U ∈ S, q U)
      (fun S _ => Finset.prod_nonneg (fun U _ => hq U)) M.empty_mem
  simpa using h1

lemma matchingZAvoid_ge_one {α : Type*} [DecidableEq α] (M : MatchingFamily α)
    (conflict : α → α → Prop) [DecidableRel conflict] (W : α)
    {q : α → ℝ} (hq : ∀ U, 0 ≤ q U) : 1 ≤ matchingZAvoid M conflict W q := by
  unfold matchingZAvoid
  have hmem : (∅ : Finset α) ∈ M.matchings.filter (fun S => ∀ U ∈ S, ¬ conflict U W) := by
    simp [M.empty_mem]
  have h1 : (∏ U ∈ (∅ : Finset α), q U) ≤
      ∑ S ∈ M.matchings.filter (fun S => ∀ U ∈ S, ¬ conflict U W), ∏ U ∈ S, q U :=
    Finset.single_le_sum (f := fun S : Finset α => ∏ U ∈ S, q U)
      (fun S _ => Finset.prod_nonneg (fun U _ => hq U)) hmem
  simpa using h1

/-- Derivative of a finite product `∏_{U ∈ S} (q₀ U + θ (q₁ U - q₀ U))` in `θ`. -/
lemma hasDerivAt_finset_prod_linear {α : Type*} [DecidableEq α]
    (S : Finset α) (q₀ q₁ : α → ℝ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => ∏ U ∈ S, (q₀ U + t * (q₁ U - q₀ U)))
      (∑ U ∈ S, (q₁ U - q₀ U) * ∏ V ∈ S.erase U, (q₀ V + θ * (q₁ V - q₀ V))) θ := by
  induction S using Finset.induction_on with
  | empty =>
    simp [hasDerivAt_const]
  | insert a s ha ih =>
    have hlin : HasDerivAt (fun t : ℝ => q₀ a + t * (q₁ a - q₀ a)) (q₁ a - q₀ a) θ := by
      have h1 : HasDerivAt (fun t : ℝ => t * (q₁ a - q₀ a)) (1 * (q₁ a - q₀ a)) θ :=
        (hasDerivAt_id θ).mul_const _
      simpa using (hasDerivAt_const θ (q₀ a)).fun_add h1
    have hprod := hlin.fun_mul ih
    have hfun : (fun t : ℝ => ∏ U ∈ insert a s, (q₀ U + t * (q₁ U - q₀ U))) =
        fun t : ℝ => (q₀ a + t * (q₁ a - q₀ a)) * ∏ U ∈ s, (q₀ U + t * (q₁ U - q₀ U)) := by
      funext t; exact Finset.prod_insert ha
    rw [hfun]
    convert hprod using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun U hU => ?_
    have hne : U ≠ a := fun h => ha (h ▸ hU)
    have hmem : a ∉ s.erase U := fun h => ha (Finset.mem_of_mem_erase h)
    have her : (insert a s).erase U = insert a (s.erase U) := Finset.erase_insert_of_ne hne.symm
    rw [her, Finset.prod_insert hmem]
    ring

/-- Downward-closure partial-derivative bound via `Finset.sum_image`: for any `U` and `q ≥ 0`,
`∑_{S ∈ M, U ∈ S} ∏_{V ∈ S.erase U} q V ≤ matchingZ M q`. -/
lemma sum_erase_le_matchingZ {α : Type*} [DecidableEq α] (M : MatchingFamily α)
    {q : α → ℝ} (hq : ∀ V, 0 ≤ q V) (U : α) :
    ∑ S ∈ M.matchings.filter (fun S => U ∈ S), ∏ V ∈ S.erase U, q V ≤ matchingZ M q := by
  unfold matchingZ
  have hinj : Set.InjOn (fun S : Finset α => S.erase U)
      (M.matchings.filter (fun S => U ∈ S) : Set (Finset α)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    dsimp only at heq
    have h1 : U ∈ S₁ := (Finset.mem_filter.mp hS₁).2
    have h2 : U ∈ S₂ := (Finset.mem_filter.mp hS₂).2
    rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
  have hsub : (M.matchings.filter (fun S => U ∈ S)).image (fun S => S.erase U) ⊆ M.matchings := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
    exact M.down_closed (Finset.mem_filter.mp hS).1 (Finset.erase_subset U S)
  rw [← Finset.sum_image (f := fun T => ∏ V ∈ T, q V) (by
    intro S₁ hS₁ S₂ hS₂ heq; exact hinj hS₁ hS₂ heq)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun S _ _ => Finset.prod_nonneg (fun V _ => hq V))

/-- **Section 4.3 `θ`-Interpolation Increment Theorem:**
For any finite downward-closed matching family `M`, symmetric/arbitrary conflict predicate,
element `W`, and nonnegative weight vectors `q₀, q₁ : α → ℝ` (with `P W ≥ 0`),
```
v_W(q₁) ≤ v_W(q₀) * exp (∑_{U : q₁ U < q₀ U} (q₀ U - q₁ U)
                       + ∑_{U : q₀ U < q₁ U ∧ ¬ conflict U W} (q₁ U - q₀ U))
```
Specializing `q₀ = P · 1_{B₀}` and `q₁ = P · 1_{B₁}` recovers the exact §4.3 theorem
`v_W(B₁) ≤ v_W(B₀) exp (∑_{U ∈ B₀ \ B₁} P_U + ∑_{U ∈ B₁ \ B₀, ¬ conflict U W} P_U)`! -/
theorem vW_increment_bound {α : Type*} [DecidableEq α] [Fintype α]
    (M : MatchingFamily α) (conflict : α → α → Prop) [DecidableRel conflict]
    (P : α → ℝ) (W : α) (hPW : 0 ≤ P W)
    {q₀ q₁ : α → ℝ} (hq₀ : ∀ U, 0 ≤ q₀ U) (hq₁ : ∀ U, 0 ≤ q₁ U) :
    matchingVW M conflict P W q₁ ≤
      matchingVW M conflict P W q₀ *
        Real.exp ((∑ U : α, max 0 (q₀ U - q₁ U)) +
          ∑ U ∈ Finset.univ.filter (fun U => ¬ conflict U W), max 0 (q₁ U - q₀ U)) := by
  -- Reduce to Z_avoid(q₁)/Z(q₁) ≤ (Z_avoid(q₀)/Z(q₀)) * exp(S)
  set S_bd : ℝ := (∑ U : α, max 0 (q₀ U - q₁ U)) +
    ∑ U ∈ Finset.univ.filter (fun U => ¬ conflict U W), max 0 (q₁ U - q₀ U)
  let q : ℝ → α → ℝ := fun t U => q₀ U + t * (q₁ U - q₀ U)
  have hq_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ U, 0 ≤ q t U := by
    intro t ht U
    have heq : q t U = (1 - t) * q₀ U + t * q₁ U := by dsimp [q]; ring
    rw [heq]
    exact add_nonneg (mul_nonneg (by linarith [ht.2]) (hq₀ U)) (mul_nonneg ht.1 (hq₁ U))
  -- Define the restricted downward-closed family M_avoid
  let M_avoid : MatchingFamily α :=
    { matchings := M.matchings.filter (fun S => ∀ U ∈ S, ¬ conflict U W)
      empty_mem := by simp [M.empty_mem]
      down_closed := fun S T hS hTS => by
        rw [Finset.mem_filter] at hS ⊢
        exact ⟨M.down_closed hS.1 hTS, fun U hU => hS.2 U (hTS hU)⟩ }
  have hZ_deriv : ∀ (F : MatchingFamily α) (t : ℝ),
      HasDerivAt (fun s => matchingZ F (q s))
        (∑ U : α, (q₁ U - q₀ U) *
          ∑ S ∈ F.matchings.filter (fun S => U ∈ S), ∏ V ∈ S.erase U, q t V) t := by
    intro F t
    have hsum : HasDerivAt (fun s => ∑ S ∈ F.matchings, ∏ U ∈ S, q s U)
        (∑ S ∈ F.matchings, ∑ U ∈ S, (q₁ U - q₀ U) * ∏ V ∈ S.erase U, q t V) t :=
      HasDerivAt.fun_sum fun S _ => hasDerivAt_finset_prod_linear S q₀ q₁ t
    change HasDerivAt (fun s => ∑ S ∈ F.matchings, ∏ U ∈ S, q s U) _ t
    convert hsum using 1
    -- Swap the finite double sum over (S ∈ F.matchings, U ∈ S) to (U : α, S ∈ F.matchings with U ∈ S)
    trans (∑ S ∈ F.matchings, ∑ U : α, if U ∈ S then (q₁ U - q₀ U) * ∏ V ∈ S.erase U, q t V else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext U; simp
  -- Differentiate f(t) = log (matchingZ M_avoid (q t)) - log (matchingZ M (q t)) - S_bd * t on [0, 1]
  let f : ℝ → ℝ := fun t =>
    Real.log (matchingZ M_avoid (q t)) - Real.log (matchingZ M (q t)) - S_bd * t
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt f
        ((∑ U : α, (q₁ U - q₀ U) *
          ((∑ S ∈ M_avoid.matchings.filter (fun S => U ∈ S), ∏ V ∈ S.erase U, q t V) /
            matchingZ M_avoid (q t) -
           (∑ S ∈ M.matchings.filter (fun S => U ∈ S), ∏ V ∈ S.erase U, q t V) /
            matchingZ M (q t))) - S_bd) t := by
    intro t ht
    have hZa_pos : 0 < matchingZ M_avoid (q t) :=
      lt_of_lt_of_le zero_lt_one (matchingZ_ge_one M_avoid (hq_nn t ht))
    have hZ_pos : 0 < matchingZ M (q t) :=
      lt_of_lt_of_le zero_lt_one (matchingZ_ge_one M (hq_nn t ht))
    have d1 : HasDerivAt (fun s => Real.log (matchingZ M_avoid (q s)))
        ((matchingZ M_avoid (q t))⁻¹ * ∑ U : α, (q₁ U - q₀ U) *
          ∑ S ∈ M_avoid.matchings.filter (fun S => U ∈ S), ∏ V ∈ S.erase U, q t V) t := by
      have h := (Real.hasDerivAt_log hZa_pos.ne').comp t (hZ_deriv M_avoid t)
      simpa [Function.comp_def] using h
    have d2 : HasDerivAt (fun s => Real.log (matchingZ M (q s)))
        ((matchingZ M (q t))⁻¹ * ∑ U : α, (q₁ U - q₀ U) *
          ∑ S ∈ M.matchings.filter (fun S => U ∈ S), ∏ V ∈ S.erase U, q t V) t := by
      have h := (Real.hasDerivAt_log hZ_pos.ne').comp t (hZ_deriv M t)
      simpa [Function.comp_def] using h
    have d3 : HasDerivAt (fun s : ℝ => S_bd * s) (S_bd * 1) t :=
      (hasDerivAt_id t).const_mul S_bd
    have htot := (d1.fun_sub d2).fun_sub d3
    change HasDerivAt (fun s => Real.log (matchingZ M_avoid (q s)) - Real.log (matchingZ M (q s)) - S_bd * s) _ t
    convert htot using 1
    rw [mul_one, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun U _ => ?_
    ring
  have hf_nonpos : ∀ t ∈ Icc (0 : ℝ) 1,
      (∑ U : α, (q₁ U - q₀ U) *
        ((∑ S ∈ M_avoid.matchings.filter (fun S => U ∈ S), ∏ V ∈ S.erase U, q t V) /
          matchingZ M_avoid (q t) -
         (∑ S ∈ M.matchings.filter (fun S => U ∈ S), ∏ V ∈ S.erase U, q t V) /
          matchingZ M (q t))) - S_bd ≤ 0 := by
    intro t ht
    have hZa_pos : 0 < matchingZ M_avoid (q t) :=
      lt_of_lt_of_le zero_lt_one (matchingZ_ge_one M_avoid (hq_nn t ht))
    have hZ_pos : 0 < matchingZ M (q t) :=
      lt_of_lt_of_le zero_lt_one (matchingZ_ge_one M (hq_nn t ht))
    have hS_rew : S_bd = ∑ U : α, (max 0 (q₀ U - q₁ U) +
        if ¬ conflict U W then max 0 (q₁ U - q₀ U) else 0) := by
      dsimp [S_bd]
      rw [Finset.sum_add_distrib, Finset.sum_filter]
    rw [hS_rew, sub_nonpos]
    refine Finset.sum_le_sum fun U _ => ?_
    set r_a := (∑ S ∈ M_avoid.matchings.filter (fun S => U ∈ S), ∏ V ∈ S.erase U, q t V) /
      matchingZ M_avoid (q t)
    set r_m := (∑ S ∈ M.matchings.filter (fun S => U ∈ S), ∏ V ∈ S.erase U, q t V) /
      matchingZ M (q t)
    have hra0 : 0 ≤ r_a := div_nonneg
      (Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun V _ => hq_nn t ht V) hZa_pos.le
    have hra1 : r_a ≤ 1 := (div_le_one hZa_pos).mpr (sum_erase_le_matchingZ M_avoid (hq_nn t ht) U)
    have hrm0 : 0 ≤ r_m := div_nonneg
      (Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun V _ => hq_nn t ht V) hZ_pos.le
    have hrm1 : r_m ≤ 1 := (div_le_one hZ_pos).mpr (sum_erase_le_matchingZ M (hq_nn t ht) U)
    by_cases hconf : conflict U W
    · -- When conflict U W, no S ∈ M_avoid contains U, so r_a = 0!
      have hra_zero : r_a = 0 := by
        have hempty : M_avoid.matchings.filter (fun S => U ∈ S) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hS hUS
          exact (Finset.mem_filter.mp hS).2 U hUS hconf
        simp [r_a, hempty]
      rw [hra_zero, ite_eq_right_iff.mpr (fun hn => absurd hconf hn), add_zero]
      rcases le_or_gt (q₀ U) (q₁ U) with hle | hlt
      · have h1 : (q₁ U - q₀ U) * (0 - r_m) ≤ 0 := by nlinarith
        exact h1.trans (le_max_left _ _)
      · have h1 : (q₁ U - q₀ U) * (0 - r_m) ≤ q₀ U - q₁ U := by nlinarith
        exact h1.trans (le_max_right _ _)
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hconf hn)]
      rcases le_or_gt (q₀ U) (q₁ U) with hle | hlt
      · have h1 : (q₁ U - q₀ U) * (r_a - r_m) ≤ q₁ U - q₀ U := by nlinarith
        have h2 : 0 ≤ max 0 (q₀ U - q₁ U) := le_max_left _ _
        have h3 : q₁ U - q₀ U ≤ max 0 (q₁ U - q₀ U) := le_max_right _ _
        linarith
      · have h1 : (q₁ U - q₀ U) * (r_a - r_m) ≤ q₀ U - q₁ U := by nlinarith
        have h2 : q₀ U - q₁ U ≤ max 0 (q₀ U - q₁ U) := le_max_right _ _
        have h3 : 0 ≤ max 0 (q₁ U - q₀ U) := le_max_left _ _
        linarith
  have hanti : AntitoneOn f (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI := interior_subset ht
      rw [(hf_deriv t htI).deriv]
      exact hf_nonpos t htI
  have hle : f 1 ≤ f 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hq0_eq : q 0 = q₀ := by funext U; simp [q]
  have hq1_eq : q 1 = q₁ := by funext U; simp [q]
  have hZa0 : 0 < matchingZAvoid M conflict W q₀ :=
    lt_of_lt_of_le zero_lt_one (matchingZAvoid_ge_one M conflict W hq₀)
  have hZ0 : 0 < matchingZ M q₀ :=
    lt_of_lt_of_le zero_lt_one (matchingZ_ge_one M hq₀)
  have hZa1 : 0 < matchingZAvoid M conflict W q₁ :=
    lt_of_lt_of_le zero_lt_one (matchingZAvoid_ge_one M conflict W hq₁)
  have hZ1 : 0 < matchingZ M q₁ :=
    lt_of_lt_of_le zero_lt_one (matchingZ_ge_one M hq₁)
  have hlog_le : Real.log (matchingZAvoid M conflict W q₁ / matchingZ M q₁) ≤
      Real.log (matchingZAvoid M conflict W q₀ / matchingZ M q₀ * Real.exp S_bd) := by
    rw [Real.log_div hZa1.ne' hZ1.ne',
      Real.log_mul (div_pos hZa0 hZ0).ne' (Real.exp_pos _).ne',
      Real.log_div hZa0.ne' hZ0.ne', Real.log_exp]
    dsimp [f] at hle
    rw [hq0_eq, hq1_eq] at hle
    have hMa : ∀ r, matchingZ M_avoid r = matchingZAvoid M conflict W r := fun r => by
      unfold matchingZ matchingZAvoid
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp [M_avoid]
    rw [hMa q₁, hMa q₀] at hle
    linarith
  have hratio_le : matchingZAvoid M conflict W q₁ / matchingZ M q₁ ≤
      matchingZAvoid M conflict W q₀ / matchingZ M q₀ * Real.exp S_bd :=
    (Real.log_le_log_iff (div_pos hZa1 hZ1) (mul_pos (div_pos hZa0 hZ0) (Real.exp_pos _))).mp hlog_le
  unfold matchingVW
  calc
    P W * matchingZAvoid M conflict W q₁ / matchingZ M q₁
        = P W * (matchingZAvoid M conflict W q₁ / matchingZ M q₁) := by ring
    _ ≤ P W * (matchingZAvoid M conflict W q₀ / matchingZ M q₀ * Real.exp S_bd) :=
          mul_le_mul_of_nonneg_left hratio_le hPW
    _ = P W * matchingZAvoid M conflict W q₀ / matchingZ M q₀ * Real.exp S_bd := by ring

/-- Section 4.3 log-concavity increment bound: if `v₁ ≤ v₀ exp S` and
`log(1 + v₀), log(1 + v₁) ≤ P_W`, then `log(1 + v₁) - log(1 + v₀) ≤ 2 P_W min(1, S)`. -/
theorem log_one_add_diff_le_two_mul_min {v₀ v₁ S P_W : ℝ}
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) (hS : 0 ≤ S) (hP : 0 ≤ P_W)
    (hv_le : v₁ ≤ v₀ * Real.exp S)
    (hlog₀ : Real.log (1 + v₀) ≤ P_W) (hlog₁ : Real.log (1 + v₁) ≤ P_W) :
    Real.log (1 + v₁) - Real.log (1 + v₀) ≤ 2 * P_W * min 1 S := by
  have h1v0 : 0 < 1 + v₀ := by linarith
  have h1v1 : 0 < 1 + v₁ := by linarith
  have hlog0_nn : 0 ≤ Real.log (1 + v₀) := Real.log_nonneg (by linarith)
  rcases le_or_gt 1 S with hS1 | hS1
  · rw [min_eq_left hS1, mul_one]
    linarith
  · rw [min_eq_right hS1.le]
    have hexp : Real.exp S ≤ 1 + 2 * S := by
      have ht := exp_le_taylor4 hS (by linarith)
      have h2 : S ^ 2 ≤ S := by nlinarith
      have h3 : S ^ 3 ≤ S := by nlinarith [sq_nonneg S]
      have h4 : S ^ 4 ≤ S := by nlinarith [sq_nonneg S]
      linarith
    have hv_diff : v₁ - v₀ ≤ 2 * S * v₀ := by nlinarith
    have hlog_step : Real.log (1 + v₁) - Real.log (1 + v₀) ≤ (v₁ - v₀) / (1 + v₀) := by
      rw [← Real.log_div h1v1.ne' h1v0.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos h1v1 h1v0)
      have heq : (1 + v₁) / (1 + v₀) - 1 = (v₁ - v₀) / (1 + v₀) := by
        field_simp [h1v0.ne']; ring
      linarith
    have hfrac : v₀ / (1 + v₀) ≤ Real.log (1 + v₀) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1v0)
      rw [Real.log_inv] at hinv
      have heq : 1 - (1 + v₀)⁻¹ = v₀ / (1 + v₀) := by
        field_simp [h1v0.ne']; ring
      linarith
    calc
      Real.log (1 + v₁) - Real.log (1 + v₀)
          ≤ (v₁ - v₀) / (1 + v₀) := hlog_step
      _ ≤ (2 * S * v₀) / (1 + v₀) := div_le_div_of_nonneg_right hv_diff h1v0.le
      _ = 2 * S * (v₀ / (1 + v₀)) := by ring
      _ ≤ 2 * S * Real.log (1 + v₀) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ ≤ 2 * S * P_W := mul_le_mul_of_nonneg_left hlog₀ (by positivity)
      _ = 2 * P_W * S := by ring

/-! ### Section 7.3: Probe-convergence obstruction (`B_ext = t / λ > t`) -/

/-- The `j = -1` continuation probability `P_{A, m}(-1) = exp(-z(A, m) - 1/A) / Z_A(z(A, m))`
from Section 7.3. -/
noncomputable def dgNegOne (A m : ℝ) : ℝ :=
  Real.exp (-dgTilt A m - 1 / A) / dgZ A (dgTilt A m)

/-- The exterior probe limit `B_ext(A, x, t) = (1 - t) P_{A, (A - x)/(1 - t) - 1}(-1)`. -/
noncomputable def probeBext (A x t : ℝ) : ℝ :=
  (1 - t) * dgNegOne A ((A - x) / (1 - t) - 1)

/-- The probe ratio `λ(A, x, t) = t / B_ext(A, x, t)`. -/
noncomputable def probeLambda (A x t : ℝ) : ℝ :=
  t / probeBext A x t

theorem dgNegOne_pos {A : ℝ} (hA : 0 < A) (m : ℝ) : 0 < dgNegOne A m :=
  div_pos (Real.exp_pos _) (dgZ_pos hA _)

/-- Exact identity at `t = B(A, x)`: `P_{A, m'(B)}(-1) = B / (1 - B)`. -/
theorem dgNegOne_at_B {A x : ℝ} (hA : 0 < A) (hx : x < A) :
    dgNegOne A ((A - x) / (1 - dgB A x) - 1) = dgB A x / (1 - dgB A x) := by
  unfold dgNegOne
  rw [dgTilt_shifted_at_B hA hx]
  set z0 := dgTilt A (A - x)
  have hshift := dgZ_sub_one_eq_shift hA z0
  have hZ0 := dgZ_pos hA z0
  have hZm := dgZ_pos hA (z0 - 2 / A)
  have hexp_pos : 0 < Real.exp (z0 - 1 / A) := Real.exp_pos _
  have hZ1_ne : dgZ A z0 - 1 ≠ 0 := by rw [hshift]; positivity
  have hexp_neg : Real.exp (-(z0 - 2 / A) - 1 / A) = (Real.exp (z0 - 1 / A))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp_neg, dgB_eq_inv_dgZ]
  have h1 : (Real.exp (z0 - 1 / A))⁻¹ / dgZ A (z0 - 2 / A) = 1 / (dgZ A z0 - 1) := by
    rw [hshift]
    field_simp [hexp_pos.ne', hZm.ne']
  rw [h1]
  change 1 / (dgZ A z0 - 1) = (1 / dgZ A z0) / (1 - 1 / dgZ A z0)
  field_simp [hZ0.ne', hZ1_ne]

/-- `dgNegOne A m` is strictly decreasing in `m > 0`. -/
theorem dgNegOne_strictAnti {A m₁ m₂ : ℝ} (hA : 0 < A) (hm₁ : 0 < m₁) (hlt : m₁ < m₂) :
    dgNegOne A m₂ < dgNegOne A m₁ := by
  unfold dgNegOne
  have hz : dgTilt A m₁ < dgTilt A m₂ := dgTilt_strictMono_m hA hm₁ hlt
  have hnum : Real.exp (-dgTilt A m₂ - 1 / A) < Real.exp (-dgTilt A m₁ - 1 / A) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hden : dgZ A (dgTilt A m₁) < dgZ A (dgTilt A m₂) := dgZ_strictMono_z hA hz
  have hZ1 := dgZ_pos hA (dgTilt A m₁)
  have hZ2 := dgZ_pos hA (dgTilt A m₂)
  calc
    Real.exp (-dgTilt A m₂ - 1 / A) / dgZ A (dgTilt A m₂)
        < Real.exp (-dgTilt A m₁ - 1 / A) / dgZ A (dgTilt A m₂) :=
          div_lt_div_of_pos_right hnum hZ2
    _ < Real.exp (-dgTilt A m₁ - 1 / A) / dgZ A (dgTilt A m₁) :=
          div_lt_div_of_pos_left (Real.exp_pos _) hZ1 hden

/-- **Section 7.3 Probe Obstruction Identity:**
For every `A > 0`, `x < A`, and `0 < t < B(A, x)` (with `0 < (A - x) / (1 - t) - 1`),
`B_ext(A, x, t) > t`, `0 < λ(A, x, t) < 1`, and `B_ext = t / λ`. -/
theorem probeBext_gt_t {A x t : ℝ} (hA : 0 < A) (hx : x < A)
    (ht0 : 0 < t) (htB : t < dgB A x)
    (hm' : 0 < (A - x) / (1 - t) - 1) :
    t < probeBext A x t ∧
      0 < probeLambda A x t ∧ probeLambda A x t < 1 ∧
      probeBext A x t = t / probeLambda A x t := by
  have hB := dgB_mem_Ioo (x := x) hA
  have ht1 : t < 1 := htB.trans hB.2
  have h1t : 0 < 1 - t := by linarith
  have h1B : 0 < 1 - dgB A x := by linarith [hB.2]
  have hm_lt : (A - x) / (1 - t) - 1 < (A - x) / (1 - dgB A x) - 1 := by
    have h1 : (A - x) / (1 - t) < (A - x) / (1 - dgB A x) :=
      div_lt_div_of_pos_left (by linarith) h1B (by linarith)
    linarith
  have hneg_gt : dgB A x / (1 - dgB A x) < dgNegOne A ((A - x) / (1 - t) - 1) := by
    rw [← dgNegOne_at_B hA hx]
    exact dgNegOne_strictAnti hA hm' hm_lt
  have hfrac_lt : t / (1 - t) < dgB A x / (1 - dgB A x) := by
    rw [div_lt_div_iff₀ h1t h1B]
    nlinarith
  have hBext_gt : t < probeBext A x t := by
    unfold probeBext
    have hlt := hfrac_lt.trans hneg_gt
    have hmul := mul_lt_mul_of_pos_left hlt h1t
    have heq : (1 - t) * (t / (1 - t)) = t := by field_simp [h1t.ne']
    linarith
  have hBext_pos : 0 < probeBext A x t := ht0.trans hBext_gt
  refine ⟨hBext_gt, div_pos ht0 hBext_pos, (div_lt_one hBext_pos).mpr hBext_gt, ?_⟩
  unfold probeLambda
  field_simp [ht0.ne', hBext_pos.ne']

/-- **Section 7.3 Contradiction for Normalized Probe Convergence on `(0, x_c)`:**
No sequence `μ : ℕ → ℝ` (expected matched-block density `E⟨|M_b|⟩ / k`) can simultaneously
converge to `t` (as forced by the packing phase `t < B`) and eventually exceed `B_ext - ε`
for every `ε > 0` (as forced by normalized probe convergence to `1`). -/
theorem probe_convergence_obstruction {A x t : ℝ} (hA : 0 < A) (hx : x < A)
    (ht0 : 0 < t) (htB : t < dgB A x)
    (hm' : 0 < (A - x) / (1 - t) - 1)
    {μ : ℕ → ℝ} (hlim : Tendsto μ atTop (𝓝 t))
    (hprobe : ∀ ε > 0, ∀ᶠ n in atTop, probeBext A x t - ε ≤ μ n) :
    False := by
  have hgt := (probeBext_gt_t hA hx ht0 htB hm').1
  set ε : ℝ := (probeBext A x t - t) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hev1 : ∀ᶠ n in atTop, μ n < t + ε := hlim.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ n in atTop, probeBext A x t - ε ≤ μ n := hprobe ε hε
  obtain ⟨n, h1, h2⟩ := (hev1.and hev2).exists
  dsimp [ε] at h1 h2
  linarith

end ChiGnpPHalf
