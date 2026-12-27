module

public import ChiGnpE2E.V3HitSums
public import ChiGnpE2E.V3Potential
public import ChiGnpE2E.V3PairSum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-!
# The conditional first moment, upper bound

All colourings with classes of size at most `a`, where the classes of size `a`
belong to `F`. Pairs of a class inside a set of `F` cost nothing because they
are already absent; the hit expansion shows that they do not matter.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

variable {n k : ℕ}

/-- Pairs of a colouring that lie inside a set of `F`. -/
noncomputable def v3LabPairs (F : Finset (Finset (Fin n))) (K : Fin k → Finset (Fin n)) : ℕ :=
  ∑ L ∈ F, ∑ i, (L ∩ K i).card.choose 2

/-- Class sizes weighted by the hit sums. -/
theorem v3_weighted_profiles {b l : ℕ} {q ν : ℝ} (hν : 0 < ν) (y : ℕ → ℝ) (v : ℕ) :
    ∑ c ∈ (Fintype.piFinset (fun _ : Fin l => range (b + 1))).filter (fun c => ∑ i, c i = v),
      ((v.factorial : ℝ) / ∏ i, ((c i).factorial : ℝ)) * Real.exp (-q * ∑ i, ((c i).choose 2 : ℝ)) * Real.exp (∑ i, y (c i)) ≤
      v.factorial / ν ^ v * (∑ t ∈ range (b + 1), tiltedWeight ν q t * Real.exp (y t)) ^ l := by
  have h1 : ∀ c ∈ (Fintype.piFinset (fun _ : Fin l => range (b + 1))).filter (fun c => ∑ i, c i = v),
      ((v.factorial : ℝ) / ∏ i, ((c i).factorial : ℝ)) * Real.exp (-q * ∑ i, ((c i).choose 2 : ℝ)) * Real.exp (∑ i, y (c i)) =
      v.factorial / ν ^ v * ∏ i, (tiltedWeight ν q (c i) * Real.exp (y (c i))) := by
    intro c hc
    have h2 := (mem_filter.mp hc).2
    unfold tiltedWeight
    rw [prod_mul_distrib, prod_mul_distrib, prod_div_distrib, prod_pow_eq_pow_sum, h2, mul_sum, Real.exp_sum, Real.exp_sum]
    field_simp
  rw [sum_congr rfl h1, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun c _ _ => prod_nonneg fun i _ =>
    mul_nonneg (tiltedWeight_pos hν _ _).le (Real.exp_pos _).le)).trans ?_
  rw [← Fin.prod_const]
  exact (prod_univ_sum (fun _ => range (b + 1)) (fun _ t => tiltedWeight ν q t * Real.exp (y t))).symm.le

/-- Colourings of `X` that use only the colours outside `R`, with classes of size at most `b`. -/
noncomputable def v3Free (X : Finset (Fin n)) (R : Finset (Fin k)) (b : ℕ) : Finset (Fin n → Option (Fin k)) :=
  univ.filter (fun g => (∀ x, g x = none ↔ x ∉ X) ∧ (∀ i ∈ R, v3Cls g i = ∅) ∧ ∀ i, (v3Cls g i).card ≤ b)

/-- Weighted sum over the free part. -/
theorem v3_free_sum {X : Finset (Fin n)} {R : Finset (Fin k)} {a b x : ℕ} {q ν Y : ℝ} (hν : 0 < ν)
    (E : Finset (Finset (Fin n))) (hEa : ∀ L ∈ E, L.card ≤ a) (hEd : Set.PairwiseDisjoint (E : Set (Finset (Fin n))) id)
    (hx : (E.biUnion id).card ≤ x) (hxX : x < X.card)
    (hY : ∑ t ∈ range (b + 1), tiltedWeight ν q t * Real.exp (E.card * ∑ h ∈ Icc 2 a, (a.choose h : ℝ) *
      (Real.exp (q * (h.choose 2 : ℝ)) * ((t.descFactorial h : ℝ) / ((X.card : ℝ) - x) ^ h))) ≤ Y) :
    ∑ g ∈ v3Free X R b, Real.exp (-q * ((∑ i, (v3Cls g i).card.choose 2 : ℕ) : ℝ) + q * (v3LabPairs E (v3Cls g) : ℝ)) ≤
      X.card.factorial / ν ^ X.card * Y ^ (k - R.card) := by
  let y : ℕ → ℝ := fun t => E.card * ∑ h ∈ Icc 2 a, (a.choose h : ℝ) *
      (Real.exp (q * (h.choose 2 : ℝ)) * ((t.descFactorial h : ℝ) / ((X.card : ℝ) - x) ^ h))
  have hy0 : y 0 = 0 := by
    dsimp only [y]
    rw [sum_eq_zero, mul_zero]
    intro h hh
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by have := (mem_Icc.mp hh).1; omega)]; simp
  let P : Finset (Fin k → ℕ) := (Fintype.piFinset (fun i : Fin k => if i ∈ R then {0} else range (b + 1))).filter (fun c => ∑ i, c i = X.card)
  have hsub : v3Free X R b ⊆ P.biUnion (fun c => v3PC X c) := by
    intro g hg
    obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hg).2
    have hmem : g ∈ v3PC X (fun i => (v3Cls g i).card) := mem_v3PC.mpr ⟨h1, fun _ => rfl⟩
    refine mem_biUnion.mpr ⟨fun i => (v3Cls g i).card, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, v3PC_sum hmem⟩, hmem⟩
    split_ifs with hi
    · rw [mem_singleton, h2 i hi, card_empty]
    · exact mem_range.mpr (Nat.lt_succ_of_le (h3 i))
  by_cases hk : k = 0
  · subst hk
    -- no colours: `X` would be empty, impossible since `x < X.card`
    have hempty : v3Free X R b = ∅ := by
      refine filter_eq_empty_iff.mpr fun g _ hg => ?_
      obtain ⟨z, hz⟩ := card_pos.mp (Nat.zero_lt_of_lt hxX)
      cases hgz : g z with
      | none => exact (hg.1 z).mp hgz hz
      | some i => exact i.elim0
    rw [hempty, sum_empty]
    have hY0 : 0 ≤ Y := le_trans (sum_nonneg fun t _ => mul_nonneg (tiltedWeight_pos hν _ _).le (Real.exp_pos _).le) hY
    positivity
  let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  have hprof : ∀ c ∈ P, ∑ g ∈ v3PC X c, Real.exp (-q * ((∑ i, (v3Cls g i).card.choose 2 : ℕ) : ℝ) + q * (v3LabPairs E (v3Cls g) : ℝ)) ≤
      ((X.card.factorial : ℝ) / ∏ i, ((c i).factorial : ℝ)) * Real.exp (-q * ∑ i, ((c i).choose 2 : ℝ)) * Real.exp (∑ i, y (c i)) := by
    intro c hc
    have hcs := (mem_filter.mp hc).2
    have h1 := v3PC_exp_le (X := X) (c := c) E hEa hEd hx hxX q
    have h2 : ((v3PC X c).card : ℝ) = (X.card.factorial : ℝ) / ∏ i, ((c i).factorial : ℝ) := by
      rw [eq_div_iff (prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
      exact_mod_cast v3PC_card_mul X i₀ c hcs
    have h3 : ∑ g ∈ v3PC X c, Real.exp (-q * ((∑ i, (v3Cls g i).card.choose 2 : ℕ) : ℝ) + q * (v3LabPairs E (v3Cls g) : ℝ)) =
        Real.exp (-q * ∑ i, ((c i).choose 2 : ℝ)) * ∑ g ∈ v3PC X c, ∏ L ∈ E, ∏ i, Real.exp (q * ((L ∩ v3Cls g i).card.choose 2 : ℝ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun g hg => ?_
      rw [Real.exp_add]
      congr 1
      · congr 2; push_cast; exact sum_congr rfl fun i _ => by rw [(mem_v3PC.mp hg).2 i]
      · unfold v3LabPairs; push_cast; rw [mul_sum, Real.exp_sum]
        exact prod_congr rfl fun L _ => by rw [mul_sum, Real.exp_sum]
    rw [h3, ← h2, mul_comm ((v3PC X c).card : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans_eq ?_) (Real.exp_pos _).le
    rw [mul_sum]
  have h4 : ∑ g ∈ v3Free X R b, Real.exp (-q * ((∑ i, (v3Cls g i).card.choose 2 : ℕ) : ℝ) + q * (v3LabPairs E (v3Cls g) : ℝ)) ≤
      ∑ c ∈ P, ((X.card.factorial : ℝ) / ∏ i, ((c i).factorial : ℝ)) * Real.exp (-q * ∑ i, ((c i).choose 2 : ℝ)) * Real.exp (∑ i, y (c i)) := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)).trans ?_
    rw [sum_biUnion]
    · exact sum_le_sum hprof
    · intro c _ c' _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro g h1 h2
      exact hne (funext fun i => ((mem_v3PC.mp h1).2 i).symm.trans ((mem_v3PC.mp h2).2 i))
  refine h4.trans ?_
  have h5 : ∀ c ∈ P, ((X.card.factorial : ℝ) / ∏ i, ((c i).factorial : ℝ)) * Real.exp (-q * ∑ i, ((c i).choose 2 : ℝ)) * Real.exp (∑ i, y (c i)) =
      X.card.factorial / ν ^ X.card * ∏ i, (tiltedWeight ν q (c i) * Real.exp (y (c i))) := by
    intro c hc
    have h2 := (mem_filter.mp hc).2
    unfold tiltedWeight
    rw [prod_mul_distrib, prod_mul_distrib, prod_div_distrib, prod_pow_eq_pow_sum, h2, mul_sum, Real.exp_sum, Real.exp_sum]
    field_simp
  rw [sum_congr rfl h5, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun c _ _ => prod_nonneg fun i _ =>
    mul_nonneg (tiltedWeight_pos hν _ _).le (Real.exp_pos _).le)).trans ?_
  rw [← prod_univ_sum (fun i : Fin k => if i ∈ R then {0} else range (b + 1)) (fun _ t => tiltedWeight ν q t * Real.exp (y t))]
  have h6 : ∀ i : Fin k, ∑ t ∈ (if i ∈ R then {0} else range (b + 1)), tiltedWeight ν q t * Real.exp (y t) ≤ if i ∈ R then 1 else Y := by
    intro i
    split_ifs
    · rw [sum_singleton, hy0]; simp [tiltedWeight]
    · exact hY
  refine (v3_prod_mono (fun i _ => sum_nonneg fun t _ => mul_nonneg (tiltedWeight_pos hν _ _).le (Real.exp_pos _).le) (fun i _ => h6 i)).trans_eq ?_
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

/-- The family of classes of size `a`. -/
noncomputable def v3TopSets (f : Fin n → Fin k) (a : ℕ) : Finset (Finset (Fin n)) :=
  (univ.filter (fun i => (colorClassFinset f i).card = a)).image (colorClassFinset f)

/-- Decomposition of capped colourings by their top classes. -/
theorem v3_top_decomposition {a : ℕ} {q : ℝ} (ha : 1 ≤ a) {F : Finset (Finset (Fin n))} (hF : ∀ L ∈ F, L.card = a)
    (hd : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id) :
    ∑ f ∈ (boundedColorings n k a).filter (fun f => v3TopSets f a ⊆ F),
      Real.exp (-q * ((∑ i, (colorClassFinset f i).card.choose 2 : ℕ) : ℝ) + q * (v3LabPairs F (colorClassFinset f) : ℝ)) ≤
      ∑ S ∈ F.powerset, ∑ β ∈ (univ : Finset (Fin S.card ↪ Fin k)),
        ∑ g ∈ v3Free (v3Rest S) (univ.map β) (a - 1),
          Real.exp (-q * ((∑ i, (v3Cls g i).card.choose 2 : ℕ) : ℝ) + q * (v3LabPairs (F \ S) (v3Cls g) : ℝ)) := by
  let A := (boundedColorings n k a).filter (fun f => v3TopSets f a ⊆ F)
  rw [← sum_fiberwise_of_maps_to (s := A) (t := F.powerset) (g := fun f => v3TopSets f a) (fun f hf => mem_powerset.mpr (mem_filter.mp hf).2)]
  refine sum_le_sum fun S hS => ?_
  have hSF := mem_powerset.mp hS
  let good : (Fin S.card ↪ Fin k) → (Fin n → Fin k) → Prop := fun β f => ∀ t, colorClassFinset f (β t) = (S.equivFin.symm t).1
  have hne : ∀ L ∈ F, L.Nonempty := fun L hL => card_pos.mp (by rw [hF L hL]; exact ha)
  have hmemc : ∀ (f : Fin n → Fin k) (i : Fin k) (x : Fin n), x ∈ colorClassFinset f i ↔ f x = i := fun f i x => by simp [colorClassFinset]
  have hex : ∀ f ∈ A.filter (fun f => v3TopSets f a = S), ∃ β, good β f := by
    intro f hf
    have hT := (mem_filter.mp hf).2
    have h1 : ∀ t : Fin S.card, ∃ i, colorClassFinset f i = (S.equivFin.symm t).1 := by
      intro t
      have h2 : (S.equivFin.symm t).1 ∈ v3TopSets f a := hT ▸ (S.equivFin.symm t).2
      obtain ⟨i, _, h⟩ := Finset.mem_image.mp h2
      exact ⟨i, h⟩
    choose β hβ using h1
    refine ⟨⟨β, fun t t' h => ?_⟩, hβ⟩
    have h2 : (S.equivFin.symm t).1 = (S.equivFin.symm t').1 := by rw [← hβ t, ← hβ t', h]
    exact S.equivFin.symm.injective (Subtype.ext h2)
  let w : (Fin n → Fin k) → ℝ := fun f => Real.exp (-q * ((∑ i, (colorClassFinset f i).card.choose 2 : ℕ) : ℝ) + q * (v3LabPairs F (colorClassFinset f) : ℝ))
  have hstep1 : ∑ f ∈ A.filter (fun f => v3TopSets f a = S), w f ≤
      ∑ β ∈ (univ : Finset (Fin S.card ↪ Fin k)), ∑ f ∈ (A.filter (fun f => v3TopSets f a = S)).filter (good β), w f := by
    simp_rw [sum_filter (good _)]
    rw [sum_comm]
    refine sum_le_sum fun f hf => ?_
    obtain ⟨β, hβ⟩ := hex f hf
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun β => if good β f then w f else 0)
      (fun β _ => by split_ifs <;> first | exact (Real.exp_pos _).le | exact le_rfl) (mem_univ β))
    rw [ite_eq_left hβ]
  refine hstep1.trans (sum_le_sum fun β _ => ?_)
  let G : (Fin n → Fin k) → (Fin n → Option (Fin k)) := fun f x => if x ∈ v3Rest S then some (f x) else none
  -- structure of a colouring in the fibre
  have hcls : ∀ f ∈ (A.filter (fun f => v3TopSets f a = S)).filter (good β),
      (∀ i ∈ univ.map β, v3Cls (G f) i = ∅ ∧ colorClassFinset f i ∈ S) ∧
      (∀ i ∉ univ.map β, v3Cls (G f) i = colorClassFinset f i ∧ (colorClassFinset f i).card ≤ a - 1 ∧
        ∀ L ∈ S, L ∩ colorClassFinset f i = ∅) := by
    intro f hf
    obtain ⟨hf1, hg⟩ := mem_filter.mp hf
    obtain ⟨hfA, hT⟩ := mem_filter.mp hf1
    have hb : ∀ i, (colorClassFinset f i).card ≤ a := (mem_filter.mp (mem_filter.mp hfA).1).2
    have hLcol : ∀ L ∈ S, ∃ t, colorClassFinset f (β t) = L := fun L hL => ⟨S.equivFin ⟨L, hL⟩, by rw [hg]; simp⟩
    constructor
    · intro i hi
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hi
      have h1 : colorClassFinset f (β t) ∈ S := by rw [hg]; exact (S.equivFin.symm t).2
      refine ⟨?_, h1⟩
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have hx1 := mem_v3Cls.mp hx
      dsimp only [G] at hx1
      split_ifs at hx1 with hxr
      · have h2 : f x = β t := Option.some_injective _ hx1
        exact (mem_v3Rest.mp hxr) _ h1 ((hmemc f _ x).mpr h2)
    · intro i hi
      have h2 : ∀ L ∈ S, L ∩ colorClassFinset f i = ∅ := by
        intro L hL
        obtain ⟨t, ht⟩ := hLcol L hL
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        rw [← ht, hmemc] at hx1
        rw [hmemc] at hx2
        exact hi (Finset.mem_map.mpr ⟨t, mem_univ _, hx1.symm.trans hx2⟩)
      refine ⟨?_, ?_, h2⟩
      · ext x
        rw [mem_v3Cls, hmemc]
        dsimp only [G]
        constructor
        · intro hx
          split_ifs at hx
          exact Option.some_injective _ hx
        · intro hx
          have hxr : x ∈ v3Rest S := mem_v3Rest.mpr fun L hL hxL => by
            have : x ∈ L ∩ colorClassFinset f i := mem_inter.mpr ⟨hxL, (hmemc f i x).mpr hx⟩
            rw [h2 L hL] at this
            exact absurd this (notMem_empty x)
          rw [ite_eq_left hxr, hx]
      · by_contra hneg
        have hca : (colorClassFinset f i).card = a := by have := hb i; omega
        have h3 : colorClassFinset f i ∈ S := hT ▸ mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hca⟩)
        have h4 := h2 _ h3
        rw [inter_self] at h4
        rw [h4, card_empty] at hca; omega
  have hinj : Set.InjOn G ((A.filter (fun f => v3TopSets f a = S)).filter (good β) : Set (Fin n → Fin k)) := by
    intro f hf f' hf' h
    have hg := (mem_filter.mp hf).2
    have hg' := (mem_filter.mp hf').2
    funext x
    by_cases hx : x ∈ v3Rest S
    · have := congrFun h x
      dsimp only [G] at this
      rw [ite_eq_left hx, ite_eq_left hx] at this
      exact Option.some_injective _ this
    · rw [mem_v3Rest] at hx
      push Not at hx
      obtain ⟨L, hL, hxL⟩ := hx
      have h1 : (S.equivFin.symm (S.equivFin ⟨L, hL⟩)).1 = L := by simp
      have h2 := hg (S.equivFin ⟨L, hL⟩)
      have h3 := hg' (S.equivFin ⟨L, hL⟩)
      rw [h1] at h2 h3
      rw [(hmemc f _ x).mp (h2 ▸ hxL), (hmemc f' _ x).mp (h3 ▸ hxL)]
  have hweight : ∀ f ∈ (A.filter (fun f => v3TopSets f a = S)).filter (good β), w f =
      Real.exp (-q * ((∑ i, (v3Cls (G f) i).card.choose 2 : ℕ) : ℝ) + q * (v3LabPairs (F \ S) (v3Cls (G f)) : ℝ)) := by
    intro f hf
    obtain ⟨h1, h2⟩ := hcls f hf
    have hR : ∀ i ∈ univ.map β, (colorClassFinset f i).card = a := fun i hi => hF _ (hSF (h1 i hi).2)
    have e1 : (∑ i, (colorClassFinset f i).card.choose 2) = (∑ i, (v3Cls (G f) i).card.choose 2) + S.card * a.choose 2 := by
      rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ univ.map β) (fun i => (colorClassFinset f i).card.choose 2),
        ← sum_filter_add_sum_filter_not univ (fun i => i ∈ univ.map β) (fun i => (v3Cls (G f) i).card.choose 2)]
      rw [sum_congr rfl (g := fun _ => a.choose 2) (fun i hi => by rw [hR i (mem_filter.mp hi).2]), sum_const, smul_eq_mul,
        sum_eq_zero (s := univ.filter (fun i => i ∈ univ.map β)) (f := fun i => (v3Cls (G f) i).card.choose 2)
          (fun i hi => by rw [(h1 i (mem_filter.mp hi).2).1]; simp)]
      rw [sum_congr rfl (s₁ := univ.filter (fun i => ¬ i ∈ univ.map β)) (g := fun i => (v3Cls (G f) i).card.choose 2)
        (fun i hi => by rw [(h2 i (mem_filter.mp hi).2).1])]
      have hc : (univ.filter (fun i => i ∈ univ.map β)).card = S.card := by
        rw [filter_mem_eq_inter, univ_inter, card_map, card_univ, Fintype.card_fin]
      rw [hc]; ring
    have e2 : v3LabPairs F (colorClassFinset f) = v3LabPairs (F \ S) (v3Cls (G f)) + S.card * a.choose 2 := by
      unfold v3LabPairs
      rw [← sum_sdiff hSF]
      congr 1
      · refine sum_congr rfl fun L hL => sum_congr rfl fun i _ => ?_
        obtain ⟨hL1, hL2⟩ := Finset.mem_sdiff.mp hL
        by_cases hi : i ∈ univ.map β
        · have h3 : L ∩ colorClassFinset f i = ∅ := disjoint_iff_inter_eq_empty.mp
            (hd hL1 (hSF (h1 i hi).2) (fun h => hL2 (h ▸ (h1 i hi).2)))
          rw [h3, (h1 i hi).1]; simp
        · rw [(h2 i hi).1]
      · refine sum_const_nat fun L hL => ?_
        obtain ⟨t, ht⟩ : ∃ t, colorClassFinset f (β t) = L := ⟨S.equivFin ⟨L, hL⟩, by rw [(mem_filter.mp hf).2]; simp⟩
        rw [sum_eq_single (β t)]
        · rw [ht, inter_self, hF L (hSF hL)]
        · intro i _ hi
          by_cases hi' : i ∈ univ.map β
          · have h3 : L ∩ colorClassFinset f i = ∅ := by
              refine disjoint_iff_inter_eq_empty.mp (hd (hSF hL) (hSF (h1 i hi').2) fun h => hi ?_)
              obtain ⟨x, hx⟩ := hne L (hSF hL)
              have hx1 := (hmemc f _ x).mp (ht ▸ hx)
              have hx2 := (hmemc f _ x).mp (h ▸ hx)
              exact hx2.symm.trans hx1
            rw [h3]; simp
          · rw [(h2 i hi').2.2 L hL]; simp
        · intro h; exact absurd (mem_univ _) h
    dsimp only [w]
    rw [e1, e2]; congr 1; push_cast; ring
  rw [sum_congr rfl hweight, ← sum_image hinj (f := fun g => Real.exp (-q * ((∑ i, (v3Cls g i).card.choose 2 : ℕ) : ℝ) + q * (v3LabPairs (F \ S) (v3Cls g) : ℝ)))]
  refine sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) (fun _ _ _ => (Real.exp_pos _).le)
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨h1, h2⟩ := hcls f hf
  refine mem_filter.mpr ⟨mem_univ _, fun x => ?_, fun i hi => (h1 i hi).1, fun i => ?_⟩
  · dsimp only [G]; split_ifs with hx <;> simp [hx]
  · by_cases hi : i ∈ univ.map β
    · rw [(h1 i hi).1]; simp
    · rw [(h2 i hi).1]; exact (h2 i hi).2.1

/-- The weighted sum of all capped colourings in terms of the family potential. -/
theorem v3_capped_sum {n k a : ℕ} {q : ℝ} (ha : 2 ≤ a) {F : Finset (Finset (Fin n))} (hF : ∀ L ∈ F, L.card = a)
    (hd : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id) (hFk : F.card < k) (hFn : 2 * (F.card * a) < n)
    (hs : ∀ r ≤ F.card, ((n - a * r : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) < ((a - 1 : ℕ) : ℝ))
    (hY : ∀ r ≤ F.card, ∀ ν, ν = v3SaddleNu (a - 1) q (((n - a * r : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) →
      (∑ t ∈ range (a - 1 + 1), tiltedWeight ν q t * Real.exp (((F.card - r : ℕ) : ℝ) * ∑ h ∈ Icc 2 a, (a.choose h : ℝ) *
        (Real.exp (q * (h.choose 2 : ℝ)) * ((t.descFactorial h : ℝ) / (((n - a * r : ℕ) : ℝ) - (F.card * a : ℕ)) ^ h)))) ^ (k - r) ≤
      3 * tiltedZ (a - 1) ν q ^ (k - r)) :
    ∑ f ∈ (boundedColorings n k a).filter (fun f => v3TopSets f a ⊆ F),
      Real.exp (-q * ((∑ i, (colorClassFinset f i).card.choose 2 : ℕ) : ℝ) + q * (v3LabPairs F (colorClassFinset f) : ℝ)) ≤
      3 * k.factorial * ∑ S ∈ F.powerset, Real.exp (v3SInt (a - 1) q (n - a * S.card) (k - S.card)) := by
  refine (v3_top_decomposition (by omega) hF hd).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun S hS => ?_
  have hSF := mem_powerset.mp hS
  have hr := card_le_card hSF
  set r := S.card with hrdef
  have hX : (v3Rest S).card = n - a * r := v3Rest_card hSF hF hd
  have hra : a * r ≤ F.card * a := by rw [mul_comm a r]; exact Nat.mul_le_mul_right _ hr
  have hv0 : 0 < n - a * r := by omega
  have hl0 : 0 < k - r := by omega
  have hsub : F \ S ⊆ F := Finset.sdiff_subset
  have hcard : (F \ S).card = F.card - r := card_sdiff_of_subset hSF
  have hs0 : 0 < ((n - a * r : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) := div_pos (Nat.cast_pos.mpr hv0) (Nat.cast_pos.mpr hl0)
  have hA1 : 1 ≤ a - 1 := by omega
  obtain ⟨hν, _⟩ := v3SaddleNu_spec hA1 q hs0 (hs r hr)
  set ν := v3SaddleNu (a - 1) q (((n - a * r : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) with hνdef
  have hbeta : ∀ β : Fin r ↪ Fin k, ∑ g ∈ v3Free (v3Rest S) (univ.map β) (a - 1),
      Real.exp (-q * ((∑ i, (v3Cls g i).card.choose 2 : ℕ) : ℝ) + q * (v3LabPairs (F \ S) (v3Cls g) : ℝ)) ≤
      (n - a * r).factorial / ν ^ (n - a * r) * (3 * tiltedZ (a - 1) ν q ^ (k - r)) := by
    intro β
    have h1 := v3_free_sum (X := v3Rest S) (R := univ.map β) (a := a) (b := a - 1) (x := F.card * a) (q := q) hν (F \ S)
      (fun L hL => (hF L (hsub hL)).le) (fun L hL L' hL' h => hd (hsub hL) (hsub hL') h)
      (by rw [v3_family_union_card hsub hF hd]; exact Nat.mul_le_mul_right _ (card_le_card hsub))
      (by rw [hX]; omega) le_rfl
    rw [card_map, card_univ, Fintype.card_fin, hX, hcard] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hY r hr ν rfl) (by positivity))
  refine (sum_le_card_nsmul _ _ _ (fun β _ => hbeta β)).trans_eq ?_
  rw [nsmul_eq_mul, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hk : ((k - r).factorial : ℝ) * (k.descFactorial r : ℝ) = k.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial (show r ≤ k by omega)
  have hZ := tiltedZ_pos (a - 1) hν q
  have hf1 : (0 : ℝ) < (n - a * r).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf2 : (0 : ℝ) < (k - r).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hS : Real.exp (v3SInt (a - 1) q (n - a * r) (k - r)) =
      (n - a * r).factorial / (k - r).factorial * tiltedZ (a - 1) ν q ^ (k - r) / ν ^ (n - a * r) := by
    unfold v3SInt v3Legendre
    dsimp only
    rw [← hνdef, Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hf1, Real.exp_log hf2,
      Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hZ, Real.exp_log hν]
    ring
  rw [hS, ← hk]; field_simp

end ChiGnpE2E
