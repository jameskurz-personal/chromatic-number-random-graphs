module

public import ChiGnpE2E.V3CorrPairSum
import Mathlib.Tactic

/-!
# Near Pairs in the Second Moment (`V3CorrNearPart`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The last part of Lemma 15.4 of Paper 13 v4. A matching `M` and a coloring `f` of the uncovered vertices
give a partition of all vertices (`exists_part`). The colorings with a given partition are counted by
`(k - |M|)!`, and the labels are recovered from their sizes, so the weighted sum over near pairs is at most
`e^{L⁴}` times the sum of `V3CorrNear.seamNear` (`near_fix`).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- The partition formed by labels and classes. -/
theorem exists_part (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p)
    {f : Fin (k - M.card) → Finset (Fin n)} (H : ColF n k p M f) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin n)), P.parts = famOf M f := by
  have F := S.fam_all hM H.blk H.hi
  have hne : ∀ A ∈ famOf M f, A.Nonempty := fun A hA => by
    rcases Finset.mem_union.mp hA with h | h
    · refine Finset.card_pos.mp ?_
      have := (S.lab_loc (lab_of_mem ((mem_matchingsIn_iff.mp hM).1 h))).2.2.2.2; omega
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
      refine Finset.card_pos.mp ?_
      have h1 := H.lo c
      have h2 := S.s_bounds.1
      have h3 := S.s0_big
      have : (0 : ℝ) < ((f c).card : ℝ) := by linarith
      exact_mod_cast this
  refine ⟨⟨famOf M f, ?_, ?_, ?_⟩, rfl⟩
  · exact Finset.supIndep_iff_pairwiseDisjoint.mpr F.dis
  · refine Finset.eq_univ_iff_forall.mpr fun x => ?_
    rw [Finset.mem_sup]
    by_cases hx : x ∈ Vm M
    · obtain ⟨c, hc⟩ := H.blk.cov x hx
      exact ⟨f c, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hc⟩
    · have : x ∈ matchingVerts M := by
        by_contra h; exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp this
      exact ⟨A, Finset.mem_union_left _ hA, hxA⟩
  · intro h
    exact Finset.not_nonempty_empty (hne _ h)

/-- The chosen partition. -/
noncomputable def ptn (n k : ℕ) (M : Finset (Finset (Fin n))) (f : Fin (k - M.card) → Finset (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  if h : ∃ P : Finpartition (Finset.univ : Finset (Fin n)), P.parts = famOf M f then h.choose else ⊤

theorem ptn_parts (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p)
    {f : Fin (k - M.card) → Finset (Fin n)} (H : ColF n k p M f) : (ptn n k M f).parts = famOf M f := by
  have h := S.exists_part hM H
  unfold ptn; rw [dite_eq_left h]; exact h.choose_spec

theorem lab_big (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p) {A : Finset (Fin n)} (hA : A ∈ M) :
    cap n p < A.card := by
  have := (S.lab_loc (lab_of_mem ((mem_matchingsIn_iff.mp hM).1 hA))).2.2.2.1
  have := S.a_nat
  unfold cap; omega

/-- The labels are the parts larger than the cap. -/
theorem labels_of (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p)
    {f : Fin (k - M.card) → Finset (Fin n)} (H : ColF n k p M f) :
    (famOf M f).filter (fun A => cap n p < A.card) = M := by
  ext A; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Finset.mem_union.mp h1 with h | h
    · exact h
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
      exact absurd (H.hi c) (not_le.mpr h2)
  · exact fun h => ⟨Finset.mem_union_left _ h, S.lab_big hM h⟩

theorem classes_of (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p)
    {f : Fin (k - M.card) → Finset (Fin n)} (H : ColF n k p M f) :
    famOf M f \ M = Finset.univ.image f := by
  ext A; simp only [Finset.mem_sdiff, famOf, Finset.mem_union]
  constructor
  · rintro ⟨h | h, h2⟩
    · exact absurd h h2
    · exact h
  · intro h
    refine ⟨Or.inr h, fun h2 => ?_⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
    exact absurd (H.hi c) (not_le.mpr (S.lab_big hM h2))

theorem hcm_inj (S : SZ n k p) {M : Finset (Finset (Fin n))} {f : Fin (k - M.card) → Finset (Fin n)}
    (H : ColF n k p M f) : Function.Injective f := by
  intro c d h
  by_contra hne
  have h1 := H.blk.dis c d hne
  have h2 : (f c).Nonempty := by
    refine Finset.card_pos.mp ?_
    have h1 := H.lo c
    have h2 := S.s_bounds.1
    have h3 := S.s0_big
    have : (0 : ℝ) < ((f c).card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ := h2
  exact Finset.disjoint_left.mp h1 hx (h ▸ hx)

/-- The partitions satisfy the hypotheses of the near count. -/
theorem ptn_near (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p)
    {f : Fin (k - M.card) → Finset (Fin n)} (hf : f ∈ HCM n k p M) :
    NearClass k (v3ACut n p) (v3q p) (1 - 1 / 10 ^ 6) (ptn n k M f) := by
  have H := S.hcm_facts hM hf
  have hp := S.ptn_parts hM H
  have HO := S.hist_ok hM
  refine HO.near _ (by rw [hp]; exact Finset.subset_union_left) fun i => ?_
  rw [hp, S.classes_of hM H]
  have h1 : ((Finset.univ.image f).filter fun A => A.card = i) = (Finset.univ.filter fun c => (f c).card = i).image f := by
    ext A; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨c, rfl⟩, h⟩; exact ⟨c, h, rfl⟩
    · rintro ⟨c, h, rfl⟩; exact ⟨⟨c, rfl⟩, h⟩
  rw [h1, Finset.card_image_of_injective _ (S.hcm_inj H)]
  obtain ⟨-, -, -, h4, h5⟩ := (Finset.mem_filter.mp hf).2
  by_cases hi : i ∈ Finset.Icc 1 (cap n p)
  · exact h5 i hi
  · have h6 : hm n k p M i = 0 := by
      by_contra h
      obtain ⟨a, b⟩ := HO.supp i h
      have h2 := S.s_bounds.1
      have h3 := S.s0_big
      have : (1 : ℝ) ≤ i := by linarith
      exact hi (Finset.mem_Icc.mpr ⟨by exact_mod_cast this, b⟩)
    rw [h6, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun c _ h => hi (h ▸ h4 c)

/-- The number of colorings with a given partition. -/
theorem fibre_le (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ((HCM n k p M).filter fun f => ptn n k M f = P).card ≤ (k - M.card).factorial := by
  by_cases hne : ((HCM n k p M).filter fun f => ptn n k M f = P).Nonempty
  · obtain ⟨f₀, hf₀⟩ := hne
    obtain ⟨hf₀, hP⟩ := Finset.mem_filter.mp hf₀
    have H₀ := S.hcm_facts hM hf₀
    rw [← histColorings_unordered_fiber_card (Vm M) (Finset.Icc 1 (cap n p)) (hm n k p M) (by simp) f₀ hf₀]
    refine Finset.card_le_card fun f hf => ?_
    obtain ⟨hf, hPf⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨hf, ?_⟩
    have H := S.hcm_facts hM hf
    rw [← S.classes_of hM H, ← S.classes_of hM H₀, ← S.ptn_parts hM H, ← S.ptn_parts hM H₀, hP, hPf]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- **The weighted sum over near colorings.** For nonnegative `F` on partitions. -/
theorem near_fix (S : SZ n k p) (𝒬 : Finset (Finpartition (Finset.univ : Finset (Fin n))))
    {F : Finpartition (Finset.univ : Finset (Fin n)) → ℝ} (hF : ∀ P, 0 ≤ F P) :
    ∑ M ∈ Mt n p, wt n k p M * avM n k p M (fun f => ((1 - p) ^ (coloringEdges f).card)⁻¹
        * (if ptn n k M f ∈ 𝒬 then F (ptn n k M f) else 0))
      ≤ Real.exp (v3L n ^ 4) * ∑ P ∈ 𝒬, F P := by
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  set X := Real.exp (v3L n ^ 4) with hX
  have hX0 : 0 < X := Real.exp_pos _
  -- one matching
  have one : ∀ M ∈ Mt n p, wt n k p M * avM n k p M (fun f => ((1 - p) ^ (coloringEdges f).card)⁻¹
        * (if ptn n k M f ∈ 𝒬 then F (ptn n k M f) else 0))
      ≤ X * ∑ P ∈ 𝒬, (if P.parts.filter (fun A => cap n p < A.card) = M then F P else 0) := by
    intro M hM
    obtain ⟨hne, hcnt⟩ := S.hcm_count hM
    have hfac : (0 : ℝ) < (((k - M.card).factorial : ℕ) : ℝ) := by exact_mod_cast (k - M.card).factorial_pos
    have hc : (0 : ℝ) < ((HCM n k p M).card : ℝ) := by exact_mod_cast hne.card_pos
    set G : Finpartition (Finset.univ : Finset (Fin n)) → ℝ := fun P => if P ∈ 𝒬 then F P else 0 with hG
    have hG0 : ∀ P, 0 ≤ G P := fun P => by simp only [hG]; split_ifs; exacts [hF P, le_rfl]
    have s1 : wt n k p M * avM n k p M (fun f => ((1 - p) ^ (coloringEdges f).card)⁻¹ * G (ptn n k M f))
        ≤ (X / (((k - M.card).factorial : ℕ) : ℝ)) * ∑ f ∈ HCM n k p M, G (ptn n k M f) := by
      unfold avM avgHC
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun f hf => ?_
      have h2 := hcnt f hf
      have h3 : (0 : ℝ) < (1 - p) ^ (coloringEdges f).card := pow_pos h1p _
      have h4 := hG0 (ptn n k M f)
      have h5 : wt n k p M * ((1 - p) ^ (coloringEdges f).card)⁻¹ / ((HCM n k p M).card : ℝ)
          ≤ X / (((k - M.card).factorial : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hc hfac, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ h3]
        linarith
      calc _ = (wt n k p M * ((1 - p) ^ (coloringEdges f).card)⁻¹ / ((HCM n k p M).card : ℝ)) * G (ptn n k M f) := by
            unfold HCM; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 h4
    refine s1.trans ?_
    -- group by partition
    have s2 : ∑ f ∈ HCM n k p M, G (ptn n k M f) ≤ ∑ P ∈ 𝒬,
        (((k - M.card).factorial : ℕ) : ℝ) * (if P.parts.filter (fun A => cap n p < A.card) = M then F P else 0) := by
      have e1 : ∑ f ∈ HCM n k p M, G (ptn n k M f) = ∑ f ∈ (HCM n k p M).filter (fun f => ptn n k M f ∈ 𝒬),
          F (ptn n k M f) := by rw [Finset.sum_filter]
      rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := fun f => ptn n k M f) (t := 𝒬)
        fun f hf => (Finset.mem_filter.mp hf).2]
      refine Finset.sum_le_sum fun P hP => ?_
      set Fb := ((HCM n k p M).filter fun f => ptn n k M f ∈ 𝒬).filter fun f => ptn n k M f = P with hFb
      have e2 : ∑ f ∈ Fb, F (ptn n k M f) = (Fb.card : ℝ) * F P := by
        rw [Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2], Finset.sum_const, nsmul_eq_mul]
      rw [e2]
      by_cases hFe : Fb.Nonempty
      · obtain ⟨f, hf⟩ := hFe
        obtain ⟨hf1, hf2⟩ := Finset.mem_filter.mp hf
        have hf0 := (Finset.mem_filter.mp hf1).1
        have H := S.hcm_facts hM hf0
        have hlab : P.parts.filter (fun A => cap n p < A.card) = M := by
          rw [← hf2, S.ptn_parts hM H, S.labels_of hM H]
        rw [ite_eq_left hlab]
        refine mul_le_mul_of_nonneg_right ?_ (hF P)
        have : Fb ⊆ (HCM n k p M).filter fun f => ptn n k M f = P := fun f hf => by
          obtain ⟨a, b⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a).1, b⟩
        exact_mod_cast (Finset.card_le_card this).trans (S.fibre_le hM P)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFe, Finset.card_empty, Nat.cast_zero, zero_mul]
        exact mul_nonneg hfac.le (by split_ifs; exacts [hF P, le_rfl])
    rw [← Finset.mul_sum] at s2
    calc _ ≤ (X / (((k - M.card).factorial : ℕ) : ℝ)) * ((((k - M.card).factorial : ℕ) : ℝ)
          * ∑ P ∈ 𝒬, (if P.parts.filter (fun A => cap n p < A.card) = M then F P else 0)) := by gcongr
      _ = _ := by field_simp
  refine (Finset.sum_le_sum one).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => ?_) hX0.le
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact hF P

end SZ

end ChiGnpE2E.Corr
