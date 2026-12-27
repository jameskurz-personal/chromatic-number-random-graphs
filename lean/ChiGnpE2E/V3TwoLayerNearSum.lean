module

public import ChiGnpE2E.V3TwoLayerSetup
public import ChiGnpE2E.V3TwoLayerSecondMoment
public import ChiGnpE2E.V3TwoLayerNearPairs
import Mathlib.Tactic

/-!
# Two-Layer Nearly Equal Pairs (`V3TwoLayerNearSum`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves `eq:v3-tl-near` of Section 12 of Paper 13 v3 (`v3_twoLayer_near_pairs_le`). Every full
partition `(𝒮, f)` is realized by a map `Fin n → Fin k`; a nearly equal partner is relabelled so
that it is optimally oriented towards the fixed partition; the `(k - |𝒮|)!` orderings of `f` cancel
the factorial weight; and `v3TwoLayerNear_oriented_sum_le` bounds the sum over oriented maps.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Optimal orientation of a nearly equal pair -/

/-- Total mass of overlap cells of size at least `m₂` between `σ` and `τ`. -/
noncomputable def v3TwoLayerNearSumMass {v l : ℕ} (m₂ : ℕ) (σ τ : Fin v → Fin l) : ℕ :=
  ∑ i : Fin l, ∑ j : Fin l, if m₂ ≤ overlapMatrix σ τ i j then overlapMatrix σ τ i j else 0

/-- Relabelling the second coloring permutes the columns of the overlap matrix. -/
theorem v3TwoLayerNearSum_overlap_perm {n k : ℕ} (σ τ : Fin n → Fin k) (π : Equiv.Perm (Fin k))
    (r c : Fin k) :
    overlapMatrix σ (fun w => π (τ w)) r c = overlapMatrix σ τ r (π.symm c) := by
  unfold overlapMatrix
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.eq_symm_apply]

/-- When `2 * m₂ > A₀` and all class sizes are `≤ A₀`, cells of size `≥ m₂` form a partial
matching, so any pair `(σ, τ)` whose large cells cover more than `(1 - δ) * v` vertices admits a
color permutation `π` with `isOptimalOriented δ σ (π ∘ τ)`. -/
theorem v3TwoLayerNearSum_exists_orient {v l m₂ A₀ : ℕ} {δ : ℝ}
    (h2m₂ : A₀ < 2 * m₂) (σ τ : Fin v → Fin l)
    (hσ : ∀ i : Fin l, (colorClassFinset σ i).card ≤ A₀)
    (hτ : ∀ j : Fin l, (colorClassFinset τ j).card ≤ A₀)
    (hlarge : (1 - δ) * (v : ℝ) < (v3TwoLayerNearSumMass m₂ σ τ : ℝ)) :
    ∃ π : Equiv.Perm (Fin l), isOptimalOriented δ σ (fun w => π (τ w)) := by
  have hrow_uniq : ∀ i j₁ j₂ : Fin l,
      m₂ ≤ overlapMatrix σ τ i j₁ → m₂ ≤ overlapMatrix σ τ i j₂ → j₁ = j₂ := by
    intro i j₁ j₂ h1 h2
    by_contra hne
    have hsum : overlapMatrix σ τ i j₁ + overlapMatrix σ τ i j₂ ≤ (colorClassFinset σ i).card := by
      have htot := sum_overlapMatrix_col σ τ i
      have hpair : ∑ j ∈ ({j₁, j₂} : Finset (Fin l)), overlapMatrix σ τ i j
          ≤ ∑ j : Fin l, overlapMatrix σ τ i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      rw [Finset.sum_pair hne, htot] at hpair; exact hpair
    have := hσ i; omega
  have hcol_uniq : ∀ i₁ i₂ j : Fin l,
      m₂ ≤ overlapMatrix σ τ i₁ j → m₂ ≤ overlapMatrix σ τ i₂ j → i₁ = i₂ := by
    intro i₁ i₂ j h1 h2
    by_contra hne
    have hsum : overlapMatrix σ τ i₁ j + overlapMatrix σ τ i₂ j ≤ (colorClassFinset τ j).card := by
      have htot : ∑ i : Fin l, overlapMatrix σ τ i j = (colorClassFinset τ j).card := by
        have hs : ∀ i : Fin l, overlapMatrix σ τ i j = overlapMatrix τ σ j i := fun i => by
          unfold overlapMatrix; congr 1; ext w; simp [and_comm]
        simp_rw [hs]; exact sum_overlapMatrix_col τ σ j
      have hpair : ∑ i ∈ ({i₁, i₂} : Finset (Fin l)), overlapMatrix σ τ i j
          ≤ ∑ i : Fin l, overlapMatrix σ τ i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      rw [Finset.sum_pair hne, htot] at hpair; exact hpair
    have := hτ j; omega
  let dom : Finset (Fin l) := Finset.univ.filter fun j => ∃ i : Fin l, m₂ ≤ overlapMatrix σ τ i j
  let f : Fin l → Fin l := fun j =>
    if h : ∃ i : Fin l, m₂ ≤ overlapMatrix σ τ i j then Classical.choose h else j
  have hf_spec : ∀ j ∈ dom, m₂ ≤ overlapMatrix σ τ (f j) j := by
    intro j hj
    have h : ∃ i : Fin l, m₂ ≤ overlapMatrix σ τ i j := (Finset.mem_filter.mp hj).2
    dsimp only [f]; rw [dite_eq_left h]; exact Classical.choose_spec h
  have hf_inj : Set.InjOn f (dom : Set (Fin l)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := hf_spec j₁ hj₁
    have h2 := hf_spec j₂ hj₂
    rw [heq] at h1
    exact hrow_uniq (f j₂) j₁ j₂ h1 h2
  have hcard_compl : (Finset.univ \ dom).card = (Finset.univ \ dom.image f).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injOn hf_inj]
  let e_compl : ↥(Finset.univ \ dom) ≃ ↥(Finset.univ \ dom.image f) := Finset.equivOfCardEq hcard_compl
  let g_ext : Fin l → Fin l := fun j =>
    if h : j ∈ dom then f j else (e_compl ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
  have hg_inj : Function.Injective g_ext := by
    intro j₁ j₂ h
    dsimp only [g_ext] at h
    split_ifs at h with h1 h2 h2
    · exact hf_inj h1 h2 h
    · exfalso
      have him : f j₁ ∈ dom.image f := Finset.mem_image_of_mem f h1
      have hnot := (Finset.mem_sdiff.mp (e_compl ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩).2).2
      exact hnot (h ▸ him)
    · exfalso
      have him : f j₂ ∈ dom.image f := Finset.mem_image_of_mem f h2
      have hnot := (Finset.mem_sdiff.mp (e_compl ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩).2).2
      exact hnot (h.symm ▸ him)
    · exact congrArg Subtype.val (e_compl.injective (Subtype.ext h))
  let π₀ : Equiv.Perm (Fin l) := Equiv.ofBijective g_ext (Finite.injective_iff_bijective.mp hg_inj)
  have hdiag_π₀ : v3TwoLayerNearSumMass m₂ σ τ ≤ ∑ i : Fin l, overlapMatrix σ (fun w => π₀ (τ w)) i i := by
    have hperm_diag : ∀ j : Fin l, overlapMatrix σ (fun w => π₀ (τ w)) (π₀ j) (π₀ j) = overlapMatrix σ τ (π₀ j) j := by
      intro j; unfold overlapMatrix; congr 1; ext w; simp
    have hsum_rew : ∑ i : Fin l, overlapMatrix σ (fun w => π₀ (τ w)) i i
        = ∑ j : Fin l, overlapMatrix σ τ (π₀ j) j := by
      rw [← Equiv.sum_comp π₀]; exact Finset.sum_congr rfl fun j _ => hperm_diag j
    rw [hsum_rew]
    unfold v3TwoLayerNearSumMass
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ dom
    · have hπj : π₀ j = f j := by dsimp only [π₀, g_ext]; simp [hj]
      rw [hπj]
      have hf_large : m₂ ≤ overlapMatrix σ τ (f j) j := hf_spec j hj
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f j))]
      have hrest0 : ∑ i ∈ Finset.univ.erase (f j), (if m₂ ≤ overlapMatrix σ τ i j then overlapMatrix σ τ i j else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : i ≠ f j := (Finset.mem_erase.mp hi).1
        split_ifs with hge
        · exfalso; exact hne (hcol_uniq i (f j) j hge hf_large)
        · rfl
      rw [hrest0, add_zero, ite_eq_left hf_large]
    · have hzero : ∑ i : Fin l, (if m₂ ≤ overlapMatrix σ τ i j then overlapMatrix σ τ i j else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hge
        · exfalso; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hge⟩)
        · rfl
      rw [hzero]; exact Nat.zero_le _
  let score : Equiv.Perm (Fin l) → ℕ := fun π => ∑ i : Fin l, overlapMatrix σ (fun w => π (τ w)) i i
  obtain ⟨π_opt, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin l))) score ⟨1, Finset.mem_univ _⟩
  refine ⟨π_opt, ?_, ?_⟩
  · have hge : v3TwoLayerNearSumMass m₂ σ τ ≤ score π_opt := hdiag_π₀.trans (hmax π₀ (Finset.mem_univ _))
    have hmv : movedVertices σ (fun w => π_opt (τ w)) 1 = v - score π_opt := by
      unfold movedVertices score; simp only [Equiv.Perm.one_apply]
    have hscore_le : score π_opt ≤ v := by
      dsimp only [score]
      calc ∑ i : Fin l, overlapMatrix σ (fun w => π_opt (τ w)) i i
          ≤ ∑ i : Fin l, ∑ j : Fin l, overlapMatrix σ (fun w => π_opt (τ w)) i j :=
            Finset.sum_le_sum fun i _ => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = v := by simp_rw [sum_overlapMatrix_col]; exact sum_card_colorClassFinset σ
    rw [hmv, Nat.cast_sub hscore_le]
    have hgeR : (v3TwoLayerNearSumMass m₂ σ τ : ℝ) ≤ (score π_opt : ℝ) := by exact_mod_cast hge
    linarith only [hlarge, hgeR]
  · intro i j
    by_cases hij : i = j
    · subst hij; exact le_rfl
    · let π' : Equiv.Perm (Fin l) := Equiv.swap i j * π_opt
      have hle := hmax π' (Finset.mem_univ _)
      dsimp only [score] at hle
      have hsplit : ∀ f : Fin l → ℕ,
          ∑ r : Fin l, f r = f i + f j + ∑ r ∈ (Finset.univ.erase i).erase j, f r := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩), add_assoc]
      rw [hsplit, hsplit] at hle
      have hperm' : ∀ r c : Fin l, overlapMatrix σ (fun w => π' (τ w)) r c
          = overlapMatrix σ (fun w => π_opt (τ w)) r ((Equiv.swap i j).symm c) := fun r c =>
        v3TwoLayerNearSum_overlap_perm σ (fun w => π_opt (τ w)) (Equiv.swap i j) r c
      have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, overlapMatrix σ (fun w => π' (τ w)) r r
          = ∑ r ∈ (Finset.univ.erase i).erase j, overlapMatrix σ (fun w => π_opt (τ w)) r r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        exact (hperm' r r).trans (by rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hri hrj])
      have hi_eq : overlapMatrix σ (fun w => π' (τ w)) i i = overlapMatrix σ (fun w => π_opt (τ w)) i j :=
        (hperm' i i).trans (by rw [Equiv.symm_swap, Equiv.swap_apply_left])
      have hj_eq : overlapMatrix σ (fun w => π' (τ w)) j j = overlapMatrix σ (fun w => π_opt (τ w)) j i :=
        (hperm' j j).trans (by rw [Equiv.symm_swap, Equiv.swap_apply_right])
      rw [hrest, hi_eq, hj_eq] at hle
      omega

/-- Relabelling the colors does not change the set of monochromatic pairs. -/
theorem v3TwoLayerNearSum_monoEdges_perm {n k : ℕ} (τ : Fin n → Fin k) (π : Equiv.Perm (Fin k)) :
    monoEdges (fun w => π (τ w)) = monoEdges τ := by
  have hc : ∀ j : Fin k, colorClassFinset (fun w => π (τ w)) j = colorClassFinset τ (π.symm j) := by
    intro j; ext w
    simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  ext e
  simp only [monoEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, hc]
  exact ⟨fun ⟨j, h⟩ => ⟨π.symm j, h⟩, fun ⟨j, h⟩ => ⟨π j, by rwa [Equiv.symm_apply_apply]⟩⟩

/-- Color classes of a relabelled coloring. -/
theorem v3TwoLayerNearSum_class_perm {n k : ℕ} (τ : Fin n → Fin k) (π : Equiv.Perm (Fin k))
    (j : Fin k) :
    colorClassFinset (fun w => π (τ w)) j = colorClassFinset τ (π.symm j) := by
  ext w
  simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩

/-! ### Part 2: Full partitions as maps -/

/-- Labels of a two-layer matching have size `a` or `a - 1`. -/
theorem v3TwoLayerNearSum_label_card {n a m_cap : ℕ} {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n a m_cap) {U : Finset (Fin n)} (hU : U ∈ 𝒮) :
    U.card = a ∨ U.card = a - 1 := by
  have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp h𝒮).1 hU
  rcases Finset.mem_union.mp h1 with h | h
  · exact Or.inl (Finset.mem_powersetCard.mp h).2
  · exact Or.inr (Finset.mem_powersetCard.mp h).2

/-- Real arithmetic behind `v3TwoLayerNearSum_numerics`: `L = log n`, `ℓ = log k`, `s = n / k`. -/
theorem v3TwoLayerNearSum_arith {L H Λ s s₀ q q' ℓ R : ℝ} {a iₗ : ℕ}
    (hL : (10 : ℝ) ^ 110 ≤ L) (hH1 : (10 : ℝ) ^ 100 ≤ H) (hH2 : 100 * Real.log L ≤ H)
    (hH3 : H ≤ L / 2) (hs_hi : s₀ ≤ 2 * H * L)
    (hl_lo : L - 3 * Real.log L ≤ Λ)
    (ha_hi : (a : ℝ) ≤ s₀ + 2 * H + 4) (hs0_eq : s₀ = 2 * H * Λ)
    (hb1 : -1 ≤ s - s₀) (hb2 : s - s₀ ≤ 1) (hq_eq : q * H = 1) (hq_pos : 0 < q)
    (hq1 : -(1 / (10 ^ 10 * L ^ 2)) ≤ q' - q) (hq2 : q' - q ≤ 1 / (10 ^ 10 * L ^ 2))
    (hℓ : ℓ = Λ + R) (hR1 : R ≤ s₀ / s - 1) (hR2 : -R ≤ s / s₀ - 1) (hs_pos : 0 < s)
    (hILo : s - 10 * Real.sqrt (H * L) - 1 ≤ (iₗ : ℝ))
    (hexpk : 0 ≤ ℓ * (1 / 100) → ∀ m : ℕ,
      (ℓ * (1 / 100)) ^ m / (m.factorial : ℝ) ≤ Real.exp (ℓ * (1 / 100))) :
    (10 ^ 5 ≤ ℓ ∧ 10 ^ 4 ≤ s) ∧
    ((a : ℝ) ≤ (1 + 1 / 10000 : ℝ) * s ∧ (a : ℝ) ≤ Real.exp (ℓ * (1 / 100))) ∧
    (0 < q' ∧ q' ≤ 1 / 10000 ∧ 2 * ℓ - 1 / 100 ≤ q' * s ∧ q' * s ≤ 2 * ℓ + 1 / 100) ∧
    (∀ i : ℕ, iₗ ≤ i → i ≤ a → q' * |(i : ℝ) - s| ≤ (1 / 10000 : ℝ) * ℓ) := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hH_pos : 0 < H := lt_of_lt_of_le (by norm_num) hH1
  have hP_L : (10 : ℝ) ^ 100 * L ≤ H * L := mul_le_mul_of_nonneg_right hH1 hL_pos.le
  have hP_H : (10 : ℝ) ^ 110 * H ≤ H * L := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hL hH_pos.le
  have hP_hi : H * L ≤ L / 2 * L := mul_le_mul_of_nonneg_right hH3 hL_pos.le
  have hΛ : 197 / 200 * L ≤ Λ := by linarith only [hl_lo, hH2, hH3]
  have hs0_lo : 197 / 100 * (H * L) ≤ s₀ := by
    have h := mul_le_mul_of_nonneg_left hΛ hH_pos.le
    linarith only [h, hs0_eq]
  have hs0_hi : s₀ ≤ 2 * (H * L) := by linarith only [hs_hi]
  have hs0_big : (10 : ℝ) ^ 100 ≤ s₀ := by
    linarith only [hs0_lo, hP_L, hL]
  have hs_big : (10 : ℝ) ^ 99 ≤ s := by linarith only [hs0_big, hb1]
  have hs0_pos : 0 < s₀ := lt_of_lt_of_le (by norm_num) hs0_big
  have hRabs : |R| ≤ 1 / 10 ^ 4 := by
    have h1 : s₀ / s - 1 ≤ 1 / 10 ^ 4 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hs_pos]
      linarith only [hs_big, hb1]
    have h2 : s / s₀ - 1 ≤ 1 / 10 ^ 4 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hs0_pos]
      linarith only [hs0_big, hb2]
    exact abs_le.mpr ⟨by linarith only [h2, hR2], by linarith only [h1, hR1]⟩
  obtain ⟨hRa, hRb⟩ := abs_le.mp hRabs
  have hℓ_lo : 98 / 100 * L ≤ ℓ := by linarith only [hℓ, hRa, hΛ, hL]
  have hℓ_pos : 0 < ℓ := by linarith only [hℓ_lo, hL_pos]
  have hη_pos : 0 < 1 / (10 ^ 10 * L ^ 2) := by positivity
  have hηL : 1 / (10 ^ 10 * L ^ 2) * L ^ 2 = 1 / 10 ^ 10 := by field_simp
  have hη_q : 1 / (10 ^ 10 * L ^ 2) ≤ q / 2 := by
    have hq' : q = 1 / H := eq_one_div_of_mul_eq_one_left hq_eq
    rw [hq', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hH3, hL, hL_pos]
  have hq_small : q ≤ 1 / 10 ^ 100 := by
    rw [le_div_iff₀ (by norm_num)]
    calc q * 10 ^ 100 ≤ q * H := mul_le_mul_of_nonneg_left hH1 hq_pos.le
      _ = 1 := hq_eq
  have hq'_pos : 0 < q' := by linarith only [hq1, hη_q, hq_pos]
  have hq'_2q : q' ≤ 2 * q := by linarith only [hq2, hη_q, hq_pos]
  have ha_s : (a : ℝ) ≤ s + 2 * H + 5 := by linarith only [ha_hi, hb1]
  have hs_P : s ≤ 2 * (H * L) + 1 := by linarith only [hs0_hi, hb2]
  have hs_P' : 197 / 100 * (H * L) - 1 ≤ s := by linarith only [hs0_lo, hb1]
  have hs_L2 : s ≤ 2 * L ^ 2 := by nlinarith only [hs_P, hP_hi, hL]
  have hdiff : |q' * s - 2 * Λ| ≤ 1 / 1000 := by
    have h1 : q' * s - 2 * Λ = (q' - q) * s + q * (s - s₀) := by
      have : q * s₀ = 2 * Λ := by
        rw [hs0_eq]; linear_combination 2 * Λ * hq_eq
      linear_combination this
    have h2 : |(q' - q) * s| ≤ 2 / 10 ^ 10 := by
      rw [abs_mul, abs_of_pos hs_pos]
      calc |q' - q| * s ≤ 1 / (10 ^ 10 * L ^ 2) * (2 * L ^ 2) :=
            mul_le_mul (abs_le.mpr ⟨hq1, hq2⟩) hs_L2 hs_pos.le hη_pos.le
        _ = 2 / 10 ^ 10 := by linear_combination 2 * hηL
    have h3 : |q * (s - s₀)| ≤ 1 / 10 ^ 100 := by
      rw [abs_mul, abs_of_pos hq_pos]
      calc q * |s - s₀| ≤ q * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hb1, hb2⟩) hq_pos.le
        _ ≤ 1 / 10 ^ 100 := by rw [mul_one]; exact hq_small
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    linarith only [h2, h3]
  obtain ⟨hd1, hd2⟩ := abs_le.mp hdiff
  refine ⟨⟨by linarith only [hℓ_lo, hL], by linarith only [hs_big]⟩, ⟨?_, ?_⟩,
    ⟨hq'_pos, by linarith only [hq'_2q, hq_small], ?_, ?_⟩, ?_⟩
  · linarith only [ha_s, hs_P', hP_H, hH1]
  · refine le_trans ?_ (hexpk (by linarith only [hℓ_pos]) 3)
    have h1 : (L / 200) ^ 3 ≤ (ℓ * (1 / 100)) ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hL_pos]) (by linarith only [hℓ_lo, hL_pos]) 3
    have h2 : (a : ℝ) ≤ 3 * L ^ 2 := by nlinarith only [ha_s, hs_L2, hH3, hL]
    have h3 : (10 : ℝ) ^ 110 * L ^ 2 ≤ L ^ 3 := by
      calc (10 : ℝ) ^ 110 * L ^ 2 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right hL (by positivity)
        _ = L ^ 3 := by ring
    have h4 : 0 < L ^ 2 := by positivity
    have hf : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf, le_div_iff₀ (by norm_num)]
    have h5 : (L / 200) ^ 3 = L ^ 3 / 8000000 := by ring
    rw [h5] at h1
    linarith only [h1, h2, h3, h4]
  · linarith only [hd1, hℓ, hRb]
  · linarith only [hd2, hℓ, hRa]
  · intro i hi1 hi2
    have hi1' : (iₗ : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi1
    have hi2' : (i : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hi2
    have hsq_nn := Real.sqrt_nonneg (H * L)
    have hsq : Real.sqrt (H * L) ≤ H * L / 10 ^ 10 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hP : (10 : ℝ) ^ 20 ≤ H * L := by linarith only [hP_L, hL]
      have := mul_le_mul_of_nonneg_right hP (mul_pos hH_pos hL_pos).le
      have he : (H * L / 10 ^ 10) ^ 2 = H * L * (H * L) / 10 ^ 20 := by ring
      rw [he, le_div_iff₀ (by norm_num)]
      linarith only [this]
    have habs : |(i : ℝ) - s| ≤ 10 * (H * L / 10 ^ 10) + 2 * H + 6 :=
      abs_le.mpr ⟨by linarith only [hILo, hi1', hsq, hH_pos],
        by linarith only [hi2', ha_s, hsq, hsq_nn]⟩
    calc q' * |(i : ℝ) - s| ≤ 2 * q * (10 * (H * L / 10 ^ 10) + 2 * H + 6) :=
          mul_le_mul hq'_2q habs (abs_nonneg _) (by linarith only [hq_pos])
      _ = 2 * L / 10 ^ 9 + 4 + 12 * q := by
          linear_combination (2 * L / 10 ^ 9 + 4) * hq_eq
      _ ≤ 1 / 10000 * ℓ := by linarith only [hℓ_lo, hL, hq_small]

/-- Numerical consequences of the standing hypotheses used in the near-pair sum. -/
theorem v3TwoLayerNearSum_numerics {n k : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) :
    (10 ^ 5 ≤ Real.log (k : ℝ) ∧ 10 ^ 4 ≤ (n : ℝ) / (k : ℝ)) ∧
    ((v3ACut n p : ℝ) ≤ (1 + 1 / 10000 : ℝ) * ((n : ℝ) / (k : ℝ)) ∧
      (v3ACut n p : ℝ) ≤ (k : ℝ) ^ (1 / 100 : ℝ)) ∧
    (0 < q' ∧ q' ≤ 1 / 10000 ∧ 2 * Real.log (k : ℝ) - 1 / 100 ≤ q' * ((n : ℝ) / (k : ℝ)) ∧
      q' * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) + 1 / 100) ∧
    (∀ i : ℕ, v3TwoLayerILo n k p ≤ i → i ≤ v3ACut n p →
      q' * |(i : ℝ) - (n : ℝ) / (k : ℝ)| ≤ (1 / 10000 : ℝ) * Real.log (k : ℝ)) := by
  have hL := hR.hL
  have hH1 : (10 : ℝ) ^ 100 ≤ v3H p := (le_max_left _ _).trans hR.hH_lo
  have hH2 : 100 * Real.log (v3L n) ≤ v3H p := (le_max_right _ _).trans hR.hH_lo
  have hH3 := hR.hH_hi
  have hp1 : p < 1 := lt_of_le_of_lt hR.hp1 (by norm_num)
  have hL4 : (10 : ℝ) ^ 4 ≤ v3L n := le_trans (by norm_num) hL
  have hL_pos : 0 < v3L n := lt_of_lt_of_le (by norm_num) hL
  have hH_pos : 0 < v3H p := lt_of_lt_of_le (by norm_num) hH1
  obtain ⟨-, hs_hi, hl_lo, -, -, -⟩ :=
    v3S0_and_v3D_bounds hL4 hR.hp0 hR.hp1 hH2 (by linarith only [hH3, hL_pos])
  obtain ⟨-, ha_hi⟩ :=
    (v3ACut_location_bounds hL4 hR.hp0 hR.hp1 hH2 (by linarith only [hH3, hL_pos]) hR.hL_n).1
  have hn_posR : (0 : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le (by positivity) hR.hL_n
  have hn2 : 2 ≤ n := by
    by_contra h
    have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    have := Real.log_nonpos hn_posR.le hn1
    have h' : v3L n = Real.log (n : ℝ) := rfl
    linarith only [this, h', hL_pos]
  obtain ⟨hs0_pos, -, hs0_eq⟩ := v3S0_spec hn2 hR.hp0 hp1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hR.hk1
  have hband : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 1 := by
    refine hR.hk_band.trans ?_
    have : (v3L n) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_trans (by norm_num) hL) (by norm_num)
    linarith only [this]
  have hq_eq : v3q p * v3H p = 1 := by
    unfold v3H; exact mul_one_div_cancel (v3q_pos hR.hp0 hp1).ne'
  have hq_pos : 0 < v3q p := v3q_pos hR.hp0 hp1
  have hexp : (v3L n) ^ 13 / (Nat.factorial 13 : ℝ) ≤ (n : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (v3L n) hL_pos.le 13
    have h' : Real.exp (v3L n) = (n : ℝ) := Real.exp_log hn_posR
    rwa [h'] at h
  have hratio : (v3L n) ^ 10 / (n : ℝ) ≤ 1 / (10 ^ 10 * (v3L n) ^ 2) := by
    rw [div_le_div_iff₀ hn_posR (by positivity)]
    have hf : (Nat.factorial 13 : ℝ) = 6227020800 := by norm_num [Nat.factorial]
    rw [hf, div_le_iff₀ (by norm_num)] at hexp
    have h12 : 0 < (v3L n) ^ 12 := by positivity
    have h2 : (10 : ℝ) ^ 110 * (v3L n) ^ 12 ≤ (v3L n) ^ 13 := by
      calc (10 : ℝ) ^ 110 * (v3L n) ^ 12 ≤ v3L n * (v3L n) ^ 12 :=
            mul_le_mul_of_nonneg_right hL h12.le
        _ = (v3L n) ^ 13 := by ring
    have h3 : (v3L n) ^ 10 * (10 ^ 10 * (v3L n) ^ 2) = 10 ^ 10 * (v3L n) ^ 12 := by ring
    rw [h3]
    linarith only [h2, hexp, h12]
  have hlogk_eq : Real.log (k : ℝ) = Real.log ((n : ℝ) / v3S0 n p)
      + Real.log (v3S0 n p / ((n : ℝ) / (k : ℝ))) := by
    have hs_pos : 0 < (n : ℝ) / (k : ℝ) := div_pos hn_posR hk_pos
    rw [← Real.log_mul (div_pos hn_posR hs0_pos).ne' (div_pos hs0_pos hs_pos).ne']
    congr 1
    field_simp
  have hs_pos : 0 < (n : ℝ) / (k : ℝ) := div_pos hn_posR hk_pos
  have hILo : (n : ℝ) / (k : ℝ) - 10 * Real.sqrt (v3H p * v3L n) - 1
      ≤ (v3TwoLayerILo n k p : ℝ) := by
    unfold v3TwoLayerILo
    have := Nat.lt_floor_add_one ((n : ℝ) / (k : ℝ) - 10 * Real.sqrt (v3H p * v3L n))
    linarith only [this]
  have hkpow : (k : ℝ) ^ (1 / 100 : ℝ) = Real.exp (Real.log (k : ℝ) * (1 / 100)) :=
    Real.rpow_def_of_pos hk_pos _
  rw [hkpow]
  have hlog1 : Real.log (v3S0 n p / ((n : ℝ) / (k : ℝ)))
      ≤ v3S0 n p / ((n : ℝ) / (k : ℝ)) - 1 := Real.log_le_sub_one_of_pos (div_pos hs0_pos hs_pos)
  have hlog2 : -Real.log (v3S0 n p / ((n : ℝ) / (k : ℝ)))
      ≤ ((n : ℝ) / (k : ℝ)) / v3S0 n p - 1 := by
    rw [← Real.log_inv, inv_div]
    exact Real.log_le_sub_one_of_pos (div_pos hs_pos hs0_pos)
  have hexpk := Real.pow_div_factorial_le_exp (Real.log (k : ℝ) * (1 / 100))
  have hq'abs := abs_le.mp (hq'.trans hratio)
  have hbandabs := abs_le.mp hband
  exact v3TwoLayerNearSum_arith hL hH1 hH2 hH3 hs_hi hl_lo ha_hi hs0_eq hbandabs.1
    hbandabs.2 hq_eq hq_pos hq'abs.1 hq'abs.2 hlogk_eq hlog1 hlog2 hs_pos hILo hexpk

/-- Position of the lower cutoff `i_lo` and of the average class size relative to `a`. -/
theorem v3TwoLayerNearSum_cutoffs {n k : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) :
    1 ≤ v3TwoLayerILo n k p ∧ v3TwoLayerILo n k p + 1 ≤ v3ACut n p - 2 ∧
      (n : ℝ) / (k : ℝ) < ((v3ACut n p - 1 : ℕ) : ℝ) := by
  have hs_big := (v3TwoLayerNearSum_numerics hR hq').1.2
  obtain ⟨h1, h2, h3, -⟩ := exists_twoLayerHist_all hR.hL36 hR.hp0 hR.hp1 hR.hH_lo24 hR.hH_hi
    hR.hL_n hR.hk1 hR.hk_band
  have h4 := Nat.lt_floor_add_one ((n : ℝ) / (k : ℝ))
  refine ⟨?_, by omega, h4.trans_le ?_⟩
  · have h5 : (0 : ℝ) < (v3TwoLayerILo n k p : ℝ) := by linarith only [h3, hs_big]
    exact_mod_cast h5
  · exact_mod_cast (show Nat.floor ((n : ℝ) / (k : ℝ)) + 1 ≤ v3ACut n p - 1 by omega)

/-- A two-layer matching has at most `k` labels, since each label exceeds the average `n / k`. -/
theorem v3TwoLayerNearSum_card_le {n k : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p)) : 𝒮.card ≤ k := by
  obtain ⟨-, -, hs⟩ := v3TwoLayerNearSum_cutoffs hR hq'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hR.hk1
  rw [div_lt_iff₀ hk_pos] at hs
  have hs' : n < (v3ACut n p - 1) * k := by exact_mod_cast hs
  have hdisj := (Finset.mem_filter.mp h𝒮).2.1
  have hcard : (matchingVerts 𝒮).card = ∑ U ∈ 𝒮, U.card :=
    Finset.card_biUnion fun U hU V hV hne => hdisj hU hV hne
  have hge : 𝒮.card * (v3ACut n p - 1) ≤ ∑ U ∈ 𝒮, U.card := by
    rw [← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun U hU => ?_
    rcases v3TwoLayerNearSum_label_card h𝒮 hU with h | h <;> omega
  have hle : (matchingVerts 𝒮).card ≤ n := by
    simpa using Finset.card_le_univ (matchingVerts 𝒮)
  by_contra hlt
  have h1 : (v3ACut n p - 1) * k ≤ (v3ACut n p - 1) * 𝒮.card :=
    Nat.mul_le_mul_left _ (by omega)
  rw [mul_comm (v3ACut n p - 1) 𝒮.card] at h1
  omega

/-- Ordered classes from `v3HC` are injective, with sizes in `[i_lo, a - 2]`. -/
theorem v3TwoLayerNearSum_HC_props {n k : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) {𝒮 : Finset (Finset (Fin n))}
    {f : Fin (k - 𝒮.card) → Finset (Fin n)} (hf : f ∈ v3HC n k p 𝒮) :
    Function.Injective f ∧
      ∀ c, v3TwoLayerILo n k p ≤ (f c).card ∧ (f c).card ≤ v3ACut n p - 2 := by
  obtain ⟨hlo, -, -⟩ := v3TwoLayerNearSum_cutoffs hR hq'
  obtain ⟨-, hdisj, -, hsz, -⟩ := (Finset.mem_filter.mp hf).2
  have hsz' := fun c => Finset.mem_Icc.mp (hsz c)
  refine ⟨fun c₁ c₂ heq => ?_, hsz'⟩
  by_contra hne
  have h0 : 0 < (f c₁).card := lt_of_lt_of_le hlo (hsz' c₁).1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h0
  exact Finset.disjoint_left.mp (hdisj c₁ c₂ hne) hx (heq ▸ hx)

/-- Every `(𝒮, f)` with `f ∈ v3HC n k p 𝒮` is realized by a map `τ : Fin n → Fin k` whose classes
are the members of `𝒮 ∪ image f`; its class sizes lie in `[i_lo, a]` and satisfy the exponential
moment bound of `twoLayerHist_expMoment_le`. -/
theorem v3TwoLayerNearSum_exists_map {n k : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    {f : Fin (k - 𝒮.card) → Finset (Fin n)} (hf : f ∈ v3HC n k p 𝒮) :
    ∃ τ : Fin n → Fin k,
      Finset.univ.image (colorClassFinset τ) = 𝒮 ∪ Finset.univ.image f ∧
      monoEdges τ = matchingEdges 𝒮 ∪ coloringEdges f ∧
      Function.Injective (colorClassFinset τ) ∧
      (∀ j, v3TwoLayerILo n k p ≤ (colorClassFinset τ j).card ∧
        (colorClassFinset τ j).card ≤ v3ACut n p) ∧
      (∑ j : Fin k, Real.exp (20 * q' * |((colorClassFinset τ j).card : ℝ) - (n : ℝ) / (k : ℝ)|))
        / (k : ℝ) ≤ 2 := by
  obtain ⟨hlo, hlo_a, -⟩ := v3TwoLayerNearSum_cutoffs hR hq'
  obtain ⟨hf_inj, hf_sz⟩ := v3TwoLayerNearSum_HC_props hR hq' hf
  have h𝒮k := v3TwoLayerNearSum_card_le hR hq' h𝒮
  have hS := v3Hist_spec hR h𝒮
  obtain ⟨-, -, h_img, h_mono⟩ := fullColoring_classes_and_edges hR.hk1 h𝒮k
    (Finset.mem_filter.mp h𝒮).2.1 hf
  have hmom := twoLayerHist_expMoment_le hR.hL36 hR.hp0 hR.hp1 hR.hH_lo24 hR.hH_hi hR.hL_n hR.hk1
    hR.hk_band hq' h𝒮 ⟨hS.supp, hS.sum_l, hS.floor⟩
  dsimp only at hmom
  generalize fullColoring hR.hk1 𝒮 h𝒮k f = τ at h_img h_mono
  have h_sz : ∀ j, v3TwoLayerILo n k p ≤ (colorClassFinset τ j).card ∧
      (colorClassFinset τ j).card ≤ v3ACut n p := by
    intro j
    have hj : colorClassFinset τ j ∈ 𝒮 ∪ Finset.univ.image f :=
      h_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rcases Finset.mem_union.mp hj with h | h
    · rcases v3TwoLayerNearSum_label_card h𝒮 h with h' | h' <;> omega
    · obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h
      rw [← hc]
      have := hf_sz c
      omega
  have h_inj : Function.Injective (colorClassFinset τ) := by
    intro i j hij
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le hlo (h_sz i).1)
    have h1 : τ x = i := (Finset.mem_filter.mp hx).2
    have hx' : x ∈ colorClassFinset τ j := hij ▸ hx
    have h2 : τ x = j := (Finset.mem_filter.mp hx').2
    exact h1.symm.trans h2
  refine ⟨τ, h_img, h_mono, h_inj, h_sz, ?_⟩
  let g : ℕ → ℝ := fun t => Real.exp (20 * q' * |(t : ℝ) - (n : ℝ) / (k : ℝ)|)
  have hdisj : Disjoint 𝒮 (Finset.univ.image f) := by
    rw [Finset.disjoint_left]
    intro U hU hU'
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hU'
    have h1 := (hf_sz c).2
    rw [hc] at h1
    rcases v3TwoLayerNearSum_label_card h𝒮 hU with h | h <;> omega
  have hsum : ∑ j : Fin k, g (colorClassFinset τ j).card
      = (∑ t ∈ Finset.Icc (v3TwoLayerILo n k p) (v3ACut n p - 2), (v3Hist n k p 𝒮 t : ℝ) * g t)
        + ∑ W ∈ 𝒮, g W.card := by
    have h1 : ∑ j : Fin k, g (colorClassFinset τ j).card
        = ∑ U ∈ Finset.univ.image (colorClassFinset τ), g U.card :=
      (Finset.sum_image (f := fun U : Finset (Fin n) => g U.card) fun x _ y _ h => h_inj h).symm
    have h2 : ∑ U ∈ Finset.univ.image f, g U.card = ∑ c, g (f c).card :=
      Finset.sum_image (f := fun U : Finset (Fin n) => g U.card) fun x _ y _ h => hf_inj h
    have h3 : ∑ c, g (f c).card
        = ∑ t ∈ Finset.Icc (v3TwoLayerILo n k p) (v3ACut n p - 2), (v3Hist n k p 𝒮 t : ℝ) * g t := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun c => (f c).card)
        (fun c _ => (Finset.mem_filter.mp hf).2.2.2.2.1 c)]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← (Finset.mem_filter.mp hf).2.2.2.2.2 t ht, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
    rw [h1, h_img, Finset.sum_union hdisj, h2, h3, add_comm]
  change (∑ j : Fin k, g (colorClassFinset τ j).card) / (k : ℝ) ≤ 2
  rw [hsum]
  exact hmom

/-- For a near pair, the partner partition is realized by a map in the good set of
`v3TwoLayerNear_oriented_sum_le`. -/
theorem v3TwoLayerNearSum_near_exists_good {n k : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) {𝒮₁ 𝒮₂ : Finset (Finset (Fin n))}
    {f₁ : Fin (k - 𝒮₁.card) → Finset (Fin n)} {f₂ : Fin (k - 𝒮₂.card) → Finset (Fin n)}
    {σ : Fin n → Fin k}
    (hσ_img : Finset.univ.image (colorClassFinset σ) = 𝒮₁ ∪ Finset.univ.image f₁)
    (hσ_inj : Function.Injective (colorClassFinset σ))
    (hσ_hi : ∀ j, (colorClassFinset σ j).card ≤ v3ACut n p)
    (h₂ : 𝒮₂ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    (hf₂ : f₂ ∈ v3HC n k p 𝒮₂)
    (hnear : isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂) :
    ∃ τ : Fin n → Fin k,
      Finset.univ.image (colorClassFinset τ) = 𝒮₂ ∪ Finset.univ.image f₂ ∧
      monoEdges τ = matchingEdges 𝒮₂ ∪ coloringEdges f₂ ∧
      isOptimalOriented (Real.exp (-100)) σ τ ∧
      (∀ j, v3TwoLayerILo n k p ≤ (colorClassFinset τ j).card ∧
        (colorClassFinset τ j).card ≤ v3ACut n p) ∧
      (∑ j : Fin k, Real.exp (20 * q' * |((colorClassFinset τ j).card : ℝ) - (n : ℝ) / (k : ℝ)|))
        / (k : ℝ) ≤ 2 := by
  obtain ⟨τ₀, h_img, h_mono, h_inj, h_sz, h_mom⟩ := v3TwoLayerNearSum_exists_map hR hq' h₂ hf₂
  obtain ⟨⟨-, hs_big⟩, ⟨ha_s, -⟩, -, -⟩ := v3TwoLayerNearSum_numerics hR hq'
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hceil : ∀ x : ℕ, (85 / 100 : ℝ) * s ≤ (x : ℝ) ↔ Nat.ceil ((85 / 100 : ℝ) * s) ≤ x :=
    fun x => Nat.ceil_le.symm
  have h2m : v3ACut n p < 2 * Nat.ceil ((85 / 100 : ℝ) * s) := by
    have h := Nat.le_ceil ((85 / 100 : ℝ) * s)
    have h' : (v3ACut n p : ℝ) < 2 * (Nat.ceil ((85 / 100 : ℝ) * s) : ℝ) := by
      linarith only [h, ha_s, hs_big]
    exact_mod_cast h'
  have hmass : largeCellMass s 𝒮₁ f₁ 𝒮₂ f₂
      = v3TwoLayerNearSumMass (Nat.ceil ((85 / 100 : ℝ) * s)) σ τ₀ := by
    unfold largeCellMass v3TwoLayerNearSumMass
    dsimp only
    rw [← hσ_img, ← h_img, Finset.sum_image fun x _ y _ h => hσ_inj h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image fun x _ y _ h => h_inj h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hov : colorClassFinset σ i ∩ colorClassFinset τ₀ j
        = Finset.univ.filter (fun v : Fin n => σ v = i ∧ τ₀ v = j) := by
      ext v; simp [colorClassFinset]
    have hcard : (colorClassFinset σ i ∩ colorClassFinset τ₀ j).card = overlapMatrix σ τ₀ i j := by
      rw [hov]; rfl
    rw [hcard]
    exact if_congr (hceil _) rfl rfl
  have hlarge : (1 - Real.exp (-100)) * (n : ℝ)
      < (v3TwoLayerNearSumMass (Nat.ceil ((85 / 100 : ℝ) * s)) σ τ₀ : ℝ) := by
    rw [← hmass]; exact hnear
  obtain ⟨π, hπ⟩ := v3TwoLayerNearSum_exists_orient h2m σ τ₀ hσ_hi (fun j => (h_sz j).2) hlarge
  refine ⟨fun w => π (τ₀ w), ?_, ?_, hπ, ?_, ?_⟩
  · rw [← h_img]
    ext U
    simp only [Finset.mem_image, Finset.mem_univ, true_and, v3TwoLayerNearSum_class_perm]
    exact ⟨fun ⟨j, h⟩ => ⟨π.symm j, h⟩, fun ⟨j, h⟩ => ⟨π j, by rwa [Equiv.symm_apply_apply]⟩⟩
  · rw [v3TwoLayerNearSum_monoEdges_perm, h_mono]
  · intro j; rw [v3TwoLayerNearSum_class_perm]; exact h_sz _
  · simp only [v3TwoLayerNearSum_class_perm]
    rw [Equiv.sum_comp π.symm (fun j => Real.exp (20 * q' * |((colorClassFinset τ₀ j).card : ℝ) - s|))]
    exact h_mom

/-! ### Part 3: Fiber count and conclusion -/

/-- A fixed map `τ` realizes pairs `(𝒮, f)` of total factorial weight at most `1`: the matching `𝒮`
consists of the classes of size at least `a - 1`, and `f` is one of the `(k - |𝒮|)!` orderings of
the other classes. -/
theorem v3TwoLayerNearSum_fiber_le_one {n k : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) (τ : Fin n → Fin k) :
    ∑ 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p),
        (1 / ((k - 𝒮.card).factorial : ℝ)) *
          (((v3HC n k p 𝒮).filter fun f =>
            Finset.univ.image (colorClassFinset τ) = 𝒮 ∪ Finset.univ.image f).card : ℝ) ≤ 1 := by
  obtain ⟨hlo, hlo_a, -⟩ := v3TwoLayerNearSum_cutoffs hR hq'
  have hsplit : ∀ 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p),
      ∀ f ∈ v3HC n k p 𝒮, Finset.univ.image (colorClassFinset τ) = 𝒮 ∪ Finset.univ.image f →
      (Finset.univ.image (colorClassFinset τ)).filter (fun U => v3ACut n p - 1 ≤ U.card) = 𝒮 ∧
      (Finset.univ.image (colorClassFinset τ)).filter (fun U => ¬ v3ACut n p - 1 ≤ U.card)
        = Finset.univ.image f := by
    intro 𝒮 h𝒮 f hf himg
    have hbig : ∀ U ∈ 𝒮, v3ACut n p - 1 ≤ U.card := fun U hU => by
      rcases v3TwoLayerNearSum_label_card h𝒮 hU with h | h <;> omega
    have hsmall : ∀ U ∈ Finset.univ.image f, ¬ v3ACut n p - 1 ≤ U.card := fun U hU => by
      obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hU
      have := ((v3TwoLayerNearSum_HC_props hR hq' hf).2 c).2
      rw [← hc]; omega
    rw [himg, Finset.filter_union, Finset.filter_union, Finset.filter_true_of_mem hbig,
      Finset.filter_false_of_mem hsmall, Finset.filter_true_of_mem hsmall,
      Finset.filter_false_of_mem fun U hU => not_not.mpr (hbig U hU)]
    exact ⟨Finset.union_empty _, Finset.empty_union _⟩
  by_cases hex : ∃ 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p),
      ∃ f ∈ v3HC n k p 𝒮, Finset.univ.image (colorClassFinset τ) = 𝒮 ∪ Finset.univ.image f
  · obtain ⟨𝒮₀, h𝒮₀, f₀, hf₀, himg₀⟩ := hex
    obtain ⟨hs1, hs2⟩ := hsplit 𝒮₀ h𝒮₀ f₀ hf₀ himg₀
    rw [Finset.sum_eq_single_of_mem 𝒮₀ h𝒮₀]
    · have hsub : ((v3HC n k p 𝒮₀).filter fun f =>
          Finset.univ.image (colorClassFinset τ) = 𝒮₀ ∪ Finset.univ.image f)
          ⊆ (v3HC n k p 𝒮₀).filter fun f => Finset.univ.image f = Finset.univ.image f₀ := by
        intro f hf
        obtain ⟨hf1, hf2⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr ⟨hf1, (hsplit 𝒮₀ h𝒮₀ f hf1 hf2).2.symm.trans hs2⟩
      have hcard : ((v3HC n k p 𝒮₀).filter fun f =>
          Finset.univ.image f = Finset.univ.image f₀).card = (k - 𝒮₀.card).factorial :=
        histColorings_unordered_fiber_card _ _ _
          (fun h0 => by have := (Finset.mem_Icc.mp h0).1; omega) f₀ hf₀
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle
      have hfac : (0 : ℝ) < ((k - 𝒮₀.card).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [one_div_mul_eq_div, div_le_one hfac]
      exact Nat.cast_le.mpr hle
    · intro 𝒮 h𝒮 hne
      rw [Finset.filter_eq_empty_iff.mpr, Finset.card_empty, Nat.cast_zero, mul_zero]
      intro f hf himg
      exact hne ((hsplit 𝒮 h𝒮 f hf himg).1.symm.trans hs1)
  · refine (Finset.sum_eq_zero fun 𝒮 h𝒮 => ?_).trans_le zero_le_one
    rw [Finset.filter_eq_empty_iff.mpr, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact fun f hf himg => hex ⟨𝒮, h𝒮, f, hf, himg⟩

/-- **Nearly equal pairs (`eq:v3-tl-near`).** For a fixed full partition `Q₁ = 𝒮₁ ∪ f₁`, sum over
all ordered full partitions `Q₂ = (𝒮₂, f₂)` that are nearly equal to `Q₁`, with weight
`1 / (k - |𝒮₂|)!` (so that every unordered partition counts at most once), and with a payment of
`exp(-q')` for every internal pair of `Q₂` that is not internal to `Q₁`. This sum is at most
`exp(46 n / k)`. -/
theorem v3_twoLayer_near_pairs_le {n k : ℕ} {p q' : ℝ} (hR : V3Reg n k p)
    (hq' : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ))
    {𝒮₁ : Finset (Finset (Fin n))}
    (h₁ : 𝒮₁ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    {f₁ : Fin (k - 𝒮₁.card) → Finset (Fin n)} (hf₁ : f₁ ∈ v3HC n k p 𝒮₁) :
    ∑ 𝒮₂ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p),
        (1 / ((k - 𝒮₂.card).factorial : ℝ)) *
          ∑ f₂ ∈ v3HC n k p 𝒮₂,
            (if isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂ then
              Real.exp (-q' * (((matchingEdges 𝒮₂ ∪ coloringEdges f₂)
                \ (matchingEdges 𝒮₁ ∪ coloringEdges f₁)).card : ℝ))
            else 0)
      ≤ Real.exp (46 * ((n : ℝ) / (k : ℝ))) := by
  obtain ⟨σ, hσ_img, hσ_mono, hσ_inj, hσ_sz, hσ_mom⟩ := v3TwoLayerNearSum_exists_map hR hq' h₁ hf₁
  obtain ⟨⟨hlogk, hs_big⟩, ⟨ha_s, ha_k⟩, ⟨hq0, hq1, hq_lo, hq_hi⟩, hdev⟩ :=
    v3TwoLayerNearSum_numerics hR hq'
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    have := Real.log_nonpos (Nat.cast_nonneg k) hk1
    linarith only [this, hlogk]
  have hILo : (99 / 100 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ (v3TwoLayerILo n k p : ℝ) :=
    (exists_twoLayerHist_all hR.hL36 hR.hp0 hR.hp1 hR.hH_lo24 hR.hH_hi hR.hL_n hR.hk1
      hR.hk_band).2.2.1
  have hcore := v3TwoLayerNear_oriented_sum_le hk2 hlogk hs_big ha_s ha_k hq0 hq1 hq_lo hq_hi σ
    (fun i => hILo.trans (Nat.cast_le.mpr (hσ_sz i).1)) (fun i => (hσ_sz i).2) hσ_mom
  dsimp only at hcore
  refine le_trans ?_ (hcore.trans (Real.exp_le_exp.mpr (by linarith only [hs_big])))
  set Good : Finset (Fin n → Fin k) := Finset.univ.filter fun τ =>
      isOptimalOriented (Real.exp (-100)) σ τ ∧
      (∀ j : Fin k, (99 / 100 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ ((colorClassFinset τ j).card : ℝ) ∧
        (colorClassFinset τ j).card ≤ v3ACut n p) ∧
      ((∑ j : Fin k, Real.exp (20 * q' * |((colorClassFinset τ j).card : ℝ) - (n : ℝ) / (k : ℝ)|))
        / (k : ℝ) ≤ 2) ∧
      (∀ j : Fin k, q' * |((colorClassFinset τ j).card : ℝ) - (n : ℝ) / (k : ℝ)|
        ≤ (1 / 10000 : ℝ) * Real.log (k : ℝ)) with hGood
  set E : (Fin n → Fin k) → ℝ := fun τ => Real.exp (-q' * ((monoEdges τ \ monoEdges σ).card : ℝ))
    with hE
  have hterm : ∀ 𝒮₂ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p),
      ∀ f₂ ∈ v3HC n k p 𝒮₂,
      (if isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂ then
          Real.exp (-q' * (((matchingEdges 𝒮₂ ∪ coloringEdges f₂)
            \ (matchingEdges 𝒮₁ ∪ coloringEdges f₁)).card : ℝ)) else 0)
        ≤ ∑ τ ∈ Good, if Finset.univ.image (colorClassFinset τ) = 𝒮₂ ∪ Finset.univ.image f₂
            then E τ else 0 := by
    intro 𝒮₂ h₂ f₂ hf₂
    have hnn : ∀ τ ∈ Good, 0 ≤ if Finset.univ.image (colorClassFinset τ)
        = 𝒮₂ ∪ Finset.univ.image f₂ then E τ else 0 := by
      intro τ _
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    split_ifs with hnear
    · obtain ⟨τ, h_img, h_mono, h_opt, h_sz, h_mom⟩ :=
        v3TwoLayerNearSum_near_exists_good hR hq' hσ_img hσ_inj (fun j => (hσ_sz j).2) h₂ hf₂ hnear
      have hτ : τ ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_opt,
        fun j => ⟨hILo.trans (Nat.cast_le.mpr (h_sz j).1), (h_sz j).2⟩, h_mom,
        fun j => hdev _ (h_sz j).1 (h_sz j).2⟩
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hτ)
      rw [ite_eq_left h_img, ← h_mono, ← hσ_mono]
    · exact Finset.sum_nonneg hnn
  calc _ ≤ ∑ 𝒮₂ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p),
        (1 / ((k - 𝒮₂.card).factorial : ℝ)) * ∑ f₂ ∈ v3HC n k p 𝒮₂, ∑ τ ∈ Good,
          if Finset.univ.image (colorClassFinset τ) = 𝒮₂ ∪ Finset.univ.image f₂
            then E τ else 0 :=
        Finset.sum_le_sum fun 𝒮₂ h₂ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun f₂ hf₂ => hterm 𝒮₂ h₂ f₂ hf₂) (by positivity)
    _ = ∑ τ ∈ Good, E τ * ∑ 𝒮₂ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p),
        (1 / ((k - 𝒮₂.card).factorial : ℝ)) *
          (((v3HC n k p 𝒮₂).filter fun f =>
            Finset.univ.image (colorClassFinset τ) = 𝒮₂ ∪ Finset.univ.image f).card : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun 𝒮₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ τ ∈ Good, E τ * 1 := Finset.sum_le_sum fun τ _ =>
        mul_le_mul_of_nonneg_left (v3TwoLayerNearSum_fiber_le_one hR hq' τ) (Real.exp_pos _).le
    _ = ∑ τ ∈ Good, E τ := by simp only [mul_one]

end ChiGnpE2E
