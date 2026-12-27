module

public import ChiGnpE2E.V3CorrUpper
public import ChiGnpE2E.V3CorrScale
import Mathlib.Tactic

/-!
# Exclusion Below the Centre II: The Upper Exceptional Event (`V3CorrExcl`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Section 13.5 of Paper 13 v4. Outside an event of probability `o(1)`, a graph with `χ ≤ k` has
`𝔉_k ≥ - L^{12}` (`SZ.upper_event`). The error consists of the Markov term, the expected number of
independent sets of size `a + 1`, and the expected number of partitions with more than `m_*`
labels.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- The truncated count is at most the weight at the initial tilt, for all `v` and `j`. -/
theorem count_le_annW (S : SZ n k p) (v j : ℕ) :
    gnpExp v p (fun H => (truncatedColoringCount H j (cap n p) : ℝ)) / (j.factorial : ℝ)
      ≤ annW n k p v j := by
  have hν := nu0_pos n k p
  have hZ := Z0_pos n k p
  have h := gnpExp_truncatedColoringCount_eq_tilted (n := v) (k := j) (M := cap n p) S.hp1 hν
  have h1 : sumProb (cap n p) j (tiltedPMF (cap n p) (nu0 n k p) (v3q p)) v ≤ 1 := by
    unfold sumProb
    have hnn : ∀ α : Fin j → Fin (cap n p + 1),
        0 ≤ ∏ i : Fin j, tiltedPMF (cap n p) (nu0 n k p) (v3q p) (α i).1 := fun α =>
      Finset.prod_nonneg fun i _ => tiltedPMF_nonneg (cap n p) hν (v3q p) (α i).1
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun α _ _ => hnn α).trans ?_
    rw [← Fintype.prod_sum (fun (_ : Fin j) (i : Fin (cap n p + 1)) =>
      tiltedPMF (cap n p) (nu0 n k p) (v3q p) i.1)]
    refine le_of_eq (Finset.prod_eq_one fun i _ => ?_)
    rw [Fin.sum_univ_eq_sum_range (fun i => tiltedPMF (cap n p) (nu0 n k p) (v3q p) i)]
    exact tiltedPMF_sum_eq_one (cap n p) hν (v3q p)
  have h2 : gnpExp v p (fun H => (truncatedColoringCount H j (cap n p) : ℝ))
      ≤ (v.factorial : ℝ) / nu0 n k p ^ v * Z0 n k p ^ j := by
    refine (le_of_eq h).trans ?_
    have hZ' : 0 < tiltedZ (cap n p) (nu0 n k p) (-Real.log (1 - p)) := hZ
    exact mul_le_of_le_one_right (by positivity) h1
  unfold annW
  calc _ ≤ (v.factorial : ℝ) / nu0 n k p ^ v * Z0 n k p ^ j / (j.factorial : ℝ) := by gcongr
    _ = _ := by ring

/-- The truncated count is at most the saddle weight, for matchings with at most `m_*` labels. -/
theorem count_le_wt (S : SZ n k p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p))) :
    gnpExp (n - (matchingVerts M).card) p
        (fun H => (truncatedColoringCount H (k - M.card) (cap n p) : ℝ)) / ((k - M.card).factorial : ℝ)
      ≤ wt n k p M := by
  have hM' : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) := by
    rw [mem_matchingsIn_iff] at hM ⊢; exact ⟨hM.1, hM.2.1, by omega⟩
  have F := S.mfacts hM'
  exact gnpExp_unordered_truncated_le_exp_v3SInt S.hp1 S.cap_pos
    (by have := F.tle; omega) (by have := F.hv; omega) (S.mean_lt_cap F.hi)

/-- (148) for every number `t ≤ k` of labels. -/
theorem annealed_all (S : SZ n k p) {U : Finset ℕ} {t : ℕ} (ht : t ≤ k) :
    ∑ M ∈ mt n U t, ann n k p M ≤ wt n k p ∅ * (demand n k p U ^ t / (t.factorial : ℝ)) := by
  have hπ : ∀ u, 0 ≤ v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u := fun u =>
    div_nonneg (tiltedWeight_pos (nu0_pos n k p) _ _).le (Z0_pos n k p).le
  have hD : 0 ≤ demand n k p U := Finset.sum_nonneg fun u _ => mul_nonneg (Nat.cast_nonneg _) (hπ u)
  have h1p : 0 ≤ 1 - p := by linarith [S.hp1]
  induction t with
  | zero =>
    have : mt n U 0 = {∅} := by
      ext M; rw [mem_mt, Finset.mem_singleton, Finset.card_eq_zero]
      constructor
      · exact fun h => h.2.2
      · rintro rfl; simp
    rw [this, Finset.sum_singleton, S.wt_empty_eq]
    unfold ann prM
    have e : matchingVerts (∅ : Finset (Finset (Fin n))) = ∅ := by simp [matchingVerts]
    rw [e]; simp
  | succ t ih =>
    have hnext : ∀ M ∈ mt n U t,
        ∑ W ∈ (setsOf n U).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W), ann n k p (insert W M)
          ≤ demand n k p U * ann n k p M := by
      intro M hM
      obtain ⟨-, hMd, hMt⟩ := mem_mt.mp hM
      set v := n - (matchingVerts M).card with hv
      set j := k - M.card with hj
      have hj1 : 1 ≤ j := by omega
      have e1 : ∀ W ∈ (setsOf n U).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W),
          ann n k p (insert W M)
            = prM p M * (annW n k p (v - W.card) (j - 1) * (1 - p) ^ (W.card.choose 2)) := by
        intro W hW
        obtain ⟨-, hWM, hdis⟩ := Finset.mem_filter.mp hW
        have h1 : (matchingVerts (insert W M)).card = (matchingVerts M).card + W.card := by
          rw [card_verts, card_verts hMd, Finset.sum_insert hWM, add_comm]
          rw [Finset.coe_insert]
          exact hMd.insert fun V hV _ => (hdis V hV).symm
        unfold ann prM
        rw [h1, Finset.card_insert_of_notMem hWM, Finset.prod_insert hWM, ← Nat.sub_sub, ← Nat.sub_sub]
        ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
      have h2 : ∑ W ∈ (setsOf n U).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W),
            annW n k p (v - W.card) (j - 1) * (1 - p) ^ (W.card.choose 2)
          ≤ ∑ u ∈ U, ∑ W ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun W => W.card = u ∧ ∀ V ∈ M, Disjoint V W),
            annW n k p (v - u) (j - 1) * (1 - p) ^ (u.choose 2) := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := U) (g := Finset.card)
          (fun W hW => mem_setsOf.mp (Finset.mem_filter.mp hW).1)]
        refine Finset.sum_le_sum fun u _ => ?_
        refine (Finset.sum_congr rfl fun W hW => ?_).trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg (f := fun _ =>
            annW n k p (v - u) (j - 1) * (1 - p) ^ (u.choose 2)) ?_ fun _ _ _ =>
            mul_nonneg (annW_pos _ _ _ _ _).le (pow_nonneg h1p _))
        · rw [(Finset.mem_filter.mp hW).2]
        · intro W hW
          obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hW
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, (Finset.mem_filter.mp h3).2.2⟩
      have h3 : ∀ u ∈ U, ∑ W ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun W => W.card = u ∧ ∀ V ∈ M, Disjoint V W),
            annW n k p (v - u) (j - 1) * (1 - p) ^ (u.choose 2)
          ≤ annW n k p v j * ((j : ℝ) * v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u) := by
        intro u _
        rw [Finset.sum_const, card_avoid, nsmul_eq_mul]
        by_cases huv : u ≤ v
        · exact (S.annW_step huv hj1).le
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
          exact mul_nonneg (annW_pos _ _ _ _ _).le (mul_nonneg (Nat.cast_nonneg _) (hπ u))
      have h2' := h2.trans (Finset.sum_le_sum h3)
      rw [← Finset.mul_sum] at h2'
      have h4 : ∑ u ∈ U, (j : ℝ) * v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u ≤ demand n k p U := by
        unfold demand
        refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (hπ u)
        exact_mod_cast Nat.sub_le _ _
      calc _ ≤ prM p M * (annW n k p v j * demand n k p U) :=
            mul_le_mul_of_nonneg_left (h2'.trans (mul_le_mul_of_nonneg_left h4 (annW_pos _ _ _ _ _).le))
              (S.prM_pos M).le
        _ = _ := by unfold ann; ring
    have h1 := sum_mt_succ (n := n) (U := U) t (ann n k p) fun M => (S.ann_pos M).le
    have h2 := Finset.sum_le_sum hnext
    rw [← Finset.mul_sum] at h2
    have h3 := mul_le_mul_of_nonneg_left (ih (by omega)) hD
    have ht0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have h4 : ∑ M ∈ mt n U (t + 1), ann n k p M
        ≤ demand n k p U * (wt n k p ∅ * (demand n k p U ^ t / (t.factorial : ℝ))) / ((t : ℝ) + 1) := by
      rw [le_div_iff₀ ht0, mul_comm]; exact (h1.trans h2).trans h3
    refine h4.trans (le_of_eq ?_)
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp

/-- The annealed sum over all matchings with more than `m` labels. -/
theorem annealed_tail_all (S : SZ n k p) {U : Finset ℕ} {m : ℕ}
    (hm : 1000 ≤ m) (hD : demand n k p U ≤ 325 / 1000 * m) :
    ∑ t ∈ Finset.Ioc m k, ∑ M ∈ mt n U t, ann n k p M ≤ wt n k p ∅ * Real.exp (-(m : ℝ) / 10) := by
  have hD0 : 0 ≤ demand n k p U := Finset.sum_nonneg fun u _ => mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (tiltedWeight_pos (nu0_pos n k p) _ _).le (Z0_pos n k p).le)
  have hw := wt_pos n k p (∅ : Finset (Finset (Fin n)))
  have h1 : ∀ t ∈ Finset.Ioc m k, ∑ M ∈ mt n U t, ann n k p M
      ≤ wt n k p ∅ * (884 / 1000 : ℝ) ^ t := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Ioc.mp ht
    refine (S.annealed_all ht2).trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have h2 : demand n k p U ≤ 325 / 1000 * t := by
      have : (m : ℝ) ≤ t := by exact_mod_cast ht1.le
      linarith
    have h3 : (t : ℝ) ^ t / (t.factorial : ℝ) ≤ Real.exp 1 ^ t := by
      rw [← Real.exp_natCast_mul, mul_one]
      exact Real.pow_div_factorial_le_exp (t : ℝ) ht0.le t
    calc demand n k p U ^ t / (t.factorial : ℝ) ≤ (325 / 1000 * t) ^ t / (t.factorial : ℝ) := by gcongr
      _ = (325 / 1000) ^ t * ((t : ℝ) ^ t / (t.factorial : ℝ)) := by rw [mul_pow]; ring
      _ ≤ (325 / 1000) ^ t * Real.exp 1 ^ t := by gcongr
      _ = (325 / 1000 * Real.exp 1) ^ t := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hw.le
  have h4 : ∑ t ∈ Finset.Ioc m k, (884 / 1000 : ℝ) ^ t ≤ 10 * (884 / 1000 : ℝ) ^ m := by
    have h5 : ∀ N, ∑ t ∈ Finset.Ioc m (m + N), (884 / 1000 : ℝ) ^ t
        ≤ 10 * ((884 / 1000 : ℝ) ^ m - (884 / 1000 : ℝ) ^ (m + N)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega)]
        have h6 : (0 : ℝ) < (884 / 1000 : ℝ) ^ (m + N) := by positivity
        have h7 : (884 / 1000 : ℝ) ^ (m + N + 1) = 884 / 1000 * (884 / 1000 : ℝ) ^ (m + N) := by
          rw [pow_succ]; ring
        rw [h7]; linarith
    rcases le_total m k with h | h
    · obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le h
      have h8 := h5 N
      have : (0 : ℝ) < (884 / 1000 : ℝ) ^ (m + N) := by positivity
      rw [hN]; linarith
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  refine h4.trans ?_
  have h8 : (884 / 1000 : ℝ) ≤ Real.exp (-(12 / 100)) := by
    have h9 : Real.exp (12 / 100 : ℝ) ≤ 1000 / 884 := by
      refine le_of_pow_le_pow_left₀ (by norm_num : (25 : ℕ) ≠ 0) (by norm_num) ?_
      have : Real.exp (12 / 100 : ℝ) ^ 25 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
      rw [this]
      calc Real.exp 1 ^ 3 ≤ (2.72 : ℝ) ^ 3 :=
            pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
        _ ≤ _ := by norm_num
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    linarith
  have hm0 : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  calc 10 * (884 / 1000 : ℝ) ^ m ≤ Real.exp (m / 50) * Real.exp (-(12 / 100)) ^ m := by
        refine mul_le_mul ?_ (pow_le_pow_left₀ (by norm_num) h8 _) (by positivity) (Real.exp_pos _).le
        linarith [Real.add_one_le_exp ((m : ℝ) / 50)]
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

/-- The expected number of independent sets of size `a + 1` is below `1 / log L`. -/
theorem mu_succ_lt (S : SZ n k p) : v3Mu n p (v3ACut n p + 1) < 1 / Real.log (v3L n) := by
  have hroom := S.room
  have ha := S.a_nat
  have hin : v3ACut n p + 1 ≤ n := by
    have : v3ACut n p * (m0 n p + 1) = v3ACut n p * m0 n p + v3ACut n p := by ring
    omega
  by_contra h
  have h5 : v3ACut n p + 1 ≤ v3ACut n p := by
    conv_rhs => unfold v3ACut
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_lt.mp h⟩)
  omega

/-- A lower bound for `𝔉_k` by its empty term. -/
theorem F_ge (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : Real.log (wt n k p ∅) ≤ F n k p G := by
  unfold F
  refine Real.log_le_log (wt_pos _ _ _ _) ?_
  unfold flZ
  exact Finset.single_le_sum (f := wt n k p) (fun M _ => (wt_pos _ _ _ M).le) (empty_mem_matchingsIn _ _)

/-- Nonempty colorings with classes of size at most `a`. -/
noncomputable def neC (n k a : ℕ) : Finset (Fin n → Fin k) :=
  Finset.univ.filter fun σ => ∀ c, 1 ≤ (colorClassFinset σ c).card ∧ (colorClassFinset σ c).card ≤ a

/-- **The exceptional event of the upper bound.** -/
theorem upper_event (S : SZ n k p) (x : ℝ) (hx : x ≤ 0) :
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ F n k p G < x)
      ≤ Real.exp x + 1 / Real.log (v3L n) + Real.exp (-(m0 n p : ℝ) / 10) := by
  have hp0 := S.hp0.le
  have hp1 := S.hp1
  have hlogL : 0 < Real.log (v3L n) := by have := S.logL_ge; linarith [S.hH]
  by_cases hW : 1 ≤ wt n k p ∅
  · have h0 : gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ F n k p G < x) ≤ 0 := by
      refine (gnpProb_mono (E₂ := fun _ => False) hp0 hp1.le fun G h1 => ?_).trans
        (by simp [gnpProb])
      linarith [F_ge n k p G, Real.log_nonneg hW, h1.2]
    refine h0.trans ?_
    positivity
  have ha := S.a_nat
  set a := v3ACut n p with hadef
  have hcap : cap n p + 1 = a - 2 := by unfold cap; omega
  set T := neC n k a with hTdef
  have hTm : ∀ σ ∈ T, ∀ c, 1 ≤ (colorClassFinset σ c).card ∧ (colorClassFinset σ c).card ≤ a :=
    fun σ h => (Finset.mem_filter.mp h).2
  set T1 := T.filter fun σ => (sofC (cap n p) σ).card ≤ mStar n p with hT1
  set T2 := T.filter fun σ => ¬ (sofC (cap n p) σ).card ≤ mStar n p with hT2
  have hlab : ∀ σ ∈ T, ∀ c, cap n p + 1 ≤ (colorClassFinset σ c).card →
      colorClassFinset σ c ∈ labels n a := by
    intro σ hσ c hc
    have := (hTm σ hσ c).2
    rw [mem_labels]; omega
  have hf : (0 : ℝ) < k.factorial := by positivity
  -- the decomposition of the event
  have hsub : ∀ G : SimpleGraph (Fin n), (G.chromaticNumber ≤ (k : ℕ∞) ∧ F n k p G < x) →
      (Real.exp (-x) ≤ (coloringSubsetCount T1 G : ℝ) / (k.factorial : ℝ)
          / flZ (mStar n p) (wt n k p) (avail n p G)) ∨
      (1 ≤ indepSetCount G (a + 1)) ∨
      (1 ≤ (coloringSubsetCount T2 G : ℝ) / (k.factorial : ℝ)) := by
    rintro G ⟨hchi, hF⟩
    by_cases hI : 1 ≤ indepSetCount G (a + 1)
    · exact Or.inr (Or.inl hI)
    have hno : ∀ V : Finset (Fin n), V.card = a + 1 → ¬ isIndepSet G V := by
      intro V hVc hV
      refine hI ?_
      unfold indepSetCount
      exact Finset.card_pos.mpr ⟨V, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hVc⟩, hV⟩⟩
    obtain ⟨C⟩ : G.Colorable k := (chromaticNumber_le_iff_colorable_bridge G).mp hchi
    have hbdd : ∀ c : Fin k, (colorClassFinset (fun v => C v) c).card ≤ a := by
      intro c
      by_contra hgt; push Not at hgt
      rcases Finset.exists_subset_card_eq hgt with ⟨V, hVc, hcardV⟩
      apply hno V hcardV
      intro u hu v hv hadj
      have h1 : C u = c := (Finset.mem_filter.mp (hVc hu)).2
      have h2 : C v = c := (Finset.mem_filter.mp (hVc hv)).2
      exact C.valid hadj (h1.trans h2.symm)
    have hkn : k ≤ n := by exact_mod_cast S.k_bounds.2.2
    obtain ⟨τ, hprop, hsurj, hτ⟩ :=
      exists_surjective_properMap_of_bounded hkn (by omega : 1 ≤ a) (fun v => C v)
        (fun _ _ hadj => C.valid hadj) hbdd
    let permMap : Equiv.Perm (Fin k) → (Fin n → Fin k) := fun π v => π (τ v)
    have hinj : Function.Injective permMap := by
      intro π₁ π₂ heq
      apply Equiv.ext; intro c
      rcases hsurj c with ⟨v, rfl⟩
      exact congrFun heq v
    have hclass : ∀ (π : Equiv.Perm (Fin k)) (c : Fin k),
        colorClassFinset (permMap π) c = colorClassFinset τ (π.symm c) := by
      intro π c; ext v
      simp only [colorClassFinset, permMap, Finset.mem_filter, Finset.mem_univ, true_and]
      exact π.eq_symm_apply.symm
    have hT' : ∀ π, permMap π ∈ T := by
      intro π
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
      rw [hclass]
      refine ⟨?_, hτ _⟩
      rcases hsurj (π.symm c) with ⟨v, hv⟩
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hsof : ∀ π, sofC (cap n p) (permMap π) = sofC (cap n p) τ := by
      intro π; ext W
      simp only [sofC, labC, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, h1, h2⟩
        rw [hclass] at h1 h2
        exact ⟨π.symm c, h1, h2⟩
      · rintro ⟨c, h1, h2⟩
        refine ⟨π c, ?_, ?_⟩ <;> rw [hclass, Equiv.symm_apply_apply] <;> assumption
    have hpp : ∀ π, isProperMap G (permMap π) := fun π u v hadj hEq =>
      hprop u v hadj (π.injective hEq)
    have hcount : ∀ T' : Finset (Fin n → Fin k), (∀ π, permMap π ∈ T') →
        1 ≤ (coloringSubsetCount T' G : ℝ) / (k.factorial : ℝ) := by
      intro T' h
      rw [one_le_div hf]
      have h1 : Finset.univ.image permMap ⊆ T'.filter (isProperMap G) := by
        intro σ hσ
        rcases Finset.mem_image.mp hσ with ⟨π, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨h π, hpp π⟩
      have h2 := Finset.card_le_card h1
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h2
      exact_mod_cast h2
    by_cases hmany : (sofC (cap n p) τ).card ≤ mStar n p
    · left
      have h1 := hcount T1 fun π => Finset.mem_filter.mpr ⟨hT' π, by rw [hsof]; exact hmany⟩
      have hR : 0 < flZ (mStar n p) (wt n k p) (avail n p G) := flZ_pos (wt_pos n k p) _
      have h2 : flZ (mStar n p) (wt n k p) (avail n p G) ≤ Real.exp x :=
        ((Real.log_lt_iff_lt_exp hR).mp hF).le
      rw [le_div_iff₀ hR]
      calc _ ≤ Real.exp (-x) * Real.exp x := by gcongr
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ _ := h1
    · exact Or.inr (Or.inr (hcount T2 fun π => Finset.mem_filter.mpr ⟨hT' π, by rw [hsof]; exact hmany⟩))
  refine (gnpProb_mono hp0 hp1.le hsub).trans ((gnpProb_union_le hp0 hp1.le _ _).trans ?_)
  have hu := gnpProb_union_le (n := n) hp0 hp1.le (fun G => 1 ≤ indepSetCount G (a + 1))
    (fun G => 1 ≤ (coloringSubsetCount T2 G : ℝ) / (k.factorial : ℝ))
  -- the Markov term
  have hE1 : gnpProb n p (fun G => Real.exp (-x) ≤ (coloringSubsetCount T1 G : ℝ) / (k.factorial : ℝ)
          / flZ (mStar n p) (wt n k p) (avail n p G)) ≤ Real.exp x := by
    have hm := gnpExp_markov (n := n) hp0 hp1.le (Real.exp_pos (-x))
      (fun G => (coloringSubsetCount T1 G : ℝ) / (k.factorial : ℝ)
          / flZ (mStar n p) (wt n k p) (avail n p G))
      (fun G => div_nonneg (by positivity) (flZ_pos (wt_pos n k p) _).le)
    have hr := ratio_le_one (n := n) (k := k) hp0 hp1 (cap n p) (mStar n p) (labels n a) (wt n k p)
      (wt_pos n k p) T1 (fun σ hσ c => (hTm σ (Finset.mem_filter.mp hσ).1 c).1)
      (fun σ hσ => sofC_mem (hlab σ (Finset.mem_filter.mp hσ).1) (Finset.mem_filter.mp hσ).2)
      (fun M hM => S.count_le_wt hM)
    refine hm.trans ?_
    rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact hr
  have hE2 : gnpProb n p (fun G => 1 ≤ indepSetCount G (a + 1)) ≤ 1 / Real.log (v3L n) := by
    refine le_trans ?_ S.mu_succ_lt.le
    rw [v3Mu_eq_gnpExp]
    have hm := gnpExp_markov (n := n) hp0 hp1.le (t := (1 : ℝ)) zero_lt_one
      (fun G => (indepSetCount G (a + 1) : ℝ)) (fun G => Nat.cast_nonneg _)
    rw [div_one] at hm
    exact (gnpProb_mono hp0 hp1.le fun G h => by exact_mod_cast h).trans hm
  have hE3 : gnpProb n p (fun G => 1 ≤ (coloringSubsetCount T2 G : ℝ) / (k.factorial : ℝ))
      ≤ Real.exp (-(m0 n p : ℝ) / 10) := by
    have hm := gnpExp_markov (n := n) hp0 hp1.le (t := (1 : ℝ)) zero_lt_one
      (fun G => (coloringSubsetCount T2 G : ℝ) / (k.factorial : ℝ)) (fun G => by positivity)
    rw [div_one] at hm
    refine hm.trans ?_
    set U : Finset ℕ := {a, a - 1, a - 2} with hU
    have hc := count_le_fibers (n := n) (k := k) hp0 hp1 (cap n p) ((Finset.Ioc (mStar n p) k).biUnion (mt n U)) T2
      (fun σ hσ c => (hTm σ (Finset.mem_filter.mp hσ).1 c).1) (fun σ hσ => by
        have h1 := sofC_mem (hlab σ (Finset.mem_filter.mp hσ).1) (le_refl (sofC (cap n p) σ).card)
        obtain ⟨h2, h3, -⟩ := mem_matchingsIn_iff.mp h1
        refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_Ioc.mpr ⟨not_le.mp (Finset.mem_filter.mp hσ).2, ?_⟩,
          mem_mt.mpr ⟨by rw [← labels_eq_setsOf]; exact h2, h3, rfl⟩⟩
        refine Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_)
        rw [Fintype.card_fin])
    refine hc.trans ?_
    have hdisj : ((Finset.Ioc (mStar n p) k : Finset ℕ) : Set ℕ).PairwiseDisjoint (mt n U) := by
      intro s _ t _ hst
      refine Finset.disjoint_left.mpr fun M h1 h2 => hst ?_
      rw [← (mem_mt.mp h1).2.2, (mem_mt.mp h2).2.2]
    rw [Finset.sum_biUnion hdisj]
    have hd := S.demand_le
    have hms := S.m0_le_mStar'
    have hms' : (m0 n p : ℝ) ≤ mStar n p := by exact_mod_cast hms
    have ht := S.annealed_tail_all (U := U) (m := mStar n p) (by omega) (by linarith [hd.1])
    have hle : ∑ t ∈ Finset.Ioc (mStar n p) k, ∑ M ∈ mt n U t,
        (1 - p) ^ (matchingEdges M).card * (gnpExp (n - (matchingVerts M).card) p
          (fun H => (truncatedColoringCount H (k - M.card) (cap n p) : ℝ)) / ((k - M.card).factorial : ℝ))
        ≤ ∑ t ∈ Finset.Ioc (mStar n p) k, ∑ M ∈ mt n U t, ann n k p M := by
      refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun M hM => ?_
      unfold ann prM
      rw [card_matchingEdges (mem_mt.mp hM).2.1, Finset.prod_pow_eq_pow_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (S.count_le_annW _ _) (pow_nonneg (by linarith) _)
    refine hle.trans (ht.trans ?_)
    calc _ ≤ 1 * Real.exp (-(mStar n p : ℝ) / 10) := by gcongr; exact (not_le.mp hW).le
      _ ≤ _ := by rw [one_mul]; exact Real.exp_le_exp.mpr (by linarith)
  linarith

end SZ

end ChiGnpE2E.Corr
