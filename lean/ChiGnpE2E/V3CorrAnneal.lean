module

public import ChiGnpE2E.V3CorrSizes
import Mathlib.Tactic

/-!
# Annealed Weights of Matchings (`V3CorrAnneal`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The bound (148) of Paper 13 v4, for matchings with sizes in any set `U` of label sizes. The weight of
a matching is bounded by inserting the *initial* tilt in the minimum that defines the saddle. With this
bound the sum over the next label is an exact identity, and no insertion estimate is needed.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- All vertex sets with size in `U`. -/
noncomputable def setsOf (n : ℕ) (U : Finset ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun W => W.card ∈ U

theorem mem_setsOf {n : ℕ} {U : Finset ℕ} {W : Finset (Fin n)} : W ∈ setsOf n U ↔ W.card ∈ U := by
  simp [setsOf]

theorem labels_eq_setsOf (n a : ℕ) : labels n a = setsOf n {a, a - 1, a - 2} := by
  ext W; rw [mem_labels, mem_setsOf]; simp

/-- Probability that all labels of a matching are available. -/
noncomputable def prM {n : ℕ} (p : ℝ) (M : Finset (Finset (Fin n))) : ℝ :=
  ∏ W ∈ M, (1 - p) ^ (W.card.choose 2)

/-- The demand `∑_{u ∈ U} k π_u(n, k)`. -/
noncomputable def demand (n k : ℕ) (p : ℝ) (U : Finset ℕ) : ℝ :=
  ∑ u ∈ U, (k : ℝ) * v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u

/-- The initial tilt. -/
noncomputable def nu0 (n k : ℕ) (p : ℝ) : ℝ := v3SaddleNu (cap n p) (v3q p) ((n : ℝ) / k)

/-- The normaliser at the initial tilt. -/
noncomputable def Z0 (n k : ℕ) (p : ℝ) : ℝ := tiltedZ (cap n p) (nu0 n k p) (v3q p)

/-- The weight of `v` vertices and `j` classes with the initial tilt in place of the minimiser. -/
noncomputable def annW (n k : ℕ) (p : ℝ) (v j : ℕ) : ℝ :=
  (v.factorial : ℝ) / (j.factorial : ℝ) * (Z0 n k p ^ j / nu0 n k p ^ v)

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem nu0_pos (n k : ℕ) (p : ℝ) : 0 < nu0 n k p := by
  unfold nu0 v3SaddleNu
  split_ifs with hc
  · exact (exists_tiltedMean_eq hc.1 (v3q p) hc.2.1 hc.2.2).choose_spec.1
  · exact one_pos

theorem Z0_pos (n k : ℕ) (p : ℝ) : 0 < Z0 n k p := tiltedZ_pos _ (nu0_pos n k p) _

theorem annW_pos (n k : ℕ) (p : ℝ) (v j : ℕ) : 0 < annW n k p v j := by
  have := nu0_pos n k p
  have := Z0_pos n k p
  unfold annW; positivity

theorem cap_pos (S : SZ n k p) : 1 ≤ cap n p := by unfold cap; have := S.a_nat; omega

theorem mean_lt_cap (S : SZ n k p) {s : ℝ} (hs : s ≤ (n : ℝ) / k) : s < (cap n p : ℝ) := by
  have h1 := S.s_bounds.2
  have h2 := S.aCut_loc.1
  have h3 := S.hH
  rw [S.cap_cast]; linarith

theorem empty_mem (S : SZ n k p) (m : ℕ) (F : Finset (Finset (Fin n))) :
    ∅ ∈ matchingsIn m F := by
  have := S.hk
  exact empty_mem_matchingsIn m F

/-- The saddle weight is at most the weight at the initial tilt. -/
theorem wt_le_annW (S : SZ n k p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p))) :
    wt n k p M ≤ annW n k p (n - (matchingVerts M).card) (k - M.card) := by
  have F := S.mfacts hM
  set v := n - (matchingVerts M).card
  set j := k - M.card
  have hj0 : 0 < j := by have := F.tle; change 0 < k - _; omega
  have hv0 : 0 < v := by have := F.hv; change 0 < n - _; omega
  have hj : (0 : ℝ) < j := by exact_mod_cast hj0
  have hv : (0 : ℝ) < v := by exact_mod_cast hv0
  obtain ⟨hν, hmean⟩ := v3SaddleNu_spec S.cap_pos (v3q p) (div_pos hv hj) (S.mean_lt_cap F.hi)
  have h1 := tilted_legendre_min S.cap_pos (v3q p) (v := (v : ℝ)) (l := (j : ℝ)) hj hν
    (nu0_pos n k p) hmean
  have hZ := Z0_pos n k p
  have hn0 := nu0_pos n k p
  have hvf : (0 : ℝ) < (v.factorial : ℝ) := by positivity
  have hjf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  unfold wt
  rw [← Real.log_le_log_iff (Real.exp_pos _) (annW_pos _ _ _ _ _), Real.log_exp]
  unfold annW v3SInt v3Legendre
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div hvf.ne' hjf.ne',
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  simp only
  unfold Z0
  linarith

theorem wt_empty_eq (S : SZ n k p) : wt n k p ∅ = annW n k p n k := by
  have hj : (0 : ℝ) < k := S.k_pos
  have hn : (0 : ℝ) < n := S.n_pos
  have hZ := Z0_pos n k p
  have hn0 := nu0_pos n k p
  have hvf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hjf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have e : matchingVerts (∅ : Finset (Finset (Fin n))) = ∅ := by simp [matchingVerts]
  unfold wt
  rw [e, Finset.card_empty, Finset.card_empty, Nat.sub_zero, Nat.sub_zero]
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (Real.exp_pos _)) (Set.mem_Ioi.mpr (annW_pos _ _ _ _ _))
  rw [Real.log_exp]
  unfold annW v3SInt v3Legendre
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div hvf.ne' hjf.ne',
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rfl

theorem q_exp (S : SZ n k p) (u : ℕ) :
    Real.exp (-v3q p * ((u.choose 2 : ℕ) : ℝ)) = (1 - p) ^ (u.choose 2) := by
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  unfold v3q
  rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1p]

/-- The exact identity for one more label. -/
theorem annW_step (S : SZ n k p) {v j u : ℕ} (hu : u ≤ v) (hj : 1 ≤ j) :
    (v.choose u : ℝ) * (annW n k p (v - u) (j - 1) * (1 - p) ^ (u.choose 2))
      = annW n k p v j * ((j : ℝ) * v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u) := by
  have hZ := Z0_pos n k p
  have hn0 := nu0_pos n k p
  have hc : (v.choose u : ℝ) * (u.factorial : ℝ) * ((v - u).factorial : ℝ) = (v.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hu
  have hjf : (j.factorial : ℝ) = j * ((j - 1).factorial : ℝ) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm, Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; ring
  have hπ : v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u
      = nu0 n k p ^ u / (u.factorial : ℝ) * (1 - p) ^ (u.choose 2) / Z0 n k p := by
    unfold v3PiExtrap Z0
    change tiltedWeight (nu0 n k p) _ _ / tiltedZ _ (nu0 n k p) _ = _
    unfold tiltedWeight
    rw [S.q_exp]
  have hZj : Z0 n k p ^ j = Z0 n k p ^ (j - 1) * Z0 n k p := by
    rw [← pow_succ]; congr 1; omega
  have hnv : nu0 n k p ^ v = nu0 n k p ^ (v - u) * nu0 n k p ^ u := by
    rw [← pow_add]; congr 1; omega
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have h1 : (u.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((j - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [hπ]
  unfold annW
  rw [← hc, hjf, hZj, hnv]
  field_simp

/-- The number of `u`-sets that avoid the vertices of `M`. -/
theorem card_avoid (M : Finset (Finset (Fin n))) (u : ℕ) :
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun W => W.card = u ∧ ∀ U ∈ M, Disjoint U W)).card
      = (n - (matchingVerts M).card).choose u := by
  have : (Finset.univ : Finset (Finset (Fin n))).filter (fun W => W.card = u ∧ ∀ U ∈ M, Disjoint U W)
      = (matchingVerts M)ᶜ.powersetCard u := by
    ext W
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    have : (∀ U ∈ M, Disjoint U W) ↔ W ⊆ (matchingVerts M)ᶜ := by
      unfold matchingVerts
      rw [Finset.subset_compl_iff_disjoint_left, Finset.disjoint_biUnion_left]
      rfl
    simp only [Finset.mem_univ, true_and, this]
    exact and_comm
  rw [this, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]

/-- Matchings of exactly `t` labels with sizes in `U`. -/
noncomputable def mt (n : ℕ) (U : Finset ℕ) (t : ℕ) : Finset (Finset (Finset (Fin n))) :=
  (matchingsIn t (setsOf n U)).filter fun M => M.card = t

theorem mem_mt {U : Finset ℕ} {t : ℕ} {M : Finset (Finset (Fin n))} :
    M ∈ mt n U t ↔ M ⊆ setsOf n U ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ M.card = t := by
  unfold mt
  rw [Finset.mem_filter, mem_matchingsIn_iff]
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2.le⟩, h.2.2⟩⟩

theorem mt_sub {U : Finset ℕ} (hU : U ⊆ {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2}) {t m : ℕ}
    (ht : t ≤ m) : mt n U t ⊆ matchingsIn m (labels n (v3ACut n p)) := by
  intro M hM
  obtain ⟨h1, h2, h3⟩ := mem_mt.mp hM
  rw [mem_matchingsIn_iff]
  refine ⟨h1.trans fun W hW => ?_, h2, h3.trans_le ht⟩
  rw [labels_eq_setsOf]
  exact mem_setsOf.mpr (hU (mem_setsOf.mp hW))

/-- Annealed weight of a matching. -/
noncomputable def ann (n k : ℕ) (p : ℝ) (M : Finset (Finset (Fin n))) : ℝ :=
  annW n k p (n - (matchingVerts M).card) (k - M.card) * prM p M

theorem prM_pos (S : SZ n k p) (M : Finset (Finset (Fin n))) : 0 < prM p M :=
  Finset.prod_pos fun _ _ => pow_pos (by linarith [S.hp1]) _

theorem ann_pos (S : SZ n k p) (M : Finset (Finset (Fin n))) : 0 < ann n k p M :=
  mul_pos (annW_pos _ _ _ _ _) (S.prM_pos M)

/-- Sum over the next label. -/
theorem sum_next (S : SZ n k p) {U : Finset ℕ}
    (hU : U ⊆ {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2}) {t : ℕ} (ht : t ≤ mStar n p)
    {M : Finset (Finset (Fin n))} (hM : M ∈ mt n U t) :
    ∑ W ∈ (setsOf n U).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W), ann n k p (insert W M)
      ≤ demand n k p U * ann n k p M := by
  have hM' := mt_sub hU (show t ≤ mStar n p + 1 by omega) hM
  have F := S.mfacts hM'
  obtain ⟨-, hMd, hMt⟩ := mem_mt.mp hM
  set v := n - (matchingVerts M).card with hv
  set j := k - M.card with hj
  have hUa : ∀ u ∈ U, u ≤ v3ACut n p := fun u hu => by
    have := hU hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  have hj1 : 1 ≤ j := by have := F.tle; omega
  have h1p : 0 ≤ 1 - p := by linarith [S.hp1]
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
      = annW n k p v j * ((j : ℝ) * v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u) := by
    intro u hu
    rw [Finset.sum_const, card_avoid, nsmul_eq_mul]
    exact S.annW_step (by have := hUa u hu; have := F.hv; omega) hj1
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum] at h2
  have h4 : ∑ u ∈ U, (j : ℝ) * v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u ≤ demand n k p U := by
    unfold demand
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ ?_
    · exact_mod_cast Nat.sub_le _ _
    · exact div_nonneg (tiltedWeight_pos (nu0_pos n k p) _ _).le (Z0_pos n k p).le
  calc _ ≤ prM p M * (annW n k p v j * demand n k p U) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h4 (annW_pos _ _ _ _ _).le))
          (S.prM_pos M).le
    _ = _ := by unfold ann; ring

/-- Removing one label from every matching. -/
theorem sum_mt_succ {U : Finset ℕ} (t : ℕ) (g : Finset (Finset (Fin n)) → ℝ) (hg : ∀ M, 0 ≤ g M) :
    ((t : ℝ) + 1) * ∑ M ∈ mt n U (t + 1), g M
      ≤ ∑ M ∈ mt n U t, ∑ W ∈ (setsOf n U).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W),
          g (insert W M) := by
  have h1 : ((t : ℝ) + 1) * ∑ M ∈ mt n U (t + 1), g M
      = ∑ x ∈ (mt n U (t + 1)).sigma (fun M => M), g x.1 := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    simp only [Finset.sum_const, (mem_mt.mp hM).2.2, nsmul_eq_mul]; push_cast; ring
  rw [h1, Finset.sum_sigma']
  let e : (_ : Finset (Finset (Fin n))) × Finset (Fin n) →
    (_ : Finset (Finset (Fin n))) × Finset (Fin n) := fun x => ⟨x.1.erase x.2, x.2⟩
  have hinj : Set.InjOn e ((mt n U (t + 1)).sigma fun M => M) := by
    rintro ⟨M₁, W₁⟩ h₁ ⟨M₂, W₂⟩ h₂ he
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at h₁ h₂
    simp only [e, Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨h3, rfl⟩ := he
    have h4 : M₁ = M₂ := by
      rw [← Finset.insert_erase h₁.2, h3, Finset.insert_erase h₂.2]
    rw [h4]
  have h2 : ∑ x ∈ (mt n U (t + 1)).sigma (fun M => M), g x.1
      = ∑ y ∈ ((mt n U (t + 1)).sigma (fun M => M)).image e, g (insert y.2 y.1) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [e]
    rw [Finset.insert_erase (Finset.mem_sigma.mp hx).2]
  rw [h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg _
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hM, hW⟩ := Finset.mem_sigma.mp hx
  obtain ⟨m1, m2, m3⟩ := mem_mt.mp hM
  refine Finset.mem_sigma.mpr ⟨mem_mt.mpr ⟨(Finset.erase_subset _ _).trans m1, ?_, ?_⟩,
    Finset.mem_filter.mpr ⟨m1 hW, Finset.notMem_erase _ _, fun V hV => ?_⟩⟩
  · exact m2.subset (by exact_mod_cast Finset.erase_subset _ _)
  · simp only [e]; rw [Finset.card_erase_of_mem hW, m3, Nat.add_sub_cancel]
  · obtain ⟨hne, hV'⟩ := Finset.mem_erase.mp hV
    exact m2 hV' hW hne

/-- (148): the annealed weight of all matchings of size `t` is at most `e^{S(n,k)} D^t / t!`. -/
theorem annealed (S : SZ n k p) {U : Finset ℕ}
    (hU : U ⊆ {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2}) {t : ℕ} (ht : t ≤ mStar n p + 1) :
    ∑ M ∈ mt n U t, ann n k p M ≤ wt n k p ∅ * (demand n k p U ^ t / (t.factorial : ℝ)) := by
  have hD : 0 ≤ demand n k p U := Finset.sum_nonneg fun u _ => mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (tiltedWeight_pos (nu0_pos n k p) _ _).le (Z0_pos n k p).le)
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
    have h1 := sum_mt_succ (n := n) (U := U) t (ann n k p) fun M => (S.ann_pos M).le
    have h2 := Finset.sum_le_sum fun M hM => S.sum_next hU (show t ≤ mStar n p by omega) (M := M) hM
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

/-- The tail of the annealed sum above a size `m`, when the demand is at most `0.325 m`. -/
theorem annealed_tail (S : SZ n k p) {U : Finset ℕ}
    (hU : U ⊆ {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2}) {m m' : ℕ} (hm' : m' ≤ mStar n p)
    (hm : 1000 ≤ m) (hD : demand n k p U ≤ 325 / 1000 * m) :
    ∑ t ∈ Finset.Ioc m m', ∑ M ∈ mt n U t, ann n k p M ≤ wt n k p ∅ * Real.exp (-(m : ℝ) / 10) := by
  have hD0 : 0 ≤ demand n k p U := Finset.sum_nonneg fun u _ => mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (tiltedWeight_pos (nu0_pos n k p) _ _).le (Z0_pos n k p).le)
  have hw := wt_pos n k p (∅ : Finset (Finset (Fin n)))
  have h1 : ∀ t ∈ Finset.Ioc m m', ∑ M ∈ mt n U t, ann n k p M
      ≤ wt n k p ∅ * (884 / 1000 : ℝ) ^ t := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Ioc.mp ht
    refine (S.annealed hU (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hw.le)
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
  have h4 : ∑ t ∈ Finset.Ioc m m', (884 / 1000 : ℝ) ^ t ≤ 10 * (884 / 1000 : ℝ) ^ m := by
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
    rcases le_total m m' with h | h
    · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le h
      have := h5 N
      have : (0 : ℝ) < (884 / 1000 : ℝ) ^ (m + N) := by positivity
      linarith
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  refine h4.trans ?_
  -- `0.884 ≤ e^{-0.12}` and `10 ≤ e^{0.02 m}`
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

end SZ

end ChiGnpE2E.Corr
