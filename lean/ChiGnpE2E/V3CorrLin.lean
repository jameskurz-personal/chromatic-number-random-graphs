module

public import ChiGnpE2E.V3CorrIncr
import Mathlib.Tactic

/-!
# Linearisation When Packing Is Cheap (`V3CorrLin`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

`lin_var`: the variance of `log Z - ∑ log(1 + ρ) N`. `layer_cheap`: at every phase the relative increments
`y_W` are close to `1` in mean square if the typical matchings are small. The proof needs one line: `y_W`
is bounded above by `1 + o(1)` and has mean `1 - o(1)` over `W`, for every list outside a rare set.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- (189). -/
theorem log_concave_bound {ρ y : ℝ} (hρ : 0 ≤ ρ) (hy : 0 ≤ y) :
    |Real.log (1 + ρ * y) - Real.log (1 + ρ)| ≤ |y - 1| * Real.log (1 + ρ) := by
  have h1 : 0 < 1 + ρ := by linarith
  have h2 : 0 < 1 + ρ * y := by positivity
  have hl : 0 ≤ Real.log (1 + ρ) := Real.log_nonneg (by linarith)
  rcases le_total 1 y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log h1 (by nlinarith))), abs_of_nonneg (by linarith)]
    rw [← Real.log_div h2.ne' h1.ne']
    have h3 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    have h4 : (1 + ρ * y) / (1 + ρ) - 1 = (y - 1) * (1 - (1 + ρ)⁻¹) := by field_simp; ring
    rw [h4] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h1) (by linarith))
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log h2 (by nlinarith))), abs_of_nonpos (by linarith)]
    have hJ := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (Real.log (1 + ρ)))
      (show 0 ≤ 1 - y by linarith) hy (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log h1] at hJ
    have h3 : 1 - y + y * (1 + ρ) = 1 + ρ * y := by ring
    rw [h3] at hJ
    have h4 := Real.log_le_log (Real.exp_pos _) hJ
    rw [Real.log_exp] at h4
    linarith

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- The matching sum with the auxiliary cutoff, as a function of the list. -/
noncomputable def ZZ (n k : ℕ) (p : ℝ) (Y : Finset (Finset (Fin n))) : ℝ :=
  flZ (m0 n p) (wt n k p) Y

/-- Expectation under independent labels. -/
noncomputable def EI (n : ℕ) (p : ℝ) (f : Finset (Finset (Fin n)) → ℝ) : ℝ :=
  prodExp (labels n (v3ACut n p)) (lr p) f

/-- The relative increment `y_W`, normalised by `ρ_u`. -/
noncomputable def yy (n k : ℕ) (p : ℝ) (Y : Finset (Finset (Fin n))) (W : Finset (Fin n)) : ℝ :=
  inc (m0 n p) (wt n k p) Y W / ZZ n k p Y / rho n k p W.card

/-- Quenched weight of the matchings with more than `m'` labels. -/
noncomputable def qq (n k : ℕ) (p : ℝ) (m' : ℕ) (Y : Finset (Finset (Fin n))) : ℝ :=
  (∑ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => m' < M.card), wt n k p M) / ZZ n k p Y

theorem ZZ_pos (n k : ℕ) (p : ℝ) (Y : Finset (Finset (Fin n))) : 0 < ZZ n k p Y :=
  flZ_pos (wt_pos n k p) Y

theorem prob01 (S : SZ n k p) : Prob01 (labels n (v3ACut n p)) (lr p) := fun W _ =>
  ⟨(lr_mem S.hp0 S.hp1 W).1.le, (lr_mem S.hp0 S.hp1 W).2⟩

theorem card_mem_sz {W : Finset (Fin n)} (hW : W ∈ labels n (v3ACut n p)) : W.card ∈ sz n p := by
  rw [labels_eq_setsOf] at hW; exact mem_setsOf.mp hW

theorem rho_pos (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) : 0 < rho n k p u := by
  rw [rho_eq]; exact div_pos (S.dem_pos u) (S.mu_pos ((sz_le hu).trans S.aCut_loc.2.2.2))

theorem yy_nonneg (S : SZ n k p) (Y : Finset (Finset (Fin n))) {W : Finset (Fin n)}
    (hW : W ∈ labels n (v3ACut n p)) : 0 ≤ yy n k p Y W :=
  div_nonneg (div_nonneg (inc_nonneg (fun M => (wt_pos n k p M).le) Y W) (ZZ_pos n k p Y).le)
    (S.rho_pos (card_mem_sz hW)).le

/-- The number of labels, weighted by `log(1 + ρ_u)`. -/
noncomputable def Lin (n k : ℕ) (p : ℝ) (Y : Finset (Finset (Fin n))) : ℝ :=
  ∑ W ∈ Y, Real.log (1 + rho n k p W.card)

/-- **Linearisation.** -/
theorem lin_var (S : SZ n k p) :
    prodVar (labels n (v3ACut n p)) (lr p) (fun Y => Real.log (ZZ n k p Y) - Lin n k p Y)
      ≤ ∑ W ∈ labels n (v3ACut n p), lr p W * Real.log (1 + rho n k p W.card) ^ 2
          * EI n p (fun Y => (yy n k p Y W - 1) ^ 2) := by
  have hr := S.prob01
  refine (pe_var_le hr _).trans (Finset.sum_le_sum fun W hW => ?_)
  obtain ⟨r0, r1⟩ := hr W hW
  have hρ := S.rho_pos (card_mem_sz hW)
  set c := Real.log (1 + rho n k p W.card) with hc
  let g : Finset (Finset (Fin n)) → ℝ := fun Y =>
    (Real.log (1 + rho n k p W.card * yy n k p Y W) - c) ^ 2
  have h1 : prodExp (labels n (v3ACut n p)) (lr p) (fun Y =>
        ((Real.log (ZZ n k p (insert W Y)) - Lin n k p (insert W Y))
          - (Real.log (ZZ n k p (Y.erase W)) - Lin n k p (Y.erase W))) ^ 2)
      = prodExp (labels n (v3ACut n p)) (lr p) (fun Y => g (Y.erase W)) := by
    refine pe_congr fun Y _ => ?_
    have hWe : W ∉ Y.erase W := Finset.notMem_erase W Y
    have e0 : insert W Y = insert W (Y.erase W) := by
      by_cases h : W ∈ Y
      · rw [Finset.insert_erase h, Finset.insert_eq_of_mem h]
      · rw [Finset.erase_eq_of_notMem h]
    have hZ := ZZ_pos n k p (Y.erase W)
    have hi := inc_nonneg (m := m0 n p) (fun M => (wt_pos n k p M).le) (Y.erase W) W
    have e1 : ZZ n k p (insert W (Y.erase W))
        = ZZ n k p (Y.erase W) * (1 + rho n k p W.card * yy n k p (Y.erase W) W) := by
      have h2 : ZZ n k p (insert W (Y.erase W))
          = ZZ n k p (Y.erase W) + inc (m0 n p) (wt n k p) (Y.erase W) W := flZ_insert _ hWe
      rw [h2]; unfold yy; field_simp
    have h3 : 0 < 1 + rho n k p W.card * yy n k p (Y.erase W) W := by
      have := S.yy_nonneg (Y.erase W) hW; positivity
    have e2 : Lin n k p (insert W (Y.erase W)) = c + Lin n k p (Y.erase W) := Finset.sum_insert hWe
    rw [e0, e1, Real.log_mul hZ.ne' h3.ne', e2]
    simp only [g]; ring
  rw [h1]
  have h2 := pe_absent hW (lr p) g
  have h3 : (1 - lr p W) * prodExp (labels n (v3ACut n p)) (lr p) (fun Y => g (Y.erase W))
      ≤ prodExp (labels n (v3ACut n p)) (lr p) g := by
    rw [← h2]
    refine pe_mono hr fun Y _ => ?_
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have h4 : prodExp (labels n (v3ACut n p)) (lr p) g
      ≤ c ^ 2 * EI n p (fun Y => (yy n k p Y W - 1) ^ 2) := by
    unfold EI
    rw [← pe_mul]
    refine pe_mono hr fun Y _ => ?_
    have h5 := log_concave_bound hρ.le (S.yy_nonneg Y hW)
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs, mul_pow, sq_abs] at h6
    simp only [g]; linarith
  calc _ = lr p W * ((1 - lr p W) * prodExp (labels n (v3ACut n p)) (lr p) (fun Y => g (Y.erase W))) := by ring
    _ ≤ lr p W * (c ^ 2 * EI n p (fun Y => (yy n k p Y W - 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left (h3.trans h4) r0
    _ = _ := by ring

/-- The normalised fitting probability `𝒫_W`. -/
noncomputable def Pf (n k : ℕ) (p : ℝ) (Y : Finset (Finset (Fin n))) (W : Finset (Fin n)) : ℝ :=
  (∑ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => Fits (m0 n p) M W),
    wt n k p M / Qfit n (n - (matchingVerts M).card) W.card) / ZZ n k p Y

theorem Q_pos (S : SZ n k p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (m0 n p) (labels n (v3ACut n p))) {u : ℕ} (hu : u ≤ v3ACut n p) :
    0 < Qfit n (n - (matchingVerts M).card) u ∧ u ≤ n - (matchingVerts M).card ∧ u ≤ n := by
  have hM0 : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) := by
    rw [mem_matchingsIn_iff] at hM ⊢
    exact ⟨hM.1, hM.2.1, (hM.2.2.trans S.m0_le_mStar').trans (Nat.le_succ _)⟩
  have F := S.mfacts hM0
  have h1 : u ≤ n - (matchingVerts M).card := by have := F.hv; omega
  have h2 : u ≤ n := h1.trans (Nat.sub_le _ _)
  refine ⟨?_, h1, h2⟩
  unfold Qfit
  have h3 : 0 < (n - (matchingVerts M).card).descFactorial u := Nat.descFactorial_pos.mpr h1
  have h4 : 0 < n.descFactorial u := Nat.descFactorial_pos.mpr h2
  positivity

/-- `y_W = e^{± ε} 𝒫_W`. -/
theorem yy_Pf (S : SZ n k p) {Y : Finset (Finset (Fin n))} (hY : Y ⊆ labels n (v3ACut n p))
    {W : Finset (Fin n)} (hW : W ∈ labels n (v3ACut n p)) :
    Real.exp (-epsH p) * Pf n k p Y W ≤ yy n k p Y W ∧
      yy n k p Y W ≤ Real.exp (epsH p) * Pf n k p Y W ∧ 0 ≤ Pf n k p Y W := by
  have hZ := ZZ_pos n k p Y
  have hρ := S.rho_pos (card_mem_sz hW)
  have hset : (matchingsIn (m0 n p) Y).filter (fun M => (∀ U ∈ M, Disjoint U W) ∧ M.card + 1 ≤ m0 n p)
      = (matchingsIn (m0 n p) Y).filter (fun M => Fits (m0 n p) M W) := by
    exact Finset.filter_congr fun M _ => Iff.rfl
  have hterm : ∀ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => Fits (m0 n p) M W),
      Real.exp (-epsH p) * rho n k p W.card * (wt n k p M / Qfit n (n - (matchingVerts M).card) W.card)
        ≤ wt n k p (insert W M) ∧
      wt n k p (insert W M)
        ≤ Real.exp (epsH p) * rho n k p W.card
          * (wt n k p M / Qfit n (n - (matchingVerts M).card) W.card) := by
    intro M hM
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hM
    have hMΛ := matchingsIn_mono_fl hY h1
    have hQ := (S.Q_pos hMΛ (card_le_of_mem_labels hW)).1
    have hM' : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)) := by
      rw [mem_matchingsIn_iff] at hMΛ ⊢
      exact ⟨hMΛ.1, hMΛ.2.1, hMΛ.2.2.trans S.m0_le_mStar'⟩
    obtain ⟨a1, a2⟩ := S.insert_sharp hM' hW h2 (h3.trans S.m0_le_mStar')
    constructor
    · rw [mul_div_assoc', div_le_iff₀ hQ]; linarith
    · rw [mul_div_assoc', le_div_iff₀ hQ]; linarith
  have lo := Finset.sum_le_sum fun M hM => (hterm M hM).1
  have hi := Finset.sum_le_sum fun M hM => (hterm M hM).2
  rw [← Finset.mul_sum] at lo hi
  have hinc : inc (m0 n p) (wt n k p) Y W
      = ∑ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => Fits (m0 n p) M W), wt n k p (insert W M) := by
    unfold inc; rw [hset]
  refine ⟨?_, ?_, ?_⟩
  · unfold yy Pf
    rw [hinc, le_div_iff₀ hρ, le_div_iff₀ hZ]
    refine le_trans (le_of_eq ?_) lo
    field_simp
  · unfold yy Pf
    rw [hinc, div_le_iff₀ hρ, div_le_iff₀ hZ]
    refine hi.trans (le_of_eq ?_)
    field_simp
  · unfold Pf
    refine div_nonneg (Finset.sum_nonneg fun M hM => ?_) hZ.le
    exact div_nonneg (wt_pos n k p M).le (S.Q_pos (matchingsIn_mono_fl hY (Finset.mem_filter.mp hM).1)
      (card_le_of_mem_labels hW)).1.le

/-- Averaged over all sets `W` of size `u`, the fitting probability is exactly `1 - ⟨|M| = m₀⟩`. -/
theorem sum_Pf (S : SZ n k p) {Y : Finset (Finset (Fin n))} (hY : Y ⊆ labels n (v3ACut n p)) {u : ℕ}
    (hu : u ∈ sz n p) :
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, Pf n k p Y W
      = (n.choose u : ℝ) * (1 - qq n k p (m0 n p - 1) Y) := by
  have hZ := ZZ_pos n k p Y
  have hm : 1 ≤ m0 n p := by have := S.demand_le.2; omega
  unfold Pf
  rw [← Finset.sum_div]
  have e1 : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
        ∑ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => Fits (m0 n p) M W),
          wt n k p M / Qfit n (n - (matchingVerts M).card) W.card
      = ∑ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => ¬ m0 n p - 1 < M.card),
          (n.choose u : ℝ) * wt n k p M := by
    have e2 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
        ∑ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => Fits (m0 n p) M W),
          wt n k p M / Qfit n (n - (matchingVerts M).card) W.card
        = ∑ M ∈ matchingsIn (m0 n p) Y, if Fits (m0 n p) M W then
            wt n k p M / Qfit n (n - (matchingVerts M).card) u else 0 := by
      intro W hW
      rw [Finset.sum_filter, (Finset.mem_powersetCard.mp hW).2]
    rw [Finset.sum_congr rfl e2, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨hQ, huv, hun⟩ := S.Q_pos (matchingsIn_mono_fl hY hM) (sz_le hu)
    by_cases hc : m0 n p - 1 < M.card
    · have h1 : ((Finset.univ : Finset (Fin n)).powersetCard u).filter (Fits (m0 n p) M) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun W _ hf => ?_
        have := hf.2; omega
      rw [h1, ite_eq_right (not_not.mpr hc)]; simp
    · have h1 : ((Finset.univ : Finset (Fin n)).powersetCard u).filter (Fits (m0 n p) M)
          = (Finset.univ : Finset (Finset (Fin n))).filter
            (fun W => W.card = u ∧ ∀ U ∈ M, Disjoint U W) := by
        ext W
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_univ, Fits]
        constructor
        · rintro ⟨h2, h3, -⟩; exact ⟨h2, h3⟩
        · rintro ⟨h2, h3⟩; exact ⟨h2, h3, by omega⟩
      rw [h1, card_avoid, ite_eq_left hc]
      have hmu := S.mu_pos hun
      have h1p : (1 - p) ^ (u.choose 2) ≠ 0 := (pow_pos (by linarith [S.hp1]) _).ne'
      have h3 : ((n - (matchingVerts M).card).choose u : ℝ)
          = Qfit n (n - (matchingVerts M).card) u * (n.choose u : ℝ) := by
        rw [Qfit_eq hun S.hp1]
        have hch : (n.choose u : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hun).ne'
        unfold v3Mu; field_simp
      rw [h3]; field_simp
  rw [e1, ← Finset.mul_sum, mul_div_assoc]
  congr 1
  unfold qq
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, Finset.sum_filter_add_sum_filter_not]
  exact div_self hZ.ne'

theorem qq_nonneg (n k : ℕ) (p : ℝ) (m' : ℕ) (Y : Finset (Finset (Fin n))) :
    0 ≤ qq n k p m' Y ∧ qq n k p m' Y ≤ 1 := by
  have hZ := ZZ_pos n k p Y
  refine ⟨div_nonneg (Finset.sum_nonneg fun M _ => (wt_pos n k p M).le) hZ.le, ?_⟩
  unfold qq
  rw [div_le_one hZ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun M _ _ => (wt_pos n k p M).le

/-- **Large matchings are rare in the quenched measure.** -/
theorem quench_tail (S : SZ n k p) {m' : ℕ} (hm : 1000 ≤ m')
    (hD : demand n k p (sz n p) ≤ 325 / 1000 * m') :
    EI n p (qq n k p m') ≤ Real.exp (-(m' : ℝ) / 10) := by
  have hr := S.prob01
  have hw := wt_pos n k p (∅ : Finset (Finset (Fin n)))
  have h1 : ∀ Y ⊆ labels n (v3ACut n p), qq n k p m' Y
      ≤ (wt n k p ∅)⁻¹ * ∑ t ∈ Finset.Ioc m' (m0 n p), ∑ M ∈ mt n (sz n p) t,
          wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0) := by
    intro Y hY
    have hZ : wt n k p ∅ ≤ ZZ n k p Y := flZ_ge_empty _ _
    unfold qq
    rw [div_eq_inv_mul]
    refine mul_le_mul (inv_anti₀ hw hZ) ?_
      (Finset.sum_nonneg fun M _ => (wt_pos n k p M).le) (inv_pos.mpr hw).le
    have hmaps : ∀ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => m' < M.card),
        M.card ∈ Finset.Ioc m' (m0 n p) := fun M hM =>
      Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hM).2,
        (mem_matchingsIn_iff.mp (Finset.mem_filter.mp hM).1).2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun t _ => ?_
    refine (Finset.sum_congr rfl fun M hM => ?_).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (f := fun M =>
        wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0)) ?_ fun M _ _ =>
          mul_nonneg (wt_pos _ _ _ _).le (by split_ifs <;> norm_num))
    · have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).1
      rw [ite_eq_left (mem_matchingsIn_iff.mp h2).1, mul_one]
    · intro M hM
      obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hM
      obtain ⟨h4, h5, -⟩ := mem_matchingsIn_iff.mp (Finset.mem_filter.mp h2).1
      exact mem_mt.mpr ⟨by unfold sz; rw [← labels_eq_setsOf]; exact h4.trans hY, h5, h3⟩
  unfold EI
  refine (pe_mono hr h1).trans ?_
  rw [pe_mul, pe_sum]
  have h2 : ∑ t ∈ Finset.Ioc m' (m0 n p), prodExp (labels n (v3ACut n p)) (lr p)
        (fun Y => ∑ M ∈ mt n (sz n p) t, wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0))
      ≤ ∑ t ∈ Finset.Ioc m' (m0 n p), ∑ M ∈ mt n (sz n p) t, ann n k p M := by
    refine Finset.sum_le_sum fun t ht => ?_
    rw [pe_sum]
    refine Finset.sum_le_sum fun M hM => ?_
    have hMΛ : M ⊆ labels n (v3ACut n p) := by
      have := (mem_mt.mp hM).1; unfold sz at this; rwa [← labels_eq_setsOf] at this
    rw [pe_mul, pe_superset hMΛ]
    refine mul_le_mul_of_nonneg_right (S.wt_le_annW ?_) (S.prM_pos M).le
    refine mt_sub (Finset.Subset.refl _) ?_ hM
    have := (Finset.mem_Ioc.mp ht).2; have := S.m0_le_mStar'; omega
  rw [inv_mul_le_iff₀ hw]
  exact h2.trans (S.annealed_tail (Finset.Subset.refl _) S.m0_le_mStar' hm hD)

/-! ### Layers when typical matchings are small -/

theorem Qinv_gen (S : SZ n k p) {c u : ℕ} (hc : 2 * (c + u) ≤ n) :
    0 < Qfit n (n - c) u ∧ (Qfit n (n - c) u)⁻¹ ≤ Real.exp (2 * (u : ℝ) * (c + u) / n) := by
  have hn := S.n_pos
  have hd1 : (0 : ℝ) < ((n - c).descFactorial u : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show u ≤ n - c by omega)
  have hd2 : (0 : ℝ) < (n.descFactorial u : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show u ≤ n by omega)
  refine ⟨div_pos hd1 hd2, ?_⟩
  unfold Qfit
  rw [inv_div]
  set y : ℝ := ((c : ℝ) + u) / n with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 2 := by
    rw [hy, div_le_iff₀ hn]
    have : (2 : ℝ) * (c + u) ≤ n := by exact_mod_cast hc
    linarith
  have h1y : 0 < 1 - y := by linarith
  have h1 : ((1 - y) * n) ^ u ≤ ((n - c).descFactorial u : ℝ) := by
    have h2 : ((n - c + 1 - u : ℕ) : ℝ) ^ u ≤ ((n - c).descFactorial u : ℝ) := by
      exact_mod_cast Nat.pow_sub_le_descFactorial (n - c) u
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) h2
    have h3 : (1 - y) * n = n - c - u := by rw [hy]; field_simp; ring
    have h4 : ((n - c + 1 - u : ℕ) : ℝ) = n - c + 1 - u := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    rw [h3, h4]; linarith
  have h2 : (n.descFactorial u : ℝ) ≤ (n : ℝ) ^ u := by exact_mod_cast Nat.descFactorial_le_pow n u
  calc (n.descFactorial u : ℝ) / ((n - c).descFactorial u : ℝ) ≤ (n : ℝ) ^ u / ((1 - y) * n) ^ u := by
        gcongr
    _ = (1 / (1 - y)) ^ u := by rw [← div_pow]; congr 1; field_simp
    _ ≤ Real.exp (2 * y) ^ u := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have h3 : 1 / (1 - y) ≤ 2 * y + 1 := by rw [div_le_iff₀ h1y]; nlinarith
        exact h3.trans (Real.add_one_le_exp _)
    _ = Real.exp (u * (2 * y)) := by rw [← Real.exp_natCast_mul]
    _ = _ := by congr 1; rw [hy]; ring

/-- The packing loss for matchings with at most `m'` labels. -/
noncomputable def thP (n : ℕ) (p : ℝ) (m' : ℕ) : ℝ := 2 * (v3ACut n p : ℝ) ^ 2 * (m' + 1) / n

theorem Pf_le (S : SZ n k p) {Y : Finset (Finset (Fin n))} (hY : Y ⊆ labels n (v3ACut n p))
    {W : Finset (Fin n)} (hW : W ∈ labels n (v3ACut n p)) {m' : ℕ}
    (hroom : 2 * (v3ACut n p * (m' + 1)) ≤ n) :
    Pf n k p Y W ≤ Real.exp (thP n p m') + Real.exp (v3L n / 500) * qq n k p m' Y := by
  have hZ := ZZ_pos n k p Y
  have hn := S.n_pos
  have hu := card_le_of_mem_labels hW
  obtain ⟨hQ0, hQ⟩ := S.Qinv_le hu
  unfold Pf qq
  rw [div_le_iff₀ hZ, add_mul, mul_assoc, div_mul_cancel₀ _ hZ.ne']
  have hterm : ∀ M ∈ matchingsIn (m0 n p) Y, wt n k p M / Qfit n (n - (matchingVerts M).card) W.card
      ≤ Real.exp (thP n p m') * wt n k p M
        + (if m' < M.card then Real.exp (v3L n / 500) * wt n k p M else 0) := by
    intro M hM
    have hwM := wt_pos n k p M
    have hMΛ := matchingsIn_mono_fl hY hM
    obtain ⟨hMs, hMd, hMc⟩ := mem_matchingsIn_iff.mp hMΛ
    have hVM : (matchingVerts M).card ≤ v3ACut n p * M.card :=
      matchingVerts_card_le fun W hW => card_le_of_mem_labels (hMs hW)
    rw [div_eq_mul_inv, mul_comm (wt n k p M)]
    split_ifs with hc
    · have h1 : (Qfit n (n - (matchingVerts M).card) W.card)⁻¹ ≤ Real.exp (v3L n / 500) := by
        refine le_trans (inv_anti₀ hQ0 ?_) hQ
        unfold Qfit
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast Nat.descFactorial_le _ (Nat.sub_le_sub_left (hVM.trans (Nat.mul_le_mul_left _ hMc)) _)
      have := mul_le_mul_of_nonneg_right h1 hwM.le
      have := mul_pos (Real.exp_pos (thP n p m')) hwM
      linarith
    · rw [add_zero]
      refine mul_le_mul_of_nonneg_right ?_ hwM.le
      have h2 : (matchingVerts M).card ≤ v3ACut n p * m' :=
        hVM.trans (Nat.mul_le_mul_left _ (not_lt.mp hc))
      have e : v3ACut n p * (m' + 1) = v3ACut n p * m' + v3ACut n p := by ring
      refine (S.Qinv_gen (c := (matchingVerts M).card) (u := W.card) (by omega)).2.trans ?_
      refine Real.exp_le_exp.mpr ?_
      unfold thP
      refine div_le_div_of_nonneg_right ?_ hn.le
      have h3 : (W.card : ℝ) ≤ v3ACut n p := by exact_mod_cast hu
      have h4 : ((matchingVerts M).card : ℝ) ≤ v3ACut n p * m' := by exact_mod_cast h2
      calc 2 * (W.card : ℝ) * ((matchingVerts M).card + W.card)
          ≤ 2 * (v3ACut n p : ℝ) * (v3ACut n p * m' + v3ACut n p) := by gcongr
        _ = _ := by ring
  have h5 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.mul_sum] at h5
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M hM _ => ?_) h5
  exact div_nonneg (wt_pos n k p M).le (S.Q_pos (matchingsIn_mono_fl hY hM) hu).1.le

/-- The error of the cheap linearisation. -/
noncomputable def errB (n : ℕ) (p : ℝ) (m' : ℕ) : ℝ :=
  2 * (Real.exp (epsH p + thP n p m') - 1) ^ 2 + (Real.exp (epsH p + thP n p m') - 1) + epsH p
    + 21 * Real.exp (v3L n / 250) * Real.exp (-(m' : ℝ) / 10)
    + Real.exp (-((m0 n p - 1 : ℕ) : ℝ) / 10)

theorem epsH_pos (S : SZ n k p) : 0 < epsH p ∧ epsH p ≤ 3 / 4 := by
  have hH := S.hH
  have hH0 := S.H_pos
  have h1 : 216 ≤ v3H p ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hH 3]
  unfold epsH
  exact ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith⟩

/-- **One layer when typical matchings are small.** -/
theorem layer_cheap (S : SZ n k p) {m' : ℕ} (hm : 1000 ≤ m')
    (hD : demand n k p (sz n p) ≤ 325 / 1000 * m') (hroom : 2 * (v3ACut n p * (m' + 1)) ≤ n)
    (hm0 : 1000 ≤ m0 n p - 1) (hD0 : demand n k p (sz n p) ≤ 325 / 1000 * (m0 n p - 1 : ℕ))
    {u : ℕ} (hu : u ∈ sz n p) :
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (yy n k p Y W - 1) ^ 2)
      ≤ (n.choose u : ℝ) * errB n p m' := by
  have hr := S.prob01
  obtain ⟨e0, e1⟩ := S.epsH_pos
  have hB : 1 ≤ Real.exp (v3L n / 500) := Real.one_le_exp (by have := S.L_pos; positivity)
  set B := Real.exp (v3L n / 500) with hBdef
  set g := Real.exp (epsH p + thP n p m') - 1 with hg
  have hth : 0 ≤ thP n p m' := by unfold thP; have := S.n_pos; positivity
  have hg0 : 0 ≤ g := by rw [hg]; linarith [Real.one_le_exp (show 0 ≤ epsH p + thP n p m' by linarith)]
  have hexp3 : Real.exp (epsH p) ≤ 3 :=
    (Real.exp_le_exp.mpr (show epsH p ≤ 1 by linarith)).trans (by linarith [Real.exp_one_lt_d9])
  have hch : (0 : ℝ) ≤ (n.choose u : ℝ) := Nat.cast_nonneg _
  have key : ∀ Y ⊆ labels n (v3ACut n p),
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, (yy n k p Y W - 1) ^ 2
        ≤ (n.choose u : ℝ) * ((2 * g ^ 2 + g + epsH p) + 21 * B ^ 2 * qq n k p m' Y
          + qq n k p (m0 n p - 1) Y) := by
    intro Y hY
    obtain ⟨q0, q1⟩ := qq_nonneg n k p m' Y
    obtain ⟨r0, r1⟩ := qq_nonneg n k p (m0 n p - 1) Y
    set q := qq n k p m' Y
    set r := qq n k p (m0 n p - 1) Y
    set η := g + 3 * B * q with hη
    have hη0 : 0 ≤ η := by positivity
    have hWΛ : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, W ∈ labels n (v3ACut n p) := by
      intro W hW
      rw [labels_eq_setsOf]; exact mem_setsOf.mpr ((Finset.mem_powersetCard.mp hW).2 ▸ hu)
    have hpt : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, (yy n k p Y W - 1) ^ 2
        ≤ η ^ 2 + η + (1 - yy n k p Y W) := by
      intro W hW
      obtain ⟨a1, a2, a3⟩ := S.yy_Pf hY (hWΛ W hW)
      have a4 := S.Pf_le hY (hWΛ W hW) hroom
      have a5 := S.yy_nonneg Y (hWΛ W hW)
      have a6 : yy n k p Y W - 1 ≤ η := by
        have h1 := a2.trans (mul_le_mul_of_nonneg_left a4 (Real.exp_pos (epsH p)).le)
        have h2 : Real.exp (epsH p) * (Real.exp (thP n p m') + B * q)
            = Real.exp (epsH p + thP n p m') + Real.exp (epsH p) * (B * q) := by
          rw [Real.exp_add]; ring
        have h3 : Real.exp (epsH p) * (B * q) ≤ 3 * (B * q) :=
          mul_le_mul_of_nonneg_right hexp3 (by positivity)
        rw [hη, hg]; linarith
      rcases le_total 1 (yy n k p Y W) with h | h
      · have := pow_le_pow_left₀ (by linarith) a6 2; linarith
      · have : (yy n k p Y W - 1) ^ 2 ≤ 1 - yy n k p Y W := by nlinarith
        have := sq_nonneg η; linarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : Real.exp (-epsH p) * ((n.choose u : ℝ) * (1 - r))
        ≤ ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, yy n k p Y W := by
      rw [← S.sum_Pf hY hu, Finset.mul_sum]
      exact Finset.sum_le_sum fun W hW => (S.yy_Pf hY (hWΛ W hW)).1
    have h2 : (1 - epsH p) * (1 - r) ≤ Real.exp (-epsH p) * (1 - r) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      linarith [Real.add_one_le_exp (-epsH p)]
    have h3 : 1 - epsH p - r ≤ Real.exp (-epsH p) * (1 - r) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hch
    have h5 : η ^ 2 + η ≤ 2 * g ^ 2 + g + 21 * B ^ 2 * q := by
      have h6 : η ^ 2 ≤ 2 * g ^ 2 + 2 * (3 * B * q) ^ 2 := by rw [hη]; nlinarith [sq_nonneg (g - 3 * B * q)]
      have h7 : (3 * B * q) ^ 2 ≤ 9 * B ^ 2 * q := by
        have : q ^ 2 ≤ q := by nlinarith
        nlinarith [sq_nonneg B]
      have h8 : 3 * B * q ≤ 3 * B ^ 2 * q := by
        have : B ≤ B ^ 2 := by nlinarith
        nlinarith
      rw [hη] at h6 ⊢; linarith
    have h9 := mul_le_mul_of_nonneg_left h5 hch
    nlinarith
  have hsum : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (yy n k p Y W - 1) ^ 2)
      = EI n p (fun Y => ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, (yy n k p Y W - 1) ^ 2) := by
    unfold EI; rw [pe_sum]
  rw [hsum]
  unfold EI
  refine (pe_mono hr key).trans ?_
  have hq1 := S.quench_tail hm hD
  have hq2 := S.quench_tail hm0 hD0
  unfold EI at hq1 hq2
  rw [pe_mul]
  refine mul_le_mul_of_nonneg_left ?_ hch
  have e2 : prodExp (labels n (v3ACut n p)) (lr p) (fun Y => (2 * g ^ 2 + g + epsH p)
        + 21 * B ^ 2 * qq n k p m' Y + qq n k p (m0 n p - 1) Y)
      = (2 * g ^ 2 + g + epsH p) + 21 * B ^ 2 * prodExp (labels n (v3ACut n p)) (lr p) (qq n k p m')
        + prodExp (labels n (v3ACut n p)) (lr p) (qq n k p (m0 n p - 1)) := by
    rw [pe_add, pe_add, pe_const, pe_mul]
  have e3 : B ^ 2 = Real.exp (v3L n / 250) := by
    rw [hBdef, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [e2]
  unfold errB
  rw [← hg, ← e3]
  have := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ 21 * B ^ 2 by positivity)
  linarith

/-- The crude bound for a layer, used for the size `α₊ - 2`. -/
theorem layer_crude (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) :
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (yy n k p Y W - 1) ^ 2)
      ≤ (n.choose u : ℝ) * (4 * Real.exp (v3L n / 250)) := by
  have hr := S.prob01
  have hP := priced_wt S.saddleFacts S.m0_le_mStar'
  have hB : 1 ≤ Real.exp (v3L n / 500) := Real.one_le_exp (by have := S.L_pos; positivity)
  have e3 : Real.exp (v3L n / 500) ^ 2 = Real.exp (v3L n / 250) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hone : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
      EI n p (fun Y => (yy n k p Y W - 1) ^ 2) ≤ 4 * Real.exp (v3L n / 250) := by
    intro W hW
    have hWc := (Finset.mem_powersetCard.mp hW).2
    have hWΛ : W ∈ labels n (v3ACut n p) := by
      rw [labels_eq_setsOf]; exact mem_setsOf.mpr (hWc ▸ hu)
    have hρ := S.rho_pos (card_mem_sz hWΛ)
    unfold EI
    rw [← pe_const (labels n (v3ACut n p)) (lr p) (4 * Real.exp (v3L n / 250))]
    refine pe_mono hr fun Y hY => ?_
    have hZ := ZZ_pos n k p Y
    have h1 : inc (m0 n p) (wt n k p) Y W ≤ (Real.exp (price n k p W.card) - 1) * ZZ n k p Y :=
      inc_le hP hY hWΛ
    have h2 := (S.price_factor (card_mem_sz hWΛ)).1
    have h3 : yy n k p Y W ≤ 2 * Real.exp (v3L n / 500) := by
      unfold yy
      rw [div_le_iff₀ hρ, div_le_iff₀ hZ]
      calc _ ≤ _ := h1
        _ ≤ (2 * rho n k p W.card * Real.exp (v3L n / 500)) * ZZ n k p Y :=
            mul_le_mul_of_nonneg_right h2 hZ.le
        _ = _ := by ring
    have h4 := S.yy_nonneg Y hWΛ
    rw [← e3]
    nlinarith
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The variance bound of `lin_var` by layers. -/
theorem lin_var_layers (S : SZ n k p) :
    prodVar (labels n (v3ACut n p)) (lr p) (fun Y => Real.log (ZZ n k p Y) - Lin n k p Y)
      ≤ ∑ u ∈ sz n p, Real.log (1 + rho n k p u) ^ 2 * ((1 - p) ^ (u.choose 2)
          * ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (yy n k p Y W - 1) ^ 2)) := by
  refine S.lin_var.trans (le_of_eq ?_)
  rw [S.sum_labels]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W hW => ?_
  unfold lr
  rw [(Finset.mem_powersetCard.mp hW).2]; ring

end SZ

end ChiGnpE2E.Corr
