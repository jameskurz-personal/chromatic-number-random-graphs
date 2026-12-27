module

public import ChiGnpE2E.V3CorrThin
public import ChiGnpE2E.V3CorrEndpoint
import Mathlib.Tactic

/-!
# The Gain from the Marginal Layer (`V3CorrGain`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First half of Proposition 16.6 of Paper 13 v4. The labels of the marginal size `u₀` increase `log Z` by at
least `min(k π_{u₀}, μ_{u₀}) / L^{41}`, for most lists. The mean gain is obtained by differentiating in
the thinning parameter (`pe_deriv`), the concentration from (185). This single argument covers both cases of
the printed proof, and all phases, also when `H` is bounded.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

section general

variable {α : Type*} [DecidableEq α]

/-- Derivative of a product expectation in a parameter. -/
theorem pe_deriv {D : Finset α} {r : ℝ → α → ℝ} {r' : α → ℝ} {t : ℝ}
    (h : ∀ W ∈ D, HasDerivAt (fun s => r s W) (r' W) t) (f : Finset α → ℝ) :
    HasDerivAt (fun s => prodExp D (r s) f)
      (∑ W ∈ D, r' W * prodExp D (r t) (fun Y => f (insert W Y) - f (Y.erase W))) t := by
  induction D using Finset.induction_on generalizing f with
  | empty => simpa [pe_empty] using hasDerivAt_const t (f ∅)
  | insert V D hV ih =>
    have h1 := h V (Finset.mem_insert_self _ _)
    have h2 := ih (fun W hW => h W (Finset.mem_insert_of_mem hW)) f
    have h3 := ih (fun W hW => h W (Finset.mem_insert_of_mem hW)) (fun Y => f (insert V Y))
    have h4 := ((h1.const_sub 1).mul h2).add (h1.mul h3)
    have e0 : (fun s => prodExp (insert V D) (r s) f)
        = fun s => (1 - r s V) * prodExp D (r s) f + r s V * prodExp D (r s) (fun Y => f (insert V Y)) :=
      funext fun s => pe_insert hV _ _
    rw [e0]
    refine h4.congr_deriv ?_
    rw [Finset.sum_insert hV]
    have e1 : prodExp (insert V D) (r t) (fun Y => f (insert V Y) - f (Y.erase V))
        = prodExp D (r t) (fun Y => f (insert V Y)) - prodExp D (r t) f := by
      rw [pe_insert hV]
      have c1 : prodExp D (r t) (fun Y => f (insert V Y) - f (Y.erase V))
          = prodExp D (r t) (fun Y => f (insert V Y)) - prodExp D (r t) f := by
        rw [← pe_sub]
        exact pe_congr fun Y hY => by rw [Finset.erase_eq_of_notMem fun h => hV (hY h)]
      have c2 : prodExp D (r t) (fun Y => f (insert V (insert V Y)) - f ((insert V Y).erase V))
          = prodExp D (r t) (fun Y => f (insert V Y)) - prodExp D (r t) f := by
        rw [← pe_sub]
        exact pe_congr fun Y hY => by
          rw [Finset.erase_insert fun h => hV (hY h), Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      rw [c1, c2]; ring
    have e2 : ∑ W ∈ D, r' W * prodExp (insert V D) (r t) (fun Y => f (insert W Y) - f (Y.erase W))
        = (1 - r t V) * (∑ W ∈ D, r' W * prodExp D (r t) (fun Y => f (insert W Y) - f (Y.erase W)))
          + r t V * (∑ W ∈ D, r' W * prodExp D (r t)
              (fun Y => f (insert V (insert W Y)) - f (insert V (Y.erase W)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun W hW => ?_
      have hne : W ≠ V := fun h => hV (h ▸ hW)
      rw [pe_insert hV]
      have c3 : prodExp D (r t) (fun Y => f (insert W (insert V Y)) - f ((insert V Y).erase W))
          = prodExp D (r t) (fun Y => f (insert V (insert W Y)) - f (insert V (Y.erase W))) :=
        pe_congr fun Y _ => by rw [Finset.insert_comm, Finset.erase_insert_of_ne hne.symm]
      rw [c3]; ring
    rw [e1, e2]; ring

/-- Stochastic domination in the coordinates that change. -/
theorem pe_mono_r {D : Finset α} {r r' : α → ℝ} (hr : Prob01 D r) (hr' : Prob01 D r')
    {f : Finset α → ℝ} (h : ∀ W ∈ D, r W = r' W ∨ (r W ≤ r' W ∧ ∀ Y ⊆ D, f Y ≤ f (insert W Y))) :
    prodExp D r f ≤ prodExp D r' f := by
  induction D using Finset.induction_on generalizing f with
  | empty => rw [pe_empty, pe_empty]
  | insert V D hV ih =>
    obtain ⟨h1, h2, h3⟩ := hr.of_insert
    obtain ⟨h1', h2', h3'⟩ := hr'.of_insert
    rw [pe_insert hV, pe_insert hV]
    have a0 := ih h1 h1' (f := f) fun W hW => (h W (Finset.mem_insert_of_mem hW)).imp id fun h4 =>
      ⟨h4.1, fun Y hY => h4.2 Y (hY.trans (Finset.subset_insert _ _))⟩
    have a1 := ih h1 h1' (f := fun Y => f (insert V Y)) fun W hW =>
      (h W (Finset.mem_insert_of_mem hW)).imp id fun h4 =>
        ⟨h4.1, fun Y hY => by
          rw [Finset.insert_comm]; exact h4.2 _ (Finset.insert_subset_insert _ hY)⟩
    have b0 := mul_le_mul_of_nonneg_left a0 (show 0 ≤ 1 - r V by linarith)
    have b1 := mul_le_mul_of_nonneg_left a1 h2
    rcases h V (Finset.mem_insert_self _ _) with h4 | ⟨h4, h5⟩
    · rw [← h4]; linarith
    · have h6 : prodExp D r' f ≤ prodExp D r' (fun Y => f (insert V Y)) :=
        pe_mono h1' fun Y hY => h5 Y (hY.trans (Finset.subset_insert _ _))
      nlinarith

end general

namespace SZ

variable {n k : ℕ} {p : ℝ} {u₀ : ℕ} {D : Finset ℕ} {ϑ : ℝ}

/-- `log Z` is monotone in the list. -/
theorem logZ_mono (n k : ℕ) (p : ℝ) {Y Y' : Finset (Finset (Fin n))} (h : Y ⊆ Y') :
    Real.log (ZZ n k p Y) ≤ Real.log (ZZ n k p Y') :=
  Real.log_le_log (ZZ_pos n k p Y) (Finset.sum_le_sum_of_subset_of_nonneg (matchingsIn_mono_fl h)
    fun M _ _ => (wt_pos n k p M).le)

theorem logZ_step (S : SZ n k p) (Y : Finset (Finset (Fin n))) (W : Finset (Fin n)) :
    Real.log (ZZ n k p (insert W Y)) - Real.log (ZZ n k p (Y.erase W))
      = Real.log (1 + dW n k p (Y.erase W) W) := by
  have := S.hk
  have hWe := Finset.notMem_erase W Y
  have e0 : insert W Y = insert W (Y.erase W) := by
    by_cases h : W ∈ Y
    · rw [Finset.insert_erase h, Finset.insert_eq_of_mem h]
    · rw [Finset.erase_eq_of_notMem h]
  have hZ := ZZ_pos n k p (Y.erase W)
  have hd := dW_nonneg n k p (Y.erase W) W
  have e1 : ZZ n k p (insert W (Y.erase W)) = ZZ n k p (Y.erase W) * (1 + dW n k p (Y.erase W) W) := by
    have : ZZ n k p (insert W (Y.erase W)) = ZZ n k p (Y.erase W)
        + inc (m0 n p) (wt n k p) (Y.erase W) W := flZ_insert _ hWe
    rw [this]; unfold dW; field_simp
  rw [e0, e1, Real.log_mul hZ.ne' (by linarith)]; ring

theorem mem_u₀ {W : Finset (Fin n)} (hu : u₀ ∈ sz n p) (hW : W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀) :
    W ∈ labels n (v3ACut n p) ∧ W.card = u₀ := by
  have hWc := (Finset.mem_powersetCard.mp hW).2
  exact ⟨by rw [labels_eq_setsOf]; exact mem_setsOf.mpr (hWc ▸ hu), hWc⟩

theorem dW_yy (S : SZ n k p) (Y : Finset (Finset (Fin n))) {W : Finset (Fin n)}
    (hW : W ∈ labels n (v3ACut n p)) : dW n k p Y W = rho n k p W.card * yy n k p Y W := by
  have := S.rho_pos (card_mem_sz hW)
  unfold dW yy; field_simp

/-- The mean increment in the thinned model is at least `0.2 log(1 + ρ)`. -/
theorem mean_incr (S : SZ n k p) (T : Thin n k p u₀ D ϑ) :
    (n.choose u₀ : ℝ) * (1 / 5 * Real.log (1 + rho n k p u₀))
      ≤ ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀,
        ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W)) := by
  have hr := probT S T
  have hsub := sub_labels T
  have hρ := S.rho_pos (k := k) T.hu
  have hl0 : 0 ≤ Real.log (1 + rho n k p u₀) := Real.log_nonneg (by linarith)
  obtain ⟨e0, e1⟩ := S.epsH_pos
  have hP := PfT S T (k := k)
  set ℓ := Real.log (1 + rho n k p u₀) with hℓ
  have hone : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀,
      23 / 100 * ℓ * (1 - 1 / 10 ^ 6) - 92 / 100 * ℓ * ET n p u₀ D ϑ (fun Y => (Pf n k p Y W - 1) ^ 2)
        ≤ ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W)) := by
    intro W hW
    obtain ⟨hWΛ, hWc⟩ := mem_u₀ T.hu hW
    have hWT : W ∈ setsOf n (insert u₀ D) := mem_setsOf.mpr (by rw [hWc]; exact Finset.mem_insert_self _ _)
    obtain ⟨r0, r1⟩ := hr W hWT
    have hrs : prT p u₀ ϑ W.card ≤ 1 / 10 ^ 6 :=
      (prT_le S (T.ϑ_pos S).2 _).trans (S.lr_small hWΛ).2
    have h1 := pe_absent hWT (fun W => prT p u₀ ϑ W.card) (fun Y => Real.log (1 + dW n k p Y W))
    have h2 : 0 ≤ ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W)) :=
      pe_nonneg hr fun Y _ => Real.log_nonneg (by linarith [dW_nonneg n k p (Y.erase W) W])
    have h3 : ET n p u₀ D ϑ (fun Y => if W ∈ Y then 0 else Real.log (1 + dW n k p Y W))
        ≤ ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W)) := by
      have h4 : ET n p u₀ D ϑ (fun Y => if W ∈ Y then 0 else Real.log (1 + dW n k p Y W))
          = (1 - prT p u₀ ϑ W.card) * ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W)) := h1
      rw [h4]; exact mul_le_of_le_one_left h2 (by linarith)
    refine le_trans ?_ h3
    have h5 : ET n p u₀ D ϑ (fun Y => 23 / 100 * ℓ * (1 - (if {W} ⊆ Y then (1 : ℝ) else 0))
          - 92 / 100 * ℓ * (Pf n k p Y W - 1) ^ 2)
        ≤ ET n p u₀ D ϑ (fun Y => if W ∈ Y then 0 else Real.log (1 + dW n k p Y W)) := by
      refine pe_mono hr fun Y hY => ?_
      have hq := sq_nonneg (Pf n k p Y W - 1)
      by_cases hWY : W ∈ Y
      · rw [ite_eq_left hWY, ite_eq_left (Finset.singleton_subset_iff.mpr hWY)]
        nlinarith [mul_nonneg hl0 hq]
      · rw [ite_eq_right hWY, ite_eq_right fun h => hWY (Finset.singleton_subset_iff.mp h), sub_zero, mul_one]
        obtain ⟨a1, -, a3⟩ := S.yy_Pf (hY.trans hsub) hWΛ
        rw [S.dW_yy Y hWΛ, hWc]
        rcases le_or_gt (1 / 2) (Pf n k p Y W) with h | h
        · have h6 : 23 / 100 ≤ yy n k p Y W := by
            refine le_trans ?_ a1
            have h7 : 46 / 100 ≤ Real.exp (-epsH p) := by
              have h8 : Real.exp (-(3 / 4)) ≤ Real.exp (-epsH p) := Real.exp_le_exp.mpr (by linarith)
              refine le_trans ?_ h8
              rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
              have h9 : Real.exp (3 / 4 : ℝ) ≤ 2.15 := by
                refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) ?_
                have : Real.exp (3 / 4 : ℝ) ^ 4 = Real.exp 1 ^ 3 := by
                  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
                rw [this]
                calc Real.exp 1 ^ 3 ≤ (2.7183 : ℝ) ^ 3 :=
                      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
                  _ ≤ _ := by norm_num
              linarith
            nlinarith
          have h7 := fl_le_log_one_add_mul (x := rho n k p u₀) (c := 23 / 100) hρ.le (by norm_num) (by norm_num)
          have h8 : Real.log (1 + 23 / 100 * rho n k p u₀) ≤ Real.log (1 + rho n k p u₀ * yy n k p Y W) :=
            Real.log_le_log (by linarith) (by nlinarith)
          nlinarith [mul_nonneg hl0 hq]
        · have h6 : 1 / 4 ≤ (Pf n k p Y W - 1) ^ 2 := by nlinarith
          have h7 : 0 ≤ Real.log (1 + rho n k p u₀ * yy n k p Y W) :=
            Real.log_nonneg (by have := mul_nonneg hρ.le (S.yy_nonneg Y hWΛ); linarith)
          nlinarith [mul_le_mul_of_nonneg_left h6 hl0]
    refine le_trans ?_ h5
    unfold ET
    rw [pe_sub, pe_mul, pe_mul, pe_sub, pe_const, pe_superset (Finset.singleton_subset_iff.mpr hWT),
      Finset.prod_singleton]
    have : 23 / 100 * ℓ * (1 - 1 / 10 ^ 6) ≤ 23 / 100 * ℓ * (1 - prT p u₀ ϑ W.card) := by gcongr
    linarith
  have hsum := Finset.sum_le_sum hone
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  refine le_trans ?_ hsum
  have h2 := mul_le_mul_of_nonneg_left hP (show 0 ≤ 92 / 100 * ℓ by positivity)
  have hch : (0 : ℝ) ≤ (n.choose u₀ : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hch hl0]

/-- The model without the parameter-dependent conditions. -/
structure Lay (n k : ℕ) (p : ℝ) (u₀ : ℕ) (D : Finset ℕ) : Prop where
  hu : u₀ ∈ sz n p
  hD : D ⊆ sz n p
  hnot : u₀ ∉ D
  mid : 4 / 10 * v3L n ≤ Real.log (v3Mu n p u₀)
  dense : ∀ u ∈ D, 149 / 100 * v3L n ≤ Real.log (v3Mu n p u)

/-- The thinning parameter. -/
noncomputable def th0 (n : ℕ) : ℝ := 1 / v3L n ^ 40

theorem Lay.thin (S : SZ n k p) (Q : Lay n k p u₀ D) (h1 : th0 n / 2 ≤ ϑ) (h2 : ϑ ≤ th0 n) :
    Thin n k p u₀ D ϑ := by
  have := S.L_pos
  refine ⟨Q.hu, Q.hD, Q.hnot, ?_, h2, Q.mid, Q.dense⟩
  refine le_trans (le_of_eq ?_) h1
  unfold th0; field_simp

/-- The gain from the marginal layer. -/
noncomputable def gn (n k : ℕ) (p : ℝ) (D : Finset ℕ) (Y : Finset (Finset (Fin n))) : ℝ :=
  Real.log (ZZ n k p Y) - Real.log (ZZ n k p (Y ∩ setsOf n D))

theorem ET_dense (S : SZ n k p) (T : Thin n k p u₀ D ϑ) (f : Finset (Finset (Fin n)) → ℝ) :
    ET n p u₀ D ϑ (fun Y => f (Y ∩ setsOf n D)) = prodExp (setsOf n D) (lr p) f := by
  have := S.hk
  unfold ET
  have hdis : Disjoint (setsOf n {u₀}) (setsOf n D) := by
    rw [Finset.disjoint_left]
    intro W h3 h4
    have h5 := mem_setsOf.mp h3
    rw [Finset.mem_singleton] at h5
    exact T.hnot (h5 ▸ mem_setsOf.mp h4)
  have hun : setsOf n (insert u₀ D) = setsOf n {u₀} ∪ setsOf n D := by
    ext W; simp only [mem_setsOf, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  rw [hun, pe_union hdis, ← pe_const (setsOf n {u₀}) (fun W => prT p u₀ ϑ W.card) (prodExp (setsOf n D) (lr p) f)]
  refine pe_congr fun X hX => ?_
  rw [pe_congr_r (r := fun W => prT p u₀ ϑ W.card) (r' := lr p) fun W hW => by
    have hne : W.card ≠ u₀ := fun h => T.hnot (h ▸ mem_setsOf.mp hW)
    unfold prT lr; rw [ite_eq_right hne]]
  refine pe_congr fun Y hY => ?_
  have h3 : (X ∪ Y) ∩ setsOf n D = Y := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hY]
    have : X ∩ setsOf n D = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hX hdis)
    rw [this, Finset.empty_union]
  rw [h3]

/-- `μ_{u₀} log(1 + ρ_{u₀})`. -/
noncomputable def lay1 (n k : ℕ) (p : ℝ) (u : ℕ) : ℝ := v3Mu n p u * Real.log (1 + rho n k p u)

/-- **The mean gain.** -/
theorem mean_gain (S : SZ n k p) (Q : Lay n k p u₀ D) :
    1 / 10 * th0 n * lay1 n k p u₀ ≤ ET n p u₀ D (th0 n) (gn n k p D) := by
  have hL := S.L_pos
  have hθ : 0 < th0 n := by unfold th0; positivity
  let f : Finset (Finset (Fin n)) → ℝ := fun Y => Real.log (ZZ n k p Y)
  let g : ℝ → ℝ := fun t => ET n p u₀ D t f
  let r' : Finset (Fin n) → ℝ := fun W => if W.card = u₀ then lr p W else 0
  have hder : ∀ t, HasDerivAt g (∑ W ∈ setsOf n (insert u₀ D), r' W
      * ET n p u₀ D t (fun Y => f (insert W Y) - f (Y.erase W))) t := by
    intro t
    refine pe_deriv (r := fun t W => prT p u₀ t W.card) (r' := r') (fun W _ => ?_) f
    simp only [r']
    unfold prT lr
    split_ifs
    · simpa using (hasDerivAt_id t).mul_const ((1 - p) ^ (W.card.choose 2))
    · exact hasDerivAt_const _ _
  have hlt : th0 n / 2 < th0 n := by linarith
  obtain ⟨ξ, hξ, hξ2⟩ := exists_hasDerivAt_eq_slope g _ hlt
    (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
  have T := Q.thin S hξ.1.le hξ.2.le
  have T1 := Q.thin S (ϑ := th0 n) (by linarith) le_rfl
  have T2 := Q.thin S (ϑ := th0 n / 2) le_rfl (by linarith)
  -- the derivative
  have hsum : ∑ W ∈ setsOf n (insert u₀ D), r' W * ET n p u₀ D ξ (fun Y => f (insert W Y) - f (Y.erase W))
      = (1 - p) ^ (u₀.choose 2) * ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀,
        ET n p u₀ D ξ (fun Y => Real.log (1 + dW n k p (Y.erase W) W)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_subset_zero_on_sdiff (fun W hW => ?_) (fun W hW => ?_) fun W hW => ?_).symm
    · exact mem_setsOf.mpr (by rw [(Finset.mem_powersetCard.mp hW).2]; exact Finset.mem_insert_self _ _)
    · have : ¬ W.card = u₀ := fun h => (Finset.mem_sdiff.mp hW).2
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩)
      simp only [r']; rw [ite_eq_right this, zero_mul]
    · have hWc := (Finset.mem_powersetCard.mp hW).2
      simp only [r']; rw [ite_eq_left hWc]
      unfold lr; rw [hWc]
      congr 2; funext Y
      exact (S.logZ_step Y W).symm
  rw [hsum] at hξ2
  have h1 := mean_incr S T (k := k)
  have h1p : 0 < (1 - p) ^ (u₀.choose 2) := pow_pos (by linarith [S.hp1]) _
  have h2 := mul_le_mul_of_nonneg_left h1 h1p.le
  have h3 : (1 - p) ^ (u₀.choose 2) * ((n.choose u₀ : ℝ) * (1 / 5 * Real.log (1 + rho n k p u₀)))
      = 1 / 5 * lay1 n k p u₀ := by unfold lay1 v3Mu; ring
  rw [h3, hξ2, le_div_iff₀ (by linarith)] at h2
  -- compare with the dense layers alone
  have e1 : ET n p u₀ D (th0 n) (gn n k p D)
      = g (th0 n) - prodExp (setsOf n D) (lr p) f := by
    rw [← ET_dense S T1 f]
    have e0 : g (th0 n) = prodExp (setsOf n (insert u₀ D)) (fun W => prT p u₀ (th0 n) W.card) f := rfl
    unfold ET; rw [e0, ← pe_sub]; rfl
  have e2 : prodExp (setsOf n D) (lr p) f ≤ g (th0 n / 2) := by
    rw [← ET_dense S T2 f]
    exact pe_mono (probT S T2) fun Y _ => logZ_mono n k p Finset.inter_subset_left
  rw [e1]
  linarith

/-! ### Concentration of the gain -/

/-- `min(k π_u, μ_u)`. -/
noncomputable def mX (n k : ℕ) (p : ℝ) (u : ℕ) : ℝ := min (dem n k p u) (v3Mu n p u)

theorem lay1_ge (S : SZ n k p) (hu : u₀ ∈ sz n p) : mX n k p u₀ / 2 ≤ lay1 n k p u₀ := by
  have hmu := S.mu_pos ((sz_le hu).trans S.aCut_loc.2.2.2)
  have hρ := S.rho_pos (k := k) hu
  have h1 := mul_le_mul_of_nonneg_left (log_half hρ.le) hmu.le
  refine le_trans (le_of_eq ?_) h1
  unfold mX
  have e : dem n k p u₀ = v3Mu n p u₀ * rho n k p u₀ := by rw [rho_eq]; field_simp
  rw [e, mul_div_assoc', mul_min_of_nonneg _ _ hmu.le, mul_one]

/-- Pointwise sum of the increments. -/
theorem sum_dW_pt (S : SZ n k p) (hu : u₀ ∈ sz n p) {Y : Finset (Finset (Fin n))}
    (hY : Y ⊆ labels n (v3ACut n p)) :
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, (1 - p) ^ (u₀.choose 2) * dW n k p Y W
      ≤ 22 / 10 * dem n k p u₀ := by
  have hρ := S.rho_pos (k := k) hu
  have hmu := S.mu_pos ((sz_le hu).trans S.aCut_loc.2.2.2)
  have hd := S.dem_pos u₀
  have h1p : 0 < (1 - p) ^ (u₀.choose 2) := pow_pos (by linarith [S.hp1]) _
  obtain ⟨e0, e1⟩ := S.epsH_pos
  have hexp : Real.exp (epsH p) ≤ 22 / 10 := by
    refine (Real.exp_le_exp.mpr e1).trans ?_
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) ?_
    have : Real.exp (3 / 4 : ℝ) ^ 4 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 3 ≤ (2.7183 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  have h1 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀,
      (1 - p) ^ (u₀.choose 2) * dW n k p Y W
        ≤ (1 - p) ^ (u₀.choose 2) * rho n k p u₀ * (22 / 10) * Pf n k p Y W := by
    intro W hW
    obtain ⟨hWΛ, hWc⟩ := mem_u₀ hu hW
    obtain ⟨-, a2, a3⟩ := S.yy_Pf hY hWΛ
    rw [S.dW_yy Y hWΛ, hWc]
    calc _ ≤ (1 - p) ^ (u₀.choose 2) * (rho n k p u₀ * (22 / 10 * Pf n k p Y W)) := by
          gcongr; exact a2.trans (mul_le_mul_of_nonneg_right hexp a3)
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, S.sum_Pf hY hu]
  have hq := (qq_nonneg n k p (m0 n p - 1) Y).1
  have hch : (0 : ℝ) ≤ (n.choose u₀ : ℝ) := Nat.cast_nonneg _
  calc _ ≤ (1 - p) ^ (u₀.choose 2) * rho n k p u₀ * (22 / 10) * ((n.choose u₀ : ℝ) * 1) := by
        gcongr; linarith
    _ = 22 / 10 * (rho n k p u₀ * v3Mu n p u₀) := by unfold v3Mu; ring
    _ = _ := by rw [rho_eq, div_mul_cancel₀ _ hmu.ne']

theorem price_incr (S : SZ n k p) {Y : Finset (Finset (Fin n))} (hY : Y ⊆ labels n (v3ACut n p))
    {W : Finset (Fin n)} (hW : W ∈ labels n (v3ACut n p)) :
    0 ≤ Real.log (ZZ n k p (insert W Y)) - Real.log (ZZ n k p Y) ∧
      Real.log (ZZ n k p (insert W Y)) - Real.log (ZZ n k p Y) ≤ price n k p W.card :=
  log_inc_le (priced_wt S.saddleFacts S.m0_le_mStar') hY hW

/-- The variance of the gain. -/
theorem gain_var (S : SZ n k p) (T : Thin n k p u₀ D ϑ) :
    prodVar (setsOf n (insert u₀ D)) (fun W => prT p u₀ ϑ W.card) (gn n k p D)
      ≤ 14 * v3L n ^ 2 * ϑ * mX n k p u₀ + 3 * Real.exp (53 / 100 * v3L n) := by
  have hr := probT S T
  have hsub := sub_labels T
  obtain ⟨t0, t1⟩ := T.ϑ_pos S
  have hL := S.hL
  have hL0 := S.L_pos
  have h1p : ∀ u : ℕ, 0 < (1 - p) ^ (u.choose 2) := fun u => pow_pos (by linarith [S.hp1]) _
  have hd := S.dem_pos u₀
  have hmu := S.mu_pos ((sz_le T.hu).trans S.aCut_loc.2.2.2)
  refine (pe_var_le hr _).trans ?_
  -- drop the factor `1 - r`
  have h0 : ∀ W ∈ setsOf n (insert u₀ D), prT p u₀ ϑ W.card * (1 - prT p u₀ ϑ W.card)
        * prodExp (setsOf n (insert u₀ D)) (fun W => prT p u₀ ϑ W.card)
          (fun Y => (gn n k p D (insert W Y) - gn n k p D (Y.erase W)) ^ 2)
      ≤ prT p u₀ ϑ W.card * ET n p u₀ D ϑ (fun Y => (gn n k p D (insert W Y) - gn n k p D (Y.erase W)) ^ 2) := by
    intro W hW
    obtain ⟨r0, r1⟩ := hr W hW
    have h2 : 0 ≤ ET n p u₀ D ϑ (fun Y => (gn n k p D (insert W Y) - gn n k p D (Y.erase W)) ^ 2) :=
      pe_nonneg hr fun Y _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right r0 (by linarith)) h2
  refine (Finset.sum_le_sum h0).trans ?_
  have hmaps : ∀ W ∈ setsOf n (insert u₀ D), W.card ∈ insert u₀ D := fun W hW => mem_setsOf.mp hW
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_insert T.hnot]
  have hfib : ∀ u ∈ insert u₀ D, (setsOf n (insert u₀ D)).filter (fun W => W.card = u)
      = (Finset.univ : Finset (Fin n)).powersetCard u := by
    intro u hu
    ext W
    simp only [Finset.mem_filter, mem_setsOf, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hu, h⟩⟩
  refine add_le_add ?_ ?_
  · -- the marginal layer
    rw [hfib u₀ (Finset.mem_insert_self _ _)]
    have h1 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, prT p u₀ ϑ W.card
          * ET n p u₀ D ϑ (fun Y => (gn n k p D (insert W Y) - gn n k p D (Y.erase W)) ^ 2)
        ≤ 3 * v3L n * ϑ * ((1 - p) ^ (u₀.choose 2)
          * ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W))) := by
      intro W hW
      obtain ⟨hWΛ, hWc⟩ := mem_u₀ T.hu hW
      have hWD : W ∉ setsOf n D := fun h => T.hnot (hWc ▸ mem_setsOf.mp h)
      have h2 : ET n p u₀ D ϑ (fun Y => (gn n k p D (insert W Y) - gn n k p D (Y.erase W)) ^ 2)
          ≤ 3 * v3L n * ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W)) := by
        unfold ET
        rw [← pe_mul]
        refine pe_mono hr fun Y hY => ?_
        have hYe : Y.erase W ⊆ labels n (v3ACut n p) := ((Finset.erase_subset _ _).trans hY).trans hsub
        have e1 : insert W Y ∩ setsOf n D = Y ∩ setsOf n D := Finset.insert_inter_of_notMem hWD
        have e2 : Y.erase W ∩ setsOf n D = Y ∩ setsOf n D := by
          ext V; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun h' => hWD (h' ▸ h.2), h.1⟩, h.2⟩⟩
        have e3 : gn n k p D (insert W Y) - gn n k p D (Y.erase W) = Real.log (1 + dW n k p (Y.erase W) W) := by
          unfold gn; rw [e1, e2, ← S.logZ_step]; ring
        rw [e3]
        have hd0 := dW_nonneg n k p (Y.erase W) W
        have h3 : 0 ≤ Real.log (1 + dW n k p (Y.erase W) W) := Real.log_nonneg (by linarith)
        have h4 : Real.log (1 + dW n k p (Y.erase W) W) ≤ 3 * v3L n := by
          rw [← S.logZ_step Y W]
          have h5 := (S.price_incr hYe hWΛ).2
          have h6 : insert W (Y.erase W) = insert W Y := by
            by_cases h : W ∈ Y
            · rw [Finset.insert_erase h, Finset.insert_eq_of_mem h]
            · rw [Finset.erase_eq_of_notMem h]
          rw [h6] at h5
          exact h5.trans (S.price_bounds (card_mem_sz hWΛ)).2.1
        rw [sq]; exact mul_le_mul_of_nonneg_right h4 h3
      have e4 : prT p u₀ ϑ W.card = ϑ * (1 - p) ^ (u₀.choose 2) := by
        unfold prT; rw [ite_eq_left hWc, hWc]
      rw [e4]
      calc _ ≤ ϑ * (1 - p) ^ (u₀.choose 2) * (3 * v3L n
            * ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W))) :=
            mul_le_mul_of_nonneg_left h2 (by have := h1p u₀; positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    -- two bounds for the mean increment
    have hA : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, (1 - p) ^ (u₀.choose 2)
        * ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W)) ≤ 3 * v3L n * v3Mu n p u₀ := by
      have h2 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, (1 - p) ^ (u₀.choose 2)
          * ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W))
          ≤ (1 - p) ^ (u₀.choose 2) * (3 * v3L n) := by
        intro W hW
        obtain ⟨hWΛ, hWc⟩ := mem_u₀ T.hu hW
        refine mul_le_mul_of_nonneg_left ?_ (h1p u₀).le
        unfold ET
        rw [← pe_const (setsOf n (insert u₀ D)) (fun W => prT p u₀ ϑ W.card) (3 * v3L n)]
        refine pe_mono hr fun Y hY => ?_
        have hYe : Y.erase W ⊆ labels n (v3ACut n p) := ((Finset.erase_subset _ _).trans hY).trans hsub
        rw [← S.logZ_step Y W]
        have h5 := (S.price_incr hYe hWΛ).2
        have h6 : insert W (Y.erase W) = insert W Y := by
          by_cases h : W ∈ Y
          · rw [Finset.insert_erase h, Finset.insert_eq_of_mem h]
          · rw [Finset.erase_eq_of_notMem h]
        rw [h6] at h5
        exact h5.trans (S.price_bounds (card_mem_sz hWΛ)).2.1
      refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold v3Mu; ring
    have hB : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, (1 - p) ^ (u₀.choose 2)
        * ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W)) ≤ 45 / 10 * dem n k p u₀ := by
      have h2 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, (1 - p) ^ (u₀.choose 2)
          * ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W))
          ≤ 204 / 100 * ET n p u₀ D ϑ (fun Y => (1 - p) ^ (u₀.choose 2) * dW n k p Y W) := by
        intro W hW
        obtain ⟨hWΛ, hWc⟩ := mem_u₀ T.hu hW
        have hWT : W ∈ setsOf n (insert u₀ D) := mem_setsOf.mpr (by rw [hWc]; exact Finset.mem_insert_self _ _)
        have hrs : prT p u₀ ϑ W.card ≤ 1 / 10 ^ 6 := (prT_le S t1 _).trans (S.lr_small hWΛ).2
        have h3 : ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W))
            ≤ ET n p u₀ D ϑ (fun Y => dW n k p (Y.erase W) W) := pe_mono hr fun Y _ => by
          have := dW_nonneg n k p (Y.erase W) W
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + dW n k p (Y.erase W) W by linarith)]
        have h4 := pe_absent hWT (fun W => prT p u₀ ϑ W.card) (fun Y => dW n k p Y W)
        have h5 : prodExp (setsOf n (insert u₀ D)) (fun W => prT p u₀ ϑ W.card)
            (fun Y => if W ∈ Y then 0 else dW n k p Y W) ≤ ET n p u₀ D ϑ (fun Y => dW n k p Y W) := by
          refine pe_mono hr fun Y _ => ?_
          split_ifs
          · exact dW_nonneg n k p Y W
          · exact le_rfl
        rw [h4] at h5
        have h6 : 0 ≤ ET n p u₀ D ϑ (fun Y => dW n k p (Y.erase W) W) :=
          pe_nonneg hr fun Y _ => dW_nonneg _ _ _ _ _
        have h7 : ET n p u₀ D ϑ (fun Y => dW n k p (Y.erase W) W)
            ≤ 204 / 100 * ET n p u₀ D ϑ (fun Y => dW n k p Y W) := by
          have h8 : 1 / 2 * ET n p u₀ D ϑ (fun Y => dW n k p (Y.erase W) W)
              ≤ (1 - prT p u₀ ϑ W.card) * ET n p u₀ D ϑ (fun Y => dW n k p (Y.erase W) W) :=
            mul_le_mul_of_nonneg_right (by linarith) h6
          have h9 := h8.trans h5
          have h10 : 0 ≤ ET n p u₀ D ϑ (fun Y => dW n k p Y W) := pe_nonneg hr fun Y _ => dW_nonneg _ _ _ _ _
          linarith
        have h8 : ET n p u₀ D ϑ (fun Y => (1 - p) ^ (u₀.choose 2) * dW n k p Y W)
            = (1 - p) ^ (u₀.choose 2) * ET n p u₀ D ϑ (fun Y => dW n k p Y W) := pe_mul _ _ _ _
        rw [h8]
        have := mul_le_mul_of_nonneg_left (h3.trans h7) (h1p u₀).le
        linarith
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.mul_sum]
      have h3 : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀,
          ET n p u₀ D ϑ (fun Y => (1 - p) ^ (u₀.choose 2) * dW n k p Y W) ≤ 22 / 10 * dem n k p u₀ := by
        unfold ET
        rw [← pe_sum, ← pe_const (setsOf n (insert u₀ D)) (fun W => prT p u₀ ϑ W.card) (22 / 10 * dem n k p u₀)]
        exact pe_mono hr fun Y hY => S.sum_dW_pt T.hu (hY.trans hsub)
      linarith
    have hC : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, (1 - p) ^ (u₀.choose 2)
        * ET n p u₀ D ϑ (fun Y => Real.log (1 + dW n k p (Y.erase W) W)) ≤ 45 / 10 * v3L n * mX n k p u₀ := by
      unfold mX
      rcases min_choice (dem n k p u₀) (v3Mu n p u₀) with h | h <;> rw [h]
      · refine hB.trans ?_
        have : dem n k p u₀ ≤ v3L n * dem n k p u₀ := le_mul_of_one_le_left hd.le (by linarith)
        linarith
      · refine hA.trans ?_
        have : 0 < v3L n * v3Mu n p u₀ := by positivity
        linarith
    calc _ ≤ 3 * v3L n * ϑ * (45 / 10 * v3L n * mX n k p u₀) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ v3L n ^ 2 * ϑ * mX n k p u₀ := by
            have : 0 ≤ mX n k p u₀ := le_min hd.le hmu.le
            positivity
          nlinarith
  · -- the dense layers
    have h1 : ∀ u ∈ D, ∑ W ∈ (setsOf n (insert u₀ D)).filter (fun W => W.card = u), prT p u₀ ϑ W.card
          * ET n p u₀ D ϑ (fun Y => (gn n k p D (insert W Y) - gn n k p D (Y.erase W)) ^ 2)
        ≤ Real.exp (53 / 100 * v3L n) := by
      intro u hu
      have huS := T.hD hu
      have huI : u ∈ insert u₀ D := Finset.mem_insert_of_mem hu
      have hne : u ≠ u₀ := fun h => T.hnot (h ▸ hu)
      have hmu' := S.mu_pos ((sz_le huS).trans S.aCut_loc.2.2.2)
      rw [hfib u huI]
      have h2 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, prT p u₀ ϑ W.card
            * ET n p u₀ D ϑ (fun Y => (gn n k p D (insert W Y) - gn n k p D (Y.erase W)) ^ 2)
          ≤ (1 - p) ^ (u.choose 2) * price n k p u ^ 2 := by
        intro W hW
        obtain ⟨hWΛ, hWc⟩ := mem_u₀ huS hW
        have e4 : prT p u₀ ϑ W.card = (1 - p) ^ (u.choose 2) := by
          unfold prT; rw [hWc, ite_eq_right hne]
        rw [e4]
        refine mul_le_mul_of_nonneg_left ?_ (h1p u).le
        unfold ET
        rw [← pe_const (setsOf n (insert u₀ D)) (fun W => prT p u₀ ϑ W.card) (price n k p u ^ 2)]
        refine pe_mono hr fun Y hY => ?_
        have hYe : Y.erase W ⊆ labels n (v3ACut n p) := ((Finset.erase_subset _ _).trans hY).trans hsub
        have hWD : W ∈ setsOf n D := mem_setsOf.mpr (hWc ▸ hu)
        have h6 : insert W (Y.erase W) = insert W Y := by
          by_cases h : W ∈ Y
          · rw [Finset.insert_erase h, Finset.insert_eq_of_mem h]
          · rw [Finset.erase_eq_of_notMem h]
        have a1 := S.price_incr hYe hWΛ
        have a2 := S.price_incr (Finset.inter_subset_left (s₂ := setsOf n D) |>.trans hYe) hWΛ
        rw [h6, hWc] at a1
        have e5 : insert W (Y.erase W ∩ setsOf n D) = insert W Y ∩ setsOf n D := by
          rw [← h6, Finset.insert_inter_of_mem hWD]
        rw [e5, hWc] at a2
        have h7 : |gn n k p D (insert W Y) - gn n k p D (Y.erase W)| ≤ price n k p u := by
          unfold gn; rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h7 2
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have e6 : (n.choose u : ℝ) * ((1 - p) ^ (u.choose 2) * price n k p u ^ 2)
          = v3Mu n p u * price n k p u ^ 2 := by unfold v3Mu; ring
      rw [e6]
      have h3 : Real.exp (149 / 100 * v3L n) ≤ v3Mu n p u := (Real.le_log_iff_exp_le hmu').mp (T.dense u hu)
      have h4 := (S.price_factor (k := k) huS).1
      have p0 := (S.price_bounds (k := k) huS).1
      have h5 : price n k p u ≤ 2 * rho n k p u * Real.exp (v3L n / 500) := by
        linarith [Real.add_one_le_exp (price n k p u)]
      have hd' := S.dem_le_n (k := k) huS
      have hd0 := S.dem_pos u
      have h6 : v3Mu n p u * (2 * rho n k p u * Real.exp (v3L n / 500)) ^ 2
          = 4 * dem n k p u ^ 2 * Real.exp (v3L n / 250) / v3Mu n p u := by
        have : Real.exp (v3L n / 250) = Real.exp (v3L n / 500) ^ 2 := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
        rw [this, rho_eq]; field_simp; norm_num
      calc _ ≤ v3Mu n p u * (2 * rho n k p u * Real.exp (v3L n / 500)) ^ 2 := by gcongr
        _ = _ := h6
        _ ≤ 4 * (40 * Real.exp (v3L n)) ^ 2 * Real.exp (v3L n / 250) / Real.exp (149 / 100 * v3L n) := by gcongr
        _ = 6400 * Real.exp (2 * v3L n + v3L n / 250 - 149 / 100 * v3L n) := by
            have e40 : Real.exp (2 * v3L n) = Real.exp (v3L n) ^ 2 := by
              rw [← Real.exp_natCast_mul]; norm_num
            rw [Real.exp_sub, Real.exp_add, e40]; ring
        _ ≤ Real.exp (1 / 100 * v3L n) * Real.exp (2 * v3L n + v3L n / 250 - 149 / 100 * v3L n) := by
            gcongr; linarith [Real.add_one_le_exp (1 / 100 * v3L n)]
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc3 : (D.card : ℝ) ≤ 3 := by
      exact_mod_cast (Finset.card_le_card T.hD).trans (show (sz n p).card ≤ 3 from Finset.card_le_three)
    gcongr

/-- **The gain is at least `min(k π, μ) / L^{41}` for most lists of the thinned model.** -/
theorem gain_prob (S : SZ n k p) (Q : Lay n k p u₀ D) (hX : Real.exp (39 / 100 * v3L n) ≤ mX n k p u₀) :
    ET n p u₀ D (th0 n) (fun Y => if mX n k p u₀ / v3L n ^ 41 ≤ gn n k p D Y then (0 : ℝ) else 1)
      ≤ 1 / v3L n := by
  have hL := S.hL
  have hL0 := S.L_pos
  have hθ : 0 < th0 n := by unfold th0; positivity
  have T := Q.thin S (ϑ := th0 n) (by linarith) le_rfl
  have hr := probT S T
  have hm := mean_gain S Q
  have hl := S.lay1_ge (k := k) Q.hu
  have hv := gain_var S T
  set X := mX n k p u₀ with hXd
  have hX0 : 0 < X := (Real.exp_pos _).trans_le hX
  set t := X / (40 * v3L n ^ 40) with ht
  have ht0 : 0 < t := by positivity
  have hmean : X / v3L n ^ 41 + t ≤ ET n p u₀ D (th0 n) (gn n k p D) := by
    have h1 : 1 / 10 * th0 n * (X / 2) ≤ ET n p u₀ D (th0 n) (gn n k p D) :=
      le_trans (by gcongr) hm
    refine le_trans ?_ h1
    have h2 : X / v3L n ^ 41 ≤ t := by
      rw [ht, div_le_div_iff_of_pos_left hX0 (by positivity) (by positivity)]
      have : v3L n ^ 41 = v3L n * v3L n ^ 40 := by ring
      rw [this]; gcongr; linarith
    have h3 : 1 / 10 * th0 n * (X / 2) = 2 * t := by unfold th0; rw [ht]; field_simp; norm_num
    rw [h3]; linarith
  have hch := pe_chebyshev hr (gn n k p D) ht0
  have hstep : ET n p u₀ D (th0 n) (fun Y => if X / v3L n ^ 41 ≤ gn n k p D Y then (0 : ℝ) else 1)
      ≤ prodVar (setsOf n (insert u₀ D)) (fun W => prT p u₀ (th0 n) W.card) (gn n k p D) / t ^ 2 := by
    refine le_trans (pe_mono hr fun Y _ => ?_) hch
    split_ifs with h1 h2 h2
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
    · exfalso
      apply h2
      rw [not_le] at h1
      have h3 : t ≤ prodExp (setsOf n (insert u₀ D)) (fun W => prT p u₀ (th0 n) W.card) (gn n k p D)
          - gn n k p D Y := by unfold ET at hmean; linarith
      rw [abs_sub_comm]; exact h3.trans (le_abs_self _)
  refine hstep.trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine hv.trans ?_
  -- numerics
  have e1 : 1 / v3L n * t ^ 2 = X ^ 2 / (1600 * v3L n ^ 81) := by rw [ht]; field_simp; norm_num
  rw [e1, le_div_iff₀ (by positivity)]
  have p1 : v3L n ^ 100 ≤ Real.exp (1 / 100 * v3L n) :=
    (S.Lpow (by norm_num)).trans (Real.exp_le_exp.mpr (by linarith))
  have a1 : 14 * v3L n ^ 2 * th0 n * X * (1600 * v3L n ^ 81) ≤ X ^ 2 / 2 := by
    have h2 : 14 * v3L n ^ 2 * th0 n * X * (1600 * v3L n ^ 81) = 22400 * v3L n ^ 43 * X := by
      unfold th0; field_simp; norm_num
    rw [h2]
    have h3 : 44800 * v3L n ^ 43 ≤ X := by
      refine le_trans ?_ hX
      calc 44800 * v3L n ^ 43 ≤ v3L n * v3L n ^ 43 := by gcongr; linarith
        _ = v3L n ^ 44 := by ring
        _ ≤ v3L n ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ _ := p1.trans (Real.exp_le_exp.mpr (by linarith))
    nlinarith
  have a2 : 3 * Real.exp (53 / 100 * v3L n) * (1600 * v3L n ^ 81) ≤ X ^ 2 / 2 := by
    have h2 : 9600 * v3L n ^ 81 ≤ Real.exp (1 / 100 * v3L n) := by
      refine le_trans ?_ p1
      calc 9600 * v3L n ^ 81 ≤ v3L n * v3L n ^ 81 := by gcongr; linarith
        _ = v3L n ^ 82 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : Real.exp (53 / 100 * v3L n) * Real.exp (1 / 100 * v3L n) ≤ X ^ 2 := by
      have h4 := pow_le_pow_left₀ (Real.exp_pos _).le hX 2
      refine le_trans ?_ h4
      rw [← Real.exp_add, ← Real.exp_natCast_mul]
      exact Real.exp_le_exp.mpr (by push_cast; linarith)
    have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (53 / 100 * v3L n)).le
    nlinarith
  linarith

end SZ

end ChiGnpE2E.Corr
