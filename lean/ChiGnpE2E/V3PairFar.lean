module

public import ChiGnpE2E.V3PairGeometry
public import ChiGnpE2E.V3CappedSecondMoment
import Mathlib.Tactic

/-!
# Pairs that are not nearly equal, with different removed vertices

`v3_two_profile_avg_le` is the permutation average for two different margin
vectors. `v3_far_pairs` sums it over all ways to colour the vertices outside
the core.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- Regions I and III for two colourings with different class sizes. -/
theorem v3_two_profile_avg_le {v l U_card M A₀ m₂ : ℕ} {g_cut : ℝ}
    (hv : 20000 ≤ v) (hl : 2 ≤ l) (hA₀ : 1 ≤ A₀) (hm₂_ge3 : 3 ≤ m₂) (h2m₂ : A₀ < 2 * m₂)
    (hU_ge : v.choose 2 ≤ U_card) (hM : 2 * M ≤ U_card)
    (b : Fin l → ℕ) (σ₀ τ₀ : Fin v → Fin l)
    (hσ₀ : ∀ i : Fin l, (colorClassFinset σ₀ i).card ≤ A₀) (hτ₀_mem : τ₀ ∈ mapsWithProfile b)
    (hb_max : ∀ i : Fin l, b i ≤ A₀)
    (hFsum : 4 * ((monoEdges σ₀).card + (monoEdges τ₀).card) ≤ U_card)
    (hA₀_v : (A₀ : ℝ) ^ 8 ≤ (v : ℝ) / (2 * (10 : ℝ) ^ 12))
    (hlogl : 100 ≤ Real.log (l : ℝ))
    (hA₀_s' : (v : ℝ) / (l : ℝ) ≤ (A₀ : ℝ))
    (hA₀_2s' : (A₀ : ℝ) ≤ 2 * ((v : ℝ) / (l : ℝ)))
    (hm₂_lo : (85 / 100 : ℝ) * ((v : ℝ) / (l : ℝ)) ≤ (m₂ : ℝ))
    (hA₀_log : Real.log (A₀ : ℝ) ≤ (1 / 100 : ℝ) * Real.log (l : ℝ))
    (hqU_pos : 0 < -Real.log (1 - (M : ℝ) / (U_card : ℝ)))
    (hθ_le_32q : -Real.log (1 - (M : ℝ) / (U_card : ℝ))
        + ((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ))
        ≤ (3 / 2 : ℝ) * (-Real.log (1 - (M : ℝ) / (U_card : ℝ))))
    (hθ_le_δ : -Real.log (1 - (M : ℝ) / (U_card : ℝ))
        + ((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ))
        ≤ Real.exp (-100) / 100)
    (hqU_s'_lo : 2 * Real.log (l : ℝ) - 1 ≤ (-Real.log (1 - (M : ℝ) / (U_card : ℝ))) * ((v : ℝ) / (l : ℝ)))
    (hθ_s'_hi : (-Real.log (1 - (M : ℝ) / (U_card : ℝ))
        + ((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ)))
        * ((v : ℝ) / (l : ℝ))
        ≤ 2 * Real.log (l : ℝ) + Real.exp (-100) / 100)
    (hg_cut_pos : 0 < g_cut) (hg_cut_le : g_cut ≤ (v : ℝ) / 4)
    (hsmall_err : (2 * g_cut + 8 * (((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
        + 4 * (((M : ℝ) / (U_card : ℝ) / (1 - (M : ℝ) / (U_card : ℝ)))
            * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / (U_card : ℝ)))) * (A₀ : ℝ) ^ 2)
        * (A₀ : ℝ) / (v : ℝ) ≤ 1 / 10)
    (hcell_err : (2 * ((A₀ : ℝ) - (v : ℝ) / (l : ℝ)) * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2
        + Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1))) / (m₂ : ℝ) ≤ Real.exp (-100) / 8)
    (htail_sum : (-Real.log (1 - (M : ℝ) / (U_card : ℝ))) * (A₀ : ℝ)
        * (∑ i : Fin l, max (((colorClassFinset σ₀ i).card : ℝ) - (v : ℝ) / (l : ℝ)
            - (Real.exp (-100) / 16) * (m₂ : ℝ) / ((-Real.log (1 - (M : ℝ) / (U_card : ℝ))) * (A₀ : ℝ))) 0)
        ≤ (Real.exp (-100) / 16) * g_cut)
    (hlogl_gcut : Real.log (l : ℝ) ≤ (Real.exp (-100) / 4) * g_cut) :
    let F₁ : ℕ := (monoEdges σ₀).card
    let F₂ : ℕ := (monoEdges τ₀).card
    let pU : ℝ := (M : ℝ) / (U_card : ℝ)
    let qU : ℝ := -Real.log (1 - pU)
    let Δθ : ℝ := (pU / (1 - pU)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (U_card : ℝ))
    let θ : ℝ := qU + Δθ
    let lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (v.choose 2 : ℝ)
    let err : ℝ := (pU / (1 - pU)) * (((F₁ : ℝ) + (F₂ : ℝ)) / (2 * (U_card : ℝ)))
        + 8 * pU * ((F₁ : ℝ) ^ 3 + (F₂ : ℝ) ^ 3) / (U_card : ℝ) ^ 2
    let errI : ℝ := (pU / (1 - pU)) * ((F₁ : ℝ) * (F₂ : ℝ))
          * (((U_card : ℝ) - (v.choose 2 : ℝ)) / ((v.choose 2 : ℝ) * (U_card : ℝ)))
        + 4 * lam * Δθ + err
    let δ : ℝ := Real.exp (-100)
    let C_med : ℝ := Real.exp 103
    let S_med : ℝ := ∑ i : Fin l, ∑ j : Fin l, ∑ m ∈ Finset.Icc 3 (m₂ - 1),
        (C_med * ((colorClassFinset σ₀ i).card : ℝ) * ((colorClassFinset τ₀ j).card : ℝ) / (v : ℝ)) ^ m
          * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)
    let S_large : ℝ := ∑ h ∈ Finset.Icc m₂ A₀,
        ((∑ i : Fin l, ((colorClassFinset σ₀ i).card.choose h : ℝ))
          * (∑ j : Fin l, ((colorClassFinset τ₀ j).card.choose h : ℝ)))
          / ((v.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ)))
    (∑ τ ∈ mapsWithProfile (n := v) b,
        if (v3LargeMass m₂ σ₀ τ : ℝ) ≤ (1 - δ) * (v : ℝ)
        then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ τ)
        else 0) / ((mapsWithProfile (n := v) b).card : ℝ)
      ≤ ((1 + 1 / (A₀ : ℝ) + 800 * (A₀ : ℝ) ^ 3 / Real.sqrt (v : ℝ))
            + 4 * Real.exp (-((A₀ : ℝ) ^ 2))) * Real.exp errI
        + 6 * Real.exp errI
            * ((Real.exp S_med - 1)
                + Real.exp S_med * ((Real.exp (2 * S_large) - 1) + Real.exp (-(δ / 4) * g_cut))) := by
  intro F₁ F₂ pU qU Δθ θ lam err errI δ C_med S_med S_large
  rw [avg_mapsWithProfile_eq_avg_perm b τ₀ hτ₀_mem]
  have hτ₀ : ∀ j : Fin l, (colorClassFinset τ₀ j).card ≤ A₀ := fun j => by
    rw [(Finset.mem_filter.mp hτ₀_mem).2 j]; exact hb_max j
  have hθ_le1 : θ ≤ 1 := hθ_le_δ.trans (by
    have h1 : Real.exp (-100 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith)
  have hA₀_v1 : (A₀ : ℝ) ^ 8 ≤ (v : ℝ) / (10 : ℝ) ^ 12 := hA₀_v.trans (by
    have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hI := v3_regionI_perm_le (by omega) hA₀ hU_ge hM σ₀ τ₀ hσ₀ hτ₀ hFsum hA₀_v1 hθ_le1
  have hIII := v3_regionIII_perm_le hv hl hA₀ hm₂_ge3 h2m₂ hU_ge hM σ₀ τ₀ hσ₀ hτ₀ hFsum hA₀_v
    hlogl hA₀_s' hA₀_2s' hm₂_lo hA₀_log hqU_pos hθ_le_32q hθ_le_δ hqU_s'_lo hθ_s'_hi
    hg_cut_pos hg_cut_le hsmall_err hcell_err htail_sum hlogl_gcut
  have hsplit :
      (∑ π : Equiv.Perm (Fin v),
          if (v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ)
          then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
          else 0) / (v.factorial : ℝ)
        ≤ (∑ π : Equiv.Perm (Fin v),
            if ∀ i j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ 2
            then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
            else 0) / (v.factorial : ℝ)
          + (∑ π : Equiv.Perm (Fin v),
              if (0 < ∑ i : Fin l, ∑ j : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j) ∧
                  ((v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ))
              then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
              else 0) / (v.factorial : ℝ) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => ?_) (by positivity)
    have hnn := v3PairRatio_nonneg U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
    by_cases hlight : ∀ i j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ 2
    · by_cases hlm : (v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ)
      · simp only [hlight, hlm, implies_true, and_true, ↓reduceIte]; split_ifs <;> linarith [hnn]
      · simp only [hlight, hlm, implies_true, and_false, ↓reduceIte, add_zero]; exact hnn
    · have hHpos : 0 < ∑ i : Fin l, ∑ j : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j := by
        push Not at hlight; obtain ⟨i, j, hij⟩ := hlight
        have h1 : 3 ≤ heavySkeleton σ₀ (fun w => τ₀ (π w)) i j := by
          unfold heavySkeleton; rw [ite_eq_left_iff.mpr (fun hn => (hn (by omega)).elim)]; omega
        have h2 : heavySkeleton σ₀ (fun w => τ₀ (π w)) i j ≤ ∑ j' : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j' :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have h3 : ∑ j' : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j'
            ≤ ∑ i' : Fin l, ∑ j' : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i' j' :=
          Finset.single_le_sum (f := fun i' => ∑ j' : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i' j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      by_cases hlm : (v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ)
      · simp only [hlight, hHpos, hlm, and_self, ↓reduceIte]; linarith
      · simp only [hlight, hlm, and_false, ↓reduceIte]; linarith
  exact hsplit.trans (add_le_add hI hIII)

/-- Ratios of binomial coefficients decrease when both upper indices are shifted down. -/
theorem v3_choose_ratio_shift {x y M : ℕ} (hxy : x ≤ y) : ∀ d : ℕ, M + d ≤ x →
    ((x - d).choose M : ℝ) / ((y - d).choose M : ℝ) ≤ (x.choose M : ℝ) / (y.choose M : ℝ) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    refine le_trans ?_ (ih (by omega))
    obtain ⟨x', hx'⟩ : ∃ x', x - d = x' + 1 := ⟨x - d - 1, by omega⟩
    obtain ⟨y', hy'⟩ : ∃ y', y - d = y' + 1 := ⟨y - d - 1, by omega⟩
    have hle : x' ≤ y' := by omega
    have hMx : M ≤ x' := by omega
    rw [show x - (d + 1) = x' by omega, show y - (d + 1) = y' by omega, hx', hy']
    have e1 := Nat.choose_mul_succ_eq x' M
    have e2 := Nat.choose_mul_succ_eq y' M
    have p1 : (0 : ℝ) < (y'.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have p2 : (0 : ℝ) < ((y' + 1).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have f1 : (x'.choose M : ℝ) * (x' + 1) = (x' + 1).choose M * ((x' : ℝ) + 1 - M) := by
      have := congrArg (Nat.cast (R := ℝ)) e1
      push_cast [Nat.cast_sub (show M ≤ x' + 1 by omega)] at this; exact this
    have f2 : (y'.choose M : ℝ) * (y' + 1) = (y' + 1).choose M * ((y' : ℝ) + 1 - M) := by
      have := congrArg (Nat.cast (R := ℝ)) e2
      push_cast [Nat.cast_sub (show M ≤ y' + 1 by omega)] at this; exact this
    have hx0 : (0 : ℝ) < x' + 1 := by positivity
    have hy0 : (0 : ℝ) < y' + 1 := by positivity
    have hle' : (x' : ℝ) ≤ y' := by exact_mod_cast hle
    have hMy : (M : ℝ) ≤ x' := by exact_mod_cast hMx
    have g1 : (x'.choose M : ℝ) = (x' + 1).choose M * (((x' : ℝ) + 1 - M) / (x' + 1)) := by
      rw [← mul_div_assoc, eq_div_iff hx0.ne']; exact f1
    have g2 : (y'.choose M : ℝ) = (y' + 1).choose M * (((y' : ℝ) + 1 - M) / (y' + 1)) := by
      rw [← mul_div_assoc, eq_div_iff hy0.ne']; exact f2
    have h1 : ((x' : ℝ) + 1 - M) / (x' + 1) ≤ ((y' : ℝ) + 1 - M) / (y' + 1) := by
      rw [div_le_div_iff₀ hx0 hy0]
      have := mul_le_mul_of_nonneg_left hle' (Nat.cast_nonneg (α := ℝ) M)
      linarith only [this]
    have h2 : 0 < ((y' : ℝ) + 1 - M) / (y' + 1) := div_pos (by linarith) hy0
    rw [g1, g2, mul_div_mul_comm]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one h2).mpr h1)

/-- Dropping pairs that are not shared can only increase the pair ratio. -/
theorem v3PairRatio_drop {U M F₁ F₂ G₁ G₂ C : ℕ} (h1 : F₁ ≤ G₁) (h2 : F₂ ≤ G₂) (hC : C ≤ F₁) (hC' : C ≤ F₂)
    (hU : M + (G₁ + G₂) ≤ U) : v3PairRatio U M G₁ G₂ C ≤ v3PairRatio U M F₁ F₂ C := by
  unfold v3PairRatio
  have s1 := v3_choose_ratio_shift (x := U - (F₁ + G₂ - C)) (y := U - F₁) (M := M) (by omega) (G₁ - F₁) (by omega)
  have s2 := v3_choose_ratio_shift (x := U - (F₁ + F₂ - C)) (y := U - F₂) (M := M) (by omega) (G₂ - F₂) (by omega)
  rw [show U - (F₁ + G₂ - C) - (G₁ - F₁) = U - (G₁ + G₂ - C) by omega, show U - F₁ - (G₁ - F₁) = U - G₁ by omega] at s1
  rw [show U - (F₁ + F₂ - C) - (G₂ - F₂) = U - (F₁ + G₂ - C) by omega, show U - F₂ - (G₂ - F₂) = U - G₂ by omega] at s2
  have n1 : (0 : ℝ) ≤ (U.choose M : ℝ) := Nat.cast_nonneg _
  calc ((U - (G₁ + G₂ - C)).choose M : ℝ) / ((U - G₁).choose M : ℝ) * ((U.choose M : ℝ) / ((U - G₂).choose M : ℝ))
      ≤ ((U - (F₁ + G₂ - C)).choose M : ℝ) / ((U - F₁).choose M : ℝ) * ((U.choose M : ℝ) / ((U - G₂).choose M : ℝ)) :=
        mul_le_mul_of_nonneg_right s1 (by positivity)
    _ = ((U - (F₁ + G₂ - C)).choose M : ℝ) / ((U - G₂).choose M : ℝ) * ((U.choose M : ℝ) / ((U - F₁).choose M : ℝ)) := by
        rw [div_mul_div_comm, div_mul_div_comm]; congr 1; ring
    _ ≤ ((U - (F₁ + F₂ - C)).choose M : ℝ) / ((U - F₂).choose M : ℝ) * ((U.choose M : ℝ) / ((U - F₁).choose M : ℝ)) :=
        mul_le_mul_of_nonneg_right s2 (by positivity)
    _ = _ := by rw [div_mul_div_comm, div_mul_div_comm]; congr 1; ring

variable {n l : ℕ}

/-- The far part of the second moment for fixed removed sets, from the estimate on the core. -/
theorem v3_far_pairs {X₁ X₂ Y : Finset (Fin n)} {b : Fin l → ℕ} {g₁ : Fin n → Option (Fin l)}
    (h₁ : ∀ x, g₁ x = none ↔ x ∉ X₁) (hY : Y = X₁ ∩ X₂) (i₀ : Fin l) {U M m₂ G d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hG₁ : (v3PMono g₁).card = G) (hG : ∑ i, (b i).choose 2 = G) (hU : M + (G + G) ≤ U)
    (havg : ∀ c : Fin l → ℕ, (∀ i, c i ≤ b i) → (∀ i, b i ≤ c i + d) →
      ∀ τ₀ ∈ mapsWithProfile (n := Y.card) c,
      (∑ τ ∈ mapsWithProfile (n := Y.card) c,
        if (v3LargeMass m₂ (v3Pull Y i₀ (v3Off (X₁ \ Y) g₁)) τ : ℝ) ≤ (1 - Real.exp (-100)) * (Y.card : ℝ)
        then v3PairRatio U M (monoEdges (v3Pull Y i₀ (v3Off (X₁ \ Y) g₁))).card (monoEdges τ₀).card
          (overlapBadEdges (v3Pull Y i₀ (v3Off (X₁ \ Y) g₁)) τ)
        else 0) / ((mapsWithProfile (n := Y.card) c).card : ℝ) ≤ B) :
    ∑ g₂ ∈ (v3PC X₂ b).filter (fun g => ∀ i, (v3Cls (v3Off Y g) i).card ≤ d),
      (if (v3LargeMass m₂ (v3Pull Y i₀ (v3Off (X₁ \ Y) g₁)) (v3Pull Y i₀ (v3Off (X₂ \ Y) g₂)) : ℝ) ≤
          (1 - Real.exp (-100)) * (Y.card : ℝ)
        then v3PairRatio U M G G (v3PMono g₁ ∩ v3PMono g₂).card else 0) ≤ (v3PC X₂ b).card * B := by
  have hYX₂ : Y ⊆ X₂ := hY ▸ inter_subset_right
  have hYX₁ : Y ⊆ X₁ := hY ▸ inter_subset_left
  set σ := v3Pull Y i₀ (v3Off (X₁ \ Y) g₁)
  let Φ : (Fin n → Option (Fin l)) → ℝ := fun τ =>
    if (v3LargeMass m₂ σ (v3Pull Y i₀ τ) : ℝ) ≤ (1 - Real.exp (-100)) * (Y.card : ℝ)
    then v3PairRatio U M G G (overlapBadEdges σ (v3Pull Y i₀ τ)) else 0
  have hmain : ∀ g ∈ v3PC X₂ b, (∀ i, (v3Cls (v3Off Y g) i).card ≤ d) →
      ∑ τ ∈ v3PC Y (fun i => (v3Cls g i ∩ Y).card), Φ τ ≤
        (v3PC Y (fun i => (v3Cls g i ∩ Y).card)).card * B := by
    intro g hg hd
    let c : Fin l → ℕ := fun i => (v3Cls g i ∩ Y).card
    have hb : ∀ i, b i = (v3Cls (v3Off Y g) i).card + c i := fun i => by
      rw [v3Off_cls, ← (mem_v3PC.mp hg).2 i]; exact (card_sdiff_add_card_inter _ _).symm
    have hcore : v3Off (X₂ \ Y) g ∈ v3PC Y c := by
      refine mem_v3PC.mpr ⟨v3Off_core hYX₂ (mem_v3PC.mp hg).1, fun i => ?_⟩
      rw [v3Off_cls]
      congr 1
      ext x
      simp only [Finset.mem_sdiff, mem_inter]
      constructor
      · rintro ⟨hx, hx'⟩
        exact ⟨hx, by_contra fun hn => hx' ⟨v3Cls_subset hg i hx, hn⟩⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨hx, fun h => h.2 hx'⟩
    let τ₀ := v3Pull Y i₀ (v3Off (X₂ \ Y) g)
    have hτ₀ : τ₀ ∈ mapsWithProfile (n := Y.card) c := by
      obtain ⟨h1, h2⟩ := mem_v3PC.mp hcore
      exact mem_filter.mpr ⟨mem_univ _, fun i => (v3Pull_card h1 i₀ i).trans (h2 i)⟩
    have hav := havg c (fun i => by rw [hb i]; exact Nat.le_add_left _ _)
      (fun i => by have := hd i; rw [hb i]; omega) τ₀ hτ₀
    have hpos : (0 : ℝ) < ((mapsWithProfile (n := Y.card) c).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_, hτ₀⟩)
    rw [div_le_iff₀ hpos] at hav
    change ∑ τ ∈ v3PC Y c, Φ τ ≤ _
    rw [show ∑ τ ∈ v3PC Y c, Φ τ = ∑ τ ∈ mapsWithProfile (n := Y.card) c,
      (if (v3LargeMass m₂ σ τ : ℝ) ≤ (1 - Real.exp (-100)) * (Y.card : ℝ)
        then v3PairRatio U M G G (overlapBadEdges σ τ) else 0) from
        v3PC_bij Y i₀ c (fun τ => if (v3LargeMass m₂ σ τ : ℝ) ≤ (1 - Real.exp (-100)) * (Y.card : ℝ)
          then v3PairRatio U M G G (overlapBadEdges σ τ) else 0)]
    rw [show (v3PC Y (fun i => (v3Cls g i ∩ Y).card)).card = (mapsWithProfile (n := Y.card) c).card from
      v3PC_card_eq Y i₀ c]
    replace hav := hav.trans_eq (mul_comm B _)
    refine le_trans (sum_le_sum fun τ hτ => ?_) hav
    split_ifs
    · have hF₂ : (monoEdges τ).card = (monoEdges τ₀).card := by
        rw [card_monoEdges, card_monoEdges]
        exact sum_congr rfl fun i _ => by rw [(mem_filter.mp hτ).2 i, (mem_filter.mp hτ₀).2 i]
      have hov : overlapBadEdges σ τ = (monoEdges σ ∩ monoEdges τ).card :=
        (card_monoEdges_inter_eq_overlapBadEdges σ τ).symm
      refine v3PairRatio_drop ?_ ?_ ?_ ?_ hU
      · rw [← hG₁, card_monoEdges]
        have h1 : ∀ i, (colorClassFinset σ i).card ≤ (v3Cls g₁ i).card := fun i => by
          rw [v3Pull_card (v3Off_core hYX₁ h₁) i₀, v3Off_cls]; exact card_le_card Finset.sdiff_subset
        have h2 : (v3PMono g₁).card = ∑ i, ((v3Cls g₁ i).card).choose 2 :=
          v3PMono_card (X := X₁) (mem_v3PC.mpr ⟨h₁, fun _ => rfl⟩)
        rw [h2]; exact sum_le_sum fun i _ => Nat.choose_le_choose 2 (h1 i)
      · rw [← hG, card_monoEdges]
        refine sum_le_sum fun i _ => Nat.choose_le_choose 2 ?_
        rw [(mem_filter.mp hτ₀).2 i, hb i]; exact Nat.le_add_left _ _
      · rw [hov]; exact card_le_card inter_subset_left
      · rw [hov, ← hF₂]; exact card_le_card inter_subset_right
    · exact le_rfl
  have key := v3PC_core_sum_le hYX₂ b (fun g => ∀ i, (v3Cls g i).card ≤ d) Φ hmain hB
  refine le_trans (sum_le_sum (g := fun g₂ => Φ (v3Off (X₂ \ Y) g₂)) fun g₂ hg₂ => ?_)
    (le_of_eq_of_le ?_ key)
  · rw [v3PMono_inter_card h₁ (mem_v3PC.mp (mem_filter.mp hg₂).1).1 hY i₀]
  · congr!

end ChiGnpE2E
