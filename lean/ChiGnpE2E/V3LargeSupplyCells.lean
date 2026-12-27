module

public import ChiGnpE2E.V3LargeSupplyBand
public import ChiGnpE2E.V3CappedSecondMoment
import Mathlib.Tactic

/-!
# Large-Supply Residual Cell Sums (`V3LargeSupplyCells`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

After peeling off the common top (`a`-element) classes of a pair of colourings, the residual pair has no
common top class. This module bounds the residual pair-ratio average in the large-supply regime
(Paper 13 v3, Section 11.4; `139B` §13.3):
1. `v3ls_regionIII_perm_le`: the heavy-skeleton bound with all cells capped at `A₁ ≤ A₀`;
2. `v3ls_residual_avg`: light tables average to `1 + o(1)` and tables with another heavy cell to `o(1)`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

private theorem nat_descFactorial_mul_fact_sub {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial]
  exact Nat.choose_mul_factorial_mul_factorial hk

private theorem exists_mem_mapsWithProfile {n k : ℕ} (b : Fin k → ℕ) (hsum : ∑ j : Fin k, b j = n) :
    ∃ σ : Fin n → Fin k, σ ∈ mapsWithProfile b := by
  have hprod := card_maps_with_profile_mul_prod_factorial b hsum
  have hpos : 0 < (mapsWithProfile (n := n) b).card := by
    by_contra h0
    have hz : (mapsWithProfile (n := n) b).card = 0 := by omega
    unfold mapsWithProfile at hz; rw [hz, zero_mul] at hprod
    exact (Nat.factorial_pos n).ne' hprod.symm
  exact Finset.card_pos.mp hpos

private theorem v3_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private theorem v3_prod_matrix_eq_suppT {l m₂ A₀ : ℕ} (G : Fin l → Fin l → ℕ)
    (hG_t : ∀ i j : Fin l, G i j = 0 ∨ m₂ ≤ G i j) (hG_A : ∀ i j : Fin l, G i j ≤ A₀)
    (hm₂ : 1 ≤ m₂) (f : Fin l → Fin l → ℕ → ℝ) (hf0 : ∀ i j : Fin l, f i j 0 = 1) :
    let T_cells : Finset (Fin l × Fin l × ℕ) :=
      (Finset.univ : Finset (Fin l)) ×ˢ ((Finset.univ : Finset (Fin l)) ×ˢ Finset.Icc m₂ A₀)
    ∏ i : Fin l, ∏ j : Fin l, f i j (G i j)
      = ∏ t ∈ T_cells.filter (fun t => G t.1 t.2.1 = t.2.2), f t.1 t.2.1 t.2.2 := by
  intro T_cells
  rw [← Finset.prod_product']
  have hflt : ∏ p ∈ (Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l)), f p.1 p.2 (G p.1 p.2)
      = ∏ p ∈ ((Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l))).filter (fun p => 0 < G p.1 p.2), f p.1 p.2 (G p.1 p.2) := by
    symm; refine Finset.prod_subset (Finset.filter_subset _ _) fun p _ hnot => ?_
    have h0 : G p.1 p.2 = 0 := by by_contra h; exact hnot (Finset.mem_filter.mpr ⟨‹_›, by omega⟩)
    rw [h0, hf0]
  rw [hflt]
  refine Finset.prod_bij (fun p _ => (p.1, p.2, G p.1 p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have hpos : 0 < G p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hm : m₂ ≤ G p.1 p.2 := (hG_t p.1 p.2).resolve_left (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hm, hG_A p.1 p.2⟩⟩⟩, rfl⟩
  · intro p₁ _ p₂ _ h; rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
  · intro t ht
    have h1 := Finset.mem_filter.mp ht
    have hm : m₂ ≤ t.2.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp h1.1).2).2).1
    have hgt : G t.1 t.2.1 = t.2.2 := h1.2
    have hpos : 0 < G t.1 t.2.1 := by omega
    refine ⟨(t.1, t.2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hpos⟩, ?_⟩
    exact Prod.ext rfl (Prod.ext rfl h1.2)

private theorem v3_sum_matrix_eq_suppT {l m₂ A₀ : ℕ} (G : Fin l → Fin l → ℕ)
    (hG_t : ∀ i j : Fin l, G i j = 0 ∨ m₂ ≤ G i j) (hG_A : ∀ i j : Fin l, G i j ≤ A₀) (hm₂ : 1 ≤ m₂) :
    let T_cells : Finset (Fin l × Fin l × ℕ) :=
      (Finset.univ : Finset (Fin l)) ×ˢ ((Finset.univ : Finset (Fin l)) ×ˢ Finset.Icc m₂ A₀)
    ∑ i : Fin l, ∑ j : Fin l, G i j
      = ∑ t ∈ T_cells.filter (fun t => G t.1 t.2.1 = t.2.2), t.2.2 := by
  intro T_cells
  rw [← Finset.sum_product']
  have hflt : ∑ p ∈ (Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l)), G p.1 p.2
      = ∑ p ∈ ((Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l))).filter (fun p => 0 < G p.1 p.2), G p.1 p.2 := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot => ?_
    by_contra h; exact hnot (Finset.mem_filter.mpr ⟨‹_›, by omega⟩)
  rw [hflt]
  refine Finset.sum_bij (fun p _ => (p.1, p.2, G p.1 p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have hpos : 0 < G p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hm : m₂ ≤ G p.1 p.2 := (hG_t p.1 p.2).resolve_left (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hm, hG_A p.1 p.2⟩⟩⟩, rfl⟩
  · intro p₁ _ p₂ _ h; rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
  · intro t ht
    have h1 := Finset.mem_filter.mp ht
    have hm : m₂ ≤ t.2.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp h1.1).2).2).1
    have hgt : G t.1 t.2.1 = t.2.2 := h1.2
    have hpos : 0 < G t.1 t.2.1 := by omega
    refine ⟨(t.1, t.2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hpos⟩, ?_⟩
    exact Prod.ext rfl (Prod.ext rfl h1.2)

private theorem v3_row_desc_of_matching {l : ℕ} (a : Fin l → ℕ) (G : Fin l → Fin l → ℕ)
    (hG_r : ∀ i : Fin l, ∑ j : Fin l, G i j ≤ a i)
    (hG_u : ∀ i j₁ j₂ : Fin l, 0 < G i j₁ → 0 < G i j₂ → j₁ = j₂) (i : Fin l) :
    ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ))
      = ∏ j : Fin l, (((a i).descFactorial (G i j) : ℕ) : ℝ) := by
  by_cases h0 : ∀ j : Fin l, G i j = 0
  · simp [h0, Nat.factorial_ne_zero]
  · push Not at h0
    obtain ⟨j₀, hj₀⟩ := h0
    have hsum_eq : ∑ j : Fin l, G i j = G i j₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, G i j = 0 := Finset.sum_eq_zero fun j hj => by
        by_contra hnz; exact (Finset.mem_erase.mp hj).1 (hG_u i j j₀ (by omega) (by omega))
      omega
    have hprod_eq : ∏ j : Fin l, (((a i).descFactorial (G i j) : ℕ) : ℝ) = (((a i).descFactorial (G i j₀) : ℕ) : ℝ) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      have hrest : ∏ j ∈ Finset.univ.erase j₀, (((a i).descFactorial (G i j) : ℕ) : ℝ) = 1 :=
        Finset.prod_eq_one fun j hj => by
          have hnz : G i j = 0 := by by_contra h; exact (Finset.mem_erase.mp hj).1 (hG_u i j j₀ (by omega) (by omega))
          simp [hnz]
      rw [hrest, mul_one]
    rw [hsum_eq, hprod_eq]
    have hmul := nat_descFactorial_mul_fact_sub (show G i j₀ ≤ a i by rw [← hsum_eq]; exact hG_r i)
    have hR : (((a i).descFactorial (G i j₀) : ℕ) : ℝ) * ((a i - G i j₀).factorial : ℝ) = ((a i).factorial : ℝ) := by
      exact_mod_cast hmul
    exact (div_eq_iff (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne').mpr hR.symm

set_option maxHeartbeats 1200000 in
/-- **Region III bound with a cell cap (`139B` §13.3):**
Variant of `v3_regionIII_perm_le` in which every overlap cell is at most `A₁ ≤ A₀`, so the large-cell
activity only sums over `h ∈ [m₂, A₁]`. With `A₁ = a - 1` the common full top classes are excluded. -/
theorem v3ls_regionIII_perm_le {v l U_card M A₀ A₁ m₂ : ℕ} {g_cut : ℝ}
    (hv : 20000 ≤ v) (hl : 2 ≤ l) (hA₀ : 1 ≤ A₀) (hm₂_ge3 : 3 ≤ m₂) (h2m₂ : A₀ < 2 * m₂) (hA₁ : A₁ ≤ A₀)
    (hU_ge : v.choose 2 ≤ U_card) (hM : 2 * M ≤ U_card)
    (σ₀ τ₀ : Fin v → Fin l)
    (hσ₀ : ∀ i : Fin l, (colorClassFinset σ₀ i).card ≤ A₀)
    (hτ₀ : ∀ j : Fin l, (colorClassFinset τ₀ j).card ≤ A₀)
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
    let S_large : ℝ := ∑ h ∈ Finset.Icc m₂ A₁,
        ((∑ i : Fin l, ((colorClassFinset σ₀ i).card.choose h : ℝ))
          * (∑ j : Fin l, ((colorClassFinset τ₀ j).card.choose h : ℝ)))
          / ((v.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ)))
    (∑ π : Equiv.Perm (Fin v),
        if (0 < ∑ i : Fin l, ∑ j : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j) ∧ (∀ i j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ A₁) ∧
            ((v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ))
        then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
        else 0) / (v.factorial : ℝ)
      ≤ 6 * Real.exp errI
          * ((Real.exp S_med - 1)
              + Real.exp S_med * ((Real.exp (2 * S_large) - 1) + Real.exp (-(δ / 4) * g_cut))) := by
  intro F₁ F₂ pU qU Δθ θ lam err errI δ C_med S_med S_large
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  set s' : ℝ := (v : ℝ) / (l : ℝ)
  have hs'_pos : 0 < s' := div_pos hv_pos hl_pos
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt1 : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hθ_le1 : θ ≤ 1 := hθ_le_δ.trans (by linarith)
  have hU_pos : (0 : ℝ) < (U_card : ℝ) := by
    have : 4 ≤ v.choose 2 := by
      rw [Nat.choose_two_right]; have := Nat.mul_le_mul hv (show 19999 ≤ v - 1 by omega); omega
    exact Nat.cast_pos.mpr (by omega)
  have hpU_nn : 0 ≤ pU := by dsimp only [pU]; positivity
  have hpU_le : pU ≤ 1 / 2 := by
    dsimp only [pU]; rw [div_le_iff₀ hU_pos]
    have : (2 : ℝ) * (M : ℝ) ≤ (U_card : ℝ) := by exact_mod_cast hM
    linarith
  have h1mpU_pos : 0 < 1 - pU := by linarith
  have hΔθ_nn : 0 ≤ Δθ := by dsimp only [Δθ]; positivity
  have hθ_ge_qU : qU ≤ θ := by dsimp only [θ]; linarith
  have hθ_nn : 0 ≤ θ := by linarith
  set c_light : ℝ := 8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2 / (v : ℝ)
  have hcl_nn : 0 ≤ c_light := by dsimp only [c_light]; positivity
  have hcl_le1 : c_light ≤ 1 := by
    have hA1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀
    have h1 : c_light * (A₀ : ℝ) ≤ 1 / 10 := by
      have hrew : c_light * (A₀ : ℝ) = (8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2) * (A₀ : ℝ) / (v : ℝ) := by
        dsimp only [c_light]; ring
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2 ≤ 2 * g_cut + 8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2 by linarith)
        (by positivity : 0 ≤ (A₀ : ℝ))) hv_pos.le
      exact (hrew ▸ h2).trans hsmall_err
    nlinarith only [h1, hA1, hcl_nn]
  let a : Fin l → ℕ := fun i => (colorClassFinset σ₀ i).card
  let b : Fin l → ℕ := fun j => (colorClassFinset τ₀ j).card
  let allH : Finset (Fin l → Fin l → ℕ) :=
    Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin l => Finset.range (A₁ + 1)
  let validH : Finset (Fin l → Fin l → ℕ) := allH.filter fun H =>
    (∀ i j : Fin l, H i j = 0 ∨ 3 ≤ H i j) ∧
    (∀ i : Fin l, ∑ j : Fin l, H i j ≤ a i) ∧
    (∀ j : Fin l, ∑ i : Fin l, H i j ≤ b j) ∧
    (0 < ∑ i : Fin l, ∑ j : Fin l, H i j) ∧
    (((∑ i : Fin l, ∑ j : Fin l, v3LargeMat m₂ H i j : ℕ) : ℝ) ≤ (1 - δ) * (v : ℝ))
  have hregIII_perms_mem : ∀ π : Equiv.Perm (Fin v),
      (0 < ∑ i : Fin l, ∑ j : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j) ∧ (∀ i j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ A₁) ∧
      ((v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ)) →
      heavySkeleton σ₀ (fun w => τ₀ (π w)) ∈ validH := by
    intro π ⟨hpos, hcellcap, hlm⟩
    have hH_eq_lm : ∑ i : Fin l, ∑ j : Fin l, v3LargeMat m₂ (heavySkeleton σ₀ (fun w => τ₀ (π w))) i j
        = v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) := by
      unfold v3LargeMat v3LargeMass heavySkeleton
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> omega
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_,
      ?_, ?_, ?_, hpos, by rw [hH_eq_lm]; exact hlm⟩
    · unfold heavySkeleton
      have hle := hcellcap i j; split_ifs <;> omega
    · intro i j; unfold heavySkeleton; split_ifs with h3
      · exact Or.inr h3
      · exact Or.inl rfl
    · intro i
      calc ∑ j : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j
          ≤ ∑ j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j :=
            Finset.sum_le_sum fun j _ => by unfold heavySkeleton; split_ifs <;> omega
        _ = a i := sum_overlapMatrix_col σ₀ (fun w => τ₀ (π w)) i
    · intro j
      have hcol : ∑ i : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j = b j := by
        have hs : ∀ i : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j = overlapMatrix (fun w => τ₀ (π w)) σ₀ j i := fun i => by
          unfold overlapMatrix; congr 1; ext w; simp [and_comm]
        simp_rw [hs]; rw [sum_overlapMatrix_col]
        refine Finset.card_bij (fun w _ => π w) (fun w hw => by simpa [colorClassFinset] using hw)
          (fun _ _ _ _ h => π.injective h) (fun u hu => ⟨π.symm u, by simpa [colorClassFinset] using hu, π.apply_symm_apply u⟩)
      calc ∑ i : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j
          ≤ ∑ i : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j :=
            Finset.sum_le_sum fun i _ => by unfold heavySkeleton; split_ifs <;> omega
        _ = b j := hcol
  let W_med : (Fin l → Fin l → ℕ) → ℝ := fun M_mat =>
    ∏ i : Fin l, ∏ j : Fin l,
      (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ (M_mat i j)
        * Real.exp (θ * ((M_mat i j).choose 2 : ℝ)) / ((M_mat i j).factorial : ℝ)
  let W_giant : (Fin l → Fin l → ℕ) → ℝ := fun G =>
    let g := ∑ i : Fin l, ∑ j : Fin l, G i j
    (((v - g).factorial : ℝ) / (v.factorial : ℝ))
      * (∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ)))
      * (∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ)))
      * (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)) / ((G i j).factorial : ℝ))
      * Real.exp (c_light * (g : ℝ) + (if (g : ℝ) ≤ g_cut then 0 else (θ / 2) * (g : ℝ)))
  have hH_decomp : ∀ H ∈ validH,
      (∑ π : Equiv.Perm (Fin v),
          if heavySkeleton σ₀ (fun w => τ₀ (π w)) = H
          then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
          else 0) / (v.factorial : ℝ)
        ≤ 6 * Real.exp errI * W_giant (v3LargeMat m₂ H) * W_med (v3MedMat m₂ H) := by
    intro H hH
    obtain ⟨_, hH_trich, hH_row, hH_col, _, hH_lm⟩ := Finset.mem_filter.mp hH
    set h : ℕ := ∑ i : Fin l, ∑ j : Fin l, H i j
    have hh_le_v : h ≤ v := by
      calc h = ∑ i : Fin l, ∑ j : Fin l, H i j := rfl
        _ ≤ ∑ i : Fin l, a i := Finset.sum_le_sum fun i _ => hH_row i
        _ = v := sum_card_colorClassFinset σ₀
    have hsum_a' : ∑ i : Fin l, (a i - ∑ j : Fin l, H i j) = v - h := by
      have hadd : ∑ i : Fin l, ((a i - ∑ j : Fin l, H i j) + ∑ j : Fin l, H i j) = ∑ i : Fin l, a i :=
        Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hH_row i)
      rw [Finset.sum_add_distrib, sum_card_colorClassFinset σ₀] at hadd; omega
    have hsum_b' : ∑ j : Fin l, (b j - ∑ i : Fin l, H i j) = v - h := by
      have hadd : ∑ j : Fin l, ((b j - ∑ i : Fin l, H i j) + ∑ i : Fin l, H i j) = ∑ j : Fin l, b j :=
        Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hH_col j)
      rw [Finset.sum_add_distrib, sum_card_colorClassFinset τ₀, Finset.sum_comm] at hadd; omega
    obtain ⟨σ', hσ'_mem⟩ := exists_mem_mapsWithProfile (fun i => a i - ∑ j : Fin l, H i j) hsum_a'
    obtain ⟨τ', hτ'_mem⟩ := exists_mem_mapsWithProfile (fun j => b j - ∑ i : Fin l, H i j) hsum_b'
    have hσ' : ∀ i : Fin l, (colorClassFinset σ' i).card = a i - ∑ j : Fin l, H i j := (Finset.mem_filter.mp hσ'_mem).2
    have hτ' : ∀ j : Fin l, (colorClassFinset τ' j).card = b j - ∑ i : Fin l, H i j := (Finset.mem_filter.mp hτ'_mem).2
    have hpd := perm_heavy_skeleton_decomp σ₀ τ₀ H hH_trich hH_row hH_col σ' τ' hσ' hτ'
      (fun C => v3PairRatio U_card M F₁ F₂ C) (fun C => v3PairRatio_nonneg U_card M F₁ F₂ C)
    have hrl := v3_residual_light_le hv hA₀ hU_ge hM hh_le_v σ₀ τ₀ hσ₀ hτ₀ hFsum hA₀_v H rfl hH_row hH_col σ' τ' hσ' hτ' hθ_le1
    set G := v3LargeMat m₂ H
    set M_mat := v3MedMat m₂ H
    set g : ℕ := ∑ i : Fin l, ∑ j : Fin l, G i j
    set m_star : ℕ := ∑ i : Fin l, ∑ j : Fin l, M_mat i j
    have hH_split : ∀ i j : Fin l, H i j = G i j + M_mat i j := fun i j => by
      dsimp only [G, M_mat, v3LargeMat, v3MedMat]; split_ifs <;> omega
    have hh_eq_gm : h = g + m_star := by
      dsimp only [h, g, m_star]; simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hH_split i j
    have hdisj_GM : ∀ i j : Fin l, G i j = 0 ∨ M_mat i j = 0 := fun i j => by
      dsimp only [G, M_mat, v3LargeMat, v3MedMat]; split_ifs <;> omega
    have hbad_split : skeletonBadEdges H = skeletonBadEdges G + skeletonBadEdges M_mat := by
      unfold skeletonBadEdges; simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rcases hdisj_GM i j with h0 | h0 <;> rw [hH_split i j, h0] <;> simp
    have hfac_split : ∀ i j : Fin l, ((H i j).factorial : ℝ) = ((G i j).factorial : ℝ) * ((M_mat i j).factorial : ℝ) := fun i j => by
      rcases hdisj_GM i j with h0 | h0 <;> rw [hH_split i j, h0] <;> simp
    have hvg_ge : δ * (v : ℝ) ≤ ((v - g : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show g ≤ v by omega)]; linarith only [hH_lm]
    have hvg_pos_nat : 1 ≤ v - g := by
      by_contra h0; have hv_eq_g : v = g := by omega
      have h1 : (v : ℝ) ≤ (1 - δ) * (v : ℝ) := by simpa only [← hv_eq_g] using hH_lm
      nlinarith only [h1, hδ_pos, hv_pos]
    have hfact_v :
        (((v - h).factorial : ℝ) / (v.factorial : ℝ))
          ≤ (((v - g).factorial : ℝ) / (v.factorial : ℝ)) * (Real.exp 1 / (δ * (v : ℝ))) ^ m_star := by
      have h1 : ((v - h).factorial : ℝ) / (v.factorial : ℝ)
          = (((v - g).factorial : ℝ) / (v.factorial : ℝ)) * (((v - g - m_star).factorial : ℝ) / ((v - g).factorial : ℝ)) := by
        rw [show v - h = v - g - m_star by omega]
        field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos (v - g))).ne']
      rw [h1]
      refine mul_le_mul_of_nonneg_left ((fact_sub_div_fact_le_exp_div_pow hvg_pos_nat (by omega)).trans
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (Real.exp_pos 1).le (by positivity) hvg_ge) m_star)) (by positivity)
    have hfac_split_step : ∀ x rG rM : ℕ, rG + rM ≤ x →
        (x.factorial : ℝ) / (((x - (rG + rM)).factorial : ℝ))
          ≤ ((x.factorial : ℝ) / (((x - rG).factorial : ℝ))) * (x : ℝ) ^ rM := by
      intro x rG rM hle
      rw [show x - (rG + rM) = (x - rG) - rM by omega]
      have h1 := nat_descFactorial_mul_fact_sub (n := x - rG) (k := rM) (by omega)
      have h2 : (x - rG).descFactorial rM ≤ x ^ rM :=
        (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      have hstep : ((x - rG).factorial : ℝ) / (((x - rG - rM).factorial : ℝ)) ≤ (x : ℝ) ^ rM := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        have hR : ((x - rG).factorial : ℝ) = ((x - rG).descFactorial rM : ℝ) * ((x - rG - rM).factorial : ℝ) := by exact_mod_cast h1.symm
        rw [hR]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (Nat.cast_nonneg _)
      calc (x.factorial : ℝ) / ((x - rG - rM).factorial : ℝ)
          = ((x.factorial : ℝ) / ((x - rG).factorial : ℝ)) * (((x - rG).factorial : ℝ) / ((x - rG - rM).factorial : ℝ)) := by
            field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hstep (by positivity)
    have hprod_row :
        ∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, H i j).factorial : ℝ))
          ≤ (∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, (a i : ℝ) ^ (M_mat i j)) := by
      calc
        _ ≤ ∏ i : Fin l, (((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ))) * (a i : ℝ) ^ (∑ j : Fin l, M_mat i j) :=
            v3_prod_le_prod _ _ _ (fun i _ => by positivity) fun i _ => by
              have hr : ∑ j : Fin l, H i j = (∑ j : Fin l, G i j) + (∑ j : Fin l, M_mat i j) := by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => hH_split i j
              rw [hr]; exact hfac_split_step (a i) _ _ (hr ▸ hH_row i)
        _ = _ := by rw [Finset.prod_mul_distrib]; congr 1; exact Finset.prod_congr rfl fun i _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
    have hprod_col :
        ∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, H i j).factorial : ℝ))
          ≤ (∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, (b j : ℝ) ^ (M_mat i j)) := by
      calc
        _ ≤ ∏ j : Fin l, (((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ))) * (b j : ℝ) ^ (∑ i : Fin l, M_mat i j) :=
            v3_prod_le_prod _ _ _ (fun j _ => by positivity) fun j _ => by
              have hc : ∑ i : Fin l, H i j = (∑ i : Fin l, G i j) + (∑ i : Fin l, M_mat i j) := by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hH_split i j
              rw [hc]; exact hfac_split_step (b j) _ _ (hc ▸ hH_col j)
        _ = (∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ)))
              * (∏ j : Fin l, ∏ i : Fin l, (b j : ℝ) ^ (M_mat i j)) := by
            rw [Finset.prod_mul_distrib]; congr 1; exact Finset.prod_congr rfl fun j _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ = _ := by rw [Finset.prod_comm]
    have hlight_exp_split :
        (if 2 * h ≤ v then c_light * (h : ℝ) else (θ / 2) * (h : ℝ))
          ≤ (c_light * (g : ℝ) + (if (g : ℝ) ≤ g_cut then 0 else (θ / 2) * (g : ℝ))) + 2 * (m_star : ℝ) := by
      have hhR : (h : ℝ) = (g : ℝ) + (m_star : ℝ) := by exact_mod_cast hh_eq_gm
      have hg_nn : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg _
      have hm_nn : (0 : ℝ) ≤ (m_star : ℝ) := Nat.cast_nonneg _
      rw [hhR]
      split_ifs with h1 h2 h2
      · nlinarith only [hcl_le1, hm_nn]
      · nlinarith only [hcl_le1, hm_nn, hθ_nn, hg_nn]
      · have hv_lt : (v : ℝ) < 2 * ((g : ℝ) + (m_star : ℝ)) := by
          have hR : (v : ℝ) < 2 * (h : ℝ) := by exact_mod_cast (not_le.mp h1)
          linarith only [hR, hhR]
        have hg_le_m : (g : ℝ) ≤ (m_star : ℝ) := by linarith only [hv_lt, h2, hg_cut_le]
        have hclg_nn : 0 ≤ c_light * (g : ℝ) := by positivity
        nlinarith only [hg_le_m, hθ_le1, hθ_nn, hm_nn, hclg_nn]
      · have hclg_nn : 0 ≤ c_light * (g : ℝ) := by positivity
        nlinarith only [hθ_le1, hθ_nn, hm_nn, hclg_nn]
    have hCmed : Real.exp 1 / (δ * (v : ℝ)) * Real.exp 2 = C_med / (v : ℝ) := by
      dsimp only [δ, C_med]
      rw [div_mul_eq_mul_div, ← Real.exp_add, show (1 : ℝ) + 2 = 3 by norm_num, div_eq_div_iff (by positivity) hv_pos.ne']
      calc Real.exp 3 * (v : ℝ) = (Real.exp 103 * Real.exp (-100)) * (v : ℝ) := by rw [← Real.exp_add]; norm_num
        _ = Real.exp 103 * (Real.exp (-100) * (v : ℝ)) := by ring
    have hprod_fac :
        ∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((H i j).factorial : ℝ)
          = (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((G i j).factorial : ℝ))
              * (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((M_mat i j).factorial : ℝ)) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by rw [hfac_split i j, one_div_mul_one_div]
    have hexp_bad :
        Real.exp (θ * (skeletonBadEdges H : ℝ))
          = (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((M_mat i j).choose 2 : ℝ))) := by
      rw [hbad_split, Nat.cast_add, mul_add, Real.exp_add]
      congr 1 <;> (unfold skeletonBadEdges; simp_rw [← Real.exp_sum, ← Finset.mul_sum, Nat.cast_sum])
    have hCmed_pow :
        (Real.exp 1 / (δ * (v : ℝ))) ^ m_star * Real.exp (2 * (m_star : ℝ))
          = ∏ i : Fin l, ∏ j : Fin l, (C_med / (v : ℝ)) ^ (M_mat i j) := by
      rw [show Real.exp (2 * (m_star : ℝ)) = (Real.exp 2) ^ m_star by rw [← Real.exp_natCast_mul]; ring_nf,
        ← mul_pow, hCmed]
      dsimp only [m_star]; simp_rw [Finset.prod_pow_eq_pow_sum]
    have hWmed_eq :
        W_med M_mat
          = (∏ i : Fin l, ∏ j : Fin l, (C_med / (v : ℝ)) ^ (M_mat i j))
              * (∏ i : Fin l, ∏ j : Fin l, (a i : ℝ) ^ (M_mat i j))
              * (∏ i : Fin l, ∏ j : Fin l, (b j : ℝ) ^ (M_mat i j))
              * (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((M_mat i j).choose 2 : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((M_mat i j).factorial : ℝ)) := by
      dsimp only [W_med]; simp_rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
        rw [show C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ) = (C_med / (v : ℝ)) * (a i : ℝ) * (b j : ℝ) by ring,
          mul_pow, mul_pow]; ring
    have hWgiant_eq :
        W_giant G
          = (((v - g).factorial : ℝ) / (v.factorial : ℝ))
              * (∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ)))
              * (∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((G i j).factorial : ℝ))
              * Real.exp (c_light * (g : ℝ) + (if (g : ℝ) ≤ g_cut then 0 else (θ / 2) * (g : ℝ))) := by
      dsimp only [W_giant]
      have h1 : ∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)) / ((G i j).factorial : ℝ)
          = (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((G i j).factorial : ℝ)) := by
        simp_rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
      rw [h1]; ring
    calc
      (∑ π : Equiv.Perm (Fin v),
          if heavySkeleton σ₀ (fun w => τ₀ (π w)) = H
          then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
          else 0) / (v.factorial : ℝ)
          ≤ (((v - h).factorial : ℝ) / (v.factorial : ℝ))
              * (∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, H i j).factorial : ℝ)))
              * (∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, H i j).factorial : ℝ)))
              * (∏ i : Fin l, ∏ j : Fin l, 1 / ((H i j).factorial : ℝ))
              * (6 * Real.exp errI * Real.exp (θ * (skeletonBadEdges H : ℝ)
                  + (if 2 * h ≤ v then c_light * (h : ℝ) else (θ / 2) * (h : ℝ)))) :=
            hpd.trans (mul_le_mul_of_nonneg_left hrl (by positivity))
      _ ≤ ((((v - g).factorial : ℝ) / (v.factorial : ℝ)) * (Real.exp 1 / (δ * (v : ℝ))) ^ m_star)
              * ((∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ)))
                  * (∏ i : Fin l, ∏ j : Fin l, (a i : ℝ) ^ (M_mat i j)))
              * ((∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ)))
                  * (∏ i : Fin l, ∏ j : Fin l, (b j : ℝ) ^ (M_mat i j)))
              * ((∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((G i j).factorial : ℝ))
                  * (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((M_mat i j).factorial : ℝ)))
              * (6 * Real.exp errI
                  * ((∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)))
                      * (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((M_mat i j).choose 2 : ℝ))))
                  * (Real.exp (c_light * (g : ℝ) + (if (g : ℝ) ≤ g_cut then 0 else (θ / 2) * (g : ℝ)))
                      * Real.exp (2 * (m_star : ℝ)))) := by
            rw [hprod_fac]
            have hexp_le :
                Real.exp (θ * (skeletonBadEdges H : ℝ) + (if 2 * h ≤ v then c_light * (h : ℝ) else (θ / 2) * (h : ℝ)))
                  ≤ ((∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)))
                      * (∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((M_mat i j).choose 2 : ℝ))))
                    * (Real.exp (c_light * (g : ℝ) + (if (g : ℝ) ≤ g_cut then 0 else (θ / 2) * (g : ℝ)))
                        * Real.exp (2 * (m_star : ℝ))) := by
              rw [Real.exp_add, hexp_bad, ← Real.exp_add]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlight_exp_split) (by positivity)
            have hnn_row : 0 ≤ ∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, H i j).factorial : ℝ)) :=
              Finset.prod_nonneg fun _ _ => by positivity
            have hnn_col : 0 ≤ ∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, H i j).factorial : ℝ)) :=
              Finset.prod_nonneg fun _ _ => by positivity
            have hnn_fac : 0 ≤ (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((G i j).factorial : ℝ))
                * (∏ i : Fin l, ∏ j : Fin l, (1 : ℝ) / ((M_mat i j).factorial : ℝ)) :=
              mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
                (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            have hnn_r2 : 0 ≤ (((v - g).factorial : ℝ) / (v.factorial : ℝ)) * (Real.exp 1 / (δ * (v : ℝ))) ^ m_star := by positivity
            have hnn_row2 : 0 ≤ (∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ)))
                * (∏ i : Fin l, ∏ j : Fin l, (a i : ℝ) ^ (M_mat i j)) :=
              mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
                (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            have hnn_col2 : 0 ≤ (∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ)))
                * (∏ i : Fin l, ∏ j : Fin l, (b j : ℝ) ^ (M_mat i j)) :=
              mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
                (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            have h1 := mul_le_mul hfact_v hprod_row hnn_row hnn_r2
            have h2 := mul_le_mul h1 hprod_col hnn_col (mul_nonneg hnn_r2 hnn_row2)
            have h3 := mul_le_mul_of_nonneg_right h2 hnn_fac
            have h4 := mul_le_mul h3 (mul_le_mul_of_nonneg_left hexp_le (show (0 : ℝ) ≤ 6 * Real.exp errI by positivity))
              (mul_nonneg (by positivity) (Real.exp_pos _).le)
              (mul_nonneg (mul_nonneg (mul_nonneg hnn_r2 hnn_row2) hnn_col2) hnn_fac)
            exact h4.trans_eq (by ring)
      _ = 6 * Real.exp errI * W_giant G * W_med M_mat := by rw [hWgiant_eq, hWmed_eq, ← hCmed_pow]; ring
  let validM : Finset (Fin l → Fin l → ℕ) :=
    Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin l =>
      (Finset.range m₂).filter (fun m => m = 0 ∨ 3 ≤ m)
  let validG : Finset (Fin l → Fin l → ℕ) :=
    allH.filter fun G =>
      (∀ i j : Fin l, G i j = 0 ∨ m₂ ≤ G i j) ∧
      (∀ i : Fin l, ∑ j : Fin l, G i j ≤ a i) ∧
      (∀ j : Fin l, ∑ i : Fin l, G i j ≤ b j) ∧
      (((∑ i : Fin l, ∑ j : Fin l, G i j : ℕ) : ℝ) ≤ (1 - δ) * (v : ℝ))
  have hM_sum_all : ∑ M_mat ∈ validM, W_med M_mat ≤ Real.exp S_med := by
    have hprod : ∑ M_mat ∈ validM, W_med M_mat
        = ∏ i : Fin l, ∏ j : Fin l,
            ∑ m ∈ (Finset.range m₂).filter (fun m => m = 0 ∨ 3 ≤ m),
              (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ) := by
      dsimp only [validM, W_med]; symm
      calc
        _ = ∏ i : Fin l, ∑ row ∈ Fintype.piFinset (fun _ : Fin l => (Finset.range m₂).filter (fun m => m = 0 ∨ 3 ≤ m)),
              ∏ j : Fin l, (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ (row j)
                * Real.exp (θ * ((row j).choose 2 : ℝ)) / ((row j).factorial : ℝ) :=
            Finset.prod_congr rfl fun i _ => prod_sum_eq_sum_piFinset _ _
        _ = _ := prod_sum_eq_sum_piFinset _ _
    rw [hprod]
    have hinner : ∀ i j : Fin l,
        ∑ m ∈ (Finset.range m₂).filter (fun m => m = 0 ∨ 3 ≤ m),
            (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)
          ≤ Real.exp (∑ m ∈ Finset.Icc 3 (m₂ - 1),
              (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)) := by
      intro i j
      have h0 : 0 ∈ (Finset.range m₂).filter (fun m => m = 0 ∨ 3 ≤ m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
      rw [← Finset.add_sum_erase _ _ h0]
      have h0c : (0 : ℕ).choose 2 = 0 := by decide
      rw [h0c]
      simp only [pow_zero, Nat.cast_zero, mul_zero, Real.exp_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      have hset : ((Finset.range m₂).filter (fun m => m = 0 ∨ 3 ≤ m)).erase 0 = Finset.Icc 3 (m₂ - 1) := by
        ext m; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hset]; linarith [Real.add_one_le_exp (∑ m ∈ Finset.Icc 3 (m₂ - 1),
        (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ))]
    calc
      _ ≤ ∏ i : Fin l, ∏ j : Fin l, Real.exp (∑ m ∈ Finset.Icc 3 (m₂ - 1),
            (C_med * (a i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ)) / (m.factorial : ℝ)) :=
          v3_prod_le_prod _ _ _ (fun i _ => Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun m _ => by positivity)
            fun i _ => v3_prod_le_prod _ _ _ (fun j _ => Finset.sum_nonneg fun m _ => by positivity) fun j _ => hinner i j
      _ = Real.exp S_med := by dsimp only [S_med, a, b]; simp_rw [← Real.exp_sum]
  have hM0_mem : (fun _ _ => 0) ∈ validM :=
    Fintype.mem_piFinset.mpr fun _ => Fintype.mem_piFinset.mpr fun _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
  have hM_sum_nz : ∑ M_mat ∈ validM.erase (fun _ _ => 0), W_med M_mat ≤ Real.exp S_med - 1 := by
    have h1 := Finset.add_sum_erase validM W_med hM0_mem
    have h0 : W_med (fun _ _ => 0) = 1 := by dsimp only [W_med]; simp
    linarith only [h1, h0, hM_sum_all]
  let validG_small : Finset (Fin l → Fin l → ℕ) :=
    validG.filter fun G => 0 < (∑ i : Fin l, ∑ j : Fin l, G i j) ∧ (((∑ i : Fin l, ∑ j : Fin l, G i j : ℕ) : ℝ) ≤ g_cut)
  let validG_mid : Finset (Fin l → Fin l → ℕ) :=
    validG.filter fun G => g_cut < ((∑ i : Fin l, ∑ j : Fin l, G i j : ℕ) : ℝ)
  have hG_A : ∀ G ∈ validG, ∀ i j : Fin l, G i j ≤ A₁ := by
    intro G hG i j
    have hle := Finset.mem_range.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hG).1 i) j)
    omega
  have hG_match : ∀ G ∈ validG,
      (∀ i j₁ j₂ : Fin l, 0 < G i j₁ → 0 < G i j₂ → j₁ = j₂) ∧
      (∀ i₁ i₂ j : Fin l, 0 < G i₁ j → 0 < G i₂ j → i₁ = i₂) := by
    intro G hG
    obtain ⟨_, hG_trich, hG_row, hG_col, _⟩ := Finset.mem_filter.mp hG
    constructor
    · intro i j₁ j₂ h1 h2; by_contra hne
      have hm1 : m₂ ≤ G i j₁ := (hG_trich i j₁).resolve_left (by omega)
      have hm2 : m₂ ≤ G i j₂ := (hG_trich i j₂).resolve_left (by omega)
      have hpair : G i j₁ + G i j₂ ≤ ∑ j : Fin l, G i j := by
        rw [← Finset.sum_pair hne]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      have hr := hG_row i; have hA : a i ≤ A₀ := hσ₀ i; omega
    · intro i₁ i₂ j h1 h2; by_contra hne
      have hm1 : m₂ ≤ G i₁ j := (hG_trich i₁ j).resolve_left (by omega)
      have hm2 : m₂ ≤ G i₂ j := (hG_trich i₂ j).resolve_left (by omega)
      have hpair : G i₁ j + G i₂ j ≤ ∑ i : Fin l, G i j := by
        rw [← Finset.sum_pair (f := fun i => G i j) hne]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      have hc := hG_col j; have hB : b j ≤ A₀ := hτ₀ j; omega
  let T_cells : Finset (Fin l × Fin l × ℕ) :=
    (Finset.univ : Finset (Fin l)) ×ˢ ((Finset.univ : Finset (Fin l)) ×ˢ Finset.Icc m₂ A₁)
  let suppT : (Fin l → Fin l → ℕ) → Finset (Fin l × Fin l × ℕ) := fun G =>
    T_cells.filter fun t => G t.1 t.2.1 = t.2.2
  have hsuppT_inj : Set.InjOn suppT (validG : Set (Fin l → Fin l → ℕ)) := by
    intro G₁ hG₁ G₂ hG₂ heq
    obtain ⟨_, h1_t, _, _, _⟩ := Finset.mem_filter.mp hG₁
    obtain ⟨_, h2_t, _, _, _⟩ := Finset.mem_filter.mp hG₂
    ext i j
    by_cases h10 : G₁ i j = 0
    · rw [h10]; by_contra h20
      have h2m : m₂ ≤ G₂ i j := (h2_t i j).resolve_left (Ne.symm h20)
      have hmem2 : (i, j, G₂ i j) ∈ suppT G₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨h2m, hG_A G₂ hG₂ i j⟩⟩⟩, rfl⟩
      rw [← heq] at hmem2; have h12 := (Finset.mem_filter.mp hmem2).2; dsimp only at h12; omega
    · have h1m : m₂ ≤ G₁ i j := (h1_t i j).resolve_left h10
      have hmem1 : (i, j, G₁ i j) ∈ suppT G₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨h1m, hG_A G₁ hG₁ i j⟩⟩⟩, rfl⟩
      rw [heq] at hmem1; exact ((Finset.mem_filter.mp hmem1).2).symm
  have hsuppT_row_inj : ∀ G ∈ validG, Set.InjOn (fun t : Fin l × Fin l × ℕ => t.1) (suppT G : Set (Fin l × Fin l × ℕ)) := by
    intro G hG t₁ ht₁ t₂ ht₂ h12
    have h1 := Finset.mem_filter.mp ht₁
    have h2 := Finset.mem_filter.mp ht₂
    have hm1 : m₂ ≤ t₁.2.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp h1.1).2).2).1
    have hm2 : m₂ ≤ t₂.2.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp h2.1).2).2).1
    have h12' : t₁.1 = t₂.1 := h12
    have ht1 : G t₁.1 t₁.2.1 = t₁.2.2 := h1.2
    have ht2 : G t₂.1 t₂.2.1 = t₂.2.2 := h2.2
    have hj : t₁.2.1 = t₂.2.1 := (hG_match G hG).1 t₁.1 t₁.2.1 t₂.2.1 (by omega) (by rw [h12']; omega)
    exact Prod.ext h12' (Prod.ext hj (by rw [← h1.2, ← h2.2, h12', hj]))
  have hsuppT_card_le : ∀ G ∈ validG, (suppT G).card ≤ l := fun G hG => by
    calc (suppT G).card = ((suppT G).image (fun t => t.1)).card := (Finset.card_image_of_injOn (hsuppT_row_inj G hG)).symm
      _ ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = l := Fintype.card_fin l
  have hsuppT_nonempty : ∀ G ∈ validG, 0 < ∑ i : Fin l, ∑ j : Fin l, G i j → 1 ≤ (suppT G).card := by
    intro G hG hpos
    have hsum := v3_sum_matrix_eq_suppT G (Finset.mem_filter.mp hG).2.1 (hG_A G hG) (by omega)
    by_contra h0
    have hempty : suppT G = ∅ := Finset.card_eq_zero.mp (by omega)
    dsimp only [suppT, T_cells] at hempty
    dsimp only at hsum
    rw [hempty, Finset.sum_empty] at hsum; omega
  let wCell : Fin l × Fin l × ℕ → ℝ := fun t =>
    Real.exp (1 / 10) * (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ))
      / ((v.choose t.2.2 : ℝ) * Real.exp (-θ * (t.2.2.choose 2 : ℝ)))
  have hwCell_sum : ∑ t ∈ T_cells, wCell t = Real.exp (1 / 10) * S_large := by
    dsimp only [T_cells, wCell, S_large]
    simp_rw [Finset.sum_product]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l))) (t := Finset.Icc m₂ A₁)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hG_small_pt : ∀ G ∈ validG_small, W_giant G ≤ ∏ t ∈ suppT G, wCell t := by
    intro G hG
    obtain ⟨hGv, _, hg_cut⟩ := Finset.mem_filter.mp hG
    obtain ⟨_, hG_t, hG_r, hG_c, _⟩ := Finset.mem_filter.mp hGv
    set g := ∑ i : Fin l, ∑ j : Fin l, G i j
    have hg_half : 2 * g ≤ v := by
      have h1 : (g : ℝ) ≤ (v : ℝ) / 4 := hg_cut.trans hg_cut_le
      exact_mod_cast (show 2 * (g : ℝ) ≤ (v : ℝ) by linarith)
    have hg_eq_supp : g = ∑ t ∈ suppT G, t.2.2 := v3_sum_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega)
    have hg_le_rA : (g : ℝ) ≤ ((suppT G).card : ℝ) * (A₀ : ℝ) := by
      rw [hg_eq_supp, Nat.cast_sum]
      calc ∑ t ∈ suppT G, (t.2.2 : ℝ) ≤ ∑ _t ∈ suppT G, (A₀ : ℝ) := Finset.sum_le_sum fun t ht => by
            exact_mod_cast ((Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).2).2).trans hA₁
        _ = ((suppT G).card : ℝ) * (A₀ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpref := v3_small_giant_prefactor_le (by omega) G hg_half
    have hrow_match :
        ∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ))
          = ∏ t ∈ suppT G, (((a t.1).descFactorial t.2.2 : ℕ) : ℝ) := by
      simp_rw [v3_row_desc_of_matching a G hG_r (hG_match G hGv).1]
      exact v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun i _ h => (((a i).descFactorial h : ℕ) : ℝ)) (fun _ _ => by simp)
    have hcol_match :
        ∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ))
          = ∏ t ∈ suppT G, (((b t.2.1).descFactorial t.2.2 : ℕ) : ℝ) := by
      have h1 : ∀ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ))
          = ∏ i : Fin l, (((b j).descFactorial (G i j) : ℕ) : ℝ) := fun j =>
        v3_row_desc_of_matching b (fun j i => G i j) hG_c (fun j i₁ i₂ h1 h2 => (hG_match G hGv).2 i₁ i₂ j h1 h2) j
      simp_rw [h1]; rw [Finset.prod_comm]
      exact v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun _ j h => (((b j).descFactorial h : ℕ) : ℝ)) (fun _ _ => by simp)
    have hcell_match :
        ∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)) / ((G i j).factorial : ℝ)
          = ∏ t ∈ suppT G, Real.exp (θ * (t.2.2.choose 2 : ℝ)) / (t.2.2.factorial : ℝ) :=
      v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun _ _ h => Real.exp (θ * (h.choose 2 : ℝ)) / (h.factorial : ℝ)) (fun _ _ => by simp)
    have hvdesc_match :
        ∏ i : Fin l, ∏ j : Fin l, ((v.descFactorial (G i j) : ℕ) : ℝ)
          = ∏ t ∈ suppT G, ((v.descFactorial t.2.2 : ℕ) : ℝ) :=
      v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun _ _ h => ((v.descFactorial h : ℕ) : ℝ)) (fun _ _ => by simp)
    have hvdesc_pos : ∀ t ∈ suppT G, (0 : ℝ) < ((v.descFactorial t.2.2 : ℕ) : ℝ) := fun t ht => by
      have hv_ge : t.2.2 ≤ v := by
        have h1 : t.2.2 ≤ g := by rw [hg_eq_supp]; exact Finset.single_le_sum (f := fun x : Fin l × Fin l × ℕ => x.2.2) (fun _ _ => Nat.zero_le _) ht
        omega
      have hmul := nat_descFactorial_mul_fact_sub hv_ge
      have hpos : 0 < v.descFactorial t.2.2 := by
        by_contra h0; have : v.descFactorial t.2.2 = 0 := by omega
        rw [this, zero_mul] at hmul; exact (Nat.factorial_pos v).ne' hmul.symm
      exact Nat.cast_pos.mpr hpos
    have hcell_ident : ∀ t ∈ suppT G,
        (((a t.1).descFactorial t.2.2 : ℕ) : ℝ) * (((b t.2.1).descFactorial t.2.2 : ℕ) : ℝ)
          * (Real.exp (θ * (t.2.2.choose 2 : ℝ)) / (t.2.2.factorial : ℝ)) / ((v.descFactorial t.2.2 : ℕ) : ℝ)
        = (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ))
            / ((v.choose t.2.2 : ℝ) * Real.exp (-θ * (t.2.2.choose 2 : ℝ))) := by
      intro t ht
      have hda : (((a t.1).descFactorial t.2.2 : ℕ) : ℝ) = (t.2.2.factorial : ℝ) * ((a t.1).choose t.2.2 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (a t.1) t.2.2
      have hdb : (((b t.2.1).descFactorial t.2.2 : ℕ) : ℝ) = (t.2.2.factorial : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (b t.2.1) t.2.2
      have hdv : (((v.descFactorial t.2.2 : ℕ) : ℝ)) = (t.2.2.factorial : ℝ) * (v.choose t.2.2 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose v t.2.2
      have hfac_ne : (t.2.2.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      have hvch_ne : (v.choose t.2.2 : ℝ) ≠ 0 := by
        have hpos := hvdesc_pos t ht; rw [hdv] at hpos; exact (pos_of_mul_pos_right hpos (Nat.cast_nonneg _)).ne'
      rw [hda, hdb, hdv, neg_mul, Real.exp_neg]; field_simp [hfac_ne, hvch_ne, (Real.exp_pos _).ne']
    have hexp_err : 2 * (g : ℝ) ^ 2 / (v : ℝ) + c_light * (g : ℝ) ≤ (1 / 10 : ℝ) * ((suppT G).card : ℝ) := by
      have h1 : 2 * (g : ℝ) / (v : ℝ) + c_light ≤ (2 * g_cut + 8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2) / (v : ℝ) := by
        dsimp only [c_light]; rw [add_div]; linarith [div_le_div_of_nonneg_right (show 2 * (g : ℝ) ≤ 2 * g_cut by linarith) hv_pos.le]
      have h2 := mul_le_mul h1 hg_le_rA (Nat.cast_nonneg _) (by positivity)
      have hrew : ((2 * g_cut + 8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2) / (v : ℝ)) * (((suppT G).card : ℝ) * (A₀ : ℝ))
          = ((2 * g_cut + 8 * (pU / (1 - pU) + 4 * Δθ) * (A₀ : ℝ) ^ 2) * (A₀ : ℝ) / (v : ℝ)) * ((suppT G).card : ℝ) := by ring
      have h3 := mul_le_mul_of_nonneg_right hsmall_err (Nat.cast_nonneg (α := ℝ) (suppT G).card)
      linarith only [h2, hrew, h3, (show (2 * (g : ℝ) / (v : ℝ) + c_light) * (g : ℝ) = 2 * (g : ℝ) ^ 2 / (v : ℝ) + c_light * (g : ℝ) by ring)]
    dsimp only [W_giant]
    rw [ite_eq_left_iff.mpr (fun hn => (hn hg_cut).elim), add_zero, hrow_match, hcol_match, hcell_match]
    have hvprod_ne : (∏ t ∈ suppT G, ((v.descFactorial t.2.2 : ℕ) : ℝ)) ≠ 0 := (Finset.prod_pos hvdesc_pos).ne'
    have hsplit_W :
        (((v - g).factorial : ℝ) / (v.factorial : ℝ))
            * (∏ t ∈ suppT G, (((a t.1).descFactorial t.2.2 : ℕ) : ℝ))
            * (∏ t ∈ suppT G, (((b t.2.1).descFactorial t.2.2 : ℕ) : ℝ))
            * (∏ t ∈ suppT G, Real.exp (θ * (t.2.2.choose 2 : ℝ)) / (t.2.2.factorial : ℝ))
            * Real.exp (c_light * (g : ℝ))
          = ((((v - g).factorial : ℝ) / (v.factorial : ℝ)) * (∏ t ∈ suppT G, ((v.descFactorial t.2.2 : ℕ) : ℝ))
              * Real.exp (c_light * (g : ℝ)))
            * (∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ))
                  / ((v.choose t.2.2 : ℝ) * Real.exp (-θ * (t.2.2.choose 2 : ℝ)))) := by
      have hprod_id :
          ∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ))
                / ((v.choose t.2.2 : ℝ) * Real.exp (-θ * (t.2.2.choose 2 : ℝ)))
            = (∏ t ∈ suppT G, (((a t.1).descFactorial t.2.2 : ℕ) : ℝ))
                * (∏ t ∈ suppT G, (((b t.2.1).descFactorial t.2.2 : ℕ) : ℝ))
                * (∏ t ∈ suppT G, Real.exp (θ * (t.2.2.choose 2 : ℝ)) / (t.2.2.factorial : ℝ))
                / (∏ t ∈ suppT G, ((v.descFactorial t.2.2 : ℕ) : ℝ)) := by
        symm; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun t ht => hcell_ident t ht
      rw [hprod_id]; field_simp [hvprod_ne]
    rw [hsplit_W]
    have hpref_comb :
        (((v - g).factorial : ℝ) / (v.factorial : ℝ)) * (∏ t ∈ suppT G, ((v.descFactorial t.2.2 : ℕ) : ℝ))
            * Real.exp (c_light * (g : ℝ))
          ≤ ∏ _t ∈ suppT G, Real.exp (1 / 10) := by
      rw [show ∏ t ∈ suppT G, ((v.descFactorial t.2.2 : ℕ) : ℝ) = ∏ i : Fin l, ∏ j : Fin l, ((v.descFactorial (G i j) : ℕ) : ℝ) from hvdesc_match.symm]
      calc _ ≤ Real.exp (2 * (g : ℝ) ^ 2 / (v : ℝ)) * Real.exp (c_light * (g : ℝ)) :=
              mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
        _ = Real.exp (2 * (g : ℝ) ^ 2 / (v : ℝ) + c_light * (g : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((1 / 10 : ℝ) * ((suppT G).card : ℝ)) := Real.exp_le_exp.mpr hexp_err
        _ = ∏ _t ∈ suppT G, Real.exp (1 / 10) := by rw [Finset.prod_const, ← Real.exp_natCast_mul]; congr 1; ring
    calc
      _ ≤ (∏ _t ∈ suppT G, Real.exp (1 / 10))
            * (∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ))
                  / ((v.choose t.2.2 : ℝ) * Real.exp (-θ * (t.2.2.choose 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hpref_comb (Finset.prod_nonneg fun t _ => by positivity)
      _ = ∏ t ∈ suppT G, wCell t := by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun t _ => by dsimp only [wCell]; ring
  have hG_small_sum : ∑ G ∈ validG_small, W_giant G ≤ Real.exp (2 * S_large) - 1 := by
    have himg : validG_small.image suppT ⊆ (Finset.Icc 1 l).biUnion (fun r => T_cells.powersetCard r) := by
      intro S hS; obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨hGv, hg_pos, _⟩ := Finset.mem_filter.mp hG
      exact Finset.mem_biUnion.mpr ⟨(suppT G).card, Finset.mem_Icc.mpr ⟨hsuppT_nonempty G hGv hg_pos, hsuppT_card_le G hGv⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 l : Set ℕ) (fun r => T_cells.powersetCard r) := by
      intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun S h1 h2 => hne ?_
      have := (Finset.mem_powersetCard.mp h1).2; have := (Finset.mem_powersetCard.mp h2).2; omega
    have he01 : Real.exp (1 / 10 : ℝ) ≤ 2 := by
      have h := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num); linarith
    have hS_nn : 0 ≤ S_large := Finset.sum_nonneg fun _ _ => by positivity
    calc
      ∑ G ∈ validG_small, W_giant G ≤ ∑ G ∈ validG_small, ∏ t ∈ suppT G, wCell t := Finset.sum_le_sum hG_small_pt
      _ = ∑ S ∈ validG_small.image suppT, ∏ t ∈ S, wCell t :=
            (Finset.sum_image (f := fun S => ∏ t ∈ S, wCell t) (fun G₁ h1 G₂ h2 h => hsuppT_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 h)).symm
      _ ≤ ∑ S ∈ (Finset.Icc 1 l).biUnion (fun r => T_cells.powersetCard r), ∏ t ∈ S, wCell t :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun S _ _ => Finset.prod_nonneg fun t _ => by dsimp only [wCell]; positivity
      _ = ∑ r ∈ Finset.Icc 1 l, ∑ S ∈ T_cells.powersetCard r, ∏ t ∈ S, wCell t := Finset.sum_biUnion hdisj
      _ ≤ ∑ r ∈ Finset.Icc 1 l, (Real.exp (1 / 10) * S_large) ^ r / (r.factorial : ℝ) := by
            refine Finset.sum_le_sum fun r _ => ?_; rw [← hwCell_sum]
            exact sum_powersetCard_prod_le_pow_div_fact T_cells wCell (fun t _ => by dsimp only [wCell]; positivity) r
      _ ≤ ∑ r ∈ Finset.Icc 1 l, (2 * S_large) ^ r / (r.factorial : ℝ) :=
            Finset.sum_le_sum fun r _ => div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he01 hS_nn) r) (by positivity)
      _ = (∑ r ∈ Finset.range (l + 1), (2 * S_large) ^ r / (r.factorial : ℝ)) - 1 := by
            rw [Finset.sum_range_succ']
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_right]
            refine Finset.sum_bij (fun r _ => r - 1)
              (fun r hr => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
              (fun r₁ h1 r₂ h2 h => by rw [Finset.mem_Icc] at h1 h2; omega)
              (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
              (fun r hr => by rw [Finset.mem_Icc] at hr; rw [show r - 1 + 1 = r by omega])
      _ ≤ Real.exp (2 * S_large) - 1 := by linarith [Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * S_large by positivity) (l + 1)]
  have hG_mid_pt : ∀ G ∈ validG_mid,
      W_giant G ≤ Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(suppT G).card : ℤ) := by
    intro G hG
    obtain ⟨hGv, hg_gt⟩ := Finset.mem_filter.mp hG
    obtain ⟨_, hG_t, hG_r, hG_c, hG_lm⟩ := Finset.mem_filter.mp hGv
    set g := ∑ i : Fin l, ∑ j : Fin l, G i j
    have hg_le_v : g ≤ v := by
      have : (g : ℝ) ≤ (v : ℝ) := by nlinarith only [hG_lm, hδ_pos, hv_pos]
      exact_mod_cast this
    have hg_eq_supp : g = ∑ t ∈ suppT G, t.2.2 := v3_sum_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega)
    have hrow_match :
        ∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, G i j).factorial : ℝ))
          = ∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)) := by
      simp_rw [v3_row_desc_of_matching a G hG_r (hG_match G hGv).1]
      rw [v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun i _ h => (((a i).descFactorial h : ℕ) : ℝ)) (fun _ _ => by simp)]
      refine Finset.prod_congr rfl fun t _ => ?_
      have : ((a t.1).descFactorial t.2.2 : ℝ) = (t.2.2.factorial : ℝ) * ((a t.1).choose t.2.2 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (a t.1) t.2.2
      linarith
    have hcol_match :
        ∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ))
          = ∏ t ∈ suppT G, (((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)) := by
      have h1 : ∀ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, G i j).factorial : ℝ))
          = ∏ i : Fin l, (((b j).descFactorial (G i j) : ℕ) : ℝ) := fun j =>
        v3_row_desc_of_matching b (fun j i => G i j) hG_c (fun j i₁ i₂ h1 h2 => (hG_match G hGv).2 i₁ i₂ j h1 h2) j
      simp_rw [h1]; rw [Finset.prod_comm]
      rw [v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun _ j h => (((b j).descFactorial h : ℕ) : ℝ)) (fun _ _ => by simp)]
      refine Finset.prod_congr rfl fun t _ => ?_
      have : ((b t.2.1).descFactorial t.2.2 : ℝ) = (t.2.2.factorial : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (b t.2.1) t.2.2
      linarith
    have hcell_match :
        ∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((G i j).choose 2 : ℝ)) / ((G i j).factorial : ℝ)
          = ∏ t ∈ suppT G, Real.exp (θ * (t.2.2.choose 2 : ℝ)) / (t.2.2.factorial : ℝ) :=
      v3_prod_matrix_eq_suppT G hG_t (hG_A G hGv) (by omega) (fun _ _ h => Real.exp (θ * (h.choose 2 : ℝ)) / (h.factorial : ℝ)) (fun _ _ => by simp)
    have hvg_bound : ((v - g).factorial : ℝ) / (v.factorial : ℝ)
        ≤ Real.exp (-(g : ℝ) * Real.log (v : ℝ) + (g : ℝ) - δ * (g : ℝ)) := by
      have hlog := log_falling_div_pow_ge_neg_g (by omega : 1 ≤ v) hg_le_v
      have hgfun_le : (v : ℝ) * gFun ((g : ℝ) / (v : ℝ)) ≤ (g : ℝ) - δ * (g : ℝ) := by
        have hx_le : (g : ℝ) / (v : ℝ) ≤ 1 - δ := (div_le_iff₀ hv_pos).mpr hG_lm
        unfold gFun
        have h1m_ge : δ ≤ 1 - (g : ℝ) / (v : ℝ) := by linarith
        have hlog1m : Real.log (1 - (g : ℝ) / (v : ℝ)) ≤ -((g : ℝ) / (v : ℝ)) := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 - (g : ℝ) / (v : ℝ) by linarith); linarith
        have hprod : (1 - (g : ℝ) / (v : ℝ)) * Real.log (1 - (g : ℝ) / (v : ℝ)) ≤ -δ * ((g : ℝ) / (v : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hlog1m (show 0 ≤ 1 - (g : ℝ) / (v : ℝ) by linarith)
          have h2 : -(1 - (g : ℝ) / (v : ℝ)) * ((g : ℝ) / (v : ℝ)) ≤ -δ * ((g : ℝ) / (v : ℝ)) := by
            have := mul_le_mul_of_nonneg_right h1m_ge (by positivity : 0 ≤ (g : ℝ) / (v : ℝ)); linarith only [this]
          linarith only [h1, h2]
        have hmul := mul_le_mul_of_nonneg_left (show (g : ℝ) / (v : ℝ) + (1 - (g : ℝ) / (v : ℝ)) * Real.log (1 - (g : ℝ) / (v : ℝ)) ≤ (g : ℝ) / (v : ℝ) - δ * ((g : ℝ) / (v : ℝ)) by linarith) hv_pos.le
        have hvg1 : (v : ℝ) * ((g : ℝ) / (v : ℝ) - δ * ((g : ℝ) / (v : ℝ))) = (g : ℝ) - δ * (g : ℝ) := by field_simp [hv_pos.ne']
        linarith only [hmul, hvg1]
      rw [← Real.exp_log (show (0 : ℝ) < ((v - g).factorial : ℝ) / (v.factorial : ℝ) by positivity)]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_div (Nat.cast_pos.mpr (Nat.factorial_pos v)).ne' (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hv_pos g)).ne',
        Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne' (pow_pos hv_pos g).ne', Real.log_pow] at hlog
      rw [Real.log_div (by positivity) (by positivity)]
      linarith only [hlog, hgfun_le]
    have hcell_bound : ∀ t ∈ suppT G,
        ((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
          * Real.exp (θ * (t.2.2.choose 2 : ℝ)) * Real.exp (-(t.2.2 : ℝ) * Real.log (v : ℝ) + (t.2.2 : ℝ))
        ≤ Real.exp (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2
            + (δ / 200) * (t.2.2 : ℝ) + (qU * (A₀ : ℝ)) * max ((a t.1 : ℝ) - s') 0) := by
      intro t ht
      have h1 := Finset.mem_filter.mp ht
      obtain ⟨hm_le, hA_le₁⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp h1.1).2).2
      have hA_le : t.2.2 ≤ A₀ := hA_le₁.trans hA₁
      have hh_a : t.2.2 ≤ a t.1 := by
        have : G t.1 t.2.1 ≤ ∑ j' : Fin l, G t.1 j' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.2.1)
        have := hG_r t.1; omega
      have hh_b : t.2.2 ≤ b t.2.1 := by
        have : G t.1 t.2.1 ≤ ∑ i' : Fin l, G i' t.2.1 := Finset.single_le_sum (f := fun i' => G i' t.2.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.1)
        have := hG_c t.2.1; omega
      have hh_pos : 1 ≤ t.2.2 := by omega
      have ha_p : (0 : ℝ) < ((a t.1).choose t.2.2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hh_a)
      have hb_p : (0 : ℝ) < ((b t.2.1).choose t.2.2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hh_b)
      have hf_p : (0 : ℝ) < (t.2.2.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [← Real.exp_log (show 0 < ((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
          * Real.exp (θ * (t.2.2.choose 2 : ℝ)) * Real.exp (-(t.2.2 : ℝ) * Real.log (v : ℝ) + (t.2.2 : ℝ)) by positivity)]
      refine Real.exp_le_exp.mpr ?_
      have hrob := factorial_le_robbins hh_pos
      have hlog_fac : Real.log (t.2.2.factorial : ℝ)
          ≤ (t.2.2 : ℝ) * Real.log (t.2.2 : ℝ) - (t.2.2 : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2 := by
        have h2 : (t.2.2.factorial : ℝ) ≤ Real.exp 1 * (2 * Real.pi * (A₀ : ℝ)) * ((t.2.2 : ℝ) / Real.exp 1) ^ t.2.2 := by
          have h12 : Real.exp (1 / (12 * (t.2.2 : ℝ))) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
            have : (1 : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast hh_pos
            rw [div_le_iff₀ (by positivity)]; linarith)
          have hrt : Real.sqrt (2 * Real.pi * (t.2.2 : ℝ)) ≤ 2 * Real.pi * (A₀ : ℝ) := by
            have hge1 : 1 ≤ 2 * Real.pi * (t.2.2 : ℝ) := by
              have : (1 : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast hh_pos
              have := Real.pi_gt_three; nlinarith
            have hleA : 2 * Real.pi * (t.2.2 : ℝ) ≤ 2 * Real.pi * (A₀ : ℝ) := by
              have : (t.2.2 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA_le
              nlinarith [Real.pi_pos]
            exact (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩).trans hleA
          exact hrob.trans (mul_le_mul_of_nonneg_right (mul_le_mul h12 hrt (Real.sqrt_nonneg _) (Real.exp_pos 1).le) (by positivity))
        have hlg := Real.log_le_log hf_p h2
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_exp, Real.log_pow, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at hlg
        linarith only [hlg]
      have hlc := v3_regionIII_large_cell_log_le hlogl hs'_pos hA₀ (hσ₀ t.1) (hτ₀ t.2.1) hh_a hh_b
        (hm₂_lo.trans (by exact_mod_cast hm_le)) hA₀_s' hA₀_2s' hA₀_log hqU_pos hθ_ge_qU hθ_le_32q hqU_s'_lo
      have hlog_v : Real.log (v : ℝ) = Real.log (l : ℝ) + Real.log s' := by
        dsimp only [s']; rw [Real.log_div hv_pos.ne' hl_pos.ne']; ring
      have hch2_eq : (t.2.2.choose 2 : ℝ) = (t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) / 2 := by
        have : 2 * t.2.2.choose 2 = t.2.2 * (t.2.2 - 1) := by
          rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
        have hR : (2 : ℝ) * (t.2.2.choose 2 : ℝ) = (t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) := by
          calc (2 : ℝ) * (t.2.2.choose 2 : ℝ) = ((2 * t.2.2.choose 2 : ℕ) : ℝ) := by push_cast; ring
            _ = ((t.2.2 * (t.2.2 - 1) : ℕ) : ℝ) := by rw [this]
            _ = (t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub hh_pos, Nat.cast_one]
        linarith
      rw [Real.log_mul (mul_pos (mul_pos (mul_pos ha_p hb_p) hf_p) (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
        Real.log_mul (mul_pos (mul_pos ha_p hb_p) hf_p).ne' (Real.exp_pos _).ne',
        Real.log_mul (mul_pos ha_p hb_p).ne' hf_p.ne', Real.log_mul ha_p.ne' hb_p.ne',
        Real.log_exp, Real.log_exp, hlog_v, hch2_eq]
      rw [Real.log_div (Nat.cast_pos.mpr hh_pos).ne' hs'_pos.ne'] at hlc
      have hθ_s_diff : (θ / 2) * (t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) - (t.2.2 : ℝ) * Real.log (l : ℝ)
          ≤ (θ / 2) * (t.2.2 : ℝ) * ((t.2.2 : ℝ) - s') + (δ / 200) * (t.2.2 : ℝ) := by
        have h1 : (θ / 2) * (t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) - (t.2.2 : ℝ) * Real.log (l : ℝ)
            = (θ / 2) * (t.2.2 : ℝ) * ((t.2.2 : ℝ) - s') + (t.2.2 : ℝ) * ((θ * s' / 2 - Real.log (l : ℝ)) - θ / 2) := by ring
        rw [h1]
        have h2 : θ * s' / 2 - Real.log (l : ℝ) - θ / 2 ≤ δ / 200 := by dsimp only [δ, s'] at *; linarith only [hθ_s'_hi, hθ_nn]
        linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) t.2.2)]
      linarith only [hlog_fac, hlc, hθ_s_diff,
        (show θ * ((t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) / 2) = (θ / 2) * (t.2.2 : ℝ) * ((t.2.2 : ℝ) - 1) by ring)]
    dsimp only [W_giant]
    rw [ite_eq_right_iff.mpr (fun hle => (not_le.mpr hg_gt hle).elim), hrow_match, hcol_match, hcell_match]
    have hprod_cancel :
        (∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)))
            * (∏ t ∈ suppT G, (((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)))
            * (∏ t ∈ suppT G, Real.exp (θ * (t.2.2.choose 2 : ℝ)) / (t.2.2.factorial : ℝ))
          = ∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
                * Real.exp (θ * (t.2.2.choose 2 : ℝ))) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ => by field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
    have hreassoc : ∀ x1 x2 x3 x4 x5 : ℝ, x1 * x2 * x3 * x4 * x5 = x1 * (x2 * x3 * x4) * x5 := by intros; ring
    rw [hreassoc, hprod_cancel]
    have hexp_vg_split :
        Real.exp (-(g : ℝ) * Real.log (v : ℝ) + (g : ℝ) - δ * (g : ℝ))
          = Real.exp (-δ * (g : ℝ)) * ∏ t ∈ suppT G, Real.exp (-(t.2.2 : ℝ) * Real.log (v : ℝ) + (t.2.2 : ℝ)) := by
      rw [← Real.exp_sum, ← Real.exp_add]; congr 1
      rw [hg_eq_supp, Nat.cast_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib]; ring
    have hcell_prod :=
      v3_prod_le_prod (suppT G)
        (fun t => ((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
          * Real.exp (θ * (t.2.2.choose 2 : ℝ)) * Real.exp (-(t.2.2 : ℝ) * Real.log (v : ℝ) + (t.2.2 : ℝ)))
        (fun t => Real.exp (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2
          + (δ / 200) * (t.2.2 : ℝ) + (qU * (A₀ : ℝ)) * max ((a t.1 : ℝ) - s') 0))
        (fun t _ => by positivity) hcell_bound
    have hr_le_g : ((suppT G).card : ℝ) * (m₂ : ℝ) ≤ (g : ℝ) := by
      rw [hg_eq_supp, Nat.cast_sum]
      calc ((suppT G).card : ℝ) * (m₂ : ℝ) = ∑ _t ∈ suppT G, (m₂ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ suppT G, (t.2.2 : ℝ) := Finset.sum_le_sum fun t ht => by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).2).1
    have hsum_max_le :
        (qU * (A₀ : ℝ)) * ∑ t ∈ suppT G, max ((a t.1 : ℝ) - s') 0 ≤ (δ / 8) * (g : ℝ) := by
      set K := (δ / 16) * (m₂ : ℝ) / (qU * (A₀ : ℝ))
      have hK_nn : 0 ≤ K := by positivity
      have hsplit_max : ∑ t ∈ suppT G, max ((a t.1 : ℝ) - s') 0
          ≤ ((suppT G).card : ℝ) * K + ∑ t ∈ suppT G, max ((a t.1 : ℝ) - s' - K) 0 := by
        rw [show ((suppT G).card : ℝ) * K = ∑ _t ∈ suppT G, K by rw [Finset.sum_const, nsmul_eq_mul],
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t _ => ?_
        have h1 : (a t.1 : ℝ) - s' ≤ K + max ((a t.1 : ℝ) - s' - K) 0 := by linarith [le_max_left ((a t.1 : ℝ) - s' - K) 0]
        have h2 : (0 : ℝ) ≤ K + max ((a t.1 : ℝ) - s' - K) 0 := by linarith [le_max_right ((a t.1 : ℝ) - s' - K) 0]
        exact max_le h1 h2
      have h1 : ∑ t ∈ suppT G, max ((a t.1 : ℝ) - s' - K) 0 ≤ ∑ i : Fin l, max ((a i : ℝ) - s' - K) 0 := by
        rw [← Finset.sum_image (f := fun i : Fin l => max ((a i : ℝ) - s' - K) 0)
          (fun t₁ ht₁ t₂ ht₂ h => hsuppT_row_inj G hGv ht₁ ht₂ h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_right _ _
      have hqA_pos : 0 < qU * (A₀ : ℝ) := mul_pos hqU_pos (Nat.cast_pos.mpr (by omega))
      have hpart1 : (qU * (A₀ : ℝ)) * (((suppT G).card : ℝ) * K) ≤ (δ / 16) * (g : ℝ) := by
        have heq : (qU * (A₀ : ℝ)) * (((suppT G).card : ℝ) * K) = (δ / 16) * (((suppT G).card : ℝ) * (m₂ : ℝ)) := by
          have hq_ne : qU ≠ 0 := hqU_pos.ne'
          dsimp only [K]; field_simp [hq_ne, show (A₀ : ℝ) ≠ 0 by positivity]
        rw [heq]; exact mul_le_mul_of_nonneg_left hr_le_g (by positivity)
      have hpart2 : (qU * (A₀ : ℝ)) * ∑ t ∈ suppT G, max ((a t.1 : ℝ) - s' - K) 0 ≤ (δ / 16) * (g : ℝ) :=
        ((mul_le_mul_of_nonneg_left h1 hqA_pos.le).trans htail_sum).trans
          (mul_le_mul_of_nonneg_left hg_gt.le (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hsplit_max hqA_pos.le
      rw [mul_add] at hmul; linarith only [hmul, hpart1, hpart2]
    have hcl_le_δ : c_light ≤ δ / 100 := by
      have hqU_2 : pU / (1 - pU) ≤ 2 * qU := by
        have hqU_le1 : qU ≤ 1 := hθ_ge_qU.trans hθ_le1
        have hexp_qU : Real.exp qU = 1 / (1 - pU) := by dsimp only [qU]; rw [Real.exp_neg, Real.exp_log h1mpU_pos, one_div]
        have hexp_sub : Real.exp qU - 1 = pU / (1 - pU) := by rw [hexp_qU]; field_simp [h1mpU_pos.ne']; ring
        have hquad := exp_le_one_add_add_sq hqU_pos.le hqU_le1
        nlinarith only [hexp_sub, hquad, hqU_pos, hqU_le1]
      have h4θ : pU / (1 - pU) + 4 * Δθ ≤ 4 * θ := by dsimp only [θ]; linarith only [hqU_2, hΔθ_nn, hqU_pos]
      have hA2_v : (A₀ : ℝ) ^ 2 / (v : ℝ) ≤ 1 / 10000 := by
        have hA1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀
        have h28 : (A₀ : ℝ) ^ 2 ≤ (A₀ : ℝ) ^ 8 := pow_le_pow_right₀ hA1 (by omega)
        rw [div_le_iff₀ hv_pos]; linarith only [h28, hA₀_v, hv_pos]
      rw [show c_light = 8 * (pU / (1 - pU) + 4 * Δθ) * ((A₀ : ℝ) ^ 2 / (v : ℝ)) by dsimp only [c_light]; ring]
      have hθ_le_δ' : θ ≤ δ / 100 := hθ_le_δ
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left h4θ (by norm_num : (0 : ℝ) ≤ 8)) hA2_v (by positivity) (by positivity)
      nlinarith only [hm1, hθ_le_δ', hδ_pos]
    have hexp_zpow : ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(suppT G).card : ℤ)
        = Real.exp (-((suppT G).card : ℝ) * Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1))) := by
      rw [zpow_neg, zpow_natCast, neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by positivity)]
    rw [hexp_zpow, ← Real.exp_add]
    calc
      ((((v - g).factorial : ℝ) / (v.factorial : ℝ))
          * (∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
              * Real.exp (θ * (t.2.2.choose 2 : ℝ)))))
            * Real.exp (c_light * (g : ℝ) + (θ / 2) * (g : ℝ))
          ≤ ((Real.exp (-δ * (g : ℝ)) * ∏ t ∈ suppT G, Real.exp (-(t.2.2 : ℝ) * Real.log (v : ℝ) + (t.2.2 : ℝ)))
              * (∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
                  * Real.exp (θ * (t.2.2.choose 2 : ℝ)))))
                * Real.exp (c_light * (g : ℝ) + (θ / 2) * (g : ℝ)) := by
            rw [← hexp_vg_split]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvg_bound (Finset.prod_nonneg fun _ _ => by positivity)) (Real.exp_pos _).le
      _ = Real.exp (-δ * (g : ℝ) + c_light * (g : ℝ) + (θ / 2) * (g : ℝ))
            * ∏ t ∈ suppT G, (((a t.1).choose t.2.2 : ℝ) * ((b t.2.1).choose t.2.2 : ℝ) * (t.2.2.factorial : ℝ)
                * Real.exp (θ * (t.2.2.choose 2 : ℝ)) * Real.exp (-(t.2.2 : ℝ) * Real.log (v : ℝ) + (t.2.2 : ℝ))) := by
            have hreord : ∀ x1 x2 x3 x4 : ℝ, (x1 * x2) * x3 * x4 = (x1 * x4) * (x3 * x2) := by intros; ring
            rw [hreord, ← Real.exp_add, ← Finset.prod_mul_distrib]
            congr 1; congr 1; ring
      _ ≤ Real.exp (-δ * (g : ℝ) + c_light * (g : ℝ) + (θ / 2) * (g : ℝ))
            * ∏ t ∈ suppT G, Real.exp (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2
                + (δ / 200) * (t.2.2 : ℝ) + (qU * (A₀ : ℝ)) * max ((a t.1 : ℝ) - s') 0) :=
            mul_le_mul_of_nonneg_left hcell_prod (Real.exp_pos _).le
      _ = Real.exp (-δ * (g : ℝ) + c_light * (g : ℝ) + (θ / 2) * (g : ℝ)
            + ((suppT G).card : ℝ) * (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2)
            + (δ / 200) * (g : ℝ)
            + (qU * (A₀ : ℝ)) * ∑ t ∈ suppT G, max ((a t.1 : ℝ) - s') 0) := by
            rw [← Real.exp_sum, ← Real.exp_add]; congr 1
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            rw [hg_eq_supp, Nat.cast_sum]; ring
      _ ≤ Real.exp (-(δ / 2) * g_cut + -((suppT G).card : ℝ) * Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1))) := by
            refine Real.exp_le_exp.mpr ?_
            have hθ_le_δ' : θ ≤ δ / 100 := hθ_le_δ
            have hcell_err' : (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2 + Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1))) / (m₂ : ℝ) ≤ δ / 8 := hcell_err
            have hce_sum := mul_le_mul_of_nonneg_left ((div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < m₂))).mp hcell_err')
              (Nat.cast_nonneg (α := ℝ) (suppT G).card)
            have hce_g : ((suppT G).card : ℝ) * (δ / 8 * (m₂ : ℝ)) ≤ (δ / 8) * (g : ℝ) := by
              linarith only [mul_le_mul_of_nonneg_left hr_le_g (show 0 ≤ δ / 8 by positivity)]
            have hg_gt_δ : -(δ / 2) * (g : ℝ) ≤ -(δ / 2) * g_cut := by nlinarith only [hg_gt, hδ_pos]
            have h1 : (c_light + θ / 2 + δ / 200) * (g : ℝ) ≤ (δ / 40) * (g : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hcl_le_δ, hθ_le_δ', hδ_pos]) (Nat.cast_nonneg _)
            have hg_nn : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg _
            have hdg_nn : 0 ≤ δ * (g : ℝ) := mul_nonneg hδ_pos.le hg_nn
            linarith only [hce_sum, hce_g, hsum_max_le, hg_gt_δ, h1, hdg_nn,
              (show -δ * (g : ℝ) + c_light * (g : ℝ) + (θ / 2) * (g : ℝ) + (δ / 200) * (g : ℝ)
                = -δ * (g : ℝ) + (c_light + θ / 2 + δ / 200) * (g : ℝ) by ring),
              (show ((suppT G).card : ℝ) * (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2 + Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)))
                = ((suppT G).card : ℝ) * (2 * ((A₀ : ℝ) - s') * Real.log (A₀ : ℝ) + Real.log (2 * Real.pi * (A₀ : ℝ)) + 2)
                  + ((suppT G).card : ℝ) * Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) by ring)]
  have hG_mid_sum : ∑ G ∈ validG_mid, W_giant G ≤ Real.exp (-(δ / 4) * g_cut) := by
    have himg : validG_mid.image suppT ⊆ (Finset.Icc 1 l).biUnion (fun r => T_cells.powersetCard r) := by
      intro S hS; obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨hGv, hg_gt⟩ := Finset.mem_filter.mp hG
      have hpos : 0 < ∑ i : Fin l, ∑ j : Fin l, G i j := by
        by_contra h0; have hz : ∑ i : Fin l, ∑ j : Fin l, G i j = 0 := by omega
        have hR : ((∑ i : Fin l, ∑ j : Fin l, G i j : ℕ) : ℝ) = 0 := by exact_mod_cast hz
        linarith only [hg_gt, hg_cut_pos, hR]
      exact Finset.mem_biUnion.mpr ⟨(suppT G).card, Finset.mem_Icc.mpr ⟨hsuppT_nonempty G hGv hpos, hsuppT_card_le G hGv⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 l : Set ℕ) (fun r => T_cells.powersetCard r) := by
      intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun S h1 h2 => hne ?_
      have := (Finset.mem_powersetCard.mp h1).2; have := (Finset.mem_powersetCard.mp h2).2; omega
    have hT_card : (T_cells.card : ℝ) ≤ (l : ℝ) ^ 2 * ((A₀ : ℝ) + 1) := by
      dsimp only [T_cells]
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.card_Icc, Nat.cast_mul]
      have h1 : ((A₁ + 1 - m₂ : ℕ) : ℝ) ≤ (A₀ : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_le (A₁ + 1) m₂).trans (Nat.add_le_add_right hA₁ 1)
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (l : ℝ) * (l : ℝ) by positivity)
      linarith only [this, (show (l : ℝ) * ((l : ℝ) * ((A₁ + 1 - m₂ : ℕ) : ℝ)) = ((l : ℝ) * (l : ℝ)) * ((A₁ + 1 - m₂ : ℕ) : ℝ) by ring),
        (show ((l : ℝ) * (l : ℝ)) * ((A₀ : ℝ) + 1) = (l : ℝ) ^ 2 * ((A₀ : ℝ) + 1) by ring)]
    calc
      ∑ G ∈ validG_mid, W_giant G
          ≤ ∑ G ∈ validG_mid, Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(suppT G).card : ℤ) :=
            Finset.sum_le_sum hG_mid_pt
      _ = ∑ S ∈ validG_mid.image suppT, Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(S.card : ℤ)) :=
            (Finset.sum_image (f := fun S => Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(S.card : ℤ))) (fun G₁ h1 G₂ h2 h => hsuppT_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 h)).symm
      _ ≤ ∑ S ∈ (Finset.Icc 1 l).biUnion (fun r => T_cells.powersetCard r),
            Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(S.card : ℤ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
      _ = ∑ r ∈ Finset.Icc 1 l, ∑ S ∈ T_cells.powersetCard r,
            Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(r : ℤ)) := by
            rw [Finset.sum_biUnion hdisj]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
      _ ≤ ∑ _r ∈ Finset.Icc 1 l, Real.exp (-(δ / 2) * g_cut) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
            have hch : (T_cells.card.choose r : ℝ) ≤ ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ r := by
              have h1 : T_cells.card.choose r ≤ T_cells.card ^ r := by
                have hm1 : T_cells.card.choose r ≤ T_cells.card.choose r * r.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos r)
                have hm2 : T_cells.card.choose r * r.factorial = T_cells.card.descFactorial r := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
                exact (hm1.trans_eq hm2).trans (Nat.descFactorial_le_pow _ _)
              exact (by exact_mod_cast h1 : (T_cells.card.choose r : ℝ) ≤ (T_cells.card : ℝ) ^ r).trans
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hT_card r)
            have hprod_le1 : ((T_cells.card.choose r : ℝ) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(r : ℤ))) ≤ 1 := by
              rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_one (by positivity)]; exact hch
            have hmul := mul_le_mul_of_nonneg_left hprod_le1 (Real.exp_pos (-(δ / 2) * g_cut)).le
            linarith only [hmul, (show (T_cells.card.choose r : ℝ) * (Real.exp (-(δ / 2) * g_cut) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(r : ℤ)))
              = Real.exp (-(δ / 2) * g_cut) * ((T_cells.card.choose r : ℝ) * ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ^ (-(r : ℤ))) by ring)]
      _ = (l : ℝ) * Real.exp (-(δ / 2) * g_cut) := by
            rw [Finset.sum_const, Nat.card_Icc, show l + 1 - 1 = l by omega, nsmul_eq_mul]
      _ ≤ Real.exp (-(δ / 4) * g_cut) := by
            rw [← Real.exp_log hl_pos, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hlogl_gcut])
  have hsum_all_H :
      ∑ H ∈ validH, W_giant (v3LargeMat m₂ H) * W_med (v3MedMat m₂ H)
        ≤ (Real.exp S_med - 1) + Real.exp S_med * ((Real.exp (2 * S_large) - 1) + Real.exp (-(δ / 4) * g_cut)) := by
    let phi : (Fin l → Fin l → ℕ) → (Fin l → Fin l → ℕ) × (Fin l → Fin l → ℕ) := fun H => (v3LargeMat m₂ H, v3MedMat m₂ H)
    have hphi_inj : Set.InjOn phi (validH : Set (Fin l → Fin l → ℕ)) := by
      intro H₁ _ H₂ _ h; ext i j
      have ha : H₁ i j = v3LargeMat m₂ H₁ i j + v3MedMat m₂ H₁ i j := by unfold v3LargeMat v3MedMat; split_ifs <;> omega
      have hb : H₂ i j = v3LargeMat m₂ H₂ i j + v3MedMat m₂ H₂ i j := by unfold v3LargeMat v3MedMat; split_ifs <;> omega
      have h1 : v3LargeMat m₂ H₁ = v3LargeMat m₂ H₂ := congrArg Prod.fst h
      have h2 : v3MedMat m₂ H₁ = v3MedMat m₂ H₂ := congrArg Prod.snd h
      rw [ha, hb, h1, h2]
    let target : Finset ((Fin l → Fin l → ℕ) × (Fin l → Fin l → ℕ)) :=
      ({(fun _ _ => 0)} ×ˢ validM.erase (fun _ _ => 0)) ∪ ((validG_small ∪ validG_mid) ×ˢ validM)
    have hmaps : validH.image phi ⊆ target := by
      intro p hp; obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hHall, hH_t, hH_r, hH_c, hH_pos, hH_lm⟩ := Finset.mem_filter.mp hH
      have hM_mem : v3MedMat m₂ H ∈ validM :=
        Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold v3MedMat; split_ifs <;> omega),
            by unfold v3MedMat; split_ifs; exact hH_t i j; exact Or.inl rfl⟩
      have hG_mem : v3LargeMat m₂ H ∈ validG := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_,
          ?_, ?_, ?_, hH_lm⟩
        · have hle : H i j < A₁ + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hHall i) j)
          unfold v3LargeMat; split_ifs <;> omega
        · intro i j; unfold v3LargeMat; split_ifs with hm
          · exact Or.inr hm
          · exact Or.inl rfl
        · intro i; exact (Finset.sum_le_sum fun j _ => by unfold v3LargeMat; split_ifs <;> omega).trans (hH_r i)
        · intro j; exact (Finset.sum_le_sum fun i _ => by unfold v3LargeMat; split_ifs <;> omega).trans (hH_c j)
      by_cases hg0 : ∑ i : Fin l, ∑ j : Fin l, v3LargeMat m₂ H i j = 0
      · refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr ?_, Finset.mem_erase.mpr ⟨?_, hM_mem⟩⟩)
        · ext i j; exact Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hg0 i (Finset.mem_univ _)) j (Finset.mem_univ _)
        · intro hM0
          have hH0 : ∑ i : Fin l, ∑ j : Fin l, H i j = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
            have h1 : H i j = v3LargeMat m₂ H i j + v3MedMat m₂ H i j := by unfold v3LargeMat v3MedMat; split_ifs <;> omega
            have h2 : v3LargeMat m₂ H i j = 0 := Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hg0 i (Finset.mem_univ _)) j (Finset.mem_univ _)
            have h3 : v3MedMat m₂ H i j = 0 := congrFun (congrFun hM0 i) j
            omega
          omega
      · refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨?_, hM_mem⟩)
        by_cases hcut : ((∑ i : Fin l, ∑ j : Fin l, v3LargeMat m₂ H i j : ℕ) : ℝ) ≤ g_cut
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hG_mem, Nat.pos_of_ne_zero hg0, hcut⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG_mem, not_le.mp hcut⟩)
    have hW0 : W_giant (fun _ _ => 0) = 1 := by
      dsimp only [W_giant]
      simp only [Finset.sum_const_zero, Nat.sub_zero, Nat.cast_zero, mul_zero, Real.exp_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, show (0 : ℝ) ≤ g_cut from hg_cut_pos.le, ↓reduceIte, add_zero]
      have hfac_ne : (v.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos v)).ne'
      have hrow1 : ∏ i : Fin l, ((a i).factorial : ℝ) / ((a i).factorial : ℝ) = 1 :=
        Finset.prod_eq_one fun i _ => div_self (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      have hcol1 : ∏ j : Fin l, ((b j).factorial : ℝ) / ((b j).factorial : ℝ) = 1 :=
        Finset.prod_eq_one fun j _ => div_self (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      rw [div_self hfac_ne, hrow1, hcol1]; simp
    have hdisj_G : Disjoint validG_small validG_mid := Finset.disjoint_left.mpr fun G h1 h2 => by
      have hle := (Finset.mem_filter.mp h1).2.2; have hgt := (Finset.mem_filter.mp h2).2; linarith
    have hnn_W : ∀ p : (Fin l → Fin l → ℕ) × (Fin l → Fin l → ℕ), 0 ≤ W_giant p.1 * W_med p.2 := fun p => by
      have h1 : 0 ≤ W_giant p.1 := by
        dsimp only [W_giant]
        have ha : 0 ≤ ∏ i : Fin l, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin l, p.1 i j).factorial : ℝ)) := Finset.prod_nonneg fun _ _ => by positivity
        have hb : 0 ≤ ∏ j : Fin l, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin l, p.1 i j).factorial : ℝ)) := Finset.prod_nonneg fun _ _ => by positivity
        have hc : 0 ≤ ∏ i : Fin l, ∏ j : Fin l, Real.exp (θ * ((p.1 i j).choose 2 : ℝ)) / ((p.1 i j).factorial : ℝ) :=
          Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
        positivity
      exact mul_nonneg h1 (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    have hunion_le : ∑ p ∈ target, W_giant p.1 * W_med p.2
        ≤ (∑ p ∈ ({(fun _ _ => 0)} ×ˢ validM.erase (fun _ _ => 0)), W_giant p.1 * W_med p.2)
          + (∑ p ∈ ((validG_small ∪ validG_mid) ×ˢ validM), W_giant p.1 * W_med p.2) := by
      dsimp only [target]
      have h1 := Finset.sum_union_inter (s₁ := {(fun _ _ => 0)} ×ˢ validM.erase (fun _ _ => 0))
        (s₂ := (validG_small ∪ validG_mid) ×ˢ validM) (f := fun p => W_giant p.1 * W_med p.2)
      have hnn : 0 ≤ ∑ p ∈ ({(fun _ _ => 0)} ×ˢ validM.erase (fun _ _ => 0)) ∩ ((validG_small ∪ validG_mid) ×ˢ validM), W_giant p.1 * W_med p.2 :=
        Finset.sum_nonneg fun p _ => hnn_W p
      linarith only [h1, hnn]
    calc
      ∑ H ∈ validH, W_giant (v3LargeMat m₂ H) * W_med (v3MedMat m₂ H)
          = ∑ p ∈ validH.image phi, W_giant p.1 * W_med p.2 :=
            (Finset.sum_image (f := fun p : (Fin l → Fin l → ℕ) × (Fin l → Fin l → ℕ) => W_giant p.1 * W_med p.2) (fun H₁ h1 H₂ h2 h => hphi_inj h1 h2 h)).symm
      _ ≤ ∑ p ∈ target, W_giant p.1 * W_med p.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps fun p _ _ => hnn_W p
      _ ≤ _ := hunion_le
      _ = (∑ M_mat ∈ validM.erase (fun _ _ => 0), W_med M_mat)
            + ((∑ G ∈ validG_small, W_giant G) + (∑ G ∈ validG_mid, W_giant G)) * (∑ M_mat ∈ validM, W_med M_mat) := by
            rw [Finset.sum_product, Finset.sum_singleton]; dsimp only; rw [hW0]
            simp_rw [one_mul]
            rw [Finset.sum_product, Finset.sum_union hdisj_G]
            simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
      _ ≤ (Real.exp S_med - 1)
            + ((Real.exp (2 * S_large) - 1) + Real.exp (-(δ / 4) * g_cut)) * Real.exp S_med := by
            have hM_nn : 0 ≤ ∑ M_mat ∈ validM, W_med M_mat :=
              Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
            have hmul := mul_le_mul (add_le_add hG_small_sum hG_mid_sum) hM_sum_all hM_nn
              (by linarith [Real.one_le_exp (show 0 ≤ 2 * S_large by positivity), Real.exp_pos (-(δ / 4) * g_cut)])
            linarith only [hM_sum_nz, hmul]
      _ = _ := by ring
  have hfib :
      (∑ π : Equiv.Perm (Fin v),
          if (0 < ∑ i : Fin l, ∑ j : Fin l, heavySkeleton σ₀ (fun w => τ₀ (π w)) i j) ∧ (∀ i j : Fin l, overlapMatrix σ₀ (fun w => τ₀ (π w)) i j ≤ A₁) ∧
              ((v3LargeMass m₂ σ₀ (fun w => τ₀ (π w)) : ℝ) ≤ (1 - δ) * (v : ℝ))
          then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
          else 0) / (v.factorial : ℝ)
        ≤ ∑ H ∈ validH,
            (∑ π : Equiv.Perm (Fin v),
                if heavySkeleton σ₀ (fun w => τ₀ (π w)) = H
                then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w)))
                else 0) / (v.factorial : ℝ) := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun π _ => ?_
    split_ifs with hc
    · have hsingle := Finset.single_le_sum
        (f := fun H => if heavySkeleton σ₀ (fun w => τ₀ (π w)) = H
            then v3PairRatio U_card M F₁ F₂ (overlapBadEdges σ₀ (fun w => τ₀ (π w))) else 0)
        (fun H _ => by split_ifs; exact v3PairRatio_nonneg _ _ _ _ _; exact le_rfl) (hregIII_perms_mem π hc)
      simpa only [↓reduceIte] using hsingle
    · exact Finset.sum_nonneg fun H _ => by split_ifs; exact v3PairRatio_nonneg _ _ _ _ _; exact le_rfl
  calc
    _ ≤ ∑ H ∈ validH, 6 * Real.exp errI * W_giant (v3LargeMat m₂ H) * W_med (v3MedMat m₂ H) :=
        hfib.trans (Finset.sum_le_sum hH_decomp)
    _ = 6 * Real.exp errI * ∑ H ∈ validH, W_giant (v3LargeMat m₂ H) * W_med (v3MedMat m₂ H) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun H _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_all_H (by positivity)

/-! ### Part 2: Numerical environment of a residual pair -/

/-- Uniform numerical facts for the residual pair after peeling `j` common top classes. -/
structure V3LSResid (η : ℝ) (n M k j v : ℕ) (p : ℝ) : Prop where
  L_big : (10 : ℝ) ^ 30 ≤ v3L n
  poly : (10 : ℝ) ^ 20 * (v3L n) ^ 200 ≤ Real.exp (v3L n / 100)
  logL : Real.log (v3L n) ≤ η * v3L n
  k_pos : 1 ≤ k
  k_le : k ≤ n
  v_eq : v + j * v3ACut n p = n
  peel_le : (j : ℝ) * (v3ACut n p : ℝ) ≤ Real.sqrt n
  U_cast : ((n.choose 2 - j * (v3ACut n p).choose 2 : ℕ) : ℝ)
      = (n.choose 2 : ℝ) - (j : ℝ) * ((v3ACut n p).choose 2 : ℝ)
  U_ge_choose : v.choose 2 ≤ n.choose 2 - j * (v3ACut n p).choose 2
  U_ge : (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 - j * (v3ACut n p).choose 2 : ℕ) : ℝ)
  M_le : 2 * M ≤ n.choose 2 - j * (v3ACut n p).choose 2
  P_close : |(M : ℝ) / ((n.choose 2 - j * (v3ACut n p).choose 2 : ℕ) : ℝ) - p| ≤ 12 / n
  q_close : |-Real.log (1 - (M : ℝ) / ((n.choose 2 - j * (v3ACut n p).choose 2 : ℕ) : ℝ)) - v3q p| ≤ 24 / n
  s_close : |(v : ℝ) / k - v3S0 n p| ≤ η
  logk : |Real.log k - v3L n| ≤ 3 * Real.log (v3L n)
  qs_close : |-Real.log (1 - (M : ℝ) / ((n.choose 2 - j * (v3ACut n p).choose 2 : ℕ) : ℝ)) * ((v : ℝ) / k)
      - 2 * Real.log k| ≤ η

/-- `|log x - log y| ≤ 2 |x - y|` for `x, y ≥ 1/2`. -/
private theorem v3ls_abs_log_sub_le {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) :
    |Real.log x - Real.log y| ≤ 2 * |x - y| := by
  have key : ∀ u w : ℝ, 1 / 2 ≤ u → 1 / 2 ≤ w → Real.log u - Real.log w ≤ 2 * |u - w| := by
    intro u w hu hw
    have hu0 : 0 < u := by linarith
    have hw0 : 0 < w := by linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu0 hw0)
    rw [Real.log_div hu0.ne' hw0.ne'] at h1
    have h2 : u / w - 1 = (u - w) / w := by field_simp
    have h3 : (u - w) / w ≤ |u - w| / w := div_le_div_of_nonneg_right (le_abs_self _) hw0.le
    have h4 : |u - w| / w ≤ 2 * |u - w| := by
      rw [div_le_iff₀ hw0]; nlinarith only [abs_nonneg (u - w), hw]
    linarith
  refine abs_le.mpr ⟨?_, key x y hx hy⟩
  have h := key y x hy hx
  rw [abs_sub_comm y x] at h; linarith

theorem v3ls_resid_env {η : ℝ} (hη : 0 < η) : ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧
    ∀ (n M k j v : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p →
      |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60 →
      (j : ℝ) ≤ 10 ^ 10 * Real.sqrt (n : ℝ) / ((v3L n) ^ 2 * Real.sqrt (v3L n)) →
      v + j * v3ACut n p = n → V3LSResid η n M k j v p := by
  obtain ⟨X₁, hX₁, hband⟩ := v3ls_band (η := η / 4) (by positivity)
  obtain ⟨X₂, hX₂⟩ := v3ls_poly_le_exp ((10 : ℝ) ^ 20) 200 (c := 1 / 100) (ε := 1) (by norm_num) one_pos
  obtain ⟨X₃, -, hX₃⟩ := v3ls_log_pow_le_rpow 40 1 (c := 1) one_pos (ε := min η 1) (by positivity)
  refine ⟨max (max X₁ X₂) (max X₃ (max (10 ^ 30) (1 / η))),
    hX₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun n M k j v p h hM hk hj hv => ?_⟩
  have h1 : V3LSHyp n p X₁ := h.mono ((le_max_left _ _).trans (le_max_left _ _))
  have hLX₂ : X₂ ≤ v3L n := ((le_max_right _ _).trans (le_max_left _ _)).trans h.L_ge
  have hLX₃ : X₃ ≤ v3L n := ((le_max_left _ _).trans (le_max_right _ _)).trans h.L_ge
  have hL30 : (10 : ℝ) ^ 30 ≤ v3L n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h.L_ge
  have hLη : 1 / η ≤ v3L n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h.L_ge
  have hb := h1.bounds hX₁
  obtain ⟨hn1, hL6, hp0, hp5, hpL, hp4, -, -⟩ := h1.basic hX₁
  obtain ⟨hk1, hkn, hs, hlogk, hqs⟩ := hband n k p h1 hk
  have hpoly := hX₂ _ hLX₂
  have hlog := hX₃ _ hLX₃
  rw [pow_one, Real.rpow_one] at hlog
  rw [one_mul, show (1 : ℝ) / 100 * v3L n = v3L n / 100 by ring] at hpoly
  set L := v3L n with hLdef
  set a := v3ACut n p with hadef
  set s₀ := v3S0 n p
  set x := Real.sqrt (n : ℝ) with hxdef
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hx2 : x * x = n := Real.mul_self_sqrt hnpos.le
  have hxexp : x = Real.exp (L / 2) := v3ls_sqrt_n hLpos
  have hxbig : (10 : ℝ) ^ 20 * L ^ 200 ≤ x := by
    rw [hxexp]; exact hpoly.trans (Real.exp_le_exp.mpr (by linarith))
  have hL3 : L ^ 3 ≤ L ^ 200 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL2L3 : L ^ 2 * L = L ^ 3 := by ring
  have hL2pos : 0 < L ^ 2 := by positivity
  have hx3 : (10 : ℝ) ^ 20 * L ^ 3 ≤ x := le_trans (by linarith [mul_le_mul_of_nonneg_left hL3 (show (0:ℝ) ≤ 10 ^ 20 by norm_num)]) hxbig
  have hxL2 : (10 : ℝ) ^ 20 * L ^ 2 ≤ x :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) (by norm_num)).trans hx3
  have hxL : (10 : ℝ) ^ 20 * L ≤ x := by
    have h1 : (10 : ℝ) ^ 20 * L ^ 1 ≤ 10 ^ 20 * L ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) (by norm_num)
    rw [pow_one] at h1; exact h1.trans hxL2
  have hx20 : (10 : ℝ) ^ 20 ≤ x := by linarith only [hxL, hL1]
  have hxpos : 0 < x := by linarith
  have ha21 : (a : ℝ) ≤ 21 / 10 * L ^ 2 := hb.a_nat_hi
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hsqL : (10 : ℝ) ^ 15 ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hLpos.le]; norm_num; linarith
  have hsqLpos : 0 < Real.sqrt L := by linarith
  have hja : (j : ℝ) * a ≤ x := by
    calc (j : ℝ) * a ≤ (10 ^ 10 * x / (L ^ 2 * Real.sqrt L)) * (21 / 10 * L ^ 2) :=
          mul_le_mul hj ha21 ha0 (by positivity)
      _ = (21 / 10 * 10 ^ 10 / Real.sqrt L) * x := by field_simp
      _ ≤ 1 * x := by
          refine mul_le_mul_of_nonneg_right ?_ hxpos.le
          rw [div_le_one hsqLpos]; linarith
      _ = x := one_mul x
  have hx_n : x * 10 ^ 20 ≤ n := by
    rw [← hx2]; exact mul_le_mul_of_nonneg_left hx20 hxpos.le
  have hvR : (v : ℝ) + (j : ℝ) * a = n := by exact_mod_cast hv
  have hv_half : (n : ℝ) / 2 ≤ v := by linarith
  have ha_v : (a : ℝ) ≤ v := by linarith only [ha21, hxL2, hL2pos, hvR, hja, hx_n, hxpos]
  have ha2 : ((a.choose 2 : ℕ) : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := choose_two_cast a
  have hv2 : ((v.choose 2 : ℕ) : ℝ) = (v : ℝ) * ((v : ℝ) - 1) / 2 := choose_two_cast v
  have hn2 : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := choose_two_cast n
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  have hja0 : 0 ≤ (j : ℝ) * a := mul_nonneg hj0 ha0
  have hUge_real : ((v.choose 2 : ℕ) : ℝ) + (j : ℝ) * ((a.choose 2 : ℕ) : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by
    rw [ha2, hv2, hn2, ← hvR]
    have h1 : (j : ℝ) * a * a ≤ (j : ℝ) * a * v := mul_le_mul_of_nonneg_left ha_v hja0
    nlinarith only [h1, mul_nonneg hja0 hja0, mul_nonneg hja0 hv0]
  have hUge_nat : v.choose 2 + j * a.choose 2 ≤ n.choose 2 := by exact_mod_cast hUge_real
  have hUcast : ((n.choose 2 - j * a.choose 2 : ℕ) : ℝ) = (n.choose 2 : ℝ) - (j : ℝ) * (a.choose 2 : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
  set U : ℕ := n.choose 2 - j * a.choose 2 with hUdef
  have hdrop : (j : ℝ) * ((a.choose 2 : ℕ) : ℝ) ≤ n := by
    rw [ha2]
    have h1 : (j : ℝ) * (a * (a - 1) / 2) ≤ ((j : ℝ) * a) * a := by nlinarith only [mul_nonneg hja0 ha0, hja0]
    have h2 : ((j : ℝ) * a) * a ≤ x * (21 / 10 * L ^ 2) := mul_le_mul hja ha21 ha0 hxpos.le
    have h3 : x * (21 / 10 * L ^ 2) ≤ x * x := mul_le_mul_of_nonneg_left (by linarith) hxpos.le
    linarith
  have hdrop0 : 0 ≤ (j : ℝ) * ((a.choose 2 : ℕ) : ℝ) := by positivity
  have hn40 : (10 : ℝ) ^ 40 ≤ n := by
    have h1 : (10 : ℝ) ^ 20 * 10 ^ 20 ≤ x * x := mul_le_mul hx20 hx20 (by positivity) hxpos.le
    rw [hx2] at h1; linarith only [h1]
  have hn6 : 0 ≤ (n : ℝ) - 6 := by linarith only [hn40]
  have hU4 : (n : ℝ) ^ 2 / 4 ≤ (U : ℝ) := by
    rw [hUcast, hn2]; nlinarith only [hdrop, mul_nonneg hnpos.le hn6]
  have hUpos : (0 : ℝ) < U := lt_of_lt_of_le (by positivity) hU4
  have hN0 : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
  have hN_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [hn2]; nlinarith only [hnpos]
  have hMdev : |(M : ℝ) - p * (n.choose 2 : ℝ)| ≤ 2 * n := by
    refine hM.trans ?_
    rw [show (2 : ℝ) * n = Real.sqrt ((2 * n) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    have h1 : L * p ≤ 4 := by rw [mul_comm]; exact h.p_hi
    nlinarith only [mul_le_mul_of_nonneg_right h1 hN0, hN_le]
  obtain ⟨hMlo, hMhi⟩ := abs_le.mp hMdev
  have hPp : |(M : ℝ) / (U : ℝ) - p| ≤ 12 / n := by
    have h1 : (M : ℝ) / U - p = ((M - p * (n.choose 2 : ℝ)) + p * ((j : ℝ) * (a.choose 2 : ℝ))) / U := by
      rw [eq_div_iff hUpos.ne', sub_mul, div_mul_cancel₀ _ hUpos.ne', hUcast]; ring
    have h2 : 0 ≤ p * ((j : ℝ) * (a.choose 2 : ℝ)) := mul_nonneg hp0.le hdrop0
    have h3 : p * ((j : ℝ) * (a.choose 2 : ℝ)) ≤ n := by
      calc p * ((j : ℝ) * (a.choose 2 : ℝ)) ≤ 1 * n :=
            mul_le_mul (hp5.trans (by norm_num)) hdrop hdrop0 zero_le_one
        _ = n := one_mul _
    rw [h1, abs_div, abs_of_pos hUpos, div_le_div_iff₀ hUpos hnpos]
    have h4 : |((M : ℝ) - p * (n.choose 2 : ℝ)) + p * ((j : ℝ) * (a.choose 2 : ℝ))| ≤ 3 * n :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith only [mul_le_mul_of_nonneg_right h4 hnpos.le, hU4]
  have h12n : (12 : ℝ) / n ≤ 1 / 10 ^ 30 := by
    rw [div_le_div_iff₀ hnpos (by norm_num)]; linarith
  obtain ⟨hPlo, hPhi⟩ := abs_le.mp hPp
  have hP4 : (M : ℝ) / U ≤ 1 / 4 := by
    have : (1 : ℝ) / 10 ^ 5 + 1 / 10 ^ 30 ≤ 1 / 4 := by norm_num
    linarith
  have hM2 : 2 * M ≤ U := by
    have h1 := (div_le_iff₀ hUpos).mp hP4
    have : (2 : ℝ) * M ≤ U := by linarith
    exact_mod_cast this
  have hqq : |-Real.log (1 - (M : ℝ) / U) - v3q p| ≤ 24 / n := by
    unfold v3q
    have h1 := v3ls_abs_log_sub_le (x := 1 - (M : ℝ) / U) (y := 1 - p) (by linarith)
      (by have : (1 : ℝ) / 10 ^ 5 ≤ 1 / 2 := by norm_num
          linarith)
    rw [show (1 - (M : ℝ) / U) - (1 - p) = -((M : ℝ) / U - p) by ring, abs_neg] at h1
    rw [show -Real.log (1 - (M : ℝ) / U) - -Real.log (1 - p)
        = -(Real.log (1 - (M : ℝ) / U) - Real.log (1 - p)) by ring, abs_neg]
    calc _ ≤ 2 * |(M : ℝ) / U - p| := h1
      _ ≤ 2 * (12 / n) := by linarith
      _ = 24 / n := by ring
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hlogL1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; linarith [Real.exp_one_lt_d9]
  have hlogη : 40 * Real.log L ≤ η * L :=
    hlog.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hLpos.le)
  have hlog1 : 40 * Real.log L ≤ L := by
    refine hlog.trans ?_
    calc min η 1 * L ≤ 1 * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hLpos.le
      _ = L := one_mul L
  have hd : 10 * Real.log L / L ≤ η / 4 := by rw [div_le_iff₀ hLpos]; linarith
  have hd1 : 10 * Real.log L / L ≤ 1 := by rw [div_le_iff₀ hLpos]; linarith
  have hs0hi : s₀ ≤ 2 * L ^ 2 := hb.s0_range_hi
  obtain ⟨hsl, hsu⟩ := abs_le.mp hs
  have hnk : (n : ℝ) / k ≤ 3 * L ^ 2 := by
    have : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
    linarith
  have hηL : 1 ≤ η * L := by rwa [div_le_iff₀ hη, mul_comm] at hLη
  have hηx : (10 : ℝ) ^ 20 * L ^ 2 ≤ η * x := by
    calc (10 : ℝ) ^ 20 * L ^ 2 = 1 * ((10 : ℝ) ^ 20 * L ^ 2) := (one_mul _).symm
      _ ≤ (η * L) * ((10 : ℝ) ^ 20 * L ^ 2) := mul_le_mul_of_nonneg_right hηL (by positivity)
      _ = η * ((10 : ℝ) ^ 20 * L ^ 3) := by ring
      _ ≤ η * x := mul_le_mul_of_nonneg_left hx3 hη.le
  have hjak : (j : ℝ) * a / k ≤ 3 * L ^ 2 / x := by
    rw [div_le_div_iff₀ hkpos hxpos]
    have h1 := (div_le_iff₀ hkpos).mp hnk
    have h2 : (j : ℝ) * a * x ≤ x * x := mul_le_mul_of_nonneg_right hja hxpos.le
    linarith
  have hjak0 : 0 ≤ (j : ℝ) * a / k := by positivity
  have hjakη : (j : ℝ) * a / k ≤ η / 100 := by
    refine hjak.trans ?_
    rw [div_le_iff₀ hxpos]; linarith only [hηx, hL2pos]
  have hvk : (v : ℝ) / k = (n : ℝ) / k - (j : ℝ) * a / k := by rw [← hvR]; ring
  have hq_hi : v3q p ≤ 1 := by
    refine hb.q_hi.trans ?_
    rw [div_le_one hLpos]; linarith
  have hq_pos : 0 < v3q p := lt_of_lt_of_le (by positivity) hb.q_lo
  have hvk0 : 0 ≤ (v : ℝ) / k := by positivity
  have hvk3 : (v : ℝ) / k ≤ 3 * L ^ 2 := by rw [hvk]; linarith
  refine ⟨hL30, hpoly, by linarith, hk1, hkn, hv, hja, hUcast, Nat.le_sub_of_add_le hUge_nat, hU4, hM2, hPp, hqq, ?_, hlogk, ?_⟩
  · rw [hvk, abs_le]; constructor <;> linarith
  · have h1 : |(-Real.log (1 - (M : ℝ) / U) - v3q p) * ((v : ℝ) / k)| ≤ η / 100 := by
      rw [abs_mul, abs_of_nonneg hvk0]
      calc _ ≤ (24 / n) * (3 * L ^ 2) := mul_le_mul hqq hvk3 hvk0 (by positivity)
        _ = 72 * L ^ 2 / n := by ring
        _ ≤ η / 100 := by
            rw [div_le_iff₀ hnpos]
            have : η * x ≤ η * n := mul_le_mul_of_nonneg_left (by linarith only [hx_n, hxpos]) hη.le
            linarith only [hηx, this, hL2pos]
    have h2 : v3q p * ((j : ℝ) * a / k) ≤ η / 100 :=
      (mul_le_mul hq_hi hjakη hjak0 zero_le_one).trans (by linarith)
    have h2' : 0 ≤ v3q p * ((j : ℝ) * a / k) := mul_nonneg hq_pos.le hjak0
    obtain ⟨h3, h4⟩ := abs_le.mp h1
    obtain ⟨h5, h6⟩ := abs_le.mp hqs
    have h7 : -Real.log (1 - (M : ℝ) / U) * ((v : ℝ) / k) - 2 * Real.log k
        = (-Real.log (1 - (M : ℝ) / U) - v3q p) * ((v : ℝ) / k)
          + (v3q p * ((n : ℝ) / k) - 2 * Real.log k) - v3q p * ((j : ℝ) * a / k) := by
      rw [hvk]; ring
    rw [h7, abs_le]; constructor <;> linarith

/-- Large-cell weights `D_h = C(v, h) exp(-θ C(h, 2))`. -/
private noncomputable def v3lsD (v : ℕ) (θ : ℝ) (h : ℕ) : ℝ :=
  (v.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ))

private theorem v3lsD_nonneg (v : ℕ) (θ : ℝ) (h : ℕ) : 0 ≤ v3lsD v θ h := by
  unfold v3lsD; positivity

private theorem v3lsD_step {v h n : ℕ} {θ : ℝ} (hhv : h < v) (hvn : v ≤ n) :
    v3lsD v θ (h + 1) * (Real.exp (θ * h) / n) ≤ v3lsD v θ h := by
  unfold v3lsD
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (v.choose (h + 1) : ℝ) * ((h : ℝ) + 1) = (v.choose h : ℝ) * ((v : ℝ) - h) := by
    have := Nat.choose_succ_right_eq v h
    have h2 : ((v.choose (h + 1) * (h + 1) : ℕ) : ℝ) = ((v.choose h * (v - h) : ℕ) : ℝ) := by rw [this]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hhv.le] at h2
    push_cast at h2; exact h2
  have h3 : (((h + 1).choose 2 : ℕ) : ℝ) = (h.choose 2 : ℝ) + h := by
    rw [Nat.choose_succ_succ' h 1, Nat.choose_one_right]; push_cast; ring
  have h4 : Real.exp (-θ * (((h + 1).choose 2 : ℕ) : ℝ)) * Real.exp (θ * h)
      = Real.exp (-θ * (h.choose 2 : ℝ)) := by
    rw [← Real.exp_add, h3]; congr 1; ring
  have h5 : (v.choose (h + 1) : ℝ) ≤ (v.choose h : ℝ) * n := by
    have hc : (0 : ℝ) ≤ (v.choose (h + 1) : ℝ) := Nat.cast_nonneg _
    have hc' : (0 : ℝ) ≤ (v.choose h : ℝ) := Nat.cast_nonneg _
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    have hvn' : (v : ℝ) ≤ n := by exact_mod_cast hvn
    have h6 : (v.choose h : ℝ) * ((v : ℝ) - h) ≤ (v.choose h : ℝ) * n :=
      mul_le_mul_of_nonneg_left (by linarith only [hh, hvn']) hc'
    nlinarith only [h1, h6, mul_nonneg hc hh]
  calc (v.choose (h + 1) : ℝ) * Real.exp (-θ * (((h + 1).choose 2 : ℕ) : ℝ)) * (Real.exp (θ * h) / n)
      = (v.choose (h + 1) : ℝ) / n * (Real.exp (-θ * (((h + 1).choose 2 : ℕ) : ℝ)) * Real.exp (θ * h)) := by ring
    _ = (v.choose (h + 1) : ℝ) / n * Real.exp (-θ * (h.choose 2 : ℝ)) := by rw [h4]
    _ ≤ (v.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rwa [div_le_iff₀ hnpos]

/-- Consequences of `V3LSResid` used repeatedly: sizes of `P`, `q_U`, and `n` against powers of `L`. -/
private theorem v3ls_resid_basic {η : ℝ} {n M k j v : ℕ} {p : ℝ} (hη1 : η ≤ 1 / 10 ^ 6)
    (hb : V3LargeSupplyBounds n p) (hr : V3LSResid η n M k j v p) :
    let L := v3L n
    let x := Real.sqrt (n : ℝ)
    let qU := -Real.log (1 - (M : ℝ) / ((n.choose 2 - j * (v3ACut n p).choose 2 : ℕ) : ℝ))
    0 < x ∧ x * x = n ∧ x = Real.exp (L / 2) ∧ (n : ℝ) = Real.exp L ∧ (10 : ℝ) ^ 20 * L ^ 200 ≤ x
      ∧ (v : ℝ) + (j : ℝ) * (v3ACut n p : ℝ) = n ∧ (n : ℝ) / 2 ≤ v
      ∧ (v3ACut n p : ℝ) ≤ 21 / 10 * L ^ 2 ∧ (10 : ℝ) ^ 20 * L ^ 5 ≤ x
      ∧ 1 / (2 * L) ≤ qU ∧ qU ≤ 5 / L ∧ v3q p - 1 / x ≤ qU ∧ 1 ≤ Real.log L ∧ Real.log L ≤ L / 10 ^ 6 := by
  intro L x qU
  have hL30 : (10 : ℝ) ^ 30 ≤ L := hr.L_big
  have hLpos : 0 < L := by linarith only [hL30]
  have hL1 : 1 ≤ L := by linarith only [hL30]
  have hnexp : (n : ℝ) = Real.exp L := (v3ls_exp_L hLpos).symm
  have hnpos : (0 : ℝ) < n := by rw [hnexp]; exact Real.exp_pos _
  have hx2 : x * x = n := Real.mul_self_sqrt hnpos.le
  have hxexp : x = Real.exp (L / 2) := v3ls_sqrt_n hLpos
  have hxpos : 0 < x := by rw [hxexp]; exact Real.exp_pos _
  have hxbig : (10 : ℝ) ^ 20 * L ^ 200 ≤ x := by
    rw [hxexp]; exact hr.poly.trans (Real.exp_le_exp.mpr (by linarith only [hLpos]))
  have hx5 : (10 : ℝ) ^ 20 * L ^ 5 ≤ x :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) (by norm_num)).trans hxbig
  have hxL : (10 : ℝ) ^ 20 * L ≤ x := by
    have h1 : L ^ 1 ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
    rw [pow_one] at h1
    linarith only [h1, hx5]
  have hv : (v : ℝ) + (j : ℝ) * (v3ACut n p : ℝ) = n := by exact_mod_cast hr.v_eq
  have hx2le : 2 * x ≤ n := by
    rw [← hx2]; exact mul_le_mul_of_nonneg_right (by linarith only [hxL, hL1]) hxpos.le
  have h24 : (24 : ℝ) / n ≤ 1 / (10 ^ 10 * x) := by
    rw [div_le_div_iff₀ hnpos (by positivity), ← hx2]
    have : (24 * 10 ^ 10 : ℝ) * x ≤ x * x := mul_le_mul_of_nonneg_right (by linarith only [hxL, hL1]) hxpos.le
    linarith only [this]
  have h1x : 1 / (10 ^ 10 * x) ≤ 1 / (10 * L) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hxL, hLpos])
  have h1x' : 1 / (10 ^ 10 * x) ≤ 1 / x := one_div_le_one_div_of_le hxpos (by linarith only [hxpos])
  obtain ⟨hq1, hq2⟩ := abs_le.mp hr.q_close
  have hqlo : 1 / L ≤ v3q p := hb.q_lo
  have hqhi : v3q p ≤ (401 / 100) / L := hb.q_hi
  have e1 : 1 / (2 * L) = 1 / 2 * (1 / L) := by field_simp
  have e2 : 1 / (10 * L) = 1 / 10 * (1 / L) := by field_simp
  have e3 : (5 : ℝ) / L = 5 * (1 / L) := by ring
  have e4 : (401 / 100 : ℝ) / L = 401 / 100 * (1 / L) := by ring
  have hiL : 0 < 1 / L := by positivity
  have hqU1 : v3q p - 24 / n ≤ qU := by
    change v3q p - 24 / n ≤ -Real.log (1 - (M : ℝ) / ((n.choose 2 - j * (v3ACut n p).choose 2 : ℕ) : ℝ))
    linarith only [hq1]
  have hqU2 : qU ≤ v3q p + 24 / n := by
    change -Real.log (1 - (M : ℝ) / ((n.choose 2 - j * (v3ACut n p).choose 2 : ℕ) : ℝ)) ≤ v3q p + 24 / n
    linarith only [hq2]
  refine ⟨hxpos, hx2, hxexp, hnexp, hxbig, hv, by linarith only [hv, hr.peel_le, hx2le], hb.a_nat_hi, hx5,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; linarith only [hqU1, hqlo, h24, h1x, e2, hiL]
  · rw [e3]; linarith only [hqU2, hqhi, h24, h1x, e2, e4, hiL]
  · linarith only [hqU1, h24, h1x']
  · rw [Real.le_log_iff_exp_le hLpos]; linarith only [Real.exp_one_lt_d9, hL30]
  · have h1 : η * L ≤ 1 / 10 ^ 6 * L := mul_le_mul_of_nonneg_right hη1 hLpos.le
    have h2 : Real.log L ≤ η * L := hr.logL
    linarith only [h1, h2]

set_option maxHeartbeats 1000000 in
/-- **Large non-full cells are negligible (`139B` §13.3):** the total activity of common cells of size
`h ∈ [m₂, a - 1]` is at most `n^{-1/2}`. -/
theorem v3ls_Slarge_le {η θ : ℝ} {n M k j v : ℕ} {p : ℝ} (hη1 : η ≤ 1 / 10 ^ 6)
    (hb : V3LargeSupplyBounds n p) (hmu : (n : ℝ) / (v3L n) ^ 50 < v3Mu n p (v3ACut n p))
    (hp1 : p < 1) (hr : V3LSResid η n M k j v p)
    (b c d : Fin k → ℕ) (hcap : ∀ i, b i ≤ v3ACut n p)
    (htop : ((Finset.univ.filter (fun i : Fin k => b i = v3ACut n p)).card : ℝ)
      ≤ 10 ^ 10 * Real.sqrt (n : ℝ) / ((v3L n) ^ 2 * Real.sqrt (v3L n)))
    (hsec : ((Finset.univ.filter (fun i : Fin k => b i = v3ACut n p - 1)).card : ℝ)
      ≤ Real.sqrt (n : ℝ) * v3L n)
    (hc : ∀ i, c i ≤ b i) (hd : ∀ i, d i ≤ b i)
    (hθ1 : -Real.log (1 - (M : ℝ) / ((n.choose 2 - j * (v3ACut n p).choose 2 : ℕ) : ℝ)) ≤ θ)
    (hθ2 : θ ≤ v3q p + 300 * v3L n / n) :
    ∑ h ∈ Finset.Icc (v3LSM2 n p) (v3ACut n p - 1),
        ((∑ i : Fin k, ((c i).choose h : ℝ)) * (∑ i : Fin k, ((d i).choose h : ℝ)))
          / ((v.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ)))
      ≤ Real.exp (-(v3L n) / 2) := by
  obtain ⟨hxpos, hx2, hxexp, hnexp, hxbig, hvR, hvhalf, ha21, hx5, hqUlo, hqUhi, hqUq, hlogL1, hlogL⟩ :=
    v3ls_resid_basic hη1 hb hr
  set L := v3L n with hLdef
  set a := v3ACut n p with hadef
  set x := Real.sqrt (n : ℝ) with hxdef
  set qU := -Real.log (1 - (M : ℝ) / ((n.choose 2 - j * a.choose 2 : ℕ) : ℝ)) with hqUdef
  have hL30 : (10 : ℝ) ^ 30 ≤ L := hr.L_big
  have hLpos : 0 < L := by linarith only [hL30]
  have hL1 : 1 ≤ L := by linarith only [hL30]
  have hnpos : (0 : ℝ) < n := by rw [hnexp]; exact Real.exp_pos _
  have hvn : v ≤ n := by have := hr.v_eq; omega
  have ha1000 : 1000 ≤ a := hb.a_nat_lo
  have haR : (1000 : ℝ) ≤ a := by exact_mod_cast ha1000
  have hpoly : (10 : ℝ) ^ 20 * L ^ 200 ≤ Real.exp (L / 100) := hr.poly
  -- polynomial factors in the small exponential
  have hP106 : 10 ^ 4 * L ^ 110 ≤ Real.exp (L / 100) := by
    have h1 : L ^ 110 ≤ L ^ 200 := pow_le_pow_right₀ hL1 (by norm_num)
    have h0 : 0 ≤ L ^ 200 := by positivity
    linarith only [h1, h0, hpoly]
  have hL2L5 : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL2pos : 0 < L ^ 2 := by positivity
  have hax : (a : ℝ) * 10 ^ 10 ≤ x := by linarith only [ha21, hL2L5, hx5, hL2pos]
  have hav : a < v := by
    have h1 : x * 10 ^ 10 ≤ n := by
      rw [← hx2]
      exact mul_le_mul_of_nonneg_left (by linarith only [hax, haR]) hxpos.le
    have : (a : ℝ) < v := by linarith only [hvhalf, h1, hax, haR, hxpos]
    exact_mod_cast this
  -- base value `D_a`
  have hDa : (n : ℝ) / (4 * L ^ 50) ≤ v3lsD v θ a := by
    have hy : (1 : ℝ) / 2 ≤ ((((v - a : ℕ) : ℝ)) / n) ^ a := by
      have h1 : (((v - a : ℕ) : ℝ)) / n = 1 + -(((j : ℝ) * a + a) / n) := by
        rw [Nat.cast_sub hav.le]
        have : (v : ℝ) = n - j * a := by linarith only [hvR]
        rw [this]; field_simp; ring
      have h2 : ((j : ℝ) * a + a) / n ≤ 2 / x := by
        rw [div_le_div_iff₀ hnpos hxpos, ← hx2]
        have h3 : (j : ℝ) * a + a ≤ 2 * x := by linarith only [hr.peel_le, hax, haR]
        calc _ ≤ 2 * x * x := mul_le_mul_of_nonneg_right h3 hxpos.le
          _ = _ := by ring
      have h3 : 0 ≤ ((j : ℝ) * a + a) / n := by positivity
      have h4 : (2 : ℝ) / x ≤ 1 := by rw [div_le_one hxpos]; linarith only [hax, haR]
      have h5 := one_add_mul_le_pow (a := -(((j : ℝ) * a + a) / n)) (by linarith only [h2, h4]) a
      rw [h1]
      refine le_trans ?_ h5
      have h6 : (a : ℝ) * (((j : ℝ) * a + a) / n) ≤ a * (2 / x) :=
        mul_le_mul_of_nonneg_left h2 (by linarith only [haR])
      have h7 : (a : ℝ) * (2 / x) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hxpos]; linarith only [hax, haR]
      linarith only [h6, h7]
    have hch : (1 : ℝ) / 2 * (n.choose a : ℝ) ≤ (v.choose a : ℝ) := by
      have h1 := pow_sub_div_factorial_le_choose hav.le
      have h2 := choose_le_pow_div_factorial n a
      have hf : (0 : ℝ) < a.factorial := Nat.cast_pos.mpr (Nat.factorial_pos a)
      have hna : (0 : ℝ) < (n : ℝ) ^ a := by positivity
      rw [div_pow, le_div_iff₀ hna] at hy
      calc (1 : ℝ) / 2 * (n.choose a : ℝ) ≤ 1 / 2 * ((n : ℝ) ^ a / a.factorial) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = (1 / 2 * (n : ℝ) ^ a) / a.factorial := by ring
        _ ≤ ((v - a : ℕ) : ℝ) ^ a / a.factorial := div_le_div_of_nonneg_right hy hf.le
        _ ≤ _ := by exact_mod_cast h1
    have hC : ((a.choose 2 : ℕ) : ℝ) ≤ 3 * L ^ 4 := by
      rw [choose_two_cast]
      have h1 : (a : ℝ) * a ≤ (21 / 10 * L ^ 2) * (21 / 10 * L ^ 2) :=
        mul_le_mul ha21 ha21 (by linarith only [haR]) (by positivity)
      have h2 : (21 / 10 * L ^ 2) * (21 / 10 * L ^ 2) = 441 / 100 * L ^ 4 := by ring
      have h3 : 0 ≤ L ^ 4 := by positivity
      linarith only [h1, h2, h3, haR]
    have hC0 : (0 : ℝ) ≤ ((a.choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hexp : (1 : ℝ) / 2 * (1 - p) ^ (a.choose 2) ≤ Real.exp (-θ * ((a.choose 2 : ℕ) : ℝ)) := by
      have h1 : (1 - p) ^ (a.choose 2) = Real.exp (-(v3q p) * ((a.choose 2 : ℕ) : ℝ)) := by
        rw [v3q, neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log (by linarith only [hp1])]
      have h2 : (θ - v3q p) * ((a.choose 2 : ℕ) : ℝ) ≤ 1 / 2 := by
        calc _ ≤ (300 * L / n) * (3 * L ^ 4) :=
              mul_le_mul (by linarith only [hθ2]) hC hC0 (by positivity)
          _ = 900 * L ^ 5 / n := by ring
          _ ≤ 1 / 2 := by
              rw [div_le_iff₀ hnpos]
              have h3 : x * 1 ≤ n := by
                rw [← hx2]; exact mul_le_mul_of_nonneg_left (by linarith only [hax, haR]) hxpos.le
              have h4 : 0 ≤ L ^ 5 := by positivity
              linarith only [h3, hx5, h4]
      have h3 : Real.exp (-θ * ((a.choose 2 : ℕ) : ℝ))
          = Real.exp (-(v3q p) * ((a.choose 2 : ℕ) : ℝ)) * Real.exp (-((θ - v3q p) * ((a.choose 2 : ℕ) : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h3, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith only [Real.add_one_le_exp (-((θ - v3q p) * ((a.choose 2 : ℕ) : ℝ))), h2]
    have h1 : (1 : ℝ) / 4 * v3Mu n p a ≤ v3lsD v θ a := by
      unfold v3Mu v3lsD
      have hpp : 0 ≤ (1 - p) ^ (a.choose 2) := pow_nonneg (by linarith only [hp1]) _
      calc _ = ((1 : ℝ) / 2 * (n.choose a : ℝ)) * (1 / 2 * (1 - p) ^ (a.choose 2)) := by ring
        _ ≤ _ := mul_le_mul hch hexp (by positivity) (Nat.cast_nonneg _)
    refine le_trans ?_ h1
    have h2 : (n : ℝ) / (4 * L ^ 50) = 1 / 4 * ((n : ℝ) / L ^ 50) := by field_simp
    rw [h2]; exact mul_le_mul_of_nonneg_left hmu.le (by norm_num)
  -- `D_{a-1}`
  have hD1 : (n : ℝ) ^ 2 / (504 * L ^ 102) ≤ v3lsD v θ (a - 1) := by
    have hst := v3lsD_step (θ := θ) (show a - 1 < v by omega) hvn
    rw [show a - 1 + 1 = a by omega] at hst
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hθa : v3q p * a - 1 ≤ θ * ((a - 1 : ℕ) : ℝ) := by
      rw [hcast]
      have h1 : qU * ((a : ℝ) - 1) ≤ θ * ((a : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hθ1 (by linarith only [haR])
      have h2 : (v3q p - qU) * a ≤ 1 / 10 := by
        calc _ ≤ 1 / x * a := mul_le_mul_of_nonneg_right (by linarith only [hqUq]) (by linarith only [haR])
          _ = a / x := by ring
          _ ≤ 1 / 10 := by rw [div_le_iff₀ hxpos]; linarith only [hax, haR]
      have h3 : qU ≤ 1 / 10 := hqUhi.trans (by rw [div_le_iff₀ hLpos]; linarith only [hL30])
      have e : qU * ((a : ℝ) - 1) = v3q p * a - (v3q p - qU) * a - qU := by ring
      linarith only [h1, h2, h3, e]
    have hqa := hb.exp_neg_qa_le
    have hge : (n : ℝ) ^ 2 / (126 * L ^ 52) ≤ Real.exp (θ * ((a - 1 : ℕ) : ℝ)) := by
      have h1 : Real.exp (-(v3q p) * a) ≤ 42 * L ^ 52 / (n : ℝ) ^ 2 := by
        refine hqa.trans (div_le_div_of_nonneg_right ?_ (by positivity))
        calc 20 * (a : ℝ) * L ^ 50 ≤ 20 * (21 / 10 * L ^ 2) * L ^ 50 := by gcongr
          _ = 42 * L ^ 52 := by ring
      have h2 : (n : ℝ) ^ 2 / (42 * L ^ 52) ≤ Real.exp (v3q p * a) := by
        rw [show v3q p * (a : ℝ) = -(-(v3q p) * a) by ring, Real.exp_neg, ← one_div,
          le_div_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, div_le_one (by positivity)]
        calc (n : ℝ) ^ 2 * Real.exp (-(v3q p) * a) ≤ (n : ℝ) ^ 2 * (42 * L ^ 52 / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 42 * L ^ 52 := by field_simp
      have h3 : Real.exp (v3q p * a) * (1 / 3) ≤ Real.exp (v3q p * a - 1) := by
        rw [Real.exp_sub, div_eq_mul_one_div (Real.exp (v3q p * a)) (Real.exp 1)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9])
      calc (n : ℝ) ^ 2 / (126 * L ^ 52) = (n : ℝ) ^ 2 / (42 * L ^ 52) * (1 / 3) := by field_simp; norm_num
        _ ≤ Real.exp (v3q p * a) * (1 / 3) := mul_le_mul_of_nonneg_right h2 (by norm_num)
        _ ≤ _ := h3.trans (Real.exp_le_exp.mpr hθa)
    calc (n : ℝ) ^ 2 / (504 * L ^ 102) = (n : ℝ) / (4 * L ^ 50) * ((n : ℝ) ^ 2 / (126 * L ^ 52) / n) := by
          field_simp; norm_num
      _ ≤ v3lsD v θ a * (Real.exp (θ * ((a - 1 : ℕ) : ℝ)) / n) :=
          mul_le_mul hDa (div_le_div_of_nonneg_right hge hnpos.le) (by positivity) (v3lsD_nonneg _ _ _)
      _ ≤ _ := hst
  -- exponential growth going down
  have hm2 : ∀ h : ℕ, v3LSM2 n p ≤ h → 17 / 10 * L ≤ θ * h := by
    intro h hh
    have hm2R : (86 / 100 : ℝ) * v3S0 n p ≤ h := (Nat.le_ceil _).trans (by exact_mod_cast hh)
    have hqU0 : 0 < qU := lt_of_lt_of_le (by positivity) hqUlo
    obtain ⟨hs1, hs2⟩ := abs_le.mp hr.s_close
    obtain ⟨hk1, hk2⟩ := abs_le.mp hr.logk
    obtain ⟨hqs1, hqs2⟩ := abs_le.mp hr.qs_close
    have h1 : qU * (v3S0 n p) ≥ 2 * L - L / 100 := by
      have h2 : qU * ((v : ℝ) / k - η) ≤ qU * v3S0 n p :=
        mul_le_mul_of_nonneg_left (by linarith only [hs2]) hqU0.le
      have h3 : qU * η ≤ 1 := by
        have h4 : qU ≤ 1 := hqUhi.trans (by rw [div_le_iff₀ hLpos]; linarith only [hL30])
        calc qU * η ≤ qU * 1 := mul_le_mul_of_nonneg_left (by linarith only [hη1]) hqU0.le
          _ ≤ 1 := by linarith only [h4]
      have h5 : -η ≤ qU * ((v : ℝ) / k) - 2 * Real.log k := hqs1
      have e : qU * ((v : ℝ) / k - η) = qU * ((v : ℝ) / k) - qU * η := by ring
      linarith only [h2, h3, h5, e, hk1, hlogL, hL30, hη1]
    calc 17 / 10 * L ≤ (86 / 100) * (qU * v3S0 n p) := by linarith only [h1, hLpos]
      _ = qU * ((86 / 100) * v3S0 n p) := by ring
      _ ≤ qU * h := mul_le_mul_of_nonneg_left hm2R hqU0.le
      _ ≤ θ * h := mul_le_mul_of_nonneg_right hθ1 (Nat.cast_nonneg _)
  have hDi : ∀ i : ℕ, v3LSM2 n p + i ≤ a - 1 →
      v3lsD v θ (a - 1) * Real.exp (7 / 10 * L * i) ≤ v3lsD v θ (a - 1 - i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hst := v3lsD_step (θ := θ) (show a - 1 - (i + 1) < v by omega) hvn
      rw [show a - 1 - (i + 1) + 1 = a - 1 - i by omega] at hst
      have h2 : Real.exp (7 / 10 * L) ≤ Real.exp (θ * ((a - 1 - (i + 1) : ℕ) : ℝ)) / n := by
        rw [le_div_iff₀ hnpos, hnexp, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hm2 (a - 1 - (i + 1)) (by omega)])
      calc v3lsD v θ (a - 1) * Real.exp (7 / 10 * L * ((i + 1 : ℕ) : ℝ))
          = (v3lsD v θ (a - 1) * Real.exp (7 / 10 * L * i)) * Real.exp (7 / 10 * L) := by
            rw [mul_assoc (v3lsD v θ (a - 1)), ← Real.exp_add]; congr 2; push_cast; ring
        _ ≤ v3lsD v θ (a - 1 - i) * (Real.exp (θ * ((a - 1 - (i + 1) : ℕ) : ℝ)) / n) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (v3lsD_nonneg _ _ _)
        _ ≤ _ := hst
  -- numerators
  have hT0 : ∀ e : Fin k → ℕ, (∀ i, e i ≤ b i) → ∑ i : Fin k, ((e i).choose (a - 1) : ℝ) ≤ 2 * x * L := by
    intro e he
    have h1 : ∀ i : Fin k, ((e i).choose (a - 1) : ℝ)
        ≤ (if b i = a then (a : ℝ) else 0) + (if b i = a - 1 then (1 : ℝ) else 0) := by
      intro i
      have hm : (e i).choose (a - 1) ≤ (b i).choose (a - 1) := Nat.choose_le_choose _ (he i)
      have hm' : ((e i).choose (a - 1) : ℝ) ≤ ((b i).choose (a - 1) : ℝ) := by exact_mod_cast hm
      refine hm'.trans ?_
      by_cases h2 : b i = a
      · rw [h2]
        have h3 : a.choose (a - 1) = a := by
          rw [← Nat.choose_symm (show a - 1 ≤ a by omega), show a - (a - 1) = 1 by omega, Nat.choose_one_right]
        rw [h3]; simp only [ite_true]
        split_ifs <;> linarith only
      · by_cases h3 : b i = a - 1
        · rw [h3]; simp only [Nat.choose_self, Nat.cast_one, ite_true]
          split_ifs <;> linarith only [haR]
        · have h4 : b i < a - 1 := by have := hcap i; omega
          simp [Nat.choose_eq_zero_of_lt h4, h2, h3]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hsqL : (10 : ℝ) ^ 15 ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by norm_num) hLpos.le]; norm_num; linarith only [hL30]
    have hsqLpos : 0 < Real.sqrt L := by linarith only [hsqL]
    have h2 : ((Finset.univ.filter (fun i : Fin k => b i = a)).card : ℝ) * a ≤ x := by
      calc _ ≤ (10 ^ 10 * x / (L ^ 2 * Real.sqrt L)) * (21 / 10 * L ^ 2) :=
            mul_le_mul htop ha21 (by linarith only [haR]) (by positivity)
        _ = (21 / 10 * 10 ^ 10 / Real.sqrt L) * x := by field_simp
        _ ≤ 1 * x := by
            refine mul_le_mul_of_nonneg_right ?_ hxpos.le
            rw [div_le_one hsqLpos]; linarith only [hsqL]
        _ = x := one_mul x
    have h3 : x * 1 ≤ x * L := mul_le_mul_of_nonneg_left hL1 hxpos.le
    linarith only [h2, h3, hsec]
  have hTi : ∀ e : Fin k → ℕ, (∀ i, e i ≤ b i) → ∀ i : ℕ, i + 1 ≤ a →
      ∑ t : Fin k, ((e t).choose (a - 1 - i) : ℝ) ≤ n * (a : ℝ) ^ (i + 1) := by
    intro e he i hi
    have h1 : ∀ t : Fin k, ((e t).choose (a - 1 - i) : ℝ) ≤ (a : ℝ) ^ (i + 1) := by
      intro t
      have h2 : (e t).choose (a - 1 - i) ≤ a.choose (a - 1 - i) :=
        Nat.choose_le_choose _ ((he t).trans (hcap t))
      have h3 : a.choose (a - 1 - i) = a.choose (i + 1) := by
        rw [← Nat.choose_symm (show a - 1 - i ≤ a by omega)]; congr 1; omega
      have h4 : a.choose (i + 1) ≤ a ^ (i + 1) := Nat.choose_le_pow a (i + 1)
      exact_mod_cast (h2.trans_eq h3).trans h4
    calc _ ≤ ∑ _t : Fin k, (a : ℝ) ^ (i + 1) := Finset.sum_le_sum fun t _ => h1 t
      _ = (k : ℝ) * (a : ℝ) ^ (i + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr.k_le) (by positivity)
  have hnn : ∀ (e : Fin k → ℕ) (h : ℕ), 0 ≤ ∑ t : Fin k, ((e t).choose h : ℝ) :=
    fun e h => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  -- termwise bound
  have hterm : ∀ h ∈ Finset.Icc (v3LSM2 n p) (a - 1),
      ((∑ i : Fin k, ((c i).choose h : ℝ)) * (∑ i : Fin k, ((d i).choose h : ℝ)))
          / ((v.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ))) ≤ Real.exp (-(66 / 100) * L) := by
    intro h hh
    obtain ⟨hh1, hh2⟩ := Finset.mem_Icc.mp hh
    obtain ⟨i, hi⟩ : ∃ i, h = a - 1 - i ∧ v3LSM2 n p + i ≤ a - 1 := ⟨a - 1 - h, by omega, by omega⟩
    obtain ⟨rfl, hi2⟩ := hi
    change _ / v3lsD v θ (a - 1 - i) ≤ _
    have hDlow := hDi i hi2
    have hDpos : 0 < (n : ℝ) ^ 2 / (504 * L ^ 102) * Real.exp (7 / 10 * L * i) := by positivity
    have hDlow' : (n : ℝ) ^ 2 / (504 * L ^ 102) * Real.exp (7 / 10 * L * i) ≤ v3lsD v θ (a - 1 - i) :=
      (mul_le_mul_of_nonneg_right hD1 (Real.exp_pos _).le).trans hDlow
    have hDpos' := lt_of_lt_of_le hDpos hDlow'
    rw [div_le_iff₀ hDpos']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hDlow' (Real.exp_pos _).le)
    have hL102 : 0 < 504 * L ^ 102 := by positivity
    rw [show Real.exp (-(66 / 100) * L) * ((n : ℝ) ^ 2 / (504 * L ^ 102) * Real.exp (7 / 10 * L * i))
      = (n : ℝ) ^ 2 * (Real.exp (-(66 / 100) * L) * Real.exp (7 / 10 * L * i)) / (504 * L ^ 102) by ring,
      le_div_iff₀ hL102, ← Real.exp_add]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      rw [Nat.sub_zero, Nat.cast_zero, mul_zero, add_zero]
      have h1 := mul_le_mul (hT0 c hc) (hT0 d hd) (hnn d _) (by positivity : 0 ≤ 2 * x * L)
      calc _ ≤ (2 * x * L * (2 * x * L)) * (504 * L ^ 102) := mul_le_mul_of_nonneg_right h1 hL102.le
        _ = (x * x) * (2016 * L ^ 104) := by ring
        _ = n * (2016 * L ^ 104) := by rw [hx2]
        _ ≤ n * Real.exp (L / 100) := by
            refine mul_le_mul_of_nonneg_left ?_ hnpos.le
            refine le_trans ?_ hP106
            have h2 : L ^ 104 ≤ L ^ 110 := pow_le_pow_right₀ hL1 (by norm_num)
            have h3 : 0 ≤ L ^ 110 := by positivity
            linarith only [h2, h3]
        _ ≤ n * (n * Real.exp (-(66 / 100) * L)) := by
            refine mul_le_mul_of_nonneg_left ?_ hnpos.le
            rw [hnexp, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hLpos])
        _ = _ := by ring
    · have h1 := mul_le_mul (hTi c hc i (by omega)) (hTi d hd i (by omega)) (hnn d _)
        (by positivity : 0 ≤ (n : ℝ) * (a : ℝ) ^ (i + 1))
      have ha2 : (a : ℝ) ^ 2 ≤ 5 * L ^ 4 := by
        calc (a : ℝ) ^ 2 ≤ (21 / 10 * L ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith only [haR]) ha21 2
          _ = 441 / 100 * L ^ 4 := by ring
          _ ≤ _ := by have : 0 ≤ L ^ 4 := by positivity
                      linarith only [this]
      have ha2e : (a : ℝ) ^ 2 ≤ Real.exp (L / 100) := by
        refine ha2.trans (le_trans ?_ hP106)
        have h2 : L ^ 4 ≤ L ^ 110 := pow_le_pow_right₀ hL1 (by norm_num)
        have h3 : 0 ≤ L ^ 110 := by positivity
        linarith only [h2, h3]
      have hfirst : (a : ℝ) ^ 2 * (504 * L ^ 102) ≤ Real.exp (L / 100) := by
        calc _ ≤ 5 * L ^ 4 * (504 * L ^ 102) := mul_le_mul_of_nonneg_right ha2 hL102.le
          _ = 2520 * L ^ 106 := by ring
          _ ≤ 10 ^ 4 * L ^ 110 := by
              have h2 : L ^ 106 ≤ L ^ 110 := pow_le_pow_right₀ hL1 (by norm_num)
              have h3 : 0 ≤ L ^ 110 := by positivity
              linarith only [h2, h3]
          _ ≤ _ := hP106
      have hpowi : ((a : ℝ) ^ 2) ^ i ≤ Real.exp (L / 100 * i) := by
        rw [show L / 100 * (i : ℝ) = (i : ℝ) * (L / 100) by ring, Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (by positivity) ha2e i
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast h0
      calc _ ≤ ((n : ℝ) * (a : ℝ) ^ (i + 1) * (n * (a : ℝ) ^ (i + 1))) * (504 * L ^ 102) :=
            mul_le_mul_of_nonneg_right h1 hL102.le
        _ = (n : ℝ) ^ 2 * ((((a : ℝ) ^ 2) ^ i) * ((a : ℝ) ^ 2 * (504 * L ^ 102))) := by ring
        _ ≤ (n : ℝ) ^ 2 * (Real.exp (L / 100 * i) * Real.exp (L / 100)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hpowi hfirst (by positivity) (Real.exp_pos _).le
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have h2 : L * 1 ≤ L * i := mul_le_mul_of_nonneg_left hiR hLpos.le
            linarith only [h2, hLpos]
  calc _ ≤ ∑ _h ∈ Finset.Icc (v3LSM2 n p) (a - 1), Real.exp (-(66 / 100) * L) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc (v3LSM2 n p) (a - 1)).card : ℝ) * Real.exp (-(66 / 100) * L) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (L / 100) * Real.exp (-(66 / 100) * L) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 : ((Finset.Icc (v3LSM2 n p) (a - 1)).card : ℝ) ≤ a := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : a - 1 + 1 - v3LSM2 n p ≤ a)
        refine h1.trans (ha21.trans (le_trans ?_ hP106))
        have h2 : L ^ 2 ≤ L ^ 110 := pow_le_pow_right₀ hL1 (by norm_num)
        have h3 : 0 ≤ L ^ 110 := by positivity
        linarith only [h2, h3]
    _ ≤ Real.exp (-L / 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hLpos])

/-- Real error bound for the light-table exponent. -/
private theorem v3ls_errI_le {F C U P n x L : ℝ} (hP0 : 0 ≤ P) (hP : P ≤ 1 / 2) (hL : 1 ≤ L)
    (hn : 0 < n) (hx : 0 < x) (hx2 : x * x = n) (hxL : (10 : ℝ) ^ 20 * L ^ 8 ≤ x)
    (hF0 : 0 ≤ F) (hF : F ≤ 2 * n * L ^ 2) (hU : n ^ 2 / 4 ≤ U) (hC : n ^ 2 / 10 ≤ C)
    (hUC0 : 0 ≤ U - C) (hUC : U - C ≤ x * n) :
    P / (1 - P) * (F * F) * ((U - C) / (C * U)) + 4 * (F * F / C) * (P / (1 - P) * ((F + F) / U))
      + (P / (1 - P) * ((F + F) / (2 * U)) + 8 * P * (F ^ 3 + F ^ 3) / U ^ 2) ≤ 1 / L := by
  have hLpos : 0 < L := by linarith only [hL]
  have hUpos : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hr0 : 0 ≤ P / (1 - P) := div_nonneg hP0 (by linarith only [hP])
  have hr1 : P / (1 - P) ≤ 1 := by rw [div_le_one (by linarith only [hP])]; linarith only [hP]
  have hFU0 : 0 ≤ F / U := by positivity
  have hFU : F / U ≤ 8 * L ^ 2 / n := by
    rw [div_le_div_iff₀ hUpos hn]
    calc F * n ≤ (2 * n * L ^ 2) * n := mul_le_mul_of_nonneg_right hF hn.le
      _ = 8 * L ^ 2 * (n ^ 2 / 4) := by ring
      _ ≤ 8 * L ^ 2 * U := mul_le_mul_of_nonneg_left hU (by positivity)
  have hFFC : F * F / C ≤ 40 * L ^ 4 := by
    rw [div_le_iff₀ hCpos]
    calc F * F ≤ (2 * n * L ^ 2) * (2 * n * L ^ 2) := mul_le_mul hF hF hF0 (by positivity)
      _ = 40 * L ^ 4 * (n ^ 2 / 10) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
  have hUCU : (U - C) / U ≤ 4 / x := by
    rw [div_le_div_iff₀ hUpos hx]
    calc (U - C) * x ≤ x * n * x := mul_le_mul_of_nonneg_right hUC hx.le
      _ = 4 * (n ^ 2 / 4) := by rw [show x * n * x = (x * x) * n by ring, hx2]; ring
      _ ≤ 4 * U := by linarith only [hU]
  have hnx : 1 / n ≤ 1 / x := by
    refine one_div_le_one_div_of_le hx ?_
    rw [← hx2]
    have h1 : 1 ≤ L ^ 8 := one_le_pow₀ hL
    have h2 : 1 ≤ x := by linarith only [h1, hxL]
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * x := mul_le_mul_of_nonneg_left h2 hx.le
  have t1 : P / (1 - P) * (F * F) * ((U - C) / (C * U)) ≤ 160 * L ^ 4 / x := by
    have e : P / (1 - P) * (F * F) * ((U - C) / (C * U)) = P / (1 - P) * ((F * F / C) * ((U - C) / U)) := by
      field_simp
    rw [e]
    have h1 : 0 ≤ (F * F / C) * ((U - C) / U) := by positivity
    calc _ ≤ 1 * ((F * F / C) * ((U - C) / U)) := mul_le_mul_of_nonneg_right hr1 h1
      _ ≤ 1 * ((40 * L ^ 4) * (4 / x)) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_one
          exact mul_le_mul hFFC hUCU (by positivity) (by positivity)
      _ = _ := by ring
  have t2 : 4 * (F * F / C) * (P / (1 - P) * ((F + F) / U)) ≤ 2560 * L ^ 6 / x := by
    have h1 : P / (1 - P) * ((F + F) / U) ≤ 16 * L ^ 2 / n := by
      calc P / (1 - P) * ((F + F) / U) ≤ 1 * ((F + F) / U) := mul_le_mul_of_nonneg_right hr1 (by positivity)
        _ = 2 * (F / U) := by ring
        _ ≤ 2 * (8 * L ^ 2 / n) := by linarith only [hFU]
        _ = _ := by ring
    calc _ ≤ (4 * (40 * L ^ 4)) * (16 * L ^ 2 / n) :=
          mul_le_mul (by linarith only [hFFC]) h1 (by positivity) (by positivity)
      _ = 2560 * L ^ 6 * (1 / n) := by ring
      _ ≤ 2560 * L ^ 6 * (1 / x) := mul_le_mul_of_nonneg_left hnx (by positivity)
      _ = _ := by ring
  have t3 : P / (1 - P) * ((F + F) / (2 * U)) ≤ 8 * L ^ 2 / x := by
    calc P / (1 - P) * ((F + F) / (2 * U)) ≤ 1 * ((F + F) / (2 * U)) :=
          mul_le_mul_of_nonneg_right hr1 (by positivity)
      _ = F / U := by field_simp; ring
      _ ≤ 8 * L ^ 2 * (1 / n) := by rw [mul_one_div]; exact hFU
      _ ≤ 8 * L ^ 2 * (1 / x) := mul_le_mul_of_nonneg_left hnx (by positivity)
      _ = _ := by ring
  have t4 : 8 * P * (F ^ 3 + F ^ 3) / U ^ 2 ≤ 1024 * L ^ 6 / x := by
    have e : 8 * P * (F ^ 3 + F ^ 3) / U ^ 2 = 16 * P * (F * (F / U) ^ 2) := by field_simp; ring
    rw [e]
    have h1 : (F / U) ^ 2 ≤ (8 * L ^ 2 / n) ^ 2 := pow_le_pow_left₀ hFU0 hFU 2
    have h2 : F * (F / U) ^ 2 ≤ 128 * L ^ 6 / n := by
      calc F * (F / U) ^ 2 ≤ (2 * n * L ^ 2) * (8 * L ^ 2 / n) ^ 2 :=
            mul_le_mul hF h1 (by positivity) (by positivity)
        _ = _ := by field_simp; ring
    calc 16 * P * (F * (F / U) ^ 2) ≤ 8 * (128 * L ^ 6 / n) :=
          mul_le_mul (by linarith only [hP]) h2 (by positivity) (by norm_num)
      _ = 1024 * L ^ 6 * (1 / n) := by ring
      _ ≤ 1024 * L ^ 6 * (1 / x) := mul_le_mul_of_nonneg_left hnx (by positivity)
      _ = _ := by ring
  have hL26 : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ hL (by norm_num)
  have hL46 : L ^ 4 ≤ L ^ 6 := pow_le_pow_right₀ hL (by norm_num)
  have hfin : 5000 * L ^ 6 / x ≤ 1 / L := by
    rw [div_le_div_iff₀ hx hLpos, one_mul]
    have h1 : L ^ 6 * L ≤ L ^ 8 := by rw [← pow_succ]; exact pow_le_pow_right₀ hL (by norm_num)
    have h2 : 0 ≤ L ^ 8 := by positivity
    linarith only [h1, h2, hxL]
  have hsum : 160 * L ^ 4 / x + 2560 * L ^ 6 / x + (8 * L ^ 2 / x + 1024 * L ^ 6 / x) ≤ 5000 * L ^ 6 / x := by
    rw [← add_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hx.le
    have h2 : 0 ≤ L ^ 6 := by positivity
    linarith only [hL26, hL46, h2]
  linarith only [t1, t2, t3, t4, hfin, hsum]

private theorem v3ls_exp_le_two {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.exp y ≤ 1 + 2 * y := by
  have h := exp_le_one_add_add_sq h0 h1
  nlinarith only [h, h0, h1]

set_option maxHeartbeats 2000000 in
/-- Deterministic form of `v3ls_residual_avg`, with explicit `O(1/L)` errors. -/
private theorem v3ls_residual_core {η ε' : ℝ} {n M k j v U F' : ℕ} {p : ℝ}
    (hη0 : 0 < η) (hη : η ≤ Real.exp (-100) / 10 ^ 8) (hηL : 1 / η ≤ v3L n)
    (hb : V3LargeSupplyBounds n p) (hmu : (n : ℝ) / (v3L n) ^ 50 < v3Mu n p (v3ACut n p))
    (hp0 : 0 < p) (hp1 : p < 1) (hr : V3LSResid η n M k j v p)
    (b : Fin k → ℕ) (hprof : V3LSProfile ε' n p k b)
    (σ' τ' : Fin v → Fin k)
    (hσ : ∀ i, (colorClassFinset σ' i).card ≤ b i) (hτ : ∀ i, (colorClassFinset τ' i).card ≤ b i)
    (hU : U = n.choose 2 - j * (v3ACut n p).choose 2)
    (hσF : (monoEdges σ').card = F') (hτF : (monoEdges τ').card = F')
    (hF'_le : F' ≤ v3LSEdges b) :
    (∑ π : Equiv.Perm (Fin v), if ∀ i j, overlapMatrix σ' (fun w => τ' (π w)) i j ≤ 2
        then v3PairRatio U M F' F' (overlapBadEdges σ' (fun w => τ' (π w))) else 0)
          / (v.factorial : ℝ) ≤ 1 + 10 / v3L n
    ∧ (∑ π : Equiv.Perm (Fin v), if (¬ ∀ i j, overlapMatrix σ' (fun w => τ' (π w)) i j ≤ 2)
          ∧ (∀ i j, overlapMatrix σ' (fun w => τ' (π w)) i j ≠ v3ACut n p)
          ∧ (v3LargeMass (v3LSM2 n p) σ' (fun w => τ' (π w)) : ℝ) ≤ (1 - Real.exp (-100)) * (v : ℝ)
        then v3PairRatio U M F' F' (overlapBadEdges σ' (fun w => τ' (π w))) else 0)
          / (v.factorial : ℝ) ≤ 200 / v3L n := by
  have hκ0 : 0 < Real.exp (-100) := Real.exp_pos _
  have hκ1 : Real.exp (-100) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hη1 : η ≤ 1 / 10 ^ 6 := by
    refine hη.trans ?_
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hκ1]
  obtain ⟨hxpos, hx2, -, hnexp, hxbig, hvR, hvhalf, ha21, -, hqUlo, hqUhi, hqUq, hlogL1, hlogL⟩ :=
    v3ls_resid_basic hη1 hb hr
  have hUge := hr.U_ge_choose
  have hU4 := hr.U_ge
  have hUcast := hr.U_cast
  have hM2 := hr.M_le
  have hqcl := hr.q_close
  have hqs := hr.qs_close
  have hlogη : Real.log (v3L n) ≤ η * v3L n := hr.logL
  have hSl := v3ls_Slarge_le (η := η) (θ := -Real.log (1 - (M : ℝ) / (U : ℝ))
      + (M : ℝ) / (U : ℝ) / (1 - (M : ℝ) / (U : ℝ)) * (((F' : ℝ) + (F' : ℝ)) / (U : ℝ)))
    hη1 hb hmu hp1 hr b _ _ hprof.le_cap hprof.top_le hprof.second_le hσ hτ
  rw [← hU] at hqUlo hqUhi hqUq hUge hU4 hUcast hM2 hqcl hqs hSl
  have hscl := hr.s_close
  have hlogk := hr.logk
  have hpeel := hr.peel_le
  have hpoly := hr.poly
  have hL30 : (10 : ℝ) ^ 30 ≤ v3L n := hr.L_big
  have hkn := hr.k_le
  have hk1 := hr.k_pos
  have hveq := hr.v_eq
  have hs0lo := hb.s0_range_lo
  have hs0hi := hb.s0_range_hi
  have halo := hb.a_lo
  have hahi := hb.a_hi
  have hHlo := hb.H_lo
  have hHhi := hb.H_hi
  have ha1000 := hb.a_nat_lo
  have hedges := hprof.edges_close
  have htail := hprof.tail_le
  have hqpos : 0 < v3q p := v3q_pos hp0 hp1
  have hqH : v3q p * v3H p = 1 := by unfold v3H; field_simp
  have hcapb := hprof.le_cap
  have hm2lo : (86 / 100 : ℝ) * v3S0 n p ≤ (v3LSM2 n p : ℝ) := Nat.le_ceil _
  have hm2hi : (v3LSM2 n p : ℝ) < (86 / 100 : ℝ) * v3S0 n p + 1 :=
    Nat.ceil_lt_add_one (by
      have : 0 ≤ (v3L n) ^ 2 := sq_nonneg _
      linarith only [hs0lo, this])
  generalize v3LSM2 n p = m₂ at *
  generalize v3L n = L at *
  generalize v3S0 n p = s₀ at *
  generalize v3H p = H at *
  generalize v3ACut n p = a at *
  generalize hxdef : Real.sqrt (n : ℝ) = x at *
  have hLpos : 0 < L := by linarith only [hL30]
  have hL1 : 1 ≤ L := by linarith only [hL30]
  have hL2 : L ≤ L ^ 2 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 2 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL2big : (10 : ℝ) ^ 30 * L ≤ L ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hL30 hLpos.le
  have hnpos : (0 : ℝ) < n := by rw [hnexp]; exact Real.exp_pos _
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have haR : (1000 : ℝ) ≤ a := by exact_mod_cast ha1000
  have hx16 : (10 : ℝ) ^ 20 * L ^ 16 ≤ x :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) (by norm_num)).trans hxbig
  have hx8 : (10 : ℝ) ^ 20 * L ^ 8 ≤ x :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) (by norm_num)).trans hxbig
  have hx20 : (10 : ℝ) ^ 20 ≤ x := by
    have : 1 ≤ L ^ 8 := one_le_pow₀ hL1
    linarith only [this, hx8]
  have hxn : (10 : ℝ) ^ 20 * x ≤ n := by
    rw [← hx2]; exact mul_le_mul_of_nonneg_right hx20 hxpos.le
  have hn40 : (10 : ℝ) ^ 40 ≤ n := by linarith only [hxn, hx20]
  have hv4 : (10 : ℝ) ^ 30 ≤ v := by linarith only [hvhalf, hn40]
  have hvpos : (0 : ℝ) < v := by linarith only [hv4]
  have hv20000 : 20000 ≤ v := by
    have : (20000 : ℝ) ≤ v := by linarith only [hv4]
    exact_mod_cast this
  have hUpos : (0 : ℝ) < U := lt_of_lt_of_le (by positivity) hU4
  -- `P = M / U`
  have hP0 : 0 ≤ (M : ℝ) / U := by positivity
  have hPhalf : (M : ℝ) / U ≤ 1 / 2 := by
    rw [div_le_iff₀ hUpos]
    have : (2 : ℝ) * M ≤ U := by exact_mod_cast hM2
    linarith only [this]
  have hPq : (M : ℝ) / U ≤ -Real.log (1 - (M : ℝ) / U) := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 - (M : ℝ) / U by linarith only [hPhalf])]
  have hr0 : 0 ≤ (M : ℝ) / U / (1 - (M : ℝ) / U) := div_nonneg hP0 (by linarith only [hPhalf])
  have hrP : (M : ℝ) / U / (1 - (M : ℝ) / U) ≤ 2 * ((M : ℝ) / U) := by
    rw [div_le_iff₀ (by linarith only [hPhalf])]
    nlinarith only [hP0, hPhalf]
  have h5L : (5 : ℝ) / L ≤ 1 / 10 ^ 20 := by
    rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith only [hL30]
  -- `F'`
  have hF'R : (F' : ℝ) ≤ 2 * n * L ^ 2 := by
    have h1 : (F' : ℝ) ≤ (v3LSEdges b : ℝ) := by exact_mod_cast hF'_le
    have h2 : (n : ℝ) * s₀ ≤ n * (2 * L ^ 2) := mul_le_mul_of_nonneg_left hs0hi hnpos.le
    have h3 : (n : ℝ) * 1 ≤ n * L ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) hnpos.le
    linarith only [h1, h2, h3, (abs_le.mp hedges).2]
  have hF'0 : (0 : ℝ) ≤ F' := Nat.cast_nonneg _
  have hFU : ((F' : ℝ) + F') / U ≤ 16 * L ^ 2 / n := by
    rw [div_le_div_iff₀ hUpos hnpos]
    calc ((F' : ℝ) + F') * n ≤ (4 * n * L ^ 2) * n :=
          mul_le_mul_of_nonneg_right (by linarith only [hF'R]) hnpos.le
      _ = 16 * L ^ 2 * ((n : ℝ) ^ 2 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hU4 (by positivity)
  have hFU0 : 0 ≤ ((F' : ℝ) + F') / U := by positivity
  have hΔ0 : 0 ≤ (M : ℝ) / U / (1 - (M : ℝ) / U) * (((F' : ℝ) + F') / U) := mul_nonneg hr0 hFU0
  have hΔ : (M : ℝ) / U / (1 - (M : ℝ) / U) * (((F' : ℝ) + F') / U) ≤ 160 * L / n := by
    calc _ ≤ (10 / L) * (16 * L ^ 2 / n) := by
          refine mul_le_mul ?_ hFU hFU0 (by positivity)
          have e : (10 : ℝ) / L = 2 * (5 / L) := by ring
          rw [e]; linarith only [hrP, hPq, hqUhi]
      _ = _ := by field_simp; ring
  have hLn : L ^ 3 / n ≤ 1 / 10 ^ 20 := by
    rw [div_le_div_iff₀ hnpos (by norm_num), one_mul]
    have h1 : L ^ 3 ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith only [h1, hx8, hxn, hxpos]
  have hL1n : L / n ≤ L ^ 3 / n := div_le_div_of_nonneg_right
    (by calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)) hnpos.le
  have hΔs : 160 * L / n = 160 * (L / n) := by ring
  have hL3n : 0 ≤ L ^ 3 / n := by positivity
  have h24 : (24 : ℝ) / n ≤ 24 * (L / n) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith only [hL1]) hnpos.le
  have hqU0 : 0 < -Real.log (1 - (M : ℝ) / U) := lt_of_lt_of_le (by positivity) hqUlo
  have hqU1 : -Real.log (1 - (M : ℝ) / U) ≤ 1 / 10 ^ 20 := hqUhi.trans h5L
  have hSl' := hSl (le_add_of_nonneg_right hΔ0) (by
    have e : 300 * L / (n : ℝ) = 300 * (L / n) := by ring
    have h0 : 0 ≤ L / n := by positivity
    rw [e]; linarith only [(abs_le.mp hqcl).2, hΔ, hΔs, h24, h0])
  clear hSl
  -- sizes
  have hσa : ∀ i, (colorClassFinset σ' i).card ≤ a := fun i => (hσ i).trans (hcapb i)
  have hτa : ∀ i, (colorClassFinset τ' i).card ≤ a := fun i => (hτ i).trans (hcapb i)
  obtain ⟨hs1, hs2⟩ := abs_le.mp hscl
  have hs'0 : 0 < (v : ℝ) / k := by positivity
  have hF8 : 8 * (F' : ℝ) ≤ U := by
    have h1 : 8 * (2 * (n : ℝ) * L ^ 2) ≤ (n : ℝ) ^ 2 / 4 := by
      have h2 : 64 * L ^ 2 ≤ n := by
        have h3 : L ^ 2 ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
        have h4 : 0 ≤ L ^ 2 := by positivity
        linarith only [h3, h4, hx8, hxn, hxpos]
      have h5 := mul_le_mul_of_nonneg_left h2 hnpos.le
      nlinarith only [h5]
    linarith only [h1, hF'R, hU4]
  have hFsum : 4 * ((monoEdges σ').card + (monoEdges τ').card) ≤ U := by
    rw [hσF, hτF]
    have : (8 : ℝ) * F' ≤ U := hF8
    have h2 : 8 * F' ≤ U := by exact_mod_cast this
    omega
  have hθ1 : -Real.log (1 - (M : ℝ) / U)
      + (M : ℝ) / U / (1 - (M : ℝ) / U) * (((F' : ℝ) + F') / U) ≤ 1 / 10 ^ 10 := by
    linarith only [hqU1, hΔ, hΔs, hL1n, hLn, hL3n]
  have ha8 : (a : ℝ) ^ 8 ≤ (v : ℝ) / (2 * (10 : ℝ) ^ 12) := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 : (a : ℝ) ^ 8 ≤ (21 / 10 * L ^ 2) ^ 8 := pow_le_pow_left₀ (by linarith only [haR]) ha21 8
    have h2 : (21 / 10 * L ^ 2) ^ 8 ≤ 400 * L ^ 16 := by
      rw [mul_pow, ← pow_mul]
      refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h3 : 0 ≤ L ^ 16 := by positivity
    linarith only [h1, h2, h3, hx16, hxn, hxpos, hvhalf]
  have hC10 : (n : ℝ) ^ 2 / 10 ≤ ((v.choose 2 : ℕ) : ℝ) := by
    rw [choose_two_cast]
    have h1 : (n : ℝ) / 2 * (n / 2 - 1) ≤ v * (v - 1) :=
      mul_le_mul hvhalf (by linarith only [hvhalf]) (by linarith only [hn40]) hvpos.le
    have h2 : (100 : ℝ) * n ≤ n * n := mul_le_mul_of_nonneg_right (by linarith only [hn40]) hnpos.le
    nlinarith only [h1, h2]
  have hUC0 : 0 ≤ (U : ℝ) - ((v.choose 2 : ℕ) : ℝ) := by
    have : ((v.choose 2 : ℕ) : ℝ) ≤ U := by exact_mod_cast hUge
    linarith only [this]
  have hUC : (U : ℝ) - ((v.choose 2 : ℕ) : ℝ) ≤ x * n := by
    have h1 : (U : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by
      rw [hUcast]
      have : 0 ≤ (j : ℝ) * ((a.choose 2 : ℕ) : ℝ) := by positivity
      linarith only [this]
    rw [choose_two_cast] at h1 ⊢
    have h2 : (n : ℝ) - v ≤ x := by linarith only [hvR, hpeel]
    have h3 : 0 ≤ (n : ℝ) - v := by
      have : (v : ℝ) ≤ n := by exact_mod_cast (by omega : v ≤ n)
      linarith only [this]
    have h4 : ((n : ℝ) - v) * n ≤ x * n := mul_le_mul_of_nonneg_right h2 hnpos.le
    have h5 : ((n : ℝ) - v) * v ≤ ((n : ℝ) - v) * n := mul_le_mul_of_nonneg_left (by linarith only [h3]) h3
    nlinarith only [h1, h4, h5, h3]
  have herrI := v3ls_errI_le hP0 hPhalf hL1 hnpos hxpos hx2 hx8 hF'0 hF'R hU4 hC10 hUC0 hUC
  have hiL0 : 0 < 1 / L := by positivity
  have hiL1 : 1 / L ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hL30])
  have hexpI : Real.exp (1 / L) ≤ 1 + 2 * (1 / L) := v3ls_exp_le_two hiL0.le (by linarith only [hiL1])
  constructor
  · have h := v3_regionI_perm_le (v := v) (l := k) (U_card := U) (M := M) (s_max := a)
      (by omega) (by omega) hUge hM2 σ' τ' hσa hτa hFsum
      (ha8.trans (div_le_div_of_nonneg_left hvpos.le (by norm_num) (by norm_num)))
      (by rw [hσF, hτF]; linarith only [hθ1, (by norm_num : (1 : ℝ) / 10 ^ 10 ≤ 1)])
    extract_lets F₁ F₂ pU lam Δθ err errI at h
    have hE : errI ≤ 1 / L := by
      dsimp only [errI, lam, Δθ, err, pU, F₁, F₂]; rw [hσF, hτF]; exact herrI
    have hF₁ : F₁ = F' := hσF
    have hF₂ : F₂ = F' := hτF
    rw [hF₁, hF₂] at h
    refine h.trans ?_
    have e10 : (10 : ℝ) / L = 10 * (1 / L) := by ring
    have hE' : Real.exp errI ≤ 1 + 2 * (1 / L) := (Real.exp_le_exp.mpr hE).trans hexpI
    have haL : L ≤ a := by linarith only [halo, hs0lo, hL2big, hHlo, hL30, div_nonneg hLpos.le (by norm_num : (0 : ℝ) ≤ 401 / 100)]
    have h1 : (1 : ℝ) / a ≤ 1 / L := one_div_le_one_div_of_le hLpos haL
    have hsqv : x / 2 ≤ Real.sqrt (v : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (x / 2) ^ 2 = x * x / 4 := by ring
      rw [this, hx2]; linarith only [hvhalf, hnpos]
    have h2 : 800 * (a : ℝ) ^ 3 / Real.sqrt (v : ℝ) ≤ 1 / L := by
      have h3 : (a : ℝ) ^ 3 ≤ 10 * L ^ 6 := by
        calc (a : ℝ) ^ 3 ≤ (21 / 10 * L ^ 2) ^ 3 := pow_le_pow_left₀ (by linarith only [haR]) ha21 3
          _ = 9261 / 1000 * L ^ 6 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsqv) hLpos, one_mul]
      refine le_trans ?_ hsqv
      have h4 : L ^ 6 * L ≤ L ^ 8 := by rw [← pow_succ]; exact pow_le_pow_right₀ hL1 (by norm_num)
      have h5 : 800 * (a : ℝ) ^ 3 * L ≤ 800 * (10 * L ^ 6) * L := by gcongr
      have h6 : 0 ≤ L ^ 8 := by positivity
      linarith only [h4, h5, h6, hx8]
    have h3 : 4 * Real.exp (-((a : ℝ) ^ 2)) ≤ 4 * (1 / L) := by
      have h4 : Real.exp (-((a : ℝ) ^ 2)) ≤ 1 / L := by
        rw [Real.exp_neg, ← one_div]
        refine one_div_le_one_div_of_le hLpos ?_
        have h5 : (a : ℝ) * 1 ≤ a * a := mul_le_mul_of_nonneg_left (by linarith only [haR]) (by linarith only [haR])
        have h6 := Real.add_one_le_exp ((a : ℝ) ^ 2)
        nlinarith only [h5, h6, haL]
      linarith only [h4]
    have h0 : 0 ≤ (1 + 1 / (a : ℝ) + 800 * (a : ℝ) ^ 3 / Real.sqrt (v : ℝ)) + 4 * Real.exp (-((a : ℝ) ^ 2)) := by
      positivity
    calc _ ≤ (1 + 6 * (1 / L)) * (1 + 2 * (1 / L)) :=
          mul_le_mul (by linarith only [h1, h2, h3]) hE' (Real.exp_pos _).le (by positivity)
      _ ≤ 1 + 10 / L := by rw [e10]; nlinarith only [hiL0, hiL1]
  · -- heavy part
    have hηκ : 0 < Real.exp (-100) / 10 ^ 8 := by positivity
    have hκL : 10 ^ 8 ≤ Real.exp (-100) * L := by
      have h1 : 1 ≤ L * η := (div_le_iff₀ hη0).mp hηL
      have h2 : L * η ≤ L * (Real.exp (-100) / 10 ^ 8) := mul_le_mul_of_nonneg_left hη hLpos.le
      have h3 : L * (Real.exp (-100) / 10 ^ 8) * 10 ^ 8 = Real.exp (-100) * L := by ring
      linarith only [h1, h2, h3]
    have hηL1 : 1 ≤ η * L := by linarith only [(div_le_iff₀ hη0).mp hηL, mul_comm L η]
    obtain ⟨hlk1, hlk2⟩ := abs_le.mp hlogk
    obtain ⟨hqs1, hqs2⟩ := abs_le.mp hqs
    have hlk_lo : L / 2 ≤ Real.log k := by linarith only [hlk1, hlogL, hLpos]
    have hlk_hi : Real.log k ≤ 2 * L := by linarith only [hlk2, hlogL, hLpos]
    have hlk_up : Real.log k ≤ L := by
      rw [show L = Real.log n by rw [hnexp, Real.log_exp]]
      exact Real.log_le_log hkpos (by exact_mod_cast hkn)
    have hk2 : 2 ≤ k := by
      by_contra hc
      have : k = 1 := by omega
      rw [this, Nat.cast_one, Real.log_one] at hlk_lo; linarith only [hlk_lo, hLpos]
    have ha_s : (a : ℝ) ≤ s₀ + 2 * L + 4 := by linarith only [hahi, hHhi]
    have hs0big : (10 : ℝ) ^ 29 * L ≤ s₀ := by linarith only [hs0lo, hL2big, hLpos]
    have hs0one : (10 : ℝ) ^ 29 ≤ s₀ := by linarith only [hs0big, hL1]
    have hHpos : 0 < H := lt_of_lt_of_le (by positivity) hHlo
    have hHL : L / 5 ≤ H := by
      refine le_trans ?_ hHlo
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hLpos]
    have hs'a : (v : ℝ) / k ≤ a := by linarith only [hs2, halo, hHL, hη1, hL30]
    have haS : (a : ℝ) ≤ (1 + 1 / 10000 : ℝ) * ((v : ℝ) / k) := by
      linarith only [ha_s, hs1, hs0big, hη1, hL1]
    have hloga : Real.log (a : ℝ) ≤ 3 * Real.log L := by
      calc Real.log (a : ℝ) ≤ Real.log (L ^ 3) := by
            refine Real.log_le_log (by linarith only [haR]) (ha21.trans ?_)
            have : L ^ 2 * L = L ^ 3 := by ring
            rw [← this, mul_comm]
            exact mul_le_mul_of_nonneg_left (by linarith only [hL30]) (by positivity)
        _ = 3 * Real.log L := by rw [Real.log_pow]; norm_num
    have hloga0 : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by linarith only [haR])
    have halk : Real.log (a : ℝ) ≤ 1 / 100 * Real.log k := by linarith only [hloga, hlogL, hlk_lo, hLpos]
    have hακ : (a : ℝ) ≤ (k : ℝ) ^ (1 / 100 : ℝ) := by
      rw [Real.rpow_def_of_pos hkpos, ← Real.exp_log (show (0 : ℝ) < a by linarith only [haR])]
      exact Real.exp_le_exp.mpr (by linarith only [halk])
    have hm3 : 3 ≤ m₂ := by
      have : (3 : ℝ) ≤ m₂ := by linarith only [hm2lo, hs0one]
      exact_mod_cast this
    have h2m : a < 2 * m₂ := by
      have : (a : ℝ) < 2 * m₂ := by linarith only [hm2lo, ha_s, hs0big, hL1]
      exact_mod_cast this
    have hθs : (-Real.log (1 - (M : ℝ) / U)
        + (M : ℝ) / U / (1 - (M : ℝ) / U) * (((F' : ℝ) + F') / U)) * ((v : ℝ) / k)
          ≤ 2 * Real.log k + Real.exp (-100) / 100 := by
      have hs'3 : (v : ℝ) / k ≤ 3 * L ^ 2 := by
        linarith only [hs2, hs0hi, hη1, one_le_pow₀ hL1 (n := 2)]
      have h1 : (M : ℝ) / U / (1 - (M : ℝ) / U) * (((F' : ℝ) + F') / U) * ((v : ℝ) / k) ≤ 480 * (L ^ 3 / n) := by
        calc _ ≤ (160 * L / n) * (3 * L ^ 2) := mul_le_mul hΔ hs'3 hs'0.le (by positivity)
          _ = _ := by ring
      have h2 : 480 * (L ^ 3 / n) ≤ Real.exp (-100) / 200 := by
        have h3 : L ^ 3 / n ≤ 1 / (10 ^ 6 * L) := by
          rw [div_le_div_iff₀ hnpos (by positivity), one_mul]
          have h4 : L ^ 3 * L ≤ L ^ 8 := by rw [← pow_succ]; exact pow_le_pow_right₀ hL1 (by norm_num)
          have h5 : 0 ≤ L ^ 8 := by positivity
          linarith only [h4, h5, hx8, hxn, hxpos]
        have h6 : 1 / (10 ^ 6 * L) ≤ Real.exp (-100) / 10 ^ 14 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hκL]
        linarith only [h3, h6, hκ0]
      have h7 : η ≤ Real.exp (-100) / 200 := hη.trans (by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hκ0])
      rw [add_mul]
      linarith only [h1, h2, h7, hqs2]
    -- cut
    set g : ℝ := (n : ℝ) / L ^ 4 with hgdef
    have hL4pos : 0 < L ^ 4 := by positivity
    have hgpos : 0 < g := by positivity
    have hL4big : (10 : ℝ) ^ 30 ≤ L ^ 4 := hL30.trans (by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num))
    have hg_v : g ≤ (v : ℝ) / 4 := by
      rw [hgdef, div_le_iff₀ hL4pos]
      have h1 : (n : ℝ) / 8 * 8 ≤ (v : ℝ) / 4 * L ^ 4 :=
        mul_le_mul (by linarith only [hvhalf]) (by linarith only [hL4big]) (by norm_num) (by positivity)
      linarith only [h1]
    have hg_x : 10 ^ 20 * L ^ 4 ≤ g := by
      rw [hgdef, le_div_iff₀ hL4pos]
      have h1 : L ^ 4 * L ^ 4 = L ^ 8 := by ring
      have h2 : 10 ^ 20 * L ^ 4 * L ^ 4 = 10 ^ 20 * L ^ 8 := by ring
      rw [h2]; linarith only [hx8, hxn, hxpos]
    have hκg : L ≤ Real.exp (-100) / 4 * g := by
      have h1 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
      have h2 : Real.exp (-100) * (10 ^ 20 * L ^ 2) ≤ Real.exp (-100) * g :=
        mul_le_mul_of_nonneg_left (by linarith only [h1, hg_x]) hκ0.le
      have h3 : 10 ^ 8 * L ≤ Real.exp (-100) * L * L := mul_le_mul_of_nonneg_right hκL hLpos.le
      have h4 : Real.exp (-100) * (10 ^ 20 * L ^ 2) = 10 ^ 20 * (Real.exp (-100) * L * L) := by ring
      linarith only [h2, h3, h4, hLpos]
    have hsmall : (2 * g + 8 * ((M : ℝ) / U / (1 - (M : ℝ) / U)
        + 4 * ((M : ℝ) / U / (1 - (M : ℝ) / U) * (((F' : ℝ) + F') / U))) * (a : ℝ) ^ 2)
        * (a : ℝ) / (v : ℝ) ≤ 1 / 10 := by
      rw [div_le_iff₀ hvpos]
      have h1 : (M : ℝ) / U / (1 - (M : ℝ) / U)
          + 4 * ((M : ℝ) / U / (1 - (M : ℝ) / U) * (((F' : ℝ) + F') / U)) ≤ 2 := by
        linarith only [hrP, hPhalf, hΔ, hΔs, hL1n, hLn, hL3n]
      have h2 : (a : ℝ) ^ 2 ≤ 5 * L ^ 4 := by
        calc (a : ℝ) ^ 2 ≤ (21 / 10 * L ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith only [haR]) ha21 2
          _ = 441 / 100 * L ^ 4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hL4pos.le
      have h3 : 8 * ((M : ℝ) / U / (1 - (M : ℝ) / U)
          + 4 * ((M : ℝ) / U / (1 - (M : ℝ) / U) * (((F' : ℝ) + F') / U))) * (a : ℝ) ^ 2 ≤ g := by
        calc _ ≤ 8 * 2 * (5 * L ^ 4) :=
              mul_le_mul (by linarith only [h1]) h2 (by positivity) (by norm_num)
          _ ≤ g := by linarith only [hg_x, hL4pos]
      calc _ ≤ (3 * g) * (21 / 10 * L ^ 2) :=
            mul_le_mul (by linarith only [h3]) ha21 (by linarith only [haR]) (by positivity)
        _ = (63 / 10 / L ^ 2) * n := by rw [hgdef]; field_simp; ring
        _ ≤ (1 / 100) * n := by
            refine mul_le_mul_of_nonneg_right ?_ hnpos.le
            rw [div_le_iff₀ (by positivity)]; linarith only [hL2, hL30]
        _ ≤ 1 / 10 * v := by linarith only [hvhalf]
    have hcell : (2 * ((a : ℝ) - (v : ℝ) / k) * Real.log (a : ℝ) + Real.log (2 * Real.pi * (a : ℝ)) + 2
        + Real.log ((k : ℝ) ^ 2 * ((a : ℝ) + 1))) / (m₂ : ℝ) ≤ Real.exp (-100) / 8 := by
      have hm2pos : (0 : ℝ) < m₂ := by linarith only [hm2lo, hs0one]
      rw [div_le_iff₀ hm2pos]
      have h1 : (a : ℝ) - (v : ℝ) / k ≤ 3 * L := by linarith only [ha_s, hs1, hη1, hL30]
      have h2 : 2 * ((a : ℝ) - (v : ℝ) / k) * Real.log (a : ℝ) ≤ 2 * (3 * L) * (3 * (η * L)) :=
        mul_le_mul (by linarith only [h1]) (by linarith only [hloga, hlogη]) hloga0 (by positivity)
      have h3 : Real.log (2 * Real.pi * (a : ℝ)) ≤ 2 * Real.log (a : ℝ) := by
        rw [show 2 * Real.log (a : ℝ) = Real.log ((a : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
        refine Real.log_le_log (by positivity) ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four, haR]) (by linarith only [haR])
      have h4 : Real.log ((k : ℝ) ^ 2 * ((a : ℝ) + 1)) ≤ 2 * L + 2 * Real.log (a : ℝ) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        have h5 : Real.log ((a : ℝ) + 1) ≤ 2 * Real.log (a : ℝ) := by
          rw [show 2 * Real.log (a : ℝ) = Real.log ((a : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
          refine Real.log_le_log (by positivity) ?_
          nlinarith only [haR]
        push_cast; linarith only [h5, hlk_up]
      have h6 : 2 * (3 * L) * (3 * (η * L)) = 18 * (η * L ^ 2) := by ring
      have h7 : L ≤ η * L ^ 2 := by
        calc L = 1 * L := (one_mul L).symm
          _ ≤ (η * L) * L := mul_le_mul_of_nonneg_right hηL1 hLpos.le
          _ = _ := by ring
      have h8 : η * L ^ 2 ≤ Real.exp (-100) / 10 ^ 8 * L ^ 2 := mul_le_mul_of_nonneg_right hη (by positivity)
      have h9 : L ^ 2 / 4 ≤ (m₂ : ℝ) := by linarith only [hm2lo, hs0lo, sq_nonneg L]
      have h10 : Real.exp (-100) / 8 * (L ^ 2 / 4) ≤ Real.exp (-100) / 8 * m₂ :=
        mul_le_mul_of_nonneg_left h9 (by positivity)
      have h11 : 0 ≤ Real.exp (-100) * L ^ 2 := by positivity
      linarith only [h2, h3, h4, h6, h7, h8, h10, h11, hloga, hlogL, hL1]
    have htailsum : -Real.log (1 - (M : ℝ) / U) * (a : ℝ)
        * (∑ i : Fin k, max (((colorClassFinset σ' i).card : ℝ) - (v : ℝ) / k
            - Real.exp (-100) / 16 * (m₂ : ℝ) / (-Real.log (1 - (M : ℝ) / U) * (a : ℝ))) 0)
        ≤ Real.exp (-100) / 16 * g := by
      have hqa : 0 < -Real.log (1 - (M : ℝ) / U) * (a : ℝ) := mul_pos hqU0 (by linarith only [haR])
      have hK : Real.exp (-100) / 64 * H + η
          ≤ Real.exp (-100) / 16 * (m₂ : ℝ) / (-Real.log (1 - (M : ℝ) / U) * (a : ℝ)) := by
        rw [le_div_iff₀ hqa]
        have h1 : -Real.log (1 - (M : ℝ) / U) * H ≤ 11 / 10 := by
          have h2 : -Real.log (1 - (M : ℝ) / U) ≤ v3q p + 24 * (L / n) := by
            linarith only [(abs_le.mp hqcl).2, h24]
          have h3 : 24 * (L / n) * H ≤ 1 / 10 := by
            calc 24 * (L / n) * H ≤ 24 * (L / n) * L := mul_le_mul_of_nonneg_left hHhi (by positivity)
              _ = 24 * (L ^ 2 / n) := by ring
              _ ≤ 24 * (L ^ 3 / n) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hnpos.le
              _ ≤ 1 / 10 := by linarith only [hLn]
          calc _ ≤ (v3q p + 24 * (L / n)) * H := mul_le_mul_of_nonneg_right h2 hHpos.le
            _ = 1 + 24 * (L / n) * H := by rw [add_mul, hqH]
            _ ≤ _ := by linarith only [h3]
        have ha11 : (a : ℝ) ≤ 11 / 10 * s₀ := by linarith only [ha_s, hs0big, hL1]
        have h4 : Real.exp (-100) / 64 * H * (-Real.log (1 - (M : ℝ) / U) * (a : ℝ))
            ≤ Real.exp (-100) / 64 * (11 / 10) * (11 / 10 * s₀) := by
          calc _ = Real.exp (-100) / 64 * (-Real.log (1 - (M : ℝ) / U) * H) * a := by ring
            _ ≤ _ := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) ha11
                  (by linarith only [haR]) (by positivity)
        have h5 : η * (-Real.log (1 - (M : ℝ) / U) * (a : ℝ)) ≤ Real.exp (-100) / 10 ^ 8 * (1 * (11 / 10 * s₀)) := by
          refine mul_le_mul hη ?_ hqa.le (by positivity)
          exact mul_le_mul (hqU1.trans (by norm_num)) ha11 (by linarith only [haR]) zero_le_one
        have h6 : Real.exp (-100) / 16 * (86 / 100 * s₀) ≤ Real.exp (-100) / 16 * m₂ :=
          mul_le_mul_of_nonneg_left hm2lo (by positivity)
        have h7 : 0 ≤ Real.exp (-100) * s₀ := mul_nonneg hκ0.le (by linarith only [hs0one])
        rw [add_mul]
        linarith only [h4, h5, h6, h7]
      have hpt : ∀ i : Fin k, max (((colorClassFinset σ' i).card : ℝ) - (v : ℝ) / k
            - Real.exp (-100) / 16 * (m₂ : ℝ) / (-Real.log (1 - (M : ℝ) / U) * (a : ℝ))) 0
          ≤ if s₀ + Real.exp (-100) / 64 * H ≤ (b i : ℝ) then 3 * L else 0 := by
        intro i
        have hci : ((colorClassFinset σ' i).card : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hσ i
        split_ifs with hi
        · refine max_le ?_ (by positivity)
          have h1 : (b i : ℝ) ≤ a := by exact_mod_cast hcapb i
          have h2 : 0 ≤ Real.exp (-100) / 64 * H := by positivity
          linarith only [hci, h1, h2, hK, ha_s, hs1, hη0, hη1, hL30]
        · refine max_le ?_ le_rfl
          linarith only [hci, not_le.mp hi, hK, hs1]
      have hsum : (∑ i : Fin k, max (((colorClassFinset σ' i).card : ℝ) - (v : ℝ) / k
            - Real.exp (-100) / 16 * (m₂ : ℝ) / (-Real.log (1 - (M : ℝ) / U) * (a : ℝ))) 0)
          ≤ (n : ℝ) / L ^ 10 * (3 * L) := by
        refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right htail (by positivity)
      have hqa2 : -Real.log (1 - (M : ℝ) / U) * (a : ℝ) ≤ 21 / 2 * L := by
        calc _ ≤ 5 / L * (21 / 10 * L ^ 2) := mul_le_mul hqUhi ha21 (by linarith only [haR]) (by positivity)
          _ = _ := by field_simp; ring
      calc _ ≤ (21 / 2 * L) * ((n : ℝ) / L ^ 10 * (3 * L)) :=
            mul_le_mul hqa2 hsum (Finset.sum_nonneg fun _ _ => le_max_right _ _) (by positivity)
        _ = (63 / 2 / L ^ 4) * g := by rw [hgdef]; field_simp; norm_num
        _ ≤ Real.exp (-100) / 16 * g := by
            refine mul_le_mul_of_nonneg_right ?_ hgpos.le
            rw [div_le_iff₀ hL4pos]
            have h1 : L ≤ L ^ 4 := by
              calc L = L ^ 1 := (pow_one L).symm
                _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
            have h2 := mul_le_mul_of_nonneg_left h1 hκ0.le
            linarith only [h2, hκL]
    have hθ32 : -Real.log (1 - (M : ℝ) / U)
        + (M : ℝ) / U / (1 - (M : ℝ) / U) * (((F' : ℝ) + F') / U)
          ≤ 3 / 2 * (-Real.log (1 - (M : ℝ) / U)) := by
      have h1 : 160 * L / n ≤ 1 / 2 * (1 / (2 * L)) := by
        rw [show (1 : ℝ) / 2 * (1 / (2 * L)) = 1 / (4 * L) by field_simp; norm_num,
          div_le_div_iff₀ hnpos (by positivity), one_mul]
        have h2 : L ^ 2 ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
        have h3 : 0 ≤ L ^ 8 := by positivity
        have h4 : 160 * L * (4 * L) = 640 * L ^ 2 := by ring
        rw [h4]; linarith only [h2, h3, hx8, hxn, hxpos]
      linarith only [h1, hΔ, hqUlo]
    have hθκ : -Real.log (1 - (M : ℝ) / U)
        + (M : ℝ) / U / (1 - (M : ℝ) / U) * (((F' : ℝ) + F') / U) ≤ Real.exp (-100) / 100 := by
      have h1 : (5 : ℝ) / L ≤ Real.exp (-100) / 10 ^ 6 := by
        rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith only [hκL]
      have h2 : 160 * L / n ≤ 1 / L := by
        rw [div_le_div_iff₀ hnpos hLpos, one_mul]
        have h2 : L ^ 2 ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
        have h3 : 0 ≤ L ^ 8 := by positivity
        have h4 : 160 * L * L = 160 * L ^ 2 := by ring
        rw [h4]; linarith only [h2, h3, hx8, hxn, hxpos]
      have h3 : (5 : ℝ) / L = 5 * (1 / L) := by ring
      linarith only [h1, h2, h3, hΔ, hqUhi, hκ0]
    have h := v3ls_regionIII_perm_le (v := v) (l := k) (U_card := U) (M := M) (A₀ := a) (A₁ := a - 1)
      (m₂ := m₂) (g_cut := g) hv20000 hk2 (by omega) hm3 h2m (Nat.sub_le a 1) hUge hM2 σ' τ' hσa hτa hFsum
      ha8 (by linarith only [hlk_lo, hL30]) hs'a (by linarith only [haS, hs'0])
      (by linarith only [hm2lo, hs2, hη1, hs0one]) halk hqU0
      (by rw [hσF, hτF]; exact hθ32) (by rw [hσF, hτF]; exact hθκ)
      (by linarith only [hqs1, hη1]) (by rw [hσF, hτF]; exact hθs) hgpos hg_v
      (by rw [hσF, hτF]; exact hsmall) hcell htailsum (by linarith only [hκg, hlk_up])
    extract_lets F₁ F₂ pU qU Δθ θ lam err errI δ C_med S_med S_large at h
    have hE : errI ≤ 1 / L := by
      dsimp only [errI, lam, Δθ, err, pU, F₁, F₂]; rw [hσF, hτF]; exact herrI
    have hF₁ : F₁ = F' := hσF
    have hF₂ : F₂ = F' := hτF
    have hθeq : θ = -Real.log (1 - (M : ℝ) / U)
        + (M : ℝ) / U / (1 - (M : ℝ) / U) * (((F' : ℝ) + F') / U) := by
      dsimp only [θ, qU, Δθ, pU, F₁, F₂]; rw [hσF, hτF]
    have hθ0 : 0 ≤ θ := by rw [hθeq]; linarith only [hqU0, hΔ0]
    have hexpL : Real.exp (-L) ≤ 1 / L := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hLpos (by linarith only [Real.add_one_le_exp L])
    have hSlarge : S_large ≤ 1 / L := by
      dsimp only [S_large]; rw [hθeq]
      refine hSl'.trans ?_
      rw [show -L / 2 = -(L / 2) by ring, Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le hLpos ?_
      have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L / 2 by positivity)
      nlinarith only [h1, hL30, hL2big]
    have hSlarge0 : 0 ≤ S_large := Finset.sum_nonneg fun _ _ => by positivity
    have hSmed0 : 0 ≤ S_med := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity
    have hSmed : S_med ≤ 1 / L := by
      have h1 := v3_S_med_le (v := v) (l := k) (A₀ := a) (m₂ := m₂) (θ := θ) b hk2 (by omega) (by omega) hm3
        hcapb hs'a haS hακ
        (by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith only [hm2hi, hs1, hη1, hs0one])
        (by linarith only [hlk_lo, hL30]) hθ0
        (by rw [hθeq]; linarith only [hθ1, (by norm_num : (1 : ℝ) / 10 ^ 10 ≤ 1)])
        (by rw [hθeq]; linarith only [hθs, hκ1])
      dsimp only at h1
      have h2 : S_med ≤ ∑ i : Fin k, ∑ j : Fin k, ∑ m ∈ Finset.Icc 3 (m₂ - 1),
          (Real.exp 103 * (b i : ℝ) * (b j : ℝ) / (v : ℝ)) ^ m * Real.exp (θ * (m.choose 2 : ℝ))
            / (m.factorial : ℝ) := by
        dsimp only [S_med, C_med]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => ?_
        have hci : ((colorClassFinset σ' i).card : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hσ i
        have hdj : ((colorClassFinset τ' j).card : ℝ) ≤ (b j : ℝ) := by exact_mod_cast hτ j
        gcongr
      refine h2.trans (h1.trans ?_)
      rw [Real.rpow_def_of_pos hkpos]
      calc Real.exp (Real.log k * -(1 / 2)) ≤ Real.exp (-(L / 4)) :=
            Real.exp_le_exp.mpr (by linarith only [hlk_lo])
        _ ≤ 1 / L := by
            rw [Real.exp_neg, ← one_div]
            refine one_div_le_one_div_of_le hLpos ?_
            have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L / 4 by positivity)
            nlinarith only [h1, hL30, hL2big]
    have hcut : Real.exp (-(δ / 4) * g) ≤ 1 / L := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hexpL
      have : -(δ / 4) * g = -(Real.exp (-100) / 4 * g) := by dsimp only [δ]; ring
      rw [this]; linarith only [hκg]
    have hle : (∑ π : Equiv.Perm (Fin v), if (¬ ∀ i j, overlapMatrix σ' (fun w => τ' (π w)) i j ≤ 2)
          ∧ (∀ i j, overlapMatrix σ' (fun w => τ' (π w)) i j ≠ a)
          ∧ (v3LargeMass m₂ σ' (fun w => τ' (π w)) : ℝ) ≤ (1 - Real.exp (-100)) * (v : ℝ)
        then v3PairRatio U M F' F' (overlapBadEdges σ' (fun w => τ' (π w))) else 0)
          / (v.factorial : ℝ) ≤ _ := le_trans ?_ h
    swap
    · rw [hF₁, hF₂]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => ?_) (Nat.cast_nonneg _)
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; apply h2
        obtain ⟨hnl, hne, hmass⟩ := h1
        refine ⟨?_, fun i j => ?_, hmass⟩
        · push Not at hnl
          obtain ⟨i, j, hij⟩ := hnl
          have h3 : 0 < heavySkeleton σ' (fun w => τ' (π w)) i j := by
            unfold heavySkeleton; split_ifs <;> omega
          have h4 : heavySkeleton σ' (fun w => τ' (π w)) i j
              ≤ ∑ j', heavySkeleton σ' (fun w => τ' (π w)) i j' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have h5 : ∑ j', heavySkeleton σ' (fun w => τ' (π w)) i j'
              ≤ ∑ i', ∑ j', heavySkeleton σ' (fun w => τ' (π w)) i' j' :=
            Finset.single_le_sum (f := fun i' => ∑ j', heavySkeleton σ' (fun w => τ' (π w)) i' j')
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        · have h3 : overlapMatrix σ' (fun w => τ' (π w)) i j ≤ (colorClassFinset σ' i).card := by
            rw [← sum_overlapMatrix_col σ' (fun w => τ' (π w)) i]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have := hσa i; have := hne i j; omega
      · exact v3PairRatio_nonneg _ _ _ _ _
      · exact le_rfl
    refine hle.trans ?_
    have e1 : Real.exp errI ≤ 2 := (Real.exp_le_exp.mpr hE).trans (by linarith only [hexpI, hiL1])
    have e2 : Real.exp S_med ≤ 1 + 2 * (1 / L) := (Real.exp_le_exp.mpr hSmed).trans hexpI
    have e3 : Real.exp (2 * S_large) ≤ 1 + 4 * (1 / L) := by
      have h1 : Real.exp (2 * (1 / L)) ≤ 1 + 2 * (2 * (1 / L)) :=
        v3ls_exp_le_two (by positivity) (by linarith only [hiL1])
      have h2 : Real.exp (2 * S_large) ≤ Real.exp (2 * (1 / L)) :=
        Real.exp_le_exp.mpr (by linarith only [hSlarge])
      linarith only [h1, h2]
    have e4 : 1 ≤ Real.exp S_med := Real.one_le_exp hSmed0
    have e5 : 1 ≤ Real.exp (2 * S_large) := Real.one_le_exp (by positivity)
    have e6 : (Real.exp S_med - 1) + Real.exp S_med * ((Real.exp (2 * S_large) - 1) + Real.exp (-(δ / 4) * g))
        ≤ 12 * (1 / L) := by
      have h1 : Real.exp S_med * ((Real.exp (2 * S_large) - 1) + Real.exp (-(δ / 4) * g)) ≤ 2 * (5 * (1 / L)) :=
        mul_le_mul (by linarith only [e2, hiL1]) (by linarith only [e3, hcut])
          (by linarith only [e5, Real.exp_pos (-(δ / 4) * g)]) (by norm_num)
      linarith only [h1, e2]
    have e7 : 0 ≤ (Real.exp S_med - 1) + Real.exp S_med * ((Real.exp (2 * S_large) - 1) + Real.exp (-(δ / 4) * g)) :=
      add_nonneg (by linarith only [e4]) (mul_nonneg (Real.exp_pos _).le
        (by linarith only [e5, Real.exp_pos (-(δ / 4) * g)]))
    calc _ ≤ 6 * 2 * (12 * (1 / L)) := mul_le_mul (by linarith only [e1]) e6 e7 (by norm_num)
      _ ≤ 200 / L := by rw [show (200 : ℝ) / L = 200 * (1 / L) by ring]; linarith only [hiL0]

/-- Peeling identity for the number of monochromatic pairs. -/
private theorem v3ls_peel_edges {k v a : ℕ} (b : Fin k → ℕ) (J : Finset (Fin k)) (hJ : ∀ i ∈ J, b i = a)
    (σ' : Fin v → Fin k) (hσ : ∀ i, (colorClassFinset σ' i).card = if i ∈ J then 0 else b i) :
    (monoEdges σ').card + J.card * a.choose 2 = v3LSEdges b := by
  rw [card_monoEdges, v3LSEdges]
  have h1 : J.card * a.choose 2 = ∑ i : Fin k, if i ∈ J then a.choose 2 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 2; ext i; simp
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hσ i]
  split_ifs with h
  · rw [hJ i h]; simp
  · simp

/-- **Residual pair averages in the large-supply regime (`139B` §13.3).** After removing `|J₁| = |J₂|`
common top classes, light tables average to at most `1 + ε`, and non-light tables with no cell of size `a`
and large mass at most `(1 - e^{-100}) v` contribute at most `ε`. -/
theorem v3ls_residual_avg {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧
    ∀ (n M k : ℕ) (p ε' : ℝ) (b : Fin k → ℕ), V3LSHyp n p L₀ → V3LSTyp n M p →
      |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60 → V3LSProfile ε' n p k b →
      ∀ J₁ J₂ : Finset (Fin k), (∀ i ∈ J₁, b i = v3ACut n p) → (∀ i ∈ J₂, b i = v3ACut n p) →
      J₁.card = J₂.card → ∀ (v : ℕ), v + J₁.card * v3ACut n p = n → ∀ σ' τ' : Fin v → Fin k,
      (∀ i, (colorClassFinset σ' i).card = if i ∈ J₁ then 0 else b i) →
      (∀ i, (colorClassFinset τ' i).card = if i ∈ J₂ then 0 else b i) →
      let U := n.choose 2 - J₁.card * (v3ACut n p).choose 2
      let F' := v3LSEdges b - J₁.card * (v3ACut n p).choose 2
      (∑ π : Equiv.Perm (Fin v), if ∀ i j, overlapMatrix σ' (fun w => τ' (π w)) i j ≤ 2
          then v3PairRatio U M F' F' (overlapBadEdges σ' (fun w => τ' (π w))) else 0)
            / (v.factorial : ℝ) ≤ 1 + ε
      ∧ (∑ π : Equiv.Perm (Fin v), if (¬ ∀ i j, overlapMatrix σ' (fun w => τ' (π w)) i j ≤ 2)
            ∧ (∀ i j, overlapMatrix σ' (fun w => τ' (π w)) i j ≠ v3ACut n p)
            ∧ (v3LargeMass (v3LSM2 n p) σ' (fun w => τ' (π w)) : ℝ) ≤ (1 - Real.exp (-100)) * (v : ℝ)
          then v3PairRatio U M F' F' (overlapBadEdges σ' (fun w => τ' (π w))) else 0)
            / (v.factorial : ℝ) ≤ ε := by
  have hη0 : 0 < Real.exp (-100) / 10 ^ 8 := by positivity
  obtain ⟨X, hX6, hX⟩ := v3ls_resid_env hη0
  refine ⟨max X (max (1 / (Real.exp (-100) / 10 ^ 8)) (200 / ε)), hX6.trans (le_max_left _ _), ?_⟩
  intro n M k p ε' b h hM hk hprof J₁ J₂ hJ₁ hJ₂ hcard v hv σ' τ' hσ hτ U F'
  have hXh : V3LSHyp n p X := h.mono (le_max_left _ _)
  have hLη : 1 / (Real.exp (-100) / 10 ^ 8) ≤ v3L n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans h.L_ge
  have hLε : 200 / ε ≤ v3L n := ((le_max_right _ _).trans (le_max_right _ _)).trans h.L_ge
  have hb := hXh.bounds hX6
  obtain ⟨-, hL6, hp0, hp5, -, -, -, -⟩ := hXh.basic hX6
  have hLpos : 0 < v3L n := by linarith
  have hjtop : J₁.card ≤ v3LSTop n p b :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hJ₁ i hi⟩
  have hj : (J₁.card : ℝ) ≤ 10 ^ 10 * Real.sqrt (n : ℝ) / ((v3L n) ^ 2 * Real.sqrt (v3L n)) :=
    le_trans (by exact_mod_cast hjtop) hprof.top_le
  have hr := hX n M k J₁.card v p hXh hM hk hj hv
  have he1 := v3ls_peel_edges b J₁ hJ₁ σ' hσ
  have he2 := v3ls_peel_edges b J₂ hJ₂ τ' hτ
  rw [← hcard] at he2
  have hsz : ∀ (J : Finset (Fin k)) (i : Fin k), (if i ∈ J then 0 else b i) ≤ b i := fun J i => by
    split_ifs <;> omega
  obtain ⟨h1, h2⟩ := v3ls_residual_core (U := U) (F' := F') hη0 le_rfl hLη hb h.mu_lo hp0
    (lt_of_le_of_lt hp5 (by norm_num)) hr b hprof σ' τ' (fun i => (hσ i).trans_le (hsz J₁ i))
    (fun i => (hτ i).trans_le (hsz J₂ i)) rfl (Nat.eq_sub_of_add_eq he1) (Nat.eq_sub_of_add_eq he2)
    (Nat.sub_le _ _)
  have h3 : 200 / v3L n ≤ ε := by
    rw [div_le_iff₀ hLpos]; rwa [div_le_iff₀ hε, mul_comm] at hLε
  have h4 : 10 / v3L n ≤ 200 / v3L n := div_le_div_of_nonneg_right (by norm_num) hLpos.le
  exact ⟨h1.trans (by linarith), h2.trans h3⟩

end ChiGnpE2E
