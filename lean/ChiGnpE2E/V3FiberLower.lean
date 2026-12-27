module

public import ChiGnpE2E.V3FiberBounds
import Mathlib.Tactic

/-!
# Harris' lower bound for the exclusion of unlisted top sets

The lower bound that matches `v3_hit_upper`. The only input about the deleted
pairs is that the individual probabilities sum to `μ + o(1)`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- Harris' inequality for an indexed family, with sums over the index set. -/
theorem v3_harris_indexed {ι α : Type*} [DecidableEq α] (U : Finset α) (S : Finset ι) (g : ι → Finset α)
    (hg : ∀ W ∈ S, g W ⊆ U) {p s₁ s₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhalf : ∀ W ∈ S, (1 - p) ^ (g W).card ≤ 1 / 2)
    (h1 : ∑ W ∈ S, (1 - p) ^ (g W).card ≤ s₁) (h2 : ∑ W ∈ S, ((1 - p) ^ (g W).card) ^ 2 ≤ s₂) :
    Real.exp (-s₁ - s₂) ≤ powersetProb U p (fun T => ∀ W ∈ S, ¬ Disjoint T (g W)) := by
  have hinj : ∀ (f : ℕ → ℝ), (∀ k, 0 ≤ f k) → ∑ C ∈ S.image g, f C.card ≤ ∑ W ∈ S, f (g W).card := by
    intro f hf
    rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image g) (g := g) (fun W hW => mem_image_of_mem _ hW)]
    refine sum_le_sum fun C hC => ?_
    obtain ⟨W, hW, rfl⟩ := mem_image.mp hC
    exact single_le_sum (f := fun V => f (g V).card) (fun _ _ => hf _) (mem_filter.mpr ⟨hW, rfl⟩)
  have h1p' : 0 ≤ 1 - p := by linarith
  have g1 := (hinj (fun k => (1 - p) ^ k) (fun k => pow_nonneg h1p' k)).trans h1
  have g2 := (hinj (fun k => ((1 - p) ^ k) ^ 2) (fun k => sq_nonneg _)).trans h2
  refine le_trans (Real.exp_le_exp.mpr (by linarith)) ((janson_lower_exp U hp0 hp1 (S.image g) ?_ ?_).trans
    (powersetProb_mono hp0 hp1 ?_))
  · intro C hC
    obtain ⟨W, hW, rfl⟩ := mem_image.mp hC
    exact hg W hW
  · intro C hC
    obtain ⟨W, hW, rfl⟩ := mem_image.mp hC
    exact hhalf W hW
  · intro T _ hT W hW
    exact hT _ (mem_image_of_mem _ hW)

/-- Passage from density `p` slightly below `M / |U|` to exactly `M` elements when a uniform bound
is known up to `M + t`. -/
theorem v3_fixed_lower_of_prob {α : Type*} [DecidableEq α] (U : Finset α) {M : ℕ} {p s t E₀ x₁ x₂ : ℝ}
    {E : Finset α → Prop}
    (hE : ∀ T₁ ∈ U.powerset, ∀ T₂ ∈ U.powerset, T₁ ⊆ T₂ → E T₁ → E T₂)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hU : 0 < U.card) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hUp : (U.card : ℝ) * p = M - s) (hsM : s ≤ M - s) (htM : t ≤ M - s) (hMU : (M : ℝ) + t ≤ U.card)
    (hE₀ : 0 ≤ E₀) (hbd : ∀ j : ℕ, M < j → (j : ℝ) ≤ M + t → fixedCardProb U j E ≤ E₀)
    (hx1 : Real.exp (-(s ^ 2) / (4 * (M - s))) ≤ x₁) (hx2 : Real.exp (-(t ^ 2) / (4 * (M - s))) ≤ x₂) :
    powersetProb U p E - x₁ * E₀ - x₂ ≤ fixedCardProb U M E := by
  let Mc := ⌊(M : ℝ) + t⌋₊
  have hMc1 : M ≤ Mc := Nat.le_floor (by linarith)
  have hMcr : (Mc : ℝ) ≤ M + t := Nat.floor_le (by positivity)
  have hMc2 : Mc ≤ U.card := Nat.cast_le.mp (hMcr.trans hMU)
  have hrel := fixedCardProb_ge_of_powersetProb_relative U hMc1 hMc2 hp0.le hp1 hE (fun _ => E₀)
    (fun j hj hj' => hbd j hj (le_trans (by exact_mod_cast hj') hMcr))
  have hmid : ∑ j ∈ Ioc M Mc, binomProb U.card p j * E₀ ≤ x₁ * E₀ := by
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hx1) hE₀
    have h1 : ∑ j ∈ Ioc M Mc, binomProb U.card p j ≤ powersetProb U p (fun T => M < T.card) := by
      rw [powersetProb_eq_sum_fixedCardProb]
      refine le_trans (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset_of_nonneg
        (show Ioc M Mc ⊆ range (U.card + 1) from fun j hj =>
          mem_range.mpr (by have := (mem_Ioc.mp hj).2; omega))
        (fun j _ _ => mul_nonneg (binomProb_nonneg hp0.le hp1) (fixedCardProb_nonneg _ _ _)))
      rw [fixedCardProb_eq_one_of_forall _ ((mem_Ioc.mp hj).2.trans hMc2)
        (fun T hT => by rw [(mem_powersetCard.mp hT).2]; exact (mem_Ioc.mp hj).1), mul_one]
    refine h1.trans ((powersetProb_mono hp0.le hp1 (E₂ := fun T => (U.card : ℝ) * p + s ≤
      (T.card : ℝ)) ?_).trans ((powersetProb_card_upper_subgaussian U hp0 hp1 hs0 (by rw [hUp]; exact hsM) hU).trans_eq ?_))
    · intro T _ hT
      rw [hUp, sub_add_cancel]; exact_mod_cast hT.le
    · rw [mul_assoc 4, hUp]
  have hfar : powersetProb U p (fun T => Mc < T.card) ≤ x₂ := by
    refine ((powersetProb_mono hp0.le hp1 (E₂ := fun T => (U.card : ℝ) * p + t ≤
      (T.card : ℝ)) ?_).trans ((powersetProb_card_upper_subgaussian U hp0 hp1 ht0 (by rw [hUp]; exact htM) hU).trans_eq ?_)).trans hx2
    · intro T _ hT
      have h1 := Nat.lt_floor_add_one ((M : ℝ) + t)
      have h2 : (Mc : ℝ) + 1 ≤ T.card := by exact_mod_cast hT
      rw [hUp]; linarith
    · rw [mul_assoc 4, hUp]
  linarith

/-- Sums of squares when the excess over the common minimum is small. -/
theorem v3_square_sum {ι : Type*} (S : Finset ι) (y : ι → ℝ) {t e μ : ℝ} (ht : 0 ≤ t)
    (hy : ∀ W ∈ S, t ≤ y W) (he : ∑ W ∈ S, (y W - t) ≤ e) (hμ : S.card * t ≤ μ) :
    (∀ W ∈ S, y W ≤ t + e) ∧ ∑ W ∈ S, y W ^ 2 ≤ 2 * μ * t + 2 * e ^ 2 := by
  have h0 : ∀ W ∈ S, 0 ≤ y W - t := fun W hW => sub_nonneg.mpr (hy W hW)
  have h1 : ∀ W ∈ S, y W - t ≤ e := fun W hW => (single_le_sum h0 hW).trans he
  refine ⟨fun W hW => by linarith [h1 W hW], ?_⟩
  have he0 : 0 ≤ e := (sum_nonneg h0).trans he
  have h2 : ∀ W ∈ S, y W ^ 2 ≤ 2 * t * t + 2 * (e * (y W - t)) := by
    intro W hW
    have h3 := mul_le_mul_of_nonneg_right (h1 W hW) (h0 W hW)
    nlinarith only [h3, sq_nonneg (y W - t - t)]
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
  have h4 := mul_le_mul_of_nonneg_left he he0
  have h5 := mul_le_mul_of_nonneg_right hμ ht
  nlinarith only [h4, h5]

/-- Harris' lower bound for a fixed number of edges. The hypothesis concerns only the
sum of the probabilities of the individual sets after deleting `B`. -/
theorem v3_hit_lower {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    v3Mu n p (v3ACut n p) ≤ Real.sqrt n → ∀ M : ℕ,
    |(M : ℝ) - p * n.choose 2| ≤ v3L n * Real.sqrt (p * n.choose 2) →
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard (v3ACut n p) → (F.card : ℝ) ≤ Real.sqrt n →
    ∀ B ⊆ edgePairs n, (B.card : ℝ) ≤ n * v3L n ^ 3 →
    ∑ W ∈ univ.powersetCard (v3ACut n p) \ F, (1 - p) ^ (indepEdges W \ B).card ≤
      v3Mu n p (v3ACut n p) + η / 64 →
    (1 - η) * Real.exp (-v3Mu n p (v3ACut n p)) ≤
      fixedCardProb (edgePairs n \ B) M (v3Hit n (v3ACut n p) F) := by
  obtain ⟨Λ₀, h0, hgeom⟩ := v3_window_geometry
  obtain ⟨Λ₄, h4', hupper⟩ := v3_hit_upper (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨Λ₁, _, hΛ₁⟩ := v3_poly_exp 4 (48000 / η) (show (0 : ℝ) < 1 / 6 by norm_num)
  obtain ⟨Λ₃, _, hΛ₃⟩ := v3_poly_exp 0 (64 / η) (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max Λ₀ (max Λ₁ (max Λ₄ Λ₃)), h0.trans (le_max_left _ _), fun n p h hμ M hMw F hF hFc B hB hBc hsum => ?_⟩
  have hp1 := hΛ₁ _ (((le_max_left _ _).trans (le_max_right _ _)).trans h.big)
  have hp3 := hΛ₃ _ ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h.big)
  have hloc4 : V3Loc Λ₄ n p := h.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  replace hgeom := hgeom n p (h.mono (le_max_left _ _)) M
  replace hupper := hupper n p hloc4 hμ
  clear hΛ₁ hΛ₃ h0 h4'
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  obtain ⟨hN1, hN2⟩ := v3_choose_two_bounds h.n2
  have hw1 : v3L n * Real.sqrt (p * n.choose 2) ≤ n * v3L n := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hL.le
    rw [Real.sqrt_le_left hn.le]
    nlinarith only [h.ph, h.p0, hN2, hN1, sq_nonneg (n : ℝ)]
  rw [pow_zero, mul_one, div_le_iff₀ hη, one_mul] at hp3
  have hL16 : v3L n ^ 4 * 48000 ≤ Real.exp (1 / 6 * v3L n) * η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hη] at hp1; linarith only [hp1]
  have hE60 := Real.exp_pos (1 / 6 * v3L n)
  have hE6 : 48000 * v3L n ^ 4 ≤ Real.exp (1 / 6 * v3L n) := by
    linarith only [hL16, mul_le_mul_of_nonneg_left hη1 hE60.le]
  have h1L : 1 ≤ v3L n ^ 4 := one_le_pow₀ (by linarith only [hL4])
  have hLL : v3L n ≤ v3L n ^ 4 := le_self_pow₀ (by linarith only [hL4]) (by norm_num)
  have hE3 : 10 * v3L n ≤ Real.exp (1 / 3 * v3L n) := by
    have h2 : Real.exp (1 / 6 * v3L n) ≤ Real.exp (1 / 3 * v3L n) := Real.exp_le_exp.mpr (by linarith only [hL])
    linarith only [hLL, hE6, h2, h1L]
  have e43 : Real.exp (4 / 3 * v3L n) = n * Real.exp (1 / 3 * v3L n) := by
    conv_rhs => rw [h.nexp, ← Real.exp_add]
    congr 1; ring
  have hw2 : 10 * (n * v3L n) ≤ Real.exp (4 / 3 * v3L n) := by
    rw [e43]; linarith only [mul_le_mul_of_nonneg_left hE3 hn.le]
  have hnL : 0 < n * v3L n := by positivity
  have hM : |(M : ℝ) - p * n.choose 2| ≤ Real.exp (4 / 3 * v3L n) :=
    hMw.trans (hw1.trans (by linarith only [hw2, hnL]))
  obtain ⟨hu1, hu2, hM0, hMu, hME, hMn, hM2, hδ, hδ4⟩ := hgeom hM B hB hBc
  clear hgeom
  have hsq0 : 0 < (n : ℝ) ^ 2 := by positivity
  have hu0 : 0 < ((edgePairs n \ B).card : ℝ) := by linarith only [hu1, hsq0]
  have hμ0 := h.mu0
  have ht0 := h.trial_pos
  have hm := h.choose2_le
  have ht3 := h.trial_le
  have hμeq : v3Mu n p (v3ACut n p) = n.choose (v3ACut n p) * (1 - p) ^ ((v3ACut n p).choose 2) := rfl
  generalize hμd : v3Mu n p (v3ACut n p) = μ at *
  generalize had : v3ACut n p = a at *
  generalize htd : (1 - p) ^ (a.choose 2) = t at *
  set δ := 15 * Real.exp (-(2 / 3 * v3L n))
  have hδ0 : 0 ≤ δ := by unfold δ; positivity
  let p' := (M + -(n * v3L n)) / ((edgePairs n \ B).card : ℝ)
  have hpd : |p' - p| ≤ δ := hδ _ (by rw [abs_neg, abs_of_pos hnL])
  have hp'0 : 0 < p' := div_pos (by linarith only [hM0, hnL]) hu0
  have hp'1 : p' ≤ 1 := (div_le_one hu0).mpr (by linarith only [hMu, hnL])
  have hUp : ((edgePairs n \ B).card : ℝ) * p' = M - n * v3L n := by
    change _ * ((M + -(n * v3L n)) / _) = _; rw [mul_div_cancel₀ _ hu0.ne']; ring
  have hsqrt : Real.sqrt n = Real.exp (1 / 2 * v3L n) := by
    conv_lhs => rw [h.nexp, ← Real.exp_half]
    congr 1; ring
  have h1p : 0 < 1 - p := by linarith only [h.ph]
  have hcW : ∀ W ∈ univ.powersetCard a \ F, (indepEdges W \ B).card ≤ a.choose 2 := by
    intro W hW
    refine (card_le_card Finset.sdiff_subset).trans_eq ?_
    rw [card_indepEdges, (mem_powersetCard.mp (Finset.mem_sdiff.mp hW).1).2]
  have hScard : ((univ.powersetCard a \ F).card : ℝ) = (n.choose a : ℝ) - F.card := by
    have hc := card_le_card hF
    rw [card_sdiff_of_subset hF, Nat.cast_sub hc, card_powersetCard, card_univ, Fintype.card_fin]
  have hsmallt : Real.sqrt n * t ≤ η / 64 := by
    refine (mul_le_mul_of_nonneg_left ht3 (Real.sqrt_nonneg _)).trans ?_
    rw [hsqrt, ← Real.exp_add]
    have h2 : Real.exp (1 / 2 * v3L n + -(3 * v3L n)) ≤ (Real.exp (v3L n))⁻¹ := by
      rw [← Real.exp_neg, Real.exp_le_exp]; linarith only [hL]
    refine h2.trans ?_
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith only [hp3]
  have hFt : F.card * t ≤ η / 64 := (mul_le_mul_of_nonneg_right hFc ht0.le).trans hsmallt
  have hF0 : 0 ≤ F.card * t := by positivity
  obtain ⟨hone, hsq⟩ := v3_square_sum (univ.powersetCard a \ F) (fun W => (1 - p) ^ (indepEdges W \ B).card)
    (t := t) (e := η / 32) (μ := μ) ht0.le
    (fun W hW => htd ▸ pow_le_pow_of_le_one h1p.le (by linarith only [h.p0]) (hcW W hW))
    (by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hScard, sub_mul, ← hμeq]; linarith only [hsum, hFt])
    (by rw [hScard, sub_mul, ← hμeq]; linarith only [hF0])
  have ht64 : t ≤ η / 64 := le_trans (le_mul_of_one_le_left ht0.le
    (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by have := h.n2; omega)))) hsmallt
  have hμt := mul_le_mul_of_nonneg_right hμ ht0.le
  -- densities below p
  let ζ := η / 32 * Real.exp (-(1 / 2 * v3L n))
  have hζ0 : 0 < ζ := by unfold ζ; positivity
  have he1 : Real.exp (-(1 / 2 * v3L n)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hL])
  have hζ1 : ζ ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_left he1 (show 0 ≤ η / 32 by positivity)
    unfold ζ; linarith only [this, hη1]
  have hfac : ∀ W ∈ univ.powersetCard a \ F,
      (1 - p') ^ (indepEdges W \ B).card ≤ (1 - p) ^ (indepEdges W \ B).card * (1 + ζ) := by
    intro W hW
    refine (v3_pow_compare h.ph hp'1 hδ0 hδ4 hpd _).2.trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1p.le _))
    have hc' : ((indepEdges W \ B).card : ℝ) ≤ 25 * v3L n ^ 4 := le_trans (by exact_mod_cast hcW W hW) hm
    have hz : 2 * ((indepEdges W \ B).card : ℝ) * δ ≤ 750 * v3L n ^ 4 * Real.exp (-(2 / 3 * v3L n)) := by
      have := mul_le_mul_of_nonneg_right hc' (Real.exp_pos (-(2 / 3 * v3L n))).le
      unfold δ; linarith only [this]
    have hz2 : 750 * v3L n ^ 4 * Real.exp (-(2 / 3 * v3L n)) ≤ ζ / 2 := by
      unfold ζ
      rw [show Real.exp (-(2 / 3 * v3L n)) = Real.exp (-(1 / 6 * v3L n)) * Real.exp (-(1 / 2 * v3L n)) by
        rw [← Real.exp_add]; congr 1; ring, ← mul_assoc, mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith only [hL16]
    have hz3 := hz.trans hz2
    have hz0 : 0 ≤ 2 * ((indepEdges W \ B).card : ℝ) * δ := by positivity
    generalize 2 * ((indepEdges W \ B).card : ℝ) * δ = z at *
    have h5 := exp_le_one_add_add_sq hz0 (by linarith only [hz3, hζ1])
    have h6 : z ^ 2 ≤ z * 1 := by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith only [hz3, hζ1]) hz0
    linarith only [h5, h6, hz3]
  have g5 : μ * ζ ≤ η / 32 := by
    have : Real.sqrt n * Real.exp (-(1 / 2 * v3L n)) = 1 := by rw [hsqrt, ← Real.exp_add]; simp
    calc μ * ζ ≤ Real.sqrt n * ζ := mul_le_mul_of_nonneg_right hμ hζ0.le
      _ = η / 32 * (Real.sqrt n * Real.exp (-(1 / 2 * v3L n))) := by unfold ζ; ring
      _ = η / 32 := by rw [this, mul_one]
  have h1p' : 0 ≤ 1 - p' := by linarith only [hp'1]
  have hprod := v3_harris_indexed (edgePairs n \ B) (univ.powersetCard a \ F) (fun W => indepEdges W \ B)
    (fun W _ => Finset.sdiff_subset_sdiff (indepEdges_subset_edgePairs W) le_rfl) hp'0.le hp'1
    (s₁ := μ + η / 16) (s₂ := η / 8)
    (fun W hW => (hfac W hW).trans (by
      have h7 : (1 - p) ^ (indepEdges W \ B).card ≤ t + η / 32 := hone W hW
      have h8 := mul_le_mul h7 (show 1 + ζ ≤ 2 by linarith only [hζ1]) (by linarith only [hζ0])
        (by linarith only [ht0, hη])
      linarith only [h8, ht64, hη1]))
    (by
      refine (sum_le_sum hfac).trans ?_
      rw [← sum_mul]
      have h7 := mul_le_mul_of_nonneg_right hsum (show 0 ≤ 1 + ζ by linarith only [hζ0])
      have h8 : η / 64 * ζ ≤ η / 64 * 1 := mul_le_mul_of_nonneg_left (by linarith only [hζ1]) (by positivity)
      linarith only [h7, h8, g5, hη])
    (by
      refine (sum_le_sum fun W hW => (pow_le_pow_left₀ (pow_nonneg h1p' _) (hfac W hW) 2).trans_eq
        (mul_pow _ _ _)).trans ?_
      rw [← sum_mul]
      have h7 : (1 + ζ) ^ 2 ≤ 2 := by nlinarith only [hζ0, hζ1]
      have h8 : η ^ 2 ≤ η * 1 := by rw [sq]; exact mul_le_mul_of_nonneg_left hη1 hη.le
      have h9 : ∑ W ∈ univ.powersetCard a \ F, ((1 - p) ^ (indepEdges W \ B).card) ^ 2 ≤ η / 16 :=
        hsq.trans (by linarith only [h8, hμt, hsmallt, show 2 * (η / 32) ^ 2 = η ^ 2 / 512 by ring, hη])
      linarith only [mul_le_mul h9 h7 (sq_nonneg _) (by positivity : 0 ≤ η / 16)])
  have hE4 := Real.exp_pos (4 / 3 * v3L n)
  have hM2r : 2 * (M : ℝ) ≤ ((edgePairs n \ B).card : ℝ) := by exact_mod_cast hM2
  have hMpos : 0 < (M : ℝ) - n * v3L n := by linarith only [hM0, hnL]
  have hMle : 4 * ((M : ℝ) - n * v3L n) ≤ 2 * (n : ℝ) ^ 2 := by linarith only [hMn, hnL]
  have hx1 : Real.exp (-((n * v3L n) ^ 2) / (4 * (M - n * v3L n))) ≤ η / 64 := by
    have h3 : -((n * v3L n) ^ 2) / (4 * ((M : ℝ) - n * v3L n)) ≤ -v3L n := by
      rw [div_le_iff₀ (by linarith only [hMpos])]
      have h4 := mul_le_mul_of_nonneg_left hL4 (show 0 ≤ (n : ℝ) ^ 2 * v3L n by positivity)
      have h5 := mul_le_mul_of_nonneg_left hMle hL.le
      have h6 : 0 < (n : ℝ) ^ 2 * v3L n := by positivity
      linarith only [h4, h5, h6, show (n * v3L n) ^ 2 = (n : ℝ) ^ 2 * v3L n * v3L n by ring,
        show v3L n * (2 * (n : ℝ) ^ 2) = 2 * ((n : ℝ) ^ 2 * v3L n) by ring]
    refine (Real.exp_le_exp.mpr h3).trans ?_
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith only [hp3]
  have hx2 : Real.exp (-((Real.exp (4 / 3 * v3L n) / 2) ^ 2) / (4 * (M - n * v3L n))) ≤
      η / 64 * Real.exp (-μ) := by
    have h2 : (Real.exp (4 / 3 * v3L n)) ^ 2 = (n : ℝ) ^ 2 * (Real.sqrt n * Real.exp (1 / 6 * v3L n)) := by
      rw [hsqrt]
      conv_rhs => rw [h.nexp]
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    have h5 : v3L n ≤ Real.sqrt n := by
      rw [hsqrt]
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 1 / 2 * v3L n by positivity)
      nlinarith only [this, hL4]
    have h3 : -((Real.exp (4 / 3 * v3L n) / 2) ^ 2) / (4 * ((M : ℝ) - n * v3L n)) ≤ -μ - v3L n := by
      rw [div_le_iff₀ (by linarith only [hMpos]), div_pow, h2]
      have h6 : (μ + v3L n) * (4 * ((M : ℝ) - n * v3L n)) ≤ (2 * Real.sqrt n) * (2 * (n : ℝ) ^ 2) :=
        mul_le_mul (by linarith only [hμ, h5]) hMle (by linarith only [hMpos]) (by positivity)
      have h7 : (n : ℝ) ^ 2 * (Real.sqrt n * 48000) ≤ (n : ℝ) ^ 2 * (Real.sqrt n * Real.exp (1 / 6 * v3L n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hE6, h1L]) (Real.sqrt_nonneg _))
          (by positivity)
      have h8 : 0 ≤ (n : ℝ) ^ 2 * Real.sqrt n := by positivity
      linarith only [h6, h7, h8]
    refine (Real.exp_le_exp.mpr h3).trans ?_
    rw [sub_eq_add_neg, Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith only [hp3]
  have hfin := v3_fixed_lower_of_prob (edgePairs n \ B) (M := M) (p := p') (s := n * v3L n)
    (t := Real.exp (4 / 3 * v3L n) / 2) (E₀ := 2 * Real.exp (-μ)) (E := v3Hit n a F)
    (fun _ _ _ _ hs hT => v3Hit_mono hs hT) hp'0 hp'1 (Nat.cast_pos.mp hu0) hnL.le (by positivity) hUp
    (by linarith only [hM0, hnL]) (by linarith only [hM0, hME, hE4]) (by linarith only [hM2r, hME, hE4])
    (by positivity)
    (fun j hj hj' => (hupper j (by
      have hj1 : (M : ℝ) < j := by exact_mod_cast hj
      obtain ⟨k1, k2⟩ := abs_le.mp hMw
      rw [abs_le]
      constructor <;> linarith only [hj1, k1, k2, hw1, hw2, hj', hnL, hE4]) F hF hFc B hB hBc).trans_eq (by norm_num))
    hx1 hx2
  refine le_trans ?_ hfin
  have hconv : powersetProb (edgePairs n \ B) p' (fun T => ∀ W ∈ univ.powersetCard a \ F,
      ¬ Disjoint T (indepEdges W \ B)) ≤ powersetProb (edgePairs n \ B) p' (v3Hit n a F) := by
    refine powersetProb_mono hp'0.le hp'1 fun T _ hd C hC => ?_
    obtain ⟨W, hW, rfl⟩ := mem_image.mp hC
    exact fun hdis => hd W hW (hdis.mono_right Finset.sdiff_subset)
  have hf : (1 - 3 * η / 16) * Real.exp (-μ) ≤ Real.exp (-(μ + η / 16) - η / 8) := by
    rw [show -(μ + η / 16) - η / 8 = -μ + -(3 * η / 16) by ring, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (-(3 * η / 16))]) (Real.exp_pos _).le
  have hem := mul_pos hη (Real.exp_pos (-μ))
  linarith only [hf, hprod, hconv, hem]

end ChiGnpE2E
