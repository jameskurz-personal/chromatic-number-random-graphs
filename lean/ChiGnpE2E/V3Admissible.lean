module

public import ChiGnpE2E.V3HitSums
public import ChiGnpE2E.V3Density
public import ChiGnpE2E.V3BandProfile
public import ChiGnpE2E.V3PairSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Admissible colourings

Almost every colouring with a saddle profile is transversal to the family,
meets its union in at most two vertices per class, and satisfies the
hypothesis of the Harris bound.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

variable {n l : ℕ}

/-- Colourings used in the upper test. -/
noncomputable def v3Adm (p η : ℝ) (F : Finset (Finset (Fin n))) (X : Finset (Fin n)) (b : Fin l → ℕ) :
    Finset (Fin n → Option (Fin l)) :=
  (v3PC X b).filter (fun g => (∀ i, (v3Cls g i ∩ F.biUnion id).card ≤ 2) ∧
    Disjoint (v3PMono g) (F.biUnion indepEdges) ∧
    ∑ W ∈ univ.powersetCard (v3ACut n p) \ F, (1 - p) ^ (indepEdges W \ (F.biUnion indepEdges ∪ v3PMono g)).card ≤
      v3Mu n p (v3ACut n p) + η)

/-- Colourings with a class meeting a given set in at least `t` vertices. -/
theorem v3PC_crowded {X V : Finset (Fin n)} {b : Fin l → ℕ} {A t : ℕ} (hb : ∀ i, b i ≤ A) (htX : t < X.card)
    (N : Finset (Fin n → Option (Fin l))) (hN : N ⊆ v3PC X b) (hNt : ∀ g ∈ N, ∃ i, t ≤ (v3Cls g i ∩ V).card) :
    (N.card : ℝ) ≤ (v3PC X b).card * (l * ((V.card : ℝ) * A / ((X.card : ℝ) - t)) ^ t) := by
  have hv : 0 < (X.card : ℝ) - t := sub_pos.mpr (by exact_mod_cast htX)
  let J : Finset (Fin l × Finset (Fin n)) := (univ : Finset (Fin l)) ×ˢ (V ∩ X).powersetCard t
  have hcover : N ⊆ J.biUnion (fun z => (v3PC X b).filter (fun g => z.2 ⊆ v3Cls g z.1)) := by
    intro g hg
    obtain ⟨i, hi⟩ := hNt g hg
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hi
    refine mem_biUnion.mpr ⟨(i, T), mem_product.mpr ⟨mem_univ _, mem_powersetCard.mpr ⟨fun x hx => ?_, hTc⟩⟩,
      mem_filter.mpr ⟨hN hg, hT.trans inter_subset_left⟩⟩
    have := mem_inter.mp (hT hx)
    exact mem_inter.mpr ⟨this.2, v3Cls_subset (hN hg) i this.1⟩
  have hone : ∀ z ∈ J, (((v3PC X b).filter (fun g => z.2 ⊆ v3Cls g z.1)).card : ℝ) ≤
      (v3PC X b).card * ((A : ℝ) / ((X.card : ℝ) - t)) ^ t := by
    intro z hz
    obtain ⟨_, h2⟩ := mem_product.mp hz
    obtain ⟨h3, h4⟩ := mem_powersetCard.mp h2
    have h5 := v3PC_joint (X := X) (c := b) ({()} : Finset Unit) (fun _ => z.2) (fun _ => z.1) (x := t)
      (fun _ _ => h3.trans inter_subset_right) (by simp [h4]) htX (fun _ _ _ _ h => absurd (Subsingleton.elim _ _) h)
      _ (filter_subset _ _) (fun g hg _ _ => (mem_filter.mp hg).2)
    rw [prod_singleton, h4] at h5
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (hb _) _)
  have h1 : (N.card : ℝ) ≤ ∑ z ∈ J, (((v3PC X b).filter (fun g => z.2 ⊆ v3Cls g z.1)).card : ℝ) := by
    exact_mod_cast (card_le_card hcover).trans card_biUnion_le
  refine h1.trans ((sum_le_card_nsmul _ _ _ hone).trans ?_)
  rw [nsmul_eq_mul, card_product, card_univ, Fintype.card_fin, card_powersetCard]
  have h2 : (((V ∩ X).card.choose t : ℕ) : ℝ) ≤ (V.card : ℝ) ^ t := by
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (card_le_card inter_subset_left) _)
  push_cast
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (l : ℝ) * ((v3PC X b).card * ((A : ℝ) / ((X.card : ℝ) - t)) ^ t) by positivity)
  refine le_trans (le_of_eq (by ring)) (h3.trans_eq ?_)
  rw [mul_div_assoc, mul_pow]; ring

/-- The weight of the largest class below the cutoff. -/
theorem v3_pi_top_le : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p → ∀ s : ℝ, |s - v3S0 n p| ≤ 2 →
    v3PiExtrap (v3ACut n p - 1) (v3q p) s (v3ACut n p - 1) ≤ Real.exp (40 - 2 * v3H p) := by
  obtain ⟨Λ, h1, hwin⟩ := v3_window_pi (show (0 : ℝ) < 1 by norm_num) le_rfl
  refine ⟨Λ, h1, fun n p h s hs => ?_⟩
  obtain ⟨hs0, hsH, hA1, _, _, hπ⟩ := hwin n p h (v3ACut n p - 1) (Or.inr rfl) s hs
  have hL4 := h.L4
  have hH0 := h.H0
  have hq0 := h.q0
  have ha100 := h.a100
  obtain ⟨hν, _⟩ := v3SaddleNu_spec hA1 (v3q p) hs0 (by linarith only [hsH, hH0])
  have hbr : ((v3ACut n p - 1 : ℕ) : ℝ) = v3ACut n p - 1 := by rw [Nat.cast_sub (by omega)]; simp
  set b := v3ACut n p - 1
  set q := v3q p
  have hπ0 : 0 < v3PiExtrap b q s b := div_pos (tiltedWeight_pos hν _ _) (tiltedZ_pos _ hν _)
  obtain ⟨u1, u2⟩ := abs_le.mp hs
  have h2 := (abs_le.mp (hπ b (by rw [hbr, abs_le]; constructor <;> linarith only [h.a1, h.a2, u1, u2, h.H2, hL4, hH0]))).2
  have h3 : 0 ≤ Real.log (2 * Real.pi / q) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hq0]
    have := Real.pi_gt_three; linarith only [this, h.q_small]
  have h4 : (2 * v3H p - 15) ^ 2 ≤ ((b : ℝ) - s) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [h.H1, hL4]) (by rw [hbr]; linarith only [h.a1, u2]) 2
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ q / 2 by positivity)
  have h6 : q / 2 * (2 * v3H p - 15) ^ 2 = 2 * v3H p - 30 + 225 / 2 * q := by
    linear_combination (2 * v3H p - 30) * h.qH
  have h7 : 0 ≤ 1 / s / 2 * ((b : ℝ) - s) ^ 2 := by positivity
  rw [← Real.log_le_iff_le_exp hπ0]
  linarith only [h2, h3, h5, h6, h7, hq0, show -((q + 1 / s) / 2) * ((b : ℝ) - s) ^ 2 = -(q / 2 * ((b : ℝ) - s) ^ 2) - 1 / s / 2 * ((b : ℝ) - s) ^ 2 by ring]

theorem v3_card_inter_mono (g : Fin n → Option (Fin l)) (W : Finset (Fin n)) :
    (indepEdges W ∩ v3PMono g).card ≤ ∑ i, (W ∩ v3Cls g i).card.choose 2 := by
  have h1 : indepEdges W ∩ v3PMono g ⊆ univ.biUnion fun i => indepEdges (W ∩ v3Cls g i) := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_inter.mp he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he2
    obtain ⟨d1, d2⟩ := mem_indepEdges_iff.mp he1
    obtain ⟨_, d4⟩ := mem_indepEdges_iff.mp hi
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_indepEdges_iff.mpr ⟨d1, fun v hv => mem_inter.mpr ⟨d2 v hv, d4 v hv⟩⟩⟩
  exact (card_le_card h1).trans (card_biUnion_le.trans (le_of_eq (sum_congr rfl fun i _ => card_indepEdges _)))

theorem v3_card_inter_lab (F : Finset (Finset (Fin n))) (W : Finset (Fin n)) :
    (indepEdges W ∩ F.biUnion indepEdges).card ≤ ∑ L ∈ F, (L ∩ W).card.choose 2 := by
  have h1 : indepEdges W ∩ F.biUnion indepEdges ⊆ F.biUnion fun L => indepEdges (L ∩ W) := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_inter.mp he
    obtain ⟨L, hL, hi⟩ := mem_biUnion.mp he2
    obtain ⟨d1, d2⟩ := mem_indepEdges_iff.mp he1
    obtain ⟨_, d4⟩ := mem_indepEdges_iff.mp hi
    exact mem_biUnion.mpr ⟨L, hL, mem_indepEdges_iff.mpr ⟨d1, fun v hv => mem_inter.mpr ⟨d4 v hv, d2 v hv⟩⟩⟩
  exact (card_le_card h1).trans (card_biUnion_le.trans (le_of_eq (sum_congr rfl fun L _ => card_indepEdges _)))

/-- Exponential scale used for the error terms below. -/
theorem v3_scale20 : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (K : ℝ) (n : ℕ) (p : ℝ), V3Loc (max Λ K) n p → ∃ E : ℝ,
    100 * Real.exp 40 * v3L n ^ 12 ≤ E ∧ (n : ℝ) = E ^ 20 ∧ Real.sqrt n = E ^ 10 ∧ E = Real.exp (1 / 20 * v3L n) := by
  obtain ⟨Λ₃, h3, hΛ₃⟩ := v3_poly_exp 12 (100 * Real.exp 40) (show (0 : ℝ) < 1 / 20 by norm_num)
  refine ⟨Λ₃, h3, fun K n p h => ⟨_, hΛ₃ _ ((le_max_left _ _).trans h.big), ?_, ?_, rfl⟩⟩
  · rw [h.nexp, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  · have hEn : (n : ℝ) = Real.exp (1 / 20 * v3L n) ^ 20 := by
      conv_lhs => rw [h.nexp]
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    conv_lhs => rw [hEn]
    rw [show Real.exp (1 / 20 * v3L n) ^ 20 = (Real.exp (1 / 20 * v3L n) ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- The expected excess of the hit probabilities. -/
theorem v3_excess_sum {δ : ℝ} (hδ : 0 < δ) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    v3Mu n p (v3ACut n p) ≤ Real.sqrt n →
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard (v3ACut n p) → Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id →
    (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3 → (v3ACut n p * F.card : ℝ) ≤ Real.sqrt n / 100 →
    ∀ X : Finset (Fin n), (n : ℝ) - Real.sqrt n / 2 ≤ X.card →
    ∀ l (b : Fin l → ℕ), V3Prof n p (v3ACut n p - 1) X.card l b → |(X.card : ℝ) / l - v3S0 n p| ≤ 2 → (l : ℝ) ≤ n →
    ∑ g ∈ v3PC X b, ∑ W ∈ univ.powersetCard (v3ACut n p) \ F,
      (1 - p) ^ (indepEdges W \ (F.biUnion indepEdges ∪ v3PMono g)).card ≤
      (v3PC X b).card * (v3Mu n p (v3ACut n p) + δ) := by
  obtain ⟨Λ₀, h0, hsc⟩ := v3_scale20
  obtain ⟨Λ₁, _, hhit⟩ := v3_hit_sum
  obtain ⟨Λ₂, _, hpi⟩ := v3_pi_top_le
  refine ⟨max (max Λ₀ (1 / δ)) (max Λ₁ Λ₂), h0.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun n p h hμ F hF hd hFc hFa X hX l b hb hs hln => ?_⟩
  obtain ⟨E, hP, hEn, hsqE, hEdef⟩ := hsc (1 / δ) n p (h.mono (le_max_left _ _))
  have hLδ : 1 / δ ≤ v3L n := ((le_max_right _ _).trans (le_max_left _ _)).trans h.big
  replace hhit := hhit n p (h.mono ((le_max_left _ _).trans (le_max_right _ _)))
  have hpi := hpi n p (h.mono ((le_max_right _ _).trans (le_max_right _ _))) _ hs
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hmu := h.mu0
  have hmuL := h.muL
  have ha100 := h.a100
  have hph := h.ph
  have hp0 := h.p0
  have hq0 := h.q0
  have ha5 := h.a3
  have htp := h.trial_pos
  rw [div_le_iff₀ hδ] at hLδ
  set a := v3ACut n p
  set μ := v3Mu n p a with hμdef
  set q := v3q p
  set t := (1 - p) ^ (a.choose 2)
  have h1p : 0 < 1 - p := by linarith only [hph]
  have he40 : 1 ≤ Real.exp 40 := Real.one_le_exp (by norm_num)
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL4]) hij
  have hE40 : 100 * v3L n ^ 12 ≤ E := by
    have := mul_le_mul_of_nonneg_left he40 (show 0 ≤ 100 * v3L n ^ 12 by positivity); linarith only [this, hP]
  have hE100 : 100 ≤ E := by linarith only [hE40, hpow1 12]
  have hE0 : 0 < E := by linarith only [hE100]
  have hEp : ∀ i j : ℕ, i ≤ j → E ^ i ≤ E ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hE100]) hij
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hasq : (a : ℝ) ≤ Real.sqrt n / 2 := by
    rw [hsqE]
    have h1 := hEp 1 10 (by norm_num)
    rw [pow_one] at h1
    linarith only [h1, hE40, ha5, hpow 2 12 (by norm_num), hpow1 12]
  have hXn : (X.card : ℝ) ≤ n := by
    have := card_le_univ X; rw [Fintype.card_fin] at this; exact_mod_cast this
  have h85 : Real.exp (-(8 / 5 * v3L n)) = (E ^ 32)⁻¹ := by
    rw [hEdef, ← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have hlabU : ((F.biUnion id).card : ℝ) ≤ Real.sqrt n / 100 := by
    rw [v3_family_union_card (Finset.Subset.refl F) (fun L hL => (mem_powersetCard.mp (hF hL)).2) hd]
    push_cast; linarith only [hFa]
  -- the two exponents
  set Y₂ := (F.card : ℝ) * ∑ h ∈ Icc 2 (a - 1), (a.choose h : ℝ) *
      (Real.exp (q * (h.choose 2 : ℝ)) * ((a.descFactorial h : ℝ) / ((n : ℝ) - (F.biUnion id).card) ^ h)) with hY₂
  set Y₁ := ∑ i, ∑ h ∈ Icc 2 a, (a.choose h : ℝ) * (Real.exp (q * (h.choose 2 : ℝ)) * (((b i).descFactorial h : ℝ) / ((X.card : ℝ) - a) ^ h)) with hY₁
  have hFE : (F.card : ℝ) ≤ E ^ 10 := by rw [← hsqE]; exact hFc.trans (div_le_self hsn.le (hpow1 3))
  have hμE : μ ≤ E ^ 10 := by rw [← hsqE]; exact hμ
  have hY₂b : μ * Y₂ ≤ E⁻¹ := by
    have h1 := hhit ((n : ℝ) - (F.biUnion id).card) (by linarith only [hlabU, hsn]) (by linarith only [Nat.cast_nonneg (α := ℝ) (F.biUnion id).card]) a le_rfl
    rw [ite_eq_left (Nat.sub_le _ _), h85] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ μ * F.card by positivity)
    rw [hY₂, ← mul_assoc]
    refine h2.trans ?_
    have h3 : μ * (F.card : ℝ) * (E ^ 32)⁻¹ ≤ (E ^ 12)⁻¹ := by
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul hμE hFE (Nat.cast_nonneg _) (by positivity)) (show 0 ≤ (E ^ 32)⁻¹ by positivity)
      refine h4.trans_eq (by field_simp)
    have h5 : μ * (F.card : ℝ) * (100 * v3L n ^ 6 / (n * μ)) ≤ (E ^ 9)⁻¹ := by
      have h6 : μ * (F.card : ℝ) * (100 * v3L n ^ 6 / (n * μ)) = F.card * (100 * v3L n ^ 6) / n := by field_simp
      rw [h6, ← one_div, div_le_div_iff₀ hn (by positivity), hEn]
      have h7 := mul_le_mul hFE (show 100 * v3L n ^ 6 ≤ E by linarith only [hE40, hpow 6 12 (by norm_num)]) (by positivity) (by positivity)
      have h8 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ E ^ 9 by positivity)
      linarith only [h8, show E ^ 10 * E * E ^ 9 = E ^ 20 by ring]
    have h9 : (E ^ 12)⁻¹ + (E ^ 9)⁻¹ ≤ E⁻¹ := by
      have h10 : (E ^ 12)⁻¹ ≤ (E ^ 2)⁻¹ := inv_anti₀ (by positivity) (hEp 2 12 (by norm_num))
      have h11 : (E ^ 9)⁻¹ ≤ (E ^ 2)⁻¹ := inv_anti₀ (by positivity) (hEp 2 9 (by norm_num))
      have h12 : 2 * (E ^ 2)⁻¹ ≤ E⁻¹ := by
        rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hE0]; nlinarith only [hE100]
      linarith only [h10, h11, h12]
    rw [mul_add]; linarith only [h3, h5, h9]
  have hY₁b : μ * Y₁ ≤ E⁻¹ := by
    have h1 : ∀ i, ∑ h ∈ Icc 2 a, (a.choose h : ℝ) * (Real.exp (q * (h.choose 2 : ℝ)) * (((b i).descFactorial h : ℝ) / ((X.card : ℝ) - a) ^ h)) ≤
        (E ^ 32)⁻¹ + if b i = a - 1 then 100 * v3L n ^ 6 / (n * μ) else 0 := by
      intro i
      have hbi := hb.hi i
      have h2 : ∑ h ∈ Icc 2 a, (a.choose h : ℝ) * (Real.exp (q * (h.choose 2 : ℝ)) * (((b i).descFactorial h : ℝ) / ((X.card : ℝ) - a) ^ h)) =
          ∑ h ∈ Icc 2 (a - 1), (a.choose h : ℝ) * (Real.exp (q * (h.choose 2 : ℝ)) * (((b i).descFactorial h : ℝ) / ((X.card : ℝ) - a) ^ h)) := by
        refine (sum_subset (Icc_subset_Icc le_rfl (Nat.sub_le _ _)) fun j hj hj' => ?_).symm
        have h2 : j = a := by
          have := mem_Icc.mp hj
          by_contra hne
          exact hj' (mem_Icc.mpr ⟨this.1, by omega⟩)
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
      rw [h2, ← h85]
      refine (hhit ((X.card : ℝ) - a) (by linarith only [hX, hasq]) (by linarith only [hXn, h.a0]) (b i) (by omega)).trans ?_
      refine add_le_add le_rfl ?_
      by_cases hbt : b i = a - 1
      · rw [ite_eq_left (by omega : a - 1 ≤ b i), ite_eq_left hbt]
      · rw [ite_eq_right (by omega : ¬ a - 1 ≤ b i), ite_eq_right hbt]
    have h2 : Y₁ ≤ l * (E ^ 32)⁻¹ + (univ.filter (fun i => b i = a - 1)).card * (100 * v3L n ^ 6 / (n * μ)) := by
      rw [hY₁]
      refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
    have h3 : ((univ.filter (fun i => b i = a - 1)).card : ℝ) ≤ E ^ 12 * Real.exp 40 := by
      refine hb.top.trans ((mul_le_mul hln hpi (by
        obtain ⟨_, _⟩ := abs_le.mp hs
        have hs0 : 0 < (X.card : ℝ) / l := by nlinarith only [(abs_le.mp hs).1, h.s1, hL4]
        have hA1 : 1 ≤ a - 1 := by omega
        have h4 : (X.card : ℝ) / l < ((a - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; linarith only [(abs_le.mp hs).2, h.a1, h.H1, hL4]
        obtain ⟨hν, _⟩ := v3SaddleNu_spec hA1 q hs0 h4
        exact (div_pos (tiltedWeight_pos hν _ _) (tiltedZ_pos _ hν _)).le) hn.le).trans ?_)
      have h5 : Real.exp (40 - 2 * v3H p) ≤ Real.exp 40 * (E ^ 8)⁻¹ := by
        rw [hEdef, ← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]; push_cast; linarith only [h.H1]
      refine (mul_le_mul_of_nonneg_left h5 hn.le).trans_eq ?_
      rw [hEn]; field_simp
    have h4 := mul_le_mul_of_nonneg_left h2 hmu.le
    refine h4.trans ?_
    have h5 : μ * (l * (E ^ 32)⁻¹) ≤ (E ^ 2)⁻¹ := by
      have h6 := mul_le_mul_of_nonneg_right (mul_le_mul hμE (hln.trans_eq hEn) (Nat.cast_nonneg _) (by positivity)) (show 0 ≤ (E ^ 32)⁻¹ by positivity)
      rw [← mul_assoc]; refine h6.trans_eq ?_; field_simp
    have h7 : μ * ((univ.filter (fun i => b i = a - 1)).card * (100 * v3L n ^ 6 / (n * μ))) ≤ (E ^ 7)⁻¹ := by
      have h8 : μ * ((univ.filter (fun i => b i = a - 1)).card * (100 * v3L n ^ 6 / (n * μ))) = (univ.filter (fun i => b i = a - 1)).card * (100 * v3L n ^ 6) / n := by field_simp
      rw [h8, ← one_div, div_le_div_iff₀ hn (by positivity), hEn]
      have h9 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 100 * v3L n ^ 6 * E ^ 7 by positivity)
      have h10 : 100 * Real.exp 40 * v3L n ^ 6 ≤ E := by
        have := mul_le_mul_of_nonneg_left (hpow 6 12 (by norm_num)) (show 0 ≤ 100 * Real.exp 40 by positivity); linarith only [this, hP]
      have h11 := mul_le_mul_of_nonneg_right h10 (show 0 ≤ E ^ 19 by positivity)
      linarith only [h9, h11, show E * E ^ 19 = E ^ 20 by ring, show E ^ 12 * Real.exp 40 * (100 * v3L n ^ 6 * E ^ 7) = 100 * Real.exp 40 * v3L n ^ 6 * E ^ 19 by ring]
    have h12 : (E ^ 7)⁻¹ ≤ (E ^ 2)⁻¹ := inv_anti₀ (by positivity) (hEp 2 7 (by norm_num))
    have h13 : 2 * (E ^ 2)⁻¹ ≤ E⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hE0]; nlinarith only [hE100]
    rw [mul_add]; linarith only [h5, h7, h12, h13]
  have hY₁0 : 0 ≤ Y₁ := by
    have : 0 ≤ (X.card : ℝ) - a := by linarith only [hX, hasq, hsn, hEn, hsqE, show E ^ 10 ≤ E ^ 20 from hEp 10 20 (by norm_num)]
    exact sum_nonneg fun i _ => sum_nonneg fun h _ => by positivity
  have hY₂0 : 0 ≤ Y₂ := by
    have : 0 ≤ (n : ℝ) - (F.biUnion id).card := by linarith only [hlabU, hsn, hEn, hsqE, show E ^ 10 ≤ E ^ 20 from hEp 10 20 (by norm_num)]
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun h _ => by positivity)
  -- one test set
  have hexpq : ∀ m : ℕ, (1 - p) ^ m = Real.exp (-q * m) := fun m => by
    change _ = Real.exp (-(-Real.log (1 - p)) * m)
    rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1p]
  have hpt : ∀ g ∈ v3PC X b, ∀ W ∈ univ.powersetCard a \ F,
      (1 - p) ^ (indepEdges W \ (F.biUnion indepEdges ∪ v3PMono g)).card ≤
      t * Real.exp (q * ∑ L ∈ F, ((L ∩ W).card.choose 2 : ℝ)) * ∏ L ∈ ({W} : Finset (Finset (Fin n))), ∏ i, Real.exp (q * ((L ∩ v3Cls g i).card.choose 2 : ℝ)) := by
    intro g _ W hW
    have hWc : (indepEdges W).card = a.choose 2 := by rw [card_indepEdges, (mem_powersetCard.mp (Finset.mem_sdiff.mp hW).1).2]
    have h1 : a.choose 2 ≤ (indepEdges W \ (F.biUnion indepEdges ∪ v3PMono g)).card + (∑ L ∈ F, (L ∩ W).card.choose 2 + ∑ i, (W ∩ v3Cls g i).card.choose 2) := by
      rw [← hWc, ← card_sdiff_add_card_inter (indepEdges W) (F.biUnion indepEdges ∪ v3PMono g)]
      refine Nat.add_le_add_left ?_ _
      rw [inter_union_distrib_left]
      exact (card_union_le _ _).trans (Nat.add_le_add (v3_card_inter_lab F W) (v3_card_inter_mono g W))
    rw [prod_singleton, ← Real.exp_sum, ← mul_sum]
    change _ ≤ (1 - p) ^ (a.choose 2) * _ * _
    rw [hexpq, hexpq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h2 : (a.choose 2 : ℝ) ≤ (indepEdges W \ (F.biUnion indepEdges ∪ v3PMono g)).card + (∑ L ∈ F, ((L ∩ W).card.choose 2 : ℝ) + ∑ i, ((W ∩ v3Cls g i).card.choose 2 : ℝ)) := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_left h2 hq0.le
    linarith only [h3]
  rw [sum_comm]
  have hWsum : ∀ W ∈ univ.powersetCard a \ F, ∑ g ∈ v3PC X b, (1 - p) ^ (indepEdges W \ (F.biUnion indepEdges ∪ v3PMono g)).card ≤
      (v3PC X b).card * Real.exp Y₁ * (t * Real.exp (q * ∑ L ∈ F, ((L ∩ W).card.choose 2 : ℝ))) := by
    intro W hW
    have hWc := (mem_powersetCard.mp (Finset.mem_sdiff.mp hW).1).2
    refine (sum_le_sum fun g hg => hpt g hg W hW).trans ?_
    rw [← mul_sum]
    have haX : a < X.card := by
      have : (a : ℝ) < X.card := by
        have h2 : E ^ 10 * 100 ≤ E ^ 20 := by
          have := mul_le_mul_of_nonneg_left (hE100.trans (hEp 1 10 (by norm_num) |>.trans' (by rw [pow_one]))) (show 0 ≤ E ^ 10 by positivity)
          linarith only [this, show E ^ 10 * E ^ 10 = E ^ 20 by ring]
        linarith only [hX, hasq, hsn, h2, hEn, hsqE]
      exact_mod_cast this
    have h1 := v3PC_exp_le (X := X) (c := b) (a := a) (x := a) ({W} : Finset (Finset (Fin n))) (fun L hL => by rw [mem_singleton.mp hL, hWc])
      (by simp) (by simp [hWc]) haX q
    rw [card_singleton, Nat.cast_one, one_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t * Real.exp (q * ∑ L ∈ F, ((L ∩ W).card.choose 2 : ℝ)) by positivity)
    refine h2.trans_eq (by ring)
  refine (sum_le_sum hWsum).trans ?_
  rw [← mul_sum, ← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hlt : (F.biUnion id).card < n := by
    have : ((F.biUnion id).card : ℝ) < n := by linarith only [hlabU, hsn, hEn, hsqE, show E ^ 10 ≤ E ^ 20 from hEp 10 20 (by norm_num)]
    exact_mod_cast this
  have han : a ≤ n := by
    have : (a : ℝ) ≤ n := by linarith only [hasq, hsn, hEn, hsqE, show E ^ 10 ≤ E ^ 20 from hEp 10 20 (by norm_num)]
    exact_mod_cast this
  have h1 := v3_label_exp_le (a := a) F hF hd le_rfl hlt han q
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.exp Y₁ * t by positivity)
  refine le_trans (le_of_eq (by ring)) (h2.trans ?_)
  have e1 : Real.exp Y₁ * t * ((n.choose a : ℝ) * Real.exp Y₂) = μ * Real.exp (Y₁ + Y₂) := by rw [Real.exp_add, hμdef]; unfold v3Mu; ring
  change Real.exp Y₁ * t * ((n.choose a : ℝ) * Real.exp Y₂) ≤ _
  rw [e1]
  have hsmall : Y₁ + Y₂ ≤ 1 := by
    have h3 : v3L n * (μ * (Y₁ + Y₂)) ≤ v3L n * (2 * E⁻¹) := mul_le_mul_of_nonneg_left (by linarith only [hY₁b, hY₂b]) hL.le
    have h4 : Y₁ + Y₂ ≤ v3L n * μ * (Y₁ + Y₂) := le_mul_of_one_le_left (add_nonneg hY₁0 hY₂0) hmuL
    have h5 : v3L n * (2 * E⁻¹) ≤ 1 := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_one hE0]
      linarith only [hE40, hpow 1 12 (by norm_num), pow_one (v3L n), hL]
    linarith only [h3, h4, h5]
  have h6 : Real.exp (Y₁ + Y₂) ≤ 1 + 2 * (Y₁ + Y₂) := by
    refine (exp_le_one_add_add_sq (add_nonneg hY₁0 hY₂0) hsmall).trans ?_
    nlinarith only [hsmall, add_nonneg hY₁0 hY₂0]
  have h7 := mul_le_mul_of_nonneg_left h6 hmu.le
  have h8 : 4 * E⁻¹ ≤ δ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hE0]
    have h9 := mul_le_mul_of_nonneg_left (show 100 * v3L n ≤ E by linarith only [hE40, hpow 1 12 (by norm_num), pow_one (v3L n)]) hδ.le
    linarith only [h9, hLδ]
  linarith only [h7, h8, hY₁b, hY₂b]

/-- Most colourings with a saddle profile are admissible. -/
theorem v3_adm_card {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    v3Mu n p (v3ACut n p) ≤ Real.sqrt n →
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard (v3ACut n p) → Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id →
    (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3 → (v3ACut n p * F.card : ℝ) ≤ Real.sqrt n / 100 →
    ∀ X : Finset (Fin n), (n : ℝ) - Real.sqrt n / 2 ≤ X.card →
    ∀ l (b : Fin l → ℕ), V3Prof n p (v3ACut n p - 1) X.card l b → |(X.card : ℝ) / l - v3S0 n p| ≤ 2 → (l : ℝ) ≤ n →
    (1 - δ) * (v3PC X b).card ≤ (v3Adm p η F X b).card := by
  obtain ⟨Λ₀, h0, hexc⟩ := v3_excess_sum (show 0 < η * δ / 4 by positivity)
  obtain ⟨Λ₁, _, hsc⟩ := v3_scale20
  refine ⟨max Λ₀ (max Λ₁ (1 / δ + 1 / (η * δ))), h0.trans (le_max_left _ _),
    fun n p h hμ F hF hd hFc hFa X hX l b hb hs hln => ?_⟩
  replace hexc := hexc n p (h.mono (le_max_left _ _)) hμ F hF hd hFc hFa X hX l b hb hs hln
  obtain ⟨E, hP, hEn, hsqE, hEdef⟩ := hsc _ n p (h.mono (le_max_right _ _))
  have hLδ' : 1 / δ + 1 / (η * δ) ≤ v3L n := ((le_max_right _ _).trans (le_max_right _ _)).trans h.big
  have hLδ : 1 ≤ v3L n * δ := by
    have h1 : 1 / δ ≤ v3L n := by have : 0 < 1 / (η * δ) := by positivity
                                  linarith only [this, hLδ']
    exact (div_le_iff₀ hδ).mp h1
  have hLη : 1 ≤ v3L n * (η * δ) := by
    have h1 : 1 / (η * δ) ≤ v3L n := by have : 0 < 1 / δ := by positivity
                                        linarith only [this, hLδ']
    exact (div_le_iff₀ (by positivity)).mp h1
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have ha100 := h.a100
  have hph := h.ph
  have ha5 := h.a3
  have htp := h.trial_pos
  have htle := h.trial_le
  set a := v3ACut n p
  set μ := v3Mu n p a with hμdef
  set t := (1 - p) ^ (a.choose 2)
  have h1p : 0 < 1 - p := by linarith only [hph]
  have he40 : 1 ≤ Real.exp 40 := Real.one_le_exp (by norm_num)
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL4]) hij
  have hE40 : 100 * v3L n ^ 12 ≤ E := by
    have := mul_le_mul_of_nonneg_left he40 (show 0 ≤ 100 * v3L n ^ 12 by positivity); linarith only [this, hP]
  have hE100 : 10 ^ 6 ≤ E := by linarith only [hE40, hpow1 11, mul_le_mul hL4 (hpow1 11) (by norm_num) hL.le, show v3L n * v3L n ^ 11 = v3L n ^ 12 by ring]
  have hE0 : 0 < E := by linarith only [hE100]
  have hEp : ∀ i j : ℕ, i ≤ j → E ^ i ≤ E ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hE100]) hij
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  set PC := v3PC X b
  set P : ℝ := (PC.card : ℝ)
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  let bad₁ := PC.filter (fun g => ∃ i, 3 ≤ (v3Cls g i ∩ F.biUnion id).card)
  let bad₂ := PC.filter (fun g => ∃ L ∈ F, ∃ i, 2 ≤ (v3Cls g i ∩ L).card)
  let S : (Fin n → Option (Fin l)) → ℝ := fun g => ∑ W ∈ univ.powersetCard a \ F, (1 - p) ^ (indepEdges W \ (F.biUnion indepEdges ∪ v3PMono g)).card
  let bad₃ := PC.filter (fun g => μ + η < S g)
  have hcover : PC \ v3Adm p η F X b ⊆ (bad₁ ∪ bad₂) ∪ bad₃ := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := Finset.mem_sdiff.mp hg
    by_contra hn'
    simp only [mem_union, not_or] at hn'
    obtain ⟨⟨n1, n2⟩, n3⟩ := hn'
    refine hg2 (mem_filter.mpr ⟨hg1, fun i => ?_, ?_, ?_⟩)
    · by_contra h1; exact n1 (mem_filter.mpr ⟨hg1, i, by omega⟩)
    · rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp he1
      obtain ⟨L, hL, hL'⟩ := mem_biUnion.mp he2
      refine n2 (mem_filter.mpr ⟨hg1, L, hL, i, ?_⟩)
      by_contra h1
      have h2 : ¬ Disjoint (indepEdges (v3Cls g i)) (indepEdges L) := fun h => Finset.disjoint_left.mp h hi hL'
      exact h1 ((not_disjoint_indepEdges_iff _ _).mp h2)
    · by_contra h1; exact n3 (mem_filter.mpr ⟨hg1, not_le.mp h1⟩)
  have hb5 : ((a - 1 : ℕ) : ℝ) ≤ 5 * v3L n ^ 2 := le_trans (by exact_mod_cast Nat.sub_le _ _) ha5
  have hXbig : (n : ℝ) / 2 ≤ (X.card : ℝ) - 3 := by
    have h2 : E ^ 10 * 100 ≤ E ^ 20 := by
      have := mul_le_mul_of_nonneg_left ((show 100 ≤ E by linarith only [hE100]).trans (hEp 1 10 (by norm_num) |>.trans' (by rw [pow_one]))) (show 0 ≤ E ^ 10 by positivity)
      linarith only [this, show E ^ 10 * E ^ 10 = E ^ 20 by ring]
    have h3 : 1 ≤ E ^ 10 := one_le_pow₀ (by linarith only [hE100])
    linarith only [hX, h2, h3, hEn, hsqE]
  have hX3 : 3 < X.card := by
    have : (3 : ℝ) < X.card := by linarith only [hXbig, hn]
    exact_mod_cast this
  have hlabU : ((F.biUnion id).card : ℝ) ≤ Real.sqrt n / 100 := by
    rw [v3_family_union_card (Finset.Subset.refl F) (fun L hL => (mem_powersetCard.mp (hF hL)).2) hd]
    push_cast; linarith only [hFa]
  have hEδ : 100 ≤ E * δ := by
    have h1 := mul_le_mul_of_nonneg_right (show 100 * v3L n ≤ E by linarith only [hE40, hpow 1 12 (by norm_num), pow_one (v3L n)]) hδ.le
    linarith only [h1, hLδ]
  have hL6E : (100 * v3L n ^ 4) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hE40, hpow 4 12 (by norm_num)]) 3
  have hb1 : (bad₁.card : ℝ) ≤ P * (δ / 4) := by
    have h1 := v3PC_crowded (X := X) (V := F.biUnion id) (b := b) (t := 3) hb.hi hX3 bad₁ (filter_subset _ _)
      (fun g hg => (mem_filter.mp hg).2)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hP0)
    push_cast
    have h2 : ((F.biUnion id).card : ℝ) * ((a - 1 : ℕ) : ℝ) / ((X.card : ℝ) - 3) ≤ v3L n ^ 2 / E ^ 10 := by
      rw [div_le_div_iff₀ (by linarith only [hXbig, hn]) (by positivity)]
      have h3 := mul_le_mul hlabU hb5 (Nat.cast_nonneg _) (by positivity)
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ E ^ 10 by positivity)
      have h5 := mul_le_mul_of_nonneg_left hXbig (sq_nonneg (v3L n))
      rw [hsqE] at h4
      rw [hEn] at h5
      have h6 : 0 ≤ v3L n ^ 2 * E ^ 20 := by positivity
      linarith only [h4, h5, h6, show E ^ 10 / 100 * (5 * v3L n ^ 2) * E ^ 10 = v3L n ^ 2 * E ^ 20 / 20 by ring]
    have h3 : 0 ≤ ((F.biUnion id).card : ℝ) * ((a - 1 : ℕ) : ℝ) / ((X.card : ℝ) - 3) := by
      have : 0 ≤ (X.card : ℝ) - 3 := by linarith only [hXbig, hn]
      positivity
    have h4 := mul_le_mul hln (pow_le_pow_left₀ h3 h2 3) (pow_nonneg h3 3) hn.le
    refine h4.trans ?_
    rw [hEn, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h5 : (v3L n ^ 2) ^ 3 ≤ E := by linarith only [hE40, hpow 6 12 (by norm_num), hpow1 12, show (v3L n ^ 2) ^ 3 = v3L n ^ 6 by ring]
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ E ^ 20 by positivity)
    have h7 := mul_le_mul_of_nonneg_right hEδ (show 0 ≤ E ^ 21 by positivity)
    have h8 := mul_le_mul_of_nonneg_left (hEp 22 30 (by norm_num)) hδ.le
    linarith only [h6, h7, h8, show 0 ≤ E ^ 21 by positivity, show E ^ 20 * E = E ^ 21 by ring, show E * δ * E ^ 21 = δ * E ^ 22 by ring, show (E ^ 10) ^ 3 = E ^ 30 by ring]
  have hb2 : (bad₂.card : ℝ) ≤ P * (δ / 4) := by
    have h1 : bad₂ ⊆ F.biUnion fun L => PC.filter (fun g => ∃ i, 2 ≤ (v3Cls g i ∩ L).card) := by
      intro g hg
      obtain ⟨hg1, L, hL, hi⟩ := mem_filter.mp hg
      exact mem_biUnion.mpr ⟨L, hL, mem_filter.mpr ⟨hg1, hi⟩⟩
    have h2 : (bad₂.card : ℝ) ≤ ∑ L ∈ F, ((PC.filter (fun g => ∃ i, 2 ≤ (v3Cls g i ∩ L).card)).card : ℝ) := by
      exact_mod_cast (card_le_card h1).trans card_biUnion_le
    have hX2 : 2 < X.card := by omega
    have h3 : ∀ L ∈ F, ((PC.filter (fun g => ∃ i, 2 ≤ (v3Cls g i ∩ L).card)).card : ℝ) ≤ P * (2500 * v3L n ^ 8 / E ^ 20) := by
      intro L hL
      have h4 := v3PC_crowded (X := X) (V := L) (b := b) (t := 2) hb.hi hX2 _ (filter_subset _ _)
        (fun g hg => (mem_filter.mp hg).2)
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ hP0)
      push_cast
      have hLa : (L.card : ℝ) ≤ 5 * v3L n ^ 2 := by rw [(mem_powersetCard.mp (hF hL)).2]; exact ha5
      have h5 : (L.card : ℝ) * ((a - 1 : ℕ) : ℝ) / ((X.card : ℝ) - 2) ≤ 50 * v3L n ^ 4 / n := by
        rw [div_le_div_iff₀ (by linarith only [hXbig, hn]) hn]
        have h6 := mul_le_mul_of_nonneg_right (mul_le_mul hLa hb5 (Nat.cast_nonneg _) (by positivity)) hn.le
        have h7 := mul_le_mul_of_nonneg_left (show (n : ℝ) / 2 ≤ (X.card : ℝ) - 2 by linarith only [hXbig]) (show 0 ≤ 50 * v3L n ^ 4 by positivity)
        linarith only [h6, h7]
      have h6 : 0 ≤ (L.card : ℝ) * ((a - 1 : ℕ) : ℝ) / ((X.card : ℝ) - 2) := by
        have : 0 ≤ (X.card : ℝ) - 2 := by linarith only [hXbig, hn]
        positivity
      refine (mul_le_mul hln (pow_le_pow_left₀ h6 h5 2) (sq_nonneg _) hn.le).trans_eq ?_
      rw [← hEn]; field_simp; ring
    refine (h2.trans (sum_le_card_nsmul _ _ _ h3)).trans ?_
    rw [nsmul_eq_mul]
    have hFE : (F.card : ℝ) ≤ E ^ 10 := by rw [← hsqE]; exact hFc.trans (div_le_self hsn.le (hpow1 3))
    have h4 := mul_le_mul_of_nonneg_right hFE (show 0 ≤ P * (2500 * v3L n ^ 8 / E ^ 20) by positivity)
    refine h4.trans ?_
    have h5 : E ^ 10 * (P * (2500 * v3L n ^ 8 / E ^ 20)) = P * (2500 * v3L n ^ 8 / E ^ 10) := by field_simp
    rw [h5]
    refine mul_le_mul_of_nonneg_left ?_ hP0
    rw [div_le_iff₀ (by positivity)]
    have h6 : 2500 * v3L n ^ 8 ≤ 25 * E := by linarith only [hE40, hpow 8 12 (by norm_num)]
    have h7 := mul_le_mul_of_nonneg_left (hEp 2 10 (by norm_num)) hδ.le
    have h8 := mul_le_mul_of_nonneg_right hEδ hE0.le
    linarith only [h6, h7, h8, hE0, show E * δ * E = δ * E ^ 2 by ring]
  have hb3 : (bad₃.card : ℝ) ≤ P * (δ / 2) := by
    -- Markov's inequality for the nonnegative excess
    have hScard : ((univ.powersetCard a \ F).card : ℝ) = (n.choose a : ℝ) - F.card := by
      have hc := card_le_card hF
      rw [card_sdiff_of_subset hF, Nat.cast_sub hc, card_powersetCard, card_univ, Fintype.card_fin]
    have hSlow : ∀ g, μ - F.card * t ≤ S g := by
      intro g
      have h1 : ∀ W ∈ univ.powersetCard a \ F, t ≤ (1 - p) ^ (indepEdges W \ (F.biUnion indepEdges ∪ v3PMono g)).card := by
        intro W hW
        refine pow_le_pow_of_le_one h1p.le (by linarith only [h.p0]) ((card_le_card Finset.sdiff_subset).trans_eq ?_)
        rw [card_indepEdges, (mem_powersetCard.mp (Finset.mem_sdiff.mp hW).1).2]
      have h2 := card_nsmul_le_sum _ _ _ h1
      rw [nsmul_eq_mul, hScard, sub_mul] at h2
      exact h2
    have h1 : η * bad₃.card ≤ ∑ g ∈ PC, (S g - (μ - F.card * t)) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show bad₃ ⊆ PC from filter_subset _ _) (fun g _ _ => sub_nonneg.mpr (hSlow g)))
      rw [mul_comm, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun g hg => ?_
      have h2 := (mem_filter.mp hg).2
      have h3 : 0 ≤ F.card * t := by positivity
      linarith only [h2, h3]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ g ∈ PC, S g ≤ P * (μ + η * δ / 4) := hexc
    have h3 : F.card * t ≤ η * δ / 4 := by
      have hFE : (F.card : ℝ) ≤ E ^ 10 := by rw [← hsqE]; exact hFc.trans (div_le_self hsn.le (hpow1 3))
      have h4 : t ≤ (E ^ 60)⁻¹ := by
        refine htle.trans (le_of_eq ?_)
        rw [hEdef, ← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
      have h5 := mul_le_mul hFE h4 htp.le (by positivity)
      have h6 : E ^ 10 * (E ^ 60)⁻¹ ≤ E⁻¹ := by
        rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hE0, one_mul]
        exact (le_of_eq (by ring)).trans (hEp 11 60 (by norm_num))
      have h7 : E⁻¹ ≤ η * δ / 4 := by
        rw [inv_le_iff_one_le_mul₀ hE0]
        have h8 := mul_le_mul_of_nonneg_right (show 100 * v3L n ≤ E by linarith only [hE40, hpow 1 12 (by norm_num), pow_one (v3L n)]) (show 0 ≤ η * δ by positivity)
        linarith only [h8, hLη]
      linarith only [h5, h6, h7]
    have h4 := mul_le_mul_of_nonneg_left h3 hP0
    have h5 : η * (bad₃.card : ℝ) ≤ η * (P * (δ / 2)) := by linarith only [h1, h2, h4]
    exact le_of_mul_le_mul_left h5 hη
  have h1 : ((PC \ v3Adm p η F X b).card : ℝ) ≤ P * δ := by
    have h2 : ((PC \ v3Adm p η F X b).card : ℝ) ≤ bad₁.card + bad₂.card + bad₃.card := by
      exact_mod_cast (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    linarith only [h2, hb1, hb2, hb3]
  have h2 : ((PC \ v3Adm p η F X b).card : ℝ) + (v3Adm p η F X b).card = P := by
    have h3 := card_sdiff_add_card_eq_card (show v3Adm p η F X b ⊆ PC from filter_subset _ _)
    change _ = (PC.card : ℝ)
    rw [← h3, Nat.cast_add]
  linarith only [h1, h2]

end ChiGnpE2E
