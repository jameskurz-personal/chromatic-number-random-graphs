module

public import ChiGnpE2E.V3UpperTest
import Mathlib.Tactic

/-!
# The conditional first-moment test

If the family potential at `k` is at most `-η D`, the expected number of
capped colourings with `k` colours on the fibre is a small multiple of `k!`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- On the fibre every proper capped colouring has its top classes in `F`. -/
theorem v3_mask_zero {n a k M : ℕ} {F : Finset (Finset (Fin n))} (f : Fin n → Fin k)
    (hf : ¬ v3TopSets f a ⊆ F) :
    v3MaskCount ((graphsWithEdges n M).filter (fun G => v3Family G a = F)) (monoEdges f) = 0 := by
  unfold v3MaskCount
  rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro G hG hdis
  refine hf fun L hL => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hL
  rw [← (mem_filter.mp hG).2]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hi).2⟩, ?_⟩
  rw [isIndepSet_iff_disjoint_edgeFinset]
  exact hdis.mono_left fun e he => mem_biUnion.mpr ⟨i, mem_univ _, he⟩

/-- The hypothesis of the Harris bound for the family alone. -/
theorem v3_family_sum_le {η : ℝ} (hη : 0 < η) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    v3Mu n p (v3ACut n p) ≤ Real.sqrt n / v3L n ^ 4 →
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard (v3ACut n p) → Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id →
    (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3 → ∀ k : ℕ, |(n : ℝ) / k - v3S0 n p| ≤ 5 / 4 →
    ∑ W ∈ univ.powersetCard (v3ACut n p) \ F, (1 - p) ^ (indepEdges W \ F.biUnion indepEdges).card ≤
      v3Mu n p (v3ACut n p) + η := by
  obtain ⟨Λ₁, h1, hshift⟩ := v3_shift_mean
  obtain ⟨Λ₅, _, hprof⟩ := v3_exists_profile
  obtain ⟨Λ₆, _, hadm⟩ := v3_adm_card hη (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨max Λ₁ (max Λ₅ Λ₆), h1.trans (le_max_left _ _), fun n p h hμ F hF hd hFc k hk => ?_⟩
  have hL4 := h.L4
  have hn := h.n0
  have hs1 := h.s1
  obtain ⟨hrk, _, hkn, haF, _⟩ := hshift n p (h.mono (le_max_left _ _)) k hk F.card hFc
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  -- choose the closest number of colours inside the unit band
  let l := ⌈(n : ℝ) / v3S0 n p⌉₊
  have hs0 := h.s0
  have hq0 : 0 < (n : ℝ) / v3S0 n p := by positivity
  have hl1 : (n : ℝ) / v3S0 n p ≤ l := Nat.le_ceil _
  have hl2 : (l : ℝ) < n / v3S0 n p + 1 := Nat.ceil_lt_add_one hq0.le
  have hl0 : 0 < (l : ℝ) := hq0.trans_le hl1
  have hl : 1 ≤ l := by exact_mod_cast hl0
  have hnq : (n : ℝ) / v3S0 n p * v3S0 n p = n := div_mul_cancel₀ _ hs0.ne'
  have hkn1 : (n : ℝ) / k ≤ n := div_le_self hn.le (by exact_mod_cast (by omega : 1 ≤ k))
  have hs2n : v3S0 n p ^ 2 ≤ n := by
    -- `s₀² ≤ n` from `k ≥ √n`-type bounds
    have h2 := (v3S0_spec h.n2 h.p0 h.pl1)
    have h3 := h.asq
    rw [div_le_iff₀ hn] at h3
    have h4 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h5 : v3S0 n p ≤ v3ACut n p := by linarith only [h.a1, h.H1, hL4]
    have h6 := pow_le_pow_left₀ hs0.le h5 2
    have h7 := mul_le_mul_of_nonneg_right h4 hn.le
    linarith only [h3, h6, h7, sq_nonneg (v3ACut n p : ℝ)]
  have hband : |(n : ℝ) / l - v3S0 n p| ≤ 1 := by
    have h2 : (n : ℝ) / l ≤ v3S0 n p := by
      rw [div_le_iff₀ hl0]; have := mul_le_mul_of_nonneg_right hl1 hs0.le; linarith only [this, hnq]
    have h3 : v3S0 n p - 1 ≤ n / l := by
      rw [le_div_iff₀ hl0]
      have h4 := mul_le_mul_of_nonneg_right hl2.le (show 0 ≤ v3S0 n p by exact hs0.le)
      have h5 : v3S0 n p ≤ n / v3S0 n p := by rw [le_div_iff₀ hs0]; linarith only [hs2n, sq (v3S0 n p)]
      linarith only [h4, hnq, h5, hl1]
    rw [abs_le]; constructor <;> linarith only [h2, h3]
  obtain ⟨b, hb⟩ := hprof n p (h.mono ((le_max_left _ _).trans (le_max_right _ _))) (v3ACut n p - 1) (Or.inr rfl) n l le_rfl (by omega) hl hband
  have hcu : (univ : Finset (Fin n)).card = n := by rw [card_univ, Fintype.card_fin]
  have hln : (l : ℝ) ≤ n := by
    have h2 : (100 : ℝ) ≤ v3S0 n p := by nlinarith only [hs1, hL4]
    have h3 : (n : ℝ) / v3S0 n p ≤ n / 100 := div_le_div_of_nonneg_left hn.le (by norm_num) h2
    have h4 : (100 : ℝ) ^ 2 ≤ n := (pow_le_pow_left₀ (by norm_num) h2 2).trans hs2n
    linarith only [hl2, h3, h4]
  have had := hadm n p (h.mono ((le_max_right _ _).trans (le_max_right _ _))) (hμ.trans (div_le_self hsq0.le (one_le_pow₀ (by linarith only [hL4]))))
    F hF hd hFc haF univ (by rw [hcu]; linarith only [hsq0]) l b (by rw [hcu]; exact hb) (by rw [hcu]; exact hband.trans (by norm_num)) hln
  have hN0 : 0 < (v3PC (univ : Finset (Fin n)) b).card := by
    have h2 := v3PC_card_mul (univ : Finset (Fin n)) (⟨0, hl⟩ : Fin l) b (by rw [hcu]; exact hb.sum)
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, zero_mul] at h2
    exact (Nat.factorial_pos _).ne h2
  have hpos : 0 < (v3Adm p η F univ b).card := by
    have h2 : (0 : ℝ) < (v3PC (univ : Finset (Fin n)) b).card := by exact_mod_cast hN0
    have h3 : (0 : ℝ) < (v3Adm p η F univ b).card := by linarith only [had, h2]
    exact_mod_cast h3
  obtain ⟨g, hg⟩ := card_pos.mp hpos
  refine le_trans (sum_le_sum fun W _ => ?_) (mem_filter.mp hg).2.2.2
  exact pow_le_pow_of_le_one (by linarith only [h.ph]) (by linarith only [h.p0])
    (card_le_card (Finset.sdiff_subset_sdiff le_rfl subset_union_left))

theorem v3_lower_test {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    v3Mu n p (v3ACut n p) ≤ Real.sqrt n / v3L n ^ 4 →
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard (v3ACut n p) → Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id →
    (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3 → (F.card : ℝ) ≤ v3L n * v3Mu n p (v3ACut n p) →
    ∀ M : ℕ, |(M : ℝ) - p * n.choose 2| ≤ v3L n * Real.sqrt (p * n.choose 2) →
    ∀ k : ℕ, |(n : ℝ) / k - v3S0 n p| ≤ 5 / 4 → v3FamPot n p F k ≤ -(η * v3D n p) →
    let S := (graphsWithEdges n M).filter (fun G => v3Family G (v3ACut n p) = F)
    ∑ f ∈ boundedColorings n k (v3ACut n p), v3MaskCount S (monoEdges f) ≤ δ * S.card * k.factorial := by
  obtain ⟨Λ₁, h1, hfu⟩ := v3_first_upper (show 0 < η / 2 by positivity)
  obtain ⟨Λ₂, _, hup⟩ := v3_hit_upper (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨Λ₃, _, hlo⟩ := v3_hit_lower (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  obtain ⟨Λ₄, _, hsum⟩ := v3_family_sum_le (show (0 : ℝ) < 1 / 2 / 64 by norm_num)
  obtain ⟨Λ₅, _, hΛ⟩ := v3_poly_exp 6 (10 ^ 6) (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨max Λ₁ (max Λ₂ (max Λ₃ (max Λ₄ (max Λ₅ (100 / (η * δ)))))), h1.trans (le_max_left _ _),
    fun n p h hμ F hF hd hFc hFμ M hM k hk hpot => ?_⟩
  intro S
  replace hfu := hfu n p (h.mono (le_max_left _ _)) F hF hd hFc hFμ M hM k hk
  have b2 := h.mono (le_max_right _ _)
  replace hup := hup n p (b2.mono (le_max_left _ _))
  have b3 := b2.mono (le_max_right _ _)
  replace hlo := hlo n p (b3.mono (le_max_left _ _))
  have b4 := b3.mono (le_max_right _ _)
  replace hsum := hsum n p (b4.mono (le_max_left _ _)) hμ F hF hd hFc k hk
  have b5 := b4.mono (le_max_right _ _)
  have hP := hΛ _ (b5.mono (le_max_left _ _)).big
  have hLη := (b5.mono (le_max_right _ _)).big
  clear hΛ b2 b3 b4 b5
  rw [div_le_iff₀ (by positivity)] at hLη
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hn2 := h.n2
  have hph := h.ph
  have hD1 := h.D1
  have ha5 := h.a3
  set a := v3ACut n p
  set μ := v3Mu n p a
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL4]) hij
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
  have hsqe : Real.sqrt n = Real.exp (1 / 2 * v3L n) := by
    conv_lhs => rw [h.nexp, ← Real.exp_half]
    congr 1; ring
  rw [← hsqe] at hP
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hμs : μ ≤ Real.sqrt n := hμ.trans (div_le_self hsq0.le (hpow1 4))
  have hFs : (F.card : ℝ) ≤ Real.sqrt n := hFc.trans (div_le_self hsq0.le (hpow1 3))
  obtain ⟨hB, hBc, _⟩ := v3_force_size hF hd
  set lab := F.biUnion indepEdges
  have hlabn : (lab.card : ℝ) ≤ n := by
    rw [hBc]; push_cast
    have h2 := mul_le_mul h.choose2_le hFc (Nat.cast_nonneg _) (by positivity)
    have h3 : 25 * v3L n ^ 4 * (Real.sqrt n / v3L n ^ 3) = 25 * v3L n * Real.sqrt n := by field_simp
    have h4 := mul_le_mul_of_nonneg_right (show 25 * v3L n ≤ Real.sqrt n by linarith only [hP, hpow 1 6 (by norm_num), pow_one (v3L n), hpow1 6]) hsq0.le
    rw [hss] at h4
    linarith only [h2, h3, h4]
  have hMw : |(M : ℝ) - p * n.choose 2| ≤ Real.exp (4 / 3 * v3L n) := by
    refine hM.trans ?_
    have h2 : Real.sqrt (p * n.choose 2) ≤ n := by
      rw [Real.sqrt_le_left hn.le]
      have h3 := (v3_choose_two_bounds hn2).2
      nlinarith only [h3, hph, h.p0, sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) (n.choose 2)]
    have h3 : v3L n ≤ Real.exp (1 / 3 * v3L n) := by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 1 / 3 * v3L n by positivity)
      nlinarith only [this, hL4]
    have h4 : Real.exp (4 / 3 * v3L n) = Real.exp (1 / 3 * v3L n) * n := by
      conv_rhs => rw [h.nexp, ← Real.exp_add]
      congr 1; ring
    rw [h4]; exact mul_le_mul h3 h2 (Real.sqrt_nonneg _) (Real.exp_pos _).le
  set C₀ : ℝ := ((edgePairs n \ lab).card.choose M : ℝ)
  have hC₀0 : 0 ≤ C₀ := Nat.cast_nonneg _
  set X := Real.exp (-μ)
  have hX0 : 0 < X := Real.exp_pos _
  -- the size of the fibre
  have hS : C₀ * (1 / 2 * X) ≤ S.card := by
    have h2 := v3_mask_count (M := M) hF ∅
    rw [v3_mask_empty, union_empty] at h2
    rw [h2]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by norm_num)) (hlo hμs M hM F hF hFs lab hB ?_ hsum)) hC₀0
    exact hlabn.trans (le_mul_of_one_le_right hn.le (hpow1 3))
  -- one colouring
  have hterm : ∀ f ∈ boundedColorings n k a, v3MaskCount S (monoEdges f) ≤
      if v3TopSets f a ⊆ F then ((edgePairs n \ (lab ∪ monoEdges f)).card.choose M : ℝ) * (2 * X) else 0 := by
    intro f hf
    split_ifs with hT
    · rw [v3_mask_count hF]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hmE : monoEdges f ⊆ edgePairs n := biUnion_subset.mpr fun i _ => indepEdges_subset_edgePairs _
      refine (hup hμs M hMw F hF hFs (lab ∪ monoEdges f) (union_subset hB hmE) ?_).trans_eq (by norm_num)
      have hb : ∀ i, (colorClassFinset f i).card ≤ a := (mem_filter.mp hf).2
      have h2 : ((monoEdges f).card : ℝ) ≤ n * a := by
        rw [card_monoEdges]; push_cast
        have h3 : ∀ i, ((colorClassFinset f i).card.choose 2 : ℝ) ≤ (colorClassFinset f i).card * (a : ℝ) := by
          intro i
          rw [choose_two_cast, mul_div_assoc]
          have h4 : ((colorClassFinset f i).card : ℝ) ≤ a := by exact_mod_cast hb i
          exact mul_le_mul_of_nonneg_left (by linarith only [h4, Nat.cast_nonneg (α := ℝ) a]) (Nat.cast_nonneg _)
        refine (sum_le_sum fun i _ => h3 i).trans_eq ?_
        rw [← sum_mul]
        congr 1
        have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (f := f) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))
        rw [card_univ, Fintype.card_fin] at this
        exact_mod_cast this.symm
      have h3 : ((lab ∪ monoEdges f).card : ℝ) ≤ lab.card + (monoEdges f).card := by exact_mod_cast card_union_le _ _
      have h4 := mul_le_mul_of_nonneg_left ha5 hn.le
      have h5 := mul_le_mul_of_nonneg_left (show 1 + 5 * v3L n ^ 2 ≤ v3L n ^ 3 by
        have h6 := mul_le_mul_of_nonneg_right (show 6 ≤ v3L n by linarith only [hL4]) (sq_nonneg (v3L n))
        linarith only [h6, hpow1 2, show v3L n * v3L n ^ 2 = v3L n ^ 3 by ring]) hn.le
      linarith only [h2, h3, h4, h5, hlabn]
    · exact (v3_mask_zero f hT).le
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter, ← sum_mul]
  have h2 := mul_le_mul_of_nonneg_right hfu (show 0 ≤ 2 * X by positivity)
  refine h2.trans ?_
  -- the potential gives the small factor
  have h3 : 4 * Real.exp (v3FamPot n p F k + η / 2 * v3D n p) ≤ δ := by
    have h4 : Real.exp (v3FamPot n p F k + η / 2 * v3D n p) ≤ Real.exp (-(η / 2 * v3D n p)) := Real.exp_le_exp.mpr (by linarith only [hpot])
    have h5 := Real.add_one_le_exp (η / 2 * v3D n p)
    have h6 : 4 ≤ δ * Real.exp (η / 2 * v3D n p) := by
      have h7 := mul_le_mul_of_nonneg_left h5 hδ.le
      have h8 := mul_le_mul_of_nonneg_left (show v3L n ≤ 4 * v3D n p by linarith only [hD1, hpow 1 3 (by norm_num), pow_one (v3L n)]) (show 0 ≤ η * δ by positivity)
      linarith only [h7, h8, hLη, hδ]
    rw [Real.exp_neg] at h4
    have h9 : 4 * (Real.exp (η / 2 * v3D n p))⁻¹ ≤ δ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; exact h6
    linarith only [h4, h9]
  have h4 := mul_le_mul_of_nonneg_left hS (show 0 ≤ δ * k.factorial by positivity)
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C₀ * X * k.factorial / 2 by positivity)
  linarith only [h4, h5]

end ChiGnpE2E
